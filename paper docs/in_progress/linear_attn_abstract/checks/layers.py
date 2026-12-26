"""Small residual and skipless networks with softmax attention, MLP and linear-attention layers, and the number of
symmetries inside each layer.  Tokens are rows and weights multiply on the right.  Everything is in double precision.

A layer is a pair (kind, options).  Kinds: "attn" (softmax attention, optionally with an output gate, grouped key-value
heads, normalized queries and keys and rotary embeddings), "mlp", "delta" (DeltaNet, Gated DeltaNet, Kimi Delta
Attention and plain linear attention), "mamba2", "mamba3"."""
import jax, jax.numpy as jnp, numpy as np
from jax.flatten_util import ravel_pytree
jax.config.update("jax_enable_x64", True)

EPS_H, EPS_QK, EPS_O = 0.1, 0.05, 0.07    # the constants of the normalizations: hidden states; queries and keys; output of a memory
silu, sigmoid, softplus = jax.nn.silu, jax.nn.sigmoid, jax.nn.softplus

def rms(x, eps): return x / jnp.sqrt(jnp.mean(x**2, -1, keepdims=True) + eps)
def l2(x, eps):  return x / jnp.sqrt(jnp.sum(x**2, -1, keepdims=True) + eps)
def conv(z, kernel, bias=0.):
    """causal depthwise convolution over the tokens: z has shape (T, m), kernel (c, m)"""
    T, m = z.shape
    return bias + sum(kernel[r] * jnp.concatenate([jnp.zeros((min(r, T), m)), z[:max(T - r, 0)]]) for r in range(len(kernel)))

def N(k, *s, sc=1.0): return jnp.asarray(k.normal(size=s) * sc)
def read(k, d, m, sc=1.0): return N(k, d, m, sc=sc / np.sqrt(d))
def write(k, m, d): return N(k, m, d, sc=1 / np.sqrt(m))
def gain(k, *s): return 1 + N(k, *s, sc=.4)
def kernel(k, c, m): return N(k, c, m, sc=.5) + jnp.asarray(np.eye(1, c)[0])[:, None]

# ------------------------------------------------------------------------------------------------ softmax attention
def attn_init(k, d, c):
    H, h, G = c['H'], c['h'], c.get('G', c['H'])
    p = dict(Q=read(k, d, H*h, 1.5), K=read(k, d, G*h, 1.5), V=read(k, d, G*h), O=write(k, H*h, d))
    if c.get('gate'): p['Z'] = read(k, d, H*h)
    if c.get('qknorm'): p['gq'], p['gk'] = gain(k, h), gain(k, h)
    return p
def rotate(x, n):
    """rotary embedding: turns the first n coordinates in pairs, by angles proportional to the position"""
    if not n: return x
    a = jnp.arange(x.shape[0])[:, None, None] * 1.1 / 3.0**jnp.arange(n // 2)
    u, w = x[..., 0:n:2], x[..., 1:n:2]
    r = jnp.stack([u*jnp.cos(a) - w*jnp.sin(a), u*jnp.sin(a) + w*jnp.cos(a)], -1).reshape(*x.shape[:-1], n)
    return jnp.concatenate([r, x[..., n:]], -1)
def attn(p, v, c):
    H, h, G, T = c['H'], c['h'], c.get('G', c['H']), len(v)
    q, k, u = (v @ p['Q']).reshape(T, H, h), (v @ p['K']).reshape(T, G, h), (v @ p['V']).reshape(T, G, h)
    if c.get('qknorm'): q, k = rms(q, EPS_QK) * p['gq'], rms(k, EPS_QK) * p['gk']
    q, k = rotate(q, c.get('rot', 0)), rotate(k, c.get('rot', 0))
    k, u = jnp.repeat(k, H // G, 1), jnp.repeat(u, H // G, 1)
    s = jnp.where(jnp.tril(jnp.ones((T, T), bool)), jnp.einsum('thi,shi->hts', q, k) / np.sqrt(h), -jnp.inf)
    o = jnp.einsum('hts,shi->thi', jax.nn.softmax(s, -1), u).reshape(T, H*h)
    return (o * sigmoid(v @ p['Z']) if c.get('gate') else o) @ p['O']
def attn_sym(c):
    H, h, G, n = c['H'], c['h'], c.get('G', c['H']), c.get('rot', 0)
    kq = (h - n + n//2) if c.get('qknorm') else G*((h - n)**2 + n)
    return kq + (G*h if c.get('gate') else G*h*h)

# ------------------------------------------------------------------------------------------------ MLP layers
def mlp_init(k, d, c):
    p = dict(W=read(k, d, c['m'], 1.3), O=write(k, c['m'], d))
    if c['act'] in ('swiglu', 'geglu'): p['V'] = read(k, d, c['m'])
    return p
def mlp(p, v, c):
    z = v @ p['W']; gelu = lambda x: jax.nn.gelu(x, approximate=False)
    return {'tanh': lambda: jnp.tanh(z), 'gelu': lambda: gelu(z), 'swiglu': lambda: silu(z) * (v @ p['V']),
            'geglu': lambda: gelu(z) * (v @ p['V'])}[c['act']]() @ p['O']
def mlp_sym(c): return c['m'] if c['act'] in ('swiglu', 'geglu') else 0

# ------------------------------------------------------------------------------------------------ the delta-rule family
# H key heads of width h; Hv value heads of width hv (a multiple of H); ker: kernel size, 0 without convolution; act: "silu" or "id";
# l2: normalized queries and keys; delta: delta rule; beta: write gate; decay: None, "head", "channel" or "bounded" (Kimi K3);
# rank, grank: ranks of the decay and gate matrices (0: full); gate: None, "silu" or "sigmoid"; norm: output RMSNorm with gain;
# erase: channel-wise erase and write gates (Gated DeltaNet-2); trans: a trained transition matrix per head, the same for all tokens
GDN = dict(ker=2, act='silu', l2=True, delta=True, beta=True, decay='head', rank=0, grank=0, gate='silu', norm=True, erase=False)
KDA = dict(GDN, decay='channel', gate='sigmoid')
PLAIN = dict(ker=0, act='id', l2=False, delta=False, beta=False, decay=None, rank=0, grank=0, gate=None, norm=False, erase=False)
def delta_init(k, d, c):
    H, Hv, h, hv, ker = c['H'], c.get('Hv', c['H']), c['h'], c['hv'], c['ker']
    p = dict(Q=read(k, d, H*h, 1.4), K=read(k, d, H*h, 1.4), V=read(k, d, Hv*hv, 1.4), O=write(k, Hv*hv, d))
    if ker: p['cq'], p['ck'], p['cv'] = kernel(k, ker, H*h), kernel(k, ker, H*h), kernel(k, ker, Hv*hv)
    if c['beta']: p['b'] = read(k, d, Hv)
    if c['erase']: p['be'], p['bw'] = read(k, d, Hv*h), read(k, d, Hv*hv)
    n = {None: 0, 'head': Hv, 'channel': Hv*h, 'bounded': Hv*h}[c['decay']]
    if n:
        if c['rank']: p['a1'], p['a2'] = read(k, d, c['rank']), N(k, c['rank'], n, sc=1/np.sqrt(c['rank']))
        else: p['a'] = read(k, d, n)
        p['ab'], p['A'] = N(k, n, sc=.5), N(k, Hv, sc=.4) - .3
    if c['gate']:
        if c['grank']: p['z1'], p['z2'] = read(k, d, c['grank']), N(k, c['grank'], Hv*hv, sc=1.3/np.sqrt(c['grank']))
        else: p['z'] = read(k, d, Hv*hv, 1.3)
    if c['norm']: p['g'] = gain(k, hv)
    if c.get('trans'): p['T'] = jnp.eye(h) + N(k, Hv, h, h, sc=.4)
    return p
def delta(p, v, c):
    H, Hv, h, hv, T = c['H'], c.get('Hv', c['H']), c['h'], c['hv'], len(v)
    act = silu if c['act'] == 'silu' else (lambda x: x)
    lin = lambda W, n: act(conv(v @ p[W], p[n]) if c['ker'] else v @ p[W])
    q, k, u = lin('Q', 'cq').reshape(T, H, h), lin('K', 'ck').reshape(T, H, h), lin('V', 'cv').reshape(T, Hv, hv)
    if c['l2']: q, k = l2(q, EPS_QK), l2(k, EPS_QK)
    q, k = jnp.repeat(q, Hv // H, 1), jnp.repeat(k, Hv // H, 1)
    b = sigmoid(v @ p['b']) if c['beta'] else jnp.ones((T, Hv))
    be, bw = b[..., None] * jnp.ones(h), b[..., None] * jnp.ones(hv)
    if c['erase']: be, bw = sigmoid(v @ p['be']).reshape(T, Hv, h), sigmoid(v @ p['bw']).reshape(T, Hv, hv)
    al = jnp.ones((T, Hv, h))
    if c['decay']:
        z = (((v @ p['a1']) @ p['a2'] if c['rank'] else v @ p['a']) + p['ab']).reshape(T, Hv, -1); a = jnp.exp(p['A'])[:, None]
        al = al * (jnp.exp(-5.0 * sigmoid(a * z)) if c['decay'] == 'bounded' else jnp.exp(-a * softplus(z)))
    def step(S, x):
        q, k, u, be, bw, al = x
        S = al[:, :, None] * S
        if c.get('trans'): S = p['T'] @ S
        if c['delta']: S = S - k[:, :, None] * jnp.einsum('hi,hij->hj', be * k, S)[:, None, :]
        S = S + k[:, :, None] * (bw * u)[:, None, :]
        return S, jnp.einsum('hi,hij->hj', q, S)
    _, o = jax.lax.scan(step, jnp.zeros((Hv, h, hv)), (q, k, u, be, bw, al))
    if c['norm']: o = rms(o, EPS_O) * p['g']
    o = o.reshape(T, Hv*hv)
    if c['gate']:
        z = (v @ p['z1']) @ p['z2'] if c['grank'] else v @ p['z']
        o = o * (silu(z) if c['gate'] == 'silu' else sigmoid(z))
    return o @ p['O']
def delta_sym(c):
    H, Hv, h, hv = c['H'], c.get('Hv', c['H']), c['h'], c['hv']
    s = c['rank']**2 + c['grank']**2 + (Hv if c['decay'] == 'bounded' else 0) + (hv if c['norm'] else 0)
    if c['act'] == 'silu': return s + (2*H*h + Hv*hv if c['ker'] else 0)
    # linear queries, keys and values, one value head per key head, no convolution: the changes of basis of the state and of the values
    channel = c['decay'] in ('channel', 'bounded')
    K = {(0, 0): h*h, (0, 1): h, (1, 0): h*(h-1)//2, (1, 1): 0}[int(c['delta']), int(channel)]
    return s + H * (K + (hv if c['gate'] else hv*hv) + (0 if c['l2'] else 1))

# ------------------------------------------------------------------------------------------------ Mamba-2
# H heads of width P, state size n, G groups of heads that share B and C, RMSNorm with gain after the output gate
def mamba2_init(k, d, c):
    H, P, n, G, ker = c['H'], c['P'], c['n'], c.get('G', 1), c.get('ker', 2); m = H*P; m3 = m + 2*G*n
    return dict(X=read(k, d, m3, 1.4), kx=kernel(k, ker, m3), bx=N(k, m3, sc=.3), Z=read(k, d, m, 1.3), t=read(k, d, H), tb=N(k, H, sc=.4),
                A=N(k, H, sc=.4) - .3, D=gain(k, H), g=gain(k, m), O=write(k, m, d))
def mamba2(p, v, c):
    H, P, n, G, T = c['H'], c['P'], c['n'], c.get('G', 1), len(v); m = H*P
    z = silu(conv(v @ p['X'], p['kx'], p['bx']))
    x = z[:, :m].reshape(T, H, P)
    B, C = (jnp.repeat(y.reshape(T, G, n), H // G, 1) for y in (z[:, m:m+G*n], z[:, m+G*n:]))
    dt = softplus(v @ p['t'] + p['tb']); al = jnp.exp(-jnp.exp(p['A']) * dt)
    def step(S, y):
        x, B, C, dt, al = y
        S = al[:, None, None] * S + dt[:, None, None] * B[:, :, None] * x[:, None, :]
        return S, jnp.einsum('hn,hnp->hp', C, S)
    _, y = jax.lax.scan(step, jnp.zeros((H, n, P)), (x, B, C, dt, al))
    y = (y + p['D'][:, None] * x).reshape(T, m) * silu(v @ p['Z'])
    return (rms(y.reshape(T, G, -1), EPS_O).reshape(T, m) * p['g']) @ p['O']
def mamba2_sym(c): m = c['H']*c['P']; return m + 2*c.get('G', 1)*c['n'] + m

# ------------------------------------------------------------------------------------------------ Mamba-3
# H heads of width P, state size n of which the first rot coordinates are rotated in pairs; norm: RMSNorm with gain before the output gate
def mamba3_init(k, d, c):
    H, P, n, m = c['H'], c['P'], c['n'], c['H']*c['P']
    p = dict(X=read(k, d, m), Z=read(k, d, m, 1.3), B=read(k, d, n, 1.4), C=read(k, d, n, 1.4), t=read(k, d, H), tb=N(k, H, sc=.4), a=read(k, d, H),
             l=read(k, d, H), th=read(k, d, c['rot']//2, 1.5), bB=gain(k, H, n), bC=gain(k, H, n), gB=gain(k, n), gC=gain(k, n), D=gain(k, H), O=write(k, m, d))
    if c.get('norm'): p['g'] = gain(k, m)
    return p
def mamba3(p, v, c):
    H, P, n, r, T = c['H'], c['P'], c['n'], c['rot'], len(v)
    x = (v @ p['X']).reshape(T, H, P)
    B, C = (rms(v @ p[w], EPS_QK)[:, None] * p['g'+w] + p['b'+w] for w in 'BC')
    dt = softplus(v @ p['t'] + p['tb']); al = jnp.exp(-softplus(v @ p['a']) * dt); la = sigmoid(v @ p['l']); th = v @ p['th']
    W = B[..., None] * x[:, :, None, :]; W1 = jnp.concatenate([jnp.zeros_like(W[:1]), W[:-1]])
    def turn(S, a):
        u, w = S[:, 0:r:2], S[:, 1:r:2]; ca, sa = jnp.cos(a)[..., None], jnp.sin(a)[..., None]
        return jnp.concatenate([jnp.stack([ca*u - sa*w, sa*u + ca*w], 2).reshape(H, r, P), S[:, r:]], 1)
    def step(S, y):
        W, W1, C, dt, al, la, th = y
        S = al[:, None, None] * turn(S + ((1 - la)*dt)[:, None, None] * W1, dt[:, None] * th) + (la*dt)[:, None, None] * W
        return S, jnp.einsum('hn,hnp->hp', C, S)
    _, y = jax.lax.scan(step, jnp.zeros((H, n, P)), (W, W1, C, dt, al, la, th))
    y = y + p['D'][:, None] * x
    y = (rms(y, EPS_O) if c.get('norm') else y).reshape(T, H*P)
    return ((y * p['g'] if c.get('norm') else y) * silu(v @ p['Z'])) @ p['O']
def mamba3_sym(c): return c['H']*c['P'] + c['n'] - c['rot']//2 + 1

KINDS = dict(attn=(attn_init, attn, attn_sym), mlp=(mlp_init, mlp, mlp_sym), delta=(delta_init, delta, delta_sym),
             mamba2=(mamba2_init, mamba2, mamba2_sym), mamba3=(mamba3_init, mamba3, mamba3_sym))

# ------------------------------------------------------------------------------------------------ networks
def init(k, d_in, d, d_out, layers):
    return dict(E=N(k, d_in, d, sc=1/np.sqrt(d_in)), D=read(k, d, d_out), L=[KINDS[n][0](k, d, c) for n, c in layers])
def net(p, x, layers, skip=True, norm=True):
    chi = (lambda h: rms(h, EPS_H)) if norm else (lambda h: h)
    h = x @ p['E']
    for q, (n, c) in zip(p['L'], layers):
        o = KINDS[n][1](q, chi(h), c); h = h + o if skip else o
    return chi(h) @ p['D']
def redundant(d, layers, skip=True, norm=True):
    """the predicted number of redundant parameters"""
    g = d*(d-1)//2 if norm else d*d
    return g * (1 if skip else len(layers) + 1) + sum(KINDS[n][2](c) for n, c in layers)
def singular_values(seed, d_in, d, d_out, layers, T=4, skip=True, norm=True, over=2.0, scale_columns=True):
    """the number of parameters and the singular values of the Jacobian of the outputs on a batch, divided by the largest"""
    k = np.random.default_rng(seed); p = init(k, d_in, d, d_out, layers); th, un = ravel_pytree(p); P = th.size
    X = jnp.asarray(k.normal(size=(int(np.ceil(over * P / (T * d_out))) + 1, T, d_in)))
    f = lambda th, x: net(un(th), x, layers, skip, norm).ravel()
    J = np.asarray(jax.jit(jax.vmap(jax.jacfwd(f), (None, 0)))(th, X)).reshape(-1, P)
    if scale_columns: J = J / np.maximum(np.linalg.norm(J, axis=0), 1e-300)
    s = np.linalg.svd(J, compute_uv=False); return P, s / s[0]
def rank(s, floor=1e-18):
    """the place of the largest gap between consecutive singular values, and the values on its two sides"""
    l = np.log10(np.maximum(s, floor)); i = int(np.argmax(l[:-1] - l[1:])) + 1; return i, s[i-1], s[i]
