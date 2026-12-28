"""The recurrent layers of Appendix A, stacks of them, and the number of redundant parameters that the paper predicts.
Hidden states are matrices with one row for every token.  Everything runs in double precision on a CPU."""
import numpy as np, jax, jax.numpy as jnp
from jax.flatten_util import ravel_pytree
jax.config.update('jax_enable_x64', True)

sig, EPS = jax.nn.sigmoid, 0.1

def rmsnorm(h, eps=EPS): return h / jnp.sqrt(jnp.mean(h**2, -1, keepdims=True) + eps)

# A layer is a pair (kind, options).
#   lstm   n cells.  proj: None (plain, writes m), 'output' (writes m P and reads back m), 'recurrent' (writes m P and reads it back),
#          or a number r (two projections: only the first r of the d channels are read back).  peep: peephole weights.
#   slstm  the same with an exponential input gate and the normalizer of xLSTM
#   gru    n cells, always plain
#   mlstm  H heads with keys of width dk and values of width dv.  cap: soft cap on the input and forget gates.  norm: the heads are
#          normalized with their mean subtracted.  gains: one trained gain per channel after the normalization.
def layer_init(k, layer, din, d):
    """random weights; din: width of the input, d: width of the output of a layer with a projection"""
    kind, o = layer; g = lambda *s: jnp.asarray(k.normal(size=s)); n = o.get('n'); p = {}
    if kind in ('lstm', 'slstm'):
        pr = o.get('proj'); back = {None: n, 'output': n, 'recurrent': d}.get(pr, pr)
        p = dict(W=g(din, 4*n), R=g(back, 4*n), b=g(4*n))
        if pr is not None: p['P'] = g(n, d)
        if o.get('peep'): p['peep'] = g(3, n)
    if kind == 'gru': p = dict(W=g(din, 3*n), R=g(n, 3*n), b=g(3*n))
    if kind == 'mlstm':
        H, dk, dv = o['H'], o['dk'], o['dv']
        p = dict(Q=g(H, din, dk), K=g(H, din, dk), V=g(H, din, dv), wi=g(H, din), bi=g(H), wf=g(H, din), bf=g(H), G=g(din, H*dv), O=g(H*dv, d))
        if o.get('gains'): p['gain'] = 1 + .3*g(H*dv)
    return p

def width_out(layer, d): return layer[1]['n'] if layer[0] != 'mlstm' and layer[1].get('proj') is None else d

def apply(p, layer, v):
    """the output of a layer for the input v, one row for every token"""
    kind, o = layer; n = o.get('n')
    if kind in ('lstm', 'slstm'):
        pr = o.get('proj'); peep = p.get('peep')
        def step(state, x):
            c, nu, r = state; i, f, g, z = jnp.split(x @ p['W'] + r @ p['R'] + p['b'], 4)
            if peep is not None: i, f = i + peep[0]*c, f + peep[1]*c
            if kind == 'lstm':
                c = sig(f)*c + sig(i)*jnp.tanh(z)
                m = sig(g if peep is None else g + peep[2]*c)*jnp.tanh(c)
            else:
                c, nu = sig(f)*c + jnp.exp(i)*jnp.tanh(z), sig(f)*nu + jnp.exp(i); m = sig(g)*c/nu
            y = m if pr is None else m @ p['P']
            return (c, nu, {None: m, 'output': m, 'recurrent': y}.get(pr, y[:pr] if isinstance(pr, int) else m)), y
        return jax.lax.scan(step, (jnp.zeros(n), jnp.zeros(n), jnp.zeros(p['R'].shape[0])), v)[1]
    if kind == 'gru':
        Wu, Wr, Wz = jnp.split(p['W'], 3, 1); Ru, Rr, Rz = jnp.split(p['R'], 3, 1); bu, br, bz = jnp.split(p['b'], 3)
        def step(m, x):
            u, r = sig(x @ Wu + m @ Ru + bu), sig(x @ Wr + m @ Rr + br); m = (1 - u)*m + u*jnp.tanh(x @ Wz + (r*m) @ Rz + bz); return m, m
        return jax.lax.scan(step, jnp.zeros(n), v)[1]
    if kind == 'mlstm':
        cap = o.get('cap'); soft = (lambda a: cap*jnp.tanh(a/cap)) if cap else (lambda a: a)
        q, k, u = (jnp.einsum('td,hdj->htj', v, p[M]) for M in 'QKV')
        i, f = jnp.exp(soft(p['wi'] @ v.T + p['bi'][:, None])), sig(soft(p['wf'] @ v.T + p['bf'][:, None]))
        def head(q, k, u, i, f):
            def step(state, x):
                C, nu = state; q, k, u, i, f = x; C, nu = f*C + i*jnp.outer(k, u), f*nu + i*k
                return (C, nu), q @ C / jnp.maximum(jnp.abs(q @ nu), 1.)
            return jax.lax.scan(step, (jnp.zeros((o['dk'], o['dv'])), jnp.zeros(o['dk'])), (q, k, u, i, f))[1]
        a = jax.vmap(head)(q, k, u, i, f)
        if o.get('norm'): a = a - a.mean(-1, keepdims=True); a = a/jnp.sqrt(jnp.mean(a**2, -1, keepdims=True) + .07)
        a = jnp.moveaxis(a, 0, 1).reshape(v.shape[0], -1)*p.get('gain', 1.)
        return (sig(v @ p['G'])*a) @ p['O']

def symmetries(layer, din):
    """the dimension of the symmetries inside one layer"""
    kind, o = layer
    if kind == 'slstm': return o['n']                   # the bias of the input gate of every cell
    if kind == 'mlstm':                                 # keys against queries; common column of the values; scales; bias of the input gate
        return o['H']*(o['dk']**2 + (din if o.get('norm') else 0) + (o['dv'] if o.get('gains') or not o.get('norm') else 0) + (0 if o.get('cap') else 1))
    return 0

# A stack: widths, layers, and for every layer its skip: None, 'identity' or 'learned'.
def stack_init(k, vocab, d, dout, layers, skips, tied=False, readout_bias=False):
    g = lambda *s: jnp.asarray(k.normal(size=s)); p = dict(E=g(vocab, d), layers=[], A=[]); w = d
    for layer, skip in zip(layers, skips):
        p['layers'].append(layer_init(k, layer, w, d)); new = width_out(layer, d)
        p['A'].append(jnp.eye(w, new) + .5*g(w, new) if skip == 'learned' else jnp.zeros(0)); w = new
    if not tied: p['D'] = g(w, dout)
    if readout_bias: p['bD'] = g(vocab if tied else dout)
    return p

def stack(p, x, layers, skips, norm=False, softmax=False):
    """the outputs for one sequence x, a matrix with one row for every token"""
    chi = rmsnorm if norm else (lambda h: h); h = x @ p['E']
    for q, A, layer, skip in zip(p['layers'], p['A'], layers, skips):
        y = apply(q, layer, chi(h)); h = {None: lambda: y, 'identity': lambda: h + y, 'learned': lambda: h @ A + y}[skip]()
    y = chi(h) @ p.get('D', p['E'].T) + p.get('bD', 0.)
    return jax.nn.log_softmax(y) if softmax else y

def free_segments(layers, skips):
    """identity skips join hidden states into segments.  Returns for every segment whether it is free: no plain layer writes into it"""
    free = [True]
    for (kind, o), skip in zip(layers, skips):
        plain = kind != 'mlstm' and o.get('proj') is None
        if skip == 'identity': free[-1] &= not plain
        else: free.append(not plain)
    return free

def redundant(d, layers, skips, norm=False, words=False, softmax=False, tied=False, readout_bias=False):
    """the predicted number of redundant parameters, for hidden states of one width d (a skipless plain stack may have other widths after h_0)"""
    basis = lambda w: w*(w-1)//2 if norm else w*w; free = free_segments(layers, skips); widths = [d]
    for layer in layers: widths.append(width_out(layer, d))
    total = sum(symmetries(layer, w) for layer, w in zip(layers, widths)); last = widths[-1]
    two = lambda layer: isinstance(layer[1].get('proj'), int)
    if any(map(two, layers)):                           # two projections: the change of basis keeps the channels that are read back
        r = next(layer[1]['proj'] for layer in layers if two(layer)); assert not norm and not words and all(map(two, layers))
        block = r*r + r*(d-r) + (d-r)**2; return total + (block if skips[0] == 'identity' else d*d + len(layers)*block)
    shift = d if words and (skips[0] is None or (not norm and (None in skips or readout_bias))) else 0    # translations of the word vectors
    first = d*d if words and skips[0] is None else basis(d)                                               # changes of basis of h_0
    if not tied:
        total += (first if free[0] else 0) + basis(d)*sum(free[1:]) + shift
        return total + ((last if softmax else 0) + (1 if softmax and readout_bias else 0))
    assert words and softmax                            # D = E^T: the change of basis at the end is the inverse transpose of that at h_0
    if len(free) == 1: total += d*(d-1)//2 if free[0] else 0
    else: total += (basis(d) if free[0] and free[-1] else 0) + basis(d)*sum(free[1:-1])
    return total + (d if not norm and (None in skips or readout_bias) else 0) + (1 if readout_bias else 0)     # translations of the word vectors, bias

def rank(s):
    """the place of the largest gap between consecutive singular values, relative to the largest one, and the two values there.
    A level of 1e-17 for the rounding errors is appended, so a Jacobian of full rank has its gap at the end."""
    s = np.append(np.maximum(s/s[0], 1e-17), 1e-17); i = int(np.argmax(s[:-1]/s[1:])); return i + 1, s[i], s[i+1]

def jacobian(p, X, f):
    th, un = ravel_pytree(p); g = lambda th, x: f(un(th), x).ravel()
    return np.asarray(jax.jit(jax.vmap(jax.jacrev(g), (None, 0)))(th, X)).reshape(-1, th.size)

def singular_values(J):
    """of the Jacobian with its columns divided by their norms; columns of pure rounding noise count as zero"""
    J = np.array(J); c = np.linalg.norm(J, axis=0); dead = c < 1e-11*c.max(); J[:, dead] = 0; c[dead] = 1
    return np.linalg.svd(np.linalg.qr(J/c, mode='r'), compute_uv=False)
