
"""Small networks in double precision with identity skips, without skips, with static, dynamic and manifold-constrained
hyper-connections (mHC) and with multi-head latent attention (MLA), their exact Jacobians and the ranks of these.

Rows are tokens. A layer reads v = chi(h) and returns f(v W_read) W_write. A layer is a dictionary: `kind` is gelu, tanh,
swiglu or geglu with the width `m`; `mha` with H heads of width dh, `rope` for rotary embeddings; `mla` with the widths dc, dq
(d_c' in the paper) and dR, `latent` for the epsilon of the RMSNorm on the latents (None: no normalization), `gains` for
trainable gains, `nocq` for queries from v itself.  A network is a dictionary as well: `make_net` lists its entries.

The mixing matrices are stored as the transposes of the matrices A_l of the paper: `h_new[j] = sum_i A[i, j] h[i]`.  So one
Sinkhorn step, which first normalizes the last axis and then the other one, normalizes first the columns and then the rows
of the matrix of the paper."""
import jax, jax.numpy as jnp, numpy as np, functools
jax.config.update("jax_enable_x64", True)
from jax.flatten_util import ravel_pytree

def rms(v, eps):
    return v / jnp.sqrt(jnp.mean(v * v, -1, keepdims=True) + eps)

def rotate(x, pos, om):
    """x: (..., T, d_R); row t is multiplied by the rotation R^t with angles om."""
    a = pos[:, None] * om[None, :]
    c, s = jnp.cos(a), jnp.sin(a)
    x1, x2 = x[..., 0::2], x[..., 1::2]
    y1, y2 = x1 * c - x2 * s, x1 * s + x2 * c
    return jnp.stack([y1, y2], -1).reshape(x.shape)

def angles(dR):
    m = dR // 2
    return jnp.array([1.0 * 10000.0 ** (-j / max(m, 1)) for j in range(m)]) if m > 1 else jnp.array([1.0])

def softmax_masked(score, mask):
    score = jnp.where(mask, score, -jnp.inf)
    return jax.nn.softmax(score, -1)

# ---------------- layers -----------------
def init(key, shape, scale=None):
    s = 1.0 / np.sqrt(shape[-2]) if scale is None else scale
    return s * jax.random.normal(key, shape)

def make_layer(key, spec, d):
    k = jax.random.split(key, 12)
    kind = spec["kind"]
    if kind in ("gelu", "tanh"):
        m = spec["m"]
        return {"C": init(k[0], (d, m), 1.5 / np.sqrt(d)), "A": init(k[1], (m, d))}
    if kind in ("swiglu", "geglu"):
        m = spec["m"]
        return {"G": init(k[0], (d, m), 1.5 / np.sqrt(d)), "V": init(k[1], (d, m)), "A": init(k[2], (m, d))}
    if kind == "mha":
        H, dh = spec["H"], spec["dh"]
        g = spec.get("gain", 2.0)
        return {"Q": init(k[0], (H, d, dh), g / np.sqrt(d)), "K": init(k[1], (H, d, dh), 1 / np.sqrt(d) * 1.5),
                "V": init(k[2], (H, d, dh)), "O": init(k[3], (H, dh, d))}
    if kind == "mla":
        H, dh, dc, dq, dR = (spec[s] for s in ("H", "dh", "dc", "dq", "dR"))
        nocq = spec.get("nocq", False)
        if nocq: dq = d
        dv = spec.get("dv", dh)
        g = spec.get("gain", 2.0)
        p = {"S": init(k[0], (d, dq)), "P": init(k[1], (d, dc)), "U": init(k[2], (H, dq, dh), g / np.sqrt(dq)),
             "K": init(k[3], (H, dc, dh), 1.5 / np.sqrt(dc)), "V": init(k[4], (H, dc, dv)), "O": init(k[5], (H, dv, d)),
             "X": init(k[6], (H, dq, dR), g / np.sqrt(dq)), "Y": init(k[7], (d, dR), 1.5 / np.sqrt(d))}
        if spec.get("gains"):
            p["gq"] = 1 + 0.3 * jax.random.normal(k[8], (dq,)); p["gk"] = 1 + 0.3 * jax.random.normal(k[9], (dc,))
        if nocq:
            del p["S"]; p.pop("gq", None)
        return p
    raise ValueError(kind)

def apply_layer(p, spec, n):
    kind = spec["kind"]
    if kind == "gelu":
        return jax.nn.gelu(n @ p["C"], approximate=False) @ p["A"]
    if kind == "tanh":
        return jnp.tanh(n @ p["C"]) @ p["A"]
    if kind == "swiglu":
        return (jax.nn.silu(n @ p["G"]) * (n @ p["V"])) @ p["A"]
    if kind == "geglu":
        return (jax.nn.gelu(n @ p["G"], approximate=False) * (n @ p["V"])) @ p["A"]
    T = n.shape[0]
    pos = jnp.arange(T, dtype=float)
    mask = jnp.tril(jnp.ones((T, T), bool)) if spec.get("causal", True) else jnp.ones((T, T), bool)
    if kind == "mha":
        q = jnp.einsum("ta,iab->itb", n, p["Q"]); k = jnp.einsum("ta,iab->itb", n, p["K"])
        if spec.get("rope"):
            om = angles(q.shape[-1]); q = rotate(q, pos, om); k = rotate(k, pos, om)
        v = jnp.einsum("ta,iab->itb", n, p["V"])
        w = softmax_masked(jnp.einsum("itb,isb->its", q, k) / np.sqrt(q.shape[-1]), mask)
        return jnp.einsum("its,isb,iba->ta", w, v, p["O"])
    if kind == "mla":
        nocq = "S" not in p
        cq, ck = n if nocq else n @ p["S"], n @ p["P"]
        el = spec.get("latent")           # None: no latent norm; a number: its epsilon
        if el is not None:
            cq, ck = cq if nocq else rms(cq, el), rms(ck, el)
        if "gq" in p: cq = cq * p["gq"]
        if "gk" in p: ck = ck * p["gk"]
        q = jnp.einsum("ta,iab->itb", cq, p["U"]); k = jnp.einsum("ta,iab->itb", ck, p["K"])
        v = jnp.einsum("ta,iab->itb", ck, p["V"])
        om = angles(p["Y"].shape[-1])
        qr = rotate(jnp.einsum("ta,iab->itb", cq, p["X"]), pos, om); kr = rotate(n @ p["Y"], pos, om)
        sc = (jnp.einsum("itb,isb->its", q, k) + jnp.einsum("itb,sb->its", qr, kr)) / np.sqrt(q.shape[-1] + kr.shape[-1])
        w = softmax_masked(sc, mask)
        return jnp.einsum("its,isb,iba->ta", w, v, p["O"])
    raise ValueError(kind)

# ---------------- Sinkhorn-Knopp limit, with the exact derivative -----------------
def _sk_iter(M, iters):
    def body(L, _):
        L = L - jax.nn.logsumexp(L, -1, keepdims=True)
        L = L - jax.nn.logsumexp(L, -2, keepdims=True)
        return L, None
    L, _ = jax.lax.scan(body, M, None, length=iters)
    return jnp.exp(L)

@jax.custom_jvp
def sinkhorn(M):
    return _sk_iter(M, 3000)

@sinkhorn.defjvp
def _sk_jvp(primals, tangents):
    (M,), (dM,) = primals, tangents
    A = sinkhorn(M); n = A.shape[-1]
    B = A * dM
    # unknown u (n), v (n-1, v_n = 0): row and column sums of A*(dM + u 1^T + 1 v) vanish
    top = jnp.concatenate([jnp.diag(A.sum(-1)), A[:, : n - 1]], 1)
    bot = jnp.concatenate([A[:, : n - 1].T, jnp.diag(A.sum(0)[: n - 1])], 1)
    rhs = -jnp.concatenate([B.sum(1), B.sum(0)[: n - 1]])
    sol = jnp.linalg.solve(jnp.concatenate([top, bot], 0), rhs)
    u, v = sol[:n], jnp.concatenate([sol[n:], jnp.zeros(1)])
    return A, A * (dM + u[:, None] + v[None, :])

# ---------------- networks -----------------
def make_net(key, cfg):
    """The weights of a network. cfg has the entries d, din, dout, layers, norm (None, or the epsilon of the RMSNorm before every
    layer and the readout) and conn: `res` identity skips, `none` no skips, `hc` static hyper-connections, `mhc_static` the same with
    doubly stochastic mixing and gates between 0 and 1 or 2, `mhc` equation (7), `dhc` dynamic hyper-connections with tanh.  With
    streams: n, their number.  For mhc: eps_c, the epsilon of the gates; sk, the number of Sinkhorn steps (absent: the doubly
    stochastic matrix itself); end, `sum` or `head`, the gates at the end of Theorem 14."""
    d, L = cfg["d"], len(cfg["layers"])
    ks = jax.random.split(key, 4 + 8 * L)
    P = {"E": init(ks[0], (cfg["din"], d)), "D": init(ks[1], (d, cfg["dout"])),
         "layers": [make_layer(ks[2 + l], cfg["layers"][l], d) for l in range(L)]}
    c, n = cfg.get("conn", "res"), cfg.get("n", 1)
    kk = ks[2 + L:]
    r = lambda i, sh, s=1.0: s * jax.random.normal(kk[i], sh)
    if c == "hc":
        P["conn"] = [{"A": jnp.eye(n) + r(4 * l, (n, n), 0.5), "a": 1.0 / n + r(4 * l + 1, (n,), 0.7), "b": 1.0 + r(4 * l + 2, (n,), 0.7)} for l in range(L)]
    if c == "mhc_static":
        P["conn"] = [{"A": r(4 * l, (n, n)), "a": r(4 * l + 1, (n,)), "b": r(4 * l + 2, (n,))} for l in range(L)]
    if c == "dhc":
        P["conn"] = [{"A": jnp.eye(n) + r(4 * l, (n, n), 0.5), "a": 1.0 / n + r(4 * l + 1, (n,), 0.7), "b": 1.0 + r(4 * l + 2, (n,), 0.7),
                      "Wr": init(kk[4 * l + 3], (d, n)), "Wm": init(jax.random.fold_in(kk[4 * l + 3], 1), (d,), 1 / np.sqrt(d)) ,
                      "Wb": init(jax.random.fold_in(kk[4 * l + 3], 2), (d,), 1 / np.sqrt(d)), "sa": jnp.array(0.8), "sb": jnp.array(0.7)} for l in range(L)]
    if c == "mhc":
        P["conn"] = []
        for l in range(L):
            k5 = jax.random.split(kk[l], 9)
            g = cfg.get("phi", 1.0) / np.sqrt(n * d)
            q = {"fr": g * 1.5 * jax.random.normal(k5[0], (n * d, n, n)), "fa": g * 2 * jax.random.normal(k5[1], (n * d, n)),
                 "fb": g * 2 * jax.random.normal(k5[2], (n * d, n)), "br": jax.random.normal(k5[3], (n, n)),
                 "ba": 0.7 * jax.random.normal(k5[4], (n,)), "bb": 0.7 * jax.random.normal(k5[5], (n,))}
            if cfg.get("alpha", True):
                q.update({"ar": jnp.array(1.1), "aa": jnp.array(0.9), "ab": jnp.array(1.2)})
            P["conn"].append(q)
        if cfg.get("end", "sum") == "head":
            k5 = jax.random.split(kk[L], 3); g = 1.0 / np.sqrt(n * d)
            P["head"] = {"f": g * 2 * jax.random.normal(k5[0], (n * d, n)), "b": 0.7 * jax.random.normal(k5[1], (n,))}
            if cfg.get("alpha", True): P["head"]["al"] = jnp.array(1.05)
    return P

def forward(P, cfg, x):
    d, n, eps = cfg["d"], cfg.get("n", 1), cfg.get("norm")
    chi = (lambda v: v) if eps is None else (lambda v: rms(v, eps))
    c = cfg.get("conn", "res"); h = x @ P["E"]
    if c in ("res", "none"):
        for p, s in zip(P["layers"], cfg["layers"]):
            o = apply_layer(p, s, chi(h)); h = h + o if c == "res" else o
        return chi(h) @ P["D"]
    T = x.shape[0]
    h = jnp.broadcast_to(h[:, None, :], (T, n, d))                       # n equal copies
    ec = cfg.get("eps_c", 1e-2)
    for p, s, q in zip(P["layers"], cfg["layers"], P["conn"]):
        if c == "hc":
            A, a, b = (jnp.broadcast_to(q[k], (T,) + q[k].shape) for k in ("A", "a", "b"))
        elif c == "mhc_static":
            A = jnp.broadcast_to(sinkhorn(q["A"]), (T, n, n)); a = jnp.broadcast_to(jax.nn.sigmoid(q["a"]), (T, n)); b = jnp.broadcast_to(2 * jax.nn.sigmoid(q["b"]), (T, n))
        elif c == "dhc":
            nh = rms(h, ec)
            A = q["sa"] * jnp.tanh(nh @ q["Wr"]) + q["A"]; a = q["sa"] * jnp.tanh(nh @ q["Wm"]) + q["a"]; b = q["sb"] * jnp.tanh(nh @ q["Wb"]) + q["b"]
        else:
            t = rms(h.reshape(T, n * d), ec)
            M = q.get("ar", 1.0) * jnp.einsum("tu,uij->tij", t, q["fr"]) + q["br"]
            sk = cfg.get("sk")
            A = jax.vmap(sinkhorn if sk is None else functools.partial(_sk_iter, iters=sk))(M)
            a = jax.nn.sigmoid(q.get("aa", 1.0) * t @ q["fa"] + q["ba"]); b = 2 * jax.nn.sigmoid(q.get("ab", 1.0) * t @ q["fb"] + q["bb"])
        z = jnp.einsum("tid,ti->td", h, a)
        o = apply_layer(p, s, chi(z))
        h = jnp.einsum("tid,tij->tjd", h, A) + b[:, :, None] * o[:, None, :]
    if "head" in P:
        t = rms(h.reshape(T, n * d), ec); q = P["head"]
        z = jnp.einsum("tid,ti->td", h, jax.nn.sigmoid(q.get("al", 1.0) * t @ q["f"] + q["b"]))
    else:
        z = h.sum(1)
    return chi(z) @ P["D"]

# ---------------- Jacobian and rank -----------------
def jacobian(P, cfg, X, chunk=128, f=None):
    th, un = ravel_pytree(P)
    f = f or (lambda p, x: forward(p, cfg, x))
    g = lambda t: jax.vmap(lambda x: f(un(t), x))(X).reshape(-1)
    jf = jax.jit(jax.vmap(lambda v: jax.jvp(g, (th,), (v,))[1]))
    I = np.eye(th.size)
    return np.concatenate([np.asarray(jf(jnp.asarray(I[i:i + chunk]))) for i in range(0, th.size, chunk)], 0).T

def spectrum(J):
    """singular values after dividing every column by its norm"""
    c = np.linalg.norm(J, axis=0); c[c < 1e-11 * c.max()] = c.max()      # columns of rounding errors are not blown up
    J = J / c
    if J.shape[0] > 1.3 * J.shape[1]:
        J = np.linalg.qr(J, mode="r")
    return np.linalg.svd(J, compute_uv=False)

def nparams(P):
    return int(sum(np.size(v) for v in jax.tree_util.tree_leaves(P)))

def measure(cfg, seed=0, T=4, mult=2.0):
    """(parameters, rank of the Jacobian, singular values over the largest one) for random weights and a random batch with at least
    `mult` times as many outputs as parameters. The rank is the place of the largest gap between consecutive singular values."""
    P = make_net(jax.random.PRNGKey(seed), cfg); p = nparams(P)
    X = jax.random.normal(jax.random.PRNGKey(1000 + seed), (int(np.ceil(mult * p / (T * cfg["dout"]))), T, cfg["din"]))
    s = spectrum(jacobian(P, cfg, X)); s = s / s[0]
    return p, gap(s), s

def gap(s):
    lo = np.log10(np.maximum(s, 1e-300))
    return int(np.argmax(np.where(lo[:-1] > -13.0, lo[:-1] - lo[1:], 0))) + 1

# ---------------- the counts of the paper -----------------
def layer_sym(spec):
    """the symmetries inside a layer: (F3) and Proposition 1, with the gains and, for epsilon = 0, the scale of each latent"""
    k = spec["kind"]
    if k in ("gelu", "tanh"): return 0
    if k in ("swiglu", "geglu"): return spec["m"]
    if k == "mha":
        return spec["H"] * (spec["dh"] ** 2 + (spec["dh"] if spec.get("rope") else spec["dh"] ** 2))
    s = 2 * spec["H"] * spec["dh"] ** 2 + spec["dR"]
    for r in (spec["dc"],) if spec.get("nocq") else (spec["dc"], spec["dq"]):
        el = spec.get("latent"); s += r * r if el is None else r * (r - 1) // 2 + (el == 0)
        s += r if spec.get("gains") else 0
    return s

def cob(cfg):
    """the change of basis of the whole network"""
    d = cfg["d"]; e = cfg.get("norm")
    return d * d if e is None else d * (d - 1) // 2 + (e == 0)

def dim_C(n, L):
    """the dimension of the connection matrices (Lemma 8)"""
    return n * (2 * L + 3 - 2 * n) if 2 * n <= L + 2 else (L + 1) * (L + 2) // 2

def redundant_connections(cfg):
    """the redundant connection parameters of mHC: Theorem 5 and, with finitely many Sinkhorn steps or gates at the end, Theorem 14"""
    n, d, L = cfg["n"], cfg["d"], len(cfg["layers"]); head, steps = cfg.get("end", "sum") == "head", cfg.get("sk") is not None
    R = n * n * (n * d + 1) + 2 * n * (n - 1) * d + 3                                       # the first layer
    for l in range(2, L + 1):
        all_logits = l == L and not head and not steps                                      # the last layer of Theorem 5
        R += (n * n if all_logits else n if steps else 2 * n - 1) * (n * d + 1) + 3
    return R + head

def functional_dimension(cfg, p):
    """the predicted functional dimension of a network with p parameters"""
    c, norm, LS, L, n, d = cfg.get("conn", "res"), cfg.get("norm"), sum(layer_sym(s) for s in cfg["layers"]), len(cfg["layers"]), cfg.get("n", 1), cfg["d"]
    if c == "res": return p - cob(cfg) - LS                                                 # (F3) and Theorem 2
    if c in ("hc", "mhc_static"):                                                           # Theorem 4; epsilon = 0: the reads can be rescaled
        return p - L * (n * n + 2 * n) - (cob(cfg) - (norm == 0)) - LS + dim_C(n, L) - (L + 1 if norm else 2 * L + 1) - (norm == 0)
    if c == "mhc":
        zero = n * (d + 1) * (L if n == 1 else 1) if norm == 0 else 0                       # epsilon = 0: read gates that act through a scale only
        return p - cob(cfg) - LS - redundant_connections(cfg) - zero
    if c == "dhc": return p - cob(cfg) - LS - L - 2 * n * (n - 1) - 2 * (n - 1)
    r = p - (L + 1) * cob(cfg) - LS                                                         # no skips: one change of basis for every hidden state
    if norm is None:                                                                        # and more where MLA reads the state: Appendix F
        rows = [cfg["din"]] + [s["m"] if "m" in s else s["H"] * s["dh"] for s in cfg["layers"]]
        for m, s in zip(rows, cfg["layers"]):
            if s["kind"] == "mla": r -= max(0, m - d) * max(0, d - (s["dc"] + s["dq"] + s["dR"]))
    return r
