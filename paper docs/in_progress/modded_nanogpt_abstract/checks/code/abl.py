
"""A plain pre-RMSNorm transformer with one switch per mechanism of the record model.

Base: tokens -> E; L layers, each  x <- x + Attn(N(x)),  x <- x + Mlp(N(x));  output softmax(N(x) U).
Causal attention with H heads of width w = d/H, no positional signal, no biases, GELU MLP, eps > 0.
Row vectors; double precision.
"""
import numpy as np
import jax
import jax.numpy as jnp

jax.config.update("jax_enable_x64", True)

BASE = dict(d=8, H=2, h=9, V=10, L=2, eps=0.1, Nb=7,
            softcap=False,      # cap(z) = 23 sig((z + 5) / 7.5) on the logits
            qknorm=None,        # None, or eps_q >= 0: queries and keys are normalized, scores times 1.3
            rotary=None,        # None, "full" (all w entries rotate) or "half" (the first w/2)
            paired=False,       # heads i and i + H/2 share one sequence of length 2T
            xsa=False,          # y <- y - tanh(alpha_i) (y.v / |v|^2) v, v the token's own value
            act="gelu",         # or "relu2"
            signed=None,        # None, or S: a hashed bigram row times a row of a +-1 pool of S rows is added to the stream
            groupmix=False,     # xf = x + sum_k diag_g(c[k, g]) src_k, groups of w/2 channels, two sources
            gate=None,          # None, or (c, k): x_t = e_t + (sum_j lam_j sig(e_t[:c] . Wg[:, j])) e_{t-1}
            ve=False,           # a table VE[z] is added to the values of the last layer, head i reads its channels
            ve_stream=False,    # mu * c0 is added to the values of the last layer, head i reads its channels
            gains=False)        # x <- ra x + pa Attn,  x <- rm x + pm Mlp


def gelu(x):
    return jax.nn.gelu(x, approximate=False)


def make(cfg=None, hash_seed=0):
    c = dict(BASE); c.update(cfg or {})
    d, H, h, V, L, eps = c["d"], c["H"], c["h"], c["V"], c["L"], c["eps"]
    w = d // H; u = w // 2; G = 2 * H
    nrot = {None: 0, "full": w, "half": u}[c["rotary"]]
    theta = jnp.asarray([1.1 * 0.7 ** j for j in range(1, nrot // 2 + 1)])
    rng = np.random.default_rng(hash_seed)
    if c["signed"]:
        beta = jnp.asarray(rng.integers(0, c["Nb"] - 1, size=(V, V)))
        sigb = jnp.asarray(rng.integers(0, c["signed"], size=(V, V)))
        Sigma_np = rng.choice(np.array([-1.0, 1.0]), size=(c["signed"], d)); Sigma = jnp.asarray(Sigma_np)
    act = gelu if c["act"] == "gelu" else (lambda z: jnp.maximum(z, 0.0) ** 2)

    def N(x):
        return x / jnp.sqrt(jnp.sum(x * x, -1, keepdims=True) / d + eps)

    def Nq(y):
        return y / jnp.sqrt(jnp.sum(y * y, -1, keepdims=True) / w + c["qknorm"])

    def rotate(y, phase):
        if nrot == 0:
            return y
        ang = phase[..., None] * theta
        co, si = jnp.cos(ang), jnp.sin(ang)
        a, b = y[..., 0:nrot:2], y[..., 1:nrot:2]
        rot = jnp.stack([a * co - b * si, a * si + b * co], -1).reshape(y.shape[:-1] + (nrot,))
        return jnp.concatenate([rot, y[..., nrot:]], -1)

    def init(seed=0):
        r = np.random.default_rng(1000 + seed)
        g = lambda *shape, s=1.0: s * r.standard_normal(shape)
        p = dict(E=g(V, d), U=g(d, V, s=0.6))
        for l in range(L):
            p[f"WQ{l}"] = g(H, d, w, s=d ** -0.5 * 1.5); p[f"WK{l}"] = g(H, d, w, s=d ** -0.5 * 1.5)
            p[f"WV{l}"] = g(H, d, w, s=d ** -0.5); p[f"WO{l}"] = g(H, w, d, s=d ** -0.5)
            p[f"C{l}"] = g(d, h, s=d ** -0.5); p[f"P{l}"] = g(h, d, s=h ** -0.5)
            if c["xsa"]:
                p[f"al{l}"] = g(H)
            if c["gains"]:
                for nm in ("ra", "pa", "rm", "pm"):
                    p[f"{nm}{l}"] = np.asarray(r.uniform(0.6, 1.4))
        if c["signed"]:
            p["Tb"] = g(c["Nb"], d)
        if c["groupmix"]:
            p["cm"] = g(2, G)
        if c["gate"]:
            cc, k = c["gate"]; p["Wg"] = g(cc, k); p["lam"] = g(k)
        if c["ve"]:
            p["VE"] = g(V, d)
        if c["ve_stream"]:
            p["mu"] = np.asarray(r.uniform(0.6, 1.4))
        return {k_: jnp.asarray(v_, dtype=jnp.float64) for k_, v_ in p.items()}

    def attn(p, l, n, z, c0):
        T = n.shape[0]
        q = jnp.einsum("td,hdq->thq", n, p[f"WQ{l}"]); k = jnp.einsum("td,hdq->thq", n, p[f"WK{l}"])
        if c["qknorm"] is not None:
            q, k, scale = Nq(q), Nq(k), 1.3
        else:
            scale = w ** -0.5
        v = jnp.einsum("td,hdv->thv", n, p[f"WV{l}"])
        if l == L - 1 and c["ve"]:
            v = v + p["VE"][z].reshape(T, H, w)
        if l == L - 1 and c["ve_stream"]:
            v = v + p["mu"] * c0.reshape(T, H, w)
        pos = jnp.arange(T, dtype=jnp.float64)
        if not c["paired"]:
            ph = pos[:, None] * jnp.ones((1, H))
            Q, K = rotate(q, ph), rotate(k, ph)
            sc = scale * jnp.einsum("thq,shq->tsh", Q, K)
            mask = (jnp.arange(T)[None, :] <= jnp.arange(T)[:, None])
            sc = jnp.where(mask[:, :, None], sc, -jnp.inf)
            y = jnp.einsum("tsh,shv->thv", jax.nn.softmax(sc, axis=1), v)
        else:
            Hh = H // 2
            ph = 2.0 * pos[:, None] + (jnp.arange(H) % 2)[None, :]
            Q, K = rotate(q, ph), rotate(k, ph)
            def inter(a):
                return jnp.stack([a[:, :Hh], a[:, Hh:]], 1).reshape(2 * T, Hh, a.shape[-1]).transpose(1, 0, 2)
            Qp, Kp, Vp = inter(Q), inter(K), inter(v)
            sc = scale * jnp.einsum("jpq,jrq->jpr", Qp, Kp)
            mask = (jnp.arange(2 * T)[None, :] <= jnp.arange(2 * T)[:, None])
            sc = jnp.where(mask[None], sc, -jnp.inf)
            yp = jnp.einsum("jpr,jrv->jpv", jax.nn.softmax(sc, axis=2), Vp)
            yp = yp.transpose(1, 0, 2).reshape(T, 2, Hh, w)
            y = jnp.concatenate([yp[:, 0], yp[:, 1]], 1)
        if c["xsa"]:
            dot = jnp.sum(y * v, -1, keepdims=True); den = jnp.sum(v * v, -1, keepdims=True)
            y = y - jnp.tanh(p[f"al{l}"])[None, :, None] * (dot / den) * v
        return jnp.einsum("thv,hvd->td", y, p[f"WO{l}"])

    def f(p, z):
        """log-probabilities [T, V]"""
        T = z.shape[0]
        e = p["E"][z]; x = e
        if c["gate"]:
            cc, k = c["gate"]
            gt = jax.nn.sigmoid(e[1:, :cc] @ p["Wg"]) @ p["lam"]
            x = jnp.concatenate([e[:1], e[1:] + gt[:, None] * e[:-1]], 0)
        if c["signed"]:
            zp = jnp.concatenate([z[:1], z[:-1]]); t = jnp.arange(T)
            bi = jnp.where(t >= 1, beta[zp, z], c["Nb"] - 1); sb = jnp.where(t >= 1, sigb[zp, z], 0)
            x = x + p["Tb"][bi] * Sigma[sb]
        c0 = x
        for l in range(L):
            a = attn(p, l, N(x), z, c0)
            x = p[f"ra{l}"] * x + p[f"pa{l}"] * a if c["gains"] else x + a
            mm = act(N(x) @ p[f"C{l}"]) @ p[f"P{l}"]
            x = p[f"rm{l}"] * x + p[f"pm{l}"] * mm if c["gains"] else x + mm
            if l == 0:
                c1 = x
        if c["groupmix"]:
            x = x + jnp.repeat(p["cm"][0], u)[None, :] * c0 + jnp.repeat(p["cm"][1], u)[None, :] * c1
        lg = N(x) @ p["U"]
        if c["softcap"]:
            lg = 23.0 * jax.nn.sigmoid((lg + 5.0) / 7.5)
        return jax.nn.log_softmax(lg, -1)

    info = dict(c=c, w=w, u=u, G=G, Sigma=Sigma_np if c["signed"] else None)
    return init, f, info


def predict(cfg=None, info=None):
    """Dimension of the symmetries that the paper's lemmas give, by kind (parameters in general position)."""
    c = dict(BASE); c.update(cfg or {})
    d, H, h, V, L = c["d"], c["H"], c["h"], c["V"], c["L"]
    w = d // H; u = w // 2; G = 2 * H
    o = lambda n: n * (n - 1) // 2
    out = {}
    # the stream
    st = o(d)
    if c["groupmix"]:
        st = G * o(u)
    if c["gate"]:
        cc, k = c["gate"]
        st = o(cc) + o(d - cc) if k >= cc else o(d) - (d - cc)
    if c["ve_stream"]:
        st = H * o(w)
    if c["signed"]:
        S = info["Sigma"]; cls = {}
        for a in range(d):
            col = S[:, a] * S[0, a]
            cls[tuple(col)] = cls.get(tuple(col), 0) + 1
        st = sum(o(n) for n in cls.values())
        # a row can be moved between the embedding and the table on the channels whose sign is the same in all pool rows
        out["shift_ET"] = int((np.abs(S.sum(0)) == S.shape[0]).sum())
    out["stream"] = st
    # queries and keys
    nrot = {None: 0, "full": w, "half": u}[c["rotary"]]
    if c["qknorm"] is None:
        qk = nrot + (w - nrot) ** 2
    else:
        qk = nrot // 2 + o(w - nrot) + (2 if c["qknorm"] == 0 else 0)
    units = H // 2 if c["paired"] else H
    out["QK"] = qk * units * L
    vo = o(w) + 1 if c["xsa"] else w * w
    out["VO"] = vo * units * L
    if c["ve_stream"]:
        out["VO"] = vo * units * (L - 1) + 1
    out["shift"] = 0 if c["softcap"] else d
    out["units"] = h * L if c["act"] == "relu2" else 0
    out["gains"] = 2 * L if c["gains"] else 0
    out.setdefault("shift_ET", 0)
    out["total"] = sum(out.values())
    return out
