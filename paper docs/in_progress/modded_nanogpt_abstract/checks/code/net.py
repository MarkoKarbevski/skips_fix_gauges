
"""The function family N of notes/network_spec.md, in JAX, double precision.

Row vectors; a matrix acts on the right. Layers, heads, channels, groups are 0-indexed; arrays over
positions are 0-indexed (position t of the specification is index t-1 here).
"""
import numpy as np
import jax
import jax.numpy as jnp
from jax.flatten_util import ravel_pytree

jax.config.update("jax_enable_x64", True)

ATT = (0, 1, 2, 3, 5, 8, 10)
PAIRED = (0, 2, 5)
WIDE = (3, 10)
HALFV = (1, 8)
MLPS = ("0", "1", "2", "3", "4", "5", "6", "8", "8p", "9", "10")


def sizes(name):
    S = {
        "S1": dict(H=2, w=4, u=2, cg=1, cs=2, h=9, m=3, mp=3, V=10, Nb=5, Nt=5, S=4),
        "S2": dict(H=4, w=4, u=2, cg=1, cs=2, h=17, m=3, mp=3, V=18, Nb=7, Nt=7, S=4),
        "S3": dict(H=2, w=8, u=4, cg=2, cs=3, h=17, m=4, mp=4, V=18, Nb=7, Nt=7, S=6),
        # S4: as S1 with wider coefficient and gate nets (m < d, as in the record); sB keeps their outputs of the size of S1's.
        # A first version with m = 16 > d and sB = 1 had no clear gap in its singular values (coefficients too large) and is not used.
        "S4": dict(H=2, w=4, u=2, cg=1, cs=2, h=9, m=6, mp=5, V=10, Nb=5, Nt=5, S=4, sB=(3 / 6) ** 0.5),
    }[name].copy()
    S["d"] = S["H"] * S["w"]
    S["G"] = 2 * S["H"]
    S["ws"], S["wl"] = 2, 4
    return S


def constants(sz, seed=0, eps=0.1, epsq=0.1, mlp="relu2", S_pool=None, softcap=True, dedicated=False):
    """Fixed objects that are not parameters: hash maps, sign pool, angles, scales.
    dedicated: the reserved rows of the n-gram table are read only where there is no history, and the bigram
    row of the second position depends on its token alone (as in the record's hash)."""
    rng = np.random.default_rng(seed)
    V, Nb, Nt, d, u = sz["V"], sz["Nb"], sz["Nt"], sz["d"], sz["u"]
    S = sz["S"] if S_pool is None else S_pool
    c = dict(
        beta=rng.integers(0, Nb, size=(V, V)), tau=rng.integers(0, Nt, size=(V, V, V)),
        sigb=rng.integers(0, S, size=(V, V)), sigt=rng.integers(0, S, size=(V, V, V)),
        beta0=Nb - 1, tau0=Nt - 1,
        Sigma=rng.choice(np.array([-1.0, 1.0]), size=(S, d)),
        theta=np.array([1.1 * 0.7 ** j for j in range(1, u // 2 + 1)]),
        sig_n=1.3, sig_w=0.85, eps=eps, epsq=epsq, mlp=mlp, softcap=softcap, dedicated=dedicated,
    )
    if dedicated:
        c["beta"] = rng.integers(0, Nb - 1, size=(V, V)); c["tau"] = rng.integers(0, Nt - 1, size=(V, V, V))
        c["beta_first"] = rng.integers(0, Nb - 1, size=(V,))
    return c


def init_params(sz, seed=0):
    """Generic parameters: nothing zero, no scalar at a special value."""
    rng = np.random.default_rng(1000 + seed)
    H, w, u, d, G = sz["H"], sz["w"], sz["u"], sz["d"], sz["G"]
    cg, cs, h, m, mp, V, Nb, Nt = sz["cg"], sz["cs"], sz["h"], sz["m"], sz["mp"], sz["V"], sz["Nb"], sz["Nt"]
    g = lambda *shape, s=1.0: s * rng.standard_normal(shape)
    sc = lambda lo=0.6, hi=1.4: float(rng.uniform(lo, hi))
    p = {}
    p["E"] = g(V, d); p["U"] = g(d, V, s=0.6)
    p["Tb"] = g(Nb, d); p["Tt"] = g(Nt, d)
    for l in (1, 2, 8, 10):
        p[f"VE{l}"] = g(V, d)
    p["ws"] = g(cs); p["lams"] = sc(0.5, 1.2)
    for l in ATT:
        q = w if l in WIDE else u
        v = u if l in HALFV else w
        p[f"WQ{l}"] = g(H, d, q, s=d ** -0.5 * 1.5); p[f"WK{l}"] = g(H, d, q, s=d ** -0.5 * 1.5)
        p[f"WV{l}"] = g(H, d, v, s=d ** -0.5); p[f"WO{l}"] = g(H, v, d, s=(H * v) ** -0.5)
        p[f"s0_{l}"] = sc(); p[f"s1_{l}"] = sc()
    for j in MLPS:
        p[f"C{j}"] = g(d, h, s=d ** -0.5); p[f"P{j}"] = g(h, d, s=h ** -0.5)
    for l in (0, 1, 2, 3, 4, 5, 7, 8, 9):
        p[f"ra{l}"] = sc(0.7, 1.3)
    for l in (0, 1, 2, 3, 5, 8):
        p[f"pa{l}"] = sc()
    for l in range(10):
        p[f"rm{l}"] = sc(0.7, 1.3)
    for l in (0, 1, 2, 3, 4, 5, 6, 8, 9):
        p[f"pm{l}"] = sc()
    p["lamk"] = float(rng.uniform(-0.8, 0.8))
    for l in (1, 2, 8):
        p[f"Gam{l}"] = g(2 * cg, H)
    p["Apre"] = g(d, mp, s=d ** -0.5); p["Bpre"] = g(mp, 3 * H + 5); p["bpre"] = g(3 * H + 5) + 0.3
    p["Apost"] = g(d, mp, s=d ** -0.5); p["Bpost"] = g(mp, H + 7); p["bpost"] = g(H + 7) + 0.3
    p["gam"] = sc(0.6, 1.2)
    sB = sz.get("sB", 1.0)
    p["AL"] = g(d, m, s=d ** -0.5); p["BL"] = g(m, 14, s=5.0 * sB); p["bL"] = g(14, s=5.0) + 3.0
    p["AF"] = g(d, m, s=d ** -0.5); p["BF"] = g(m, 10, s=4.0 * sB); p["bF"] = g(10, s=4.0)
    p["DF"] = g(m, 10, G, s=4.0 * sB)
    return {k: jnp.asarray(v, dtype=jnp.float64) for k, v in p.items()}


def gelu(x):
    return jax.nn.gelu(x, approximate=False)


def sig(x):
    return jax.nn.sigmoid(x)


def make_forward(sz, c, tap=None):
    """tap: a dict; when given, stream() stores in it the arguments of the GELUs of the four nets (not for jitted calls)."""
    H, w, u, d, G = sz["H"], sz["w"], sz["u"], sz["d"], sz["G"]
    cg, cs = sz["cg"], sz["cs"]
    eps, epsq = c["eps"], c["epsq"]
    theta = jnp.asarray(c["theta"])
    beta, tau, sigb, sigt = (jnp.asarray(c[k]) for k in ("beta", "tau", "sigb", "sigt"))
    Sigma = jnp.asarray(c["Sigma"])
    act = (lambda z: jnp.maximum(z, 0.0) ** 2) if c["mlp"] == "relu2" else gelu

    def N(x):
        return x / jnp.sqrt(jnp.sum(x * x, -1, keepdims=True) / d + eps)

    def Nq(y):
        return y / jnp.sqrt(jnp.sum(y * y, -1, keepdims=True) / y.shape[-1] + epsq)

    def rotate(y, phase):
        """y[..., q] times R^phase: the first u entries are rotated in pairs, the rest stay."""
        ang = phase[..., None] * theta  # [..., u/2]
        co, si = jnp.cos(ang), jnp.sin(ang)
        a, b = y[..., 0:u:2], y[..., 1:u:2]
        ra, rb = a * co - b * si, a * si + b * co
        rot = jnp.stack([ra, rb], -1).reshape(y.shape[:-1] + (u,))
        return jnp.concatenate([rot, y[..., u:]], -1)

    def attn(p, l, n, aux=None, alpha=None, a=None):
        T = n.shape[0]
        q = w if l in WIDE else u
        v_dim = u if l in HALFV else w
        s0, s1 = p[f"s0_{l}"], p[f"s1_{l}"]
        qh = Nq(s0 * jnp.einsum("td,hdq->thq", n, p[f"WQ{l}"]))
        kh = Nq(s0 * jnp.einsum("td,hdq->thq", n, p[f"WK{l}"]))
        v = s0 * jnp.einsum("td,hdv->thv", n, p[f"WV{l}"])
        if aux is not None:
            v = v + aux.reshape(T, H, w)[..., :v_dim]
        pos = jnp.arange(T, dtype=jnp.float64)
        if l not in PAIRED:
            om = sz["wl"] if l in WIDE else sz["ws"]
            sg = c["sig_w"] if l in WIDE else c["sig_n"]
            Q = rotate(qh, pos[:, None] * jnp.ones((1, H)))
            K = rotate(kh, pos[:, None] * jnp.ones((1, H)))
            if l in WIDE:  # key offset: the stationary entries of a key come from the previous token
                prev = jnp.concatenate([kh[:1, :, u:], kh[:-1, :, u:]], 0)
                keep = (jnp.arange(T) == 0)[:, None, None]
                stat = jnp.where(keep, kh[:, :, u:], prev)
                K = jnp.concatenate([K[:, :, :u], stat], -1)
            sc = sg * jnp.einsum("thq,shq->tsh", Q, K)
            tt, ss = jnp.arange(T)[:, None], jnp.arange(T)[None, :]
            mask = (ss <= tt) & (ss >= tt - om)
            sc = jnp.where(mask[:, :, None], sc, -jnp.inf)
            pi = jax.nn.softmax(sc, axis=1)
            y = jnp.einsum("tsh,shv->thv", pi, v)
        else:
            Hh = H // 2
            # sequence j: position 2t holds (t, j), position 2t+1 holds (t, j + H/2)
            ph = 2.0 * pos[:, None] + (jnp.arange(H) % 2)[None, :]  # phase of (t, i)
            Qr, Kr = rotate(qh, ph), rotate(kh, ph)
            def interleave(z):  # [T, H, x] -> [H/2, 2T, x]
                a_, b_ = z[:, :Hh], z[:, Hh:]
                return jnp.stack([a_, b_], 1).reshape(2 * T, Hh, z.shape[-1]).transpose(1, 0, 2)
            Qp, Kp, Vp = interleave(Qr), interleave(Kr), interleave(v)
            sc = c["sig_n"] * jnp.einsum("jpq,jrq->jpr", Qp, Kp)
            pp, rr = jnp.arange(2 * T)[:, None], jnp.arange(2 * T)[None, :]
            mask = (rr <= pp) & (rr >= pp - sz["ws"])
            sc = jnp.where(mask[None], sc, -jnp.inf)
            pi = jax.nn.softmax(sc, axis=2)
            yp = jnp.einsum("jpr,jrv->jpv", pi, Vp)  # [H/2, 2T, v]
            yp = yp.transpose(1, 0, 2).reshape(T, 2, Hh, v_dim)
            y = jnp.concatenate([yp[:, 0], yp[:, 1]], 1)  # [T, H, v]
        if alpha is not None:
            dot = jnp.sum(y * v, -1, keepdims=True)
            den = jnp.maximum(jnp.sum(v * v, -1, keepdims=True), 1e-8)
            y = y - jnp.tanh(alpha)[..., None] * (dot / den) * v
        if a is not None:
            y = a[..., None] * y
        cl = s1 * p[f"pa{l}"] if l != 10 else s1
        return cl * jnp.einsum("thv,hvd->td", y, p[f"WO{l}"])

    def mlp(p, j, n):
        return act(n @ p[f"C{j}"]) @ p[f"P{j}"]

    def stream(p, z):
        """All of the forward up to the final state xf; returns (xf, internals)."""
        T = z.shape[0]
        e = p["E"][z]
        gate = p["lams"] * sig(e[1:, :cs] @ p["ws"])
        x = jnp.concatenate([e[:1], e[1:] + gate[:, None] * e[:-1]], 0)
        x0 = N(x)
        zp1 = jnp.concatenate([z[:1], z[:-1]])
        zp2 = jnp.concatenate([z[:1], z[:1], z[:-2]]) if T >= 2 else z
        t = jnp.arange(T)
        bi = jnp.where(t >= 1, beta[zp1, z], c["beta0"]); sb = jnp.where(t >= 1, sigb[zp1, z], 0)
        if c["dedicated"]:
            bi = jnp.where(t == 1, jnp.asarray(c["beta_first"])[z], bi)
        ti = jnp.where(t >= 2, tau[zp2, zp1, z], c["tau0"]); st = jnp.where(t >= 2, sigt[zp2, zp1, z], 0)
        nb = p["Tb"][bi] * Sigma[sb] + p["Tt"][ti] * Sigma[st]
        ve = {l: p[f"VE{l}"][z] for l in (1, 2, 8, 10)}
        if tap is not None:
            tap["pre"] = x0 @ p["Apre"]
        gp = p["gam"] * (gelu(x0 @ p["Apre"]) @ p["Bpre"] + p["bpre"])
        al1, al3, a3 = gp[:, 0:H], gp[:, H:2 * H], gp[:, 2 * H:3 * H]
        xi0, xi1, xi2 = (gp[:, 3 * H + i][:, None] for i in range(3))
        et0, et1 = (gp[:, 3 * H + 3 + i][:, None] for i in range(2))
        def vegate(l, x):
            gin = jnp.concatenate([N(x)[:, :cg], ve[l][:, :cg]], -1)
            g = 2.0 * sig(gin @ p[f"Gam{l}"])  # [T, H]
            return (g[:, :, None] * ve[l].reshape(T, H, w)).reshape(T, d)
        x = x0 + et0 * nb
        c0 = x
        # layer 0
        x = p["ra0"] * x + attn(p, 0, N(x)) + xi0 * x0
        x = p["rm0"] * x + p["pm0"] * mlp(p, "0", N(x))
        # layer 1
        x = p["ra1"] * x + attn(p, 1, N(x), aux=vegate(1, x), alpha=al1) + xi1 * x0 + et1 * nb
        x = p["rm1"] * x + p["pm1"] * mlp(p, "1", N(x))
        # layer 2
        x = p["ra2"] * x + attn(p, 2, N(x), aux=vegate(2, x)) + xi2 * x0
        x = p["rm2"] * x + p["pm2"] * mlp(p, "2", N(x))
        # layer 3
        x = p["ra3"] * x + attn(p, 3, N(x), alpha=al3, a=a3)
        x = p["rm3"] * x + p["pm3"] * mlp(p, "3", N(x))
        c3 = x
        # layer 4
        if tap is not None:
            tap["post"] = x @ p["Apost"]; tap["c3"] = x
        gq = p["gam"] * (gelu(x @ p["Apost"]) @ p["Bpost"] + p["bpost"])
        a10 = gq[:, 0:H]
        xi4, xi5, xi7 = (gq[:, H + i][:, None] for i in range(3))
        et4, et5, et9 = (gq[:, H + 3 + i][:, None] for i in range(3))
        kap = gq[:, H + 6][:, None]
        x = p["ra4"] * x + xi4 * x0 + et4 * nb
        x = p["rm4"] * x + p["pm4"] * mlp(p, "4", N(x))
        # layer 5
        x = p["ra5"] * x + attn(p, 5, N(x)) + xi5 * x0 + et5 * nb
        x = p["rm5"] * x + p["pm5"] * mlp(p, "5", N(x))
        # layer 6
        x = x + sig(p["lamk"]) * kap * c3
        x = p["rm6"] * x + p["pm6"] * mlp(p, "6", N(x))
        # layer 7
        x = p["ra7"] * x + xi7 * x0
        x = p["rm7"] * x
        c7 = x
        # layer 8
        x = p["ra8"] * x + attn(p, 8, N(x), aux=vegate(8, x))
        n8 = N(x)
        x = p["rm8"] * x + p["pm8"] * (mlp(p, "8", n8) + mlp(p, "8p", n8))
        # layer 9
        x = p["ra9"] * x + et9 * nb
        x = p["rm9"] * x + p["pm9"] * mlp(p, "9", N(x))
        # layer 10
        c9 = x
        if tap is not None:
            tap["mu"] = x @ p["AL"]; tap["c9"] = x
        mu = 0.1 * (gelu(x @ p["AL"]) @ p["BL"] + p["bL"])  # [T, 14]
        M = lambda i: mu[:, i][:, None]
        mi = jnp.concatenate([jnp.repeat(M(6), H // 2, 1), jnp.repeat(M(7), H // 2, 1)], 1)  # [T, H]
        aux = (mi[:, :, None] * ve[10].reshape(T, H, w)).reshape(T, d) + M(0) * c0 + M(1) * c7 + M(2) * x
        x1 = (1.0 + M(5)) * x + M(3) * c0 + M(4) * c7
        x2 = M(8) * x1 + M(9) * attn(p, 10, N(c7), aux=aux, a=a10) + M(10) * c0 + M(11) * nb
        n10 = N(x2)
        x = M(12) * x2 + M(13) * mlp(p, "10", n10)
        # final mix
        src = [c0, c7, c9, ve[1], c3, ve[2], ve[10], ve[8], n10, N(c7)]
        if tap is not None:
            tap["nu"] = x @ p["AF"]; tap["x10"] = x
        hF = gelu(x @ p["AF"])
        nu = 0.1 * (hF @ p["BF"] + p["bF"])  # [T, 10]
        dl = 0.1 * jnp.einsum("tm,mkg->tkg", hF, p["DF"])  # [T, 10, G]
        coef = jnp.repeat(nu[:, :, None] + dl, u, axis=2)  # [T, 10, d]
        xf = x
        for k in range(10):
            xf = xf + coef[:, k, :] * src[k]
        return xf

    def logits(p, z):
        lg = N(stream(p, z)) @ p["U"]
        return 23.0 * sig((lg + 5.0) / 7.5) if c["softcap"] else lg

    def F(p, z):
        return jax.nn.softmax(logits(p, z), -1)

    def logF(p, z):
        return jax.nn.log_softmax(logits(p, z), -1)

    return dict(F=F, logF=logF, logits=logits, stream=stream, N=N, Nq=Nq, rotate=rotate, attn=attn)


def layout(p):
    """name -> (start, stop, shape) in the flat vector of ravel_pytree (keys sorted)."""
    out, s = {}, 0
    for k in sorted(p.keys()):
        n = int(np.prod(p[k].shape)) if p[k].shape else 1
        out[k] = (s, s + n, tuple(p[k].shape))
        s += n
    return out, s


def calibrate(sz, c, p, Z, nmax=48):
    """Rescale Apost, AL and AF, in this order, so that the arguments of the GELUs of the post gate net, of the net
    mu and of the net nu have unit mean square on the sequences Z[:nmax]. The three nets read the stream without a
    normalization; without this step the stream of a random copy grows through layer 10 and the GELUs act as ReLUs."""
    p = dict(p); info = {}
    for key, name in (("post", "Apost"), ("mu", "AL"), ("nu", "AF")):
        tap = {}; fw = make_forward(sz, c, tap=tap); vals = []
        for z in Z[:nmax]:
            fw["stream"](p, jnp.asarray(z)); vals.append(np.asarray(tap[key]))
        rms = float(np.sqrt(np.mean(np.concatenate(vals, 0) ** 2)))
        p[name] = p[name] / rms; info[name] = rms
    tap = {}; fw = make_forward(sz, c, tap=tap); st = {k: [] for k in ("c3", "c9", "x10", "post", "mu", "nu")}
    for z in Z[:nmax]:
        xf = fw["stream"](p, jnp.asarray(z))
        for k in st:
            st[k].append(np.asarray(tap[k]))
    info["rms"] = {k: float(np.sqrt(np.mean(np.concatenate(v, 0) ** 2))) for k, v in st.items()}
    info["min_moderate"] = {k: int((np.abs(np.concatenate(st[k], 0)) < 8).sum(0).min()) for k in ("post", "mu", "nu")}
    return p, info
