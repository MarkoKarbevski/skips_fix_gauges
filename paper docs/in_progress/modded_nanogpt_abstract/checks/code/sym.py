
"""The maps of notes/claims_nullity.md (Claim 1) as finite maps p -> p'(tau), with tau = 0 the identity."""
import numpy as np
import jax
import jax.numpy as jnp
from jax.flatten_util import ravel_pytree
from jax.scipy.linalg import expm
from net import ATT, PAIRED, WIDE, HALFV, MLPS


def rots(phi):
    """blockdiag(rot(phi_1), ..., rot(phi_k)), rot = [[cos, sin], [-sin, cos]]."""
    k = phi.shape[0]
    co, si = jnp.cos(phi), jnp.sin(phi)
    M = jnp.zeros((2 * k, 2 * k))
    idx = jnp.arange(k)
    M = M.at[2 * idx, 2 * idx].set(co).at[2 * idx, 2 * idx + 1].set(si)
    M = M.at[2 * idx + 1, 2 * idx].set(-si).at[2 * idx + 1, 2 * idx + 1].set(co)
    return M


def skew(v, n):
    iu = jnp.triu_indices(n, 1)
    S = jnp.zeros((n, n)).at[iu].set(v)
    return S - S.T


def blockdiag(A, B):
    n, m = A.shape[0], B.shape[0]
    return jnp.zeros((n + m, n + m)).at[:n, :n].set(A).at[n:, n:].set(B)


def maps(sz):
    """List of (name, dim, f) with f(p, tau) -> p'."""
    H, w, u, G, h, m = sz["H"], sz["w"], sz["u"], sz["G"], sz["h"], sz["m"]
    out = []

    # ---- QK
    for l in (1, 8):
        for i in range(H):
            def f(p, t, l=l, i=i):
                O = rots(t); p = dict(p)
                p[f"WQ{l}"] = p[f"WQ{l}"].at[i].set(p[f"WQ{l}"][i] @ O)
                p[f"WK{l}"] = p[f"WK{l}"].at[i].set(p[f"WK{l}"][i] @ O)
                return p
            out.append((f"QK l{l} head{i}", u // 2, f))
    for l in (3, 10):
        for i in range(H):
            def f(p, t, l=l, i=i):
                O = blockdiag(rots(t[: u // 2]), expm(skew(t[u // 2:], u))); p = dict(p)
                p[f"WQ{l}"] = p[f"WQ{l}"].at[i].set(p[f"WQ{l}"][i] @ O)
                p[f"WK{l}"] = p[f"WK{l}"].at[i].set(p[f"WK{l}"][i] @ O)
                return p
            out.append((f"QK l{l} head{i}", u // 2 + u * (u - 1) // 2, f))
    for l in (0, 2, 5):
        for j in range(H // 2):
            def f(p, t, l=l, j=j):
                O = rots(t); p = dict(p)
                for i in (j, j + H // 2):
                    p[f"WQ{l}"] = p[f"WQ{l}"].at[i].set(p[f"WQ{l}"][i] @ O)
                    p[f"WK{l}"] = p[f"WK{l}"].at[i].set(p[f"WK{l}"][i] @ O)
                return p
            out.append((f"QK l{l} pair{j}", u // 2, f))

    # ---- VO
    for l in (0, 5):
        for j in range(H // 2):
            def f(p, t, l=l, j=j):
                K = jnp.eye(w) + t.reshape(w, w); Ki = jnp.linalg.inv(K); p = dict(p)
                for i in (j, j + H // 2):
                    p[f"WV{l}"] = p[f"WV{l}"].at[i].set(p[f"WV{l}"][i] @ K)
                    p[f"WO{l}"] = p[f"WO{l}"].at[i].set(Ki @ p[f"WO{l}"][i])
                return p
            out.append((f"VO l{l} pair{j}", w * w, f))
    for i in range(H):
        def f(p, t, i=i):
            M = jnp.exp(t[0]) * expm(skew(t[1:], w)); p = dict(p)
            p["WV3"] = p["WV3"].at[i].set(p["WV3"][i] @ M)
            p["WO3"] = p["WO3"].at[i].set(jnp.linalg.inv(M) @ p["WO3"][i])
            return p
        out.append((f"VO l3 head{i}", 1 + w * (w - 1) // 2, f))

    # ---- MLP units
    for j in MLPS:
        def f(p, t, j=j):
            lam = jnp.exp(t); p = dict(p)
            p[f"C{j}"] = p[f"C{j}"] * lam[None, :]
            p[f"P{j}"] = p[f"P{j}"] * (lam ** -2)[:, None]
            return p
        out.append((f"MLP units {j}", h, f))

    # ---- final mix
    for k in range(10):
        def f(p, t, k=k):
            p = dict(p)
            p["BF"] = p["BF"].at[:, k].add(t)
            p["DF"] = p["DF"].at[:, k, :].add(-t[:, None])
            return p
        out.append((f"mix source{k}", m, f))

    # ---- gains
    def lane(p, net, idx, c):
        p[f"B{net}"] = p[f"B{net}"].at[:, idx].multiply(c)
        p[f"b{net}"] = p[f"b{net}"].at[idx].multiply(c)
        return p
    for l in ATT:
        def f(p, t, l=l):
            c = jnp.exp(t[0]); p = dict(p)
            p[f"s0_{l}"] = p[f"s0_{l}"] * c
            for W in ("WQ", "WK", "WV"):
                p[f"{W}{l}"] = p[f"{W}{l}"] / c
            return p
        out.append((f"gain1 s0 l{l}", 1, f))
        def f(p, t, l=l):
            c = jnp.exp(t[0]); p = dict(p)
            p[f"s1_{l}"] = p[f"s1_{l}"] * c; p[f"WO{l}"] = p[f"WO{l}"] / c
            return p
        out.append((f"gain2 s1 l{l}", 1, f))
    for l in (0, 1, 2, 3, 5, 8):
        def f(p, t, l=l):
            c = jnp.exp(t[0]); p = dict(p)
            p[f"pa{l}"] = p[f"pa{l}"] * c; p[f"WO{l}"] = p[f"WO{l}"] / c
            return p
        out.append((f"gain3 pa l{l}", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p = lane(p, "L", 9, c); p["WO10"] = p["WO10"] / c
        return p
    out.append(("gain4 mu9", 1, f))
    for l in (0, 1, 2, 3, 4, 5, 6, 8, 9):
        def f(p, t, l=l):
            c = jnp.exp(t[0]); p = dict(p)
            p[f"pm{l}"] = p[f"pm{l}"] * c; p[f"P{l}"] = p[f"P{l}"] / c
            if l == 8:
                p["P8p"] = p["P8p"] / c
            return p
        out.append((f"gain5 pm l{l}", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p = lane(p, "L", 13, c); p["P10"] = p["P10"] / c
        return p
    out.append(("gain6 mu13", 1, f))
    for i in range(H):
        def f(p, t, i=i):
            c = jnp.exp(t[0]); p = dict(p)
            p = lane(p, "pre", 2 * H + i, c); p["WO3"] = p["WO3"].at[i].multiply(1 / c)
            return p
        out.append((f"gain7 a3 head{i}", 1, f))
        def f(p, t, i=i):
            c = jnp.exp(t[0]); p = dict(p)
            p = lane(p, "post", i, c); p["WO10"] = p["WO10"].at[i].multiply(1 / c)
            return p
        out.append((f"gain7 a10 head{i}", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["gam"] = p["gam"] * c
        for k in ("Bpre", "bpre", "Bpost", "bpost"):
            p[k] = p[k] / c
        return p
    out.append(("gain8 gamma", 1, f))
    def f(p, t):
        p = dict(p); new = p["lamk"] + t[0]
        ratio = jax.nn.sigmoid(p["lamk"]) / jax.nn.sigmoid(new)
        p["lamk"] = new; p = lane(p, "post", H + 6, ratio)
        return p
    out.append(("gain9 skip", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["rm7"] = p["rm7"] * c; p["ra7"] = p["ra7"] / c; p = lane(p, "post", H + 2, 1 / c)
        return p
    out.append(("gain10 layer7", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p = lane(p, "L", 8, c); p = lane(p, "L", 3, 1 / c); p = lane(p, "L", 4, 1 / c)
        p["BL"] = p["BL"].at[:, 5].multiply(1 / c)
        p["bL"] = p["bL"].at[5].set(p["bL"][5] / c + 10.0 * (1 / c - 1))
        return p
    out.append(("gain11 mu8", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["Tb"] = p["Tb"] / c; p["Tt"] = p["Tt"] / c
        for idx in (3 * H + 3, 3 * H + 4):
            p = lane(p, "pre", idx, c)
        for idx in (H + 3, H + 4, H + 5):
            p = lane(p, "post", idx, c)
        p = lane(p, "L", 11, c)
        return p
    out.append(("gain12 ngram table", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["VE10"] = p["VE10"] / c
        p = lane(p, "L", 6, c); p = lane(p, "L", 7, c); p = lane(p, "F", 6, c)
        p["DF"] = p["DF"].at[:, 6, :].multiply(c)
        return p
    out.append(("gain13 VE10", 1, f))
    return out


def tangents(p, maplist):
    """Tangent directions at p of all maps, as columns of a [Params, D] matrix; and the group of each column."""
    flat, unravel = ravel_pytree(p)
    cols, owner = [], []
    for name, dim, f in maplist:
        g = lambda t: ravel_pytree(f(p, t))[0]
        Jt = jax.jacfwd(g)(jnp.zeros(dim))
        cols.append(np.asarray(Jt)); owner += [name] * dim
    return np.concatenate(cols, 1), owner
