
"""Maps that keep the function when eps = eps_q = 0 (and not for eps > 0): rescalings that a normalization forgets."""
import jax.numpy as jnp
from net import ATT, PAIRED, WIDE, HALFV


def _lane(p, net, idx, c):
    p[f"B{net}"] = p[f"B{net}"].at[:, idx].multiply(c)
    p[f"b{net}"] = p[f"b{net}"].at[idx].multiply(c)
    return p


def _mixlane(p, k, c):
    p["BF"] = p["BF"].at[:, k].multiply(c); p["bF"] = p["bF"].at[k].multiply(c)
    p["DF"] = p["DF"].at[:, k, :].multiply(c)
    return p


def maps_eps0(sz):
    H = sz["H"]
    out = []
    # queries and keys of one head
    for l in ATT:
        for i in range(H):
            for W in ("WQ", "WK"):
                def f(p, t, l=l, i=i, W=W):
                    p = dict(p); p[f"{W}{l}"] = p[f"{W}{l}"].at[i].multiply(jnp.exp(t[0])); return p
                out.append((f"{W} scale l{l} head{i}", 1, f))
    # the embedding
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p); p["E"] = p["E"] * c; p["ws"] = p["ws"] / c; return p
    out.append(("embedding scale", 1, f))
    # the stream after the attention sublayer of a layer (read by the MLP through N, and by rm)
    pre = {"xi0": 3 * H, "xi1": 3 * H + 1, "xi2": 3 * H + 2, "eta0": 3 * H + 3, "eta1": 3 * H + 4}
    post = {"xi4": H, "xi5": H + 1, "xi7": H + 2, "eta4": H + 3, "eta5": H + 4, "eta9": H + 5, "kap": H + 6}
    intra = {0: (["xi0"], []), 1: (["xi1", "eta1"], []), 2: (["xi2"], []), 3: ([], []), 4: ([], ["xi4", "eta4"]),
             5: ([], ["xi5", "eta5"]), 8: ([], []), 9: ([], ["eta9"])}
    for l, (pl, ql) in intra.items():
        def f(p, t, l=l, pl=pl, ql=ql):
            c = jnp.exp(t[0]); p = dict(p)
            p[f"ra{l}"] = p[f"ra{l}"] * c; p[f"rm{l}"] = p[f"rm{l}"] / c
            if l in ATT:
                p[f"WO{l}"] = p[f"WO{l}"] * c
            for nm in pl:
                p = _lane(p, "pre", pre[nm], c)
            for nm in ql:
                p = _lane(p, "post", post[nm], c)
            return p
        out.append((f"stream inside layer {l}", 1, f))
    # the stream between two layers
    for l in (0, 1, 2, 4):
        def f(p, t, l=l):
            c = jnp.exp(t[0]); p = dict(p)
            p[f"rm{l}"] = p[f"rm{l}"] * c; p[f"pm{l}"] = p[f"pm{l}"] * c; p[f"ra{l + 1}"] = p[f"ra{l + 1}"] / c
            return p
        out.append((f"stream {l}->{l + 1}", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["rm5"] = p["rm5"] * c; p["pm5"] = p["pm5"] * c; p = _lane(p, "post", post["kap"], c); p["rm6"] = p["rm6"] / c
        return p
    out.append(("stream 5->6", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["rm7"] = p["rm7"] * c; p["ra8"] = p["ra8"] / c
        p = _lane(p, "L", 1, 1 / c); p = _lane(p, "L", 4, 1 / c); p = _mixlane(p, 1, 1 / c)
        return p
    out.append(("stream 7->8", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        for i in (8, 9, 10, 11):
            p = _lane(p, "L", i, c)
        p = _lane(p, "L", 12, 1 / c)
        return p
    out.append(("stream inside layer 10", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p = _lane(p, "L", 12, c); p = _lane(p, "L", 13, c); p["AF"] = p["AF"] / c
        for k in range(10):
            p = _mixlane(p, k, c)
        return p
    out.append(("stream after layer 10", 1, f))
    return out
