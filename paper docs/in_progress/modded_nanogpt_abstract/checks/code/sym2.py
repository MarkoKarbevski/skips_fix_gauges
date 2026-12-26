
"""Further maps found from the kernel of the Jacobian (not in the first list of claims)."""
import numpy as np
import jax, jax.numpy as jnp
from net import ATT, PAIRED, WIDE, HALFV, MLPS

VE_SRC = {1: 3, 2: 5, 10: 6, 8: 7}   # value-embedding layer -> its source index in the final mix


def lane(p, net, idx, c):
    p[f"B{net}"] = p[f"B{net}"].at[:, idx].multiply(c)
    p[f"b{net}"] = p[f"b{net}"].at[idx].multiply(c)
    return p


def mixlane(p, k, c):
    p["BF"] = p["BF"].at[:, k].multiply(c); p["bF"] = p["bF"].at[k].multiply(c)
    p["DF"] = p["DF"].at[:, k, :].multiply(c)
    return p


def maps2(sz):
    H, w, u, G, cg = sz["H"], sz["w"], sz["u"], sz["G"], sz["cg"]
    out = []
    # (a) the stream is multiplied by c between two gains, with no read in between
    def f(p, t):  # after layer 3: c3 and the stream are multiplied by c; layer 4 undoes it
        c = jnp.exp(t[0]); p = dict(p)
        p["rm3"] = p["rm3"] * c; p["pm3"] = p["pm3"] * c
        p["Apost"] = p["Apost"] / c; p["ra4"] = p["ra4"] / c
        p = lane(p, "post", H + 6, 1 / c)      # kappa: the skip of layer 6 reads c3
        p = mixlane(p, 4, 1 / c)               # source 4 of the final mix is c3
        return p
    out.append(("stream 3->4", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["rm6"] = p["rm6"] * c; p["pm6"] = p["pm6"] * c; p["ra7"] = p["ra7"] / c
        return p
    out.append(("stream 6->7", 1, f))
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["rm8"] = p["rm8"] * c; p["pm8"] = p["pm8"] * c; p["ra9"] = p["ra9"] / c
        return p
    out.append(("stream 8->9", 1, f))
    def f(p, t):  # c9 is multiplied by c: the last-layer net reads it through AL
        c = jnp.exp(t[0]); p = dict(p)
        p["rm9"] = p["rm9"] * c; p["pm9"] = p["pm9"] * c
        p["AL"] = p["AL"] / c
        p = lane(p, "L", 2, 1 / c)
        p["BL"] = p["BL"].at[:, 5].multiply(1 / c)
        p["bL"] = p["bL"].at[5].set(p["bL"][5] / c + 10.0 * (1 / c - 1))
        p = mixlane(p, 2, 1 / c)               # source 2 of the final mix is c9
        return p
    out.append(("stream 9->10", 1, f))
    # (b) a value-embedding table and the values of its layer are multiplied by c
    for l in (1, 2, 8):
        def f(p, t, l=l):
            c = jnp.exp(t[0]); p = dict(p)
            p[f"VE{l}"] = p[f"VE{l}"] * c
            p[f"Gam{l}"] = p[f"Gam{l}"].at[cg:, :].multiply(1 / c)
            p[f"WV{l}"] = p[f"WV{l}"] * c; p[f"WO{l}"] = p[f"WO{l}"] / c
            p = mixlane(p, VE_SRC[l], 1 / c)
            return p
        out.append((f"VE scale l{l}", 1, f))
    # (c) all values of layer 10 are multiplied by c
    def f(p, t):
        c = jnp.exp(t[0]); p = dict(p)
        p["WV10"] = p["WV10"] * c; p["WO10"] = p["WO10"] / c
        for i in (0, 1, 2, 6, 7):
            p = lane(p, "L", i, c)
        return p
    out.append(("values l10", 1, f))
    # (d) mu_3 and mu_10 both multiply c0
    def f(p, t):
        p = dict(p)
        p["bL"] = p["bL"].at[3].add(10.0 * t[0])
        p["BL"] = p["BL"].at[:, 10].add(-t[0] * p["BL"][:, 8])
        p["bL"] = p["bL"].at[10].add(-t[0] * p["bL"][8])
        return p
    out.append(("c0 twice", 1, f))
    # (e) on a group that the attention of layers 1 and 8 does not read, the tables VE1 and VE8 mix with all four
    order = (1, 2, 8, 10)                       # tables, in this order; sources VE_SRC
    free = (0, 2)                               # positions of VE1 and VE8 in `order`
    for g in range(1, G, 2):
        def f(p, t, g=g):
            p = dict(p)
            bvec = jnp.stack([p["bF"][VE_SRC[l]] for l in order])           # [4]
            M = jnp.eye(4)
            Mfree = t.reshape(2, 4)
            M = M.at[free[0]].add(Mfree[0]).at[free[1]].add(Mfree[1])
            # project so that M^T b = b: correct the free rows minimally
            # (M^T b - b)_k' = sum_k Mfree[k, k'] b_free[k]; remove the component along b_free
            bf = jnp.stack([bvec[free[0]], bvec[free[1]]])                   # [2]
            corr = jnp.outer(bf, bf @ Mfree) / (bf @ bf)
            Mfree2 = Mfree - corr
            M = jnp.eye(4).at[free[0]].add(Mfree2[0]).at[free[1]].add(Mfree2[1])
            sl = slice(g * u, (g + 1) * u)
            tabs = jnp.stack([p[f"VE{l}"][:, sl] for l in order])            # [4, V, u]
            new = jnp.einsum("kj,jvu->kvu", M, tabs)
            for pos in free:
                l = order[pos]
                p[f"VE{l}"] = p[f"VE{l}"].at[:, sl].set(new[pos])
            # coefficients: weights w[k] (for this group) -> M^{-T} w ; here w = BF[:, k] + DF[:, k, g]; keep BF, change DF
            Minv = jnp.linalg.inv(M)
            ks = jnp.array([VE_SRC[l] for l in order])
            Wg = p["BF"][:, ks] + p["DF"][:, ks, g]                          # [m, 4]
            Wnew = Wg @ Minv                                                 # row vector times M^{-1}: w' = M^{-T} w
            p["DF"] = p["DF"].at[:, ks, g].set(Wnew - p["BF"][:, ks])
            return p
        out.append((f"table mix group{g}", 8, f))   # 8 parameters, 4 effective (the projection removes 4)
    return out


def maps3(sz):
    """(f) Layer 2 (paired, full value width): on each pair, the second half of the value space is multiplied
    by lam; the tables VE2 follow on the two groups concerned, and VE1 absorbs the change of the constant part
    of the final mix there."""
    H, w, u, G = sz["H"], sz["w"], sz["u"], sz["G"]
    out = []
    for j in range(H // 2):
        def f(p, t, j=j):
            lam = jnp.exp(t[0]); p = dict(p)
            K = jnp.concatenate([jnp.ones(u), lam * jnp.ones(u)])            # diagonal of K
            for i in (j, j + H // 2):
                p["WV2"] = p["WV2"].at[i].set(p["WV2"][i] * K[None, :])
                p["WO2"] = p["WO2"].at[i].set(p["WO2"][i] / K[:, None])
                g = 2 * i + 1
                sl = slice(g * u, (g + 1) * u)
                old = p["VE2"][:, sl]
                p["VE2"] = p["VE2"].at[:, sl].set(lam * old)
                # final mix on group g: sum_k b_k T_k and sum_k w_k T_k must not change.
                # b_3 T1' + b_5 lam T2 = b_3 T1 + b_5 T2  ->  T1' = T1 + (b_5/b_3)(1 - lam) T2
                b3, b5 = p["bF"][3], p["bF"][5]
                cmix = (b5 / b3) * (1 - lam)
                p["VE1"] = p["VE1"].at[:, sl].add(cmix * old)
                # weights: w_3 T1' + w_5' lam T2 = w_3 T1 + w_5 T2 -> w_5' = (w_5 - w_3 cmix) / lam, w = BF[:,k] + DF[:,k,g]
                w3 = p["BF"][:, 3] + p["DF"][:, 3, g]; w5 = p["BF"][:, 5] + p["DF"][:, 5, g]
                p["DF"] = p["DF"].at[:, 5, g].set((w5 - w3 * cmix) / lam - p["BF"][:, 5])
            return p
        out.append((f"values l2 pair{j} second half", 1, f))
    return out


def all_new(sz):
    return maps2(sz) + maps3(sz)
