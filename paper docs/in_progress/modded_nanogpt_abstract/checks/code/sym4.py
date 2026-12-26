"""What a small pool of sign rows leaves, and two kinds of maps that are symmetries of a copy only in special cases.

untold(sz, c): the pairs of channels of one group that the sign rows do not tell apart (lemma on rows with signs),
               with the sign of the product s_a s_b for every row of the two halves of the n-gram table.
stream_rotation_maps(sz, c): for each such pair that no gate separates, the rotation of the stream in its plane.
feature_scale_maps(sz, which, feats): the rescaling of one hidden feature of a net (a symmetry only for a ReLU).
"""
import numpy as np
import jax.numpy as jnp
from net import ATT, HALFV, MLPS


def _met_signs(sz, c):
    """For each table row of the bigram half and of the trigram half: the set of sign rows it meets."""
    V, Nb, Nt = sz["V"], sz["Nb"], sz["Nt"]
    beta, tau, sigb, sigt = (np.asarray(c[k]) for k in ("beta", "tau", "sigb", "sigt"))
    mb = [set() for _ in range(Nb)]; mt = [set() for _ in range(Nt)]
    for r, s in zip(beta.ravel(), sigb.ravel()):
        mb[r].add(int(s))
    if c.get("dedicated"):
        # at the second token the row depends on the token alone, the sign row on both tokens
        bf = np.asarray(c["beta_first"])
        for z in range(V):
            for zp in range(V):
                mb[bf[z]].add(int(sigb[zp, z]))
    mb[c["beta0"]].add(0)
    for r, s in zip(tau.ravel(), sigt.ravel()):
        mt[r].add(int(s))
    mt[c["tau0"]].add(0)
    return mb, mt


def untold(sz, c):
    d, u = sz["d"], sz["u"]
    Sig = np.asarray(c["Sigma"]); mb, mt = _met_signs(sz, c)
    out = []
    for a in range(d):
        for b in range(a + 1, d):
            if a // u != b // u:
                continue
            prod = Sig[:, a] * Sig[:, b]
            sb, stt, ok = [], [], True
            for met, acc in ((mb, sb), (mt, stt)):
                for rows in met:
                    vals = {prod[s] for s in rows}
                    if len(vals) > 1:
                        ok = False
                    acc.append(next(iter(vals)) if len(vals) == 1 else 0.0)
            if ok:
                out.append(dict(a=a, b=b, sig_b=np.array(sb), sig_t=np.array(stt)))
    return out


def gate_free(sz, a, b):
    """A rotation in the plane (a, b) passes the gates if the plane does not straddle the leading channels they read."""
    return ((a < sz["cs"]) == (b < sz["cs"])) and ((a < sz["cg"]) == (b < sz["cg"]))


def _rot(n, a, b, t):
    G = jnp.eye(n)
    return G.at[a, a].set(jnp.cos(t)).at[a, b].set(jnp.sin(t)).at[b, a].set(-jnp.sin(t)).at[b, b].set(jnp.cos(t))


def stream_rotation_maps(sz, c):
    H, w, u, d, cs, cg = sz["H"], sz["w"], sz["u"], sz["d"], sz["cs"], sz["cg"]
    out = []
    for pr in untold(sz, c):
        a, b = pr["a"], pr["b"]
        if not gate_free(sz, a, b):
            continue
        def f(p, t, a=a, b=b, sb=pr["sig_b"], stt=pr["sig_t"]):
            t = t[0]; G = _rot(d, a, b, t); p = dict(p)
            i0 = a // w; la, lb = a - i0 * w, b - i0 * w
            p["E"] = p["E"] @ G; p["U"] = G.T @ p["U"]
            for nm, sg in (("Tb", sb), ("Tt", stt)):
                # row r of the table turns by the angle s_a s_b t, with the product of the signs that this row meets
                rows = [p[nm][r] @ _rot(d, a, b, float(sg[r]) * t) for r in range(p[nm].shape[0])]
                p[nm] = jnp.stack(rows, 0)
            for l in (1, 2, 8, 10):
                p[f"VE{l}"] = p[f"VE{l}"] @ G
            for l in ATT:
                v = u if l in HALFV else w
                p[f"WQ{l}"] = jnp.einsum("ab,hbq->haq", G.T, p[f"WQ{l}"])
                p[f"WK{l}"] = jnp.einsum("ab,hbq->haq", G.T, p[f"WK{l}"])
                WV = jnp.einsum("ab,hbv->hav", G.T, p[f"WV{l}"])
                WO = jnp.einsum("hvd,de->hve", p[f"WO{l}"], G)
                if l in (1, 2, 8, 10) and la < v and lb < v:
                    # the values of the head that owns the plane get the rotated slice added, so they turn with it
                    K = _rot(v, la, lb, t)
                    WV = WV.at[i0].set(WV[i0] @ K); WO = WO.at[i0].set(K.T @ WO[i0])
                p[f"WV{l}"] = WV; p[f"WO{l}"] = WO
            for j in MLPS:
                p[f"C{j}"] = G.T @ p[f"C{j}"]; p[f"P{j}"] = p[f"P{j}"] @ G
            for nm in ("Apre", "Apost", "AL", "AF"):
                p[nm] = G.T @ p[nm]
            if a < cs and b < cs:
                p["ws"] = _rot(cs, a, b, t).T @ p["ws"]
            if a < cg and b < cg:
                g1 = _rot(cg, a, b, t).T
                for l in (1, 2, 8):
                    Gm = p[f"Gam{l}"]
                    p[f"Gam{l}"] = jnp.concatenate([g1 @ Gm[:cg], g1 @ Gm[cg:]], 0)
            return p
        out.append((f"stream rotation in the plane of the channels {a}, {b}", 1, f))
    return out


def feature_scale_maps(sz, which, feats):
    """which: 'F' (net nu, with its offsets), 'L' (net mu), 'post' or 'pre' (gate nets)."""
    out = []
    for j in feats:
        def f(p, t, j=j):
            cc = jnp.exp(t[0]); p = dict(p)
            p[f"A{which}"] = p[f"A{which}"].at[:, j].multiply(cc)
            p[f"B{which}"] = p[f"B{which}"].at[j, :].multiply(1 / cc)
            if which == "F":
                p["DF"] = p["DF"].at[j].multiply(1 / cc)
            return p
        out.append((f"rescaling of the feature {j} of the net {which}", 1, f))
    return out


def const_sign_channels(sz, c):
    """Channels on which all rows of the sign pool have the same sign."""
    Sig = np.asarray(c["Sigma"])
    return [int(a) for a in range(sz["d"]) if abs(Sig[:, a].sum()) == Sig.shape[0]]


def table_shift_maps(sz, c):
    """On a channel where all sign rows agree, every token reads sign * (row of the first half + row of the second
    half), so a number can be added to all rows of the first half and subtracted from all rows of the second."""
    out = []
    for a in const_sign_channels(sz, c):
        def f(p, t, a=a):
            p = dict(p)
            p["Tb"] = p["Tb"].at[:, a].add(t[0]); p["Tt"] = p["Tt"].at[:, a].add(-t[0])
            return p
        out.append((f"shift between the halves of the n-gram table on the channel {a}", 1, f))
    return out


def pool_maps(sz, c):
    """All maps that the sign pool of a copy leaves: shifts on channels with one sign, rotations on untold pairs."""
    return table_shift_maps(sz, c) + stream_rotation_maps(sz, c)
