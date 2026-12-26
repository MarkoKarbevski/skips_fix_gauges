
"""The reductions of Appendix E and the networks with fixed weights of Corollary 9, for the networks of networks.py. Every
function changes the weights that it is given and returns them; the function of the network stays the same."""
import numpy as np
from jax import tree_util as tu

def npy(P):
    return tu.tree_map(lambda v: np.array(v, dtype=float), P)

def frame(P, cfg):
    """one change of basis for the whole network, read off the first d columns of D"""
    d = cfg["d"]; W1 = P["D"][:, :d]
    orth = cfg.get("norm") is not None or cfg.get("conn") == "mhc"
    G = np.linalg.qr(W1)[0] if orth else W1
    Gi = G.T if orth else np.linalg.inv(G)
    P["E"] = P["E"] @ G; P["D"] = Gi @ P["D"]
    for p, s in zip(P["layers"], cfg["layers"]):
        for k in ("C", "G", "V", "S", "P", "Y", "Q", "K"):
            if k in p and not (s["kind"] == "mla" and k in ("K", "V")):
                p[k] = Gi @ p[k]
        if s["kind"] == "mla" and "S" not in p:                      # no query compression: U and X read the hidden state
            p["U"], p["X"] = Gi @ p["U"], Gi @ p["X"]
        for k in ("A", "O"):
            if k in p: p[k] = p[k] @ G
    if cfg.get("conn") == "mhc":
        n = cfg["n"]; B = np.kron(np.eye(n), Gi)
        for q in P["conn"] + ([P["head"]] if "head" in P else []):
            for k in ("fr", "fa", "fb", "f"):
                if k in q: q[k] = np.tensordot(B, q[k], axes=(1, 0))
    return P

def commute(y):
    """the matrix m that commutes with the rotations and takes the row y to (1, 0, 1, 0, ...)"""
    r = len(y); m = np.zeros((r, r))
    for j in range(0, r, 2):
        a, b = y[j], y[j + 1]; m[j:j + 2, j:j + 2] = np.array([[a, -b], [b, a]]) / (a * a + b * b)
    return m

def inside(P, cfg):
    for p, s in zip(P["layers"], cfg["layers"]):
        if s["kind"] in ("swiglu", "geglu"):
            lam = p["V"][0].copy(); p["V"] = p["V"] / lam; p["A"] = lam[:, None] * p["A"]
        if s["kind"] == "mha":
            for i in range(s["H"]):
                dh = s["dh"]
                if s.get("rope"):
                    m = commute(p["Q"][i][0]); p["Q"][i] = p["Q"][i] @ m; p["K"][i] = p["K"][i] @ np.linalg.inv(m).T
                else:
                    B = p["Q"][i][:dh].copy(); p["Q"][i] = p["Q"][i] @ np.linalg.inv(B); p["K"][i] = p["K"][i] @ B.T
                B = p["V"][i][:dh].copy(); p["V"][i] = p["V"][i] @ np.linalg.inv(B); p["O"][i] = B @ p["O"][i]
        if s["kind"] == "mla":
            if "gq" in p:
                p["U"] = p["gq"][None, :, None] * p["U"]; p["X"] = p["gq"][None, :, None] * p["X"]; p["gq"] = np.ones_like(p["gq"])
            if "gk" in p:
                p["K"] = p["gk"][None, :, None] * p["K"]; p["V"] = p["gk"][None, :, None] * p["V"]; p["gk"] = np.ones_like(p["gk"])
            for down, ups in (("S", ("U", "X")), ("P", ("K", "V"))):
                if down not in p: continue
                r = p[down].shape[1]; B = p[down][:r]
                if s.get("latent") is None: a, ai = np.linalg.inv(B), B
                else: a = np.linalg.qr(B.T)[0]; ai = a.T              # B a = R^T, lower triangular
                p[down] = p[down] @ a
                for u in ups: p[u] = ai @ p[u]
            m = commute(p["Y"][0]); p["Y"] = p["Y"] @ m; p["X"] = p["X"] @ np.linalg.inv(m).T
            for i in range(s["H"]):
                B = p["U"][i][: s["dh"]].copy(); p["U"][i] = p["U"][i] @ np.linalg.inv(B); p["K"][i] = p["K"][i] @ B.T
                B = p["V"][i][: s["dh"]].copy(); p["V"][i] = p["V"][i] @ np.linalg.inv(B); p["O"][i] = B @ p["O"][i]
    return P

def center(a):
    """the logits with the last row and the last column zero, for the doubly stochastic matrix"""
    return a - a[..., -1:, :] - a[..., :, -1:] + a[..., -1:, -1:]

def last_row(a):
    """the logits with the last row zero, for finitely many Sinkhorn steps (the last axis: networks.py stores the transposes)"""
    return a - a[..., :, -1:]

def connections(P, cfg):
    """mHC: the scales, the logits, the first layer and, for the network of Theorem 5, the last layer"""
    n, d, L = cfg["n"], cfg["d"], len(cfg["layers"]); g = center if cfg.get("sk") is None else last_row
    for l, q in enumerate(P["conn"]):
        for f, a in (("fr", "ar"), ("fa", "aa"), ("fb", "ab")):
            if a in q: q[f] = q[f] * q[a]; q[a] = np.array(1.0)
        q["fr"], q["br"] = g(q["fr"]), g(q["br"])
        if l == 0:
            for f in ("fa", "fb"):
                b = q[f].reshape(n, d, n).sum(0); q[f] = np.zeros_like(q[f]); q[f][:d] = b
        if l == 0 or (l == L - 1 and cfg.get("end", "sum") == "sum" and cfg.get("sk") is None):
            q["fr"], q["br"] = 0 * q["fr"], 0 * q["br"]
    if "head" in P and "al" in P["head"]:
        P["head"]["f"] = P["head"]["f"] * P["head"]["al"]; P["head"]["al"] = np.array(1.0)
    return P

def telescope(P, cfg):
    """static HC with invertible mixing -> identity mixing; only one number moves into E"""
    n, L = cfg["n"], len(cfg["layers"]); one = np.ones(n)
    Lam = [None] * (L + 1); Lam[L] = np.eye(n)
    for l in range(L, 0, -1): Lam[l - 1] = P["conn"][l - 1]["A"] @ Lam[l]
    v = one @ Lam[0]; c = v @ one / n
    # M invertible with v M = c 1 and M 1^T = 1^T: act as the identity on the kernel of the sum
    w = v / c                                                       # w 1^T = n = 1 1^T
    Mx = np.eye(n) + np.outer(one, one - w) / n                     # w M = w + (w 1^T/n)(1 - w) = 1,  M 1^T = 1^T
    Mi = np.linalg.inv(Mx)
    for l in range(1, L + 1):
        q = P["conn"][l - 1]
        q["a"] = Mi @ np.linalg.solve(Lam[l - 1], q["a"]); q["b"] = q["b"] @ Lam[l] @ Mx; q["A"] = np.eye(n)
    P["E"] = c * P["E"]
    return P

def static_normal_form(P, cfg):
    """static HC with identity mixing -> zeros and ones in a_k and b_j. The connection matrix C_kj = a_k b_j is computed, its
    columns 1..m-1 are scaled to C_{L+1,j} = 1 and it is factored again with b_j = e_j for j < m, m = min(n, (L+2)//2)."""
    n, L = cfg["n"], len(cfg["layers"]); m = min(n, (L + 2) // 2)
    a = [None] + [q["a"] for q in P["conn"]] + [np.ones(n)]; b = [np.ones(n)] + [q["b"] for q in P["conn"]]
    C = np.full((L + 2, L + 1), np.nan)
    for k in range(1, L + 2):
        for j in range(k): C[k, j] = a[k] @ b[j]
    def write(j, s):                                                 # o_j -> s o_j
        for key in ("A", "O"):
            if key in P["layers"][j - 1]: P["layers"][j - 1][key] = s * P["layers"][j - 1][key]
    def read(k, s):
        p, kind = P["layers"][k - 1], cfg["layers"][k - 1]["kind"]
        for key in ("C", "G", "V", "S", "P", "Y", "Q", "K"):
            if key in p and not (kind == "mla" and key in ("K", "V")): p[key] = s * p[key]
    A, B = {}, {}
    for j in range(1, m):
        s = C[L + 1, j]; C[j + 1:, j] /= s; write(j, s); B[j] = np.eye(n)[j - 1]
    for k in range(1, L + 1):
        c = min(k, m); v = np.zeros(n); v[:c - 1] = C[k, 1:c]; v[c - 1] = C[k, 0] - v[:c - 1].sum(); A[k] = v
    A[L + 1] = np.r_[np.ones(m), np.zeros(n - m)]
    for j in range(m, L + 1):
        e = min(m, L + 1 - j); rows = np.array([A[k][:e] for k in range(j + 1, L + 2)])
        v = np.zeros(n); v[:e] = np.linalg.lstsq(rows, C[j + 1:, j], rcond=None)[0]
        write(j, v[0]); B[j] = v / v[0]
    if cfg.get("norm") is None:
        for k in range(1, L + 1): read(k, A[k][0]); A[k] = A[k] / A[k][0]
    for l, q in enumerate(P["conn"]): q["a"], q["b"] = A[l + 1], B[l + 1]
    return P

def fixed(P, tol=1e-9):
    """number of entries equal to 0 or 1"""
    return int(sum(np.sum((np.abs(v) < tol) | (np.abs(v - 1) < tol)) for v in tu.tree_leaves(P)))

def transform(b1, a1, s):
    """an invertible M with M 1 = b1 and a1 M = s 1^T; it exists if a1 b1 = s n is not zero"""
    n = len(b1); one = np.ones(n); kernel = lambda r: np.linalg.svd(r[None])[2][1:].T
    return np.c_[b1, kernel(a1)] @ np.linalg.inv(np.c_[one, kernel(one)])

def fixed_weights(P, cfg):
    """Corollary 9: trained mixing with a_l = 1/n and b_l = 1 in every layer"""
    n, L = cfg["n"], len(cfg["layers"]); P = telescope(P, cfg)
    a = [None] + [q["a"] for q in P["conn"]] + [np.ones(n)]; b = [np.ones(n)] + [q["b"] for q in P["conn"]]
    for l in range(L + 1):                                           # C_{l+1,l} = 1, and n at the end
        s = (1.0 if l < L else n) / (a[l + 1] @ b[l]); b[l] = s * b[l]
        if l == 0: P["E"] = P["E"] / s
        else:
            for key in ("A", "O"):
                if key in P["layers"][l - 1]: P["layers"][l - 1][key] = P["layers"][l - 1][key] / s
    Ms = [transform(b[l], a[l + 1], 1.0 / n if l < L else 1.0) for l in range(L + 1)]
    for l in range(1, L + 1):
        q = P["conn"][l - 1]; q["A"] = (np.linalg.inv(Ms[l]) @ Ms[l - 1]).T; q["a"] = np.ones(n) / n; q["b"] = np.ones(n)
    return P

def reduce(P, cfg):
    """all reductions of a network, one after the other"""
    if cfg.get("conn") == "hc": P = static_normal_form(telescope(P, cfg), cfg)
    if cfg.get("conn") == "mhc": P = connections(P, cfg)
    return inside(frame(P, cfg), cfg)
