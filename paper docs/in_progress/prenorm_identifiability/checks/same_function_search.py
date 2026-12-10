"""Search for other weights with the function of a random residual network with pre-RMSNorm.

Network on one token:  h_0 = x E,  h_l = h_{l-1} + B_l(N(h_{l-1})),  y = N(h_L) D,  N(v) = v / sqrt(|v|^2/d + eps).
Blocks:  gelu, silu, tanh:  B(v) = sigma(v R) W;   swiglu, geglu:  B(v) = (sigma(v R_g) * (v R_v)) W.
A teacher is drawn; from random starts, Levenberg-Marquardt fits a network of the same architecture to its outputs.
Every fit that agrees with the teacher on held-out inputs is compared with the teacher up to the symmetries:
one orthogonal change of basis, permutations of hidden units inside a block, the sign flip (c, a) -> (-c, -a)
of a tanh unit, and the rescaling (e, a) -> (e / lam, lam a) of the value of a gated unit.
Usage: python3 same_function_search.py kind L d m din dout seconds seed
"""
import sys, time
import numpy as np
from scipy.special import erf, expit
from scipy.optimize import least_squares

kind = sys.argv[1]
L, d, m, din, dout, budget, seed = map(int, sys.argv[2:9])
EPS = 0.1
SIG = {"gelu": lambda z: 0.5 * z * (1 + erf(z / np.sqrt(2))), "silu": lambda z: z * expit(z), "tanh": np.tanh,
       "swiglu": lambda z: z * expit(z), "geglu": lambda z: 0.5 * z * (1 + erf(z / np.sqrt(2)))}[kind]
gated = kind in ("swiglu", "geglu")
rw = 2 * m if gated else m                                  # columns of a read
shapes = [(din, d)] + [s for _ in range(L) for s in ((d, rw), (m, d))] + [(d, dout)]
sizes = [a * b for a, b in shapes]; P = sum(sizes)


def unpack(v):
    out, k = [], 0
    for (a, b), s in zip(shapes, sizes):
        out.append(v[k:k + s].reshape(a, b)); k += s
    return out[0], out[1:-1:2], out[2:-1:2], out[-1]


def N(h):
    return h / np.sqrt((h ** 2).mean(axis=1, keepdims=True) + EPS)


def F(v, x):
    E, reads, writes, D = unpack(v); h = x @ E
    for R, W in zip(reads, writes):
        z = N(h) @ R
        h = h + ((SIG(z[:, :m]) * z[:, m:]) if gated else SIG(z)) @ W
    return N(h) @ D


def same_unit(c, e, a, ct, et, at, tol):
    """Is the unit (c, e, a) the unit (ct, et, at) up to the symmetry of one hidden unit?"""
    if gated:
        return np.abs(c - ct).max() < tol and np.abs(np.outer(e, a) - np.outer(et, at)).max() < tol
    if np.abs(c - ct).max() < tol and np.abs(a - at).max() < tol:
        return True
    return kind == "tanh" and np.abs(c + ct).max() < tol and np.abs(a + at).max() < tol


def classify(v, vt, tol=1e-4):
    E, reads, writes, D = unpack(v); Et, rt, wt, Dt = unpack(vt)
    U, _, Vt = np.linalg.svd(Et.T @ E); Q = U @ Vt                 # E = Et Q with Q orthogonal, if it is so
    if np.abs(E - Et @ Q).max() > tol:
        return "outside: the embedding is not the teacher's times an orthogonal matrix"
    if np.abs(Q @ D - Dt).max() > tol:
        return "outside: the readout"
    units = lambda R, W: [(R[:, i], R[:, m + i] if gated else None, W[i]) for i in range(m)]
    teacher = [units(rt[l], wt[l]) for l in range(L)]
    for l in range(L):
        used = set()
        for (c, e, a) in units(Q @ reads[l], writes[l] @ Q.T):
            hit = [i for i in range(m) if i not in used and same_unit(c, e, a, *teacher[l][i], tol)]
            if hit:
                used.add(hit[0]); continue
            for l2 in range(L):
                if l2 != l and any(same_unit(c, e, a, *t, tol) for t in teacher[l2]):
                    return f"outside: a unit of block {l + 1} is a teacher unit of block {l2 + 1}"
            return f"outside: a unit of block {l + 1} is no teacher unit"
    return "inside"


rng = np.random.default_rng(seed)
parts = [rng.normal(size=(din, d))]
for _ in range(L):
    parts += [rng.normal(size=(d, rw)), rng.normal(size=(m, d)) / np.sqrt(m)]
parts += [rng.normal(size=(d, dout))]
vt = np.concatenate([p.ravel() for p in parts])
x = rng.normal(size=(max(8 * P, 300), din)) * 2.0
xt = rng.normal(size=(2000, din)) * 3.0
y = F(vt, x)
counts, starts, t0 = {}, 0, time.time()
while time.time() - t0 < budget:
    starts += 1
    v0 = rng.normal(size=P) * rng.choice([0.5, 1.0, 1.5])
    r = least_squares(lambda v: (F(v, x) - y).ravel(), v0, method="lm", xtol=1e-15, ftol=1e-15, gtol=1e-15,
                      max_nfev=300 * P)
    if np.abs(F(r.x, xt) - F(vt, xt)).max() < 1e-6:
        c = classify(r.x, vt); counts[c] = counts.get(c, 0) + 1
print(f"{kind} L={L} d={d} m={m} din={din} dout={dout} eps={EPS}: parameters {P}, starts {starts}, "
      f"same function {sum(counts.values())}: {counts}; teacher against itself: {classify(vt, vt)}")
