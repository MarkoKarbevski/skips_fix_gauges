"""Check of the lemma on the hidden units: fits of the first-order term alone.

beta(u) = sum over all hidden units of phi_j(sqrt(d) u), u on the unit sphere of R^d.  A teacher with M hidden
units is drawn; from random starts, Levenberg-Marquardt looks for M hidden units with
    (beta'(u) - beta(u)) P_u = 0   on 400 random unit vectors u,
that is, beta' - beta a multiple of u.  Every exact fit is compared with the teacher up to a permutation and the
symmetries of single hidden units.  For gated units and d = 2 the lemma does not apply, and other fits can appear.
Usage: python3 first_order_search.py kind d M seconds seed
"""
import sys, time
import numpy as np
from scipy.special import erf, expit
from scipy.optimize import least_squares

kind = sys.argv[1]; d, M, budget, seed = map(int, sys.argv[2:6])
SIG = {"gelu": lambda z: 0.5 * z * (1 + erf(z / np.sqrt(2))), "silu": lambda z: z * expit(z), "tanh": np.tanh,
       "swiglu": lambda z: z * expit(z), "geglu": lambda z: 0.5 * z * (1 + erf(z / np.sqrt(2)))}[kind]
gated = kind in ("swiglu", "geglu")
ncol = 3 if gated else 2                                   # c, (e), a per hidden unit, each in R^d
rng = np.random.default_rng(seed)
U = rng.normal(size=(400, d)); U /= np.linalg.norm(U, axis=1, keepdims=True)
Ut = rng.normal(size=(2000, d)); Ut /= np.linalg.norm(Ut, axis=1, keepdims=True)


def beta(v, U):
    w = v.reshape(M, ncol, d); z = np.sqrt(d) * U @ w[:, 0].T          # n x M
    f = SIG(z) * (np.sqrt(d) * U @ w[:, 1].T if gated else 1.0)
    return f @ w[:, -1]


def resid(v, U, target):
    r = beta(v, U) - target
    return (r - (r * U).sum(1, keepdims=True) * U).ravel()             # (beta' - beta) P_u


def classify(v, vt, tol=1e-5):
    w, wt = v.reshape(M, ncol, d), vt.reshape(M, ncol, d); used = set(); notes = set()
    for j in range(M):
        hit = None
        for i in range(M):
            if i in used:
                continue
            for sg in (1, -1):
                if np.abs(w[j, 0] - sg * wt[i, 0]).max() < tol:
                    hit = (i, sg)
        if hit is None:
            return "a read that is no teacher read up to sign"
        i, sg = hit; used.add(i)
        if gated:
            X, Xt = np.outer(w[j, 1], w[j, 2]), np.outer(wt[i, 1], wt[i, 2])
            if np.abs(X - Xt).max() < tol:
                notes.add("same unit" if sg == 1 else "gate of flipped sign")
            elif np.abs(X - Xt + np.trace(Xt) * np.eye(d)).max() < tol:
                notes.add("e a replaced by e a - (a e) I")
            else:
                return "value and write differ"
        elif kind == "tanh":
            notes.add("same unit" if np.abs(w[j, 1] - sg * wt[i, 1]).max() < tol else "write differs")
        else:
            notes.add(("same unit" if sg == 1 else "read of flipped sign") if np.abs(w[j, 1] - wt[i, 1]).max() < tol
                      else "write differs")
    return "all hidden units are the teacher's" if notes == {"same unit"} else "; ".join(sorted(notes))


vt = rng.normal(size=M * ncol * d)
target, target_t = beta(vt, U), beta(vt, Ut)
counts, starts, t0 = {}, 0, time.time()
while time.time() - t0 < budget:
    starts += 1
    v0 = rng.normal(size=vt.size) * rng.choice([0.5, 1.0, 1.5])
    r = least_squares(resid, v0, args=(U, target), method="lm", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    if np.abs(resid(r.x, Ut, target_t)).max() < 1e-7:
        c = classify(r.x, vt); counts[c] = counts.get(c, 0) + 1
print(f"{kind} d={d} M={M}: starts {starts}, exact fits {sum(counts.values())}: {counts}")
