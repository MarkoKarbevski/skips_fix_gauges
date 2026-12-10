"""Numerical ranks behind Lemma 2 of the paper (double precision; evidence, not a proof).

On random points u of the unit sphere of R^d, with P_u = I - u^T u and k random reads rho_j:
 (a) the k d vector fields  u -> psi(sqrt(d) u rho_j) e_c P_u          (psi = even part of GELU, of SiLU, or tanh)
     should be linearly independent: rank k d;
 (b) for d >= 3, the k d^2 vector fields u -> psi(sqrt(d) u rho_j) u X P_u, X = E_pq  (psi = even part of GELU
     or of SiLU) should have rank k (d^2 - 1): the kernel is X = I for each j.
Singular values are printed relative to the largest; in (b) the two at the expected rank are printed.
"""
import numpy as np
from scipy.special import erf

rng = np.random.default_rng(540)
PSI = {"even part of GELU": lambda z: 0.5 * z * erf(z / np.sqrt(2)),
       "even part of SiLU": lambda z: 0.5 * z * np.tanh(z / 2),
       "tanh": np.tanh}


def spectrum(Mat):
    s = np.linalg.svd(Mat, compute_uv=False)
    return s / s[0]


def fields(name, d, k, gated, npts=600):
    psi = PSI[name]
    rho = rng.normal(size=(k, d))
    U = rng.normal(size=(npts, d)); U /= np.linalg.norm(U, axis=1, keepdims=True)
    Pu = np.eye(d)[None] - U[:, :, None] * U[:, None, :]
    cols = []
    for j in range(k):
        f = psi(np.sqrt(d) * U @ rho[j])
        if gated:
            for p in range(d):
                for q in range(d):                       # u E_pq P_u = u_p (row q of P_u)
                    cols.append((f[:, None] * U[:, [p]] * Pu[:, q, :]).ravel())
        else:
            for c in range(d):
                cols.append((f[:, None] * Pu[:, c, :]).ravel())
    return np.array(cols).T


for name in PSI:
    for (d, k) in ((2, 4), (3, 6), (4, 6)):
        s = spectrum(fields(name, d, k, False))
        print(f"(a) {name:18s} d={d} k={k}: {len(s)} fields, smallest singular value {s[-1]:.1e} of the largest")
for name in ("even part of GELU", "even part of SiLU"):
    for (d, k) in ((3, 4), (4, 4), (5, 3)):
        s = spectrum(fields(name, d, k, True)); r = k * (d * d - 1)
        print(f"(b) {name:18s} d={d} k={k}: {len(s)} fields, expected rank {r}; "
              f"singular values {r} and {r + 1}: {s[r - 1]:.1e} and {s[r]:.1e}")
