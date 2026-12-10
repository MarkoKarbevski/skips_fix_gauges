"""Check of the example in the proof of the lemma on the blocks (two blocks of one hidden unit each).

theta has the hidden unit k0 in block 1 and j0 in block 2; theta^pi has them exchanged.  With
c_k0 = eta u0^T (and e_k0 = u0^T), w = a_k0 P_u0, c_j0 = w^T (and e_j0 = u0^T), a_j0 = a_k0, the proof gives, at an
input x with xE = r u0,
    (F_theta(x/s) - F_theta^pi(x/s)) / s^2  ->  (d / r^2) sigma'(0) gamma |w|^2 chi  w D      as s -> 0,
gamma = sigma(sqrt(d) eta) (times sqrt(d) for a gated unit), chi = 1 (MLP) or sqrt(d) (gated).  Double precision.
"""
import numpy as np
from scipy.special import erf, expit

EPS = 0.1
KINDS = {"gelu": ("gelu", False), "silu": ("silu", False), "tanh": ("tanh", False),
         "swiglu": ("silu", True), "geglu": ("gelu", True)}
SIG = {"gelu": lambda z: 0.5 * z * (1 + erf(z / np.sqrt(2))), "silu": lambda z: z * expit(z), "tanh": np.tanh}
DSIG0 = {"gelu": 0.5, "silu": 0.5, "tanh": 1.0}
rng = np.random.default_rng(10)


def N(h):
    return h / np.sqrt((h ** 2).sum() / h.size + EPS)


def F(E, units, D, x, sig, gated):
    h = x @ E
    for (c, e, a) in units:                       # one hidden unit per block
        v = N(h)
        h = h + sig(v @ c) * ((v @ e) if gated else 1.0) * a
    return N(h) @ D


for kind, (act, gated) in KINDS.items():
    d = 3; sig = SIG[act]; eta = 0.7
    E = rng.normal(size=(d, d)); D = rng.normal(size=(d, d))
    u0 = rng.normal(size=d); u0 /= np.linalg.norm(u0)
    ak = rng.normal(size=d); w = ak - (ak @ u0) * u0
    k0 = (eta * u0, u0, ak); j0 = (w, u0, ak)
    r = 1.3; x = np.linalg.solve(E.T, r * u0)     # x E = r u0
    gamma = sig(np.sqrt(d) * eta) * (np.sqrt(d) if gated else 1.0)
    chi = np.sqrt(d) if gated else 1.0
    want = d / r ** 2 * DSIG0[act] * gamma * (w @ w) * chi * (w @ D)
    errs = []
    for s in (1e-1, 1e-2, 1e-3):
        got = (F(E, [k0, j0], D, x / s, sig, gated) - F(E, [j0, k0], D, x / s, sig, gated)) / s ** 2
        errs.append(np.abs(got - want).max() / np.abs(want).max())
    print(f"{kind:7s}: relative error of the limit at s = 0.1, 0.01, 0.001: " + "  ".join(f"{e:.1e}" for e in errs))
