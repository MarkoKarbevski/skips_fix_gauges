"""Check of the flips (Proposition on flips): residual network of GELU or SiLU blocks on one token.

Without normalization, flipping the read columns of a set S of hidden units of block l and changing the basis by
A = I + sum_{j in S} c_j a_j at the hidden states before block l gives other weights with the same function.
With pre-RMSNorm the same recipe changes the function.  Double precision.
"""
import numpy as np
from scipy.special import erf, expit

SIG = {"gelu": lambda z: 0.5 * z * (1 + erf(z / np.sqrt(2))), "silu": lambda z: z * expit(z)}
EPS = 0.1


def F(E, reads, writes, D, x, sig, norm):
    N = (lambda h: h / np.sqrt((h ** 2).mean(axis=1, keepdims=True) + EPS)) if norm else (lambda h: h)
    h = x @ E
    for R, W in zip(reads, writes):
        h = h + sig(N(h) @ R) @ W
    return N(h) @ D


rng = np.random.default_rng(1)
L, d, m, din, dout = 3, 4, 6, 5, 4
for kind in ("gelu", "silu"):
    E = rng.normal(size=(din, d)); D = rng.normal(size=(d, dout))
    reads = [rng.normal(size=(d, m)) for _ in range(L)]
    writes = [rng.normal(size=(m, d)) / np.sqrt(m) for _ in range(L)]
    x = rng.normal(size=(2000, din)) * 2
    for l, S in ((1, [0, 3, 4]), (2, [1]), (0, [0, 1, 2, 3, 4, 5])):
        A = np.eye(d) + reads[l][:, S] @ writes[l][S, :]
        Ai = np.linalg.inv(A)
        J = np.ones(m); J[S] = -1
        E2 = E @ A
        reads2 = [Ai @ reads[k] if k < l else (Ai @ reads[k] * J if k == l else reads[k]) for k in range(L)]
        writes2 = [writes[k] @ A if k < l else writes[k] for k in range(L)]
        out = []
        for norm in (False, True):
            y = F(E, reads, writes, D, x, SIG[kind], norm)
            y2 = F(E2, reads2, writes2, D, x, SIG[kind], norm)
            out.append(np.abs(y2 - y).max() / np.abs(y).max())
        print(f"{kind} block {l + 1}, {len(S)} flipped hidden units: relative change of the outputs "
              f"{out[0]:.1e} without normalization, {out[1]:.1e} with pre-RMSNorm")
