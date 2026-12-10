"""Check of the two complex steps in the lemma on the sphere, in 30 digits.

(1) Residue step, for the SiLU and tanh.

On the great circle u(t) = cos(t) p + sin(t) q, with q along the longest read rho_1 and p orthogonal to it, let
t* = i y*, sqrt(d) |rho_1| sinh(y*) = zeta (zeta = pi for the even part of the SiLU, pi/2 for tanh).  The proof
says that S(t) = sum_j psi(sqrt(d) u(t) rho_j) omega_j P_u(t) has, at t*, a simple pole that comes from rho_1 alone:
    (t - t*) S(t)  ->  res / (sqrt(d) |rho_1| cosh(y*)) * omega_1 P_u(t*),   res = i pi (SiLU), 1 (tanh).
The script prints the relative error of this limit at three distances from t*.

(2) Growth step, for the GELU.  At t = i y, with tau = sqrt(d) |rho_1| sinh(y), the proof says that the terms of
the other reads are smaller than the term of rho_1 by a factor of the order of exp(-(1 - theta^2) tau^2 / 2), where
theta = max_j |q rho_j| / |rho_1| < 1.  The script prints the ratio of the two at tau = 4, 8, 12 and that factor.
"""
import random
from mpmath import mp, mpf, mpc, sqrt, tanh, cos, sin, cosh, sinh, asinh, pi, erf, exp

mp.dps = 30
rnd = random.Random(5)
CASES = {"even part of SiLU": (lambda z: z / 2 * tanh(z / 2), pi, mpc(0, 1) * pi), "tanh": (tanh, pi / 2, mpc(1))}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


for name, (psi, zeta, res) in CASES.items():
    for d, k in ((2, 4), (3, 5), (4, 6)):
        rho = [[mpf(rnd.gauss(0, 1)) for _ in range(d)] for _ in range(k)]
        om = [[mpf(rnd.gauss(0, 1)) for _ in range(d)] for _ in range(k)]
        rho.sort(key=lambda r: -dot(r, r))                       # rho[0] is the longest
        n1 = sqrt(dot(rho[0], rho[0])); q = [x / n1 for x in rho[0]]
        p = [mpf(rnd.gauss(0, 1)) for _ in range(d)]
        p = [x - dot(p, q) * y for x, y in zip(p, q)]; npn = sqrt(dot(p, p)); p = [x / npn for x in p]
        ystar = asinh(zeta / (sqrt(d) * n1)); tstar = mpc(0, 1) * ystar

        def u(t):
            return [cos(t) * a + sin(t) * b for a, b in zip(p, q)]

        def wP(w, uu):
            return [wi - dot(w, uu) * ui for wi, ui in zip(w, uu)]

        def S(t):
            uu = u(t); tot = [mpc(0)] * d
            for r, w in zip(rho, om):
                f = psi(sqrt(d) * dot(uu, r))
                tot = [a + f * b for a, b in zip(tot, wP(w, uu))]
            return tot

        want = [res / (sqrt(d) * n1 * cosh(ystar)) * x for x in wP(om[0], u(tstar))]
        errs = []
        for h in (mpf(10) ** -3, mpf(10) ** -5, mpf(10) ** -7):
            t = tstar + h * mpc(3, 2) / sqrt(13)
            got = [(t - tstar) * x for x in S(t)]
            errs.append(max(abs(a - b) for a, b in zip(got, want)) / max(abs(b) for b in want))
        print(f"{name:18s} d={d} k={k}: " + "  ".join(f"{float(e):.1e}" for e in errs))

print()
psi_gelu = lambda z: z / 2 * erf(z / sqrt(2))
for d, k in ((2, 4), (3, 5), (4, 6)):
    rho = [[mpf(rnd.gauss(0, 1)) for _ in range(d)] for _ in range(k)]
    om = [[mpf(rnd.gauss(0, 1)) for _ in range(d)] for _ in range(k)]
    rho.sort(key=lambda r: -dot(r, r))
    n1 = sqrt(dot(rho[0], rho[0])); q = [x / n1 for x in rho[0]]
    p = [mpf(rnd.gauss(0, 1)) for _ in range(d)]
    p = [x - dot(p, q) * y for x, y in zip(p, q)]; npn = sqrt(dot(p, p)); p = [x / npn for x in p]
    theta = max(abs(dot(q, r)) for r in rho[1:]) / n1
    out = []
    for tau in (4, 8, 12):
        y = asinh(tau / (sqrt(d) * n1))
        uu = [cosh(y) * a + mpc(0, 1) * sinh(y) * b for a, b in zip(p, q)]
        wP = lambda w: [wi - dot(w, uu) * ui for wi, ui in zip(w, uu)]
        first = [psi_gelu(sqrt(d) * dot(uu, rho[0])) * x for x in wP(om[0])]
        rest = [mpc(0)] * d
        for r, w in zip(rho[1:], om[1:]):
            f = psi_gelu(sqrt(d) * dot(uu, r)); rest = [a + f * b for a, b in zip(rest, wP(w))]
        ratio = max(abs(x) for x in rest) / max(abs(x) for x in first)
        out.append(f"{float(ratio):.1e} ({float(exp(-(1 - theta ** 2) * tau ** 2 / 2)):.1e})")
    print(f"even part of GELU  d={d} k={k}, theta = {float(theta):.2f}: " + "  ".join(out))
