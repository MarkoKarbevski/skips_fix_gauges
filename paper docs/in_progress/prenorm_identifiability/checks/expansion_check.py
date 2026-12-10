"""Check of the expansion at large inputs (Lemma 1 of the paper), in 40 digits.

Residual network with pre-RMSNorm on one token:
    h_0 = x E,   h_l = h_{l-1} + B_l(N(h_{l-1})),   F(x) = N(h_L) D,   N(v) = v / sqrt(|v|^2/d + eps).
For n = x E != 0 the function s -> F(x/s), s > 0, is the restriction of
    G(s) = nu(n + s b_L(s); s) D,   nu(v; s) = sqrt(d) v / sqrt(v.v + eps d s^2),
which is analytic near s = 0.  The script compares the Taylor coefficients c_0, c_1, c_2 of G at 0,
computed from the values of G on a small circle, with the formulas of the lemma, for five kinds of block.
Usage: python3 expansion_check.py
"""
import random
from mpmath import mp, mpf, mpc, matrix, sqrt, exp, pi, erfc, tanh

mp.dps = 40
EPS = mpf(1) / 10

ACT = {
    "gelu": (lambda z: z * erfc(-z / sqrt(2)) / 2,
             lambda z: erfc(-z / sqrt(2)) / 2 + z * exp(-z * z / 2) / sqrt(2 * pi)),
    "silu": (lambda z: z / (1 + exp(-z)),
             lambda z: 1 / (1 + exp(-z)) + z * exp(-z) / (1 + exp(-z)) ** 2),
    "tanh": (lambda z: tanh(z), lambda z: 1 - tanh(z) ** 2),
}
KINDS = {"gelu": ("gelu", False), "silu": ("silu", False), "tanh": ("tanh", False),
         "swiglu": ("silu", True), "geglu": ("gelu", True)}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def run(kind, L, d, m, din, dout, seed):
    rnd = random.Random(seed)
    g = lambda: mpf(rnd.gauss(0, 1))
    sig, dsig = ACT[KINDS[kind][0]]
    gated = KINDS[kind][1]
    E = [[g() for _ in range(d)] for _ in range(din)]
    D = [[g() for _ in range(dout)] for _ in range(d)]
    blocks = []
    for _ in range(L):
        units = []
        for _ in range(m):
            c = [g() for _ in range(d)]
            e = [g() for _ in range(d)] if gated else None
            a = [g() / sqrt(m) for _ in range(d)]
            units.append((c, e, a))
        blocks.append(units)
    x = [g() for _ in range(din)]
    n = [sum(x[i] * E[i][k] for i in range(din)) for k in range(d)]

    def unit(v, c, e, a):                       # the map of one hidden unit
        f = sig(dot(v, c)) * (dot(v, e) if gated else 1)
        return [f * ak for ak in a]

    def dunit(v, c, e, a, delta):               # its derivative at v in the direction delta
        if gated:
            f = dsig(dot(v, c)) * dot(delta, c) * dot(v, e) + sig(dot(v, c)) * dot(delta, e)
        else:
            f = dsig(dot(v, c)) * dot(delta, c)
        return [f * ak for ak in a]

    def nu(v, s):
        r = sqrt(dot(v, v) + EPS * d * s * s)
        return [sqrt(d) * vk / r for vk in v]

    def G(s, comp):
        b = [mpf(0)] * d
        for units in blocks:
            v = nu([n[k] + s * b[k] for k in range(d)], s)
            out = [mpf(0)] * d
            for (c, e, a) in units:
                out = [o + w for o, w in zip(out, unit(v, c, e, a))]
            b = [bk + ok for bk, ok in zip(b, out)]
        v = nu([n[k] + s * b[k] for k in range(d)], s)
        return sum(v[k] * D[k][comp] for k in range(d))

    def F(xs, comp):                            # the network itself, real inputs
        h = [sum(xs[i] * E[i][k] for i in range(din)) for k in range(d)]
        N = lambda v: [vk / sqrt(dot(v, v) / d + EPS) for vk in v]
        for units in blocks:
            v = N(h); out = [mpf(0)] * d
            for (c, e, a) in units:
                out = [o + w for o, w in zip(out, unit(v, c, e, a))]
            h = [hk + ok for hk, ok in zip(h, out)]
        v = N(h)
        return sum(v[k] * D[k][comp] for k in range(d))

    rho = sqrt(dot(n, n)); u = [nk / rho for nk in n]
    v0 = [sqrt(d) * uk for uk in u]
    P = lambda w: [wk - dot(w, u) * uk for wk, uk in zip(w, u)]     # w P_u
    beta = [mpf(0)] * d; Gam = [mpf(0)] * d
    for units in blocks:
        before = P(beta)                                            # beta_{<l} P_u
        for (c, e, a) in units:
            Gam = [x1 + y1 for x1, y1 in zip(Gam, dunit(v0, c, e, a, before))]
        for (c, e, a) in units:
            beta = [x1 + y1 for x1, y1 in zip(beta, unit(v0, c, e, a))]
    bu = dot(beta, u)
    Psi = [-bu * bk + (3 * bu * bu - dot(beta, beta) - EPS * d) / 2 * uk for bk, uk in zip(beta, u)]
    toD = lambda w, comp: sum(w[k] * D[k][comp] for k in range(d))
    worst = [mpf(0)] * 3; agree = mpf(0)
    # G is analytic in the disc where (n + s b).(n + s b) + eps d s^2 has no zero; its radius is of the order of
    # rho / (|beta| + sqrt(eps d)), so the circle is taken well inside it.
    Kpts = 32
    rad = min(mpf(1) / 20, rho / (8 * (sqrt(dot(beta, beta)) + sqrt(EPS * d) + 1)))
    for comp in range(dout):
        vals = [G(rad * exp(2j * pi * k / Kpts), comp) for k in range(Kpts)]
        coef = [sum(vals[k] * exp(-2j * pi * k * p / Kpts) for k in range(Kpts)) / Kpts / rad ** p for p in range(3)]
        f0 = sqrt(d) * toD(u, comp)
        f1 = sqrt(d) / rho * toD(P(beta), comp)
        f2 = sqrt(d) / rho ** 2 * toD([sqrt(d) * pg + ps for pg, ps in zip(P(Gam), Psi)], comp)
        for p, f in enumerate((f0, f1, f2)):
            worst[p] = max(worst[p], abs(coef[p] - f))
        s0 = rad / 2
        agree = max(agree, abs(G(s0, comp) - F([xi / s0 for xi in x], comp)))
    return [float(w) for w in worst], float(agree), float(rad)


if __name__ == "__main__":
    print("largest |Taylor coefficient of G - formula| for c_0, c_1, c_2; |G(s) - F(x/s)| at s = radius/2; radius")
    seed = 0
    for kind in ("gelu", "silu", "tanh", "swiglu", "geglu"):
        for (L, d, m) in ((1, 3, 3), (2, 3, 2), (3, 2, 2)):
            seed += 1
            w, ag, rad = run(kind, L, d, m, d + 1, d, seed)
            print(f"{kind:7s} L={L} d={d} m={m}:  {w[0]:.1e}  {w[1]:.1e}  {w[2]:.1e}   {ag:.1e}   {rad:.3f}")
