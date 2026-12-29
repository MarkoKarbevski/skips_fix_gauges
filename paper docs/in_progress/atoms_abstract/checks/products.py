"""How many of the weights of the many-body products of MACE are independent.

For every degree l of the output and every number nu of factors:
  weights       weights that the public code gives to one element and one channel
  independent   rank of the products as functions of the features, from the coupling coefficients of the code (floating point)
  possible      how many independent products exist at all: how often the degree l occurs in the nu-th symmetric power of the features of degree 0 to 3.
                Counted with characters, in whole numbers.  The rank cannot be larger, so weights - possible is a proven number of redundant weights."""
from collections import Counter
from fractions import Fraction
from mace_networks import *


def times(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items(): out[i + j] += x*y
    return out


def total(terms, over): return Counter({k: Fraction(sum(f*t[k] for f, t in terms), over) for k in set().union(*[t for _, t in terms])})


def stretch(a, k): return Counter({k*i: x for i, x in a.items()})


def possible(l, nu, lmax=3):
    """Characters are polynomials in t: the coefficient of t^m counts the states with magnetic number m.  s = 1: at a rotation, s = -1: at the same rotation times the inversion, where a degree d gets the sign (-1)^d"""
    V = {s: Counter({m: sum(s**d for d in range(abs(m), lmax + 1)) for m in range(-lmax, lmax + 1)}) for s in (1, -1)}

    def symmetric_power(s):
        if nu == 1: return V[s]
        square = stretch(V[1], 2); cube = stretch(V[s], 3)
        if nu == 2: return total([(1, times(V[s], V[s])), (1, square)], 2)
        return total([(1, times(times(V[s], V[s]), V[s])), (3, times(V[s], square)), (2, cube)], 6)
    n = Fraction(sum((-1)**(l*(s < 0))*(p[l] - p[l + 1]) for s, p in ((s, symmetric_power(s)) for s in (1, -1))), 2); assert n.denominator == 1; return int(n)


if __name__ == '__main__':
    m = build('skip', 1, 1, 1, 2, (1,), 1); rows = {}
    for con in m.products[0].symmetric_contractions.contractions:
        for nu in range(con.correlation, 0, -1):
            U = getattr(con, f'U_matrix_{nu}'); lead = U.ndim - 1 - sum(s == 16 for s in U.shape[:-1]); l = (U.shape[0] - 1)//2 if lead else 0; r = len(independent(U)[0]); d = possible(l, nu); assert r == d
            rows.setdefault(l, []).append((U.shape[-1], d)); print(f'degree {l}, {nu} factors: {U.shape[-1]:3d} weights, {r:3d} independent, {d:3d} possible')
    redundant_weights = {l: sum(a - b for a, b in x) for l, x in rows.items()}
    for l, x in rows.items(): print(f'degree {l}: {sum(a for a, _ in x)} weights, {sum(b for _, b in x)} independent, {redundant_weights[l]} redundant')
    for L in range(3): p = sum(redundant_weights[l] for l in range(L + 1)) + redundant_weights[0]; assert p == dependent(L); print(f'both layers, hidden states of degree 0 to {L}: {p} redundant weights for every element and channel')
