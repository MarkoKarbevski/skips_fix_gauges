"""Functional dimension of small MACE networks (the rank of the Jacobian), compared with the formulas."""
from mace_networks import *
import sys, time
good = total = 0


def test(design, density, Z, c, q, L, radial, bessel, seed=1, rows=2.5, **k):
    global good, total
    t = time.time(); m = build(design, Z, c, q, L, radial, bessel, seed, density=density)
    for I in m.interactions: I.conv_tp_weights.layer1.weight.data.mul_(6.)                                   # messages large enough for all parts to matter
    n = sum(p.numel() for p in m.parameters()); s = spectrum(jacobian(m, rows*n, Z, **k)); r = int(np.argmax(s[:-1]/s[1:])) + 1; e = sum(redundant(design, Z, c, q, L, J=radial[-1]).values()); ok = n - r == e; good += ok; total += 1
    print(f'{design:8s}{"with density, " if density else "              "}{Z} elements, {c} channels, readout {q}, L = {L}, radial {radial}, {bessel} functions: {n:5d} parameters, {n - r:4d} redundant, {e:4d} expected, singular values {s[r - 1]:.0e} | {s[r]:.0e}  {"" if ok else "DIFFERENT"} {time.time() - t:.0f} s', flush=True)


if __name__ == '__main__':
    for case in (('skip', False, 3, 3, 2, 0, (3,), 3), ('skip', False, 3, 3, 2, 1, (3,), 3), ('skip', False, 3, 3, 2, 2, (3,), 3), ('skip', False, 4, 3, 1, 0, (4,), 4), ('message', False, 3, 3, 2, 0, (3,), 3), ('message', True, 3, 3, 2, 0, (3,), 3), ('message', True, 3, 3, 2, 1, (3,), 3), ('message', True, 4, 3, 2, 0, (4,), 4),
                 ('skip', False, 2, 4, 2, 0, (3, 2), 3), ('skip', False, 2, 4, 2, 0, (3, 3), 3), ('message', False, 2, 5, 2, 0, (3, 2), 3)): test(*case)       # the last three: few elements and a narrow radial network
    print(f'{good} of {total} networks have the expected number of redundant parameters')
