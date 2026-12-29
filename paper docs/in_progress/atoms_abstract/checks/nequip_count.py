"""Functional dimension of small NequIP networks (the rank of the Jacobian), compared with the formulas."""
from nequip_networks import *
import time
good = total = 0


def test(rows=2., atoms=6, box=4.5, **k):
    global good, total
    t = time.time(); m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z']); s = spectrum(jacobian(m, rows*N, k['Z'], atoms=atoms, box=box)); r = int(np.argmax(s[:-1]/s[1:])) + 1; e = sum(c.values()); ok = N - r == e; good += ok; total += 1
    print(f'{k}: {N} parameters, {N - r} redundant, {e} expected {c}, singular values {s[r - 1]:.0e} | {s[r]:.0e} {"" if ok else "DIFFERENT"} {time.time() - t:.0f} s', flush=True)


if __name__ == '__main__':
    for k in (dict(Z=3, layers=2, lmax=1, features=3, embed=2, parity=False, radial=(1, 5), bessel=4), dict(Z=2, layers=2, lmax=1, features=3, embed=4, parity=False, radial=(1, 5), bessel=4), dict(Z=3, layers=3, lmax=1, features=2, embed=2, parity=True, radial=(1, 4), bessel=4),
              dict(Z=2, layers=4, lmax=1, features=2, embed=3, parity=True, radial=(1, 4), bessel=4), dict(Z=3, layers=2, lmax=2, features=[3, 2, 2], embed=2, parity=False, radial=(1, 5), bessel=4), dict(Z=3, layers=3, lmax=2, features=2, embed=3, parity=False, radial=(2, 4), bessel=4)): test(**k)
    print(f'{good} of {total} networks have the expected number of redundant parameters')
