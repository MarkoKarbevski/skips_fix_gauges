"""Functional dimension of small SevenNet networks (the rank of the Jacobian), compared with the formulas."""
from sevennet_networks import *
import time
good = total = 0


def test(rows=2., atoms=6, box=4.5, **k):
    global good, total
    t = time.time(); m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z'], k['connection']); s = spectrum(jacobian(m, rows*N, k['Z'], atoms=atoms, box=box)); r = int(np.argmax(s[:-1]/s[1:])) + 1; e = sum(c.values()); ok = N - r == e; good += ok; total += 1
    print(f'{k}: {N} parameters, {N - r} redundant, {e} expected {c}, singular values {s[r - 1]:.0e} | {s[r]:.0e} {"" if ok else "DIFFERENT"} {time.time() - t:.0f} s', flush=True)


if __name__ == '__main__':
    small = dict(radial=(5,), bessel=4)
    for k in (dict(Z=3, connection='linear', irreps=['4x0e', '4x0e+3x1e+2x2e', '4x0e+3x1e+2x2e', '4x0e'], layers=3, lmax=2, **small), dict(Z=2, connection='linear', irreps=['3x0e', '4x0e+3x1e', '4x0e'], layers=2, lmax=1, **small), dict(Z=4, connection='linear', irreps=['3x0e', '3x0e+2x1e', '4x0e'], layers=2, lmax=1, **small),
              dict(Z=3, connection='nequip', channel=3, layers=2, lmax=1, **small), dict(Z=2, connection='nequip', channel=2, layers=3, lmax=1, parity=True, **small), dict(Z=2, connection='nequip', channel=2, layers=4, lmax=1, parity=True, **small)): test(**k)
    print(f'{good} of {total} networks have the expected number of redundant parameters')
