"""Functional dimension of small versions of the networks of the NequIP paper, and the counts for the sizes of the paper."""
from nequip_paper_networks import *
import time
good = total = 0


def test(rows=2., atoms=6, box=4.5, **k):
    global good, total
    t = time.time(); m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z']); s = spectrum(jacobian(m, rows*N, k['Z'], atoms=atoms, box=box)); r = int(np.argmax(s[:-1]/s[1:])) + 1; e = sum(c.values()); ok = N - r == e; good += ok; total += 1
    print(f'{k}: {N} parameters, {N - r} redundant, {e} expected {c}, singular values {s[r - 1]:.0e} | {s[r]:.0e} {"" if ok else "DIFFERENT"} {time.time() - t:.0f} s', flush=True)


if __name__ == '__main__':
    small = dict(radial=(1, 4), bessel=4)
    for k in (dict(Z=2, layers=2, lmax=1, features=2, last=2, **small), dict(Z=3, layers=2, lmax=1, features=3, last=2, parity=False, **small), dict(Z=2, layers=3, lmax=1, features=2, last=2, **small), dict(Z=2, layers=2, lmax=2, features=2, last=2, **small)): test(**k)
    print(f'{good} of {total} networks have the expected number of redundant parameters')
    for name, k in (('MD-17, aspirin (3 elements)', dict(Z=3, layers=5, lmax=3, features=64)), ('water (2 elements)', dict(Z=2, layers=6, lmax=2, features=32)), ('formate on copper (4 elements)', dict(Z=4, layers=6, lmax=2, features=32)), ('LiPS (3 elements)', dict(Z=3, layers=6, lmax=2, features=32))):
        m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z']); print(f'{name}: {N:,} parameters, {sum(c.values()):,} redundant = {100*sum(c.values())/N:.1f} %', c, flush=True)
