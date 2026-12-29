"""Functional dimension of small Allegro networks (the rank of the Jacobian), compared with the formulas, and the counts for public sizes."""
from allegro_networks import *
import time
good = total = 0


def test(rows=2., atoms=6, box=4.5, apart=.4, **k):
    global good, total
    t = time.time(); m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z']); s = spectrum(jacobian(m, rows*N, k['Z'], atoms=atoms, box=box, apart=apart)); r = int(np.argmax(s[:-1]/s[1:])) + 1; e = sum(c.values()); ok = N - r == e; good += ok; total += 1
    print(f'{k}: {N} parameters, {N - r} redundant, {e} expected {c}, singular values {s[r - 1]:.0e} | {s[r]:.0e} {"" if ok else "DIFFERENT"} {time.time() - t:.0f} s', flush=True)


if __name__ == '__main__':
    for k in (dict(Z=3, layers=2, lmax=1, scalars=4, tensors=2, bessel=4), dict(Z=2, layers=1, lmax=1, scalars=4, tensors=3, bessel=4), dict(Z=3, layers=2, lmax=1, scalars=3, tensors=2, embed=4, width=4, bessel=4, parity=False), dict(Z=2, layers=2, lmax=1, scalars=4, tensors=2, bessel=2, embed=8),
              dict(Z=2, layers=2, lmax=2, scalars=4, tensors=2, spline=(4, 3)), dict(Z=2, layers=3, lmax=1, scalars=3, tensors=2, spline=(4, 3), width=4)): test(**k)
    print(f'{good} of {total} networks have the expected number of redundant parameters')
    for name, k in (('tutorial (C, H, O)', dict(Z=3, layers=2, lmax=1, scalars=64, tensors=32)),):
        m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z']); print(f'{name}: {N:,} parameters, {sum(c.values()):,} redundant = {100*sum(c.values())/N:.1f} %', c, flush=True)
    for name, k in (('Allegro-OAM-S', dict(layers=3, lmax=2, scalars=128, width=512, depth=1)), ('Allegro-OAM-M', dict(layers=5, lmax=2, scalars=256, width=1024, depth=1)), ('Allegro-OAM-L', dict(layers=5, lmax=3, scalars=256, width=1024, depth=2))):
        m = build(Z=89, tensors=64, bessel=12, embed=512, first=512, readout=128, parity=False, **k); N = sum(p.numel() for p in m.parameters() if p.requires_grad) + 12; c = redundant(m, 89); print(f'{name}: {N:,} parameters, {sum(c.values()):,} redundant = {100*sum(c.values())/N:.1f} %', c, flush=True)     # + 12: trained frequencies
