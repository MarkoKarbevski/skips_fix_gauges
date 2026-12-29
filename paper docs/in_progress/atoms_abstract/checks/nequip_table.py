"""The counts for public NequIP networks: the tutorial of the package and the four sizes of the foundation models."""
from nequip_networks import *

if __name__ == '__main__':
    for name, k in (('tutorial (C, H, O, Cu)', dict(Z=4, layers=4, lmax=1, features=32, radial=(2, 64))), ('size S', dict(Z=89, layers=2, lmax=1, features=[128, 64], embed=32, parity=False)), ('size M', dict(Z=89, layers=4, lmax=2, features=[128, 64, 32], embed=32, parity=False)),
                    ('size L', dict(Z=89, layers=6, lmax=3, features=[128, 64, 32, 32], embed=32, parity=False)), ('size XL', dict(Z=89, layers=6, lmax=4, features=[320, 96, 64, 32, 32], embed=32, parity=False)), ('size M, 2 elements', dict(Z=2, layers=4, lmax=2, features=[128, 64, 32], embed=32, parity=False)),
                    ('size L, 2 elements', dict(Z=2, layers=6, lmax=3, features=[128, 64, 32, 32], embed=32, parity=False)), ('size L, 5 elements', dict(Z=5, layers=6, lmax=3, features=[128, 64, 32, 32], embed=32, parity=False))):
        m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z']); r = sum(c.values()); print(f'{name}: {N:,} parameters, {r:,} redundant = {100*r/N:.1f} %', c, flush=True)
