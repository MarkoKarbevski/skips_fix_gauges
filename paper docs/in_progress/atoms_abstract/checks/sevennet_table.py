"""The counts for public SevenNet networks and for the default settings of the package."""
from sevennet_networks import *

if __name__ == '__main__':
    big = ['128x0e'] + ['128x0e+64x1e+32x2e']*4 + ['128x0e']
    for name, k in (('SevenNet-0', dict(Z=89, connection='linear', irreps=big)), ('SevenNet-0 with a matrix for every element', dict(Z=89, connection='nequip', irreps=big)), ('default settings, 3 elements', dict(Z=3, connection='nequip', channel=32, layers=3, lmax=1, parity=True)), ('example of the package, 3 elements', dict(Z=3, connection='nequip', channel=32, layers=3, lmax=2, parity=False))):
        m = build(**k); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, k['Z'], k['connection']); r = sum(c.values()); print(f'{name}: {N:,} parameters, {r:,} redundant = {100*r/N:.1f} %', c, flush=True)
