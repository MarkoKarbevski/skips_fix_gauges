"""The share of redundant parameters against the number of elements, for the settings of public models.  The counts are proven lower bounds; for few elements more can be redundant.

usage: python elements.py mace      (environment with mace-torch)
       python elements.py nequip    (environment with nequip and sevenn)"""
import sys

if __name__ == '__main__':
    Zs = [1, 2, 3, 4, 5, 7, 10, 15, 20, 30, 45, 60, 89]
    if sys.argv[1] == 'mace':
        from mace_networks import *
        for name, design, density in (('MACE-MP-0a medium', 'skip', False), ('MACE-MPA-0 medium', 'message', True)):
            N = [sum(p.numel() for p in build(design, Z, 128, 16, 1, density=density).parameters()) for Z in (1, 2)]
            for Z in Zs: n = N[0] + (Z - 1)*(N[1] - N[0]); print(f'{name}: {Z} elements, {n} parameters, {sum(redundant(design, Z, 128, 16, 1).values())} redundant')
    else:
        import nequip_networks as nq, sevennet_networks as sn
        big = ['128x0e'] + ['128x0e+64x1e+32x2e']*4 + ['128x0e']
        for name, make, count in (('NequIP-OAM-L', lambda Z: nq.build(Z=Z, layers=6, lmax=3, features=[128, 64, 32, 32], embed=32, parity=False), nq.redundant), ('SevenNet-0', lambda Z: sn.build(Z=Z, connection='linear', irreps=big), lambda m, Z: sn.redundant(m, Z, 'linear'))):
            for Z in Zs: m = make(Z); print(f'{name}: {Z} elements, {sum(p.numel() for p in m.parameters() if p.requires_grad)} parameters, {sum(count(m, Z).values())} redundant', flush=True)
