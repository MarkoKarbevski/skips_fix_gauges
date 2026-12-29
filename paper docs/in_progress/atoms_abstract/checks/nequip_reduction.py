"""Exact reductions of NequIP networks with random weights: the same energies, and as many fixed entries as the formulas count."""
from nequip_networks import *
from gated_reduce import check

if __name__ == '__main__':
    good = total = 0; torch.set_num_threads(1)
    for name, k in (('', dict(Z=3, layers=2, lmax=1, features=4, embed=2, parity=False, radial=(1, 6))), ('', dict(Z=2, layers=3, lmax=1, features=4, embed=6, parity=True, radial=(1, 6))), ('', dict(Z=5, layers=3, lmax=2, features=[6, 4, 3], embed=4, parity=False, radial=(2, 6))), ('', dict(Z=3, layers=4, lmax=2, features=4, embed=4, parity=True, radial=(1, 6))),
                    ('tutorial: ', dict(Z=4, layers=4, lmax=1, features=32, radial=(2, 64))), ('size S: ', dict(Z=89, layers=2, lmax=1, features=[128, 64], embed=32, parity=False)), ('size M: ', dict(Z=89, layers=4, lmax=2, features=[128, 64, 32], embed=32, parity=False)),
                    ('size L: ', dict(Z=89, layers=6, lmax=3, features=[128, 64, 32, 32], embed=32, parity=False)), ('size L for 5 elements: ', dict(Z=5, layers=6, lmax=3, features=[128, 64, 32, 32], embed=32, parity=False))):
        m = build(**k, seed=3); e = sum(redundant(m, k['Z']).values()); N, n, ok, d = check(m, parts_of(m), lambda m, x: m({**x})['atomic_energy'].detach().reshape(-1), [cluster(12, k['Z'], s, 6.) for s in range(5)], e); ok = ok and d < 1e-9; good += ok; total += 1
        print(f'{name}{k}: {N:,} parameters, {n:,} fixed to 0 or 1, {e:,} expected, relative change of the energies {d:.0e} {"" if ok else "WRONG"}', flush=True)
    print(f'{good} of {total} reductions keep the function and fix the expected number of entries')
