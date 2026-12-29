"""Exact reductions of the networks of the NequIP paper with random weights: the same energies, and as many fixed entries as the formulas count."""
from nequip_paper_networks import *
from gated_reduce import check
from gnome_count import gnome

if __name__ == '__main__':
    good = total = 0; torch.set_num_threads(1)
    for name, k in (('', dict(Z=3, layers=2, lmax=1, features=3, last=2, parity=False, radial=(1, 5), bessel=4)), ('', dict(Z=2, layers=3, lmax=1, features=3, last=2, parity=True, radial=(1, 5), bessel=4)), ('', dict(Z=2, layers=4, lmax=2, features=2, last=1, parity=True, radial=(1, 5), bessel=4)),
                    ('aspirin: ', dict(Z=3, layers=5, lmax=3, features=64, last=16, parity=True, radial=(3, 64), bessel=8)), ('water: ', dict(Z=2, layers=6, lmax=2, features=32)), ('formate on copper: ', dict(Z=4, layers=6, lmax=2, features=32)), ('LiPS: ', dict(Z=3, layers=6, lmax=2, features=32)), ('GNoME: ', dict(Z=94))):
        m = gnome(seed=3) if k['Z'] == 94 else build(**k, seed=3); e = sum(redundant(m, k['Z']).values()); N, n, ok, d = check(m, parts_of(m), lambda m, x: m({**x})['atomic_energy'].detach().reshape(-1), [cluster(12, k['Z'], s, 6.) for s in range(5)], e); ok = ok and d < 1e-9; good += ok; total += 1
        print(f'{name}{k}: {N:,} parameters, {n:,} fixed to 0 or 1, {e:,} expected, relative change of the energies {d:.0e} {"" if ok else "WRONG"}', flush=True)
    print(f'{good} of {total} reductions keep the function and fix the expected number of entries')
