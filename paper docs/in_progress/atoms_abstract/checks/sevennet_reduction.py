"""Exact reductions of SevenNet networks with random weights: the same energies, and as many fixed entries as the formulas count."""
from sevennet_networks import *
from gated_reduce import check

if __name__ == '__main__':
    good = total = 0; torch.set_num_threads(1); small = dict(radial=(5,), bessel=4)
    big = ['128x0e'] + ['128x0e+64x1e+32x2e']*4 + ['128x0e']
    for name, k in (('', dict(Z=3, connection='linear', irreps=['4x0e', '4x0e+3x1e+2x2e', '4x0e+3x1e+2x2e', '4x0e'], layers=3, lmax=2, **small)), ('', dict(Z=2, connection='linear', irreps=['3x0e', '4x0e+3x1e', '4x0e'], layers=2, lmax=1, **small)), ('', dict(Z=4, connection='linear', irreps=['3x0e', '3x0e+2x1e', '4x0e'], layers=2, lmax=1, **small)),
                    ('', dict(Z=3, connection='nequip', channel=3, layers=2, lmax=1, **small)), ('', dict(Z=2, connection='nequip', channel=2, layers=3, lmax=1, parity=True, **small)), ('', dict(Z=2, connection='nequip', channel=2, layers=4, lmax=1, parity=True, **small)),
                    ('size of SevenNet-0: ', dict(Z=89, connection='linear', irreps=big, layers=5, lmax=2)), ('the same size with a matrix for every element: ', dict(Z=89, connection='nequip', irreps=big, layers=5, lmax=2))):
        m = build(**k, seed=3); m.set_is_batch_data(False); e = sum(redundant(m, k['Z'], k['connection']).values()); N, n, ok, d = check(m, parts_of(m, k['connection']), lambda m, x: energies(m, x.clone()).detach(), [cluster(12, min(k['Z'], len(ELEMENTS)), s, 6.) for s in range(5)], e); ok = ok and d < 1e-9; good += ok; total += 1
        print(f'{name}{k}: {N:,} parameters, {n:,} fixed to 0 or 1, {e:,} expected, relative change of the energies {d:.0e} {"" if ok else "WRONG"}', flush=True)
    print(f'{good} of {total} reductions keep the function and fix the expected number of entries')
