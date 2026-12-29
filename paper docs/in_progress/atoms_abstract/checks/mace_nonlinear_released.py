"""The exact reduction of the released MACE-MH-1.  The numbers of the file are read without running code from it, put into the network built from the public code, and reduced.
Energies, forces and stresses are compared before and after, for each of the six heads.

usage: python mace_nonlinear_released.py <folder with the model files>"""
from mace_nonlinear_reduce import *
from structures import crystals, molecules
from mace.calculators import MACECalculator
import glob, os, sys, read_released


def released(path):
    box = read_released.load(path); P = read_released.tensors(box); B = read_released.tensors(box, kinds=('_buffers',)); k = dict(Z=89, h=512, e=128, q=16, L=1, heads=6, radial=(64, 64, 64), bessel=10, lmax=3, correlation=3)
    more = dict(atomic_numbers=B['atomic_numbers'].tolist(), atomic_energies=np.array(B['atomic_energies_fn.atomic_energies']), avg_num_neighbors=30., atomic_inter_scale=B['scale_shift.scale'].tolist(), atomic_inter_shift=B['scale_shift.shift'].tolist(), distance_transform='Agnesi', pair_repulsion=True)
    m = build_gated(**k, **more); m.heads = list(box.heads); ours = dict(m.named_parameters()); assert list(ours) == list(P) and all(ours[n].numel() == P[n].size for n in P)
    with torch.no_grad():
        for n, p in ours.items(): p.copy_(torch.tensor(np.array(P[n])).reshape(p.shape))
        for n, b in m.named_buffers():
            if n in B and b.is_floating_point() and b.numel() and not np.allclose(b.numpy().reshape(-1), B[n].reshape(-1), rtol=1e-6, atol=1e-9): print(f'      constant of the file taken: {n}, largest difference to the public code {np.abs(b.numpy().reshape(-1) - B[n].reshape(-1)).max():.1e}'); b.copy_(torch.tensor(np.array(B[n])).reshape(b.shape))
    return m, k


if __name__ == '__main__':
    m, k = released(glob.glob(os.path.join(sys.argv[1], 'mh1', '*.model'))[0]); r, F = reduce_gated(m, **k); N = sum(p.numel() for p in m.parameters()); c = sum(int(f.sum()) for f in F.values()); count = redundant_gated(**k); P = dict(r.named_parameters()); clean = all(bool(((P[n][f] == 0) | ((P[n][f] - 1).abs() < 1e-12)).all()) for n, f in F.items())
    print(f'MACE-MH-1: {N:,} parameters, {c:,} fixed to 0 or 1 = {100*c/N:.1f} % ({"as many as" if c == sum(count.values()) else "NOT"} counted, {"all" if clean else "NOT all"} exactly 0 or 1)', {a: f'{b:,}' for a, b in count.items()}, flush=True); worst = np.zeros(3)
    for head in m.heads:
        calc = [MACECalculator(models=[x], device='cpu', default_dtype='float64', head=head) for x in (m, r)]; big = np.zeros(3)
        for name, at in {**crystals(), **molecules()}.items():
            if len(at) > 16: continue
            at.rattle(0.05, seed=1); out = []
            for x in calc: at.calc = x; out.append((at.get_potential_energy()/len(at), at.get_forces().copy(), at.get_stress().copy() if at.cell.rank == 3 else np.zeros(6)))
            (e0, f0, s0), (e1, f1, s1) = out; big = np.maximum(big, (abs(e1 - e0), np.abs(f1 - f0).max(), np.abs(s1 - s0).max()))
            if name in ('MgO', 'CH3CONH2'): print(f'      head {head}, {name}: {e0:.4f} eV per atom, largest force {np.abs(f0).max():.2f} eV/A')
        print(f'      head {head}: largest changes: energy per atom {big[0]:.0e} eV, force {big[1]:.0e} eV/A, stress {big[2]:.0e} eV/A^3', flush=True); worst = np.maximum(worst, big)
    print(f'      largest changes: energy per atom {worst[0]:.0e} eV, force {worst[1]:.0e} eV/A, stress {worst[2]:.0e} eV/A^3')
