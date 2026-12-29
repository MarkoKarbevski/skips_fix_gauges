"""The exact reduction of released MACE models.  The numbers of the files are read without running code from them, put into networks built from the public code, and reduced.
Energies, forces and stresses of crystals (or molecules) with displaced atoms are compared before and after.

usage: python mace_released.py <folder with the model files> [names of models]      files: see README.md"""
from mace_reduce import *
import glob, os, sys, time
import read_released
from structures import crystals, molecules
from mace.calculators import MACECalculator

MODELS = {  # name: folder, design, learned density, highest degree of the hidden states, further settings
    'MACE-MP-0a small': ('mp0-small', 'skip', False, 0, {}), 'MACE-MP-0a medium': ('mp0-medium', 'skip', False, 1, {}), 'MACE-MP-0a large': ('mp0-large', 'skip', False, 2, {}),
    'MACE-MP, 256 channels': ('mp-2022-9', 'skip', False, 1, {}),
    'MACE-OFF23 small': ('off23-small', 'message', False, 0, {}), 'MACE-OFF23 medium': ('off23', 'message', False, 1, {}), 'MACE-OFF23 large': ('off23-large', 'message', False, 2, {}), 'MACE-OMAT-0 small': ('omat0-small', 'message', True, 0, dict(distance_transform='Agnesi', pair_repulsion=True)),
    'MACE-MPA-0 medium': ('mpa0', 'message', True, 1, dict(distance_transform='Agnesi', pair_repulsion=True)), 'MACE-OMAT-0 medium': ('omat0-medium', 'message', True, 1, dict(distance_transform='Agnesi', pair_repulsion=True)),
    'MACE-MP-0b small': ('mp0b-small', 'message', False, 0, dict(distance_transform='Agnesi', pair_repulsion=True)), 'MACE-MP-0b medium': ('mp0b-medium', 'message', False, 1, dict(distance_transform='Agnesi', pair_repulsion=True)),
    'MACE-MP-0b2 large': ('mp0b2-large', 'message', True, 2, dict(distance_transform='Agnesi', pair_repulsion=True)), 'MACE-MP-0b3 medium': ('mp0b3', 'message', True, 1, dict(distance_transform='Agnesi', pair_repulsion=True))}


def rebuild(path, design, density, L, more):
    """the public network with the numbers of a released file"""
    box = read_released.load(path); P = read_released.tensors(box); B = read_released.tensors(box, kinds=('_buffers',)); I = box._modules['interactions']._modules['0']
    Z = len(B['atomic_numbers']); c = P['node_embedding.linear.weight'].size//Z; q = P['readouts.1.linear_2.weight'].size
    m = build(design, Z, c, q, L, bessel=B['radial_embedding.bessel_fn.bessel_weights'].size, density=density, r_max=float(B['r_max']), atomic_numbers=B['atomic_numbers'].tolist(), atomic_energies=B['atomic_energies_fn.atomic_energies'].reshape(-1),
        avg_num_neighbors=float(I.avg_num_neighbors), atomic_inter_scale=float(B['scale_shift.scale'].reshape(-1)[0]), atomic_inter_shift=float(B['scale_shift.shift'].reshape(-1)[0]), **more)
    ours = dict(m.named_parameters()); assert list(ours) == list(P) and all(ours[k].shape == P[k].shape for k in P)
    with torch.no_grad():
        for k, p in ours.items(): p.copy_(torch.tensor(np.array(P[k])))
        for k, b in m.named_buffers():
            if k in B and b.is_floating_point() and b.numel() and not np.allclose(b.numpy().reshape(-1), B[k].reshape(-1), rtol=1e-6, atol=1e-9):
                print(f'      constant of the file taken: {k}, largest difference to the public code {np.abs(b.numpy().reshape(-1) - B[k].reshape(-1)).max():.1e}'); b.copy_(torch.tensor(np.array(B[k])).reshape(b.shape))
    return m, (Z, c, q, L)


def compare(a, b, atoms, show=False):
    """largest changes of the energy per atom (eV), of a force (eV/A) and of a stress (eV/A^3)"""
    rows = []; calc = [MACECalculator(models=[m], device='cpu', default_dtype='float64') for m in (a, b)]
    for name, at in atoms.items():
        at = at.copy(); at.rattle(0.05, seed=1); out = []
        for k in calc: at.calc = k; out.append((at.get_potential_energy()/len(at), at.get_forces().copy(), at.get_stress().copy() if at.cell.rank == 3 else np.zeros(6)))
        (e0, f0, s0), (e1, f1, s1) = out; rows.append((abs(e1 - e0), np.abs(f1 - f0).max(), np.abs(s1 - s0).max()))
        if show: print(f'      {name:12s} {len(at):3d} atoms, {e0:10.4f} eV per atom, largest force {np.abs(f0).max():6.2f} eV/A, changes ' + ' '.join(f'{x:.0e}' for x in rows[-1]), flush=True)
    return np.max(rows, axis=0)


if __name__ == '__main__':
    for name, (folder, design, density, L, more) in MODELS.items():
        if len(sys.argv) > 2 and name not in sys.argv[2:]: continue
        path = glob.glob(os.path.join(sys.argv[1], folder, '*.model'))[0]; m, (Z, c, q, L) = rebuild(path, design, density, L, more); N = sum(p.numel() for p in m.parameters()); count = redundant(design, Z, c, q, L); atoms = crystals() if Z > 50 else molecules()
        t = time.time(); r, F = reduce(m, design, Z, c, q, L); t = time.time() - t; k = sum(int(f.sum()) for f in F.values()); P = dict(r.named_parameters()); clean = all(bool(((P[n][f] == 0) | ((P[n][f] - 1).abs() < 1e-12)).all()) for n, f in F.items())
        print(f'{name}: {N:,} parameters, {k:,} fixed to 0 or 1 = {100*k/N:.1f} % ({"as many as" if k == sum(count.values()) else "NOT"} counted, {"all" if clean else "NOT all"} exactly 0 or 1), {t:.0f} s'); print('     ', {a: f'{b:,}' for a, b in count.items()})
        d = compare(m, r, atoms, True); print(f'      largest changes: energy per atom {d[0]:.0e} eV, force {d[1]:.0e} eV/A, stress {d[2]:.0e} eV/A^3', flush=True)
        if design == 'skip':                             # what training did to the part of the first skip that the network cannot see
            E, S = m.node_embedding.linear.weight.view(Z, c), m.interactions[0].skip_tp.weight.view(c, Z, c); u = S - torch.einsum('zi,zj->izj', E/(E**2).sum(1, keepdim=True), torch.einsum('zi,izj->zj', E, S)); f = u.flatten()/(1 - 1/c)**0.5
            print(f'      first skip: the unseen part has {100*float(u.norm()/S.norm()):.0f} % of the norm, standard deviation of its entries {float(f.std()):.3f}, kurtosis {float((f**4).mean()/f.var()**2):.2f}')
