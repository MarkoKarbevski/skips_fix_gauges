"""The exact reduction of the released SevenNet-0 (11 July 2024).  The numbers of the file are read without running code from it, put into the network built from the public code, and reduced.
Energies, forces and stresses of crystals with displaced atoms are compared before and after.

usage: python sevennet_released.py <checkpoint_sevennet_0.pth>"""
from sevennet_networks import *
from gated_reduce import reduce
from structures import crystals
import sys, read_released


def released(path):
    """the public network with the numbers of the released file"""
    d = read_released.load(path); c, P = d['config'], d['model_state_dict']; assert c['self_connection_type'] == 'linear' and not c['readout_as_fcn']
    m = build(89, 'linear', c['irreps_manual'], c['channel'], c['num_convolution_layer'], c['lmax'], c['is_parity'], tuple(c['weight_nn_hidden_neurons']), c['radial_basis']['bessel_basis_num'], c['cutoff'], species=list(c['chemical_species']), cutoff_function={k: c['cutoff_function'][k] for k in ('cutoff_function_name', 'cutoff_on')},
        conv_denominator=[1.]*c['num_convolution_layer'], use_species_wise_shift_scale=True, shift=[0.]*89, scale=[1.]*89)
    S = {k: v for k, v in m.state_dict().items()}; used = set()
    with torch.no_grad():
        for k, v in S.items():
            if k in P: assert v.numel() == P[k].size, k; v.copy_(torch.tensor(np.array(P[k])).double().reshape(v.shape)); used.add(k)
            else: print('      not in the file:', k, tuple(v.shape))
    print('      in the file only:', [k for k in P if k not in used and P[k].size and 'w3j' not in k and 'output_mask' not in k]); return m


def outputs(model, atoms):
    """energy per atom (eV), forces (eV/A) and stress (eV/A^3)"""
    g = AtomGraphData.from_numpy_dict(dl.unlabeled_atoms_to_graph(atoms, 5.)); model.set_is_batch_data(False)
    double = lambda g: [g.__setitem__(k, g[k].double()) for k in list(g.keys()) if torch.is_tensor(g[k]) and g[k].is_floating_point()]
    double(g); g = model._preprocess(g)
    for k, f in model._modules.items():
        g = f(g)
        if k == 'onehot_idx_to_onehot': double(g)
    return float(g['inferred_total_energy'].detach())/len(atoms), g['inferred_force'].detach().numpy(), g['inferred_stress'].detach().numpy()


if __name__ == '__main__':
    m = released(sys.argv[1]); N = sum(p.numel() for p in m.parameters() if p.requires_grad); c = redundant(m, 89, 'linear'); X = crystals(); [a.rattle(0.05, seed=1) for a in X.values()]; before = {k: outputs(m, a) for k, a in X.items()}
    P = parts_of(m, 'linear'); masks = reduce(P); k = sum(int(f.sum()) for f in masks.values()); views = [P['embedding'], *P['readout']] + [p for L in P['layers'] for p in [L['radial'], L['linear_1'].weight, L['linear_2'].weight, L['sc'].weight]]
    clean = all(bool(((p.data[masks[id(p)]] == 0) | ((p.data[masks[id(p)]] - 1).abs() < 1e-12)).all()) for p in views if id(p) in masks); assert {id(p) for p in views} >= set(masks)
    print(f'SevenNet-0: {N:,} parameters, {k:,} fixed to 0 or 1 = {100*k/N:.1f} % ({"as many as" if k == sum(c.values()) else "NOT"} counted, {"all" if clean else "NOT all"} exactly 0 or 1)', c); worst = np.zeros(3)
    for n, a in X.items():
        (e0, f0, s0), (e1, f1, s1) = before[n], outputs(m, a); d = abs(e1 - e0), np.abs(f1 - f0).max(), np.abs(s1 - s0).max(); worst = np.maximum(worst, d); print(f'      {n:12s} {len(a):3d} atoms, {e0:10.4f} eV per atom, largest force {np.abs(f0).max():6.2f} eV/A, changes ' + ' '.join(f'{x:.0e}' for x in d))
    print(f'      largest changes: energy per atom {worst[0]:.0e} eV, force {worst[1]:.0e} eV/A, stress {worst[2]:.0e} eV/A^3')
