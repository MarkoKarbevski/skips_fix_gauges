"""SevenNet networks built from the public code (sevenn) with random weights, the Jacobian of the energies of the atoms, and the number of redundant parameters by the formulas of the paper."""
import warnings; warnings.filterwarnings('ignore')
import numpy as np, torch, gated
torch.serialization.add_safe_globals([slice])            # e3nn's own table of constants, inside the installed package
torch.set_default_dtype(torch.float64)
from ase import Atoms
from e3nn import o3
import sevenn.train.dataload as dl
from sevenn.atom_graph_data import AtomGraphData
from sevenn.model_build import build_E3_equivariant_model
from sevenn.util import chemical_species_preprocess

ELEMENTS = ['H', 'C', 'N', 'O', 'F', 'Si', 'P', 'S', 'Cl', 'Br']


def build(Z=89, connection='linear', irreps=None, channel=128, layers=5, lmax=2, parity=False, radial=(64, 64), bessel=8, cutoff=5., seed=0, species=None, **more):
    """Z elements; connection: 'nequip' (self-connections with a matrix for every element) or 'linear'; irreps: channels in front of and behind every layer, or None for the same number for all; species: the elements, if not the first ones; more: further settings of the package"""
    torch.manual_seed(seed)
    c = dict(cutoff=cutoff, channel=channel, radial_basis=dict(radial_basis_name='bessel', bessel_basis_num=bessel), cutoff_function=dict(cutoff_function_name='poly_cut'), interaction_type='nequip', lmax=lmax, is_parity=parity, num_convolution_layer=layers,
        weight_nn_hidden_neurons=list(radial), act_radial='silu', act_scalar={'e': 'silu', 'o': 'tanh'}, act_gate={'e': 'silu', 'o': 'tanh'}, conv_denominator=1. if Z < 11 else 36., train_denominator=False, self_connection_type=connection, shift=0., scale=1., train_shift_scale=False,
        irreps_manual=irreps or False, lmax_edge=-1, lmax_node=-1, readout_as_fcn=False, use_bias_in_linear=False, _normalize_sph=True)
    from ase.data import chemical_symbols; c.update(chemical_species_preprocess(species or (ELEMENTS[:Z] if Z < 11 else chemical_symbols[1:Z + 1]))); c.update(more); return build_E3_equivariant_model(c)


def irreps(x): return {str(i): sum(n for n, j in o3.Irreps(x) if j == i) for _, i in o3.Irreps(x)}


def redundant(model, Z, connection):
    """the free moves of a SevenNet network, by place"""
    M = model._modules; L = []; T = sum(k.endswith('_convolution') for k in M)
    for t in range(T):
        C = M[f'{t}_convolution']; tp = C.convolution; L.append(dict(ins=irreps(tp.irreps_in1), outs=irreps(M[f'{t}_equivariant_gate'].gate.irreps_out), paths=[(str(tp.irreps_in1[i.i_in1].ir), str(tp.irreps_out[i.i_out].ir), tp.irreps_in1[i.i_in1].mul) for i in tp.instructions], radial=C.weight_nn_kwargs['hs'][-2], sc=True))
    n = M['reduce_input_to_hidden'].irreps_out.dim; return gated.count(Z, L[0]['ins']['0e'], L, 'one-hot' if connection == 'nequip' else 'none', 0, (n,))


def parts_of(model, connection):
    """the parts that gated_reduce.py changes"""
    M = model._modules; T = sum(k.endswith('_convolution') for k in M); L = []
    for t in range(T): C = M[f'{t}_convolution']; s = M[f'{t}_self_connection_intro']; L.append(dict(linear_1=M[f'{t}_self_interaction_1'].linear, tp=C.convolution, radial=list(C.weight_nn.parameters())[-1], linear_2=M[f'{t}_self_interaction_2'].linear, sc=s.fc_tensor_product if connection == 'nequip' else s.linear, gate=M[f'{t}_equivariant_gate'].gate))
    A, b = M['reduce_input_to_hidden'].linear, M['reduce_hidden_to_energy'].linear; E = M['onehot_to_feature_x'].linear; view = lambda l: torch.nn.Parameter(l.weight.data.view(l.irreps_in.dim, l.irreps_out.dim))
    for l in (A, b, E): l.weight.view_of = view(l)
    return dict(attributes='one-hot' if connection == 'nequip' else 'none', embedding=E.weight.view_of, layers=L, readout=(A.weight.view_of, b.weight.view_of))


def cluster(n, Z, seed, box, cutoff=5., apart=1.6):
    """n atoms of random elements at random places in a box, at least so far apart"""
    k = np.random.default_rng(seed); pos = []
    while len(pos) < n:
        p = k.uniform(0, box, 3)
        if all(np.linalg.norm(p - x) > apart for x in pos): pos.append(p)
    g = AtomGraphData.from_numpy_dict(dl.unlabeled_atoms_to_graph(Atoms([ELEMENTS[i] for i in k.integers(0, Z, n)], pos), cutoff))
    return g


def energies(model, g):
    """the energies of the atoms, in double precision (the package makes the one-hot vectors in single precision)"""
    double = lambda g: [g.__setitem__(k, g[k].double()) for k in list(g.keys()) if torch.is_tensor(g[k]) and g[k].is_floating_point()]
    double(g); g = model._preprocess(g)
    for k, f in model._modules.items():
        if k != 'force_output': g = f(g)
        if k == 'onehot_idx_to_onehot': double(g)
    return g['atomic_energy'].reshape(-1)


def jacobian(model, rows, Z, seed=10000, atoms=6, box=4.5):
    ps = [p for p in model.parameters() if p.requires_grad]; out = []; model.set_is_batch_data(False)
    while len(out) < rows:
        e = energies(model, cluster(atoms, Z, seed, box)); seed += 1
        for i in range(len(e)): d = torch.autograd.grad(e[i], ps, retain_graph=i < len(e) - 1, allow_unused=True); out.append(torch.cat([torch.zeros(p.numel()) if a is None else a.reshape(-1) for a, p in zip(d, ps)]).numpy())
    return np.array(out)


def spectrum(J):
    """singular values of the Jacobian with columns of length one; a column that is only rounding counts as zero"""
    n = np.linalg.norm(J, axis=0); dead = n < 1e-12*np.median(n[n > 0]); J = np.where(dead, 0, J)/np.where(dead, 1, n); s = np.linalg.svd(np.linalg.qr(J, mode='r'), compute_uv=False); return np.maximum(s/s[0], 1e-17)
