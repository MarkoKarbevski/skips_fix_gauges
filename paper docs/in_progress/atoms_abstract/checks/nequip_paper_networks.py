"""The networks of the NequIP paper (Batzner et al., 2022), built from the public code of that time (nequip 0.6.1, same layers as version 0.3.3 of the paper).

usage: the folder with the unpacked nequip 0.6.1 goes into the environment variable NEQUIP_OLD.  Its only missing dependency, the sum over neighbours of torch_runstats, is replaced below."""
import os, sys, types, warnings; warnings.filterwarnings('ignore')
import numpy as np, torch, gated
torch.serialization.add_safe_globals([slice])            # e3nn's own table of constants, inside the installed package
torch.set_default_dtype(torch.float64)


def scatter(src, index, dim=0, dim_size=None, reduce='sum'): assert reduce == 'sum' and dim == 0; return torch.zeros((dim_size,) + src.shape[1:], dtype=src.dtype).index_add(0, index, src)


stand_in = types.ModuleType('torch_runstats'); stand_in.scatter = types.ModuleType('torch_runstats.scatter'); stand_in.scatter.scatter = stand_in.scatter.scatter_std = stand_in.scatter.scatter_mean = scatter; stand_in.RunningStats = stand_in.Reduction = object
sys.modules['torch_runstats'], sys.modules['torch_runstats.scatter'] = stand_in, stand_in.scatter; sys.path.insert(0, os.environ['NEQUIP_OLD'])
from e3nn import o3
from nequip.model._eng import EnergyModel, SimpleIrrepsConfig
from nequip.utils import Config


def build(Z, layers, lmax, features, last=16, parity=True, radial=(3, 64), bessel=8, seed=0):
    """Z elements, features: channels of every irrep, last: width of the first linear map behind the last layer"""
    torch.manual_seed(seed)
    c = Config.from_dict(dict(r_max=6., num_layers=layers, l_max=lmax, parity=parity, num_features=features, nonlinearity_type='gate', nonlinearity_scalars={'e': 'silu', 'o': 'tanh'}, nonlinearity_gates={'e': 'silu', 'o': 'tanh'}, resnet=False, num_basis=bessel, BesselBasis_trainable=True, PolynomialCutoff_p=6,
        invariant_layers=radial[0], invariant_neurons=radial[1], avg_num_neighbors=1., use_sc=True, num_types=Z, type_names=[f'X{i}' for i in range(Z)]))
    SimpleIrrepsConfig(c); c['conv_to_output_hidden_irreps_out'] = f'{last}x0e'; return EnergyModel(c, initialize=False).double()


def cluster(n, Z, seed, box, cutoff=6., apart=1.6):
    """n atoms of random elements at random places in a box, at least so far apart"""
    k = np.random.default_rng(seed); pos = []
    while len(pos) < n:
        p = k.uniform(0, box, 3)
        if all(np.linalg.norm(p - x) > apart for x in pos): pos.append(p)
    pos = torch.tensor(np.array(pos)); z = torch.tensor(k.integers(0, Z, n)); d = torch.cdist(pos, pos); i, j = torch.where((d < cutoff) & (d > 0))
    return {'pos': pos, 'atom_types': z, 'edge_index': torch.stack([i, j]), 'batch': torch.zeros(n, dtype=torch.long), 'ptr': torch.tensor([0, n])}


def irreps(x): return {str(i): sum(n for n, j in o3.Irreps(x) if j == i) for _, i in o3.Irreps(x)}


def redundant(model, Z):
    """the free moves, by place"""
    M = dict(model.named_children()); L = []
    for t in range(100):
        if f'layer{t}_convnet' not in M: break
        K = M[f'layer{t}_convnet']; C = K.conv; tp = C.tp; L.append(dict(ins=irreps(C.irreps_in['node_features']), outs=irreps(K.equivariant_nonlin.irreps_out), paths=[(str(tp.irreps_in1[i.i_in1].ir), str(tp.irreps_out[i.i_out].ir), tp.irreps_in1[i.i_in1].mul) for i in tp.instructions], radial=C.fc.hs[-2], sc=C.sc is not None))
    n = M['conv_to_output_hidden'].irreps_out['node_features'].dim; return gated.count(Z, L[0]['ins']['0e'], L, 'one-hot', 0, (n,))


def parts_of(model):
    """the parts that gated_reduce.py changes"""
    M = dict(model.named_children()); L = []
    for t in range(100):
        if f'layer{t}_convnet' not in M: break
        K = M[f'layer{t}_convnet']; C = K.conv; L.append(dict(linear_1=C.linear_1, tp=C.tp, radial=list(C.fc.parameters())[-1], linear_2=C.linear_2, sc=C.sc, gate=K.equivariant_nonlin))
    A, b, E = M['conv_to_output_hidden'].linear, M['output_hidden_to_scalar'].linear, M['chemical_embedding'].linear; view = lambda l: torch.nn.Parameter(l.weight.data.view(-1, l.irreps_out.dim))
    for l in (A, b, E): l.weight.view_of = view(l)
    return dict(attributes='one-hot', embedding=E.weight.view_of, layers=L, readout=(A.weight.view_of, b.weight.view_of))


def jacobian(model, rows, Z, seed=10000, atoms=6, box=4.5):
    ps = [p for p in model.parameters() if p.requires_grad]; out = []
    while len(out) < rows:
        e = model(cluster(atoms, Z, seed, box))['atomic_energy'].reshape(-1); seed += 1
        for i in range(len(e)): g = torch.autograd.grad(e[i], ps, retain_graph=i < len(e) - 1, allow_unused=True); out.append(torch.cat([torch.zeros(p.numel()) if a is None else a.reshape(-1) for a, p in zip(g, ps)]).numpy())
    return np.array(out)


def spectrum(J):
    """singular values of the Jacobian with columns of length one; a column that is only rounding counts as zero"""
    n = np.linalg.norm(J, axis=0); dead = n < 1e-12*np.median(n[n > 0]); J = np.where(dead, 0, J)/np.where(dead, 1, n); s = np.linalg.svd(np.linalg.qr(J, mode='r'), compute_uv=False); return np.maximum(s/s[0], 1e-17)
