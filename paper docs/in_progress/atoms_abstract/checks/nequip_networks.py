"""NequIP networks built from the public code (nequip) with random weights, the Jacobian of the energies of the atoms, and the number of redundant parameters by the formulas of the paper."""
import warnings; warnings.filterwarnings('ignore')
import numpy as np, torch, gated
torch.serialization.add_safe_globals([slice])            # e3nn's own table of constants, inside the installed package
torch.set_default_dtype(torch.float64)
from e3nn import o3
from nequip.utils.global_state import set_global_state
from nequip.model import NequIPGNNModel
set_global_state()


def build(Z=4, layers=4, lmax=1, features=32, embed=None, parity=True, radial=(1, 128), bessel=8, seed=0):
    """Z elements, features: channels for every degree (a number, or one for every degree), embed: features of the embedding of the elements"""
    return NequIPGNNModel(seed=seed, model_dtype='float64', type_names=[f'X{i}' for i in range(Z)], r_max=6., num_layers=layers, l_max=lmax, parity=parity, num_features=features, type_embed_num_features=embed,
        radial_mlp_depth=radial[0], radial_mlp_width=radial[1], num_bessels=bessel, avg_num_neighbors=1., per_type_energy_scales=1., per_type_energy_shifts=0., do_derivatives=False, compile_mode='eager')


def cluster(n, Z, seed, box, cutoff=6., apart=1.6):
    """n atoms of random elements at random places in a box, at least so far apart"""
    k = np.random.default_rng(seed); pos = []
    while len(pos) < n:
        p = k.uniform(0, box, 3)
        if all(np.linalg.norm(p - x) > apart for x in pos): pos.append(p)
    pos = torch.tensor(np.array(pos)); z = torch.tensor(k.integers(0, Z, n)); d = torch.cdist(pos, pos); i, j = torch.where((d < cutoff) & (d > 0))
    return {'pos': pos, 'atom_types': z, 'edge_index': torch.stack([i, j]), 'batch': torch.zeros(n, dtype=torch.long), 'num_atoms': torch.tensor([n])}


def layers_of(model):
    m = model
    while not hasattr(m, 'layer0_convnet'): m = m.model if hasattr(m, 'model') else m.func
    return [getattr(m, f'layer{k}_convnet') for k in range(100) if hasattr(m, f'layer{k}_convnet')]


def irreps(x): return {str(i): sum(n for n, j in o3.Irreps(x) if j == i) for _, i in o3.Irreps(x)}


def redundant(model, Z):
    """the free moves of a NequIP network, by place"""
    L = []
    for t, K in enumerate(layers_of(model)):
        C = K.conv; tp = C.tp_scatter.tp; L.append(dict(ins=irreps(C.irreps_in['node_features']), outs=irreps(K.equivariant_nonlin.irreps_out), paths=[(str(tp.irreps_in1[i.i_in1].ir), str(tp.irreps_out[i.i_out].ir), tp.irreps_in1[i.i_in1].mul) for i in tp.instructions], radial=C.edge_mlp.dims[-2], sc=C.sc is not None))
    embed = layers_of(model)[0].conv.irreps_in['node_attrs'].dim; return gated.count(Z, embed, L, 'embedding', embed, ())


def parts_of(model):
    """the parts that gated_reduce.py changes"""
    m = model
    while not hasattr(m, 'layer0_convnet'): m = m.model if hasattr(m, 'model') else m.func
    last = lambda mlp: [l for l in mlp.mlp if hasattr(l, 'weight')][-1].weight
    return dict(attributes='embedding', embedding=m.type_embed.embed_module.weight, layers=[dict(linear_1=K.conv.linear_1, tp=K.conv.tp_scatter.tp, radial=last(K.conv.edge_mlp), linear_2=K.conv.linear_2, sc=K.conv.sc, gate=K.equivariant_nonlin) for K in layers_of(model)], readout=())


def jacobian(model, rows, Z, seed=10000, atoms=6, box=4.5, apart=1.6):
    ps = [p for p in model.parameters() if p.requires_grad]; out = []
    while len(out) < rows:
        e = model(cluster(atoms, Z, seed, box, apart=apart))['atomic_energy'].reshape(-1); seed += 1
        for i in range(len(e)): g = torch.autograd.grad(e[i], ps, retain_graph=i < len(e) - 1, allow_unused=True); out.append(torch.cat([torch.zeros(p.numel()) if a is None else a.reshape(-1) for a, p in zip(g, ps)]).numpy())
    return np.array(out)


def spectrum(J):
    """singular values of the Jacobian with columns of length one; a column that is only rounding counts as zero"""
    n = np.linalg.norm(J, axis=0); dead = n < 1e-12*np.median(n[n > 0]); J = np.where(dead, 0, J)/np.where(dead, 1, n); s = np.linalg.svd(np.linalg.qr(J, mode='r'), compute_uv=False); return np.maximum(s/s[0], 1e-17)
