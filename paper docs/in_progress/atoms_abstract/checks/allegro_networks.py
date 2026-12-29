"""Allegro networks built from the public code (nequip-allegro) with random weights, the Jacobian of the energies of the atoms, and the number of redundant parameters by the formulas of the paper."""
from nequip_networks import *
from gated import state
from allegro.model import AllegroModel


def build(Z=3, layers=2, lmax=1, scalars=64, tensors=32, width=None, parity=True, bessel=8, embed=None, spline=None, readout=None, depth=1, first=None, seed=0):
    """Z elements, scalars and tensors: channels of the two tracks, width: hidden units of the scalar networks, first: of the first one, spline: (number, span) of the splines for every pair of elements, or None for Bessel functions times embeddings of the elements"""
    w = width or scalars; e = dict(_target_='allegro.nn.TwoBodyBesselScalarEmbed', num_bessels=bessel, bessel_trainable=False, polynomial_cutoff_p=6) if spline is None else dict(_target_='allegro.nn.TwoBodySplineScalarEmbed', num_splines=spline[0], spline_span=spline[1])
    return AllegroModel(seed=seed, model_dtype='float64', type_names=[f'X{i}' for i in range(Z)], r_max=6., l_max=lmax, parity=parity, radial_chemical_embed=e, radial_chemical_embed_dim=embed or scalars, scalar_embed_mlp_hidden_layers_depth=1, scalar_embed_mlp_hidden_layers_width=first or w, num_layers=layers, num_scalar_features=scalars,
        num_tensor_features=tensors, allegro_mlp_hidden_layers_depth=depth, allegro_mlp_hidden_layers_width=w, readout_mlp_hidden_layers_depth=1, readout_mlp_hidden_layers_width=readout or w, avg_num_neighbors=1., per_type_energy_scales=1., per_type_energy_shifts=0., do_derivatives=False, compile_mode='eager')


def parts(model):
    m = model
    while not hasattr(m, 'allegro'): m = m.model if hasattr(m, 'model') else m.func
    return m


def redundant(model, Z):
    """the free moves of an Allegro network, by place"""
    M = parts(model); A = M.allegro; S, T, L = A.num_scalar_features, A.num_tensor_features, A.num_layers; first = lambda mlp: mlp.dims[1]; w0 = M.scalar_embed_mlp.mlp_module.dims[1]; w = [first(l) for l in A.latents]; r = first(M.edge_readout.mlp_module); n = len(A.tps[0].irreps_in2); out = {}
    out['scalar features'] = state(w0, S, M.tensor_embed.env_embed_linear.dims[-1] + A.first_layer_env_embed_projection.dims[-1]) + state(S, S, sum(w) + r) + sum(state(A.latents[k].dims[-2], S, sum(w[k + 1:]) + r) for k in range(L))
    out['scales'] = n*T + L*n*T + sum(len(tp.irreps_out)*T for tp in A.tps)
    E = M.radial_chemical_embed
    if hasattr(E, 'spline'): out['embedding of the elements'] = state(Z*Z*E.spline.num_splines, E.spline.num_channels, w0)
    else:
        h, b = E.type_embed.center_embed.embedding_dim, E.type_embed.basis_linear.dims[0]
        if h <= (Z - 1)*(b - 1): out['embedding of the elements'] = 4*h
        else: assert h >= Z*b; out['embedding of the elements'] = 2*(Z*h + b*h + h*w0 - Z*b*w0) + b*w0
    return out
