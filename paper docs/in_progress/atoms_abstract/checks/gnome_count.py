"""The network of GNoME (Merchant et al., 2023): the NequIP design with 5 layers of 128 scalars, 64 vectors and 32 tensors of degree 2, all of even parity.  Its published size is 16.24 million parameters."""
from nequip_paper_networks import *

def gnome(Z=94, seed=0):
    ir = '128x0e+64x1e+32x2e'; torch.manual_seed(seed)
    c = Config.from_dict(dict(r_max=5., num_layers=5, chemical_embedding_irreps_out='128x0e', feature_irreps_hidden=ir, irreps_edge_sh='1x0e+1x1e+1x2e', conv_to_output_hidden_irreps_out='16x0e', nonlinearity_type='gate', nonlinearity_scalars={'e': 'silu', 'o': 'tanh'}, nonlinearity_gates={'e': 'silu', 'o': 'tanh'}, resnet=False,
        num_basis=8, BesselBasis_trainable=True, PolynomialCutoff_p=6, invariant_layers=2, invariant_neurons=64, avg_num_neighbors=1., use_sc=True, num_types=Z, type_names=[f'X{i}' for i in range(Z)]))
    return EnergyModel(c, initialize=False).double()


if __name__ == '__main__':
    Z = 94; m = gnome(); N = sum(p.numel() for p in m.parameters() if p.requires_grad); r = redundant(m, Z); k = sum(r.values()); print(f'{Z} elements: {N:,} parameters, {k:,} redundant = {100*k/N:.1f} %', r)
