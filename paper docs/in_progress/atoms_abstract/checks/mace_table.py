"""The counts for all public MACE files at hand, with the sizes read from the files, and for the network of the MACE paper.

usage: python mace_table.py <folder with the model files>      files: see README.md"""
from mace_networks import *
import glob, os, sys
import read_released

DESIGN = {'RealAgnosticResidualInteractionBlock': 'skip', 'RealAgnosticDensityResidualInteractionBlock': 'skip', 'RealAgnosticInteractionBlock': 'message', 'RealAgnosticDensityInteractionBlock': 'message'}


def line(name, N, design, Z, c, q, L):
    r = redundant(design, Z, c, q, L); k = sum(r.values()); print(f'{name}: design {design!r}, {Z} elements, {c} channels, readout {q}, L = {L}: {N:,} parameters, {k:,} redundant = {100*k/N:.1f} %, {N - k:,} left', {a: f'{b:,}' for a, b in r.items()}, flush=True)


if __name__ == '__main__':
    k = dict(Z=3, c=256, q=16, L=2, bessel=8); N = sum(p.numel() for p in build('skip', **k).parameters()); k.pop('bessel'); line('network of the MACE paper for acetylacetone', N, 'skip', **k)
    for path in sorted(glob.glob(os.path.join(sys.argv[1], '*', '*.model'))):
        box = read_released.load(path); P = read_released.tensors(box); B = read_released.tensors(box, kinds=('_buffers',)); kinds = [type(i).origin.split('.')[-1] for i in box._modules['interactions']._modules.values()]; N = sum(v.size for v in P.values()); name = os.path.basename(path)
        if kinds[0] not in DESIGN: print(f'{name}: {kinds}, {N:,} parameters, other design'); continue
        Z = len(B['atomic_numbers']); c = P['node_embedding.linear.weight'].size//Z; q = P['readouts.1.linear_2.weight'].size; L = P['products.0.linear.weight'].size//c**2 - 1; density = 'Density' in kinds[0]
        assert DESIGN[kinds[1]] == 'skip' and len(kinds) == 2; design = DESIGN[kinds[0]]; ours = {n: tuple(p.shape) for n, p in build(design, Z, c, q, L, bessel=B['radial_embedding.bessel_fn.bessel_weights'].size, density=density).named_parameters()}
        assert ours == {n: v.shape for n, v in P.items()}, 'the public code gives other sizes'; line(name + (' (learned density)' if density else ''), N, design, Z, c, q, L)
