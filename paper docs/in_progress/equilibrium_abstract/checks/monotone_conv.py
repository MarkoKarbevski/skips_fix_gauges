"""Small versions of the convolutional monotone equilibrium networks of Winston and Kolter (2020), built with their public code, and the number of redundant parameters.

Usage: python monotone_conv.py <folder with mon.py of github.com/locuslab/monotone_op_net>
Every layer is z = ReLU(zW + Ux) with W = -A'A + B - B' (their m = 1), where A and B are convolutions; the border of the state is set to zero.  The outputs are a matrix times the pooled (one resolution) or the coarsest (several resolutions) state."""
import importlib.util, os, sys
import numpy as np, torch
from equilibrium import rank, singular_values

torch.set_default_dtype(torch.float64)
spec = importlib.util.spec_from_file_location('mon', os.path.join(sys.argv[1], 'mon.py')); mon = importlib.util.module_from_spec(spec); spec.loader.exec_module(mon)
good = total = 0


def test(name, layer, shapes, features, expected, softmax, dout=3, seed=1, points=None):
    """the Jacobian of the outputs at the equilibria in all parameters of the layer and of the readout"""
    global good, total
    g = torch.Generator().manual_seed(seed); names = [k for k, _ in layer.named_parameters()]; sizes = [p.shape for p in layer.parameters()]
    with torch.no_grad():
        for k, p in layer.named_parameters(): p.copy_(torch.randn(p.shape, generator=g)*(.5 if p.ndim > 1 or 'bias' in k else 0.) + (0. if p.ndim > 1 or 'bias' in k else 1. + .3*torch.rand(p.shape, generator=g)))
    split = [int(np.prod(s)) for s in shapes]; f = features(torch.zeros(1, sum(split))).numel(); theta = torch.cat([p.detach().reshape(-1) for p in layer.parameters()] + [torch.randn(f*dout + dout, generator=g)]); cut = [int(np.prod(s)) for s in sizes]; border = 1

    def parts(z): return tuple(v.reshape(1, *s) for v, s in zip(z.reshape(-1).split(split), shapes))

    def step(t, z, x):
        w = torch.func.functional_call(layer, dict(zip(names, (v.reshape(s) for v, s in zip(t[:sum(cut)].split(cut), sizes)))), (x[None], *parts(z))); out = []
        for v in w: m = torch.zeros_like(v); m[:, :, border:-border, border:-border] = 1.; out.append((torch.relu(v)*m).reshape(-1))
        return torch.cat(out)

    def output(t, z): D = t[sum(cut):-dout].reshape(f, dout); y = features(z[None]).reshape(-1) @ D + t[-dout:]; return torch.log_softmax(y, -1) if softmax else y
    P, n = len(theta), sum(split); points = points or int(4*P/dout) + 60; rows = []; xs = 2.5*torch.randn(points, *layer.x_shape(1)[1:], generator=g)
    for x in xs:
        z = torch.zeros(n)
        for _ in range(400): z = .8*z + .2*step(theta, z, x)
        for _ in range(30):
            J = torch.func.jacrev(step, 1)(theta, z, x); r = step(theta, z, x) - z; z = z - torch.linalg.solve(J - torch.eye(n), r)
            if float(r.abs().max()) < 1e-13: break
        assert float((step(theta, z, x) - z).abs().max()) < 1e-11
        dz = torch.linalg.solve(torch.eye(n) - J, torch.func.jacrev(step, 0)(theta, z, x)); rows.append(torch.func.jacrev(output, 0)(theta, z) + torch.func.jacrev(output, 1)(theta, z) @ dz)
    sv = singular_values(torch.cat(rows)); r = rank(sv, 1e-11); ok = P - r == expected; good += ok; total += 1
    print(f'{name:78s} {P:4d} parameters, {P - r:3d} redundant, {expected:3d} expected, singular values {sv[r - 1]:.0e} | {sv[r] if r < P else 0:.0e}  {"" if ok else "DIFFERENT"}', flush=True)


def one(n, softmax, size=6):
    layer = mon.MONSingleConv(1, n, (size, size)); pool = lambda z: torch.nn.functional.avg_pool2d(z.reshape(-1, n, size, size), 2); f = n*(size//2)**2
    test(f'one resolution, {n} channels, {size} x {size}{", softmax" if softmax else ""}', layer, [(n, size, size)], pool, 5*n*n + 3 + softmax*(f + 1), softmax)


def several(channels, softmax, size=10):
    layer = mon.MONMultiConv(1, channels, size); shapes = [(c, s, s) for c, s in zip(channels, layer.conv_shp)]; c, s = channels[-1], layer.conv_shp[-1]; last = lambda z: z[:, -c*s*s:]; L = len(channels); dead = c*(s*s - (s - 2)**2)
    test(f'resolutions {tuple(layer.conv_shp)} with {channels} channels{", softmax" if softmax else ""}', layer, shapes, last, 5*sum(k*k for k in channels) + 3*L + 3*dead + softmax*(c*(s - 2)**2 + 1), softmax)


for n in (1, 2, 3): one(n, False)
one(2, True)
for channels in ((1, 2), (2, 2)): several(channels, False)
several((2, 2), True)
print(f'{good} of {total} networks have the expected number of redundant parameters')
