"""GraphCast at small size: is anything else redundant?  Rank of the Jacobian of the forecast in all parameters, against the count of graphcast.py, and the reduction at the same size.
usage: python graphcast_small.py"""
import sys, time
import torch
from graph_networks import flat, jacobian, rank, split
import graphcast as gc

torch.set_default_dtype(torch.float64); torch.set_num_threads(1)


def start(shapes, seed):
    """random weights; the first layers are large, so that the outputs depend visibly on every parameter"""
    g = torch.Generator().manual_seed(seed); return torch.cat([(torch.randn(s, generator=g)*(.5 if len(s) == 1 else 3/s[0]**.5 if k.endswith('w0') else 1.3/s[0]**.5) + (1.3 if k.endswith('scale') else 0.)).reshape(-1) for k, s in shapes.items()])


for d, L in ((4, 3), (4, 4), (5, 3), (6, 3)):
    t = time.time(); F, C = 3 + 3, 2; s = gc.shapes(d, L, F, C); g = gc.random_globe(90, 60); X = [torch.randn(90, F - 3, generator=torch.Generator().manual_seed(i)) for i in range(25)]; f = lambda th: torch.cat([gc.forward(split(th, s), g, x, L).reshape(-1) for x in X]); th = start(s, 0); N = flat(s); never, basis = gc.count(d, L, F, C)
    q, fixed = gc.reduce(split(th, s), L); k = sum(int(v.sum()) for v in fixed.values()); y = f(th); y2 = f(torch.cat([q[k].reshape(-1) for k in s])); change = float((y - y2).abs().max()/y.abs().max())
    r, a, b = rank(jacobian(f, th)); print(f'd = {d}, {L} steps: {N} parameters, rank {r} ({a:.0e} | {b:.0e}): {N - r} redundant, counted {never} + {basis} = {never + basis}, fixed by the reduction {k}, change of the outputs {change:.0e}   {"ok" if N - r == never + basis == k and change < 1e-9 else "DIFFERENT"}   {time.time() - t:.0f} s', flush=True)
