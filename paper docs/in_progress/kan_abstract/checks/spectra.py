"""The numbers of Figure 2.
(a) singular values of the Jacobian for four networks with 288 parameters: KANs [3, 3, 3, 3, 3] with G = K = 3, and MLP networks of width 3 with 3 blocks of 15 hidden units between two matrices, each without skips and with identity skips.
(b) how strongly a KAN layer fixes the basis, the scale and the origin of the hidden values that it reads, for finer and finer grids."""
from kan_layers import *

I = 'identity'
spline = lambda skip: [Layer('spline', 3, 3, 3, 3, skip=skip if i < 3 else None) for i in range(4)]
mlp = lambda skip: [Layer('matrix', 3, 3)] + [Layer('mlp', 3, 3, 15, skip=skip) for _ in range(3)] + [Layer('matrix', 3, 3)]
out = {}
for name, L in (('KAN, no skips', lambda: spline(None)), ('KAN, identity skips', lambda: spline(I)), ('MLP, no skips', lambda: mlp(None)), ('MLP, identity skips', lambda: mlp(I))):
    curves, seed = [], 0
    while len(curves) < 20:
        seed += 1; net = Net(L(), seed, inputs=.6 if I in name else 1.)
        if not net.covers(): continue
        curves.append(singular_values(net.jacobian(net.sample())).numpy())
    P, e = len(net.flat()), net.redundant(); s = np.stack(curves); out[name] = s; ranks = sorted({int((c > 1e-12).sum()) for c in s})
    print(f'{name:22s} {P} parameters, {e} redundant by the formula, functional dimension {P - e}; ranks of {len(s)} draws {ranks}; smallest s_r {s[:, P - e - 1].min():.0e}, largest s_r+1 {s[:, P - e].max():.0e}', flush=True)


def left(G, K, seed, n=401):
    """two hidden values h_1, h_2 in [-1, 1], read by phi_1 and phi_2, splines plus a SiLU fitted to smooth functions (sums of four cosines).  If h moves by dh, the next layer moves by phi_1'(h_1) dh_1 + phi_2'(h_2) dh_2.
    The part of this motion that no change of the functions phi_1 and phi_2 can cancel, relative to the motion, on n x n points:
    basis: dh = (h_2, -h_1);  scale: dh = (h_1, 0);  origin: dh = (1, 0)"""
    g = np.random.default_rng(seed); s = torch.linspace(-1, 1, n).clamp(max=1 - 1e-12); B = lambda x: torch.cat([bsplines(x, G, K), silu(x)[:, None]], 1); D = []
    for _ in range(2):
        a, w, p = g.normal(size=4), g.uniform(.5, 4, 4), g.uniform(0, 2*np.pi, 4); c = torch.linalg.lstsq(B(s), sum(a[i]*torch.cos(w[i]*s + p[i]) for i in range(4))[:, None], driver='gelsd').solution[:, 0]
        x = s.clone().requires_grad_(True); D.append(torch.autograd.grad((B(x) @ c).sum(), x)[0].detach())
    Q = torch.linalg.qr(B(s))[0]; rest = lambda y: y - Q @ (Q.T @ y); one = lambda y: float(rest(y).norm()/y.norm())
    M = torch.outer(D[0], s) - torch.outer(s, D[1]); r, a, b = M - M.mean(1, keepdim=True) - M.mean(0, keepdim=True) + M.mean(), M.mean(1), M.mean(0)
    return float(((r.norm()**2 + n*rest(a).norm()**2 + n*rest(b).norm()**2)**.5)/M.norm()), one(D[0]*s), one(D[0])


grids = [3, 5, 10, 20, 50, 100]; v = np.array([[left(G, 3, seed) for seed in range(50)] for G in grids]); out['grids'], out['left'] = np.array(grids), v
print('What the next layer cannot cancel, median of 50 draws (smallest, largest)')
for G, x in zip(grids, v): print(f'G = {G:3d}: ' + ', '.join(f'{k} {np.median(x[:, i]):.1e} ({x[:, i].min():.0e}, {x[:, i].max():.0e})' for i, k in enumerate(('basis', 'scale', 'origin'))), flush=True)
np.savez('output/spectra.npz', **out)
