"""The numbers of Figure 2 and of Section 6, for networks with one MLP layer, d = 4, 12 tanh units, 4 inputs and 4 outputs (180 parameters, 196 with a learned skip).
(a) singular values of the Jacobian at the equilibrium, without a skip, with a learned skip and with an identity skip
(b) with the identity skip after T steps from z = 0
(c) not drawn: the skip az for numbers a, and the size of the d^2 singular values that the identity skip a = 1 makes zero"""
from equilibrium import *

d, m, din, dout = 4, 12, 4, 4; draws = 20; steps = (2, 4, 8, 16); gaps = np.array([1., .5, .2, .1, .05, .02, .01, 3e-3, 1e-3, 1e-4])


def network(seed):
    """the normal form of Appendix A with a random rotation of the state: the steps z -> z + ... converge"""
    net = Net(('mlp',), d, m, din, dout, 'identity', seed=seed, size=.3); P = {k: v.clone() for k, v in net.normal.items()}; g = torch.Generator().manual_seed(1000 + seed); Q = torch.linalg.qr(torch.randn(d, d, generator=g))[0]
    P['U0'], P['D'], P['W0'], P['c0'] = Q.T @ P['U0'], Q.T @ P['D'], P['W0'] @ Q, P['c0'] @ Q; P['V0'] = P['V0']*.6; net.P = P; net.G = [Q]; return net


class Scaled(Net):
    """z = az + tanh(zU + xV + b)W + c"""
    def f(s, P, z, x): return Net.f(s, P, z, x) - (1 - s.a)*z


raw = lambda J: torch.linalg.svdvals(torch.linalg.qr(J)[1]); X = network(1).inputs(140, spread=1.); out = {}; curves = {k: [] for k in ('none', 'learned', 'identity') + steps}; far = {T: [] for T in steps}
for seed in range(1, draws + 1):
    for skip in (None, 'learned'): net = Net(('mlp',), d, m, din, dout, skip, seed=seed); z, ok = net.solve(X); assert bool(ok.all()); s = raw(net.jacobian_at(X, z)); curves[skip or 'none'].append((s/s[0]).numpy())
    net = network(seed); z, ok = net.solve(X); assert bool(ok.all()); s = raw(net.jacobian_at(X, z)); top = float(s[0]); curves['identity'].append((s/top).numpy()); t = net.flat(); f = torch.func.vmap(lambda z, x: net.f(net.P, z, x))
    for T in steps:
        def y(t, x):
            Q = net.unflat(t); w = torch.zeros(1, d)
            for _ in range(T): w = net.f(Q, w, x)
            return net.output(Q, w)
        curves[T].append((raw(torch.func.vmap(torch.func.jacrev(y), (None, 0))(t, X).reshape(-1, len(t)))/top).numpy()); w = torch.zeros_like(z)
        for _ in range(T): w = f(w, X)
        far[T].append(float((w - z).square().mean().sqrt()/z.square().mean().sqrt()))
free = {'none': d*d + d, 'learned': 2*d*d + d, 'identity': 2*d*d + d, **{T: d*d for T in steps}}
for k, v in curves.items():
    v = np.stack(v); out[f'curve {k}'] = v; P = v.shape[1]; r = P - free[k]
    print(f'{k}: {P} parameters, {free[k]} redundant by the formula; smallest s_{r} {v[:, r - 1].min():.0e}, largest s_{r + 1} {v[:, r].max():.0e}' + ('' if k not in steps else f'; the {d*d + d} values next to it: median {np.median(v[:, r - d*d - d:r]):.1e}; distance from the equilibrium, median {np.median(far[k]):.1e}'), flush=True)
size = np.zeros((len(gaps), draws, d*d)); k = 180 - d*d - d
for seed in range(1, draws + 1):
    base = network(seed)
    for i, gap in enumerate(gaps):
        net = Scaled.__new__(Scaled); net.__dict__.update(base.__dict__); net.a = 1 - gap; z, ok = net.solve(X); assert bool(ok.all()); s = raw(net.jacobian_at(X, z)); s = s/s[0]; assert float(s[k]) < 1e-12 < float(s[k - 1]); size[i, seed - 1] = s[k - d*d:k].numpy()
for g, v in zip(gaps, size): print(f'a = 1 - {g:g}: the {d*d} smallest singular values that are not zero, median {np.median(v):.1e}', flush=True)
np.savez('output/spectra.npz', steps=np.array(steps), distance=np.array([far[T] for T in steps]), gaps=gaps, size=size, **out)
