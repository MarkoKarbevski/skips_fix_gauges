"""The explicit reductions of equilibrium networks with one MLP layer (Section 5): every redundant parameter gets a fixed value, 0, 1 or -1.
Checked on small networks: the new equilibrium and its output, the number of fixed entries, and that nothing redundant is left."""
from equilibrium import *


def choose(U, W=None):
    """d hidden units with which the first block of U, and of W, can be inverted safely: one after the other, always the unit with the largest rest"""
    A, B, out = U.clone(), None if W is None else W.T.clone(), []
    for _ in range(U.shape[0]):
        a = A.norm(dim=0)*(1. if B is None else B.norm(dim=0)); a[out] = -1.; k = int(a.argmax()); out.append(k)
        for M in (A, B):
            if M is not None: q = M[:, k:k + 1]/M[:, k].norm(); M -= q @ (q.T @ M)
    return out + [k for k in range(U.shape[1]) if k not in out]


def reduce(P, skip, softmax=False):
    """P: the weights U, V, b, W, c, D, e, and A with a learned skip.
    Returns the new weights, the masks of the fixed entries, and the map from the old equilibrium to the new one"""
    P = {k: v.clone() for k, v in P.items()}; d = P['U'].shape[0]; dout = P['D'].shape[1]; I = torch.eye(d, dtype=P['U'].dtype); inv = torch.linalg.inv; F = {k: torch.zeros(v.shape, dtype=torch.bool) for k, v in P.items()}; one = slice(0, d); S = torch.zeros(P['V'].shape[0], d, dtype=I.dtype)
    if skip == 'learned': M = inv(I - P['A']); P['W'], P['c'], P['A'] = P['W'] @ M, P['c'] @ M, torch.zeros_like(P['A']); F['A'][:] = True      # the equation times (1 - A)^-1
    order = choose(P['U'], P['W'] if skip == 'identity' else None); P['U'], P['V'], P['b'], P['W'] = P['U'][:, order], P['V'][:, order], P['b'][order], P['W'][order]
    G, s = P['U'][:, one].clone(), P['b'][one].clone(); P['U'], P['D'] = inv(G) @ P['U'], inv(G) @ P['D']; P['b'], P['e'] = P['b'] - s @ P['U'], P['e'] - s @ P['D']      # the state becomes zG + s
    if skip != 'identity': P['W'], P['c'] = P['W'] @ G, P['c'] @ G + s
    P['U'][:, one] = I; P['b'][one] = 0.; F['U'][:, one] = True; F['b'][one] = True
    if softmax: P['D'], P['e'] = P['D'] - P['D'][:, -1:], P['e'] - P['e'][-1]; F['D'][:, -1] = True; F['e'][-1] = True
    if skip == 'identity':
        M = -inv(P['W'][one]); P['W'], P['c'] = P['W'] @ M, P['c'] @ M; P['W'][one] = -I; F['W'][one] = True                                        # the equation times a matrix
        q = d - (dout - softmax)
        if q > 0:                                                                                                                                  # the state plus xS with SD = 0
            N = torch.linalg.svd(P['D'].T)[2][-q:]; cols = choose(N)[:q]; S = P['V'][:, cols] @ inv(N[:, cols]) @ N; P['V'] = P['V'] - S @ P['U']; P['V'][:, cols] = 0.; F['V'][:, cols] = True
    return P, F, lambda z, x: z @ G + s + x @ S


def test(name, net, skip):
    short = lambda k: 'A' if k == 'S0' else k.rstrip('0'); P, F, state = reduce({short(k): v for k, v in net.P.items()}, skip); X = net.inputs(500, seed=5); z, ok = net.solve(X); X, z = X[ok], z[ok]
    new = Net.__new__(Net); new.__dict__.update(net.__dict__); new.P = {k: P[short(k)] for k in net.P}; w = state(z, X); y = net.output(net.P, z)
    rest = float((torch.func.vmap(lambda z, x: new.f(new.P, z, x) - z)(w, X)).abs().max()/w.abs().max()); change = float((new.output(new.P, w) - y).abs().max()/y.abs().max())
    mask = torch.cat([F[short(k)].reshape(-1) for k in net.P]); J = new.jacobian_at(X, w)[:, ~mask]; sv = singular_values(J); left = J.shape[1]; e = net.redundant(); fine = max(change, rest) < 1e-10 and int(mask.sum()) == e and rank(sv, 1e-12) == left
    print(f'{name:70s} {len(mask):4d} parameters, {int(mask.sum()):3d} fixed, {e:3d} expected, new equilibrium up to {rest:.0e}, outputs change by {change:.0e}, {left:3d} left, smallest singular value {sv[-1]:.0e}  {"" if fine else "DIFFERENT"}', flush=True)
    return fine


if __name__ == '__main__':
    done = []
    for d, m, din, dout in ((1, 3, 2, 1), (2, 4, 2, 1), (2, 5, 3, 3), (3, 5, 4, 4), (3, 6, 4, 2), (3, 7, 2, 1), (4, 8, 3, 2), (2, 9, 2, 2), (4, 6, 5, 4), (5, 9, 4, 2)):
        for skip in (None, 'identity', 'learned'): done.append(test(f'd = {d}, {m} hidden units, {din} inputs, {dout} outputs, {skip or "no"} skip', Net(('mlp',), d, m, din, dout, skip), skip))
    for act in ('sigmoid', 'gelu', 'softplus'):
        for skip in (None, 'identity', 'learned'): done.append(test(f'{act}, d = 3, 7 hidden units, 4 inputs, 2 outputs, {skip or "no"} skip', Net(('mlp',), 3, 7, 4, 2, skip, act=act), skip))
    print(f'{sum(done)} of {len(done)} networks: as many fixed entries as redundant parameters, same outputs, nothing redundant left')
