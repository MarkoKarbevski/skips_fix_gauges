"""The explicit reduction of spline KANs (Appendix C): every redundant parameter gets a fixed value, 0 or 1.
Checked on small networks: the outputs, the number of fixed entries, and that nothing redundant is left (the Jacobian in the other entries has full column rank)."""
from kan_layers import *


def greville(G, K):
    """the identity as a spline: x = sum_k tau_k B_k(x) on the grid, tau_k the mean of the K inner knots of B_k"""
    return -1 + 2/G*(torch.arange(G + K) - K + (K + 1)/2)


def reduce(net):
    """returns the new weights and the mask of the fixed entries"""
    P = [{k: v.clone() for k, v in Q.items()} for Q in net.P]; F = [{k: torch.zeros(v.shape, dtype=torch.bool) for k, v in Q.items()} for Q in P]
    def fix(i, k, at, value):
        if P[i][k][at].numel(): assert float((P[i][k][at] - value).abs().max()) < 1e-9*max(1., float(P[i][k].abs().max())); P[i][k][at] = value; F[i][k][at] = True
    for i, l in enumerate(net.layers):
        Q = P[i]
        if l.kind == 'matrix' and i and net.layers[i - 1].kind == 'spline':     # a square matrix behind a KAN layer goes into this layer
            B = P[i - 1]; B['c'] = torch.einsum('ijk,jm->imk', B['c'], Q['W']); B['w'] = B['w'] @ Q['W']; Q['W'] = torch.eye(l.m); F[i]['W'][:] = True; continue
        if l.scale: Q['c'] = Q['c']*Q['v'][..., None]; Q['v'] = torch.ones_like(Q['v']); F[i]['v'][:] = True      # scales
        if l.skip == 'learned': Q['c'] = Q['c'] + Q['A'][..., None]*greville(l.G, l.K); Q['A'] = torch.zeros_like(Q['A']); F[i]['A'][:] = True
        if l.bias: Q['c'][0] += Q['b'][:, None]; Q['b'] = torch.zeros_like(Q['b']); F[i]['b'][:] = True
    for i, l in enumerate(net.layers):
        if l.kind != 'spline': continue
        c = P[i]['c']
        if net.output == 'softmax' and i == len(net.layers) - 1:                # no function into the last output
            for k in ('c', 'w'):
                if k in P[i]: P[i][k] -= P[i][k][:, -1:].clone(); fix(i, k, (slice(None), -1), 0.)
        a = c[1:, :, :1].clone(); c[1:] -= a; c[0] += a.sum(0); fix(i, 'c', (slice(1, None), slice(None), 0), 0.)       # constants
    return P, F


def test(name, layers, seed=1, **kw):
    while True:
        net = Net(layers(), seed, **kw)
        if net.covers(): break
        seed += 1
    P, F = reduce(net); x = net.sample(); t = net.flat(P); mask = torch.cat([m.reshape(-1) for Q in F for m in Q.values()])
    a, b = net.f(net.flat(), net.pool), net.f(t, net.pool); change = float((a - b).abs().max()/a.abs().max()); expected = net.redundant()
    net.P = P; J = net.jacobian(x)[:, ~mask]; sv = singular_values(J); left = J.shape[1]; ok = change < 1e-12 and int(mask.sum()) == expected and rank(sv, 1e-12) == left
    print(f'{name:52s} {len(t):5d} parameters, {int(mask.sum()):4d} fixed, {expected:4d} expected, outputs change by {change:.0e}, {left:4d} left, smallest singular value {sv[-1]:.0e}  {"" if ok else "DIFFERENT"}', flush=True)
    return ok


if __name__ == '__main__':
    spline = lambda shape, G, K, **kw: [Layer('spline', a, b, G, K, **kw) for a, b in zip(shape[:-1], shape[1:])]; done = []
    for shape, G, K in [([2, 1, 1], 3, 3), ([2, 3, 1], 3, 3), ([3, 2, 1], 4, 3), ([2, 5, 1], 3, 3), ([3, 3, 2], 3, 2), ([4, 6, 2], 3, 3), ([2, 2, 2, 1], 3, 3), ([3, 3, 2, 2], 3, 3), ([4, 3, 2, 1], 3, 2), ([3, 3, 3, 1], 3, 3), ([4, 2, 1, 1], 5, 3), ([3, 2, 2, 2, 1], 3, 3), ([5, 4, 3], 5, 3)]:
        done.append(test(f'{shape}, G = {G}, K = {K}', lambda: spline(shape, G, K))); done.append(test(f'{shape}, G = {G}, K = {K}, without SiLU', lambda: spline(shape, G, K, base=False)))
    for shape in ([2, 3, 3], [3, 2, 4], [2, 2, 2, 3], [4, 4, 5]):
        done.append(test(f'{shape}, softmax', lambda: spline(shape, 3, 3), output='softmax')); done.append(test(f'{shape}, biases, softmax', lambda: spline(shape, 3, 3, bias=True), output='softmax'))
    for shape in ([2, 2, 1], [3, 3, 2], [3, 3, 3, 1]):
        def L():
            out = spline(shape, 3, 3)
            for l in out[:-1]: l.skip = 'learned'
            return out
        done.append(test(f'{shape}, learned skips', L, inputs=.6))
    done.append(test('KAN 2-3, matrix, KAN 3-1', lambda: [Layer('spline', 2, 3), Layer('matrix', 3, 3), Layer('spline', 3, 1)]))
    # the identity skip: h + KAN(h) is a KAN layer
    net = Net(spline([3, 3, 1], 4, 3), 1); l, Q = net.layers[0], net.P[0]; R = dict(Q, c=Q['c'] + torch.eye(3)[..., None]*greville(4, 3)/Q['v'][..., None]); y = net.pool + l(Q, net.pool)
    print(f'h + KAN(h) against one KAN layer: {float((y - l(R, net.pool)).abs().max()/y.abs().max()):.0e}')
    print(f'{sum(done)} of {len(done)} networks: as many fixed entries as redundant parameters, same outputs, nothing redundant left')
