"""Small Kolmogorov-Arnold networks with random weights, the rank of their Jacobian in the weights, and the number of redundant parameters that the paper predicts.

A network is a list of layers.  Rows are inputs: a hidden state is an array (number of inputs, width).
A layer of kind 'spline' is the KAN layer of Liu et al. (2024) in the form of the public codes:
    h'_j = sum_i ( w_ij b(h_i) + v_ij sum_k c_ijk B_k(h_i) ),   b = SiLU, B-splines of degree K on G equal intervals of [-1, 1].
Everything is in double precision.  Nothing is trained."""
import numpy as np, torch
torch.set_default_dtype(torch.float64)


def bsplines(x, G, K):
    """the G + K B-splines of degree K, as in the public codes: equal knots, K more on each side of [-1, 1]"""
    t = -1 + 2/G*torch.arange(-K, G + K + 1)
    x = x[..., None]
    B = ((x >= t[:-1]) & (x < t[1:])).to(x.dtype)
    for k in range(1, K + 1):
        B = (x - t[:-(k + 1)])/(t[k:-1] - t[:-(k + 1)])*B[..., :-1] + (t[k + 1:] - x)/(t[k + 1:] - t[1:-k])*B[..., 1:]
    return B


silu = torch.nn.functional.silu


class Layer:
    """kind: spline, chebyshev, fourier, rbf, wavelet, matrix, mlp, attention.   skip: None, 'identity', 'learned'.
    ends: the ends of the grid of every input are trained as well.   attention: G heads of width K, rows of an input are its tokens.
    norm: 'layer', a LayerNorm with gains and shifts in front of the Gaussian bumps or the Chebyshev polynomials; 'unit', every layer reads h/|h| (RMSNorm up to a factor, so that its values lie in the grid)"""
    def __init__(s, kind, n, m, G=3, K=3, base=True, scale=True, bias=False, skip=None, norm=None, ends=False):
        s.kind, s.n, s.m, s.G, s.K, s.base, s.scale, s.bias, s.skip, s.norm, s.ends = kind, n, m, G, K, base, scale, bias, skip, norm, ends

    def shapes(s):
        n, m, G, K = s.n, s.m, s.G, s.K
        out = {'spline': dict(c=(n, m, G + K), **({'w': (n, m)} if s.base else {}), **({'v': (n, m)} if s.scale else {})),
               'chebyshev': dict(c=(n, m, K + 1)),
               'fourier': dict(p=(n, m, G), q=(n, m, G)),
               'rbf': dict(c=(n, m, G), w=(n, m)),
               'wavelet': dict(w=(n, m), t=(n, m), s=(n, m)),
               'matrix': dict(W=(n, m)),
               'mlp': dict(R=(n, G), W=(G, m)),
               'attention': dict(Q=(G, n, K), Y=(G, n, K), U=(G, n, K), W=(G, K, m))}[s.kind]
        if s.ends: out['e'] = (n, 2)
        if s.bias: out['b'] = (m,)
        if s.skip == 'learned': out['A'] = (n, m)
        if s.norm == 'layer': out['gain'], out['shift'] = (n,), (n,)
        return out

    def init(s, g):
        P = {k: torch.randn(shape, generator=g) for k, shape in s.shapes().items()}
        if 'v' in P: P['v'] = P['v'].sign()*(.5 + P['v'].abs())
        if s.kind == 'wavelet': P['s'] = .5 + torch.rand(P['s'].shape, generator=g); P['t'] = P['t']*.5
        if s.ends: P['e'] = torch.tensor([[-1., 1.]]) + .05*P['e'].tanh()
        if 'gain' in P: P['gain'] = 1 + .3*P['gain']
        return P

    def sees(s, x): return x/(x.square().sum(-1, keepdim=True) + .01).sqrt() if s.norm == 'unit' else x

    def edges(s, P, x):
        """the sum over i of phi_ij(x_i)"""
        x = s.sees(x)
        if s.kind == 'spline':
            z = x if not s.ends else 2*(x - P['e'][:, 0])/(P['e'][:, 1] - P['e'][:, 0]) - 1
            y = torch.einsum('...ik,ijk->...j', bsplines(z, s.G, s.K), P['c']*P['v'][..., None] if s.scale else P['c'])
            return y + silu(x) @ P['w'] if s.base else y
        if s.kind == 'chebyshev':
            z = torch.tanh(torch.nn.functional.layer_norm(x, (s.n,))*P['gain'] + P['shift'] if s.norm == 'layer' else x); T = [torch.ones_like(z), z]
            while len(T) < s.K + 1: T.append(2*z*T[-1] - T[-2])
            return torch.einsum('...ik,ijk->...j', torch.stack(T, -1), P['c'])
        if s.kind == 'fourier':
            a = x[..., None]*torch.arange(1, s.G + 1)
            return torch.einsum('...ik,ijk->...j', torch.cos(a), P['p']) + torch.einsum('...ik,ijk->...j', torch.sin(a), P['q'])
        if s.kind == 'rbf':
            t = torch.linspace(-2, 2, s.G); h = 4/(s.G - 1); z = x
            if s.norm == 'layer': z = torch.nn.functional.layer_norm(x, (s.n,))*P['gain'] + P['shift']
            return torch.einsum('...ik,ijk->...j', torch.exp(-((z[..., None] - t)/h)**2), P['c']) + silu(x) @ P['w']
        if s.kind == 'wavelet':
            u = (x[..., None] - P['t'])/P['s']; return (P['w']*(u**2 - 1)*torch.exp(-u**2/2)).sum(-2)
        if s.kind == 'matrix': return x @ P['W']
        if s.kind == 'mlp': return torch.tanh(x @ P['R']) @ P['W']
        if s.kind == 'attention':
            q, y, u = (torch.einsum('...ti,hik->...htk', x, P[k]) for k in 'QYU')
            return torch.einsum('...htk,hkj->...tj', torch.softmax(q @ y.transpose(-1, -2), -1) @ u, P['W'])

    def __call__(s, P, x):
        y = s.edges(P, x)
        if s.bias: y = y + P['b']
        if s.skip == 'identity': y = y + x
        if s.skip == 'learned': y = y + x @ P['A']
        return y


class Net:
    def __init__(s, layers, seed, reach=.97, inputs=1., output=None, tokens=None):
        """reach: every hidden value is moved and scaled into [-reach, reach].  With identity skips only the added part can be scaled, so the reach grows from layer to layer"""
        s.layers, s.output = layers, output
        g = torch.Generator().manual_seed(seed); s.P = [l.init(g) for l in layers]
        size = (60000, layers[0].n) if tokens is None else (20000, tokens, layers[0].n)
        s.pool = (2*torch.rand(size, generator=g) - 1)*inputs; s.pool[:200] = s.pool[:200].sign()*inputs; top = lambda y: (y.reshape(-1, y.shape[-1]).min(0).values, y.reshape(-1, y.shape[-1]).max(0).values)
        h = s.pool; s.ranges = []; skips = sum(l.skip == 'identity' for l in layers[:-1]); seen = 0
        for l, P in zip(layers[:-1], s.P[:-1]):
            seen += l.skip == 'identity'
            if l.skip == 'identity' and reach: r = inputs + (reach - inputs)*seen/skips - float(h.abs().max())
            else: r = inputs if seen < skips else reach
            if reach and l.kind in ('matrix', 'mlp', 'attention'):       # only a factor
                y = l.edges(P, h)
                P['W'] = P['W']*(r/top(y.abs())[1])
            if reach and l.kind == 'spline':
                y = l(P, h) - (h if l.skip == 'identity' else 0); lo, hi = top(y)
                a = 2*r/(hi - lo); c = -r - a*lo
                for k in ('w', 'A', 'b'):
                    if k in P: P[k] = P[k]*a
                if 'v' in P: P['v'] = P['v']*a; P['c'][0] += (c/P['v'][0])[:, None]
                else: P['c'] = P['c']*a[:, None]; P['c'][0] += c[:, None]
            h = l(P, h); s.ranges.append(top(layers[len(s.ranges) + 1].sees(h)))      # the values that the next layer sees
        s.shapes = [(k, i, v.shape) for i, P in enumerate(s.P) for k, v in P.items()]

    def inside(s):
        """for every layer: are the values that it reads in the grid [-1, 1]?"""
        return [True] + [bool(lo.min() >= -1 and hi.max() <= 1) for lo, hi in s.ranges]

    def covers(s):
        """does every hidden value that a spline layer reads visit all intervals of the grid?"""
        return all(bool((lo < -1 + 2/l.G).all() and (hi > 1 - 2/l.G).all()) for (lo, hi), l in zip(s.ranges, s.layers[1:]) if l.kind == 'spline')

    def redundant(s):
        """the number of redundant parameters by the formulas of the paper"""
        r, inside = 0, s.inside()
        for i, l in enumerate(s.layers):
            n, m = l.n, l.m
            if l.kind == 'spline':
                r += n*m*l.scale + m*(n - 1)*inside[i] + m*l.bias*inside[i] + n*m*(l.skip == 'learned')*inside[i]      # scales, constants, biases, learned skips
                if l.ends and not l.base and i: r += 2*n                 # trained ends of the grids and no SiLU: scale and origin of every hidden value
            if l.kind == 'chebyshev':
                r += m*(n - 1)
                if i and l.norm == 'layer': q = s.layers[i - 1]; r += q.n*q.K + 1      # the LayerNorm does not see a common function of all nodes
            if l.kind in ('fourier', 'wavelet') and i: r += n            # one shift, one scale for every hidden value
            if l.kind == 'attention': r += 2*l.G*l.K**2
        free = None                                                      # changes of basis: hidden states joined by identity skips share one; it is free if no spline layer reads one of them.  A spline layer without a normalization absorbs its skip, so its skip joins nothing
        orthogonal = any(l.norm == 'unit' for l in s.layers)
        for i, l in enumerate(s.layers):
            reads = l.kind in ('matrix', 'mlp', 'attention')
            if i: free = free and reads
            if l.skip == 'identity' and (reads or l.norm == 'unit'): continue      # the next hidden state belongs to the same segment
            if i and free: r += l.n*(l.n - 1)//2 if orthogonal else l.n**2
            free = True
        l = s.layers[-1]
        if s.output == 'softmax' and l.kind == 'chebyshev': r += l.n*l.K + 1
        if s.output == 'softmax' and l.kind == 'spline':                 # a common function of the hidden values can be added to all outputs
            r += l.n*(l.G + l.K + l.base - inside[-1]) + inside[-1]
        return r

    def flat(s, P=None): return torch.cat([v.reshape(-1) for Q in (P or s.P) for v in Q.values()])

    def unflat(s, t):
        out, at = [{} for _ in s.layers], 0
        for k, i, shape in s.shapes: size = int(np.prod(shape)); out[i][k] = t[at:at + size].reshape(shape); at += size
        return out

    def states(s, x, P=None):
        h = [x]
        for l, Q in zip(s.layers, P or s.P): h.append(l(Q, h[-1]))
        return h

    def f(s, t, x):
        y = s.states(x, s.unflat(t))[-1]
        return torch.log_softmax(y, -1) if s.output == 'softmax' else y

    def sample(s, seed=1, extra=1500, bins=16, each=12):
        """inputs at which every hidden value visits all parts of its range"""
        g = torch.Generator().manual_seed(seed); pick = [torch.randperm(len(s.pool), generator=g)[:extra]]
        for h in s.states(s.pool)[:-1]:
            if h.ndim == 3: h = h[:, 0]
            for j in range(h.shape[1]):
                lo, hi = h[:, j].min(), h[:, j].max(); b = ((h[:, j] - lo)/(hi - lo)*bins).long().clamp(max=bins - 1)
                for k in range(bins):
                    at = torch.nonzero(b == k)[:, 0]; pick.append(at[torch.randperm(len(at), generator=g)[:each]])
        return s.pool[torch.cat(pick)]

    def jacobian(s, x):
        t = s.flat(); J = torch.func.vmap(torch.func.jacrev(s.f), (None, 0))(t, x); return J.reshape(-1, len(t))


def singular_values(J):
    """of the Jacobian with columns of length one, relative to the largest"""
    n = J.norm(dim=0); J = J/torch.where(n > 0, n, 1.)
    if J.shape[0] > J.shape[1]: J = torch.linalg.qr(J)[1]
    s = torch.linalg.svdvals(J); return s/s[0]


def rank(sv, tol=1e-10): return int((sv > tol).sum())
