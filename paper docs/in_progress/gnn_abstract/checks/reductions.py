"""Removal of the redundant parameters of the networks in graph_networks.py: the same function with as many entries fixed at 0, 1 or -1 as the count says.

usage: python reductions.py   (small sizes, then the sizes of the publications, with random weights)"""
import sys, time
import torch
import graph_networks as gn


class Reduction:
    def __init__(s, p): s.p = {k: v.clone() for k, v in p.items()}; s.fixed = {k: torch.zeros(v.shape, dtype=torch.bool) for k, v in p.items()}
    def __getitem__(s, k): return s.p[k]
    def __setitem__(s, k, v): s.p[k] = v
    def fix(s, k, index, value):
        """entries of s.p[k] that now have a fixed value; the value is checked and written"""
        old = s.p[k][index]; value = torch.as_tensor(value, dtype=old.dtype).expand_as(old); assert float((old - value).abs().max()) <= 1e-7*max(1., float(s.p[k].abs().max())), (k, float((old - value).abs().max())); assert not s.fixed[k][index].any(), k; s.p[k][index] = value; s.fixed[k][index] = True
    def units(s, k, readers, bias=None, positive=True):
        """ReLU units (columns of matrix k): the largest entry of every column becomes 1 or -1; the rows of the readers take the scale"""
        w = s[k]; i = w.abs().argmax(0); j = torch.arange(w.shape[1]); c = w[i, j].abs(); s[k] = w/c
        if bias: s[bias] = s[bias]/c
        for r, rows in readers: s[r][rows] = s[r][rows]*c[:, None]
        s.fix(k, (i, j), s[k][i, j].sign())
    def shift(s, w, b=None):
        """a softmax follows: the last class gets the number 0"""
        s[w] = s[w] - s[w][..., -1:]; s.fix(w, (..., -1), 0.)
        if b: s[b] = s[b] - s[b][-1]; s.fix(b, (-1,), 0.)


ALL = slice(None)

def gcn(p, **k): r = Reduction(p); r.shift('2.w0'); r.units('1.w0', [('2.w0', ALL)]); return r

def sage(p, d=4, softmaxed=True, **k):
    r = Reduction(p); lo, hi = slice(0, d), slice(d, 2*d)
    if softmaxed: r.shift('out.w0', 'out.b0')
    r.units('self1.w0', [('self2.w0', lo), ('neigh2.w0', lo)]); r.units('neigh1.w0', [('self2.w0', hi), ('neigh2.w0', hi)]); up = torch.triu(torch.ones(d, d), 1).bool()
    for w, rows in (('self2.w0', lo), ('neigh2.w0', hi)): Q = torch.linalg.qr(r[w][:d].T)[0]; r[w] = r[w] @ Q; r['out.w0'][rows] = Q.T @ r['out.w0'][rows]; r.fix(w, torch.nn.functional.pad(up, (0, 0, 0, d)), 0.)
    c = r['self2.w0'][0, 0].abs(); r['self2.w0'], r['neigh2.w0'] = r['self2.w0']/c, r['neigh2.w0']/c; r.fix('self2.w0', (0, 0), r['self2.w0'][0, 0].sign()); return r

def one_bias(r, k): r[f'{k}.lb'] = r[f'{k}.lb'] + r[f'{k}.rb']; r[f'{k}.rb'] = 0*r[f'{k}.rb']; r.fix(f'{k}.rb', ALL, 0.)

def gat(p, H=2, **k):
    r = Reduction(p); [one_bias(r, k) for k in [f'h{i}' for i in range(H)] + ['out']]; W, a, b = r['out.W'], r['out.l'][:, 0], r['out.r'][:, 0]; first = torch.zeros_like(a); first[0] = 1.; c = W @ a - W[:, 0]
    r['out.W'] = W + c[:, None]; r['out.l'] = first[:, None].clone(); r['out.r'] = (b - b.sum()/a.sum()*(a - first))[:, None]; r.fix('out.l', ALL, first[:, None]); r['out.b'] = r['out.b'] - r['out.b'][-1]; r.fix('out.b', (-1,), 0.); return r

def gat_ppi(p, H=2, Hout=2, **k):
    r = Reduction(p); [one_bias(r, k) for k in [f'{x}{i}' for x in 'gh' for i in range(H)] + [f'out{i}' for i in range(Hout)]]
    for i in range(H): r[f'h{i}.b'] = r[f'h{i}.b'] + r[f'h{i}.skipb']; r[f'h{i}.skipb'] = 0*r[f'h{i}.skipb']; r.fix(f'h{i}.skipb', ALL, 0.)
    for i in range(1, Hout): r['out0.b'] = r['out0.b'] + r[f'out{i}.b']; r[f'out{i}.b'] = 0*r[f'out{i}.b']; r.fix(f'out{i}.b', ALL, 0.)
    return r

def gin(p, layers=3, stored=None, **k):
    """a trained network: the normalizations use stored means m and variances v"""
    r = Reduction(p)
    for l in range(layers):
        for i in (0, 1):
            m, v = stored[l, i]; sd = (v + 1e-5)**.5; g, o = r[f'{l}.scale{i}'], r[f'{l}.offset{i}']; r[f'{l}.w{i}'] = r[f'{l}.w{i}']*g; b = (r[f'{l}.b{i}'] - m)*g + o*sd; r[f'{l}.scale{i}'], r[f'{l}.offset{i}'] = 0*g + 1, 0*o; r.fix(f'{l}.scale{i}', ALL, 1.); r.fix(f'{l}.offset{i}', ALL, 0.); r[f'{l}.b{i}'] = b
            r.units(f'{l}.w{i}', [(f'{l}.w1', ALL)] if i == 0 else [(f'read{l + 1}.w0', ALL)] + ([(f'{l + 1}.w0', ALL)] if l + 1 < layers else []), f'{l}.b{i}'); r[f'{l}.b{i}'] = r[f'{l}.b{i}'] + m
    for l in range(1, layers + 1): r['read0.b0'] = r['read0.b0'] + r[f'read{l}.b0']; r[f'read{l}.b0'] = 0*r[f'read{l}.b0']; r.fix(f'read{l}.b0', ALL, 0.); r.shift(f'read{l}.w0')
    r.shift('read0.w0', 'read0.b0'); return r

def gates(r, d, matrices):
    """the basis of the messages: the part of the first gate that reads them becomes the identity"""
    for k, rows in (('in', slice(0, d)), ('out', slice(d, 2*d))):
        T = r['gru.zw'][rows].clone()
        for w in matrices[k]: r[w] = (r[w].reshape(-1, d, d) @ T).reshape(r[w].shape)
        r['bias'][rows] = r['bias'][rows] @ T
        for g in ('gru.zw', 'gru.rw', 'gru.hw'): r[g][rows] = torch.linalg.solve(T, r[g][rows])
        r.fix('gru.zw', (rows,), torch.eye(d))

def ggnn(p, d=4, **k): r = Reduction(p); gates(r, d, {'in': ['in'], 'out': ['out']}); return r

def mpnn(p, d=2, depth=2, **k):
    r = Reduction(p); gates(r, d, {k: [f'{k}.w{depth}', f'{k}.b{depth}'] for k in ('in', 'out')})
    for k in ('in', 'out'): [r.units(f'{k}.w{i}', [(f'{k}.w{i + 1}', ALL)], f'{k}.b{i}') for i in range(depth)]
    r.units('read.w0', [('read.w1', ALL)], 'read.b0'); return r

def rgcn(p, B=2, **k):
    r = Reduction(p)
    for l in '12': G = r[f'a{l}'][:B].clone(); r[f'V{l}'] = torch.einsum('bc,cij->bij', G, r[f'V{l}']); r[f'a{l}'] = r[f'a{l}'] @ torch.linalg.inv(G); r.fix(f'a{l}', (slice(0, B),), torch.eye(B))
    r.shift('V2'); V = r['V1'].flatten(0, 1); i = V.abs().argmax(0); j = torch.arange(V.shape[1]); c = V[i, j].abs(); r['V1'] = r['V1']/c; r['V2'] = r['V2']*c[None, :, None]; at = (i//r['V1'].shape[1], i % r['V1'].shape[1], j); r.fix('V1', at, r['V1'][at].sign()); return r

def schnet(p, d=4, T=2, types=2, **k):
    r = Reduction(p); E, half = types, max(d//2, 1); r['emb'][E:] = 0.; r.fix('emb', (slice(E, None),), 0.) if r['emb'].shape[0] > E else None
    for t in range(T):                                                                       # three factors for every filter: two of them become 1 in one entry
        a, b = r[f'filter{t}.w1'][0].clone(), r[f'out{t}.w0'][:, 0].clone(); r[f'filter{t}.w1'], r[f'filter{t}.b1'], r[f'out{t}.w0'], r[f'in{t}.w0'] = r[f'filter{t}.w1']/a, r[f'filter{t}.b1']/a, r[f'out{t}.w0']/b[:, None], r[f'in{t}.w0']*a*b; r.fix(f'filter{t}.w1', (0,), 1.); r.fix(f'out{t}.w0', (ALL, 0), 1.)
    table = r['emb'][:E] @ r['in0.w0']; G = r['in1.w0'].clone(); r['emb'][:E] = r['emb'][:E] @ G  # the basis of the states: the matrix that reads them in the second interaction becomes the identity
    for t in range(T): r[f'out{t}.w1'], r[f'out{t}.b1'] = r[f'out{t}.w1'] @ G, r[f'out{t}.b1'] @ G; r[f'in{t}.w0'] = torch.linalg.solve(G, r[f'in{t}.w0'])
    r['read.w0'] = torch.linalg.solve(G, r['read.w0']); r.fix('in1.w0', ALL, torch.eye(d))
    r['emb'][:E] += r['out0.b1']; r['out0.b1'] = 0*r['out0.b1']; r.fix('out0.b1', ALL, 0.); r['in0.w0'] = torch.cat([torch.linalg.solve(r['emb'][:E, :E], table), torch.zeros(d - E, d)]); r.fix('in0.w0', (slice(E, None),), 0.)   # the first interaction sees E different states only
    r['read.b0'] = r['read.b0'] + r[f'out{T - 1}.b1'] @ r['read.w0']; r[f'out{T - 1}.b1'] = 0*r[f'out{T - 1}.b1']; r.fix(f'out{T - 1}.b1', ALL, 0.)
    R = r['read.w0']; w = r[f'out{T - 1}.w1'] @ R @ torch.linalg.inv(R[:half]); r[f'out{T - 1}.w1'] = torch.cat([w, torch.zeros(d, d - half)], 1); r.fix(f'out{T - 1}.w1', (ALL, slice(half, None)), 0.); return r   # the last interaction is read in d/2 directions only

def egnn(p, F=3, d=4, T=2, powers=2, **k):
    r = Reduction(p); E = F; charge = torch.stack([(torch.arange(1., E + 1)/E)**q for q in range(powers)], -1); U = torch.zeros(E, E*powers)
    for e in range(E): U[e, e*powers:(e + 1)*powers] = charge[e]
    H = U @ r['emb.w0'] + r['emb.b0']; at = lambda i: slice(i*d, (i + 1)*d); first = {n: H @ r[w][at(i)] for n, w, i in (('i', 'edge0.w0', 0), ('j', 'edge0.w0', 1), ('n', 'node0.w0', 0))}; G = r['edge1.w0'][at(0)].clone(); H = H @ G; later = [(f'{b}{t}', i) for t in range(1, T) for b, i in (('edge', 0), ('edge', 1), ('node', 0))] + [('dec', 0)]
    for b, i in later: r[f'{b}.w0'][at(i)] = torch.linalg.solve(G, r[f'{b}.w0'][at(i)])
    for t in range(T): r[f'node{t}.w1'], r[f'node{t}.b1'] = r[f'node{t}.w1'] @ G, r[f'node{t}.b1'] @ G
    r.fix('edge1.w0', (at(0),), torch.eye(d)); shift = H[0].clone(); H = H - shift                 # the first element gets the state 0; all later layers have biases
    for t in range(T):
        shift = shift + r[f'node{t}.b1']; r[f'node{t}.b1'] = 0*r[f'node{t}.b1']; r.fix(f'node{t}.b1', ALL, 0.)
        for b, i in ([(f'edge{t + 1}', 0), (f'edge{t + 1}', 1), (f'node{t + 1}', 0)] if t + 1 < T else [('dec', 0)]): r[f'{b}.b0'] = r[f'{b}.b0'] + shift @ r[f'{b}.w0'][at(i)]
    small = torch.linalg.inv(H[1:, :E - 1])                                                      # the first layer sees E different states only
    for n, b, i in (('i', 'edge0', 0), ('j', 'edge0', 1), ('n', 'node0', 0)): t = first[n]; r[f'{b}.b0'] = r[f'{b}.b0'] + t[0]; r[f'{b}.w0'][at(i)] = torch.cat([small @ (t[1:] - t[0]), torch.zeros(d - E + 1, d)]); r.fix(f'{b}.w0', (slice(i*d + E - 1, (i + 1)*d),), 0.)
    keep = torch.arange(1, E)*powers; w = torch.zeros_like(r['emb.w0']); w[keep] = H[1:]; r['emb.w0'], r['emb.b0'] = w, 0*r['emb.b0']; z = torch.ones(E*powers, dtype=torch.bool); z[keep] = False; r.fix('emb.w0', (z,), 0.); r.fix('emb.b0', ALL, 0.)
    G = r['read.w0'].clone(); r['dec.w1'], r['dec.b1'], r['read.w0'] = r['dec.w1'] @ G, r['dec.b1'] @ G, torch.eye(d); r.fix('read.w0', ALL, torch.eye(d)); return r

def gcnii(p, L=3, **k):
    import math
    r = Reduction(p); r.shift('out.w0', 'out.b0'); d = r['out.w0'].shape[0]; w = r['first.w0']; i = w.abs().argmax(0); j = torch.arange(d); s = 1/w[i, j].abs(); r['first.w0'], r['first.b0'] = w*s, r['first.b0']*s; r.fix('first.w0', (i, j), r['first.w0'][i, j].sign()); o = r['out.w0']; q = o.abs().argmax(1); s2 = o[j, q].abs()
    for l in range(L): b = math.log(.5/(l + 1) + 1); M = (1 - b)*torch.eye(d) + b*r[f'W{l}']; M = M/s[:, None]*(s if l < L - 1 else s2); r[f'W{l}'] = (M - (1 - b)*torch.eye(d))/b
    r['out.w0'] = o/s2[:, None]; r.fix('out.w0', (j, q), r['out.w0'][j, q].sign()); return r


REDUCTIONS = dict(gcn=gcn, sage=sage, gat=gat, gat_ppi=gat_ppi, gin=gin, ggnn=ggnn, mpnn=mpnn, rgcn=rgcn, schnet=schnet, egnn=egnn, gcnii=gcnii)


def test(name, few=None, seed=0, **sizes):
    """largest change of an output, divided by the largest output; number of fixed entries; number of parameters; count"""
    shapes, f, count, graphs = gn.NETWORKS[name](**sizes)
    if few: graphs = few
    p = gn.split(gn.start(shapes, seed), shapes); parts = graphs.parts if isinstance(graphs, gn.Several) else [graphs]; run = lambda q: torch.cat([f(q, g).reshape(-1) for g in parts]); y = run(p); r = REDUCTIONS[name](p, stored=getattr(f, 'stored', None), **sizes); z = run(r.p); k = sum(int(v.sum()) for v in r.fixed.values()); assert all(bool(torch.isin(r.p[n][r.fixed[n]], torch.tensor([0., 1., -1.])).all()) for n in r.p); return float((y - z).abs().max()/y.abs().max()), k, gn.flat(shapes), count


if __name__ == '__main__':
    ok = True; print('small networks: parameters, fixed entries, count, largest change of an output')
    for name in REDUCTIONS:
        for extra in gn.SIZES[name]:
            change, k, N, count = max(test(name, seed=s, **extra) for s in range(3)); good = k == count and change < 1e-8; ok &= good; print(f'   {name:8s} {" ".join(f"{k}={v}" for k, v in extra.items()):22s} {N:6d} {k:6d} {count:6d}   {change:.0e}  {"ok" if good else "DIFFERENT"}', flush=True)
    print('all as counted' if ok else 'SOMETHING DIFFERS')
