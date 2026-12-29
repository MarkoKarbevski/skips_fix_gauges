"""GraphCast (Lam et al. 2023) as in its public code: forward pass, removal of the redundant parameters, and their number.

Blocks: two dense layers with SiLU in between and a layer normalization with gains and offsets at the end.
  encoder    G0, M0, a0 embed grid nodes, mesh nodes and the edges grid -> mesh;  a1 updates these edges, M1 the mesh nodes, G1 the grid nodes
  processor  b0 embeds the edges of the mesh;  be<l>, bn<l> update edges and nodes, l = 0 ... L-1
  decoder    c0 embeds the edges mesh -> grid;  c1 updates them, G2 the grid nodes;  out (without normalization) gives the forecast
  unused     Mx updates the mesh nodes once more after the last edges have been computed, and Mout turns the result into numbers that nobody reads; the first rows of M0 multiply inputs that are always zero
Two states go through identity skips: the grid nodes and the mesh nodes; so do the edges of the mesh."""
import re
import numpy as np, torch

EPS = 1e-5
ENCODER, DECODER = ['G0', 'M0', 'a0', 'a1', 'M1', 'G1'], ['c0', 'c1', 'G2']


def blocks(L): return ENCODER + ['b0'] + [f'b{k}{l}' for l in range(L) for k in 'en'] + DECODER

def shapes(d, L, F, C, with_unused=True):
    """F: number of inputs at a grid node with the 3 numbers of its place; all hidden layers have d units"""
    inputs = {'G0': F, 'M0': F, 'a0': 4, 'a1': 3*d, 'M1': 2*d, 'G1': d, 'b0': 4, 'c0': 4, 'c1': 3*d, 'G2': 2*d, 'Mx': d}; inputs.update({f'be{l}': 3*d for l in range(L)}); inputs.update({f'bn{l}': 2*d for l in range(L)}); s = {}
    for k in blocks(L) + ['Mx']*with_unused: s.update({f'{k}.w0': (inputs[k], d), f'{k}.b0': (d,), f'{k}.w1': (d, d), f'{k}.b1': (d,), f'{k}.scale': (d,), f'{k}.offset': (d,)})
    for k in ['out'] + ['Mout']*with_unused: s.update({f'{k}.w0': (d, d), f'{k}.b0': (d,), f'{k}.w1': (d, C), f'{k}.b1': (C,)})
    return s


def released(path):
    """parameters of a released file under the names above, in 64 bit, and the names of the file"""
    f = np.load(path, allow_pickle=False); names = {'grid2mesh_gnn': {'encoder_nodes_grid_nodes': 'G0', 'encoder_nodes_mesh_nodes': 'M0', 'encoder_edges_grid2mesh': 'a0', 'processor_edges_0_grid2mesh': 'a1', 'processor_nodes_0_mesh_nodes': 'M1', 'processor_nodes_0_grid_nodes': 'G1'}, 'mesh2grid_gnn': {'encoder_edges_mesh2grid': 'c0', 'processor_edges_0_mesh2grid': 'c1', 'processor_nodes_0_grid_nodes': 'G2', 'processor_nodes_0_mesh_nodes': 'Mx', 'decoder_nodes_grid_nodes': 'out', 'decoder_nodes_mesh_nodes': 'Mout'}, 'mesh_gnn': {'encoder_edges_mesh': 'b0'}}
    p, old = {}, {}
    for k in f.files:
        if not k.startswith('params:'): continue
        net, rest = k[7:].split('/~_networks_builder/'); m = re.match(r'(.*?)_(?:mlp/~/linear_(\d):(w|b)|layer_norm:(scale|offset))$', rest); q = re.match(r'processor_(edges|nodes)_(\d+)_mesh', m[1]); b = names[net].get(m[1]) or f'b{q[1][0]}{q[2]}'; n = f'{b}.{m[3]}{m[2]}' if m[2] else f'{b}.{m[4]}'; p[n] = torch.tensor(f[k]).double(); old[n] = k
    return p, old


class Globe:
    """a graph with the structure of GraphCast: edges grid -> mesh (a), mesh -> mesh (b), mesh -> grid (c, three to every grid node), and their fixed inputs"""
    def __init__(s, grid, mesh, a, b, c, xg, xm, ea, eb, ec): s.grid, s.mesh, s.a, s.b, s.c, s.xg, s.xm, s.ea, s.eb, s.ec = grid, mesh, a, b, c, xg, xm, ea, eb, ec

def random_globe(grid, mesh, seed=0):
    g = torch.Generator().manual_seed(seed); r = lambda *s: torch.randn(s, generator=g, dtype=torch.float64); place = lambda n: torch.nn.functional.normalize(r(n, 3), dim=1); pg, pm = place(grid), place(mesh); D = torch.cdist(pg, pm); Dm = torch.cdist(pm, pm); a = torch.nonzero(D < torch.quantile(D.min(1)[0], .9)*1.6).T; b = torch.nonzero((Dm < torch.sort(Dm, 1)[0][:, 6:7]) & (Dm > 0)).T; near = torch.argsort(D, 1)[:, :3]; c = torch.stack([near.reshape(-1), torch.arange(grid).repeat_interleave(3)])
    edge = lambda x, y: torch.cat([(x - y).norm(dim=1, keepdim=True), x - y], 1); return Globe(grid, mesh, a, b, c, pg, pm, edge(pg[a[0]], pm[a[1]]), edge(pm[b[0]], pm[b[1]]), edge(pm[c[0]], pg[c[1]]))


def forward(p, g, X, L):
    """X: inputs of the grid nodes without the numbers of their place; returns the output numbers of the grid nodes"""
    def mlp(k, *parts): return torch.nn.functional.silu(sum_parts(p[f'{k}.w0'], parts) + p[f'{k}.b0']) @ p[f'{k}.w1'] + p[f'{k}.b1']
    def sum_parts(w, parts):
        i, y = 0, 0.
        for x in parts: y = y + x @ w[i:i + x.shape[1]]; i += x.shape[1]
        assert i == w.shape[0]; return y
    def block(k, *parts): z = mlp(k, *parts); z = z - z.mean(1, keepdim=True); return z/torch.sqrt((z**2).mean(1, keepdim=True) + EPS)*p[f'{k}.scale'] + p[f'{k}.offset']
    def total(m, at, n): return torch.zeros(n, m.shape[1], dtype=m.dtype).index_add(0, at, m)
    G = block('G0', X, g.xg); M = block('M0', torch.zeros(g.mesh, X.shape[1], dtype=X.dtype), g.xm); a = block('a1', block('a0', g.ea), G[g.a[0]], M[g.a[1]]); M, G = M + block('M1', M, total(a, g.a[1], g.mesh)), G + block('G1', G)
    e = block('b0', g.eb)
    for l in range(L): m = block(f'be{l}', e, M[g.b[0]], M[g.b[1]]); M = M + block(f'bn{l}', M, total(m, g.b[1], g.mesh)); e = e + m
    c = block('c1', block('c0', g.ec), M[g.c[0]], G[g.c[1]]); G = G + block('G2', G, total(c, g.c[1], g.grid)); return mlp('out', G)


def readers(L):
    """which part of which first layer reads each state: (state, how many of its writers have acted, block, part)"""
    r = [('a0', 1, 'a1', 0), ('G', 1, 'a1', 1), ('M', 1, 'a1', 2), ('M', 1, 'M1', 0), ('a1', 1, 'M1', 1), ('G', 1, 'G1', 0), ('c0', 1, 'c1', 0), ('M', L + 2, 'c1', 1), ('G', 2, 'c1', 2), ('G', 2, 'G2', 0), ('c1', 1, 'G2', 1), ('G', 3, 'out', 0)]
    for l in range(L): r += [('b', l + 1, f'be{l}', 0), ('M', l + 2, f'be{l}', 1), ('M', l + 2, f'be{l}', 2), ('M', l + 2, f'bn{l}', 0)]
    return r

def writers(L): return {'G': ['G0', 'G1', 'G2'], 'M': ['M0', 'M1'] + [f'bn{l}' for l in range(L)], 'b': ['b0'] + [f'be{l}' for l in range(L - 1)], 'a0': ['a0'], 'a1': ['a1'], 'c0': ['c0'], 'c1': ['c1'], 'last': [f'be{L - 1}']}


def reduce(p, L, degree=3):
    """the same function with fixed entries; returns the new parameters and, for each name, which entries are fixed.  Offsets of sums over a varying number of edges cannot be removed: they become 1 in one channel and 0 in the others"""
    p = {k: v.clone() for k, v in p.items()}; fixed = {k: torch.zeros(v.shape, dtype=torch.bool) for k, v in p.items()}; d = p['G0.scale'].shape[0]; W, R = writers(L), readers(L); part = lambda b, i: (f'{b}.w0', slice(i*d, (i + 1)*d)); one = torch.ones(d, dtype=torch.float64)
    summed = [('a1', 'M1')] + [(f'be{l}', f'bn{l}') for l in range(L)]                        # blocks whose outputs are summed over a varying number of edges, and the block that reads the sum in its second part
    def fix(k, value, where=None):
        if where is None: where = torch.ones_like(fixed[k])
        assert not (fixed[k] & where).any(), k; p[k] = torch.where(where, torch.as_tensor(value, dtype=torch.float64), p[k]); fixed[k] |= where
    # 1. parameters that never act
    for k in p:
        if k.split('.')[0] in ('Mx', 'Mout'): fix(k, 0.)
    w = torch.zeros_like(fixed['M0.w0']); w[:-3] = True; fix('M0.w0', 0., w)
    # 2. scales: in every state the largest gain of each channel becomes 1
    for s, b in W.items():
        g = torch.stack([p[f'{k}.scale'] for k in b]); top = g.abs().argmax(0); t = g[top, torch.arange(d)]
        for i, k in enumerate(b): fix(f'{k}.scale', 1., top == i) ; p[f'{k}.scale'] = torch.where(top == i, 1., p[f'{k}.scale']/t); p[f'{k}.offset'] = p[f'{k}.offset']/t
        for q, _, b2, i in R:
            if q == s: k, r = part(b2, i); p[k][r] *= t[:, None]
        if s in ('b', 'last'):
            for k, b2 in summed[1:]:
                if k in b: k2, r = part(b2, 1); p[k2][r] *= t[:, None]
    # 3. rotations of the states with a single writer (gains 1): zeros in the second matrix of the writer
    for s in ('a0', 'a1', 'c0', 'c1', 'last'):
        b = W[s][0]; w1 = p[f'{b}.w1']; r = (w1 - w1.mean(1, keepdim=True))[:d - 1]; e = (torch.eye(d, dtype=torch.float64) - 1/d)[:d - 1]; Q = torch.linalg.qr(r.T)[0] @ torch.linalg.qr(e.T)[0].T + 1/d; p[f'{b}.w1'], p[f'{b}.b1'], p[f'{b}.offset'] = w1 @ Q, p[f'{b}.b1'] @ Q, p[f'{b}.offset'] @ Q
        k, r = part(*{'a0': ('a1', 0), 'a1': ('M1', 1), 'c0': ('c1', 0), 'c1': ('G2', 1), 'last': (f'bn{L - 1}', 1)}[s]); p[k][r] = Q.T @ p[k][r]
    # 4. a common shift of the numbers before a normalization: the last column of the second matrix and the last bias become 0
    for b in blocks(L):
        z = torch.zeros(d, dtype=torch.bool); z[-1] = True; p[f'{b}.w1'] = p[f'{b}.w1'] - p[f'{b}.w1'][:, -1:]; p[f'{b}.b1'] = p[f'{b}.b1'] - p[f'{b}.b1'][-1]; fix(f'{b}.w1', 0., z.expand_as(p[f'{b}.w1'])); fix(f'{b}.b1', 0., z)
    for s in ('a0', 'a1', 'c0', 'c1', 'last'): b = W[s][0]; i, j = torch.meshgrid(torch.arange(d), torch.arange(d), indexing='ij'); z = (j > i) & (j <= d - 2) & (i <= d - 3); assert p[f'{b}.w1'][z].abs().max() < 1e-9*p[f'{b}.w1'].abs().max(); fix(f'{b}.w1', 0., z)
    # 5. offsets
    for b, b2 in summed:                                                                      # the sum of the outputs of b divided by the gains is known up to its offset, times the number of edges
        c, o = p[f'{b}.scale'], p[f'{b}.offset']; k, r = part(b2, 1); i = c.abs().argmin(); new = torch.zeros(d, dtype=torch.float64); new[i] = 1.; p[k][r] = p[k][r] - ((1/c)[:, None])*((new - o) @ p[k][r])*c[i]
        if b not in ('a1', f'be{L - 1}'):
            for q, n, b3, i3 in R:
                if q == 'b' and b in W['b'][:n]: k3, r3 = part(b3, i3); p[f'{b3}.b0'] = p[f'{b3}.b0'] + (o - new) @ p[k3][r3]
        fix(f'{b}.offset', new)
    for s, b in W.items():
        for i, k in enumerate(b):
            if any(k == x for x, _ in summed): continue
            o = p[f'{k}.offset']
            for q, n, b2, j in R:
                if q == s and i < n: k2, r = part(b2, j); p[f'{b2}.b0'] = p[f'{b2}.b0'] + (degree if s == 'c1' else 1)*(o @ p[k2][r])
            fix(f'{k}.offset', 0.)
    # 6. a layer that reads a state after a single writer sees a hyperplane only: one row of its matrix becomes 0
    for s, n, b, i in R:
        if n == 1 and s != 'a1' and not (s == 'b' and False):
            c = p[f'{W[s][0]}.scale']; k, r = part(b, i); j = int(c.abs().argmin()); p[k][r] = p[k][r] - ((1/c)[:, None])*(p[k][r][j]*c[j]); z = torch.zeros_like(fixed[k]); z[i*d + j] = True; fix(k, 0., z)
    return p, fixed


def count(d, L, F, C, unused=True):
    stream = lambda w: d + {1: (d - 1)*(d - 2)//2, 2: 2}.get(w, 0); never = (F - 3)*d + (2*d*d + 4*d) + (d*d + d + d*C + C if unused else 0)
    return never, (10 + 2*L)*(d + 1) + stream(3) + stream(L + 2) + stream(L) + 5*stream(1) + 2*(L + 9)*d
