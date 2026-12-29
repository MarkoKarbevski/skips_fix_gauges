"""Famous graph networks at small size: number of redundant parameters, measured and counted.

Every network is written as in its public code, acts on many random graphs at once and has all its parameters in one dictionary.
redundant parameters = number of parameters - rank of the Jacobian of all outputs in all parameters (64 bit).
usage: python graph_networks.py [name ...]"""
import sys, time
import torch
from torch.func import jvp, vmap

torch.set_default_dtype(torch.float64); torch.set_num_threads(1)
relu, softmax = torch.relu, torch.softmax


class Graphs:
    """G random graphs with n nodes: A adjacency (G, n, n), X features, Z node types, R positions, E bond types"""
    def __init__(s, G, n, F, seed=0, types=3, bonds=2, p=.4, directed=False):
        g = torch.Generator().manual_seed(seed); U = (torch.rand(G, n, n, generator=g) < p).double(); A = torch.triu(U, 1); s.A = A + A.transpose(1, 2)
        if directed: s.A = U*(1 - torch.eye(n))
        s.X = torch.randn(G, n, F, generator=g); s.R = torch.randn(G, n, 3, generator=g)*1.2; s.Z = torch.nn.functional.one_hot(torch.randint(types, (G, n), generator=g), types).double(); b = torch.randint(bonds, (G, n, n), generator=g); b = torch.triu(b, 1); b = b + b.transpose(1, 2); s.E = torch.nn.functional.one_hot(b, bonds).double(); s.G, s.n = G, n
        s.D = ((s.R[:, :, None] - s.R[:, None])**2).sum(-1); s.loop = torch.eye(n); d = (s.A + s.loop).sum(-1)**-.5; s.S = d[:, :, None]*(s.A + s.loop)*d[:, None]; deg = s.A.sum(-1, keepdim=True); s.mean = s.A/torch.where(deg > 0, deg, 1.)


def shifted(z): return z - z.mean(-1, keepdim=True)                                                    # a softmax sees the numbers of the classes only up to a common shift

def mlp(p, name, x, act, last=True):
    i = 0
    while f'{name}.w{i}' in p:
        x = x @ p[f'{name}.w{i}'] + p.get(f'{name}.b{i}', 0.); i += 1
        if last is False or f'{name}.w{i}' in p: x = act(x)
    return x

def sizes(name, *d, bias=True):
    r = {}
    for i in range(len(d) - 1):
        r[f'{name}.w{i}'] = (d[i], d[i + 1])
        if bias: r[f'{name}.b{i}'] = (d[i + 1],)
    return r


# ------------------------------------------------------------------ the networks: each returns (shapes of the parameters, forward function, redundant parameters by the count, graphs)
def gcn(F=5, h=4, C=3):                                                                                # Kipf and Welling: no biases
    s = {**sizes('1', F, h, bias=False), **sizes('2', h, C, bias=False)}
    return s, lambda p, g: shifted(g.S @ relu(g.S @ g.X @ p['1.w0']) @ p['2.w0']), 2*h, Graphs(12, 6, F)

def sage(F=5, d=4, C=3, softmaxed=True):                                                               # GraphSAGE, mean aggregator, public code: states of neighbors and own state side by side, length 1 at the end
    s = {**sizes('self1', F, d, bias=False), **sizes('neigh1', F, d, bias=False), **sizes('self2', 2*d, d, bias=False), **sizes('neigh2', 2*d, d, bias=False), **sizes('out', 2*d, C)}
    def f(p, g):
        x = relu(torch.cat([g.X @ p['self1.w0'], g.mean @ g.X @ p['neigh1.w0']], -1)); x = torch.cat([x @ p['self2.w0'], g.mean @ x @ p['neigh2.w0']], -1); x = x/torch.sqrt(torch.clamp((x**2).sum(-1, keepdim=True), 1e-12)); y = mlp(p, 'out', x, None); return shifted(y) if softmaxed else y
    return s, f, 2*d + d*(d - 1) + 1 + (2*d + 1)*softmaxed, Graphs(24, 6, F)

def attention_head(p, k, x, g): v = x @ p[f'{k}.W']; e = (v @ p[f'{k}.l'] + p[f'{k}.lb']) + (v @ p[f'{k}.r'] + p[f'{k}.rb']).transpose(1, 2); e = torch.nn.functional.leaky_relu(e, .2); return softmax(torch.where(g.A + g.loop > 0, e, -1e9), -1) @ v + p[f'{k}.b']

def gat(F=5, d=3, H=2, C=3):                                                                           # GAT, public code: two attention vectors with biases, ELU, one output head
    s = {}
    for k, a, b in [(f'h{i}', F, d) for i in range(H)] + [('out', H*d, C)]: s.update({f'{k}.W': (a, b), f'{k}.l': (b, 1), f'{k}.lb': (1,), f'{k}.r': (b, 1), f'{k}.rb': (1,), f'{k}.b': (b,)})
    def f(p, g): return shifted(attention_head(p, 'out', torch.nn.functional.elu(torch.cat([attention_head(p, f'h{i}', g.X, g) for i in range(H)], -1)), g))
    return s, f, H + (1 + C + 1), Graphs(24, 6, F)

def gat_ppi(F=5, d=3, H=2, C=3, Hout=2):                                                              # GAT for protein graphs, public code: three layers, the second with a skip that has its own matrix and bias, the heads of the last layer are averaged, sigmoid outputs
    s = {}
    for k, a, b in [(f'g{i}', F, d) for i in range(H)] + [(f'h{i}', H*d, d) for i in range(H)] + [(f'out{i}', H*d, C) for i in range(Hout)]: s.update({f'{k}.W': (a, b), f'{k}.l': (b, 1), f'{k}.lb': (1,), f'{k}.r': (b, 1), f'{k}.rb': (1,), f'{k}.b': (b,)})
    for i in range(H): s.update({f'h{i}.skip': (H*d, d), f'h{i}.skipb': (d,)})
    def f(p, g):
        elu = torch.nn.functional.elu; x = elu(torch.cat([attention_head(p, f'g{i}', g.X, g) for i in range(H)], -1)); x = elu(torch.cat([attention_head(p, f'h{i}', x, g) + x @ p[f'h{i}.skip'] + p[f'h{i}.skipb'] for i in range(H)], -1)); return sum(attention_head(p, f'out{i}', x, g) for i in range(Hout))/Hout
    return s, f, 2*H + H*d + Hout + (Hout - 1)*C, Graphs(40, 6, F)

def gin(F=3, h=4, C=2, layers=3):                                                         # GIN-0: sum over the node and its neighbors, two dense layers with batch normalization each, sums over the nodes of all states; the means and variances are stored numbers, as in a trained network: those of the first call
    s = {}
    for l in range(layers): s.update({**sizes(f'{l}', F if l == 0 else h, h, h), **{f'{l}.{k}{i}': (h,) for i in (0, 1) for k in ('scale', 'offset')}})
    for l in range(layers + 1): s.update(sizes(f'read{l}', F if l == 0 else h, C))
    stored = {}
    def norm(p, l, i, z):
        if (l, i) not in stored: stored[l, i] = (z.mean((0, 1)).detach(), z.var((0, 1), unbiased=False).detach())
        m, v = stored[l, i]; return (z - m)/(v + 1e-5)**.5*p[f'{l}.scale{i}'] + p[f'{l}.offset{i}']
    def f(p, g):
        x = g.X; y = mlp(p, 'read0', x.sum(1), None)
        for l in range(layers):
            x = (g.A + g.loop) @ x
            for i in (0, 1): x = relu(norm(p, l, i, x @ p[f'{l}.w{i}'] + p[f'{l}.b{i}']))
            y = y + mlp(p, f'read{l + 1}', x.sum(1), None)
        return shifted(y)
    f.stored = stored; return s, f, 3*2*h*layers + layers*C + (F + h*layers + 1), Graphs(500, 5, F)

def ggnn(d=4, bonds=2, steps=3, C=2):                                                                  # gated graph network: one matrix for each type and direction of an edge, GRU without biases, dense layer on the states
    s = {'in': (bonds, d, d), 'out': (bonds, d, d), 'bias': (2*d,), **{f'gru.{k}w': (2*d, d) for k in 'zrh'}, **{f'gru.{k}u': (d, d) for k in 'zrh'}, **sizes('read', d, C)}
    def f(p, g): return mlp(p, 'read', states(p, g, torch.einsum('gvwb,bij->gvwij', g.E*g.A[..., None], p['in']), torch.einsum('gwvb,bij->gvwij', g.E*g.A[..., None], p['out']), steps, g.X), None)
    return s, f, 2*d*d, Graphs(60, 6, d, directed=True, bonds=bonds)

def states(p, g, Ain, Aout, steps, x):
    for _ in range(steps):
        m = torch.cat([torch.einsum('gvwij,gwi->gvj', Ain, x), torch.einsum('gvwij,gwi->gvj', Aout, x)], -1) + p['bias']; z = torch.sigmoid(m @ p['gru.zw'] + x @ p['gru.zu']); r = torch.sigmoid(m @ p['gru.rw'] + x @ p['gru.ru']); x = (1 - z)*x + z*torch.tanh(m @ p['gru.hw'] + (r*x) @ p['gru.hu'])
    return x

def mpnn(F=2, d=2, e=4, depth=2, bonds=2, steps=2, h=3, C=1, sets=3):                                   # enn-s2s: a network turns the bond type (zeros without a bond) and the distance into the matrix of an edge, GRU, set2set, dense layers
    D = d + F; s = {**sizes('in', bonds + 1, *[e]*depth, d*d), **sizes('out', bonds + 1, *[e]*depth, d*d), 'bias': (2*d,), **{f'gru.{k}w': (2*d, d) for k in 'zrh'}, **{f'gru.{k}u': (d, d) for k in 'zrh'}, 'att1': (D, D), 'att2': (D, D), 'v': (D, 1), **{f'lstm.{k}m': (2*D, D) for k in 'ifco'}, **{f'lstm.{k}b': (D,) for k in 'ifco'}, **sizes('read', 2*D, h, C)}
    def f(p, g):
        bond = g.E*g.A[..., None]; off = (1 - g.loop)[..., None, None]; r = g.D[..., None]**.5; Ain, Aout = ((mlp(p, k, torch.cat([b, r - 1.5], -1), relu)).reshape(g.G, g.n, g.n, d, d)*off for k, b in (('in', bond), ('out', bond.transpose(1, 2)))); x = torch.cat([states(p, g, Ain, Aout, steps, torch.nn.functional.pad(g.X, (0, d - F))), g.X], -1) @ p['att1']
        m = torch.zeros(g.G, 2*D); c = torch.zeros(g.G, D); q = lambda k, m: m @ p[f'lstm.{k}m'] + p[f'lstm.{k}b']
        for _ in range(sets): c = torch.sigmoid(q('f', m))*c + torch.sigmoid(q('i', m))*torch.tanh(torch.sigmoid(q('c', m))); y = torch.sigmoid(q('o', m))*torch.tanh(c); a = softmax((torch.tanh((y @ p['att2'])[:, None] + x) @ p['v'])[..., 0], -1); m = torch.cat([y, torch.einsum('gn,gni->gi', a, x)], -1)
        return mlp(p, 'read', m, relu)
    return s, f, 2*d*d + 2*depth*e + h, Graphs(1400, 5, F, bonds=bonds, p=.6)

def rgcn(F=4, h=4, C=3, relations=6, B=2):                                                             # R-GCN with bases: the matrix of relation r is a sum of B matrices with coefficients a_rb
    s = {'V1': (B, F, h), 'a1': (relations, B), 'V2': (B, h, C), 'a2': (relations, B)}
    def f(p, g):
        A = torch.einsum('gvwb,gvw->bgvw', g.E, g.A); A = torch.cat([A/torch.clamp(A.sum(-1, keepdim=True), 1.), torch.eye(g.n).expand(1, g.G, -1, -1)]); x = relu(torch.einsum('rgvw,gwi,rb,bij->gvj', A, g.X, p['a1'], p['V1'])); return shifted(torch.einsum('rgvw,gwi,rb,bij->gvj', A, x, p['a2'], p['V2']))
    return s, f, 2*B*B + h + B*h, Graphs(30, 7, F, bonds=relations - 1, directed=True)

def schnet(d=4, T=2, types=2, basis=5, rows=3):                                                                # SchNet: distances through a filter network, shifted softplus, identity skips, sum over the atoms; as many filters as features, fewer elements than features, a table with more elements than the data
    k = d
    act = lambda x: torch.nn.functional.softplus(x) - 0.6931471805599453; s = {'emb': (rows, d)}
    for t in range(T): s.update({**sizes(f'in{t}', d, k, bias=False), **sizes(f'filter{t}', basis, k, k), **sizes(f'out{t}', k, d, d)})
    s.update(sizes('read', d, max(d//2, 1), 1))
    def f(p, g):
        x = g.Z @ p['emb'][:types]; r = torch.sqrt(g.D + g.loop); e = torch.exp(-2*(r[..., None] - torch.linspace(.3, 3, basis))**2)
        for t in range(T): x = x + mlp(p, f'out{t}', torch.einsum('gvwk,gwk->gvk', mlp(p, f'filter{t}', e, act)*(1 - g.loop)[..., None], x @ p[f'in{t}.w0']), act)
        return mlp(p, 'read', x, act).sum(1)
    return s, f, d*d + (d - types)*d + (d - d//2)*d + 2*d + 2*k*T + (rows - types)*d, Several([Graphs(300, 5, 1, types=types, seed=1), Graphs(300, 6, 1, types=types, seed=2)])

def egnn(F=3, d=4, T=2, powers=2):                                                                               # EGNN for QM9, public code: SiLU, attention on the edges, identity skips, dense layers before and after the sum over the atoms; inputs: element type times powers of the charge
    act = torch.nn.functional.silu; s = sizes('emb', F*powers, d); charge = torch.stack([(torch.arange(1., F + 1)/F)**k for k in range(powers)], -1)
    for t in range(T): s.update({**sizes(f'edge{t}', 2*d + 1, d, d), **sizes(f'att{t}', d, 1), **sizes(f'node{t}', 2*d, d, d)})
    s.update({**sizes('dec', d, d, d), **sizes('read', d, d, 1)})
    def f(p, g):
        x = mlp(p, 'emb', (g.Z[..., None]*charge).flatten(-2), None); n = g.n
        for t in range(T): m = mlp(p, f'edge{t}', torch.cat([x[:, :, None].expand(-1, -1, n, -1), x[:, None].expand(-1, n, -1, -1), g.D[..., None]], -1), act, last=False); m = m*torch.sigmoid(mlp(p, f'att{t}', m, None)); x = x + mlp(p, f'node{t}', torch.cat([x, torch.einsum('gvwk,vw->gvk', m, 1 - g.loop)], -1), act)
        return mlp(p, 'read', mlp(p, 'dec', x, act).sum(1), act)
    return s, f, 5*d*d + (T + 5 - 3*F)*d + F*(powers - 1)*d, Several([Graphs(500, 5, 1, types=F, seed=1), Graphs(500, 4, 1, types=F, seed=2)])

def gcnii(F=5, d=4, C=3, L=3):                                                                         # GCNII: the first state is mixed into every layer, identity plus a matrix; one scale for all states that meet the first one, one for the last
    s = {**sizes('first', F, d), **{f'W{l}': (d, d) for l in range(L)}, **sizes('out', d, C)}
    def f(p, g):
        import math
        x = x0 = relu(mlp(p, 'first', g.X, None))
        for l in range(L): b = math.log(.5/(l + 1) + 1); u = .9*g.S @ x + .1*x0; x = relu((1 - b)*u + b*u @ p[f'W{l}'])
        return shifted(mlp(p, 'out', x, None))
    return s, f, 2*d + d + 1, Graphs(40, 6, F)

class Several:
    """graphs of different sizes"""
    def __init__(s, parts): s.parts = parts


NETWORKS = dict(gcn=gcn, sage=sage, gat=gat, gat_ppi=gat_ppi, gin=gin, ggnn=ggnn, mpnn=mpnn, rgcn=rgcn, schnet=schnet, egnn=egnn, gcnii=gcnii)
SIZES = dict(gcn=[{}, dict(F=4, h=6, C=4)], sage=[{}, dict(d=3), dict(softmaxed=False)], gat=[{}, dict(H=3, d=2)], gat_ppi=[{}, dict(H=3, d=2, Hout=3)], gin=[{}, dict(layers=2, h=5)], ggnn=[{}, dict(d=3, bonds=3)], mpnn=[{}, dict(e=5), dict(h=4)], rgcn=[{}, dict(B=3, relations=7)], schnet=[{}, dict(T=3), dict(d=6, rows=2), dict(d=5, types=3, rows=4)], egnn=[{}, dict(T=3), dict(T=3, d=5)], gcnii=[{}, dict(d=5, L=4)])


def flat(shapes): return sum(int(torch.tensor(s).prod()) for s in shapes.values())

def split(theta, shapes):
    p, i = {}, 0
    for k, s in shapes.items(): n = int(torch.tensor(s).prod()); p[k] = theta[i:i + n].reshape(s); i += n
    return p

def start(shapes, seed=0):
    """random weights; biases and offsets are small and gains near 1, so that few ReLU units are always on or always off"""
    g = torch.Generator().manual_seed(seed); return torch.cat([(torch.randn(s, generator=g)*(.3 if len(s) == 1 else 1.3/max(s[-2], 1)**.5) + (1. if '.scale' in k else 0.)).reshape(-1) for k, s in shapes.items()])

def centered(shapes, g, seed):
    """MPNN: random weights with the biases of the ReLU units of the two edge networks set so that every unit is active on a part of the edges"""
    th = start(shapes, seed); p = split(th, shapes); bond = g.E*g.A[..., None]; r = g.D[..., None]**.5; off = (1 - g.loop).bool()
    for k, b in (('in', bond), ('out', bond.transpose(1, 2))):
        x = torch.cat([b, r - 1.5], -1)[:, off]; i = 0
        while f'{k}.w{i + 1}' in p: z = x @ p[f'{k}.w{i}']; q = torch.rand(z.shape[-1], generator=torch.Generator().manual_seed(seed + 100*i))*.5 + .25; p[f'{k}.b{i}'].copy_(-torch.stack([torch.quantile(z[..., j].reshape(-1)[::7], q[j]) for j in range(z.shape[-1])])); x = relu(z + p[f'{k}.b{i}']); i += 1
    return th

def outputs(f, shapes, graphs):
    parts = graphs.parts if isinstance(graphs, Several) else [graphs]; return lambda t: torch.cat([f(split(t, shapes), g).reshape(-1) for g in parts])

def jacobian(y, theta, chunk=64): return vmap(lambda v: jvp(y, (theta,), (v,))[1], chunk_size=chunk)(torch.eye(len(theta))).T

def rank(J):
    """singular values above 1e-13 of the largest one; the last value above and the first below"""
    J = J/torch.clamp(J.norm(dim=0, keepdim=True), 1e-300); s = torch.linalg.svdvals(J); s = s/s[0]; r = int((s > 1e-13).sum()); return r, float(s[r - 1]), float(s[r]) if r < len(s) else 0.


if __name__ == '__main__':
    ok, SEEDS = True, 12                                                     # the count is an upper bound for every start (reductions.py), so one start that reaches it is enough
    for name, make in NETWORKS.items():
        if len(sys.argv) > 1 and name not in sys.argv[1:]: continue
        for extra in SIZES[name]:
            t = time.time(); runs = []
            for seed in range(SEEDS):
                shapes, f, count, graphs = make(**extra); y = outputs(f, shapes, graphs); theta = centered(shapes, graphs, seed) if name == 'mpnn' else start(shapes, seed); y(theta); runs.append(rank(jacobian(y, theta)))
                if runs[-1][0] == flat(shapes) - count: break
            N = flat(shapes); r, a, b = max(runs); good = N - r == count; ok &= good
            print(f'{name:8s} {" ".join(f"{k}={v}" for k, v in extra.items()):22s} {N:5d} parameters, largest rank {r:5d} of {[x[0] for x in runs]} (last {a:.0e}, next {b:.0e}): {N - r:4d} redundant, counted {count:4d}  {"ok" if good else "DIFFERENT"}   {time.time() - t:.0f} s', flush=True)
    print('all as counted' if ok else 'SOMETHING DIFFERS')
