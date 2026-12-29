"""The twelve trained SchNet models for QM9 of the authors: removal of the redundant parameters.

The files are Python pickles of the first format of PyTorch.  They are read without running code from them: every class becomes an empty box, and only tensors are rebuilt.
Test: the outputs for random molecules of H, C, N, O and F, and the predictions of the energy U0 for 400 molecules of QM9 against its values.
usage: python schnet_released.py <folder trained_schnet_models of http://www.quantum-machine.org/datasets/trained_schnet_models.zip> <the file gdb9.tar.gz of QM9 as distributed by DeepChem>"""
import collections, os, pickle, struct, sys, tarfile
import numpy as np, torch
import reductions

TYPES = {'FloatStorage': '<f4', 'DoubleStorage': '<f8', 'LongStorage': '<i8', 'IntStorage': '<i4', 'ByteStorage': '<u1', 'BoolStorage': '?'}


class Box:
    def __new__(cls, *a, **k): return object.__new__(cls)
    def __init__(s, *a, **k): pass
    def __setstate__(s, state): s.__dict__.update(state if isinstance(state, dict) else {})


class Reader(pickle.Unpickler):
    def __init__(s, f): super().__init__(f, encoding='latin1'); s.store = {}
    def find_class(s, module, name):
        if (module, name) == ('torch._utils', '_rebuild_tensor_v2'): return lambda key, offset, size, stride, *rest: ('tensor', key, offset, tuple(size), tuple(stride))
        if (module, name) == ('torch._utils', '_rebuild_parameter'): return lambda data, *rest: data
        if (module, name) == ('collections', 'OrderedDict'): return collections.OrderedDict
        if (module, name) in (('builtins', 'set'), ('__builtin__', 'set')): return set
        if module == 'torch' and name in TYPES: return TYPES[name]
        return type(name, (Box,), {})
    def persistent_load(s, ident):
        if ident[0] == 'module': return ident[1]
        _, kind, key, _, n, _ = ident; s.store.setdefault(key, [kind, n, None]); return key


def load(path):
    """parameters and buffers by name; a parameter that appears twice is kept once"""
    with open(path, 'rb') as f:
        assert pickle.load(f) == 0x1950a86a20f9469cfc6c and pickle.load(f) == 1001; pickle.load(f); r = Reader(f); model = r.load()
        for key in pickle.load(f): kind, n, _ = r.store[key]; assert struct.unpack('<q', f.read(8))[0] == n; r.store[key][2] = np.frombuffer(f.read(n*np.dtype(kind).itemsize), kind)
    out, seen = {}, set()
    def walk(box, prefix):
        for part in ('_parameters', '_buffers'):
            for k, t in (box.__dict__.get(part) or {}).items():
                if t is None or (t[1], t[2]) in seen: continue
                seen.add((t[1], t[2])); a = r.store[t[1]][2][t[2]:]; out[prefix + k] = torch.tensor(np.lib.stride_tricks.as_strided(a, t[3], [q*a.itemsize for q in t[4]]).copy()).double()
        for k, m in (box.__dict__.get('_modules') or {}).items():
            if isinstance(m, Box): walk(m, f'{prefix}{k}.')
    walk(model, ''); return out


ELEMENTS = [1, 6, 7, 8, 9]


def names(m):
    """the names of graph_networks.schnet; the rows of the five elements of QM9 come first"""
    order = ELEMENTS + [i for i in range(100) if i not in ELEMENTS]; p = {'emb': m['representation.embedding.weight'][order]}; T = sum(k.endswith('in2f.weight') for k in m)
    for t in range(T):
        q = f'representation.interactions.{t}.'; p[f'in{t}.w0'] = m[q + 'cfconv.in2f.weight'].T
        for i in (0, 1): p[f'filter{t}.w{i}'], p[f'filter{t}.b{i}'] = m[q + f'filter_network.{i}.weight'].T, m[q + f'filter_network.{i}.bias']
        p[f'out{t}.w0'], p[f'out{t}.b0'], p[f'out{t}.w1'], p[f'out{t}.b1'] = m[q + 'cfconv.f2out.weight'].T, m[q + 'cfconv.f2out.bias'], m[q + 'dense.weight'].T, m[q + 'dense.bias']
    q = next(k for k in m if k.endswith('out_net.0.weight'))[:-len('0.weight')]
    for i in (0, 1): p[f'read.w{i}'], p[f'read.b{i}'] = m[f'{q}{i}.weight'].T, m[f'{q}{i}.bias']
    return {k: v.clone() for k, v in p.items()}, T


def forward(p, m, z, R, T, atoms=False):
    """sum over the atoms of the outputs of the last layer"""
    act = lambda x: torch.nn.functional.softplus(x) - np.log(2.); mlp = lambda k, x: act(x @ p[f'{k}.w0'] + p[f'{k}.b0']) @ p[f'{k}.w1'] + p[f'{k}.b1']; r = (R[:, None] - R[None]).norm(dim=-1) + torch.eye(len(R)); e = torch.exp(-.5/m['representation.distance_expansion.width'][0]**2*(r[..., None] - m['representation.distance_expansion.offsets'])**2); cut = .5*(torch.cos(np.pi*r/10) + 1)*(r < 10)*(1 - torch.eye(len(R))); x = p['emb'][[ELEMENTS.index(i) for i in z]]
    for t in range(T): x = x + mlp(f'out{t}', torch.einsum('ijk,jk->ik', mlp(f'filter{t}', e)*cut[..., None], x @ p[f'in{t}.w0']))
    return mlp('read', x) if atoms else mlp('read', x).sum(0)


def molecules(path, n=400):
    """n random molecules of QM9: elements, places in Angstrom, energy U0 in eV"""
    with tarfile.open(path) as t:
        u0 = {}; lines = (l.decode().rstrip('\n').split(',') for l in t.extractfile('gdb9.sdf.csv')); head = next(lines); k = head.index('u0')
        for l in lines: u0[l[0]] = float(l[k])
        keep = set(np.random.default_rng(0).choice(sorted(u0), n, replace=False)); out, block = [], []
        for l in t.extractfile('gdb9.sdf'):
            l = l.decode().rstrip()
            if l != '$$$$': block.append(l); continue
            if block[0] in keep: m = int(block[3][:3]); a = [b.split() for b in block[4:4 + m]]; out.append(([{'H': 1, 'C': 6, 'N': 7, 'O': 8, 'F': 9}[b[3]] for b in a], torch.tensor([[float(v) for v in b[:3]] for b in a]), u0[block[0]]*27.211386))
            block = []
    return out


if __name__ == '__main__':
    torch.set_default_dtype(torch.float64); g = torch.Generator().manual_seed(0); random = []
    for i in range(30):                                                                       # random molecules of up to 15 atoms with distances of at least 0.9
        n = 5 + i % 11; R = torch.zeros(0, 3)
        while len(R) < n:
            x = torch.randn(1, 3, generator=g)*1.6
            if len(R) == 0 or (R - x).norm(dim=1).min() > .9: R = torch.cat([R, x])
        random.append(([ELEMENTS[j] for j in torch.randint(5, (n,), generator=g)], R))
    folder = sys.argv[1]; print('trained models of the authors for QM9: parameters | redundant | largest change of an output, divided by the largest output')
    for name in sorted(os.listdir(folder)):
        if not name.startswith('qm9'): continue
        m = load(os.path.join(folder, name, 'best_model')); p, T = names(m); d = p['emb'].shape[1]; N = sum(v.numel() for v in p.values()); r = reductions.schnet(p, d=d, T=T, types=5); k = sum(int(v.sum()) for v in r.fixed.values()); y, z = (torch.stack([forward(q, m, *s, T) for s in random]) for q in (p, r.p)); count = d*d + (d - 5)*d + d*d//2 + 2*d + 2*d*T + 95*d; assert k == count; assert all(bool(torch.isin(r.p[a][r.fixed[a]], torch.tensor([0., 1.])).all()) for a in r.p)
        print(f'   {name[4:]:28s} {N:,} | {k:,} = {100*k/N:.1f} % | {float((y - z).abs().max()/y.abs().max()):.0e}')
        if name == 'qm9_energy_U0':
            mean, std = m['output_modules.0.standardize.mean'], m['output_modules.0.standardize.stddev']
            mols = molecules(sys.argv[2]); energy = lambda q, el, R: float((forward(q, m, el, R, T, atoms=True)[:, 0]*std + mean).sum() + m['output_modules.0.atomref.weight'][el, 0].sum()); a, b, c = (np.array(v) for v in zip(*[(energy(p, el, R), energy(r.p, el, R), E) for el, R, E in mols])); print(f'      {len(mols)} molecules of QM9: mean absolute error {1000*np.abs(a - c).mean():.1f} meV before and {1000*np.abs(b - c).mean():.1f} meV after, median {1000*np.median(np.abs(a - c)):.1f} meV; largest change of an energy {np.abs(a - b).max():.0e} eV')
        if name == 'qm9_energy_U0': rest = p['emb'][5:]; rest = rest[rest.abs().sum(1) > 0]; print(f'      rows of the table for elements that QM9 does not contain: standard deviation {float(rest.std()):.3f}; start of the training: 1')
