"""The exact reduction of networks whose layers are  x -> gate(linear_2(tensor product(linear_1(x), directions, radial network)) + self-connection(x)):  NequIP and SevenNet.
The same function, and as many entries fixed to 0 or 1 as gated.py counts.

A network is a dictionary of parts of the public code:
  attributes  'one-hot', 'embedding' or 'none': what the self-connections see of the element
  embedding   parameter, elements x channels
  layers      for every layer  linear_1, tp, radial (last matrix of the radial network, hidden units x weights of the tensor product), linear_2, sc (or None), gate
  readout     the linear maps behind the last layer, matrices n x h and h x 1 (or none)"""
import torch


def scalar(i): return i.startswith('0')


def largest(M):
    """for every column: the position and the value of its largest entry"""
    i = M.abs().argmax(0); return i, torch.gather(M, 0, i.unsqueeze(0)).squeeze(0)


class Blocks:
    """the weights of an e3nn linear map, or of a tensor product with scalars, as one block for every irrep: channels in x (what is seen of the element) x channels out"""
    def __init__(s, m, masks):
        t = hasattr(m, 'irreps_in1'); i, o = (m.irreps_in1 if t else m.irreps_in), m.irreps_out; w = m.weight.data; f = masks[id(m.weight)] = torch.zeros(w.shape, dtype=torch.bool); s.b = {}; at = 0
        for ins in m.instructions:
            shape = tuple(ins.path_shape); n = int(torch.tensor(shape).prod()); a = str(i[ins.i_in1 if t else ins.i_in].ir); assert a == str(o[ins.i_out].ir) and a not in s.b; full = shape if t else (shape[0], 1, shape[1]); s.b[a] = (w[at:at + n].view(full), f[at:at + n].view(full)); at += n
        assert at == w.numel()

    def __contains__(s, a): return a in s.b
    def __getitem__(s, a): return s.b[a]


def reduce(P):
    """changes the weights in place; returns the masks of the fixed entries by the id of the parameter"""
    masks = {}; L = P['layers']; T = len(L); kind = P['attributes']; E = P['embedding'].data; fE = masks[id(P['embedding'])] = torch.zeros(E.shape, dtype=torch.bool); Z, n0 = E.shape
    one, two, sc = [Blocks(K['linear_1'], masks) for K in L], [Blocks(K['linear_2'], masks) for K in L], [Blocks(K['sc'], masks) if K['sc'] is not None else None for K in L]; R, fR = [K['radial'].data for K in L], []
    for K in L: fR.append(masks.setdefault(id(K['radial']), torch.zeros(K['radial'].shape, dtype=torch.bool)))
    outs = [[(n, str(ir)) for n, ir in K['gate'].irreps_out] for K in L]; paths = []
    for K in L:                                          # columns of the radial matrix, irreps, and the rows of linear_2 of every path
        tp = K['tp']; at = {}; start = []; c = 0
        for n, ir in tp.irreps_out: start.append(at.get(str(ir), 0)); at[str(ir)] = start[-1] + n
        paths.append([])
        for i in tp.instructions: n = tp.irreps_in1[i.i_in1].mul; paths[-1].append((slice(c, c + n), str(tp.irreps_in1[i.i_in1].ir), str(tp.irreps_out[i.i_out].ir), slice(start[i.i_out], start[i.i_out] + n))); c += n
    live = [None]*T; live[-1] = {'0e'}; need = lambda t: live[t] | {'0e'}
    for t in range(T - 1, 0, -1): live[t - 1] = {a for _, a, b, _ in paths[t] if b in need(t) and b in two[t]} | ({a for a in need(t) if a in sc[t]} if sc[t] else set())

    # 1. The element enters through matrices only.
    row = None
    if kind == 'one-hot':
        M, f = one[0]['0e']
        if sc[0]: row = torch.einsum('zi,izo->zo', E, sc[0]['0e'][0])
        E.copy_(E @ M[:, 0]); M[:, 0] = torch.eye(n0); f[:] = True
    else:
        readers = [one[0]['0e']] + ([sc[0]['0e']] if kind == 'none' and sc[0] else []); seen = [b for s in sc[1:] for b in s.b.values()] if kind == 'embedding' else []
        if Z < n0:                                       # fewer elements than channels: one-hot vectors
            for M, f in readers: X = E @ M[:, 0]; M.zero_(); M[:Z, 0] = X; f[Z:] = True
            for M, f in seen: X = torch.einsum('zs,iso->izo', E, M); M.zero_(); M[:, :Z] = X; f[:, Z:] = True
            E.zero_(); E[:, :Z] = torch.eye(Z); fE[:] = True
        else:                                            # a basis in which some n0 elements are the unit vectors
            import scipy.linalg as sl; J = torch.tensor(sl.qr(E.T.numpy(), pivoting=True)[2][:n0].copy()); G = E[J].clone(); E.copy_(E @ torch.linalg.inv(G)); E[J] = torch.eye(n0); fE[J] = True
            for M, f in readers: M[:, 0] = G @ M[:, 0]
            for M, f in seen: M.copy_(torch.einsum('rs,iso->iro', G, M))
    # 2. Weights that no path connects to the energy.
    for t in range(T):
        gone = []; at = sum(n for n, i in outs[t] if i == '0e')                                                              # columns of the scalars 0e in front of the gate: scalars, then one gate for each gated channel
        for n, i in outs[t]:
            if not scalar(i): gone += list(range(at, at + n)) if i not in live[t] else []; at += n
        for B in (two[t], sc[t]):
            for i, (M, f) in (B.b.items() if B else ()):
                if i == '0e': M[..., gone] = 0; f[..., gone] = True
                elif i not in live[t]: M.zero_(); f[:] = True
        for c, a, b, _ in paths[t]:
            if b not in need(t) or b not in two[t]: R[t][:, c] = 0; fR[t][:, c] = True
        for a, (M, f) in one[t].b.items():
            if not any(x == a and b in need(t) and b in two[t] for _, x, b, _ in paths[t]): M.zero_(); f[:] = True
    # 3. One factor for every single channel, from the input to the output.
    for t in range(T):
        alive = [p for p in paths[t] if p[2] in need(t) and p[2] in two[t]]
        for a in {p[1] for p in alive}:
            M, f = (E.unsqueeze(1), fE.unsqueeze(1)) if t == 0 and kind == 'one-hot' else one[t][a]; X = M[:, 0]; i, x = largest(X); X.div_(x); f[i, 0, torch.arange(len(x))] = True
            for c, b, _, _ in alive:
                if b == a: R[t][:, c] *= x
        for c, _, b, r in alive: i, x = largest(R[t][:, c]); R[t][:, c] /= x; fR[t][i, torch.arange(c.start, c.stop)] = True; two[t][b][0][r] *= x[:, None, None]
        for n, b in outs[t]:
            if b in live[t] and not scalar(b):
                M, f = two[t][b]; i, x = largest(M[:, 0]); M.div_(x); f[i, 0, torch.arange(n)] = True
                for M in ([sc[t][b][0]] if sc[t] and b in sc[t] else []): M.div_(x)
                for B in (one[t + 1], sc[t + 1]):
                    if B and b in B: B[b][0].mul_(x[:, None, None])
    # 4. The first self-connection multiplies one vector for every element: one row of its matrix is enough.
    if row is not None:
        M, f = sc[0]['0e']; i = E.abs().argmax(1); z = torch.arange(Z); keep = ~f[0, 0]; M.zero_(); M[i, z] = row/E[z, i][:, None]*keep; g = torch.ones_like(f); g[i, z] = ~keep; f.copy_(g)
    # 5. Two linear maps in a row at the end.
    if P['readout']:
        A, b = P['readout']; y = A.data @ b.data; masks[id(A)], masks[id(b)] = torch.zeros(A.shape, dtype=torch.bool), torch.ones(b.shape, dtype=torch.bool); A.data.zero_(); A.data[:, :1] = y; b.data.zero_(); b.data[0] = 1; masks[id(A)][:, 1:] = True
    return masks


def check(model, P, energies, inputs, expected):
    """parameters, fixed entries, whether they are 0 or 1 and as many as counted, largest relative change of the energies"""
    ps = [p for p in model.parameters() if p.requires_grad]; e0 = [energies(model, x) for x in inputs]; masks = reduce(P); e1 = [energies(model, x) for x in inputs]; k = sum(int(m.sum()) for m in masks.values())
    clean = all(bool(((p.data[masks[id(p)]] == 0) | ((p.data[masks[id(p)]] - 1).abs() < 1e-12)).all()) for p in ps if id(p) in masks); d = max(float((a - b).abs().max()/a.abs().max()) for a, b in zip(e0, e1)); return sum(p.numel() for p in ps), k, clean and k == expected, d
