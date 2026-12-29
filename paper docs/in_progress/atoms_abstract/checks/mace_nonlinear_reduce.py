"""The exact reduction of gated MACE networks (two layers, the design of MACE-MH-1): the same function, and as many entries fixed to 0 or 1 as redundant_gated counts.

The released model: mace_nonlinear_released.py"""
from mace_nonlinear import *
from mace_reduce import blocks, degrees, largest, clear, absorb, normalize
import copy, scipy.linalg as sl


def split(p, f, shapes):
    """a flat weight as the blocks of an e3nn linear map"""
    out = []; at = 0
    for a, b in shapes: out.append((p.view(-1)[at:at + a*b].view(a, b), f.view(-1)[at:at + a*b].view(a, b))); at += a*b
    assert at == p.numel(); return out


def basis(writers, readers, keep):
    """h coordinates, written by the matrices in writers and read by those in readers (values and masks): fixes state(m, h, b) entries.  Returns for every column of the reader number `keep` its coordinate, if it reads only that one"""
    B = torch.cat([R for R, _ in readers], 1); h, b = B.shape; at = sum(R.shape[1] for R, _ in readers[:keep]); n = readers[keep][0].shape[1]
    if b <= h:
        for W, f in writers: X = W @ B; W.zero_(); W[:, :b] = X; f[:, b:] = True
        B = torch.eye(h)[:, :b]; piv = {c: c for c in range(b)}; fixed = torch.ones(h, b, dtype=torch.bool)
    else:
        J = np.sort(sl.qr(B.numpy(), pivoting=True, mode='r')[1][:h]); G = B[:, J].clone(); B = torch.linalg.solve(G, B); B[:, J] = torch.eye(h); piv = {int(c): j for j, c in enumerate(J)}; fixed = torch.zeros(h, b, dtype=torch.bool); fixed[:, J] = True
        for W, _ in writers: W.copy_(W @ G)
    c = 0
    for R, f in readers: R.copy_(B[:, c:c + R.shape[1]]); f |= fixed[:, c:c + R.shape[1]]; c += R.shape[1]
    return {k: piv[at + k] for k in range(n) if at + k in piv}


def reduce_gated(model, Z, h, e, q, L, heads, lmax, **rest):
    m = copy.deepcopy(model); P = dict(m.named_parameters()); F = {k: torch.zeros(p.shape, dtype=torch.bool) for k, p in P.items()}; n, Q = lmax + 1, q*heads; assert Z <= h and Q <= h
    v = lambda name, *shape: (P[name].data.view(*shape), F[name].view(*shape)); cut = lambda name, shapes: split(P[name].data, F[name], shapes)
    with torch.no_grad():
        (E, fE), (U1, fU1), (K1, fK1), (M1, fM1) = v('node_embedding.linear.weight', Z, h), v('interactions.0.linear_up.weight', h, e), v('interactions.0.skip_tp.weight', h, h), v('products.0.linear.weight', L + 1, h, h)
        (U2, fU2), (K2, fK2), (M2, fM2), (r1, f1), (R, fR), (r2, f2) = v('interactions.1.linear_up.weight', L + 1, h, e), v('interactions.1.skip_tp.weight', h, h), v('products.1.linear.weight', h, h), v('readouts.0.linear.weight', h, heads), v('readouts.1.linear_1.weight', h, Q), v('readouts.1.linear_2.weight', Q, heads)
        p = [blocks(I, L, e) for I in m.interactions]; res = [cut('interactions.0.linear_res.weight', [(e, n*h)]), cut('interactions.1.linear_res.weight', [(e, n*h)] + [(e, h)]*L)]; two = [v(f'interactions.{t}.linear_2.weight', n, h, h) for t in (0, 1)]
        one = [cut(f'interactions.{t}.linear_1.weight', [(e, n*h if l == 0 else h) for *_, l in sorted(p[t], key=lambda x: x[2])]) for t in (0, 1)]; last = [max(int(k.split('.')[4]) for k in P if k.startswith(f'interactions.{t}.conv_tp_weights.net')) for t in (0, 1)]
        # 1. The last hidden state is read by h x Q numbers only, and a head reads only its own units.
        A, C = M2 @ R, K2 @ R; M2.zero_(); K2.zero_(); R.zero_(); M2[:, :Q] = A; K2[:, :Q] = C; R[:Q] = torch.eye(Q); fM2[:, Q:] = True; fK2[:, Q:] = True; fR[:] = True
        other = torch.arange(Q)[:, None]//q != torch.arange(heads)[None]; r2[other] = 0; f2[other] = True
        # 2. The hidden states between the layers.
        V = E @ K1; X = E @ U1; fV = torch.zeros(Z, h, dtype=torch.bool); own = [basis([(M1[0], fM1[0]), (V, fV)], [(K2[:, :Q], fK2[:, :Q]), (U2[0], fU2[0]), (r1, f1)], 1)] + [basis([(M1[l], fM1[l])], [(U2[l], fU2[l])], 0) for l in range(1, L + 1)]
        # 3. One-hot vectors for the elements.
        for T, f in ((E, fE), (U1, fU1), (K1, fK1)): T.zero_()
        E[:, :Z] = torch.eye(Z); fE[:] = True; U1[:Z] = X; K1[:Z] = V; fU1[Z:] = True; fK1[Z:] = True; fK1[:Z] = fV
        if e > Z: W, f = res[0][0]; J = np.sort(sl.qr(X.numpy(), pivoting=True, mode='r')[1][:Z]); Y = torch.linalg.solve(X[:, J], X @ W); W.zero_(); W[J] = Y; f[:] = True; f[J] = False
        # 4. The radial networks: one-hot vectors, one constant in place of three, and no part that the normalizations take out.
        for t in (0, 1):
            nets = [f'interactions.{t}.conv_tp_weights.net.', f'interactions.{t}.density_fn.net.']; b0 = P[nets[0] + '0.weight'].shape[1] - 2*h
            for s, name in enumerate(('source', 'target')):
                A, f = v(f'interactions.{t}.{name}_embedding.weight', Z, h); a = b0 + s*h; unit = Z**-.5            # the public code divides this map by the root of the number of elements
                for net in nets: W, g = P[net + '0.weight'].data, F[net + '0.weight']; Y = W[:, a:a + h] @ A.T; W[:, a:a + h] = 0; W[:, a:a + Z] = Y; g[:, a + Z:a + h] = True; P[net + '0.bias'].data.add_(unit*W[:, a + Z - 1]); W[:, a:a + Z] -= W[:, a + Z - 1:a + Z].clone(); g[:, a + Z - 1] = True
                A.zero_(); A[:, :Z] = torch.eye(Z); f[:] = True
            for net in nets:
                k = 0
                while f'{net}{k + 1}.weight' in P: W, b = P[f'{net}{k}.weight'].data, P[f'{net}{k}.bias'].data; W -= W[:1].clone(); b -= b[0].clone(); F[f'{net}{k}.weight'][0] = True; F[f'{net}{k}.bias'][0] = True; k += 3
        # 5. Coupling paths that are combinations of others.
        names = {id(x): k for k, x in P.items()}; W3 = []
        for t, U, w in contractions(m):
            b, C = independent(U); new = torch.zeros_like(w); new[:, b] = torch.einsum('bp,zpk->zbk', C, w); w.data.copy_(new); f = F[names[id(w)]]; f[:] = True; f[:, b] = False; size = n*n; W3.append((t, int(U.shape[0]//2) if U.ndim - 1 > sum(s == size for s in U.shape[:-1]) else 0, b, degrees(U, n), w.data, f))
        clear(*[x.data for k, x in P.items() if x.ndim > 1])
        # 6. One factor for every single channel, from the input to the output.
        def paths_of(t):
            """the weights of all paths: rows of the last matrix of the radial network with its constants"""
            (W, f), (b, g) = [(P[f'interactions.{t}.conv_tp_weights.net.{last[t]}.{k}'].data, F[f'interactions.{t}.conv_tp_weights.net.{last[t]}.{k}']) for k in ('weight', 'bias')]; S = len(p[t]); return W.view(S, e, -1), f.view(S, e, -1), b.view(S, e), g.view(S, e)
        for t in (0, 1):
            a = P[f'interactions.{t}.alpha'].data.clone(); P[f'interactions.{t}.alpha'].data.fill_(1.); F[f'interactions.{t}.alpha'].fill_(True); P[f'interactions.{t}.beta'].data.div_(a); [W.div_(a) for W, _ in one[t]]; W, fW, c, fc = paths_of(t)
            if t == 0: i, x = largest(U1); U1.div_(x); fU1[i, torch.arange(e)] = True; scale = [x]
            else:
                scale = []
                for l in range(L + 1):
                    x = torch.ones(e)
                    for k, j in own[l].items():         # a coordinate that this channel reads alone, or first
                        i, y = largest(M1[l][:, j:j + 1]); M1[l][:, j] /= y; fM1[l][i, j] = True; x[k] = y; rows = [U2[l]] + ([K2[:, :Q], r1] if l == 0 else [])
                        for T in rows: T[j] *= y
                        U2[l][j, k] = 1
                        if l == 0: K1[:Z, j] /= y
                    k = torch.tensor([k for k in range(e) if k not in own[l]], dtype=torch.long)
                    if len(k): i, y = largest(U2[l][:, k]); U2[l][:, k] /= y; fU2[l][i, k] = True; x[k] = y
                    scale.append(x)
            for s, a, _, _ in p[t]: W[s] *= scale[a][:, None]; c[s] *= scale[a]
            for l, (T, _) in enumerate(res[t]): T.mul_(scale[l][:, None])
            Y = torch.cat([W, c.unsqueeze(2)], 2); i = Y.abs().argmax(2); x = torch.gather(Y, 2, i.unsqueeze(2)).squeeze(2); x[x == 0] = 1; W /= x.unsqueeze(2); c /= x; end = i == W.shape[2]; fc[end] = True; s, k = torch.where(~end); fW[s, k, i[s, k]] = True                   # paths
            for s, _, o, _ in p[t]: one[t][o][0].mul_(x[s][:, None])
            for l in range(1, n):                        # gated channels
                T = [one[t][o] for _, _, o, d in p[t] if d == l] + ([res[t][l]] if l < len(res[t]) else []); i, x = largest(torch.cat([Y for Y, _ in T])); [Y.div_(x) for Y, _ in T]; [T[int(i[k])//e][1].__setitem__((int(i[k]) % e, k), True) for k in range(h)]; two[t][0][l].mul_(x[:, None])
            T, f = two[t]; i, x = largest(T, 1); T.div_(x.unsqueeze(1)); f.scatter_(1, i.unsqueeze(1), True); absorb(W3, t, x[:, None, :])
            if t == 0: [M1[l].mul_(normalize(W3, 0, l, h)[:, None]) for l in range(L + 1)]
            else: M2.mul_(normalize(W3, 1, 0, h)[:, None])
    return m, F


def energies(m, Z, heads, atoms=7, seeds=8):
    out = []
    for s in range(seeds): x = cluster(atoms, Z, s, 5.); x['head'] = torch.tensor([s % heads]); out.append(m(x, compute_force=True)); out[-1] = (out[-1]['node_energy'].detach(), out[-1]['forces'].detach())
    return out


if __name__ == '__main__':
    good = total = 0
    for k in (dict(Z=2, h=3, e=2, q=2, L=0, heads=1, radial=(3,), bessel=3, lmax=1, correlation=2, density=3), dict(Z=2, h=3, e=2, q=1, L=1, heads=2, radial=(3, 3), bessel=3, lmax=1, correlation=2, density=3), dict(Z=2, h=4, e=1, q=1, L=1, heads=1, radial=(3,), bessel=3, lmax=1, correlation=3, density=3), dict(Z=2, h=3, e=3, q=2, L=0, heads=1, radial=(3,), bessel=3, lmax=2, correlation=2, density=3),
              dict(Z=3, h=16, e=5, q=2, L=1, heads=2, radial=(6, 6), bessel=4, lmax=3, correlation=3, density=6), dict(Z=5, h=12, e=8, q=3, L=2, heads=3, radial=(8, 8), bessel=5, lmax=3, correlation=3, density=8)):
        m = build_gated(**k, seed=1); r, F = reduce_gated(m, **k); N = sum(p.numel() for p in m.parameters()); c = sum(int(f.sum()) for f in F.values()); x = sum(redundant_gated(**k).values()); P = dict(r.named_parameters()); clean = all(bool(((P[n][f] == 0) | ((P[n][f] - 1).abs() < 1e-12)).all()) for n, f in F.items())
        d = np.max([[float((a - b).abs().max()/a.abs().max()) for a, b in zip(u, w)] for u, w in zip(energies(m, k['Z'], k['heads']), energies(r, k['Z'], k['heads']))], axis=0); ok = clean and c == x and d.max() < 1e-8; good += ok; total += 1
        print(f'{k}: {N:,} parameters, {c:,} fixed to 0 or 1, {x:,} expected, change of energies {d[0]:.0e}, of forces {d[1]:.0e} {"" if ok else "WRONG"}', flush=True)
    print(f'{good} of {total} reductions keep the function and fix the expected number of entries')
