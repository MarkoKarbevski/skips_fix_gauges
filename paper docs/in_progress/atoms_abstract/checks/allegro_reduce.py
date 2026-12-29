"""The exact reduction of Allegro networks: the same function, and as many entries fixed to 0 or 1 as the formulas count."""
from allegro_networks import *
import scipy.linalg as sl


def largest(M):
    """for every column: the position and the value of its largest entry"""
    i = M.abs().argmax(0); return i, torch.gather(M, 0, i.unsqueeze(0)).squeeze(0)


def weights(mlp): return [l.weight for l in (mlp.mlp_module if hasattr(mlp, 'mlp_module') else mlp).mlp if hasattr(l, 'weight')]


def reduce(model, Z):
    """changes the weights in place; returns the masks of the fixed entries by the id of the parameter"""
    M = parts(model); A = M.allegro; S, T, L = A.num_scalar_features, A.num_tensor_features, A.num_layers; masks = {}
    def both(p): return p.data, masks.setdefault(id(p), torch.zeros(p.shape, dtype=torch.bool))

    def state(writer, readers):
        """h channels, written by the m x h matrix and read by the matrices with h rows, (values, mask): fixes state(m, h, b) entries"""
        (W, f), h = writer, writer[0].shape[1]; m, b = W.shape[0], sum(R.shape[1] for R, _ in readers)
        if h <= min(m, b): J = torch.tensor(sl.qr(W.T.numpy(), pivoting=True)[2][:h].copy()); G = W[J].clone(); W.copy_(W @ torch.linalg.inv(G)); W[J] = torch.eye(h); f[J] = True; [R.copy_(G @ R) for R, _ in readers]
        elif m <= b: X = [W @ R for R, _ in readers]; W.zero_(); W[:, :m] = torch.eye(m); f[:] = True; [(R.zero_(), R[:m].copy_(x), g[m:].fill_(True)) for (R, g), x in zip(readers, X)]
        else: (R, g), = readers; X = W @ R; W.zero_(); W[:, :b] = X; f[:, b:] = True; R.zero_(); R[:b] = torch.eye(b); g[:] = True

    embed = weights(M.scalar_embed_mlp); TE, Pr, (ro, *_) = weights(M.tensor_embed.env_embed_linear)[0], weights(A.first_layer_env_embed_projection)[0], weights(M.edge_readout); lat = [weights(l) for l in A.latents]; n = len(A.tps[0].irreps_in2)
    part = lambda p, rows, cols: tuple(x[rows, cols] for x in both(p)); all_ = slice(None); one = slice(0, S)
    # 1. The pairs of elements and the distance, read by the first matrix of the scalar embedding.
    E = M.radial_chemical_embed; W0, f0 = both(embed[0])
    if hasattr(E, 'spline'):
        V, fV = both(E.spline.class_embed.weight); h, s = E.spline.num_channels, E.spline.num_splines; W = V.view(-1, h, s).transpose(1, 2).reshape(-1, h).clone(); g = torch.zeros_like(W, dtype=torch.bool); state((W, g), [(W0, f0)])
        V.copy_(W.view(-1, s, h).transpose(1, 2).reshape(V.shape)); fV.copy_(g.view(-1, s, h).transpose(1, 2).reshape(V.shape))
    else:
        (C, fC), (N, fN), (B, fB) = both(E.type_embed.center_embed.weight), both(E.type_embed.neighbor_embed.weight), both(weights(E.type_embed.basis_linear)[0]); h, b = C.shape[1], B.shape[0]
        if h <= (Z - 1)*(b - 1):                         # one factor for every channel of the embeddings and one for every channel of the distances
            for (X, f), at in (((C, fC), 0), ((N, fN), h), ((B, fB), 0)): i, x = largest(X); X.div_(x); f[i, torch.arange(len(x))] = True; W0[at:at + len(x)] *= x[:, None]
        else:                                            # all products of an element and a function of the distance, once
            X = [torch.einsum('zh,bh,hw->zbw', c, B[:, k*h:(k + 1)*h], W0[k*h:(k + 1)*h]) for k, c in enumerate((C, N))]; X[0] = X[0] + X[1][-1]; X[1] = X[1] - X[1][-1]
            z, k = [x.reshape(-1) for x in torch.meshgrid(torch.arange(Z), torch.arange(b), indexing='ij')]; c = torch.arange(Z*b)
            for Y in (C, N, B, W0): Y.zero_()
            C[z, c] = N[z, c] = B[k, c] = B[k, h + c] = 1; W0[c] = X[0].reshape(Z*b, -1); W0[h + c] = X[1].reshape(Z*b, -1); fC[:], fN[:], fB[:], f0[Z*b:h], f0[h + (Z - 1)*b:] = True, True, True, True, True
    # 2. The scalar features: read and written by matrices only.
    state(both(embed[-1]), [both(TE), both(Pr)])
    readers = lambda k: [part(lat[j][0], slice(k*S, (k + 1)*S), all_) for j in range(k, L)] + [part(ro, slice(k*S, (k + 1)*S), all_)]
    state(part(Pr, all_, one), readers(0))
    for k in range(L): state(part(lat[k][-1], all_, one), readers(k + 1))
    # 3. One factor for every single channel of the tensor features, from the input to the output.
    def scale(X, f): i, x = largest(X); X.div_(x); f[i, torch.arange(X.shape[1])] = True; return x.view(T, n)
    front = scale(*both(TE))                             # channel, irrep
    for k, tp in enumerate(A.tps):
        env = scale(*part(Pr if k == 0 else lat[k - 1][-1], all_, slice(S, S + n*T))); (V, fV), out = both(tp.weights), torch.ones(T, len(tp.irreps_out)); paths = [(a, e, o) for o, (_, c) in enumerate(tp.irreps_out) for a, (_, x) in enumerate(tp.irreps_in1) for e, (_, y) in enumerate(tp.irreps_in2) if c in x*y]; assert len(paths) == V.shape[1]
        for p, (a, e, o) in enumerate(paths): V[:, p] *= front[:, a]*env[:, e]
        for o in range(len(tp.irreps_out)):
            c = [p for p, i in enumerate(paths) if i[2] == o]; i = V[:, c].abs().argmax(1); u = torch.arange(T); x = V[u, torch.tensor(c)[i]].clone(); V[:, c] /= x[:, None]; fV[u, torch.tensor(c)[i]] = True; out[:, o] = x
        lat[k][0].data[(k + 1)*S:] *= out[:, :1]; front = out
    return masks


def check(model, Z, inputs, expected):
    energies = lambda x: model({**x})['atomic_energy'].detach().reshape(-1); ps = [p for p in model.parameters() if p.requires_grad]; e0 = [energies(x) for x in inputs]; masks = reduce(model, Z); e1 = [energies(x) for x in inputs]; k = sum(int(m.sum()) for m in masks.values())
    clean = all(bool(((p.data[masks[id(p)]] == 0) | ((p.data[masks[id(p)]] - 1).abs() < 1e-12)).all()) for p in ps if id(p) in masks); d = max(float((a - b).abs().max()/a.abs().max()) for a, b in zip(e0, e1)); return sum(p.numel() for p in ps), k, clean and k == expected, d


if __name__ == '__main__':
    good = total = 0; torch.set_num_threads(1)
    for name, k in (('', dict(Z=3, layers=2, lmax=1, scalars=4, tensors=2, bessel=4)), ('', dict(Z=2, layers=1, lmax=1, scalars=4, tensors=3, bessel=4)), ('', dict(Z=3, layers=2, lmax=1, scalars=3, tensors=2, embed=4, width=4, bessel=4, parity=False)), ('', dict(Z=2, layers=2, lmax=1, scalars=4, tensors=2, bessel=2, embed=8)),
                    ('', dict(Z=2, layers=2, lmax=2, scalars=4, tensors=2, spline=(4, 3))), ('', dict(Z=2, layers=3, lmax=1, scalars=3, tensors=2, spline=(4, 3), width=4)), ('', dict(Z=3, layers=3, lmax=2, scalars=6, tensors=3, width=8, readout=3, bessel=4)), ('tutorial: ', dict(Z=3, layers=2, lmax=1, scalars=64, tensors=32)),
                    ('size S: ', dict(Z=89, layers=3, lmax=2, scalars=128, tensors=64, width=512, bessel=12, embed=512, first=512, readout=128, parity=False)), ('size L: ', dict(Z=89, layers=5, lmax=3, scalars=256, tensors=64, width=1024, depth=2, bessel=12, embed=512, first=512, readout=128, parity=False)), ('size M: ', dict(Z=89, layers=5, lmax=2, scalars=256, tensors=64, width=1024, bessel=12, embed=512, first=512, readout=128, parity=False))):
        m = build(**k, seed=3); e = sum(redundant(m, k['Z']).values()); N, n, ok, d = check(m, k['Z'], [cluster(8, k['Z'], s, 6.) for s in range(4)], e); ok = ok and d < 1e-9; good += ok; total += 1
        print(f'{name}{k}: {N:,} parameters, {n:,} fixed to 0 or 1, {e:,} expected, relative change of the energies {d:.0e} {"" if ok else "WRONG"}', flush=True)
    print(f'{good} of {total} reductions keep the function and fix the expected number of entries')
