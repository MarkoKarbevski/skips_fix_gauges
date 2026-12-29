"""The exact reduction of two-layer MACE networks: fixed formulas, the same function, and as many entries fixed to 0 or 1 as there are free moves."""
from mace_networks import *
import copy


def blocks(I, L, c):
    """for every path of the second factor of a message: the slot of its weights in the radial network, the degree of the hidden state, the slot in the linear map, the degree of the message"""
    ls = [ir.l for _, ir in I.conv_tp.irreps_out]; return [(n, i.i_in1, i.i_out, ls[i.i_out]) for n, i in enumerate(I.conv_tp.instructions)]


def degrees(U, n):
    """the degrees l_1 .. l_nu of the features that every coupling path multiplies"""
    K = U.shape[-1]; size = n*n; nu = sum(s == size for s in U.shape[:-1]); lead = U.ndim - 1 - nu; block = np.array([l for l in range(n) for _ in range(2*l + 1)]); out = []
    for k in range(K):
        nz = torch.nonzero(U[..., k].abs() > 1e-12*U.abs().max()); out.append([int(block[int(nz[0, lead + j])]) for j in range(nu)])
    return out


def largest(M, dim=0):
    """for every column (dim = 0): the position and the value of its largest entry; 1 for a column of zeros"""
    i = M.abs().argmax(dim); x = torch.gather(M, dim, i.unsqueeze(dim)).squeeze(dim); return i, torch.where(x == 0, 1., x)


def clear(*tensors):
    """channels that weight decay has switched off hold numbers like 1e-40: set them to zero"""
    for M in tensors: M[M.abs() < 1e-25*M.abs().max()] = 0


def absorb(W3, t, x):
    """the features (degree l, element z, channel k) of layer t were divided by x: multiply the weights of all their products"""
    for tt, _, b, deg, w, f in W3:
        if tt == t:
            for e in b: w[:, e] *= torch.stack([x[l] for l in deg[e]]).prod(0)


def normalize(W3, t, l, c):
    """divide all product weights of a channel of degree l behind layer t by the largest one of the highest order"""
    w, f, b = next((w, f, b) for tt, ll, b, deg, w, f in W3 if (tt, ll) == (t, l)); i, x = largest(w[:, b].reshape(-1, c))
    for tt, ll, _, _, w2, _ in W3:
        if (tt, ll) == (t, l): w2.div_(x)
    for k in range(c): f[int(i[k])//len(b), b[int(i[k]) % len(b)], k] = True
    return x


def reduce(model, design, Z, c, q, L, scales=True, lmax=3):
    m = copy.deepcopy(model); P = dict(m.named_parameters()); F = {k: torch.zeros(p.shape, dtype=torch.bool) for k, p in P.items()}; n = lmax + 1; eye = torch.eye(c)
    v = lambda name, *shape: (P[name].data.view(*shape), F[name].view(*shape))
    first, last = [next(k for k in P if k.startswith(f'interactions.{t}.conv_tp_weights.layer') and P[k].shape[1] == m.interactions[t].conv_tp.weight_numel) for t in (0, 1)]
    with torch.no_grad():
        (E, fE), (U1, fU1), (W, fW) = v('node_embedding.linear.weight', Z, c), v('interactions.0.linear_up.weight', c, c), v('interactions.0.linear.weight', n, c, c)
        (M1, fM1), (r1, _) = v('products.0.linear.weight', L + 1, c, c), v('readouts.0.linear.weight', c, 1)
        (U2, fU2), (S2, fS2), (M2, fM2), (R, fR) = v('interactions.1.linear_up.weight', L + 1, c, c), v('interactions.1.skip_tp.weight', c, Z, c), v('products.1.linear.weight', c, c), v('readouts.1.linear_1.weight', c, q)
        (Q1, fQ1), (Q2, fQ2) = v(first, *P[first].shape), v(last, *P[last].shape); p2 = blocks(m.interactions[1], L, c); (V, fV) = v('interactions.1.linear.weight', len(p2), c, c)
        # 1. The embedding is read by matrices only.  In front of the messages: the identity.
        if design == 'skip': (S1, fS1) = v('interactions.0.skip_tp.weight', c, Z, c); out = torch.einsum('zi,izj->zj', E, S1)
        E.copy_(E @ U1); U1.copy_(eye); fU1[:] = True
        # 2. The skip of layer 1 multiplies one vector for every element: one row of its matrix is enough.  (Without a skip: the basis of the messages.)
        if design == 'message': (T, fT) = v('interactions.0.skip_tp.weight', n, c, Z, c); T.copy_(torch.einsum('lij,ljzk->lizk', W, T)); W.copy_(eye.expand(n, c, c)); fW[:] = True
        J = Q1.shape[0]
        if c >= Z*J:                                     # Few elements: the first messages are any linear map of the products of an element and a unit of the radial network.
            G, g = (W, fW) if design == 'skip' else (T.view(n, c, Z*c), fT.view(n, c, Z*c)); X = torch.einsum('zk,slk,lkj->lzsj', E, Q1.view(J, n, c), G); z, s = [x.reshape(-1) for x in torch.meshgrid(torch.arange(Z), torch.arange(J), indexing='ij')]; k = torch.arange(Z*J)
            E.zero_(); Q1.zero_(); G.zero_(); E[z, k] = 1; Q1.view(J, n, c)[s, :, k] = 1; G[:, :Z*J] = X.reshape(n, Z*J, -1); fE[:] = True; fQ1[:] = True; g[:, Z*J:] = True
        # 3. The last hidden state is read by a c x q matrix only.
        A, B = M2 @ R, torch.einsum('izj,jk->izk', S2, R); M2.zero_(); S2.zero_(); R.zero_(); M2[:, :q] = A; S2[:, :, :q] = B; R[:q] = torch.eye(q); fM2[:, q:] = True; fS2[:, :, q:] = True; fR[:] = True
        # 4. The hidden state between the layers has a free basis for every degree: the one in which the messages of layer 2 read it.
        S2.copy_(torch.linalg.solve(U2[0], S2.reshape(c, -1)).view(c, Z, c)); r1.copy_(torch.linalg.solve(U2[0], r1)); M1.copy_(M1 @ U2)
        if design == 'skip': out = out @ U2[0]
        U2.copy_(eye.expand(L + 1, c, c)); fU2[:] = True
        # 5. Coupling paths that are combinations of others.
        con = [(t, k) for t, prod in enumerate(m.products) for k in range(len(prod.symmetric_contractions.contractions))]; names = {id(p): k for k, p in P.items()}; W3 = []; at = iter(contractions(m))
        for t, k in con:
            for _ in range(m.products[t].symmetric_contractions.contractions[k].correlation):
                try: tt, U, w = next(at)
                except StopIteration: break
                b, C = independent(U); new = torch.zeros_like(w); new[:, b] = torch.einsum('bp,zpk->zbk', C, w); w.data.copy_(new); f = F[names[id(w)]]; f[:] = True; f[:, b] = False; W3.append((tt, int(min(U.shape[0], 9)//2) if U.ndim - 1 > sum(s == n*n for s in U.shape[:-1]) else 0, b, degrees(U, n), w.data, f))
        clear(E, Q1, Q2, M1, V, r1, M2, S2, *([T] if design == 'message' else [W, out]), *[w for *_, w, _ in W3])
        if scales:                                       # 6. One factor for every single channel that weights before and after it absorb, from the input to the output.
            i, x = largest(E); E.div_(x); fE[i, torch.arange(c)] = True; Q1.view(-1, n, c).mul_(x)
            Y = Q1.view(Q1.shape[0], n, c); i, x = largest(Y); Y.div_(x); fQ1.view(Q1.shape[0], n, c).scatter_(0, i.unsqueeze(0), True)          # paths of layer 1
            if design == 'message': T.mul_(x[:, :, None, None]); i, x = largest(T, 1); T.div_(x.unsqueeze(1)); fT.scatter_(1, i.unsqueeze(1), True)   # features that enter the products, x: degree, element, channel
            else: W.mul_(x[:, :, None]); i, x = largest(W, 1); W.div_(x.unsqueeze(1)); fW.scatter_(1, i.unsqueeze(1), True); x = x[:, None, :].expand(n, Z, c)
            absorb(W3, 0, x)
            for l in range(L + 1): M1[l].mul_(normalize(W3, 0, l, c)[:, None])                                                                     # products of layer 1
            i, x = largest(M1, 1); M1.div_(x.unsqueeze(1)); fM1.scatter_(1, i.unsqueeze(1), True); S2.mul_(x[0][:, None, None]); r1.mul_(x[0][:, None]); Y = Q2.view(Q2.shape[0], len(p2), c)      # hidden states between the layers
            if design == 'skip': out = out/x[0]
            for slot, a, _, _ in p2: Y[:, slot].mul_(x[a])
            i, x = largest(Y); Y.div_(x); fQ2.view(Q2.shape[0], len(p2), c).scatter_(0, i.unsqueeze(0), True)                                      # paths of layer 2
            for slot, _, o, _ in p2: V[o].mul_(x[slot][:, None])
            x = torch.zeros(n, c)
            for l in range(n):
                o = [a for _, _, a, ll in p2 if ll == l]; i, x[l] = largest(V[o].reshape(-1, c))
                for a in o: V[a].div_(x[l])
                for k in range(c): fV[o[int(i[k])//c], int(i[k]) % c, k] = True
            absorb(W3, 1, x[:, None, :].expand(n, Z, c)); M2.mul_(normalize(W3, 1, 0, c)[:, None])
        if design == 'skip': i, x = largest(E, 1); S1.zero_(); fS1[:] = True; S1[i, torch.arange(Z)] = out/x[:, None]; fS1[i, torch.arange(Z)] = False
    return m, F
