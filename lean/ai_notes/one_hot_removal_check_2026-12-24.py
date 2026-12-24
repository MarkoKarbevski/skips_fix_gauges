"""One-hot inputs: the parameters that are redundant at the word table, removed explicitly.

Network: a table E, one attention layer (two heads, causal mask), one tanh layer, a readout; d = 4,
three tokens, up to 400 sequences of words. For each case the script applies the reduction, compares
the outputs, and compares the rank of the Jacobian in all entries with the rank in the entries that
are not fixed.
  A  E -> E W_V, W_Q -> W_V^-1 W_Q, W_K -> W_V^-1 W_K, W_V -> 1
  B  the same with the orthogonal factor Q of W_V = Q R, so that W_V -> R
Without skips A follows after the rows of E have been normalized and the first normalization deleted.
With identity skips the same matrix acts on every write and every read. For eps = 0, B is followed by
a division of each word vector by the size of its first entry (no skips), or by one common rescaling
of E and all writes (identity skips).
"""
import itertools
import numpy as np

d, H, T, OUT = 4, 2, 3, 5
MASK = np.tril(np.ones((T, T))) > 0


def norm(h, eps):
    return h if eps is None else h / np.sqrt((h * h).sum(-1, keepdims=True) / d + eps)


def net(P, seqs, eps, skip, first_norm=True):
    h = P['E'][seqs]
    n = norm(h, eps) if first_norm else h
    o, e = 0, d // H
    for i in range(H):
        c = slice(i * e, (i + 1) * e)
        s = np.einsum('ntd,nsd->nts', n @ P['WQ'][:, c], n @ P['WK'][:, c]) / np.sqrt(e)
        s = s - np.where(MASK, s.real, -np.inf).max(-1, keepdims=True)
        p = np.where(MASK, np.exp(s), 0)
        o = o + p / p.sum(-1, keepdims=True) @ (n @ P['WV'][:, c]) @ P['WO'][c]
    h = (h if skip else 0) + o
    h = (h if skip else 0) + np.tanh(norm(h, eps) @ P['read']) @ P['write']
    return norm(h, eps) @ P['D']


def rank(P, free, *a, **k):
    cols = []
    for key in P:
        for idx in np.argwhere(free[key]):
            Q = {q: v.astype(complex) for q, v in P.items()}
            Q[key][tuple(idx)] += 1e-30j
            cols.append(net(Q, *a, **k).imag.ravel() / 1e-30)
    J = np.array(cols).T
    s = np.linalg.svd(J / np.linalg.norm(J, axis=0), compute_uv=False)
    r = int((s > 1e-10 * s[0]).sum())
    return r, s[r - 1] / s[0], s[r] / s[0] if r < len(s) else 0


for skip in (False, True):
    for eps in (None, 0.3, 0):
        for words in ((d + 1, 12) if eps == 0 and not skip else (d + 1,)):
            g = np.random.default_rng(3)
            R = lambda a, b: 0.7 * g.normal(size=(a, b))
            P = dict(E=R(words, d), WQ=R(d, d), WK=R(d, d), WV=R(d, d), WO=R(d, d),
                     read=R(d, 5), write=R(5, d), D=R(d, OUT))
            seqs = np.array(list(itertools.product(range(words), repeat=T)))
            seqs = seqs[g.permutation(len(seqs))[:400]]
            y = net(P, seqs, eps, skip)
            free = {k: np.ones(v.shape, bool) for k, v in P.items()}
            before = rank(P, free, seqs, eps, skip)
            Q = {k: v.copy() for k, v in P.items()}
            normalized = not skip and not (eps == 0 and words >= d * (d + 1) // 2)
            if normalized or eps is None:
                how, G, waste = 'A', P['WV'], d * d
                free['WV'][:] = False
            else:
                how, G, waste = 'B', np.linalg.qr(P['WV'])[0], d * (d - 1) // 2
                free['WV'][np.tril_indices(d, -1)] = False
            Q['E'] = (norm(P['E'], eps) if normalized else P['E']) @ G
            for k in ('WQ', 'WK', 'WV') + (('read', 'D') if skip else ()):
                Q[k] = np.linalg.solve(G, P[k])
            if skip:
                Q['WO'], Q['write'] = P['WO'] @ G, P['write'] @ G
            if how == 'B' and eps == 0 and not skip:
                Q['E'] = Q['E'] / np.abs(Q['E'][:, :1])
                free['E'][:, 0] = False
                waste += words
            if eps == 0 and skip:
                c = 1 / abs(Q['E'][0, 0])
                for k in ('E', 'WO', 'write'):
                    Q[k] = Q[k] * c
                free['E'][0, 0] = False
                waste += 1
            err = np.abs(net(Q, seqs, eps, skip, not normalized) - y).max()
            after = rank(Q, free, seqs, eps, skip, not normalized)
            fixed = sum(int((~f).sum()) for f in free.values())
            print(f"{'identity skips' if skip else 'no skips':14s} eps={str(eps):5s} words={words:2d} {how}: "
                  f'fixed {fixed}, redundant at the table {waste}, outputs differ by {err:.0e}, '
                  f'rank {before[0]} -> {after[0]} '
                  f'(singular values at the rank {after[1]:.0e}, after it {after[2]:.0e})')
