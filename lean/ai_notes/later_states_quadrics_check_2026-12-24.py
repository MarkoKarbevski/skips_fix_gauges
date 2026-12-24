"""One-hot inputs: do the rows of the later hidden states lie on a common quadric?

Checks behind the statements of SkipsLean/OneHot/OffQuadrics.lean and Quadrics.lean.
1. For small random networks (three blocks, the first one attention; T = 2 or 3) the rows of h_1, h_2
   and h_3 on all sequences of words, with d and with d + 1 words. For each of the spaces
     cone     r Q r^T
     centred  r Q r^T + k
     full     r Q r^T + r l^T + k
   the number of independent polynomials that vanish at all rows, smallest over the draws and largest
   over the networks.
2. With d words, one head, no skips and eps > 0 the rows of h_1 lie on a hyperplane r w = 1, and
   G = c M with M M^T = 1 - tau w w^T and c^-2 = 1 + tau / (d eps) passes through the normalization.
"""
import itertools, math
import numpy as np

PHI = lambda z: 0.5 * (1 + np.vectorize(math.erf)(z / np.sqrt(2)))
ACT = {'tanh': np.tanh, 'gelu': lambda z: z * PHI(z), 'silu': lambda z: z / (1 + np.exp(-z))}


def norm(h, eps):
    return h if eps is None else h / np.sqrt((h ** 2).mean(-1, keepdims=True) + eps)


def mask(name, T):
    if name == 'causal':
        return np.tril(np.ones((T, T)))
    if name == 'full':
        return np.ones((T, T))
    return np.eye(T) + np.eye(T, k=-1) * (np.arange(T) == 1)[:, None]  # one pair


def attention(n, W, m):
    out = 0
    for Q, K, V, O in W:
        s = np.einsum('ntd,nsd->nts', n @ Q, n @ K) / np.sqrt(Q.shape[1])
        s = np.where(m > 0, s, -np.inf)
        p = np.exp(s - s.max(-1, keepdims=True))
        out = out + (p / p.sum(-1, keepdims=True)) @ (n @ V) @ O
    return out


def rows(d, words, T, H, kinds, eps, skip, m, seed):
    g = np.random.default_rng(seed)
    R = lambda *s: 0.8 * g.normal(size=s)
    h = R(words, d)[np.array(list(itertools.product(range(words), repeat=T)))]
    out = []
    for k in kinds:
        n = norm(h, eps)
        if k == 'attention':
            e = d // H
            o = attention(n, [(R(d, e), R(d, e), R(d, e), R(e, d)) for _ in range(H)], m)
        elif k in ('swiglu', 'geglu'):
            o = ACT['silu' if k == 'swiglu' else 'gelu'](n @ R(d, d + 1)) * (n @ R(d, d + 1)) @ R(d + 1, d)
        else:
            o = ACT[k](n @ R(d, d + 1)) @ R(d + 1, d)
        h = (h if skip else 0) + o
        out.append(h.reshape(-1, d))
    return out


def vanishing(r, space):
    r = r / np.abs(r).max()
    a, b = np.triu_indices(r.shape[1])
    X = [r[:, a] * r[:, b]]
    if space != 'cone':
        X.append(np.ones((len(r), 1)))
    if space == 'full':
        X.append(r)
    X = np.hstack(X)
    X = X / np.linalg.norm(X, axis=0)
    s = np.linalg.svd(X, compute_uv=False)
    return X.shape[1] - len(s) + int((s < 1e-11 * s[0]).sum())


KINDS = [('attention', 'tanh', 'attention'), ('attention', 'gelu', 'attention'),
         ('attention', 'swiglu', 'geglu'), ('attention', 'attention', 'attention')]
SPACES = ('cone', 'centred', 'full')
count = 0
print('polynomials that vanish at all rows of h_1, h_2, h_3')
for eps in (None, 0.3, 0):
    for skip in (False, True):
        for H in (1, 2):
            line = []
            for extra in (0, 1):
                worst = np.zeros((3, 3), int)
                for d in ((2, 3) if H == 1 else (4,)):
                    for kinds in KINDS:
                        for name, T in (('causal', 2), ('one pair', 3), ('full', 2)):
                            draws = [rows(d, d + extra, T, H, kinds, eps, skip, mask(name, T), s)
                                     for s in range(4)]
                            count += 1
                            v = np.min([[[vanishing(r, sp) for r in h] for sp in SPACES]
                                        for h in draws], axis=0)
                            worst = np.maximum(worst, v)
                line.append(f'd+{extra} words: ' + '  '.join(
                    f'{sp} {tuple(int(x) for x in worst[i])}' for i, sp in enumerate(SPACES)))
            print(f"eps={str(eps):5s} {'identity skips' if skip else 'no skips      '} heads={H} | "
                  + ' | '.join(line))
print('networks:', count, 'with four draws each')

print('\nthe change of basis that passes with d words (one head, no skips, eps = 0.3, T = 3)')
g = np.random.default_rng(5)
for d in (2, 3, 4, 6):
    for words in (d, d + 1):
        eps, T = 0.3, 3
        E, Q, K, V, O = [0.8 * g.normal(size=(a, d)) for a in (words, d, d, d, d)]
        h = E[np.array(list(itertools.product(range(words), repeat=T)))]
        r = attention(norm(h, eps), [(Q, K, V, O)], mask('causal', T)).reshape(-1, d)
        w = np.linalg.lstsq(r, np.ones(len(r)), rcond=None)[0]
        tau = 0.3 / (w @ w)
        lam, U = np.linalg.eigh(np.eye(d) - tau * np.outer(w, w))
        M = U @ np.diag(np.sqrt(lam)) @ U.T
        G = M / np.sqrt(1 + tau / (d * eps))
        print(f'd={d} words={words}: largest |r w - 1| = {np.abs(r @ w - 1).max():.0e}, '
              f'largest |N(rG) - N(r)M| = {np.abs(norm(r @ G, eps) - norm(r, eps) @ M).max():.0e}, '
              f'|G G^T - 1| = {np.linalg.norm(G @ G.T - np.eye(d)):.2f}')
