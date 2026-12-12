# Numeric check for attention blocks with a fixed bias on the scores (ALiBi, or any fixed numbers
# b_i(t, s)) TOGETHER with bias vectors on the weights (note of 12 December 2026, Theorem 3, with
# Theorem B.1 (i) of the skips paper "with or without biases"). 12 December 2026.
#
# The network (Network/Biases.lean, Network/AttentionPos.lean with the kernel 1):
#   h_0 = x E + b_E;  head i: q = h W_Q,i + b_Q,i, k = h W_K,i + b_K,i, v = h W_V,i + b_V,i,
#   scores q k^T / sqrt(d_h) + b_i(t, s), weights their softmax over the tokens seen,
#   output (weights v) W_O,i;  h_l = s h_{l-1} + sum_i (head i) + b_O^l;  y = h_L D + b_D.
#   s = 0 skipless, s = 1 residual.
#
# Claim (one block): rank of the Jacobian in (weights, bias vectors)
#   = P - 2 d^2 - 2 d - 2 H d_h^2 - 2 H d_h without the skip,
#   = P -   d^2 - 2 d - 2 H d_h^2 - 2 H d_h with it,
# for a mask in which every token sees a token and some token sees itself and another token, with
# d_in, d_out >= d >= 2, d_h <= d, H d_h >= d.  Two blocks: compared with the bounds
#   (L + 1)(d^2 + d) + sum (2 H d_h^2 + 2 H d_h)  and  d^2 + (L + 1) d + sum (2 H d_h^2 + 2 H d_h).
# Exact derivatives by the complex step (h = 1e-30). The verdict is read at the claim: EQUAL when
# the singular value number P - claimed is more than 1e4 times the next one (both are printed with
# their ratio); otherwise the rank above the threshold 1e-9 of the largest singular value is
# compared with P - claimed.
import numpy as np
rng = np.random.default_rng(1212)


def weights(Z, sees):
    T = Z.shape[0]
    P = np.zeros_like(Z)
    for t in range(T):
        idx = [s for s in range(T) if sees(t, s)]
        if idx:
            z = Z[t, idx]
            e = np.exp(z - z.real.max())
            P[t, idx] = e / e.sum()
    return P


def shapes(dims):
    T, d, din, dout, Hs, dhs = dims
    sh = [('E', (din, d)), ('bE', (d,))]
    for l in range(len(Hs)):
        H, dh = Hs[l], dhs[l]
        sh += [(f'Q{l}', (H, d, dh)), (f'K{l}', (H, d, dh)), (f'V{l}', (H, d, dh)),
               (f'O{l}', (H, dh, d)), (f'bQ{l}', (H, dh)), (f'bK{l}', (H, dh)),
               (f'bV{l}', (H, dh)), (f'bO{l}', (d,))]
    sh += [('D', (d, dout)), ('bD', (dout,))]
    return sh


def draw(dims):
    return {name: rng.normal(size=s) for name, s in shapes(dims)}


def flat(p, dims):
    return np.concatenate([p[name].ravel() for name, _ in shapes(dims)])


def unflat(vec, dims):
    p, k = {}, 0
    for name, s in shapes(dims):
        n = int(np.prod(s))
        p[name] = vec[k:k + n].reshape(s)
        k += n
    return p


def net(p, x, sees, s, dims, pos):
    T, d, din, dout, Hs, dhs = dims
    h = x @ p['E'] + p['bE']
    for l in range(len(Hs)):
        out = 0
        for i in range(Hs[l]):
            q = h @ p[f'Q{l}'][i] + p[f'bQ{l}'][i]
            k = h @ p[f'K{l}'][i] + p[f'bK{l}'][i]
            v = h @ p[f'V{l}'][i] + p[f'bV{l}'][i]
            out = out + weights(q @ k.T / np.sqrt(dhs[l]) + pos[l][i], sees) @ v @ p[f'O{l}'][i]
        h = s * h + out + p[f'bO{l}']
    return h @ p['D'] + p['bD']


def jacobian(p, sees, s, dims, X, pos):
    th = flat(p, dims).astype(complex)
    P = th.size
    J = np.zeros((len(X) * dims[0] * dims[3], P))
    hh = 1e-30
    for j in range(P):
        e = np.zeros(P, dtype=complex)
        e[j] = 1j * hh
        q = unflat(th + e, dims)
        J[:, j] = np.concatenate([net(q, x.astype(complex), sees, s, dims, pos).ravel()
                                  for x in X]).imag / hh
    return J


def claimed(s, dims):
    T, d, din, dout, Hs, dhs = dims
    L = len(Hs)
    inside = sum(2 * H * dh * dh + 2 * H * dh for H, dh in zip(Hs, dhs))
    return ((L + 1) * (d * d + d) if s == 0 else d * d + (L + 1) * d) + inside


def position_bias(kind, dims):
    T, d, din, dout, Hs, dhs = dims
    if kind == 'none':
        return [[np.zeros((T, T)) for _ in range(H)] for H in Hs]
    if kind == 'alibi':   # b_i(t, s) = -m_i (t - s), slopes 2^(-i-1)
        return [[np.array([[-(2.0 ** (-i - 1)) * (t - s) for s in range(T)] for t in range(T)])
                 for i in range(H)] for H in Hs]
    return [[rng.normal(size=(T, T)) for _ in range(H)] for H in Hs]   # any fixed numbers


masks = {'none': lambda t, s: True, 'causal': lambda t, s: s <= t}
cases = [(2, 2, 2, 2, [2], [1]), (3, 2, 3, 2, [1], [2]), (2, 3, 3, 4, [2], [2]),
         (3, 3, 3, 3, [3], [1]), (2, 2, 3, 3, [3], [2]), (4, 3, 3, 3, [2], [2]),
         (3, 2, 2, 2, [2, 2], [1, 1]), (2, 2, 3, 2, [1, 2], [2, 1]), (3, 3, 3, 3, [2, 3], [2, 1])]
print('columns: mask, (T, d, d_in, d_out, H per block, d_h per block), position bias, s, P, claimed,')
print('         rank of J, P - claimed, the singular values number P - claimed and the next, verdict')
tally = {}
for name in ['none', 'causal']:
    sees = masks[name]
    for dims in cases:
        T, d, din, dout, Hs, dhs = dims
        for kind in ['none', 'alibi', 'random']:
            pos = position_bias(kind, dims)
            for s in [0.0, 1.0]:
                p = draw(dims)
                P = flat(p, dims).size
                nb = max(8, (3 * P) // (T * dout) + 2)
                X = [rng.normal(size=(T, din)) for _ in range(nb)]
                J = jacobian(p, sees, s, dims, X, pos)
                c = claimed(s, dims)
                sv = np.linalg.svd(J, compute_uv=False)
                r = P - c
                rank = int((sv > 1e-9 * sv[0]).sum())
                nxt = sv[r] if r < len(sv) else 0.0
                ratio = sv[r - 1] / max(nxt, 1e-300)
                if ratio > 1e4:
                    rank = r
                verdict = 'EQUAL' if rank == r else 'LOWER' if rank < r else 'HIGHER'
                key = (len(Hs), kind, int(s), verdict)
                tally[key] = tally.get(key, 0) + 1
                print(name, dims, kind, 's = %d' % s, 'P = %d' % P, 'claimed %d' % c,
                      'rank J = %d (P - claimed = %d)' % (rank, r),
                      'sv %.1e | %.1e (ratio %.0e)' % (sv[r - 1], nxt, ratio), verdict)
print('tally (blocks, position bias, s, verdict): count')
for k in sorted(tally):
    print(k, tally[k])
