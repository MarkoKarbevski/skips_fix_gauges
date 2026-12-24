"""Numeric check of the counts on one-hot inputs (SkipsLean/OneHot/), for small vocabularies too.

The network reads one word of a vocabulary of V words at each of T tokens, through a table with one
row per word. Its first layer is an attention layer (causal mask, softmax, H heads of width d / H),
then nothing, a tanh layer, or a second attention layer. The Jacobian of all outputs on all V^T
sequences is computed exactly, up to rounding, by the complex step.

Part 1: number of redundant parameters minus the count
    sum of 2 H d_h^2 over the attention layers + g with identity skips,
    the same + (d^2 or, for eps = 0, max(d^2, V + d(d-1)/2)) + L g without skips,
with g = d^2 without normalization, d(d-1)/2 for eps > 0 and d(d-1)/2 + 1 for eps = 0. The number is
the least over the draws. It is 0 in every case with V >= d + 1 and T = 3.
Part 2: a change of basis G at a hidden state that is not orthogonal and keeps the norm of every row
that the hidden state takes on one-hot inputs (eps = 0 and eps > 0). It exists when these rows
satisfy h S h^T = 0 for a symmetric S != 0, and it preserves the function on all sequences.
"""
import itertools
import numpy as np


def normalize(h, eps):
    if eps is None:
        return h
    return h / np.sqrt((h * h).sum(-1, keepdims=True) / h.shape[-1] + eps)


def forward(W, ctx, kinds, H, eps, skip):
    """The outputs and the hidden states on the sequences `ctx`, for the list `W` of matrices."""
    h = W[0][ctx]
    k, T, d = 1, ctx.shape[1], W[0].shape[1]
    dh, mask, states = d // H, np.tril(np.ones((T, T), bool)), [h]
    for kind in kinds:
        n = normalize(h, eps)
        if kind == "attention":
            q, kk, v = ((n @ M).reshape(len(n), T, H, dh) for M in W[k:k + 3])
            s = np.einsum("ctha,csha->chts", q, kk) / np.sqrt(dh)
            s = s - np.where(mask, s.real, -np.inf).max(-1, keepdims=True)
            a = np.where(mask, np.exp(np.where(mask, s, 0)), 0)
            a = a / a.sum(-1, keepdims=True)
            out = np.einsum("chts,csha->ctha", a, v).reshape(len(n), T, d) @ W[k + 3]
            k += 4
        else:
            out = np.tanh(n @ W[k]) @ W[k + 1]
            k += 2
        h = out + (h if skip else 0)
        states.append(h)
    return normalize(h, eps) @ W[k], states


def weights(d, V, kinds, seed):
    rng = np.random.default_rng(seed)
    shapes, scales = [(V, d)], [1.0]
    for kind in kinds:
        if kind == "attention":
            shapes += [(d, d)] * 4
            scales += [0.75, 0.75, 1.0, 1.0]
        else:
            shapes += [(d, d + 1), (d + 1, d)]
            scales += [0.6, 1.0]
    shapes.append((d, d))
    scales.append(1.0)
    return [c * rng.standard_normal(s) for s, c in zip(shapes, scales)], rng


def redundant(d, V, T, H, kinds, eps, skip, seed):
    W, _ = weights(d, V, kinds, seed)
    ctx = np.array(list(itertools.product(range(V), repeat=T)))
    cols = []
    for i, M in enumerate(W):
        for j in range(M.size):
            Wc = [m.astype(complex) for m in W]
            Wc[i].flat[j] += 1e-30j
            cols.append(forward(Wc, ctx, kinds, H, eps, skip)[0].imag.ravel() / 1e-30)
    J = np.array(cols).T
    J = J / np.maximum(np.linalg.norm(J, axis=0), 1e-300)
    s = np.linalg.svd(J, compute_uv=False)
    return J.shape[1] - int((s > 1e-12).sum())


def count(d, V, H, kinds, eps, skip):
    a, L = d * (d - 1) // 2, len(kinds)
    g = d * d if eps is None else (a if eps > 0 else a + 1)
    inside = sum(2 * H * (d // H) ** 2 for k in kinds if k == "attention")
    if skip:
        return inside + g
    return inside + (max(d * d, V + a) if eps == 0 else d * d) + L * g


def quadrics(rows):
    """A basis of the symmetric S with r S r^T = 0 for all rows r."""
    d = rows.shape[1]
    iu = np.triu_indices(d)
    r = rows / np.linalg.norm(rows, axis=1, keepdims=True)
    A = (r[:, :, None] * r[:, None, :] * (2 - np.eye(d)))[:, iu[0], iu[1]]
    _, s, Vt = np.linalg.svd(A, full_matrices=True)
    rank = int((s > 1e-9 * s[0]).sum())
    out = []
    for c in Vt[rank:]:
        S = np.zeros((d, d))
        S[iu] = c
        out.append(S + S.T - np.diag(np.diag(S)))
    return out


def change_of_basis(d, V, T, H, kinds, eps, state):
    W, rng = weights(d, V, kinds, 3)
    ctx = np.array(list(itertools.product(range(V), repeat=T)))
    y, states = forward(W, ctx, kinds, H, eps, False)
    Ss = quadrics(states[state].reshape(-1, d))
    name = f"d={d} V={V} T={T} {'+'.join(kinds)} eps={eps} h_{state}: {len(Ss)} free S"
    if not Ss:
        print(name)
        return
    ev, U = np.linalg.eigh(np.eye(d) + 0.5 * Ss[0] / np.linalg.norm(Ss[0], 2))
    G = U @ np.diag(np.sqrt(ev)) @ U.T
    first, starts = 1, []
    for kind in kinds:
        starts.append(first)
        first += 4 if kind == "attention" else 2
    W2 = [m.copy() for m in W]
    if state == 0:
        W2[0] = W2[0] @ G
    else:
        i = starts[state - 1] + (3 if kinds[state - 1] == "attention" else 1)
        W2[i] = W2[i] @ G
    reads = range(starts[state], starts[state] + (3 if kinds[state] == "attention" else 1)) \
        if state < len(kinds) else [len(W) - 1]
    for i in reads:
        W2[i] = np.linalg.inv(G) @ W2[i]
    same = np.abs(forward(W2, ctx, kinds, H, eps, False)[0] - y).max()
    e = rng.standard_normal((1, d))
    ctx2 = np.array(list(itertools.product(range(V + 1), repeat=T)))
    more = np.abs(forward([np.vstack([W2[0], e @ G if state == 0 else e])] + W2[1:], ctx2, kinds, H,
                          eps, False)[0]
                  - forward([np.vstack([W[0], e])] + W[1:], ctx2, kinds, H, eps, False)[0]).max()
    print(f"{name}, |G G^T - I| = {np.linalg.norm(G @ G.T - np.eye(d)):.2f}, "
          f"change of the outputs {same:.0e}, with one more word {more:.0e}")


if __name__ == "__main__":
    print("Part 1: redundant parameters minus the count, T = 3, least of 4 draws")
    for d, H in ((3, 1), (4, 2)):
        for kinds in (("attention",), ("attention", "tanh"), ("attention", "attention")):
            for skip in (False, True):
                for eps in (None, 0.3, 0):
                    row = [(V, min(redundant(d, V, 3, H, kinds, eps, skip, s) for s in range(4))
                            - count(d, V, H, kinds, eps, skip)) for V in (d, d + 1, d + 2)]
                    print(f"d={d} H={H} {'+'.join(kinds):20s} "
                          f"{'identity skips' if skip else 'no skips':14s} "
                          f"{'none' if eps is None else 'eps=' + str(eps):7s} "
                          + "  ".join(f"V={V}: {x:+d}" for V, x in row))
    print("eps = 0, no skips, T = 2, one attention layer: across V = d(d+1)/2")
    for d, H in ((3, 1), (4, 2)):
        q = d * (d + 1) // 2
        print(f"d={d}", "  ".join(
            f"V={V}: {min(redundant(d, V, 2, H, ('attention',), 0, False, s) for s in range(4)) - count(d, V, H, ('attention',), 0, False):+d}"
            f" (max{(d * d, V + d * (d - 1) // 2)})" for V in range(d + 1, q + 3)))
    print("Part 2")
    for eps in (0, 0.3):
        change_of_basis(4, 6, 3, 2, ("attention", "tanh"), eps, 0)
        change_of_basis(4, 6, 3, 2, ("attention", "tanh"), eps, 1)
        change_of_basis(4, 9, 2, 2, ("attention", "attention"), eps, 0)
        change_of_basis(4, 3, 2, 2, ("attention", "attention"), eps, 1)
        change_of_basis(4, 2, 2, 2, ("attention", "attention"), eps, 1)
        change_of_basis(4, 2, 2, 2, ("attention", "attention"), eps, 2)
