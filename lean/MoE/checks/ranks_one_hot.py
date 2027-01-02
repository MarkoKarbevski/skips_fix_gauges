"""Ranks of the Jacobians of small networks with mixture-of-experts layers on one-hot inputs.

Each network has four layers, attention, experts, attention, experts, with hidden states of width d = 4, two
heads, experts of 4 hidden units, 12 words and sequences of 3 tokens. The attention is causal. The batch holds
all 12^3 sequences of words. The Jacobian in all weights is exact up to rounding (complex step), and its rank is
read at the largest gap of its singular values. The script compares it with the formulas of the library:

  with skips     Params - dim g - layer symmetries
  without skips  Params - d^2 - L dim g - layer symmetries        (L = 4 layers)

where dim g is d^2 without normalization and d (d - 1)/2 under RMSNorm with eps = 1, and d more with a softmax at
the end. The layer symmetries use the selections that occur on the sequences.

Usage: python3 ranks_one_hot.py > ranks_one_hot.out        (about 15 minutes on two cores; needs NumPy)
"""
import numpy as np

D, HEADS, DH, TOKENS, WORDS, OUT, HID, LAYERS = 4, 2, 2, 3, 12, 6, 4, 4
SEQ = np.array(np.meshgrid(*[np.arange(WORDS)] * TOKENS, indexing="ij")).reshape(TOKENS, -1).T
MASK = np.tril(np.ones((TOKENS, TOKENS), bool))


def sigmoid(z):
    pos = z.real > 0
    a, b = np.where(pos, z, 0), np.where(pos, 0, z)
    return np.where(pos, 1 / (1 + np.exp(-a)), np.exp(b) / (1 + np.exp(b)))


def softmax(z, on):
    """Softmax over the entries `on` of the last axis, and zero elsewhere."""
    top = np.where(on, z.real, -np.inf).max(-1, keepdims=True)
    e = np.where(on, np.exp(np.where(on, z - top, 0)), 0)
    return e / e.sum(-1, keepdims=True)


def normalize(h, eps):
    return h if eps is None else h / np.sqrt((h * h).sum(-1, keepdims=True) / D + eps)


def attention(v, w):
    q, k, u, o = [w[:, i * D * D:(i + 1) * D * D].reshape(-1, 1, D, D) for i in range(4)]
    heads = lambda m: (v @ m).reshape(v.shape[:-1] + (HEADS, DH)).swapaxes(-3, -2)
    p = softmax(heads(q) @ heads(k).swapaxes(-1, -2) / np.sqrt(DH), MASK)
    return (p @ heads(u)).swapaxes(-3, -2).reshape(v.shape) @ o


def experts(v, w, n_exp, k, rule, seen):
    n = n_exp * HID
    cut = np.cumsum([D * n_exp, D * n, D * n])
    r, g, e, o = [x.reshape(-1, 1, *s) for x, s in zip(np.split(w, cut, axis=1),
                                                       [(D, n_exp), (D, n), (D, n), (n, D)])]
    z = v @ r
    chosen = np.zeros(z.shape, bool)
    np.put_along_axis(chosen, np.argsort(-z.real, -1)[..., :k], True, -1)
    if seen is not None:
        seen.append(chosen[0].reshape(-1, n_exp).copy())
    if rule == "softmax over the selected":
        p = softmax(z, chosen)
    elif rule == "softmax over all":
        p = softmax(z, np.ones(z.shape, bool)) * chosen
    else:
        s = sigmoid(z) * chosen
        p = s / s.sum(-1, keepdims=True)
    a = v @ g
    return (a * sigmoid(a) * (v @ e) * np.repeat(p, HID, -1)) @ o


def outputs(theta, cfg, seen=None):
    n_exp, k, rule, eps, skips, last = cfg
    sizes = [4 * D * D, D * n_exp + 3 * D * n_exp * HID]
    i = WORDS * D
    h = theta[:, :i].reshape(-1, WORDS, D)[:, SEQ]
    for layer in range(LAYERS):
        w = theta[:, i:i + sizes[layer % 2]]
        i += sizes[layer % 2]
        v = normalize(h, eps)
        o = attention(v, w) if layer % 2 == 0 else experts(v, w, n_exp, k, rule, seen)
        h = h + o if skips else o
    y = normalize(h, eps) @ theta[:, i:].reshape(-1, 1, D, OUT)
    return softmax(y, np.ones(y.shape, bool)) if last else y


def still(chosen, rule):
    """Number of used experts, and the dimension of the motions of the logits that no gate sees."""
    n_exp, used = chosen.shape[1], chosen.any(0)
    unused = int(n_exp - used.sum())
    if rule == "softmax over all":
        return n_exp - unused, 1
    if rule == "normalized sigmoids":
        return n_exp - unused, unused
    parent = list(range(n_exp))

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for row in np.unique(chosen, axis=0):
        on = np.flatnonzero(row)
        for x in on[1:]:
            parent[root(x)] = root(on[0])
    return n_exp - unused, unused + len({root(x) for x in range(n_exp) if used[x]})


def check(cfg, seed):
    n_exp, k, rule, eps, skips, last = cfg
    params = WORDS * D + 2 * 4 * D * D + 2 * (D * n_exp + 3 * D * n_exp * HID) + D * OUT
    theta = np.random.default_rng(seed).normal(size=params) * (0.6 if eps is None else 0.9)
    seen = []
    outputs(theta[None].astype(complex), cfg, seen)
    rows = len(SEQ) * TOKENS * OUT
    mix = np.random.default_rng(99).normal(size=(params + 300, rows)) / np.sqrt(rows)    # keeps the rank
    jac = np.empty((params + 300, params))
    for s in range(0, params, 24):
        idx = np.arange(s, min(params, s + 24))
        t = np.repeat(theta[None].astype(complex), len(idx), 0)
        t[np.arange(len(idx)), idx] += 1e-30j
        jac[:, idx] = mix @ (outputs(t, cfg).imag / 1e-30).reshape(len(idx), -1).T
    norms = np.linalg.norm(jac, axis=0)
    s = np.linalg.svd(jac / np.where(norms > 0, norms, 1), compute_uv=False)
    s /= s[0]
    half = params // 2
    ratio = np.where(s[1:] > 1e-17, s[1:] / np.maximum(s[:-1], 1e-300), 1)[half:]
    rank = int(np.argmin(ratio)) + half + 1
    sym, used = 2 * 2 * HEADS * DH ** 2, []
    for chosen in seen:
        u, n = still(chosen, rule)
        used.append(u)
        sym += D * n + u * HID + 3 * D * (n_exp - u) * HID
    g = D * D if eps is None else D * (D - 1) // 2
    value = params - sym - (g if skips else D * D + LAYERS * g) - (D if last else 0)
    return params, value, rank, s[value - 1], s[value], used


RULES = ("softmax over the selected", "softmax over all", "normalized sigmoids")
configs = [(3, 3, r, eps, sk, last) for r in RULES[1:] for eps in (None, 1.0) for sk in (True, False)
           for last in ((False, True) if r == RULES[1] else (False,))]
configs += [(5, 2, r, eps, sk, last) for r in RULES for eps in (None, 1.0) for sk in (True, False)
            for last in ((False, True) if r == RULES[0] else (False,))]
if __name__ == "__main__":
    hits = total = 0
    print("experts, k, gates | normalization | skips | softmax at the end | seed | Params, formula, rank | "
          "singular values at and after the formula | experts used in the two layers")
    for cfg in configs:
        for seed in (1, 2):
            p, value, rank, s0, s1, used = check(cfg, seed)
            hits, total = hits + (value == rank), total + 1
            print(f"{cfg[0]}, {cfg[1]}, {cfg[2]} | {'none' if cfg[3] is None else 'RMSNorm'} | "
                  f"{'yes' if cfg[4] else 'no'} | {'yes' if cfg[5] else 'no'} | {seed} | {p}, {value}, {rank} | "
                  f"{s0:.0e}, {s1:.0e} | {used[0]}, {used[1]} | {'agrees' if value == rank else 'DIFFERS'}", flush=True)
    print(f"{hits} of {total} ranks agree with the formulas")
