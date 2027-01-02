"""Spectra of the Jacobian of a small transformer with mixture-of-experts layers, without and with identity skips.

The network: embedding (6 by 4), attention, experts, attention, experts, readout (4 by 6), on sequences of 3 tokens with
a causal mask. Attention has 2 heads of width 2. An experts layer has 4 SwiGLU experts with 4 hidden units each and a
router (4 by 4): the logits are v R, and the k experts with the largest logits are used. Three routings:
  top-2  the factors of the two outputs are the softmax of their two logits (as in Mixtral),
  top-1  the factor of the output is its entry in the softmax of all four logits (as in Switch Transformers),
  all    every token uses all four experts, with the softmax as factors.
592 parameters, no biases.

Every weight is normal with mean 0 and variance one over the fan-in, every input entry is N(0, 1). In each draw all
networks share the weights. The Jacobian is taken on 1000 input sequences, exact up to rounding (complex step in double
precision), and its rank is read at the largest gap between consecutive singular values.

The functional dimension is the largest rank over all inputs, so every expert has to be used. The 1000 sequences are
therefore chosen among 50,000 random ones: 125 in which each expert of each layer is used, and the first ones for the
rest. With "plain" the first 1000 are taken. Without skips and normalization an expert may then get a few tokens only,
and the rank can be smaller.

Usage: python3 moe_spectra.py moe_spectra.npz [draws] [plain]      (about 15 minutes on 2 cores for 20 draws; needs NumPy)
"""
import sys

import numpy as np

D, HEADS, DH, TOKENS, IN, OUT, EXPERTS, HID, LAYERS, BATCH = 4, 2, 2, 3, 6, 6, 4, 4, 4, 1000
POOL, EACH = 50000, 125
UNITS = EXPERTS * HID
MASK = np.tril(np.ones((TOKENS, TOKENS), bool))
ATTENTION, MIXTURE = [(D, D)] * 4, [(D, EXPERTS), (D, UNITS), (D, UNITS), (UNITS, D)]
SHAPES = [(IN, D)] + (ATTENTION + MIXTURE) * (LAYERS // 2) + [(D, OUT)]
CUTS = np.cumsum([a * b for a, b in SHAPES])
PARAMS = int(CUTS[-1])
NORMS = {"none": None, "rms1e-5": 1e-5}


def softmax(z, on):
    top = np.where(on, z.real, -np.inf).max(-1, keepdims=True)
    e = np.where(on, np.exp(np.where(on, z - top, 0)), 0)
    return e / e.sum(-1, keepdims=True)


def normalize(h, eps):
    return h if eps is None else h / np.sqrt((h * h).sum(-1, keepdims=True) / D + eps)


def attention(v, q, k, u, o):
    heads = lambda m: (v @ m).reshape(v.shape[:-1] + (HEADS, DH)).swapaxes(-3, -2)
    p = softmax(heads(q) @ heads(k).swapaxes(-1, -2) / np.sqrt(DH), MASK)
    return (p @ heads(u)).swapaxes(-3, -2).reshape(v.shape) @ o


def mixture(v, r, g, e, o, k, seen):
    """The k largest logits are used. For k = 1 the softmax runs over all logits, otherwise over the selected ones."""
    z = v @ r
    chosen = np.zeros(z.shape, bool)
    np.put_along_axis(chosen, np.argsort(-z.real, -1)[..., :k], True, -1)
    if seen is not None:
        seen.append(chosen[0].reshape(-1, EXPERTS))
    a = v @ g
    p = softmax(z, np.ones(z.shape, bool)) * chosen if k == 1 else softmax(z, chosen)
    return (a / (1 + np.exp(-a)) * (v @ e) * np.repeat(p, HID, -1)) @ o


def outputs(theta, x, k, eps, skips, seen=None):
    w = [m.reshape(-1, 1, *s) for m, s in zip(np.split(theta, CUTS[:-1], axis=1), SHAPES)]
    h, i = x @ w[0], 1
    for layer in range(LAYERS):
        v, m = normalize(h, eps), w[i:i + 4]
        i += 4
        o = attention(v, *m) if layer % 2 == 0 else mixture(v, *m, k, seen)
        h = h + o if skips else o
    return normalize(h, eps) @ w[i]


def symmetries(seen, k):
    """Dimension of the symmetries inside the layers: of the heads, of the hidden units of the experts, of the routers."""
    heads, units, router = LAYERS // 2 * HEADS * 2 * DH ** 2, 0, 0
    for chosen in seen:
        used = chosen.any(0)
        units += HID * used.sum() + 3 * D * HID * (~used).sum()
        if k == 1:                       # the softmax over all experts sees every logit: one common shift
            router += D
            continue
        # with a softmax over the selected experts, one shift of the logits for every class of experts that are
        # linked by common selections; an expert that is never used has a free column in the router
        link = (chosen.T.astype(int) @ chosen > 0) | np.eye(EXPERTS, dtype=bool)
        for _ in range(EXPERTS):
            link = (link.astype(int) @ link) > 0
        router += D * len({tuple(row) for row in link})
    return heads, int(units), int(router)


def spectrum(theta, x, k, eps, skips):
    seen = []
    outputs(theta[None].astype(complex), x, k, eps, skips, seen)
    jac = np.empty((BATCH * TOKENS * OUT, PARAMS))
    for s in range(0, PARAMS, 32):
        idx = np.arange(s, min(PARAMS, s + 32))
        t = np.repeat(theta[None].astype(complex), len(idx), 0)
        t[np.arange(len(idx)), idx] += 1e-30j
        jac[:, idx] = (outputs(t, x, k, eps, skips).imag / 1e-30).reshape(len(idx), -1).T
    s = np.linalg.svd(np.linalg.qr(jac, mode="r"), compute_uv=False)
    logs = np.log10(np.maximum(s / s[0], 1e-18))
    rank = int(np.argmax(logs[:-1] - logs[1:])) + 1
    return logs, rank, float(logs[rank - 1] - logs[rank]), symmetries(seen, k), [c.mean(0) for c in seen]


def draw_weights(draw):
    rng = np.random.default_rng(draw)
    theta = np.concatenate([(rng.normal(size=s) / np.sqrt(s[0])).ravel() for s in SHAPES])
    return theta, rng.normal(size=(POOL, TOKENS, IN))


def choose(theta, x, k, eps, skips):
    """1000 of the sequences x, among them 125 for every expert of every layer in which a token uses it (or all there are)."""
    seen = []
    outputs(theta[None], x, k, eps, skips, seen)
    first = [np.flatnonzero(c.reshape(len(x), TOKENS, EXPERTS).any(1)[:, e])[:EACH] for c in seen for e in range(EXPERTS)]
    picked = np.unique(np.concatenate(first))
    rest = np.setdiff1d(np.arange(BATCH + len(picked)), picked)[:BATCH - len(picked)]
    return x[np.concatenate([picked, rest])]


def rerouting_error(k, eps, skips, step=1e-6):
    """The Jacobian with the selection held fixed (as in backpropagation) against central differences of the network
    that selects anew at the moved weights: the largest relative error over 20 directions, on the inputs at which the
    selection is the same at both moved weights, and the share of these inputs."""
    theta, x = draw_weights(0)
    x = x[:BATCH]
    moves = np.random.default_rng(1).normal(size=(20, PARAMS))
    exact = outputs(theta + 1e-30j * moves, x, k, eps, skips).imag / 1e-30
    worst, share = 0.0, []
    for eta, want in zip(moves, exact):
        a, b = [], []
        y = [outputs((theta + c * step * eta)[None].astype(complex), x, k, eps, skips, seen).real[0]
             for c, seen in ((1, a), (-1, b))]
        same = np.all([np.all(u == v, axis=1).reshape(BATCH, TOKENS).all(1) for u, v in zip(a, b)], axis=0)
        share.append(same.mean())
        worst = max(worst, np.abs((y[0] - y[1]) / (2 * step) - want)[same].max() / np.abs(want).max())
    return worst, float(np.mean(share))


if __name__ == "__main__":
    draws = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    plain = "plain" in sys.argv[3:]
    save = {"meta": np.array([D, HEADS, DH, LAYERS, TOKENS, IN, OUT, BATCH, draws, PARAMS, EXPERTS, HID])}
    print("selection held fixed against selection made anew (largest relative error, share of the inputs compared):")
    for name, eps in NORMS.items():
        print("  top-2, with skips, %s: %.0e, %.4f" % ((name,) + rerouting_error(2, eps, True)))
    print("routing | normalization | skips | formula | ranks in the draws | smallest gap in decades | fewest tokens of an expert")
    for k in (2, 1, EXPERTS):
        n = draws if k == 2 else min(draws, 5)
        for name, eps in NORMS.items():
            g = D * D if eps is None else D * (D - 1) // 2
            for skips in (False, True):
                logs, ranks, values, gaps, fewest = [], [], [], [], []
                for draw in range(n):
                    theta, x = draw_weights(draw)
                    x = x[:BATCH] if plain else choose(theta, x, k, eps, skips)
                    lo, rank, gap, sym, use = spectrum(theta, x, k, eps, skips)
                    logs.append(lo), ranks.append(rank), gaps.append(gap)
                    values.append(PARAMS - sum(sym) - (g if skips else (LAYERS + 1) * g))
                    fewest.append(min(int(round(u.min() * BATCH * TOKENS)) for u in use))
                key = f"k{k}_{name}_{'skip' if skips else 'noskip'}"
                save |= {key + "_median": np.median(logs, 0), key + "_min": np.min(logs, 0), key + "_max": np.max(logs, 0),
                         key + "_ranks": np.array(ranks), key + "_formula": np.array(values), key + "_sym": np.array(sym)}
                hits = sum(a == b for a, b in zip(ranks, values))
                print(f"{'all' if k == EXPERTS else 'top-' + str(k)} | {name} | {'yes' if skips else 'no'} | "
                      f"{sorted(set(values))} | {sorted(set(ranks))} | {min(gaps):.1f} | {min(fewest)} | "
                      f"{hits} of {n} agree", flush=True)
                for d in range(n):
                    if ranks[d] != values[d]:
                        print(f"    draw {d}: rank {ranks[d]}, formula {values[d]}, fewest tokens of an expert {fewest[d]}, "
                              f"decades at the formula {logs[d][values[d] - 1]:.1f}, {logs[d][values[d]]:.1f}", flush=True)
    np.savez_compressed(sys.argv[1], **save)
