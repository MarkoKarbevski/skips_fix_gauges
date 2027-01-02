"""Ranks of the Jacobians of small networks with mixture-of-experts layers on Gaussian inputs.

The networks are those of `ranks_one_hot.py`, with an embedding of inputs in R^6 in place of the table of words:
attention, experts, attention, experts, with hidden states of width d = 4. The batch has 300 inputs of 3 tokens.
The script compares the rank with the formulas of the library for real inputs:

  with skips     Params - dim g - layer symmetries
  without skips  Params - (L + 1) dim g - layer symmetries        (L = 4 layers)

where dim g is d^2 without normalization and d (d - 1)/2 under RMSNorm with eps = 1, and d more with a softmax at
the end. The layer symmetries use the selections that occur on the batch.

Usage: python3 ranks_real_inputs.py > ranks_real_inputs.out        (about 3 minutes on two cores; needs NumPy)
"""
import numpy as np

from ranks_one_hot import (D, DH, HEADS, HID, LAYERS, OUT, TOKENS, attention, configs, experts, normalize, softmax,
                           still)

IN, BATCH = 6, 300


def outputs(theta, x, cfg, seen=None):
    n_exp, k, rule, eps, skips, last = cfg
    sizes = [4 * D * D, D * n_exp + 3 * D * n_exp * HID]
    i = IN * D
    h = x @ theta[:, :i].reshape(-1, 1, IN, D)
    for layer in range(LAYERS):
        w = theta[:, i:i + sizes[layer % 2]]
        i += sizes[layer % 2]
        v = normalize(h, eps)
        o = attention(v, w) if layer % 2 == 0 else experts(v, w, n_exp, k, rule, seen)
        h = h + o if skips else o
    y = normalize(h, eps) @ theta[:, i:].reshape(-1, 1, D, OUT)
    return softmax(y, np.ones(y.shape, bool)) if last else y


def check(cfg, seed):
    n_exp, k, rule, eps, skips, last = cfg
    params = IN * D + 2 * 4 * D * D + 2 * (D * n_exp + 3 * D * n_exp * HID) + D * OUT
    rng = np.random.default_rng(seed)
    theta = rng.normal(size=params) * (0.6 if eps is None else 0.9)
    x = rng.normal(size=(BATCH, TOKENS, IN))
    seen = []
    outputs(theta[None].astype(complex), x, cfg, seen)
    jac = np.empty((BATCH * TOKENS * OUT, params))
    for s in range(0, params, 48):
        idx = np.arange(s, min(params, s + 48))
        t = np.repeat(theta[None].astype(complex), len(idx), 0)
        t[np.arange(len(idx)), idx] += 1e-30j
        jac[:, idx] = (outputs(t, x, cfg).imag / 1e-30).reshape(len(idx), -1).T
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
    value = params - sym - (g if skips else (LAYERS + 1) * g) - (D if last else 0)
    return params, value, rank, s[value - 1], s[value], used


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
