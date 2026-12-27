"""Rotations of the hidden states of Qwen-Image-2.1-Turbo that are absorbed into weights and scales as well as possible.

The coordinates are sorted so that those whose modulations are nearly proportional, over the four modulated rows, the readout and the
nine timesteps, are neighbours (repeated halving along the main direction). Q then mixes only the coordinates of a block of size b,
with H diag(signs) H / b for the Hadamard matrix H, which keeps the vector of ones as LayerNorm needs. For every coordinate k of the
new basis, the scales s'_k and the rows of the matrices W' behind them minimize the sum of the squared relative errors of all matrices.

Usage: python variants.py     writes table.pt, grams.pt, perm.npy and the relative errors for every block size (absorb.json)"""
import json, sys, time
import numpy as np, torch
from scipy.linalg import hadamard
from common import *
from net import KINDS


def table():
    import types
    w = open_all(f"{M}/transformer", "time_text"); w.update(open_all(f"{M}/transformer", "modulation")); w.update(open_all(f"{M}/transformer", "norm_out"))
    return modulation_rows(types.SimpleNamespace(get_parameter=lambda n: w[n]))


def grams():
    """for every kind the sum over the 32 blocks of W W^T / |W|^2, W the matrices behind this scale, or O^T O / |O|^2 for a gate"""
    G = {k: torch.zeros(D, D) for k in KINDS}
    def add(k, W):
        W = W.float(); G[k].addmm_(W.T, W, alpha=float(1 / (W * W).sum()))
    for l in range(32):
        w = open_all(f"{M}/transformer", f"transformer_blocks.{l}."); g = lambda n: w[f"transformer_blocks.{l}.{n}.weight"]
        for n in ("attn.to_q", "attn.to_k", "attn.to_v"): add("s", g(n))
        for n in ("img_mlp.gate_layer", "img_mlp.proj"): add("s2", g(n))
        add("g", g("attn.to_out.0").T); add("g2", g("img_mlp.out").T)
    add("so", open_all(f"{M}/transformer", "proj_out")["proj_out.weight"]); return G


def order(T, G):
    """a permutation in which coordinates with nearly proportional modulations are neighbours"""
    X = np.concatenate([(T[k] / T[k].norm(dim=0) * G[k].diag().sqrt() / G[k].diag().mean().sqrt()).numpy() for k in KINDS])      # directions, weighted by the matrices
    for a in np.split(X, len(KINDS)): a *= np.sign(a.sum(0))
    idx = [np.arange(D)]
    while len(idx[0]) > 1:
        new = []
        for i in idx:
            Y = X[:, i] - X[:, i].mean(1, keepdims=True); u = np.linalg.eigh(Y @ Y.T)[1][:, -1]; o = np.argsort(u @ Y); h = len(i) // 2; new += [i[o[:h]], i[o[h:]]]
        idx = new
    return np.concatenate(idx)


def rotation(b, perm, seed=0):
    H = hadamard(b).astype(np.float32); rng = np.random.default_rng(seed); Q = np.zeros((D, D), np.float32)
    for a in range(0, D, b):
        e = rng.choice([-1.0, 1.0], b).astype(np.float32); e[0] = 1; i = perm[a:a + b]
        if b == 2: e[1] = -1
        Q[np.ix_(i, i)] = (H * e) @ H / b
    return torch.from_numpy(Q)


def absorb(Q, T, G, perm, b):
    """U[k] (rows s'_t) and R[k] with W' = R W, and the relative error for every kind; Q mixes only the blocks of b coordinates of perm"""
    U, R, err = {}, {}, {}
    for k in KINDS:
        S = (T[k][:8] if k == "so" else T[k]).float(); n = len(S); K = torch.zeros(D, n, n)
        for a in range(0, D, b):
            i = torch.from_numpy(perm[a:a + b]); g = G[k][i][:, i]; q = Q[i][:, i]; s = S[:, i]
            for t in range(n):
                X = s[t][:, None] * g
                for u in range(t, n):
                    K[i, t, u] = K[i, u, t] = (q * ((X * s[u]) @ q)).sum(0)
        w, V = torch.linalg.eigh(K.double()); top = V[:, :, -1].T.float()                      # n x D
        U[k] = top; R[k] = Q.T * (top.T @ S); err[k] = float(torch.sqrt((1 - w[:, -1].sum() / w.sum()).clamp(min=0)))
    return U, R, err


if __name__ == "__main__":
    t0 = time.time(); T, G = table(), grams(); perm = order(T, G)
    torch.save(T, "table.pt"); torch.save(G, "grams.pt"); np.save("perm.npy", perm)
    rnd = np.random.default_rng(1).permutation(D); res = {}
    for b in (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
        for name, p in (("sorted", perm), ("random", rnd)):
            Q = rotation(b, p); e = absorb(Q, T, G, p, b)[2]; res[f"{name} {b}"] = e
            print(b, name, "  ".join(f"{k} {v:.4f}" for k, v in e.items()), f"{time.time() - t0:.0f} s", flush=True)
    json.dump(res, open("absorb.json", "w"), indent=1)
