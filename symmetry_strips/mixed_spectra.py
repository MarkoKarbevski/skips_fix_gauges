"""Spectra of the Jacobian of a network mlp - attention - mlp - attention with an embedding and a readout,
without skips and with identity skips.
d_model = 4; GELU MLPs d -> 4d -> d; attention with H = 2 heads of width 2, softmax over all tokens; no biases.
Usage: python3 mixed_spectra.py <out.npz> [draws] [sequences]"""
import math, sys, time
import numpy as np
import torch
from torch.func import jacfwd

torch.set_default_dtype(torch.float64)
d, H, T, p, q = 4, 2, 3, 6, 6
dh, m = d // H, 4 * d
kinds = ["mlp", "attn", "mlp", "attn"]
DRAWS = int(sys.argv[2]) if len(sys.argv) > 2 else 20
B = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
shapes = [(p, d)]
for k in kinds:
    shapes += [(d, m), (m, d)] if k == "mlp" else [(H, d, dh), (H, d, dh), (H, d, dh), (H, dh, d)]
shapes += [(d, q)]
P = sum(math.prod(s) for s in shapes)
L, n_attn = len(kinds), kinds.count("attn")
heads = n_attn * 2 * H * dh * dh


def unpack(vec):
    out, i = [], 0
    for s in shapes:
        n = math.prod(s); out.append(vec[i:i + n].reshape(s)); i += n
    return out


def net(vec, x, eps, skip):
    N = (lambda h: h) if eps is None else (lambda h: h * ((h * h).sum(-1, keepdim=True) / d + eps) ** -0.5)
    w = unpack(vec)
    h, i = x @ w[0], 1
    for k in kinds:
        n = N(h)
        if k == "mlp":
            out = torch.nn.functional.gelu(n @ w[i]) @ w[i + 1]; i += 2
        else:
            WQ, WK, WV, WO = w[i:i + 4]; i += 4
            out = 0.0
            for a in range(H):
                scores = (n @ WQ[a]) @ (n @ WK[a]).transpose(-1, -2) / math.sqrt(dh)
                out = out + torch.softmax(scores, dim=-1) @ (n @ WV[a]) @ WO[a]
        h = h + out if skip else out
    return (N(h) @ w[-1]).reshape(-1)


print("P", P, "rows", B * T * q, flush=True)
total = time.time()
res = {}
for norm, eps in (("none", None), ("rms1e-5", 1e-5)):
    one = d * d if eps is None else d * (d - 1) // 2
    for kind, skip in (("noskip", False), ("skip", True)):
        pred = P - heads - (one if skip else (L + 1) * one)
        logs, ranks, gaps = [], [], []
        for seed in range(DRAWS):
            t0 = time.time()
            g = torch.Generator().manual_seed(seed)
            vec = torch.cat([(torch.randn(s, generator=g) / math.sqrt(s[-2])).reshape(-1) for s in shapes])
            x = torch.randn((B, T, p), generator=g)
            J = torch.cat([jacfwd(lambda v: net(v, xc, eps, skip))(vec) for xc in x.split(500)])   # rows in chunks
            t1 = time.time()
            s = torch.linalg.svdvals(J)
            t2 = time.time()
            ratio = s[:-1] / s[1:].clamp_min(1e-300)
            r = int(torch.argmax(ratio)) + 1
            ranks.append(r); gaps.append(float(ratio[r - 1]))
            logs.append(torch.log10((s / s[0]).clamp_min(1e-30)).numpy())
        logs = np.array(logs)
        k = f"{norm}_{kind}"
        res[k + "_median"], res[k + "_min"], res[k + "_max"] = np.median(logs, 0), logs.min(0), logs.max(0)
        res[k + "_ranks"], res[k + "_gaps"] = np.array(ranks), np.array(gaps)
        print(k, "P", P, "count", pred, "ranks", sorted(set(ranks)), "smallest gap %.1e" % min(gaps),
              "elapsed %.0f s" % (time.time() - total), flush=True)
res["meta"] = np.array([d, H, dh, L, T, p, q, B, DRAWS, P, m, n_attn])
np.savez(sys.argv[1], **res)
