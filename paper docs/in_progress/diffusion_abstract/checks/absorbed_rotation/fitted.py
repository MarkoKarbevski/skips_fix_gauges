"""The hidden states of the original network along its images (after `python images.py original`):

python fitted.py energy    the mean square of every coordinate of N(h) in front of every layer, at the eight steps and at t = 0 (energy.pt)
python fitted.py weights   the full rotation, absorbed with the help of the hidden states: for every layer that reads, the matrix W' = R W that
                           minimizes the sum of |n [s_t] W - (n Q) [s'_t] W'|^2 over the tokens n of the eight steps and of t = 0, with the scales
                           s' of the least squares on the weights; a small multiple of the identity pulls R to the solution on the weights.
                           For a matrix that writes the least squares on the weights is kept."""
import sys, time
import numpy as np, torch
from common import *
from net import *
from variants import absorb, rotation
t0 = time.time(); T = torch.load("table.pt"); emb = torch.load("embeds.pt"); L = torch.load("latents.pt"); S = 32; n = Net(); v = Diag(T); what = sys.argv[1]; items = []
for p, c in emb.items():
    c = c.float(); r = rope(len(c), S, S); items.append(dict(j=8, h=n.text(c), rope=r[:len(c)], p=p))
    for j in range(8): items.append(dict(j=j, h=n.embed(torch.zeros(1, D), L[j - 1]["original", p] if j else torch.randn(S * S, 64, generator=torch.Generator().manual_seed(1)))[1], rope=r[len(c):], p=p))
v.step(0); read = v.read; E = {k: torch.zeros(33, 9, D) for k in KINDS}; acc = None; now = 0
if what == "weights":
    perm = np.load("perm.npy"); Q = rotation(D, perm); U, R, e = absorb(Q, T, torch.load("grams.pt"), perm, D); torch.save(dict(Q=Q, U=U, R=R), "fitted_base.pt")


def hook(x, k, j):
    if what == "energy": E[k][now, j] += (x * x).mean(0) / len(emb)
    elif k in acc:
        y = (x @ Q) * U[k][j]; acc[k][0].addmm_(y.T, y, alpha=1 / len(x)); acc[k][1].addmm_(y.T, x * v.t[k][j], alpha=1 / len(x))
    return read(x, k, j)


v.read = hook
with torch.no_grad():
    for l in range(32):
        now = l; W = n.weights(l); kv = {}
        if what == "weights": acc = {k: [torch.zeros(D, D), torch.zeros(D, D)] for k in ("s", "s2")}
        for i in items:
            if i["j"] == 8: i["h"], kv[i["p"]] = n.block(l, i["h"], v, 8, i["rope"], W, causal=True)
            else: i["h"], _ = n.block(l, i["h"], v, i["j"], i["rope"], W, cache=kv[i["p"]])
        if what == "weights":
            for k in ("s", "s2"):
                A, C = acc[k]; mu = 1e-4 * A.diagonal().mean(); A.diagonal().add_(mu); C.add_(R[k] * mu); torch.save(torch.cholesky_solve(C, torch.linalg.cholesky(A)).to(B16), f"fitted_{k}_{l}.pt")
        print(f"block {l + 1}, {time.time() - t0:.0f} s", flush=True)
if what == "energy":
    torch.save(E, "energy.pt")
    for k in ("s", "s2"):
        for l in (0, 7, 15, 23, 31):
            x = E[k][l, :8].mean(0).sort(descending=True).values / D; print({"s": "attention", "s2": "MLP"}[k], "layer of block", l + 1, "share of |N(h)|^2 in the largest 1, 4, 16, 64 coordinates", [round(float(x[:m].sum()), 3) for m in (1, 4, 16, 64)])
