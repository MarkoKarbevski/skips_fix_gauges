"""Images of Qwen-Image-2.1-Turbo with the original weights and with changed ones: same prompts, same noise, 512 x 512 pixels, 8 steps.

  original      the released weights, hidden states in 32 bits and matrix products in 16 bits
  release       hidden states in 16 bits as well, as in the published code
  8 bits, 4 bits   the matrices of all blocks rounded
  rotation      a rotation of all 4096 coordinates that is absorbed by least squares on the weights
  rotation 16   the same with a rotation in blocks of 16 coordinates whose modulations are nearly proportional
  rotation keep 64   the 64 coordinates with the largest hidden states are not rotated
  rotation fitted    the full rotation with weights that are fitted to the hidden states of the original network (fitted.py)
  proportional  no rotation, but every scale and gate s(t) replaced by c(t) s', the best matrix of rank one

Usage: python images.py original, then python images.py "8 bits" "4 bits" rotation ...     adds to latents.pt and velocities.json
For one prompt every variant is also evaluated along the images of the original network ("forced")."""
import json, os, sys, time
import numpy as np, torch
from scipy.linalg import hadamard
from common import *
from net import *
from variants import absorb, rotation

S = 32; FORCED = "fox"; t0 = time.time(); log = lambda *a: print(f"[{time.time() - t0:6.0f} s]", *a, flush=True)
noise = lambda: torch.randn(S * S, 64, generator=torch.Generator().manual_seed(1))


class Fitted(Full):
    """a matrix R of its own for every layer that reads"""
    def __init__(self, Q, U, R): super().__init__(Q, U, R); self.l = 0
    def read(self, x, k, j):
        if k == "so": return super().read(x, k, j)
        return ((x @ self.Q) * self.U[k][j]).to(B16) @ torch.load(f"fitted_{k}_{self.l}.pt")


def variant(name, T, G, perm):
    if name in ("original", "release"): v = Diag(T); v.store16 = name == "release"; return v
    if name.endswith("bits"): v = Diag(T); v.bits = int(name.split()[0]); return v
    if name == "proportional":
        F1 = {}
        for k in KINDS:
            A = (T[k][:8] if k == "so" else T[k]).double(); e, V = torch.linalg.eigh((A * G[k].diagonal().double()) @ A.T); c = V[:, -1:]; B = c @ (c.T @ A)
            F1[k] = (torch.cat([B, B[-1:]]) if k == "so" else B).float(); log(k, "relative error", round(float(torch.sqrt(1 - e[-1] / e.sum())), 4))
        return Diag(F1)
    if name == "rotation fitted": b = torch.load("fitted_base.pt"); return Fitted(b["Q"], b["U"], b["R"])
    if name == "rotation keep 64":
        E = torch.load("energy.pt"); en = sum((E[k][:32].mean(0) / E[k][:32].mean()).mean(0) for k in ("s", "s2")); big = en.argsort(descending=True).numpy()
        rng = np.random.default_rng(0); rest = rng.permutation(big[64:]); Q = np.zeros((D, D), np.float32); Q[big[:64], big[:64]] = 1; a = 0
        for b in (2048, 1024, 512, 256, 128, 64):
            H = hadamard(b).astype(np.float32); e = rng.choice([-1.0, 1.0], b).astype(np.float32); e[0] = 1; i = rest[a:a + b]; Q[np.ix_(i, i)] = (H * e) @ H / b; a += b
        Q = torch.from_numpy(Q); U, R, e = absorb(Q, T, G, np.arange(D), D)
    else: b = int(name.split()[1]) if " " in name else D; Q = rotation(b, perm); U, R, e = absorb(Q, T, G, perm, b)
    log(name, "relative errors", {k: round(x, 4) for k, x in e.items()}); return Full(Q, U, R)


if __name__ == "__main__":
    T, G, perm, emb = torch.load("table.pt"), torch.load("grams.pt"), np.load("perm.npy"), torch.load("embeds.pt")
    L = torch.load("latents.pt") if os.path.exists("latents.pt") else {j: {} for j in range(8)}; rec = json.load(open("velocities.json")) if os.path.exists("velocities.json") else []
    V = {k: variant(k, T, G, perm) for k in sys.argv[1:]}; del G; n = Net(); block = n.block; items = []; sig = SIGMA + [0.0]
    def tell(l, *a, **k):
        for v in V.values(): v.l = l
        return block(l, *a, **k)
    n.block = tell
    for p, e in emb.items():
        e = e.float(); r = rope(len(e), S, S)
        for k, v in V.items():
            items.append(dict(var=v, name=k, prompt=p, txt=n.text(e), lat=noise(), rope=(r[:len(e)], r[len(e):]), forced=False))
            if p == FORCED and k != "original": items.append(dict(items[-1], lat=noise(), forced=True))
    for j in range(8):
        for i, v in zip(items, n.step(items, j, j == 0)):
            if i["name"] == "original": ref = v
            else:
                prev = L[j - 1]["original", i["prompt"]] if j else noise(); ref = (L[j]["original", i["prompt"]] - prev) / (sig[j + 1] - sig[j])
                rec.append(dict(step=j + 1, name=i["name"], prompt=i["prompt"], forced=i["forced"], velocity=float((v - ref).norm() / ref.norm())))
            i["lat"] = i["lat"] + (sig[j + 1] - sig[j]) * (ref if i["forced"] else v)
            if not i["forced"]: L[j][i["name"], i["prompt"]] = i["lat"].clone()
        log(f"step {j + 1}", {f"{r['name']}|{r['prompt']}{'|forced' * r['forced']}": round(r["velocity"], 3) for r in rec if r["step"] == j + 1 and r["name"] in V})
    torch.save(L, "latents.pt"); json.dump(rec, open("velocities.json", "w"))
