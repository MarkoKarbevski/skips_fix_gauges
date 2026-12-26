"""Exact reduction of the released Qwen-Image-2.1-Turbo transformer, block by block, in double precision (Appendices C and E).

Usage: python released_qwen21.py        reads 14 GB over HTTP, needs about 6 GB of memory, half an hour on two cores
The output of the run of 26 December 2026 is output/released_qwen21.txt."""
import time
import numpy as np, scipy.linalg as sl
from weights import Remote, headers
rng = np.random.default_rng(0)
idx = headers("Qwen/Qwen-Image-2.1-Turbo", 2)
R = Remote(idx, "Qwen/Qwen-Image-2.1-Turbo")
d, H, dh, EPS = 4096, 32, 128, 1e-6
sigma = np.array([1.0, .978453, .95418, .926626, .89508, .845148, .704534, .414568])     # the released schedule
silu = lambda z: z / (1 + np.exp(-z))
gelu = lambda z: 0.5 * z * (1 + np.tanh(np.sqrt(2 / np.pi) * (z + 0.044715 * z ** 3)))
rms = lambda x, e=EPS: x / np.sqrt(np.mean(x * x, -1, keepdims=True) + e)
LN = lambda x: rms(x - x.mean(-1, keepdims=True))
# --- modulation: rows for the eight timesteps, and for t = 0
fr = np.exp(-np.log(10000.0) * np.arange(128) / 128)
arg = 1000 * np.append(sigma, 0.0)[:, None] * fr[None]
tau = np.concatenate([np.cos(arg), np.sin(arg)], 1)
A, B = R.get("time_text_embed.timestep_embedder.linear_1.weight").T, R.get("time_text_embed.timestep_embedder.linear_2.weight").T
phi = silu(silu(tau @ A) @ B)
m = phi @ R.get("modulation.1.weight").T
u1, g1, u2, g2 = 1 + m[:, :d], np.tanh(m[:, d:2*d]), 1 + m[:, 2*d:3*d], np.tanh(m[:, 3*d:])
uo = 1 + phi @ R.get("norm_out.linear.weight").T
# --- the table of the reduced model: the first timestep is folded into the weights
f1, h1, f2, h2, fo = u1[0], g1[0], u2[0], g2[0], uo[0]
print("smallest |entry| of the folded rows", [float(f"{np.abs(x).min():.2e}") for x in (f1, h1, f2, h2, fo)], flush=True)
tab = (u1 / f1, g1 / h1, u2 / f2, g2 / h2, uo / fo)
# --- tokens: 5 text, a 2 x 2 condition image, 3 text, a 2 x 4 target image; positions as in the released code
kinds, pos, blk = [], [], []
def text(k, p): 
    for i in range(k): kinds.append(0); pos.append((p + i,) * 3); blk.append(-1)
    return p + k
def image(hh, ww, p, tar, b):
    for y in range(-(hh - hh // 2), hh // 2):
        for x in range(-(ww - ww // 2), ww // 2): kinds.append(2 if tar else 1); pos.append((p, y, x)); blk.append(b)
    return p + max(hh, ww)
p = text(5, 0); p = image(2, 2, p, False, 0); p = text(3, p); p = image(2, 4, p, True, 1)
kinds, pos, blk = np.array(kinds), np.array(pos, float), np.array(blk); n = len(kinds); tar = kinds == 2
mask = np.array([[j <= i or (blk[i] == blk[j] and blk[i] >= 0) for j in range(n)] for i in range(n)])
ang = np.concatenate([pos[:, [a]] * 10000.0 ** (-np.arange(0, k, 2) / k)[None] for a, k in enumerate((16, 56, 56))], 1)
rot = np.exp(1j * ang)
def rope(x): z = (x[..., 0::2] + 1j * x[..., 1::2]) * rot; y = np.empty_like(x); y[..., 0::2], y[..., 1::2] = z.real, z.imag; return y
sel = lambda t: np.where(tar[None, :, None], t[:8, None], t[8:, None])          # row of every token: its timestep, or t = 0
def attention(x, WQ, WK, WV, WO, gq, gk):
    sp = lambda y: y.reshape(8, n, H, dh).transpose(0, 2, 1, 3)
    q, k, v = rope(rms(sp(x @ WQ)) * gq), rope(rms(sp(x @ WK)) * gk), sp(x @ WV)
    s = np.where(mask, q @ k.transpose(0, 1, 3, 2) / np.sqrt(dh), -np.inf); s = np.exp(s - s.max(-1, keepdims=True)); s /= s.sum(-1, keepdims=True)
    return (s @ v).transpose(0, 2, 1, 3).reshape(8, n, d) @ WO
def swiglu(x, G, V, O): return (silu(x @ G) * (x @ V)) @ O
# --- embeddings
ctx = rng.standard_normal((1, (kinds == 0).sum(), d)); img = rng.standard_normal((8, (kinds > 0).sum(), 64))
E = R.get("img_in.weight").T; T1, T2, tg = R.get("txt_in.in_layer.weight").T, R.get("txt_in.out_layer.weight").T, 1 + R.get("txt_in.text_norm.weight")
fixed = 0
Er = E - E[:, -1:]; T2r = T2 - T2[:, -1:]; T1r = tg[:, None] * T1; fixed += E.shape[0] + d + d
def embed(E, T1, T2, tg):
    h = np.empty((8, n, d)); h[:, kinds > 0] = img @ E; h[:, kinds == 0] = gelu((rms(ctx) * tg) @ T1) @ T2; return h
ho, hr = embed(E, T1, T2, tg), embed(Er, T1r, T2r, np.ones(d))
t0 = time.time(); worst = 0
for l in range(32):
    k = f"transformer_blocks.{l}."; R.prefetch(k)
    WQ, WK, WV, WO = (R.get(k + f"attn.{x}.weight").T for x in ("to_q", "to_k", "to_v", "to_out.0"))
    gq, gk = R.get(k + "attn.norm_q.weight"), R.get(k + "attn.norm_k.weight")
    ho = ho + sel(g1) * attention(LN(ho) * sel(u1), WQ, WK, WV, WO, gq, gk)
    WQ, WK, WV, WO = f1[:, None] * WQ, f1[:, None] * WK, f1[:, None] * WV, WO * h1[None]
    for i in range(H):                                             # values: d_h rows become the identity
        c = slice(i * dh, (i + 1) * dh); rows = np.sort(sl.qr(WV[:, c].T, mode="r", pivoting=True)[1][:dh]); Bi = WV[rows, c].copy()
        WV[:, c] = np.linalg.solve(Bi.T, WV[:, c].T).T; WV[rows, c] = np.eye(dh); WO[c] = Bi @ WO[c]; worst = max(worst, np.linalg.cond(Bi)); fixed += dh * dh
    a = gq[0::2].copy(); gq, gk = gq / np.repeat(a, 2), gk * np.repeat(a, 2); fixed += dh // 2     # gains: one per plane becomes 1
    hr = hr + sel(tab[1]) * attention(LN(hr) * sel(tab[0]), WQ, WK, WV, WO, gq, gk); del WQ, WK, WV, WO
    G, V, O = R.get(k + "img_mlp.gate_layer.weight").T, R.get(k + "img_mlp.proj.weight").T, R.get(k + "img_mlp.out.weight").T
    ho = ho + sel(g2) * swiglu(LN(ho) * sel(u2), G, V, O)
    G, V, O = f2[:, None] * G, f2[:, None] * V, O * h2[None]
    r = np.argmax(np.abs(V), 0); a = V[r, np.arange(V.shape[1])].copy(); V /= a; O *= a[:, None]; V[r, np.arange(V.shape[1])] = 1; fixed += V.shape[1]
    hr = hr + sel(tab[3]) * swiglu(LN(hr) * sel(tab[2]), G, V, O); del G, V, O
    c = lambda x: x - x.mean(-1, keepdims=True)
    print(f"block {l:2d}  centred states differ by {np.abs(c(ho)-c(hr)).max()/np.abs(c(ho)).max():.1e}   {time.time()-t0:.0f} s  {R.bytes/1e9:.1f} GB", flush=True)
D = R.get("proj_out.weight").T
yo = (LN(ho[:, tar]) * uo[:8, None]) @ D; yr = (LN(hr[:, tar]) * tab[4][:8, None]) @ (fo[:, None] * D)
err = [float(np.abs(a - b).max() / np.abs(a).max()) for a, b in zip(yo, yr)]
print("relative difference of the outputs, by timestep", [f"{e:.1e}" for e in err]); print("fixed entries", fixed, "largest condition number of a block", f"{worst:.1f}")
P = sum(int(np.prod(v["shape"])) for v in idx.values()); path = A.size + B.size + 5 * d * d
print("parameters", P, "time pathway", path, "table kept", 7 * 5 * d + 4 * d, "of", 8 * 5 * d + 4 * d)
