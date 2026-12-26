"""Exact reduction of the released Wan2.2-TI2V-5B transformer, block by block, in double precision (Appendices C and E).

Usage: python released_wan22_5b.py        reads 20 GB over HTTP, needs about 6 GB of memory, a quarter of an hour on two cores
The output of the run of 26 December 2026 is output/released_wan22_5b.txt."""
import time
import numpy as np, scipy.linalg as sl
from weights import Remote, headers
rng = np.random.default_rng(0)
idx = headers("Wan-AI/Wan2.2-TI2V-5B-Diffusers", 5); R = Remote(idx, "Wan-AI/Wan2.2-TI2V-5B-Diffusers")
d, H, dh, EPS, L, din = 3072, 24, 128, 1e-6, 30, 192
silu = lambda z: z / (1 + np.exp(-z))
gelu = lambda z: 0.5 * z * (1 + np.tanh(np.sqrt(2 / np.pi) * (z + 0.044715 * z ** 3)))
rms = lambda x: x / np.sqrt(np.mean(x * x, -1, keepdims=True) + EPS)
LN = lambda x: rms(x - x.mean(-1, keepdims=True))
lin = lambda k: (R.get(k + ".weight").reshape(idx[k + ".weight"]["shape"][0], -1).T, R.get(k + ".bias"))
# --- timesteps of the test, and what the timestep pathway computes at them
ts = np.array([999.0, 875.0, 700.0, 500.0, 250.0, 40.0]); S = len(ts)
arg = ts[:, None] * np.exp(-np.log(10000.0) * np.arange(128) / 128)[None]; tau = np.concatenate([np.cos(arg), np.sin(arg)], 1)
(A, a), (B, b), (M, m) = (lin("condition_embedder." + k) for k in ("time_embedder.linear_1", "time_embedder.linear_2", "time_proj"))
e = silu(tau @ A + a) @ B + b; e0 = (silu(e) @ M + m).reshape(S, 6, d); nob = (silu(e) @ M).reshape(S, 6, d); mb = m.reshape(6, d)
# --- a small video: 2 x 2 x 3 patches, 6 text tokens and 2 padding tokens
grid = np.array([(f, y, x) for f in range(2) for y in range(2) for x in range(3)], float); n = len(grid)
rot = np.exp(1j * np.concatenate([grid[:, [i]] * 10000.0 ** (-np.arange(0, k, 2) / k)[None] for i, k in enumerate((44, 42, 42))], 1))
def rope(x): z = (x[..., 0::2] + 1j * x[..., 1::2]) * rot; y = np.empty_like(x); y[..., 0::2], y[..., 1::2] = z.real, z.imag; return y
sp = lambda y: y.reshape(y.shape[0], y.shape[1], H, dh).transpose(0, 2, 1, 3)
def attention(x, c, w, rotary):
    q, k, v = rms(x @ w["Q"] + w["bq"]) * w["gq"], rms(c @ w["K"] + w["bk"]) * w["gk"], c @ w["V"] + w["bv"]
    q, k, v = sp(q), sp(k), sp(v)
    if rotary: q, k = rope(q), rope(k)
    s = q @ k.transpose(0, 1, 3, 2) / np.sqrt(dh); s = np.exp(s - s.max(-1, keepdims=True)); s /= s.sum(-1, keepdims=True)
    return (s @ v).transpose(0, 2, 1, 3).reshape(S, n, d) @ w["O"] + w["bo"]
vid = rng.standard_normal((S, n, din)); txt = rng.standard_normal((1, 8, 4096)); txt[:, 6:] = 0
(E, eb), (T1, t1), (T2, t2), (D, db) = lin("patch_embedding"), lin("condition_embedder.text_embedder.linear_1"), lin("condition_embedder.text_embedder.linear_2"), lin("proj_out")
mh = R.get("scale_shift_table")[0]; g = gelu(txt @ T1 + t1); ctx, ctxr = np.repeat(g @ T2 + t2, S, 0), np.repeat(g, S, 0)      # reduced: T2 becomes the identity
ho = vid @ E + eb; hr = vid @ (E - E[:, -1:]) + (eb - eb[-1]); fixed = d * d + d + din + 1; worst = 0; t0 = time.time()
lam = None
def head_values(w):
    global fixed, worst
    w["bo"] = w["bo"] + w["bv"] @ w["O"]; w["bv"] = 0 * w["bv"]; fixed += d
    for i in range(H):
        c = slice(i * dh, (i + 1) * dh); rows = np.sort(sl.qr(w["V"][:, c].T, mode="r", pivoting=True)[1][:dh]); Bi = w["V"][rows, c].copy()
        w["V"][:, c] = np.linalg.solve(Bi.T, w["V"][:, c].T).T; w["V"][rows, c] = np.eye(dh); w["O"][c] = Bi @ w["O"][c]; worst = max(worst, np.linalg.cond(Bi)); fixed += dh * dh
def load(k):
    w = {}
    for x, y in (("Q", "to_q"), ("K", "to_k"), ("V", "to_v"), ("O", "to_out.0")): w[x], w["b" + x.lower()] = lin(k + "." + y)
    w["gq"], w["gk"] = R.get(k + ".norm_q.weight"), R.get(k + ".norm_k.weight"); return w
for l in range(L):
    k = f"blocks.{l}."; R.prefetch(k); z = R.get(k + "scale_shift_table")[0]; r = (z[None] + e0)[:, :, None]                     # S x 6 x 1 x d
    zr = z + mb; fixed += 0 if l else 6 * d                                       # the bias of the projection moves into the offsets of the blocks
    if lam is None: lam = np.stack([1 / (1 + zr[1]), 1 / zr[2], 1 / (1 + zr[4]), 1 / zr[5]]); fixed += 4 * d; print("largest rescaling", [f"{np.abs(x).max():.1e}" for x in lam], flush=True)
    # modulation of the reduced network: scale (1 + offset + e0) lam, gate (offset + e0) lam, shift e0 lam with no offset
    us, gs, um, gm = (lam[0] * (1 + zr[1] + nob[:, 1]))[:, None], (lam[1] * (zr[2] + nob[:, 2]))[:, None], (lam[2] * (1 + zr[4] + nob[:, 4]))[:, None], (lam[3] * (zr[5] + nob[:, 5]))[:, None]
    ss, sm = (lam[0] * nob[:, 0])[:, None], (lam[2] * nob[:, 3])[:, None]; fixed += 2 * d
    w = load(k + "attn1"); x = LN(ho) * (1 + r[:, 1]) + r[:, 0]; ho = ho + r[:, 2] * attention(x, x, w, True)
    for q in "QKV": w["b" + q.lower()] = w["b" + q.lower()] + zr[0] @ w[q]; w[q] = w[q] / lam[0][:, None]
    w["O"] /= lam[1][None]; w["bo"] = w["bo"] / lam[1]; head_values(w)
    c = np.repeat(w["gq"][0::2], 2); w["gq"], w["gk"] = w["gq"] / c, w["gk"] * c; fixed += d // 2
    x = LN(hr) * us + ss; hr = hr + gs * attention(x, x, w, True)
    w = load(k + "attn2"); g3, b3 = R.get(k + "norm2.weight"), R.get(k + "norm2.bias"); ho = ho + attention(LN(ho) * g3 + b3, ctx, w, False)
    w["bq"] = w["bq"] + b3 @ w["Q"]; w["Q"] = g3[:, None] * w["Q"]; w["Q"] = w["Q"] - w["Q"][-1:]; fixed += 3 * d
    for q in "KV": w["b" + q.lower()] = w["b" + q.lower()] + t2 @ w[q]; w[q] = T2 @ w[q]
    head_values(w); w["O"] = w["O"] - w["O"][:, -1:]; w["bo"] = w["bo"] - w["bo"][-1]; fixed += d + 1
    w["gk"], w["gq"] = w["gk"] * w["gq"], np.ones(d); fixed += d
    hr = hr + attention(LN(hr), ctxr, w, False); del w
    (G, gb), (O, ob) = lin(k + "ffn.net.0.proj"), lin(k + "ffn.net.2")
    ho = ho + r[:, 5] * (gelu((LN(ho) * (1 + r[:, 4]) + r[:, 3]) @ G + gb) @ O + ob)
    gb = gb + zr[3] @ G; G /= lam[2][:, None]; O /= lam[3][None]; ob = ob / lam[3]
    hr = hr + gm * (gelu((LN(hr) * um + sm) @ G + gb) @ O + ob); del G, O
    c = lambda x: x - x.mean(-1, keepdims=True)
    print(f"block {l:2d}  centred states differ by {np.abs(c(ho)-c(hr)).max()/np.abs(c(ho)).max():.1e}   {time.time()-t0:.0f} s  {R.bytes/1e9:.1f} GB", flush=True)
yo = (LN(ho) * (1 + mh[1] + e[:, None]) + mh[0] + e[:, None]) @ D + db; yr = (LN(hr) * (1 + mh[1] + e[:, None]) + e[:, None]) @ D + (db + mh[0] @ D); fixed += d
err = [float(np.abs(p - q).max() / np.abs(p).max()) for p, q in zip(yo, yr)]
print("relative difference of the outputs, by timestep", [f"{x:.1e}" for x in err]); print("fixed entries", fixed, "largest condition number of a block", f"{worst:.1f}")
