"""How far the trained modulations are from proportional, and how well a rotation can be absorbed (Appendix E).

If the scales s(t_1), ..., s(t_S) of a layer are proportional, every rotation passes the layer. The number e of a scale or a gate is the
relative distance, in the Frobenius norm, of the matrix with the rows s(t_1), ..., s(t_S) from the nearest matrix of rank one.
For Qwen-Image-2.1-Turbo the script also takes the trained matrices W that read and write, and computes the smallest relative error
with which [s'_j] W' can approximate Q^T [s_j] W at all timesteps, over all scales s'_j and all matrices W', for 48 columns of a
Hadamard matrix Q and of a random orthogonal matrix Q; and, for comparison, the relative error of W rounded to 8 and to 4 bits.
Usage: python proportional.py        reads 2.7 GB over HTTP, seven minutes on two cores"""
import numpy as np
from scipy.linalg import hadamard
from weights import Remote, headers

silu = lambda z: z / (1 + np.exp(-z))
freq = np.exp(-np.log(10000.0) * np.arange(128) / 128)
tau = lambda t: np.concatenate([np.cos(1000 * t[:, None] * freq), np.sin(1000 * t[:, None] * freq)], 1)
turbo = np.array([1.0, .978453, .95418, .926626, .89508, .845148, .704534, .414568])       # the timesteps of the release
fifty = np.arange(50, 0, -1) / 50


def far(U):
    w = np.linalg.eigvalsh(U @ U.T); return np.sqrt(max(0.0, 1 - w[-1] / w.sum()))


def lin(R, k, bias=True):
    s = R.t[k + ".weight"]["shape"]; return R.get(k + ".weight").reshape(s[0], -1).T, R.get(k + ".bias") if bias else 0.0


def qwen21(R, t, d=4096):
    A, B, M, M5 = (lin(R, k, False)[0] for k in ("time_text_embed.timestep_embedder.linear_1", "time_text_embed.timestep_embedder.linear_2", "modulation.1", "norm_out.linear"))
    phi = silu(silu(tau(t) @ A) @ B); m = phi @ M
    return {"scale, attention": 1 + m[:, :d], "gate, attention": np.tanh(m[:, d:2 * d]), "scale, MLP": 1 + m[:, 2 * d:3 * d], "gate, MLP": np.tanh(m[:, 3 * d:]), "scale, readout": 1 + phi @ M5}


def missed(S, W, Q):
    """the k-th rows of the matrices Q^T [s_j] W are the rows of S [q_k] W, those of [s'_j] W' form a matrix of rank one"""
    top = tot = 0.0
    for q in Q:
        X = (S * q) @ W; w = np.linalg.eigvalsh(X @ X.T); top += w[-1]; tot += w.sum()
    return np.sqrt(1 - top / tot)


def rounded(W, bits):
    """symmetric uniform rounding with one step size for every column"""
    m = np.abs(W).max(0); n = 2 ** (bits - 1) - 1; return np.linalg.norm(np.round(W / m * n) * m / n - W) / np.linalg.norm(W)


line = lambda v: "  ".join(f"{k} {x:.3f}" for k, x in v.items())
T = Remote(headers("Qwen/Qwen-Image-2.1-Turbo", 2), "Qwen/Qwen-Image-2.1-Turbo"); S = qwen21(T, turbo)
print("Qwen-Image-2.1-Turbo, its 8 timesteps:   e =", line({k: far(u) for k, u in S.items()}))
R = Remote(headers("Qwen/Qwen-Image-2.1", 2), "Qwen/Qwen-Image-2.1")
print("Qwen-Image-2.1, 50 equidistant timesteps: e =", line({k: far(u) for k, u in qwen21(R, fifty).items()}), flush=True)

R = Remote(headers("Wan-AI/Wan2.2-TI2V-5B-Diffusers", 5), "Wan-AI/Wan2.2-TI2V-5B-Diffusers"); d = 3072
(A, a), (B, b), (M, m) = (lin(R, "condition_embedder." + k) for k in ("time_embedder.linear_1", "time_embedder.linear_2", "time_proj"))
e = silu(tau(fifty) @ A + a) @ B + b; mod = (silu(e) @ M + m).reshape(50, 6, d); rows = (("scale, attention", 1, 1), ("gate, attention", 2, 0), ("scale, MLP", 4, 1), ("gate, MLP", 5, 0))
E = np.array([[far(c + z[i] + mod[:, i]) for _, i, c in rows] for z in (R.get(f"blocks.{l}.scale_shift_table")[0] for l in range(30))])
print("Wan2.2-TI2V-5B, 50 equidistant timesteps, smallest, median and largest e of the 30 blocks:")
for k, v in zip(rows, E.T): print(f"    {k[0]:18s}{v.min():.3f}  {np.median(v):.3f}  {v.max():.3f}")
print(f"    scale, readout    {far(1 + R.get('scale_shift_table')[0][1] + e):.3f}", flush=True)

R = Remote(headers("Qwen/Qwen-Image", 9), "Qwen/Qwen-Image")
(A, a), (B, b) = (lin(R, "time_text_embed.timestep_embedder." + k) for k in ("linear_1", "linear_2")); phi = silu(silu(tau(fifty) @ A + a) @ B + b)
print("Qwen-Image, 50 equidistant timesteps, e in the first, the middle and the last block:")
for l in (0, 30, 59):
    for st in ("img", "txt"):
        M, m = lin(R, f"transformer_blocks.{l}.{st}_mod.1"); u = (phi @ M + m).reshape(50, 6, d)
        print(f"    block {l + 1:2d}, {'image' if st == 'img' else 'text '} stream:  ", line({k: far(c + u[:, i]) for k, i, c in rows}), flush=True)

rng = np.random.default_rng(0); d = 4096; print("Qwen-Image-2.1-Turbo with its trained matrices, smallest relative error of a rotation that is absorbed, and error of rounding:")
rot = {"Hadamard": hadamard(d)[rng.choice(d, 48, replace=False)] / np.sqrt(d), "random": np.linalg.qr(rng.standard_normal((d, 48)))[0].T}
for l in (0, 15, 31):
    k = f"transformer_blocks.{l}."; T.prefetch(k); g = lambda n: T.get(k + n + ".weight")
    W = {"scale, attention": np.concatenate([g("attn.to_q").T, g("attn.to_k").T, g("attn.to_v").T], 1), "gate, attention": g("attn.to_out.0"),
         "scale, MLP": np.concatenate([g("img_mlp.gate_layer").T, g("img_mlp.proj").T], 1), "gate, MLP": g("img_mlp.out")}
    for n, w in W.items():
        r = w if "scale" in n else w.T; print(f"    block {l + 1:2d}, {n:18s}", line({q: missed(S[n], w, Q) for q, Q in rot.items()}), f"  8 bits {rounded(r, 8):.3f}  4 bits {rounded(r, 4):.3f}", flush=True)
