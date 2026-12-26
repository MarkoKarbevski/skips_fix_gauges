"""The hypotheses of Theorem 1 and Proposition 7 in the released Qwen-Image-2.1-Turbo.

Computes the five rows of the modulation at the eight timesteps of the release and at t = 0. Theorem 1: are the ratios of the
scales (gates) at two timesteps pairwise different? Proposition 7: are any three of the vectors (s_1i, s_2i, s_3i) linearly
independent at three timesteps?   Usage: python ratios.py"""
import itertools
import numpy as np
from weights import Remote, headers

R = Remote(headers("Qwen/Qwen-Image-2.1-Turbo", 2), "Qwen/Qwen-Image-2.1-Turbo"); d = 4096
sigma = np.array([1.0, .978453, .95418, .926626, .89508, .845148, .704534, .414568, 0.0])
silu = lambda z: z / (1 + np.exp(-z))
arg = 1000 * sigma[:, None] * np.exp(-np.log(10000.0) * np.arange(128) / 128)[None]
z = silu(np.concatenate([np.cos(arg), np.sin(arg)], 1) @ R.get("time_text_embed.timestep_embedder.linear_1.weight").T)
phi = silu(z @ R.get("time_text_embed.timestep_embedder.linear_2.weight").T)
m = phi @ R.get("modulation.1.weight").T
rows = {"scale of the attention layers": 1 + m[:, :d], "gate of the attention layers": np.tanh(m[:, d:2 * d]), "scale of the MLP layers": 1 + m[:, 2 * d:3 * d],
        "gate of the MLP layers": np.tanh(m[:, 3 * d:]), "scale of the readout": 1 + phi @ R.get("norm_out.linear.weight").T}
for k, u in rows.items():
    gaps = [np.diff(np.sort(np.abs(u[b] / u[a]))).min() for a, b in itertools.combinations(range(9), 2)]
    print(f"{k:32s} smallest entry {np.abs(u).min():.1e}, smallest difference of the absolute values of two ratios, over the 36 pairs of timesteps, {min(gaps):.1e}")

X = np.stack([rows["scale of the attention layers"][t] for t in (0, 4, 7)], 1); X /= np.linalg.norm(X, axis=1, keepdims=True); gap = np.pi
for a in X:                                             # angles, modulo pi, of the planes that a spans with the other vectors
    p = np.cross(a, np.eye(3)[np.argmin(np.abs(a))]); p /= np.linalg.norm(p); q = np.cross(a, p); c, s = X @ p, X @ q
    other = np.hypot(c, s) > 1e-14; th = np.sort(np.mod(np.arctan2(s[other], c[other]), np.pi)); assert len(th) == d - 1
    gap = min(gap, np.diff(th).min(), th[0] + np.pi - th[-1])
print(f"scale of the attention layers, first, fifth and eighth timestep: smallest angle between two planes that share a vector {gap:.1e}")
