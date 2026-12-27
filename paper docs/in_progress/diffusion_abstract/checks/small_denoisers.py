"""Small denoisers with and without skip connections, at the same number of parameters (Appendix E).

Images of 8 x 8 pixels (MNIST, padded to 32 x 32 and averaged over 4 x 4 pixels), 16 tokens of 2 x 2, flow matching: x_t = (1 - t) x + t z with noise z, target z - x. Pre-RMSNorm
transformers of three blocks (attention with two heads, GELU layer), width 16, 8432 parameters. The timestep enters
  mod    by a scale and a gate for each kind of layer, shared by the blocks, and a scale of the readout, as in Qwen-Image-2.1, or
  token  as one more token, with wider GELU layers for the same number of parameters.
A skipless network starts with the layers close to isometries and with tokens that attend mostly to themselves. Its skips are multiplied by
a number that falls from 1 to 0 in the first 30 percent of the steps, and it is evaluated without them. The optimizer is Muon for the
matrices of the layers, B and M, and Adam for the others.

Usage: python small_denoisers.py data TRAIN.parquet TEST.parquet     MNIST from huggingface.co/datasets/ylecun/mnist, writes mnist8.npz
       python small_denoisers.py train                                 writes output/small_denoisers.json
       python small_denoisers.py rank                                  the rank of the Jacobian of the four networks at random weights"""
import argparse, io, json, math, sys, time
import numpy as np, jax, jax.numpy as jnp
ap = argparse.ArgumentParser(); ap.add_argument("what"); ap.add_argument("files", nargs="*"); ap.add_argument("--steps", type=int, default=12000); ap.add_argument("--seeds", type=int, default=4)
ap.add_argument("--opt", default="muon"); ap.add_argument("--lr", type=float, default=4e-3); ap.add_argument("--mlr", type=float, default=0.04); ap.add_argument("--plain", action="store_true", help="the usual start for the skipless networks as well")
ap.add_argument("--configs", default="mod-skip,mod-none,token-skip,token-none"); ap.add_argument("--out", default="output/small_denoisers.json"); a = ap.parse_args()
if a.what == "rank": jax.config.update("jax_enable_x64", True)
d, B, H, F, BATCH, ANNEAL = 16, 3, 2, 8, 256, 0.3; dh = d // H; w = jnp.asarray(2.0 ** np.arange(F) * 0.5)
tau = lambda t: jnp.concatenate([jnp.cos(w * t[:, None]), jnp.sin(w * t[:, None])], -1)
tokens = lambda x: x.reshape(-1, 4, 2, 4, 2).transpose(0, 1, 3, 2, 4).reshape(-1, 16, 4)


def data(train, test):
    import pyarrow.parquet as pq
    from PIL import Image
    def load(f):
        x = np.stack([np.asarray(Image.open(io.BytesIO(r["bytes"]))) for r in pq.read_table(f)["image"].to_pylist()]).astype(np.float32) / 255
        return np.pad(x, ((0, 0), (2, 2), (2, 2))).reshape(-1, 8, 4, 8, 4).mean((2, 4))
    x, y = load(train), load(test); m, s = x.mean(), x.std(); np.savez("mnist8.npz", train=(x - m) / s, test=(y - m) / s)


def shapes(kind):
    K = 5 * d; m = 2 * d if kind == "mod" else 2 * d + (K * d + K) // (B * 2 * d)
    s = dict(E=(4, d), pos=(16 + (kind == "token"), d), A=(2 * F, d), a=(d,), B=(d, d), b=(d,), D=(d, 4))
    if kind == "mod": s |= dict(M=(d, K), m=(K,))
    for l in range(B): s |= {f"q{l}": (d, d), f"k{l}": (d, d), f"v{l}": (d, d), f"o{l}": (d, d), f"g{l}": (d, m), f"w{l}": (m, d)}
    return s


def init(key, kind, isometric=False):
    p = {}
    for i, (n, sh) in enumerate(shapes(kind).items()):
        k = jax.random.fold_in(key, i); p[n] = jnp.zeros(sh) if len(sh) == 1 else jax.random.normal(k, sh) / math.sqrt(sh[0]) * (0.5 if n[0] in "ow" else 1.0)
        if n == "pos": p[n] = jax.random.normal(k, sh) * 0.5
        if n == "M": p[n] = 0.1 * p[n]
    if isometric:
        orth = lambda k: jnp.linalg.qr(jax.random.normal(k, (d, d)))[0]
        for l in range(B):
            k = [jax.random.fold_in(key, 1000 + 10 * l + j) for j in range(4)]; p[f"q{l}"] = p[f"k{l}"] = 2 * orth(k[0]); p[f"v{l}"] = orth(k[1]); p[f"o{l}"] = orth(k[2])
            R = orth(k[3]); G = jnp.concatenate([R, -R], 1); p[f"g{l}"] = p[f"g{l}"].at[:, :2 * d].set(G); p[f"w{l}"] = (0.1 * p[f"w{l}"]).at[:2 * d].set(G.T)
    return p


N = lambda h: h * jax.lax.rsqrt((h * h).mean(-1, keepdims=True) + 1e-6)


def net(p, x, t, skip, kind):
    """skip is the number in front of the skips"""
    f = jax.nn.silu(jax.nn.silu(tau(t) @ p["A"] + p["a"]) @ p["B"] + p["b"]); h = x @ p["E"]
    if kind == "mod": s, g, s2, g2, so = (y[:, None] for y in jnp.split(1 + f @ p["M"] + p["m"], 5, -1))
    else: s = g = s2 = g2 = so = 1.0; h = jnp.concatenate([h, f[:, None]], 1)
    h = h + p["pos"]; b, n, _ = h.shape
    for l in range(B):
        r = N(h) * s; q, k, v = ((r @ p[c + str(l)]).reshape(b, n, H, dh) for c in "qkv")
        P = jax.nn.softmax(jnp.einsum("bihd,bjhd->bhij", q, k) / math.sqrt(dh), -1); h = skip * h + (jnp.einsum("bhij,bjhd->bihd", P, v).reshape(b, n, d) @ p[f"o{l}"]) * g
        h = skip * h + (jax.nn.gelu((N(h) * s2) @ p[f"g{l}"]) @ p[f"w{l}"]) * g2
    return ((N(h) * so) @ p["D"])[:, :16]


def loss(p, x0, t, z, skip, kind):
    u = t[:, None, None]; return jnp.mean((net(p, (1 - u) * x0 + u * z, t, skip, kind) - (z - x0)) ** 2)


def update(n, q, g, m, v, i, lr):
    adam = q - lr * a.lr * (m / (1 - 0.9 ** (i + 1))) / (jnp.sqrt(v / (1 - 0.999 ** (i + 1))) + 1e-8)
    if a.opt == "adam" or q.ndim == 1 or n in ("E", "pos", "A", "D"): return adam
    t = q.shape[0] > q.shape[1]; x = 0.9 * m + 0.1 * g; x = x.T if t else x; x = x / (jnp.linalg.norm(x) + 1e-12)
    for j in range(8): S = x @ x.T; x = 1.5 * x - 0.5 * S @ x if j >= 5 else 3.4445 * x - 4.7750 * S @ x + 2.0315 * S @ (S @ x)      # the orthogonal factor of x
    return q - lr * a.mlr * (x.T if t else x)


def train(kind, skips, seeds, tr, te):
    keys = jnp.stack([jax.random.PRNGKey(s) for s in seeds]); p = jax.vmap(lambda k: init(k, kind, not skips and not a.plain))(keys); mo = jax.tree.map(jnp.zeros_like, p); ve = jax.tree.map(jnp.zeros_like, p)
    def one(p, mo, ve, key, i):
        k1, k2, k3 = jax.random.split(jax.random.fold_in(key, 10 ** 6 + i), 3); x0 = tr[jax.random.randint(k1, (BATCH,), 0, len(tr))]
        t = (jnp.arange(BATCH) + jax.random.uniform(k2, (BATCH,))) / BATCH; skip = 1.0 if skips else jnp.clip(1 - i / (ANNEAL * a.steps), 0, 1)
        v, g = jax.value_and_grad(loss)(p, x0, t, jax.random.normal(k3, x0.shape), skip, kind)
        c = jnp.minimum(1, 1 / jnp.sqrt(sum((y * y).sum() for y in jax.tree.leaves(g)))); g = jax.tree.map(lambda y: c * y, g); lr = jnp.minimum(1, (i + 1) / 200) * 0.5 * (1 + jnp.cos(jnp.pi * i / a.steps)) + 1e-6 / a.lr
        mo = jax.tree.map(lambda m, y: 0.9 * m + 0.1 * y, mo, g); ve = jax.tree.map(lambda m, y: 0.999 * m + 0.001 * y * y, ve, g)
        return {n: update(n, p[n], g[n], mo[n], ve[n], i, lr) for n in p}, mo, ve, v
    @jax.jit
    def many(s, i0):
        def f(c, i): p, mo, ve, v = jax.vmap(one, (0, 0, 0, 0, None))(*c, keys, i); return (p, mo, ve), v
        return jax.lax.scan(f, s, i0 + jnp.arange(500))
    z = jax.random.normal(jax.random.PRNGKey(123), te.shape); t = (jnp.arange(len(te)) + 0.5) / len(te); x = te[jax.random.permutation(jax.random.PRNGKey(7), len(te))]
    ev = jax.jit(jax.vmap(lambda p, x: loss(p, x, t, z, 1.0 if skips else 0.0, kind), (0, None))); s = (p, mo, ve); hist = []; t0 = time.time()
    for i in range(0, a.steps, 500): s, v = many(s, i); hist.append([i + 500] + [round(float(y), 5) for y in v[-200:].mean(0)])
    r = dict(kind=kind, skips=skips, seeds=list(seeds), parameters=int(sum(np.prod(y) for y in shapes(kind).values())), test=[round(float(y), 5) for y in ev(s[0], x)], train=[round(float(y), 5) for y in ev(s[0], tr[:len(te)])],
             optimizer=a.opt, isometric_start=not skips and not a.plain, steps=a.steps, history=hist)
    print(kind, "skips" if skips else "no skips", r["parameters"], "test", r["test"], "train", r["train"], f"{time.time() - t0:.0f} s", flush=True); return r


def rank(kind, skips):
    """Rank of the Jacobian of the outputs in all parameters, after its columns are scaled to norm one. The timesteps are drawn from [0, 20]: the outputs
    are analytic in t, so the functional dimension is that on [0, 1], and the singular values of the pathway stand clear of the rounding errors."""
    from jax.flatten_util import ravel_pytree
    v, back = ravel_pytree(init(jax.random.PRNGKey(0), kind)); P = len(v); v = v + 0.3 * jax.random.normal(jax.random.PRNGKey(5), v.shape); n = int(1.15 * P / 64) + 1
    x = jax.random.normal(jax.random.PRNGKey(1), (n, 16, 4)); t = 20 * jax.random.uniform(jax.random.PRNGKey(2), (n,)); f = lambda v, x, t: net(back(v), x[None], t[None], float(skips), kind).reshape(-1)
    J = np.asarray(jax.lax.map(lambda i: jax.jacrev(f)(v, x[i], t[i]), jnp.arange(n))).reshape(-1, P); s = np.linalg.svd(J / np.linalg.norm(J, axis=0), compute_uv=False); s /= s[0]
    L = 2 * B; r = P - B * H * 2 * dh * dh - (5 * d if kind == "mod" else (0 if skips else L) * d * (d - 1) // 2)      # the SiLU writes the token of t, which fixes the basis of the first hidden state
    print(f"{kind}, {'with' if skips else 'without'} skips: {P} parameters, count {r}, rank {int((s > 1e-13).sum())}, singular values {s[r - 1]:.1e} {s[r]:.1e}", flush=True)


if __name__ == "__main__":
    todo = [(c.split("-")[0], c.endswith("skip")) for c in a.configs.split(",")]
    if a.what == "data": data(*a.files)
    if a.what == "rank": [rank(*c) for c in todo]
    if a.what == "train":
        Z = np.load("mnist8.npz"); tr, te = jnp.asarray(tokens(Z["train"])), jnp.asarray(tokens(Z["test"])); json.dump([train(*c, range(a.seeds), tr, te) for c in todo], open(a.out, "w"))
