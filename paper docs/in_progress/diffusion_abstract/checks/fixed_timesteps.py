"""Redundant parameters at S fixed timesteps, with and without skips (Tables 4 and 5, Appendices D and E).

    python fixed_timesteps.py counts                          the counts at the released sizes, from output/counts.txt
    python fixed_timesteps.py general qwen21 qwen wan states  ranks of small networks against the counts, about an hour on two cores

The weights of the timestep pathway count as parameters. With at most as many timesteps as the pathway is wide, its outputs can take any
values (Theorem 4 (ii)). So a network with the pathway has as many redundant parameters as the network with a table of the modulation, plus
the weights of the pathway, minus the entries of the table. qwen21, qwen and wan give the redundant parameters of the network with a table.
d: width of the hidden states, dh: of a head, m: hidden units, din, dout, dctx: widths of images, outputs and texts, B: number of blocks."""
import re, sys, time
import numpy as np

sym = lambda n: n * (n + 1) // 2 if n > 0 else 0                    # dimension of the symmetric n x n matrices
pos = lambda x: max(0, x)


def qwen21(d, dh, m, din, dout, dctx, B, S, skip):
    """at least two blocks; S timesteps of the target image and t = 0, so the table has S + 1 rows. Without skips up to din + 1 are missing."""
    r = B * (d * dh + dh // 2 + m) + dctx + d + din + 6 * d          # Theorem 5, the 5 d rescalings, and the scale of the readout at t = 0
    if S == 1: r += 3 * m + 2 * d + dout                             # the last block then meets one timestep: means of its queries, MLP layer, outputs and D
    if not skip:
        if S == 1: r += 2 * sym(d - 2)                               # the last two hidden states have a change of basis of their own
        N = (S + 1) * din                                            # directions in which the image tokens reach the first hidden state
        if N <= d: r += sym(d - N - 1) + pos(din * d - sym(S + 1) * sym(din) - N + 1)
    return r


def qwen(d, dh, m, din, dout, dctx, B, S, skip):
    e = din + 1; basis = sym(d - 2); first = e < d - 1               # the image embedding and its bias; a change of basis that fixes the ones
    r = B * (d * dh + d + dh // 2) + 2 * dctx + din + 2 + 2 * d * d + 2 * d + dh + 2 * d * m + m + d      # heads, embeddings, unused text layers
    if S == 1:                                                       # the modulation folds into the weights, and means are redundant everywhere
        r += (12 * B + 2) * d + (2 * B - 1) * (4 * d + 2 * m + 2) + 2 * d + dout + 2 * basis + (3 * d + 1) * pos(d - e - 1)
        if not skip: r += (4 * B - 2) * basis if not first else (4 * B - 3) * basis + e * d - sym(e) + 1 - 2 * e - (d - e - 1) + e
        return r
    r += (12 * B + 2) * d + (S - 1) * (pos(d - dout) + 4 * d)        # rescalings, constants of the shifts, last shift, unused modulation
    r += 2 * d * pos(d + 1 - S * (e + 1))                            # the image tokens reach a part of the first query, key and value matrices
    return r + (d * pos(d - 1 - S * din) if skip else pos(d * max(2, d + e + S - S * e) - e - sym(e) + 1 - d))


def wan(d, dh, m, din, dout, dctx, B, S, skip):
    """at least two blocks. The terms that grow like d^2; smaller ones are left out on lists where the first layer reads a part of its input"""
    e = din + 1; basis = sym(d - 2); H = d // dh; low = e < dh; k = H * e + 1 if low else d - 1           # rank of the first output at one timestep
    r = 2 * B * d * dh + 5 * B * d + B * d // 2 + d * d + d + e                                           # heads, value biases, gains, cross-attention norm, text
    if S == 1:
        r += (6 * B + 9) * d + B * (6 * d + 2 * m + 3) + dout + basis + (3 * d + 1) * pos(d - e - 1)
        if low: r += H * (dh - e) * (d - dh) + d * pos(d - 1 - din - k)
        if not skip:
            r += (3 * B - 2) * basis + (basis if e >= d - 1 else e * d - sym(e) + 2 - d)
            r += d * d - sym(k) + 1 - d - k - d * pos(d - 1 - din - k) if low else basis
        return r
    r += B * (2 * d + 1) + 2 * d * B + 13 * d + 2 * d * pos(d + 1 - S * (e + 1)) + H * pos(dh - S * e) * (d - dh)
    if skip: return r + d * pos(d + 2 - S * (e + 1)) + (d * pos(d - 1 - din - S * k) if low else 0)
    r += pos(d * (d + 2 + e - S * (e + 1)) - e - sym(e) + 1)
    return r + (pos((d - 1) ** 2 - min(S * (sym(k) - 1), sym(d - 1)) - H * pos(S * e - dh) * (d - dh)) if low else 0)


SIZES = {"Qwen-Image-2.1": (qwen21, dict(d=4096, dh=128, m=12288, din=64, dout=64, dctx=4096, B=32), 1), "Qwen-Image": (qwen, dict(d=3072, dh=128, m=12288, din=64, dout=64, dctx=3584, B=60), 0),
         "Wan2.2-T2V-A14B, first network": (wan, dict(d=5120, dh=128, m=13824, din=64, dout=64, dctx=4096, B=40), 0), "Wan2.2-TI2V-5B": (wan, dict(d=3072, dh=128, m=14336, din=192, dout=192, dctx=4096, B=30), 0)}


def counts():
    text = open("output/counts.txt").read()
    for name, (f, size, zero) in SIZES.items():
        n = lambda p: int(re.search(re.escape(name) + r": .*?" + p, text, re.S).group(1).replace(",", "")); P, every, path, K = n(r"([\d,]+) parameters"), n(r"([\d,]+) redundant"), n(r"pathway: ([\d,]+) weights"), n(r"([\d,]+) numbers per timestep")
        red = lambda S, skip: path - (S + zero) * K + f(**size, S=S, skip=skip); same = next((S for S in range(2, size["d"]) if red(S, True) == red(S, False)), None)
        print(f"{name}: {P:,} parameters, {path:,} of them in the timestep pathway")
        for S in (1, 2, 4, 8, 14, 26, 50, 1000): a, b = red(S, True), red(S, False); print(f"    {S:5d} timesteps: with skips {a:>13,} ({100 * a / P:5.2f} percent), without {b:>13,} ({100 * b / P:5.2f} percent), difference {b - a:,}")
        print(f"    all timesteps, with skips {every:>13,}\n    " + (f"the two columns agree from {same} timesteps on" if same else f"the difference stays {red(1000, False) - red(1000, True)} from {next(S for S in range(2, 999) if red(S, False) - red(S, True) == red(1000, False) - red(1000, True))} timesteps on") + "\n")


PL = ((0, 1.0), (1, 0.7), (2, 1.3)); tally = {}


def frames(c):
    """a video of four tokens that differ by one step on one axis"""
    return np.array([(0, 0, 0)] * c.ntxt + [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)], float)


def redundant(M, f, shapes, c, seed=0, over=1.4):
    s = shapes(c); P = M.size(s); rng = np.random.default_rng(seed); v = M.draw(s, rng, c); tokens = c.ntar + (c.ntxt + c.ncond if c.out == "all" else 0)
    J = M.jacobian(lambda v, i: f(v, i, c, s), v, M.inputs(c, rng, max(int(over * P / (tokens * c.dout)) + 1, 4 * c.S)), 32); q = M.rank_at(J, 1); return P, P - q["rank"], q["at"], q["next"]


def show(kind, label, P, got, want, at, nxt, t0):
    a = tally.setdefault(kind, []); a.append(got - want); print(f"  {label}: {P} parameters, redundant {got}, count {want}{'' if got == want else f', {got - want} more'}, singular values {at:.0e} {nxt:.0e}, {time.time() - t0:.0f} s", flush=True)


def general(M):
    """Table 4: the weights of the pathway alone, and a transformer of L = 4 layers with inputs as wide as the hidden states"""
    print("The timestep pathway: rank of the map from its weights to the table of the modulation")
    import jax, jax.numpy as jnp; from jax.flatten_util import ravel_pytree
    def table(S, K, dc, F): return S * K if S <= dc + 1 else (dc + 1) * K + min(S - dc - 1, dc + 2 * F + 2) * dc
    for dc, F, K in ((4, 2, 9), (5, 3, 8), (6, 2, 14)):
        ok = []; last = 2 * dc + 2 * F + 3
        for S in range(1, last + 3):
            r = np.random.default_rng(0); w = np.linspace(0.3, 0.3 + 0.9 * (F - 1), F) + 0.05 * r.random(F); T = np.outer(np.sort(r.uniform(0, 14, S)), w); tau = np.concatenate([np.cos(T), np.sin(T)], 1)
            v, back = ravel_pytree(dict(A=1.2 * r.normal(size=(2 * F, dc)), a=r.normal(size=dc), B=1.2 * r.normal(size=(dc, dc)), b=r.normal(size=dc), M=r.normal(size=(dc, K)), m=r.normal(size=K)))
            def g(v): q = back(v); return (jax.nn.silu(jax.nn.silu(tau @ q["A"] + q["a"]) @ q["B"] + q["b"]) @ q["M"] + q["m"]).ravel()
            J = np.asarray(jax.jacfwd(g)(v)); s = np.linalg.svd(J / np.linalg.norm(J, axis=0), compute_uv=False); ok.append(int((s > 1e-12 * s[0]).sum()) == table(S, K, dc, F))
        print(f"  d_c = {dc}, F = {F}, K = {K}, {len(v)} weights: the rank is that of Table 4 at {sum(ok)} of {len(ok)} numbers of timesteps, 1 to {last + 2}", flush=True)
    d, L, K, path, dc, F, layer = 4, 4, 36, 220, 4, 2, 32; print("A transformer with d_model = 4, L = 4, K = 36, 220 weights in the pathway, layer symmetries 32")
    for S in (*range(1, 17), 20):
        for skip in ("id", "none"):
            for seed in (0, 1):
                t0 = time.time(); c = M.cfg(d=d, H=2, dh=2, L=2, m=6, din=5, dout=5, mlp="gelu", norm="rms", qk="none", planes=(), ntxt=0, ncond=0, ntar=3, zerocond=False, gate="id", mod="own", out="all", time="mlp", pbias=True, dc=dc, nf=F, tmax=14.0, fixed=S, S=S)
                c["skip"] = skip; want = path + layer + d * (d - 1) // 2 * (1 if skip == "id" else L + 1) if S == 1 else path - table(S, K, dc, F) + K + layer
                show("general", f"{S} timesteps, {'with' if skip == 'id' else 'without'} skips, draw {seed + 1}", *(lambda q: (q[0], q[1], want, q[2], q[3]))(redundant(M, M.single, M.shapes, c, seed, 3.0)), t0)


def design(M, kind, runs):
    f, shapes, count, make, more = {"qwen21": (M.single, M.shapes, qwen21, M.cfg, dict(ntxt=2, ncond=1, ntar=3)), "qwen": (M.double, M.dshapes, qwen, M.mcfg, dict(ntxt=2, ntar=3)), "wan": (M.video, M.vshapes, wan, M.vcfg, dict(ntxt=2, ntar=4))}[kind]
    grid = M.positions; M.positions = frames if kind == "wan" else grid
    for S, size in runs:
        for skip in (True, False):
            t0 = time.time(); d, dh = size["d"], size["dh"]; planes = PL[:dh // 2] if kind == "wan" else PL[1:1 + dh // 2] if dh < 6 else PL
            c = make(d=d, dh=dh, H=d // dh, m=size["m"], din=size["din"], dout=size["dout"], dctx=size["dctx"], L=size["B"], S=S + (kind == "qwen21"), planes=planes, time="table", skip="id" if skip else "none", **more, **(dict(dt=d) if kind == "wan" else {}))
            P, got, at, nxt = redundant(M, f, shapes, c, over=1.4 if d < 18 else 1.12)
            show(kind + (", with skips" if skip else ", without skips"), f"{S} timesteps, {'with' if skip else 'without'} skips, " + ", ".join(f"{a} {b}" for a, b in size.items()), P, got, count(**size, S=S, skip=skip), at, nxt, t0)
    M.positions = grid


def states():
    """The two places where the skipless networks keep a part of a change of basis on a short list, as linear equations at larger widths"""
    print("Qwen-Image-2.1 without skips, first hidden state: antisymmetric X with X 1 = 0 and rows w with E [s_j / s_0] (X + 1 w) [s_0 / s_j] = E X")
    for d, din in ((16, 2), (24, 2), (30, 3), (36, 4)):
        out = []
        for S in range(1, d // din):
            r = np.random.default_rng(0); E = r.normal(size=(din, d)) @ (np.eye(d) - 1 / d); s = np.exp(0.5 * r.normal(size=(S + 1, d))); U = np.linalg.qr(np.c_[np.ones(d), r.normal(size=(d, d - 1))])[0][:, 1:]; cols = []
            def image(Y, X): return np.concatenate([(E * (s[j] / s[0])) @ Y * (s[0] / s[j]) - E @ X for j in range(1, S + 1)]).ravel()
            for i in range(d - 1):
                for k in range(i): X = np.outer(U[:, i], U[:, k]); cols.append(image(X - X.T, X - X.T))
            for i in range(d): Y = np.zeros((d, d)); Y[:, i] = 1; cols.append(image(Y, 0 * Y))
            sv = np.linalg.svd(np.array(cols), compute_uv=False); N = (S + 1) * din; out.append((S, len(cols) - int((sv > 1e-11 * sv[0]).sum()), sym(d - N - 1) + pos(din * d - sym(S + 1) * sym(din) - N + 1) if N <= d else 0))
        print(f"  d {d}, din {din}: " + ", ".join(f"S = {S}: {a} (count {b})" for S, a, b in out), flush=True)
    print("Wan 2.2 without skips, state after the first self-attention: matrices Z that the first layer can follow, V_j O [g_j] -> V_j O [g_j] (1 - Z)")
    for d, H, dh, e in ((20, 5, 4, 2), (24, 4, 6, 3), (24, 3, 8, 4), (28, 7, 4, 2)):
        out = []
        for S in (1, 2, 3, 4, 5):
            r = np.random.default_rng(0); Pr = np.eye(d) - 1 / d; V = r.normal(size=(H, S * e, dh)); O = r.normal(size=(H, dh, d)); g = np.exp(0.5 * r.normal(size=(S, d))); const = r.normal(size=(S, d))
            left = lambda A: np.linalg.svd(np.eye(len(A)) - A @ np.linalg.pinv(A))[0][:, :pos(len(A) - np.linalg.matrix_rank(A))]
            PV = [left(V[h]) for h in range(H)]; PO = [left(O[h].T) for h in range(H)]; Bl = np.einsum("hrc,hcd->hrd", V, O).reshape(H, S, e, d); iu = np.triu_indices(H * e + 1); keep = ~((iu[0] == H * e) & (iu[1] == H * e))
            R = [np.concatenate([Bl[h, j] for h in range(H)] + [const[j:j + 1]]) * g[j] for j in range(S)]
            def follow(Z):
                a = [(PV[h].T @ np.concatenate([-(Bl[h, j] * g[j]) @ Pr @ Z / g[j] for j in range(S)]) @ PO[h]).ravel() for h in range(H)]
                for j in range(S): A = R[j] @ Pr; a += [A @ Z @ np.ones(d), (A @ (Z + Z.T) @ A.T)[iu][keep]]
                return np.concatenate(a)
            def mean(h0, j0, i):
                a = []
                for h in range(H): F = np.zeros((S * e, d)); F[j0 * e + i] = (h == h0) / g[j0]; a.append((PV[h].T @ F @ PO[h]).ravel())
                return np.concatenate(a + [np.zeros(S * (H * e + 1 + keep.sum()))])
            Zs = [follow(np.outer(np.eye(d)[i], np.eye(d)[k])) for i in range(d) for k in range(d)]; ms = [mean(h, j, i) for h in range(H) for j in range(S) for i in range(e)]
            def null(A): A = np.array(A); n = np.linalg.norm(A, 2) if A.size else 0; return len(A) - (np.linalg.matrix_rank(A, tol=1e-9 * n) if n else 0)
            k = min(H * min(e, dh) + 1, d - 1); out.append((S, null(Zs + ms) - null(ms) - d, pos((d - 1) ** 2 - min(S * (sym(k) - 1), sym(d - 1)) - H * pos(S * e - dh) * (d - dh))))
        print(f"  d {d}, {H} heads of width {dh}, din {e - 1}: " + ", ".join(f"S = {S}: {a} (count {b})" for S, a, b in out), flush=True)


RUNS = {
    "qwen21": [(S, dict(d=8, dh=4, m=9, din=2, dout=3, dctx=8, B=2)) for S in (1, 2, 3, 4, 5)] + [(S, dict(d=8, dh=4, m=9, din=2, dout=3, dctx=8, B=3)) for S in (1, 2)]
            + [(S, dict(d=8, dh=4, m=10, din=1, dout=4, dctx=8, B=2)) for S in (1, 2, 3, 4)] + [(S, dict(d=12, dh=6, m=13, din=2, dout=3, dctx=12, B=2)) for S in (1, 2, 3)],
    "qwen": [(S, dict(d=8, dh=4, m=9, din=2, dout=3, dctx=8, B=2)) for S in (1, 2, 3, 4, 5, 6)] + [(S, dict(d=8, dh=4, m=9, din=2, dout=3, dctx=8, B=1)) for S in (1, 2, 3)] + [(S, dict(d=8, dh=4, m=9, din=2, dout=3, dctx=8, B=3)) for S in (1, 2)]
          + [(S, dict(d=8, dh=4, m=9, din=1, dout=3, dctx=8, B=2)) for S in (1, 2, 3, 6, 8)] + [(S, dict(d=8, dh=4, m=11, din=3, dout=4, dctx=9, B=2)) for S in (1, 2, 3)] + [(S, dict(d=12, dh=4, m=12, din=2, dout=3, dctx=12, B=2)) for S in (1, 2, 4)],
    "wan": [(S, dict(d=8, dh=4, m=9, din=2, dout=3, dctx=5, B=2)) for S in (1, 2, 3, 4)] + [(S, dict(d=8, dh=4, m=9, din=1, dout=3, dctx=5, B=2)) for S in (1, 2, 3, 4)] + [(S, dict(d=8, dh=4, m=9, din=5, dout=3, dctx=5, B=2)) for S in (1, 2)]
         + [(1, dict(d=8, dh=4, m=9, din=2, dout=3, dctx=5, B=3))] + [(S, dict(d=12, dh=4, m=13, din=2, dout=3, dctx=5, B=2)) for S in (1, 2, 3)] + [(S, dict(d=12, dh=6, m=13, din=1, dout=3, dctx=5, B=2)) for S in (1, 2, 3, 4)]
         + [(S, dict(d=18, dh=6, m=18, din=1, dout=3, dctx=5, B=2)) for S in (1, 2, 3)]}

if __name__ == "__main__":
    for what in sys.argv[1:]:
        if what == "counts": counts(); continue
        if what == "states": states(); continue
        import minidit as M
        if what == "general": general(M)
        else: print({"qwen21": "The design of Qwen-Image-2.1", "qwen": "The design of Qwen-Image", "wan": "The design of Wan 2.2"}[what] + ", a table for the modulation"); design(M, what, RUNS[what])
    for k, v in tally.items(): print(f"{k}: {len(v)} runs, {sum(x == 0 for x in v)} equal to the count, differences from {min(v)} to {max(v)}")
