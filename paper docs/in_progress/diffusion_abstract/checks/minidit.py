"""Small diffusion transformers and the rank of their parameter Jacobian (double precision, exact derivatives).

single(...) : one stream, as in Qwen-Image-2.1: text, condition-image and target-image tokens in one sequence, one
              modulation (scale, gate) shared by all blocks or one per block, optional shifts and biases. With ntxt = ncond = 0
              it is the network of Theorem 2.
double(...) : two streams with joint attention, as in Qwen-Image.
video(...)  : self-attention, cross-attention to the text and an MLP layer, as in Wan 2.2.
Each design has the function that computes it, the shapes of its parameters, and the count of the paper (*_count).
"""
import math
import numpy as np
import jax, jax.numpy as jnp
jax.config.update("jax_enable_x64", True)

ACT = {"gelu": lambda z: jax.nn.gelu(z, approximate=False), "gelu_tanh": lambda z: jax.nn.gelu(z, approximate=True), "tanh": jnp.tanh}
GATE = {"swiglu": jax.nn.silu, "geglu": lambda z: jax.nn.gelu(z, approximate=False)}


class Cfg(dict):
    __getattr__ = dict.__getitem__


BASE = Cfg(d=4, H=2, dh=2, L=2, m=5, mlp="swiglu", din=2, dout=2, dctx=5, txt="proj", eps=0.1, epsqk=0.05, norm="ln",
           qk="gain", planes=((0, 1.0),), mod="shared", shift=False, bias=False, gate="tanh", time="table", S=3,
           nf=2, dc=4, ntxt=2, ncond=1, ntar=2, causal=True, zerocond=True, tmax=3.0, out="target", skip="id", kinds="am",
           pbias=False, fixed=0)      # biases in the timestep pathway only; the number of fixed timesteps, 0 for all


def cfg(**k):
    c = Cfg(BASE); c.update(k); return c


def positions(c):
    """(frame, height, width) of every token: text advances on all axes, an image has a grid."""
    p = [(i, i, i) for i in range(c.ntxt)]
    p += [(c.ntxt, j % 2, j // 2 - 1) for j in range(c.ncond)]
    p += [(c.ntxt + 2, (j % 2) - 1, j // 2) for j in range(c.ntar)]
    return np.array(p, float)


def mask(c):
    n = c.ntxt + c.ncond + c.ntar
    if not c.causal:
        return np.ones((n, n), bool)
    b = [-1] * c.ntxt + [0] * c.ncond + [1] * c.ntar
    return np.array([[j <= i or (b[i] == b[j] and b[i] >= 0) for j in range(n)] for i in range(n)])


def Knum(c):
    """modulation numbers of one timestep: inside the layers, at the end"""
    per = (3 if c.shift else 2) * c.d
    return (2 * per * (1 if c.mod == "shared" else c.L), (2 if c.shift else 1) * c.d)


def shapes(c):
    d, H, dh = c.d, c.H, c.dh
    s = [("E", (c.din, d))]
    if c.bias: s += [("e", (d,))]
    if c.ntxt:
        if c.txt == "proj":
            s += [("tg", (c.dctx,)), ("T1", (c.dctx, d)), ("T2", (d, d))]
        else:
            s += [("T", (c.dctx, d))]
    for l in range(c.L):
        if c.skip == "learned": s += [(f"X{l}", (d, d)), (f"Y{l}", (d, d))]
        s += [(f"Q{l}", (H, d, dh)), (f"K{l}", (H, d, dh)), (f"V{l}", (H, d, dh)), (f"O{l}", (H, dh, d))]
        if c.qk == "gain": s += [(f"gq{l}", (dh,)), (f"gk{l}", (dh,))]
        if c.bias: s += [(f"bq{l}", (H, dh)), (f"bk{l}", (H, dh)), (f"bv{l}", (H, dh)), (f"bo{l}", (d,))]
        s += [(f"G{l}", (d, c.m)), (f"W{l}", (c.m, d))]
        if c.mlp in GATE: s += [(f"U{l}", (d, c.m))]
        if c.bias: s += [(f"bg{l}", (c.m,)), (f"bw{l}", (d,))]
    s += [("D", (d, c.dout))]
    if c.bias: s += [("bd", (c.dout,))]
    Ki, Ke = Knum(c)
    if c.mod != "none":
        if c.time == "table":
            s += [("Mi", (c.S, Ki)), ("Me", (c.S, Ke))]
        else:
            s += [("A", (2 * c.nf, c.dc)), ("B", (c.dc, c.dc)), ("Mi", (c.dc, Ki)), ("Me", (c.dc, Ke))]
            if c.bias or c.pbias: s += [("ba", (c.dc,)), ("bb", (c.dc,)), ("mi", (Ki,)), ("me", (Ke,))]
    return s


def unpack(v, s):
    out, i = {}, 0
    for n, sh in s:
        k = math.prod(sh); out[n] = v[i:i + k].reshape(sh); i += k
    return out


def size(s):
    return sum(math.prod(x) for _, x in s)


def rmsn(h, eps):
    return h / jnp.sqrt(jnp.mean(h * h, -1, keepdims=True) + eps)


def chi(h, c):
    if c.norm == "ln": h = h - jnp.mean(h, -1, keepdims=True)
    return rmsn(h, c.eps) if c.norm in ("ln", "rms") else h


def rot(x, pos, planes, dh):
    """rotate the planes of x (..., n, dh) by (position on the plane's axis) x (frequency)"""
    out = []
    for p, (ax, w) in enumerate(planes):
        a = pos[:, ax] * w
        x0, x1 = x[..., 2 * p], x[..., 2 * p + 1]
        out += [x0 * jnp.cos(a) - x1 * jnp.sin(a), x0 * jnp.sin(a) + x1 * jnp.cos(a)]
    return jnp.stack(out, -1)


FREQ = np.array([1.0, 0.37, 2.3, 0.11, 5.1, 11.7, 0.83, 3.9])


def modulation(w, c, t):
    """rows (Ki,), (Ke,) at time t (a row number for a table); row 0 / time 0 is that of the condition tokens"""
    if c.time == "table":
        return w["Mi"][t], w["Me"][t]
    a = FREQ[:c.nf] * t
    z = jnp.concatenate([jnp.cos(a), jnp.sin(a)]) @ w["A"]
    if c.bias or c.pbias: z = z + w["ba"]
    z = jax.nn.silu(z) @ w["B"]
    if c.bias or c.pbias: z = z + w["bb"]
    f = jax.nn.silu(z)
    mi, me = f @ w["Mi"], f @ w["Me"]
    if c.bias or c.pbias: mi, me = mi + w["mi"], me + w["me"]
    return mi, me


def attention(n, w, l, c, pos, msk, tag=""):
    sc, val = [], []
    H = c.H
    q, k, v = (jnp.einsum("td,hde->hte", n, w[f"{x}{tag}{l}"]) for x in "QKV")
    if c.bias: q, k, v = q + w[f"bq{tag}{l}"][:, None], k + w[f"bk{tag}{l}"][:, None], v + w[f"bv{tag}{l}"][:, None]
    if c.qk != "none": q, k = rmsn(q, c.epsqk), rmsn(k, c.epsqk)
    if c.qk == "gain": q, k = q * w[f"gq{tag}{l}"], k * w[f"gk{tag}{l}"]
    if c.planes: q, k = rot(q, pos, c.planes, c.dh), rot(k, pos, c.planes, c.dh)
    return q, k, v


def attend(q, k, v, msk, dh):
    s = jnp.einsum("hte,hse->hts", q, k) / math.sqrt(dh)
    s = jnp.where(msk[None], s, -jnp.inf)
    return jax.nn.softmax(s, -1) @ v


def mlp(n, w, l, c, tag=""):
    g = n @ w[f"G{tag}{l}"]
    if c.bias: g = g + w[f"bg{tag}{l}"]
    f = ACT[c.mlp](g) if c.mlp in ACT else GATE[c.mlp](g) * (n @ w[f"U{tag}{l}"])
    o = f @ w[f"W{tag}{l}"]
    return o + w[f"bw{tag}{l}"] if c.bias else o


def split_mod(row, c, j):
    """scale, shift, gate of modulated layer j"""
    k = 3 if c.shift else 2
    r = row[..., j * k * c.d:(j + 1) * k * c.d]
    sc, ga = 1 + r[..., :c.d], r[..., c.d:2 * c.d]
    sh = r[..., 2 * c.d:] if c.shift else 0.0
    return sc, sh, (jnp.tanh(ga) if c.gate == "tanh" else ga)


def single(v, inp, c, s=None):
    s = s or shapes(c)
    w = unpack(v, s)
    ctx, img, t = inp
    h = img @ w["E"]
    if c.bias: h = h + w["e"]
    if c.ntxt:
        if c.txt == "proj":
            x = jax.nn.gelu((rmsn(ctx, c.epsqk) * w["tg"]) @ w["T1"], approximate=True) @ w["T2"]
        else:
            x = ctx @ w["T"]
        h = jnp.concatenate([x, h], 0)
    n = h.shape[0]
    npre = c.ntxt + c.ncond
    pos, msk = positions(c), mask(c)
    if c.mod != "none":
        mi, me = modulation(w, c, t)
        if c.zerocond and npre:
            m0, e0 = modulation(w, c, 0 if c.time == "table" else 0.0)
            tar = (jnp.arange(n) >= npre)[:, None]
            mi, me = jnp.where(tar, mi, m0), jnp.where(tar, me, e0)
        else:
            mi, me = jnp.broadcast_to(mi, (n, mi.shape[0])), jnp.broadcast_to(me, (n, me.shape[0]))
    for l in range(c.L):
        j = 0 if c.mod == "shared" else 2 * l
        for part in (0, 1):
            if c.mod != "none":
                sc, sh, ga = split_mod(mi, c, j + part)
            else:
                sc, sh, ga = 1.0, 0.0, 1.0
            x = chi(h, c) * sc + sh
            if part == 0:
                q, k, vv = attention(x, w, l, c, pos, msk)
                o = jnp.einsum("hte,hed->td", attend(q, k, vv, msk, c.dh), w[f"O{l}"])
                if c.bias: o = o + w[f"bo{l}"]
            else:
                o = mlp(x, w, l, c)
            if c.skip == "id": h = h + ga * o
            elif c.skip == "none": h = ga * o
            else: h = h @ w[f"{'XY'[part]}{l}"] + ga * o
    x = chi(h, c)
    if c.mod != "none":
        x = x * (1 + me[:, :c.d]) + (me[:, c.d:] if c.shift else 0.0)
    y = x @ w["D"]
    if c.bias: y = y + w["bd"]
    return y[npre:] if c.out == "target" else y


def draw(s, rng, c):
    out = []
    for n, sh in s:
        a = rng.standard_normal(sh)
        if n in ("Mi", "Me") and c.time == "table": a = 0.6 * a
        elif n[:2] in ("gq", "gk", "tg"): a = 1 + 0.5 * a / np.max(np.abs(a)) * 1.0
        elif n[0] in "bem" and len(sh) <= 2 and not n.startswith("E"): a = 0.5 * a
        elif len(sh) >= 2: a = a / math.sqrt(sh[-2]) * 1.3
        out.append(a.reshape(-1))
    return np.concatenate(out)


def inputs(c, rng, B):
    img = rng.standard_normal((B, c.ncond + c.ntar, c.din))
    ctx = rng.standard_normal((B, max(c.ntxt, 1), c.dctx))
    if c.time == "table":
        lo = 1 if (c.zerocond and c.ntxt + c.ncond) else 0
        t = rng.integers(lo, c.S, B)
        t[:c.S - lo] = np.arange(lo, c.S)
    else:
        t = rng.uniform(0, c.tmax, B)
        if c.fixed:
            j = np.arange(c.fixed); T = c.tmax * (j + 0.5 + 0.3 * np.sin(1.0 + j)) / c.fixed; t = T[rng.integers(0, c.fixed, B)]; t[:c.fixed] = T
    return ctx, img, t


def jacobian(f, v, inp, chunk=64):
    g = jax.jit(jax.vmap(jax.jacrev(f), in_axes=(None, 0)))
    B = inp[0].shape[0]
    J = [np.asarray(g(v, tuple(x[i:i + chunk] for x in inp))) for i in range(0, B, chunk)]
    J = np.concatenate(J); return J.reshape(-1, J.shape[-1])


def rank_at(J, r):
    """rank of J: the number of singular values above 1e-13 of the largest, with the values number r and r + 1. The columns are
    scaled to norm one, except those that are zero up to rounding (below 1e-13 of the largest), which are left out"""
    nrm = np.linalg.norm(J, axis=0); live = nrm > 1e-13 * nrm.max()
    sv = np.linalg.svd(J[:, live] / nrm[live], compute_uv=False); sv = np.append(sv / sv[0], np.zeros(J.shape[1] + 1 - live.sum()))
    k = int((sv > 1e-13).sum()); return dict(rank=k, s_r=sv[r - 1], s_next=sv[r], live=int(live.sum()), at=sv[k - 1], next=sv[k])


def single_count(c):
    """parameters minus the predicted redundancy, with its parts"""
    d, H, dh, L = c.d, c.H, c.dh, c.L
    parts = {}
    qk = {("none", 0): H * dh * dh, ("none", 1): H * dh, ("gain", 1): dh // 2, ("gain", 0): dh, ("norm", 1): H * dh // 2, ("norm", 0): H * dh * (dh - 1) // 2}
    parts["values"] = L * H * dh * dh
    parts["queries-keys"] = L * qk[(c.qk, 1 if c.planes else 0)]
    parts["hidden units"] = L * c.m if c.mlp in GATE else 0
    e = 0
    if c.ntxt and c.txt == "proj": e += c.dctx
    if c.norm == "ln":
        e += c.din + (1 if c.bias else 0)
        if c.ntxt: e += (c.d if c.txt == "proj" else c.dctx)
    parts["ends"] = e
    Ki, Ke = Knum(c)
    N = 0 if c.mod == "none" else (c.S if c.time == "table" else 10 ** 6)
    G = (d - 1) * (d - 2) // 2 if c.norm == "ln" else (d * (d - 1) // 2 if c.norm == "rms" else d * d)
    pre = c.zerocond and (c.ntxt + c.ncond) > 0
    states = 1 if c.skip == "id" else 2 * L + 1
    one = c.mod == "none" or (c.time == "table" and N == 1)
    if one:
        parts["basis"] = states * G
        if c.norm == "ln":      # with one timestep every read column, write row and readout column has a redundant mean
            reads = 3 * H * dh + (2 * c.m if c.mlp in GATE else c.m); writes = H * dh + c.m
            parts["means"] = L * (reads + writes) + c.dout + (2 * L if c.bias else 0)
    if c.bias: parts["value bias"] = L * H * dh
    if c.bias and c.qk == "none" and not c.planes: parts["key bias"] = L * H * dh      # it adds the same number to every score of a token
    if c.mod != "none" and c.time == "mlp" and c.bias and c.gate == "id": parts["rescaling"] = Ki + Ke
    if c.mod != "none" and c.time == "table":
        parts["rescaling"] = Ki + Ke
        if pre: parts["unused row"] = Ke + (3 * d if L == 1 and c.mod == "shared" else 0)
    return size(shapes(c)) - sum(parts.values()), parts


def check(c, seed=0, over=2.5, B=None, f=single, count=single_count, verbose=True):
    s = shapes(c); P = size(s); rng = np.random.default_rng(seed)
    v = draw(s, rng, c)
    B = B or int(over * P / (c.ntar * c.dout)) + 1
    inp = inputs(c, rng, B)
    J = jacobian(lambda v, i: f(v, i, c, s), v, inp)
    r, parts = count(c)
    q = rank_at(J, r)
    if verbose:
        print(f"P={P} predicted {r} = P - {parts}; rank {q['rank']}, singular values {r} and {r + 1}: {q['s_r']:.1e} {q['s_next']:.1e}", flush=True)
    return q


# ---------------------------------------------------------------- two streams with joint attention (Qwen-Image)
MBASE = Cfg(d=4, H=2, dh=2, L=2, m=5, mlp="gelu_tanh", din=2, dout=2, dctx=5, eps=0.1, epsqk=0.05, norm="ln", qk="gain",
            planes=((1, 1.0),), shift=True, bias=True, gate="id", time="table", S=3, nf=2, dc=4, ntxt=2, ncond=0, ntar=2,
            causal=False, zerocond=False, tmax=3.0, mod="own", out="target", skip="id", txt="norm", pbias=False, fixed=0)


def mcfg(**k):
    c = Cfg(MBASE); c.update(k); return c


def dshapes(c):
    """image stream: tag i, text stream: tag x; 6 modulation vectors per stream and block, 2 at the end"""
    d, H, dh = c.d, c.H, c.dh
    s = [("E", (c.din, d)), ("e", (d,)), ("tg", (c.dctx,)), ("T", (c.dctx, d)), ("et", (d,))]
    for l in range(c.L):
        for z in "ix":
            for x in "QKV": s += [(f"{x}{z}{l}", (H, d, dh)), (f"b{x.lower()}{z}{l}", (H, dh))]
            s += [(f"O{z}{l}", (H, dh, d)), (f"bo{z}{l}", (d,)), (f"gq{z}{l}", (dh,)), (f"gk{z}{l}", (dh,))]
            s += [(f"G{z}{l}", (d, c.m)), (f"bg{z}{l}", (c.m,)), (f"W{z}{l}", (c.m, d)), (f"bw{z}{l}", (d,))]
    s += [("D", (d, c.dout)), ("bd", (c.dout,))]
    Ki, Ke = 12 * d * c.L, 2 * d
    if c.time == "table": s += [("Mi", (c.S, Ki)), ("Me", (c.S, Ke))]
    else: s += [("A", (2 * c.nf, c.dc)), ("ba", (c.dc,)), ("B", (c.dc, c.dc)), ("bb", (c.dc,)),
                ("Mi", (c.dc, Ki)), ("mi", (Ki,)), ("Me", (c.dc, Ke)), ("me", (Ke,))]
    return s


def double(v, inp, c, s=None):
    s = s or dshapes(c); w = unpack(v, s); ctx, img, t = inp
    hi = img @ w["E"] + w["e"]
    hx = (rmsn(ctx, c.epsqk) * w["tg"]) @ w["T"] + w["et"]
    pos, msk = positions(c), mask(c)
    pi, px = pos[c.ntxt:], pos[:c.ntxt]
    mi, me = modulation(w, c, t)
    d, keep = c.d, 0.0 if c.skip == "none" else 1.0
    for l in range(c.L):
        r = mi[12 * d * l:12 * d * (l + 1)].reshape(2, 2, 3, d)      # stream, part, (scale, gate, shift)
        a = {}
        for z, h, p, j in (("i", hi, pi, 0), ("x", hx, px, 1)):
            a[z] = attention(chi(h, c) * (1 + r[j, 0, 0]) + r[j, 0, 2], w, l, c, p, None, tag=z)
        q, k, vv = (jnp.concatenate([a["x"][n], a["i"][n]], 1) for n in range(3))
        o = attend(q, k, vv, msk, c.dh)
        ox, oi = o[:, :c.ntxt], o[:, c.ntxt:]
        hi = keep * hi + r[0, 0, 1] * (jnp.einsum("hte,hed->td", oi, w[f"Oi{l}"]) + w[f"boi{l}"])
        hx = keep * hx + r[1, 0, 1] * (jnp.einsum("hte,hed->td", ox, w[f"Ox{l}"]) + w[f"box{l}"])
        hi = keep * hi + r[0, 1, 1] * mlp(chi(hi, c) * (1 + r[0, 1, 0]) + r[0, 1, 2], w, l, c, tag="i")
        hx = keep * hx + r[1, 1, 1] * mlp(chi(hx, c) * (1 + r[1, 1, 0]) + r[1, 1, 2], w, l, c, tag="x")
    return (chi(hi, c) * (1 + me[:d]) + me[d:]) @ w["D"] + w["bd"]


def double_count(c):
    """one or more timesteps, S >= 2, biases and shifts; the last text half-block is dead"""
    d, H, dh, L, m = c.d, c.H, c.dh, c.L, c.m
    parts = {}
    parts["values"] = L * H * dh * dh
    parts["value bias"] = L * H * dh
    parts["gains"] = L * (dh // 2)
    K = 12 * d * L + 2 * d
    parts["rescaling"] = 8 * d * L + d                       # scale and gate of every modulated layer, last scale
    parts["shift bias"] = 4 * d * L + d                      # constant part of a shift against the bias of the read
    dc = c.dc if c.time == "mlp" else c.S - 1                # the last shift enters through D only (d_out < d)
    parts["last shift"] = dc * max(d - c.dout, 0)
    parts["ends"] = c.dctx + (c.din + 1 + c.dctx + 1 if c.norm == "ln" else 0)
    # dead: text queries (weights, bias, gain), text output, text MLP, gate1, scale2, shift2, gate2 of the text stream
    rows = (c.dc + 1) if c.time == "mlp" else c.S
    dead = H * d * dh + H * dh + dh + H * dh * d + d + 2 * d * m + m + d + 4 * d * rows
    # ... minus what was already counted there: rescalings of gate1, scale2, gate2 (3d), shift bias of layer 2 (d)
    parts["dead"] = dead - 4 * d
    # the gain rescaling and the value symmetries of the last block survive on the remaining matrices
    return size(dshapes(c)) - sum(parts.values()), parts


# ---------------------------------------------------------------- self-attention, cross-attention to the text, MLP (Wan 2.1, Wan 2.2)
VBASE = Cfg(d=4, H=2, dh=2, L=2, m=5, mlp="gelu_tanh", din=2, dout=2, dctx=5, dt=4, eps=0.1, epsqk=0.05, norm="ln", qk="gain",
            planes=((1, 1.0),), shift=True, bias=True, gate="id", time="table", S=3, nf=2, dc=4, ntxt=2, ncond=0, ntar=2,
            causal=False, zerocond=False, tmax=3.0, mod="offset", out="target", skip="id", txt="mlp", pbias=False, fixed=0)


def vcfg(**k):
    c = Cfg(VBASE); c.update(k); return c


def vshapes(c):
    """tag s: self-attention, tag c: cross-attention; six vectors per timestep shared by the blocks, plus offsets of each block"""
    d, D = c.d, c.H * c.dh
    s = [("E", (c.din, d)), ("e", (d,)), ("T1", (c.dctx, c.dt)), ("et1", (c.dt,)), ("T2", (c.dt, d)), ("et2", (d,))]
    for l in range(c.L):
        s += [(f"Z{l}", (6, d))]
        for z in "sc":
            for x in "QKV": s += [(f"{x}{z}{l}", (c.H, d, c.dh)), (f"b{x.lower()}{z}{l}", (c.H, c.dh))]
            s += [(f"O{z}{l}", (c.H, c.dh, d)), (f"bo{z}{l}", (d,)), (f"gq{z}{l}", (D,)), (f"gk{z}{l}", (D,))]
        s += [(f"g3{l}", (d,)), (f"b3{l}", (d,))]
        s += [(f"G{l}", (d, c.m)), (f"bg{l}", (c.m,)), (f"W{l}", (c.m, d)), (f"bw{l}", (d,))]
    s += [("Zh", (2, d)), ("D", (d, c.dout)), ("bd", (c.dout,))]
    if c.time == "table": s += [("Mi", (c.S, 6 * d)), ("Me", (c.S, d))]
    else: s += [("A", (2 * c.nf, c.dc)), ("ba", (c.dc,)), ("B", (c.dc, d)), ("bb", (d,)), ("Mi", (d, 6 * d)), ("mi", (6 * d,))]
    return s


def across(x, eps):
    """RMS normalization over all heads together; x has shape (heads, tokens, head width)"""
    return x / jnp.sqrt(jnp.mean(x * x, axis=(0, 2), keepdims=True) + eps)


def vattention(n, ctx, w, tag, c, pos):
    q = jnp.einsum("td,hde->hte", n, w["Q" + tag]) + w["bq" + tag][:, None]
    k = jnp.einsum("td,hde->hte", ctx, w["K" + tag]) + w["bk" + tag][:, None]
    v = jnp.einsum("td,hde->hte", ctx, w["V" + tag]) + w["bv" + tag][:, None]
    q = across(q, c.epsqk) * w["gq" + tag].reshape(c.H, 1, c.dh)
    k = across(k, c.epsqk) * w["gk" + tag].reshape(c.H, 1, c.dh)
    if pos is not None: q, k = rot(q, pos, c.planes, c.dh), rot(k, pos, c.planes, c.dh)
    o = jax.nn.softmax(jnp.einsum("hte,hse->hts", q, k) / math.sqrt(c.dh), -1) @ v
    return jnp.einsum("hte,hed->td", o, w["O" + tag]) + w["bo" + tag]


def video(v, inp, c, s=None):
    s = s or vshapes(c); w = unpack(v, s); ctx, img, t = inp
    h = img @ w["E"] + w["e"]
    txt = jax.nn.gelu(ctx @ w["T1"] + w["et1"], approximate=True) @ w["T2"] + w["et2"]
    pos = positions(c)[c.ntxt:]
    if c.time == "table": e, e0 = w["Me"][t], w["Mi"][t]
    else:
        a = FREQ[:c.nf] * t
        z = jnp.concatenate([jnp.cos(a), jnp.sin(a)]) @ w["A"] + w["ba"]
        e = jax.nn.silu(z) @ w["B"] + w["bb"]
        e0 = jax.nn.silu(e) @ w["Mi"] + w["mi"]
    e0 = e0.reshape(6, c.d); keep = 0.0 if c.skip == "none" else 1.0
    for l in range(c.L):
        r = w[f"Z{l}"] + e0
        x = chi(h, c) * (1 + r[1]) + r[0]
        h = keep * h + r[2] * vattention(x, x, w, f"s{l}", c, pos)
        h = keep * h + vattention(chi(h, c) * w[f"g3{l}"] + w[f"b3{l}"], txt, w, f"c{l}", c, None)
        h = keep * h + r[5] * mlp(chi(h, c) * (1 + r[4]) + r[3], w, l, c)
    r = w["Zh"] + e
    return (chi(h, c) * (1 + r[1]) + r[0]) @ w["D"] + w["bd"]


def video_count(c):
    """LayerNorm, at least three timesteps"""
    d, H, dh, L = c.d, c.H, c.dh, c.L
    D = H * dh
    p = {}
    p["values"] = 2 * L * H * dh * dh
    p["value bias"] = 2 * L * D
    p["gains"] = L * D // 2 + L * D                 # one per rotation plane; one per coordinate where there is no rotation
    p["cross-attention norm"] = 2 * d * L           # its gain and bias against the queries
    p["cross-attention means"] = L * D + L * (D + 1)   # columns of the queries; rows of the output matrix and its bias
    p["shift bias"] = 2 * d * L
    p["rescaling"] = 4 * d
    p["offsets"] = 6 * d
    p["head"] = d if c.time == "mlp" else 3 * d
    p["text state"] = d * d + d
    p["ends"] = c.din + 1
    return size(vshapes(c)) - sum(p.values()), p
