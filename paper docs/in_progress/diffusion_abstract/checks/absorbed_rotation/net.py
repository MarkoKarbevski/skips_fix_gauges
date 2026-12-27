"""The transformer of Qwen-Image-2.1-Turbo with a table of its modulation, for several variants of the weights at once.

A variant replaces the diagonal matrices of the modulation by full ones. The read N(h) [s_t] W becomes N(h) A_t W, and the write
v O [g_t] becomes v O B_t. For a rotation Q that is absorbed into weights W' = R W and scales s'_t, A_t = Q [s'_t] R in the original basis."""
import math, time
import numpy as np, torch, torch.nn.functional as F
from common import D, M, SIGMA, open_all

B16 = torch.bfloat16
KINDS = ("s", "g", "s2", "g2", "so")


def ln(h):
    h = h - h.mean(-1, keepdim=True); return h * torch.rsqrt((h * h).mean(-1, keepdim=True) + 1e-6)


def rms(x, w):
    x = x.float(); return x * torch.rsqrt((x * x).mean(-1, keepdim=True) + 1e-6) * w.float()


def rope(ntxt, hh, ww):
    f = lambda idx, dim: torch.outer(idx.double(), 1.0 / 10000 ** (torch.arange(0, dim, 2).double() / dim))
    t = torch.arange(ntxt); a, b = torch.meshgrid(torch.arange(hh) - (hh - hh // 2), torch.arange(ww) - (ww - ww // 2), indexing="ij")
    p = [torch.cat([t, torch.full((hh * ww,), ntxt)]), torch.cat([t, a.reshape(-1)]), torch.cat([t, b.reshape(-1)])]
    ang = torch.cat([f(x, n) for x, n in zip(p, (16, 56, 56))], 1); return torch.polar(torch.ones_like(ang), ang).to(torch.complex64)


def turn(x, r):
    return torch.view_as_real(torch.view_as_complex(x.reshape(*x.shape[:-1], 64, 2).contiguous()) * r[None]).flatten(-2)


class Diag:
    """the original modulation"""
    def __init__(self, table): self.t = {k: v.float() for k, v in table.items()}; self.bits = None
    def step(self, j): self.j = j
    def read(self, x, k, j): return (x * self.t[k][j]).to(B16)
    def write(self, y, k, j): return y.float() * self.t[k][j]


class Full:
    """matrices A_t, B_t = A_t^T built from Q, U = s' and R; only those of the current step and of t = 0 are held"""
    def __init__(self, Q, U, R): self.Q, self.U, self.R, self.bits, self.A = Q, U, R, None, {}
    def step(self, j):
        self.A = {q: v for q, v in self.A.items() if q[1] == 8}
        for k in KINDS:
            for i in ((j,) if k == "so" else (j, 8)):
                if (k, i) not in self.A: self.A[k, i] = ((self.Q * self.U[k][i]) @ self.R[k]).to(B16)
    def read(self, x, k, j): return x.to(B16) @ self.A[k, j]
    def write(self, y, k, j): return (y @ self.A[k, j].T).float()


def rounded(W, bits):
    """symmetric uniform rounding with one step size for every row (every output of a read, every row that a write adds)"""
    W = W.float(); m = W.abs().amax(1, keepdim=True); n = 2 ** (bits - 1) - 1; return (torch.round(W / m * n) * (m / n)).to(B16)


class Net:
    def __init__(self):
        self.w = open_all(f"{M}/transformer"); self.L = 32

    def embed(self, ctx, lat):
        w = self.w; g = 1 + w["txt_in.text_norm.weight"].float()
        t = F.gelu(rms(ctx, g).to(B16) @ w["txt_in.in_layer.weight"].T, approximate="tanh") @ w["txt_in.out_layer.weight"].T
        return t.float(), (lat.to(B16) @ w["img_in.weight"].T).float()

    def text(self, ctx):
        return self.embed(ctx, torch.zeros(1, 64))[0]

    def block(self, l, h, var, j, r, W, cache=None, causal=False):
        """one block on the rows h; cache holds the keys and values of the tokens before them"""
        n = len(h); x = var.read(ln(h), "s", j); qkv = x @ W["qkv"].T
        q, k, v = (y.reshape(n, 32, 128).transpose(0, 1) for y in qkv.split(D, 1))
        q, k = turn(rms(q, W["nq"]), r).to(B16), turn(rms(k, W["nk"]), r).to(B16)
        kv = (k, v)
        if cache is not None: k, v = torch.cat([cache[0], k], 1), torch.cat([cache[1], v], 1)
        o = F.scaled_dot_product_attention(q[None], k[None], v[None], is_causal=causal)[0].transpose(0, 1).reshape(n, D)
        keep = (lambda y: y.to(B16).float()) if getattr(var, "store16", False) else (lambda y: y)      # the published code keeps the hidden states in 16 bits
        h = keep(keep(h) + var.write(o @ W["o"].T, "g", j))
        x = var.read(ln(h), "s2", j); a, b = (x @ W["gp"].T).split(3 * D, 1)
        return keep(h + var.write((F.silu(a) * b) @ W["w"].T, "g2", j)), kv

    def weights(self, l, bits=None):
        g = lambda n: self.w[f"transformer_blocks.{l}.{n}.weight"]; c = (lambda W: W) if bits is None else (lambda W: rounded(W, bits))
        cw = (lambda W: W) if bits is None else (lambda W: rounded(W.T, bits).T.contiguous())
        return dict(qkv=torch.cat([c(g("attn.to_q")), c(g("attn.to_k")), c(g("attn.to_v"))]), gp=torch.cat([c(g("img_mlp.gate_layer")), c(g("img_mlp.proj"))]),
                    o=c(g("attn.to_out.0")), w=c(g("img_mlp.out")), nq=g("attn.norm_q"), nk=g("attn.norm_k"))

    def readout(self, h, var, j):
        return (var.read(ln(h), "so", j) @ self.w["proj_out.weight"].T).float()

    @torch.no_grad()
    def step(self, items, j, first, log=None):
        """items: dicts with var, ctx, lat, rope (text, image); returns the velocities at timestep number j"""
        t0 = time.time(); vs = {id(i["var"]): i["var"] for i in items}
        for v in vs.values(): v.step(j)
        for i in items:
            i["h"] = self.embed(torch.zeros(1, D), i["lat"])[1]
            if first: i["c"], i["kv"] = i["txt"].clone(), []
        for l in range(self.L):
            for bits in sorted({v.bits for v in vs.values()}, key=lambda b: b or 0):
                W = self.weights(l, bits)
                for i in items:
                    if i["var"].bits != bits: continue
                    if first:
                        i["c"], kv = self.block(l, i["c"], i["var"], 8, i["rope"][0], W, causal=True); i["kv"].append(kv)
                    i["h"], _ = self.block(l, i["h"], i["var"], j, i["rope"][1], W, cache=i["kv"][l])
            if log and (l + 1) % 8 == 0: log(f"    step {j + 1}, block {l + 1}, {time.time() - t0:.0f} s")
        return [self.readout(i["h"], i["var"], j) for i in items]
