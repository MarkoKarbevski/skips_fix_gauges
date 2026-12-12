"""Ranks of the Jacobian for networks whose attention has rotary position embeddings (RoPE) or a fixed
additive position bias on the scores (ALiBi), against the count of the note of mark 594.
Networks as in the papers: embedding E, blocks (attention or GELU MLP), readout D, no biases; identity skips
or none (or a learned skip); no normalization or pre-RMSNorm.
Usage: python3 rope_ranks.py <set>      (set: one, depth, edge, alibi, learned)"""
import math, sys, time
import torch
from torch.func import jacfwd

torch.set_default_dtype(torch.float64)


def rot(theta, m):
    """Block rotation of the planes by the angles m*theta (acts on row vectors from the right)."""
    dh = 2 * len(theta)
    R = torch.zeros(dh, dh)
    for j, th in enumerate(theta):
        c, s = math.cos(m * th), math.sin(m * th)
        R[2 * j, 2 * j], R[2 * j, 2 * j + 1], R[2 * j + 1, 2 * j], R[2 * j + 1, 2 * j + 1] = c, s, -s, c
    return R


def commutant_dim(theta):
    """Dimension of {G : G R = R G} for R = rot(theta, 1), computed from the linear system."""
    R = rot(theta, 1); dh = R.shape[0]
    I = torch.eye(dh)
    A = torch.kron(I, R.T.contiguous()) - torch.kron(R, I)          # vec(G R - R G), row-major
    return dh * dh - int(torch.linalg.matrix_rank(A, tol=1e-9))


class Net:
    def __init__(self, kinds, d=4, H=2, T=3, p=6, q=6, causal=True, pos="none", theta=None, slopes=None,
                 eps=None, skip="id", hidden=None):
        self.kinds, self.d, self.H, self.T, self.p, self.q = kinds, d, H, T, p, q
        self.causal, self.pos, self.eps, self.skip = causal, pos, eps, skip
        self.dh, self.m = d // H, hidden or 2 * d
        self.theta = theta
        self.slopes = slopes
        self.shapes = [(p, d)]
        for k in kinds:
            if skip == "learned":
                self.shapes.append((d, d))
            self.shapes += [(d, self.m), (self.m, d)] if k == "mlp" else [(H, d, self.dh)] * 3 + [(H, self.dh, d)]
        self.shapes.append((d, q))
        self.P = sum(math.prod(s) for s in self.shapes)
        if pos == "rope":
            self.Rm = {m: rot(theta, m) for m in range(-T, T + 1)}
        mask = torch.tril(torch.ones(T, T)) if causal else torch.ones(T, T)
        self.neg = torch.zeros(T, T).masked_fill(mask == 0, float("-inf"))
        idx = torch.arange(T)
        self.dist = (idx[:, None] - idx[None, :]).abs().to(torch.get_default_dtype())

    def unpack(self, vec):
        out, i = [], 0
        for s in self.shapes:
            n = math.prod(s); out.append(vec[i:i + n].reshape(s)); i += n
        return out

    def __call__(self, vec, x):
        d, eps = self.d, self.eps
        N = (lambda h: h) if eps is None else (lambda h: h * ((h * h).sum(-1, keepdim=True) / d + eps) ** -0.5)
        w = self.unpack(vec)
        h, i = x @ w[0], 1
        for k in self.kinds:
            A = None
            if self.skip == "learned":
                A = w[i]; i += 1
            n = N(h)
            if k == "mlp":
                out = torch.nn.functional.gelu(n @ w[i]) @ w[i + 1]; i += 2
            else:
                WQ, WK, WV, WO = w[i:i + 4]; i += 4
                out = 0.0
                for a in range(self.H):
                    Q, K = n @ WQ[a], n @ WK[a]
                    if self.pos == "rope":                      # query t times R^t, key s times R^s
                        Q = torch.stack([Q[..., t, :] @ self.Rm[t] for t in range(self.T)], dim=-2)
                        K = torch.stack([K[..., t, :] @ self.Rm[t] for t in range(self.T)], dim=-2)
                    sc = Q @ K.transpose(-1, -2) / math.sqrt(self.dh) + self.neg
                    if self.pos == "alibi":
                        sc = sc - self.slopes[a] * self.dist
                    out = out + torch.softmax(sc, dim=-1) @ (n @ WV[a]) @ WO[a]
            h = out if self.skip == "none" else (h + out if self.skip == "id" else h @ A + out)
        return (N(h) @ w[-1]).reshape(-1)

    def count(self, c=None):
        """Parameters minus the symmetries of the note."""
        d, L = self.d, len(self.kinds)
        n_attn = self.kinds.count("attn")
        qk = self.dh ** 2 if self.pos != "rope" else (commutant_dim(self.theta) if c is None else c)
        s = n_attn * self.H * (qk + self.dh ** 2)
        one = d * d if self.eps is None else d * (d - 1) // 2
        if self.skip == "id":
            return self.P - one - s
        if self.skip == "none":
            return self.P - (L + 1) * one - s
        return None

    def rank(self, seed=0, B=600):
        g = torch.Generator().manual_seed(seed)
        vec = torch.cat([(torch.randn(s, generator=g) / math.sqrt(s[-2])).reshape(-1) for s in self.shapes])
        x = torch.randn((B, self.T, self.p), generator=g)
        J = torch.cat([jacfwd(lambda v: self(v, xc))(vec) for xc in x.split(200)])
        s = torch.linalg.svdvals(J)
        ratio = s[:-1] / s[1:].clamp_min(1e-300)
        r = int(torch.argmax(ratio)) + 1
        return r, float(ratio[r - 1]), J, vec


def run(name, net, seeds=(0, 1), B=600, note=""):
    t0 = time.time()
    out = [net.rank(seed, B)[:2] for seed in seeds]
    ranks = sorted(set(r for r, _ in out))
    print(f"{name:58s} P {net.P:4d} count {str(net.count()):>5s} ranks {ranks} gap {min(g for _, g in out):.1e} "
          f"{'OK' if ranks == [net.count()] else 'DIFFERENT'} {note} ({time.time() - t0:.0f} s)", flush=True)


if __name__ == "__main__":
    which = sys.argv[1]
    G2, G4 = [1.0], [1.0, 0.37]                       # one angle for d_h = 2, two distinct angles for d_h = 4
    if which == "one":
        for T in (3, 4):
            for causal in (True, False):
                for H, th in ((2, G2), (1, G4)):
                    for skip in ("id", "none"):
                        run(f"one block RoPE T={T} causal={causal} H={H} skip={skip}",
                            Net(["attn"], H=H, T=T, causal=causal, pos="rope", theta=th, skip=skip))
        for H, th in ((2, G2), (1, G4)):
            run(f"one block RoPE RMSNorm T=3 causal H={H} skip=id",
                Net(["attn"], H=H, T=3, pos="rope", theta=th, eps=1e-5))
        std = [10000.0 ** (-2 * j / 4) for j in range(2)]
        run(f"one block RoPE standard angles {std} H=1 skip=id", Net(["attn"], H=1, T=3, pos="rope", theta=std))
    if which == "depth":
        for eps in (None, 1e-5):
            for skip in ("id", "none"):
                run(f"3 attention blocks RoPE H=2 eps={eps} skip={skip}",
                    Net(["attn"] * 3, H=2, T=3, pos="rope", theta=G2, eps=eps, skip=skip), B=1200)
                run(f"mlp attn mlp attn RoPE H=2 eps={eps} skip={skip}",
                    Net(["mlp", "attn", "mlp", "attn"], H=2, T=3, pos="rope", theta=G2, eps=eps, skip=skip, hidden=16),
                    B=2000)
        run("2 attention blocks RoPE H=1 (d_h = 4) skip=id", Net(["attn"] * 2, H=1, T=3, pos="rope", theta=G4), B=1200)
    if which == "edge":
        for causal in (True, False):
            for H, th in ((2, G2), (1, G4)):
                for skip in ("id", "none"):
                    run(f"T=2 one block RoPE causal={causal} H={H} skip={skip}",
                        Net(["attn"], H=H, T=2, causal=causal, pos="rope", theta=th, skip=skip), B=900)
        run("angles all zero (no rotation), H=1", Net(["attn"], H=1, T=3, pos="rope", theta=[0.0, 0.0]))
        run("two equal angles, H=1", Net(["attn"], H=1, T=3, pos="rope", theta=[0.7, 0.7]))
        run("angle pi and angle 1, H=1", Net(["attn"], H=1, T=3, pos="rope", theta=[math.pi, 1.0]))
        print("commutant dimensions:", {str(t): commutant_dim(t) for t in ([1.0], [1.0, 0.37], [0.0, 0.0], [0.7, 0.7], [math.pi, 1.0])})
    if which == "alibi":
        sl = [0.5, 0.0625]
        for causal in (True, False):
            for skip in ("id", "none"):
                run(f"one block ALiBi T=3 causal={causal} H=2 skip={skip}",
                    Net(["attn"], H=2, T=3, causal=causal, pos="alibi", slopes=sl, skip=skip))
        for eps in (None, 1e-5):
            run(f"3 attention blocks ALiBi causal eps={eps} skip=id",
                Net(["attn"] * 3, H=2, T=3, pos="alibi", slopes=sl, eps=eps), B=1200)
            run(f"mlp attn mlp attn ALiBi causal eps={eps} skip=id",
                Net(["mlp", "attn", "mlp", "attn"], H=2, T=3, pos="alibi", slopes=sl, eps=eps, hidden=16), B=2000)
        run("one block ALiBi T=2 causal H=1 skip=id", Net(["attn"], H=1, T=2, pos="alibi", slopes=[0.5]))
    if which == "learned":
        # part (iii): a full learned skip under pre-RMSNorm adds d(d+1)/2 = 10 to the residual value (94, 86)
        for H, th, res in ((2, [1.0], 94), (1, [1.0, 0.37], 86)):
            net = Net(["attn"], H=H, T=3, pos="rope", theta=th, eps=1e-5, skip="learned")
            out = [net.rank(seed, 900)[:2] for seed in (0, 1)]
            print(f"learned skip, RoPE, pre-RMSNorm, H={H}: P {net.P} ranks {sorted(set(r for r, _ in out))} "
                  f"gap {min(g for _, g in out):.1e}; residual value {res} + 10 = {res + 10}")
