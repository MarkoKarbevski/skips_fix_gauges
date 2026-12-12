"""Checks of the steps of the proof for rotary attention (note of mark 594), one block, no normalization.
(a) the scaling limit: eps * y_t at the input (query token eps*w, one token z/eps, the others 0) tends to
    G(w, z) = sum_i z C_i / (1 + k exp(-w B_i^(m) z^T));
(b) the functions that the proof uses (G for m = 1 and m = 2, and x -> x K on equal tokens) have a Jacobian
    whose kernel is the space of the symmetries; with m = 1 alone the kernel is larger;
(c) a change of basis between queries and keys preserves the function if it commutes with the rotation,
    and changes it otherwise."""
import math, sys
import torch
from torch.func import jacfwd
from rope_ranks import Net, rot, commutant_dim

torch.set_default_dtype(torch.float64)
g = torch.Generator().manual_seed(0)
for H, theta in ((2, [1.0]), (1, [1.0, 0.37])):
    d, T, p, q = 4, 3, 6, 6
    dh = d // H
    net = Net(["attn"], d=d, H=H, T=T, p=p, q=q, causal=True, pos="rope", theta=theta, skip="id")
    vec = torch.cat([(torch.randn(s, generator=g) / math.sqrt(s[-2])).reshape(-1) for s in net.shapes])

    def mats(v):
        E, WQ, WK, WV, WO, D = net.unpack(v)
        B = {m: [E @ WQ[a] @ rot(theta, m) @ WK[a].T @ E.T / math.sqrt(dh) for a in range(H)] for m in (0, 1, 2)}
        C = [E @ WV[a] @ WO[a] @ D for a in range(H)]
        return E @ D, B, C

    def G(v, w, z, m, k):
        M, B, C = mats(v)
        return sum((z @ C[a]) / (1 + k * torch.exp(-(w @ B[m][a] @ z))) for a in range(H))

    # (a) scaling limit, query = token 3, the other token is token 3 - m, k = 2 tokens with score 0
    w, z = torch.randn(p, generator=g), torch.randn(p, generator=g)
    for m in (1, 2):
        errs = []
        for eps in (1e-2, 1e-3, 1e-4):
            x = torch.zeros(1, T, p); x[0, 2] = eps * w; x[0, 2 - m] = z / eps
            y3 = net(vec, x).reshape(T, q)[2]
            errs.append(float((eps * y3 - G(vec, w, z, m, 2)).norm() / G(vec, w, z, m, 2).norm()))
        print(f"H={H} (a) m={m}: relative error of eps*y_3 against G at eps = 1e-2, 1e-3, 1e-4:", ["%.1e" % e for e in errs])

    # (b) the Jacobian of the functions of the proof
    n = 400
    W, Z, X = torch.randn(n, p, generator=g), torch.randn(n, p, generator=g), torch.randn(40, p, generator=g)

    def proof_functions(v, ms, with_M=True):
        M, B, C = mats(v)
        S = sum(C)
        outs = [X @ (M + S if with_M else S)]
        for m in ms:
            outs.append(torch.stack([G(v, W[i], Z[i], m, 2) for i in range(n)]))
        return torch.cat([o.reshape(-1) for o in outs])

    c = commutant_dim(theta)
    for ms, name in (((1, 2), "m = 1 and m = 2"), ((1,), "m = 1 alone")):
        J = jacfwd(lambda v: proof_functions(v, ms))(vec)
        s = torch.linalg.svdvals(J)
        ratio = s[:-1] / s[1:].clamp_min(1e-300); r = int(torch.argmax(ratio)) + 1
        print(f"H={H} (b) residual, {name}: nullity {net.P - r} (gap {float(ratio[r-1]):.1e}); symmetries d^2 + H(d_h^2 + c) = "
              f"{d*d + H*(dh*dh + c)}; with all changes of basis between queries and keys: {d*d + 2*H*dh*dh}")

    # (c) changes of basis between queries and keys
    x = torch.randn(50, T, p, generator=g)
    E, WQ, WK, WV, WO, D = [t.clone() for t in net.unpack(vec)]
    y0 = net(vec, x)
    def moved(Cm):
        WQ2, WK2 = WQ.clone(), WK.clone()
        WQ2[0] = WQ[0] @ Cm; WK2[0] = WK[0] @ torch.linalg.inv(Cm).T
        return torch.cat([t.reshape(-1) for t in (E, WQ2, WK2, WV, WO, D)])
    R = rot(theta, 1)
    Cc = 0.8 * torch.eye(dh) + 0.5 * R + 0.3 * R @ R                 # a polynomial in R commutes with R
    Cn = torch.eye(dh) + 0.3 * torch.randn(dh, dh, generator=g)      # a generic matrix does not
    print(f"H={H} (c) relative change of the outputs: commuting C {float((net(moved(Cc), x) - y0).norm() / y0.norm()):.1e}, "
          f"generic C {float((net(moved(Cn), x) - y0).norm() / y0.norm()):.1e}; commutator norm of the generic C {float((Cn @ R - R @ Cn).norm()):.2f}")
