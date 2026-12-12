"""Ranks at eps = 0 (pre-RMSNorm N_0(h) = sqrt(d) h / |h|) for attention with rotary embeddings
or an additive bias, residual and skipless, against the counts with O(d) (eps > 0) and with
CO(d) (eps = 0: one more symmetry per change of basis, the scale)."""
import sys, math, time, torch
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib
rr = importlib.import_module("rotary_position_ranks_check_2026-12-12")
Net = rr.Net
torch.set_default_dtype(torch.float64)

def counts(net):
    d, L = net.d, len(net.kinds)
    n_attn = net.kinds.count("attn")
    qk = net.dh ** 2 if net.pos != "rope" else rr.commutant_dim(net.theta)
    s = n_attn * net.H * (qk + net.dh ** 2)
    o, co = d * (d - 1) // 2, d * (d - 1) // 2 + 1
    k = 1 if net.skip == "id" else L + 1
    return net.P - k * o - s, net.P - k * co - s

def run(name, net, seeds=(0, 1), B=600):
    t0 = time.time()
    out = [net.rank(seed, B)[:2] for seed in seeds]
    ranks = sorted(set(r for r, _ in out))
    cO, cCO = counts(net)
    print(f"{name:52s} P {net.P:4d} count_O {cO:4d} count_CO {cCO:4d} ranks {ranks} "
          f"gap {min(g for _, g in out):.1e} ({time.time() - t0:.0f} s)", flush=True)

G2 = torch.tensor([1.0])          # d_h = 2: one angle
G4 = torch.tensor([1.0, 0.01])    # d_h = 4: the standard angles for d_h = 4
sl = [0.5, 0.25]
for eps in (0.0, 1e-5):
    for skip in ("id", "none"):
        for causal in (True, False):
            run(f"1 attn RoPE H=2 eps={eps} skip={skip} causal={causal}",
                Net(["attn"], H=2, T=3, pos="rope", theta=G2, eps=eps, skip=skip, causal=causal))
        run(f"1 attn RoPE H=1 eps={eps} skip={skip}",
            Net(["attn"], H=1, T=3, pos="rope", theta=G4, eps=eps, skip=skip))
        run(f"1 attn ALiBi H=2 eps={eps} skip={skip}",
            Net(["attn"], H=2, T=3, pos="alibi", slopes=sl, eps=eps, skip=skip))
        run(f"1 attn no position H=2 eps={eps} skip={skip}",
            Net(["attn"], H=2, T=3, pos="none", eps=eps, skip=skip))
for skip in ("id", "none"):
    run(f"3 attn RoPE H=2 eps=0 skip={skip}",
        Net(["attn"] * 3, H=2, T=3, pos="rope", theta=G2, eps=0.0, skip=skip), B=1200)
    run(f"mlp attn mlp attn RoPE H=2 eps=0 skip={skip}",
        Net(["mlp", "attn", "mlp", "attn"], H=2, T=3, pos="rope", theta=G2, eps=0.0, skip=skip, hidden=16),
        B=2000)
