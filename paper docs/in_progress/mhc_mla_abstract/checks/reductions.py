"""Applies the reductions of Appendix E to small networks, counts the entries that they fix (zeros and ones) and compares the
outputs before and after.  Also turns networks with static hyper-connections into networks with fixed weights (Corollary 9)."""
import copy, sys
import normal_forms as F
from networks import *
from count_redundant import suite, ge, m2

def outputs(P, cfg, seed, N, T=4):
    x = np.random.default_rng(seed).standard_normal((N, T, cfg["din"]))
    return np.array(jax.vmap(lambda z: forward(P, cfg, z))(x))
change = lambda y, z: np.abs(z - y).max() / np.abs(y).max()

print("The reductions: networks for which the number of fixed entries is the number of redundant parameters, and the largest relative change of the outputs")
rows = {}
for group, cfg in suite():
    if cfg.get("conn", "res") not in ("res", "hc", "mhc") or cfg["norm"] == 0: continue
    P = F.npy(make_net(jax.random.PRNGKey(0), cfg)); p = nparams(P); Q = F.reduce(copy.deepcopy(P), cfg)
    row = [F.fixed(Q) == p - functional_dimension(cfg, p), change(outputs(P, cfg, 1, 50), outputs(Q, cfg, 1, 50))]
    if group == "mHC":                                                          # the same normal form with 20 Sinkhorn steps
        c = dict(cfg, sk=20); row.append(change(outputs(P, c, 1, 50), outputs(Q, c, 1, 50)))
    rows.setdefault(group, []).append(row)
for g, q in rows.items():
    print(f"{g:42s} {sum(r[0] for r in q)} of {len(q)}   {max(r[1] for r in q):.1e}" + (f"   with 20 Sinkhorn steps: median {np.median([r[2] for r in q]):.1e}, largest {max(r[2] for r in q):.1e}" if g == "mHC" else ""), flush=True)

e = []
for n in (1, 2, 3, 4):
    for ls in ([ge(4)] * 3, [m2, ge(4), m2, ge(4)], [ge(4)] * 7):
        for norm in (None, 0.1):
            cfg = dict(d=4, din=5, dout=5, layers=ls, norm=norm, conn="hc", n=n); P = F.npy(make_net(jax.random.PRNGKey(10 * n + len(ls)), cfg))
            y = outputs(P, cfg, n, 20); e.append(change(y, outputs(F.fixed_weights(P, cfg), cfg, n, 20)))
print(f"Fixed weights (Corollary 9): {len(e)} networks, largest relative change of the outputs {max(e):.1e}")
