"""Measures the functional dimension of small networks (the rank of the Jacobian of the outputs in the parameters, on a batch)
and compares it with the counts of the paper: Table 3.  The rank on any batch is at most the functional dimension."""
import csv, time
from collections import OrderedDict
from networks import *

ge, ta = (lambda m: dict(kind="gelu", m=m)), (lambda m: dict(kind="tanh", m=m))
sw, gg = (lambda m: dict(kind="swiglu", m=m)), (lambda m: dict(kind="geglu", m=m))
att, rot = dict(kind="mha", H=2, dh=2), dict(kind="mha", H=2, dh=2, rope=True)
m1 = dict(kind="mla", H=2, dh=2, dc=2, dq=3, dR=2, gain=1.5)                    # latents without normalization
m2 = dict(m1, latent=0.05, gains=True)                                          # normalized latents with trainable gains
m3 = dict(m2, nocq=True)                                                        # without query compression
m4 = dict(kind="mla", H=2, dh=3, dc=3, dq=4, dR=2, latent=0.05, gain=1.5)
m0 = dict(m1, latent=0)
s1 = dict(kind="mla", H=4, dh=2, dc=2, dq=2, dR=2, gain=1.5); s2 = dict(s1, latent=0.05)   # reads 6 of 7 directions

def suite():
    """the networks: (group, network), all with random seed 0"""
    runs = []
    def add(group, layers, d, norm=0.1, din=None, dout=None, **c):
        runs.append((group, dict(d=d, din=din or d + 1, dout=dout or d + 1, layers=layers, norm=norm, **c)))
    for norm in (None, 0.1):
        for ls, d in [([m1], 4), ([m2], 4), ([m3], 4), ([m4], 5), ([m1, ge(4)], 4), ([ge(4), m2], 4), ([m2, sw(4)], 4), ([m2, m2], 4), ([m1, rot, ta(4)], 4), ([m2, gg(4), m3], 4)]:
            add("residual, with MLA", ls, d, norm)
        for conn, group in (("hc", "static hyper-connections"), ("mhc_static", "static, constrained as in mHC")):
            for n, ls, d in [(1, [ge(3)] * 2, 2), (2, [ta(3)] * 2, 2), (2, [ge(3)] * 3, 2), (2, [sw(3)] * 4, 2), (3, [ge(3)] * 2, 2), (3, [sw(3)] * 3, 2), (3, [ge(3)] * 4, 2),
                             (3, [ta(3)] * 5, 2), (4, [gg(3)] * 3, 2), (2, [att, ge(4), rot], 4), (3, [rot] * 3, 4), (2, [m2, sw(4), m1], 4), (3, [m1, m2, ge(4)], 4)]:
                add(group, ls, d, norm, conn=conn, n=n)
    mhc = dict(conn="mhc", eps_c=0.05)
    for n, ls, d in [(1, [ge(3)] * 3, 2), (2, [ge(3)], 2), (3, [sw(3)], 2), (2, [ge(3)] * 2, 2), (2, [ge(4)] * 3, 3), (2, [ta(3)] * 4, 2), (2, [sw(3)] * 3, 2), (3, [ge(3)] * 2, 2), (3, [ge(3)] * 3, 2),
                     (3, [gg(3)] * 3, 2), (3, [ta(4)] * 3, 3), (4, [ge(3)] * 3, 2), (2, [rot] * 2, 4), (2, [att, ge(4), rot], 4), (2, [m2] * 2, 4), (2, [m2, sw(4), m3], 4), (2, [m1, ge(4), m2], 4),
                     (3, [m2, ge(4), m2], 4)]:
        add("mHC", ls, d, n=n, **mhc)
    steps, end, both = "mHC with 1, 2 or 3 Sinkhorn steps", "mHC with gates at the end", "mHC with both changes"
    for sk in (1, 2, 3):
        for n, ls, d in [(2, [ge(4)] * 2, 3), (2, [ge(4)] * 3, 3), (3, [ge(3)] * 3, 2)]: add(steps, ls, d, n=n, sk=sk, **mhc)
    for sk, n, ls in [(2, 2, [ge(3)]), (2, 3, [ta(3)]), (2, 1, [ge(3), ta(3)]), (1, 3, [ta(3)] * 3)]: add(steps, ls, 2, n=n, sk=sk, **mhc)
    for n, ls, d in [(1, [ge(3)] * 2, 2), (2, [ge(3)] * 2, 2), (2, [ge(4)] * 3, 3), (2, [sw(3)] * 3, 2), (3, [ge(3)] * 3, 2), (2, [m2, ge(4)], 4), (2, [ge(3)], 2), (1, [ge(3)], 2), (3, [ta(3)] * 3, 2)]:
        add(end, ls, d, n=n, end="head", **mhc)
    for sk in (1, 2, 3):
        for ls, d in [([ge(3), ta(3)], 2), ([ta(4), sw(4)], 3)]: add(both, ls, d, n=2, sk=sk, end="head", **mhc)
    for n, ls in [(3, [ge(3)] * 2), (2, [ge(3), dict(kind="mha", H=2, dh=1), ge(3)]), (2, [ge(3)]), (1, [ge(3), ta(3)])]: add(both, ls, 2, n=n, sk=2, end="head", **mhc)
    for n, ls, d in [(1, [ge(3)] * 2, 2), (2, [ge(3)] * 2, 2), (2, [ge(4)] * 3, 3), (3, [ge(3)] * 3, 2), (3, [ta(3)] * 2, 2), (2, [sw(3)] * 3, 2)]: add("dynamic hyper-connections with tanh", ls, d, conn="dhc", n=n, eps_c=0.05)
    zero = "epsilon = 0 in all normalizations"
    for ls in ([m0], [ge(4), m0], [m0, m0]): add(zero, ls, 4, 0.0)
    for n, ls in [(2, [ge(3)] * 2), (2, [ge(3)] * 3), (3, [sw(3)] * 3)]: add(zero, ls, 2, 0.0, conn="hc", n=n)
    for n, ls, d in [(1, [ge(3)] * 3, 2), (2, [ge(3)] * 2, 2), (2, [ge(4)] * 3, 3), (3, [ge(3)] * 3, 2)]: add(zero, ls, d, 0.0, conn="mhc", n=n, eps_c=0.0)
    for n, ls, d, c in [(2, [ge(4)] * 2, 3, dict(sk=2)), (3, [ge(3)] * 3, 2, dict(sk=2)), (2, [ge(4)] * 3, 3, dict(end="head")), (2, [ge(3), ta(3)], 2, dict(sk=2, end="head"))]:
        add(zero, ls, d, 0.0, conn="mhc", n=n, eps_c=0.0, **c)
    for norm in (None, 0.1):
        for ls in ([ge(10), s1], [ge(9), s2], [s2, s1], [ge(10), s2, ge(8)]): add("no skips, with MLA", ls, 7, norm, din=9, dout=8, conn="none")
    return runs

def name(s):
    if s["kind"] == "mha": return "rotary attention" if s.get("rope") else "attention"
    if s["kind"] != "mla": return s["kind"]
    return "MLA" + ("" if s.get("latent") is not None else " (no latent norm)") + (" (no query compression)" if s.get("nocq") else "")

if __name__ == "__main__":
    t0, rows = time.time(), []
    with open("output/count_redundant.csv", "w", newline="") as f:
        for group, cfg in suite():
            p, r, s = measure(cfg); e = functional_dimension(cfg, p)
            rows.append(dict(networks=group, layers=", ".join(name(q) for q in cfg["layers"]), streams=cfg.get("n", 1), d=cfg["d"], norm={None: "none", 0.0: "pre-RMSNorm, epsilon 0"}.get(cfg["norm"], "pre-RMSNorm"),
                             sinkhorn_steps=cfg.get("sk", ""), gates_at_the_end=int(cfg.get("end") == "head"), parameters=p, predicted=e, measured=r, s_r=f"{s[e - 1]:.1e}", s_next=f"{s[e] if e < len(s) else 0:.1e}"))
            if len(rows) == 1: w = csv.DictWriter(f, fieldnames=list(rows[0])); w.writeheader()
            w.writerow(rows[-1]); f.flush()
            if r != e: print("***", rows[-1], flush=True)
    groups = OrderedDict((r["networks"], []) for r in rows)
    for r in rows: groups[r["networks"]].append(r)
    span = lambda v: f"{min(v)} to {max(v)}"
    for g, q in groups.items():
        print(f'{g:42s} streams {span([r["streams"] for r in q])}  layers {span([r["layers"].count(",") + 1 for r in q])}  parameters {span([r["parameters"] for r in q]):11s}  {sum(r["predicted"] == r["measured"] for r in q)} of {len(q)} agree')
    print(f'{sum(r["predicted"] == r["measured"] for r in rows)} of {len(rows)} agree; smallest s_r {min(float(r["s_r"]) for r in rows):.1e}, largest s_(r+1) {max(float(r["s_next"]) for r in rows):.1e},',
          f'smallest ratio of the two {min(float(r["s_r"]) / float(r["s_next"]) for r in rows if float(r["s_next"]) > 0):.1e}')
