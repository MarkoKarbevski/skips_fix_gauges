"""The count of Theorem 5 at the smallest width that the theorem allows: d_model = 16, two heads, computed modulation.

Usage: python theorem5_scope.py 0,1,2        about forty seconds per draw on two cores"""
import sys, time
import numpy as np
import minidit as md

c = md.cfg(d=16, H=2, dh=8, L=1, m=16, din=3, dout=3, dctx=16, ntxt=3, ncond=1, ntar=3, time="mlp", nf=8, dc=16, tmax=12.0,
           planes=((0, 1.0), (1, 0.7), (2, 1.3), (1, 0.31)))
s = md.shapes(c); P = md.size(s); r, parts = md.single_count(c)
assert P - r == c.L * (c.H * c.dh ** 2 + c.dh // 2 + c.m) + c.dctx + c.d + c.din
if __name__ == "__main__":
    print("parameters", P, "count", r, parts, flush=True)
    for seed in (int(x) for x in sys.argv[1].split(",")):
        t0 = time.time(); rng = np.random.default_rng(seed); v = md.draw(s, rng, c); w = md.unpack(v, s)
        for k in "AB": w[k] *= 2.5                      # larger weights in the pathway, so that its functions of t are far from dependent
        J = md.jacobian(lambda v, i: md.single(v, i, c, s), v, md.inputs(c, rng, int(2.2 * P / 9) + 1), chunk=16)
        q = md.rank_at(J, r); print(f"seed {seed}: singular values {r} and {r + 1}, relative: {q['s_r']:.1e} {q['s_next']:.1e}; rank {q['rank']}; {time.time() - t0:.0f} s", flush=True)
