"""The count of Theorem 5 at the smallest width that the theorem allows, and beyond its hypotheses.

Usage: python theorem5_scope.py 0,1,2        d_model = 16, two heads, computed modulation: up to two minutes per draw on two cores
       python theorem5_scope.py beyond       d_model = 8: one hypothesis at a time is dropped, one minute"""
import sys, time
import numpy as np
import minidit as md

PL = ((0, 1.0), (1, 0.7), (2, 1.3), (1, 0.31))


def run(c, seed, label=""):
    s = md.shapes(c); P = md.size(s); r, parts = md.single_count(c)
    t0 = time.time(); rng = np.random.default_rng(seed); v = md.draw(s, rng, c); w = md.unpack(v, s)
    for k in "AB": w[k] *= 2.5                      # larger weights in the pathway, so that its functions of t are far from dependent
    J = md.jacobian(lambda v, i: md.single(v, i, c, s), v, md.inputs(c, rng, int(2.2 * P / (c.ntar * c.dout)) + 1), chunk=16)
    q = md.rank_at(J, r)
    if not label: print(f"seed {seed}: singular values {r} and {r + 1}, relative: {q['s_r']:.1e} {q['s_next']:.1e}; rank {q['rank']}; {time.time() - t0:.0f} s", flush=True)
    else: print(f"{label:60s} parameters {P}, count {P - r}, redundant {P - q['rank']}   relative singular values at the rank {q['at']:.1e} {q['next']:.1e}", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "beyond":
        base = dict(d=8, H=2, dh=4, L=1, m=8, din=3, dout=3, dctx=8, ntxt=2, ncond=1, ntar=4, time="mlp", nf=8, dc=8, tmax=12.0, planes=PL[:2])
        for label, k in [("d_model = 8", {}), ("one head", dict(H=1, dh=8, planes=PL)), ("text narrower than d_model", dict(dctx=6)), ("d_in = 2", dict(din=2)), ("d_out = 2", dict(dout=2)),
                         ("d_in = 1", dict(din=1)), ("d_out = 1", dict(dout=1)), ("no text and no condition image", dict(ntxt=0, ncond=0))]:
            for seed in (0, 1): run(md.cfg(**{**base, **k}), seed, label)
    else:
        c = md.cfg(d=16, H=2, dh=8, L=1, m=16, din=3, dout=3, dctx=16, ntxt=3, ncond=1, ntar=3, time="mlp", nf=8, dc=16, tmax=12.0, planes=PL)
        s = md.shapes(c); P = md.size(s); r, parts = md.single_count(c)
        assert P - r == c.L * (c.H * c.dh ** 2 + c.dh // 2 + c.m) + c.dctx + c.d + c.din
        print("parameters", P, "count", r, parts, flush=True)
        for seed in (int(x) for x in sys.argv[1].split(",")): run(c, seed)
