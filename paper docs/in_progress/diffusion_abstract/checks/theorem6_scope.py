"""Theorem 6 and Proposition 17 on small networks where the images are much narrower than the hidden states, and short lists of
timesteps, where the first layer of Qwen-Image and Wan reads only a part of its input (Appendix E).
Usage: python theorem6_scope.py > output/theorem6_scope.txt        about forty minutes on two cores"""
import time
import numpy as np
import minidit as M

PL = ((0, 1.0), (1, 0.7), (2, 1.3)); grid = M.positions


def frames(c):
    """a video of four tokens that differ by one step on one axis"""
    return np.array([(0, 0, 0)] * c.ntxt + [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)], float)


def run(name, f, shapes, count, c, seeds=(0, 1), over=1.5, extra=0, pos=grid):
    M.positions = pos
    for seed in seeds:
        t0 = time.time(); s = shapes(c); P = M.size(s); rng = np.random.default_rng(seed); v = M.draw(s, rng, c)
        inp = M.inputs(c, rng, int(over * P / (c.ntar * c.dout)) + 1); J = M.jacobian(lambda v, i: f(v, i, c, s), v, inp, 32)
        r, _ = count(c); q = M.rank_at(J, r - extra)
        print(f"  {name}: {P} parameters, count {r}{f' - {extra}' if extra else ''}, rank {q['rank']}, singular values {q['s_r']:.1e} {q['s_next']:.1e}, {time.time() - t0:.0f} s", flush=True)


D8 = dict(d=8, H=2, dh=4, m=8, din=2, dout=3, planes=PL[1:], ntxt=2, ntar=3); D12 = dict(d=12, H=2, dh=6, m=12, din=2, dout=3, planes=PL, ntxt=2, ntar=4)
mlp = lambda d: dict(time="mlp", dc=d, nf=5, tmax=40.0); Q21 = (M.single, M.shapes, M.single_count); QI = (M.double, M.dshapes, M.double_count); WAN = (M.video, M.vshapes, M.video_count)
print("Theorem 6, all timesteps, d_model = 8, two of the three axes:")
for L in (1, 2): run(f"Qwen-Image, {L} block{'s' * (L > 1)}", *QI, M.mcfg(**D8, **mlp(8), dctx=8, L=L))
for L in (1, 2): run(f"Wan 2.2, {L} block{'s' * (L > 1)}", *WAN, M.vcfg(**D8, **mlp(8), dctx=5, dt=8, L=L))
print("Theorem 6, all timesteps, d_model = 12, three axes, in the scope of the theorem:")
run("Qwen-Image, 1 block", *QI, M.mcfg(**D12, **mlp(12), dctx=12, L=1), seeds=(0,))
run("Wan 2.2, 2 blocks", *WAN, M.vcfg(**D12, **mlp(12), dctx=5, dt=12, L=2), seeds=(0,), pos=frames)
print("Proposition 17, d_model = 12, eight timesteps besides 0, a table for the modulation:")
q = dict(ncond=0, time="table"); run("Qwen-Image-2.1, 2 blocks", *Q21, M.cfg(**D12, **q, dctx=12, L=2, S=9))
print("Qwen-Image-2.1 with two blocks and fewer timesteps, d_model = 8:")
for S in (2, 3, 4): run(f"{S} timesteps besides 0", *Q21, M.cfg(**{**D8, 'm': 9}, **q, dctx=8, L=2, S=S + 1))
print("Short lists with one block, and in the two other designs: more parameters are redundant than the count says")
for S in (2, 3): run(f"Qwen-Image-2.1, 1 block, {S} timesteps besides 0", *Q21, M.cfg(**{**D8, 'm': 9}, **q, dctx=8, L=1, S=S + 1), seeds=(0,))
for S in (2, 3, 4): run(f"Qwen-Image, 2 blocks, {S} timesteps", *QI, M.mcfg(**D8, dctx=8, L=2, S=S), seeds=(0,))
for S in (3, 4):
    e = max(0, 36 * (13 - 4 * S)); run(f"Wan 2.2, 2 blocks, d_model = 12, {S} timesteps, 3 d (d + 1 - S (d_in + 2)) = {e}", *WAN, M.vcfg(**D12, dctx=5, dt=12, L=2, S=S), seeds=(0,), extra=e, pos=frames)
