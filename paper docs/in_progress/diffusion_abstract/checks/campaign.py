"""Rank of the parameter Jacobian of small diffusion transformers against the counts of the paper (Table 4).

Usage: python campaign.py 0,1 output/campaign.csv        two draws of the weights per setting, about half an hour on two cores"""
import sys, time, csv
import numpy as np
import minidit as md

ROT, NOROT = ((1, 1.0),), ()
FAM = {"single": (md.cfg, md.shapes, md.single, md.single_count),
       "double": (md.mcfg, md.dshapes, md.double, md.double_count),
       "video": (md.vcfg, md.vshapes, md.video, md.video_count)}
SC = dict(norm="rms", din=5, dout=5, ntxt=0, ncond=0, ntar=3, causal=False, mod="own", shift=False, bias=False, gate="id",
          L=1, d=4, m=5, zerocond=False)
cases = []
for skip in ("id", "none"):                                    # Theorem 2: the scope of the companion
    for mlp in ("tanh", "gelu", "swiglu", "geglu"):
        for pl in (NOROT, ROT):
            for S in (1, 2, 3):
                cases.append(("theorem 2", f"{'residual' if skip=='id' else 'skipless'}, {mlp}{', rotary' if pl else ''}", "single", dict(SC, skip=skip, mlp=mlp, planes=pl, qk="none", S=S)))
for skip in ("id", "none"):
    for S in (1, 2, 5):
        cases.append(("theorem 2, two blocks", f"{'residual' if skip=='id' else 'skipless'}, swiglu", "single", dict(SC, skip=skip, mlp="swiglu", planes=NOROT, qk="none", S=S, L=2)))
        cases.append(("theorem 2, two blocks", f"{'residual' if skip=='id' else 'skipless'}, swiglu, shared modulation", "single", dict(SC, skip=skip, mlp="swiglu", planes=NOROT, qk="none", S=S, L=2, mod="shared")))
for skip in ("id", "none"):                                    # query-key normalization, LayerNorm
    for norm in ("rms", "ln"):
        for S in (1, 2, 3):
            cases.append((f"query-key norm, {norm}", f"{'residual' if skip=='id' else 'skipless'}, swiglu, rotary", "single", dict(SC, skip=skip, norm=norm, mlp="swiglu", planes=ROT, qk="gain", S=S)))
for S in (1, 2, 3):
    cases.append(("learned skips", "swiglu", "single", dict(SC, skip="learned", mlp="swiglu", planes=NOROT, qk="none", S=S)))
for pl in (NOROT, ROT):                                        # DiT: shifts, biases, LayerNorm, own modulation per block
    for S in (1, 2, 3):
        cases.append(("adaLN-Zero with shifts and biases", f"gelu{', rotary' if pl else ''}", "single", dict(SC, norm="ln", mlp="gelu", planes=pl, qk="none", shift=True, bias=True, S=S)))
cases.append(("adaLN-Zero with shifts and biases", "gelu, rotary, computed modulation", "single", dict(SC, norm="ln", mlp="gelu", planes=ROT, qk="none", shift=True, bias=True, time="mlp", dc=4, nf=2)))
for L, kw in ((1, dict(S=5)), (2, dict(S=3)), (2, dict(S=5)), (2, dict(time="mlp", dc=3)), (2, dict(time="mlp", dc=4)), (1, dict(time="mlp", dc=4))):
    for norm in ("ln", "rms"):
        cases.append(("Qwen-Image-2.1", f"{norm}, {'computed modulation, width %d' % kw['dc'] if 'dc' in kw else 'table'}, {L} block(s)", "single", dict(L=L, norm=norm, planes=ROT, **kw)))
for L, kw in ((1, dict(S=2)), (2, dict(S=2)), (2, dict(S=3)), (2, dict(S=4)), (1, dict(time="mlp", dc=3)), (2, dict(time="mlp", dc=3))):
    cases.append(("Qwen-Image", f"{'computed modulation, width 3' if 'dc' in kw else 'table'}, {L} block(s)", "double", dict(L=L, **kw)))
for L, kw in ((1, dict(S=3)), (1, dict(S=4)), (2, dict(S=3)), (2, dict(S=4)), (1, dict(time="mlp", dc=3)), (2, dict(time="mlp", dc=4))):
    cases.append(("Wan 2.2", f"{'computed modulation, width %d' % kw['dc'] if 'dc' in kw else 'table'}, {L} block(s)", "video", dict(L=L, **kw)))

if __name__ == "__main__":
    seeds = [int(x) for x in sys.argv[1].split(",")]
    with open(sys.argv[2], "w", newline="") as f:
        w = csv.writer(f); w.writerow("group,setting,timesteps,seed,parameters,predicted,rank,s_rank,s_next,agree".split(","))
        for g, name, fam, kw in cases:
            for seed in seeds:
                mk, shp, fn, cnt = FAM[fam]
                c = mk(**kw); s = shp(c); P = md.size(s); rng = np.random.default_rng(1000 + seed); v = md.draw(s, rng, c)
                B = int(2.2 * P / (c.ntar * c.dout)) + 1
                J = md.jacobian(lambda v, i: fn(v, i, c, s), v, md.inputs(c, rng, B))
                r, _ = cnt(c); q = md.rank_at(J, r)
                w.writerow([g, name, c.S if c.time == "table" else "all", seed, P, r, q["rank"], f"{q['s_r']:.1e}", f"{q['s_next']:.1e}", int(q["rank"] == r)]); f.flush()
                print(g, "|", name, "| S =", c.S if c.time == "table" else "all", "|", P, r, q["rank"], f"{q['s_r']:.0e} {q['s_next']:.0e}", "" if q["rank"] == r else "DIFFER", flush=True)
