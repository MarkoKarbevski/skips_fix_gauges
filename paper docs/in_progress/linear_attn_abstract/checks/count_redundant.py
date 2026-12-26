"""Measures the functional dimension of small networks (the rank of the Jacobian of the outputs in the parameters, on a
batch) and compares it with the predicted number.  The rank on any batch is at most the functional dimension.  The batch has
twice as many outputs as parameters, and six times as many for the networks at the edges of the scope: with two tokens and
two channels in the layer, one input gives few independent equations."""
import sys, time
from layers import *

gdn  = ('delta', dict(GDN, H=2, h=2, hv=2));              gdn2v = ('delta', dict(GDN, H=1, Hv=2, h=2, hv=2))
gdns = ('delta', dict(GDN, H=2, h=2, hv=2, gate='sigmoid'))
kda  = ('delta', dict(KDA, H=2, h=2, hv=2, rank=2, grank=2)); k3 = ('delta', dict(KDA, H=2, h=2, hv=2, rank=2, decay='bounded'))
m2   = ('mamba2', dict(H=2, P=2, n=2));                   m2g = ('mamba2', dict(H=2, P=2, n=2, G=2))
m3   = ('mamba3', dict(H=2, P=2, n=3, rot=2));            m3n = ('mamba3', dict(H=2, P=2, n=3, rot=2, norm=True))
at   = ('attn', dict(H=2, h=2));                          rot = ('attn', dict(H=2, h=2, rot=2))
ga   = ('attn', dict(H=4, G=2, h=2, gate=True, qknorm=True, rot=2)); ga3 = ('attn', dict(H=2, h=3, gate=True, qknorm=True, rot=2))
sw   = ('mlp', dict(m=5, act='swiglu')); ge = ('mlp', dict(m=5, act='gelu')); gg = ('mlp', dict(m=5, act='geglu')); ta = ('mlp', dict(m=5, act='tanh'))

residual = [('Gated DeltaNet, two value heads per key head', 4, [gdn2v]), ('Gated DeltaNet, sigmoid gate', 4, [gdns]), ('Kimi Delta Attention', 4, [kda]),
  ('Kimi Delta Attention of K3', 4, [k3]), ('Mamba-2', 4, [m2]), ('Mamba-2, two groups', 4, [m2g]), ('Mamba-3', 5, [m3]), ('Mamba-3, output norm', 5, [m3n]),
  ('gated attention, grouped', 4, [ga]), ('gated attention, partly rotary', 4, [ga3]),
  ('GDN, SwiGLU, gated attention, SwiGLU', 4, [gdn2v, sw, ga, sw]), ('KDA, SwiGLU, attention, SwiGLU', 4, [kda, sw, at, sw]),
  ('KDA of K3, GELU, rotary attention, GELU', 4, [k3, ge, rot, ge]), ('Mamba-2, GeGLU, attention, GeGLU', 4, [m2, gg, at, gg]),
  ('Mamba-3, SwiGLU, attention, SwiGLU', 5, [m3n, sw, at, sw]), ('GDN, KDA, tanh', 4, [gdn, kda, ta]), ('Mamba-2, Mamba-3, GDN', 5, [m2, m3, gdn2v])]
skipless = [('Gated DeltaNet, twice', 4, [gdn, gdn]), ('Gated DeltaNet, SwiGLU', 4, [gdns, sw]), ('Kimi Delta Attention, twice', 4, [kda, kda]),
  ('KDA of K3, attention', 4, [k3, at]), ('Mamba-2, twice', 4, [m2, m2]), ('Mamba-2, attention, GELU', 4, [m2, at, ge]),
  ('Mamba-3, twice', 4, [('mamba3', dict(H=2, P=2, n=2, rot=2)), ('mamba3', dict(H=2, P=2, n=2, rot=2, norm=True))]),
  ('GDN, gated attention', 4, [gdn, ga]), ('KDA, Mamba-3, SwiGLU', 4, [kda, ('mamba3', dict(H=2, P=2, n=2, rot=2)), sw])]
def head(h):
    """softmax attention with one head, turned into Kimi Delta Attention one component at a time"""
    c = dict(PLAIN, H=1, h=h, hv=h); rows = [('softmax attention', [('attn', dict(H=1, h=h))])]
    for name, new in [('no softmax', {}), ('forget gate per head', dict(decay='head')), ('delta rule', dict(delta=True, beta=True)), ('output gate', dict(gate='sigmoid')),
                      ('normalized q and k', dict(l2=True)), ('forget gate per channel', dict(decay='channel')), ('SiLU on q, k, v', dict(act='silu')),
                      ('convolution', dict(ker=2)), ('output RMSNorm with gain', dict(norm=True))]:
        c = dict(c, **new); rows.append((name, [('delta', c)]))
    return rows
erase = [('Gated DeltaNet-2', 4, [('delta', dict(GDN, H=1, h=2, hv=2, decay='channel', erase=True, beta=False))]),
         ('GDN-2, SwiGLU, attention, SwiGLU', 4, [('delta', dict(GDN, H=1, h=2, hv=2, decay='channel', erase=True, beta=False)), sw, at, sw])]

trained = [(f'{"trained transition" if tr else "transition I"}, {H} head{"s"[:H-1]} of width {h}', 4, [('delta', dict(PLAIN, H=H, h=h, hv=h, trans=tr))]) for H, h in ((1, 2), (1, 3), (2, 2)) for tr in (False, True)]

m3e  = lambda **k: ('mamba3', dict(dict(H=1, P=2, n=2, rot=2), **k)); de = lambda c, **k: ('delta', dict(c, **dict(dict(H=1, h=2, hv=2), **k)))
gae  = ('attn', dict(H=2, h=2, G=1, gate=True, qknorm=True, rot=2))
# the shortest sequences and the smallest widths that the theorems allow: (name, d, layers, tokens, skips); batches six times the parameters
edges = [('GDN, 2 taps, 2 tokens', 4, [de(GDN, Hv=2)], 2, True), ('GDN, 3 taps, 3 tokens', 4, [de(GDN, ker=3)], 3, True), ('GDN, values of width 1', 4, [de(GDN, Hv=2, hv=1)], 2, True), ('GDN, keys of width 1', 4, [de(GDN, H=2, h=1)], 2, True), ('KDA, width 1', 4, [de(KDA, H=2, h=1, hv=1, rank=1, grank=1)], 2, True),
  ('KDA, rank d', 3, [de(KDA, h=4, hv=4, rank=3, grank=3)], 2, True), ('KDA, rank 1', 4, [de(KDA, rank=1, grank=1)], 2, True), ('KDA of K3, 2 tokens', 4, [de(KDA, H=2, rank=1, decay='bounded')], 2, True),
  ('Mamba-2, all widths 1', 4, [('mamba2', dict(H=2, P=1, n=1))], 2, True), ('Mamba-2, one head', 4, [('mamba2', dict(H=1, P=2, n=2))], 2, True),
  ('Mamba-3, d_k + d_R/2 = d', 4, [m3e(P=4, n=3)], 2, True), ('Mamba-3, output norm, d_k + d_R/2 = d', 3, [m3e(P=3, norm=True)], 2, True), ('Mamba-3, all channels rotated', 6, [m3e(n=4, rot=4)], 2, True),
  ('gated attention, rotary, 3 tokens', 4, [gae], 3, True), ('gated attention, 2 tokens', 4, [('attn', dict(H=2, h=2, gate=True, qknorm=True))], 2, True),
  ('GDN twice, d channels', 4, [de(GDN, Hv=2), de(GDN, H=2)], 2, False), ('Mamba-3, Mamba-2, d channels', 4, [m3e(H=2), ('mamba2', dict(H=2, P=2, n=2))], 2, False),
  ('gated attention, KDA, d channels', 4, [gae, de(KDA, H=2, rank=1, grank=1)], 3, False)]

def run(title, tests, seeds, out):
    print(f'\n{title}\n{"network":46s} {"norm":5s} {"Params":>6s} {"measured fd":>11s} {"predicted fd":>12s}   s_r      s_(r+1)'); good = n = 0
    for name, d, layers, skip, norm, seed, *T in tests:
        P, s = singular_values(seed, d + 1, d, d + 1, layers, T=(T or [4])[0], skip=skip, norm=norm, over=6. if T else 2.); r, a, b = rank(s); e = P - redundant(d, layers, skip, norm)
        good += r == e; n += 1; out.append((title, P, r, e, a, b)); print(f'{name:46s} {"RMS" if norm else "none":5s} {P:6d} {r:11d} {e:12d}   {a:.1e}  {b:.1e}{"" if r == e else "   ***"}', flush=True)
    print(f'{good} of {n} agree'); return good, n

if __name__ == '__main__':
    t = time.time(); out = []
    run('Residual networks', [(m, d, l, True, nb, 10*i + nb) for i, (m, d, l) in enumerate(residual) for nb in (False, True)], None, out)
    run('Skipless networks', [(m, d, l, False, nb, 100 + 10*i + nb) for i, (m, d, l) in enumerate(skipless) for nb in (False, True)], None, out)
    run('Edges of the scope: the shortest sequences and the smallest widths; the last three without skips', [(m, d, l, sk, nb, 700 + 10*i + nb, T) for i, (m, d, l, T, sk) in enumerate(edges) for nb in (False, True)], None, out)
    run('One residual layer with one head, built up one component at a time', [(f'{m}, width {h}', h + 2, l, True, True, 200 + 10*i + h) for h in (2, 3, 4) for i, (m, l) in enumerate(head(h))], None, out)
    run('Gated DeltaNet-2 (not proven)', [(m, d, l, True, nb, 300 + 10*i + nb) for i, (m, d, l) in enumerate(erase) for nb in (False, True)], None, out)
    run('Linear attention without activations, with the transition I or a trained one that is the same for all tokens (not proven)', [(m, d, l, True, nb, 400 + 10*i + nb) for i, (m, d, l) in enumerate(trained) for nb in (False, True)], None, out)
    a, b = min(o[4]/o[5] for o in out), max(o[5] for o in out)
    print(f'\nall networks: {sum(o[2] == o[3] for o in out)} of {len(out)} agree; Params from {min(o[1] for o in out)} to {max(o[1] for o in out)}; smallest gap s_r/s_(r+1) = {a:.1e}; largest s_(r+1) = {b:.1e}')
    print(f'{time.time() - t:.0f} s')
