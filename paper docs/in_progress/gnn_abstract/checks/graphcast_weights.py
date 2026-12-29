"""The numbers of the released GraphCast in the matrices that act and in those that never act (Figure 2b).

The training (Lam et al. 2023, supplement) multiplies a matrix without gradient by 1 - 0.1 x step size at every update: 1,000 updates with a step that grows from 0 to 1e-3, 299,000 with a half-cosine back to 0, and 11,000 with 3e-7.
The code starts a matrix with m inputs with normal numbers of standard deviation 1/sqrt(m), cut at two standard deviations.
usage: python graphcast_weights.py <folder with full.npz>"""
import os, sys
import numpy as np, torch
import graphcast as gc

p, _ = gc.released(os.path.join(sys.argv[1], 'full.npz')); t = np.arange(1, 1001)/1000*1e-3; c = .5e-3*(1 + np.cos(np.pi*np.arange(1, 299001)/299000)); total = t.sum() + c.sum() + 11000*3e-7; factor = np.exp(np.log1p(-.1*np.concatenate([t, c, np.full(11000, 3e-7)])).sum())
print(f'sum of the step sizes {total:.3f}, weight decay multiplies by {factor:.3e}')
never = {'M0.w0': p['M0.w0'][:-3], 'Mx.w0': p['Mx.w0'], 'Mx.w1': p['Mx.w1'], 'Mout.w1': p['Mout.w1']}; cut = np.sqrt(1 - 2*2*np.exp(-2)/np.sqrt(2*np.pi)/0.9544997361036416)
for k, v in never.items(): s = 1/len(p[k])**.5; print(f'{k:8s} {v.numel():8d} numbers: standard deviation {float(v.std()):.3e}, start x decay {s*cut*factor:.3e};  largest {float(v.abs().max()):.3e}, start x decay {2*s*factor:.3e}')
acts = [v for k, v in p.items() if '.w' in k and k not in never] + [p['M0.w0'][-3:]]; edges = np.arange(-12, 1.01, .25)
for name, vs in (('never', never.values()), ('act', acts)): x = np.concatenate([v.abs().reshape(-1).numpy() for v in vs]); h = np.histogram(np.log10(np.maximum(x, 1e-12)), edges)[0]; print(f'{name}: {len(x)} numbers, median {np.median(x):.2e}, histogram of log10 from -12 in steps of 0.25: ' + ' '.join(map(str, h)))
