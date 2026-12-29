"""The three released GraphCast models: which parameters never act, and the removal of all redundant ones.

The forecast of the original and of the reduced parameters is compared in 64 bit on a small random globe with random inputs.
usage: python graphcast_released.py <folder with full.npz, operational.npz, small.npz> [folder for the reduced parameters in 32 bit]
The files are the public ones of https://console.cloud.google.com/storage/browser/dm_graphcast (folder graphcast/params)."""
import os, sys, time
import numpy as np, torch
import graphcast as gc

torch.set_num_threads(2)
print('parameters: in the file | never act | basis | all redundant    change: largest difference of an output number divided by the largest output number')
for name in ('full', 'operational', 'small'):
    t = time.time(); path = os.path.join(sys.argv[1], name + '.npz'); p, old = gc.released(path); d, (F, _), C = p['G0.scale'].shape[0], p['G0.w0'].shape, p['out.b1'].shape[0]; L = sum(k.startswith('be') and k.endswith('scale') for k in p); N = sum(v.numel() for v in p.values()); have = [k for k in p if k.startswith('Mout')]
    for k, v in gc.shapes(d, L, F, C).items():
        if k not in p: p[k] = torch.zeros(v, dtype=torch.float64)                             # the unused output layers of the mesh nodes are not all in the files
    never = {'M0.w0, inputs that are zero': p['M0.w0'][:-3], **{k: p[k] for k in p if k.startswith('Mx') or k in have}}; q, fixed = gc.reduce(p, L); k = {a: int(v.sum()) for a, v in fixed.items()}; a = sum(v.numel() for v in never.values()); b = sum(v for n, v in k.items() if not n.startswith(('Mx', 'Mout'))) - never['M0.w0, inputs that are zero'].numel(); want = gc.count(d, L, F, C)[1]
    g = gc.random_globe(500, 200); X = torch.randn(500, F - 3, dtype=torch.float64, generator=torch.Generator().manual_seed(1)); y, z = gc.forward(p, g, X, L), gc.forward(q, g, X, L); y32 = gc.forward({n: v.float().double() for n, v in q.items()}, g, X, L); ok = all(bool(((q[n] == 0) | (q[n] == 1))[fixed[n]].all()) for n in q)
    print(f'{name:12s} {N:,} | {a:,} | {b:,} (counted {want:,}) | {a + b:,} = {100*(a + b)/N:.1f} %    change {float((y - z).abs().max()/y.abs().max()):.0e}, after rounding to 32 bit {float((y - y32).abs().max()/y.abs().max()):.0e}; {"every fixed entry is 0 or 1" if ok else "FIXED ENTRIES DIFFER"}   {time.time() - t:.0f} s', flush=True)
    M, (n0, b0) = sum(v.numel() for v in p.values()), gc.count(d, L, F, C); print(f'             with both layers that turn mesh nodes into numbers: {M:,} parameters, {n0:,} never act, {n0 + b0:,} redundant = {100*(n0 + b0)/M:.1f} %')
    for n, v in never.items(): print(f'             {n:30s} {v.numel():9,d} numbers, largest {float(v.abs().max()):.1e}')
    used = torch.cat([v.abs().reshape(-1) for n, v in p.items() if n.endswith(('w0', 'w1')) and not n.startswith(('Mx', 'Mout', 'M0'))]); print(f'             the matrices that act: median {float(used.median()):.1e}, largest {float(used.max()):.1e}', flush=True)
    if len(sys.argv) > 2:
        f = np.load(path, allow_pickle=False); back = {v: k for k, v in old.items()}; out = {n: f[n] for n in f.files}; np.savez(os.path.join(sys.argv[2], name + '_reduced.npz'), **{n: q[back[n]].float().numpy() if n in back else v for n, v in out.items()})
        rnd = {n: v.float().clone() for n, v in p.items()}; [rnd[n].normal_() for n in rnd if n.startswith(('Mx', 'Mout'))]; rnd['M0.w0'][:-3].normal_(); np.savez(os.path.join(sys.argv[2], name + '_random.npz'), **{n: rnd[back[n]].numpy() if n in back else v for n, v in out.items()})
