"""Applies the lossless reductions to the test networks: counts the entries that they fix and compares the outputs before and after.
An entry counts as fixed if it has the same value after the reduction of two independent draws of the weights."""
import numpy as np
from layers import *
from count_redundant import residual, skipless

def scale_columns(q, W, others, f):
    """multiplies the columns of q[W] by f and divides the entries or rows of the other matrices by f"""
    q[W] = q[W] * f
    for name, axis in others: q[name] = q[name] / (f[:, None] if axis == 0 else f)
def inside(kind, c, q):
    """the maps inside one layer; returns the number of entries that they fix"""
    n = 0
    if kind == 'attn':
        H, h, G, r = c['H'], c['h'], c.get('G', c['H']), c.get('rot', 0)
        if c.get('gate'):                                        # first row of the values: 1
            f = q['V'][0]; q['V'] = q['V'] / f
            q['O'] = q['O'] * np.repeat(f.reshape(G, h), H // G, 0).reshape(-1)[:, None]; n += G*h
        if c.get('qknorm'):                                      # gains of the keys: 1, in a rotated pair the first one
            m = q['gk'].copy(); m[1:r:2] = m[0:r:2]; q['gk'] = q['gk'] / m; q['gq'] = q['gq'] * m; n += h - r//2
        if not c.get('gate'):
            for i in range(H):
                s = slice(i*h, (i+1)*h)
                if r == 0: K = np.linalg.inv(q['Q'][:h, s]); q['Q'][:, s] = q['Q'][:, s] @ K; q['K'][:, s] = q['K'][:, s] @ np.linalg.inv(K).T; n += h*h
                else:                                            # all coordinates rotated: first row of the queries (1, 0, ..., 1, 0)
                    K = np.zeros((h, h))
                    for j in range(0, h, 2): a, b = q['Q'][0, i*h+j], q['Q'][0, i*h+j+1]; K[j:j+2, j:j+2] = np.array([[a, -b], [b, a]]) / (a*a + b*b)
                    q['Q'][:, s] = q['Q'][:, s] @ K; q['K'][:, s] = q['K'][:, s] @ np.linalg.inv(K).T; n += h
                B = q['V'][:h, s].copy(); q['V'][:, s] = q['V'][:, s] @ np.linalg.inv(B); q['O'][s] = B @ q['O'][s]; n += h*h
    elif kind == 'mlp' and 'V' in q:
        f = q['V'][0].copy(); q['V'] = q['V'] / f; q['O'] = q['O'] * f[:, None]; n += len(f)
    elif kind == 'delta':
        for W, k in (('Q', 'cq'), ('K', 'ck'), ('V', 'cv')):     # first tap of every kernel: 1
            f = q[k][0].copy(); q[W] = q[W] * f; q[k] = q[k] / f; n += len(f)
        q['O'] = q['O'] * np.tile(q['g'], c.get('Hv', c['H']))[:, None]; n += len(q['g']); q['g'] = np.ones_like(q['g'])
        for a, b, r in (('a1', 'a2', c['rank']), ('z1', 'z2', c['grank'])):
            if r: Y = q[a][:r].copy(); q[a] = q[a] @ np.linalg.inv(Y); q[b] = Y @ q[b]; n += r*r
        if c['decay'] == 'bounded':                              # scale of the decays: 1
            f = np.repeat(np.exp(q['A']), c['h']); q['a2' if c['rank'] else 'a'] *= f; q['ab'] = q['ab'] * f; n += len(q['A']); q['A'] = np.zeros_like(q['A'])
    elif kind == 'mamba2':
        f = q['kx'][0].copy(); q['X'] = q['X'] * f; q['kx'] = q['kx'] / f; n += len(f)
        q['O'] = q['O'] * q['g'][:, None]; n += len(q['g']); q['g'] = np.ones_like(q['g'])
    elif kind == 'mamba3':
        f = q['D'][0]; q['D'] = q['D'] / f; q['gC'] = q['gC'] / f; q['bC'] = q['bC'] / f; q['X'] = q['X'] * f; n += 1
        m = q['gB'].copy(); m[1:c['rot']:2] = m[0:c['rot']:2]; n += len(m) - c['rot']//2
        q['gB'] = q['gB'] / m; q['bB'] = q['bB'] / m; q['gC'] = q['gC'] * m; q['bC'] = q['bC'] * m
        if c.get('norm'): q['O'] = q['O'] * q['g'][:, None]; n += len(q['g']); q['g'] = np.ones_like(q['g'])
        else: f = q['X'][0].copy(); q['X'] = q['X'] / f; q['O'] = q['O'] * f[:, None]; n += len(f)
    return n
READS = dict(attn=['Q', 'K', 'V', 'Z'], mlp=['W', 'V'], delta=['Q', 'K', 'V', 'b', 'a', 'a1', 'z', 'z1'], mamba2=['X', 'Z', 't'], mamba3=['X', 'Z', 'B', 'C', 't', 'a', 'l', 'th'])
def basis(M, norm, columns):
    """G with G^-1 M (columns) or M G (rows) equal to the identity, or triangular with an orthogonal G"""
    if columns: return np.linalg.qr(M)[0] if norm else M
    return np.linalg.qr(M.T)[0] if norm else np.linalg.inv(M)
def reduce(p, layers, skip, norm):
    p = jax.tree_util.tree_map(lambda x: np.array(x), p); d = p['E'].shape[1]; g = d*(d-1)//2 if norm else d*d; n = 0
    read = lambda i, G: [p['L'][i].__setitem__(w, np.linalg.inv(G) @ p['L'][i][w]) for w in READS[layers[i][0]] if w in p['L'][i]] if i < len(layers) else p.__setitem__('D', np.linalg.inv(G) @ p['D'])
    if skip:
        G = basis(p['D'][:, :d].copy(), norm, True); p['E'] = p['E'] @ G; read(len(layers), G); n += g
        for i, (k, c) in enumerate(layers): read(i, G); p['L'][i]['O'] = p['L'][i]['O'] @ G; n += inside(k, c, p['L'][i])
    else:
        G = basis(p['E'][:d].copy(), norm, False); p['E'] = p['E'] @ G; read(0, G); n += g
        for i, (k, c) in enumerate(layers):
            n += inside(k, c, p['L'][i]); G = basis(p['L'][i]['O'][:d].copy(), norm, False); p['L'][i]['O'] = p['L'][i]['O'] @ G; read(i + 1, G); n += g
    return p, n

def fixed(q, r):
    """the number of entries that agree in two reduced networks"""
    return sum(int((np.abs(np.asarray(a) - np.asarray(b)) < 1e-9).sum()) for a, b in zip(jax.tree_util.tree_leaves(q), jax.tree_util.tree_leaves(r)))

if __name__ == '__main__':
    worst = 0; good = m = 0
    for tests, skip in ((residual, True), (skipless, False)):
        for i, (name, d, layers) in enumerate(tests):
            for norm in (False, True):
                k = np.random.default_rng(1000 + 100*skip + 10*i + norm); p = init(k, d + 1, d, d + 1, layers); x = jnp.asarray(k.normal(size=(200, 6, d + 1)))
                q, n = reduce(p, layers, skip, norm); f = jax.jit(jax.vmap(lambda p, x: net(p, x, layers, skip, norm), (None, 0)))
                n_fixed = fixed(q, reduce(init(np.random.default_rng(5000 + 100*skip + 10*i + norm), d + 1, d, d + 1, layers), layers, skip, norm)[0])
                y, z = f(p, x), f(jax.tree_util.tree_map(jnp.asarray, q), x); e = float(jnp.max(jnp.abs(y - z)) / jnp.max(jnp.abs(y)))
                ok = n == n_fixed == redundant(d, layers, skip, norm) and e < 1e-9; good += ok; m += 1; worst = max(worst, e)
                print(f'{"skips" if skip else "no skips":9s} {name:46s} {"RMS" if norm else "none":5s} fixed entries {n_fixed:4d}, predicted {redundant(d, layers, skip, norm):4d}, largest change of an output {e:.1e}{"" if ok else "   ***"}')
    print(f'{good} of {m} networks: as many fixed entries as redundant parameters, same outputs; largest relative change {worst:.1e}')
