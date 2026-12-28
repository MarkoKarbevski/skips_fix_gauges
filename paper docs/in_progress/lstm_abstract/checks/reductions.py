"""Applies the reductions of Appendix D to small stacks with random weights, counts the entries that they fix, and compares the outputs
before and after.  Fixed entries: zeros and ones of an identity block (without normalization), zeros below the diagonal of a triangular
block (behind an RMSNorm), input gate biases of an sLSTM, one column of the values, one block of the keys and the gains of an mLSTM."""
import time
from count_redundant import *

def segments(layers, skips):
    """for every hidden state the number of its segment"""
    out = [0]
    for skip in skips: out.append(out[-1] if skip == 'identity' else out[-1] + 1)
    return out

def change_basis(p, layers, skips, segment, G):
    """replaces every hidden state h of a segment by h G"""
    q = jax.tree_util.tree_map(lambda a: a, p); q = dict(q, layers=[dict(l) for l in p['layers']], A=list(p['A'])); s = segments(layers, skips); inv = jnp.linalg.inv(G)
    if s[0] == segment: q['E'] = q['E'] @ G
    for l, (kind, o) in enumerate(layers):
        w = q['layers'][l]
        if s[l] == segment:
            if kind == 'mlstm':
                for M in 'QKV': w[M] = inv @ w[M]
                w['G'] = inv @ w['G']; w['wi'] = w['wi'] @ inv.T; w['wf'] = w['wf'] @ inv.T
            else: w['W'] = inv @ w['W']
            if skips[l] == 'learned': q['A'][l] = inv @ q['A'][l]
        if s[l+1] == segment:
            if kind == 'mlstm': w['O'] = w['O'] @ G
            else:
                w['P'] = w['P'] @ G
                if o.get('proj') == 'recurrent': w['R'] = inv @ w['R']
            if skips[l] == 'learned': q['A'][l] = q['A'][l] @ G
    if s[-1] == segment and 'D' in q: q['D'] = inv @ q['D']
    return q

def normal_form(M, norm):
    """the change of basis that makes the first d rows of M the identity or, if it has to be orthogonal, lower triangular; and the number of fixed entries"""
    d = M.shape[1]; B = np.asarray(M)[:d]
    if not norm: return jnp.asarray(np.linalg.inv(B)), d*d
    Q, _ = np.linalg.qr(B.T); return jnp.asarray(Q), d*(d-1)//2

def reduce(p, layers, skips, norm, words):
    """returns the reduced weights and the number of fixed entries"""
    fixed = 0; s = segments(layers, skips); free = free_segments(layers, skips)
    for g, ok in enumerate(free):
        if not ok: continue
        l = s.index(g)                                  # the first hidden state of the segment
        if l == 0 and words and skips[0] is None and layers[0][0] == 'lstm' and not norm:
            W, b = p['layers'][0]['W'], p['layers'][0]['b']; n = layers[0][1]['n']; d = W.shape[0]; Wz, bz = W[:, 3*n:3*n+d], b[3*n:3*n+d]      # the weights of the cell input, for d cells
            p = change_basis(p, layers, skips, 0, Wz); p['E'] = p['E'] + bz; p['layers'][0]['b'] = p['layers'][0]['b'] - bz @ p['layers'][0]['W']; fixed += d*d + d
            assert np.allclose(p['layers'][0]['W'][:, 3*n:3*n+d], np.eye(d)) and np.allclose(p['layers'][0]['b'][3*n:3*n+d], 0)
        else:
            M = p['E'] if l == 0 else p['layers'][l-1]['P' if layers[l-1][0] != 'mlstm' else 'O']; G, k = normal_form(M, norm); p = change_basis(p, layers, skips, g, G); fixed += k
    for (kind, o), w in zip(layers, p['layers']):
        if kind == 'slstm': w['b'] = w['b'].at[:o['n']].set(0.); fixed += o['n']
        if kind == 'mlstm':
            H, dk, dv = o['H'], o['dk'], o['dv']
            if not o.get('cap'): w['K'] = w['K']*jnp.exp(w['bi'])[:, None, None]; w['bi'] = 0*w['bi']; fixed += H
            K = w['K'][:, :dk]; w['Q'] = jnp.einsum('hij,hkj->hik', w['Q'], K); w['K'] = jnp.einsum('hij,hjk->hik', w['K'], jnp.linalg.inv(K)); fixed += H*dk**2
            if o.get('norm'): w['V'] = w['V'] - w['V'][:, :, :1]; fixed += H*w['V'].shape[1]
            if o.get('gains'): w['O'] = w['gain'][:, None]*w['O']; w['gain'] = 0*w['gain'] + 1; fixed += H*dv
            elif not o.get('norm'): c = w['V'][:, 0]; w['V'] = w['V']/c[:, None]; w['O'] = c.reshape(-1)[:, None]*w['O']; fixed += H*dv
    return p, fixed

def run(title, tests, words=None, T=4, **o):
    print(f'\n{title}\n{"network":58s} {"norm":5s} {"Params":>6s} {"fixed":>6s} {"redundant":>9s}   change of the output'); good = n = 0; worst = 0.
    for i, (name, d, layers, skips) in enumerate(tests):
        for norm in (False, True):
            if words and norm: continue
            k = np.random.default_rng(5000 + 10*i + norm); vocab = words or d + 2; p = stack_init(k, vocab, d, d + 1, layers, skips); P = ravel_pytree(p)[0].size
            X = jnp.asarray(np.eye(vocab)[k.integers(0, vocab, (50, T))] if words else k.normal(size=(50, T, vocab))); q, fixed = reduce(p, layers, skips, norm, bool(words))
            f = jax.vmap(lambda x, w: stack(w, x, layers, skips, norm), (0, None)); a, b = f(X, p), f(X, q); err = float(jnp.abs(a - b).max()/jnp.abs(a).max())
            e = redundant(d, layers, skips, norm, words=bool(words)); ok = fixed == e and err < 1e-10; good += ok; n += 1; worst = max(worst, err)
            print(f'{name:58s} {"RMS" if norm else "none":5s} {P:6d} {fixed:6d} {e:9d}   {err:.1e}{"" if ok else "   ***"}', flush=True)
    print(f'{good} of {n} agree; largest change {worst:.1e}'); return good, n

if __name__ == '__main__':
    r = [run('Stacks of LSTM layers', theorem), run('GRU and sLSTM layers', others), run('mLSTM layers', memory), run('Stacks that read words, no skip at the first layer', [t for t in theorem if t[3][0] is None], words=9)]
    print(f'\nall networks: {sum(a for a, _ in r)} of {sum(b for _, b in r)} agree')
