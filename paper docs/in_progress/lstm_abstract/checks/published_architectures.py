"""Small versions of three published networks of Table 2: GNMT (Wu et al. 2016), ELMo (Peters et al. 2018) and the speech recognizer of
He et al. (2018).  Measures the functional dimension, the rank of the Jacobian on a batch, and compares it with the counts of symmetries
of Appendix F.  Widths and depths are small.  Everything else follows the papers, and the code of ELMo where its paper leaves something open."""
import time
from layers import *

inf = float('inf')
clip = lambda a, bound: jnp.clip(a, -bound, bound)

def run(step, state, v): return jax.lax.scan(step, state, v)[1]
def onehot(k, vocab, shape): return np.eye(vocab)[k.integers(0, vocab, shape)]

# GNMT.  Encoder: a layer in both directions, one layer without a skip, layers with skips.  Decoder: two layers without skips, layers with
# skips.  Every decoder layer also reads the attention context, which the output of the lowest decoder layer at the previous token asks for.
# The LSTM layers have no biases and write m = o c, without tanh.  Clips: cells and hidden states at delta, logits at gamma.
def gnmt_init(k, o):
    d, V, a = o['d'], o['V'], o['hidden']; g = lambda *s: jnp.asarray(k.normal(size=s)); cell = lambda din: dict(W=g(din, 4*d), R=g(d, 4*d))
    return dict(Es=g(V, d), Et=g(V, d), enc=[cell(d), cell(d), cell(2*d)] + [cell(d) for _ in range(o['enc'] - 2)],
                dec=[cell(2*d) for _ in range(o['dec'])], att=dict(U=g(d, a), K=g(d, a), u=g(a)), D=g(d, V))

def gnmt(p, x, o):
    src, tgt = x; d, delta = o['d'], o.get('delta', inf)
    def cell(q, state, v):
        c, m = state; i, f, g, z = jnp.split(v @ q['W'] + m @ q['R'], 4); c = clip(sig(f)*c + sig(i)*jnp.tanh(z), delta); m = sig(g)*c; return (c, m), m
    zero = (jnp.zeros(d), jnp.zeros(d)); layer = lambda q, v: run(lambda s, x: cell(q, s, x), zero, v)
    e, (forward, backward, *enc), at = src @ p['Es'], p['enc'], p['att']
    h = layer(enc[0], jnp.concatenate([layer(forward, e), layer(backward, e[::-1])[::-1]], 1))
    for q in enc[1:]: h = clip(h + layer(q, h), delta)
    def lowest(state, v):
        a = jax.nn.softmax(jnp.tanh(state[1] @ at['U'] + h @ at['K']) @ at['u']) @ h; state, m = cell(p['dec'][0], state, jnp.concatenate([v, a])); return state, (m, a)
    y, a = run(lowest, zero, tgt @ p['Et'])
    for l, q in enumerate(p['dec'][1:]):
        m = layer(q, jnp.concatenate([y, a], 1)); y = m if l == 0 else clip(y + m, delta)
    return jax.nn.log_softmax(clip(y @ p['D'], o.get('gamma', inf)))

# ELMo.  A linear map with a bias writes the word vectors; real inputs take the place of its character features.  Each direction has two
# projected layers, the second one with a skip.  The two directions share the word vectors and the softmax.
def elmo_init(k, o):
    d, n = o['d'], o['n']; g = lambda *s: jnp.asarray(k.normal(size=s))
    return dict(E=g(o['din'], d), a=g(d), layers=[layer_init(k, ('lstm', dict(n=n, proj='recurrent')), d, d) for _ in range(4)], D=g(d, o['V']), bD=g(o['V']))

def elmo(p, x, o):
    layer = lambda q, v: apply(q, ('lstm', dict(n=o['n'], proj='recurrent')), v); e = x @ p['E'] + p['a']; out = []
    for (first, second), v in ((p['layers'][:2], e), (p['layers'][2:], e[::-1])):
        h = layer(first, v); out.append(jax.nn.log_softmax((h + layer(second, h)) @ p['D'] + p['bD']))
    return jnp.stack(out)

# The speech recognizer, a recurrent neural network transducer.  Encoder: projected layers without skips on real inputs; behind the second
# one, two neighboring rows are joined to one.  Prediction network: two projected layers without skips on the labels, here with label
# vectors of width e.  A hidden layer, here with tanh, joins the two outputs in front of the softmax.  The layer normalization of the published
# network is left out: it acts inside the cells, where a change of basis of the outputs m P changes nothing.
def transducer_init(k, o):
    d, n, q = o['d'], o['n'], o['joint']; g = lambda *s: jnp.asarray(k.normal(size=s)); layer = lambda din: layer_init(k, ('lstm', dict(n=n, proj='recurrent')), din, d)
    return dict(enc=[layer(w) for w in [o['din'], d, 2*d] + [d]*(o['enc'] - 3)], E=g(o['V'], o['e']), pred=[layer(o['e']), layer(d)],
                U=g(d, q), K=g(d, q), b=g(q), D=g(q, o['V']), bD=g(o['V']))

def transducer(p, x, o):
    layer = lambda q, v: apply(q, ('lstm', dict(n=o['n'], proj='recurrent')), v); h, y = x; y = y @ p['E']
    for l, q in enumerate(p['enc']): h = layer(q, h.reshape(h.shape[0]//2, -1) if l == 2 else h)
    for q in p['pred']: y = layer(q, y)
    return jax.nn.log_softmax(jnp.tanh((h @ p['U'])[:, None] + (y @ p['K'])[None] + p['b']) @ p['D'] + p['bD'])

def counted(name, o):
    """the redundant parameters that Appendix F counts, and for the speech recognizer those of the label vectors, of which its paper says nothing"""
    d = o['d']
    if name == 'GNMT': return 2*d*d + (d if o.get('gamma', inf) == inf else 0)    # word vectors of the two languages; softmax, unless the logits are clipped
    if name == 'ELMo': return 2*d*d + 2*d + 1                                     # word vectors, hidden states of both directions; shift of the word vectors; softmax
    return (o['enc'] + 2)*d*d + o['joint'] + 1 + o['e']**2 + o['e']               # the output of every layer; softmax; label vectors

# initial weights, outputs, N random inputs, and the number of rows in the output of an encoder or of one direction
nets = {'GNMT': (gnmt_init, gnmt, lambda k, N, o: (onehot(k, o['V'], (N, 3)), onehot(k, o['V'], (N, 3))), 3),
        'ELMo': (elmo_init, elmo, lambda k, N, o: k.normal(size=(N, 3, o['din'])), 3),
        'speech recognizer': (transducer_init, transducer, lambda k, N, o: (k.normal(size=(N, 4, o['din'])), onehot(k, o['V'], (N, 3))), 2)}
tests = [('GNMT', 'no clips', dict(d=2, V=7, hidden=3, enc=4, dec=4)), ('GNMT', 'clipped logits', dict(d=2, V=7, hidden=3, enc=4, dec=4, gamma=.2)),
         ('GNMT', 'all clips', dict(d=2, V=7, hidden=3, enc=4, dec=4, gamma=.2, delta=.5)), ('GNMT', 'all clips, width 3', dict(d=3, V=9, hidden=4, enc=3, dec=3, gamma=.2, delta=.5)),
         ('ELMo', 'width 2', dict(d=2, n=3, din=4, V=5)), ('ELMo', 'width 3', dict(d=3, n=4, din=4, V=6)),
         ('speech recognizer', 'four encoder layers', dict(d=2, n=3, din=3, enc=4, V=6, e=2, joint=3)),
         ('speech recognizer', 'five encoder layers', dict(d=2, n=2, din=3, enc=5, V=6, e=2, joint=3))]

if __name__ == '__main__':
    t = time.time(); good = 0; print(f'{"network":42s} {"Params":>6s} {"redundant":>9s} {"counted":>8s}   s_r      s_(r+1)')
    for i, (name, version, o) in enumerate(tests):
        init, f, batch, rows = nets[name]; k = np.random.default_rng(3000 + i); p = init(k, o); P = ravel_pytree(p)[0].size
        X = jax.tree.map(jnp.asarray, batch(k, 5*P//(rows*o['d']), o)); r, a, b = rank(singular_values(jacobian(p, X, lambda p, x: f(p, x, o))))
        good += P - r == counted(name, o)
        print(f'{name + ", " + version:42s} {P:6d} {P - r:9d} {counted(name, o):8d}   {a:.1e}  {b:.1e}{"" if P - r == counted(name, o) else "   ***"}', flush=True)
    print(f'{good} of {len(tests)} agree\n{time.time() - t:.0f} s')
