"""Measures the functional dimension of small stacks (the rank of the Jacobian of the outputs in the parameters, on a batch) and
compares it with the predicted number.  The rank on any batch is at most the functional dimension.  Sequences have two or three
tokens, and the batches have several times as many outputs as the network has parameters."""
import time
from layers import *

def lstm(n, proj=None, **o): return ('lstm', dict(n=n, proj=proj, **o))
def slstm(n, proj=None): return ('slstm', dict(n=n, proj=proj))
def gru(n): return ('gru', dict(n=n))
def mlstm(H, dk, dv, **o): return ('mlstm', dict(H=H, dk=dk, dv=dv, **o))
I, A, O = 'identity', 'learned', None

# (name, d, layers, skips)
theorem = [
  ('plain, no skips', 3, [lstm(3)]*3, [O, O, O]), ('plain, identity skips', 3, [lstm(3)]*3, [I, I, I]), ('plain, learned skips', 3, [lstm(3)]*3, [A, A, A]),
  ('recurrent projection, no skips', 3, [lstm(4, 'recurrent')]*3, [O, O, O]), ('recurrent projection, identity skips', 3, [lstm(4, 'recurrent')]*3, [I, I, I]),
  ('recurrent projection, learned skips', 3, [lstm(4, 'recurrent')]*2, [A, A]),
  ('projection of the output, no skips', 3, [lstm(4, 'output')]*2, [O, O]), ('projection of the output, identity skips', 3, [lstm(4, 'output')]*2, [I, I]),
  ('projection of the output, learned skips', 3, [lstm(4, 'output')]*2, [A, A]),
  ('one plain layer among projected ones, identity skips', 3, [lstm(4, 'recurrent'), lstm(3), lstm(4, 'output')], [I, I, I]),
  ('the same without skips', 3, [lstm(4, 'recurrent'), lstm(3), lstm(4, 'output')], [O, O, O]),
  ('skip at the second layer only, projected', 3, [lstm(4, 'recurrent')]*2, [O, I]), ('skip at the second layer only, plain', 3, [lstm(3)]*2, [O, I]),
  ('skips from the third layer on, plain', 2, [lstm(2)]*4, [O, O, I, I]), ('learned, no and identity skip, projected', 2, [lstm(3, 'recurrent')]*3, [A, O, I]),
  ('peepholes, plain, no skips', 3, [lstm(3, peep=True)]*2, [O, O]), ('peepholes, projected, identity skips', 3, [lstm(4, 'recurrent', peep=True)]*2, [I, I])]
others = [
  ('GRU, no skips', 3, [gru(3)]*2, [O, O]), ('GRU, identity skips', 3, [gru(3)]*2, [I, I]), ('GRU and projected LSTM, identity skips', 3, [gru(3), lstm(4, 'recurrent')], [I, I]),
  ('sLSTM, no skips', 3, [slstm(3)]*2, [O, O]), ('sLSTM, identity skips', 3, [slstm(3)]*2, [I, I]), ('sLSTM with recurrent projection, identity skips', 3, [slstm(4, 'recurrent')]*2, [I, I]),
  ('sLSTM with recurrent projection, no skips', 3, [slstm(4, 'recurrent')]*2, [O, O])]
edges = [
  ('width 1, plain', 1, [lstm(1)]*2, [O, O]), ('width 1, plain, identity skips', 1, [lstm(1)]*2, [I, I]), ('width 1, one projected cell', 1, [lstm(1, 'recurrent')]*2, [O, O]),
  ('width 1, one projected cell, identity skips', 1, [lstm(1, 'recurrent')]*2, [I, I]), ('width 2, plain', 2, [lstm(2)]*2, [O, O]), ('width 2, plain, identity skips', 2, [lstm(2)]*2, [I, I]),
  ('as many projected cells as channels', 2, [lstm(2, 'recurrent')]*2, [O, O]), ('the same, identity skips', 2, [lstm(2, 'recurrent')]*2, [I, I]), ('GRU, width 1', 1, [gru(1)]*2, [I, I]),
  ('sLSTM, width 1', 1, [slstm(1)]*2, [I, I])]
memory = [
  ('mLSTM, no normalization, no cap', 3, [mlstm(1, 2, 3)], [I]), ('mLSTM, no normalization, soft cap', 3, [mlstm(1, 2, 3, cap=3.)], [I]),
  ('mLSTM, normalized heads, no cap', 3, [mlstm(1, 2, 3, norm=True)], [I]), ('mLSTM of xLSTM 7B', 3, [mlstm(1, 2, 3, norm=True, gains=True, cap=3.)], [I]),
  ('mLSTM of xLSTM 7B, two heads', 3, [mlstm(2, 2, 3, norm=True, gains=True, cap=3.)], [I]), ('mLSTM of xLSTM 7B, two layers', 3, [mlstm(1, 2, 3, norm=True, gains=True, cap=3.)]*2, [I, I]),
  ('mLSTM of xLSTM 7B, no skips', 3, [mlstm(1, 2, 3, norm=True, gains=True, cap=3.)]*2, [O, O]), ('mLSTM and sLSTM, identity skips', 3, [mlstm(1, 2, 3, norm=True, gains=True, cap=3.), slstm(3)], [I, I])]
two = [('two projections, 1 and 2 channels, no skips', 3, [lstm(4, 1)]*2, [O, O]), ('the same, identity skips', 3, [lstm(4, 1)]*2, [I, I]), ('two projections, 2 and 1 channels, no skips', 3, [lstm(4, 2)]*2, [O, O])]
widths = [('widths 2, 4, 4, 2', 2, [lstm(4), lstm(4), lstm(2)], [O]*3), ('widths 3, 3, 1', 3, [lstm(3), lstm(1)], [O]*2), ('widths 1, 3, 2', 1, [lstm(3), lstm(2)], [O]*2)]

def measure(seed, d, layers, skips, norm=False, T=3, over=4., words=None, dout=None, **o):
    k = np.random.default_rng(seed); vocab = words or d + 2; dout = dout or d + 1; net = dict(tied=o.get('tied', False), readout_bias=o.get('readout_bias', False))
    p = stack_init(k, vocab, d, dout, layers, skips, **net); P = ravel_pytree(p)[0].size; n = int(np.ceil(over*P/(T*(vocab if o.get('tied') else dout)))) + 2
    X = jnp.asarray(np.eye(vocab)[k.integers(0, vocab, (n, T))] if words else k.normal(size=(n, T, vocab)))
    r, a, b = rank(singular_values(jacobian(p, X, lambda p, x: stack(p, x, layers, skips, norm, softmax=o.get('softmax', False)))))
    return P, r, P - redundant(d, layers, skips, norm, words=bool(words), softmax=o.get('softmax', False), **net), a, b

def run(title, tests, out, norms=(False, True), **o):
    """tests: (name, d, layers, skips) and, if needed, a dictionary of further options"""
    print(f'\n{title}\n{"network":58s} {"norm":5s} {"Params":>6s} {"measured fd":>11s} {"predicted fd":>12s}   s_r      s_(r+1)'); good = n = 0
    for i, (name, d, layers, skips, *more) in enumerate(tests):
        for norm in norms:
            P, r, e, a, b = measure(1000 + 10*i + norm, d, layers, skips, norm, **dict(o, **(more[0] if more else {}))); good += r == e; n += 1; out.append((P, r, e, a, b))
            print(f'{name:58s} {"RMS" if norm else "none":5s} {P:6d} {r:11d} {e:12d}   {a:.1e}  {"full rank" if r == P else f"{b:.1e}"}{"" if r == e else "   ***"}', flush=True)
    print(f'{good} of {n} agree')

def summary(out, t):
    gaps = [a/b for P, r, e, a, b in out if r < P]
    print(f'\nall networks: {sum(o[1] == o[2] for o in out)} of {len(out)} agree; Params from {min(o[0] for o in out)} to {max(o[0] for o in out)}; smallest gap s_r/s_(r+1) = {min(gaps):.1e}; '
          f'smallest s_r = {min(o[3] for o in out):.1e}; largest s_(r+1) = {max(o[4] for o in out if o[1] < o[0]):.1e}\n{time.time() - t:.0f} s')

if __name__ == '__main__':
    t = time.time(); out = []
    run('Stacks of LSTM layers, three tokens', theorem, out)
    run('GRU and sLSTM layers, three tokens', others, out)
    run('Edges of the scope: two tokens and the smallest widths', edges, out, T=2, over=80.)
    run('Two tokens', [theorem[i] for i in (0, 1, 3, 4, 6, 7)], out, T=2, over=6.)
    run('mLSTM layers, four tokens (counts of symmetries)', memory, out, T=4)
    run('Two projections (counts of symmetries)', two, out, norms=(False,))
    run('Skipless plain stacks of other widths (counts of symmetries)', widths, out, over=14.)
    summary(out, t)
