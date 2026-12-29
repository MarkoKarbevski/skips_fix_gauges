"""Functional dimension of small equilibrium networks with random weights (the rank of the Jacobian), compared with the formulas of the paper."""
from equilibrium import *

good = total = 0


def test(name, net, steps=None, expected=None, tol=1e-11, **kw):
    global good, total
    J = net.unrolled(steps) if steps else net.jacobian(**kw)
    sv = singular_values(J); P = J.shape[1]; r = rank(sv, tol); e = net.redundant() if expected is None else expected; ok = P - r == e; good += ok; total += 1
    print(f'{name:86s} {P:4d} parameters, {P - r:3d} redundant, {e:3d} expected, singular values {sv[r - 1]:.0e} | {sv[r] if r < P else 0:.0e}  {"" if ok else "DIFFERENT"}', flush=True)


word = {None: 'no skip', 'identity': 'identity skip', 'learned': 'learned skip'}; kinds = (None, 'identity', 'learned')
print('--- one MLP layer with tanh (Theorem 1)')
for d, m, din, dout in ((1, 3, 2, 1), (2, 4, 2, 1), (2, 5, 3, 3), (3, 5, 4, 4), (3, 6, 4, 2), (3, 7, 2, 1), (4, 8, 3, 2), (2, 9, 2, 2), (4, 6, 5, 4)):
    for skip in kinds: test(f'd = {d}, {m} hidden units, {din} inputs, {dout} outputs, {word[skip]}', Net(('mlp',), d, m, din, dout, skip))
print('--- the same without biases')
for d, m, din, dout in ((2, 5, 3, 1), (3, 6, 4, 4)):
    for skip in kinds: test(f'd = {d}, {m} hidden units, {din} inputs, {dout} outputs, {word[skip]}', Net(('mlp',), d, m, din, dout, skip, biases=False))
print('--- other activations')
for act in ('sigmoid', 'softplus', 'gelu', 'silu'):
    for skip in kinds: test(f'{act}, d = 3, 7 hidden units, 4 inputs, 2 outputs, {word[skip]}', Net(('mlp',), 3, 7, 4, 2, skip, act=act))
for skip in (None, 'learned'): test(f'relu, d = 3, 7 hidden units, 4 inputs, 2 outputs, {word[skip]}', Net(('mlp',), 3, 7, 4, 2, skip, act='relu'), points=3000, spread=3.)
print('--- more layers in a step, and attention; two tokens, two heads of width 2')
for cell, text in ((('mlp', 'mlp'), 'MLP, then MLP'), (('attention', 'mlp'), 'attention, then MLP'), (('attention+mlp',), 'attention + MLP')):
    for skip in kinds:
        for dout in (4, 2): test(f'{text}, d = 3, 6 hidden units, 4 inputs, {dout} outputs, {word[skip]}', Net(cell, 3, 6, 4, dout, skip))
test('attention alone, d = 4, 4 inputs, 5 outputs, no skip', Net(('attention',), 4, 0, 4, 5, None))
for skip in kinds:
    for dout in (3, 1): test(f'three MLPs, d = 2, 4 hidden units, 3 inputs, {dout} outputs, {word[skip]}', Net(('mlp', 'mlp', 'mlp'), 2, 4, 3, dout, skip, size=.15 if skip == 'identity' else .35))
print('--- a gate on the skip, z -> (1 - g)z + gF(z, x)')
for d, m, din, dout in ((2, 4, 2, 1), (3, 6, 4, 4), (4, 7, 3, 2)): test(f'MLP, d = {d}, {m} hidden units, {din} inputs, {dout} outputs, gate', Net(('mlp',), d, m, din, dout, 'gate'))
for d, m, din, dout in ((2, 4, 2, 1), (3, 6, 4, 4)): test(f'MLP, then MLP, d = {d}, {m} hidden units, {din} inputs, {dout} outputs, gates', Net(('mlp', 'mlp'), d, m, din, dout, 'gate'))
print('--- recurrent cells at equilibrium')
for d, din, dout in ((1, 2, 1), (2, 2, 1), (2, 3, 2), (3, 4, 2), (4, 3, 5), (5, 4, 3)): test(f'GRU, {d} hidden units, {din} inputs, {dout} outputs (Theorem 2)', Net(d=d, din=din, dout=dout, form='gru'))
for form, text in (('two grus', 'two GRUs after each other'), ('lstm', 'LSTM')):
    for d, din, dout in ((2, 3, 2), (3, 4, 2)): test(f'{text}, {d} hidden units, {din} inputs, {dout} outputs', Net(d=d, din=din, dout=dout, form=form))
print('--- RMSNorm behind every layer')
for cell, text in ((('mlp',), 'MLP'), (('mlp', 'mlp'), 'MLP, then MLP'), (('attention', 'mlp'), 'attention, then MLP')):
    for skip in (None, 'identity'): test(f'{text}, d = 4, 6 hidden units, 4 inputs, 3 outputs, {word[skip]}', Net(cell, 4, 6, 4, 3, skip, norm='rms', size=.6))
print('--- the state is the output of the activation, z = sigma(zW + xV + b)')
for form, text in (('plain', 'any W'), ('monotone', 'monotone W')):
    for d in (3, 5): test(f'{text}, tanh, d = {d}, 4 inputs, 3 outputs', Net(d=d, din=4, dout=3, form=form))
    for d in (3, 5): test(f'{text}, relu, d = {d}, 4 inputs, 3 outputs', Net(d=d, din=4, dout=3, form=form, act='relu'), points=6000, spread=5.)      # many inputs: some patterns of active units are rare
print('--- after a finite number of steps from z = 0: only the changes of basis are left')
for skip in kinds:
    for steps in (3, 5, 8): test(f'd = 3, 7 hidden units, 4 inputs, 2 outputs, {word[skip]}, {steps} steps', Net(('mlp',), 3, 7, 4, 2, skip), steps=steps, expected=9)
print(f'{good} of {total} networks have the expected number of redundant parameters')
