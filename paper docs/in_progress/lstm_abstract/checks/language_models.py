"""Stacks that read words: every token is a one-hot vector, so the rows of h_0 are word vectors.  Measures the functional dimension on
sequences of three words, without and with a softmax at the end, a readout bias, and a readout that is tied to the embedding."""
import time
from count_redundant import *

W = 9       # words in the vocabulary
P, R, U = lstm(3), lstm(4, 'recurrent'), lstm(4, 'output')
stacks = [('plain, no skips', 3, [P, P], [O, O]), ('recurrent projection, no skips', 3, [R, R], [O, O]), ('projection of the output, no skips', 3, [U, U], [O, O]),
          ('plain, identity skips', 3, [P, P], [I, I]), ('recurrent projection, identity skips', 3, [R, R], [I, I]),
          ('plain, learned skips', 3, [P, P], [A, A]), ('recurrent projection, learned skips', 3, [R, R], [A, A]),
          ('projected, skip at the second layer only', 3, [R, R], [O, I]), ('projected, skip at the first layer only', 3, [R, R], [I, O])]
ends = [('', {}), (', readout bias', dict(readout_bias=True)), (', softmax', dict(softmax=True)), (', softmax and readout bias', dict(softmax=True, readout_bias=True))]
tied = [(', tied, softmax', dict(softmax=True, tied=True)), (', tied, softmax and bias', dict(softmax=True, tied=True, readout_bias=True))]

if __name__ == '__main__':
    t = time.time(); out = []
    for i, (name, d, layers, skips) in enumerate(stacks):
        run(f'Words: {name}', [(name + e, d, layers, skips, o) for e, o in ends], out, words=W, over=7.)
    for i in (0, 1, 3, 4):
        name, d, layers, skips = stacks[i]; run(f'Words, tied weights: {name}', [(name + e, d, layers, skips, o) for e, o in tied], out, words=W, over=7.)
    summary(out, t)
