"""Functional dimension of small networks with random weights (the rank of the Jacobian), compared with the formulas of the paper."""
from kan_layers import *

spline = lambda shape, G, K, **kw: [Layer('spline', a, b, G, K, **kw) for a, b in zip(shape[:-1], shape[1:])]
other = lambda kind, shape, G, K, **kw: [Layer(kind, a, b, G, K, **kw) for a, b in zip(shape[:-1], shape[1:])]
good = total = 0


def test(name, layers, seed=1, cover=True, tol=1e-12, **kw):
    global good, total
    sample = {k: kw.pop(k) for k in ('extra', 'each') if k in kw}
    while True:
        net = Net(layers(), seed, **kw)
        if not cover or net.covers(): break
        seed += 1                                                        # every spline has to be seen
    J = net.jacobian(net.sample(**sample)); sv = singular_values(J); P = J.shape[1]; r = rank(sv, tol); e = net.redundant(); ok = P - r == e; good += ok; total += 1
    print(f'{name:78s} {P:5d} parameters, {P - r:4d} redundant, {e:4d} expected, singular values {sv[r - 1]:.0e} | {sv[r] if r < P else 0:.0e}  {"" if ok else "DIFFERENT"}', flush=True)


print('--- spline KANs, hidden values in the grid (Theorem 1)')
for shape, G, K in [([2, 1, 1], 3, 3), ([2, 3, 1], 3, 3), ([3, 2, 1], 4, 3), ([2, 5, 1], 3, 3), ([3, 3, 2], 3, 2), ([4, 6, 2], 3, 3), ([2, 2, 2, 1], 3, 3), ([3, 3, 2, 2], 3, 3), ([4, 3, 2, 1], 3, 2), ([3, 3, 3, 1], 3, 3), ([4, 2, 1, 1], 5, 3), ([3, 2, 2, 2, 1], 3, 3), ([3, 3, 3, 3, 2], 3, 2), ([2, 9, 1], 3, 3), ([5, 4, 3], 5, 3)]:
    for base in (True, False): test(f'{shape}, G = {G}, K = {K}{"" if base else ", without SiLU"}', lambda: spline(shape, G, K, base=base))
print('--- the same with fewer inputs than Theorem 1 asks for')
for shape in ([2, 5, 5, 1], [2, 3, 4, 2], [3, 1, 3, 1], [1, 5, 1], [1, 3, 3, 1], [2, 4, 4, 4, 1]): test(f'{shape}, G = 3, K = 3', lambda: spline(shape, 3, 3))
print('--- other forms of the layer: no separate scale, a bias in every node, trained ends of the grids')
for shape in ([2, 3, 1], [3, 3, 2], [2, 2, 2, 1]):
    test(f'{shape}, no separate scale', lambda: spline(shape, 4, 3, scale=False)); test(f'{shape}, with biases', lambda: spline(shape, 4, 3, bias=True))
    for base in (True, False): test(f'{shape}, trained ends of the grids{"" if base else ", without SiLU"}', lambda: spline(shape, 3, 3, base=base, ends=True), reach=.9, inputs=.9)
print('--- softmax at the end')
for shape in ([2, 3, 3], [3, 2, 4], [2, 2, 2, 3]): test(f'{shape}, softmax', lambda: spline(shape, 3, 3), output='softmax')
print('--- hidden values that leave the grid')
for shape in ([2, 3, 1], [3, 3, 2], [2, 2, 2, 1], [3, 3, 2, 2]): test(f'{shape}, hidden values up to 1.9', lambda: spline(shape, 3, 3), reach=1.9)
test('[2, 3, 3], hidden values up to 1.9, softmax', lambda: spline([2, 3, 3], 3, 3), reach=1.9, output='softmax')
print('--- skips around KAN layers')
for shape in ([2, 2, 1], [3, 3, 2], [3, 3, 3, 1], [2, 2, 2, 1], [3, 3, 3, 3, 2]):
    for skip in (None, 'identity', 'learned'):
        def L():
            out = spline(shape, 3, 3)
            for l in out[:-1]: l.skip = skip
            return out
        test(f'{shape}, {skip or "no"} skip', L, inputs=.6)
print('--- KAN layers and matrices, MLP layers and attention layers of width d; E and D are matrices at the ends, two tokens with attention')
I = 'identity'; d = 3; m = lambda sk: Layer('mlp', d, d, 4, skip=sk); k = lambda sk: Layer('spline', d, d, 3, 3, skip=sk); E = lambda: Layer('matrix', d, d); D = E
for name, L in [('KAN, matrix, KAN', lambda: [Layer('spline', 2, 3), Layer('matrix', 3, 3), Layer('spline', 3, 1)]), ('E, KAN, D', lambda: [E(), k(None), D()])]: test(name, L)
for sk, word in ((I, 'identity skips'), (None, 'no skips')):
    for name, L in [('MLP, MLP, MLP', lambda: [E(), m(sk), m(sk), m(sk), D()]), ('MLP, KAN, MLP', lambda: [E(), m(sk), k(sk), m(sk), D()]), ('KAN, MLP, MLP', lambda: [E(), k(sk), m(sk), m(sk), D()]), ('MLP, MLP, KAN', lambda: [E(), m(sk), m(sk), k(sk), D()]), ('KAN, KAN, KAN', lambda: [E(), k(sk), k(sk), k(sk), D()])]:
        test(f'E, {name}, D, {word}, d = {d}', L, inputs=.6)
d = 4; a = lambda sk: Layer('attention', d, d, 2, 2, skip=sk); m = lambda sk: Layer('mlp', d, d, 5, skip=sk)
for sk, word in ((I, 'identity skips'), (None, 'no skips')):
    for name, L in [('attention, MLP, attention, MLP', lambda: [E(), a(sk), m(sk), a(sk), m(sk), D()]), ('attention, KAN, attention, KAN', lambda: [E(), a(sk), k(sk), a(sk), k(sk), D()]), ('attention, KAN, attention, MLP', lambda: [E(), a(sk), k(sk), a(sk), m(sk), D()])]:
        test(f'E, {name}, D, {word}, d = {d}', L, inputs=.6, tokens=2, extra=700, each=5)
print('--- the same with a normalization in front of every layer')
N = 'unit'; E = lambda: Layer('matrix', d, d); D = lambda: Layer('matrix', d, d, norm=N); a = lambda sk: Layer('attention', d, d, 2, 2, skip=sk, norm=N); m = lambda sk: Layer('mlp', d, d, 5, skip=sk, norm=N); k = lambda sk: Layer('spline', d, d, 3, 3, skip=sk, norm=N)
for sk, word in ((I, 'identity skips'), (None, 'no skips')):
    for name, L in [('attention, MLP, attention, MLP', lambda: [E(), a(sk), m(sk), a(sk), m(sk), D()]), ('attention, KAN, attention, KAN', lambda: [E(), a(sk), k(sk), a(sk), k(sk), D()]), ('attention, KAN, attention, MLP', lambda: [E(), a(sk), k(sk), a(sk), m(sk), D()])]:
        test(f'E, {name}, D, {word}, normalized, d = {d}', L, reach=None, tokens=2, extra=1500, each=12)
print('--- other functions on the edges')
for shape in ([2, 3, 1], [3, 3, 2], [2, 2, 2, 1], [3, 3, 2, 2]):
    test(f'{shape}, Chebyshev polynomials of tanh, degree 3', lambda: other('chebyshev', shape, 3, 3), reach=None); test(f'{shape}, sines and cosines, 2 frequencies, biases', lambda: other('fourier', shape, 2, 0, bias=True), reach=None); test(f'{shape}, wavelets', lambda: other('wavelet', shape, 0, 0), reach=None)
for shape in ([4, 4, 2], [4, 4, 4, 2], [5, 4, 2]): test(f'{shape}, Gaussian bumps behind a LayerNorm, SiLU in front of it', lambda: other('rbf', shape, 4, 0, bias=True, norm='layer'), reach=None, tol=1e-13)
for shape, K in ([4, 4, 3], 3), ([4, 4, 3, 3], 2), ([5, 4, 4, 3], 3):
    test(f'{shape}, Chebyshev polynomials of degree {K}, LayerNorms between the layers, softmax', lambda: [Layer('chebyshev', a, b, 0, K, norm='layer' if i else None) for i, (a, b) in enumerate(zip(shape[:-1], shape[1:]))], reach=None, output='softmax')
print(f'{good} of {total} networks have the expected number of redundant parameters')
