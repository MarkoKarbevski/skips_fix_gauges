"""The formulas of the paper at the sizes of public KANs (Table 4)."""


def splines(shape, G, K, softmax=False, inside=True):
    """KAN layers with SiLU, G + K + 2 numbers per edge; inside: do the hidden values stay in the grid?  Returns the number of parameters and of redundant ones"""
    edges = [(a, b) for a, b in zip(shape[:-1], shape[1:])]; P = sum(a*b*(G + K + 2) for a, b in edges)
    r = sum(a*b for a, b in edges) + sum(b*(a - 1) for i, (a, b) in enumerate(edges) if inside or i == 0)
    if softmax: r += shape[-2]*(G + K) + 1 if inside else shape[-2]*(G + K + 1)
    return P, r


def chebyshev(shape, K):
    """Chebyshev polynomials of tanh, a LayerNorm with gains and shifts between the layers, a softmax at the end"""
    P = sum(a*b*(K + 1) for a, b in zip(shape[:-1], shape[1:])) + 2*sum(shape[1:-1])
    return P, sum(b*(a - 1) for a, b in zip(shape[:-1], shape[1:])) + sum(a*K + 1 for a in shape[:-2]) + shape[-2]*K + 1


def show(name, P, r): print(f'{name:75s} {P:>11,} parameters, {r:>8,} redundant, {100*r/P:5.2f} %')


show('Knot theory (Liu et al., 2025), [17, 1, 14], G = 3, K = 3, softmax', *splines([17, 1, 14], 3, 3, True))
show('MNIST example of efficient-kan, [784, 64, 10], G = 5, K = 3, softmax', *splines([784, 64, 10], 5, 3, True))
show('   the same if hidden values leave the grid', *splines([784, 64, 10], 5, 3, True, False))
show('MNIST example of ChebyKAN, [784, 32, 16, 10], degree 4, LayerNorm, softmax', *chebyshev([784, 32, 16, 10], 4))
d = [160, 256, 160, 128]; scales = 3*sum(x*x for x in d)                  # U-KAN: four blocks with three KAN layers each, G = 5, K = 3; their inputs come from a LayerNorm or a ReLU and can leave the grid
show('U-KAN (Li et al., 2025), only the scales of its 12 KAN layers', 6_350_000, scales); print(f'   parameters of these KAN layers: {10*scales:,}; the total of 6.35 million is that of the paper')
print('Share of redundant parameters in wide KAN layers, 2/(G + K + 2), K = 3: ' + ', '.join(f'G = {G}: {200/(G + 5):.1f} %' for G in (3, 5, 10, 20, 50)))
