"""Language models: measures the functional dimension of small hybrids that read words, without and with a softmax at the end.
A sequence of T words is the input with a single 1 in every row, so the rows of h_0 are trained word vectors.  The batch consists of
sequences of words, drawn at random and all different.  The predicted numbers are those of the appendix on language models: for residual networks
the value of Theorem 3, without skips Params - d^2 - L dim(g) - layer symmetries (not proven), and with a softmax at the end d less."""
import itertools, time
from layers import *
from count_redundant import residual, skipless

def predicted(P, d, layers, skip, norm, softmax):
    g = d*(d-1)//2 if norm else d*d
    return P - (g if skip else d*d + len(layers)*g) - sum(KINDS[n][2](c) for n, c in layers) - (d if softmax else 0)

def spectrum(seed, n, d, layers, T, skip, norm, softmax, over=4.0):
    """the number of parameters and the singular values of the Jacobian on sequences of T words from a vocabulary of n words"""
    k = np.random.default_rng(seed); p = init(k, n, d, d + 1, layers); th, un = ravel_pytree(p); P = th.size
    every = np.array(list(itertools.product(range(n), repeat=T))); need = min(len(every), int(np.ceil(over * P / (T * (d + 1)))) + 1)
    X = jnp.asarray(np.eye(n)[every[np.sort(k.permutation(len(every))[:need])]])
    def f(th, x):
        y = net(un(th), x, layers, skip, norm); return (jax.nn.softmax(y, -1) if softmax else y).ravel()
    J = np.asarray(jax.jit(jax.vmap(jax.jacfwd(f), (None, 0)))(th, X)).reshape(-1, P); J = J / np.maximum(np.linalg.norm(J, axis=0), 1e-300)
    s = np.linalg.svd(np.linalg.qr(J, mode='r'), compute_uv=False); return P, s / s[0]

def run(title, tests, n, softmax, out):
    print(f'\n{title}\n{"network":46s} {"norm":5s} {"words":>5s} {"Params":>6s} {"measured fd":>11s} {"predicted fd":>12s}   s_r      s_(r+1)'); good = 0
    for i, (name, d, layers, skip, norm) in enumerate(tests):
        V = n(d); P, s = spectrum(900 + i, V, d, layers, 3, skip, norm, softmax); r, a, b = rank(s); e = predicted(P, d, layers, skip, norm, softmax)
        good += r == e; out.append((r == e, P, a, b)); print(f'{name:46s} {"RMS" if norm else "none":5s} {V:5d} {P:6d} {r:11d} {e:12d}   {a:.1e}  {b:.1e}{"" if r == e else "   ***"}', flush=True)
    print(f'{good} of {len(tests)} agree')

if __name__ == '__main__':
    t = time.time(); out, small = [], []
    res = [(m, d, l, True, nb) for m, d, l in residual for nb in (False, True)]; skl = [(m, d, l, False, nb) for m, d, l in skipless for nb in (False, True)]
    run('Residual networks, sequences of three words', res, lambda d: 8, False, out)
    run('Residual networks, sequences of three words, with a softmax at the end', res, lambda d: 8, True, out)
    run('Skipless networks, sequences of three words (not proven)', skl, lambda d: 12, False, out)
    print(f'\n{sum(o[0] for o in out)} of {len(out)} agree; Params from {min(o[1] for o in out)} to {max(o[1] for o in out)}; smallest gap s_r/s_(r+1) = {min(o[2]/o[3] for o in out):.1e}; largest s_(r+1) = {max(o[3] for o in out):.1e}')
    run('A vocabulary of d + 1 words is too small for some residual networks', res, lambda d: d + 1, False, small)
    print(f'{time.time() - t:.0f} s')
