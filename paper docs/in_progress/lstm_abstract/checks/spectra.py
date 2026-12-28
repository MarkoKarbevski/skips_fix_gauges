"""Singular values of the Jacobian of the parameter-to-output map for four stacks with the same number of parameters (Figure 2): plain LSTM
layers and LSTM layers with a recurrent projection, each without skips and with identity skips.  Every stack has a linear embedding and a
linear readout, hidden states of width 4 and no normalization.  Five plain layers of 4 cells have as many weights as three projected
layers of 6 cells.  20 draws of weights and inputs."""
import sys
from layers import *

D_MODEL, D_IN, D_OUT, TOKENS, DRAWS = 4, 6, 6, 4, 20
PLAIN, PROJ = [('lstm', dict(n=4))]*5, [('lstm', dict(n=6, proj='recurrent'))]*3
NETWORKS = [('Plain, no skips', PLAIN, [None]*5), ('Plain, identity skips', PLAIN, ['identity']*5), ('Projected, no skips', PROJ, [None]*3), ('Projected, identity skips', PROJ, ['identity']*3)]

def parameters(layers, skips): return ravel_pytree(stack_init(np.random.default_rng(0), D_IN, D_MODEL, D_OUT, layers, skips))[0].size

def spectra(layers, skips, seeds):
    """the singular values for every seed, divided by the largest, without rescaling the columns of the Jacobian"""
    P = parameters(layers, skips); n = int(np.ceil(4*P/(TOKENS*D_OUT))) + 1; S = []         # sequences: at least four times as many outputs as parameters
    _, un = ravel_pytree(stack_init(np.random.default_rng(0), D_IN, D_MODEL, D_OUT, layers, skips)); f = lambda th, x: stack(un(th), x, layers, skips).ravel()
    jac = jax.jit(jax.vmap(jax.jacrev(f), (None, 0)))
    for seed in seeds:
        k = np.random.default_rng(seed); th = ravel_pytree(stack_init(k, D_IN, D_MODEL, D_OUT, layers, skips))[0]; X = jnp.asarray(2*k.normal(size=(n, TOKENS, D_IN)))
        s = np.linalg.svd(np.linalg.qr(np.asarray(jac(th, X)).reshape(-1, P), mode='r'), compute_uv=False); S.append(s/s[0])
    return np.array(S), n

if __name__ == '__main__':
    out, draws = {}, int(sys.argv[1]) if len(sys.argv) > 1 else DRAWS
    assert len({parameters(l, s) for _, l, s in NETWORKS}) == 1
    for i, (name, layers, skips) in enumerate(NETWORKS):
        S, n = spectra(layers, skips, range(draws)); P = S.shape[1]; e = P - redundant(D_MODEL, layers, skips); r = [rank(s) for s in S]; out[str(i)] = S
        print(f'{name:26s} Params {P}, {n} sequences, predicted functional dimension {e}, largest gap there in {sum(x[0] == e for x in r)} of {len(r)} draws, '
              f's_r >= {min(x[1] for x in r):.1e}, s_(r+1) <= {max(x[2] for x in r):.1e}', flush=True)
    np.savez_compressed('output/spectra.npz', **out)
