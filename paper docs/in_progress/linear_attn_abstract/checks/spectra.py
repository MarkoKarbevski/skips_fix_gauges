"""Singular values of the Jacobian of the parameter-to-output map for a standard transformer and three hybrids that all have the
same number of parameters (Figure 1).  Every network has a linear embedding, eight residual layers under pre-RMSNorm, an RMSNorm
and a linear readout, with d_model = 6 and two heads per attention layer.  In a hybrid, three linear attention layers and one softmax
attention layer are each followed by a GELU layer, the pattern of Figure 2(a).  In the standard transformer all four attention layers
are that softmax attention layer.  The width of the GELU layers makes up for the different sizes of the linear attention layers.
20 draws of weights and inputs."""
import sys, numpy as np
from layers import *

D_MODEL, D_IN, D_OUT, TOKENS, DRAWS = 6, 7, 7, 4, 20
SOFTMAX = ('attn', dict(H=2, h=6))
def network(attention, units):
    gelu = ('mlp', dict(m=units, act='gelu'))
    return [attention, gelu] * 3 + [SOFTMAX, gelu]
NETWORKS = [('Standard', network(SOFTMAX, 17)),
            ('Kimi Delta Attention', network(('delta', dict(KDA, H=2, h=6, hv=6, ker=2, rank=2, grank=2)), 6)),
            ('Gated DeltaNet', network(('delta', dict(GDN, H=2, h=4, hv=4, ker=2)), 15)),
            ('Mamba-3', network(('mamba3', dict(H=2, P=6, n=4, rot=4, norm=True)), 13))]

def parameters(layers): return ravel_pytree(init(np.random.default_rng(0), D_IN, D_MODEL, D_OUT, layers))[0].size

def spectra(layers, seeds):
    """the singular values for every seed, divided by the largest, without rescaling the columns of the Jacobian"""
    th0, un = ravel_pytree(init(np.random.default_rng(0), D_IN, D_MODEL, D_OUT, layers)); P = th0.size
    n = int(np.ceil(2 * P / (TOKENS * D_OUT))) + 1      # sequences: at least twice as many outputs as parameters
    f = lambda th, x: net(un(th), x, layers).ravel(); jac = jax.jit(jax.vmap(jax.jacfwd(f), (None, 0))); S = []
    for seed in seeds:
        k = np.random.default_rng(seed); th = ravel_pytree(init(k, D_IN, D_MODEL, D_OUT, layers))[0]; X = jnp.asarray(k.normal(size=(n, TOKENS, D_IN)))
        s = np.linalg.svd(np.asarray(jac(th, X)).reshape(-1, P), compute_uv=False); S.append(s / s[0])
    return np.array(S), n

if __name__ == '__main__':
    out, draws = {}, int(sys.argv[1]) if len(sys.argv) > 1 else DRAWS
    assert len({parameters(layers) for _, layers in NETWORKS}) == 1
    for i, (name, layers) in enumerate(NETWORKS):
        S, n = spectra(layers, range(draws)); P = S.shape[1]; e = P - redundant(D_MODEL, layers); r = [rank(s) for s in S]
        out[str(i)] = S; print(f'{name:22s} Params {P}, {n} sequences, predicted functional dimension {e}, largest gap there in {sum(x[0] == e for x in r)} of {len(r)} draws, '
                               f's_r >= {min(x[1] for x in r):.1e}, s_(r+1) <= {max(x[2] for x in r):.1e}', flush=True)
    np.savez_compressed('output/spectra.npz' if draws == DRAWS else '/tmp/spectra_test.npz', **out)
