"""Singular values of the Jacobian of the parameter-to-output map for three small hybrids and for standard transformers with the
same number of parameters (Figure 1).  Every network has a linear embedding, eight residual layers under pre-RMSNorm, an RMSNorm
and a linear readout, with d_model = 6 and two heads per attention layer.  In a hybrid, three linear attention layers and one softmax
attention layer are each followed by a GELU layer, the pattern of Figure 2(a).  In a standard transformer all four attention layers
have a softmax, with the same heads, and the GELU layers are wider.  20 draws of weights and inputs."""
import sys, numpy as np
from layers import *

D_MODEL, D_IN, D_OUT, TOKENS, DRAWS, UNITS = 6, 7, 7, 4, 20, 6
def gelu(m): return ('mlp', dict(m=m, act='gelu'))
def soft(h): return ('attn', dict(H=2, h=h))
def hybrid(linear, h): return [linear, gelu(UNITS)] * 3 + [soft(h), gelu(UNITS)]
def standard(h, m): return [soft(h), gelu(m)] * 4
# the name, the layers of the hybrid, the layers of the standard transformer
DESIGNS = [('Gated DeltaNet', hybrid(('delta', dict(GDN, H=2, h=4, hv=4, ker=2)), 4), standard(4, 14)),
           ('Kimi Delta Attention', hybrid(('delta', dict(KDA, H=2, h=6, hv=6, ker=2, rank=2, grank=2)), 6), standard(6, 17)),
           ('Mamba-3', hybrid(('mamba3', dict(H=2, P=6, n=4, rot=4, norm=True)), 6), standard(6, 10))]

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
    for i, (name, hyb, std) in enumerate(DESIGNS):
        for kind, layers in (('hybrid', hyb), ('standard', std)):
            S, n = spectra(layers, range(draws)); P = S.shape[1]; e = P - redundant(D_MODEL, layers); r = [rank(s) for s in S]
            out[f'{i}_{kind}'] = S; print(f'{name:22s} {kind:9s} Params {P}, {n} sequences, predicted functional dimension {e}, largest gap there in {sum(x[0] == e for x in r)} of {len(r)} draws, '
                  f's_r >= {min(x[1] for x in r):.1e}, s_(r+1) <= {max(x[2] for x in r):.1e}', flush=True)
    np.savez_compressed('output/spectra.npz' if draws == DRAWS else '/tmp/spectra_test.npz', **out)
