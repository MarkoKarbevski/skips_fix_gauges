"""Singular values of the Jacobian of the parameter-to-output map for three small hybrids and for standard transformers with the
same number of parameters: two linear-attention layers, a softmax attention layer and a GELU layer against three softmax
attention layers and a wider GELU layer, all residual and under pre-RMSNorm.  20 draws of weights and inputs."""
import sys, numpy as np
from layers import *

def gelu(m): return ('mlp', dict(m=m, act='gelu'))
gdn, kda = ('delta', dict(GDN, H=2, h=4, hv=4)), ('delta', dict(KDA, H=1, h=5, hv=5, ker=3, rank=1, grank=1))
m3 = ('mamba3', dict(H=2, P=4, n=2, rot=2, norm=True)); a24, a15 = ('attn', dict(H=2, h=4)), ('attn', dict(H=1, h=5))
DESIGNS = [('Gated DeltaNet', 4, [gdn, gdn, a24, gelu(5)], [a24, a24, a24, gelu(31)]),
           ('Kimi Delta Attention', 6, [kda, kda, a15, gelu(6)], [a15, a15, a15, gelu(20)]),
           ('Mamba-3', 4, [m3, m3, a24, gelu(4)], [a24, a24, a24, gelu(13)])]

def spectra(d, layers, seeds, T=4):
    """the singular values for every seed, without rescaling the columns of the Jacobian"""
    p0 = init(np.random.default_rng(0), d + 1, d, d + 1, layers); th0, un = ravel_pytree(p0); P = th0.size; n = int(np.ceil(2 * P / (T * (d + 1)))) + 1
    f = lambda th, x: net(un(th), x, layers).ravel(); jac = jax.jit(jax.vmap(jax.jacfwd(f), (None, 0))); S = []
    for seed in seeds:
        k = np.random.default_rng(seed); th = ravel_pytree(init(k, d + 1, d, d + 1, layers))[0]; X = jnp.asarray(k.normal(size=(n, T, d + 1)))
        s = np.linalg.svd(np.asarray(jac(th, X)).reshape(-1, P), compute_uv=False); S.append(s / s[0])
    return np.array(S)

if __name__ == '__main__':
    out = {}
    for i, (name, d, hybrid, standard) in enumerate(DESIGNS):
        for kind, layers in (('hybrid', hybrid), ('standard', standard)):
            S = spectra(d, layers, range(20)); P = S.shape[1]; e = P - redundant(d, layers); r = [rank(s) for s in S]
            out[f'{i}_{kind}'] = S; print(f'{name:22s} {kind:9s} Params {P}, predicted functional dimension {e}, largest gap there in {sum(x[0] == e for x in r)} of {len(r)} draws, '
                  f's_r >= {min(x[1] for x in r):.1e}, s_(r+1) <= {max(x[2] for x in r):.1e}', flush=True)
    np.savez_compressed('output/spectra.npz', **out)
