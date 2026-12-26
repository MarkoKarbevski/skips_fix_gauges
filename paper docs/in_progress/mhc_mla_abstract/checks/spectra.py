"""The singular values of Figure 1: twenty draws of the weights and of the inputs for each of the six networks. All networks start
from one standard transformer: d = 4, two blocks of rotary attention (two heads of width 2) and GELU layers, pre-RMSNorm. In a
design the attention is replaced by latent attention, or the skips by hyper-connections with two streams. The standard
transformers have wider GELU layers, and for mHC one more input, so that each has as many parameters as the design beside it."""
import time
from networks import *

T, eps = 4, 0.1
att = dict(kind="mha", H=2, dh=2, rope=True); mla = dict(kind="mla", H=2, dh=2, dc=2, dq=3, dR=2, latent=0.05, gain=1.5)
blocks = lambda a, m1, m2: [a, dict(kind="gelu", m=m1), a, dict(kind="gelu", m=m2)]
net = lambda layers, din=4, **c: dict(d=4, din=din, dout=4, layers=layers, norm=eps, **c)
nets = {"mla": net(blocks(mla, 4, 4)), "mla_standard": net(blocks(att, 6, 7)),
        "static": net(blocks(att, 4, 4), conn="hc", n=2), "static_standard": net(blocks(att, 6, 6)),
        "mhc": net(blocks(att, 4, 4), conn="mhc", n=2, eps_c=0.05), "mhc_standard": net(blocks(att, 22, 23), din=5)}

def spectra(cfg, seeds=20, mult=4, chunk=64):
    """singular values over the largest one, without rescaling the columns of the Jacobian"""
    th, un = ravel_pytree(make_net(jax.random.PRNGKey(0), cfg)); p = th.size
    N = int(np.ceil(mult * p / (T * cfg["dout"]))); g = lambda t, X: jax.vmap(lambda x: forward(un(t), cfg, x))(X).reshape(-1)
    jf = jax.jit(lambda t, X, V: jax.vmap(lambda v: jax.jvp(lambda s: g(s, X), (t,), (v,))[1])(V))
    pad = -p % chunk; I = np.concatenate([np.eye(p), np.zeros((pad, p))]); S = []
    for seed in range(seeds):
        t = ravel_pytree(make_net(jax.random.PRNGKey(100 + seed), cfg))[0]; X = jax.random.normal(jax.random.PRNGKey(5000 + seed), (N, T, cfg["din"]))
        J = np.concatenate([np.asarray(jf(t, X, jnp.asarray(I[i:i + chunk]))) for i in range(0, p + pad, chunk)])[:p].T
        s = np.linalg.svd(np.linalg.qr(J, mode="r"), compute_uv=False); S.append(s / s[0])
    return np.array(S)

if __name__ == "__main__":
    out = {}
    for k, cfg in nets.items():
        t0 = time.time(); p = nparams(make_net(jax.random.PRNGKey(0), cfg)); fd = functional_dimension(cfg, p); S = spectra(cfg)
        out[k], out["pred_" + k] = S, np.array([p, fd])
        print(f"{k:16s} {p} parameters, predicted functional dimension {fd}, largest gap at {sorted({gap(s) for s in S})} in {len(S)} draws; smallest s_r {S[:, fd - 1].min():.1e}, largest s_(r+1) {S[:, fd].max():.1e}", flush=True)
    np.savez_compressed("output/spectra.npz", **out)
