
"""Exact Jacobians of the parameter-to-output map on token sequences, and ranks."""
import numpy as np
import jax
import jax.numpy as jnp
from jax.flatten_util import ravel_pytree


def jacobian(fw, p, Z, chunk=8, out="logF", mode="rev", extra_rows=0):
    """Rows: all outputs (log-probabilities) of all sequences in Z [n, T]; columns: parameters.
    Automatic differentiation in double precision; mode "rev" (one pass per output) or "fwd" (one per parameter).
    extra_rows: the returned array has this many more rows at its end, not filled (room for rows added later)."""
    flat, unravel = ravel_pytree(p)
    f = fw[out] if isinstance(fw, dict) else fw
    f1 = lambda th, z: f(unravel(th), z).ravel()
    jac = jax.jacrev(f1) if mode == "rev" else jax.jacfwd(f1)
    jac1 = jax.jit(jax.vmap(jac, in_axes=(None, 0)))
    J, r0 = None, 0
    for s in range(0, Z.shape[0], chunk):
        Jc = np.asarray(jac1(flat, jnp.asarray(Z[s:s + chunk])))
        Jc = Jc.reshape(-1, Jc.shape[-1])
        if J is None:
            per = Jc.shape[0] // min(chunk, Z.shape[0])
            J = np.empty((per * Z.shape[0] + extra_rows, Jc.shape[1]))
        J[r0:r0 + Jc.shape[0]] = Jc; r0 += Jc.shape[0]
    return J


def rank_from_svals(s):
    """Rank at the largest gap between consecutive singular values (ratio), and that gap."""
    s = np.asarray(s); s = np.maximum(s, 1e-300)
    ratios = s[:-1] / s[1:]
    k = int(np.argmax(ratios)) + 1
    return k, float(s[k - 1] / s[0]), float(s[k] / s[0]) if k < len(s) else 0.0
