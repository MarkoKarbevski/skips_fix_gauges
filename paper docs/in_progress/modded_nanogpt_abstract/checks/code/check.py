
"""Rank of the exact Jacobian against the span of all maps, for one instance and variant.

Usage inside Python:  from check import run; run("S1", seed=0)
A result is a dict; it is also written as JSON under out_dir.
"""
import json, os, time
import numpy as np
import scipy.linalg as sla
import jax, jax.numpy as jnp
from net import sizes, constants, init_params, make_forward, layout, calibrate as _calibrate
from sym import maps, tangents
from sym2 import all_new
from rank import jacobian, rank_from_svals


def predicted(sz):
    H, w, u, h, m = sz["H"], sz["w"], sz["u"], sz["h"], sz["m"]
    QK = 3 * (H // 2) * (u // 2) + 2 * H * (u // 2) + 2 * H * (u // 2 + u * (u - 1) // 2)
    VO = 2 * (H // 2) * w * w + H * (w * (w - 1) // 2 + 1)
    gains = 37 + 2 * H
    new = 4 + 3 + 1 + 1 + 4 * H + H // 2
    return dict(QK=QK, VO=VO, units=11 * h, mix=10 * m, gains=gains, new=new,
                total=QK + VO + 11 * h + 10 * m + gains + new)


def all_maps(sz):
    return maps(sz) + all_new(sz)


def run(name, seed=0, nseq=None, T=6, rows_factor=1.75, out_dir=None, tag="", Z=None, vectors=False,
        mlp="relu2", eps=0.1, epsq=0.1, S_pool=None, hash_seed=0, verbose=True, maplist=None, keep=True,
        softcap=True, dedicated=False, calibrate=False, extra_maps=None):
    """calibrate: rescale the three nets that read the stream without a normalization (net.calibrate).
    extra_maps: a function (sz, c, state) -> list of maps that are added to the maps of the list."""
    sz = sizes(name)
    c = constants(sz, seed=hash_seed, eps=eps, epsq=epsq, mlp=mlp, S_pool=S_pool, softcap=softcap, dedicated=dedicated)
    p = init_params(sz, seed); fw = make_forward(sz, c)
    lay, P = layout(p)
    rng = np.random.default_rng(500 + seed)
    if Z is None:
        if nseq is None:
            nseq = int(np.ceil(rows_factor * P / (T * sz["V"])))
        Z = rng.integers(0, sz["V"], size=(nseq, T))
    cal = None
    if calibrate:
        p, cal = _calibrate(sz, c, p, Z)
    t0 = time.time(); J = jacobian(fw, p, Z); tj = time.time() - t0
    mlist = all_maps(sz) if maplist is None else maplist(sz)
    n_list = sum(m[1] for m in mlist)
    extra = extra_maps(sz, c) if extra_maps is not None else []
    Tg, owner = tangents(p, mlist + extra)
    sT = np.linalg.svd(Tg / np.linalg.norm(Tg, axis=0), compute_uv=False)
    rT = int((sT > 1e-9 * sT[0]).sum())
    JT = np.linalg.norm(J @ Tg, axis=0) / np.linalg.norm(Tg, axis=0)
    rows = int(J.shape[0])
    t0 = time.time()
    if vectors:
        _, s, Vt = sla.svd(J, full_matrices=True, overwrite_a=not keep, check_finite=False)
    else:
        s = sla.svd(J, compute_uv=False, overwrite_a=not keep, check_finite=False); Vt = None
    ts = time.time() - t0
    r, last, first0 = rank_from_svals(s)
    import sym4
    pool = dict(one_sign_channels=sym4.const_sign_channels(sz, c),
                untold_pairs=[(int(q["a"]), int(q["b"])) for q in sym4.untold(sz, c)])
    res = dict(name=name, seed=seed, tag=tag, Params=P, sequences=int(Z.shape[0]), T=int(Z.shape[1]), rows=rows, pool=pool,
               rank=int(r), nullity=int(P - r), last_nonzero_rel=last, first_zero_rel=first0,
               map_columns=int(Tg.shape[1]), map_rank=rT, map_max_resid=float(JT.max() / s[0]),
               predicted=predicted(sz), mlp=mlp, eps=eps, epsq=epsq, S_pool=S_pool if S_pool else sz["S"],
               softcap=softcap, dedicated=dedicated, calibrated=bool(calibrate), calibration=cal,
               extra_maps=[m[0] for m in extra],
               t_jac=round(tj, 1), t_svd=round(ts, 1))
    if verbose:
        print(json.dumps(res), flush=True)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
        fn = os.path.join(out_dir, f"{name}_seed{seed}{('_' + tag) if tag else ''}")
        json.dump(res, open(fn + ".json", "w"), indent=1)
        np.save(fn + "_svals.npy", s)
    return res, dict(J=J if keep else None, s=s, Vt=Vt, Tg=Tg, owner=owner, lay=lay, p=p, sz=sz, c=c, fw=fw, Z=Z)
