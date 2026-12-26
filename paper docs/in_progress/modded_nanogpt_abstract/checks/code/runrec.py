"""One copy of the record model as Appendix A defines it: reserved rows of the n-gram table read only without
history, the row of the second token from its token alone, a pool of 16 sign rows, and the three nets that read
the stream without a normalization drawn at the scale at which their GELUs have arguments of unit mean square.

run_rec(name, seed) writes <out>/<name>_seed<seed>_rec.json and the singular values of the Jacobian.
"""
import os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "outputs", "rec")


def run_rec(name, seed=0, threads=None, **kw):
    import check
    args = dict(S_pool=16, dedicated=True, calibrate=True, out_dir=OUT, tag="rec", keep=False)
    args.update(kw)
    if threads:
        from threadpoolctl import threadpool_limits
        with threadpool_limits(limits=threads):
            res, st = check.run(name, seed=seed, **args)
    else:
        res, st = check.run(name, seed=seed, **args)
    return res, st


def kernel_is_span(name, seed=0, rows_factor=1.75, T=6, threads=None, svd=True, k=8, **kw):
    """For a large copy. First a test that costs one QR factorization: with the orthonormal basis Q of the span of the
    tangent directions of the listed maps, the matrix [J / s_max ; Q^T] has a trivial kernel exactly when the kernel of J
    is this span (given J Q = 0). Its smallest singular values come from a Lanczos iteration with the inverse of R^T R.
    Then, if svd, all singular values of J as for the small copies. Results go to <OUT>/<name>_seed<seed>_rec*.json."""
    import json, time
    import numpy as np, scipy.linalg as sla, scipy.sparse.linalg as spla
    import jax.numpy as jnp
    import net, sym, sym4, rank, check
    from threadpoolctl import threadpool_limits
    lim = threadpool_limits(limits=threads) if threads else None
    os.makedirs(OUT, exist_ok=True)
    args = dict(S_pool=16, dedicated=True); args.update(kw)
    sz = net.sizes(name); c = net.constants(sz, seed=0, **args)
    p = net.init_params(sz, seed); fw = net.make_forward(sz, c); lay, P = net.layout(p)
    rng = np.random.default_rng(500 + seed)
    nseq = int(np.ceil(rows_factor * P / (T * sz["V"]))); Z = rng.integers(0, sz["V"], size=(nseq, T))
    p, cal = net.calibrate(sz, c, p, Z)
    pool = dict(one_sign_channels=sym4.const_sign_channels(sz, c), untold_pairs=[(int(q["a"]), int(q["b"])) for q in sym4.untold(sz, c)])
    Tg, owner = sym.tangents(p, check.all_maps(sz))
    Tn = Tg / np.linalg.norm(Tg, axis=0)
    sT = np.linalg.svd(Tn, compute_uv=False); rT = int((sT > 1e-9 * sT[0]).sum())
    # an orthonormal basis of the span: the tangent directions of some maps are dependent, so the basis comes
    # from the singular vectors of the nonzero singular values, and has as many columns as the span has dimensions
    Uq, sq, _ = np.linalg.svd(Tn, full_matrices=False)
    Q = Uq[:, sq > 1e-9 * sq[0]]
    n_map = Q.shape[1]
    assert n_map == rT == check.predicted(sz)["total"], (n_map, rT)
    t0 = time.time(); A = rank.jacobian(fw, p, Z, extra_rows=n_map); tj = time.time() - t0
    rows = A.shape[0] - n_map; J = A[:rows]
    x = rng.standard_normal(P); x /= np.linalg.norm(x); smax = 0.0
    for it in range(2000):                   # largest singular value of J by the power method
        y = J.T @ (J @ x); s_new = np.sqrt(np.linalg.norm(y)); x = y / np.linalg.norm(y)
        if it > 20 and abs(s_new - smax) < 1e-10 * s_new:
            smax = s_new; break
        smax = s_new
    JT = np.linalg.norm(J @ Tn, axis=0) / smax
    base = dict(name=name, seed=seed, Params=P, sequences=int(nseq), T=T, rows=int(rows), predicted=check.predicted(sz),
                map_columns=int(Tg.shape[1]), map_rank=rT, basis_columns=int(n_map), map_max_resid=float(JT.max()), pool=pool, calibration=cal,
                S_pool=args["S_pool"], dedicated=args["dedicated"], eps=c["eps"], smax=float(smax), t_jac=round(tj, 1))
    J /= smax; A[rows:] = Q.T
    t0 = time.time()
    qr, tau, work, info = sla.lapack.dgeqrf(A, overwrite_a=1)
    R = np.triu(qr[:P]); del qr, A, J
    tq = time.time() - t0
    solve = lambda v: sla.solve_triangular(R, sla.solve_triangular(R, v, trans="T", check_finite=False), check_finite=False)
    op = spla.LinearOperator((P, P), matvec=solve, dtype=float)
    w, V = spla.eigsh(op, k=k, which="LA", tol=1e-10, maxiter=5000)
    small = np.sort(1 / np.sqrt(w))
    v = V[:, np.argmax(w)]
    share = sorted(((nm, float((v[a:b] ** 2).sum())) for nm, (a, b, shp) in lay.items()), key=lambda q: -q[1])[:6]
    fast = dict(base, test="smallest singular values of [J / s_max ; Q^T]", smallest=[float(q) for q in small],
                diag_R_min=float(np.abs(np.diag(R)).min()), t_qr=round(tq, 1), smallest_vector_share=share)
    json.dump(fast, open(os.path.join(OUT, f"{name}_seed{seed}_rec_fast.json"), "w"), indent=1)
    np.save(os.path.join(OUT, f"{name}_seed{seed}_rec_fast_vector.npy"), v)
    print(json.dumps({q: fast[q] for q in ("name", "seed", "Params", "rows", "map_rank", "map_max_resid", "pool", "smallest", "t_jac", "t_qr")}), flush=True)
    print("calibration", json.dumps(cal), flush=True)
    del R
    if svd:
        J = rank.jacobian(fw, p, Z)
        t0 = time.time(); s = sla.svd(J, compute_uv=False, overwrite_a=True, check_finite=False); ts = time.time() - t0
        r, last, first0 = rank.rank_from_svals(s)
        res = dict(base, tag="rec", rank=int(r), nullity=int(P - r), last_nonzero_rel=last, first_zero_rel=first0,
                   calibrated=True, softcap=True, mlp=c["mlp"], t_svd=round(ts, 1))
        json.dump(res, open(os.path.join(OUT, f"{name}_seed{seed}_rec.json"), "w"), indent=1)
        np.save(os.path.join(OUT, f"{name}_seed{seed}_rec_svals.npy"), s)
        print(json.dumps({q: res[q] for q in ("name", "seed", "Params", "rows", "rank", "nullity", "last_nonzero_rel", "first_zero_rel", "t_svd")}), flush=True)
    return fast


def svd_only(name, seed=0, rows_factor=1.75, T=6, threads=None, **kw):
    """All singular values of the Jacobian of a large copy, drawn exactly as in kernel_is_span."""
    import json, time
    import numpy as np, scipy.linalg as sla
    import net, sym, sym4, rank, check
    from threadpoolctl import threadpool_limits
    lim = threadpool_limits(limits=threads) if threads else None
    args = dict(S_pool=16, dedicated=True); args.update(kw)
    sz = net.sizes(name); c = net.constants(sz, seed=0, **args)
    p = net.init_params(sz, seed); fw = net.make_forward(sz, c); lay, P = net.layout(p)
    rng = np.random.default_rng(500 + seed)
    nseq = int(np.ceil(rows_factor * P / (T * sz["V"]))); Z = rng.integers(0, sz["V"], size=(nseq, T))
    p, cal = net.calibrate(sz, c, p, Z)
    fast = json.load(open(os.path.join(OUT, f"{name}_seed{seed}_rec_fast.json")))
    assert fast["Params"] == P and fast["sequences"] == nseq and abs(fast["calibration"]["AF"] - cal["AF"]) < 1e-9 * abs(cal["AF"])
    J = rank.jacobian(fw, p, Z)
    # J is C-contiguous, so J.T is Fortran-contiguous and LAPACK works on it in place (no second copy);
    # a matrix and its transpose have the same singular values.
    assert J.flags.c_contiguous
    t0 = time.time(); s = sla.svd(J.T, compute_uv=False, overwrite_a=True, check_finite=False); ts = time.time() - t0
    r, last, first0 = rank.rank_from_svals(s)
    res = {k: v for k, v in fast.items() if k not in ("test", "smallest", "diag_R_min", "t_qr", "smallest_vector_share")}
    res.update(tag="rec", rank=int(r), nullity=int(P - r), last_nonzero_rel=last, first_zero_rel=first0, smax_svd=float(s[0]),
               calibrated=True, softcap=True, mlp=c["mlp"], t_svd=round(ts, 1))
    json.dump(res, open(os.path.join(OUT, f"{name}_seed{seed}_rec.json"), "w"), indent=1)
    np.save(os.path.join(OUT, f"{name}_seed{seed}_rec_svals.npy"), s)
    print(json.dumps({q: res[q] for q in ("name", "seed", "Params", "rows", "rank", "nullity", "last_nonzero_rel", "first_zero_rel", "t_svd")}), flush=True)
    return res
