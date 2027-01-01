"""NEXUS (repository Suply-Chain-GNN, DashBoard.py): how many of the 378 features are free? The feature code, applied to random series.
An affine relation that holds here for every window holds for every input of the network."""
import numpy as np
def features(x, weekday):
    T, N, _ = x.shape; new = [x]
    for f in range(4):
        m, s = np.zeros((T, N)), np.zeros((T, N))
        for t in range(6, T): m[t] = x[t-6:t+1, :, f].mean(0); s[t] = x[t-6:t+1, :, f].std(0)
        new += [m[:, :, None], s[:, :, None]]
    for f in range(4):
        for lag in (7, 14): a = np.zeros((T, N)); a[lag:] = x[:-lag, :, f]; new.append(a[:, :, None])
    o = np.zeros((T, 7)); o[np.arange(T), weekday] = 1; new.append(np.tile(o[:, None], (1, N, 1))); return np.concatenate(new, 2)
if __name__ == '__main__':
    rng = np.random.default_rng(0)
    for first, what in ((14, 'all windows of the code'), (20, 'without windows that touch days 0 to 5, where the code fills in zeros')):
        rows = []
        for start in range(7):                                  # every weekday as the first day
            F = features(rng.lognormal(size=(120, 28, 4)), (np.arange(120)+start) % 7)
            rows += [F[t-14:t].transpose(1, 0, 2).reshape(28, -1) for t in range(first, 120)]
        X = np.concatenate(rows); Z = np.c_[(X-X.mean(0))/X.std(0), np.ones(len(X))]; s = np.linalg.svd(Z, compute_uv=False); r = int((s > 1e-9*s[0]).sum())
        print(f'{what}: {X.shape[1]} features, {r-1} free, {X.shape[1]-r+1} are affine functions of the others; singular values {s[r-1]/s[0]:.1e} | {s[r]/s[0]:.1e}')
