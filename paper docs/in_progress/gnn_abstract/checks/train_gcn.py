"""Trained GCNs of Kipf and Welling on Citeseer and Cora: the redundant parameters removed.

Training as in the public code: 16 hidden units, dropout 0.5, weight decay 5e-4 on the first matrix, Adam with step 0.01, 200 epochs, the labelled nodes of the standard split.
  table    the network softmax(S relu(S X W0) W1) is replaced by softmax(S P Y) with one row of C - 1 numbers for each of rank(S P) directions of smoothed features
  linear   it is replaced by the linear model softmax(S S X W), with the W that fits the hidden table best
usage: python train_gcn.py <folder with the files ind.*> [seeds]"""
import sys, time
import numpy as np, scipy.linalg as sl, torch
from scipy.special import softmax as soft
import citation, one_graph

torch.set_num_threads(2); seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 10


def train(X, S, y, labelled, C, seed, h=16):
    """X and S are sparse matrices; the inputs of both layers are dropped with probability 1/2"""
    g = torch.Generator().manual_seed(seed); make = lambda a, b: ((torch.rand(a, b, generator=g)*2 - 1)*(6/(a + b))**.5).requires_grad_(); W0, W1 = make(X.shape[1], h), make(h, C); opt = torch.optim.Adam([W0, W1], lr=.01); i, v = X.indices(), X.values(); l = torch.tensor(labelled); t = torch.tensor(y)[l]
    for _ in range(200):
        keep = torch.rand(len(v), generator=g) < .5; D = torch.sparse_coo_tensor(i[:, keep], v[keep]*2, X.shape); H = torch.relu(torch.sparse.mm(S, torch.sparse.mm(D, W0))); H = H*(torch.rand(H.shape, generator=g) < .5)*2; Z = torch.sparse.mm(S, H @ W1); loss = torch.nn.functional.cross_entropy(Z[l], t) + 5e-4*(W0**2).sum()/2; opt.zero_grad(); loss.backward(); opt.step()
    return W0.detach().double().numpy(), W1.detach().double().numpy()


softmax = lambda Z: soft(Z, axis=1)
for name in ('citeseer', 'cora'):
    X, A, y, lab, test = citation.load(sys.argv[1], name); test = test[np.isin(test, np.loadtxt(f'{sys.argv[1]}/ind.{name}.test.index', dtype=int))]; S = citation.smoothing(A); n, F = X.shape; C = y.max() + 1; Kd = (S @ X).toarray(); Q, P = one_graph.groups(Kd); SP = (S @ P).toarray(); N = F*16 + 16*C
    R, piv = sl.qr(SP, mode='r', pivoting=True); d = np.abs(np.diag(R)); r = int((d > 1e-9*d[0]).sum()); B, rest = piv[:r], piv[r:]; T = sl.solve_triangular(R[:r, :r], R[:r, r:]); u, s, v = np.linalg.svd(Q, full_matrices=False); k = int((s > 1e-9*s[0]).sum()); pinv = lambda M: v[:k].T @ ((u[:, :k].T @ M)/s[:k, None])
    sparse = lambda M: (lambda c: torch.sparse_coo_tensor(np.array([c.row, c.col]), torch.tensor(c.data, dtype=torch.float32), c.shape).coalesce())(M.tocoo()); Xt, St = sparse(X), sparse(S); acc = lambda Z: 100*float((Z[test].argmax(1) == y[test]).mean()); rows = []; t = time.time()
    for seed in range(seeds):
        W0, W1 = train(Xt, St, y, lab, C, seed); Z = S @ (np.maximum(Kd @ W0, 0) @ W1); Y = np.maximum(Q @ W0, 0) @ W1; Y = Y - Y[:, -1:]; Y2 = np.zeros_like(Y); Y2[B] = Y[B] + T @ Y[rest]; Zt = SP @ Y2; Zl = S @ (Kd @ pinv(Y)); a, b, c = softmax(Z), softmax(Zt), softmax(Zl)
        rows.append([acc(Z), acc(Zt), np.abs(a - b).max(), acc(Zl), 100*(a.argmax(1) == c.argmax(1)).mean(), np.abs(a - c).max(), np.abs(a - c).mean()])
    m, sd = np.mean(rows, 0), np.std(rows, 0, ddof=1); print(f'{name}: {seeds} trained networks, {len(test)} test nodes, {N:,} parameters, {time.time() - t:.0f} s')
    print(f'   accuracy of the GCN             {m[0]:.1f} +- {sd[0]:.1f} %')
    print(f'   table of {r} x {C - 1} = {r*(C - 1):,} numbers: accuracy {m[1]:.1f} +- {sd[1]:.1f} %, largest change of a probability {np.max(rows, 0)[2]:.0e}')
    print(f'   linear model: accuracy {m[3]:.1f} +- {sd[3]:.1f} %, same class as the GCN at {m[4]:.2f} % of the {n} nodes (least {np.min(rows, 0)[4]:.2f} %); change of a probability: mean {m[6]:.0e}, largest {np.max(rows, 0)[5]:.0e}', flush=True)
