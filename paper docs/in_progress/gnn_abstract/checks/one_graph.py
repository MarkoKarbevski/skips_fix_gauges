"""The two-layer GCN of Kipf and Welling on one graph:  softmax(S relu(S X W0) W1), with h hidden units.

If the rows of K = S X at two nodes are positive multiples of each other, so are their hidden states, because relu(c z) = c relu(z) for c > 0.  P is the n x m matrix that gives each node its multiple of one of the m different directions of the nonzero rows, so the outputs are softmax(S P Y) with an m x C table Y.
  bound     (C - 1) rank(S P) degrees of freedom, for every width h
  linear    the outputs softmax(S S X W) of a linear model have (C - 1) rank(S S X) degrees of freedom
  measured  rank of the Jacobian of the GCN at one point: hidden weights that keep each unit active on about four nodes in five

usage: python one_graph.py <folder with the files ind.*> <folder with cornell, texas, wisconsin> [names of graphs]"""
import os, sys, time
import numpy as np, scipy.sparse as sp, scipy.linalg as sl
import citation


def basis(M, right=False):
    """rank (singular values above 1e-9 of the largest one), the last value above, the first below, and an orthonormal basis of the columns (or rows)"""
    u, s, v = np.linalg.svd(M, full_matrices=False); t = s/s[0]; r = int((t > 1e-9).sum()); return r, t[r - 1], t[r] if r < len(t) else 0., v[:r].T if right else u[:, :r]


def groups(K):
    """the different directions of the nonzero rows of K, and the matrix P with K = P directions"""
    size = np.linalg.norm(K, axis=1); on = size > 0; D = np.round(K[on]/size[on, None], 10); _, first, copy = np.unique(D, axis=0, return_index=True, return_inverse=True); Q = K[on][first]/size[on][first, None]
    P = sp.csr_matrix((size[on], (np.where(on)[0], copy.ravel())), (len(K), len(first))); assert abs(P @ Q - K).max() < 1e-9; return Q, P


def gcn_rank(K, B, C, h, seed=0, active=.8):
    """rank of the Jacobian in the row space B of S P: the sum over units j of (M_j M_j^T) x (a_j a_j^T) + (b_j b_j^T) x 1"""
    g = np.random.default_rng(seed); r, _, _, V = basis(K); W0 = g.normal(size=(K.shape[1], h)); U = K @ W0; one = K.sum(1); W0 += np.array([-np.quantile(U[:, j]/one, 1 - active) for j in range(h)]); U = K @ W0; W1 = g.normal(size=(h, C)); T = sl.null_space(np.ones((1, C))); a = W1 @ T; q = B.shape[1]; G = np.zeros((C - 1, q, C - 1, q))
    for j in range(h):
        on = U[:, j] > 0; M = B[on].T @ V[on]; b = B.T @ np.maximum(U[:, j], 0); b /= np.linalg.norm(b); MM = M @ M.T; bb = np.outer(b, b)
        for x in range(C - 1):
            for y in range(C - 1): G[x, :, y, :] += a[j, x]*a[j, y]*MM + (x == y)*bb
    few = int(((U > 0).sum(1) < C - 1).sum()); G = G.reshape(q*(C - 1), -1); e = sl.eigvalsh(G, overwrite_a=True, check_finite=False)[::-1]; e = np.sqrt(np.maximum(e, 0)/e[0]); k = int((e > 1e-6).sum()); return k, e[k - 1], e[k] if k < len(e) else 0., few


def many_nodes_rank(S, K, C, h, seed=0, active=.8):
    """the same rank for a graph with more output numbers than parameters: eigenvalues of J^T J"""
    g = np.random.default_rng(seed); F = K.shape[1]; W0 = g.normal(size=(F, h)); U = K @ W0; one = K.sum(1); on = one > 0; W0 += np.array([-np.quantile(U[on, j]/one[on], 1 - active) for j in range(h)]); U = K @ W0; W1 = g.normal(size=(h, C)); T = sl.null_space(np.ones((1, C))); a = W1 @ T; N = F*h + h*C; G = np.zeros((N, N))
    M = [S @ (K*(U[:, j] > 0)[:, None]) for j in range(h)]; b = S @ np.maximum(U, 0); D = T @ T.T
    for i in range(h):
        for j in range(i, h): B = (M[i].T @ M[j])*(a[i] @ a[j]); G[i*F:(i + 1)*F, j*F:(j + 1)*F] = B; G[j*F:(j + 1)*F, i*F:(i + 1)*F] = B.T
        B = np.einsum('fu,c->fuc', M[i].T @ b, T @ a[i]).reshape(F, -1); G[i*F:(i + 1)*F, F*h:] = B; G[F*h:, i*F:(i + 1)*F] = B.T
    G[F*h:, F*h:] = np.kron(b.T @ b, D); d = 1/np.sqrt(np.diag(G)); G *= d[:, None]; G *= d; e = sl.eigvalsh(G, overwrite_a=True, check_finite=False)[::-1]; e = np.sqrt(np.maximum(e, 0)/e[0]); k = int((e > 1e-6).sum()); return k, e[k - 1], e[k] if k < len(e) else 0., 0


def web(folder, name):
    """the graphs of web pages of three universities in the files of Pei et al. (2020)"""
    rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(folder, name, 'out1_node_feature_label.txt'))][1:]; n = len(rows); X = np.zeros((n, len(rows[0][1].split(',')))); y = np.zeros(n, int)
    for i, f, c in rows: X[int(i)] = [float(v) for v in f.split(',')]; y[int(i)] = int(c)
    e = np.loadtxt(os.path.join(folder, name, 'out1_graph_edges.txt'), skiprows=1, dtype=int); A = np.zeros((n, n)); A[e[:, 0], e[:, 1]] = A[e[:, 1], e[:, 0]] = 1; np.fill_diagonal(A, 0); s = X.sum(1); return sp.csr_matrix(X/np.where(s > 0, s, 1)[:, None]), sp.csr_matrix(A), y


if __name__ == '__main__':
    h = 16; np.set_printoptions(linewidth=250)
    for name in sys.argv[3:] or ('texas', 'cornell', 'wisconsin', 'citeseer', 'cora', 'pubmed'):
        t = time.time(); X, A, y = web(sys.argv[2], name) if name in ('texas', 'cornell', 'wisconsin') else citation.load(sys.argv[1], name)[:3]; S = citation.smoothing(A); n, F = X.shape; C = y.max() + 1; K = (S @ X).toarray()
        if n*(C - 1) > F*h + h*C:
            N = F*h + h*C; r = many_nodes_rank(S, K, C, h); l = basis(S @ K); print(f'\n{name}: {n} nodes, {A.nnz//2} edges, {F} features, {C} classes; {N:,} parameters of the GCN with {h} hidden units, {n*(C - 1):,} output numbers\n   rank S S X = {l[0]} ({l[1]:.0e} | {l[2]:.0e});  linear model {(C - 1)*l[0]:,} of {F*C:,} parameters\n   measured: rank {r[0]:,} ({r[1]:.0e} | {r[2]:.0e}): {N - r[0]:,} redundant = {100*(N - r[0])/N:.1f} %, on all graphs {2*h}   {time.time() - t:.0f} s', flush=True); continue
        Kr, P = groups(K); m = len(Kr); SP = (S @ P).toarray(); k = basis(Kr); s = basis(SP, right=True); l = basis(S @ K); N = F*h + h*C
        print(f'\n{name}: {n} nodes, {A.nnz//2} edges, {F} features, {C} classes; {N:,} parameters of the GCN with {h} hidden units, {n*(C - 1):,} output numbers', flush=True)
        print(f'   {m} different directions of the nonzero rows of S X, of rank {k[0]} ({k[1]:.0e} | {k[2]:.0e});  rank S P = {s[0]} ({s[1]:.0e} | {s[2]:.0e});  rank S S X = {l[0]} ({l[1]:.0e} | {l[2]:.0e})')
        bound = (C - 1)*s[0]; print(f'   bound {bound:,}: at least {N - bound:,} redundant = {100*(N - bound)/N:.1f} %;  linear model {(C - 1)*l[0]:,} of {F*C:,} parameters', flush=True)
        for active in (.8,):
            r = gcn_rank(Kr, s[3], C, h, active=active); print(f'   measured, units active on {100*active:.0f} % of the rows: rank {r[0]:,} ({r[1]:.0e} | {r[2]:.0e}), {r[3]} directions with fewer than {C - 1} active units: {N - r[0]:,} redundant = {100*(N - r[0])/N:.1f} %   {time.time() - t:.0f} s', flush=True)
