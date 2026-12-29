"""Cora, Citeseer and Pubmed in the form of Yang et al. (2016), as used by Kipf and Welling (2017).

The files are Python pickles.  They are read without running code from them: only arrays, sparse matrices and dictionaries are rebuilt.
usage: put the files ind.<name>.* of https://github.com/kimiyoung/planetoid into one folder and call load(folder, name)"""
import collections, os, pickle
import numpy as np, scipy.sparse as sp


class Reader(pickle.Unpickler):
    ALLOWED = {('scipy.sparse.csr', 'csr_matrix'): sp.csr_matrix, ('numpy.core.multiarray', '_reconstruct'): np.core.multiarray._reconstruct if hasattr(np, 'core') else None, ('numpy', 'ndarray'): np.ndarray, ('numpy', 'dtype'): np.dtype, ('collections', 'defaultdict'): collections.defaultdict, ('__builtin__', 'list'): list, ('copy_reg', '_reconstructor'): None, ('__builtin__', 'object'): object}

    def find_class(s, module, name):
        if (module, name) == ('copy_reg', '_reconstructor'): return lambda cls, base, state: cls.__new__(cls)
        if (module, name) == ('numpy.core.multiarray', 'scalar'): return lambda dtype, raw: np.frombuffer(raw.encode('latin1') if isinstance(raw, str) else raw, dtype)[0]
        f = s.ALLOWED.get((module, name))
        if f is None: raise pickle.UnpicklingError(f'{module}.{name} is not data')
        return f


def read(folder, name, part):
    with open(os.path.join(folder, f'ind.{name}.{part}'), 'rb') as f: return Reader(f, encoding='latin1').load()


def load(folder, name):
    """X: features with rows that sum to 1 (n x F); A: adjacency (n x n, without loops); y: classes; labelled and test nodes"""
    x, tx, allx, y, ty, ally, graph = (read(folder, name, p) for p in ('x', 'tx', 'allx', 'y', 'ty', 'ally', 'graph')); test = np.loadtxt(os.path.join(folder, f'ind.{name}.test.index'), dtype=int); lo, hi = test.min(), test.max(); n = hi + 1
    X = sp.lil_matrix((n, x.shape[1])); X[:lo] = allx; X[test] = tx; Y = np.zeros((n, y.shape[1])); Y[:lo] = ally; Y[test] = ty          # Citeseer: 15 nodes between the test nodes have no features and no class
    X = sp.csr_matrix(X); s = np.asarray(X.sum(1)).ravel(); X = sp.diags(np.where(s > 0, 1/np.where(s > 0, s, 1), 0)) @ X
    i = [a for a, b in graph.items() for _ in b]; j = [c for b in graph.values() for c in b]; A = sp.csr_matrix((np.ones(len(i)), (i, j)), (n, n)); A = ((A + A.T) > 0).astype(float).tolil(); A.setdiag(0); A = sp.csr_matrix(A); A.eliminate_zeros()
    return X, A, Y.argmax(1), np.arange(len(y)), np.sort(test)


def smoothing(A):
    """the matrix of a GCN: D^-1/2 (A + I) D^-1/2"""
    B = A + sp.identity(A.shape[0]); d = np.asarray(B.sum(1)).ravel()**-.5; return sp.csr_matrix(sp.diags(d) @ B @ sp.diags(d))
