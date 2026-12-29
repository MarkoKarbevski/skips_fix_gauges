"""MACE networks built from the public code (mace-torch) with random weights: random groups of atoms, the Jacobian of the energies of the atoms, and the number of redundant parameters by the formulas of the paper.

Two designs, named after what the matrices of the elements act on in layer 1:
  'skip'       a skip with one matrix for every element in both layers (MACE-MP-0a)
  'message'    layer 1 has one matrix for every element on its messages and no skip (MACE-OFF23, MACE-MP-0b; with a learned density also MACE-MP-0b2, -0b3, MACE-MPA-0, MACE-OMAT-0)"""
import itertools, warnings; warnings.filterwarnings('ignore')
import numpy as np, scipy.linalg as sl, torch
torch.serialization.add_safe_globals([slice])            # e3nn's own table of constants, inside the installed package
torch.set_default_dtype(torch.float64)
from e3nn import o3
from mace import modules

BLOCKS = {('skip', False): ('RealAgnosticResidualInteractionBlock',)*2, ('message', False): ('RealAgnosticInteractionBlock', 'RealAgnosticResidualInteractionBlock'),
    ('message', True): ('RealAgnosticDensityInteractionBlock', 'RealAgnosticDensityResidualInteractionBlock')}


def build(design='skip', Z=89, c=128, q=16, L=1, radial=(64, 64, 64), bessel=10, seed=0, lmax=3, correlation=3, density=False, **more):
    """Z elements, c channels for every degree, q units in the readout, hidden states of degree 0 to L"""
    torch.manual_seed(seed); first, other = (modules.interaction_classes[n] for n in BLOCKS[design, density]); P = 'eo'
    given = dict(r_max=6., num_bessel=bessel, num_polynomial_cutoff=5, max_ell=lmax, interaction_cls=other, interaction_cls_first=first, num_interactions=2, num_elements=Z,
        hidden_irreps=o3.Irreps(' + '.join(f'{c}x{l}{P[l % 2]}' for l in range(L + 1))), MLP_irreps=o3.Irreps(f'{q}x0e'), atomic_energies=np.zeros(Z), avg_num_neighbors=1. if c < 32 else 30., atomic_numbers=list(range(1, Z + 1)),
        correlation=correlation, gate=torch.nn.functional.silu, radial_MLP=list(radial), radial_type='bessel', atomic_inter_scale=1., atomic_inter_shift=0.)
    return modules.ScaleShiftMACE(**{**given, **more})


def cluster(n, Z, seed, box, cutoff=6., apart=1.6):
    """n atoms of random elements at random places in a box, at least so far apart"""
    k = np.random.default_rng(seed); pos = []
    while len(pos) < n:
        p = k.uniform(0, box, 3)
        if all(np.linalg.norm(p - x) > apart for x in pos): pos.append(p)
    pos = torch.tensor(np.array(pos)); z = torch.tensor(k.integers(0, Z, n)); d = torch.cdist(pos, pos); i, j = torch.where((d < cutoff) & (d > 0)); zero = torch.zeros(len(i), 3)
    return dict(positions=pos, node_attrs=torch.nn.functional.one_hot(z, Z).double(), edge_index=torch.stack([i, j]), shifts=zero, unit_shifts=zero, cell=torch.eye(3)*100., batch=torch.zeros(n, dtype=torch.long), ptr=torch.tensor([0, n]))


def independent(U):
    """U: coupling coefficients of all paths of one order.  An independent subset of the polynomials x -> U(x, .., x), and all of them in terms of it"""
    K = U.shape[-1]; n = max(U.shape[:-1]) if U.ndim > 2 else U.shape[-2]; nu = sum(s == n for s in U.shape[:-1]); lead = U.ndim - 1 - nu
    M = sum(U.permute(*range(lead), *[lead + i for i in s], U.ndim - 1) for s in itertools.permutations(range(nu))).reshape(-1, K).double().numpy()
    _, r, piv = sl.qr(M, mode='economic', pivoting=True); d = np.abs(np.diag(r)); b = np.sort(piv[:int((d > 1e-10*d[0]).sum())]); C = np.linalg.lstsq(M[:, b], M, rcond=None)[0]
    assert np.abs(M[:, b] @ C - M).max() < 1e-9*np.abs(M).max(); return b, torch.tensor(C)


def contractions(m):
    """all weights of the many-body products, with their coupling coefficients"""
    for t, prod in enumerate(m.products):
        for con in prod.symmetric_contractions.contractions:
            for nu in range(con.correlation, 0, -1):
                w = con.weights_max if nu == con.correlation else con.weights[con.correlation - 1 - nu]
                if w.numel(): yield t, getattr(con, f'U_matrix_{nu}'), w


def paths(L, lmax=3):
    """ways to combine a hidden state of degree 0 to L with the directions of degree 0 to lmax to a message of degree 0 to lmax, all with the parity of a direction"""
    return sum(1 for a in range(L + 1) for b in range(lmax + 1) for l in range(abs(a - b), min(a + b, lmax) + 1) if (a + b + l) % 2 == 0)


def dependent(L):
    """coupling paths that are combinations of others, in both layers together"""
    return sum(U.shape[-1] - len(independent(U)[0]) for _, U, _ in contractions(build('skip', 1, 1, 1, L, (1,), 1)))


def few_elements(Z, J, c, n, K):
    """further free moves in the first messages when the channels outnumber what Z elements and J units of the radial network can tell apart: the products
    sum_k E_zk Q_sk W_kj  (n degrees with matrices Q and W of their own, K columns in W, K >= c)  do not determine E, Q and W up to scales"""
    v = (Z - 1)*J
    if c >= Z*J: return c*(Z - 1) + n*c*(J - 1) + n*(c - Z*J)*K
    return c*(Z - 1 + n*(c - v - 1)) if c > v else c*max(0, Z - 1 - n*(v - c + 1))


def redundant(design, Z, c, q, L, lmax=3, J=64):
    """the free moves, by place; J: width of the last hidden layer of the radial networks"""
    n = lmax + 1; out = {}
    if design == 'skip': out['first skip'] = Z*c*(c - 1)
    out['map in front of the first messages'] = c*c
    if design == 'message': out['basis of the first messages'] = n*c*c
    out['last skip'] = Z*c*(c - q); out['last map and readout'] = c*(c - q) + c*q
    out['hidden state between the layers'] = (L + 1)*c*c; out['dependent coupling paths'] = Z*c*dependent(L)
    out['scales'] = c*(1 + n + (n if design == 'skip' else n*Z) + (L + 1) + (L + 1) + paths(L, lmax) + n + 1); few = few_elements(Z, J, c, n, c if design == 'skip' else Z*c)
    if few: out['first messages, few elements'] = few
    return out


def jacobian(model, rows, Z, seed=10000, atoms=6, box=4.5):
    """the derivative of the energies of the atoms in all parameters"""
    ps = list(model.parameters()); out = []
    while len(out) < rows:
        e = model(cluster(atoms, Z, seed, box), training=True, compute_force=False)['node_energy']; seed += 1
        for i in range(len(e)): g = torch.autograd.grad(e[i], ps, retain_graph=i < len(e) - 1, allow_unused=True); out.append(torch.cat([torch.zeros(p.numel()) if a is None else a.reshape(-1) for a, p in zip(g, ps)]).numpy())
    return np.array(out)


def spectrum(J):
    """singular values of the Jacobian with columns of length one; a column that is only rounding counts as zero"""
    n = np.linalg.norm(J, axis=0); dead = n < 1e-12*np.median(n[n > 0]); J = np.where(dead, 0, J)/np.where(dead, 1, n); s = np.linalg.svd(np.linalg.qr(J, mode='r'), compute_uv=False); return np.maximum(s/s[0], 1e-17)
