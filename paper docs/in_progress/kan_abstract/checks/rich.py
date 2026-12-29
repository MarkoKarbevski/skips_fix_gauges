"""Which random KANs are rich (Appendix A)?  For every node of a hidden layer and every input of it we collect the grid intervals that the input visits while the node is at a knot.
Three inputs or more: for every interval and every knot we look for a point x inside the cube with Newton's method, so every point found is a certificate.
Two inputs: the node is at a knot on curves in the square of its two inputs.  We draw them on a fine grid of points, in the part of the square that the inputs reach, and count only curves that leave their cell."""
from kan_layers import *
from scipy import ndimage


def enough(seen, G, K):
    """the first interval, the last one, and at least one of any K consecutive ones"""
    seen = sorted(seen); return bool(seen) and seen[0] == 0 and seen[-1] == G - 1 and all(b - a <= K for a, b in zip(seen, seen[1:]))


def curves(net, l, j, H, m=360):
    """two inputs: the intervals that each of them visits on the curves"""
    L = net.layers[l - 1]; G = L.G; e = torch.linspace(-1, 1, m + 1).clamp(max=1 - 1e-12); seen = [set(), set()]
    g = torch.stack(torch.meshgrid(e, e, indexing='ij'), -1).reshape(-1, 2); h = L(net.P[l - 1], g)[:, j].reshape(m + 1, m + 1).numpy()
    if l == 1: reach = np.ones((m, m), bool)
    else: k = ((H[l - 1] + 1)/2*m).long().clamp(0, m - 1).numpy(); reach = np.zeros((m, m), bool); reach[k[:, 0], k[:, 1]] = True; reach = ndimage.binary_closing(reach, iterations=3)
    cell = np.minimum(np.arange(m)*G//m, G - 1)
    for t in -1 + 2/G*np.arange(1, G):
        s = h > t; c = np.stack([s[:-1, :-1], s[1:, :-1], s[:-1, 1:], s[1:, 1:]]); on = c.any(0) & ~c.all(0) & reach; lab, n = ndimage.label(on, structure=np.ones((3, 3)))
        for q in range(1, n + 1):
            a, b = np.nonzero(lab == q); A, B = set(cell[a]), set(cell[b])
            if len(A) + len(B) > 2: seen[0] |= A; seen[1] |= B
    return seen


def points(net, l, j, H, tries=40):
    """three inputs or more"""
    G = net.layers[l - 1].G; g, h = H[l - 1], H[l][:, j]; seen = [set() for _ in range(g.shape[1])]
    f = lambda x: net.states(x[None])[l][0, j]; jac = torch.func.vmap(torch.func.grad(f)); inner = float(net.pool.abs().max())
    for i in range(g.shape[1]):
        for r in range(G):
            lo, hi = -1 + 2*r/G, -1 + 2*(r + 1)/G; at = torch.nonzero((g[:, i] > lo) & (g[:, i] < hi))[:, 0]
            for t in -1 + 2/G*np.arange(1, G):
                x = net.pool[at[(h[at] - t).abs().topk(min(tries, len(at)), largest=False).indices]].clone()
                for _ in range(8): F, J = net.states(x)[l][:, j] - t, jac(x); x = (x - J*(F/(J.square().sum(1) + 1e-30))[:, None]).clamp(-.999999*inner, .999999*inner)
                S = net.states(x); v = S[l - 1][:, i]
                if bool((((S[l][:, j] - t).abs() < 1e-11) & (v > lo + 1e-6) & (v < hi - 1e-6)).any()): seen[i].add(r); break
    return seen


def rich(net):
    if not net.covers() or not all(net.inside()): return False
    H = net.states(net.pool)
    return all(enough(s, net.layers[l - 1].G, net.layers[l - 1].K) for l in range(1, len(net.layers)) for j in range(H[l].shape[1]) for s in (curves if H[l - 1].shape[1] == 2 else points)(net, l, j, H))


def count(net):
    """redundant parameters: measured, by the formula, and the singular values on both sides of the gap"""
    J = net.jacobian(net.sample()); sv = singular_values(J); k = rank(sv, 1e-12); return J.shape[1] - k, net.redundant(), f'{sv[k - 1]:.0e} | {sv[k] if k < J.shape[1] else 0:.0e}'


if __name__ == '__main__':
    spline = lambda shape, G, K: [Layer('spline', a, b, G, K) for a, b in zip(shape[:-1], shape[1:])]; good = {True: [], False: []}
    for shape, G, K in [([2, 1, 1], 3, 3), ([2, 3, 1], 3, 3), ([3, 2, 1], 4, 3), ([2, 5, 1], 3, 3), ([3, 3, 2], 3, 2), ([4, 6, 2], 3, 3), ([2, 2, 2, 1], 3, 3), ([3, 3, 2, 2], 3, 3), ([4, 3, 2, 1], 3, 2), ([3, 3, 3, 1], 3, 3), ([4, 2, 1, 1], 5, 3), ([3, 2, 2, 2, 1], 3, 3), ([3, 3, 3, 3, 2], 3, 2), ([2, 9, 1], 3, 3), ([5, 4, 3], 5, 3), ([10, 5, 2], 5, 3)]:
        nets = [Net(spline(shape, G, K), seed) for seed in range(1, 41)]; cover = [n.covers() for n in nets]; ok = [c and rich(n) for c, n in zip(cover, nets)]; line = f'{shape}, G = {G}, K = {K}: hidden values visit all intervals in {sum(cover)} of 40 random networks, {sum(ok)} are rich.'
        for kind in (True, False):
            at = [i for i in range(40) if cover[i] and ok[i] == kind]
            if at: r, e, gap = count(nets[at[0]]); good[kind].append(r == e); line += f'  {"Rich" if kind else "Not rich"}, seed {at[0] + 1}: {r} redundant, {e} by the formula ({gap}).'
        print(line, flush=True)
    for kind in (True, False): print(f'{"rich" if kind else "not rich, all intervals visited"}: {sum(good[kind])} of {len(good[kind])} networks have the expected number of redundant parameters')
