"""MACE networks with gates in their messages (RealAgnosticResidualNonLinearInteractionBlock, two layers): MACE-MH-1.  Functional dimension of small versions, and the count at the public size."""
from mace_networks import *
from gated import state
import time


def build_gated(Z=89, h=512, e=128, q=16, L=1, heads=6, radial=(64, 64, 64), bessel=10, lmax=3, correlation=3, density=64, seed=0, gain=1., **more):
    """Z elements, h channels of the hidden states, e channels of the edges, q units in the readout of every head, hidden states of degree 0 to L; density: hidden units of the density network, 64 in the public code; gain: factor on the gains of the normalizations in the radial networks"""
    torch.manual_seed(seed); B = modules.interaction_classes['RealAgnosticResidualNonLinearInteractionBlock']; P = 'eo'; ir = lambda c: o3.Irreps(' + '.join(f'{c}x{l}{P[l % 2]}' for l in range(L + 1)))
    m = modules.ScaleShiftMACE(**{**dict(r_max=6., num_bessel=bessel, num_polynomial_cutoff=5, max_ell=lmax, interaction_cls=B, interaction_cls_first=B, num_interactions=2, num_elements=Z, hidden_irreps=ir(h), edge_irreps=ir(e), use_edge_irreps_first=True, MLP_irreps=o3.Irreps(f'{q}x0e'), use_agnostic_product=True, apply_cutoff=False,
        atomic_energies=np.zeros((heads, Z)), avg_num_neighbors=1., atomic_numbers=list(range(1, Z + 1)), correlation=correlation, gate=torch.nn.functional.silu, radial_MLP=list(radial), radial_type='bessel', heads=[f'head {i}' for i in range(heads)], atomic_inter_scale=[1.]*heads, atomic_inter_shift=[0.]*heads), **more})
    from mace.modules.radial import RadialMLP
    if density != 64:
        for I in m.interactions: I.density_fn = RadialMLP([bessel + 2*h, density, 1])
    with torch.no_grad():
        for I in m.interactions: I.alpha.fill_(1.3); I.beta.fill_(.7); I.source_embedding.weight.mul_(500.); I.target_embedding.weight.mul_(500.)      # the initial values 20 and 0 hide the density, and embeddings of size 0.001 the elements
        for k, p in m.named_parameters():
            if '.net.1.weight' in k: p.mul_(gain)
    return m


def couplings(Z, L, lmax, correlation):
    """(coupling paths in all, paths that are combinations of others) of both layers"""
    m = build('skip', 1, 1, 1, L, (1,), 1, lmax=lmax, correlation=correlation); u = [U.shape[-1] - len(independent(U)[0]) for _, U, _ in contractions(m)]; return sum(u)


def redundant_gated(Z, h, e, q, L, heads, radial, bessel, lmax, correlation, density=64):
    n, Q, r = lmax + 1, q*heads, radial[0] + density; out = {}; assert Q > 1 or correlation > 2      # one quadratic form in the features of the last layer would have rotations as further free moves
    out['last hidden state'] = state(2*h, h, Q); out['hidden scalars between the layers'] = state(h + Z, h, min(Q, h) + e + heads); out['hidden vectors between the layers'] = L*state(h, h, e)
    out['embedding of the elements'] = state(Z, h, h + e) + max(e - Z, 0)*n*h
    assert Z <= min(h, r); out['embeddings for the radial networks'] = 2*(2*state(Z, h, r) + 2*r + 2*(bessel + 2*Z - 1)); out['shifts in front of the normalizations'] = 2*sum(w + 1 for w in radial[:-1])      # a normalization takes out the mean over the units
    out['dependent coupling paths'] = h*couplings(Z, L, lmax, correlation); out['readout weights that the choice of a head switches off'] = Q*(heads - 1)
    out['scales'] = 2 + (e + n*e + (n - 1)*h + n*h + (L + 1)*h) + ((L + 1)*e + paths(L, lmax)*e + (n - 1)*h + n*h + h); return out


def jacobian_heads(model, rows, Z, heads, seed=10000, atoms=6, box=4.5):
    ps = list(model.parameters()); out = []
    while len(out) < rows:
        s = cluster(atoms, Z, seed, box); s['head'] = torch.tensor([seed % heads]); e = model(s, training=True, compute_force=False)['node_energy']; seed += 1
        for i in range(len(e)): g = torch.autograd.grad(e[i], ps, retain_graph=i < len(e) - 1, allow_unused=True); out.append(torch.cat([torch.zeros(p.numel()) if a is None else a.reshape(-1) for a, p in zip(g, ps)]).numpy())
    return np.array(out)


if __name__ == '__main__':
    good = total = 0
    for k in (dict(Z=2, h=3, e=2, q=2, L=0, heads=1, radial=(3,), bessel=3, lmax=1, correlation=2, density=3), dict(Z=2, h=3, e=2, q=1, L=1, heads=2, radial=(3, 3), bessel=3, lmax=1, correlation=2, density=3), dict(Z=2, h=4, e=1, q=1, L=1, heads=1, radial=(3,), bessel=3, lmax=1, correlation=3, density=3), dict(Z=2, h=3, e=3, q=2, L=0, heads=1, radial=(3,), bessel=3, lmax=2, correlation=2, density=3)):
        t = time.time(); m = build_gated(**k, seed=1, gain=4.); N = sum(p.numel() for p in m.parameters()); s = spectrum(jacobian_heads(m, 3*N, k['Z'], k['heads'])); r = int(np.argmax(s[:-1]/s[1:])) + 1; c = redundant_gated(**k); x = sum(c.values()); ok = x == N - r; good += ok; total += 1
        print(f'{k}: {N} parameters, {N - r} redundant, {x} expected {c}, singular values {s[r - 1]:.0e} | {s[r]:.0e}, next gaps {[(int(i), f"{s[i]/s[i + 1]:.0e}") for i in np.argsort(-(s[:-1]/s[1:]))[:3]]} {"" if ok else "DIFFERENT"} {time.time() - t:.0f} s', flush=True)
    print(f'{good} of {total} networks have the expected number of redundant parameters')
    k = dict(Z=89, h=512, e=128, q=16, L=1, heads=6, radial=(64, 64, 64), bessel=10, lmax=3, correlation=3); c = redundant_gated(**k); N = 6_439_878; print(f'MACE-MH-1: {N:,} parameters, {sum(c.values()):,} redundant = {100*sum(c.values())/N:.1f} %', c)
