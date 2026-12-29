"""Exact reductions of small MACE networks: the same energies and forces, and as many fixed entries as the formulas count."""
from mace_reduce import *
torch.set_num_threads(1)


def change(a, b, Z, n=20, atoms=8, box=5.):
    """largest change of the energies of the atoms and of the forces, relative to the largest one"""
    e = f = 0.
    for seed in range(n):
        s = cluster(atoms, Z, seed, box); x, y = (m({k: v.clone() for k, v in s.items()}, compute_force=True) for m in (a, b))
        e = max(e, ((x['node_energy'] - y['node_energy']).abs().max()/x['node_energy'].abs().max()).item()); f = max(f, ((x['forces'] - y['forces']).abs().max()/x['forces'].abs().max()).item())
    return e, f


if __name__ == '__main__':
    good = total = 0
    for design, density in (('skip', False), ('message', False), ('message', True)):
        for Z, c, q, L, J, b in ((3, 4, 2, 0, 6, 5), (3, 4, 2, 1, 6, 5), (3, 4, 2, 2, 6, 5), (4, 8, 3, 1, 6, 5), (10, 16, 4, 1, 6, 5), (2, 16, 4, 1, 6, 5)) + (((3, 256, 16, 2, 64, 8),) if design == 'skip' else ()):      # the last one: the network of the MACE paper for acetylacetone
            m = build(design, Z, c, q, L, (6, 6) if J == 6 else (64, 64, 64), b, seed=3, density=density); r, F = reduce(m, design, Z, c, q, L); N = sum(p.numel() for p in m.parameters()); k = sum(int(f.sum()) for f in F.values()); e = sum(redundant(design, Z, c, q, L, J=J).values())
            P = dict(r.named_parameters()); clean = all(bool(((P[n][f] == 0) | ((P[n][f] - 1).abs() < 1e-14)).all()) for n, f in F.items()); d = change(m, r, Z, 20 if c < 256 else 5); ok = clean and k == e and max(d) < 1e-9; good += ok; total += 1
            print(f'{design:8s}{"with density, " if density else "              "}{Z:2d} elements, {c:2d} channels, readout {q}, L = {L}: {N:7,d} parameters, {k:7,d} fixed to 0 or 1, {e:7,d} expected, change of energies {d[0]:.0e}, of forces {d[1]:.0e} {"" if ok else "WRONG"}', flush=True)
    print(f'{good} of {total} reductions keep the function and fix the expected number of entries')
