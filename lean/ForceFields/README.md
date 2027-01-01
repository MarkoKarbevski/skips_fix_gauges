# ForceFields: the force field MACE

A formalization, in Lean 4 with Mathlib, of Theorem 1 of "Most Parameters of the Force Field MACE-MP-0a Are Redundant" (`paper docs/in_progress/atoms_abstract`).

This is a library of its own beside the others. Its files are `ForceFields.lean` and the folder `ForceFields/`, its namespace is `ForceFields`, and it has its own entry in `lakefile.toml`. It imports the folder `General` of `GraphNets` with the functional dimension and the moves that keep all outputs, and no library imports it. Build it with `lake build ForceFields`, and then check the axioms of all its declarations with `lake env lean ForceFields/checks/Axioms.lean`.

| Paper | Lean |
|---|---|
| Section 2 and Appendix A, the network | `Design`, `mace` |
| **Theorem 1,** the number of redundant parameters as a formula | `ae_funDim_mace` |
| **Theorem 1,** MACE-MP-0a small: 3,116,160 of 3,847,696 | `mace_small` |
| **Theorem 1,** MACE-MP-0a medium: 3,612,032 of 4,688,656 | `mace_medium` |
| **Theorem 1,** MACE-MP-0a large: 4,233,344 of 5,725,072 | `mace_large` |

"For almost all weights" is `∀ᵐ θ`, for the Lebesgue measure on the space of all parameters. The functional dimension is `GraphNets.funDim`, the largest rank of the Jacobian of the outputs over all finite batches of inputs. An input is a group of atoms with one of them, and the output is its energy.

## What is arbitrary and what is assumed

- The theorem does not use which spherical harmonics, couplings and products of features the code takes. They are arbitrary in `Design`. The products only have to be products, so that a factor for a feature comes out with the number of times that it occurs.
- How many products are linearly independent is a hypothesis: at most 13, 16 and 20 for the degrees 0, 1 and 2. This is Lemma 3 of the paper, which computes them with characters of the rotation group. That computation is not formalized.
- The hidden layers of the small networks that read the distance are arbitrary functions of their `17,664` parameters, which are not reduced.
- The counts are lower bounds for the numbers of redundant parameters, as in the paper.
- Fixed factors in the public code, for example in its normalized activation, are left out. They rescale parameters and change no count.
- The proof counts the numbers that determine the energies and adds the moves of the factors. The paper fixes entries with a formula. The statement is the same. A reader who did not write it compared it with the paper and with the public code.
- Proposition 4 on later MACE models, Proposition 5 on few elements, and the counts for NequIP, SevenNet and Allegro are not formalized.
