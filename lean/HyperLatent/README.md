# HyperLatent: hyper-connections and latent attention

A formalization, in Lean 4 with Mathlib, of "Which Parameters of Hyper-Connections and Latent
Attention Are Redundant?" (`paper docs/in_progress/mhc_mla_abstract`).

This is a library of its own beside `SkipsLean`. Its files are `HyperLatent.lean` and the folder
`HyperLatent/`, its namespace is `HyperLatent`, and it has its own entry in `lakefile.toml`. It
imports `SkipsLean`; nothing in `SkipsLean` imports it, and no file of `SkipsLean` was changed for it.

## Status

All numbered statements of the paper are stated and proved: Proposition 1, Theorems 2 to 5, Lemmas 6
to 8, Corollary 9 and Lemmas 10 to 13. No file has a `sorry`, and no declaration uses an axiom
besides the three of Lean's standard library, `propext`, `Classical.choice` and `Quot.sound`
(`checks/Axioms.lean`). No theorem takes a result of the literature as a hypothesis. The facts on the
doubly stochastic matrix `𝒮(Ω)` that the paper cites, its existence, its uniqueness and the kernel of
its derivative, are proved here.

Every RMSNorm has its own constant `ε > 0`, as in the paper: one for each layer, one for the readout,
one for the gates of each layer of mHC and one for each latent of MLA.

Proved as well, for the three designs of the paper:

- the change of basis (2), and Proposition 1 without query compression;
- that trainable gains of the latents are redundant (Appendix B.1), which Table 2 uses;
- the reductions of Appendix E, applied together, and that they fix as many entries as Theorems 2, 4
  and 5 call redundant;
- the local identifiability at the end of Appendix E;
- both sentences of Section 5 on lossless reductions, the comparison with a standard transformer of
  the same number of parameters, and the arithmetic of Table 2.

Not formalized: Appendix F, whose counts the paper does not prove either, the numerical checks of
Appendix G, and the convergence of the iteration of Sinkhorn and Knopp, which the paper cites and
does not use.

A proof of a Lean statement that differs from the paper's says nothing about the paper. So
[`STATEMENTS.md`](STATEMENTS.md) puts each statement of the paper beside its Lean statement and lists
where the two differ.

## Where to start

- [`PaperForms.lean`](PaperForms.lean): Theorems 2, 4 and 5 with all widths, the scope of Appendix A,
  the layer symmetries and the numbers of parameters written out. To check what they say, read this
  file and the definitions of the networks:
  - `Streams/Defs.lean`: equations (1) and (5); `Networks/Families.lean`: the networks as functions of
    their parameters;
  - `Layers/Kinds.lean`, `Layers/Rotary.lean`, `Latent/Defs.lean`: the layers;
  - `Sinkhorn/Defs.lean`, `Manifold/Defs.lean`: the map `𝒮` and the connections (7) of mHC;
  - `SkipsLean/Dimension/FunDimFamily.lean`: the functional dimension `Skips.funDimOf`, the largest
    rank of the Jacobian over all finite batches of inputs.
- [`Main.lean`](Main.lean): the same theorems for general masks, position kernels and index types.
- [`STATEMENTS.md`](STATEMENTS.md): the index of all statements.

## How the proofs of Theorems 2, 4 and 5 are organized

A layer enters these proofs through two properties only.

- `LayerSpec.HasSymmetries` (`Layers/Spec.lean`): the directions of its symmetries and of the change of
  basis (2), for the upper bounds.
- `FreeForm` (`Layers/FreeForm.lean`), for the lower bounds: at some weights its attention weights and
  the outputs of its hidden units can be treated as independent numbers (Lemma 6), only its
  symmetries then leave its output alone, and Lemmas 10 and 11 hold.

Every kind of layer in the scope has both (`LayerKind.hasSymmetries` and `LayerKind.exists_freeForm`
in `Main.lean`). The theorems for networks follow for any layers with these two properties:
`ae_funDimOf_residualFam`, `ae_funDimOf_staticFam`, `ae_funDimOf_dsFam` and `ae_funDimOf_mhcFam`. A
new kind of layer is therefore added by proving the two properties for it. Lemmas 6, 10 and 11 for
almost all weights, as the paper states them, are proved beside this chain
(`Layers/FreeVariables.lean`, `Layers/Sees.lean`).

## Layout

| Folder or file | Files | Content |
|---|---|---|
| `Basic/` | 1 | the two normalizations and the changes of basis that pass them |
| `General/` | 7 | any analytic family of functions: flat directions, the generic value of the functional dimension, limits of rescaled Jacobians, parameters that enter through a submersion, local identifiability; Lemma 6 (free variables) and Lemma 7 (the ends); no smaller model computes the same functions |
| `Latent/` | 10 | latent attention, with and without query compression: Proposition 1, the gains of the latents, the scores and values as maps, the free form, the directions of the symmetries |
| `Layers/` | 13 | what a layer is, its symmetries and its free form; attention and MLP layers; free attention weights for any analytic scores; the kinds of layers and their scope; rotary embeddings; Lemmas 6, 10 and 11 for almost all weights; the symmetries inside a layer as maps, and the entries that they fix |
| `Streams/` | 1 | networks with several streams |
| `Static/` | 6 | static hyper-connections: Theorem 3, the connection matrix (13), Lemma 8, Corollary 9, the normal form of the connections of Appendix E |
| `Sinkhorn/` | 3 | the doubly stochastic matrix `𝒮(Ω)`: existence, uniqueness, analyticity, the kernel of the derivative; Lemma 13 |
| `Networks/` | 10 | the networks as families of functions; the change of basis (2); the dense network of Appendix C.4 with Lemma 12; Theorems 2 and 4 for abstract layers; local identifiability |
| `Manifold/` | 8 | mHC: the first order in the size of the writes, its limit, the step with free numbers, Theorem 5 for abstract layers, the reduction of the connections, local identifiability |
| `Main.lean` | 1 | Theorems 2, 4 and 5 for the layers of the paper |
| `GainNetworks.lean` | 1 | the same theorems for MLA layers with trainable gains on their latents |
| `Consequences.lean` | 1 | Section 5: no lossless reduction goes further |
| `PaperForms.lean` | 1 | Theorems 2, 4 and 5 with the widths and counts of the paper |
| `GainForms.lean` | 1 | Theorems 2 and 5 for latents with gains, with the widths and counts of the paper |
| `Reductions.lean` | 1 | Appendix E: the reductions applied together, and the number of the entries that they fix |
| `Comparison.lean` | 1 | Section 5: a standard transformer with the same number of parameters |
| `Numbers.lean` | 1 | the arithmetic of Table 2 and of the numbers in Sections 3 to 5 |
| `checks/Axioms.lean` | 1 | the axioms behind all declarations |

Conventions, as in the paper and in `SkipsLean`: tokens are rows, and weights multiply on the right.
The layers `1, …, L` of the paper are `0, …, L - 1` here.

## Building

In the folder `lean/`, with [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get                             # downloads the compiled Mathlib
lake build HyperLatent                         # must finish with no `sorry` warning
lake env lean HyperLatent/checks/Axioms.lean   # stops with an error if there is another axiom
```

`lake build` without a name builds `SkipsLean` only. Lean and Mathlib are pinned to `v4.36.0`
(`lean-toolchain`, `lakefile.toml`).
