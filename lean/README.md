# Lean 4 formalization

A formalization, in Lean 4 with Mathlib, of the three papers of this repository: "Can an MLP Absorb
Its Skip Connection Exactly?" (the absorb paper), "On the Functional Dimension of a Family of
Analytic Neural Networks" (the dimension paper) and "Skip Connections Unlock at Least d_model²
Parameters per Layer" (the skips paper).

## Status

The numbered theorems, propositions, lemmas and corollaries of the three papers are stated and proved
here, the main theorems included, with one exception, the first sentence of Lemma A.21 of the skips
paper: the existence of an o-minimal structure with the exponential and the error function. Lemmas
A.21, A.23 and A.24 of that paper are on definable sets. The one consequence of these lemmas that the
theorems use is proved in `Tame/` by another route, for the same networks, so no theorem depends on
that sentence. The folder `OMinimal/`, an appendix that no other file imports, has the paper's route:
Lemmas A.23 and A.24, and the second sentence of Lemma A.21. For networks that mix ReLU, ReLU² or ReGLU
blocks with MLP blocks of another kind, the upper bound of Theorem 4.3 of the dimension paper takes the
space of the symmetries inside the blocks as a hypothesis here, and Lemma B.1 is stated for MLP blocks
of one kind, alone or with attention blocks.

The headers of the files of `Depth/` and `DepthMixed/`, and most rows of `STATEMENTS.md`, cite Appendix
D of the dimension paper by the numbers of an earlier version (commit `146cf38`), whose proof `Depth/`
follows. The proof of the present version is in `EqualRows/` and `PositionDepth/`.

Beyond the three papers, the library has the statements of a note of 12 December 2026 that
extends Theorem B.1, Lemma A.27 and Theorem 4.7 of the skips paper to attention with rotary
position embeddings and with a fixed bias on the scores (ALiBi). The results of four notes of 22 and 23
December 2026, that networks of attention blocks and MLP blocks without skip connections attain the
upper bound at any depth, and that the gain of the skip connections is exact for `ε = 0` too, are
Theorems 5.2 and D.1 of the dimension paper and Appendix J of the skips paper now. The proposition "No lossless reduction goes further" of the
extended abstract is proved for the same networks, with and without skip connections. The appendix of
the extended abstract on language models is proved in `OneHot/`: the functional dimension with a softmax
at the end, and on one-hot inputs. The appendices of the extended abstract are proved as well: the
explicit reductions, that they are lossless and reach this limit (`Lossless/`), the equivalent forms of
the functional dimension with the Fisher information matrix (`Dimension/`), and the global form for
`tanh` layers (`Residual/GlobalTanh.lean`, `Residual/GlobalTanhSkipless.lean`).
Their files are listed in the last sections of `STATEMENTS.md`.

The results that the papers take from the literature without a proof are proved here as well, for the
networks of the papers: Sard's theorem, and that the closure of the outputs of a skipless network on a
batch has measure zero when the outputs do (`Tame/`), and invariance of domain, for Proposition A.32 of
the skips paper and Proposition 4.6 of the absorb paper (`Brouwer/`). The global form for `tanh` layers is
proved for almost all weights without the theorem of Vlačić and Bölcskei (2021) that the paper cites for
it, and that theorem is proved as well, for every irreducible and non-degenerate `tanh` network on an
acyclic graph (`TanhIdent/`). No theorem on the networks of the papers takes a result from the literature as a hypothesis.

A statement counts as proved when `lake build` passes with no `sorry` in its file and the axiom
check shows the three standard axioms for it. The Lean statements were compared with the papers,
statement by statement, by readers who did not write them. A proof of a Lean statement that differs
from the paper's says nothing about the paper, so [`STATEMENTS.md`](STATEMENTS.md) puts each
statement of the papers beside its Lean statement and lists where the two differ on purpose.

## Layout

- [`STATEMENTS.md`](STATEMENTS.md): the index. Each statement of the papers beside its Lean
  statement, with its file; the definitions; the results from the literature.
- `SkipsLean/`: the library, 626 files. Tokens are rows and weights multiply on the right, as in
  the papers. One definition of a network serves the three papers: the hidden states are
  `h_ℓ = h_{ℓ-1} M_ℓ + f_ℓ(χ(h_{ℓ-1}) W_read^ℓ) W_write^ℓ`, with `M = 0` without skip connections,
  `M = 1` with identity skips, and a general `M` for learned skips.
- `checks/Axioms.lean`: prints the axioms behind 3511 declarations of the library.
- `ai_notes/`: technical notes of the formalization, with their own README: the status of every
  numbered statement, the reports of the readers, and numeric checks of statements.

| Folder of `SkipsLean/` | Files | Content |
|---|---|---|
| `Basic/` | 5 | RMSNorm and LayerNorm on rows: RMSNorm commutes with orthogonal matrices and with no other invertible matrix (for `ε = 0`, with their positive multiples); the computations that reduce LayerNorm to RMSNorm |
| `Network/` | 12 | blocks, networks, hidden states and the function of a network; MLP, gated and attention blocks; attention blocks with a position kernel and a position bias on the scores (rotary embeddings, ALiBi); networks of attention blocks and MLP blocks; biases; pre-LayerNorm networks; the blocks are real-analytic |
| `Activations/` | 13 | GELU, SiLU, ReLU and its square: analyticity, and GELU and SiLU far from zero through the Mills ratio, at real and complex arguments |
| `Generic/` | 13 | tools for statements at almost all parameters: zero sets of analytic functions, holomorphic extension, level sets, the dimensions of the groups of changes of basis |
| `Symmetry/` | 52 | changes of basis at the hidden states and the exact reduction; under pre-RMSNorm only orthogonal changes of basis pass; the symmetries inside the blocks, also with biases; permutations and sign flips; the groups that these generate, and where they act locally freely |
| `Dimension/` | 58 | the parameters as a vector space; functional dimension, its equivalent forms and the Fisher information matrix, also with the admissible inputs of ReLU, ReLU² and ReGLU blocks; the upper bounds from the symmetries; the equality condition and local identifiability; rank criteria |
| `OneBlock/` | 108 | the one-block theorems: tanh, GELU, ReLU, ReLU², gated and attention blocks, without skip connections, with identity skips and with full or upper triangular learned skips, without normalization and under pre-RMSNorm |
| `Depth/` | 77 | networks without skip connections at any depth (Theorem 5.2 of the dimension paper): tanh, GELU and gated blocks; inactive hidden units, where the count fails |
| `DepthMixed/` | 11 | networks of attention blocks and MLP blocks without skip connections at any depth, under pre-RMSNorm: one step for each kind of block, whatever the later blocks are |
| `EqualRows/` | 20 | the same networks in the three cases, without normalization and under pre-RMSNorm: inputs with almost equal tokens, and read weights that grow; networks that mix all kinds of block |
| `PositionDepth/` | 22 | the networks of the two folders above, without normalization and under pre-RMSNorm, with rotary position embeddings and with a fixed bias on the scores, also mixing all kinds of block (Theorem D.1 and Corollary 5.3 of the dimension paper, `MixedTheorem.lean`, `MixedIdentifiable.lean`): one score matrix for every pair of tokens |
| `Residual/` | 108 | learned skips reduce to identity skips; the one change of basis of a residual network; residual networks at any depth, with small writes; the gain of the skip connections; residual and skipless networks compute different functions; folding and dead units of ReLU blocks |
| `ResidualZero/` | 14 | residual networks of attention blocks and MLP blocks at any depth under pre-RMSNorm with `ε = 0`: they attain the bound, the gain of the skip connections is exact, and they are locally identifiable |
| `OrthogonalSkips/` | 3 | learned skips that range over the orthogonal group, under pre-RMSNorm with `ε ≥ 0`: the functional dimension of the family is that of the residual networks, and it is locally identifiable |
| `Lossless/` | 19 | no lossless reduction goes further: a reduction that fixes entries of the weights, any family of functions that depends on fewer numbers than the functional dimension in a locally Lipschitz way, also with jumps, and pruning; the explicit reductions with zeros and ones, which are lossless and reach this limit |
| `OneHot/` | 25 | language models: a softmax at the end costs `d_model` dimensions; the functional dimension on one-hot inputs, for networks whose first block is an attention block, with identity skips and without skips, in the three cases of the normalization; the changes of basis that pass after the first block for a vocabulary of `d_model + 1` words |
| `Tame/` | 10 | Sard's theorem for real-analytic maps; Khovanskii's bound on the zeros of Pfaffian systems; the outputs of the networks are Pfaffian functions of the weights, and the closure of a null set of outputs is null |
| `Absorb/` | 33 | the absorb paper: blocks that absorb their skip connection and blocks that never do, networks, RMSNorm, attention, limits, biases |
| `TanhIdent/` | 8 | the function of an irreducible and non-degenerate `tanh` network on any acyclic graph determines the network up to permutations and sign flips (Proposition 2 of Vlačić and Bölcskei, 2021), and the affine symmetries of `tanh` |
| `Brouwer/` | 3 | Brouwer's fixed point theorem and invariance of domain |
| `OMinimal/` | 8 | an appendix: o-minimal structures on the real field, monotonicity, cell decomposition, dimension, the closure of a definable set, the semialgebraic sets, and the definability of the outputs of the networks |
| `Literature/` | 3 | the statements of three results that the papers take from the literature: invariance of domain, which `Brouwer/` proves, and the two that `Tame/` proves |

## Building

Install [elan](https://github.com/leanprover/elan), then in this folder:

```
lake exe cache get    # downloads the compiled Mathlib
lake build            # must finish with no `sorry` warning
lake env lean checks/Axioms.lean
```

The last command prints the axioms behind 3511 declarations. Each line must show only `propext`,
`Classical.choice` and `Quot.sound`; a `sorryAx` would mean a proof that is not finished. Lean and
Mathlib are pinned to `v4.36.0` (`lean-toolchain`, `lakefile.toml`).
