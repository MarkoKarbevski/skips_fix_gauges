# Status of the formalization (work in progress)

Paper: "Linear Attention in Hybrid Language Models Has Almost No Redundant Parameters"
(`paper docs/in_progress/linear_attn_abstract`). Numbers of statements and equations are those of the
draft of 26 December 2026. This file says what is proved, how the rest is planned, and what may go
wrong. It is updated with every commit.

No file of the library has a `sorry`, and the theorems named here use only the three standard axioms of
Lean.

## Proved in Lean

- **Theorem 3,** with all layers, widths and counts written out (`Main.lean`): `funDim_hybrid_none`,
  `funDim_hybrid_rms`. The layers are defined in `HybridLayer.lean`, with their maps
  (`HybridLayer.spec`), their *layer symmetries* (`HybridLayer.sym`, the last row of Table 1 and
  Appendix A), their numbers of parameters (`HybridLayer.params`, `HybridLayer.finrank_wt`) and the scope
  of Appendix A (`HybridLayer.InScope`). It is a little more general than in the paper: the MLP layers of
  a network may be of different kinds, Mamba-3 without output normalization does not need `d_v ≤ d`, the
  values of gated softmax attention may have another width than its queries and keys, and some layers may
  have no head. Inputs and outputs have at least the width `d ≥ 2` of the hidden states.
- **Theorem 4 and Corollary 5,** in the same form (`MainSkipless.lean`): `funDim_skipless_none`,
  `funDim_skipless_rms`, `funDim_residual_eq_skipless_none`, `funDim_residual_eq_skipless_rms`. The
  hypothesis on the number of channels is `HybridLayer.Wide`. It asks for `d ≤ H d_v`, and for softmax
  attention without an output gate for `d ≤ H d_h` in place of the `d = H d_h` of the paper.
- **Proposition 1:** the equivalence, `readout_changeOfBasis_iff` (`Memory/ChangeOfBasis.lean`), and the
  table with the matrices and their dimensions for all five transitions, `basisChanges_scalar`,
  `groupDim_scalar` and so on (`Memory/Dimension.lean`). The dimension of a group of matrices is that of
  its Lie algebra.
- **Lemma 6** (Free numbers), parts (a) and (b), as in the paper (`General/FreeNumbers.lean`):
  `freeNumbers`, `finrank_iInf_ker_le_of_freeNumbers`. The sets `I` and `𝒱` need not be open there. The
  same file has a form for fixed weights and inputs that grow along a ray,
  `eq_zero_of_freeNumbers_ray`, which is not in the paper.
- **Lemma 8** (Gains): `gains` for all gains that satisfy two explicit conditions, and `ae_gains`, which
  says that almost all gains do (`Layers/Gains.lean`).
- **The numbers of Table 2** and those in the text of Section 5 (`Numbers.lean`).
- **Theorem 3 for abstract layers** (`General/Isolated.lean`): if every layer has at least `sym ℓ`
  symmetries (`LayerSpec.HasSymmetries`, from `HyperLatent`) and the property `Isolated` below, the
  functional dimension of the residual network is `Params - d² - ∑ sym ℓ`, or with `d (d - 1)/2`, at
  almost all weights (`ae_funDimOf_residualFam_of_isolated`).
- **Theorem 4 for abstract layers** (`Networks/Skipless.lean`): if every layer has at least `sym ℓ`
  symmetries and the property `Chained` below, the functional dimension of the skipless network is
  `Params - (L + 1) d² - ∑ sym ℓ`, or with `d (d - 1)/2` (`ae_funDimOf_skiplessFam_of_chained`).
- **The memories of all layers of the paper,** the part of Lemma 7 that Theorem 3 needs: each one is
  analytic, its symmetries have at least the dimension that Proposition 2 counts at generic weights, and
  at some weights they have no larger one.
  - Gated DeltaNet and Kimi Delta Attention: `deltaCore_fixed`, `deltaCore_normRigid`
    (`Layers/Delta.lean`).
  - Mamba-2: `mamba2Core_fixed`, `mamba2Core_rigid` (`Layers/Mamba2.lean`).
  - Mamba-3: `mamba3Core_symmetric`, `mamba3Core_fixed` (`Layers/Mamba3Symmetries.lean`),
    `mamba3Core_rigid`, `mamba3Core_normRigid` (`Layers/Mamba3.lean`).
  - Softmax attention with an output gate: `softmaxCore_symmetric`, `softmaxCore_rigid`
    (`Layers/Softmax.lean`). The proof is shorter than in the paper: it needs no free numbers, only
    inputs with all rows equal and inputs in which one row differs from the others.
- **The output gates and forget gates of all models** (`Layers/Modules.lean`): the symmetries of a matrix
  `W_G` and of the forget gates of Gated DeltaNet have the dimension `0`, those of a product of rank `r`
  the dimension `r²` of the maps (iii) of Proposition 2, and Kimi K3 has one more for every head.
- **The output normalizations with gains** (`Layers/OutputNorm.lean`): `Core.normed_symmetric`,
  `Core.normed_rigid`.
- **The step "The output gates" of Lemma 7** for the layers with `f_t = g_t ⊙ p_t`
  (`Layers/OutputGates.lean`: `gated_hasSymmetries`, `gated_isolated`) and for Mamba-2, whose
  normalization comes after the gate (`Layers/OutputNorm.lean`: `gatedNorm_hasSymmetries`,
  `gatedNorm_isolated`): a layer has the symmetries of its parts, and if the parts have no others, the
  layer is `Isolated`.
- The MLP layers of `HyperLatent` are `Isolated` (`isolated_of_freeForm`), and so is softmax attention
  without an output gate (`Layers/Attention.lean`). The theorem of `HyperLatent` on attention asks for
  `d ≤ H d_h`, but the scope here has only `d_h ≤ d`. So we apply it to a layer with `d` more heads, and a
  part of an isolated layer is isolated (`isolated_of_sum` in `General/Sum.lean`).

- **The step of the proof of Theorem 4 for the new layers** (`Layers/GatedChained.lean`), from Lemma 7
  with a motion of the input: `Layers/GatedStep.lean` has the statements (G1) and (G2) with free numbers,
  `Layers/GatedForm.lean` carries them to the true numbers at large weights, and
  `Layers/GoodWeights.lean` shows that one choice of the weights has all properties that the step needs.
  `Layers/Varies.lean` has what it needs of the memories: every channel depends on earlier tokens, the
  numbers of a token depend only on earlier rows, and they see all motions of the row of their token.
- The softmax and MLP layers of the companion paper are `Chained` (`Layers/ChainedOld.lean`).

## Not started

- Proposition 2 as it stands in the paper, with the exact reductions, and Appendix C. The statements for
  whole networks are written, their proofs are in progress.

## The proof of Theorem 3 (a shorter way than in the paper)

The upper bound and the step "Small writes, the ends" are already proved in `HyperLatent` for layers of
any kind (`ae_funDimOf_residualFam_le`, `tendsto_fderiv_denseFam`, `finrank_ends_le`). What is left is
one property for every layer, which can be proved layer by layer:

> **Isolated.** For every family of linear maps `R(h)` on a space `U`, analytic in the hidden state `h`,
> there are weights `q` of the layer such that the solutions `(η, u)` of
> `D_q 𝓛(χ(h))[η] + R(h) u = 0` for all `h` form a space of dimension at most
> `layer symmetries + dim {u | R(h) u = 0 for all h}`.

`R` stands for all other layers and for the matrix `Ξ` of equation (12). An induction over the layers
gives the lower bound of Theorem 3. For the softmax and MLP layers of the companion paper
the property follows from their `FreeForm`.

For a new layer the output is `f_j = g_j p_j`, with the output gate `g_j` and a factor `p_j` that the
memory computes. The proof splits in two.

1. *The output gates.* Only the weights of the output gates grow. Their sigmoids become free numbers,
   which separates the layer from `R` and leaves `ṗ_j = ϑ_j p_j` with constants `ϑ_j`, and gates that do
   not move.
2. *The memory, at fixed weights.* Here one direction is given and the equation holds for all inputs, so
   the inputs can grow instead of the weights, and we are free to choose the weights. All columns that
   act on the input are multiples of a few unit vectors, by numbers that are linearly independent over
   the rational numbers, the taps are `κ = (1, 0, …, 0)`, and the biases are zero. Then inputs with one
   or two rows that are not zero suffice. In Mamba-3 the inputs grow along a vector orthogonal to the
   columns `w^θ`, so that the angles of the rotation stay as they are.

## The proof of Theorem 4

The induction of the paper runs over the layers of one fixed kind of network. Here one property of a
single layer takes its place, so that layers can follow each other in any order:

> **Chained.** For every later part `r` of a network, with an analytic output `B(y)` whose derivative is
> injective for some `y`, and with motions `R(y) u` along its own weights, there are weights `q` of the
> layer such that (G1) the derivative of `h ↦ B(𝓛_q(χ(h)))` is injective for some `h`, and (G2) the space
> of the pairs of equation (13) grows by at most `dim 𝔤 + layer symmetries` when the layer is put before
> `r`.

(G2) for a new layer follows the proof of Lemma 7. The first two steps, "The output gates" and "The
change of basis", are proved with the numbers of the gates as the only free numbers. They leave a pair
of equation (8) for the memory, which is the equation of Theorem 3, so the work on the memories is used
again without a change. For (G1) the paper lets the gates stand still. In Lean this is done for Kimi
Linear, whose gates have a small rank, and for Mamba-2. For the other layers the gates have at least `d`
columns, and then one large number at all gates is enough.

## Hypotheses

- `β_t > 0` in Proposition 1, and values of width at least 1.
- Tokens are `Fin n` with `n ≥ max(c, 2)`, `c ≥ 1` taps, `d ≥ 2`, and heads, key channels and value
  channels that are not empty. `n ≥ 3` for softmax attention with rotary embeddings.
- Every normalization has its own `ε > 0`.

## Concerns

- A second reader has compared the definitions of the layers and the statements of Theorems 3 and 4,
  Corollary 5, Proposition 1 and Lemmas 6 and 8 with the paper. One difference was found and repaired:
  gated softmax attention had the same constants `ε` for all heads.
- Lemma 7 is not stated in Lean in the form of the paper. In its place are the properties `Isolated` and
  `Chained` below, which say what the two theorems need of a layer.

## To do, in this order

1. Proposition 2 and the reductions of Appendix C.
2. `STATEMENTS.md`, which puts every statement of the paper beside its Lean statement, and the check of
   the axioms.
