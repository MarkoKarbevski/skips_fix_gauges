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
  a network may be of different kinds, and Mamba-3 without output normalization does not need `d_v ≤ d`.
- **Proposition 1**, the equivalence and the five transitions with their matrices
  (`Memory/ChangeOfBasis.lean`, `Memory/Rotation.lean`): `readout_changeOfBasis_iff`, `follows_scalar`,
  `follows_diagonal_iff`, `follows_delta_iff`, `follows_delta_diagonal_iff`, `follows_rotation_iff`, and
  the dimension for Mamba-3, `finrank_commute_rot`.
- **Lemma 6** (Free numbers), parts (a) and (b), as in the paper (`General/FreeNumbers.lean`):
  `freeNumbers`, `finrank_iInf_ker_le_of_freeNumbers`. The sets `I` and `𝒱` need not be open there. The
  same file has a form for fixed weights and inputs that grow along a ray,
  `eq_zero_of_freeNumbers_ray`, which is not in the paper.
- **Lemma 8** (Gains): `gains` in `Layers/Gains.lean`.
- **Theorem 3 for abstract layers** (`General/Isolated.lean`): if every layer has at least `sym ℓ`
  symmetries (`LayerSpec.HasSymmetries`, from `HyperLatent`) and the property `Isolated` below, the
  functional dimension of the residual network is `Params - d² - ∑ sym ℓ`, or with `d (d - 1)/2`, at
  almost all weights (`ae_funDimOf_residualFam_of_isolated`).
- **The memories of all layers of the paper,** the part of Lemma 7 that Theorem 3 needs: each one is
  analytic, it has the symmetries of Proposition 2 at generic weights, and at some weights it has no
  others.
  - Gated DeltaNet and Kimi Delta Attention: `deltaCore_fixed`, `deltaCore_normRigid`
    (`Layers/Delta.lean`).
  - Mamba-2: `mamba2Core_fixed`, `mamba2Core_rigid` (`Layers/Mamba2.lean`).
  - Mamba-3: `mamba3Core_symmetric`, `mamba3Core_fixed` (`Layers/Mamba3Symmetries.lean`),
    `mamba3Core_rigid`, `mamba3Core_normRigid` (`Layers/Mamba3.lean`).
  - Softmax attention with an output gate: `softmaxCore_symmetric`, `softmaxCore_rigid`
    (`Layers/Softmax.lean`). The proof is shorter than in the paper: it needs no free numbers, only
    inputs with all rows equal and inputs in which one row differs from the others.
- **The output gates and forget gates of all models** (`Layers/Modules.lean`): a matrix `W_G` and the
  forget gates of Gated DeltaNet have no symmetries, products of rank `r` have exactly the maps (iii) of
  Proposition 2, and Kimi K3 has one more rescaling for every head.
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

## Not started

- The dimensions in Proposition 1 for the other four transitions.
- Proposition 2 as it stands in the paper, with the exact reductions, and Appendix C.
- Theorem 4 and Corollary 5.
- The numbers of Table 2.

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

## Hypotheses

- `β_t > 0` in Proposition 1, and values of width at least 1.
- Tokens are `Fin n` with `n ≥ max(c, 2)`, `c ≥ 1` taps, `d ≥ 2`, and heads, key channels and value
  channels that are not empty. `n ≥ 3` for softmax attention with rotary embeddings.
- Every normalization has its own `ε > 0`.

## Beliefs, not yet checked in Lean

- For Theorem 4 the same two steps work if two properties are added for every memory: the factor `p_j`
  depends on earlier rows, and its derivative in the last row is injective somewhere.

## Concerns

- Theorem 4 needs the induction over the depth of `SkipsLean` with arbitrary later layers. It is open
  whether its statement can be used as it is for single layers in any order, or has to be stated again.

## To do, in this order

1. A second reading of the statement of Theorem 3 against the paper.
2. Theorem 4 and Corollary 5.
3. The dimensions in Proposition 1, and the numbers of Table 2.
4. Proposition 2 and the reductions of Appendix C.
5. `STATEMENTS.md`, which puts every statement of the paper beside its Lean statement, and the check of
   the axioms.
