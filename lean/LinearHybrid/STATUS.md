# Status of the formalization (work in progress)

Paper: "Linear Attention in Hybrid Language Models Has Almost No Redundant Parameters"
(`paper docs/in_progress/linear_attn_abstract`). Numbers of statements are those of the draft of
26 December 2026. This file says what is proved, how the rest is planned, and what may go wrong. It is
updated with every commit.

## Proved in Lean

- **Proposition 1**, the equivalence and four of the five transitions
  (`Memory/ChangeOfBasis.lean`): `readout_changeOfBasis_iff`, `follows_scalar`,
  `follows_diagonal_iff`, `follows_delta_iff`, `follows_delta_diagonal_iff`.
- **Lemma 6** (Free numbers), parts (a) and (b), as in the paper (`General/FreeNumbers.lean`):
  `freeNumbers`, `finrank_iInf_ker_le_of_freeNumbers`. The sets `I` and `𝒱` need not be open there. The
  same file has a form for fixed weights and inputs that grow along a line,
  `eq_zero_of_freeNumbers_line`, which is not in the paper.
- **Theorem 3 for abstract layers** (`General/Isolated.lean`): if every layer has at least `sym ℓ`
  symmetries (`LayerSpec.HasSymmetries`, from `HyperLatent`) and the property `Isolated` below, the
  functional dimension of the residual network is `Params - d² - ∑ sym ℓ`, or with `d (d - 1)/2`, at
  almost all weights (`ae_funDimOf_residualFam_of_isolated`).
- The softmax attention and MLP layers of `HyperLatent` have the property `Isolated`
  (`isolated_of_freeForm`).

- **The memory of Gated DeltaNet and Kimi Delta Attention** (`Layers/Delta.lean`, with
  `Layers/DeltaHead.lean` and `Layers/DeltaOneToken.lean`), the part of Lemma 7 for these layers that
  Theorem 3 needs: it is analytic, it has the maps (i) of Proposition 2 and the symmetries of its forget
  gates (`deltaCore_fixed`), and at some weights nothing else (`deltaCore_normRigid`). The proof uses
  the special weights of the plan below, so the first belief below is confirmed for this memory.

- **The memory of Mamba-2** (`Layers/Mamba2.lean`, with `Layers/Mamba2Head.lean` and
  `Layers/Mamba2OneToken.lean`), in the same form: `mamba2Core_fixed`, `mamba2Core_rigid`.
- **The output gates and forget gates of all models** (`Layers/Modules.lean`): a matrix `W_G` and the
  forget gates of Gated DeltaNet have no symmetries, products of rank `r` have exactly the maps (iii) of
  Proposition 2, and Kimi K3 has one more rescaling for every head.
- **The step "The output gates" of Lemma 7** for the layers with `f_t = g_t ⊙ p_t`
  (`Layers/GateNumbers.lean`, `Layers/OutputGates.lean`): a layer has the symmetries of its memory and of
  its gates (`gated_hasSymmetries`), and if these have no others, the layer is `Isolated`
  (`gated_isolated`).
- **Softmax attention with an output gate, before the gate** (`Layers/Softmax.lean`,
  `Layers/SoftmaxHead.lean`): `softmaxCore_symmetric`, and `softmaxCore_rigid`, which still rests on
  Lemma 8 (`gains`, see below). The proof is shorter than in the paper: it needs no free numbers, only
  inputs with all rows equal and inputs in which one row differs from the others.

Except for that one use of Lemma 8, none of these files has a `sorry`, and they use only the three
standard axioms.

## Stated, not proved yet

- Lemma 8 (`Layers/Gains.lean`), the rotations (`Memory/Rotation.lean`) and the memory of Mamba-3
  (`Layers/Mamba3.lean`): definitions, and theorems with `sorry`. In work.

## Not started

- The step "The output gates" for Mamba-2, whose normalization comes after the gate, and output
  normalizations with gains (`Core.normed`).
- Theorem 3 with all sizes written out.
- Proposition 2 and Appendix C, Theorem 4, Corollary 5.

## Plan of the proof of Theorem 3 (a shorter way than in the paper)

The upper bound and the step "Small writes, the ends" are already proved in `HyperLatent` for layers of
any kind (`ae_funDimOf_residualFam_le`, `tendsto_fderiv_denseFam`, `finrank_ends_le`). What is left is
one property for every layer, which can be proved layer by layer:

> **Isolated.** For every family of linear maps `R(h)` on a space `U`, analytic in the hidden state `h`,
> there are weights `q` of the layer such that the solutions `(η, u)` of
> `D_q 𝓛(χ(h))[η] + R(h) u = 0` for all `h` form a space of dimension at most
> `layer symmetries + dim {u | R(h) u = 0 for all h}`.

`R` stands for all other layers and for the matrix `Ξ` of equation (10). An induction over the layers
gives the lower bound of Theorem 3. For the softmax and MLP layers of the companion paper
the property follows from their `FreeForm`.

For a new layer the output is `f_j = g_j p_j`, with the output gate `g_j` and a factor `p_j` that the
memory computes. The proof splits in two.

1. *The output gates.* Only the weights of the output gates grow. Their sigmoids become free numbers,
   which separates the layer from `R` and leaves `ṗ_j = ϑ_j p_j` with constants `ϑ_j`, and gates that do
   not move. In Mamba-2 the normalization comes after the gate, and this step needs Lemma 6 in the
   form of the paper, with functions that are analytic in `μ = 1/λ`.
2. *The memory, at fixed weights.* Here one direction is given and the equation holds for all inputs, so
   the inputs can grow instead of the weights. We are free to choose the weights. With the taps
   `κ = (1, 0, …, 0)` and all columns that act on the input multiples `r_c e` of one vector, with numbers
   `r_c > 0` that are linearly independent over the rational numbers, inputs with one or two rows that
   are not zero suffice:
   - one row `x` at a token: the arguments of the queries, keys, values and write gates do not move;
   - a second row `ε y` at an earlier token, to first order in `ε`: the other taps do not move;
   - two rows: the forget gates do not move.

## Hypotheses used so far or planned

- `β_t > 0` in Proposition 1, and values of width at least 1.
- Tokens are `Fin n` with `n ≥ max(c, 2)`, `c ≥ 1` taps, `d ≥ 2`, and heads, key channels and value
  channels that are not empty.
- Every normalization has its own `ε > 0`.

## Beliefs, not yet checked in Lean

- The special weights above already have the smallest space of flat directions. This is confirmed for
  Gated DeltaNet, Kimi Delta Attention (both forms) and Mamba-2. For Mamba-3 the columns of `W_Q` and
  the columns `w^θ` should be linearly independent, and the gains such that `(γ^K_j γ^Q_j)²` are
  different.
- The one-token step needs only one channel of the queries, keys and values at a time: with the free
  numbers of all other channels at zero it is an identity between polynomials in four variables.
- For Theorem 4 the same two steps work if two properties are added for every memory: the factor `p_j`
  depends on earlier rows, and its derivative in the last row is injective somewhere.

## Concerns

- For Mamba-3 the inputs cannot grow in every direction, because the angles of the rotation would grow
  as well. The plan is to let them grow along a vector orthogonal to the columns `w^θ`.
- Theorem 4 needs the induction over the depth of `SkipsLean` with arbitrary later layers. It is open
  whether its statement can be used as it is for single layers in any order, or has to be stated again.
- The general lemma on softmax weights in `HyperLatent` asks for `d ≤ H d_h` in ungated attention. The
  scope of Theorem 3 in the paper has only `d_h ≤ d`.

## To do, in this order

1. Lemma 8. Then gated softmax attention is complete.
2. The step "The output gates" for Mamba-2, and `Core.normed`. Then Theorem 3 can be written out for
   Gated DeltaNet, Kimi Delta Attention, Mamba-2 and gated softmax attention.
3. The rotations and Mamba-3. Then Theorem 3 with all layers and sizes.
4. The dimensions in Proposition 1.
5. Proposition 2 and the reductions of Appendix C.
6. Theorem 4 and Corollary 5.
7. `STATEMENTS.md`, which puts every statement of the paper beside its Lean statement, and the check of
   the axioms.
