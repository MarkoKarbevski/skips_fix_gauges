# Status of the formalization (work in progress)

Paper: "Linear Attention in Hybrid Language Models Has Almost No Redundant Parameters"
(`paper docs/in_progress/linear_attn_abstract`). Numbers of statements are those of the draft of
26 December 2026. This file says what is proved, how the rest is planned, and what may go wrong. It is
updated with every commit.

## Proved in Lean

- **Proposition 1**, the equivalence and four of the five transitions
  (`Memory/ChangeOfBasis.lean`): `readout_changeOfBasis_iff`, `follows_scalar`,
  `follows_diagonal_iff`, `follows_delta_iff`, `follows_delta_diagonal_iff`.

## Not yet started, or in part

- Proposition 1: the rotations of Mamba-3, and the dimensions of the last column.
- Proposition 2, Theorems 3 and 4, Corollary 5, Lemmas 6 to 8, Appendix C.

## Plan of the proof of Theorem 3 (a shorter way than in the paper)

The upper bound and the step "Small writes, the ends" are already proved in `HyperLatent` for layers of
any kind (`ae_funDimOf_residualFam_le`, `tendsto_fderiv_denseFam`, `finrank_ends_le`). What is left is
one property for every layer, which can be proved layer by layer:

> **Isolated.** For every family of linear maps `R(h)` on a space `U`, analytic in the hidden state `h`,
> there are weights `q` of the layer such that the solutions `(η, u)` of
> `D_q 𝓛(χ(h))[η] + R(h) u = 0` for all `h` form a space of dimension at most
> `layer symmetries + dim {u | R(h) u = 0 for all h}`.

`R` stands for all other layers and for the matrix `Ξ` of equation (10). An induction over the layers
gives the lower bound of Theorem 3. For the softmax and MLP layers of the paper by Karbevski and Mijoski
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

- The special weights above already have the smallest space of flat directions. By hand this holds for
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

1. Rotations and the dimensions in Proposition 1.
2. The property `Isolated`, its induction over the layers, and Theorem 3 for abstract layers.
3. Definitions of the five designs and of gated softmax attention; the step "output gates".
4. The memories, one by one: Gated DeltaNet and Kimi Delta Attention, Mamba-2, Mamba-3 with Lemma 8,
   gated softmax attention.
5. Proposition 2 and the reductions of Appendix C.
6. Theorem 4 and Corollary 5.
7. `STATEMENTS.md`, which puts every statement of the paper beside its Lean statement, and the check of
   the axioms.
