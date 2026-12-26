# Statements: the paper beside the Lean code

The paper is "Which Parameters of a NanoGPT Speedrun Record Are Redundant?"
(`paper docs/in_progress/modded_nanogpt_abstract`), with the numbers of the PDF in the repository.
All files are in the folder `NanoRecord/`, and all names are in the namespace `NanoRecord`.

"Proved" means: `lake build NanoRecord` passes with no `sorry`, and the axiom check
(`checks/Axioms.lean`) shows only `propext`, `Classical.choice` and `Quot.sound`. "Compared" means
that a reader who did not write the Lean statement has compared it with the text of the paper.

## Proposition 1 (Symmetries of the record model)

First sentence: "The maps (S1) to (S5) of Appendix B keep the function `F_θ` of the record model,
for all weights `θ` and all sequences of tokens; the `H + 1` maps that rescale values under the
projection do so where every value `v` of the layers 1 and 3 has `‖v‖² > 10⁻⁸`."

Each theorem `forward_*` says `forward c θ' z = forward c θ z` for the image `θ'` of `θ` under
the map, for all constants `c`, all parameters `θ` and all sequences `z` of any length
(`forward_S5_line9'` says that the new `λ_k` exists and that this holds for it).

| Map of Appendix B | Lean | File | State |
|---|---|---|---|
| (S1), layers 1 and 8 | `forward_S1_layer1`, `forward_S1_layer8` | `Model/SymmetriesLocal.lean` | proved |
| (S1), layers 3 and 10 | `forward_S1_layer3`, `forward_S1_layer10` | `Model/SymmetriesLocal.lean` | proved |
| (S1), layers 0, 2, 5 | `forward_S1_layer0`, `forward_S1_layer2`, `forward_S1_layer5` | `Model/SymmetriesLocal.lean` | proved |
| (S2)(a) | `forward_S2a_layer0`, `forward_S2a_layer5` | `Model/SymmetriesLocal.lean` | proved |
| (S2)(b), with the condition on the values of layer 3 | `forward_S2b` | `Model/SymmetriesLocal.lean` | proved |
| (S2)(b) for `c = 1`, for all weights | `forward_S2b_orthogonal` | `Model/SymmetriesLocal.lean` | proved |
| (S2)(c) | the map `Params.S2c`; `forward_S2c` | `Model/Maps.lean`; `Model/SymmetriesTables.lean` | proved |
| (S2)(d), layer 1, with the condition on the values of layer 1 | `forward_S2d_layer1` | `Model/SymmetriesTables.lean` | proved |
| (S2)(d), layers 2 and 8 | `forward_S2d_layer2`, `forward_S2d_layer8` | `Model/SymmetriesTables.lean` | proved |
| (S2)(e) | `forward_S2e` | `Model/SymmetriesLayer10.lean` | proved |
| (S3) | `forward_S3` | `Model/SymmetriesLocal.lean` | proved |
| (S4)(a) | `forward_S4a` | `Model/SymmetriesLocal.lean` | proved |
| (S4)(b) | the map `Params.S4b`; `forward_S4b` | `Model/Maps.lean`; `Model/SymmetriesTables.lean` | proved |
| (S5), lines 1, 2, 3 | `forward_S5_line1`, `forward_S5_line2`, `forward_S5_line3` | `Model/SymmetriesLocal.lean` | proved |
| (S5), line 4 | `forward_S5_line4` | `Model/SymmetriesLayer10.lean` | proved |
| (S5), line 5 | `forward_S5_line5` (layers 0 to 6), `forward_S5_line5_layer8`, `forward_S5_line5_layer9` | `Model/SymmetriesLocal.lean` | proved |
| (S5), line 6 | `forward_S5_line6` | `Model/SymmetriesLayer10.lean` | proved |
| (S5), line 7 | `forward_S5_line7_layer3`, `forward_S5_line7_layer10` | `Model/SymmetriesLayer10.lean` | proved |
| (S5), line 8 | `forward_S5_line8` | `Model/SymmetriesLocal.lean` | proved |
| (S5), line 9 | `forward_S5_line9'`; in terms of the new `λ_k`: `forward_S5_line9`; `exists_sig_eq` | `Model/SymmetriesLocal.lean` | proved |
| (S5), lines 10, 11 | `forward_S5_line10`, `forward_S5_line11` | `Model/SymmetriesLayer10.lean` | proved |
| (S5), line 12 | `forward_S5_line12` | `Model/SymmetriesStream.lean` | proved |
| (S5), line 13 | `forward_S5_line13` | `Model/SymmetriesTables.lean` | proved |
| (S5), lines 14 to 17 | `forward_S5_line14`, `forward_S5_line15`, `forward_S5_line16`, `forward_S5_line17` | `Model/SymmetriesStream.lean` | proved |
| (S5), the last map | `forward_S5_last` | `Model/SymmetriesLayer10.lean` | proved |

All these statements, and the maps of `Model/Maps.lean`, have been compared with Appendix B by
a second reader, entry by entry; the reader found no statement that says something else or less
than Appendix B.

Where the Lean statements differ from the text of Appendix B:

- **Nonzero numbers.** The numbers `c > 0` of (S2)(d), (S2)(e) and (S5), except line 9, are
  nonzero real numbers `κ` in Lean, and `λ > 0` of (S2)(c) is `λ ≠ 0`; the paper's maps are among
  them. In (S2)(b),
  `K_i = κ_i O_i` with any real `κ_i`; the condition on the values after the map excludes
  `κ_i = 0` when the sequence has a token. The `λ` of (S3) are positive, as in the paper.
- **(S1).** For narrow queries and keys, `K` is any orthogonal matrix that commutes with the
  rotation `rotPlanes ϑ 1`. For wide ones, `K = blockdiag(A, B)` (`wideBlock`) with such an `A`
  and an orthogonal `B`. The matrices `blockdiag(rot φ_1, …, rot φ_{d_R/2}, K')` of the paper
  meet these hypotheses for all angles of the rotation. For pairwise distinct angles in `(0, π)`
  there are no others (`orthogonal_commute_rotary_iff`, `Lemmas/NormalizedScores.lean`, which is
  stated for the entries `(pl × Fin 2) ⊕ st`, so after a renaming of the entries).
- **Several maps at once.** `forward_S1_*`, `forward_S2a_*`, `forward_S2b`,
  `forward_S2b_orthogonal` and `forward_S5_line7_*` take one matrix or number for every head or
  pair, `forward_S3` one `λ` for every hidden unit of every MLP, and `forward_S4a` one column
  for every source. The map of the paper for one head, pair, unit or source is the case where
  the others are the identity, `1` or `0`.
- **The condition `‖v‖² > 10⁻⁸`** is `ValuesAbove1` and `ValuesAbove3` (`Model/Maps.lean`), asked
  of `θ` and of its image, as Appendix B says ("before and after the map"). Lean asks it of the
  layer of the map only: of layer 3 for (S2)(b) and of layer 1 for (S2)(d), where the sentence of
  Proposition 1 names both layers.
- **Leading channels.** `forward_S2c` and `forward_S4b` have the hypothesis that the leading
  channels that the gates of the value embeddings read lie in the first group of a slice. In the
  paper these are the channels 1 to 6, in the group 0 (fact (R2) of the proof).
- **(S4)(b).** The condition `Mᵀ b̄ = b̄` is written `b̄ ᵥ* M = b̄`.
- **(S5), line 9.** `forward_S5_line9` takes the new value `λ_k'` and multiplies the output `κ`
  by `sig(λ_k) / sig(λ_k')`; `forward_S5_line9'` is the form of the paper, for `c > 0` with
  `c sig(λ_k) < 1`.

The steps of the proof (Appendix B.1):

| Paper | Lean | File | State |
|---|---|---|---|
| Propagation ("a quantity is kept as soon as everything that its assignment reads is kept") | `SameLayers`, `forward_congr`, for the maps that keep every sublayer | `Model/Propagation.lean` | proved |
| Step 1 | first claim: `Skips.rmsRow_vecMul_orthogonal` (`SkipsLean/Basic/RMSNorm.lean`); second claim: `K 𝓡^φ Kᵀ = 𝓡^φ` for an orthogonal `K` that commutes with `𝓡` is inside `scoreNarrow_vecMul`, `scoreWide_vecMul`, `scorePaired_vecMul`, and that the block matrices are such `K` is one direction of `orthogonal_commute_rotary_iff` | `Model/Steps.lean`; `Lemmas/NormalizedScores.lean` | proved |
| Step 2 | inside the proofs of the maps that use it | | |
| Step 3 (i), (ii), (iii) | `scoreNarrow_eq`, `scoreWide_eq`, `scorePaired_eq` | `Model/Steps.lean` | proved |
| Step 4 (i) | `ybarSingle_vecMul`, `ybarPaired_vecMul` | `Model/Steps.lean` | proved |
| Step 4 (ii), the step with `α` | `projClamp_vecMul`; the remark on `c = 1` in the item (S2)(b): `projClamp_vecMul_orthogonal` | `Model/Steps.lean` | proved |
| Step 4 (iii), and the items (S1), (S2), (S3), (S5) on one sublayer | the 21 theorems of `Model/Sublayers.lean` (listed in its head) | `Model/Sublayers.lean` | proved |

Second sentence: "For almost all `θ` the tangent directions of the maps at `θ` are linearly
independent, of total dimension `𝒩 = 25,248 + 147,085 + 30,976 + 664 + 54 = 204,027`, for the
queries and keys, the values and outputs, the hidden units, the final mix and the gains, in this
order." It is formalized for the vectors that Step 5 of the proof lists, and for the total:

| Paper (Appendix B.1) | Lean | File | State |
|---|---|---|---|
| The vectors of `ℝ^Par`, "Blocks" | the space of the parameters: `AttnParams.equivProd`, `Params.equivProd` with the sum and the multiples field by field | `Model/Space.lean` | compared |
| Step 5, the families and their parameter spaces | `Dirs`; with `skewMat`, `rotDeriv` | `Model/Tangent.lean` | compared |
| Step 5, the list of the tangent directions | `tangentFun`, linear by `isLinearMap_tangentFun`; as a linear map `tangent` (the `Λ_θ` of Step 8) | `Model/Tangent.lean` | proved, compared |
| Step 5, "the dimensions of these spaces add up to `𝒩`"; equation (5) | `symCount`, `finrank_dirs`, `symCount_record`; at the sizes of the record `finrank_dirs_record`; the five terms `symCountItems`, `symCount_eq_sum`, `symCountItems_record` | `Model/Count.lean` | proved, compared |
| Step 5, the proof | in this form: each vector of the list is the velocity at `θ` of a curve of parameters that give the function of `θ`; the table of the curves below | `Model/Velocity.lean`, `Model/Curves*.lean` | proved, compared |
| Steps 6, 7 and 8: for `θ ∈ 𝒢` the map `Λ_θ` is injective | `Generic`, `tangent_injective` | `Model/Independence.lean` | proved, compared |
| Step 8: the span has the dimension `𝒩` | `finrank_range_tangent` | `Model/IndependenceAE.lean` | proved, compared |
| Step 8, last claim: each of the five items alone | the parameters of one item: `Dirs.only`, `Dirs.onlyₗ`; their dimension: `finrank_range_only`; the claim: `finrank_tangent_item`, at almost all `θ`: `ae_finrank_tangent_item` | `Model/Items.lean` | proved, compared |
| Step 9: almost all `θ` lie in `𝒢` | `ae_generic` | `Model/GenericAE.lean` | proved, compared |
| The second sentence, for the vectors of Step 5 and the total `𝒩` | `ae_tangent_injective` | `Model/IndependenceAE.lean` | proved, compared |
| Step 10 and the third sentence, the bound on the functional dimension | the table of the third sentence below | `Model/Differentiable.lean`, `Model/Kernel.lean`, `Model/Bound.lean` | proved, compared |

Where these Lean statements differ from the text:

- **"Almost all".** `ae_generic`, `ae_tangent_injective` and `ae_finrank_tangent_item` are
  stated for an additive Haar measure on any normed space `E` with a linear bijection onto the
  space of the parameters. The Lebesgue measure on the coordinates is one case, and all cases
  have the same sets of measure zero. The space is that of `Params`, with ten entries more than
  `ℝ^Par` (gains that `forward` does not read).
- **Sizes.** These three statements ask that the index types are finite and that there is a
  pair of heads, a plane of the rotation, a token and a hidden feature of the small nets;
  otherwise `𝒢` is empty.
- **The set `𝒢`.** `Generic` writes "the rank of `P` is the number of its columns" as the
  injectivity of `x ↦ P x`, and in the row 18 of the tables it asks for a nonzero entry of
  `E^(ℓ)` in the first group of some slice, where the paper has the group 0. So `Generic` holds
  on a set that contains `𝒢`.
- **Parameters of the families.** The parameter of (S1) for narrow queries and keys is a row
  `φ̇` with the matrix `blockdiag(φ̇_j Ω)` (`rotDeriv`); for wide ones a pair of such a row and an
  antisymmetric matrix; for (S2)(b) a pair `(ċ, Ȯ)` with `K̇ = ċ I + Ȯ`.
- **The five terms.** `symCountItems` is a list of five numbers, and `symCount_eq_sum` says that
  their sum is `symCount`. `finrank_range_only` (`Model/Items.lean`) says that a term is the
  dimension of the product of the parameter spaces of its item, where the item `k` is given by
  the fields of `Dirs` that `Dirs.only k` keeps. No statement gives the dimension of one
  parameter space alone, such as `𝔨_ℓ`. The three parts of the first term stand in another
  order than in equation (5).

The proof of Step 5, with the first half of the paragraph "Directions in the kernel" of Step 10:
"consider a differentiable curve of parameters of one family through its base point. If the maps
on this curve near the base point keep `F_θ(z)` for all `z ∈ Z`, then `F` is constant along the
curve of the images of `θ` near the base point."

`Params.HasVelocity σ w` (`Model/Velocity.lean`) says that the curve `σ : ℝ → Params` has the
derivative `w` at `0`, entry by entry, in each of the 39 fields of the parameters. The vectors
`Tan.S1`, …, `Tan.L18` are the 28 summands of `tangentFun`, and `tangentFun_eq_sum` says that
`tangentFun θ f` is their sum. Step 5 displays 30 formulas: `Tan.S1` holds the two of (S1),
`Tan.L5` the two of line 5, and the two of line 7 are `Tan.L7a` and `Tan.L7b`. Each theorem
`velocity_*` says, for every parameter `x` of its formula: there is a curve `σ` with `σ 0 = θ`
and with the velocity `Tan.* θ x` such that `forward c (σ s) z = forward c θ z` for all `s` near
`0`, all constants `c` and all sequences `z`. Six of the 30 theorems have a condition or a
restricted parameter, which the table names.

| Formula of Step 5 | Lean | File | State |
|---|---|---|---|
| The list is the sum of its formulas | `tangentFun_eq_sum` | `Model/Velocity.lean` | proved |
| (S1) | `velocity_S1` | `Model/CurvesMatrix.lean` | proved |
| (S2)(a) | `velocity_S2a` | `Model/CurvesMatrix.lean` | proved |
| (S2)(b), on the sequences on which every value of layer 3 has `‖v‖² > 10⁻⁸` at `θ` | `velocity_S2b` | `Model/CurvesMatrix.lean` | proved |
| (S2)(b) for `K̇ ∈ so(d_h)`, on all sequences | `velocity_S2b_orthogonal` | `Model/CurvesMatrix.lean` | proved |
| (S2)(c), for `b_ν[3] ≠ 0` | `velocity_S2c` | `Model/CurvesScaleA.lean` | proved |
| (S2)(d), on the sequences on which every value of layer 1 has `‖v‖² > 10⁻⁸` at `θ` | `velocity_S2d` | `Model/CurvesScaleA.lean` | proved |
| (S2)(d) for the layers 2 and 8, on all sequences | `velocity_S2d_layers28` | `Model/CurvesScaleA.lean` | proved |
| (S2)(e), (S3) | `velocity_S2e`, `velocity_S3` | `Model/CurvesScaleA.lean` | proved |
| (S4)(a), (S4)(b) | `velocity_S4a`, `velocity_S4b` | `Model/CurvesAffine.lean` | proved |
| (S5), lines 1 to 6 | `velocity_L1`, `velocity_L2`, `velocity_L3`, `velocity_L4`, `velocity_L5`, `velocity_L6` | `Model/CurvesScaleA.lean` | proved |
| (S5), line 7 | `velocity_L7a` (layer 3), `velocity_L7b` (layer 10) | `Model/CurvesScaleB.lean` | proved |
| (S5), line 8 and lines 10 to 17 | `velocity_L8`, `velocity_L10`, `velocity_L11`, `velocity_L12`, `velocity_L13`, `velocity_L14`, `velocity_L15`, `velocity_L16`, `velocity_L17` | `Model/CurvesScaleB.lean` | proved |
| (S5), line 9 and line 18 | `velocity_L9`, `velocity_L18` | `Model/CurvesAffine.lean` | proved |

A second reader has compared these statements with Step 5 and Step 10, vector by vector, with
the ranges of the parameters and the hypotheses. The reader found no statement that says
something else than this section claims; the statements say less than the proof of Step 5 in the
points listed under "Not stated in Lean".

Where these Lean statements differ from the text:

- **The curve.** A theorem `velocity_*` says that a curve with the three properties exists. It
  does not say that the parameters `σ s` are the images of `θ` under maps of the family, and it
  names no curve of parameters of the family through the base point. In the proofs `σ s` is such
  an image, for the maps of the theorems `forward_*` with the parameter `exp(s K̇)`, `1 + s ċ`,
  `exp(s ċ) exp(s Ȯ)`, `1 + s Ṁ`, `s ι` or `λ_k + s ċ`; for (S2)(c) and (S4)(b) the proofs
  apply the map of one pair or head to all of them in turn.
- **One formula, all its indices.** A theorem takes one parameter for every head, pair, layer or
  hidden unit of its formula, as the fields of `Dirs` do. The family of one index is the case
  where the other parameters are zero.
- **The condition `‖v‖² > 10⁻⁸`.** `velocity_S2b` and `velocity_S2d` ask it of `θ` only
  (`ValuesAbove3`, `ValuesAbove1`), for one sequence at a time: the curve is the same for all
  sequences, and how near to `0` the number `s` has to be depends on the sequence. This is the
  argument of Step 10 that the image stays in the open set `U_Z`. Each of the two theorems asks
  the condition of the layer of its map only, where `U_Z` asks it of the layers 1 and 3.
  `velocity_S2b_orthogonal` and `velocity_S2d_layers28` are the cases that Step 10 names as free
  of the condition.
- **Leading channels.** `velocity_S2c` and `velocity_S4b` keep the function for the constants
  whose leading channels lie in first groups, as `forward_S2c` and `forward_S4b` do.
  `velocity_S2c` asks `b_ν[3] ≠ 0`, which Step 5 assumes. `velocity_S4b` does not ask it; where
  `b_ν[3] = b_ν[7] = 0` its vector is zero, and the family (S4)(b) has more tangent directions
  there than the list.
- **The derivative** is taken entry by entry. Lean puts no norm on the space of the parameters
  here; in finite dimension the derivative of a curve in `ℝ^Par` is the derivative of its
  entries (`Params.HasVelocity.hasDerivAt_chart`, `Model/Kernel.lean`). The theorems
  `velocity_*` do not ask that the type `NB` of the rows of the n-gram table is finite; for an
  infinite `NB`, "entry by entry" is weaker than a derivative in a norm.

Not stated in Lean:

- that `tangent θ f` is the velocity of one curve for every `f`: the curves are stated for the
  28 formulas one at a time, and the composition of the families (paragraph "Families" of the
  proof) is not formalized;
- that the families have no other tangent directions than the vectors of the list, which is the
  claim that the spaces of `Dirs` are the whole tangent spaces of the sets of parameters of the
  maps (for example, that `𝔨_ℓ` is the tangent space of the group of the matrices `K` of (S1));
- the further maps for `ε = 0` (Appendix B, last paragraph, and Section 5).

Third sentence: "So the functional dimension of the record model is at most `Par − 𝒩` at almost
all weights at which these values have `‖v‖² > 10⁻⁸` on the inputs." Its proof is Step 10.

The parameters are read in a linear chart `e : E ≃ₗ[ℝ] Params` from a normed space `E` of finite
dimension. The inputs are sequences `z_k` for `k` in a finite set, each with its constants `c k`
and its length.
The Jacobian at `θ = e x` is the Fréchet derivative at `x` of
`y ↦ (forward (c k) (e y) (z k))_k`, and its rank is the dimension of the range of this
derivative.

| Paper (Appendix B.1, Step 10) | Lean | File | State |
|---|---|---|---|
| "Differentiability": on `U_Z` the function is differentiable in `θ` | `differentiableAt_forward`; for finitely many sequences `differentiableAt_forward_batch` | `Model/Differentiable.lean` | proved, compared |
| "Differentiability": `F_θ(z)` is locally Lipschitz and differentiable at almost all `θ` (Rademacher's theorem); the derivative is continuous on `U_Z` | not stated | | |
| A curve with a velocity entry by entry has this velocity in the chart | `Params.HasVelocity.hasDerivAt_chart` | `Model/Kernel.lean` | proved, compared |
| "Directions in the kernel": for one sequence, `b_ν[3] ≠ 0` and a `θ ∈ U_Z` at which the function is differentiable, the derivative vanishes on the tangent directions of all families | `fderiv_tangent_eq_zero` | `Model/Kernel.lean` | proved, compared |
| "Directions in the kernel", without the condition on the values: (S2)(b) with `K̇ ∈ so(d_h)`, and without S2d(1) | `fderiv_tangent_eq_zero_of_orthogonal`, with the other hypotheses of the row above | `Model/Kernel.lean` | proved, compared |
| "Conclusion", first half: the rank is at most `Par − 𝒩 + H + 1` | `finrank_range_fderiv_add_le_of_differentiable`, at the `θ ∈ 𝒢` at which the function is differentiable; the "almost all" of the paper is not stated | `Model/Kernel.lean` | proved, compared |
| "Conclusion", second half: for `θ ∈ U_Z ∩ 𝒢` the rank is at most `Par − 𝒩` | `finrank_range_fderiv_add_le`, where the function is differentiable at `θ`; at almost all `θ`, with the same hypothesis: `ae_finrank_range_fderiv_add_le`. `ae_rank_jacobian_le` has the hypothesis as a conclusion | `Model/Kernel.lean` | proved, compared |
| The third sentence | `ae_rank_jacobian_le`; at the sizes of the record, with `𝒩 = 204,027`: `ae_rank_jacobian_le_record` | `Model/Bound.lean` | proved, compared |
| `U_Z` is open; "The set `U_Z` is not empty"; so `U_Z` has positive measure | `isOpen_valuesAbove`; `exists_valuesAbove`; `measure_valuesAbove_pos` | `Model/Differentiable.lean`; `Model/Nonempty.lean` | proved, compared |

A second reader has compared these statements with Step 10 and with the third sentence. The
reader found no statement that says something else than the paper.

Where these Lean statements differ from the text:

- **`Par`.** The space of `Params` has ten entries that `forward` does not read
  (`forward_unread`), and `finrank ℝ E` counts them. So the `Par` of the paper is
  `finrank ℝ E − 10`, and the bound `rank ≤ Par − 𝒩` is written `rank + 𝒩 + 10 ≤ finrank ℝ E`.
  That `forward` reads every other entry is no Lean statement; the second reader has compared
  the fields of `Params` with Appendix A. No Lean statement gives `finrank ℝ E` as a formula in
  the sizes.
- **What the paper has through its model** is a hypothesis in Lean: `ε > 0`, a differentiable
  activation of the small nets (GELU in the record), and gates that read leading channels in
  first groups (the channels 1 to 6, in the group 0). The three statements on `U_Z` ask
  `ε > 0`, the two on the open set and on its measure a differentiable activation, where a
  continuous one would do, and none of them asks anything of the leading channels.
- **The inputs.** Every sequence of the finite set may have its own constants and its own
  length; the paper has one model.
- **"Almost all weights at which …"** is `∀ᵐ x, (the values are above the threshold at e x on
  all z_k) → …`: outside a set of measure zero, the bound holds at every `θ` of `U_Z`. The
  measure is an additive Haar measure on `E`. The set of sequences is fixed before "almost
  all"; in the proof the set of measure zero is the complement of `𝒢`, the same for all sets of
  sequences, which `finrank_range_fderiv_add_le` with `ae_generic` says and the statement
  `ae_rank_jacobian_le` does not. That `U_Z` has positive measure, so that the bound holds at
  some `θ`, is a statement of its own beside `ae_rank_jacobian_le`: `measure_valuesAbove_pos`.
- **Sizes.** The statements `ae_…` ask that the index types are finite and that there is a pair
  of heads, a plane of the rotation, a token and a hidden feature of the small nets.
  `ae_rank_jacobian_le_record` fixes the pairs of heads, the planes, the hidden units and the
  features of the small nets; the vocabulary (with a token), the rows of the n-gram table, the
  leading channels and all constants stay general. The three statements on `U_Z` ask finite
  index types, and those on its points and on its measure a plane of the rotation; without a
  pair of heads there is no value, and `U_Z` is the whole space.
- **Small sets of sequences.** The bound holds for every finite set of sequences. For a set
  that leaves `𝒩` or more entries of the tables unread, it follows from these entries alone;
  the sentence of the paper has the same property. What has content for every set of sequences
  is `fderiv_tangent_eq_zero` with `tangent_injective`: the `𝒩` independent tangent directions
  lie in the kernel of the Jacobian.
- **Differentiability.** Lean states that the derivative exists at every `θ` of `U_Z`. That it
  is continuous there is not stated, and neither is the claim that `F_θ(z)` is locally Lipschitz
  and differentiable at almost all `θ` (Rademacher's theorem). So the first half of the
  Conclusion is stated at the `θ ∈ 𝒢` at which the function is differentiable.
- **The functional dimension.** The paper defines it as the rank of the Jacobian on a large
  enough set of inputs. Lean bounds the rank for every finite set of sequences.

## The model (Appendix A)

| Paper | Lean | File | State |
|---|---|---|---|
| Sizes, fixed maps, parameters | `Head`, `Rot`, `Wide`, `Chan`, `Consts`, `Params`, `AttnParams` | `Model/Attention.lean`, `Model/Defs.lean` | compared |
| Inputs of the stream | `x0`, `ngram`, `rowsOf`, `gpre` | `Model/Defs.lean` | compared |
| Attention | `AttnParams.qhat`, `khat`, `val`, `out`; `scoreNarrow`, `scoreWide`, `scorePaired`; `window`, `windowPaired`, `attnWeight`; `ybarSingle`, `ybarPaired`; `projClamp`; `attnPaired`, `attnNarrow`, `attnWide` | `Model/Attention.lean`, `Model/Defs.lean` | compared |
| MLP | `mlp`, `mlpStep` | `Model/Defs.lean` | compared |
| The layers 0 to 10 | `c0`, `hbar0`, `h0`, …, `c9`, `muNet`, `aux10`, `xPrime`, `xSecond`, `n10`, `h10` | `Model/Defs.lean` | compared |
| Final mix (4) and output | `source`, `mixWeight`, `xFinal`, `forward` | `Model/Defs.lean` | compared |
| The list of maps (Appendix B) | `AttnParams.mulQK`, `mulVO`, `scaleVO`, `scaleS0`, `scaleS1`, `scaleWO`; `wideBlock`; `Params.mapAttn`, `scalePre`, `scalePost`, `scaleMu`, `scaleMu5`, `scaleNu`, `S2c`, `S4b` | `Model/Maps.lean` | compared |

The second reader found no place where the Lean definition and the text of Appendix A give
different functions. The head of `Model/Defs.lean` lists where Lean is more general: arbitrary
constants (`ε`, angles, scales, windows), arbitrary rows in the place of the sign rows and of the
hashes, any activation of the small nets, and tokens counted from `0`.

## The lemmas on matrices (Appendix C)

| Paper | Lean | File | State |
|---|---|---|---|
| **Lemma 2** (Rows with signs), (i) | `signs_iff` | `Lemmas/Signs.lean` | proved, compared |
| Lemma 2 (ii) | `signs_diagonal`; with it in Section 3: `orthogonal_diagonal` | `Lemmas/Signs.lean` | proved, compared |
| Lemma 2 (iii) | `card_not_told_apart_le`, as a count over all matrices of signs (`signRows`) | `Lemmas/Signs.lean` | proved, compared |
| Lemma 2 (iv) | the spaces `𝒴`, `𝒴₀`: `signsTwoY`, `signsTwoY₀`; `𝒴₀ ⊆ 𝒴`, for any two real rows: `signsTwoY₀_le`; the dimension: `ae_finrank_signsTwoY`, written `dim 𝒴 = dim 𝒴₀ + (n₊ − n)(n₋ − n)` with differences of natural numbers and the numbers as cardinalities of types, without the hypotheses `n₊ ≥ 1`, `n₋ ≥ 1` of the paper, which the proof does not use | `Lemmas/SignsTwoRows.lean` | proved, compared |
| **Lemma 3** (A weight per group), the equivalence | `groups_tfae` | `Lemmas/Groups.lean` | proved, compared |
| Lemma 3, "these `G` form a group" | `exists_subgroup_passesGroups` | `Lemmas/Groups.lean` | proved, compared |
| Lemma 3, the component of the identity | one inclusion: `blockDiagonal_of_isPreconnected`, `det_block_pos_of_isPreconnected`; the other inclusion is not stated | `Lemmas/Groups.lean` | proved, compared |
| Lemma 3, the orthogonal matrices and the dimension | `block_orthogonal`; the dimension as that of the antisymmetric block diagonal matrices: `finrank_skewBlockDiagonal` | `Lemmas/Groups.lean` | proved, compared |
| **Lemma 4** (A row read in slices) | `slices_iff`, `slices_orthogonal` | `Lemmas/Slices.lean` | proved, compared |
| **Lemma 5** (Leading channels), (i) | the set is compact: `isCompact_leading`; the dimension of its tangent spaces: `finrank_skew_leading`; that it is a smooth submanifold is not stated | `Lemmas/Leading.lean` | proved, compared |
| Lemma 5 (ii) | the matrices: `leading_iff_fromBlocks`; the group and its dimension are not stated | `Lemmas/Leading.lean` | proved, compared |
| **Lemma 6** (Normalized and rotated scores), (i) | `scores_eps_pos`, `scores_eps_zero` | `Lemmas/NormalizedScores.lean` | proved, compared |
| Lemma 6 (ii) | `score_mul_orthogonal`, `score_zero_smul_orthogonal` | `Lemmas/NormalizedScores.lean` | proved, compared |
| Lemma 6 (iii) | the matrices: `orthogonal_commute_rotary_iff`; a group: `exists_subgroup_commute_rotary`; the dimension as that of the antisymmetric matrices that commute with `𝓡`: `finrank_skewCommute` | `Lemmas/NormalizedScores.lean` | proved, compared |
| Lemma 6 (iv) | `scoresOffset_eps_pos`, `scoresOffset_eps_zero`, `scoreOffset_mul_orthogonal`, `scoreOffset_zero_smul_orthogonal` | `Lemmas/NormalizedScores.lean` | proved, compared |
| Lemma 6 (v) | `exists_scores_zero_not_commute`, `scores_zero_of_isEmpty_pos`, `scores_zero_of_isEmpty_zero`, `scores_one_two_eps_pos`, `scores_one_two_eps_zero` | `Lemmas/NormalizedScores.lean` | proved, compared |
| **Lemma 7** (A projection on the value) | `projOut_equivariant_iff` | `Lemmas/Projection.lean` | proved, compared |
| **Lemma 8** (Capped logits), (i), (ii), (iii) | `softmax_eq_iff`, `softmax_cap_eq_iff`, `softmax_cap_eq_iff_of_columns_eq` | `Lemmas/Cap.lean` | proved, compared |
| **Lemma 9** (A coefficient and its offsets) | `offsets_iff`; the count: `finrank_ker_offsetsMap`, `finrank_range_offsetsMap` | `Lemmas/Offsets.lean` | proved, compared |
| **Lemma 10** (Tables behind affine coefficients), (i) | `tables_iff` | `Lemmas/Tables.lean` | proved, compared |
| Lemma 10 (ii) | the matrices: `tables_fixed_iff`; the dimension: `sub_one_mem_fixedDirections_iff`, `finrank_fixedDirections`, `isOpen_isUnit_fixedDirections` | `Lemmas/Tables.lean` | proved, compared |

The head of each file quotes the lemma and says how its objects are written in Lean. Dimensions of
groups are stated as dimensions of spaces of antisymmetric matrices; that these spaces are the
tangent spaces of the groups at the identity is not proved here.

## Not started

Section 5 and Appendix D and E of the paper report measurements; they have no Lean statement.
