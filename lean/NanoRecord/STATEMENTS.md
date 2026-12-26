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
  `forward_S2b_orthogonal` and `forward_S5_line7_*` take one matrix or number for every head or pair, `forward_S3` one `λ` for
  every hidden unit of every MLP, and `forward_S4a` one column for every source. The map of the
  paper for one head, pair, unit or source is the case where the others are the identity, `1`
  or `0`.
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
| Step 5, "the dimensions of these spaces add up to `𝒩`"; equation (5) | `symCount`, `finrank_dirs`, `symCount_record`; at the sizes of the record `finrank_dirs_record`; the five terms `symCountItems`, `symCount_eq_sum`, `symCountItems_record` | `Model/Count.lean` | proved; the first three compared |
| Step 5, the proof: the vectors are the derivatives of the maps at their base points | not stated | | |
| Steps 6, 7 and 8: for `θ ∈ 𝒢` the map `Λ_θ` is injective | `Generic`, `tangent_injective` | `Model/Independence.lean` | proved, compared |
| Step 8: the span has the dimension `𝒩` | `finrank_range_tangent` | `Model/IndependenceAE.lean` | proved, compared |
| Step 8, last claim: each of the five items alone | not stated | | |
| Step 9: almost all `θ` lie in `𝒢` | `ae_generic` | `Model/GenericAE.lean` | proved, compared |
| The second sentence, for the vectors of Step 5 and the total `𝒩` | `ae_tangent_injective` | `Model/IndependenceAE.lean` | proved, compared |
| Step 10 and the third sentence, the bound on the functional dimension | not stated | | |

Where these Lean statements differ from the text:

- **"Almost all".** `ae_generic` and `ae_tangent_injective` are stated for an additive Haar
  measure on any normed space `E` with a linear bijection onto the space of the parameters. The
  Lebesgue measure on the coordinates is one case, and all cases have the same sets of measure
  zero. The space is that of `Params`, with ten entries more than `ℝ^Par` (gains that `forward`
  does not read).
- **Sizes.** These two statements ask that the index types are finite and that there is a pair
  of heads, a plane of the rotation, a token and a hidden feature of the small nets; otherwise
  `𝒢` is empty.
- **The set `𝒢`.** `Generic` writes "the rank of `P` is the number of its columns" as the
  injectivity of `x ↦ P x`, and in the row 18 of the tables it asks for a nonzero entry of
  `E^(ℓ)` in the first group of some slice, where the paper has the group 0. So `Generic` holds
  on a set that contains `𝒢`.
- **Parameters of the families.** The parameter of (S1) for narrow queries and keys is a row
  `φ̇` with the matrix `blockdiag(φ̇_j Ω)` (`rotDeriv`); for wide ones a pair of such a row and an
  antisymmetric matrix; for (S2)(b) a pair `(ċ, Ȯ)` with `K̇ = ċ I + Ȯ`.

Not stated in Lean:

- that the vectors of `tangentFun` are the derivatives of the maps of `Model/Maps.lean` at their
  base points, and that the spaces of `Dirs` are the tangent spaces of the sets of parameters of
  the maps (the proof of Step 5); so no Lean statement connects the first sentence with the
  second;
- that the tangent directions of each of the five items alone span a space of the dimension of
  its term;
- the third sentence of Proposition 1, the bound `Par − 𝒩` on the functional dimension
  (Step 10);
- the further maps for `ε = 0` (Appendix B, last paragraph, and Section 5).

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
| Lemma 2 (iv) | not stated | | |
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
