# Status of the formalization (26 December 2026)

All numbered statements of the paper are proved. No file in this folder has a `sorry`. What is not
proved is not stated in a file, but listed here.

## Proved

| Paper | Lean | File |
|---|---|---|
| **Theorem 1**, scales | `isSignedPerm_of_scales`, for one matrix `isSignedPerm_of_scales_eq`, the converse `exists_scales_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| Theorem 1, gates | `isSignedPerm_of_gates`, `isSignedPerm_of_gates_eq`, `exists_gates_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| **Theorem 2**, two or more timesteps; one timestep | `Design.theorem2`; `Design.theorem2_one` | `Main.lean` |
| **Corollary 3** | `Design.corollary3_one`, `Design.corollary3_two`, `Design.corollary3_second` | `Main.lean` |
| **Theorem 4** (i), for the modulation (12); in the form of Qwen-Image-2.1 | `Design.theorem4_one`; `Design.theorem4_one_qwen` | `Main.lean` |
| **Theorem 4** (ii), in both forms | `Design.theorem4_two`, `Design.theorem4_two_qwen` | `Main.lean` |
| **Proposition 11** | `Design.proposition11` | `Main.lean` |
| the networks and the scope of Theorem 2, with plain or with normalized queries and keys, with all widths as numbers | `Design`, `Design.InScope`, `Design.sym`, `Design.params` | `Main.lean` |
| the kinds of layers, with any position kernel, any index types and widths that differ between the layers; the network (2); "at a single timestep (2) is a network (1)" | `GainKind`; `gainEval`, `gainFam`; `gainEval_eq` | `Gains/Defs.lean` |
| Theorem 2 for any layers with three properties (`GainAdmissible`) | `GainAdmissible.ae_funDimOn`, `GainAdmissible.ae_funDimOn_one` | `Gains/Theorem.lean` |
| Theorem 4 for such layers | `GainAdmissible.ae_funDimOn_ada`, `ae_funDimOn_qwen`, `ae_funDimOn_ada_times`, `ae_funDimOn_qwen_times` | `Gains/Computed.lean` |
| all networks of the paper have these properties | `exists_gainAdmissible` | `Gains/Admissible.lean` |
| (F2) for any mixture of the kinds of layers, normalized queries and keys included, with skips and without | `ae_funDimOn_ofKinds_residual`; `ae_funDimOn_ofKinds_skipless` | `Gains/Residual.lean`; `Gains/Skipless.lean` |
| (F2) without skips: weights that are good for the network after a layer stay good with the layer in front, for any layers | `Good.exists_prepend`, `exists_finrank_flatOn_skiplessFam_le` | `Skipless/Step.lean`, `Skipless/Theorem.lean` |
| what this step uses of a layer: for heads with any analytic and odd scores; for the kinds of the companion library | `nonempty_layerData_heads`; `nonempty_layerData_plain` | `Skipless/Heads.lean`; `Skipless/Plain.lean` |
| Proposition 11 for the layers of `GainKind` | `ae_funDimOn_layerNorm` | `Gains/Admissible.lean`, `Gains/LayerNorm.lean` |
| the pathway (12) and the two forms of the modulation | `pathway`; `adaMod`, `qwenMod` | `Pathway/Defs.lean`; `Pathway/Theorem.lean` |
| Theorems 2 and 4 once more, for layers without gains as `SkipsLean` has them | `Admissible.ae_funDimOn`, `Admissible.ae_funDimOn_ada`, … | `Modulated/Transformer.lean`, `Pathway/Theorem.lean` |
| **Proposition 7**, Theorem 1 under LayerNorm | `exists_perm_of_scales_layerNorm` | `Basis/LayerNorm.lean` |
| **Lemma 8;** the remark after its proof, also for any invertible matrix in the place of the rotation; a criterion for "separates the planes" | `scores`; `scores_plain`, `scores_kernel`; `separatesPlanes_of_cos_ne` | `Design/Scores.lean` |
| **Lemma 9** (i) and (ii), at finitely many timesteps of any interval, for almost all weights, with and without biases | `exists_times_pathway` | `Pathway/Generic.lean`, `Pathway/Special.lean` |
| Lemma 9 (iii), in the form that Theorem 4 uses: for almost all `A`, `B` and `w` | `exists_times_sinh` | `Pathway/Generic.lean` |
| Lemma 9 (iv), with and without biases | `generically_linearIndependent_pathway`, `generically_linearIndependent_noBias` | `Pathway/Generic.lean`, `Pathway/Timesteps.lean` |
| **Lemma 10** | `diagonals` | `Basis/LayerNorm.lean` |
| the network Qwen-Image-2.1 with all its weights, for any sequence of tokens | `Qwen21.Design`, `Qwen21.Design.Entry`, `Qwen21.Design.eval` | `Design/QwenImage21.lean` |
| **Theorem 5** | `Qwen21.Design.theorem5` | `Exact/Theorem.lean` |
| the released sizes are in its scope; the sequences of the published code, a text and a target image, satisfy its hypothesis on the inputs | `Qwen21.inScope_released`; `Qwen21.nonempty_rich_textImage` | `Exact/Theorem.lean`; `Exact/Layouts.lean` |
| Theorem 5, the upper bound: for almost all weights of Qwen-Image-2.1 there are weights with the same function and with the listed entries fixed; so at most `Params` minus their number count | `Qwen21.Design.ae_exists_reduced`; `Qwen21.Design.ae_funDimOn_add_redundant_le` | `Design/Qwen21Reduction.lean`; `Exact/Theorem.lean` |
| its number of parameters, `7,115,124,736`, and of redundant ones, `17,180,736` | `Qwen21.Design.card_entry`, `card_fixed`, `Qwen21.params_released`, `redundant_released` | `Design/Qwen21Reduction.lean` |
| the networks Qwen-Image and Wan 2.2 with all their weights | `QwenImage.eval`, `Wan.eval` | `Design/QwenImage.lean`, `Design/Wan.lean` |
| Theorem 5, the derivative of the network, and its limit for small writes | `Qwen21.Design.hasDerivAt_eval`, `outDir_eq_zero_iff`; `tendsto_fderiv_eval` | `Exact/Directions.lean`; `Exact/Limit.lean` |
| free attention weights and gate numbers; they are free for almost all weights | `Qwen21.Design.exists_finrank_flatOn_le`; `ae_freeAt` | `Exact/FreeNumbers.lean`; `Exact/GenericScores.lean` |
| generic weights | `Qwen21.Design.GoodAt`, `generically_good` | `Exact/Good.lean`, `Exact/GenericWeights.lean` |
| Steps 1 to 4 for the network | `Qwen21.Design.later_heads`, `later_units`; `first_rigid` | `Exact/Later.lean`; `Exact/First.lean` |
| the same steps as statements on matrices: the later layers | `unit_flat`, `units_two_timesteps`, `heads_flat`, `eq_zero_of_heads` | `Exact/LaterLayers.lean` |
| the first layer at one timestep, and at several | `score_eq_zero`, `exists_rotation`; `exists_common` | `Exact/OneTimestep.lean`, `Exact/Timesteps.lean` |
| the scale, the heads, the scores, and the text projection | `exists_rescaling`, `exists_head_symmetry`, `scores_of_self`; `text_rigid` for `GeluLike` activations, `geluLike_tanhGelu`, `geluLike_gelu` | `Exact/Ends.lean`, `Exact/Text.lean` |
| Step 5 and the count | `Qwen21.Design.eq_zero_of_freeFlat`, `finrank_le_of_freeFlat` | `Exact/Kernel.lean` |
| **Proposition 6** for Qwen-Image: the reduction, and the numbers `20,430,401,088` and `167,389,122` | `QwenImage.ae_exists_reduced`; `QwenImage.card_entry`, `card_fixed`, `params_released`, `redundant_released` | `Design/QwenImageReduction.lean` |
| **Proposition 6** for Wan 2.2: the reduction, and the numbers `14,288,491,584` and `80,650,345` (A14B), `4,999,787,712` and `33,942,751` (5B) | `Wan.ae_exists_reduced`; `Wan.card_entry`, `card_fixed`, `params_releasedA14B`, `redundant_releasedA14B`, `params_released5B`, `redundant_released5B` | `Design/WanReduction.lean` |

The theorems for any layers ask three things of the architecture (`GainAdmissible`): the functional
dimension of the network without conditioning at almost all weights (F2), the linear spaces of the layer
symmetries (`GainSyms`), and one choice of the matrix that reads and of two scales at which equation (8)
has only the trivial solution (`Rigid`).

(F2) for layers without gains is in `SkipsLean`, with and without skips. Layers with normalized queries and
keys are new here. With skips they are layers of `HyperLatent`, which has (F2) for residual networks of any
layers with two properties. Without skips the proof of `SkipsLean` had to be redone. It is shorter here,
because it is only about RMSNorm with `ε > 0`, where the network is analytic at all hidden states: the
layer in front of a network is treated without reference to its place, and the values of the heads need no
special choice.

Every statement uses only the three axioms of Lean's standard library (`checks/Axioms.lean`).

## Where the Lean differs from the paper

- Theorems 2 and 4 allow `d_h ≤ d ≤ H d_h` in the place of `H d_h = d`. In the general form
  (`exists_gainAdmissible`) the layers of one network may have different masks, widths and kinds, and a fixed
  bias on the scores.
- Theorem 4 (i) is about any set of timesteps that contains an interval. Its frequencies are positive and
  pairwise different, and the pathway has at least one frequency and one hidden number.
- Theorem 5 is about any set of sequences of tokens that contains a rich one (`Qwen21.Rich`): two text
  tokens at consecutive positions, and three target tokens, two of them next to the first one in height and
  in width, that attend to each other and to the text. The mask is arbitrary otherwise. The set of timesteps
  is any set that contains an interval, and the output is read at the target tokens.
- **Lemma 9 has a shorter proof.** Its conditions are analytic in the weights, so one choice of the weights
  is enough. With `z_j = 2^j cos(ω₁ t)` and `e_k = 2^k e` all poles are explicit, and Rouché's theorem is
  not needed. Part (iii), for almost all `w`, follows from (i) and a count of dimensions, without complex
  numbers.
- `Design/FiveCoordinates.lean` has a lemma of an earlier proof of Theorem 5. Nothing uses it.

## Plan

1. A second reader compares the statements with the paper.
2. The other claims of Appendix D of the paper (shifts, biases, learned skips) are not formalized.

## What we believe

- The counts of Proposition 6 are exact for almost all weights. This is measured, not proved.
- With shifts and biases, and with learned skips, the formulas of Appendix D hold for almost all weights.

## Concerns

- The statements were compared with the paper only by those who wrote them.
