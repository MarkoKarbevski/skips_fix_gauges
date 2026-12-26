# Statements: the paper beside the Lean code

The paper is "Two Timesteps Fix the Basis of a Diffusion Transformer"
(`paper docs/in_progress/diffusion_abstract`), with the numbers of the draft of 26 December 2026. All
files are in the folder `Diffusion/`, and all names are in the namespace `Diffusion`. "Proved" in this
file means: `lake build Diffusion` passes with no `sorry`, and the check of the axioms
(`checks/Axioms.lean`) shows only the three standard axioms of Lean.

"For almost all weights" is `∀ᵐ θ ∂μ`, for any additive Haar measure `μ` on the space of all weights that
the statement names. The functional dimension is `funDimOn` (`General/FunDim.lean`), the largest rank of
the Jacobian of the outputs over all finite batches of inputs. By `funDimOn_add_finrank_flatOn` it is the
number of parameters minus the dimension of the space of flat directions, as in Appendix A.

All numbered statements of the paper are proved, except Theorem 6 as an equality, Proposition 17, and
Lemmas 11 to 15, which only the proofs of these two use.

## The numbered statements

| Paper | Lean | File |
|---|---|---|
| **Theorem 1**, scales | for two matrices `isSignedPerm_of_scales`, for one matrix `isSignedPerm_of_scales_eq`, the converse `exists_scales_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| Theorem 1, gates | `isSignedPerm_of_gates`, `isSignedPerm_of_gates_eq`, `exists_gates_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| **Theorem 2**, two or more timesteps; one timestep | `Design.theorem2`; `Design.theorem2_one` | `Main.lean` |
| **Corollary 3** | `Design.corollary3_one`, `Design.corollary3_two`, `Design.corollary3_second` | `Main.lean` |
| **Theorem 4** (i), for the modulation (4); in the form of Qwen-Image-2.1 | `Design.theorem4_one`; `Design.theorem4_one_qwen` | `Main.lean` |
| Theorem 4 (ii), in both forms | `Design.theorem4_two`, `Design.theorem4_two_qwen` | `Main.lean` |
| **Theorem 5** | `Qwen21.Design.theorem5` | `Exact/Theorem.lean` |
| Theorem 5, the numbers `7,115,124,736` and `17,180,736` | `Qwen21.Design.card_entry`, `Qwen21.params_released`, `Qwen21.redundant_released` | `Design/Qwen21Reduction.lean` |
| Theorem 5, the released sizes are in its scope; the sequences of the published code, a text and a target image, satisfy its hypothesis on the inputs | `Qwen21.inScope_released`; `Qwen21.nonempty_rich_textImage` | `Exact/Theorem.lean`; `Exact/Layouts.lean` |
| Appendix C, the reduction of Qwen-Image-2.1 | `Qwen21.Design.ae_exists_reduced`; the number of the entries that it fixes `Qwen21.Design.card_fixed` | `Design/Qwen21Reduction.lean` |
| **Theorem 6**, the reduction of Qwen-Image, so that at least so many parameters are redundant, with the numbers `20,430,401,088` and `167,389,122` | `QwenImage.ae_exists_reduced`; `QwenImage.card_entry`, `QwenImage.card_fixed`, `QwenImage.params_released`, `QwenImage.redundant_released` | `Design/QwenImageReduction.lean` |
| Theorem 6, the reduction of Wan 2.2, with the numbers `14,288,491,584` and `80,650,345` (T2V-A14B), `4,999,787,712` and `33,942,751` (TI2V-5B) | `Wan.ae_exists_reduced`; `Wan.card_entry`, `Wan.card_fixed`, `Wan.params_releasedA14B`, `Wan.redundant_releasedA14B`, `Wan.params_released5B`, `Wan.redundant_released5B` | `Design/WanReduction.lean` |
| **Proposition 7** | `exists_perm_of_scales_layerNorm` | `Basis/LayerNorm.lean` |
| **Lemma 8** | `scores`; for any invertible matrix in the place of the rotation `scores_kernel`; the remark after the proof, without rotary embeddings, `scores_plain` | `Design/Scores.lean` |
| **Lemma 9** (i) to (iii), with biases; without | `lemma9`; `lemma9_noBias` | `Pathway/Statement.lean` |
| Lemma 9 (iv), with biases; without | `lemma9_times`; `lemma9_times_noBias` | `Pathway/Statement.lean` |
| **Lemma 10** | `diagonals` | `Basis/LayerNorm.lean` |
| **Proposition 16** | `Design.proposition16` | `Main.lean` |
| **Proposition 18** (i); (ii) | `sum_wedge_le`; `exists_signedPerm_near` | `Basis/Errors.lean` |

## Networks, definitions and equations

| Paper | Lean | File |
|---|---|---|
| the transformers of Theorem 2 with all widths as numbers, with plain or with normalized queries and keys; the scope of Appendix A | `Design`; `Design.InScope`, for Proposition 16 `Design.InScopeLN` | `Main.lean` |
| *layer symmetries*; `Params`; `K` | `Design.sym`; `Design.params`, `pathwayParams`, `pathwayParamsQwen`; `Design.K` | `Main.lean` |
| the networks (1) and (2), with any position kernel, any index types, and layers that differ in kind and width | `GainArch.eval`; `gainEval`, as a function of the parameters `gainFam`; the kinds of layers `GainKind` | `Gains/Defs.lean` |
| which layers share a scale or a gate, and which are free | `Sharing`; `Sharing.Enough` | `Modulated/Defs.lean`; `Modulated/Transformer.lean` |
| "at a single timestep, (2) is a network (1)" | `gainEval_eq` | `Gains/Defs.lean` |
| (4), and the two forms of the modulation | `pathway`; `adaMod`, `qwenMod` | `Pathway/Defs.lean`; `Pathway/Theorem.lean` |
| Qwen-Image-2.1 with all its weights, for any sequence of tokens; (5) | `Qwen21.Design`, `Qwen21.Design.Entry`, `Qwen21.Design.eval`; `Qwen21.Design.textRow` | `Design/QwenImage21.lean` |
| the scope of Theorem 5; its sequences of tokens | `Qwen21.Design.InScope`; `Qwen21.Rich` | `Exact/Good.lean` |
| Qwen-Image; Wan 2.2 | `QwenImage.eval`; `Wan.eval` | `Design/QwenImage.lean`; `Design/Wan.lean` |
| RMSNorm; LayerNorm; the matrix `P` | `Skips.rmsNorm`; `lnNorm`; `centering` | `SkipsLean/`; `Gains/LayerNorm.lean`; `Basis/LayerNorm.lean` |
| "separates the planes", with a criterion in terms of the angles | `SeparatesPlanes`, `separatesPlanes_of_cos_ne` | `Design/Scores.lean` |

## (F2), and steps of the proofs

| Paper | Lean | File |
|---|---|---|
| (F2) for any mixture of the kinds of layers, normalized queries and keys included (Appendix B.2), with skips; without | `ae_funDimOn_ofKinds_residual`; `ae_funDimOn_ofKinds_skipless` | `Gains/Residual.lean`; `Gains/Skipless.lean` |
| (F2) without skips, for any layers: weights that are good for the network after a layer stay good with the layer in front | `Good.exists_prepend`, `exists_finrank_flatOn_skiplessFam_le` | `Skipless/Step.lean`; `Skipless/Theorem.lean` |
| what this step uses of a layer: for heads with any analytic and odd scores; for the other kinds | `nonempty_layerData_heads`; `nonempty_layerData_plain` | `Skipless/Heads.lean`; `Skipless/Plain.lean` |
| Theorem 2 for any layers with three properties; all networks of the paper have them | `GainAdmissible.ae_funDimOn`, `GainAdmissible.ae_funDimOn_one`; `exists_gainAdmissible` | `Gains/Theorem.lean`; `Gains/Admissible.lean` |
| Theorem 4 for such layers | `GainAdmissible.ae_funDimOn_ada`, `GainAdmissible.ae_funDimOn_qwen`, `GainAdmissible.ae_funDimOn_ada_times`, `GainAdmissible.ae_funDimOn_qwen_times` | `Gains/Computed.lean` |
| Proposition 16 for any mixture of the kinds of layers | `ae_funDimOn_layerNorm` | `Gains/Admissible.lean` |
| Appendix B.3: (8) to (11); (12) | `Modulated/Compare.lean` is about them; `eq_zero_of_gates` | `Modulated/Compare.lean` |
| Lemma 9 (i) to (iii) at finitely many timesteps, as the proofs of Theorems 4 and 5 use it; at the special weights of its proof | `exists_times_pathway`, `exists_times_sinh_both`; `eq_zero_of_specialWts` | `Pathway/Generic.lean`; `Pathway/Special.lean` |
| Theorem 5, the upper bound | `Qwen21.Design.ae_funDimOn_add_redundant_le` | `Exact/Theorem.lean` |
| the derivative of Qwen-Image-2.1; its limit for small writes; (13) | `Qwen21.Design.hasDerivAt_eval`, `Qwen21.Design.tendsto_fderiv_eval`; `Qwen21.Design.outDir_eq_zero_iff` | `Exact/Directions.lean`; `Exact/Limit.lean` |
| free attention weights and gate numbers; they are free for almost all weights | `Qwen21.Design.exists_finrank_flatOn_le`; `Qwen21.Design.ae_freeAt` | `Exact/FreeNumbers.lean`; `Exact/GenericScores.lean` |
| *Generic* | `Qwen21.Design.GoodAt`; `Qwen21.Design.generically_good` | `Exact/Good.lean`; `Exact/GenericWeights.lean` |
| Step 1; Steps 2 to 4, for the network | `Qwen21.Design.later_heads`, `Qwen21.Design.later_units`; `Qwen21.Design.first_rigid` | `Exact/Later.lean`; `Exact/First.lean` |
| Step 1 as statements on matrices | `unit_flat`, `units_two_timesteps`, `heads_flat`, `eq_zero_of_heads` | `Exact/LaterLayers.lean` |
| Step 2; Step 3 | `score_eq_zero`, `exists_rotation`; `exists_common` | `Exact/OneTimestep.lean`; `Exact/Timesteps.lean` |
| Step 4: the scale, the heads and the scores; the text projection, for `GeluLike` activations, among them GELU and its `tanh` approximation | `exists_rescaling`, `exists_head_symmetry`, `scores_of_self`; `text_rigid`, `geluLike_gelu`, `geluLike_tanhGelu` | `Exact/Ends.lean`; `Exact/Text.lean` |
| Step 5 and the count | `Qwen21.Design.eq_zero_of_freeFlat`, `Qwen21.Design.finrank_le_of_freeFlat` | `Exact/Kernel.lean` |

Theorems 2 and 4 are also proved once more for layers without gains, as `SkipsLean` has them:
`Admissible.ae_funDimOn` and `Admissible.ae_funDimOn_one` (`Modulated/Transformer.lean`),
`Admissible.ae_funDimOn_ada` and the theorems after it (`Pathway/Theorem.lean`).

## Where the Lean differs from the paper

- **More general.** Theorems 2 and 4 and Corollary 3 allow `d_h ≤ d ≤ H d_h` in the place of `H d_h = d`.
  At one timestep any scales and gates may be shared or fixed. The normalization of queries and keys has a
  constant of its own. In the general forms (`exists_gainAdmissible`, `ae_funDimOn_layerNorm`) the layers of
  one network may have different masks, widths and kinds, and a fixed bias on the scores.
- **Theorem 4.** Part (i) is about any set of timesteps that contains an interval. Its frequencies are
  positive and pairwise different, and the pathway has at least one frequency and one hidden number. Part
  (ii) does not need `d_c ≤ K`, and its frequencies are arbitrary.
- **Theorem 5** is about any set of sequences of tokens that contains a rich one (`Qwen21.Rich`): two text
  tokens at consecutive positions that attend to themselves, and three target tokens, two of them next to
  the first one in height and in width, that attend to each other and to the text. The mask is arbitrary
  otherwise. The set of timesteps is any set that contains an interval, and the output is read at the target
  tokens. The width is `d = 2 p H` for `p` rotation planes, so `9 ≤ d` in Lean is `d ≥ 10`. The
  normalizations of the hidden states, of queries and keys and of the text have constants of their own, and
  the activation of the text projection is any `GeluLike` function.
- **The reductions of Theorem 6** hold at any sizes, for all numbers of tokens, with any positions and masks. In Wan the
  timesteps may differ between the tokens.
- **Proposition 18.** The smallest singular value `ς` enters as `ς² ‖v‖² ≤ ‖v W‖²` for all rows `v`, which
  implies that `W` has rank `d`. The numbers `‖σ_i‖² ‖σ_l‖² sin² θ_il` are written as
  `‖σ_i‖² ‖σ_l‖² - ⟨σ_i, σ_l⟩²`, and the sum over `i < l` as half of the sum over all pairs. In (ii) `ε` may be
  any upper bound of the error.
- **(F2) for normalized queries and keys.** The paper goes through the proofs of the companion paper and
  changes them in four places (Appendix B.2). In Lean, networks with skips are networks of `HyperLatent`,
  which has (F2) for residual networks of any layers with two properties. Networks without skips have a proof
  of their own. It is shorter than that of `SkipsLean`, because it is only about RMSNorm with `ε > 0`, where
  the network is analytic at all hidden states: the layer in front of a network is treated without reference
  to its place, and the values of the heads need no special choice.
- `Design/FiveCoordinates.lean` has a lemma of an earlier proof of Theorem 5. Nothing uses it.

## Not formalized

That no more parameters are redundant in Qwen-Image and Wan than the reductions of Theorem 6 fix, with Lemmas
11 to 15; Proposition 17; the claims of Appendix D that have no number (shifts and biases, learned skips,
the remarks on short lists of timesteps and on rotations of a few coordinates); the remarks of Appendix E on
absorbed rotations; and the numerical checks. Appendix G of the paper lists what is believed without a proof,
and what is to do.
