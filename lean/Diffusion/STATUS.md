# Status of the formalization (26 December 2026)

Files in this folder have no `sorry`. What is not proved is not stated in a file, but listed here.

## Proved

| Paper | Lean | File |
|---|---|---|
| **Theorem 1**, scales | `isSignedPerm_of_scales`, for one matrix `isSignedPerm_of_scales_eq`, the converse `exists_scales_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| Theorem 1, gates | `isSignedPerm_of_gates`, `isSignedPerm_of_gates_eq`, `exists_gates_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| **Theorem 2**, two or more timesteps; one timestep | `Design.theorem2`; `Design.theorem2_one` | `Main.lean` |
| **Corollary 3** | `Design.corollary3_one`, `Design.corollary3_two`, `Design.corollary3_second` | `Main.lean` |
| **Theorem 4** (i), for the modulation (12); in the form of Qwen-Image-2.1 | `Design.theorem4_one`; `Design.theorem4_one_qwen` | `Main.lean` |
| **Theorem 4** (ii), in both forms | `Design.theorem4_two`, `Design.theorem4_two_qwen` | `Main.lean` |
| the networks and the scope of Theorem 2, with all widths as numbers | `Design`, `Design.InScope`, `Design.sym`, `Design.params` | `Main.lean` |
| the network (2), "at a single timestep (2) is a network (1)" | `modEval`, `modFam`, `modEval_eq` | `Modulated/Defs.lean` |
| Theorem 2 for any layers with three properties (`Admissible`) | `Admissible.ae_funDimOn`, `Admissible.ae_funDimOn_one` | `Modulated/Transformer.lean` |
| these properties for any position kernel, any index types, widths that differ between the layers | `Admissible.mlp`, `Admissible.gated` | `Modulated/Transformer.lean` |
| the pathway (12) and the two forms of the modulation | `pathway`; `adaMod`, `qwenMod` | `Pathway/Defs.lean`; `Pathway/Theorem.lean` |
| Theorem 4 for any admissible layers | `Admissible.ae_funDimOn_ada`, `Admissible.ae_funDimOn_qwen`, `Admissible.ae_funDimOn_ada_times`, `Admissible.ae_funDimOn_qwen_times` | `Pathway/Theorem.lean` |
| Theorem 4, the part that does not depend on the pathway: any modulation that is computed from weights, (ii) and (i) | `Admissible.ae_funDimOn_times`, `Admissible.ae_funDimOn_comp` | `Modulated/Computed.lean` |
| **Proposition 7**, Theorem 1 under LayerNorm | `exists_perm_of_scales_layerNorm` | `Basis/LayerNorm.lean` |
| **Lemma 8,** and the remark after its proof; a criterion for "separates the planes" | `scores`, `scores_plain`; `separatesPlanes_of_cos_ne` | `Design/Scores.lean` |
| **Lemma 9** (i) and (ii), at finitely many timesteps of any interval, for almost all weights, with and without biases | `exists_times_pathway` | `Pathway/Generic.lean`, `Pathway/Special.lean` |
| Lemma 9 (iii), in the form that Theorem 4 uses: for almost all `A`, `B` and `w` | `exists_times_sinh` | `Pathway/Generic.lean` |
| Lemma 9 (iv), with and without biases | `generically_linearIndependent_pathway`, `generically_linearIndependent_noBias` | `Pathway/Generic.lean`, `Pathway/Timesteps.lean` |
| **Lemma 10** | `diagonals` | `Basis/LayerNorm.lean` |
| **Lemma 11** | `five_coordinates` | `Design/FiveCoordinates.lean` |
| the network Qwen-Image-2.1 with all its weights, for any sequence of tokens | `Qwen21.Design`, `Qwen21.Design.Entry`, `Qwen21.Design.eval` | `Design/QwenImage21.lean` |
| **Theorem 5**, the reduction behind the upper bound: for almost all weights of Qwen-Image-2.1 there are weights with the same function and with the listed entries fixed | `Qwen21.Design.ae_exists_reduced` | `Design/Qwen21Reduction.lean` |
| its number of parameters, `7,115,124,736`, and of fixed entries, `17,180,736` | `Qwen21.Design.card_entry`, `card_fixed`, `Qwen21.params_released`, `redundant_released` | `Design/Qwen21Reduction.lean` |
| the networks Qwen-Image and Wan 2.2 with all their weights | `QwenImage.eval`, `Wan.eval` | `Design/QwenImage.lean`, `Design/Wan.lean` |
| **Theorem 5**, Steps 1 to 4 of the proof as statements on matrices, in a shorter form: the later layers | `unit_flat`, `units_two_timesteps`, `heads_flat`, `eq_zero_of_heads` | `Exact/LaterLayers.lean` |
| the first layer at one timestep, and at several | `score_eq_zero`, `exists_rotation`; `exists_common` | `Exact/OneTimestep.lean`, `Exact/Timesteps.lean` |
| the scale, the heads, the scores, and the text projection | `exists_rescaling`, `exists_head_symmetry`, `scores_of_self`; `text_rigid` for `GeluLike` activations, `geluLike_tanhGelu`, `geluLike_gelu` | `Exact/Ends.lean`, `Exact/Text.lean` |
| **Proposition 6** for Qwen-Image: the reduction, and the numbers `20,430,401,088` and `167,389,122` | `QwenImage.ae_exists_reduced`; `QwenImage.card_entry`, `card_fixed`, `params_released`, `redundant_released` | `Design/QwenImageReduction.lean` |
| **Proposition 6** for Wan 2.2: the reduction, and the numbers `14,288,491,584` and `80,650,345` (A14B), `4,999,787,712` and `33,942,751` (5B) | `Wan.ae_exists_reduced`; `Wan.card_entry`, `card_fixed`, `params_releasedA14B`, `redundant_releasedA14B`, `params_released5B`, `redundant_released5B` | `Design/WanReduction.lean` |

The theorems for any layers ask three things of the architecture (`Admissible`): the functional
dimension of the network without conditioning at almost all weights (F2), the linear spaces of the layer
symmetries (`LayerSyms`), and one choice of the matrix that reads and of two scales at which equation (8)
has only the trivial solution (`Rigid`). (F2) is in `SkipsLean`, with and without skips. The other two are in
`Modulated/Kinds.lean`, for attention with any position kernel and for the four kinds of MLP layers.

Every statement uses only the three axioms of Lean's standard library (`checks/Axioms.lean`).

## Where the Lean differs from the paper

- **Theorems 2 and 4 leave out layers with normalized queries and keys.** (F2) for them is not in
  `SkipsLean`.
- Theorem 4 (i) is about any set of timesteps that contains an interval. Its frequencies are positive and
  pairwise different, and the pathway has at least one frequency and one hidden number.
- Theorem 2 allows `d_h ≤ d ≤ H d_h` in the place of `H d_h = d`.
- Proposition 7 does not ask that the entries of the scales `s_j'` are not zero. The proof does not use it.
- **Lemma 8 has a shorter proof.** The coefficients of `x³ y` and `x y³` give `(q q̇^⊤) (q G k^⊤) = 0`
  and `(k k̇^⊤) (q G k^⊤) = 0` for each pair of rows, so no argument on products of polynomials is needed.
- **Theorem 5 has a shorter proof.** It uses the equation of every single head and pairs of text tokens. So
  one antisymmetric matrix for each timestep appears at once, and Lemma 11 is not needed. It needs
  `d ≥ 9` and `d_in ≥ 2` in the place of `d ≥ 16` and `d_in ≥ 3`, and three hidden units.
- **Lemma 9 has a shorter proof.** Its conditions are analytic in the weights, so one choice of the weights
  is enough. With `z_j = 2^j cos(ω₁ t)` and `e_k = 2^k e` all poles are explicit, and Rouché's theorem is
  not needed. Part (iii), for almost all `w`, follows from (i) and a count of dimensions, without complex
  numbers.

## Plan

1. **Theorem 5.** The upper bound follows from the reduction. The lower bound needs the limit of small
   writes, free attention weights, and Steps 1 to 5 of the proof. The algebra of Steps 1 to 4 is proved
   (`Exact/`). To do: the derivative of the network and its limit, the free numbers of the layers, the
   steps for the network itself, and that almost all weights are generic.
2. **Theorem 2 with normalized queries and keys,** and Proposition 12.
3. A second reader compares the statements with the paper.

## What we believe

- (F2) holds for layers with normalized queries and keys, as the paper says.
- The counts of Proposition 6 are exact for almost all weights. This is measured, not proved.

## Concerns

- Theorem 5 is the longest proof of the paper. It needs free attention weights for scores with
  normalized queries and keys, which `SkipsLean` does not have. The library `HyperLatent` has a form for
  any analytic scores that may serve.
- For layers with normalized queries and keys, `HyperLatent` has (F2) for residual networks of any layers
  with two properties, one of them for any analytic scores, so with skips it should follow from there.
  Without skips the proof of Theorem 5 of the companion paper has to be redone.
