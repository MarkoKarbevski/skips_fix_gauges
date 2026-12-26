# Statements: the paper beside the Lean code

The paper is "Which Parameters of Hyper-Connections and Latent Attention Are Redundant?"
(`paper docs/in_progress/mhc_mla_abstract`), with the numbers of the PDF in the repository. All
files are in the folder `HyperLatent/`, and all names are in the namespace `HyperLatent`. "Proved"
in this file means: `lake build HyperLatent` passes with no `sorry`, and the axiom check shows only
the three standard axioms.

"For almost all weights" is always `∀ᵐ θ ∂μ`, for any additive Haar measure `μ` on the space of all
weights that the statement names. The functional dimension is `Skips.funDimOf`
(`SkipsLean/Dimension/FunDimFamily.lean`), the largest rank of the Jacobian of the outputs over all
finite batches of inputs.

## The numbered statements

| Paper | Lean | File |
|---|---|---|
| **Proposition 1**, the maps (i) to (v) | `mlaLayer_symmetry_i`, `mlaLayer_symmetry_ii`, `mlaLayer_symmetry_iii`, `mlaLayer_symmetry_iv`, `mlaLayer_symmetry_v`; all together `mlaLayer_act` | `Latent/Symmetries.lean` |
| Proposition 1, the normal form | `ae_exists_normalForm`; the entries that it fixes, their values and their number: `normalForm_iff`, `fixedPlace_injective`, `card_fixedEntry` | `Latent/NormalForm.lean` |
| Proposition 1 without query compression (Appendix A), the maps and the normal form | `directLayer_act`; `ae_exists_directNormalForm`, `directNormalForm_iff`, `directFixedPlace_injective`, `card_directFixedEntry` | `Latent/DirectSymmetries.lean`; `Latent/NormalForm.lean` |
| **Theorem 2** | `funDim_residual_none`, `funDim_residual_rms` | `PaperForms.lean` |
| Theorem 2, general masks, kernels and index types | `functionalDimension_residual` | `Main.lean` |
| Theorem 2, any layers with the two properties of `README.md` | `ae_funDimOf_residualFam` | `Networks/Residual.lean` |
| **Theorem 3** | `exists_identity_mixing`; for matrices with rows that add up to one `exists_identity_mixing_of_sums` | `Static/Telescope.lean` |
| **Theorem 4** | `funDim_static_none`, `funDim_static_rms` | `PaperForms.lean` |
| Theorem 4, the last sentence | `funDim_doublyStochastic_none`, `funDim_doublyStochastic_rms`; the connections of the sentence: `dsRegion`, `exists_dsRegion_iff`, `isOpen_dsRegion`, `dsRegion_nonempty` | `PaperForms.lean` |
| Theorem 4, general forms | `functionalDimension_static`, `functionalDimension_static_eq_add`, `functionalDimension_doublyStochastic`; for any layers `ae_funDimOf_staticFam`, `ae_funDimOf_dsFam` | `Main.lean`; `Networks/Static.lean` |
| **Theorem 5** | `funDim_mhc` | `PaperForms.lean` |
| Theorem 5, general forms, with the case `L = 1` of Appendix D | `functionalDimension_mhc`; for any layers `ae_funDimOf_mhcFam` | `Main.lean`; `Manifold/FunDim.lean` |
| **Lemma 6** (Free variables) | the groups (a) and (b) `LayerKind.ae_free_variables`, the group (c) `ae_free_sigmoids`; the maps `v` that the lemma allows `RowMap`, `rowMap_id`, `rowMap_rmsRow` | `Layers/FreeVariables.lean` |
| Lemma 6, the form that the proofs of Theorems 2, 4 and 5 use | `FreeOn.exists_finrank_le`, `exists_scales`; the groups (a) `freeOn_softmax`, (a) and (b) for every layer `LayerKind.exists_freeForm`, (c) `exists_freeOn_gateNums` | `General/Free.lean`; `Layers/FreeSoftmax.lean`, `Main.lean`, `Manifold/Scales.lean` |
| **Lemma 7** (The ends) | `ends`; as a count of dimensions `finrank_ends_le` | `General/Ends.lean` |
| **Lemma 8** (Dimension of the connection matrices) | `ae_rank_connFamily`; with fixed ends `ae_rank_connFamilyEnds`, `range_connFamilyEnds`; the two formulas `connDim`, `connDim_of_le` | `Static/ConnectionDim.lean` |
| **Corollary 9** (Trained mixing with fixed weights) | `ae_exists_fixed_weights` | `Static/FixedWeights.lean` |
| **Lemma 10** (What a layer sees) | `LayerKind.ae_sees`; the matrix `B` and its rank `LayerKind.seesMatrix`, `LayerKind.ae_rank_seesMatrix` | `Layers/Sees.lean`; `Layers/FreeNumbers.lean` |
| **Lemma 11** (What a layer reaches) | `LayerKind.ae_reaches`, and its last sentence `LayerKind.ae_reaches_rows` | `Layers/Sees.lean` |
| Lemmas 10 and 11, the form that the proofs of Theorems 4 and 5 use | the fields `sees` and `reaches` of `FreeForm`, for every layer `LayerKind.exists_freeForm` | `Layers/FreeForm.lean`, `Main.lean` |
| **Lemma 12** (Dense connections) | `exists_flat_dense_le`; for any layers `exists_finrank_flatOf_denseFam_le` | `Main.lean`; `Networks/Dense.lean` |
| **Lemma 13** (Trivial logits) | `mem_trivialLogits_of_fderiv_sinkhorn`; that such `η`, `η'` exist `exists_eta` | `Sinkhorn/TrivialLogits.lean` |
| **Theorem 14** (mHC as deployed) | finitely many Sinkhorn steps `funDim_mhc_steps`, gates at the end `funDim_mhc_end`, both changes `funDim_mhc_deployed` | `Deployed/PaperForms.lean` |
| Theorem 14, general forms | `functionalDimension_mhc_steps`, `functionalDimension_mhc_end`, `functionalDimension_mhc_deployed`; for any layers, and any mixing map whose logits the network sees (`MixMap.Detects`), `ae_funDimOf_mhcFamWith`, `ae_funDimOf_mhcEndFam`. The hypothesis is proved for `𝒮_K` (`exists_detects_steps`) and, with gates at the end, for `𝒮` (`exists_detects_exact`) | `Deployed/PaperForms.lean`; `Deployed/FunDim.lean`; `Deployed/MixMap.lean`; `Deployed/DetectSteps.lean`, `Deployed/DetectExact.lean` |
| **Lemma 15** (Gates at the end) | `gateEnds`; as a count of dimensions `finrank_gateEnds_le` | `Deployed/Ends.lean` |
| **Lemma 16** (A column sum of `𝒮_K`) | `mem_columnLogits_of_sum_col` | `Sinkhorn/Iterate.lean` |

## Equations and definitions

| Paper | Lean | File |
|---|---|---|
| (1) residual network | `residualHidden`, `residualEval`; as a function of the parameters `residualFam` | `Streams/Defs.lean`; `Networks/Families.lean` |
| RMSNorm and the identity, `𝔤` | `Normalization`, `Normalization.map`, `Normalization.lie`; the normalizations of all hidden states `HiddenNorm`, with an own constant `ε` for every layer and for the readout | `Basic/Normalization.lean` |
| (2) the change of basis of the network | `residualFam_changeBasis`; with hyper-connections `staticFam_changeBasis`, `mhcFam_changeBasis`; of one layer `LayerKind.out_changeBasis` | `Networks/ChangeOfBasis.lean` |
| (2) to first order, as the upper bounds use it | `LayerSpec.HasSymmetries` (one layer), `ae_funDimOf_residualFam_le` (the network) | `Layers/Spec.lean`; `Networks/Residual.lean` |
| (3), (4) latent attention | `mlaScores`, `mlaMap`, `mlaLayer`; without query compression `directSpec`, `directLayer`, which is `mlaLayer` with `W_DQ = 1` and without normalization of the queries (`directMap_eq`) | `Latent/Defs.lean`; `Latent/DirectDefs.lean` |
| gains of the RMSNorms on the latents (Appendix B.1) | they move into the matrices that read the latents: `mlaLayerGain_eq`, `directLayerGain_eq`; networks with gains, in which they count as layer symmetries: `LayerKind.gainSpec`, `ae_funDimOf_residual_gains`, `ae_funDimOf_static_gains`, `ae_funDimOf_mhc_gains` | `Latent/Gains.lean`; `GainNetworks.lean` |
| the same for Theorem 2 under pre-RMSNorm and Theorem 5 with the widths and counts of the paper, for Table 2 | `funDim_residual_rms_gains`, `funDim_mhc_gains`; a layer has `params + gains` parameters `PaperLayer.finrank_gainWt` | `GainForms.lean` |
| attention and MLP layers | `attentionLayer`, `mlpLayer`, `gatedLayer` | `Layers/Kinds.lean` |
| the numbers of a layer, `𝓛(v; w)` and `D𝓛(v; w)[p]` (Appendix B.2) | `LayerKind.num`, `LayerKind.freeOut`, `LayerKind.freeDeriv`; at the numbers of the layer `LayerKind.out_eq_freeOut`, `LayerKind.fderiv_out_eq_freeDeriv` | `Layers/FreeNumbers.lean`; `Layers/Sees.lean` |
| scope of Appendix A, *layer symmetries* | `PaperLayer.InScope`, `PaperLayer.sym`; general forms `LayerKind.Scope`, `LayerKind.sym` | `PaperForms.lean`; `Layers/Kinds.lean` |
| (5) hyper-connections | `Connections`, `streamHidden`, `streamEval`, `staticEval`; `staticFam` | `Streams/Defs.lean`; `Networks/Families.lean` |
| (6) changes of basis between the streams | `streamHidden_changeOfBasis`, `staticEval_changeOfBasis` | `Static/Telescope.lean` |
| (7) the connections of mHC | `mhcConn`, `mhcFam` | `Manifold/Defs.lean` |
| the map `𝒮` | `sinkhorn`, `existsUnique_isScaling`, `analyticOnNhd_sinkhorn` | `Sinkhorn/Defs.lean`, `Sinkhorn/Derivative.lean` |
| the redundant logits, the space `𝒦` | `sinkhorn_eq_sinkhorn_iff`, `finrank_trivialLogits`, `ker_fderiv_sinkhorn` | `Sinkhorn/Derivative.lean` |
| the sum of the streams of mHC | `sum_streamHidden_succ` | `Manifold/FunDim.lean` |
| the matrix `𝒮_K(Ω)` after `K` Sinkhorn steps | `sinkhornStep`, `sinkhornIter`; its redundant logits `𝟏 μ'^⊤`: `columnLogits`, `finrank_columnLogits`, `sinkhornIter_add`; it converges to `𝒮(Ω)`: `tendsto_sinkhornIter` | `Sinkhorn/Iterate.lean`; `Sinkhorn/Convergence.lean` |
| (21) gates at the end, and the networks of Theorem 14 | `endGate`, `EndIn`; `mhcConnWith`, `mhcFamWith`, `mhcEndFam`, for any map from the logits to the mixing matrix; for `𝒮` and the sum of the streams this is the network of Theorem 5 (`mhcFamWith_sinkhorn`) | `Deployed/Defs.lean` |
| Appendix F: the softmax of every token, and the networks with it | `Skips.softmaxRows` (`SkipsLean/OneHot/Softmax.lean`); `readoutFam`, `softmaxFam` | `SoftmaxOutput.lean` |
| Appendix F: a hidden state without a skip that MLA reads | `readStateFam` | `Latent/HiddenState.lean` |
| Appendix F: normalizations and layers with `ε = 0`, the number of normalized latents | `Normalization.atZero`, `LayerKind.atZero`; `LayerKind.latentScales` | `EpsZero.lean` |
| Appendix F: dynamic hyper-connections | `DynIn`, `dynConn`, `dynFam`; the number `dynRedundant` | `Dynamic.lean` |
| (9), (14), and `Ψ = 0` in Appendix D | `layerSolutions` | `General/Ends.lean` |
| (10) for layers of heads | `HeadForm.Good.exists_freeForm`; its solutions for latent attention `finrank_flat_mla_le` | `Layers/HeadForm.lean`; `Latent/HeadForm.lean` |
| (13) the connection numbers `C_kj`, the dense network | `connMatrix`, `denseEval`, `staticEval_eq_denseEval`; `denseFam`, `staticFam_eq_denseFam` | `Static/Dense.lean`; `Networks/Families.lean` |
| (15), (16), (17) | `FirstOrder.mixDir`; `FirstOrder.readDir`, `FirstOrder.writeDir`; `FirstOrder.psi`; the limit `tendsto_fderiv_mhcFam`, the bound `psi_trueData_bounded` | `Manifold/FirstOrder.lean`; `Manifold/Limit.lean` |
| (18), (19) and the rest of the proof of Theorem 5 | `eq_zero_of_psi_freeData`; the scales `exists_finrank_layerSolutions_mhc_le`; (R1) to (R4) `ae_funDimOf_mhcFam_le` | `Manifold/Kernel.lean`; `Manifold/Scales.lean`; `Manifold/FunDim.lean` |
| proof of Theorem 14: what it uses of the mixing map; the upper bound | `MixMap`, for `𝒮` `exactMix` and for `𝒮_K` `stepMix`; `ae_funDimOf_mhcFamWith_le`, `ae_funDimOf_mhcEndFam_le` | `Deployed/MixMap.lean`; `Deployed/Upper.lean` |
| (23), small writes and the end | `FirstOrder.stateMove`, `FirstOrder.endMove`, `gateEndExpr`; the limits `tendsto_fderiv_mhcFamWith`, `tendsto_fderiv_mhcEndFam`; the bounds `sumMove_trueData_bounded`, `endMove_trueData_bounded` | `Deployed/FirstOrder.lean`; `Deployed/Limit.lean`; `Deployed/Bounded.lean` |
| (24), (25) and the steps after "Free variables" | `eq_zero_of_lastMove_freeData`, `eq_zero_of_endMove_freeData`; the logits for `𝒮` `exists_detects_exact`, for `𝒮_K` `exists_detects_steps`; the scales `exists_finrank_sumMove_le`, `exists_finrank_endMove_le` | `Deployed/Kernel.lean`; `Deployed/DetectExact.lean`; `Deployed/DetectSteps.lean`; `Deployed/Scales.lean` |

## Section 5 and Appendix E

| Paper | Lean | File |
|---|---|---|
| no reduction that keeps the function can fix more entries | `no_further_reduction_residual`, `no_further_reduction_static`, `no_further_reduction_mhc`; for any analytic family `ae_forall_ne_of_affine` | `Consequences.lean`; `General/Lossless.lean` |
| no other model with fewer parameters computes the same functions | `no_smaller_model_residual`, `no_smaller_model_static`, `no_smaller_model_mhc`; for any analytic family `ae_forall_ne_of_finrank_lt` | `Consequences.lean`; `General/Lossless.lean` |
| Table 2, and the numbers in Sections 3 to 5 | one layer: `deepseekV3_mla`, `mhc27B_mla`, `mhc27B_connections`, `deepseekV4_connections`, `innerRedundantSteps_percent`, `rotary_percent`; the entire model: `deepseekV3_total`, `mhc27B_total_mla`, `mhc27B_total_connections`, `deepseekV4_total_connections`; Section 5: `staticGain_succ`, `innerRedundant_add`, `innerRedundantSteps_add` and the other theorems of the file | `Numbers.lean` |
| the maps applied together, and the number of the entries that they fix | `ae_exists_reduced_residual`, `ae_exists_reduced_static`, `ae_exists_reduced_mhc`; `card_reduced_residual`, `card_reduced_static`, `card_reduced_mhc` | `Reductions.lean` |
| the steps on `D` and inside one layer | `ReducedReadout`, `ae_exists_reducedReadout`, `card_fixedReadout`; `PaperLayer.fixed`, `PaperLayer.ae_exists_reduced`, `PaperLayer.card_fixed` | `Layers/Reduced.lean` |
| local identifiability | `ae_identifiable_residual`, `ae_identifiable_static`, `ae_identifiable_mhc`; the changes that the paper names `ResidualNamed`, `StaticNamed`, `MhcNamed`, which preserve the function (`ResidualNamed.residualFam_eq`, `StaticNamed.staticFam_eq`, `MhcNamed.mhcFam_eq`); for any analytic family `exists_mem_orbit_of_fam_eq` | `Networks/Identifiable.lean`; `Manifold/Identifiable.lean`; `General/Identifiable.lean` |
| a standard transformer with the same number of parameters | `funDim_standard_mla`, `funDim_standard_static`, `funDim_standard_mhc`; larger than with MLA `funDim_mla_lt_standard_heads`, for rotary attention with the same heads in the place of every MLA layer (`PaperLayer.StandardFor`), and `funDim_mla_lt_standard`, if the layers have fewer symmetries: `sym_attention_lt_mla`, `sym_attention_lt_mlaDirect`, `sym_rotary_le_attention` | `Comparison.lean` |
| the reduction of static hyper-connections, and the number of its entries | `ae_exists_static_normalForm`; without normalization `ae_exists_static_normalForm_scaled`; `card_fixed_static` | `Static/NormalForm.lean` |
| the reduction of the connections of mHC, and the number of its entries | `exists_reducedGates`, `card_fixedGates` | `Manifold/Reduction.lean` |

The same for the networks of Theorem 14:

| Paper | Lean | File |
|---|---|---|
| no reduction fixes more entries, and no smaller model computes the same functions | `no_further_reduction_mhc_steps`, `no_smaller_model_mhc_steps`; with gates at the end `no_further_reduction_mhcEnd`, `no_smaller_model_mhcEnd` | `Deployed/Consequences.lean` |
| `16 d + 7` redundant connection parameters of an inner layer, `17` percent (Section 5, Appendix D.2) | `innerRedundantSteps_four`, `innerRedundantSteps_percent`; the count of one more layer in Theorem 14 `connRedundant_steps_succ` | `Numbers.lean` |
| the changes of the weights that the paper names | `StepsNamed` (finitely many Sinkhorn steps, the sum of the streams at the end), `EndNamed` (gates at the end); they preserve the function: `StepsNamed.mhcFamWith_eq`, `EndNamed.mhcEndFam_eq` | `Deployed/Named.lean` |
| the reductions applied together, and the number of the entries that they fix | `ae_exists_reduced_mhc_steps`, `ae_exists_reduced_mhcEnd`; `card_reduced_mhc_steps`, `card_reduced_mhcEnd`; of the connections alone `exists_reducedGatesD`, with the number of the fixed entries of a layer `card_fixedGatesD` | `Deployed/Reduction.lean` |
| local identifiability | `ae_identifiable_mhc_steps`, `ae_identifiable_mhcEnd` | `Deployed/Identifiable.lean` |

## Appendix F

| Paper | Lean | File |
|---|---|---|
| a softmax at the end: the counts of Theorems 2, 5 and 14 with `Params - d` in the place of `Params`, and the increase of Theorem 4 | `funDim_softmax_residual`, `funDim_softmax_static`, `funDim_softmax_doublyStochastic`, `funDim_softmax_mhc`, `funDim_softmax_mhc_steps`, `funDim_softmax_mhc_end`, `funDim_softmax_mhc_deployed`; for any family of networks that end with the readout `ae_funDimOf_softmaxFam` | `SoftmaxOutput.lean` |
| hidden states that MLA reads: at least `d² + (m - d)(d - r)` redundant parameters, for `r ≤ d ≤ m` | `funDimOf_readStateFam_add_le`; for any write and read that enter only through their product, `md + dr - mr` for all `m`, `d`, `r`, `funDimOf_add_le_of_product` | `Latent/HiddenState.lean` |
| RMSNorm with `ε = 0`: the bounds of the functional dimension from above | `ae_funDimOf_residual_zero_le`, `ae_funDimOf_static_zero_le`, `ae_funDimOf_mhc_zero_le`, `ae_funDimOf_mhc_one_stream_zero_le`; for the networks of Theorem 14 `ae_funDimOf_mhc_steps_zero_le`, `ae_funDimOf_mhcEnd_zero_le`; for any family of functions, from curves on which they are constant, `funDimOf_add_le_of_curves` | `EpsZero.lean`; `Deployed/EpsZero.lean` |
| dynamic hyper-connections: at least `L + 2n (n - 1) + 2 (n - 1)` redundant connection parameters | `funDim_dynamic_le`; general forms `functionalDimension_dynamic_le`, `ae_funDimOf_dynFam_le` | `Dynamic.lean` |

## Where the Lean statements differ from the paper

More general:

- **Layers.** `Main.lean` allows any position kernel with the properties that the proof uses, a
  fixed bias on the scores of attention layers, and masks that differ between the layers.
  `PaperForms.lean` has one mask, and all widths and counts are written out. `GainForms.lean`,
  `Reductions.lean`, `Deployed/Reduction.lean` and `Comparison.lean` are in this second form; Lemmas
  6, 10, 11 and 12, `Consequences.lean`, `Deployed/Consequences.lean`, `GainNetworks.lean`,
  `SoftmaxOutput.lean`, `EpsZero.lean`, `Deployed/EpsZero.lean` and the theorems on local
  identifiability are in the first. `Deployed/PaperForms.lean` and `Dynamic.lean` have both.
- **Latents.** The two latents of an MLA layer may have different normalizations, `ν` and `ν'`. So
  each RMSNorm has its own constant `ε`, as the paper allows, and one latent may have an RMSNorm and
  the other one none. The gains of `GainNetworks.lean` are allowed for any `ν` and `ν'`.
- **Lemma 6.** The weights that the lemma excludes depend neither on the map `v` nor on the maps
  `𝓣_λ`, and the further variables may form a space of any dimension.
- **Proposition 1.** The rows that become the identity are any chosen rows, not only the first ones,
  and the angles of the rotation are any numbers.
- **Theorem 3, equation (6), Corollary 9 and the normal form of the static connections under
  pre-RMSNorm** hold for any maps in the place of the layers and of the normalizations.
- **mHC.** The statements on Appendix E include the case `L = 1`, for which Appendix D has the
  count.
- **Theorem 14.** The gates at the end have their own constant `εe`. In `Deployed/Named.lean` and
  the files that use it the two kinds of mixing matrices are one parameter `s`: `none` is `𝒮`, and
  `some K` is `𝒮_{K+1}`, so that there is at least one step. With gates at the end both kinds are
  allowed. The sum of the streams at the end goes with `𝒮_{K+1}` there, since with `𝒮` it is the
  network of Theorem 5.
- **The comparison of Section 5.** The standard transformer may have any layers in the scope, any
  depth and its own `d_in` and `d_out`. In the place of "GELU layers" and "the same […] heads" the
  hypothesis for hyper-connections is that the layer symmetries are the same, and for MLA that the
  standard transformer has fewer (`funDim_mla_lt_standard`); `funDim_mla_lt_standard_heads` has the
  hypothesis of the paper.
- **Appendix F, hidden states that MLA reads.** The hidden state is a part of any network:
  everything before its write, and everything after the numbers that the heads of the layer write,
  `W_O,i` included, are differentiable functions of the other parameters and of these numbers. The
  latents may have an RMSNorm, the case `r = d` is allowed, and the bound holds at all weights.
- **Appendix F, `ε = 0`.** The condition `d_out ≥ d` is not used.

In another form:

- **Theorem 4, last sentence.** The mixing matrices are written as `𝟏𝟏^⊤/n + X`, where the rows and
  columns of `X` add up to zero. The connections of the sentence are the open set `dsRegion` of
  these parameters, and the theorem is stated for almost all of its points.
- **Appendix E.** The reductions are stated by their results: for almost all weights there are
  weights with all fixed entries that differ from the given ones by the changes that the paper
  names. The order of the steps is a matter of the proofs. Local identifiability says that for
  almost all weights `θ` a neighborhood of `θ` contains no other weights with the function of `θ`
  than those that these changes give. That a change near the identity is enough is a part of the
  proofs, and the statements do not say it.
- **The comparison of Section 5** is stated as three equalities between functional dimensions, from
  which one reads off that the standard transformer has the larger one; for MLA this is a statement
  of its own, `funDim_mla_lt_standard`. The equality for static hyper-connections assumes
  `2n ≤ L + 1`, the case "at large depth".
- **The proofs of Theorems 2, 4, 5 and 14** use Lemmas 6, 10 and 11 in another form than the paper
  states them. The property of the numbers behind Lemma 6 is a definition, `FreeOn`: an identity
  that holds at the numbers for all large scales holds with independent numbers in their place. A
  layer has a `FreeForm` at weights at which its numbers have this property and Lemmas 10 and 11
  hold, and such weights exist for every layer. Lemmas 6, 10 and 11 for almost all weights, as in
  the paper, are proved beside this, in `Layers/FreeVariables.lean` and `Layers/Sees.lean`.
- **The proofs of Theorems 5 and 14.** The lower bound is taken at connection parameters without
  biases and with equal blocks in every `φ`. In the proof of Theorem 5 the term with `Γ` in (16)
  vanishes there, because `𝟏^⊤ Γ_ℓ = 0`.
- **Appendix F, `ε = 0`.** RMSNorm with `ε = 0` maps a row that is zero to zero, and a batch of
  inputs on which the outputs are not differentiable in the parameters adds nothing to the
  functional dimension, as everywhere in the library. The paper leaves out inputs at which a
  normalized row is zero. The scope of a layer (`κ.Scope`) is stated with positive constants, and
  the network has the same layers with `ε = 0` (`κ.atZero`).
- **Appendix F, dynamic hyper-connections.** The gates of every layer have an RMSNorm with their own
  constant `ε > 0`. The bound counts `L + 2n (n - 1) + 2 (n - 1)` together with `d (d - 1)/2` and
  the layer symmetries.

Not stated in Lean:

- That nothing else is redundant in the last three cases of Appendix F, which the paper measures and
  does not prove.
- The numerical checks of Appendix G.
