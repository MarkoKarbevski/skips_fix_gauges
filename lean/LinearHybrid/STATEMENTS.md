# Statements: the paper beside the Lean code

The paper is "Linear Attention in Hybrid Language Models Has Almost No Redundant Parameters"
(`paper docs/in_progress/linear_attn_abstract`), with the numbers of the draft of 26 December 2026. All
files are in the folder `LinearHybrid/` unless the table says otherwise, and all names are in the
namespace `LinearHybrid`. "Proved" in this file means: `lake build LinearHybrid` passes with no `sorry`,
and the check of the axioms (`checks/Axioms.lean`) shows only the three standard axioms of Lean.

"For almost all weights" is `∀ᵐ θ ∂μ`, for any additive Haar measure `μ` on the space of all weights.
For the weights of one layer it is often `Generically`: the statement holds where some analytic function
that is not zero everywhere does not vanish, and so at almost all weights (`HyperLatent.Generically.ae`).
The functional dimension is `Skips.funDimOf`, the largest rank of the Jacobian of the outputs over all
finite batches of inputs.

## The numbered statements

| Paper | Lean | File |
|---|---|---|
| **Proposition 1**, the equivalence with (4) | `readout_changeOfBasis_iff`; the new memory is `K⁻¹ S_t`: `memory_changeOfBasis` | `Memory/ChangeOfBasis.lean` |
| Proposition 1, the matrices of the table | `basisChanges_scalar`, `basisChanges_rotation`, `basisChanges_diagonal`, `basisChanges_delta`, `basisChanges_delta_diagonal` | `Memory/Dimension.lean` |
| Proposition 1, the dimensions of the table | `groupDim_scalar`, `groupDim_rotation`, `groupDim_diagonal`, `groupDim_delta`, `groupDim_delta_diagonal` | `Memory/Dimension.lean` |
| the change of basis of the memory of Mamba-3 (Appendix B.1) | `readout_changeOfBasis_mamba3` | `Layers/Moves.lean` |
| **Proposition 2**, the maps (i) | `deltaCore_scaleChannels`, `mamba2Core_scaleChannels` | `Layers/Moves.lean` |
| Proposition 2, the maps (ii) | `gated_scaleGains`, `gatedNorm_scaleGains`; Mamba-3 without output normalization `mamba3_scaleValues` | `Layers/Moves.lean` |
| Proposition 2, the maps (iii) | `Forget.perChannel_changeFactors`, `Forget.bounded_changeFactors`, `Gate.lowRank_changeFactors`, with `deltaCore_congr_forget` | `Layers/Moves.lean` |
| Proposition 2, the maps (iv) | `mamba3Core_scaleGains` | `Layers/Moves.lean` |
| Proposition 2, the maps (v) | `Forget.bounded_scale`, with `deltaCore_congr_forget` | `Layers/Moves.lean` |
| the maps of softmax attention with an output gate (Appendix A) | `softmaxCore_scaleGains`, `gatedSoftmax_scaleValues` | `Layers/Moves.lean` |
| Proposition 2, "the following maps leave a layer unchanged", all together for every layer | `HybridLayer.Inside`, `HybridLayer.Inside.out_eq` | `Layers/Inside.lean` |
| Proposition 2, the exact reduction | `HybridLayer.generically_exists_reduced`; the entries and their values `HybridLayer.entries` | `Layers/Reduced.lean` |
| Proposition 2, "they fix as many entries as Table 1 counts" | `HybridLayer.count_entries`; the entries are independent `HybridLayer.distinct_entries` | `Layers/Reduced.lean` |
| **Theorem 3** | `funDim_hybrid_none`, `funDim_hybrid_rms`; both cases in one statement `funDim_hybrid` | `Main.lean` |
| Theorem 3, for any layers with the property `Isolated` | `ae_funDimOf_residualFam_of_isolated` | `General/Isolated.lean` |
| **Theorem 4** | `funDim_skipless_none`, `funDim_skipless_rms`; both cases in one statement `funDim_skipless` | `MainSkipless.lean` |
| Theorem 4, for any layers with the property `Chained` | `ae_funDimOf_skiplessFam_of_chained` | `Networks/Skipless.lean` |
| **Corollary 5** | `funDim_residual_eq_skipless_none`, `funDim_residual_eq_skipless_rms` | `MainSkipless.lean` |
| **Lemma 6** (Free numbers) | (a) `freeNumbers`; (b) `finrank_iInf_ker_le_of_freeNumbers`; the assumption on the rates `Rates`, the map `𝒮` `LocalChart` | `General/FreeNumbers.lean` |
| **Lemma 7** (One layer) | `HybridLayer.oneLayer`, with the statement at given weights `FreeLayer.OneLayer`; the layer with free numbers `HybridLayer.free`, which at the true numbers is the layer itself `HybridLayer.free_extends`; the directions of the layer symmetries `HybridLayer.finrank_still` | `MainOneLayer.lean`; `Layers/OneLayer.lean` |
| the properties of one layer that the theorems use | at generic weights a layer has its symmetries `HybridLayer.hasSymmetries`; for Theorem 3 it has no others `HybridLayer.isolated`; for Theorem 4 `HybridLayer.chained`; for Theorem 10 `HybridLayer.readsWords` | `Main.lean`; `MainSkipless.lean`; `MainWords.lean` |
| **Lemma 8** (Gains) | `ae_gains`; for all gains with two explicit properties `gains` | `Layers/Gains.lean` |
| **Proposition 9** (Softmax output) | for Theorem 3 `funDim_hybrid_softmax_none`, `funDim_hybrid_softmax_rms`; for Theorem 4 `funDim_skipless_softmax_none`, `funDim_skipless_softmax_rms`; both cases in one statement `funDim_hybrid_softmax`, `funDim_skipless_softmax` | `MainWords.lean` |
| **Theorem 10** (One-hot inputs) | `funDimWords_hybrid_none`, `funDimWords_hybrid_rms`; both cases in one statement `funDimWords_hybrid`; the functional dimension on one-hot inputs is that on real inputs `funDimWords_eq_funDimOf_hybrid` | `MainWords.lean` |
| Theorem 10, for any layers if the first one has the property `ReadsWords` | `exists_ae_funDimWords_residualFam`; the layers with output gates have it `HybridLayer.readsWords` | `Words/Network.lean`; `MainWords.lean` |

## Definitions and equations

| Paper | Lean | File |
|---|---|---|
| the layers of Theorem 3 with their widths | `HybridLayer`, as maps `HybridLayer.spec` | `HybridLayer.lean` |
| *layer symmetries*, the last row of Table 1 and Appendix A | `HybridLayer.sym` | `HybridLayer.lean` |
| the parameters of a layer | `HybridLayer.params`, `HybridLayer.finrank_wt`; of a network `finrank_hybridParams` | `HybridLayer.lean`; `Main.lean` |
| scope of Appendix A; the hypothesis of Theorem 4 | `HybridLayer.InScope`; `HybridLayer.Wide` | `HybridLayer.lean` |
| Gated DeltaNet and Kimi Delta Attention | `deltaCore`; the forget gates `Forget.perHead`, `Forget.perChannel`, `Forget.bounded` | `Layers/Delta.lean`; `Layers/Forget.lean` |
| Mamba-2; Mamba-3 | `mamba2Core`; `mamba3Core` | `Layers/Mamba2.lean`; `Layers/Mamba3Defs.lean` |
| softmax attention with an output gate; without | `softmaxCore`; `softmaxLayer` | `Layers/Softmax.lean`; `Layers/Attention.lean` |
| the short convolution | `conv` | `Layers/Convolution.lean` |
| the output gates and output normalizations | `gated`, `gatedNorm`, `Core.normed`, `Gate.full`, `Gate.lowRank` | `Layers/Core.lean` |
| softplus, `ν`, `N`; SiLU | `softplus`, `unitRow`, `rmsGroups`; `Skips.silu` | `General/Functions.lean`; `SkipsLean/OneBlock/UnitsSwiGLU.lean` |
| (1) the residual network; the skipless one | `HyperLatent.residualFam`; `skiplessFam` | `HyperLatent/Networks/Families.lean`; `Networks/Skipless.lean` |
| (3) the memory and its output | `memory`, `readout` | `Memory/Defs.lean` |
| (4) the matrices `K` that satisfy it | `basisChanges` | `Memory/Dimension.lean` |
| (6) the motion of `v = χ(h)` | `tangent` | `General/Tangent.lean` |
| (7) and (8), the step "The output gates" of Lemma 7 | `gated_isolated`, `gatedNorm_isolated`; for Theorem 4 `gated_chained_of_spans`, `gated_chained_of_sees`, `gatedNorm_chained` | `Layers/OutputGates.lean`, `Layers/OutputNorm.lean`; `Layers/GatedChained.lean` |
| (8) and (9), the step "The memory" of Lemma 7 | `Core.Rigid`, `Core.NormRigid`; `deltaCore_normRigid`, `mamba2Core_rigid`, `mamba3Core_rigid`, `mamba3Core_normRigid`, `softmaxCore_rigid` | `Layers/Core.lean`; `Layers/Delta.lean`, `Layers/Mamba2.lean`, `Layers/Mamba3.lean`, `Layers/Softmax.lean` |
| (12) for one layer and all others | `Isolated` | `General/Isolated.lean` |
| (13), (14), (G1) and (G2) | `Rest.pairs`, `Rest.Regular`, `Chained` | `General/Chained.lean` |
| a sequence of words as an input; the functional dimension on one-hot inputs | `Skips.oneHot`; `funDimWords` | `SkipsLean/OneHot/Defs.lean`; `Words/Defs.lean` |
| the softmax of every row | `Skips.softmaxRows` | `SkipsLean/OneHot/Softmax.lean` |
| "a linear attention layer or a softmax attention layer with an output gate" | `HybridLayer.IsGated` | `MainWords.lean` |
| from (15) to (18), the motions of the word vectors | `WordWeights.exists_basisChange` | `Words/Motion.lean` |

## Section 6 and Appendix C

| Paper | Lean | File |
|---|---|---|
| "The maps (2) and those of Proposition 2" together, for a whole network | `HybridNamed`, `HybridSkiplessNamed`; they keep the function: `HybridNamed.residualFam_eq`, `HybridSkiplessNamed.skiplessFam_eq`; for any layers that come with their maps `ResidualNamed`, `SkiplessNamed` | `MainMaps.lean`; `Networks/Maps.lean` |
| the reductions with these maps (Appendix C) | `ae_exists_reduced_hybrid`, `ae_exists_reduced_hybrid_skipless`; for any layers that come with their maps `ae_exists_reduced_residual`, `ae_exists_reduced_skipless` | `MainReductions.lean`; `Networks/Reduced.lean` |
| "they fix as many entries as the theorems call redundant" | the entries `hybridEntries`, `hybridSkiplessEntries`; their number `count_hybridEntries`, `count_hybridSkiplessEntries`; they are independent `distinct_hybridEntries`, `distinct_hybridSkiplessEntries`; with the functional dimension they add up to all parameters `funDim_add_count_hybrid`, `funDim_add_count_hybrid_skipless` | `MainReductions.lean` |
| no reduction that keeps the function can fix more entries | `no_further_reduction_hybrid`, `no_further_reduction_hybrid_skipless` | `Consequences.lean` |
| a model with fewer parameters than the functional dimension computes the function of the network only for a set of weights of measure zero | `no_smaller_model_hybrid`, `no_smaller_model_hybrid_skipless` | `Consequences.lean` |
| two networks with the same `d` and as many parameters differ by the layer symmetries | `funDim_eq_add_of_params_eq` | `Consequences.lean` |
| Table 2, from the published sizes, numbers of layers and total numbers of parameters (Nemotron 3 Nano has `31.6` billion) | `table2_qwen3Next`, `table2_qwen3Next_softmax`, `table2_qwen35`, `table2_kimiLinear`, `table2_kimiK3`, `table2_nemotron`, `table2_mamba3`; the column "Standard" `table2_standard` | `Numbers.lean` |
| "The layers of Table 2 meet these conditions", with the sizes of Table 3 (Appendix A) | `table2_inScope` | `Numbers.lean` |
| the numbers in the text of Section 6 | `kimiLinear_lowRank`, `difference_qwen3Next`, `skip_qwen3Next` | `Numbers.lean` |
| local identifiability; "these changes" are `HybridNamed` and `HybridSkiplessNamed` | `ae_identifiable_hybrid`, `ae_identifiable_hybrid_skipless`; for any layers that come with their maps `ae_identifiable_residual`, `ae_identifiable_skipless` | `MainIdentifiable.lean`; `Networks/Identifiable.lean` |
| "the maps of this paper near the identity already give a submanifold of this dimension" | for one layer `HybridLayer.generically_surface`; the notion `Surface` | `Layers/Inside.lean`; `General/Surface.lean` |

## Where the Lean statements differ from the paper

More general:

- The MLP layers of a network may be of different kinds. Mamba-3 without output normalization does not
  need `d_v ≤ d`. The values of gated softmax attention may have another width than its queries and keys.
  Some layers may have no head.
- For softmax attention without an output gate, Theorem 4 asks for `H d_h ≥ d` in the place of
  `H d_h = d`.
- Every normalization has its own constant `ε > 0`: one for every head or group, and one for every hidden
  state.
- In Lemma 6 the sets `I` and `𝒱` need not be open.
- The maps (v) of Proposition 2 are stated for all numbers `a` and all factors other than zero, where the
  paper has positive ones.
- The reductions of Appendix C need neither `T ≥ 2` nor positive constants `ε`.
- A smaller model (Section 6) may have any set of parameters in a space of smaller dimension, and its
  outputs are locally Lipschitz for each input separately.
- Theorem 10 has one bound `n₀` on the vocabulary for all numbers of outputs and for both of its
  parts.

In another form:

- **Proposition 1.** In `basisChanges Γ A` the transition `A` is a function of the gates, with values
  in a set `Γ`, and of the key, and (4) is asked for all of them. The dimension of a group of matrices
  is that of its Lie algebra: the space of the matrices `X` with `exp(sX)` in the group for all `s`.
- **Proposition 2.** The numbers `λ` of one kind are applied at once, one for every channel, gain or
  head. The exact reduction says that for almost all weights the maps inside the layer lead to weights
  with the fixed values, and it does not name the numbers that do it: these are in the proofs. In
  `HybridLayer.reducible` it comes together with a change of basis of the hidden states, as Appendix C
  needs it.
- **Appendix C.** The maps inside the layers are applied first and the changes of basis of the hidden
  states after them. The paper has another order, with the same images: the maps inside a layer act on
  the columns of the matrices that read, and the changes of basis on their rows
  (`HybridLayer.Inside.changeReads`).
- **Local identifiability** says that near `θ` the weights with the function of `θ` are exactly the images
  of `θ` under these changes. That a change near the identity is enough is a part of the proof, and the
  statement does not say it.
- **Under pre-RMSNorm** the triangular matrices of Appendix C are lower triangular, and only their zeros
  count as fixed entries.
- **Lemma 7.** Only the numbers of the output gates are free, and the memory keeps its true numbers. So
  the hypothesis is asked, and `ẏ = y Z'` is stated, only at the true numbers of the memory. The
  hypothesis of the paper implies this one, by a step that is not formalized (header of
  `Layers/OneLayer.lean`). In the place of a direction of the layer symmetries there is one along which
  the layer does not move, for any input, which is the same at almost all weights (header of
  `MainOneLayer.lean`). A layer has at least one head. The proofs of the theorems do not use the lemma.
  They use the properties `Isolated`, `Chained` and `ReadsWords` of a layer ([`STATUS.md`](STATUS.md)
  explains them).

Not stated in Lean:

- What the paper cites: (F1) to (F3) are proved in `SkipsLean` and `HyperLatent` for the layers there.
- The paragraphs "Depth and time" and "The values" of Section 3, and "One component at a time" with
  Figure 3 in Section 4.
- Appendix D, whose counts are measured and not proved in the paper either, and the numerical checks of
  Appendix E.
- The values of networks without skips on one-hot inputs (the end of Appendix G), which are measured and
  not proved in the paper either, and the remark there on MLP layers before the first attention layer.
