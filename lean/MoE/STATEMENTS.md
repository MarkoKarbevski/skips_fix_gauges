# Statements

"Proved" means: `lake build MoE` passes with no `sorry`, and the check of the axioms
(`checks/Axioms.lean`) shows only the three standard axioms of Lean. No reader besides the author of the
Lean statements has compared them with the words below yet.

`d` is the width of the hidden states, `L` the number of layers, and `dim 𝔤` is `d²` without normalization
and `d (d - 1)/2` under pre-RMSNorm with `ε > 0` (`HiddenNorm.dim`). `Params` is the number of parameters,
`J` the set of all hidden units of the experts of a layer, and `E` the number of its experts. "For almost
all weights" is `∀ᵐ θ ∂μ`, for any additive Haar measure `μ` on the space of all weights. The functional
dimension is the largest rank of the Jacobian of the outputs over all finite batches of inputs; for top-`k`
routing the inputs are those without ties (`funDimOn`).

## Every token uses all experts

The other layers are those of `LinearHybrid.HybridLayer`: causal attention with or without rotary
embeddings, attention with output gates, linear attention, state-space layers and MLP layers.

| Statement | Lean | File |
|---|---|---|
| the symmetries of a mixture of experts: `d + |J|` for a softmax, `|J|` for normalized sigmoids | `MixLayer.sym`, `MixLayer.hasSymmetries`; there are no others `MixLayer.isolated` | `Dense.lean` |
| with skips, the functional dimension is `Params - dim 𝔤 - layer symmetries` | `funDim_residual_moe_none`, `funDim_residual_moe_rms` | `Dense.lean` |
| without skips, it is `Params - (L + 1) dim 𝔤 - layer symmetries` | `funDim_skipless_moe_none`, `funDim_skipless_moe_rms` | `Dense.lean` |
| skips raise it by exactly `L dim 𝔤` | `funDim_residual_eq_skipless_moe_none`, `funDim_residual_eq_skipless_moe_rms` | `Dense.lean` |
| exact reductions that fix this number of entries | `ae_exists_reduced_moe`, `ae_exists_reduced_moe_skipless`; the numbers `count_mixEntries`, `count_mixSkiplessEntries` | `Reductions.lean` |
| no reduction fixes more entries | `no_further_reduction_moe`, `no_further_reduction_moe_skipless` | `Reductions.lean` |
| local identifiability | `ae_identifiable_moe`, `ae_identifiable_moe_skipless` | `Reductions.lean` |

## Language models in which every token uses all experts

A language model ends with a softmax, and its inputs are sequences of words, so the rows of the input are
one-hot. `funDimWords` is the rank of the Jacobian of the outputs on all sequences of `T` words. In the
statements on words the first layer is causal softmax attention with `H d_h = d`, with or without rotary
embeddings, and the later layers are softmax attention without an output gate, MLP layers and mixtures of
experts, in any order. All hidden states have the same normalization. The vocabulary is large enough, with
a bound that is the same for all numbers of outputs and with a softmax at the end.

| Statement | Lean | File |
|---|---|---|
| with a softmax at the end and `d_out ≥ d + 1`, `d` more parameters are redundant, with and without skips, on real inputs | `funDim_residual_moe_softmax`, `funDim_skipless_moe_softmax` | `WordsDense.lean` |
| one-hot inputs, with skips: `Params - dim 𝔤 - layer symmetries`, the value for real inputs; with a softmax, `d` less | `funDimWords_residual_moe` | `WordsDense.lean` |
| one-hot inputs, without skips, `L` layers: `Params - d² - L dim 𝔤 - layer symmetries`; with a softmax, `d` less | `funDimWords_skipless_moe` | `WordsDense.lean` |
| on one-hot inputs skips raise it by exactly `d² + (L - 1) dim 𝔤` | `funDimWords_moe_gain` | `WordsDense.lean` |
| one-hot inputs, with skips, for a first layer of linear attention or of softmax attention with an output gate: the value for real inputs | `funDimWords_residual_moe_of_gated` | `WordsDense.lean` |
| the same for any later layers with one read matrix that have the properties `Isolated` or `Chained` | `exists_ae_funDimWords_residual`, `exists_ae_funDimWords_skipless` | `Words.lean` |

## Top-`k` routing

The other layers are those of `HyperLatent.LayerKind`: attention with any mask, position kernel and bias
in its scope, MLP layers and, with skips, latent attention.

| Statement | Lean | File |
|---|---|---|
| a given input with nonzero rows has no ties, for almost all weights (with skips) | `ae_admissible` | `TopK.lean` |
| with skips, for almost all weights `θ`, the functional dimension is `Params - dim 𝔤 - ∑_ℓ sym_ℓ(θ)`, where `sym_ℓ(θ)` is `d · dim(still) + #(used units) + 3 d · #(unused units)` for a mixture of experts, with the selections that occur at `θ` | `ae_funDimOn_moe`, `MoEKind.symOf`, `moeSym` | `Residual.lean`, `Pattern.lean` |
| `dim(still)`: softmax over the selected experts, the number of classes of experts that are linked by common selections; softmax over all experts, `1`; normalized sigmoids, `0` if every expert is selected and `k ≥ 2` | `finrank_still_softmaxSelected`, `finrank_still_softmaxAll`, `finrank_still_sigmoidSelected` | `Rules.lean` |
| it is at most `Params - dim 𝔤 - layer symmetries` with all experts in use, and equal to it if the selections cover the experts | `ae_funDimOn_moe_le`, `ae_funDimOn_moe_of_covers` | `Residual.lean` |
| **at inference:** with skips and at most `d + 1` experts per layer, for almost all weights every set of `k` experts is selected at some input | `ae_allSelected` | `Inference.lean` |
| so the functional dimension is `Params - dim 𝔤 - layer symmetries` with all experts in use, for almost all weights; for a softmax over the selected experts with `k ≥ 2` or one expert | `ae_funDimOn_moe_eq` | `Inference.lean` |
| it does not depend on the number `k` of experts that a token uses | `exists_ae_funDimOn_moe` | `Inference.lean` |
| **at training:** with the selections held fixed, as in backpropagation, the network has the outputs and the Jacobian of the network at inference, at every input without ties | `frozenFam_self`, `hasFDerivAt_frozen` | `Training.lean` |
| so training and inference have the same functional dimension, at every `θ`, over any set of inputs without ties, with and without skips | `funDimOn_frozen`, `funDimOn_frozen_moe` | `Training.lean` |
| with more than `k (d + 1)` experts in a layer, there is a nonempty open set of weights at which one of them is never selected | `exists_open_unused` | `Unused.lean` |
| for almost all weights of this set, the functional dimension is smaller than `Params - dim 𝔤 - layer symmetries`, by at least `3 d - 1` | `exists_open_funDimOn_lt` | `Unused.lean` |
| without skips, for almost all weights with connected selections, it is `Params - (L + 1) dim 𝔤 - ∑_ℓ sym_ℓ(θ)` | `ae_funDimOn_moe_skipless`, `ae_funDimOn_moe_skipless_of_covers` | `SkiplessNet.lean` |
| the selections are connected if every expert has at least `d` hidden units and they link all experts, or if `d ≤ (2 k - E) m` for experts with `m` hidden units | `connected_of_wide`, `connected_of_large` | `SkiplessNet.lean` |
| skips raise it by exactly `L dim 𝔤` | `ae_funDimOn_moe_gain` | `SkiplessNet.lean` |
| there is a nonempty open set of weights at which the selections link all experts in all layers, with and without skips; for almost all of them the three formulas hold | `exists_open_full`, `exists_open_gain` | `Full.lean` |
| a shift of the logits, scalings of the hidden units and a change of basis keep the function of a layer at every input without ties | `topkMoE_maps` | `TopKMaps.lean` |

On sequences of words without ties, the functional dimension is at most these values
(`ae_funDimOn_words_moe_le`, `ae_funDimOn_words_moe_skipless_le`, `TopKWords.lean`). That it attains them is
not proved for top-`k` routing. In `checks/ranks_one_hot.py` it does in all 32 top-`k` networks that are
computed.

## Definitions

| Object | Lean | File |
|---|---|---|
| gating rules | `Gating`, `Rule`, `softmaxSelected`, `softmaxAll`, `sigmoidSelected` | `Gating.lean`, `Rules.lean`, `Residual.lean` |
| the layer with a fixed selection | `mixture`, `gluMoE`; it is the sum of its experts `mixture_out` | `Layer.lean`, `Pattern.lean` |
| top-`k` selection, ties | `TopK`, `TopK.NoTie` | `TopK.lean` |
| the networks | `netFam`, `routedFam`; with fixed selections they are the networks of the other libraries `netFam_true`, `netFam_false` | `Routed.lean` |
| inputs without ties, the selections that occur | `Admissible`, `seen` | `Routed.lean` |
| the functional dimension over a set of inputs | `funDimOn` | `FunDimOn.lean` |
| the network whose selections are held fixed at those of `θ₀` | `frozenFam` | `Training.lean` |
| at most `d + 1` experts; more than `k (d + 1)`; an expert that no token selects | `MoEKind.FewExperts`, `MoEKind.ManyExperts`, `MoEKind.Unused` | `Inference.lean`, `Unused.lean` |
| the functional dimension on one-hot inputs | `LinearHybrid.funDimWords` | `LinearHybrid/Words/Defs.lean` |
| layers with one read matrix, the first layer | `ReadForm`, `MixLayer.Reads`, `AttentionFirst` | `ReadForm.lean`, `Reads.lean`, `Words.lean` |
| the scope of the layers | `MixLayer.InScope`, `MixLayer.Wide`; `MoEKind.Scope`, `MoEKind.SkiplessScope` | `Dense.lean`; `Residual.lean`, `SkiplessNet.lean` |
