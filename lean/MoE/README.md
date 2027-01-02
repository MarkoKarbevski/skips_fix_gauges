# MoE: networks with mixture-of-experts layers

A formalization, in Lean 4 with Mathlib, of the functional dimension of networks that contain
mixture-of-experts layers, with and without skip connections, and of their exact reductions.
[`STATEMENTS.md`](STATEMENTS.md) puts every statement beside its Lean name.

This is a library of its own beside `SkipsLean`, `HyperLatent` and `LinearHybrid`. Its files are
`MoE.lean` and the folder `MoE/`, its namespace is `MoE`, and it has its own entry in `lakefile.toml`.
It imports the other three libraries; none of them imports it, and no file of theirs was changed for it.
Build it with `lake build MoE`, and then check the axioms of all its declarations with
`lake env lean MoE/checks/Axioms.lean`.

## The layer

The row `v_t ∈ ℝ^d` of the token `t` gives the logits `z = v_t R` of the experts. The token uses the
experts `S` that the rule selects, and the layer adds

  `∑_{x ∈ S} p_S(z)_x E_x(v_t)`, `E_x(v) = ∑_j SiLU(v g_j) (v e_j) ω_j` over the hidden units `j` of `x`.

The gates `p_S` are a softmax over the selected experts (as in Mixtral), a softmax over all experts (as in
Switch Transformers), or normalized sigmoids over the selected experts (as in DeepSeek-V3). The selection
is either all experts or the `k` largest logits.

Not covered: experts that are not SwiGLU, shared experts beside the routed ones, noise or load-balancing terms
in the router, dropout, and limits on the number of tokens per expert.

## Files

- `Dense.lean`: **every token uses all experts.** The functional dimension with and without skips, and the
  gain of the skips, with all widths written out.
- `WordsDense.lean`: **language models in which every token uses all experts:** a softmax at the end, and
  one-hot inputs, with and without skips.
- `Residual.lean`: **top-`k` routing with skips.**
- `SkiplessNet.lean`: **top-`k` routing without skips**, and the gain of the skips.
- `SmallInputs.lean`, `Inference.lean`: **top-`k` routing at inference**: with skips and at most `d + 1` experts
  per layer, every set of `k` experts is selected at some input, for almost all weights.
- `Training.lean`: **training has the functional dimension of inference**, since the selections are constant
  near an input without ties.
- `Gain.lean`: **the skips add at least `L dim 𝔤`**, for almost all weights and whatever the tokens select.
- `SkiplessTies.lean`: also without skips almost all weights have an input without ties.
- `Unused.lean`: with more than `k (d + 1)` experts, one of them can stay unused on an open set of weights.
- `Full.lean`: there is a nonempty open set of weights at which these theorems apply.
- `Reductions.lean`: exact reductions, that no reduction goes further, and local identifiability.
- `Maps.lean`, `TopKMaps.lean`: the maps of one layer that keep its function, and its reduction.
- `Gating.lean`, `Rules.lean`: gating rules, the motions of the logits that no gate sees, and the three
  rules in use.
- `Layer.lean`, `Core.lean`, `Pattern.lean`: the layer with a fixed selection, its symmetries, and that it
  has no others.
- `Isolated.lean`, `Pull.lean`: the property of one layer that the theorems with skips use, also with experts
  that no token selects.
- `Step.lean`, `Skipless.lean`: the property of one layer that the theorems without skips use.
- `AttentionStep.lean`, `Ordinary.lean`: attention and MLP layers, on one input and on a batch.
- `FunDimOn.lean`, `Routed.lean`, `RoutedCount.lean`, `TopK.lean`: the functional dimension over the inputs
  without ties, layers that choose a pattern, the count for networks of such layers, and top-`k` routing.
- `Words.lean`, `WordsTail.lean`, `WordsBound.lean`, `ReadForm.lean`, `Reads.lean`: one-hot inputs for any
  later layers; the passage to the theorem of `SkipsLean/OneHot` on a first layer of softmax attention.
- `TopKWords.lean`: the upper bound on one-hot inputs for top-`k` routing.
- `checks/Axioms.lean`: the axioms behind all declarations.
- `checks/ranks_real_inputs.py`, `checks/ranks_one_hot.py`, each with its `.out` file: the ranks of the Jacobians
  of small networks, on Gaussian inputs and on all sequences of words, against the formulas.
