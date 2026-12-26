# LinearHybrid: linear attention in hybrid networks

A formalization, in Lean 4 with Mathlib, of "Linear Attention in Hybrid Language Models Has Almost No
Redundant Parameters" (`paper docs/in_progress/linear_attn_abstract`). **Work in progress:** see
[`STATUS.md`](STATUS.md) for what is proved, the plan, and the open points.

This is a library of its own beside `SkipsLean` and `HyperLatent`. Its files are `LinearHybrid.lean` and
the folder `LinearHybrid/`, its namespace is `LinearHybrid`, and it has its own entry in
`lakefile.toml`. It imports the other two libraries; neither of them imports it, and no file of theirs
was changed for it. Build it with `lake build LinearHybrid`.

## Files

- `Memory/Defs.lean`: the memory of a head, equation (2).
- `Memory/ChangeOfBasis.lean`: Proposition 1.
- `General/Functions.lean`: sigmoid, SiLU, softplus and the normalizations.
- `General/FreeNumbers.lean`: Lemma 6.
- `General/Isolated.lean`: the property of one layer that Theorem 3 needs, and Theorem 3 for abstract
  layers.
- `Layers/Core.lean`: layers with output gates, split into the memory, the output normalization and the
  gates.
- `Layers/Convolution.lean`, `Layers/Forget.lean`: the short convolution and the forget gates.
- `Layers/Delta.lean`, `Layers/DeltaHead.lean`, `Layers/DeltaOneToken.lean`: the memory of Gated
  DeltaNet and Kimi Delta Attention.
- `Layers/Mamba2.lean`, `Layers/Mamba2Head.lean`, `Layers/Mamba2OneToken.lean`: the memory of Mamba-2.
- `Layers/Modules.lean`: the output gates and forget gates of all models.
- `Layers/GateNumbers.lean`, `Layers/OutputGates.lean`: the step from a memory with output gates to a
  layer that Theorem 3 can use.
- `Layers/Softmax.lean`, `Layers/SoftmaxHead.lean`: softmax attention with an output gate.
- `General/Analytic.lean`: small facts on analytic functions.
- `Layers/Mamba3.lean`, `Layers/Gains.lean`, `Memory/Rotation.lean`: Mamba-3, Lemma 8 and rotations of
  pairs of channels (in work).