# LinearHybrid: linear attention in hybrid networks

A formalization, in Lean 4 with Mathlib, of "Linear Attention in Hybrid Language Models Has Almost No
Redundant Parameters" (`paper docs/in_progress/linear_attn_abstract`). **Work in progress:** see
[`STATUS.md`](STATUS.md) for what is proved, the plan, and the open points.

This is a library of its own beside `SkipsLean` and `HyperLatent`. Its files are `LinearHybrid.lean` and
the folder `LinearHybrid/`, its namespace is `LinearHybrid`, and it has its own entry in
`lakefile.toml`. It imports the other two libraries; neither of them imports it, and no file of theirs
was changed for it. Build it with `lake build LinearHybrid`.

## Files

- `Main.lean`: **Theorem 3**, the functional dimension of residual hybrids.
- `HybridLayer.lean`: the layers with their widths, their counts and the scope.
- `Memory/Defs.lean`: the memory of a head, equation (3).
- `Memory/ChangeOfBasis.lean`, `Memory/Rotation.lean`: Proposition 1.
- `General/Functions.lean`: sigmoid, SiLU, softplus and the normalizations.
- `General/Analytic.lean`: small facts on analytic functions.
- `General/FreeNumbers.lean`, `General/RayPole.lean`: Lemma 6, and a form of it for inputs that grow
  along a ray.
- `General/Isolated.lean`, `General/Sum.lean`: the property of one layer that Theorem 3 needs, Theorem 3
  for abstract layers, and the property for a part of a layer.
- `Layers/Core.lean`: layers with output gates, split into the memory, the output normalization and the
  gates.
- `Layers/Convolution.lean`, `Layers/Forget.lean`: the short convolution and the forget gates.
- `Layers/Delta.lean`, `Layers/DeltaHead.lean`, `Layers/DeltaOneToken.lean`: the memory of Gated
  DeltaNet and Kimi Delta Attention.
- `Layers/Mamba2.lean`, `Layers/Mamba2Head.lean`, `Layers/Mamba2OneToken.lean`: the memory of Mamba-2.
- `Layers/Mamba3Defs.lean`, `Layers/Mamba3Symmetries.lean`, `Layers/Mamba3.lean`: the memory of Mamba-3,
  its symmetries, and the proof that there are no others, with the steps in `Layers/Mamba3Rows.lean`,
  `Layers/Mamba3Motion.lean`, `Layers/Mamba3Special.lean`, `Layers/Mamba3Second.lean` and
  `Layers/RotatingScores.lean`.
- `Layers/Softmax.lean`, `Layers/SoftmaxHead.lean`: softmax attention with an output gate.
- `Layers/Attention.lean`: softmax attention without an output gate.
- `Layers/Gains.lean`: Lemma 8.
- `Layers/Modules.lean`: the output gates and forget gates of all models.
- `Layers/GateNumbers.lean`, `Layers/OutputGates.lean`, `Layers/OutputNorm.lean`: the step from a memory,
  an output normalization and output gates to a layer that Theorem 3 can use.
