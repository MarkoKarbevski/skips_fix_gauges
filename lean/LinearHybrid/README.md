# LinearHybrid: linear attention in hybrid networks

A formalization, in Lean 4 with Mathlib, of "Linear Attention in Hybrid Language Models Has Almost No
Redundant Parameters" (`paper docs/in_progress/linear_attn_abstract`). [`STATEMENTS.md`](STATEMENTS.md)
puts every statement of the paper beside its Lean statement, and [`STATUS.md`](STATUS.md) says how the
proofs differ from those of the paper.

This is a library of its own beside `SkipsLean` and `HyperLatent`. Its files are `LinearHybrid.lean` and
the folder `LinearHybrid/`, its namespace is `LinearHybrid`, and it has its own entry in
`lakefile.toml`. It imports the other two libraries; neither of them imports it, and no file of theirs
was changed for it. Build it with `lake build LinearHybrid`, and then check the axioms of all its
declarations with `lake env lean LinearHybrid/checks/Axioms.lean`.

## Files

- `Main.lean`: **Theorem 3**, the functional dimension of residual hybrids.
- `MainSkipless.lean`: **Theorem 4**, the functional dimension of hybrids without skips, and
  **Corollary 5**.
- `MainMaps.lean`: the maps of the paper together, for a whole network, and that they keep its function.
- `MainReductions.lean`: **Appendix C**, the reductions of whole networks with these maps.
- `Consequences.lean`: **Section 6**, no lossless reduction goes further.
- `MainWords.lean`: **Appendix G**, a softmax at the end (**Proposition 9**) and one-hot inputs
  (**Theorem 10**).
- `MainOneLayer.lean`: **Lemma 7**, one layer with free numbers, with the definitions and the proof in
  `Layers/OneLayer.lean`.
- `MainIdentifiable.lean`: **Section 6** and Appendix C, local identifiability.
- `HybridLayer.lean`: the layers with their widths, their counts and the scope.
- `Memory/Defs.lean`: the memory of a head, equation (3).
- `Memory/ChangeOfBasis.lean`, `Memory/Rotation.lean`, `Memory/Dimension.lean`: **Proposition 1**, the
  equivalence and the table with the dimensions.
- `Numbers.lean`: the numbers of Table 2 and of the text of Section 6.
- `General/Functions.lean`: softplus, the normalizations, and the functions of an output gate, sigmoid and
  SiLU.
- `General/Analytic.lean`: small facts on analytic functions.
- `General/FreeNumbers.lean`, `General/RayPole.lean`: Lemma 6, and a form of it for inputs that grow
  along a ray.
- `General/Isolated.lean`, `General/Sum.lean`: the property of one layer that Theorem 3 needs, Theorem 3
  for abstract layers, and the property for a part of a layer.
- `General/Chained.lean`, `Networks/Skipless.lean`: the property of one layer that Theorem 4 needs, and
  Theorem 4 for abstract layers.
- `Networks/Maps.lean`: layers that come with their maps, and the changes of the weights of a network
  that these maps and the changes of basis of the hidden states give.
- `General/Entries.lean`, `General/Reducible.lean`: entries of the weights with fixed values, and maps
  that reach them, for the parts of the weights.
- `Networks/Reduced.lean`: the property of one layer behind the exact reductions, and the reductions of
  networks with any such layers.
- `General/Surface.lean`, `Networks/Identifiable.lean`: surfaces of symmetries, and local
  identifiability of networks with any layers that come with their maps.
- `General/GenericKernel.lean`, `General/Tangent.lean`: linear maps that depend analytically on a
  parameter, and the change of basis behind a normalization, equation (6).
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
- `Layers/Moves.lean`, `Layers/Inside.lean`: the maps of **Proposition 2**, one by one, and all together
  for every layer.
- `Layers/Reduced.lean`: the exact reduction of **Proposition 2** for every layer, with
  `Layers/ReducedParts.lean` for the parts of the layers and `Layers/ReducedSoftmax.lean` for softmax
  attention without an output gate.
- `Layers/Gains.lean`: Lemma 8.
- `Layers/Modules.lean`: the output gates and forget gates of all models.
- `Layers/GateNumbers.lean`, `Layers/OutputGates.lean`, `Layers/OutputNorm.lean`: the step from a memory,
  an output normalization and output gates to a layer that Theorem 3 can use.
- `Layers/GatedNumbers.lean`, `Layers/RowMap.lean`, `Layers/WriteStep.lean`, `Layers/Undo.lean`,
  `Layers/GatedStep.lean`, `Layers/GatedForm.lean`, `Layers/Varies.lean`, `Layers/GoodWeights.lean`,
  `Layers/GatedChained.lean`: the step of the proof of Theorem 4 for a layer with output gates.
- `Layers/ChainedOld.lean`: the same step for the softmax and MLP layers of the companion paper.
- `Words/Defs.lean`: the functional dimension on one-hot inputs, and the property of the first layer
  that Theorem 10 needs.
- `Words/Readout.lean`, `Words/Network.lean`: Theorem 10 for any layers, if the first one has this
  property.
- `Words/Finite.lean`, `Words/SkipMap.lean`, `Words/Affine.lean`, `Words/Motion.lean`,
  `Words/Memories.lean`, `Words/WordStep.lean`, `Words/FirstLayer.lean`: the layers with output gates
  have this property.
