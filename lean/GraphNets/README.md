# GraphNets: graph neural networks

A formalization, in Lean 4 with Mathlib, of "Well-Known Graph Neural Networks Have Few Redundant Parameters, Except on a Single Graph" (`paper docs/in_progress/gnn_abstract`). [`STATEMENTS.md`](STATEMENTS.md) puts every statement of the paper beside its Lean statement, and [`STATUS.md`](STATUS.md) says what is proved and how the proofs differ from those of the paper.

This is a library of its own beside the others. Its files are `GraphNets.lean` and the folder `GraphNets/`, its namespace is `GraphNets`, and it has its own entry in `lakefile.toml`. It imports two parts of `SkipsLean`, on zeros of analytic functions and on the matrix exponential, and no library imports it. Build it with `lake build GraphNets`, and then check the axioms of all its declarations with `lake env lean GraphNets/checks/Axioms.lean`.

## Files

- `General/FunDim.lean`: **Section 2**, the functional dimension and the number of redundant parameters, and **Lemma 4**.
- `General/Invisible.lean`: directions in the space of the parameters that the outputs do not see, and the bound by their number. All proofs for single networks use it.
- `General/AlmostAll.lean`, `General/Volume.lean`: conditions that hold for almost all weights.
- `General/Graphs.lean`, `General/LayerNorm.lean`, `General/Softmax.lean`: graphs with features, activations, normalizations, and softmax.
- `General/Moves.lean`, `General/Scale.lean`, `General/Affine.lean`: the moves of Appendix A for units, for a softmax and for biases.
- `General/Basis.lean`, `General/Blocks.lean`, `General/Heads.lean`, `General/Skew.lean`: changes of basis of a state, of several states side by side, of every head of attention, and rotations.
- `General/NormMoves.lean`, `General/NormRotation.lean`, `General/Differences.lean`: states behind and in front of a layer normalization, for GraphCast and NEXUS.
- `General/ColumnMoves.lean`, `General/Coordinates.lean`, `General/FullRank.lean`, `General/Generic.lean`: weights that only act through fewer numbers, such as a product of two matrices.
- `General/Fold.lean`, `General/AlmostAllParts.lean`: inductions over the layers, and almost all weights part by part.
- `ManyGraphs/`: **Theorem 1**, one file for each network: `GCN`, `GraphSAGE`, `GAT`, `GIN`, `MPNN`, `SchNet`, `EGNN`, `GraphCast`.
- `Economy/`: **Theorem 2**, one file for each network: `XFraud`, `Morpheus`, `MultiGIN`, `NEXUS`, `RSR`, `GDES`, `SCTGN`, `Metamodel`. The GCN for Bitcoin is in `ManyGraphs/GCN.lean`.
- `OneGraph/Definitions.lean`, `OneGraph/Theorem.lean`: **Theorem 3**, networks for one graph.
- `checks/Axioms.lean`: the axioms behind all declarations.
