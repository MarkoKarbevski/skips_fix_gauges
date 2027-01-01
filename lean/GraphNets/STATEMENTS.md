# Statements: the paper beside the Lean code

The paper is "Well-Known Graph Neural Networks Have Few Redundant Parameters, Except on a Single Graph" (`paper docs/in_progress/gnn_abstract`), with the numbers of the draft of 1 January 2027. All files are in the folder `GraphNets/`, and all names are in the namespace `GraphNets`. "Proved" means that `lake build GraphNets` passes, that the file has no `sorry`, and that the check of the axioms (`checks/Axioms.lean`) shows only the three standard axioms of Lean. [`STATUS.md`](STATUS.md) says which statements are proved.

"For almost all weights" is `∀ᵐ θ`, for the Lebesgue measure on the space of all parameters. A network is a function `F θ x` of its parameters and an input, and an input is a graph with its features and, for networks with an output for every node, one of its nodes.

## The functional dimension

| Paper | Lean | File |
|---|---|---|
| Section 2, the functional dimension, "the rank of the Jacobian of the map from its parameters to its outputs, on a large enough set of inputs" | `funDim F θ`, the largest rank over all finite batches of inputs | `General/FunDim.lean` |
| Section 2, "the number of redundant parameters is the number of parameters minus this rank" | `redundant F θ` | `General/FunDim.lean` |
| **Lemma 4** (A formula is enough) | `funDim_le_of_formula`, `le_redundant_of_formula` | `General/FunDim.lean` |
| the steps of the proofs, which keep all outputs, as curves of parameters | `mem_invisible_of_curve`, `funDim_add_le_of_injective` | `General/Invisible.lean` |

## Theorem 1, networks for many graphs

For each network the first name is the bound with the sizes as letters, and the second one has the numbers of Tables 2 and 4.

| Network | Redundant | Lean | File |
|---|---|---|---|
| GCN | 32 of 23,040 | `ae_funDim_gcnNode`, `gcn_cora` | `ManyGraphs/GCN.lean` |
| GraphSAGE | 16,770 of 230,185 | `ae_funDim_sage`, `sage_reddit` | `ManyGraphs/GraphSAGE.lean` |
| GAT | 1,643 of 2,901,150 | `funDim_gat`, `gat_proteins`, for all weights | `ManyGraphs/GAT.lean` |
| GIN | 1,808 of 31,192 | `ae_funDim_gin`, `gin_molecules` | `ManyGraphs/GIN.lean` |
| MPNN | 5,600 of 359,106 | `ae_funDim_mpnn`, `mpnn_molecules` | `ManyGraphs/MPNN.lean` |
| SchNet | 54,272 of 455,809 | `ae_funDim_schnet`, `schnet_qm9` | `ManyGraphs/SchNet.lean` |
| EGNN | 82,816 of 745,224 | `ae_funDim_egnn`, `egnn_qm9` | `ManyGraphs/EGNN.lean` |
| GraphCast, with **Proposition 5** | 1,849,362 of 36,727,238 | `ae_funDim_graphcast`, `graphcast_numbers` | `ManyGraphs/GraphCast.lean` |

## Theorem 2, networks in economics

| Network | Redundant | Lean | File |
|---|---|---|---|
| xFraud | 1,958,296 of 3,376,722 | `ae_funDim_xfraud`, `xfraud_numbers` | `Economy/XFraud.lean` |
| Morpheus | 28,036 of 63,425 | `ae_funDim_morpheus`, `morpheus_numbers` | `Economy/Morpheus.lean` |
| Multi-GIN | 55,862 of 147,228 | `ae_funDim_multiGin`, `multiGin_numbers` | `Economy/MultiGIN.lean` |
| NEXUS | 303,845 of 901,633 | `ae_funDim_nexus`, `nexus_numbers` | `Economy/NEXUS.lean` |
| RSR, graph part | 65 of 303 | `funDim_rsr`, `rsr_numbers`, for all weights | `Economy/RSR.lean` |
| GDES | 400,642 of 4,207,616 | `ae_funDim_gdes`, `gdes_numbers` | `Economy/GDES.lean` |
| SC-TGN | 285,407 of 14,551,214 | `ae_funDim_sctgn`, `sctgn_numbers` | `Economy/SCTGN.lean` |
| GCN for Bitcoin | 200 of 16,800 | `ae_funDim_gcnNode`, `gcn_bitcoin` | `ManyGraphs/GCN.lean` |
| metamodel, messages | 640 of 76,416 | `ae_funDim_metamodel`, `metamodel_numbers` | `Economy/Metamodel.lean` |

## Theorem 3, networks for one graph

The functional dimension of a network that gets one graph only is `dof f θ`, the rank of the Jacobian of all its outputs on this graph (`dof_eq_finrank` in `General/Softmax.lean`).

| Paper | Lean | File |
|---|---|---|
| the matrices `P` and `Q` with `S X = P Q` | `IsDirections`, they exist for every graph: `exists_directions` | `OneGraph/Definitions.lean`, `OneGraph/Theorem.lean` |
| part 1, at most `n (C - 1)` degrees of freedom, and at least `N - n (C - 1)` redundant parameters | `dof_le_of_probabilities`, `le_redundant_of_probabilities` | `OneGraph/Theorem.lean` |
| part 2, the outputs are `softmax(S P Y)` with a table `Y` | `gcn_eq_table` | `OneGraph/Theorem.lean` |
| part 2, at most `(C - 1) rank(S P)` degrees of freedom, for every `h` | `dof_gcn_le` | `OneGraph/Theorem.lean` |
| part 3, every linear model has the outputs of a GCN | `exists_gcn_eq_linearModel` | `OneGraph/Theorem.lean` |
| part 3, the linear model has `(C - 1) rank(S² X)` degrees of freedom | `dof_linearModel` | `OneGraph/Theorem.lean` |
| part 3, equal ranks | `exists_linearModel_eq_gcn` | `OneGraph/Theorem.lean` |
