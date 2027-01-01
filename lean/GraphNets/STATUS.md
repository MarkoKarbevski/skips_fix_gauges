# Status of the formalization

Paper: "Well-Known Graph Neural Networks Have Few Redundant Parameters, Except on a Single Graph" (`paper docs/in_progress/gnn_abstract`), with the numbers of the draft of 1 January 2027. [`STATEMENTS.md`](STATEMENTS.md) puts every statement of the paper beside its Lean statement.

**Theorems 1, 2 and 3, Lemma 4 and Proposition 5 are proved,** for all seventeen networks and with the numbers of the tables. No file has a `sorry`, and no declaration uses an axiom besides the three standard ones of Lean (`checks/Axioms.lean`).

## How the proofs differ from those of the paper

- **Directions in place of a formula.** The paper gives a formula that fixes some parameters and uses Lemma 4. The proofs in Lean use the same steps as curves of parameters along which all outputs stay the same. The velocity of such a curve is in the kernel of the Jacobian, and it is enough to count independent velocities (`funDim_add_le_of_injective`). This needs nothing about the outputs as functions of the parameters, such as Lipschitz bounds.
- **NEXUS** uses a third way, `funDim_le_of_determined`: the outputs depend on the parameters only through some numbers, which can be changed freely.
- **Conditions on the weights.** "For almost all weights" mostly means that some entries are not zero and that some square blocks are invertible. GAT and RSR need no condition.

## What the Lean statements leave open or state in another form

- All counts are lower bounds for the numbers of redundant parameters, as in the paper. That small networks have no others is measured by the scripts of the paper.
- **MPNN:** the public code computes the input of its last two layers from the final states with an attention network. Its `40,005` parameters are not reduced, and in Lean this part is an arbitrary function.
- **Metamodel:** the theorem is about the layers that compute the messages. What comes before and after them is arbitrary. The messages have `76,416` parameters, and at least `640` parameters of the whole network are redundant.
- **RSR:** the theorem is about the part that works on the graph, as in the paper.
- The stored means and standard deviations of batch normalizations are given numbers and no parameters.
- Graphs are more general than in the codes: any neighbors, any weights of the sums, any numbers as features. GraphCast gets three edges from the mesh at every grid node, and every node of xFraud has an edge that ends at it. SchNet and EGNN get molecules with the elements of their data.
- Some theorems ask that types are not empty, or for conditions on the sizes that hold for all published networks: `E ≤ d` for SchNet, `E ≤ d + 1` for EGNN, `d ≥ 3` and at least two steps for GraphCast, at least two clients and two shops for Morpheus, `k + 1 ≤ d` for NEXUS, `d ≤ F` for GDES, `m + T ≤ h ≤ d` for SC-TGN.
- Division by zero gives zero in Lean. This only matters for nodes without neighbors and for rows of length zero.

The statements were compared with the paper and with the public codes by a reader who did not write them. This comparison changed three things: the slope of the leaky ReLU in Morpheus and GDES (`1/100`), the part in front of the messages of the metamodel, and the output layer of xFraud, where the public code adds the first table to the features in place.
