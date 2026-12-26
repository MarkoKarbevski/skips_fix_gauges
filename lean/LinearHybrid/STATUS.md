# Status of the formalization

Paper: "Linear Attention in Hybrid Language Models Has Almost No Redundant Parameters"
(`paper docs/in_progress/linear_attn_abstract`). Numbers of statements and equations are those of the
draft of 26 December 2026. This file says what is proved, how the proofs differ from those of the paper,
and what is left. It is updated with every commit. [`STATEMENTS.md`](STATEMENTS.md) puts every statement
of the paper beside its Lean statement.

No file of the library has a `sorry`, and no declaration uses an axiom besides the three standard ones
of Lean (`checks/Axioms.lean`).

## Proved in Lean

- **Theorem 3,** with all layers, widths and counts written out (`Main.lean`): `funDim_hybrid_none`,
  `funDim_hybrid_rms`. The layers are defined in `HybridLayer.lean`, with their maps
  (`HybridLayer.spec`), their *layer symmetries* (`HybridLayer.sym`, the last row of Table 1 and
  Appendix A), their numbers of parameters (`HybridLayer.params`, `HybridLayer.finrank_wt`) and the scope
  of Appendix A (`HybridLayer.InScope`). It is a little more general than in the paper: the MLP layers of
  a network may be of different kinds, Mamba-3 without output normalization does not need `d_v ≤ d`, the
  values of gated softmax attention may have another width than its queries and keys, and some layers may
  have no head. Inputs and outputs have at least the width `d ≥ 2` of the hidden states.
- **Theorem 4 and Corollary 5,** in the same form (`MainSkipless.lean`): `funDim_skipless_none`,
  `funDim_skipless_rms`, `funDim_residual_eq_skipless_none`, `funDim_residual_eq_skipless_rms`. The
  hypothesis on the number of channels is `HybridLayer.Wide`. It asks for `d ≤ H d_v`, and for softmax
  attention without an output gate for `d ≤ H d_h` in place of the `d = H d_h` of the paper.
- **Proposition 1:** the equivalence, `readout_changeOfBasis_iff` (`Memory/ChangeOfBasis.lean`), and the
  table with the matrices and their dimensions for all five transitions, `basisChanges_scalar`,
  `groupDim_scalar` and so on (`Memory/Dimension.lean`). The dimension of a group of matrices is that of
  its Lie algebra.
- **Proposition 2:** the maps (i) to (v) and those of Appendix A leave the layers unchanged. They are
  stated one by one, for the parts of the layers that they change, in `Layers/Moves.lean`, and all
  together for every layer in `Layers/Inside.lean` (`HybridLayer.Inside`, `HybridLayer.Inside.out_eq`).
  For almost all weights of a layer these maps lead to weights with the fixed entries
  (`HybridLayer.generically_exists_reduced` in `Layers/Reduced.lean`). The number of these entries is
  that of the layer symmetries (`HybridLayer.count_entries`).
- **Appendix C, the reductions that reach the bound:** for almost all weights of a residual or a skipless
  network the maps of the paper together (`HybridNamed`, `HybridSkiplessNamed` in `MainMaps.lean`) lead to
  weights with the same function and with all fixed entries
  (`ae_exists_reduced_hybrid`, `ae_exists_reduced_hybrid_skipless`). The number of these entries and the
  functional dimension add up to the number of parameters (`funDim_add_count_hybrid`,
  `funDim_add_count_hybrid_skipless`).
- **Section 6** (`Consequences.lean`): no reduction that keeps the function fixes more entries, and a
  model with fewer parameters than the functional dimension computes the function of the network only for
  a set of weights of measure zero. The networks and their layers are analytic, so the theorems of
  `HyperLatent` for any analytic family apply.
- **Local identifiability** (Section 6 and Appendix C, `MainIdentifiable.lean`): for almost all weights
  `θ` of a residual or a skipless network, the weights near `θ` with the function of `θ` are exactly the
  images of `θ` under the maps of the paper (`ae_identifiable_hybrid`, `ae_identifiable_hybrid_skipless`):
  maps inside the layers, and changes of basis of the hidden states.
- **Lemma 6** (Free numbers), parts (a) and (b), as in the paper (`General/FreeNumbers.lean`):
  `freeNumbers`, `finrank_iInf_ker_le_of_freeNumbers`. The sets `I` and `𝒱` need not be open there. The
  same file has a form for fixed weights and inputs that grow along a ray,
  `eq_zero_of_freeNumbers_ray`, which is not in the paper.
- **Lemma 7** (One layer), for all linear attention layers and softmax attention with an output gate
  (`HybridLayer.oneLayer` in `MainOneLayer.lean`). Only the numbers of the output gates are free, and the
  memory keeps its true numbers. The proof needs no large weights: it compares the outputs of the layer
  for almost all inputs and numbers, and then uses the work on the memories below.
- **Lemma 8** (Gains): `gains` for all gains that satisfy two explicit conditions, and `ae_gains`, which
  says that almost all gains do (`Layers/Gains.lean`).
- **The numbers of Table 2** and those in the text of Section 6 (`Numbers.lean`).
- **Theorem 3 for abstract layers** (`General/Isolated.lean`): if every layer has at least `sym ℓ`
  symmetries (`LayerSpec.HasSymmetries`, from `HyperLatent`) and the property `Isolated` below, the
  functional dimension of the residual network is `Params - d² - ∑ sym ℓ`, or with `d (d - 1)/2`, at
  almost all weights (`ae_funDimOf_residualFam_of_isolated`).
- **Theorem 4 for abstract layers** (`Networks/Skipless.lean`): if every layer has at least `sym ℓ`
  symmetries and the property `Chained` below, the functional dimension of the skipless network is
  `Params - (L + 1) d² - ∑ sym ℓ`, or with `d (d - 1)/2` (`ae_funDimOf_skiplessFam_of_chained`).
- **The memories of all layers of the paper,** the part of Lemma 7 that Theorem 3 needs: each one is
  analytic, its symmetries have at least the dimension that Proposition 2 counts at generic weights, and
  at some weights they have no larger one.
  - Gated DeltaNet and Kimi Delta Attention: `deltaCore_fixed`, `deltaCore_normRigid`
    (`Layers/Delta.lean`).
  - Mamba-2: `mamba2Core_fixed`, `mamba2Core_rigid` (`Layers/Mamba2.lean`).
  - Mamba-3: `mamba3Core_symmetric`, `mamba3Core_fixed` (`Layers/Mamba3Symmetries.lean`),
    `mamba3Core_rigid`, `mamba3Core_normRigid` (`Layers/Mamba3.lean`).
  - Softmax attention with an output gate: `softmaxCore_symmetric`, `softmaxCore_rigid`
    (`Layers/Softmax.lean`). The proof is shorter than in the paper: it needs no free numbers, only
    inputs with all rows equal and inputs in which one row differs from the others.
- **The output gates and forget gates of all models** (`Layers/Modules.lean`): the symmetries of a matrix
  `W_G` and of the forget gates of Gated DeltaNet have the dimension `0`, those of a product of rank `r`
  the dimension `r²` of the maps (iii) of Proposition 2, and Kimi K3 has one more for every head.
- **The output normalizations with gains** (`Layers/OutputNorm.lean`): `Core.normed_symmetric`,
  `Core.normed_rigid`.
- **The step "The output gates" of Lemma 7** for the layers with `f_t = g_t ⊙ p_t`
  (`Layers/OutputGates.lean`: `gated_hasSymmetries`, `gated_isolated`) and for Mamba-2, whose
  normalization comes after the gate (`Layers/OutputNorm.lean`: `gatedNorm_hasSymmetries`,
  `gatedNorm_isolated`): a layer has the symmetries of its parts, and if the parts have no others, the
  layer is `Isolated`.
- The MLP layers of `HyperLatent` are `Isolated` (`isolated_of_freeForm`), and so is softmax attention
  without an output gate (`Layers/Attention.lean`). The theorem of `HyperLatent` on attention asks for
  `d ≤ H d_h`, but the scope here has only `d_h ≤ d`. So we apply it to a layer with `d` more heads, and a
  part of an isolated layer is isolated (`isolated_of_sum` in `General/Sum.lean`).

- **The step of the proof of Theorem 4 for the new layers** (`Layers/GatedChained.lean`), from Lemma 7
  with a motion of the input: `Layers/GatedStep.lean` has the statements (G1) and (G2) with free numbers,
  `Layers/GatedForm.lean` carries them to the true numbers at large weights, and
  `Layers/GoodWeights.lean` shows that one choice of the weights has all properties that the step needs.
  `Layers/Varies.lean` has what it needs of the memories: every channel depends on earlier tokens, the
  numbers of a token depend only on earlier rows, and they see all motions of the row of their token.
- The softmax and MLP layers of the companion paper are `Chained` (`Layers/ChainedOld.lean`).
- **Proposition 9 and Theorem 10** (`MainWords.lean`): a softmax at the end costs `d` more parameters in
  Theorems 3 and 4 (`funDim_hybrid_softmax`, `funDim_skipless_softmax`), and for a large vocabulary the
  functional dimension on one-hot inputs is the value of Theorem 3 (`funDimWords_hybrid`). The softmax is
  treated in `HyperLatent` for any network that ends with the readout (`ae_funDimOf_softmaxFam`).

## The proof of Theorem 3 (a shorter way than in the paper)

The upper bound and the step "Small writes, the ends" are already proved in `HyperLatent` for layers of
any kind (`ae_funDimOf_residualFam_le`, `tendsto_fderiv_denseFam`, `finrank_ends_le`). What is left is
one property for every layer, which can be proved layer by layer:

> **Isolated.** For every family of linear maps `R(h)` on a space `U`, analytic in the hidden state `h`,
> there are weights `q` of the layer such that the solutions `(η, u)` of
> `D_q 𝓛(χ(h))[η] + R(h) u = 0` for all `h` form a space of dimension at most
> `layer symmetries + dim {u | R(h) u = 0 for all h}`.

`R` stands for all other layers and for the matrix `Ξ` of equation (12). An induction over the layers
gives the lower bound of Theorem 3. For the softmax and MLP layers of the companion paper
the property follows from their `FreeForm`.

For a new layer the output is `f_j = g_j p_j`, with the output gate `g_j` and a factor `p_j` that the
memory computes. The proof splits in two.

1. *The output gates.* Only the weights of the output gates grow. Their sigmoids become free numbers,
   which separates the layer from `R` and leaves `ṗ_j = ϑ_j p_j` with constants `ϑ_j`, and gates that do
   not move.
2. *The memory, at fixed weights.* Here one direction is given and the equation holds for all inputs, so
   the inputs can grow instead of the weights, and we are free to choose the weights. All columns that
   act on the input are multiples of a few unit vectors, by numbers that are linearly independent over
   the rational numbers, the taps are `κ = (1, 0, …, 0)`, and the biases are zero. Then inputs with one
   or two rows that are not zero suffice. In Mamba-3 the inputs grow along a vector orthogonal to the
   columns `w^θ`, so that the angles of the rotation stay as they are.

## The proof of Theorem 4

The induction of the paper runs over the layers of one fixed kind of network. Here one property of a
single layer takes its place, so that layers can follow each other in any order:

> **Chained.** For every later part `r` of a network, with an analytic output `B(y)` whose derivative is
> injective for some `y`, and with motions `R(y) u` along its own weights, there are weights `q` of the
> layer such that (G1) the derivative of `h ↦ B(𝓛_q(χ(h)))` is injective for some `h`, and (G2) the space
> of the pairs of equation (13) grows by at most `dim 𝔤 + layer symmetries` when the layer is put before
> `r`.

(G2) for a new layer follows the proof of Lemma 7. The first two steps, "The output gates" and "The
change of basis", are proved with the numbers of the gates as the only free numbers. They leave a pair
of equation (8) for the memory, which is the equation of Theorem 3, so the work on the memories is used
again without a change. For (G1) the paper lets the gates stand still. In Lean this is done for Kimi
Linear, whose gates have a small rank, and for Mamba-2. For the other layers the gates have at least `d`
columns, and then one large number at all gates is enough.

## The proof of Theorem 10

The proof is that of the paper. One property of the first layer stands in the middle:

> **ReadsWords.** For every generic property of the weights there are weights `q` of the layer with this
> property and a row `y` such that the following holds for every later part `r` of a network, if the
> derivative of its output is injective at the state with all rows equal to `y`. For every vocabulary
> that is large enough there are a table and weights of the layer at which the directions that are flat
> on all sequences of words form a space of at most the dimension of the pairs of equation (13) at `q`.

`Words/Network.lean` derives Theorem 10 from this property and from what Theorem 3 uses of the layers.
The steps "The bounds" and "The readout" are in `Words/Readout.lean`, "From words to functions" in
`Words/Finite.lean`, "Words with free numbers" in `Words/SkipMap.lean`, and the steps from "Closed gates"
to "The count" in `Words/Motion.lean` and `Words/Affine.lean`. `Words/WordStep.lean` puts them together,
and `Words/FirstLayer.lean` shows that one choice of the weights has all properties that the proof needs.
There are three differences from the paper.

1. *One open gate.* The paper compares the powers of the number `ς` of the gate in equation (16). In Lean
   the gated number `f` takes the place of `ς`, and the equation is compared at two states with the same
   word at token `t` and with different numbers `P_k`. So `δ(e, ς)` need not be analytic in `ς`.
2. *The constant `c`* for Kimi Linear. The paper looks at the word vectors `e` with `χ(e) w = 0`, and Lean
   at small word vectors (`Words/Memories.lean` explains it).
3. *The readout.* The count for `d` and for `d + 1` outputs gives the count for every larger number of
   outputs.

## Hypotheses

- `β_t > 0` in Proposition 1, and values of width at least 1.
- Tokens are `Fin n` with `n ≥ max(c, 2)`, and `n ≥ 3` for softmax attention with rotary embeddings.
  There are `c ≥ 1` taps, `d ≥ 2`, and the queries, keys and values of the linear attention layers have
  at least the width 1. `HybridLayer.InScope` has all conditions, layer by layer.
- Every normalization has its own `ε > 0`.

## The proof of the reductions

`Networks/Maps.lean` collects the maps of a layer: those inside the layer, which act on the columns of the
matrices that read, and the changes of basis of the hidden states, which act on their rows. The two
commute. The property `LayerMaps.Reducible` (`Networks/Reduced.lean`) says: for almost all weights, and
also after the changes of basis that the reduction of the layers before makes, the maps inside the layer
give the entries of the layer their fixed values. They multiply the write from the left by a known matrix
that depends analytically on the weights, and by a factor that is lower triangular with a nonzero
diagonal. The known matrix is the identity for all kinds of layers but softmax attention without an output
gate. The factors matter without skips, where the first `d` rows of the write are fixed as well.
`General/Reducible.lean` puts the reductions of the parts of the weights together
(`Layers/ReducedParts.lean`), and `Layers/Reduced.lean` has the twelve kinds of layers.

## The proof of local identifiability

A theorem of `HyperLatent` for any analytic family (`exists_mem_orbit_of_fam_eq`) reduces it to one
question: do the maps near the identity give a surface of weights whose dimension is the number of
redundant parameters? `General/Surface.lean` answers it without derivatives: the parameters of the maps
can be read off linearly from the new weights, for example a factor of a column as a quotient of two
entries. For a skipless network one more step is needed. If a change of basis of the output of a layer
moves only its write, then the output of the layer does not change, and the outputs of a layer span the
space of the hidden states.

## Concerns

- All definitions and statements have been compared with the paper by readers who did not write them, in
  five readings: the layers, Theorems 3 and 4, Corollary 5, Proposition 1 and Lemmas 6 and 8; then
  Proposition 2, Appendix C, Section 6, Table 2 and local identifiability; then the reductions again,
  after they were made stronger, with Tables 2 and 3 and Section 6; then Proposition 9 and Theorem 10;
  then Lemma 7. Two differences were found and repaired. Gated softmax attention had the same constants
  `ε` for all heads in Lean. The paper did not say that the bound of Theorem 10 also depends on the
  normalizations. Where the form of a statement differs, [`STATEMENTS.md`](STATEMENTS.md) says how.
- The proofs of Theorems 3, 4 and 10 do not use Lemma 7. They use the properties `Isolated`, `Chained`
  and `ReadsWords`, which say what each theorem needs of a layer.
