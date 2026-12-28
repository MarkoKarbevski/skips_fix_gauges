# Statements: the paper beside the Lean code

The paper is "LSTM Cells Fix the Basis of the Hidden States" (`paper docs/in_progress/lstm_abstract`), with
the numbers of the draft of 28 December 2026. All files are in the folder `LSTM/`, and all names are in
the namespace `LSTM`, unless the table says otherwise. "Proved" in this file means: `lake build LSTM`
passes with no `sorry`, and the check of the axioms (`checks/Axioms.lean`) shows only the three standard
axioms of Lean. All statements below have been compared with the paper by a second reader who did not
write them.

"For almost all weights" is `∀ᵐ θ ∂μ`, for any additive Haar measure `μ` on the space of all weights.
For the weights of one layer it is sometimes `Generically`: the statement holds where some analytic
function that is not zero everywhere does not vanish, and so at almost all weights
(`HyperLatent.Generically.ae`). The functional dimension is `Skips.funDimOf`, the largest rank of the
Jacobian of the outputs over all finite batches of inputs, and for networks that read words
`LinearHybrid.funDimWords`, the rank on the batch of all sequences of words.

## The numbered statements

| Paper | Lean | File |
|---|---|---|
| **Theorem 1** | `funDim_lstm_none`, `funDim_lstm_rms` | `Main.lean` |
| Theorem 1, for any layers with the properties `Block.HasSymmetries` and `Block.Passes` | `ae_funDimOf_chainFam` | `General/Network.lean` |
| **Corollary 2** | `funDim_identity_eq_plain`, `funDim_identity_eq_projected` | `Main.lean` |
| **Proposition 3** | `funDim_recurrent_none`, `funDim_recurrent_rms`; both cases in one statement `funDim_recurrent` | `Main.lean` |
| **Proposition 4,** the maps (i), (ii) and (iii) | `mlstm_changeKeys`, `mlstm_shiftValues`, `mlstm_scaleGains` | `Mlstm.lean` |
| Proposition 4, the count | `generically_mlstm_symmetries`; for the functional dimension of the layer `ae_funDimOf_mlstm_le` | `Mlstm.lean` |
| **Theorem 5** | `funDimWords_languageModel_none`, `funDimWords_languageModel_rms` | `MainWords.lean` |
| **Lemma 6** (Independent numbers) | (a) `LinearHybrid.freeNumbers`; (b) `LinearHybrid.finrank_iInf_ker_le_of_freeNumbers` | `LinearHybrid/General/FreeNumbers.lean` |
| **Lemma 7** (One layer) | the statement `FreeCells.OneLayer`; for the three kinds of layers `lstm_oneLayer`, `gru_oneLayer`, `slstm_oneLayer`; the last sentence `oneLayer_next` | `OneLayer.lean` |
| Lemma 7 in the form that Theorem 1 and Proposition 3 use | for the cells `exists_lstm_form`, `exists_slstm_form`, `exists_gru_form`, the field `CellForm.rigid`; for the layer with its skip the step `cellBlock_passes` | `Cells/Lstm.lean`, `Cells/Slstm.lean`, `Cells/Gru.lean`; `Cells/Form.lean` |
| **Proposition 8** (a) and (c) | `exists_funDimWords`; for any layers if the first one has the property `Block.ReadsWords` `exists_ae_funDimWords_wordRead` | `MainWords.lean`; `Words/Network.lean` |
| **Proposition 8** (b) and (c) | `exists_funDimWords_skip`; for any layers if the first one has the property `Block.ReadsWordsSkip` `exists_ae_funDimWords_wordRead_skip` | `MainWordsSkip.lean`; `Words/SkipNetwork.lean` |
| **Proposition 9** (Tied weights) | the table `exists_funDimWords_tied_table`; the counts for other layers `exists_funDimWords_tied` if the first layer has no skip, and `exists_funDimWords_tied_identity` if all layers have identity skips | `MainTied.lean`; for any layers with the properties above `Words/Tied.lean` |

## Definitions and equations

| Paper | Lean | File |
|---|---|---|
| (1) LSTM cells, with the peephole weights of Appendix A | `lstmStep`, `lstmStates`, `lstm` | `Cells/Defs.lean` |
| (4) GRU cells; (5) sLSTM cells | `gruStep`, `gruStates`, `gru`; `slstmStep`, `slstmStates`, `slstm` | `Cells/Defs.lean` |
| the layers of Theorem 1 and Proposition 3, plain and projected; the three kinds of skips | `Layer`, `Layer.IsPlain`, `Layer.IsLstm`; `Skip` | `Layers.lean`; `Main.lean` |
| a layer with its normalization and its skip, `h ↦ h A + 𝓛(χ(h))` | `cellBlock`, `Layer.block` | `Cells/Defs.lean`; `Layers.lean` |
| (2) the network | `network` | `Layers.lean` |
| `Params` | `numParams`, `finrank_weights`; with words `numWordParams`, `finrank_wordWeights` | `Layers.lean`, `Main.lean`; `MainWords.lean` |
| scope of Appendix A: a projected layer has at least `d` cells | `Layer.InScope` | `Layers.lean` |
| *segments*, *free* segments and their number `F` | `SameSegment`, `StartsSegment`, `FreeFrom`, `freeSegments`; for a network `numFree` | `General/Links.lean`; `Layers.lean` |
| the first two rows of Table 1: the values of `F` | `freeSegments_of_plain`, `freeSegments_of_projected`, `freeSegments_of_tied_plain`, `freeSegments_of_tied_projected` | `General/Links.lean` |
| (3) the changes of basis, with the changes of the biases `b_i`; they keep the function | `Named`, for one layer `Layer.Change`; `Named.network_eq` | `Maps.lean` |
| (6) the mLSTM layer of xLSTM 7B | `mlstm`; its number of parameters `finrank_mlstmWts` | `Mlstm.lean` |
| networks that read words; the readout with a bias; the softmax | `wordNetwork`; `ReadParams`, `readFam`; `languageModel` | `MainWords.lean`; `Words/Defs.lean` |
| tied weights | `tie`, `tiedFam`; `TiedWeights`, `tiedModel`, `numTiedParams` | `Words/Tied.lean`; `MainTied.lean` |
| (9), (10) and (12), a layer with independent numbers and its motion | `FreeCells`, for the three kinds of cells `freeLstm`, `freeGru`, `freeSlstm`; `FreeCells.layerOut`, `FreeCells.layerMove`. At the true numbers they are the outputs of the cells and their derivative: `freeLstm_extends`, `freeGru_extends`, `freeSlstm_extends` | `OneLayer.lean` |
| (G1) and (G2) | `LinearHybrid.Rest.Regular`; `LinearHybrid.Rest.pairs`, `Block.Passes` | `LinearHybrid/General/Chained.lean`; `General/Blocks.lean` |

## Section 6 and Appendix D

| Paper | Lean | File |
|---|---|---|
| the reductions with the maps (3) and the biases `b_i` | `ae_exists_reduced` | `Reductions.lean` |
| "Together the steps fix `F dim 𝔤 + n_s` entries, as many as Theorem 1 and Proposition 3 call redundant" | the entries `reducedEntries`; their number `count_reducedEntries`; they are independent `distinct_reducedEntries`; with the functional dimension they add up to all parameters `funDim_add_count_reduced` | `Reductions.lean` |
| the first layer: "`G_0 = W'` turns these columns into the identity"; under pre-RMSNorm they become triangular (Section 6) | `exists_content_eq_one`; `exists_content_triangular` | `ReductionsWords.lean` |
| the first layer of a network that reads words: `W' = I` and `b' = 0`, and under pre-RMSNorm `W' = τ I` and `b' = 0` | `exists_content_words_none`, `exists_content_words_rms` | `ReductionsWords.lean` |
| the readout in front of a softmax | `languageModel_subtract` | `ReductionsWords.lean` |
| "In a language model without normalization, the steps […] together fix as many entries as Theorem 5 calls redundant" | the entries `languageModelEntries`, with their values `fixed_languageModelEntries`; the reduction `ae_exists_reduced_languageModel`; their number `count_languageModelEntries`; they are independent `distinct_languageModelEntries`; with the functional dimension they add up to all parameters `exists_funDimWords_add_count` | `ReductionsWords.lean` |
| no reduction that keeps the function can fix more entries | `no_further_reduction`; for language models `no_further_reduction_words` | `Consequences.lean`; `ConsequencesWords.lean` |
| a model with fewer parameters than the functional dimension computes the function of the network only for a set of weights of measure zero | `no_smaller_model`; for language models `no_smaller_model_words` | `Consequences.lean`; `ConsequencesWords.lean` |
| at almost all weights, nearby weights with the same function differ only by the changes of basis (3) and by the biases `b_i` of sLSTM layers | `ae_identifiable` | `Identifiable.lean` |
| in a plain network with identity skips no other weights nearby have the same function | `ae_isolated_plain` | `Identifiable.lean` |
| Table 2, the first three rows and xLSTM 7B, from the sizes that the papers state; the number of all parameters of xLSTM 7B is the published one | `table2_medium`, `table2_large`, `table2_big`, `table2_xlstm`; the last sentence of Section 5 `softmax_same_width` | `Numbers.lean` |
| "For every vocabulary of more than `d` words the formula is a lower bound for the number of redundant parameters" (Appendix F), for any layers behind a first layer without a skip, and without the softmax | `ae_funDimWords_wordRead_le` | `Words/Network.lean` |

## Where the Lean statements differ from the paper

More general:

- Every normalization has its own constant `ε > 0`, one for every hidden state.
- In Corollary 2 the layers may be any layers of Proposition 3, all plain or all projected. If they are
  plain, there is at least one.
- Theorem 5 and Proposition 8 have one bound `n₀` on the vocabulary for all numbers of outputs, with and
  without a bias in the readout and a softmax at the end.
- A smaller model (Section 6) may have any set of parameters in a space of smaller dimension, and its
  outputs are locally Lipschitz for each input separately.
- The reductions of Appendix D need neither `T ≥ 2` nor positive constants `ε`.
- In Lemma 6 the sets `I` and `𝒱` need not be open.
- In Lemma 7 the skip and the motions `Ȧ` and `Ṗ` can be any matrices, and the matrix through which a cell
  reads back need not be the identity or `P`.
- In the readout in front of a softmax any column can be subtracted, and the first layer of Appendix D can
  be of any kind.

In another form:

- **All counts.** The number of redundant parameters stands beside the functional dimension, and the two
  add up to the number of parameters.
- **Proposition 4.** The three maps are stated for all heads and channels at once. The count says that at
  almost all weights the velocities of the curves of weights that these maps give form a space of the
  dimension `H (d_k² + d + d_v)`, and that the outputs stay the same along these curves, for every input.
  It needs `d_v ≥ 1`. Where the maximum in equation (6) makes the output not differentiable, the Jacobian
  in Lean is zero. The normalization can have any real constant.
- **Theorem 5.** The embedding of the words is a table, and the readout is a matrix with one more row for
  the bias.
- **Lemma 7.** That `y` determines `ẏ` is written with a function `g`: `ẏ = g(y)` for almost all hidden
  states and numbers. "Almost all other weights" stands for these conditions: the matrices `W_g` and `P`
  have rank `d`, `P` has no zero row, the rows that are read back fill their space, and in a GRU layer
  `R_z` has no zero row. In the form that the proofs of the theorems use, the lemma is a property of the
  cells, for `a = 0`.
- **Proposition 9** is stated as counts: the table, and the numbers for any layers of Proposition 8, either
  with a first layer without a skip and any skips behind it, or with identity skips at all layers and a bias
  in the readout.
- **Table 2:** its first three rows and the row of xLSTM 7B evaluate the formulas of Theorem 5 and
  Proposition 4. Neither the paper nor Lean has an explicit number of words from which on Theorem 5
  holds. The comparison with a softmax attention layer in Section 5 is arithmetic only.
- **Under pre-RMSNorm** the first `d` rows of `E` and of the matrices `P_ℓ` become lower triangular, and only
  their zeros count as fixed entries. The matrix `W'` of the first layer becomes upper triangular.
- **Section 6.** Local identifiability is stated for the networks of Theorem 1 and Proposition 3. For
  language models the function is the output on all sequences of words.

Not stated in Lean:

- The first sentence of Proposition 9, that the flat directions are those of Proposition 8 with `Ḋ = Ėᵀ`.
  Lean has the counts that follow from it in the cases above.
- That the reduction under pre-RMSNorm for networks that read words "fixes one entry less".
- What Appendix E says on other widths and a second projection, whose counts are measured and not proved
  in the paper either, and the numerical checks of Appendix F.
- The rows of GNMT, AWD-LSTM, ELMo and the speech recognizer in Table 2. They count symmetries of networks
  with other widths or with parts that this library does not have.
