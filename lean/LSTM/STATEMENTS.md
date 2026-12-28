# Statements: the paper beside the Lean code

The paper is "LSTM Cells Fix the Basis of the Hidden States" (`paper docs/in_progress/lstm_abstract`), with
the numbers of the draft of 28 December 2026. All files are in the folder `LSTM/`, and all names are in
the namespace `LSTM`, unless the table says otherwise. "Proved" in this file means: `lake build LSTM`
passes with no `sorry`, and the check of the axioms (`checks/Axioms.lean`) shows only the three standard
axioms of Lean. All statements below have been compared with the paper by a second reader who did not
write them, except for Proposition 8 (b).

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
| **Lemma 7** (One layer), for `a = 0` | for the cells `exists_lstm_form`, `exists_slstm_form`, `exists_gru_form`, in the form of the field `CellForm.rigid`; for the layer with its skip the step `cellBlock_passes` | `Cells/Lstm.lean`, `Cells/Slstm.lean`, `Cells/Gru.lean`; `Cells/Form.lean` |
| **Proposition 8** (a) and (c) | `exists_funDimWords`; for any layers if the first one has the property `Block.ReadsWords` `exists_ae_funDimWords_wordRead` | `MainWords.lean`; `Words/Network.lean` |
| **Proposition 8** (b) and (c) | `exists_funDimWords_skip`; for any layers if the first one has the property `Block.ReadsWordsSkip` `exists_ae_funDimWords_wordRead_skip` | `MainWordsSkip.lean`; `Words/SkipNetwork.lean` |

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
| (G1) and (G2) | `LinearHybrid.Rest.Regular`; `LinearHybrid.Rest.pairs`, `Block.Passes` | `LinearHybrid/General/Chained.lean`; `General/Blocks.lean` |

## Section 6 and Appendix D

| Paper | Lean | File |
|---|---|---|
| the reductions with the maps (3) and the biases `b_i` | `ae_exists_reduced` | `Reductions.lean` |
| "Together the steps fix `F dim 𝔤 + n_s` entries, as many as Theorem 1 and Proposition 3 call redundant" | the entries `reducedEntries`; their number `count_reducedEntries`; they are independent `distinct_reducedEntries`; with the functional dimension they add up to all parameters `funDim_add_count_reduced` | `Reductions.lean` |
| no reduction that keeps the function can fix more entries | `no_further_reduction` | `Consequences.lean` |
| a model with fewer parameters than the functional dimension computes the function of the network only for a set of weights of measure zero | `no_smaller_model` | `Consequences.lean` |
| at almost all weights, nearby weights with the same function differ only by the changes of basis (3) and by the biases `b_i` of sLSTM layers | `ae_identifiable` | `Identifiable.lean` |
| in a plain network with identity skips no other weights nearby have the same function | `ae_isolated_plain` | `Identifiable.lean` |
| Table 2, from the sizes that the papers state; the number of all parameters of xLSTM 7B is the published one | `table2_medium`, `table2_large`, `table2_big`, `table2_xlstm`; the last sentence of Section 5 `softmax_same_width` | `Numbers.lean` |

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

In another form:

- **All counts.** The number of redundant parameters stands beside the functional dimension, and the two
  add up to the number of parameters.
- **Proposition 4.** The three maps are stated for all heads and channels at once. The count says that at
  almost all weights the velocities of the curves of weights that these maps give form a space of the
  dimension `H (d_k² + d + d_v)`, and that the outputs stay the same along these curves, for every input.
  It needs `d_v ≥ 1`. Where the maximum in equation (6) makes the output not differentiable, the Jacobian
  in Lean is zero. The input gates are exponential functions, the forget gates sigmoids, both with biases
  and with the soft cap, and the output gates sigmoids without biases, as in xLSTM 7B. The normalization
  can have any real constant.
- **Theorem 5.** The embedding of the words is a table, and the readout is a matrix with one more row for
  the bias.
- **Lemma 7** is a property of the cells. It says that some weights, numbers and maps of directions have
  it, and the formulas for `Ẇ_g`, `ḃ_g` and `Ṙ_g` and the matrix `Z'` stand in the definitions and in the
  proofs. Only its case `a = 0` is stated, which Theorem 1, Proposition 3 and Theorem 5 use.
- **Table 2** evaluates the formulas of Theorem 5 and Proposition 4 at the sizes of the models. Neither
  the paper nor Lean has an explicit number of words from which on Theorem 5 holds.
- **Under pre-RMSNorm** the triangular matrices of Appendix D are lower triangular, and only their zeros
  count as fixed entries.

Not stated in Lean:

- Proposition 9, tied weights.
- The reductions of Appendix D at the first layer and at the readout.
- What Appendix E says on other widths and a second projection, whose counts are measured and not proved
  in the paper either, the row of AWD-LSTM in Table 2, and the numerical checks of Appendix F.
