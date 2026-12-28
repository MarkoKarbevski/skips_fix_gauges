# LSTM: recurrent networks

A formalization, in Lean 4 with Mathlib, of "LSTM Cells Fix the Basis of the Hidden States"
(`paper docs/in_progress/lstm_abstract`). [`STATEMENTS.md`](STATEMENTS.md) puts every statement of the
paper beside its Lean statement, and [`STATUS.md`](STATUS.md) says what is proved, how the proofs differ
from those of the paper, and what is left.

This is a library of its own beside `SkipsLean`, `HyperLatent` and `LinearHybrid`. Its files are
`LSTM.lean` and the folder `LSTM/`, its namespace is `LSTM`, and it has its own entry in `lakefile.toml`.
It imports the other three libraries; none of them imports it, and no file of theirs was changed for it.
Build it with `lake build LSTM`, and then check the axioms of all its declarations with
`lake env lean LSTM/checks/Axioms.lean`.

## Files

- `Main.lean`: **Theorem 1,** the functional dimension of LSTM networks, **Corollary 2,** what the skips
  add, and **Proposition 3,** other recurrent layers.
- `Mlstm.lean`: **Proposition 4,** the symmetries of an mLSTM layer.
- `MainWords.lean`: **Theorem 5,** language models, and parts (a) and (c) of **Proposition 8**.
- `MainWordsSkip.lean`: parts (b) and (c) of **Proposition 8,** a skip at the first layer.
- `MainTied.lean`: **Proposition 9,** tied weights.
- `OneLayer.lean`: **Lemma 7,** one layer with independent numbers.
- `Maps.lean`: the maps (3) and the changes of the biases `b_i`, for a whole network, and that they keep
  its function.
- `Reductions.lean`: **Appendix D,** the exact reductions with these maps.
- `ReductionsWords.lean`: **Appendix D,** the reductions at the first layer and at the readout, and those of
  a language model.
- `Consequences.lean`, `ConsequencesWords.lean`: **Section 6,** no lossless reduction goes further, for the
  networks of Theorem 1 and Proposition 3 and for language models.
- `Identifiable.lean`: **Section 6,** local identifiability.
- `Numbers.lean`: the numbers of Table 2 for Medium, Large and BIG LSTM and for xLSTM 7B.
- `Layers.lean`: the layers, the three kinds of skips, the networks and their numbers of parameters.
- `Cells/Defs.lean`: LSTM, sLSTM and GRU cells, equations (1), (4) and (5), and a layer with its
  normalization and its skip.
- `General/Slots.lean`: places in a layer that hold a trained matrix or a fixed one.
- `General/Links.lean`: segments of hidden states, and the number of the free ones.
- `General/Blocks.lean`: the two properties of a layer from which Theorem 1 follows.
- `General/Tail.lean`, `General/Network.lean`: Theorem 1 for any layers with these properties.
- `Cells/Form.lean`: the step from Lemma 7 for the cells to these properties of the layer.
- `Cells/Lstm.lean`, `Cells/Slstm.lean`, `Cells/Gru.lean`: the three kinds of cells: their symmetries, and
  Lemma 7 for them.
- `Cells/Regular.lean`: layers whose derivative in the hidden state is injective everywhere.
- `Cells/Shifts.lean`: every layer lets a common shift of all tokens through, up to its skip.
- `Words/Defs.lean`: networks that read words, readouts with a bias, and the property of the first layer
  that Theorem 5 needs.
- `Words/Readout.lean`, `Words/Regular.lean`, `Words/Network.lean`: Theorem 5 for any layers, if the first
  one has this property.
- `Words/FirstLayer.lean`: an LSTM layer without a skip has this property.
- `Words/SkipDefs.lean`, `Words/SkipLayer.lean`, `Words/SkipNetwork.lean`: the same for a first layer with
  a skip.
- `Words/Tied.lean`: Proposition 9 for any layers, if the first one has one of these properties.
