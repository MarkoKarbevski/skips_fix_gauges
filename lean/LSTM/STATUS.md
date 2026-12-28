# Status of the formalization

Paper: "LSTM Cells Fix the Basis of the Hidden States" (`paper docs/in_progress/lstm_abstract`). Numbers of
statements and equations are those of the draft of 28 December 2026. This file says what is proved, how
the proofs differ from those of the paper, and what is left. It is updated with every commit.
[`STATEMENTS.md`](STATEMENTS.md) puts every statement of the paper beside its Lean statement.

No file of the library has a `sorry`, and no declaration uses an axiom besides the three standard ones
of Lean (`checks/Axioms.lean`). A second reader who did not write the statements has compared them with
the paper, except for Proposition 8 (b).

## Proved in Lean

- **Theorem 1, Corollary 2 and Proposition 3** (`Main.lean`), at any depth, with all layers and any of the
  three kinds of skips in every layer.
- **Proposition 4** (`Mlstm.lean`): the maps, the dimension of the space of their directions, and the bound
  for the functional dimension of the layer.
- **Theorem 5,** and **Proposition 8,** parts (a) and (c) in `MainWords.lean` and parts (b) and (c) in
  `MainWordsSkip.lean`.
- **Lemma 6** is in `LinearHybrid`, and **Lemma 7** is proved for `a = 0`, cell by cell
  (`Cells/Lstm.lean`, `Cells/Slstm.lean`, `Cells/Gru.lean`).
- **Appendix D,** the steps of the exact reductions, which fix as many entries as the theorems call
  redundant (`Reductions.lean`).
- **Section 6,** that no lossless reduction goes further (`Consequences.lean`), and local identifiability
  (`Identifiable.lean`).
- **The numbers of Table 2,** except for AWD-LSTM (`Numbers.lean`).

## In work

- Proposition 9, tied weights.
- Lemma 7 with its formulas and with a row `a`, for all three kinds of cells.
- The reductions of Appendix D at the first layer and at the readout.
- The comparison of the statement of Proposition 8 (b) with the paper by a second reader.

## The proof of Theorem 1

The proof is that of Appendix B, arranged so that every layer is treated by itself. Two properties of one
layer take the place of the induction over the layers of a fixed network, so that layers of all kinds can
follow each other in any order.

> **HasSymmetries.** The layer is analytic and causal, it has `sym` flat directions at generic weights (the
> biases `b_i` of sLSTM cells), and its weights can undo the changes of basis that it lets through.
>
> **Passes.** For every later part `r` of a network, with an analytic output `B(y)` whose derivative is
> injective for some `y`, and with motions `R(y) u` along its own weights, there are weights of the layer
> such that (G1) passes to the hidden state before the layer, and (G2) in two forms: the dimension of the
> space of the pairs `(Z, η)`, and that of the space of the directions `η` with `Z = 0`.

The two dimensions of the second property are what is needed to count segments: a plain layer passes on
only the directions with `Z' = 0`, and an identity skip forces `Z = Z'`. `General/Links.lean` has the
recursion for the number of free segments, and `General/Tail.lean` the induction.

`Cells/Form.lean` proves the second property for a layer from a statement on its cells alone, which is
Lemma 7 for the cells (`CellForm.rigid`), and from Lemma 6. The three files on the cells prove this
statement. They follow Appendix B.3 with shorter computations.

1. *Values in the place of functions.* Where the paper compares the coefficients of a number and of its
   inverse, Lean compares the values `1`, `-1` and `2` of the number.
2. *LSTM cells.* The change of basis is read off the second token, for all gates at once.
3. *sLSTM cells, second token.* With `f_2 = 0` the second token behaves like a first one. Then `f_2 = 1` and
   `f_2 = 2`, with `z_2 = 0`, give the motions of the arguments of the other two gates.

## The proof of Theorem 5

The proof is that of Appendix C. One property of the first layer stands in the middle.

> **ReadsWords.** The layer can absorb an affine change of all word vectors. And all values of `h_1` lie in
> a compact set such that for every later part `r` of a network whose derivative is injective there, and
> for every vocabulary that is large enough, there are a table and weights of the layer at which the
> directions that are flat on all sequences of two words form a space of at most the dimension `d² + d`,
> plus that of the pairs `(Z', η')` of `r`, or of the `η'` with `(0, η')` for a plain layer.

`Words/Network.lean` derives Theorem 5 from this property and from what Theorem 1 uses of the later layers.
`Words/FirstLayer.lean` proves the property for an LSTM layer without a skip, following Appendix C.2. Three
points are simpler than in the paper.

1. *Step 3.* That the motion `X_k(s)` of the content is a multiple of `s` is not needed. The rule
   `X_k(s) + X_k(t) = X_k(s + t)` is enough, so no analytic functions of the content occur.
2. *Steps 4 to 6* use only words whose forget gates are `0`, `1` or `2`, and output gates `1` or, at one cell,
   `1/2`, in the place of independent functions.
3. *Visible words.* For every content `x` some values of the input gates make a word visible, by an explicit
   choice.
