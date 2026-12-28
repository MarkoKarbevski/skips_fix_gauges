# Status of the formalization

Paper: "LSTM Cells Fix the Basis of the Hidden States" (`paper docs/in_progress/lstm_abstract`). Numbers of
statements and equations are those of the draft of 28 December 2026. This file says what is proved, how
the proofs differ from those of the paper, and what is left. It is updated with every commit.
[`STATEMENTS.md`](STATEMENTS.md) puts every statement of the paper beside its Lean statement.

No file of the library has a `sorry`, and no declaration uses an axiom besides the three standard ones
of Lean (`checks/Axioms.lean`). All definitions and statements have been compared with the paper by a
second reader who did not write them.

## Proved in Lean

- **Theorem 1, Corollary 2 and Proposition 3** (`Main.lean`), at any depth, with all layers and any of the
  three kinds of skips in every layer.
- **Proposition 4** (`Mlstm.lean`): the maps, the dimension of the space of their directions, and the bound
  for the functional dimension of the layer.
- **Theorem 5 and Proposition 8:** parts (a) and (c) in `MainWords.lean`, parts (b) and (c) in
  `MainWordsSkip.lean`.
- **Proposition 9:** its table, and the counts for more general layers (`MainTied.lean`).
- **Lemma 6** is in `LinearHybrid`. **Lemma 7** is proved in the form of the paper, with its formulas and
  with a row `a`, for the three kinds of cells (`OneLayer.lean`). The proofs of the theorems use it for
  `a = 0`, as a property of the cells (`Cells/Lstm.lean`, `Cells/Slstm.lean`, `Cells/Gru.lean`).
- **Appendix D:** the steps of the exact reductions, which fix as many entries as Theorem 1 and
  Proposition 3 call redundant (`Reductions.lean`), and the reductions at the first layer and at the
  readout. For language models without normalization they fix as many entries as Theorem 5 calls redundant
  (`ReductionsWords.lean`).
- **Section 6:** no lossless reduction goes further (`Consequences.lean`), also for language models
  (`ConsequencesWords.lean`), and the networks of Theorem 1 and Proposition 3 are locally identifiable
  (`Identifiable.lean`).
- **The numbers of Table 2** in its first three rows and for xLSTM 7B (`Numbers.lean`).

What is not stated in Lean is listed at the end of [`STATEMENTS.md`](STATEMENTS.md).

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

## The proof of Lemma 7

`OneLayer.lean` writes the outputs of the cells as functions of independent numbers, equation (9), and
their motion with the formulas (10) and (12). At the true numbers these are the outputs of the cells and
their derivative (`freeLstm_extends`, `freeGru_extends`, `freeSlstm_extends`), which checks the formulas.

The proof first passes from almost all hidden states and numbers to all of them. The numbers of one gate
move `y` in every direction. So close to any two points with the same `y` there are two such points in a
given set of full measure, and the rest is continuity. One argument for abstract cells then treats the row
`a` and the write, and the algebra of Appendix B.3 is done for one cell at a time.

## The proof of Theorem 5

The proof is that of Appendix C. One property of the first layer stands in the middle.

> **ReadsWords.** The layer can absorb an affine change of all word vectors. And all values of `h_1` lie in
> a compact set such that for every later part `r` of a network whose derivative is injective there, and
> for every vocabulary that is large enough, there are a table and weights of the layer at which the
> directions that are flat on all sequences of two words form a space of at most the dimension `d² + d`,
> plus that of the pairs `(Z', η')` of `r`, or of the `η'` with `(0, η')` for a plain layer.

`Words/Network.lean` derives Theorem 5 from this property and from what Theorem 1 uses of the later layers.
`Words/FirstLayer.lean` proves the property for an LSTM layer without a skip, following Appendix C.2. Two
points are simpler than in the paper.

1. *Step 6* uses only words with output gates `1` or, at one cell, `1/2`, in the place of independent
   functions.
2. *Visible words.* For every content `x` some values of the input gates make a word visible, by an explicit
   choice.

## The proof of Proposition 8 (b)

Every layer lets a common shift of all tokens through, up to its skip (`Block.HasShifts`). This gives the
`d` more flat directions if a layer without a skip or the bias of the readout absorbs the shift. If nothing
absorbs it, `Words/SkipNetwork.lean` compares the network with the one that has a bias in the readout.

The first layer has a property like `ReadsWords` (`Block.ReadsWordsSkip`), and `Words/SkipLayer.lean` proves
it for an LSTM layer with a skip, following Appendix C.3. Besides closed words it uses only words with the
content `1`: those with `i = z = 1` and output gates `0` or `1`, whose numbers stand still if they come
first, and words close to them. So Steps 5 and 6 need no independent functions.

## The proof of Proposition 9

`Words/Tied.lean` starts from the exact space of the flat directions of a network with a readout of its
own. At generic weights they are given by tuples (`SymData`), as many as the counts of Proposition 8. One
argument then gives both cases of Proposition 9. The vocabulary is split into three parts `A`, `B` and
`C`. On sequences of words of `A` and `B` the outputs at the words of `C` are those of a network with a
readout of its own, and the same holds for `A` and `C` with the outputs at `B`. The common words `A` show
that the two tuples belong together, and the words of `C` that the affine map of the word vectors is the
one that the readout undoes.
