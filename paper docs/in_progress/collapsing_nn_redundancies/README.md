# Identifying and Collapsing Exact Redundancies of a Neural Network with LLMs and Lean: The Transformer Example

A draft by Marko Karbevski. It is a short version of the extended abstract in `paper docs/extended_abstract/`, written for the
ICLR 2027 workshop "Formulations for the Future: Machine Learning Theory in the Age of LLMs": four pages of main text, then a
statement on the use of LLMs, the references and the appendices. It stands on its own: every statement has a sketch of its proof
and the names of its Lean files in `lean/`.

- `collapsing_nn_redundancies.pdf`, `collapsing_nn_redundancies.tex`, `refs.bib`: the draft.
- `figs/`: its figure.

To build: `latexmk -pdf collapsing_nn_redundancies.tex` in this folder. The source builds the named version. For the anonymous version,
change `\anonfalse` to `\anontrue` near the top: the name, the link in the footnote on Konda (2026) and the address of the Lean
library are then withheld. The layout imitates the ICLR style; with `iclr2027_conference.sty` and `iclr2027_conference.bst` next
to the source, the branch for the official style is used, and that branch has not been tested.
