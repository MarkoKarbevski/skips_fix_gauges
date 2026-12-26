# modded_nanogpt_abstract (in progress)

A short paper on the redundant parameters of the fastest accepted model of the NanoGPT speedrun
(modded-nanogpt, `master` at commit `4ea6b93`, record 92 of track 1, 0.665 minutes).

- `modded_nanogpt_abstract.tex`, `.pdf`: the draft (6 pages of main text and six lines, references, appendices
  A to G).
- `figs/`: the two figures (symmetries by kind; computation graph of the record model).
- `notes/network_spec.md`: the function that the model computes at inference, with general sizes.
- `notes/claims_symmetries.md`: the list of maps (S1) to (S5) and the claim of independence, as they were proved.
- `notes/reading_notes_record92.md`: which files of modded-nanogpt were read, and the sizes of the model.
- `checks/code/`: the model in JAX (`net.py`), the maps (`sym*.py`), Jacobians and ranks (`rank.py`, `check.py`),
  the runs of the copies under the rules of the record (`runrec.py`), the plain transformer with one design choice
  at a time (`abl.py`), the script that writes the appendix on numerical checks from the saved outputs
  (`gen_numerics.py`), and the scripts of the two figures (`fig_*.py`).
- `checks/outputs/`: one JSON file per rank computation. `rec/`: the copies of the draft's table; in the file
  names, `S1`, `S4`, `S3` and `S2` are the copies 1, 2, 3 and 4 of the table. `first_draws/`:
  earlier draws with smaller sign pools and weights that were not rescaled; `first_draws_explained.json` says what
  their two larger kernels were.

## State of 26 December 2026

Proved (Appendix B and C of the draft, each proof checked by a second reader):
- every map of (S1) to (S5) keeps the function, with the condition on the threshold of the projection for H + 1 of them;
- for almost all weights their tangent directions are independent, of dimension 204,027 at the sizes of the record;
- nine lemmas on matrices, one per design choice.

Measured, on copies that follow the rules of the record (16 sign rows, reserved rows of the n-gram table, the three
nets that read the stream without a normalization drawn at unit scale):
- copy 1 and copy 2 (model dimension 8), two draws each: kernel of the Jacobian = span of the maps (249 and 279),
  from all singular values of the Jacobian;
- copy 3 and copy 4 (model dimension 16), one draw each: kernel of the Jacobian = span of the maps (518 and 411),
  from all singular values of the Jacobian (the last that counts is 2.4e-7 and 1.5e-7 of the largest, the next
  2e-16 and 3e-16). An earlier test without all singular values gave the same (`*_rec_fast.json`): the Jacobian,
  divided by its largest singular value, stacked on an orthonormal basis of the span has the smallest singular
  value 2.4e-7 and 1.5e-7;
- copy 1 with GELU (249 - 99), without the cap (249 + 8), with the normalization constant of the record
  (249, and 45 further singular values between 8e-14 and 3e-9 of the largest), with constant zero (249 + 45,
  spanned with the 45 further maps);
- 21 single design choices on a plain transformer, two draws each: all counts as the lemmas give them.

Explained (they were "not settled" in the first commit):
- copy 3 with a pool of 6 sign rows had kernel 520 for 518: two channels had the same sign in all rows, and on such a
  channel a number can move between the two halves of the n-gram table. The maps with these two shifts span the kernel.
- copy 2, second draw, with weights that were not rescaled had kernel 281 for 279: two GELU features of the
  final-mix net had arguments above 8 at every token and are ReLUs in double precision. The maps with these two
  rescalings span the kernel.

Formalized in Lean 4 (`lean/NanoRecord` of the repository, a library of its own beside `SkipsLean`; its
`STATEMENTS.md` puts each statement beside its formal counterpart, and Appendix G of the draft says what is covered):
- the function of the model (Appendix A), for general sizes;
- the first sentence of the proposition: every map of (S1) to (S5) keeps the function;
- the second sentence, for the vectors that Step 5 of the proof lists: each of them is the derivative of a curve of
  weights along which the function does not change; for almost all weights they are linearly independent, their
  number is 204,027 at the sizes of the record, and those of each of the five items alone span a space of the
  dimension of its term (not formalized: that the maps have no other tangent directions than these vectors);
- the third sentence: the weights at which the values under the projection are above the threshold, on finitely
  many sequences, form an open set of positive measure; there the function is differentiable in the weights, and at
  almost all of them the rank of its Jacobian is at most the number of parameters minus 204,027;
- the nine lemmas on matrices, except the statements that a set of matrices is a manifold (their dimensions are
  formalized as dimensions of linear spaces).

A second reader has compared the Lean statements with the text of the draft.

Not done:
- Lean: that the maps have no other tangent directions than the vectors of Step 5, the statements that a set of
  matrices is a manifold, one inclusion in the lemma on a weight per group, and the group with its dimension in
  part (ii) of the lemma on leading channels.
- On trained weights and at the sizes of the record nothing is measured.
