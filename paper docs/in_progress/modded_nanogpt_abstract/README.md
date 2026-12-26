# modded_nanogpt_abstract (in progress)

A short paper on the redundant parameters of the fastest accepted model of the NanoGPT speedrun
(modded-nanogpt, `master` at commit `4ea6b93`, record 92 of track 1, 0.665 minutes).

- `modded_nanogpt_abstract.tex`, `.pdf`: the draft (6 pages of main text, references, appendices A to F).
- `figs/`: the two figures (symmetries by kind; computation graph of the record model).
- `notes/network_spec.md`: the function that the model computes at inference, with general sizes.
- `notes/claims_symmetries.md`: the list of maps (S1) to (S5) and the claim of independence, as they were proved.
- `notes/reading_notes_record92.md`: which files of modded-nanogpt were read, and the sizes of the model.
- `checks/code/`: the model in JAX (`net.py`), the maps (`sym*.py`), Jacobians and ranks (`rank.py`, `check.py`),
  the plain transformer with one design choice at a time (`abl.py`), and the script that writes the appendix
  on numerical checks from the saved outputs (`gen_numerics.py`).
- `checks/outputs/`: one JSON file per rank computation.

## State of 26 December 2026

Proved (Appendix B and C of the draft, each proof checked by a second reader):
- every map of (S1) to (S5) keeps the function, with the condition on the clamp of the projection for H + 1 of them;
- for almost all weights their tangent directions are independent, of dimension 204,027 at the sizes of the record;
- nine lemmas on matrices, one per design choice.

Measured:
- copy 1 (model dimension 8), two draws: kernel of the Jacobian = span of the maps (249 dimensions);
- its variants: GELU (249 - 99), no cap (249 + 8), pool of 16 sign rows, reserved rows as in the record,
  all normalization constants zero (249 + 45, with 45 further maps that span the rest);
- 21 single design choices on a plain transformer, two draws each: all counts as the lemmas give them.

Not settled:
- copy 2, second draw: kernel 281 for 279. Two hidden features of the final-mix net are ReLUs up to rounding on
  the batch (the stream of a random copy grows to 1e7 and more through layer 10). Believed to be an artifact of
  double precision; the two rescalings are not yet compared with the kernel.
- copy 3 (model dimension 16): kernel 520 for 518. The two directions are not identified. Ruled out so far:
  rarely active hidden units, ReLU-like net features, channels of one group that the sign rows do not tell apart.
- copy 4: not computed; its pool of 4 sign rows leaves two rotations of the stream, by the lemma on signs.

To do:
- identify the two directions of copy 3; if they are a symmetry at these sizes, add it to the list and to the count
  (the count at the record's sizes would change), and prove it;
- draw the copies again with the three unnormalized nets rescaled and with pools of 16 sign rows for copies 3 and 4;
- then: reader pass of the whole text, scripts of the two figures into `checks/code/`, Lean formalization
  (separate from the extended abstract's).
