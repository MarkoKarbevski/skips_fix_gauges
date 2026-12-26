# modded_nanogpt_abstract (in progress)

Working notes for a short paper on the redundant parameters of the fastest accepted model of the
NanoGPT speedrun (modded-nanogpt, `master` at commit `4ea6b93`, record 92 of track 1, 0.665 minutes).

State of 26 December 2026: the model is written down, and the claims are stated. **Nothing in
`notes/claims_nullity.md` is checked yet**, neither numerically nor by proof. There is no draft yet.

- `notes/reading_notes_record92.md`: which files of modded-nanogpt were read, and the sizes of the model.
- `notes/network_spec.md`: the function that the model computes at inference, as a definition with
  general sizes (the record's sizes and three small instances for computation).
- `notes/claims_nullity.md`: the maps of the parameters that are claimed to keep this function, their
  count, and the claim that nothing else is redundant.
