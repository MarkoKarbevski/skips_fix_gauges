# NanoRecord

Lean 4 code for the paper "Which Parameters of a NanoGPT Speedrun Record Are Redundant?"
(`paper docs/in_progress/modded_nanogpt_abstract`). The library is separate from `SkipsLean`, the
code for the extended abstract "Skip Connections Unlock Ω(d_model²) Parameters per Transformer
Layer": it imports `SkipsLean`, and nothing in `SkipsLean` imports it. From `SkipsLean` it uses
two files: the list of Mathlib modules (`SkipsLean/Imports.lean`) and RMSNorm on a row
(`SkipsLean/Basic/RMSNorm.lean`: `Skips.rmsRow` and its lemmas, among them
`Skips.rmsRow_vecMul_orthogonal`, which is Step 1 of the proof of Proposition 1).

Build and check, from the folder `lean/`:

    lake build NanoRecord
    lake env lean NanoRecord/checks/Axioms.lean

`STATEMENTS.md` puts every statement of the paper beside its Lean statement and says what is
proved, what is in work and what is not stated.

## Layout

- `Lemmas/`: the nine lemmas of Appendix C, statements on matrices that make no reference to the
  model. One file per lemma: `Signs` (with `SignsTwoRows` for its part (iv)), `Groups`, `Slices`,
  `Leading`, `NormalizedScores`, `Projection`, `Cap`, `Offsets`, `Tables`.
- `Model/Attention.lean`, `Model/Defs.lean`: the function `F_θ` of Appendix A (`forward`), for
  general sizes.
- `Model/Maps.lean`: the maps (S1) to (S5) of Appendix B on the parameters.
- `Model/Steps.lean`, `Model/Sublayers.lean`, `Model/Propagation.lean`: Steps 1, 3 and 4 of the
  proof of Proposition 1, what each map does to one sublayer, and propagation.
- `Model/SymmetriesLocal.lean`, `Model/SymmetriesTables.lean`, `Model/SymmetriesLayer10.lean`,
  `Model/SymmetriesStream.lean`: the first sentence of Proposition 1, map by map: the maps keep
  the function.
- `Model/Space.lean`, `Model/Tangent.lean`, `Model/Count.lean`, `Model/Independence.lean`,
  `Model/GenericAE.lean`, `Model/IndependenceAE.lean`: the second sentence of Proposition 1, for
  the vectors that Step 5 of its proof lists: the space of the parameters, the tangent directions
  `Λ_θ`, their number `𝒩`, the injectivity of `Λ_θ` on the set `𝒢`, and that almost all
  parameters lie in `𝒢`. `Model/Items.lean`: the same for each of the five items (S1) to (S5)
  alone.
- `Model/Velocity.lean`, `Model/CurvesMatrix.lean`, `Model/CurvesScaleA.lean`,
  `Model/CurvesScaleB.lean`, `Model/CurvesAffine.lean`: the proof of Step 5 and the first half
  of "Directions in the kernel" of Step 10. Each vector of the list of Step 5 is the velocity
  at `θ` of a curve of parameters that give the function of `θ`.
- `Model/Differentiable.lean`, `Model/Kernel.lean`, `Model/Bound.lean`: the third sentence of
  Proposition 1 (Step 10). The function is differentiable in the parameters where the values
  under the projection are above the threshold, the tangent directions lie in the kernel of its
  Jacobian, and at almost all such parameters the rank of the Jacobian is at most `Par − 𝒩`.
  `Model/Nonempty.lean`: these parameters form a set of positive measure.
- `checks/Axioms.lean`: the axioms behind every declaration of the library.

## Sizes and index types

The paper has `H = 6` heads of width `d_h = 128`, `d_R = 64`, `d_model = 768`. The Lean code has
finite index types in the place of these numbers: `P` for the pairs of heads (`H = 2 |P|`), `pl`
for the planes of the rotation (`d_R = 2 |pl|`, `d_h = 2 d_R`, `d_model = H d_h`), `hid` for the
hidden units of an MLP, `V` for the vocabulary, `NB` for the rows of the n-gram table, `F` for the
hidden features of the four small nets, `cs` and `cg` for the leading channels that the gates
read. A channel of the stream is a pair of a head and an entry of its slice. The paper is the
case `P = Fin 3`, `pl = Fin 32`, `cs = Fin 12`, `cg = Fin 6`, `F = Fin 64`. The head of
`Model/Defs.lean` lists where the Lean definition is more general than the paper.
