# Audit of the statements on the hidden states after the first block (one-hot inputs), 24 December 2026

A reader who did not write the statements compared `OneHot/Quadrics.lean`, `OneHot/QuadricsGeneric.lean`,
`OneHot/OffQuadrics.lean` and `OneHot/LaterStates.lean` with the proposition "Changes of basis after the
first layer" of the extended abstract (last appendix) and with its written proof. The statements were
fixed at that time, and the last proofs were finished after it. After the comparison only an instance
argument that no statement needs (`DecidableEq (dh ℓ)`) was removed.

| Part of the proposition | `tanh`, GELU | SwiGLU, GeGLU | Skips | Verdict |
|---|---|---|---|---|
| (i) no normalization, `M = G` | `ae_eq_of_vecMul_eq_attentionPosMlp` | `ae_eq_of_vecMul_eq_attentionPosGated` | none, identity | implied |
| (ii) `ε > 0`, `G` orthogonal and `M = G` | `ae_orthogonal_of_rmsRow_attentionPosMlp` | `ae_orthogonal_of_rmsRow_attentionPosGated` | none, identity | implied |
| (iii) `ε = 0`, `M` orthogonal and `G = c M` | `ae_orthogonal_of_rmsRow_zero_attentionPosMlp_residual` | `ae_orthogonal_of_rmsRow_zero_attentionPosGated_residual` | identity | implied |
| (iii) `ε = 0`, at weights joined to equal words | `ae_orthogonal_of_rmsRow_zero_attentionPosMlp_skipless` | `ae_orthogonal_of_rmsRow_zero_attentionPosGated_skipless` | none | implied |

Differences:

* Lean is more general: heads of width at most `d` and of total width at least `d`, sizes that vary with
  the block, any position kernel and any bias on the scores, no condition on the number of outputs, and
  `card V ≥ d` for `ε = 0`.
* Lean asks that every token sees itself (`hrefl`), which the paper has through the mask of the theorem on
  one-hot inputs, and `2 ≤ card d`, which is in the scope of the paper.
* `OffQuadrics` and `QuadricFree` are the two conditions that the written proof uses: no row is zero and no
  polynomial of degree at most two is constant on the rows unless it is constant, and no quadratic form
  vanishes on the rows.

Not in Lean: the example with exactly `d` words, one head and no skips, where a change of basis that is not
orthogonal passes for `ε > 0`; that the changes of basis at `h_0` have exactly the dimension that the
paragraph on small and large vocabularies gives (Lean has the upper bounds on the functional dimension,
`ae_funDimOneHot_add_le_skipless_…` and `ae_funDimOneHot_add_sq_le_skipless_…`); and the choice of the
entries that are removed. `later_states_quadrics_check_2026-12-24.py` and
`one_hot_removal_check_2026-12-24.py` check the example and the removal on small networks.

The remarks of the reader on the written proof (the choice of weights near equal word vectors, the path to
equal words for `ε = 0`, the wording of the paragraph on the vocabularies) are applied in the paper.
