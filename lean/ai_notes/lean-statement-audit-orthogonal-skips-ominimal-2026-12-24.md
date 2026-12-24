# Reader report: orthogonal learned skips and o-minimal structures, 24 December 2026

This report compares `SkipsLean/OrthogonalSkips/`, `SkipsLean/ResidualZero/Identifiability.lean`,
`SkipsLean/OMinimal/` and `SkipsLean/Residual/DifferentClassesBatch.lean` with the papers. The reader did not
write the statements. Theorem numbers of the book of van den Dries, and of Bochnak, Coste and Roy, were
checked from memory only.

## Result

No statement is wrong, vacuous or weaker than its comment. The theorems depend on `propext`,
`Classical.choice` and `Quot.sound` only.

| File | Verdict |
|---|---|
| `OrthogonalSkips/Family.lean` | correct; `funDimOrthSkips` is the largest rank of the derivative on the product of the weights and `O(d)^L`, in the exponential parametrization |
| `OrthogonalSkips/FunctionalDimension.lean` | correct: for all orthogonal `S`, for almost all `θ` |
| `OrthogonalSkips/Identifiability.lean` | correct; for `ε = 0` "the same function" is asked only at the inputs at which both networks are defined |
| `ResidualZero/Identifiability.lean` | correct: one change of basis `c Q` for all hidden states |
| `OMinimal/Structure.lean` | exactly Definition A.20 of the skips paper; no field is missing or too strong |
| `OMinimal/Monotonicity.lean`, `Cells.lean`, `Dimension.lean`, `Frontier.lean` | correct; the three sentences of Lemma A.23 are there |
| `OMinimal/Networks.lean` | correct; the existence of a structure with the exponential is not proved, and the header says so |
| `OMinimal/Semialgebraic.lean` | correct |
| `Residual/DifferentClassesBatch.lean` | each of the 16 names is that of its network |

## Remarks, all applied

1. `OMinimal/Networks.lean` had no theorem for a named network: `def_range_evalBatch_attentionMlp` and three
   more were added, and the header names the hypotheses that are left.
2. `OrthogonalSkips/Family.lean` called the skips `S_ℓ exp(Z_ℓ)` a chart without a theorem on their
   derivative: `hasFDerivAt_orthSkips` was added.
3. `OrthogonalSkips/FunctionalDimension.lean`: the header says how batches with a zero row count for `ε = 0`.
4. `OMinimal/Monotonicity.lean`: the header says that the function is defined on the whole of `ℝ`.
5. `OMinimal/Cells.lean`: the book's (2.9) is about definable connectedness.
