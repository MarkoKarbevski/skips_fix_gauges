# Reader report: invariance of domain, 24 December 2026

This report compares `SkipsLean/Brouwer/`, `SkipsLean/Literature/InvarianceOfDomain.lean`,
`SkipsLean/Residual/Folding.lean` and `SkipsLean/Absorb/InjectiveBlocks.lean` with the known theorems and with
Proposition A.32 of the skips paper and Proposition 4.6 of the absorb paper. It also covers two additions of
the same day: `hasFDerivAt_orthSkips` and the four theorems `def_range_evalBatch_attention…`. The reader did
not write the statements.

## Result

No statement is false, vacuous or weaker than its comment. No theorem of the library takes invariance of domain
as a hypothesis any more. The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

| Item | Verdict |
|---|---|
| `not_exists_retraction_sphere` | the known theorem, for maps that are `C¹` on an open set around the ball |
| `exists_fixedPoint_closedBall` | Brouwer's fixed point theorem for the closed unit ball |
| `isOpen_image_of_injOn`, `isOpenEmbedding_domRestrict_of_injOn`, `invarianceOfDomain` | invariance of domain, for an open subset of a finite-dimensional real normed space |
| Proposition A.32 (i), (ii), (iii) of the skips paper | equal |
| Proposition 4.6 of the absorb paper | equal; Lean asks for at least one token |
| `hasFDerivAt_orthSkips` | says what its comment says, for any invertible skips |
| `def_range_evalBatch_attention…` | the hypotheses are the right ones; the library has no structure that satisfies them, which is the first sentence of Lemma A.21 (Speissegger), and the header says so |

## Remarks, all applied

Two comments and two places of the index still spoke of invariance of domain as a hypothesis, the header of
`Literature/InvarianceOfDomain.lean` named one of the two papers only, and the headers of `Brouwer/` gave names
without titles.
