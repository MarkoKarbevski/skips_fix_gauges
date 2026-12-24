# Reader report: Sard's theorem, Pfaffian functions and models that jump (`Tame/`, `Lossless/Pieces.lean`), 24 December 2026

This report compares the ten files of `SkipsLean/Tame/`, the file `SkipsLean/Lossless/Pieces.lean` and the
files whose hypotheses from the literature were removed (`Dimension/RankCriterion*.lean`,
`Absorb/FullNetworks.lean`, `Residual/DifferentClasses*.lean`, `Residual/BlocksAloneDifferent.lean`,
`Residual/FewerHiddenUnits*.lean`) with the papers. The reader did not write the statements.

## Result

No definition and no statement is wrong, vacuous or weaker than the paper, and no hypothesis from the
literature is left in the theorems for the named networks. The theorems depend on `propext`,
`Classical.choice` and `Quot.sound` only.

## Remarks, all applied

1. Theorem A.28 (iv) of the skips paper with the batch `X` and the number `δ` was stated in the general forms
   only, with the property of definable sets as a hypothesis. The 16 theorems for the named networks are now
   in `Residual/DifferentClassesBatch.lean`.
2. `Tame/Khovanskii.lean`: the bound may depend on the chain, and not only on its length and degrees as in
   Khovanskii's theorem. The comments and the index say so.
3. `Tame/Networks.lean`: the comment on the set of outputs names the networks it is about.
4. `Tame/Sard.lean`, `Tame/Closure.lean`, `Literature/Sard.lean`: the comments name the definitions that they
   refer to and all files that use Sard's theorem.
5. `Tame/Fibers.lean`, `Tame/PolynomialZeros.lean`: the headers say "at most as many", and "every exponent at
   most `M`" in place of "degree".
6. `Residual/DifferentClasses.lean`, `Residual/DifferentClassesRMS.lean`: attention blocks are defined in the
   library, and the headers name their files.
7. Short comments were added to the theorems that had none.
