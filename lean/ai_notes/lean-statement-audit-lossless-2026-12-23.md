# Reader report: no lossless reduction goes further (`Lossless/`), 23 December 2026

This report compares Proposition 7 of the extended abstract, its proof (Appendix C.6) and the new text of
its Section 6 and Appendix B with the Lean files `Entries.lean`, `Family.lean`, `Theorem.lean`,
`Statement.lean` and `RMSNormZero.lean` of `SkipsLean/Lossless/`. The reader did not write the statements.
The section "After the report" says what was changed.

## The statements

| Item | Verdict | Reason |
|---|---|---|
| Lossless parameter reduction, `IsLosslessReduction` | equal | a finite set of entries, values `c`, and for almost every `θ` some `θ'` with these values and `eval A S θ' = eval A S θ` at all inputs |
| Entries of the weights, `Params.Entry`, `Params.entry` | equal | `E`, every read, every write and `D`, once each; there are `P` of them (`Params.card_entry`) |
| Part (i) | equal | `I.card + r ≤ P` |
| Part (ii) | equal | `q < r`, every set `V` of `ℝ^q`, locally Lipschitz on `V`; the paper left the set `V` implicit |
| Part (iii) | equal | for every `θ'` with the same function |
| "Functional dimension at almost all weights" | equal | `∃ r, ∀ᵐ θ, funDim A S θ = r`, for any additive Haar measure |
| Scope | Lean stronger | any fixed matrices on the skips, any mask (a token that attends to no token has the output `0`), any position kernel and bias, no condition on widths |
| Degenerate cases | none that weaken a statement | empty index types add no entries; no tokens, `d = 0` or `r = 0` give true and trivial statements |
| `ε = 0` | equal in content | "computes the function of `θ`" is one-sided in Lean, which is weaker than the paper's equality with domains, so the theorems are stronger; at the time of the report they took a hypothesis `hr` on the rank of a batch that no declaration discharged |

The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

## The written proof

Correct and complete without normalization and for `ε > 0`. No counterexample to part (ii) with
`q = fd − 1` and any set `V`: a locally Lipschitz image of a subset of `ℝ^q` has Hausdorff dimension at most
`q`, and only outer measure zero is used. The paragraph for `ε = 0` used, without saying it, that almost
all weights have a batch of the rank `fd` at which the network is defined. The paragraph on ReLU, ReLU² and
ReGLU layers is correct.

## Findings

1. For `ε = 0` the hypothesis `hr` follows from the theorems `exists_batch_ae_…_residual_rmsNorm_zero` and
   `exists_ae_exists_batch_…_skipless_rmsNorm_zero`, but no declaration derived it.
2. For `ε = 0` the reductions of Appendix B fix one entry fewer than part (i) allows per change of basis,
   because they do not use its scale. One more entry per change of basis can be fixed to `1`.
3. In part (ii) the set of the numbers `β` was implicit.
4. "The reductions of this appendix reach the bound" needed the networks for which it is proved.
5. "Equivalent parameters", in the paragraph on related notions, was not defined.

## A numeric check of "the reductions fix exactly `P − fd` entries"

`d = 4`, two heads of width 2, three tokens with a causal mask, one attention layer and one SwiGLU layer,
`d_in = d_out = 5`, five hidden units, `P = 164`, 40 random inputs, double precision, one draw per case. In
all eight cases the rank at random weights is the value of the paper, the number of fixed entries is `P` minus
the rank, and the Jacobian in the free entries at a random reduced point has full column rank.

| Case | `fd` | Fixed entries |
|---|---|---|
| Residual, no normalization | 127 | 37 |
| Residual, no normalization, rotary embeddings | 131 | 33 |
| Residual, `ε = 0.1` | 137 | 27 |
| Residual, `ε = 0.1`, rotary embeddings | 141 | 23 |
| Skipless, no normalization | 95 | 69 |
| Skipless, no normalization, rotary embeddings | 99 | 65 |
| Skipless, `ε = 0.1` | 125 | 39 |
| Skipless, `ε = 0.1`, rotary embeddings | 129 | 35 |

## Not checked by the reader

The proofs of Theorems 4, 5 and 9 and of part (iv) of the reduction inside the layers, beyond the numbers
above, and the cited sources.

## After the report

- Finding 1: `Lossless/RMSNormZeroKinds.lean` has the three parts for `ε = 0` for 10 kinds of residual and
  14 kinds of skipless network. It was written after this report and is not covered by it.
- Findings 2 to 5 were followed in the text of the extended abstract. For finding 2 the function was checked
  to stay the same on 50 random networks of each kind (attention and SwiGLU layers, `ε = 0`): the outputs
  change by less than `3·10⁻¹³` of their size, with 28 fixed entries with skips and 42 without.
