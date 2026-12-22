# Independent verification of the DepthMixed development (Lean 4, Mathlib v4.36.0)

Read-only. Nothing in the repository was changed; scratch files only in the scratch folder.

## Check 1 — Soundness of the development: PASS

- The 11 files of `SkipsLean/DepthMixed/` (7642 lines; hashes recorded at the start and compared at the end)
  contain none of: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`,
  `set_option`, `notation`/`infix`/`macro`/`syntax`/`elab`, `instance`, `attribute`, `@[...]`.
  Declaration keywords used: `theorem`, `lemma`, `def`, `abbrev`, `structure` (some `private`, some
  `noncomputable`), `variable`, `omit`, `open`, `namespace`, `section`. `open Classical in` appears three times
  in `AttentionFree.lean` (local decidability only). `open scoped Matrix.Norms.Elementwise` is Mathlib's
  elementwise norm on matrices; on a finite-dimensional space derivatives and ranks do not depend on the norm.
- In the rest of the library that these files import: the only `instance` declarations are the vector-space,
  norm and Borel structures on the parameter types (`Dimension/Space.lean`, `Generic/Params.lean`,
  `Network/Biases.lean`, `Dimension/FunctionalBiases.lean`) and `attribute [instance] Arch.fr Arch.fw`
  (the `Fintype` fields of `Arch`). The only `set_option` is `backward.isDefEq.respectTransparency false`
  in older files (an elaboration option; the kernel still checks every proof). No `sorry`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `extern` anywhere in `SkipsLean/`.
- `#print axioms`, run by me from a scratch file after the build had finished (no build process was running),
  for the eight final theorems
  `ae_funDim_attention_{tanh,gelu,swiglu,geglu}_skipless_rmsNorm` and
  `ae_funDim_attention_{tanh,gelu,swiglu,geglu}_residual_rmsNorm_eq_add`,
  and for `hasBlockStep_attention`, `ae_finrank_le_funDim_of_hasBlockStep`, `finrank_le_funDim_of_blockStep`,
  `headsLHS_eq_zero_of_headWeights`, `headsStep_of_free`:
  each depends on exactly `[propext, Classical.choice, Quot.sound]`.

Also: a `lake build SkipsLean --no-build` (which builds nothing and fails if anything is stale) answered
"All targets up-to-date (9032 jobs)", so the compiled library corresponds to the current sources; the replayed
build log has no error and no "declaration uses sorry", only linter warnings. The hashes of the 11 files were
the same at the end of the verification as at its start.

## Check 2 — Meaning of the final statements: PASS (they say what is claimed, for the paper's scope)

Unfolded down to Mathlib:

- `Arch` (`Network/Defs.lean`): read index `r ℓ`, write index `w ℓ`, fixed map `f ℓ`, and `χ`.
  `Params` = `(E, read ℓ, write ℓ, D)`; `hidden`: `h_0 = x E`, `h_ℓ = h_{ℓ-1} M_ℓ + f_ℓ(χ(h_{ℓ-1}) R_ℓ) W_ℓ`;
  `eval = χ(h_L) D`. The stream matrices `0` and `1` in the theorems are `fun _ => 0` and `fun _ => 1`
  (identity matrix); I checked in Lean that `(1 : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) 0 = !![1,0;0,1]`.
  So `funDim A 0` is the skipless network and `funDim A 1` the residual one. No biases anywhere.
- `Arch.attention sees χ H dh`: `r ℓ = H ℓ × (dh ⊕ dh ⊕ dh)` (queries, keys, values), `w ℓ = H ℓ × dh`,
  `f ℓ M t (i,k) = ∑_s attnWeights sees (scores_i) t s * M s (i, value k)` with
  `scores_i t s = (√(card dh))⁻¹ * ∑_k M t (i, q k) * M s (i, key k)`.
  `attnWeights sees Z t s = if sees t s then exp(Z t s) / ∑_{s' seen by t} exp(Z t s') else 0`: the softmax over the
  tokens that `t` sees. `f_attention_mul` proves that this is `∑_i softmax(h Γ_i hᵀ) h W_{V,i} W_{O,i}` with
  `Γ_i = W_{Q,i} W_{K,i}ᵀ / √d_h`. One mask `sees` for all blocks and heads; the widths `H ℓ`, `dh ℓ` may differ
  from block to block. No position bias, no rotary embedding.
- `Arch.mlp σ`: `f M = M.map σ`. `Arch.gated σ`: `r = hid ⊕ hid`, `f M t i = σ(M t (inl i)) * M t (inr i)`.
  `gelu z = z * gaussCdf z`, `gaussCdf z = 1/2 + ∫_0^z φ`, `φ(z) = exp(-z²/2)/√(2π)`; `silu z = z/(1+exp(-z))`;
  `Real.tanh`. These are the paper's activations.
- `Arch.sum A B`: block `ℓ` reads `[R_A | R_B]`, applies `f^A` and `f^B`, stacks the writes; `χ` is that of `A`
  (`f_sum_mul`: the output is the sum of the two outputs). `Arch.attentionMlp = (attention).sum (mlp)`,
  `Arch.attentionGated = (attention).sum (gated)`. The hypothesis `AttentionOrMlp d H dh hid` says, for every
  block: `card (dh ℓ) ≤ card d`, and either `hid ℓ` empty and `card d ≤ card (H ℓ) * card (dh ℓ)` (an attention
  block) or `H ℓ` empty and `card d ≤ card (hid ℓ)` (an MLP block). So every block is of exactly one kind; the
  order and the number of blocks are free; all MLP blocks have the same activation because `σ` is one argument.
  Networks of attention blocks alone and of MLP blocks alone are included.
- `rmsNorm ε h` acts on each row `v` as `(√(v·v / card d + ε))⁻¹ • v`, the paper's `N_ε`. The theorems assume `0 < ε`.
- `funDim A S θ = sSup {r | ∃ n (X : Fin n → Matrix T dIn ℝ), r = jacobianRank A S X θ}` and
  `jacobianRank = finrank (range (fderiv ℝ (evalBatch A S X) θ))`: the largest rank of the Jacobian over finite
  batches (the set is nonempty and bounded by `P`, so the supremum is attained: `exists_jacobianRank_eq_funDim`).
  The networks here are analytic, so `fderiv` is the true derivative.
- `Params` is a real vector space by its four components; its norm is induced by the linear equivalence with
  the product of the components (matrices with the elementwise norm); its σ-algebra is `borel _`, with a
  `BorelSpace` instance. `P = Module.finrank ℝ (Params …)`, and `finrank_params` gives
  `P = d_in d + ∑ d r_ℓ + ∑ w_ℓ d + d d_out`. "Almost every" is `∀ᵐ θ ∂μ` for an arbitrary `μ` with
  `[μ.IsAddHaarMeasure]`, i.e. Lebesgue-almost every parameter.
- Arithmetic. The skipless statements are written additively,
  `funDim … 0 θ + ((L+1) * (d*(d-1)/2) + 2 * ∑_ℓ H_ℓ * dh_ℓ^2 [+ ∑_ℓ hid_ℓ]) = P`,
  so no truncated subtraction can weaken them; `d - 1` is harmless as `2 ≤ d`, and `d*(d-1)/2` is exact since
  `d(d-1)` is even. The residual statements are `funDim … 1 θ = funDim … 0 θ + L * (d*(d-1)/2)`.
- Hypotheses of the eight theorems: `0 < ε`; `2 ≤ d`; `d ≤ d_in`; `d ≤ d_out`; `AttentionOrMlp`; `∀ t, sees t t`;
  `t₁ ≠ t₂` with `sees t₂ t₁`; the four residual theorems also `∀ ℓ, 0 < card (dh ℓ)` (for an MLP block `dh ℓ` is a
  dummy type, so this costs nothing). There is no hypothesis about `BlockStep`, `HasBlockStep`, `Regular`,
  `SuffixFlat` or any other notion of the development: the statements are in terms of `funDim`, `Params`
  and the architecture only.

Against the paper's scope (Appendix A): the scope asks `d_hid ≥ d`, one kind of MLP block, `H d_h = d`,
at least two tokens, a mask in which some token attends to itself and to another, `d_in, d_out ≥ d ≥ 2`, `ε > 0`.
Lean assumes `d_h ≤ d ≤ H d_h` (which contains `H d_h = d`) and "every token sees itself and some token sees
another" (the scope together with the condition of Theorem 5). Each final theorem is the claimed statement.

## Check 3 — Non-vacuity: PASS

A concrete instance, checked by Lean in a scratch file (accepted, axioms `[propext, Classical.choice, Quot.sound]`):
`T = Fin 2`, `d = dIn = dOut = Fin 2`, `L = 2`, causal mask `sees t s := s ≤ t`, `ε = 1`;
block 0 an attention block with 2 heads of width 1 (`H 0 = Fin 2`, `dh 0 = Fin 1`, `hid 0 = Fin 0`),
block 1 a GELU block with 2 hidden units (`H 1 = Fin 0`, `dh 1 = Fin 1`, `hid 1 = Fin 2`), `μ = Measure.addHaar`.
All hypotheses were discharged (`AttentionOrMlp` by cases; `hrefl` by `le_refl`; `t₁ = 0`, `t₂ = 1` by `decide`).
Lean then proves, at this instance:

- `Module.finrank ℝ (Params …) = 32`;
- `∀ᵐ θ, funDim A 0 θ = 25` (= 32 − 3·1 − 2·2);
- `∀ᵐ θ, funDim A 1 θ = 27` (= 25 + 2·1);
- `∃ θ, funDim A 0 θ = 25 ∧ funDim A 1 θ = 27` (the Haar measure is not zero, so "almost every" is not empty).

A second instance, the same with a SwiGLU block of 2 hidden units in place of the GELU block
(`Arch.attentionGated … silu`): `P = 36`, `funDim … 0 = 27` and `funDim … 1 = 29` almost everywhere; accepted.

`BlockStep`, `HasBlockStep`, `IsAttentionBlock`, `IsMlpBlock`, `IsGatedBlock` cannot hide a gap:
they never appear as hypotheses of the final theorems. In `Theorem.lean` the three `Is…Block` structures are
constructed for the paper's architectures by `rfl` (`isAttentionBlock_sum`, `isMlpBlock_sum`, `isGatedBlock_sum`),
and `HasBlockStep` is produced for every block by `hasBlockStep_attention`, `_tanh`, `_gelu`, `_swiglu`, `_geglu`.
`HasBlockStep A dIn dOut k s` is `∃ R W, W.rank = d ∧ (∃ n, the derivative of the block is injective at n) ∧
∀ θ with read k = R, write k = W and Regular A θ, ∃ V, finrank V ≤ s ∧ BlockStep A θ k V`. The inner statement
is quantified over regular `θ`, which could be empty in principle, but `ae_finrank_le_funDim_of_hasBlockStep`
builds a regular `θ₀` from exactly the data `(R, W, rank, n)` of all blocks and a full-rank `E` and `D`, and
applies the steps there. So nothing is assumed that is not produced.

## Check 4 — The mathematical core: PASS (statements match names and docstrings)

- `headsLHS_eq_zero_of_headWeights` (`AttentionFree.lean`). Statement: under `ε > 0`, `χ = rmsNorm ε`, analytic
  blocks, every token sees a token, `Γ_i, Γ_iᵀ` linearly independent over `ℚ`, no sum of the `C_i` over a nonempty
  set of heads zero: if `headsLHS … (headWeights sees Γ n) n = 0` for every `n`, then `headsLHS … π n = 0` for every
  `n` and every `π` with row sums 1 that vanishes at unseen pairs. This is "the weights become free" of the
  written proof (its Lemma 1). The proof does what the docstring says: a dense set of generic `ξ` (Baire; no
  rational relation of the scores with row sums 0, no vanishing `∑_i ξ_{c(i)} C_i`); a unique winner per head and
  token and rates that are `ℚ`-independent (`exists_winner_af`); the attention weights on the ray are the weights
  with the small terms `exp(-r τ²)` (`headWeights_ray_af`); the scaled left side is analytic in `(1/τ, ζ)` at
  `(0,0)` because no row of the limit output vanishes (`analyticAt_lhsS_af`, via `analyticAt_scaledSuffix`);
  `eventually_eq_zero_of_exp_neg_sq_ray` gives vanishing near `(0,0)`; a segment from the winners' weights to `π`
  and analyticity give every `π` at large `τ`, then every `τ`, then every `n` by density and continuity.
  One hypothesis that the written note does not state, and Lean needs: no sum of the `C_i` over a nonempty set
  of heads vanishes (several heads may have the same winner). It holds for almost all weights (`ae_sum_values`).
- `headsStep_of_free` (`AttentionStep.lean`). Statement: `Regular A θ`, every token sees itself, `t₂` sees
  `t₁ ≠ t₂`, `Γ_i ≠ 0`, `C_i ≠ 0`, `∑ C_i` invertible, and the identity with free weights imply
  `Z` antisymmetric and `∃ Z'`, `Γ̇_i = -ZΓ_i - Γ_iZᵀ`, `Ċ_i = -ZC_i + C_iZ'`, `SuffixFlat A θ k Z' η`. As in the
  docstring. Proof: `π = I` gives the identity for the later network at `h₀ = n S` with `Z' = S⁻¹(ZS + Ṡ)` and a
  cubic term; it is subtracted at the output for the weights `I + τ(E_{t₂t₁} - E_{t₂t₂})` of one head; the
  derivative of the later network is injective on an open dense set
  (`exists_open_dense_injective_fderiv_suffix_rmsNorm`), and for small `τ` the outputs of the heads cover a dense
  set, so the polynomial identity in row `t₂` holds for all rows `a, b` and all small `τ` (`products_of_row`).
  Note: `products_of_row` uses the coefficients of `τ`, `τ²` and `τ³`, not the first order alone. (By hand I
  checked that the first-order coefficient alone also gives the three conclusions, as the written note says:
  its part of degree 5 in the rows gives `c(a)·bΓaᵀ = 0`, hence `c = 0`; then degrees 1 and 3 give the two
  product equations. So the paper's sentence is true, and Lean reaches the same conclusion by another route.)
- `hasBlockStep_attention` (`AttentionBlockStep.lean`). Statement: for any `A` with `χ = rmsNorm ε`, analytic
  blocks, block `k` an attention block (`IsAttentionBlock`), `∀ t, sees t t`, `t₁ ≠ t₂`, `sees t₂ t₁`, `2 ≤ d`,
  `d_h ≤ d ≤ H d_h`: `HasBlockStep A dIn dOut k (2 * (H * d_h²))`. As in the docstring. Proof: an explicit real
  point with injective derivative (`exists_injective_fderiv_attentionBlock`), an open condition; the generic
  conditions hold almost everywhere (`ae_linearIndependent`, which uses `d ≥ 2`; `ae_sum_values`; `ae_det_values`,
  which uses `d ≤ H d_h`; `ae_minor`, which uses `d_h ≤ d`), so some weights satisfy all of them; the write has
  rank `d`; then for every regular `θ` with these weights: `headsLHS_of_suffixFlat` → `headsLHS_eq_zero_of_headWeights`
  → `headsStep_of_free` → `factor_of_mul_add` (factors with a left and a right inverse), which puts
  `(η_R + Z R, η_W - W Z')` in the range of `headSpace`, of dimension at most `2 H d_h²` (`finrank_headSpace_le`).
- `finrank_le_funDim_of_blockStep` (`Rank.lean`). Statement: `Regular A θ`, `finrank (V ℓ) ≤ s ℓ` and
  `BlockStep A θ ℓ (V ℓ)` for all `ℓ` imply `P ≤ funDim A 0 θ + ((L+1) d(d-1)/2 + ∑ s_ℓ)`. As in the docstring.
  Proof: downward induction on the hidden state (`claimRMS_last` at the readout, then one `BlockStep` per block);
  every flat direction lies in the range of a linear map from `(antisymmetric d)^{L+1} × ∏ V ℓ`
  (`suffixFlat_of_flat_at_write_rmsNorm` at the embedding); `funDim_add_finrank_flat'` (which needs no
  differentiability hypothesis) and `finrank_antisymmetric` give the count.
- `ae_finrank_le_funDim_of_hasBlockStep` (`Rank.lean`). Statement: `HasBlockStep A dIn dOut ℓ (s ℓ)` for all `ℓ`,
  `d ≤ d_in`, `d ≤ d_out` imply the same inequality for `μ`-almost every `θ`. As in the docstring. Proof: one
  regular `θ₀` from the weights of all blocks, the previous theorem at `θ₀`, and `ae_funDim_ge` (the functional
  dimension at almost every parameter is at least that at any given parameter, by analyticity).

The final theorems combine this lower bound with the upper bounds
`ae_funDim_add_le_skipless_attentionMlp_rmsNorm` / `…attentionGated…` (older files; same three axioms) by
`le_antisymm`, and the exact gain with `ae_funDim_attention{Mlp,Gated}_residual_rmsNorm_eq_add_of_skipless`.

Small remark (documentation only): the header of `DepthMixed/BlockStep.lean` writes
"`HasBlockStep A ε dIn dOut k s`", but the definition has no argument `ε` (`HasBlockStep A dIn dOut k s`).

## Check 5 — Independent numerical value: PASS

My own script (written from the Lean definitions only; no earlier script was read): forward pass in NumPy,
Jacobian in all parameters by the complex-step derivative (step 1e-30; checked against central differences on
three columns), random Gaussian weights (standard deviation 0.8) and inputs, `ε = 1` unless stated, a batch
with about three times as many output coordinates as parameters, singular values in double precision.
Rank = number of singular values above 1e-12 times the largest. `s[k]` is the k-th singular value.

| network (blocks in order) | P | skipless: predicted / rank | s[pred] | s[pred+1] | residual: predicted / rank | s[pred] | s[pred+1] |
|---|---|---|---|---|---|---|---|
| d=2, T=2, causal, attention (2 heads × 1), GELU(2) — the Lean instance, seed 0 | 32 | 25 / 25 | 5.5e-06 | 2.9e-16 | 27 / 27 | 6.1e-04 | 2.5e-16 |
| the same, seeds 1–7 | 32 | 25 / 25 (7 of 7) | 5.0e-10 … 1.4e-04 | ≤ 4.7e-16 | 27 / 27 (7 of 7) | 6.8e-06 … 3.7e-03 | ≤ 7.3e-16 |
| d=2, T=2, causal, attention (2 × 1), SwiGLU(2) — second Lean instance, seeds 0–5 | 36 | 27 / 27 (6 of 6) | 1.0e-10 … 1.2e-06 | ≤ 3.3e-16 | 29 / 29 (6 of 6) | 6.9e-06 … 2.0e-03 | ≤ 1.1e-15 |
| d=4, T=3, causal, attention (2 × 2), GELU(5) | 136 | 102 / 102 | 1.0e-06 | 4.3e-15 | 114 / 114 | 5.7e-02 | 2.7e-15 |
| the same, no mask | 136 | 102 / 102 | 9.1e-07 | 5.6e-15 | 114 / 114 | 5.6e-02 | 3.5e-15 |
| the same, window (each token sees itself and the one before) | 136 | 102 / 102 | 8.9e-07 | 4.8e-15 | 114 / 114 | 4.6e-02 | 3.0e-15 |
| d=4, T=3, GELU(5), attention; causal / no mask | 136 | 102 / 102 | 8.1e-04 / 1.3e-03 | ≤ 4.4e-15 | 114 / 114 | 3.0e-02 / 3.2e-02 | ≤ 4.4e-15 |
| attention, tanh(5); causal / no mask | 136 | 102 / 102 | 5.4e-07 / 6.1e-07 | ≤ 5.3e-15 | 114 / 114 | 4.3e-02 / 4.0e-02 | ≤ 3.2e-15 |
| attention, SwiGLU(5); causal / no mask | 156 | 117 / 117 | 6.7e-07 / 8.6e-07 | ≤ 6.4e-15 | 129 / 129 | 7.8e-02 / 7.9e-02 | ≤ 4.6e-15 |
| GeGLU(5), attention; causal / no mask | 156 | 117 / 117 | 1.4e-05 / 1.4e-05 | ≤ 4.3e-15 | 129 / 129 | 4.1e-02 / 5.3e-02 | ≤ 4.8e-15 |
| attention, attention; causal / no mask | 160 | 110 / 110 | 3.8e-07 / 4.6e-07 | ≤ 7.5e-15 | 122 / 122 | 1.2e-01 / 1.9e-01 | ≤ 6.1e-15 |
| attention, GELU(4), attention; causal / no mask | 192 | 136 / 136 | 6.9e-07 / 7.2e-07 | ≤ 1.2e-14 | 154 / 154 | 9.0e-02 / 9.3e-02 | ≤ 8.8e-15 |
| attention alone (L = 1); causal / no mask | 96 | 68 / 68 | 1.6e-06 / 1.6e-06 | 2.9e-15 | 74 / 74 | 8.6e-02 / 1.2e-01 | ≤ 2.6e-15 |
| attention, GELU(5), causal, ε = 0.1 | 136 | 102 / 102 | 5.8e-05 | 2.4e-14 | 114 / 114 | 4.6e-02 | 5.5e-15 |
| attention, GELU(5), causal, d_in = d_out = 6 | 152 | 118 / 118 | 3.0e-04 | 5.8e-15 | 130 / 130 | 4.7e-02 | 3.7e-15 |
| attention with 3 heads × 2 (H d_h = 6 > d), GELU(5), causal | 168 | 126 / 126 | 1.5e-03 | 7.1e-15 | 138 / 138 | 1.8e-02 | 5.0e-15 |

34 of 34 networks have the predicted rank, without and with skips. Two things to know about these numbers:

- In the skipless networks the last nonzero singular value is small (1e-10 to 1e-3, against a largest value of
  0.4 to 120), but it stands 6 to 12 orders of magnitude above the next one, which is rounding noise.
  With my first tolerance (1e-9 relative) one seed of the smallest instance counted 24 in place of 25
  (s[25] = 5.0e-10, s[26] = 3.2e-16, s[1] = 6.4); with the tolerance 1e-12, or by the gap, it is 25.
- Contrast outside the hypotheses: with the diagonal mask (no token sees another token), d = 4, T = 3,
  attention then GELU(5), the rank is 60 skipless and 82 residual, not 102 and 114. So "some token sees another"
  is needed, and the paper's scope has it.

## Check 6 — The paper's words against the Lean statements: PASS, nothing false or unproved in the five places

- **Theorem 5 (`thm:skipless`)**, last sentence: "Under pre-RMSNorm it also holds when attention blocks stand
  among these, in any number and any order, or alone, if every token attends to itself and the scores have no
  position bias and no rotary embedding." Proved: the four `…_skipless_rmsNorm` theorems. "Among these" with
  "all MLP blocks are of one kind" (scope) = one `σ`; "or alone" = all `hid ℓ` empty; "every token attends to
  itself" = `hrefl`; "some token attends to another" comes from the scope, and Lean needs it (`t₁ ≠ t₂`,
  `sees t₂ t₁`); "no position bias and no rotary embedding" = `Arch.attention`. The value
  `P − (L+1) d(d−1)/2 − layer symmetries`, with layer symmetries = `2 d_h²` per head plus one per hidden unit of
  SwiGLU and GeGLU blocks, is the Lean value. Lean is more general than the scope in the widths
  (`d_h ≤ d ≤ H d_h`, widths that may differ between blocks).
- **Corollary 6 (`cor:gain`)**: "They raise it by exactly these numbers in the cases of equality of Theorem 5."
  For the new case this is the four `…_residual_rmsNorm_eq_add` theorems: exactly `L d(d−1)/2`.
- **Table 2**, rows with the star ("no skips, any L, with pre-RMSNorm: equality for analytic*" and "added by the
  skips, any L, with pre-RMSNorm: exactly L d(d−1)/2, analytic*"), and the caption "The star asks that every token
  attends to itself, with no position bias and no rotary embedding … The statements listed are proved in Lean":
  true for these two rows.
- **Masks paragraph** (Appendix B): "The equality of Theorem 5 with attention blocks asks that every token
  attends to itself, as it does without a mask, with a causal mask and with a sliding window, and we prove it
  for scores without a bias." True, and it is what Lean proves (any relation `sees` with `∀ t, sees t t`).
  The next sentence, "The four results also hold when every head adds a fixed number…", refers to the four
  results named two sentences earlier (Theorem `oneblock`, Theorem `resdepth`, Corollary `localid`, lower bounds
  of Corollary 6), not to the equality of Theorem 5; this reading is forced by the sentence in between, but a
  reader may hesitate (optional change below).
- **Sketch "Attention blocks under pre-RMSNorm"** (Appendix C): each step corresponds to a Lean statement
  (free weights: `headsLHS_eq_zero_of_headWeights`; `π = I`, subtraction, injective derivative, the two product
  equations: `headsStep_of_free`; rank `d_h` of the factors: `factor_of_mul_add` in `hasBlockStep_attention`;
  MLP blocks "whatever blocks follow them": `hasBlockStep_tanh`, `_gelu`, `_swiglu`, `_geglu`, stated for any
  `A` with `χ = rmsNorm ε` and analytic blocks). Two differences of route, neither a false statement:
  (a) "for almost all weights and almost all ξ the rates … are linearly independent over ℚ": Lean proves it for
  almost all weights and for a dense set of `ξ` (a countable intersection of open dense sets); "almost all ξ" is
  also true (a countable union of null sets) but is not what is formalized;
  (b) "Its part of first order in the weight of one token shows…": Lean uses the first, second and third order
  in this weight (`products_of_row`); the first order alone does suffice (checked by hand), so the sentence is
  true.
  The sketch omits one fact that Lean needs: on the ray no row of the limit output `∑_i ξ_{w_i(t)} C_i` vanishes
  (generic `ξ`, and no sum of the `C_i` over a nonempty set of heads is zero). Acceptable in a sketch.
- The `Lean` line before the sketch names `DepthMixed/Theorem.lean`, `DepthMixed/AttentionFree.lean`,
  `DepthMixed/AttentionStep.lean`, `DepthMixed/AttentionBlockStep.lean`: these exist and contain what is said.
  The line for Corollary 6 names `DepthMixed/Theorem.lean` for the exact gain under pre-RMSNorm: correct.

Outside the five places, one sentence that the new result touches (Discussion): "One case is not proved here.
For skipless networks with attention blocks at depth and without normalization, we do not prove that the bound
of Theorem 5 is attained…". Under pre-RMSNorm the equality with attention blocks is proved only when every
token attends to itself and the scores have no position bias and no rotary embedding; the scope also allows a
fixed bias on the scores and masks in which only some token attends to itself. So "one case" is not exact.

## Overall verdict

PASS: the Lean development is sound (three standard axioms, no escape hatch), the eight final theorems state
what is claimed for the paper's scope, they are non-vacuous (Lean proves fd = 25 and 27 at a concrete instance),
the core lemmas prove what their docstrings say, an independent numerical computation gives the predicted rank
in 34 of 34 networks, and nothing in Theorem 5, Corollary 6, Table 2, the masks paragraph or the sketch is
false or unproved.

## Changes

Required: none in the five places checked.

Recommended (exact words):

1. Discussion, first sentences of the paragraph "One case is not proved here." Replace
   "One case is not proved here. For skipless networks with attention blocks at depth and without normalization,
   we do not prove that the bound of Theorem 5 is attained, although the ranks that we compute agree with it."
   by
   "One case is not proved here in full. For skipless networks with attention blocks at depth, we prove that the
   bound of Theorem 5 is attained under pre-RMSNorm, when every token attends to itself and the scores have no
   position bias and no rotary embedding. Without normalization we do not prove it, although the ranks that we
   compute agree with it."
   (Keep the clause on computed ranks only for the case for which ranks were computed.)

Optional, for exact agreement with the formalization:

2. Sketch, "For almost all weights and almost all $\xi$ the rates $r$ of all heads and tokens are linearly
   independent over $\mathbb Q$." → "For almost all weights and a dense set of $\xi$, the rates $r$ of all heads
   and tokens are linearly independent over $\mathbb Q$, and no row of the output of the block vanishes in the
   limit."
3. Sketch, "Its part of first order in the weight of one token shows that…" → "Its parts of first, second and
   third order in the weight of one token show that…" (the Lean route), or leave as it is (true).
4. Masks paragraph, "The four results also hold when every head adds a fixed number…" → "The four results named
   above (not the equality of Theorem 5) also hold when every head adds a fixed number…".
5. Theorem 5, to make it readable without the scope: "if every token attends to itself" → "if every token
   attends to itself (and, as in the scope, some token attends to another token)". With the diagonal mask the
   value is different (rank 60 in place of 102 in my computation), so the scope's condition must not be dropped.
6. Lean documentation: in the header of `DepthMixed/BlockStep.lean`, "`HasBlockStep A ε dIn dOut k s`" →
   "`HasBlockStep A dIn dOut k s`".
7. The `Lean` line of the sketch could also name `DepthMixed/BlockStep.lean` and `DepthMixed/Rank.lean` (the
   step for a block of any kind, and the count), `DepthMixed/AttentionInvertible.lean`,
   `DepthMixed/RaySeparationSq.lean`, and `DepthMixed/MlpTanhStep.lean`, `DepthMixed/MlpGeluStep.lean`,
   `DepthMixed/GatedStep.lean` (the MLP steps whatever the later blocks are).

What I did not check: the proofs inside `MlpTanhStep.lean`, `MlpGeluStep.lean`, `GatedStep.lean`,
`AttentionInvertible.lean` and `RaySeparationSq.lean` were not read line by line (their statements and axioms
were checked, and Lean accepted them); the older files that give the upper bound and the residual value were
checked for axioms only; the parts of Theorem 5 and Corollary 6 that predate this development (the upper bound,
the all-MLP equalities without normalization) were not re-verified here.
