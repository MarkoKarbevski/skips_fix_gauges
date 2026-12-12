# Reader report: Lean statements against the rotary / ALiBi note (12 December 2026)

Status: FINISHED (all 17 rows of the table read; two files outside the table read as well).
Read-only: no file under `skips_fix_gauges/` was changed, nothing was built. Proofs were not judged.
The four files of rows 13 to 16 and the two files outside the table were being edited while I read
them; my verdicts are for the statements as they stood at reading time (about 18:25 to 18:50).

Verdicts: SAME, MORE GENERAL, WEAKER, DIFFERENT, VACUOUS, CANNOT TELL.
**No statement was found DIFFERENT, VACUOUS or false.** The findings are about coverage, one partial
statement, quotations in docstrings, and the draft's lists being out of date.

Abbreviations used below.
- [3T]: tokens `t s₁ s₂` with `s₁ ≠ t`, `s₂ ≠ t`, `sees t t`, `sees t s₁`, `sees t s₂`, `K ℓ t s₁ = R ℓ`,
  `K ℓ t s₂ = R ℓ * R ℓ`, `IsUnit (R ℓ).det`. (`s₁ ≠ s₂` is NOT assumed; `s₁ = s₂` forces `R ℓ = 1`.)
- [hcomm]: every `Γ` with `Γ R ℓ = R ℓ Γ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`.
- [ROT]: `K = rotKernel (R ℓ) pos`, `R ℓ (R ℓ)ᵀ = 1`, `pos t = pos s₁ + 1`, `pos t = pos s₂ + 2`, any bias `b`.
- [STD]: tokens `Fin (n + 3)`, positions `Fin.val`, `sees 2 2`, `sees 2 1`, `sees 2 0`, any bias `b`.
- [DIM]: `2 ≤ d`, `d ≤ d_in`, `d ≤ d_out`. [HEAD]: `d_h ≤ d` and `0 < d_h` in every block.
- [a.e.]: `∀ᵐ θ ∂μ` for a measure `μ` with `IsAddHaarMeasure` (the σ-algebra on `Params` is the Borel one,
  `Generic/Params.lean`), i.e. outside a Lebesgue null set.

## The six questions, in short

1. **The block.** `Arch.attentionPos`: score of `s` for `t` in head `i` is
   `(√d_h)⁻¹ * (∑ k k', q_t[k] * K ℓ t s k k' * k_s[k']) + b ℓ i t s`, i.e. `q_t K(t,s) k_sᵀ/√d_h + b`; the
   `1/√d_h` multiplies the bilinear term only; values are not rotated. With `K = rotKernel R pos`,
   `K t s = R^{pos t} (R^{pos s})ᵀ`: query `n_t W_Q R^t`, key `n_s W_K R^s`, as the note, and equal to
   `R^{t−s}` for orthogonal `R` (`rotKernel_eq_pow`, only for `pos t ≥ pos s`; `rotKernel_rotaryPow` for
   all pairs). Same power, same side, same transpose as equation (1) of the note. Remark: `rotaryPow ϑ 1`
   has the blocks `(cos, −sin; sin, cos)` and multiplies rows on the right, so it is the transpose of the
   matrix of Su et al. acting on columns, i.e. the angles `−ϑ`; this is a fixed swap of the two coordinates
   of every plane and changes neither the class of functions nor any count. A fixed `b ℓ i t s` (any real
   numbers, per head and pair of tokens) is the note's `b_i(t, s)`; ALiBi's `b = −μ_i (t − s)` with a
   causal mask is a special case and has no named instance. The kernel is the same for all heads of a
   block and may differ from block to block; the note fixes one `R` and one `d_h` for all heads, so the
   note's setting is contained (Lean cannot give two heads of one block different rotations or widths,
   and the note does not ask for it).
2. **The counts.** All counts agree with the note. Values are stated additively
   (`fd + (…) = P`), so there is no natural subtraction of `fd`; `d * (d − 1) / 2` and
   `d * (d + 1) / 2` are exact in ℕ (even products; `d ≥ 2` is assumed wherever `d − 1` matters);
   `d * (d − 1)` in `ae_funDimLearned_…` is exact. Found: `2d² + s`, `d² + s`, `d(d−1)/2 + s`,
   `(L+1) d² + s`, `(L+1) d(d−1)/2 + s`, gains `= d²` (one block), `≥ L d²`, `≥ L (d(d−1)/2)`,
   learned skip `+ d(d+1)/2`; `s = ∑_ℓ |H ℓ| * (finrank (commutant (R ℓ)) + d_h²)`; standard angles
   `2m + (2m)²` per head; bias alone `2 * ∑_ℓ |H ℓ| * d_h²`; gated blocks add `∑_ℓ |hid ℓ|`.
3. **The hypotheses.** See the rows. In short: the token hypothesis is the note's "at least three
   tokens" on the two masks of the note and more general on other masks; [a.e.] is "generic" in the
   sense of Section 2 of the paper (Lebesgue null set) and weaker than the sense of its Appendix B (zero
   set of a nonzero analytic function); [DIM] is the paper's; [HEAD] is the paper's (`d_h ≤ d`), with
   `0 < d_h` made explicit; `H d_h ≥ d` appears exactly where the note has it (part (i), and every
   gain); `ε > 0` is `hε : 0 < ε` in every value under pre-RMSNorm. [3T] and [hcomm] are met by rotary
   embeddings with an orthogonal `R` (by `rotKernel_eq_pow` with `m = 1, 2` and `commute_rotKernel`) and
   by no kernel (`K = 1`, `R = 1`, `s₁ = s₂`: two tokens are enough, and `finrank (commutant 1) = d_h²`
   gives `2 d_h²` per head). No hypothesis is impossible to satisfy. With two tokens and `R ≠ 1` the
   hypotheses cannot hold (`s₁ = s₂` forces `R = R²`), which is the note's exclusion of two tokens under
   rotary embeddings. No conclusion is trivially true except the gains at `L = 0`.
4. **The standard angles.** `standardAngle m j = 10000 ^ (−(2 j) / (2 m))`, `j = 0, …, m − 1`, `d_h = 2m`:
   the note's `10000^{−2(j−1)/d_h}`, `j = 1, …, d_h/2`, renumbered. `sin ϑ_c ≠ 0` and pairwise different
   `cos ϑ_c` follow from "pairwise distinct angles in `(0, π)`" and are weaker (they also allow angles
   outside `(0, π)`); the conclusion `c_R = d_h` is the note's.
5. **Coverage.** Lists (b) at the end.
6. **Degenerate cases.** `L = 0`: the depth statements read `fd + d² = P`, `fd + d(d−1)/2 = P` for
   `x ↦ χ(xE) D`, and the gains read `fd ≤ fd`; true, and trivial for the gains. A block with no heads:
   allowed in the values at depth (it contributes `0` parameters and `0` to `s`), excluded from the gains
   and from one block by `d ≤ H d_h`, and from the learned skip by `[Nonempty (H 0)]`. `d_h = 0`: excluded
   by `0 < d_h` at depth and by `2 ≤ d ≤ H d_h` for one block; allowed in the upper bounds with skips,
   where it contributes `0`. Empty token type: excluded wherever a token `t` is given; allowed in the
   upper bounds, where `fd = 0` and the count is at most `P` under the stated width hypotheses (the gated
   bounds need `[Nonempty d]`, which is assumed). `m = 0`: `standardAngle 0` has no values and
   `finrank_commutant_rotaryPow_standard 0` reads `0 = 0`; the theorems exclude it by `0 < m ℓ`, or by
   `2 ≤ d ≤ H * (2 m)`, or by `Hn * (2 m) = d`. Nothing becomes false.

## Row by row

### Row 1. Setting (Section 2): the rotary score, the fixed bias
- `posScores` — SAME — entry `(t, s)` is `c * (q_t ⬝ᵥ (K t s *ᵥ k_s)) + b t s`.
- `attentionPosBlock` — SAME — `c = (√d_h)⁻¹`, weights row by row, output `P_i h (W_V W_O)`; values not rotated.
- `Arch.attentionPos` — MORE GENERAL — any fixed kernel `K ℓ t s` (one per block, shared by its heads) and any fixed `b ℓ i t s`; rotary and ALiBi are cases. No instance with `b = −μ_i (pos t − pos s)`.
- `rotKernel` — SAME — `R ^ pos t * (R ^ pos s)ᵀ`; `pos : T → ℕ` is any map (the note: positions `1, …, T`; only differences enter for orthogonal `R`).
- `rotKernel_eq_pow` — WEAKER — `= R ^ m` only under `pos t = pos s + m` (key not after the query) and `R * Rᵀ = 1`; the note's `R^{t−s}` for `s` after `t` (no mask) has no statement for a general orthogonal `R`. Not needed by the theorems.
- `Params.toPos` — SAME — same matrices; `P` is unchanged, the kernel and the bias are not parameters.
- `Params.ofPos` — SAME — inverse of the above.
- `Params.posEquiv` — SAME — linear equivalence of the two parameter spaces.

### Row 2. Section 2, the layer symmetries (`c_R + d_h²` per head)
- `commutant` — SAME — `{Γ | Γ * R = R * Γ}` as a subspace.
- `eval_headsQK_toPos` — MORE GENERAL — any kernel; hypothesis: `Kq ℓ i` commutes with `K ℓ t s` for seen pairs (the note: `Γ ∈ C(R)`); any depth, `χ`, stream matrices.
- `eval_headsVO_toPos` — MORE GENERAL — every invertible matrix, any kernel.
- `headDirQK_toPos_mem_flat` — MORE GENERAL — the direction `(W_Q Γ, −W_K Γᵀ)` is flat under the same commutation.
- `headDirVO_toPos_mem_flat` — MORE GENERAL — no hypothesis on `Γ'`.
- `insideBlocks_headDirQK_toPos` — MORE GENERAL — the same symmetry as a curve that keeps every block map (not a sentence of the note; used by the bounds).
- `insideBlocks_headDirVO_toPos` — MORE GENERAL — as above.
- `attnPos_part` — MORE GENERAL — a space of dimension `∑_ℓ |H ℓ| * (finrank (commutant (R ℓ)) + d_h²)` inside the span of the symmetry directions, when queries and values have rank `d_h`; [hcomm] in one direction only, so it is a lower count of symmetries for any `R` compatible with `K` (the note's count for `R` the rotation).

### Row 3. Section 1 and 2: "For the standard angles `c_R = d_h`"
- `finrank_commutant_rotaryPow` — MORE GENERAL — `= 2 * |pl|` under `sin ϑ_c ≠ 0` and pairwise different `cos ϑ_c`, weaker than "pairwise distinct angles in `(0, π)`".
- `standardAngle` — SAME — `10000 ^ (−(2 j) / (2 m))`, `j : Fin m`; the note's angles with `j` shifted by one.
- `sin_standardAngle_ne_zero` — SAME — "The standard angles … lie in `(0, 1]`".
- `cos_standardAngle_ne` — SAME — "The standard angles are distinct".
- `finrank_commutant_rotaryPow_standard` — SAME — `= 2 * m = d_h` (reads `0 = 0` for `m = 0`).
- `rotaryPow_one_mul_transpose` — SAME — the rotary matrix is orthogonal.
- `rotKernel_rotaryPow` — SAME — kernel `= rotaryPow ϑ (pos t − pos s)` for all pairs (orientation: see question 1).

### Row 4. Step 1 of the proof
- `exists_cobDir_add_headDir_of_keeps_pos` — WEAKER (a part of Step 1) — for any invertible `R` (more general than orthogonal): a direction with `dAttnScoreK θ η i R = 0`, `dAttnScoreK θ η i (R * R) = 0`, `dAttnValue θ η i = 0` is `cobDir θ X + headDirQK θ Γ + headDirVO θ Γ'` with `Γ 0 i * R = R * Γ 0 i` and two matrices `X 0`, `X 1`. The note's hypothesis `D_θ M η = 0` and its clauses "In the residual network `X = Y`", "they are independent", "their space has dimension …" are not in this statement (they are in `flat_attentionPos_oneBlock_residual` and in the `funDim_…` statements of row 7).

### Row 5. Step 2 (a) equal tokens, (b) one score
- `attnFamilyPos` — MORE GENERAL — heads given by matrices `B_j(t, s)`, numbers `β_j(t, s)`, `C_j`.
- `attnFamilyPos_equal_tokens` — SAME — output `u ᵥ* ∑ j, C j` at a token that sees some token.
- `attnFamilyPos_rigid_sum` — SAME — `dM + ∑ j, dC j = 0` (the note's `D_θ K η = 0`).
- `attnFamilyPos_rigid_score` — MORE GENERAL — any pair `s ≠ t` with `sees t t`, `sees t s`; with biases `β` (the note's `k` becomes a constant per head); hypothesis `∃ v` with `B_j(t,s) v` nonzero, pairwise non-collinear, `v C_j ≠ 0` in place of "generic `z`".
- `flat_attentionPos_oneBlock_keeps_sum` — SAME — (a) for the one block, any stream matrix `S 0`.
- `flat_attentionPos_oneBlock_keeps_score` — MORE GENERAL — (b) for the one block, any kernel and bias, the matrix `K 0 t s` in place of `R^m`.

### Row 6. Generic parameters (the key replacement `W_K ↦ W_K (R^m)ᵀ`)
The table says "Section 3"; the sentence is in Section 4, Step 2 (b).
- `OneBlockGenericAttentionPos` — SAME — ranks of Step 1, and for `R` and for `R * R` a `v` as in Step 2 (b).
- `ae_oneBlockGenericAttentionPos` — SAME — [a.e.], [DIM], `d_h ≤ d`, `d ≤ H d_h`, `IsUnit R.det`.
- `SmallWritesGenericAttentionPos` — SAME — the same conditions for the heads of all blocks together (no rank of all queries: Lemma A.27 has blocks of any width).
- `ae_smallWritesGenericAttentionPos` — SAME — [a.e.], [DIM], [HEAD].
- `SmallWritesGenericAttentionPosRMS` — SAME — the same "with `E` and `D` replaced by the identity".
- `ae_smallWritesGenericAttentionPosRMS` — SAME — [a.e.], [DIM], [HEAD].

### Row 7. Theorem 1 (i): `P − 2d² − s_R`, `P − d² − s_R`, gain exactly `d²`
- `flat_attentionPos_oneBlock_skipless` — MORE GENERAL — [3T], conditions of the proof: a flat direction is one of Step 1 with `Γ` commuting with `R`.
- `flat_attentionPos_oneBlock_residual` — MORE GENERAL — the same with one `X` for `h_0` and `h_1`.
- `funDim_attentionPos_oneBlock` — MORE GENERAL — `fd 0 + (2 * d² + H * (finrank (commutant R) + d_h²)) = P` under [3T], [hcomm], conditions of the proof.
- `funDim_attentionPos_oneBlock_residual` — MORE GENERAL — `fd 1 + (d² + H * (…)) = P`.
- `ae_funDim_attentionPos_oneBlock` — MORE GENERAL — the same [a.e.], with [DIM], `d_h ≤ d`, `d ≤ H d_h` (the hypotheses of B.1 (i)).
- `ae_funDim_attentionPos_oneBlock_residual` — MORE GENERAL — as above with the skip.
- `ae_funDim_attentionPos_oneBlock_residual_eq_add` — MORE GENERAL — `fd 1 = fd 0 + d²` [a.e.].
- `ae_funDim_attentionRotary_oneBlock` — SAME — [ROT]; the token hypothesis is "at least three tokens" for the causal mask and for no mask (`t` the third token) and allows other masks and positions; a position bias is allowed in addition.
- `ae_funDim_attentionRotary_oneBlock_residual` — SAME — as above with the skip.
- `ae_funDim_attentionRotary_oneBlock_residual_eq_add` — SAME — "the skip raises the functional dimension by exactly `d²`".
- `ae_funDim_attentionRotaryPow_oneBlock` — MORE GENERAL — [STD], angles with `sin ≠ 0` and different `cos`: `fd 0 + (2 d² + H * (2|pl| + (2|pl|)²)) = P`.
- `ae_funDim_attentionRotaryPow_oneBlock_residual` — MORE GENERAL — with the skip.
- `ae_funDim_attentionRotaryStandard_oneBlock` — SAME — [STD], standard angles: `2 * m + (2 * m) ^ 2` per head, `c_R = d_h`.
- `ae_funDim_attentionRotaryStandard_oneBlock_residual` — SAME — with the skip.
"Both satisfy the equality condition" has no statement of its own: it is these values together with the bounds of row 8.

### Row 8. Section 6, the upper bounds with `s_R` (attention; attention with MLP blocks)
All sixteen: the bound of Theorem A.17 (ii) with `s = ∑_ℓ |H ℓ| * (finrank (commutant (R ℓ)) + d_h²)`,
[hcomm] in one direction (enough for a bound), for every real `ε` (the note: `ε > 0`; for `ε ≤ 0` see (c)).
- `funDim_add_le_skipless_attentionPos` — MORE GENERAL — `fd 0 + ((L + 1) * d² + s) ≤ P` when `E` and every write have rank `d`, queries and values rank `d_h`.
- `funDim_add_le_residual_attentionPos` — MORE GENERAL — `fd 1 + (d² + s) ≤ P`; no rank of the writes.
- `funDim_add_le_skipless_attentionPos_rmsNorm` — MORE GENERAL — `(L + 1) * (d * (d − 1) / 2) + s`.
- `funDim_add_le_residual_attentionPos_rmsNorm` — MORE GENERAL — `d * (d − 1) / 2 + s`.
- `ae_funDim_add_le_skipless_attentionPos` — MORE GENERAL — [a.e.], `d ≤ d_in`, `d_h ≤ d`, `d ≤ H d_h`.
- `ae_funDim_add_le_residual_attentionPos` — MORE GENERAL — [a.e.], `d ≤ d_in`, `d_h ≤ d` only.
- `ae_funDim_add_le_skipless_attentionPos_rmsNorm` — MORE GENERAL — as the skipless one.
- `ae_funDim_add_le_residual_attentionPos_rmsNorm` — MORE GENERAL — as the residual one.
- `funDim_add_le_skipless_attentionPosMlp` — MORE GENERAL — the same for the sum architecture (heads and hidden units in one block), any activation `σ`.
- `funDim_add_le_residual_attentionPosMlp` — MORE GENERAL — as above.
- `funDim_add_le_skipless_attentionPosMlp_rmsNorm` — MORE GENERAL — as above.
- `funDim_add_le_residual_attentionPosMlp_rmsNorm` — MORE GENERAL — as above.
- `ae_funDim_add_le_skipless_attentionPosMlp` — MORE GENERAL — width hypothesis `d ≤ H d_h + d_hidden` in every block.
- `ae_funDim_add_le_residual_attentionPosMlp` — MORE GENERAL — no width hypothesis.
- `ae_funDim_add_le_skipless_attentionPosMlp_rmsNorm` — MORE GENERAL — as above.
- `ae_funDim_add_le_residual_attentionPosMlp_rmsNorm` — MORE GENERAL — as above.

### Row 9. Section 6, the upper bounds, attention with gated blocks
All eight: as row 8 with `s = ∑_ℓ |H ℓ| * (c_ℓ + d_h²) + ∑_ℓ |hid ℓ|` (one rescaling per gated unit, the paper's count).
- `funDim_add_le_skipless_attentionPosGated` — MORE GENERAL — extra hypothesis: every value column of the gated units is nonzero.
- `funDim_add_le_residual_attentionPosGated` — MORE GENERAL — as above.
- `funDim_add_le_skipless_attentionPosGated_rmsNorm` — MORE GENERAL — as above, any `ε`.
- `funDim_add_le_residual_attentionPosGated_rmsNorm` — MORE GENERAL — as above.
- `ae_funDim_add_le_skipless_attentionPosGated` — MORE GENERAL — [a.e.], `[Nonempty d]`, `d ≤ d_in`, `d_h ≤ d`, `d ≤ H d_h + d_hidden`.
- `ae_funDim_add_le_residual_attentionPosGated` — MORE GENERAL — [a.e.], `[Nonempty d]`, `d ≤ d_in`, `d_h ≤ d`.
- `ae_funDim_add_le_skipless_attentionPosGated_rmsNorm` — MORE GENERAL — as above.
- `ae_funDim_add_le_residual_attentionPosGated_rmsNorm` — MORE GENERAL — as above.

### Row 10. Theorem 2, attention blocks, no normalization
- `headScoreK` — SAME — `E W_Q M W_Kᵀ Eᵀ / √d_h`, the note's `B_i^{(m)}` for `M = R^m`.
- `smallWritesLimit_eq_zero_attentionPos` — MORE GENERAL — [3T]: a flat direction of `J_0` has `η_E = E X`, `η_D = −X D` and head directions with `Γ ℓ i * R ℓ = R ℓ * Γ ℓ i`.
- `eventually_funDim_smallWrites_attentionPos` — MORE GENERAL — Lemma A.27: `∀ᶠ τ in 𝓝[≠] 0`, `fd 1 (θ_τ) + (d² + s) = P`, [3T], [hcomm].
- `ae_eventually_funDim_smallWrites_attentionPos` — MORE GENERAL — the same [a.e.], [DIM], [HEAD]; blocks of any width, any numbers of heads.
- `ae_funDim_attentionPos_residual` — MORE GENERAL — Theorem 4.7: `fd 1 + (d² + s) = P` [a.e.]; no `H d_h ≥ d` (as Lemma A.27; the scope of Theorem 4.7 has `H d_h = d`).
- `ae_funDim_attentionPos_residual_ge_add` — MORE GENERAL — `fd 0 + L * d² ≤ fd 1` with `d ≤ H d_h` in every block.
- `ae_funDim_attentionRotary_residual` — SAME — [ROT]; the rotation may differ from block to block (more than the note).
- `ae_funDim_attentionRotary_residual_ge_add` — SAME — gain `≥ L d²`.
- `ae_funDim_attentionRotaryPow_residual` — MORE GENERAL — [STD], general angles per block, `0 < |pl ℓ|`.
- `ae_funDim_attentionRotaryStandard_residual` — SAME — [STD], `m ℓ > 0`, `2 m ℓ ≤ d`: `∑_ℓ H_ℓ (2 m_ℓ + (2 m_ℓ)²)`.
- `ae_funDim_attentionRotaryStandard_residual_ge_add` — SAME — gain `≥ L d²`.
- `ae_funDim_attentionRotaryStandard_residual_of_width` — SAME — `Hn` heads, `Hn * (2 m) = d`: `fd + (d² + L * (d + d * (2 m))) = P`; checked: `Hn (2m + (2m)²) = d + d·2m`.

### Row 11. Theorem 2 under pre-RMSNorm with `ε > 0`; Theorem 1 (ii) is `L = 1`
- `headScoreModelK` — SAME — `W_Q M W_Kᵀ / √d_h` on the model space.
- `smallWritesLimitNorm_eq_zero_attentionPos_rmsNorm` — MORE GENERAL — `0 < ε`, [3T]: `η_E = E Y`, `η_D = −Y D`, `Yᵀ = −Y`, head directions with `Γ` commuting with `R ℓ`.
- `eventually_funDim_smallWrites_attentionPos_rmsNorm` — MORE GENERAL — `fd 1 (θ_τ) + (d * (d − 1) / 2 + s) = P` for small `τ ≠ 0`.
- `ae_eventually_funDim_smallWrites_attentionPos_rmsNorm` — MORE GENERAL — the same [a.e.].
- `ae_funDim_attentionPos_residual_rmsNorm` — MORE GENERAL — `fd 1 + (d * (d − 1) / 2 + s) = P` [a.e.], [DIM], [HEAD], no `H d_h ≥ d` (as B.1 (ii)).
- `ae_funDim_attentionPos_residual_rmsNorm_ge_add` — MORE GENERAL — `fd 0 + L * (d * (d − 1) / 2) ≤ fd 1` with `d ≤ H d_h`.
- `ae_funDim_attentionRotary_residual_rmsNorm` — SAME — [ROT].
- `ae_funDim_attentionRotary_residual_rmsNorm_ge_add` — SAME.
- `ae_funDim_attentionRotaryStandard_residual_rmsNorm` — SAME — [STD].
- `ae_funDim_attentionRotaryStandard_residual_rmsNorm_ge_add` — SAME.

### Row 12. Theorem 1 (iii): learned skip, full or upper triangular, `d(d+1)/2` more than (ii)
- `noSymmetricPart_attentionPos_rmsNorm` — MORE GENERAL — Step 4 for any kernel and bias: `0 < ε`, `E` of rank `d`, some token sees a token, `∑_i W_V W_O ≠ 0`.
- `funDimLearned_attentionPos_rmsNorm_eq_residual_add` — MORE GENERAL — at one `(θ, A)`, `A` invertible, `E`, `D` of rank `d`: `fdLearned (θ, A) = fd 1 θ + d * (d + 1) / 2`; no hypothesis on `K` (see (c)).
- `funDimLearnedTri_attentionPos_rmsNorm_eq_residual_add` — MORE GENERAL — the same for an invertible upper triangular skip.
- `ae_funDimLearned_attentionPos_rmsNorm` — MORE GENERAL — [a.e.] in `(θ, A)`: `fdLearned + (d * (d − 1) + s) = P + d²`, i.e. `P + d − s`, which is part (ii) plus `d(d+1)/2`; hypotheses of part (ii) and `[Nonempty (H 0)]`.
- `ae_funDimLearned_attentionPos_rmsNorm_eq_residual_add` — SAME — `∀ᵐ p ∂μ, ∀ᵐ θ' ∂ν, fdLearned p = fd 1 θ' + d * (d + 1) / 2`.
- `ae_funDimLearnedTri_attentionPos_rmsNorm` — MORE GENERAL — `fdTri + (d * (d − 1) / 2 + s) = P + d * (d + 1) / 2`, again `P + d − s`.
- `ae_funDimLearnedTri_attentionPos_rmsNorm_eq_residual_add` — SAME — as the full skip.
All seven are stated for a general kernel under [3T], [hcomm]; there is no named instance for `rotKernel` or for the standard angles (the instance is immediate from `rotKernel_eq_pow` and `commute_rotKernel`, but it is not a theorem).

### Row 13. Theorem 2 with tanh and GELU blocks, no normalization (in work; statements compared)
`Arch.attentionPosMlp` is the sum of the two architectures: every block has heads `H ℓ` and hidden units `hid ℓ` side by side. The note's "attention blocks in any order with the MLP blocks" is the case where one of the two is empty in each block; a block without heads still needs a nonempty `dh ℓ` with `d_h ≤ d` ([HEAD]), which can always be chosen.
- `Arch.attentionPosMlp` — MORE GENERAL — see above.
- `smallWritesLimit_eq_zero_attentionPosMlp` — MORE GENERAL — [3T], any activation with `UnitsRigid`: heads as in row 10, reads and writes of the hidden units vanish.
- `eventually_funDim_smallWrites_attentionPosMlp` — MORE GENERAL — `fd 1 (θ_τ) + (d² + s) = P` (hidden units add nothing to `s`), `σ` analytic and `UnitsRigid`.
- `ae_smallWritesGeneric_attentionPosMlp` — SAME — both sets of conditions [a.e.], [DIM], [HEAD], blocks of any widths.
- `ae_funDim_attentionPosMlp_residual` — MORE GENERAL — the value [a.e.] for any such activation.
- `ae_funDim_attentionPosMlp_residual_ge_add` — MORE GENERAL — `fd 0 + L * d² ≤ fd 1` with `d ≤ H d_h + d_hidden`.
- `ae_funDim_attentionPos_tanh_residual` — MORE GENERAL — `Real.tanh`, general kernel, [3T], [hcomm].
- `ae_funDim_attentionPos_gelu_residual` — MORE GENERAL — `gelu`, as above.
- `ae_funDim_attentionRotaryStandard_gelu_residual` — SAME — [STD], standard angles, GELU blocks.
- `ae_funDim_attentionRotaryStandard_gelu_residual_ge_add` — SAME — gain `≥ L d²`.

### Row 14. Theorem 2 with tanh and GELU blocks, pre-RMSNorm with `ε > 0` (in work)
- `smallWritesLimitNorm_eq_zero_attentionPosMlp_rmsNorm` — MORE GENERAL — as row 13 with `Y` antisymmetric; `UnitsRigid σ σ' d d _` (model space).
- `eventually_funDim_smallWrites_attentionPosMlp_rmsNorm` — MORE GENERAL — `d * (d − 1) / 2 + s`.
- `ae_smallWritesGeneric_attentionPosMlp_rmsNorm` — SAME.
- `ae_funDim_attentionPosMlp_residual_rmsNorm` — MORE GENERAL.
- `ae_funDim_attentionPosMlp_residual_rmsNorm_ge_add` — MORE GENERAL — `fd 0 + L * (d * (d − 1) / 2) ≤ fd 1`.
- `ae_funDim_attentionPos_tanh_residual_rmsNorm` — MORE GENERAL.
- `ae_funDim_attentionPos_gelu_residual_rmsNorm` — MORE GENERAL.
- `ae_funDim_attentionRotaryStandard_gelu_residual_rmsNorm` — SAME.
- `ae_funDim_attentionRotaryStandard_gelu_residual_rmsNorm_ge_add` — SAME.

### Row 15. Theorem 2 with SwiGLU and GeGLU blocks, no normalization (in work)
`s` gains `∑_ℓ |hid ℓ|` (the rescaling of the value of every gated unit), as in the paper.
- `Arch.attentionPosGated` — MORE GENERAL — sum architecture, as row 13.
- `smallWritesLimit_eq_zero_attentionPosGated` — MORE GENERAL — heads as row 10; gated units: gate reads `0`, value reads `−α` times and writes `α` times themselves.
- `eventually_funDim_smallWrites_attentionPosGated` — MORE GENERAL — `fd 1 (θ_τ) + (d² + (s_heads + ∑ |hid ℓ|)) = P`.
- `ae_smallWritesGeneric_attentionPosGated` — SAME.
- `ae_funDim_attentionPosGated_residual` — MORE GENERAL — any gate with `GatedUnitsRescale`.
- `ae_funDim_attentionPosGated_residual_ge_add` — MORE GENERAL.
- `ae_funDim_attentionPos_swiglu_residual` — MORE GENERAL — gate `silu`, general kernel.
- `ae_funDim_attentionPos_geglu_residual` — MORE GENERAL — gate `gelu`.
- `ae_funDim_attentionRotaryStandard_swiglu_residual` — SAME.
- `ae_funDim_attentionRotaryStandard_swiglu_residual_ge_add` — SAME.

### Row 16. Theorem 2 with SwiGLU and GeGLU blocks, pre-RMSNorm with `ε > 0` (in work)
- `smallWritesLimitNorm_eq_zero_attentionPosGated_rmsNorm` — MORE GENERAL.
- `eventually_funDim_smallWrites_attentionPosGated_rmsNorm` — MORE GENERAL — `d * (d − 1) / 2 + (s_heads + ∑ |hid ℓ|)`.
- `ae_smallWritesGeneric_attentionPosGated_rmsNorm` — SAME.
- `ae_funDim_attentionPosGated_residual_rmsNorm` — MORE GENERAL.
- `ae_funDim_attentionPosGated_residual_rmsNorm_ge_add` — MORE GENERAL.
- `ae_funDim_attentionPos_swiglu_residual_rmsNorm` — MORE GENERAL.
- `ae_funDim_attentionPos_geglu_residual_rmsNorm` — MORE GENERAL.
- `ae_funDim_attentionRotaryStandard_swiglu_residual_rmsNorm` — SAME.
- `ae_funDim_attentionRotaryStandard_swiglu_residual_rmsNorm_ge_add` — SAME.

### Row 17. Theorem 3 (a fixed bias on the scores; `2 d_h²` per head; at least two tokens)
All six: `K = fun _ _ _ => 1`, any `b`, any mask, a token `t` with `sees t t` and `sees t s`, `s ≠ t` (two tokens).
- `ae_funDim_attentionBias_oneBlock` — SAME — B.1 (i) without bias vectors, skipless: `fd 0 + (2 * d² + 2 * (H * d_h²)) = P`.
- `ae_funDim_attentionBias_oneBlock_residual` — SAME — `fd 1 + (d² + 2 * (H * d_h²)) = P`.
- `ae_funDim_attentionBias_residual` — SAME — Theorem 4.7: `fd 1 + (d² + 2 * ∑_ℓ H_ℓ d_h²) = P`.
- `ae_funDim_attentionBias_residual_ge_add` — SAME — gain `≥ L d²` with `d ≤ H d_h`.
- `ae_funDim_attentionBias_residual_rmsNorm` — SAME — `d * (d − 1) / 2 + 2 * ∑_ℓ H_ℓ d_h²`, `0 < ε`.
- `ae_funDim_attentionBias_residual_rmsNorm_ge_add` — SAME.
The table's remark is right that [3T] with `R = 1`, `s₁ = s₂` gives the bias case of rows 10 to 16 and 12 on two tokens. Parts of Theorem 3 without a statement: list (b).

### Files not in the table (created after the draft; both in work)
- `Residual/LocalIdentifiabilityAttentionPos.lean` — six statements for "So the network is locally identifiable up to its symmetries (Corollary 4.9)" of Theorem 2, attention blocks only:
  - `exists_cob_heads_of_eval_eq_residual_attentionPos` — MORE GENERAL — at one `θ`, from the equality `fd 1 + (d² + s) = P` and the ranks: every `θ'` near `θ` with the same function is `θ` after `headsQK Kq`, `headsVO Kv` and one `cob G`, all near the identity, `Kq ℓ i` commuting with `R ℓ`.
  - `ae_exists_cob_heads_of_eval_eq_attentionPos_residual` — MORE GENERAL — the same [a.e.] under the hypotheses of `ae_funDim_attentionPos_residual`.
  - `exists_cob_heads_of_eval_eq_residual_attentionPos_rmsNorm` — MORE GENERAL — with one orthogonal `Q`, `0 < ε`.
  - `ae_exists_cob_heads_of_eval_eq_attentionPos_residual_rmsNorm` — MORE GENERAL.
  - `ae_exists_cob_heads_of_eval_eq_attentionRotary_residual` — SAME — [ROT].
  - `ae_exists_cob_heads_of_eval_eq_attentionRotary_residual_rmsNorm` — SAME — [ROT].
- `OneBlock/ResidualRMSZeroAttentionPos.lean` — Theorem B.1 (v) (`ε = 0`) for any kernel and bias:
  - `ae_exists_linearIndependent_rows_attentionPos` — MORE GENERAL (beyond the note) — the condition of the proof [a.e.].
  - `ae_funDimOn_skipless_add_le_attentionPos_oneBlock_residual_rmsNorm_zero` — MORE GENERAL (beyond the note for rotary embeddings; for a bias alone it is the part (v) of "Theorem B.1 … hold as stated" in Theorem 3) — `fdOn 0 + (d * (d − 1) / 2 + 1) ≤ fdOn 1` on the inputs where no normalized row vanishes.

## (a) Findings that are not SAME or MORE GENERAL, most serious first

1. **Theorem 3 is stated in Lean without bias vectors.** "Theorem B.1 for attention blocks … hold as stated" includes B.1 (i) "with or without biases" (values `2d + 2H d_h` lower) and the note's proof speaks of "biases on the queries and keys". `Arch.attentionPos` has no bias vectors, so this part of Theorem 3 has no Lean statement. Likewise the clause of B.1 (iii) for `ε = 0` ("at most `d(d+1)/2 − 1`"). (Coverage, not a wrong statement.)
2. **The draft's two lists are out of date.** "Not stated in Lean: locally identifiable up to its symmetries": it is now stated (with `sorry`) in `Residual/LocalIdentifiabilityAttentionPos.lean`, for attention blocks only; still not stated for networks with MLP or gated blocks. "Not covered by the note: `ε = 0`": Lean now states B.1 (v) with `ε = 0` for any kernel and bias in `OneBlock/ResidualRMSZeroAttentionPos.lean` (with `sorry`). Neither file is in the table.
3. **Docstrings quote sentences that are not in the note** (the text of the 12 December file was searched): `Residual/DepthAttentionPosGeneric.lean` ("Section 3, 'Generic parameters': 'The matrices `B_i^{(m)}` are those of Theorem B.1 … invertible linear map of the parameter space …'"; the note has this in Section 4, Step 2 (b), in other words: "a linear bijection of the weights"); `Residual/DepthAttentionPosDim.lean` ("Let the blocks be attention blocks with rotary embeddings […] at generic parameters the residual network has functional dimension …"); `Residual/DepthAttentionRotary.lean` (the same sentence); `Residual/DepthAttentionPos.lean` ("applied to the heads of all blocks at once"); `OneBlock/LearnedSkipAttentionPos.lean` ("with equal tokens the weights of every head sum to one and the tokens are equal, so head `i` gives every token the output `n C_i` whatever its scores are"). Row 6 of the table repeats the wrong section number ("Section 3"). The statements under these docstrings are not affected.
4. `exists_cobDir_add_headDir_of_keeps_pos` — WEAKER (part of Step 1): the skipless half only; the clause "In the residual network `X = Y`" and the dimension of the space are stated elsewhere (row 7).
5. `rotKernel_eq_pow` — WEAKER: `R^{pos t} (R^{pos s})ᵀ = R^m` only for `pos t = pos s + m`; no statement for a key after the query with a general orthogonal `R` (only for `rotaryPow`, in `rotKernel_rotaryPow`).
6. "Generic" in Theorem 1: Lean has [a.e.] (Lebesgue null set, the definition of Section 2 of the paper), not "outside the zero set of a nonzero analytic function" (the definition in Appendix B of the paper). Weaker than the second, the same as the first.
7. Orientation of the rotary matrix (question 1): `rotaryPow` on rows is the rotation by `−ϑ` of Su et al. on columns. No effect on any statement; said here so that nobody reads it as a discrepancy later.

## (b) Coverage

Sentences of Theorems 1, 2, 3 with no Lean statement:
- Theorem 3: B.1 (i) with bias vectors under a position bias; B.1 (iii), clause for `ε = 0`; Lemma A.27, lines "MLP blocks with biases" and "no embedding, readout, biases or normalization" (if "hold as stated" is meant to include them).
- Theorem 2: local identifiability for networks that also have MLP or gated blocks (for attention blocks only it is now stated, in work); Lemma A.27's line "no embedding, readout, biases or normalization" with rotary attention (the note displays only the first two lines, so this may not be claimed).
- Theorem 1 (iii) and the learned skip in Theorem 3: stated only for a general kernel under [3T], [hcomm]; no theorem instantiates them to `rotKernel`, to the standard angles or to `K = 1`.
- Theorem 3, exact gain `d²` for one block with a bias and the mixed networks with a bias: only as the case `K = 1`, `R = 1`, `s₁ = s₂` of the general statements (rows 7, 12 to 16); no named theorem.
- Theorem 1 (i), "Both satisfy the equality condition": no statement of its own (it is the values of row 7 with the bounds of row 8).
- ALiBi itself (`b = −μ_i (t − s)`, causal mask): no named instance.
- As the draft says: the skipless value at depth (the note does not claim it either).
- Section 8 of the note (two tokens) and Section 2's "For `R = I`, `c_R = d_h²`": no statement (the bias theorems write `2 d_h²` directly).

Lean statements that go beyond the note:
- any invertible `R` and any kernel with [3T], [hcomm] (not only powers of an orthogonal matrix);
- a rotation, a head width and a number of heads that differ from block to block;
- any mask with one token that sees itself and the two tokens; any positions `pos : T → ℕ`;
- rotary embeddings together with a position bias `b` (every rotary statement allows any `b`);
- angles with `sin ≠ 0` and different cosines, not only in `(0, π)`;
- heads and hidden units in the same block (the sum architecture);
- the values at depth without `H d_h ≥ d` (as Lemma A.27, beyond the scope of Theorem 4.7);
- upper bounds for every real `ε` and every activation; a bound per `R` compatible with `K`;
- the learned-skip identities at one parameter with no hypothesis on the kernel;
- `ε = 0`, Theorem B.1 (v), for any kernel and bias (file outside the table);
- any analytic activation with `UnitsRigid`, any analytic gate with `GatedUnitsRescale`.

The draft's list "Not covered by the note: bias vectors with rotary embeddings, two tokens under rotary embeddings, trained position biases, `ε = 0`" agrees with the note's own list.

## (c) What I could not check

- Proofs, and whether any file compiles (no build was run, by the rules). "proved" / "in work" in the table were checked only by the presence of `sorry`: rows 1 to 12 and 17 have none in the named theorems; rows 13 to 16 and the two extra files had `sorry` when read, and were changing.
- The statements of rows 13 to 16 and of the two extra files after about 18:50; they should be read again when the files are final.
- Whether the two learned-skip identities at one parameter (`funDimLearned…_eq_residual_add`, `funDimLearnedTri…`) are true for every invertible skip and every `θ` with the stated ranks: they follow the pattern of the existing statements without a kernel, which I did not read in full (`OneBlock/LearnedSkipGain.lean`, `LearnedSkipTriangular.lean`: only the definitions `funDimLearned`, `funDimLearnedTri`, `funDimSkips`, `NoSymmetricPart`).
- The upper bounds for `ε < 0`: `rmsNorm ε` is then not the paper's map (square root of a negative number is `0` in Lean); the statements are outside the note and I did not think them through.
- That `UnitsRigid` holds for `tanh` and `gelu` and `GatedUnitsRescale` for `silu` and `gelu`: I saw the names of the theorems (`OneBlock/Tanh.lean`, `OneBlock/GELU.lean`, `silu_gatedUnitsRescale`, `gelu_gatedUnitsRescale`), not their statements in full.
- Theorem 4.2 of Tran et al. and Corollary 4 of Wang and Wang were not read. (Corollary 4.9 of the paper was read: "Every `θ'` near `θ` with the same function is obtained from `θ` by symmetries inside the blocks and by one matrix `G ∈ 𝒢`, all close to the identity", the same `G` at all hidden states; the six local identifiability statements have this form, with `Kq ℓ i` commuting with `R ℓ`.)
- `Symmetry/ChangeOfBasis.lean` (`Params.cob`) and `Dimension/UpperBound.lean` (`cobDir`) were taken from their names and docstrings.
