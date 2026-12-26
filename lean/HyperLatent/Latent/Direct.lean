import HyperLatent.Layers.Kinds
import HyperLatent.Latent.FreeForm
import HyperLatent.Latent.Directions

/-!
# Latent attention without query compression

Paper, Appendix A: "DeepSeek-V2-Lite computes the queries from `v` itself (DeepSeek-AI, 2024a).
Xie et al. (2025) list a rank for the keys and values but none for the queries, so we assume the
same for their models. This is the case `d_c' = d` with the fixed matrix `W_DQ = I` and without
RMSNorm on the queries. The map (ii) of Proposition 1 and the terms with `d_c'` in the counts are
then absent. The matrices `W_UQ,i` and `W_QR,i` now multiply `v`, so they belong to `W_read` in (2),
and in the proof of Theorem 2 we have `S = I` and `γ' = 0`."

The layer is `directSpec` of `HyperLatent/Latent/DirectDefs.lean`.

* `directVal`, `directScore`: the maps `val_i` and `sc_i` of a head. The values are those of latent
  attention, and the scores are those of latent attention with `W_DQ = 1` (`withDQ 1 q`) times the
  factor `√ς(a)`, which does not depend on the weights (`directScore_eq`). So a direction of the
  weights moves no value and no score if and only if this holds for latent attention with
  `W_DQ = 1`, also for RMSNorm.
* `generically_directRegular`, `generically_indep_direct`: the rank conditions, and that no
  combination of the scores vanishes, at generic weights.
* `directDir`, `finrank_flat_direct_le`: the directions of the maps (i), (iii), (iv) and (v) of
  Proposition 1, and the step "One MLA layer" of the proof of Theorem 2, with `γ' = 0`.
* `HeadForm.analyticOnNhd_out`, `HeadForm.fderiv_out_eq_zero`, `HeadForm.hasDerivAt_out_basis`: for
  any layer of heads, the output is analytic, it does not move if no value and no score moves, and
  it moves along `𝓛(v) Y` if the values do.
* `exists_freeForm_direct`, `hasSymmetries_direct`: the two properties from which Theorems 2, 4
  and 5 follow, with `d_c² + 2 H d_h² + d_R` or `d_c (d_c - 1)/2 + 2 H d_h² + d_R` layer symmetries.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d H dh dc dR : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype dh] [Fintype dc]
  [Fintype dR]
variable [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR]

/-! ### The maps of a head, and the weights with `W_DQ = 1` -/

/-- The weights of a layer of latent attention without query compression: the inner weights and the
writes `W_O,i`. -/
abbrev DirectWt (d H dh dc dR : Type) : Type := DirectIn d H dh dc dR × Matrix (H × dh) d ℝ

/-- The values of head `i`: `val_i(b) = ν(b W_DKV) W_UV,i W_O,i`, as for latent attention. -/
noncomputable def directVal (ν : Normalization) (i : H) (q : DirectWt d H dh dc dR) (b : d → ℝ) :
    d → ℝ :=
  ν.row (b ᵥ* q.1.DKV) ᵥ* (q.1.UV i * headWrite q.2 i)

/-- The scores of head `i`, with the kernel `Kr` of the pair of tokens:
`sc_i(a, b) = a (W_Q,i W_UK,i^⊤ ν(b W_DKV)^⊤ + W_QR,i Kr W_KR^⊤ b^⊤) / √(d_h + d_R)`. -/
noncomputable def directScore (ν : Normalization) (Kr : Matrix dR dR ℝ) (i : H)
    (q : DirectWt d H dh dc dR) (a b : d → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
    (a ⬝ᵥ ((q.1.Q i * (q.1.UK i)ᵀ) *ᵥ ν.row (b ᵥ* q.1.DKV)
      + (q.1.QR i * Kr * (q.1.KR)ᵀ) *ᵥ b))

/-- **The weights of latent attention with the matrix `S` in the place of `W_DQ`** and the matrices
of `q` in all other places. -/
def withDQ (S : Matrix d d ℝ) (q : DirectWt d H dh dc dR) : MlaWt d H dh dc d dR :=
  ((q.1.DKV, S, q.1.KR, q.1.Q, q.1.UK, q.1.UV, q.1.QR), q.2)

/-- **The matrix `W_DQ` absorbed into the matrices of the queries:** `W_Q,i = W_DQ W_UQ,i`, and
`W_DQ W_QR,i` in the place of `W_QR,i`. -/
def mulDQ {dq : Type} [Fintype dq] (p : MlaWt d H dh dc dq dR) : DirectWt d H dh dc dR :=
  ((p.1.DKV, p.1.KR, fun i => p.1.DQ * p.1.UQ i, p.1.UK, p.1.UV, fun i => p.1.DQ * p.1.QR i), p.2)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] [Fintype H] in
/-- **The scores with and without normalization of the queries** differ by the factor `√ς(a W_DQ)`,
which does not depend on `b`. -/
theorem directScore_mulDQ {dq : Type} [Fintype dq] {ν : Normalization} (hν : ν.Pos)
    (Kr : Matrix dR dR ℝ) (i : H) (p : MlaWt d H dh dc dq dR) (a b : d → ℝ) :
    directScore ν Kr i (mulDQ p) a b
      = Real.sqrt (ν.sq (a ᵥ* p.1.DQ)) * mlaScore ν ν Kr i p a b := by
  have h0 := (Real.sqrt_pos.2 (Normalization.sq_pos hν (a ᵥ* p.1.DQ))).ne'
  show _ * (a ⬝ᵥ (((p.1.DQ * p.1.UQ i) * (p.1.UK i)ᵀ) *ᵥ ν.row (b ᵥ* p.1.DKV)
    + ((p.1.DQ * p.1.QR i) * Kr * (p.1.KR)ᵀ) *ᵥ b)) = _
  -- `a W_DQ` times the column `k_i(b, δ)`
  rw [mlaScore, Normalization.row_eq ν (a ᵥ* p.1.DQ), smul_dotProduct, smul_eq_mul,
    ← dotProduct_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  field_simp

omit [Fintype T] [DecidableEq T] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] [Fintype H] in
/-- **The scores are those of latent attention with `W_DQ = 1`,** but for the factor `√ς(a)`, which
does not depend on the weights. -/
theorem directScore_eq {ν : Normalization} (hν : ν.Pos) (Kr : Matrix dR dR ℝ) (i : H)
    (q : DirectWt d H dh dc dR) (a b : d → ℝ) :
    directScore ν Kr i q a b = Real.sqrt (ν.sq a) * mlaScore ν ν Kr i (withDQ 1 q) a b := by
  have h1 : mulDQ (withDQ 1 q) = q := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext rfl
      (Prod.ext rfl (funext fun i => ?_)))))) rfl
    · exact Matrix.one_mul _
    · exact Matrix.one_mul _
  have h2 := directScore_mulDQ hν Kr i (withDQ 1 q) a b
  have h3 : a ᵥ* (withDQ 1 q).1.DQ = a := vecMul_one a
  rwa [h1, h3] at h2

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dR] in
/-- A line in the weights without `W_DQ` is a line in the weights with a fixed `W_DQ = S`. -/
theorem withDQ_line (S : Matrix d d ℝ) (q η : DirectWt d H dh dc dR) (τ : ℝ) :
    withDQ S (q + τ • η) = withDQ S q + τ • withDQ 0 η := by
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
  show S = S + τ • (0 : Matrix d d ℝ)
  rw [smul_zero, add_zero]

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] in
/-- The weights with a fixed `W_DQ = S` are analytic in the others. -/
theorem analyticOnNhd_withDQ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix d d ℝ) {R : E → DirectWt d H dh dc dR} (hR : AnalyticOnNhd ℝ R Set.univ) :
    AnalyticOnNhd ℝ (fun x => withDQ S (R x)) Set.univ := by
  have h1 := analyticOnNhd_fst_mlh hR
  exact ((analyticOnNhd_fst_mlh h1).prod (analyticOnNhd_const.prod (analyticOnNhd_snd_mlh h1))).prod
    (analyticOnNhd_snd_mlh hR)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] in
/-- **The chain rule for `withDQ S`:** the derivative along `η` is the one along `η` with `0` in the
place of `W_DQ`. -/
theorem fderiv_comp_withDQ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : MlaWt d H dh dc d dR → F} (hf : AnalyticOnNhd ℝ f Set.univ) (S : Matrix d d ℝ)
    (q η : DirectWt d H dh dc dR) :
    fderiv ℝ (fun q' => f (withDQ S q')) q η = fderiv ℝ f (withDQ S q) (withDQ 0 η) := by
  have h1 : AnalyticOnNhd ℝ (fun q' : DirectWt d H dh dc dR => f (withDQ S q')) Set.univ :=
    hf.comp (analyticOnNhd_withDQ S analyticOnNhd_id) (Set.mapsTo_univ _ _)
  refine fderiv_eq_of_line_mlh (h1 q (Set.mem_univ _)).differentiableAt ?_
  simp only [withDQ_line]
  exact hasDerivAt_comp_line_mld (hf _ (Set.mem_univ _)).differentiableAt _

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] in
/-- **The values are analytic** in the weights and the row together. -/
theorem analyticOnNhd_directVal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Normalization} (hν : ν.Pos) (i : H) {R : E → DirectWt d H dh dc dR} {b : E → d → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) (hb : AnalyticOnNhd ℝ b Set.univ) :
    AnalyticOnNhd ℝ (fun x => directVal ν i (R x) (b x)) Set.univ := by
  have h := analyticOnNhd_mlaVal (R := fun x => withDQ (0 : Matrix d d ℝ) (R x)) hν i
    (analyticOnNhd_withDQ 0 hR) hb
  exact h

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] in
/-- **The scores are analytic** in the weights and the two rows together. -/
theorem analyticOnNhd_directScore {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Normalization} (hν : ν.Pos) (Kr : Matrix dR dR ℝ) (i : H)
    {R : E → DirectWt d H dh dc dR} {a b : E → d → ℝ} (hR : AnalyticOnNhd ℝ R Set.univ)
    (ha : AnalyticOnNhd ℝ a Set.univ) (hb : AnalyticOnNhd ℝ b Set.univ) :
    AnalyticOnNhd ℝ (fun x => directScore ν Kr i (R x) (a x) (b x)) Set.univ := by
  obtain ⟨hP, -, hY, hQ, hUK, -, hQR, -⟩ := analyticOnNhd_mlaWt (analyticOnNhd_withDQ 0 hR)
  have hc := (Normalization.analyticOnNhd_row hν).comp (analyticOnNhd_vecMul_mlh hb hP)
    (Set.mapsTo_univ _ _)
  have h1 := analyticOnNhd_mulVec_mlh
    (analyticOnNhd_mul_mlh (hQ i) (analyticOnNhd_transpose_mlh (hUK i))) hc
  have h2 := analyticOnNhd_mulVec_mlh (analyticOnNhd_mul_mlh
    (analyticOnNhd_mul_mlh (hQR i) (analyticOnNhd_const (v := Kr)))
    (analyticOnNhd_transpose_mlh hY)) hb
  exact analyticOnNhd_const.mul (analyticOnNhd_dotProduct_mlh ha (h1.add h2))

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] in
/-- **The derivative of the values** is the one of latent attention, for any `W_DQ = S`. -/
theorem fderiv_directVal {ν : Normalization} (hν : ν.Pos) (S : Matrix d d ℝ) (i : H)
    (q η : DirectWt d H dh dc dR) (b : d → ℝ) :
    fderiv ℝ (fun q' => directVal ν i q' b) q η
      = fderiv ℝ (fun q' => mlaVal ν i q' b) (withDQ S q) (withDQ 0 η) :=
  fderiv_comp_withDQ (f := fun q' => mlaVal ν i q' b)
    (analyticOnNhd_mlaVal hν i analyticOnNhd_id analyticOnNhd_const) S q η

omit [Fintype T] [DecidableEq T] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- **The derivative of the scores** is the one of latent attention with `W_DQ = 1` times
`√ς(a)`. -/
theorem fderiv_directScore {ν : Normalization} (hν : ν.Pos) (Kr : Matrix dR dR ℝ) (i : H)
    (q η : DirectWt d H dh dc dR) (a b : d → ℝ) :
    fderiv ℝ (fun q' => directScore ν Kr i q' a b) q η = Real.sqrt (ν.sq a)
      * fderiv ℝ (fun q' => mlaScore ν ν Kr i q' a b) (withDQ 1 q) (withDQ 0 η) := by
  have h1 := analyticOnNhd_mlaScore (R := fun q' : MlaWt d H dh dc d dR => q') hν hν Kr i
    analyticOnNhd_id (analyticOnNhd_const (v := a)) (analyticOnNhd_const (v := b))
  have h2 := analyticOnNhd_mlaScore hν hν Kr i (analyticOnNhd_withDQ (1 : Matrix d d ℝ)
    (R := fun q' : DirectWt d H dh dc dR => q') analyticOnNhd_id)
    (analyticOnNhd_const (v := a)) (analyticOnNhd_const (v := b))
  rw [← fderiv_comp_withDQ h1]
  simp only [directScore_eq hν]
  exact fderiv_eq_of_line_mlh
    ((analyticOnNhd_const.mul h2) q (Set.mem_univ _)).differentiableAt
    ((hasDerivAt_comp_line_mld (h2 q (Set.mem_univ _)).differentiableAt η).const_mul _)

/-! ### Generic weights -/

/-- **The rank conditions hold at generic weights,** in the scope of Appendix A: they are those of
latent attention with `W_DQ = 1`. Apart from the rank of `W_DQ` they do not contain this matrix, so
the analytic function of `generically_mlaRegular` can be restricted to a fixed `W_DQ`. -/
theorem generically_directRegular (h2 : Fintype.card dh ≤ Fintype.card dc)
    (h7 : Fintype.card dc + Fintype.card dR ≤ Fintype.card d)
    (h8 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    Generically fun q : DirectWt d H dh dc dR =>
      MlaRegular (withDQ 1 q) ∧ q.2.rank = Fintype.card d := by
  obtain ⟨G, hG, ⟨p, hp⟩, hP⟩ := generically_mlaRegular (d := d) (H := H) (dh := dh) (dc := dc)
    (dq := d) (dR := dR) h2 (by omega) (by omega) le_rfl h7 h8
  refine ⟨fun q => G (withDQ p.1.DQ q), hG.comp (analyticOnNhd_withDQ _ analyticOnNhd_id)
    (Set.mapsTo_univ _ _),
    ⟨((p.1.DKV, p.1.KR, p.1.UQ, p.1.UK, p.1.UV, p.1.QR), p.2), hp⟩, fun q hq => ?_⟩
  obtain ⟨h, hW⟩ := hP _ hq
  exact ⟨{ rank_DQ := Matrix.rank_one
           rank_QR := h.rank_QR
           rank_DKV_KR := h.rank_DKV_KR
           values := h.values
           queries := h.queries
           rank_UQ := h.rank_UQ
           rank_UK := h.rank_UK
           rank_UV := h.rank_UV
           rank_O := h.rank_O }, hW⟩

omit [DecidableEq dR] in
/-- **No combination of the scores vanishes for all inputs, at generic weights:** for one
combination with integer coefficients, not all zero, that add up to zero for every token and head.
This is the last part of the proof of Lemma 6. -/
theorem generically_indep_direct {ν : Normalization} (hν : ν.Pos) [Nonempty dh] [Nonempty dc]
    (hd : 2 ≤ Fintype.card d) (Kr : T → T → Matrix dR dR ℝ) (κ : H → T → T → ℤ) :
    Generically fun q : DirectWt d H dh dc dR => (∀ i r, ∑ s, κ i r s = 0) → κ ≠ 0 →
      ∃ v : Matrix T d ℝ,
        ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * directScore ν (Kr r s) i q (v r) (v s) ≠ 0 := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  by_cases h0 : ∀ i r, ∑ s, κ i r s = 0
  swap
  · exact Generically.of_forall fun q h => absurd h h0
  by_cases hκ : κ = 0
  · exact Generically.of_forall fun q _ h => absurd hκ h
  -- some coefficient off the diagonal is not zero, since the rows add up to zero
  obtain ⟨i₀, r₀, s₀, hrs, hne⟩ : ∃ i r s, r ≠ s ∧ κ i r s ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hκ (funext fun i => funext fun r => funext fun s => ?_)
    by_cases hrs : r = s
    · subst hrs
      have e := h0 i r
      rwa [Finset.sum_eq_single r (fun s _ hs => hall i r s hs.symm)
        (fun h => absurd (Finset.mem_univ r) h)] at e
    · exact hall i r s hrs
  -- weights of latent attention and inputs with one score alone; `W_DQ` goes into the queries
  obtain ⟨p, v, h1, h2⟩ := exists_single_score (d := d) (dc := dc) (dq := d) (dh := dh) hν hν hd Kr
    i₀ hrs
  have h2' : ∀ i r s, ¬ (i = i₀ ∧ r = r₀ ∧ s = s₀) →
      directScore ν (Kr r s) i (mulDQ p) (v r) (v s) = 0 := fun i r s h => by
    rw [directScore_mulDQ hν, h2 i r s h, mul_zero]
  refine ⟨fun q => ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * directScore ν (Kr r s) i q (v r) (v s), ?_,
    ⟨mulDQ p, ?_⟩, fun q hq _ _ => ⟨v, hq⟩⟩
  · exact Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun r _ =>
      Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
        (analyticOnNhd_directScore hν (Kr r s) i analyticOnNhd_id analyticOnNhd_const
          analyticOnNhd_const)
  · show ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * directScore ν (Kr r s) i (mulDQ p) (v r) (v s) ≠ 0
    rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun s _ => by rw [h2' i r s fun h => hi h.1, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r₀ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
        rw [h2' i₀ r s fun h => hr h.2.1, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single s₀ (fun s _ hs => by rw [h2' i₀ r₀ s fun h => hs h.2.2, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), directScore_mulDQ hν]
    exact mul_ne_zero (Int.cast_ne_zero.2 hne)
      (mul_ne_zero (Real.sqrt_pos.2 (Normalization.sq_pos hν _)).ne' h1)

/-! ### The directions of the symmetries -/

/-- The space of the matrices `γ`, `ζ`, `κ_i` and `κ'_i`, the tangent space at the identity of the
matrices `G`, `Z`, `K_i` and `K'_i` of the maps (i), (iii), (iv) and (v) of Proposition 1. -/
abbrev DirectLie (H dh dc dR : Type) [Fintype dc] [Fintype dR] (ν : Normalization)
    (Rot : Matrix dR dR ℝ) : Type :=
  ν.lie dc × Skips.commutant Rot × (H → Matrix dh dh ℝ) × (H → Matrix dh dh ℝ)

/-- The matrices `γ`, `ζ`, `κ_i` and `κ'_i` with `γ' = 0`: the queries have no latent. -/
def zeroLie (d : Type) [Fintype d] (ν : Normalization) (Rot : Matrix dR dR ℝ) :
    DirectLie H dh dc dR ν Rot →ₗ[ℝ] MlaLie H dh dc d dR ν ν Rot where
  toFun x := (x.1, 0, x.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext (add_zero _).symm rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext (smul_zero _).symm rfl)

/-- The weights of latent attention without the matrix `W_DQ`. -/
def dropDQ : MlaWt d H dh dc d dR →ₗ[ℝ] DirectWt d H dh dc dR where
  toFun p := ((p.1.DKV, p.1.KR, p.1.UQ, p.1.UK, p.1.UV, p.1.QR), p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The directions of the maps (i), (iii), (iv) and (v) of Proposition 1** at the weights `q`:
`W_DKV` moves along `W_DKV γ`, `W_KR` along `W_KR ζ`, `W_Q,i` along `W_Q,i κ_i`, `W_UK,i` along
`-W_UK,i κ_i^⊤ - γ W_UK,i`, `W_UV,i` along `W_UV,i κ'_i - γ W_UV,i`, `W_QR,i` along `-W_QR,i ζ^⊤`
and `W_O,i` along `-κ'_i W_O,i`. They are the directions of latent attention at `W_DQ = 1` with
`γ' = 0`. -/
def directDir (ν : Normalization) (Rot : Matrix dR dR ℝ) (q : DirectWt d H dh dc dR) :
    DirectLie H dh dc dR ν Rot →ₗ[ℝ] DirectWt d H dh dc dR :=
  dropDQ ∘ₗ mlaDir ν ν Rot (withDQ 1 q) ∘ₗ zeroLie d ν Rot

omit [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] [Fintype H] in
/-- These directions leave `W_DQ = 1` in its place. -/
theorem withDQ_directDir (ν : Normalization) (Rot : Matrix dR dR ℝ) (q : DirectWt d H dh dc dR)
    (x : DirectLie H dh dc dR ν Rot) :
    withDQ 0 (directDir ν Rot q x) = mlaDir ν ν Rot (withDQ 1 q) (zeroLie d ν Rot x) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
  show (0 : Matrix d d ℝ) = 1 * (0 : Matrix d d ℝ)
  rw [Matrix.mul_zero]

omit [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- **The number of the directions:** `dim 𝔤_ν(d_c) + 2 H d_h² + r`. -/
theorem finrank_directLie (ν : Normalization) (Rot : Matrix dR dR ℝ) :
    Module.finrank ℝ (DirectLie H dh dc dR ν Rot) = ν.dim (Fintype.card dc)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot) := by
  have h : Module.finrank ℝ (H → Matrix dh dh ℝ) = Fintype.card H * Fintype.card dh ^ 2 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Module.finrank_matrix, Module.finrank_self,
      mul_one, smul_eq_mul, Finset.card_univ, pow_two]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, h, Normalization.finrank_lie]
  ring

/-- **The step "One MLA layer" of the proof of Theorem 2 without query compression,** for at least
one head: here `S = I` and `γ' = 0`. At weights with the rank conditions, the directions along which
no value `val_i` and none of the scores `sc_i(·, ·, δ)`, `δ = 1, 2`, moves form a space of dimension
at most `dim 𝔤_ν(d_c) + 2 H d_h² + r`. -/
theorem finrank_flat_direct_le [Nonempty H] (ν : Normalization) (hν : ν.Pos) (Rot : Matrix dR dR ℝ)
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hR1 : IsUnit (Rot - 1).det)
    (q : DirectWt d H dh dc dR) (hq : MlaRegular (withDQ 1 q))
    (V : Submodule ℝ (DirectWt d H dh dc dR))
    (hV : ∀ η ∈ V, (∀ i b, fderiv ℝ (fun q' => directVal ν i q' b) q η = 0)
      ∧ ∀ i a b, fderiv ℝ (fun q' => directScore ν Rot i q' a b) q η = 0
        ∧ fderiv ℝ (fun q' => directScore ν (Rot * Rot) i q' a b) q η = 0) :
    Module.finrank ℝ V ≤ ν.dim (Fintype.card dc)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot) := by
  -- a score that does not move is one of latent attention that does not move
  have hs : ∀ (Kr : Matrix dR dR ℝ) i η a b,
      fderiv ℝ (fun q' => directScore ν Kr i q' a b) q η = 0 →
        fderiv ℝ (fun q' => mlaScore ν ν Kr i q' a b) (withDQ 1 q) (withDQ 0 η) = 0 := by
    intro Kr i η a b h
    rw [fderiv_directScore hν] at h
    exact (mul_eq_zero.1 h).resolve_left (Real.sqrt_pos.2 (Normalization.sq_pos hν a)).ne'
  have h1 : V ≤ LinearMap.range (directDir ν Rot q) := by
    intro η hη
    obtain ⟨e1, e2⟩ := hV η hη
    -- so `η` is a direction of the maps (i) to (v) of latent attention
    obtain ⟨⟨γ, γ', y⟩, hx⟩ := exists_mlaDir_eq hν hν hR hR1 hq (η := withDQ 0 η)
      (fun i b => (fderiv_directVal hν 1 i q η b).symm.trans (e1 i b))
      fun i a b => ⟨hs _ _ _ _ _ (e2 i a b).1, hs _ _ _ _ _ (e2 i a b).2⟩
    -- `W_DQ = 1` does not move, which gives `γ' = 0`
    have e3 : (1 : Matrix d d ℝ) * (γ' : Matrix d d ℝ) = 0 := congrArg (fun r => r.1.DQ) hx
    have e4 : γ' = 0 := Subtype.ext ((Matrix.one_mul _).symm.trans e3)
    subst e4
    exact ⟨(γ, y), congrArg dropDQ hx⟩
  rw [← finrank_directLie ν Rot]
  exact (Submodule.finrank_mono h1).trans (LinearMap.finrank_range_le _)

/-! ### The head form -/

omit [Fintype T] [Fintype H] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] in
/-- The scores through the rows `a W_Q,i`, `a W_QR,i`, `b W_DKV` and `b W_KR`. -/
theorem directScore_eq_rows (ν : Normalization) (Kr : Matrix dR dR ℝ) (i : H)
    (q : DirectWt d H dh dc dR) (a b : d → ℝ) :
    directScore ν Kr i q a b = (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
      ((a ᵥ* q.1.Q i) ⬝ᵥ (ν.row (b ᵥ* q.1.DKV) ᵥ* q.1.UK i)
        + (a ᵥ* q.1.QR i) ⬝ᵥ (Kr *ᵥ (b ᵥ* q.1.KR))) := by
  rw [directScore, dotProduct_add, ← dotProduct_mulVec, ← dotProduct_mulVec,
    ← mulVec_transpose (q.1.UK i), ← mulVec_transpose q.1.KR, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype T] [Fintype H] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] in
/-- The scores of the layer are the numbers `sc_i(v_t, v_s)`. -/
theorem directScores_apply (K : T → T → Matrix dR dR ℝ) (ν : Normalization)
    (q : DirectWt d H dh dc dR) (v : Matrix T d ℝ) (i : H) (t s : T) :
    directScores K ν q.1 v i t s = directScore ν (K t s) i q (v t) (v s) := by
  rw [directScore_eq_rows, directScores, Matrix.of_apply]
  simp only [Matrix.mul_apply_eq_vecMul, Normalization.map_apply]

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- **The output of the layer:** token `t` receives `∑_i ∑_s π^i_ts val_i(v_s)`. -/
theorem directSpec_out_apply (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization) (q : DirectWt d H dh dc dR)
    (v : Matrix T d ℝ) (t : T) :
    (directSpec d sees H dh dc dR K ν).out q v t = ∑ i, ∑ t', Skips.attnWeights sees
      (Matrix.of fun r r' => directScore ν (K r r') i q (v r) (v r')) t t'
        • directVal ν i q (v t') := by
  have h1 : ∀ i, (Matrix.of fun r r' => directScore ν (K r r') i q (v r) (v r'))
      = directScores K ν q.1 v i := fun i => by
    ext r r'
    rw [directScores_apply, Matrix.of_apply]
  -- the values of a token times the write `W_O,i`
  have h2 : ∀ i t', directVal ν i q (v t')
      = (ν.map (v * q.1.DKV) * q.1.UV i) t' ᵥ* headWrite q.2 i := fun i t' => by
    rw [directVal, Matrix.mul_apply_eq_vecMul, Normalization.map_apply, Matrix.mul_apply_eq_vecMul,
      vecMul_vecMul]
  funext j
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  -- the rows of the write are the pairs of a head and a coordinate
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [directSpec, directMap, Matrix.of_apply, Finset.sum_mul, vecMul, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- **The scale `λ` of a layer without query compression** multiplies `W_Q,i` and `W_QR,i`. -/
def directScale (lam : ℝ) : DirectWt d H dh dc dR →ₗ[ℝ] DirectWt d H dh dc dR where
  toFun q := ((q.1.DKV, q.1.KR, lam • q.1.Q, q.1.UK, q.1.UV, lam • q.1.QR), q.2)
  map_add' _ _ := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (smul_add _ _ _)
    (Prod.ext rfl (Prod.ext rfl (smul_add _ _ _)))))) rfl
  map_smul' _ _ := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (smul_comm _ _ _)
    (Prod.ext rfl (Prod.ext rfl (smul_comm _ _ _)))))) rfl

omit [Fintype T] [Fintype d] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dR] [DecidableEq T]
  [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- A positive scale can be undone. -/
theorem directScale_injective {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (directScale lam : DirectWt d H dh dc dR →ₗ[ℝ] DirectWt d H dh dc dR) := by
  intro q q' h
  have h1 : q.1.DKV = q'.1.DKV := congrArg (fun r => r.1.DKV) h
  have h2 : q.1.KR = q'.1.KR := congrArg (fun r => r.1.KR) h
  have h3 : lam • q.1.Q = lam • q'.1.Q := congrArg (fun r => r.1.Q) h
  have h4 : q.1.UK = q'.1.UK := congrArg (fun r => r.1.UK) h
  have h5 : q.1.UV = q'.1.UV := congrArg (fun r => r.1.UV) h
  have h6 : lam • q.1.QR = lam • q'.1.QR := congrArg (fun r => r.1.QR) h
  have h7 : q.2 = q'.2 := congrArg (fun r => r.2) h
  exact Prod.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext (smul_right_injective _ hlam.ne' h3)
    (Prod.ext h4 (Prod.ext h5 (smul_right_injective _ hlam.ne' h6)))))) h7

section Maps

variable (ν : Normalization) (Kr : Matrix dR dR ℝ) (i : H) (q : DirectWt d H dh dc dR)
  (a b : d → ℝ)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dR] [Fintype H]

/-- The scale multiplies the scores. -/
theorem directScore_scale (lam : ℝ) :
    directScore ν Kr i (directScale lam q) a b = lam * directScore ν Kr i q a b := by
  show _ * (a ⬝ᵥ (((lam • q.1.Q i) * (q.1.UK i)ᵀ) *ᵥ ν.row (b ᵥ* q.1.DKV)
    + ((lam • q.1.QR i) * Kr * (q.1.KR)ᵀ) *ᵥ b)) = _
  simp only [directScore, Matrix.smul_mul, smul_mulVec, ← smul_add, dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype dR] in
/-- The values are odd in `b`. -/
theorem directVal_neg : directVal ν i q (-b) = -directVal ν i q b := by
  rw [directVal, directVal, neg_vecMul, Normalization.row_neg, neg_vecMul]

/-- The scores are odd in `a`. -/
theorem directScore_neg_left : directScore ν Kr i q (-a) b = -directScore ν Kr i q a b := by
  rw [directScore, directScore, neg_dotProduct, mul_neg]

/-- The scores are odd in `b`. -/
theorem directScore_neg_right : directScore ν Kr i q a (-b) = -directScore ν Kr i q a b := by
  rw [directScore, directScore, neg_vecMul, Normalization.row_neg, mulVec_neg, mulVec_neg,
    ← neg_add, dotProduct_neg, mul_neg]

end Maps

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- **The head form of a layer of latent attention without query compression.** -/
theorem exists_headForm_direct (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization) (hν : ν.Pos) :
    ∃ F : HeadForm (directSpec d sees H dh dc dR K ν) sees H,
      (∀ i q b, F.val i q b = directVal ν i q b)
        ∧ ∀ i r r' q a b, F.sc i r r' q a b = directScore ν (K r r') i q a b := by
  exact ⟨{
    val := directVal ν
    sc := fun i r r' => directScore ν (K r r') i
    bias := fun _ _ _ => 0
    scale := directScale
    out_eq := fun q v t => by
      simp only [add_zero]
      exact directSpec_out_apply sees K ν q v t
    scale_injective := fun lam hlam => directScale_injective hlam
    val_scale := fun _ _ _ _ => rfl
    sc_scale := fun lam i r r' q a b => directScore_scale ν (K r r') i q a b lam
    analytic_val := fun i => analyticOnNhd_directVal hν i analyticOnNhd_fst analyticOnNhd_snd
    analytic_sc := fun i r r' => analyticOnNhd_directScore hν (K r r') i analyticOnNhd_fst
      (analyticOnNhd_fst_mlh analyticOnNhd_snd) (analyticOnNhd_snd_mlh analyticOnNhd_snd)
    val_neg := fun i q b => directVal_neg ν i q b
    sc_neg_left := fun i r r' q a b => directScore_neg_left ν (K r r') i q a b
    sc_neg_right := fun i r r' q a b => directScore_neg_right ν (K r r') i q a b },
    fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-! ### Good weights -/

omit [DecidableEq T] in
/-- **The head form is good** at weights with the rank conditions, if the writes have rank `d` and
no combination of the scores vanishes. The matrix `B` of Lemma 10 is `W_DKV`, and the statements on
the values are those of latent attention with `W_DQ = 1`. -/
theorem good_direct [Nonempty d] [Nonempty H] [Nonempty dh] [Nonempty dc] [Nonempty dR]
    {sees : T → T → Prop} [DecidableRel sees] {K : T → T → Matrix dR dR ℝ} {Rot : Matrix dR dR ℝ}
    {ν : Normalization} (hν : ν.Pos) (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hR1 : IsUnit (Rot - 1).det) (F : HeadForm (directSpec d sees H dh dc dR K ν) sees H)
    (hval : ∀ i q b, F.val i q b = directVal ν i q b)
    (hsc : ∀ i r r' q a b, F.sc i r r' q a b = directScore ν (K r r') i q a b)
    {q : DirectWt d H dh dc dR} (hq : MlaRegular (withDQ 1 q)) (hW : q.2.rank = Fintype.card d)
    (hind : ∀ κ : H → T → T → ℤ, (∀ i r, ∑ s, κ i r s = 0) → κ ≠ 0 → ∃ v : Matrix T d ℝ,
      ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * directScore ν (K r s) i q (v r) (v s) ≠ 0)
    {t s₁ s₂ : T} (hs1 : K t s₁ = Rot) (hs2 : K t s₂ = Rot * Rot) :
    Nonempty (F.Good q t s₁ s₂ (ν.dim (Fintype.card dc)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot))) := by
  -- the values and the scores of the head form, at `q` and as functions
  have hvq : ∀ i b, F.val i q b = mlaVal ν i (withDQ 1 q) b := fun i b => hval i q b
  have hvq' : ∀ i, F.val i q = mlaVal ν i (withDQ 1 q) := fun i => funext (hvq i)
  have hsq : ∀ i r r' a b, F.sc i r r' q a b = directScore ν (K r r') i q a b :=
    fun i r r' a b => hsc i r r' q a b
  have hval2 : ∀ i b, (fun q' => F.val i q' b) = fun q' => directVal ν i q' b :=
    fun i b => funext fun q' => hval i q' b
  have hsc2 : ∀ i r r' a b, (fun q' => F.sc i r r' q' a b)
      = fun q' => directScore ν (K r r') i q' a b :=
    fun i r r' a b => funext fun q' => hsc i r r' q' a b
  exact ⟨{
    rB := dc
    B := q.1.DKV
    B_ne_zero := fun h0 => by
      -- `W_DKV` has a left inverse
      obtain ⟨L₁, _, h, _⟩ := hq.exists_left_inverses
      have h2 : L₁ * q.1.DKV = 1 := h
      rw [h0, Matrix.mul_zero] at h2
      exact zero_ne_one h2
    val_ne_zero := fun i => by
      obtain ⟨b, hb⟩ := hq.val_ne_zero hν i
      exact ⟨b, by rw [hvq]; exact hb⟩
    finrank_flat_le := fun V hV => finrank_flat_direct_le ν hν Rot hR hR1 q hq V fun η hη => by
      obtain ⟨e1, e2⟩ := hV η hη
      refine ⟨fun i b => ?_, fun i a b => ⟨?_, ?_⟩⟩
      · have e := e1 i b
        rw [hval2] at e; exact e
      · have e := (e2 i a b).1
        rw [hsc2, hs1] at e; exact e
      · have e := (e2 i a b).2
        rw [hsc2, hs2] at e; exact e
    val_sees := fun a p h => hq.val_sees hν a p fun i => by
      have e := h i
      rw [hvq'] at e; exact e
    span_val := by
      rw [← hq.span_val hν hW]
      congr 1
      ext r
      exact exists_congr fun i => exists_congr fun b => by rw [hvq]
    radial := fun η ξ h => hq.radial hν (withDQ 0 η) ξ fun i b => by
      have e := h i b
      rw [hval2, hvq'] at e
      exact (congrArg (· + _) (fderiv_directVal hν 1 i q η b).symm).trans e
    indep := fun κ _ h0 hκ => by
      obtain ⟨v, hv⟩ := hind κ h0 hκ
      refine ⟨v, ?_⟩
      simp only [hsq]
      exact hv }⟩

/-- **Latent attention without query compression has a free form at some weights,** in the scope of
Appendix A. -/
theorem exists_freeForm_direct (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν : Normalization) (hν : ν.Pos)
    (h2 : Fintype.card dh ≤ Fintype.card dc)
    (h4 : 2 ≤ Fintype.card dR) (h7 : Fintype.card dc + Fintype.card dR ≤ Fintype.card d)
    (h8 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (t : T) (ht : TokenAt sees K Rot t)
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hR1 : IsUnit (Rot - 1).det) (e₀ : d → ℝ) :
    ∃ q, Nonempty (FreeForm (directSpec d sees H dh dc dR K ν) q t e₀
      (ν.dim (Fintype.card dc) + 2 * Fintype.card H * Fintype.card dh ^ 2
        + Module.finrank ℝ (Skips.commutant Rot))) := by
  classical
  -- no width is zero, and there is a head
  have hd : 2 ≤ Fintype.card d := by omega
  have hpos : 0 < Fintype.card H * Fintype.card dh := by omega
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty dR := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty H := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_right hpos)
  have hdh : 0 < Fintype.card dh := Nat.pos_of_mul_pos_left hpos
  have : Nonempty dh := Fintype.card_pos_iff.1 hdh
  have : Nonempty dc := Fintype.card_pos_iff.1 (hdh.trans_le h2)
  -- weights with the rank conditions at which no combination of the scores vanishes
  obtain ⟨q, hq⟩ := Generically.exists_forall_mlf (E := DirectWt d H dh dc dR)
    fun κ : H → T → T → ℤ => (generically_directRegular h2 h7 h8).and
      (generically_indep_direct hν hd K κ)
  obtain ⟨F, hval, hsc⟩ := exists_headForm_direct (d := d) (H := H) (dh := dh) (dc := dc) sees K ν
    hν
  obtain ⟨hself, s₁, s₂, hs1, hs2, hsees1, hsees2, hK1, hK2⟩ := ht
  obtain ⟨hG⟩ := good_direct hν hR hR1 F hval hsc (hq 0).1.1 (hq 0).1.2 (fun κ => (hq κ).2)
    hK1 hK2
  exact ⟨q, hG.exists_freeForm hself hs1 hs2 hsees1 hsees2 e₀⟩

/-! ### Curves on which the scores of a layer of heads do not move -/

section Heads

variable {s : LayerSpec T d} {sees : T → T → Prop} [DecidableRel sees]

omit [DecidableEq T] [DecidableEq d] in
/-- **A layer of heads is analytic** in its weights and its input together. -/
theorem HeadForm.analyticOnNhd_out (F : HeadForm s sees H) :
    AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ := by
  refine AnalyticOnNhd.pi fun t => ?_
  simp only [F.out_eq]
  -- the rows of the input
  have hv : ∀ r, AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => p.2 r) Set.univ := fun r =>
    analyticOnNhd_pi_iff.1 analyticOnNhd_snd r
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun t' _ => ?_
  have hX : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => F.val i p.1 (p.2 t')) Set.univ :=
    (F.analytic_val i).comp (analyticOnNhd_fst.prod (hv t')) (Set.mapsTo_univ _ _)
  refine AnalyticOnNhd.smul ?_ hX
  -- the weights are analytic in the scores
  have hZ : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ =>
      (Matrix.of fun r r' => F.sc i r r' p.1 (p.2 r) (p.2 r') + F.bias i r r' : Matrix T T ℝ))
      Set.univ := AnalyticOnNhd.pi fun r => AnalyticOnNhd.pi fun r' =>
    ((F.analytic_sc i r r').comp (analyticOnNhd_fst.prod ((hv r).prod (hv r')))
      (Set.mapsTo_univ _ _)).add analyticOnNhd_const
  have hA := (Skips.analyticOnNhd_attnWeights sees).comp hZ (Set.mapsTo_univ _ _)
  exact analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hA t) t'

omit [DecidableEq T] [DecidableEq d] in
/-- **The derivative of a layer of heads along a curve** of weights and inputs on which the scores
do not move at the pairs of tokens that the mask allows: only the values move. -/
theorem HeadForm.hasDerivAt_out (F : HeadForm s sees H) {q : ℝ → s.Wt} {v : ℝ → Matrix T d ℝ}
    {y : H → T → d → ℝ} (hs : ∀ i r r', sees r r' →
      HasDerivAt (fun τ => F.sc i r r' (q τ) (v τ r) (v τ r')) 0 0)
    (hy : ∀ i t', HasDerivAt (fun τ => F.val i (q τ) (v τ t')) (y i t') 0) :
    HasDerivAt (fun τ => s.out (q τ) (v τ))
      (fun t => ∑ i, ∑ t', Skips.attnWeights sees (Matrix.of fun r r' =>
        F.sc i r r' (q 0) (v 0 r) (v 0 r') + F.bias i r r') t t' • y i t') 0 := by
  refine hasDerivAt_pi.2 fun t => ?_
  simp only [F.out_eq]
  -- the scores at the pairs that the mask does not allow can be replaced by zero
  let Z : H → ℝ → Matrix T T ℝ := fun i τ => Matrix.of fun r r' =>
    if sees r r' then F.sc i r r' (q τ) (v τ r) (v τ r') + F.bias i r r' else 0
  have hZ : ∀ i τ, Skips.attnWeights sees (Matrix.of fun r r' =>
      F.sc i r r' (q τ) (v τ r) (v τ r') + F.bias i r r') = Skips.attnWeights sees (Z i τ) := by
    intro i τ
    have hE : ∀ r r', (if sees r r' then Real.exp (Z i τ r r') else 0) = if sees r r' then
        Real.exp (F.sc i r r' (q τ) (v τ r) (v τ r') + F.bias i r r') else 0 := by
      intro r r'
      by_cases h : sees r r'
      · simp only [Z, Matrix.of_apply, h, ite_true]
      · simp only [h, ite_false]
    ext r r'
    simp only [Skips.attnWeights, Matrix.of_apply, hE]
    by_cases h : sees r r'
    · simp only [Z, Matrix.of_apply, h, ite_true]
    · simp only [h, ite_false]
  have hZ' : ∀ i, HasDerivAt (Z i) 0 0 := fun i => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2
    fun r' => by
      by_cases h : sees r r'
      · simp only [Z, Matrix.of_apply, h, ite_true]
        exact (hs i r r' h).add_const _
      · simp only [Z, Matrix.of_apply, h, ite_false]
        exact hasDerivAt_const _ _
  -- so the attention weights do not move
  have hA : ∀ i t', HasDerivAt (fun τ => Skips.attnWeights sees (Z i τ) t t') 0 0 := by
    intro i t'
    have h1 := ((Skips.analyticOnNhd_attnWeights sees (Z i 0)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hZ' i)
    rw [map_zero] at h1
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) t'
  simp only [hZ]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun t' _ =>
    (hA i t').fun_smul (hy i t')).congr_deriv ?_
  simp only [zero_smul, add_zero]

omit [DecidableEq T] [DecidableEq d] in
/-- **A direction of the weights is flat** for a layer of heads if no value moves along it, and no
score at the pairs of tokens that the mask allows. -/
theorem HeadForm.fderiv_out_eq_zero (F : HeadForm s sees H) {q η : s.Wt}
    (h1 : ∀ i b, fderiv ℝ (fun q' => F.val i q' b) q η = 0)
    (h2 : ∀ i r r', sees r r' → ∀ a b, fderiv ℝ (fun q' => F.sc i r r' q' a b) q η = 0)
    (v : Matrix T d ℝ) : fderiv ℝ (fun q' => s.out q' v) q η = 0 := by
  have hq := differentiableAt_left_mld (J := fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2)
    F.analyticOnNhd_out q v
  refine fderiv_eq_of_line_mlh hq ?_
  have hs : ∀ i r r', sees r r' →
      HasDerivAt (fun τ : ℝ => F.sc i r r' (q + τ • η) (v r) (v r')) 0 0 := by
    intro i r r' hrr
    have e : AnalyticOnNhd ℝ (fun q' => F.sc i r r' q' (v r) (v r')) Set.univ :=
      (F.analytic_sc i r r').comp (f := fun q' => (q', v r, v r'))
        (analyticOnNhd_id.prod analyticOnNhd_const) (Set.mapsTo_univ _ _)
    exact (hasDerivAt_comp_line_mld (e q (Set.mem_univ _)).differentiableAt η).congr_deriv
      (h2 i r r' hrr _ _)
  have hy : ∀ i t', HasDerivAt (fun τ : ℝ => F.val i (q + τ • η) (v t')) 0 0 := by
    intro i t'
    have e : AnalyticOnNhd ℝ (fun q' => F.val i q' (v t')) Set.univ :=
      (F.analytic_val i).comp (f := fun q' => (q', v t'))
        (analyticOnNhd_id.prod analyticOnNhd_const) (Set.mapsTo_univ _ _)
    exact (hasDerivAt_comp_line_mld (e q (Set.mem_univ _)).differentiableAt η).congr_deriv (h1 i _)
  have h := F.hasDerivAt_out (q := fun τ => q + τ • η) (v := fun _ => v) (y := fun _ _ => 0) hs hy
  refine h.congr_deriv (funext fun t => ?_)
  simp only [smul_zero, Finset.sum_const_zero]
  rfl

omit [DecidableEq T] [DecidableEq d] in
/-- **The output of a layer of heads moves along `𝓛(v) Y`** if every value moves along
`val_i(v_s) Y` and no score at the pairs of tokens that the mask allows moves. -/
theorem HeadForm.hasDerivAt_out_basis (F : HeadForm s sees H) {q : ℝ → s.Wt}
    {v : ℝ → Matrix T d ℝ} {q₀ : s.Wt} {v₀ : Matrix T d ℝ} (hq : q 0 = q₀) (hv : v 0 = v₀)
    (Y : Matrix d d ℝ) (hs : ∀ i r r', sees r r' →
      HasDerivAt (fun τ => F.sc i r r' (q τ) (v τ r) (v τ r')) 0 0)
    (hy : ∀ i t', HasDerivAt (fun τ => F.val i (q τ) (v τ t')) (F.val i q₀ (v₀ t') ᵥ* Y) 0) :
    HasDerivAt (fun τ => s.out (q τ) (v τ)) (s.out q₀ v₀ * Y) 0 := by
  subst hq hv
  refine (F.hasDerivAt_out hs hy).congr_deriv (funext fun t => ?_)
  rw [Matrix.mul_apply_eq_vecMul, F.out_eq, Matrix.sum_vecMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_vecMul]
  exact Finset.sum_congr rfl fun t' _ => (smul_vecMul _ _ _).symm

end Heads

/-! ### The symmetries -/

omit [Fintype H] [DecidableEq T] [Fintype T] in
/-- **The directions are independent** if `W_DKV`, `W_KR`, `W_Q,i` and `W_UV,i` have independent
columns. -/
theorem directDir_injective (ν : Normalization) (Rot : Matrix dR dR ℝ)
    {q : DirectWt d H dh dc dR} (h1 : q.1.DKV.rank = Fintype.card dc)
    (h2 : q.1.KR.rank = Fintype.card dR) (h3 : ∀ i, (q.1.Q i).rank = Fintype.card dh)
    (h4 : ∀ i, (q.1.UV i).rank = Fintype.card dh) : Function.Injective (directDir ν Rot q) := by
  intro x y h
  have e := congrArg (withDQ 0) h
  rw [withDQ_directDir, withDQ_directDir] at e
  have e1 := mlaDir_injective ν ν Rot (q := withDQ 1 q) h1 Matrix.rank_one h2 h3 h4 e
  have e2 : x.1 = y.1 := congrArg (fun r => r.1) e1
  have e3 : x.2 = y.2 := congrArg (fun r => r.2.2) e1
  exact Prod.ext e2 e3

omit [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- **Along the directions of the maps (i), (iii), (iv) and (v) no value moves,** since none does
for latent attention with `W_DQ = 1`. -/
theorem fderiv_directVal_directDir {ν : Normalization} (hν : ν.Pos) (Rot : Matrix dR dR ℝ) (i : H)
    (q : DirectWt d H dh dc dR) (x : DirectLie H dh dc dR ν Rot) (b : d → ℝ) :
    fderiv ℝ (fun q' => directVal ν i q' b) q (directDir ν Rot q x) = 0 := by
  rw [fderiv_directVal hν 1, withDQ_directDir, fderiv_mlaVal_mlaDir hν]

omit [DecidableEq dh] [DecidableEq dc] in
/-- **Along the directions of the maps (i), (iii), (iv) and (v) no score moves,** if every matrix
that commutes with `𝓡` commutes with the kernel of the pair of tokens. -/
theorem fderiv_directScore_directDir {ν : Normalization} (hν : ν.Pos) {Rot Kr : Matrix dR dR ℝ}
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : ∀ Γ : Matrix dR dR ℝ, Γ * Rot = Rot * Γ → Γ * Kr = Kr * Γ) (i : H)
    (q : DirectWt d H dh dc dR) (x : DirectLie H dh dc dR ν Rot) (a b : d → ℝ) :
    fderiv ℝ (fun q' => directScore ν Kr i q' a b) q (directDir ν Rot q x) = 0 := by
  rw [fderiv_directScore hν, withDQ_directDir, fderiv_mlaScore_mlaDir hν hν hR hK, mul_zero]

omit [Fintype H] [Fintype dh] [Fintype dc] [Fintype dR] [DecidableEq d] [DecidableEq dh]
  [DecidableEq dc] [DecidableEq dR] [Fintype T] [DecidableEq T] in
/-- **The direction of the change of basis (2)** at the weights `q`: the reads `W_DKV`, `W_KR`,
`W_Q,i` and `W_QR,i` move along `-Y W_read`, and the write along `W_write Y`. -/
def directBasisDir (q : DirectWt d H dh dc dR) : Matrix d d ℝ →ₗ[ℝ] DirectWt d H dh dc dR where
  toFun Y := ((-(Y * q.1.DKV), -(Y * q.1.KR), fun i => -(Y * q.1.Q i), 0, 0,
    fun i => -(Y * q.1.QR i)), q.2 * Y)
  map_add' Y Y' := by
    simp only [Matrix.add_mul, Matrix.mul_add, neg_add, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' c Y := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg, Prod.smul_mk, smul_zero,
      RingHom.id_apply]
    rfl

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- **The change of basis (2) to first order:** if the input moves along `v Y` and the weights along
`directBasisDir q Y`, the output moves along `𝓛(v) Y`. -/
theorem fderiv_directSpec_basis (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {ν : Normalization} (hν : ν.Pos) (q : DirectWt d H dh dc dR)
    (Y : Matrix d d ℝ) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' => (directSpec d sees H dh dc dR K ν).out q' v) q (directBasisDir q Y)
      + fderiv ℝ ((directSpec d sees H dh dc dR K ν).out q) v (v * Y)
      = (directSpec d sees H dh dc dR K ν).out q v * Y := by
  obtain ⟨F, hval, hsc⟩ := exists_headForm_direct (d := d) (H := H) (dh := dh) (dc := dc) sees K ν
    hν
  -- the two derivatives add up to the derivative along one line
  have hJ := (F.analyticOnNhd_out (q, v) (Set.mem_univ _)).differentiableAt
  refine (fderiv_add_fderiv_mld hJ (directBasisDir q Y) (v * Y)).trans ?_
  refine fderiv_eq_of_line_mlh hJ ?_
  -- along this line the rows of `v W_read` do not move
  have hl : ∀ {n : Type} [Fintype n] (M : Matrix d n ℝ) (r : T),
      HasDerivAt (fun τ : ℝ => (v r + τ • (v * Y) r) ᵥ* (M + τ • -(Y * M))) 0 0 := by
    intro n _ M r
    refine (hasDerivAt_vecMul_mlh (hasDerivAt_line_mlh (v r) ((v * Y) r))
      (hasDerivAt_line_mlh M (-(Y * M)))).congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [Matrix.mul_apply_eq_vecMul, vecMul_vecMul, vecMul_neg, add_neg_cancel]
  have hl' : ∀ r : T, HasDerivAt (fun τ : ℝ =>
      ν.row ((v r + τ • (v * Y) r) ᵥ* (q.1.DKV + τ • -(Y * q.1.DKV)))) 0 0 := by
    intro r
    have e := (Normalization.differentiable_row hν _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hl q.1.DKV r)
    rwa [map_zero] at e
  -- the matrices inside the layer stay the same
  have hc : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] (M : X) (τ : ℝ), M + τ • (0 : X) = M :=
    fun M τ => by rw [smul_zero, add_zero]
  have hc' : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] (M M' : X), M + (0 : ℝ) • M' = M :=
    fun M M' => by rw [zero_smul, add_zero]
  refine F.hasDerivAt_out_basis (q := fun τ => q + τ • directBasisDir q Y)
    (v := fun τ => v + τ • (v * Y)) (hc' _ _) (hc' _ _) Y (fun i r r' _ => ?_) fun i t' => ?_
  · -- the scores: all four rows in them stay the same
    have e1 := hasDerivAt_dotProduct_mlh (hl (q.1.Q i) r)
      (hasDerivAt_vecMul_mlh (hl' r') (hasDerivAt_const (0 : ℝ) (q.1.UK i)))
    have e2 := hasDerivAt_dotProduct_mlh (hl (q.1.QR i) r)
      (hasDerivAt_mulVec_mlh (hasDerivAt_const (0 : ℝ) (K r r')) (hl q.1.KR r'))
    have e3 := (e1.fun_add e2).const_mul (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹
    have e4 : (fun τ : ℝ => F.sc i r r' (q + τ • directBasisDir q Y) ((v + τ • (v * Y)) r)
        ((v + τ • (v * Y)) r')) = fun τ => (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
        (((v r + τ • (v * Y) r) ᵥ* (q.1.Q i + τ • -(Y * q.1.Q i))) ⬝ᵥ
          (ν.row ((v r' + τ • (v * Y) r') ᵥ* (q.1.DKV + τ • -(Y * q.1.DKV))) ᵥ* q.1.UK i)
        + ((v r + τ • (v * Y) r) ᵥ* (q.1.QR i + τ • -(Y * q.1.QR i))) ⬝ᵥ
          (K r r' *ᵥ ((v r' + τ • (v * Y) r') ᵥ* (q.1.KR + τ • -(Y * q.1.KR))))) := by
      funext τ
      refine ((hsc i r r' _ _ _).trans (directScore_eq_rows ν (K r r') i _ _ _)).trans ?_
      show _ * (_ ⬝ᵥ (_ ᵥ* (q.1.UK i + τ • (0 : Matrix dc dh ℝ))) + _) = _
      rw [hc]
      rfl
    rw [e4]
    refine e3.congr_deriv ?_
    simp only [zero_dotProduct, zero_vecMul, vecMul_zero, zero_mulVec, mulVec_zero, add_zero,
      dotProduct_zero, mul_zero]
  · -- the values: `ν(b W_DKV) W_UV,i` stays the same, and `W_O,i` moves along `W_O,i Y`
    have e1 := hasDerivAt_vecMul_mlh (hl' t') (hasDerivAt_mul_mlh
      (hasDerivAt_const (0 : ℝ) (q.1.UV i)) (hasDerivAt_line_mlh (headWrite q.2 i)
        (headWrite q.2 i * Y)))
    have e2 : (fun τ : ℝ => F.val i (q + τ • directBasisDir q Y) ((v + τ • (v * Y)) t'))
        = fun τ => ν.row ((v t' + τ • (v * Y) t') ᵥ* (q.1.DKV + τ • -(Y * q.1.DKV)))
          ᵥ* (q.1.UV i * (headWrite q.2 i + τ • (headWrite q.2 i * Y))) := by
      funext τ
      refine (hval i _ _).trans ?_
      show _ ᵥ* ((q.1.UV i + τ • (0 : Matrix dc dh ℝ)) * _) = _
      rw [hc]
      rfl
    rw [e2]
    refine e1.congr_deriv ?_
    simp only [zero_smul, add_zero, zero_vecMul, zero_add, Matrix.zero_mul]
    exact ((congrArg (· ᵥ* Y) (hval i q (v t'))).trans (by
      rw [directVal, vecMul_vecMul, Matrix.mul_assoc])).symm

omit [DecidableEq T] in
/-- **The symmetries of latent attention without query compression:** the directions of the maps
(i), (iii), (iv) and (v) of Proposition 1, and the change of basis (2), which now also acts on
`W_Q,i` and `W_QR,i`. -/
theorem hasSymmetries_direct (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν : Normalization) (hν : ν.Pos)
    (h2 : Fintype.card dh ≤ Fintype.card dc)
    (h7 : Fintype.card dc + Fintype.card dR ≤ Fintype.card d)
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hK : CommutesWith sees K Rot) :
    (directSpec d sees H dh dc dR K ν).HasSymmetries
      (ν.dim (Fintype.card dc) + 2 * Fintype.card H * Fintype.card dh ^ 2
        + Module.finrank ℝ (Skips.commutant Rot)) := by
  -- at generic weights four kinds of matrices have independent columns
  have g1 : Generically fun q : DirectWt d H dh dc dR => q.1.DKV.rank = Fintype.card dc :=
    generically_rank_linear_mlf (E := DirectWt d H dh dc dR) (by omega) (fun q => q.1.DKV)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((M, 0, 0, 0, 0, 0), 0), rfl⟩
  have g2 : Generically fun q : DirectWt d H dh dc dR => q.1.KR.rank = Fintype.card dR :=
    generically_rank_linear_mlf (E := DirectWt d H dh dc dR) (by omega) (fun q => q.1.KR)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, M, 0, 0, 0, 0), 0), rfl⟩
  have g3 : ∀ i, Generically fun q : DirectWt d H dh dc dR => (q.1.Q i).rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := DirectWt d H dh dc dR) (by omega) (fun q => q.1.Q i)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, fun _ => M, 0, 0, 0), 0), rfl⟩
  have g4 : ∀ i, Generically fun q : DirectWt d H dh dc dR => (q.1.UV i).rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := DirectWt d H dh dc dR) h2 (fun q => q.1.UV i)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, 0, 0, fun _ => M, 0), 0), rfl⟩
  obtain ⟨F, hval, hsc⟩ := exists_headForm_direct (d := d) (H := H) (dh := dh) (dc := dc) sees K ν
    hν
  refine ⟨F.analyticOnNhd_out, ?_, fun q => ⟨directBasisDir q, fun Y v =>
    fderiv_directSpec_basis sees K hν q Y v⟩⟩
  refine (g1.and (g2.and ((Generically.all g3).and (Generically.all g4)))).mono ?_
  rintro q ⟨e1, e2, e3, e4⟩
  -- the space of the directions of the maps (i), (iii), (iv) and (v)
  refine ⟨LinearMap.range (directDir ν Rot q), ?_, ?_⟩
  · exact ((LinearMap.finrank_range_of_inj (directDir_injective ν Rot e1 e2 e3 e4)).trans
      (finrank_directLie ν Rot)).ge
  · -- no value and no score moves
    rintro _ ⟨x, rfl⟩ v
    refine F.fderiv_out_eq_zero (fun i b => ?_) (fun i r r' hrr a b => ?_) v
    · have e : (fun q' => F.val i q' b) = fun q' => directVal ν i q' b :=
        funext fun q' => hval i q' b
      rw [e]
      exact fderiv_directVal_directDir hν Rot i q x b
    · have e : (fun q' => F.sc i r r' q' a b) = fun q' => directScore ν (K r r') i q' a b :=
        funext fun q' => hsc i r r' q' a b
      rw [e]
      exact fderiv_directScore_directDir hν hR (fun Γ hΓ => hK Γ hΓ r r' hrr) i q x a b

end HyperLatent
