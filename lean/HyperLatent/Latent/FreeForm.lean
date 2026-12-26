import HyperLatent.Latent.HeadForm

/-!
# Latent attention has a free form at generic weights

Paper, Appendix B.3 (the steps "Heads" and "One MLA layer" of the proof of Theorem 2), and Lemmas 10
and 11 for latent attention.

* `Generically.exists_forall_mlf`: countably many generic properties hold together at some point.
* `generically_mlaRegular`: the rank conditions hold at generic weights. Each of them is a minor
  that is not zero.
* `generically_indep_mla`: for one combination of the scores with integer coefficients, not all
  zero, that add up to zero for every token, there are inputs at which it does not vanish, at
  generic weights (the last part of the proof of Lemma 6).
* `good_mla`: at such weights the head form is `Good`; the matrix `B` of Lemma 10 is `W_DKV`.
* `exists_freeForm_mla`: so the layer has a free form there.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Generic weights -/

/-- **Countably many generic properties hold together at some point:** each of them holds almost
everywhere. -/
theorem Generically.exists_forall_mlf {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Countable ι] {P : ι → E → Prop} (h : ∀ i, Generically (P i)) :
    ∃ x, ∀ i, P i x := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h1 : ∀ᵐ x ∂(MeasureTheory.Measure.addHaar : MeasureTheory.Measure E), ∀ i, P i x :=
    MeasureTheory.ae_all_iff.2 fun i => (h i).ae _
  exact h1.exists

/-- **A generic matrix with at least as many rows as columns has independent columns:** a minor is
not zero. -/
theorem generically_rank_mlf {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (h : Fintype.card n ≤ Fintype.card m) :
    Generically fun M : Matrix m n ℝ => M.rank = Fintype.card n := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun M => (M.submatrix f id).det, ?_, ⟨Matrix.of fun i j => if i = f j then 1 else 0, ?_⟩,
    fun M hM => ?_⟩
  · -- the minor is a polynomial in the entries
    have h1 : (fun M : Matrix m n ℝ => (M.submatrix f id).det) = fun M => ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (f (σ i)) i := by
      funext M
      rw [Matrix.det_apply']
      rfl
    rw [h1]
    refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => ?_)
    have h2 : AnalyticOnNhd ℝ (fun M : Matrix m n ℝ => M (f (σ i))) Set.univ :=
      analyticOnNhd_pi_iff.1 analyticOnNhd_id (f (σ i))
    exact analyticOnNhd_pi_iff.1 h2 i
  · -- it is `1` at the matrix with the rows `e_j` at `f j`
    have h1 : (Matrix.of fun i j => if i = f j then (1 : ℝ) else 0 : Matrix m n ℝ).submatrix f id
        = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id, f.injective.eq_iff, Matrix.one_apply]
    show Matrix.det _ ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · -- a minor that is not zero has full rank
    refine le_antisymm (Matrix.rank_le_card_width M) ?_
    rw [← Matrix.rank_of_isUnit (M.submatrix f id)
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM))]
    exact Matrix.rank_submatrix_le M f id

/-- The same for a matrix that is a linear function, onto, of the point. -/
theorem generically_rank_linear_mlf {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (h : Fintype.card n ≤ Fintype.card m) (M : E → Matrix m n ℝ)
    (h_add : ∀ x y, M (x + y) = M x + M y) (h_smul : ∀ (c : ℝ) x, M (c • x) = c • M x)
    (hM : Function.Surjective M) : Generically fun x => (M x).rank = Fintype.card n :=
  let l : E →ₗ[ℝ] Matrix m n ℝ := { toFun := M, map_add' := h_add, map_smul' := h_smul }
  (generically_rank_mlf h).comp_linearMap (LinearMap.toContinuousLinearMap l) hM

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
variable {H dh dc dq dR : Type} [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc]
  [DecidableEq dc] [Fintype dq] [DecidableEq dq] [Fintype dR] [DecidableEq dR]

/-- **The rank conditions hold at generic weights,** in the scope of Appendix A, and the writes
`W_O,1, …, W_O,H` together have rank `d`. -/
theorem generically_mlaRegular (h2 : Fintype.card dh ≤ Fintype.card dc)
    (h3 : Fintype.card dh ≤ Fintype.card dq) (h5 : Fintype.card dR ≤ Fintype.card dq)
    (h6 : Fintype.card dq ≤ Fintype.card d)
    (h7 : Fintype.card dc + Fintype.card dR ≤ Fintype.card d)
    (h8 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    Generically fun q : MlaWt d H dh dc dq dR => MlaRegular q ∧ q.2.rank = Fintype.card d := by
  classical
  have hHd : Fintype.card (H × dh) = Fintype.card H * Fintype.card dh := Fintype.card_prod _ _
  -- the matrices of the layer one by one
  have g1 : Generically fun q : MlaWt d H dh dc dq dR => q.1.DQ.rank = Fintype.card dq :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h6
      (fun q => q.1.DQ) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, M, 0, 0, 0, 0, 0), 0), rfl⟩
  have g2 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR => (q.1.QR i).rank = Fintype.card dR :=
    fun i => generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h5
      (fun q => q.1.QR i) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, 0, 0, 0, 0, fun _ => M), 0), rfl⟩
  have g3 : Generically fun q : MlaWt d H dh dc dq dR =>
      (Matrix.fromCols q.1.DKV q.1.KR).rank = Fintype.card (dc ⊕ dR) :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by rwa [Fintype.card_sum])
      (fun q => Matrix.fromCols q.1.DKV q.1.KR)
      (fun _ _ => by ext i (j | j) <;> rfl) (fun _ _ => by ext i (j | j) <;> rfl)
      fun M => ⟨((M.toCols₁, 0, M.toCols₂, 0, 0, 0, 0), 0), Matrix.fromCols_toCols M⟩
  have g4 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR => (q.1.UQ i).rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h3
      (fun q => q.1.UQ i) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, 0, fun _ => M, 0, 0, 0), 0), rfl⟩
  have g5 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR => (q.1.UK i).rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h2
      (fun q => q.1.UK i) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, 0, 0, fun _ => M, 0, 0), 0), rfl⟩
  have g6 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR => (q.1.UV i).rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h2
      (fun q => q.1.UV i) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, 0, 0, 0, fun _ => M, 0), 0), rfl⟩
  have g7 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR =>
      (headWrite q.2 i)ᵀ.rank = Fintype.card dh :=
    fun i => generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by omega)
      (fun q => (headWrite q.2 i)ᵀ)
      (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨(0, Matrix.of fun p k => M k p.2), rfl⟩
  have g8 : Generically fun q : MlaWt d H dh dc dq dR => q.2.rank = Fintype.card d :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by rwa [hHd])
      (fun q => q.2) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨(0, M), rfl⟩
  -- the matrices `[W_UV,1 | … | W_UV,H]` and `[W_UQ,1 | … | W_UQ,H]`, transposed
  have g9 : Generically fun q : MlaWt d H dh dc dq dR =>
      (Matrix.of fun (p : H × dh) c => q.1.UV p.1 c p.2).rank = Fintype.card dc :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by rw [hHd]; omega)
      (fun q => Matrix.of fun (p : H × dh) c => q.1.UV p.1 c p.2)
      (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, 0, 0, 0, fun i => Matrix.of fun c k => M (i, k) c, 0), 0), rfl⟩
  have g10 : Generically fun q : MlaWt d H dh dc dq dR =>
      (Matrix.of fun (p : H × dh) c => q.1.UQ p.1 c p.2).rank = Fintype.card dq :=
    generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by rw [hHd]; omega)
      (fun q => Matrix.of fun (p : H × dh) c => q.1.UQ p.1 c p.2)
      (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, 0, fun i => Matrix.of fun c k => M (i, k) c, 0, 0, 0), 0), rfl⟩
  refine ((g1.and ((Generically.all g2).and (g3.and ((Generically.all g4).and
    ((Generically.all g5).and ((Generically.all g6).and ((Generically.all g7).and
      (g8.and (g9.and g10))))))))).mono ?_)
  rintro q ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
  -- `c U_i N_i = 0` for all `i` gives `c U_i = 0`, as `N_i` has independent rows, hence `c = 0`
  have key : ∀ {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] (U : H → Matrix n dh ℝ)
      (N : H → Matrix dh k ℝ), (Matrix.of fun (p : H × dh) c => U p.1 c p.2).rank = Fintype.card n →
      (∀ i, (N i).rank = Fintype.card dh) →
      ∀ c : n → ℝ, (∀ i, c ᵥ* (U i * N i) = 0) → c = 0 := by
    intro n k _ _ _ U N hU hN c hc
    obtain ⟨L, hL⟩ := exists_left_inverse_mlh hU
    have h9 : (Matrix.of fun (p : H × dh) c => U p.1 c p.2) *ᵥ c = 0 := by
      funext p
      obtain ⟨X, hX⟩ := exists_right_inverse_mlh (hN p.1)
      have e := congrArg (fun y => y ᵥ* X) (hc p.1)
      simp only [vecMul_vecMul, zero_vecMul] at e
      rw [Matrix.mul_assoc, hX, Matrix.mul_one] at e
      exact (dotProduct_comm _ _).trans (congrFun e p.2)
    have h10 := congrArg (fun y => L *ᵥ y) h9
    simp only [mulVec_mulVec, mulVec_zero] at h10
    rwa [hL, one_mulVec] at h10
  have e7' : ∀ i, (headWrite q.2 i).rank = Fintype.card dh := fun i => by
    rw [← Matrix.rank_transpose]; exact e7 i
  exact ⟨{ rank_DQ := e1
           rank_QR := e2
           rank_DKV_KR := by rw [e3, Fintype.card_sum]
           values := key _ _ e9 e7'
           queries := key _ _ e10 fun i => by rw [Matrix.rank_transpose]; exact e5 i
           rank_UQ := e4
           rank_UK := e5
           rank_UV := e6
           rank_O := e7' }, e8⟩

/-! ### No relation between the scores -/

omit [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq dR] in
/-- **One score alone:** for a head `i₀` and two tokens `r₀ ≠ s₀` there are weights and inputs at
which `sc_{i₀}(v_{r₀}, v_{s₀})` is not zero and all other scores vanish. Only head `i₀` has queries,
`W_DQ` reads only one coordinate of the hidden states and `W_DKV` only another one. -/
theorem exists_single_score [DecidableEq T] [DecidableEq H] {ν ν' : Normalization} (hν : ν.Pos)
    (hν' : ν'.Pos)
    [Nonempty dh] [Nonempty dc] [Nonempty dq] (hd : 2 ≤ Fintype.card d)
    (Kr : T → T → Matrix dR dR ℝ) (i₀ : H) {r₀ s₀ : T} (hrs : r₀ ≠ s₀) :
    ∃ (q : MlaWt d H dh dc dq dR) (v : Matrix T d ℝ),
      mlaScore ν ν' (Kr r₀ s₀) i₀ q (v r₀) (v s₀) ≠ 0 ∧ ∀ i r s, ¬ (i = i₀ ∧ r = r₀ ∧ s = s₀) →
        mlaScore ν ν' (Kr r s) i q (v r) (v s) = 0 := by
  obtain ⟨e₁, e₂, he⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le one_lt_two hd)
  let h₀ : dh := Classical.arbitrary dh
  let c₀ : dc := Classical.arbitrary dc
  let c₁ : dq := Classical.arbitrary dq
  let q : MlaWt d H dh dc dq dR := ((Matrix.single e₂ c₀ 1, Matrix.single e₁ c₁ 1, 0,
    fun i => if i = i₀ then Matrix.single c₁ h₀ 1 else 0, fun _ => Matrix.single c₀ h₀ 1, 0, 0), 0)
  let v : Matrix T d ℝ := fun r => if r = r₀ then Pi.single e₁ 1 else if r = s₀ then Pi.single e₂ 1
    else 0
  -- the latents of the tokens: `c'` is not zero only at `r₀`, and `c` only at `s₀`
  have hS : ∀ r, v r ᵥ* q.1.DQ = if r = r₀ then Pi.single c₁ 1 else 0 := by
    intro r
    show (if r = r₀ then Pi.single e₁ 1 else if r = s₀ then Pi.single e₂ 1 else 0 : d → ℝ)
      ᵥ* Matrix.single e₁ c₁ (1 : ℝ) = _
    split_ifs with h1 h2
    · rw [single_one_vecMul]
      funext j
      simp [Matrix.row, Matrix.single_apply, Pi.single_apply, eq_comm]
    · rw [single_one_vecMul]
      funext j
      simp [Matrix.row, he]
    · exact zero_vecMul _
  have hP : ∀ r, v r ᵥ* q.1.DKV = if r = s₀ then Pi.single c₀ 1 else 0 := by
    intro r
    show (if r = r₀ then Pi.single e₁ 1 else if r = s₀ then Pi.single e₂ 1 else 0 : d → ℝ)
      ᵥ* Matrix.single e₂ c₀ (1 : ℝ) = _
    by_cases h1 : r = r₀
    · have h2 : r ≠ s₀ := fun h => hrs (h1.symm.trans h)
      rw [ite_eq_left h1, ite_eq_right h2, single_one_vecMul]
      funext j
      simp [Matrix.row, he.symm]
    · rw [ite_eq_right h1]
      split_ifs with h2
      · rw [single_one_vecMul]
        funext j
        simp [Matrix.row, Matrix.single_apply, Pi.single_apply, eq_comm]
      · exact zero_vecMul _
  -- there is no rotary part
  have hsc : ∀ i r s, mlaScore ν ν' (Kr r s) i q (v r) (v s)
      = (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ * (ν'.row (v r ᵥ* q.1.DQ)
        ⬝ᵥ ((q.1.UQ i * (q.1.UK i)ᵀ) *ᵥ ν.row (v s ᵥ* q.1.DKV))) := by
    intro i r s
    show _ * (_ ⬝ᵥ (_ + ((0 : Matrix dq dR ℝ) * Kr r s * _) *ᵥ _)) = _
    rw [Matrix.zero_mul, Matrix.zero_mul, zero_mulVec, add_zero]
  refine ⟨q, v, ?_, fun i r s h => ?_⟩
  · have hF : q.1.UQ i₀ * (q.1.UK i₀)ᵀ = Matrix.single c₁ c₀ 1 := by
      show (if i₀ = i₀ then Matrix.single c₁ h₀ (1 : ℝ) else 0) * (Matrix.single c₀ h₀ (1 : ℝ))ᵀ = _
      rw [ite_eq_left rfl, Matrix.transpose_single, Matrix.single_mul_single_same, one_mul]
    rw [hsc, hS, hP, hF, ite_eq_left rfl, ite_eq_left rfl, Normalization.row_eq,
      Normalization.row_eq, smul_dotProduct, mulVec_smul, dotProduct_smul, single_one_dotProduct,
      mulVec_single_one]
    have hw : (0 : ℝ) < Fintype.card dh + Fintype.card dR :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_nonneg _)
    refine mul_ne_zero (inv_pos.2 (Real.sqrt_pos.2 hw)).ne' (smul_ne_zero
      (Normalization.sqrt_sq_inv_pos hν' _).ne' (smul_ne_zero
        (Normalization.sqrt_sq_inv_pos hν _).ne' ?_))
    simp [Matrix.col]
  · rw [hsc, hS, hP]
    by_cases hi : i = i₀
    · by_cases hr : r = r₀
      · have hs : s ≠ s₀ := fun hs => h ⟨hi, hr, hs⟩
        rw [ite_eq_right hs, Normalization.row_zero, mulVec_zero, dotProduct_zero, mul_zero]
      · rw [ite_eq_right hr, Normalization.row_zero, zero_dotProduct, mul_zero]
    · have hU : q.1.UQ i = 0 := ite_eq_right hi
      rw [hU, Matrix.zero_mul, zero_mulVec, dotProduct_zero, mul_zero]

omit [DecidableEq dR] in
/-- **No combination of the scores vanishes for all inputs, at generic weights:** for one
combination with integer coefficients, not all zero, that add up to zero for every token and head.
This is the last part of the proof of Lemma 6. -/
theorem generically_indep_mla {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos) [Nonempty dh]
    [Nonempty dc]
    [Nonempty dq] (hd : 2 ≤ Fintype.card d) (Kr : T → T → Matrix dR dR ℝ) (κ : H → T → T → ℤ) :
    Generically fun q : MlaWt d H dh dc dq dR => (∀ i r, ∑ s, κ i r s = 0) → κ ≠ 0 →
      ∃ v : Matrix T d ℝ,
        ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * mlaScore ν ν' (Kr r s) i q (v r) (v s) ≠ 0 := by
  classical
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
  -- the weights and inputs with one score alone
  obtain ⟨q₀, v, h1, h2⟩ := exists_single_score (d := d) (dc := dc) (dq := dq) (dh := dh) hν hν' hd
    Kr
    i₀ hrs
  refine ⟨fun q => ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * mlaScore ν ν' (Kr r s) i q (v r) (v s), ?_,
    ⟨q₀, ?_⟩, fun q hq _ _ => ⟨v, hq⟩⟩
  · exact Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun r _ =>
      Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
        (analyticOnNhd_mlaScore hν hν' (Kr r s) i analyticOnNhd_id analyticOnNhd_const
          analyticOnNhd_const)
  · show ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * mlaScore ν ν' (Kr r s) i q₀ (v r) (v s) ≠ 0
    rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun s _ => by rw [h2 i r s fun h => hi h.1, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r₀ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
        rw [h2 i₀ r s fun h => hr h.2.1, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single s₀ (fun s _ hs => by rw [h2 i₀ r₀ s fun h => hs h.2.2, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
    exact mul_ne_zero (Int.cast_ne_zero.2 hne) h1

/-! ### The values at weights with the rank conditions -/

section Values

variable {ν : Normalization} {q : MlaWt d H dh dc dq dR}

omit [DecidableEq d] [Fintype H] [DecidableEq dh] [DecidableEq dq] in
/-- With the rank conditions, `W_DKV` and `W_KR` have left inverses `L₁`, `L₂` that annihilate the
other matrix. -/
theorem MlaRegular.exists_left_inverses (hq : MlaRegular q) :
    ∃ (L₁ : Matrix dc d ℝ) (L₂ : Matrix dR d ℝ), L₁ * q.1.DKV = 1 ∧ L₁ * q.1.KR = 0
      ∧ L₂ * q.1.DKV = 0 ∧ L₂ * q.1.KR = 1 := by
  obtain ⟨L, hL⟩ := exists_left_inverse_mlh (A := Matrix.fromCols q.1.DKV q.1.KR)
    (by rw [hq.rank_DKV_KR, Fintype.card_sum])
  have hL' : Matrix.fromBlocks (L.toRows₁ * q.1.DKV) (L.toRows₁ * q.1.KR) (L.toRows₂ * q.1.DKV)
      (L.toRows₂ * q.1.KR) = Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromRows_mul_fromCols, Matrix.fromRows_toRows, hL, Matrix.fromBlocks_one]
  obtain ⟨h11, h12, h21, h22⟩ := Matrix.fromBlocks_inj.1 hL'
  exact ⟨L.toRows₁, L.toRows₂, h11, h12, h21, h22⟩

omit [DecidableEq d] [Fintype H] [DecidableEq dh] [DecidableEq dc] [Fintype dq] [DecidableEq dq]
  [Fintype dR] [DecidableEq dR] in
/-- `val_i(b) = (b W_DKV) V_i / √ς`. -/
theorem mlaVal_eq_smul (ν : Normalization) (i : H) (q : MlaWt d H dh dc dq dR) (b : d → ℝ) :
    mlaVal ν i q b = (Real.sqrt (ν.sq (b ᵥ* q.1.DKV)))⁻¹
      • ((b ᵥ* q.1.DKV) ᵥ* (q.1.UV i * headWrite q.2 i)) := by
  rw [mlaVal, Normalization.row_eq, smul_vecMul]

omit [DecidableEq d] [Fintype H] [DecidableEq dq] in
/-- **Every row of `W_O,i` is a multiple of a value** of head `i`. -/
theorem MlaRegular.exists_val_eq (hν : ν.Pos) (hq : MlaRegular q) (i : H) (k : dh) :
    ∃ (b : d → ℝ) (c : ℝ), c ≠ 0 ∧ mlaVal ν i q b = c • headWrite q.2 i k := by
  obtain ⟨L₁, _, h1, _, _, _⟩ := hq.exists_left_inverses
  obtain ⟨L, hL⟩ := exists_left_inverse_mlh (hq.rank_UV i)
  -- the row `b` with `b W_DKV = L_k`, where `L W_UV,i = 1`
  refine ⟨L k ᵥ* L₁, _, (Normalization.sqrt_sq_inv_pos hν ((L k ᵥ* L₁) ᵥ* q.1.DKV)).ne', ?_⟩
  have e : (L k ᵥ* L₁) ᵥ* q.1.DKV = L k := by rw [vecMul_vecMul, h1, vecMul_one]
  rw [mlaVal_eq_smul, e]
  exact congrArg _ ((Matrix.mul_apply_eq_vecMul _ _ _).symm.trans
    (by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]))

omit [DecidableEq d] [Fintype H] [DecidableEq dq] in
/-- **Every head has values that are not zero.** -/
theorem MlaRegular.val_ne_zero [Nonempty dh] (hν : ν.Pos) (hq : MlaRegular q) (i : H) :
    ∃ b, mlaVal ν i q b ≠ 0 := by
  let k : dh := Classical.arbitrary dh
  obtain ⟨b, c, hc, hb⟩ := hq.exists_val_eq hν i k
  refine ⟨b, fun h => ?_⟩
  -- a row of `W_O,i` is not zero, since `W_O,i` has a right inverse
  obtain ⟨X, hX⟩ := exists_right_inverse_mlh (hq.rank_O i)
  have h1 : headWrite q.2 i k = 0 := (smul_eq_zero.1 (hb.symm.trans h)).resolve_left hc
  have h2 : (headWrite q.2 i * X) k = 0 := by
    rw [Matrix.mul_apply_eq_vecMul, h1, zero_vecMul]
  rw [hX] at h2
  have h3 := congrFun h2 k
  rw [Matrix.one_apply_eq] at h3
  exact one_ne_zero h3

omit [DecidableEq d] [DecidableEq dq] in
/-- **The values of all heads span `ℝ^d`,** if the writes have rank `d`. -/
theorem MlaRegular.span_val (hν : ν.Pos) (hq : MlaRegular q) (hW : q.2.rank = Fintype.card d) :
    Submodule.span ℝ {r : d → ℝ | ∃ i b, r = mlaVal ν i q b} = ⊤ := by
  have h1 : Submodule.span ℝ (Set.range q.2.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank_eq_finrank_span_row, hW, Module.finrank_fintype_fun_eq_card])
  rw [eq_top_iff, ← h1, Submodule.span_le]
  rintro _ ⟨⟨i, k⟩, rfl⟩
  -- the row `(i, k)` of the write is a multiple of a value of head `i`
  obtain ⟨b, c, hc, hb⟩ := hq.exists_val_eq hν i k
  have h2 : q.2.row (i, k) = c⁻¹ • mlaVal ν i q b := by
    rw [hb, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, b, rfl⟩)

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **A direction `p` of a row that moves no value satisfies `p W_DKV = 0`.** -/
theorem MlaRegular.val_sees (hν : ν.Pos) (hq : MlaRegular q) (a p : d → ℝ)
    (h : ∀ i, fderiv ℝ (mlaVal ν i q) a p = 0) : p ᵥ* q.1.DKV = 0 :=
  -- `Dν(a P)[p P] V_i = 0` for all `i`, and `Dν` is injective
  Normalization.eq_zero_of_fderiv_row hν (hq.values _ fun i => by
    rw [← fderiv_mlaVal_row hν]; exact h i)

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dq] in
/-- **The step "All `ξ_k` vanish" of the proof of Lemma 12,** for latent attention: if the values
move along a direction of the weights as they do when the row `b` moves along
`-ξ (1 - ‖b‖²/d) b`, then `ξ = 0`. The powers of `s` at `s b` are compared, and then a row `b₀` with
`b₀ W_DKV = 0` is added to `b`; there is one, since `d_c + d_R ≤ d`. -/
theorem MlaRegular.radial [Nonempty d] [Nonempty dc] [Nonempty dR] (hν : ν.Pos)
    (hq : MlaRegular q) (η : MlaWt d H dh dc dq dR) (ξ : ℝ)
    (h : ∀ i b, fderiv ℝ (fun q' => mlaVal ν i q' b) q η
      + ξ • fderiv ℝ (mlaVal ν i q) b ((1 - (b ⬝ᵥ b) / (Fintype.card d : ℝ)) • b) = 0) :
    ξ = 0 := by
  classical
  obtain ⟨L₁, L₂, h11, h12, h21, h22⟩ := hq.exists_left_inverses
  have hβ := Normalization.const_pos hν
  -- `y = b P V_i` and `x = b (P' V_i + P V'_i)`
  let V : H → Matrix dc d ℝ := fun i => q.1.UV i * headWrite q.2 i
  let V' : H → Matrix dc d ℝ := fun i => η.1.UV i * headWrite q.2 i + q.1.UV i * headWrite η.2 i
  let y : H → (d → ℝ) → d → ℝ := fun i b => (b ᵥ* q.1.DKV) ᵥ* V i
  let x : H → (d → ℝ) → d → ℝ := fun i b => (b ᵥ* η.1.DKV) ᵥ* V i + (b ᵥ* q.1.DKV) ᵥ* V' i
  let D : (d → ℝ) → ℝ := fun b => ν.coef dc * ((b ᵥ* q.1.DKV) ⬝ᵥ (b ᵥ* η.1.DKV))
  let n : (d → ℝ) → ℝ := fun b => (b ⬝ᵥ b) / (Fintype.card d : ℝ)
  -- the assumption without the roots
  have h1 : ∀ i b j, ν.sq (b ᵥ* q.1.DKV) * x i b j - D b * y i b j
      + ξ * (1 - n b) * ν.const * y i b j = 0 := by
    intro i b j
    have hς := (Normalization.sq_pos hν (b ᵥ* q.1.DKV)).ne'
    have hs := (Normalization.sqrt_sq_inv_pos hν (b ᵥ* q.1.DKV)).ne'
    have e := congrFun (h i b) j
    rw [fderiv_mlaVal hν, fderiv_mlaVal_row hν, smul_vecMul, map_smul,
      Normalization.fderiv_row_self hν, Normalization.fderiv_row hν, Normalization.row_eq] at e
    simp only [smul_vecMul, sub_vecMul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.zero_apply] at e
    have e2 : (Real.sqrt (ν.sq (b ᵥ* q.1.DKV)))⁻¹ * (x i b j
        - D b / ν.sq (b ᵥ* q.1.DKV) * y i b j
        + ξ * (1 - n b) * (ν.const / ν.sq (b ᵥ* q.1.DKV)) * y i b j) = 0 := by
      refine Eq.trans ?_ e
      simp only [x, y, D, n, V, V', Pi.add_apply]
      ring
    have e3 := congrArg (fun z => ν.sq (b ᵥ* q.1.DKV) * z) ((mul_eq_zero.1 e2).resolve_left hs)
    simp only [mul_zero] at e3
    refine Eq.trans ?_ e3
    field_simp
  -- the powers of `s` at `s b`: `x = -ξ y` and `(ξ α ‖b P‖² + D + ξ β ‖b‖²/d) y = 0`
  have h2 : ∀ i b j, x i b j = -ξ * y i b j ∧ (ξ * (ν.coef dc * ((b ᵥ* q.1.DKV) ⬝ᵥ (b ᵥ* q.1.DKV)))
      + D b + ξ * ν.const * n b) * y i b j = 0 := by
    intro i b j
    have e1 := h1 i b j
    have e2 := h1 i ((2 : ℝ) • b) j
    simp only [x, y, D, n, smul_vecMul, Normalization.sq_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_div_assoc] at e2
    simp only [x, y, D, n, Normalization.sq, Pi.add_apply] at e1 ⊢
    have e3 : ν.const * (((b ᵥ* η.1.DKV) ᵥ* V i) j + ((b ᵥ* q.1.DKV) ᵥ* V' i) j
        + ξ * ((b ᵥ* q.1.DKV) ᵥ* V i) j) = 0 := by linarith
    have e4 := (mul_eq_zero.1 e3).resolve_left hβ.ne'
    refine ⟨by linarith, ?_⟩
    have e5 : ((b ᵥ* η.1.DKV) ᵥ* V i) j + ((b ᵥ* q.1.DKV) ᵥ* V' i) j
        = -ξ * ((b ᵥ* q.1.DKV) ᵥ* V i) j := by linarith
    rw [e5] at e1
    linarith
  -- if `b P ≠ 0`, some `b P V_i` is not zero
  have h3 : ∀ b, b ᵥ* q.1.DKV ≠ 0 → ξ * (ν.coef dc * ((b ᵥ* q.1.DKV) ⬝ᵥ (b ᵥ* q.1.DKV)))
      + D b + ξ * ν.const * n b = 0 := by
    intro b hb
    by_contra hne
    exact hb (hq.values _ fun i => funext fun j =>
      (mul_eq_zero.1 (h2 i b j).2).resolve_left hne)
  -- a row `b₀ ≠ 0` with `b₀ P = 0`; then also `b₀ P' = 0`
  let k₀ : dR := Classical.arbitrary dR
  let b₀ : d → ℝ := (Pi.single k₀ 1 : dR → ℝ) ᵥ* L₂
  have hb0 : b₀ ᵥ* q.1.DKV = 0 := by
    show ((Pi.single k₀ 1 : dR → ℝ) ᵥ* L₂) ᵥ* q.1.DKV = 0
    rw [vecMul_vecMul, h21, vecMul_zero]
  have hb0' : b₀ ᵥ* η.1.DKV = 0 := hq.values _ fun i => funext fun j => by
    have e := (h2 i b₀ j).1
    simp only [x, y, hb0, zero_vecMul, add_zero, Pi.zero_apply, mul_zero] at e
    exact e
  have hb0n : 0 < b₀ ⬝ᵥ b₀ := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (b₀ j)) fun e => ?_
    have e1 : b₀ = 0 := dotProduct_self_eq_zero.1 e.symm
    have e2 : b₀ ᵥ* q.1.KR = Pi.single k₀ 1 := by
      show ((Pi.single k₀ 1 : dR → ℝ) ᵥ* L₂) ᵥ* q.1.KR = _
      rw [vecMul_vecMul, h22, vecMul_one]
    rw [e1, zero_vecMul] at e2
    have e3 := congrFun e2 k₀
    rw [Pi.single_eq_same] at e3
    exact zero_ne_one e3
  -- a row `b₁` with `b₁ P ≠ 0`, and the equation at `b₁ + s b₀` for `s = 0, 1, -1`
  let c₀ : dc := Classical.arbitrary dc
  let b₁ : d → ℝ := (Pi.single c₀ 1 : dc → ℝ) ᵥ* L₁
  have hb1 : b₁ ᵥ* q.1.DKV ≠ 0 := by
    show ((Pi.single c₀ 1 : dc → ℝ) ᵥ* L₁) ᵥ* q.1.DKV ≠ 0
    rw [vecMul_vecMul, h11, vecMul_one]
    intro e
    have e1 := congrFun e c₀
    rw [Pi.single_eq_same] at e1
    exact one_ne_zero e1
  have h4 : ∀ s : ℝ, ξ * (ν.coef dc * ((b₁ ᵥ* q.1.DKV) ⬝ᵥ (b₁ ᵥ* q.1.DKV))) + D b₁
      + ξ * ν.const * n (b₁ + s • b₀) = 0 := by
    intro s
    have e1 : (b₁ + s • b₀) ᵥ* q.1.DKV = b₁ ᵥ* q.1.DKV := by
      rw [add_vecMul, smul_vecMul, hb0, smul_zero, add_zero]
    have e2 : (b₁ + s • b₀) ᵥ* η.1.DKV = b₁ ᵥ* η.1.DKV := by
      rw [add_vecMul, smul_vecMul, hb0', smul_zero, add_zero]
    have e := h3 (b₁ + s • b₀) (by rw [e1]; exact hb1)
    simp only [D, e1, e2] at e ⊢
    exact e
  -- the second difference in `s`
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  have h5 := h4 0
  have h6 := h4 1
  have h7 := h4 (-1)
  simp only [n, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    at h5 h6 h7
  have h8 : ξ * (ν.const * ((b₀ ⬝ᵥ b₀) / (Fintype.card d : ℝ))) = 0 := by
    field_simp at h5 h6 h7 ⊢
    linarith
  exact (mul_eq_zero.1 h8).resolve_right (mul_pos hβ (div_pos hb0n hd)).ne'

end Values

/-! ### Good weights -/

omit [DecidableEq T] [DecidableEq d] in
/-- **The head form is good** at weights with the rank conditions, if the writes have rank `d` and
no combination of the scores vanishes. The matrix `B` of Lemma 10 is `W_DKV`. -/
theorem good_mla [Nonempty d] [Nonempty H] [Nonempty dh] [Nonempty dc] [Nonempty dR]
    {sees : T → T → Prop} [DecidableRel sees] {K : T → T → Matrix dR dR ℝ} {Rot : Matrix dR dR ℝ}
    {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos) (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hR1 : IsUnit (Rot - 1).det) (F : HeadForm (mlaSpec d sees H dh dc dq dR K ν ν') sees H)
    (hval : ∀ i q b, F.val i q b = mlaVal ν i q b)
    (hsc : ∀ i r r' q a b, F.sc i r r' q a b = mlaScore ν ν' (K r r') i q a b)
    {q : MlaWt d H dh dc dq dR} (hq : MlaRegular q) (hW : q.2.rank = Fintype.card d)
    (hind : ∀ κ : H → T → T → ℤ, (∀ i r, ∑ s, κ i r s = 0) → κ ≠ 0 → ∃ v : Matrix T d ℝ,
      ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * mlaScore ν ν' (K r s) i q (v r) (v s) ≠ 0)
    {t s₁ s₂ : T} (hs1 : K t s₁ = Rot) (hs2 : K t s₂ = Rot * Rot) :
    Nonempty (F.Good q t s₁ s₂ (ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot))) := by
  -- the values and the scores of the head form, at `q` and as functions
  have hvq : ∀ i b, F.val i q b = mlaVal ν i q b := fun i b => hval i q b
  have hvq' : ∀ i, F.val i q = mlaVal ν i q := fun i => funext (hvq i)
  have hsq : ∀ i r r' a b, F.sc i r r' q a b = mlaScore ν ν' (K r r') i q a b :=
    fun i r r' a b => hsc i r r' q a b
  have hval2 : ∀ i b, (fun q' => F.val i q' b) = fun q' => mlaVal ν i q' b :=
    fun i b => funext fun q' => hval i q' b
  have hsc2 : ∀ i r r' a b, (fun q' => F.sc i r r' q' a b)
      = fun q' => mlaScore ν ν' (K r r') i q' a b :=
    fun i r r' a b => funext fun q' => hsc i r r' q' a b
  exact ⟨{
    rB := dc
    B := q.1.DKV
    B_ne_zero := fun h0 => by
      -- `W_DKV` has a left inverse
      obtain ⟨L₁, _, h, _⟩ := hq.exists_left_inverses
      rw [h0, Matrix.mul_zero] at h
      exact zero_ne_one h
    val_ne_zero := fun i => by
      obtain ⟨b, hb⟩ := hq.val_ne_zero hν i
      exact ⟨b, by rw [hvq]; exact hb⟩
    finrank_flat_le := fun V hV => finrank_flat_mla_le ν ν' hν hν' Rot hR hR1 q hq V fun η hη => by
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
    radial := fun η ξ h => hq.radial hν η ξ fun i b => by
      have e := h i b
      rw [hval2, hvq'] at e; exact e
    indep := fun κ _ h0 hκ => by
      obtain ⟨v, hv⟩ := hind κ h0 hκ
      refine ⟨v, ?_⟩
      simp only [hsq]
      exact hv }⟩

/-- **Layers of latent attention have a free form at some weights,** in the scope of Appendix A. -/
theorem exists_freeForm_mla (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν ν' : Normalization) (hν : ν.Pos)
    (hν' : ν'.Pos)
    (h2 : Fintype.card dh ≤ Fintype.card dc)
    (h3 : Fintype.card dh ≤ Fintype.card dq) (h4 : 2 ≤ Fintype.card dR)
    (h5 : Fintype.card dR ≤ Fintype.card dq) (h6 : Fintype.card dq ≤ Fintype.card d)
    (h7 : Fintype.card dc + Fintype.card dR ≤ Fintype.card d)
    (h8 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (t : T) (ht : TokenAt sees K Rot t)
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hR1 : IsUnit (Rot - 1).det) (e₀ : d → ℝ) :
    ∃ q, Nonempty (FreeForm (mlaSpec d sees H dh dc dq dR K ν ν') q t e₀
      (ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
        + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot))) := by
  classical
  -- no width is zero, and there is a head
  have hd : 2 ≤ Fintype.card d := by omega
  have hpos : 0 < Fintype.card H * Fintype.card dh := by omega
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty dR := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty dq := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty H := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_right hpos)
  have hdh : 0 < Fintype.card dh := Nat.pos_of_mul_pos_left hpos
  have : Nonempty dh := Fintype.card_pos_iff.1 hdh
  have : Nonempty dc := Fintype.card_pos_iff.1 (hdh.trans_le h2)
  -- weights with the rank conditions at which no combination of the scores vanishes
  obtain ⟨q, hq⟩ := Generically.exists_forall_mlf (E := MlaWt d H dh dc dq dR)
    fun κ : H → T → T → ℤ => (generically_mlaRegular h2 h3 h5 h6 h7 h8).and
      (generically_indep_mla hν hν' hd K κ)
  obtain ⟨F, hval, hsc⟩ := exists_headForm_mla (d := d) (H := H) (dh := dh) (dc := dc) (dq := dq)
    sees K ν ν' hν hν'
  obtain ⟨hself, s₁, s₂, hs1, hs2, hsees1, hsees2, hK1, hK2⟩ := ht
  obtain ⟨hG⟩ := good_mla hν hν' hR hR1 F hval hsc (hq 0).1.1 (hq 0).1.2 (fun κ => (hq κ).2) hK1 hK2
  exact ⟨q, hG.exists_freeForm hself hs1 hs2 hsees1 hsees2 e₀⟩

end HyperLatent
