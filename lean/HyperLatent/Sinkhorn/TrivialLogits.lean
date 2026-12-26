import HyperLatent.Sinkhorn.Derivative

/-!
# Trivial logits (Lemma 13)

Paper, Appendix D, **Lemma 13** (Trivial logits). "Let `Φ_rm = η_r η'_m` with
`∑_r η_r = ∑_m η'_m = 0`. If `n ≥ 3`, let all `η_r ≠ 0`, `∑_r 1/η_r ≠ 0`, and let the `η'_m` be
distinct. Let `X_1, …, X_n ∈ ℝ^{n × n}` satisfy

  `D𝒮(z Φ)[∑_i b_i X_i] b = 0` for all `b ∈ ℝ^{n × 1}` and all numbers `z`.   (20)

Then all `X_i` lie in `𝒦`." And: "For `n ≥ 3`, `η = (1, …, 1, 1 - n)` and `η'_m = m - (n + 1)/2`
satisfy the conditions."

The proof uses (20) only for `z` near `0`, so this is the hypothesis here. `exists_eta` says that
numbers with these conditions exist; the ones of the paper are the witnesses in its proof.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

/-! ### The first two orders of the derivative at `z Φ` -/

/-- `𝒮(0) = 𝟏 𝟏^⊤ / n`. -/
theorem sinkhorn_zero (i j : Fin n) : sinkhorn (0 : Matrix (Fin n) (Fin n) ℝ) i j = (n : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h : IsScaling (0 : Matrix (Fin n) (Fin n) ℝ) (Matrix.of fun _ _ => (n : ℝ)⁻¹) := by
    refine ⟨mem_doublyStochastic_iff_sum.2 ⟨fun _ _ => (inv_pos.2 hn).le, fun _ => ?_, fun _ => ?_⟩,
      fun _ => (n : ℝ)⁻¹, 1, fun _ => inv_pos.2 hn, fun _ => one_pos, fun _ _ => ?_⟩
    · simp only [of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    · simp only [of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    · rw [of_apply, Matrix.zero_apply, Real.exp_zero, Pi.one_apply, mul_one, mul_one]
  rw [← h.eq_sinkhorn, of_apply]

/-- **Order zero:** `D𝒮(0)[X] = Π X Π / n`. -/
theorem fderiv_sinkhorn_zero (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    fderiv ℝ sinkhorn 0 X i j = centerLogits n X i j / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  -- the quotient by `𝒮(0)` is `n D𝒮(0)[X]`, and its rows and columns add up to zero
  have h := centerLogits_fderiv_sinkhorn 0 X
  simp only [sinkhorn_zero, div_inv_eq_mul] at h
  rw [centerLogits_eq_self (fun i => by
      simp only [of_apply, ← Finset.sum_mul, sum_row_fderiv_sinkhorn, zero_mul])
    (fun j => by simp only [of_apply, ← Finset.sum_mul, sum_col_fderiv_sinkhorn, zero_mul])] at h
  rw [← h, of_apply, mul_div_cancel_right₀ _ hn]

/-- The derivative of an analytic map is differentiable along a line through `0`. -/
private theorem exists_hasDerivAt_fderiv_tri {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {F : E → E'}
    (hF : AnalyticOnNhd ℝ F Set.univ) (Φ X : E) :
    ∃ D' : E', HasDerivAt (fun z : ℝ => fderiv ℝ F (z • Φ) X) D' 0 := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) ((0 : ℝ) • Φ) :=
    (hF.fderiv _ (Set.mem_univ _)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun z : ℝ => z • Φ) 0 := differentiableAt_id.smul_const Φ
  have h3 : DifferentiableAt ℝ (fun z : ℝ => fderiv ℝ F (z • Φ)) 0 := h1.comp (0 : ℝ) h2
  exact ⟨_, (h3.clm_apply (differentiableAt_const X)).hasDerivAt⟩

/-- **Order one:** for `Φ = Π Φ Π` the derivative of `D𝒮(z Φ)[X]` in `z` at `z = 0` is
`Π (Φ ⊙ Π X Π) Π / n`, with the entrywise product `⊙`. -/
theorem hasDerivAt_fderiv_sinkhorn {Φ : Matrix (Fin n) (Fin n) ℝ} (hΦ : centerLogits n Φ = Φ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun z : ℝ => fderiv ℝ sinkhorn (z • Φ) X i j)
      (centerLogits n (Φ ⊙ centerLogits n X) i j / n) 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  obtain ⟨D, hD⟩ := exists_hasDerivAt_fderiv_tri analyticOnNhd_sinkhorn Φ X
  have hDe : ∀ i j, HasDerivAt (fun z : ℝ => fderiv ℝ sinkhorn (z • Φ) X i j) (D i j) 0 :=
    fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 hD i) j
  -- the rows and the columns of the derivative `D` add up to zero
  have hDr : ∀ i, ∑ j, D i j = 0 := fun i => by
    have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hDe i j
    simp only [sum_row_fderiv_sinkhorn] at h1
    exact h1.unique (hasDerivAt_const _ _)
  have hDc : ∀ j, ∑ i, D i j = 0 := fun j => by
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hDe i j
    simp only [sum_col_fderiv_sinkhorn] at h1
    exact h1.unique (hasDerivAt_const _ _)
  -- the derivative of `𝒮(z Φ)` at `z = 0` is `Φ / n`
  have hS : ∀ i j, HasDerivAt (fun z : ℝ => sinkhorn (z • Φ) i j) (Φ i j / n) 0 := fun i j => by
    have h1 := hasDerivAt_sinkhorn_line 0 Φ i j
    simp only [zero_add, fderiv_sinkhorn_zero, hΦ] at h1
    exact h1
  -- the derivative of the equation `Π (D𝒮(z Φ)[X] / 𝒮(z Φ)) Π = Π X Π`
  have hQ : ∀ i j, HasDerivAt
      (fun z : ℝ => (Matrix.of fun i j => fderiv ℝ sinkhorn (z • Φ) X i j / sinkhorn (z • Φ) i j :
        Matrix (Fin n) (Fin n) ℝ) i j)
      (((n : ℝ) • D - Φ ⊙ centerLogits n X) i j) 0 := fun i j => by
    have h1 := (hDe i j).fun_div (hS i j) (sinkhorn_pos _ i j).ne'
    refine h1.congr_deriv ?_
    rw [zero_smul, fderiv_sinkhorn_zero, sinkhorn_zero, Matrix.sub_apply, Matrix.smul_apply,
      hadamard_apply, smul_eq_mul]
    field_simp
  have hE : centerLogits n ((n : ℝ) • D - Φ ⊙ centerLogits n X) = 0 := by
    ext i j
    have h1 := hasDerivAt_centerLogits hQ i j
    simp only [centerLogits_fderiv_sinkhorn] at h1
    exact h1.unique (hasDerivAt_const _ _)
  rw [map_sub, map_smul, centerLogits_eq_self hDr hDc, sub_eq_zero] at hE
  rw [← hE, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hn]
  exact hDe i j

/-! ### The proof of Lemma 13 -/

/-- **Comparing the coefficients of `b_i b_j`:** if `T(∑_i b_i X_i) b = 0` for all columns `b`, with
an additive map `T`, then column `j` of `T(X_i)` is the negative of column `i` of `T(X_j)`. -/
private theorem add_swap_eq_zero_tri (T : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ X Y, T (X + Y) = T X + T Y) (X : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ b : Fin n → ℝ, T (∑ i, b i • X i) *ᵥ b = 0) (i j r : Fin n) :
    T (X i) r j + T (X j) r i = 0 := by
  have hs : ∀ i, ∑ k, (Pi.single i 1 : Fin n → ℝ) k • X k = X i := fun i => by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_smul])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]
  -- `b` a unit vector
  have h1 : ∀ i, T (X i) r i = 0 := fun i => by
    have h2 := congrFun (h (Pi.single i 1)) r
    rw [hs, mulVec_single_one] at h2
    exact h2
  -- `b` a sum of two unit vectors
  have h3 := congrFun (h (Pi.single i 1 + Pi.single j 1)) r
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hs, hT, mulVec_add,
    mulVec_single_one, Matrix.col_apply, Matrix.add_apply, Pi.zero_apply, h1, zero_add,
    add_zero] at h3
  linarith

/-- **Lemma 13 (Trivial logits).** -/
theorem mem_trivialLogits_of_fderiv_sinkhorn (η η' : Fin n → ℝ) (hη : ∑ r, η r = 0)
    (hη' : ∑ m, η' m = 0)
    (h3 : 3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η')
    (X : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ b : Fin n → ℝ,
      fderiv ℝ sinkhorn (z • Matrix.vecMulVec η η') (∑ i, b i • X i) *ᵥ b = 0) (i : Fin n) :
    X i ∈ trivialLogits n := by
  set Φ : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec η η' with hΦdef
  have hΦe : ∀ r m, Φ r m = η r * η' m := fun r m => rfl
  have hΦ : centerLogits n Φ = Φ := centerLogits_eq_self
    (fun r => by simp only [hΦe, ← Finset.mul_sum, hη', mul_zero])
    (fun m => by simp only [hΦe, ← Finset.sum_mul, hη, zero_mul])
  -- we may replace every `X_i` by `Y_i = Π X_i Π`, and show `Y_i = 0`
  set Y : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i => centerLogits n (X i) with hY
  rw [← centerLogits_eq_zero_iff]
  -- the order zero of (20): column `j` of `Y_i` is the negative of column `i` of `Y_j`
  have h0 : ∀ i j r, Y i r j + Y j r i = 0 := by
    refine add_swap_eq_zero_tri (centerLogits n) (map_add _) X fun b => ?_
    ext r
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
    have h1 := congrFun (hX.self_of_nhds b) r
    simp only [zero_smul, mulVec, dotProduct, fderiv_sinkhorn_zero, div_mul_eq_mul_div,
      ← Finset.sum_div, Pi.zero_apply, div_eq_zero_iff, hn, or_false] at h1
    exact h1
  -- the order one of (20)
  have h1 : ∀ i j r, centerLogits n (Φ ⊙ Y i) r j + centerLogits n (Φ ⊙ Y j) r i = 0 := by
    refine add_swap_eq_zero_tri (fun Z => centerLogits n (Φ ⊙ centerLogits n Z))
      (fun Z W => by simp only [map_add, hadamard_add]) X fun b => ?_
    ext r
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
    have h2 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (hasDerivAt_fderiv_sinkhorn hΦ (∑ i, b i • X i) r j).mul_const (b j)
    have h3 : (fun z : ℝ => ∑ j, fderiv ℝ sinkhorn (z • Φ) (∑ i, b i • X i) r j * b j)
        =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hX] with z hz
      exact congrFun (hz b) r
    have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const _ _)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_eq_zero_iff, hn, or_false] at h4
    exact h4
  have hdiag : ∀ i r, Y i r i = 0 := fun i r => by linarith [h0 i i r]
  have hrow : ∀ i r, ∑ j, Y i r j = 0 := fun i r => sum_row_centerLogits (X i) r
  have hcol : ∀ i j, ∑ r, Y i r j = 0 := fun i j => sum_col_centerLogits (X i) j
  ext r j
  rw [Matrix.zero_apply]
  show Y i r j = 0
  rcases eq_or_ne j i with rfl | hji
  · exact hdiag j r
  by_cases hn3 : 3 ≤ n
  · obtain ⟨hηne, hηinv, hinj⟩ := h3 hn3
    -- the entries of `Π (Φ ⊙ Y_i) Π`: up to a number for each column they are
    -- `η_r (η'_j Y_i_rj - (1/n) ∑_m η'_m Y_i_rm)`
    obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Fin n → ℝ, ∀ i j r, centerLogits n (Φ ⊙ Y i) r j
        = η r * (η' j * Y i r j - (∑ m, η' m * Y i r m) / n) - κ i j := by
      refine ⟨fun i j => (∑ k, (Φ ⊙ Y i) k j) / n - (∑ k, ∑ l, (Φ ⊙ Y i) k l) / (n * n),
        fun i j r => ?_⟩
      have h2 : ∑ m, (Φ ⊙ Y i) r m = η r * ∑ m, η' m * Y i r m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [hadamard_apply, hΦe, mul_assoc]
      rw [centerLogits_apply, h2, hadamard_apply, hΦe]
      ring
    -- the case `i = j`: `η_r (1/n) ∑_m η'_m Y_i_rm` does not depend on `r`
    have hmean : ∀ i r, η r * ((∑ m, η' m * Y i r m) / n) = -κ i i := fun i r => by
      have h2 := h1 i i r
      rw [hκ, hdiag] at h2
      linarith
    -- the case `i ≠ j`: `η_r Y_i_rj` does not depend on `r`
    have hne : η' j - η' i ≠ 0 := sub_ne_zero.2 fun h => hji (hinj h)
    have hconst : ∀ r, Y i r j = ((κ i j + κ j i - κ i i - κ j j) / (η' j - η' i)) * (η r)⁻¹ :=
      fun r => by
        have h2 := h1 i j r
        rw [hκ, hκ] at h2
        have h4 : Y j r i = -Y i r j := by linarith [h0 i j r]
        rw [h4] at h2
        have h5 : η r * ((η' j - η' i) * Y i r j) = κ i j + κ j i - κ i i - κ j j := by
          linear_combination h2 + hmean i r + hmean j r
        rw [← h5]
        field_simp [hηne r]
    -- the entries add up to zero, and `∑_r 1/η_r ≠ 0`
    have h6 := hcol i j
    simp only [hconst, ← Finset.mul_sum] at h6
    rw [hconst, (mul_eq_zero.1 h6).resolve_right hηinv, zero_mul]
  · -- for `n = 2` the row `r` of `Y_i` has one more entry, and its sum is zero
    rw [← hrow i r]
    refine (Finset.sum_eq_single j (fun m _ hm => ?_) fun h => absurd (Finset.mem_univ j) h).symm
    have hmi : m = i := by
      have h2 := Fin.val_ne_of_ne hji
      have h4 := Fin.val_ne_of_ne hm
      ext
      omega
    rw [hmi, hdiag]

/-- There are columns `η`, `η'` that satisfy the conditions of Lemma 13, for every `n`. -/
theorem exists_eta (n : ℕ) : ∃ η η' : Fin n → ℝ, ∑ r, η r = 0 ∧ ∑ m, η' m = 0
    ∧ (3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η') := by
  by_cases hn : 3 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    -- `η = (1, …, 1, 1 - n)` and `η'_m = m - k / 2`
    refine ⟨Fin.lastCases (-(k : ℝ)) fun _ => 1, fun m => (m : ℝ) - k / 2, ?_, ?_,
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        add_neg_cancel]
    · rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun m => (m : ℝ)) (k + 1),
        ← Nat.cast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : ((∑ m ∈ Finset.range (k + 1), m : ℕ) : ℝ) * 2 = (k + 1) * k := by
        exact_mod_cast Finset.sum_range_id_mul_two (k + 1)
      push_cast at h ⊢
      linarith
    · intro r
      refine Fin.lastCases ?_ (fun r => ?_) r
      · simp only [Fin.lastCases_last]
        exact neg_ne_zero.2 (by linarith)
      · simp only [Fin.lastCases_castSucc]
        exact one_ne_zero
    · simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last, inv_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_neg]
      have h : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact ne_of_gt (by linarith)
    · intro a b h
      have h1 : (a : ℝ) = b := by simpa only [sub_left_inj] using h
      exact Fin.ext (by exact_mod_cast h1)
  · exact ⟨0, 0, by simp only [Pi.zero_apply, Finset.sum_const_zero],
      by simp only [Pi.zero_apply, Finset.sum_const_zero], fun h => absurd h hn⟩

end HyperLatent
