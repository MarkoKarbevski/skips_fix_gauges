import HyperLatent.Deployed.MixMap
import HyperLatent.Manifold.Scales

/-!
# Finitely many Sinkhorn steps see all logits but `𝟏 μ'^⊤`

Paper, Appendix D.2, proof of Theorem 14, the step "The logits for `𝒮_K`". With `K ≥ 1` steps of the
Sinkhorn iteration in the place of `𝒮`, the sum of the streams alone sees all logits but the
matrices `𝟏 μ'^⊤`, at suitable matrices `φ̄^res_ℓ`: `Ω_ℓ = y Φ_ℓ` along the rows `r` of a fixed
norm, with `y = r f`, where the entries of all matrices `Φ_ℓ` together are linearly independent over
`ℚ`. The entries of `𝒮_K(Ω)` and of its derivatives are quotients of polynomials in the numbers
`e^{Ω_rm}`. The functions `y ↦ e^{ν y}` and `y ↦ y e^{ν y}` with different `ν` are linearly
independent, so an identity on this curve holds for independent logits in all layers. Put the logits
of the later layers to zero: then `𝟏^⊤ A_L ⋯ A_{ℓ+1} = 𝟏^⊤`, and Lemma 16
(`mem_columnLogits_of_sum_col`) applies.

* `IsExpQuot_ds`: the class of the quotients of polynomials in the numbers `e^{ω_i}`. It is closed
  under sums, products, quotients and derivatives, and contains the entries of `𝒮_K`.
* `IsExpQuot_ds.eq_zero`: the identity `f₀(yθ) + y f₁(yθ) = 0` for `|y| < 1` gives `f₀ = f₁ = 0`.
* `mem_columnLogits_of_readAt_ds`: what remains when the logits of the other layers are zero.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Quotients of polynomials in the exponentials of the logits -/

section Quotients

variable {ι : Type*}

/-- The value of a polynomial at the exponentials `e^{ω_i}`. -/
private noncomputable def expEval_ds (P : MvPolynomial ι ℝ) (ω : ι → ℝ) : ℝ :=
  MvPolynomial.eval (fun i => Real.exp (ω i)) P

/-- **The class of functions of the logits:** the quotients of polynomials in the numbers `e^{ω_i}`
with a positive denominator. The entries of `𝒮_K` and of its derivatives belong to it. -/
private def IsExpQuot_ds (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ P Q : MvPolynomial ι ℝ, (∀ ω, 0 < expEval_ds Q ω) ∧ ∀ ω, f ω = expEval_ds P ω / expEval_ds Q ω

namespace IsExpQuot_ds

/-- The constants belong to the class. -/
private theorem const (c : ℝ) : IsExpQuot_ds fun _ : ι → ℝ => c :=
  ⟨MvPolynomial.C c, 1, fun ω => by simp only [expEval_ds, map_one, one_pos],
    fun ω => by simp only [expEval_ds, map_one, MvPolynomial.eval_C, div_one]⟩

/-- The exponentials `e^{ω_i}` belong to the class. -/
private theorem exp (i : ι) : IsExpQuot_ds fun ω : ι → ℝ => Real.exp (ω i) :=
  ⟨MvPolynomial.X i, 1, fun ω => by simp only [expEval_ds, map_one, one_pos],
    fun ω => by simp only [expEval_ds, map_one, MvPolynomial.eval_X, div_one]⟩

variable {f g : (ι → ℝ) → ℝ}

/-- The class is closed under sums. -/
private theorem add (hf : IsExpQuot_ds f) (hg : IsExpQuot_ds g) :
    IsExpQuot_ds fun ω => f ω + g ω := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  obtain ⟨P', Q', hQ', h'⟩ := hg
  refine ⟨P * Q' + Q * P', Q * Q', fun ω => ?_, fun ω => ?_⟩
  · simp only [expEval_ds, map_mul]
    exact mul_pos (hQ ω) (hQ' ω)
  · dsimp only
    rw [h, h', div_add_div _ _ (hQ ω).ne' (hQ' ω).ne']
    simp only [expEval_ds, map_mul, map_add]

/-- The class is closed under products. -/
private theorem mul (hf : IsExpQuot_ds f) (hg : IsExpQuot_ds g) :
    IsExpQuot_ds fun ω => f ω * g ω := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  obtain ⟨P', Q', hQ', h'⟩ := hg
  refine ⟨P * P', Q * Q', fun ω => ?_, fun ω => ?_⟩
  · simp only [expEval_ds, map_mul]
    exact mul_pos (hQ ω) (hQ' ω)
  · dsimp only
    rw [h, h', div_mul_div_comm]
    simp only [expEval_ds, map_mul]

/-- The class is closed under quotients by functions that are positive everywhere. -/
private theorem div (hf : IsExpQuot_ds f) (hg : IsExpQuot_ds g) (hpos : ∀ ω, 0 < g ω) :
    IsExpQuot_ds fun ω => f ω / g ω := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  obtain ⟨P', Q', hQ', h'⟩ := hg
  -- the numerator of `g` is positive, too
  have hP' : ∀ ω, 0 < expEval_ds P' ω := fun ω => by
    have h1 := hpos ω
    rw [h'] at h1
    exact (div_pos_iff_of_pos_right (hQ' ω)).1 h1
  refine ⟨P * Q', Q * P', fun ω => ?_, fun ω => ?_⟩
  · simp only [expEval_ds, map_mul]
    exact mul_pos (hQ ω) (hP' ω)
  · dsimp only
    rw [h, h', div_div_div_eq]
    simp only [expEval_ds, map_mul]

/-- The class is closed under finite sums. -/
private theorem sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ}
    (hf : ∀ k ∈ s, IsExpQuot_ds (f k)) : IsExpQuot_ds fun ω => ∑ k ∈ s, f k ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

end IsExpQuot_ds

/-- The derivative of a polynomial in the exponentials along a fixed direction is a polynomial in
the exponentials. -/
private theorem exists_deriv_expEval_ds (X : ι → ℝ) (P : MvPolynomial ι ℝ) :
    ∃ P' : MvPolynomial ι ℝ, ∀ ω : ι → ℝ,
      HasDerivAt (fun s : ℝ => expEval_ds P (ω + s • X)) (expEval_ds P' ω) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun ω => ?_⟩
    simp only [expEval_ds, MvPolynomial.eval_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    refine ⟨p' + q', fun ω => ?_⟩
    simp only [expEval_ds, map_add]
    exact (hp ω).fun_add (hq ω)
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    refine ⟨p' * MvPolynomial.X i + p * (MvPolynomial.C (X i) * MvPolynomial.X i), fun ω => ?_⟩
    have h1 : HasDerivAt (fun s : ℝ => ω i + s * X i) (X i) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (X i)).const_add (ω i)
      rw [one_mul] at h2
      exact h2
    have h3 := (hp ω).fun_mul h1.exp
    simp only [expEval_ds, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    refine h3.congr_deriv ?_
    simp only [expEval_ds, zero_mul, add_zero, zero_smul]
    ring

/-- **The class is closed under derivatives** along fixed directions. -/
private theorem IsExpQuot_ds.exists_deriv {f : (ι → ℝ) → ℝ} (hf : IsExpQuot_ds f) (X : ι → ℝ) :
    ∃ f' : (ι → ℝ) → ℝ, IsExpQuot_ds f' ∧
      ∀ ω, HasDerivAt (fun s : ℝ => f (ω + s • X)) (f' ω) 0 := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  obtain ⟨P', hP'⟩ := exists_deriv_expEval_ds X P
  obtain ⟨Q', hQ'⟩ := exists_deriv_expEval_ds X Q
  refine ⟨_, ⟨P' * Q - P * Q', Q * Q, fun ω => ?_, fun ω => rfl⟩, fun ω => ?_⟩
  · simp only [expEval_ds, map_mul]
    exact mul_pos (hQ ω) (hQ ω)
  · simp only [h]
    refine ((hP' ω).fun_div (hQ' ω) (hQ _).ne').congr_deriv ?_
    simp only [expEval_ds, zero_smul, add_zero, map_mul, map_sub, sq]

end Quotients

/-! ### A curve on which the functions of the class are determined -/

/-- **The functions `e^{νy}` and `y e^{νy}` with different `ν` are linearly independent.** By
induction: divide by the exponential with the largest `ν` and let `y → ∞`. -/
private theorem coeff_eq_zero_of_sum_exp_ds {κ : Type*} {lam : κ → ℝ}
    (hlam : Function.Injective lam) (S : Finset κ) (a b : κ → ℝ)
    (h : ∀ y : ℝ, ∑ k ∈ S, (a k + y * b k) * Real.exp (y * lam k) = 0) :
    ∀ k ∈ S, a k = 0 ∧ b k = 0 := by
  classical
  induction S using Finset.induction_on_max_value lam with
  | empty => exact fun k hk => absurd hk (Finset.notMem_empty k)
  | insert m S hm hmax ih =>
    -- the terms with the smaller exponents vanish at infinity
    have h1 : Filter.Tendsto (fun y : ℝ => a m + y * b m) Filter.atTop (nhds 0) := by
      have h2 : ∀ k ∈ S, Filter.Tendsto
          (fun y : ℝ => -((a k + y * b k) * Real.exp (-((lam m - lam k) * y))))
          Filter.atTop (nhds 0) := by
        intro k hk
        have hlt : 0 < lam m - lam k := sub_pos.2
          ((hmax k hk).lt_of_ne fun h => hm (hlam h ▸ hk))
        have h3 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ hlt
        have h4 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hlt
        have h5 := ((h3.const_mul (a k)).add (h4.const_mul (b k))).neg
        rw [mul_zero, mul_zero, add_zero, neg_zero] at h5
        refine h5.congr fun y => ?_
        simp only [Real.rpow_zero, Real.rpow_one, neg_mul]
        ring
      have h3 := tendsto_finsetSum S h2
      rw [Finset.sum_const_zero] at h3
      refine h3.congr fun y => ?_
      have h4 := h y
      rw [Finset.sum_insert hm] at h4
      have h5 : ∀ k, Real.exp (-((lam m - lam k) * y))
          = Real.exp (y * lam k) * (Real.exp (y * lam m))⁻¹ := fun k => by
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1
        ring
      simp only [h5, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul]
      rw [← neg_mul, ← eq_neg_of_add_eq_zero_left h4,
        mul_inv_cancel_right₀ (Real.exp_pos _).ne']
    -- so the coefficients of the largest exponent are zero
    have hb : b m = 0 := by
      have h2 := h1.mul tendsto_inv_atTop_zero
      have h3 : Filter.Tendsto (fun y : ℝ => a m * y⁻¹ + b m) Filter.atTop (nhds (b m)) := by
        have h4 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (a m) |>.add_const (b m)
        rw [mul_zero, zero_add] at h4
        exact h4
      rw [mul_zero] at h2
      refine tendsto_nhds_unique (h3.congr' ?_) h2
      filter_upwards [Filter.eventually_gt_atTop 0] with y hy
      rw [add_mul, mul_right_comm, mul_inv_cancel₀ hy.ne', one_mul]
    have ha : a m = 0 := by
      simp only [hb, mul_zero, add_zero] at h1
      exact tendsto_nhds_unique tendsto_const_nhds h1
    have h2 := ih fun y => by
      have h3 := h y
      rwa [Finset.sum_insert hm, ha, hb, mul_zero, add_zero, zero_mul, zero_add] at h3
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact ⟨ha, hb⟩
    · exact h2 k hk

section Curve

variable {ι : Type*} [Fintype ι] {θ : ι → ℝ}

/-- Different monomials have different exponents `∑_i ν_i θ_i`, as the numbers `θ_i` are linearly
independent over `ℚ`. -/
private theorem injective_exponent_ds (hθ : LinearIndependent ℚ θ) :
    Function.Injective fun ν : ι →₀ ℕ => ∑ i, (ν i : ℝ) * θ i := by
  intro ν μ h
  have h1 : ∑ i, ((ν i : ℚ) - μ i) • θ i = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  ext i
  exact Nat.cast_injective (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hθ _ h1 i))

/-- The value of a polynomial on the curve `y θ` is a sum of exponentials. -/
private theorem expEval_smul_ds (P : MvPolynomial ι ℝ) {S : Finset (ι →₀ ℕ)} (hS : P.support ⊆ S)
    (y : ℝ) : expEval_ds P (y • θ)
      = ∑ ν ∈ S, P.coeff ν * Real.exp (y * ∑ i, (ν i : ℝ) * θ i) := by
  rw [expEval_ds, MvPolynomial.eval_eq']
  refine (Finset.sum_subset hS fun ν _ hν => ?_).trans (Finset.sum_congr rfl fun ν _ => ?_)
  · rw [MvPolynomial.notMem_support_iff.1 hν, zero_mul]
  · rw [Finset.mul_sum, Real.exp_sum]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [← Real.exp_nat_mul]
    exact congrArg Real.exp (mul_left_comm _ _ _)

/-- **An identity on the curve holds for independent logits:** if `f₀(yθ) + y f₁(yθ) = 0` for
`|y| < 1`, with two functions of the class, both are zero everywhere. -/
private theorem IsExpQuot_ds.eq_zero (hθ : LinearIndependent ℚ θ) {f₀ f₁ : (ι → ℝ) → ℝ}
    (h₀ : IsExpQuot_ds f₀) (h₁ : IsExpQuot_ds f₁)
    (h : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, f₀ (y • θ) + y * f₁ (y • θ) = 0) :
    (∀ ω, f₀ ω = 0) ∧ ∀ ω, f₁ ω = 0 := by
  classical
  obtain ⟨P₀, Q₀, hQ₀, h₀⟩ := h₀
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := h₁
  -- the numerators for a common denominator
  let S := (P₀ * Q₁).support ∪ (P₁ * Q₀).support
  let F : ℝ → ℝ := fun y => ∑ ν ∈ S, ((P₀ * Q₁).coeff ν + y * (P₁ * Q₀).coeff ν)
    * Real.exp (y * ∑ i, (ν i : ℝ) * θ i)
  have hF : ∀ y, F y = expEval_ds (P₀ * Q₁) (y • θ) + y * expEval_ds (P₁ * Q₀) (y • θ) := by
    intro y
    rw [expEval_smul_ds _ Finset.subset_union_left, expEval_smul_ds _ Finset.subset_union_right,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by ring
  have hF0 : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, F y = 0 := by
    intro y hy
    have h2 := h y hy
    rw [h₀, h₁] at h2
    have h3 := (hQ₀ (y • θ)).ne'
    have h4 := (hQ₁ (y • θ)).ne'
    rw [hF]
    simp only [expEval_ds, map_mul] at h2 h3 h4 ⊢
    field_simp at h2
    linear_combination h2
  -- they are analytic in `y`, so the identity holds for all `y`
  have hFa : AnalyticOnNhd ℝ F Set.univ := fun y _ =>
    Finset.analyticAt_fun_sum _ fun ν _ =>
      (analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)).fun_mul
        (analyticAt_id.fun_mul analyticAt_const).rexp
  have h2 := coeff_eq_zero_of_sum_exp_ds (injective_exponent_ds hθ) S _ _ fun y =>
    eq_zero_of_open_sca hFa isOpen_Ioo (x₀ := (0 : ℝ)) ⟨by norm_num, one_pos⟩ hF0 y
  have h3 : P₀ * Q₁ = 0 := MvPolynomial.ext _ _ fun ν => by
    by_cases hν : ν ∈ S
    · exact (h2 ν hν).1
    · exact MvPolynomial.notMem_support_iff.1 fun h => hν (Finset.mem_union_left _ h)
  have h4 : P₁ * Q₀ = 0 := MvPolynomial.ext _ _ fun ν => by
    by_cases hν : ν ∈ S
    · exact (h2 ν hν).2
    · exact MvPolynomial.notMem_support_iff.1 fun h => hν (Finset.mem_union_right _ h)
  -- the denominators are positive
  refine ⟨fun ω => ?_, fun ω => ?_⟩
  · have h5 := congrArg (expEval_ds · ω) h3
    simp only [expEval_ds, map_mul, map_zero] at h5
    rw [h₀]
    exact div_eq_zero_iff.2 (.inl ((mul_eq_zero.1 h5).resolve_right (hQ₁ ω).ne'))
  · have h5 := congrArg (expEval_ds · ω) h4
    simp only [expEval_ds, map_mul, map_zero] at h5
    rw [h₁]
    exact div_eq_zero_iff.2 (.inl ((mul_eq_zero.1 h5).resolve_right (hQ₀ ω).ne'))

end Curve

/-! ### The Sinkhorn iteration belongs to the class -/

section Logits

variable {n L : ℕ}

/-- The logits of the layer `j`, for a vector of the logits of all layers. -/
private def logitsAt_ds (ω : Fin L × Fin n × Fin n → ℝ) (j : Fin L) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i m => ω (j, i, m)

/-- The entries of `𝒮_K` belong to the class. -/
private theorem isExpQuot_sinkhornIter_ds (K : ℕ) (j : Fin L) (i m : Fin n) :
    IsExpQuot_ds fun ω : Fin L × Fin n × Fin n → ℝ => sinkhornIter K (logitsAt_ds ω j) i m := by
  induction K generalizing i m with
  | zero => exact IsExpQuot_ds.exp (j, i, m)
  | succ k ih =>
    -- the sums of the columns, and the matrix with normalized columns
    have h1 : ∀ (ω : Fin L × Fin n × Fin n → ℝ) (r m : Fin n),
        0 < sinkhornIter k (logitsAt_ds ω j) r m / ∑ q, sinkhornIter k (logitsAt_ds ω j) q m :=
      fun ω r m => div_pos (sinkhornIter_pos k _ r m)
        (Finset.sum_pos (fun q _ => sinkhornIter_pos k _ q m) ⟨r, Finset.mem_univ r⟩)
    have h2 : ∀ r m : Fin n, IsExpQuot_ds fun ω : Fin L × Fin n × Fin n → ℝ =>
        sinkhornIter k (logitsAt_ds ω j) r m / ∑ q, sinkhornIter k (logitsAt_ds ω j) q m :=
      fun r m => (ih r m).div (IsExpQuot_ds.sum _ fun q _ => ih q m) fun ω =>
        Finset.sum_pos (fun q _ => sinkhornIter_pos k _ q m) ⟨r, Finset.mem_univ r⟩
    have h3 := (h2 i m).div (IsExpQuot_ds.sum Finset.univ fun q _ => h2 i q) fun ω =>
      Finset.sum_pos (fun q _ => h1 ω i q) ⟨m, Finset.mem_univ m⟩
    simp only [sinkhornIter, Function.iterate_succ_apply']
    exact h3

/-- The entries of the derivative of `𝒮_K` at a fixed direction belong to the class. -/
private theorem isExpQuot_fderiv_ds (K : ℕ) (j : Fin L) (X : Matrix (Fin n) (Fin n) ℝ)
    (i m : Fin n) : IsExpQuot_ds fun ω : Fin L × Fin n × Fin n → ℝ =>
      fderiv ℝ (sinkhornIter K) (logitsAt_ds ω j) X i m := by
  -- the direction that is `X` in the layer `j` and zero in the others
  obtain ⟨f', hf', hd⟩ := (isExpQuot_sinkhornIter_ds K j i m).exists_deriv
    fun e : Fin L × Fin n × Fin n => if e.1 = j then X e.2.1 e.2.2 else 0
  have h1 : (fun ω : Fin L × Fin n × Fin n → ℝ =>
      fderiv ℝ (sinkhornIter K) (logitsAt_ds ω j) X i m) = f' := funext fun ω => by
    refine (hasDerivAt_line_apply (analyticOnNhd_sinkhornIter K _
      (Set.mem_univ _)).differentiableAt X i m).unique ?_
    refine (hd ω).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    refine congrArg (fun Ω => sinkhornIter K Ω i m) (Matrix.ext fun r q => ?_)
    show ω (j, r, q) + s * X r q = ω (j, r, q) + s * (if j = j then X r q else 0)
    rw [ite_eq_left rfl]
  rw [h1]
  exact hf'

/-- The entries of the rows `𝟏^⊤ A_L ⋯ A_{p+1}` belong to the class. -/
private theorem isExpQuot_tailRow_ds (K : ℕ) (p : Fin (L + 1)) (i : Fin n) :
    IsExpQuot_ds fun ω : Fin L × Fin n × Fin n → ℝ =>
      tailRow (fun j => sinkhornIter K (logitsAt_ds ω j)) 1 p i := by
  induction p using Fin.reverseInduction generalizing i with
  | last =>
    simp only [tailRow_last]
    exact IsExpQuot_ds.const 1
  | cast k ih =>
    simp only [tailRow_castSucc, vecMul, dotProduct]
    exact IsExpQuot_ds.sum _ fun r _ => (ih r).mul (isExpQuot_sinkhornIter_ds K k r i)

/-- What the sum of the streams reads of a change `X` of the logits of the layer `ℓ`: the entry `m`
of the row `𝟏^⊤ A_L ⋯ A_{ℓ+1} D𝒮_K(Ω_ℓ)[X]`, as a function of the logits of all layers. -/
private noncomputable def readAt_ds (K : ℕ) (ℓ : Fin L) (m : Fin n) (X : Matrix (Fin n) (Fin n) ℝ)
    (ω : Fin L × Fin n × Fin n → ℝ) : ℝ :=
  (tailRow (fun j => sinkhornIter K (logitsAt_ds ω j)) 1 ℓ.succ
    ᵥ* fderiv ℝ (sinkhornIter K) (logitsAt_ds ω ℓ) X) m

/-- It belongs to the class. -/
private theorem isExpQuot_readAt_ds (K : ℕ) (ℓ : Fin L) (m : Fin n)
    (X : Matrix (Fin n) (Fin n) ℝ) : IsExpQuot_ds (readAt_ds K ℓ m X) :=
  IsExpQuot_ds.sum Finset.univ fun r _ =>
    (isExpQuot_tailRow_ds K ℓ.succ r).mul (isExpQuot_fderiv_ds K ℓ X r m)

/-- It is additive in the change of the logits. -/
private theorem readAt_add_ds (K : ℕ) (ℓ : Fin L) (m : Fin n) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (ω : Fin L × Fin n × Fin n → ℝ) :
    readAt_ds K ℓ m (X + Y) ω = readAt_ds K ℓ m X ω + readAt_ds K ℓ m Y ω := by
  simp only [readAt_ds, map_add, Matrix.vecMul_add, Pi.add_apply]

/-- It is homogeneous in the change of the logits. -/
private theorem readAt_smul_ds (K : ℕ) (ℓ : Fin L) (m : Fin n) (c : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (ω : Fin L × Fin n × Fin n → ℝ) :
    readAt_ds K ℓ m (c • X) ω = c * readAt_ds K ℓ m X ω := by
  simp only [readAt_ds, map_smul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]

/-- **If it is zero for independent logits, the change is redundant:** put the logits of the other
layers to zero. Then `𝟏^⊤ A_L ⋯ A_{ℓ+1} = 𝟏^⊤`, and one column sum of `𝒮_K` sees all logits but
`𝟏 μ'^⊤`. -/
private theorem mem_columnLogits_of_readAt_ds {K : ℕ} (hK : 1 ≤ K) (ℓ : Fin L) (m : Fin n)
    {X : Matrix (Fin n) (Fin n) ℝ} (h : ∀ ω, readAt_ds K ℓ m X ω = 0) : X ∈ columnLogits n := by
  refine mem_columnLogits_of_sum_col hK m fun Ω => ?_
  let ω : Fin L × Fin n × Fin n → ℝ := fun e => if e.1 = ℓ then Ω e.2.1 e.2.2 else 0
  have hℓ : logitsAt_ds ω ℓ = Ω := Matrix.ext fun i m => ite_eq_left rfl
  have h0 : ∀ j, j ≠ ℓ → logitsAt_ds ω j = 0 := fun j hj => Matrix.ext fun i m => ite_eq_right hj
  have htail : ∀ p : Fin (L + 1), ℓ.succ ≤ p →
      tailRow (fun j => sinkhornIter K (logitsAt_ds ω j)) 1 p = 1 := by
    intro p
    induction p using Fin.reverseInduction with
    | last => exact fun _ => tailRow_last _ _
    | cast k ih =>
      intro hk
      have hlt : ℓ < k := Fin.succ_le_castSucc_iff.1 hk
      ext i
      rw [tailRow_castSucc, ih (Fin.succ_le_succ_iff.2 hlt.le), h0 k hlt.ne']
      simp only [vecMul, dotProduct, Pi.one_apply, one_mul, sinkhornIter_zero hK, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 i.pos.ne')
  have h1 := h ω
  rw [readAt_ds, htail _ le_rfl, hℓ] at h1
  simpa only [vecMul, dotProduct, Pi.one_apply, one_mul] using h1

end Logits

/-! ### Rows of the norm one -/

section Rows

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The factor of the normalization at a row of the norm one. -/
private noncomputable def unitFactor_ds (d : Type) [Fintype d] (ε : ℝ) : ℝ :=
  (Real.sqrt (1 / (Fintype.card d : ℝ) + ε))⁻¹

omit [DecidableEq d] in
/-- The factor is positive. -/
private theorem unitFactor_pos_ds {ε : ℝ} (hε : 0 < ε) : 0 < unitFactor_ds d ε :=
  inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (by positivity) hε))

/-- **The logits at a row `y e_{i₀} + w e_i` of the norm one** combine the rows `i₀` and `i` of
`φ`. -/
private theorem rowLogits_unit_ds {n : ℕ} (ε : ℝ) (φ : Matrix d (Fin n × Fin n) ℝ) {i₀ i : d}
    (hi : i ≠ i₀) {y w : ℝ} (hyw : y * y + w * w = 1) :
    rowLogits ε φ (Pi.single i₀ y + Pi.single i w)
      = unitFactor_ds d ε • (y • logitRow φ i₀ + w • logitRow φ i) := by
  have h1 : (Pi.single i₀ y + Pi.single i w : d → ℝ) ⬝ᵥ (Pi.single i₀ y + Pi.single i w) = 1 := by
    simp only [add_dotProduct, single_dotProduct, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi.symm, add_zero, zero_add, hyw]
  ext r m
  rw [rowLogits, of_apply, Skips.rmsRow, h1, smul_vecMul, add_vecMul]
  simp only [Pi.smul_apply, Pi.add_apply, single_vecMul, smul_eq_mul, Matrix.smul_apply,
    Matrix.add_apply, logitRow, of_apply, unitFactor_ds, Matrix.row]

end Rows

/-! ### The theorem -/

variable {d : Type} [Fintype d]

/-- **For `K + 1` steps of the Sinkhorn iteration there are matrices `φ̄^res_ℓ` at which the mixing
sees all logits but `𝟏 μ'^⊤`,** already through the sum of the streams. Every layer has its own
constant `εg ℓ` in the normalization of the state. -/
theorem exists_detects_steps (n K : ℕ) {L : ℕ} (hd : 2 ≤ Fintype.card d) {εg : Fin L → ℝ}
    (hεg : ∀ ℓ, 0 < εg ℓ) :
    ∃ φ : Fin L → Matrix d (Fin n × Fin n) ℝ, (stepMix n K).Detects {1} εg φ := by
  classical
  -- without streams there are no logits
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, ⟨fun _ _ _ _ _ => ⟨fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩⟩
  have : Nontrivial d := Fintype.one_lt_card_iff_nontrivial.1 hd
  obtain ⟨i₀⟩ : Nonempty d := inferInstance
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  -- numbers that are linearly independent over `ℚ`, one for each logit of each layer
  obtain ⟨θ, -, hθ⟩ := exists_pos_independent_sca (Fin L × Fin n × Fin n)
  let φ : Fin L → Matrix d (Fin n × Fin n) ℝ := fun ℓ => Matrix.of fun j e =>
    if j = i₀ then (unitFactor_ds d (εg ℓ))⁻¹ * θ (ℓ, e) else 0
  -- along the rows `y e_{i₀} + w e_i` of the norm one the logits are `y Φ_ℓ`
  have hφ : ∀ {i : d}, i ≠ i₀ → ∀ {y w : ℝ}, y * y + w * w = 1 → ∀ j,
      rowLogits (εg j) (φ j) (Pi.single i₀ y + Pi.single i w) = logitsAt_ds (y • θ) j := by
    intro i hi y w hyw j
    rw [rowLogits_unit_ds _ _ hi hyw]
    ext r m
    show unitFactor_ds d (εg j) * (y * (if i₀ = i₀ then (unitFactor_ds d (εg j))⁻¹ * θ (j, r, m)
      else 0) + w * (if i = i₀ then (unitFactor_ds d (εg j))⁻¹ * θ (j, r, m) else 0))
      = y * θ (j, r, m)
    rw [ite_eq_left rfl, ite_eq_right hi, mul_zero, add_zero, mul_left_comm,
      mul_inv_cancel_left₀ (unitFactor_pos_ds (hεg j)).ne']
  -- what is read there of a change `X` of the logits
  have hread : ∀ {i : d}, i ≠ i₀ → ∀ {y w : ℝ}, y * y + w * w = 1 → ∀ ℓ X m,
      (tailRow (fun j => (stepMix n K).S (rowLogits (εg j) (φ j)
        (Pi.single i₀ y + Pi.single i w))) 1 ℓ.succ ᵥ* fderiv ℝ (stepMix n K).S
          (rowLogits (εg ℓ) (φ ℓ) (Pi.single i₀ y + Pi.single i w)) X) m
        = readAt_ds (K + 1) ℓ m X (y • θ) := by
    intro i hi y w hyw ℓ X m
    simp only [hφ hi hyw]
    rfl
  -- a change is redundant if it is not read on the curve
  have hcenter : ∀ (ℓ : Fin L) (m : Fin n) (X : Matrix (Fin n) (Fin n) ℝ),
      (∀ ω, readAt_ds (K + 1) ℓ m X ω = 0) → (stepMix n K).center X = 0 :=
    fun ℓ m X h => centerCols_eq_zero_iff.2
      (mem_columnLogits_of_readAt_ds (Nat.le_add_left 1 K) ℓ m h)
  -- the coordinate `w` for a given `y`
  have hw : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, ∃ w : ℝ, w ≠ 0 ∧ y * y + w * w = 1 := by
    intro y hy
    have h1 : 0 < 1 - y * y := by nlinarith [hy.1, hy.2]
    exact ⟨Real.sqrt (1 - y * y), (Real.sqrt_pos.2 h1).ne', by
      rw [Real.mul_self_sqrt h1.le, add_sub_cancel]⟩
  refine ⟨φ, ⟨fun ℓ _ φ' X₀ h => ?_, fun ℓ _ X h i => ?_⟩⟩
  · obtain ⟨m⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hk := unitFactor_pos_ds (d := d) (hεg ℓ)
    -- the condition at the rows of the norm one, for both signs of `w`
    have h1 : ∀ {i : d}, i ≠ i₀ → ∀ {y w : ℝ}, y * y + w * w = 1 →
        unitFactor_ds d (εg ℓ) * (y * readAt_ds (K + 1) ℓ m (logitRow φ' i₀) (y • θ)
          + w * readAt_ds (K + 1) ℓ m (logitRow φ' i) (y • θ))
          + readAt_ds (K + 1) ℓ m X₀ (y • θ) = 0 := by
      intro i hi y w hyw
      have h2 := congrFun (h (Pi.single i₀ y + Pi.single i w) 1 rfl) m
      rw [hread hi hyw, rowLogits_unit_ds _ _ hi hyw, readAt_add_ds, readAt_smul_ds,
        readAt_add_ds, readAt_smul_ds, readAt_smul_ds] at h2
      exact h2
    -- half the sum: the row `i₀` of `φ'` and `X₀`
    have h2 : (∀ ω, readAt_ds (K + 1) ℓ m X₀ ω = 0) ∧
        ∀ ω, unitFactor_ds d (εg ℓ) * readAt_ds (K + 1) ℓ m (logitRow φ' i₀) ω = 0 := by
      refine (isExpQuot_readAt_ds (K + 1) ℓ m X₀).eq_zero hθ
        ((IsExpQuot_ds.const _).mul (isExpQuot_readAt_ds (K + 1) ℓ m _)) fun y hy => ?_
      obtain ⟨w, -, hyw⟩ := hw y hy
      have h3 := h1 hi₁ hyw
      have h4 := h1 hi₁ (y := y) (w := -w) (by rwa [neg_mul_neg])
      linear_combination (h3 + h4) / 2
    refine ⟨fun i => ?_, hcenter ℓ m X₀ h2.1⟩
    by_cases hi : i = i₀
    · rw [hi]
      exact hcenter ℓ m _ fun ω => (mul_eq_zero.1 (h2.2 ω)).resolve_left hk.ne'
    · -- half the difference: the row `i`
      refine hcenter ℓ m _ ((isExpQuot_readAt_ds (K + 1) ℓ m _).eq_zero hθ
        (IsExpQuot_ds.const 0) fun y hy => ?_).1
      obtain ⟨w, hw0, hyw⟩ := hw y hy
      have h3 := h1 hi hyw
      have h4 := h1 hi (y := y) (w := -w) (by rwa [neg_mul_neg])
      rw [mul_zero, add_zero]
      refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hk.ne' hw0)
      linear_combination (h3 - h4) / 2
  · -- the column `b = ι_i` leaves the matrix `X_i` and its column `i`
    refine hcenter ℓ i _ ((isExpQuot_readAt_ds (K + 1) ℓ i _).eq_zero hθ
      (IsExpQuot_ds.const 0) fun y hy => ?_).1
    obtain ⟨w, -, hyw⟩ := hw y hy
    have h1 := h (Pi.single i₀ y + Pi.single i₁ w) 1 rfl (Pi.single i 1)
    have h2 : ∑ q, (Pi.single i 1 : Fin n → ℝ) q • X q = X i := by
      rw [Finset.sum_eq_single i (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_smul])
        fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, one_smul]
    rw [h2, dotProduct_mulVec, dotProduct_single, mul_one] at h1
    rw [mul_zero, add_zero]
    exact (hread hi₁ hyw ℓ (X i) i).symm.trans h1

end HyperLatent
