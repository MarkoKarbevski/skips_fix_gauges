import SkipsLean.Depth.RaySeparation
import SkipsLean.Activations.Gaussian
import SkipsLean.Activations.MillsC
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Separation as the scale of a block grows

The two separation lemmas of the note: Laurent polynomials in `λ` whose coefficients are analytic
functions of small terms `exp(-r_j λ)`, or of the small terms `1 - Φ(λ x_j)` and `φ(λ x_j)` of GELU,
 vanish only if all these functions vanish.
-/

namespace Skips

open Filter
open scoped Topology

/-- **Lemma "Separation" of the note:** `eventually_eq_zero_of_sum_pow_mul_exp_ray` with powers of
`λ` of either sign. -/
theorem eventually_eq_zero_of_sum_zpow_mul_exp {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hpos : ∀ j, 0 < r j) (hr : LinearIndependent ℚ r) (S : Finset ℤ) (G : ℤ → (ι → ℝ) → ℝ)
    (hG : ∀ a ∈ S, AnalyticAt ℝ (G a) 0)
    (h : ∀ᶠ lam : ℝ in atTop, ∑ a ∈ S, lam ^ a * G a (fun j => Real.exp (-(r j * lam))) = 0) :
    ∀ a ∈ S, ∀ᶠ ζ in 𝓝 (0 : ι → ℝ), G a ζ = 0 := by
  classical
  -- all exponents lie in `[-J, J]`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ a ∈ S, a.natAbs ≤ J :=
    ⟨S.sup Int.natAbs, fun a ha => Finset.le_sup (f := Int.natAbs) ha⟩
  -- the coefficients after multiplication by `λ^J`
  let G' : Fin (2 * J + 1) → (ι → ℝ) → ℝ := fun i =>
    if ((i : ℕ) : ℤ) - J ∈ S then G (((i : ℕ) : ℤ) - J) else fun _ => 0
  have hG' : ∀ i, AnalyticAt ℝ (G' i) 0 := fun i => by
    by_cases hi : ((i : ℕ) : ℤ) - J ∈ S
    · simp only [G', hi, ite_true]; exact hG _ hi
    · simp only [G', hi, ite_false]; exact analyticAt_const
  have key := eventually_eq_zero_of_sum_pow_mul_exp_ray r hpos hr (2 * J) G' hG' (by
    filter_upwards [h, eventually_gt_atTop 0] with t ht ht0
    have h1 : ∑ a ∈ S, t ^ (a + J).toNat * G a (fun j => Real.exp (-(r j * t))) = 0 := by
      rw [← mul_zero (t ^ J), ← ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h2 : ((a + J).toNat : ℤ) = a + J := Int.toNat_of_nonneg (by have := hJ a ha; omega)
      rw [← zpow_natCast, h2, zpow_add₀ ht0.ne', zpow_natCast]
      ring
    rw [← h1]
    symm
    refine Finset.sum_bij_ne_zero (fun a ha _ => ⟨(a + J).toNat, by have := hJ a ha; omega⟩)
      (fun a ha _ => Finset.mem_univ _) (fun a ha _ a' ha' _ he => ?_) (fun i _ hi => ?_)
      (fun a ha _ => ?_)
    · have := hJ a ha; have := hJ a' ha'
      simp only [Fin.mk.injEq] at he
      omega
    · by_cases hiS : ((i : ℕ) : ℤ) - J ∈ S
      · have e1 : (((i : ℕ) : ℤ) - J + J).toNat = i := by omega
        simp only [G', hiS, ite_true] at hi
        refine ⟨_, hiS, ?_, Fin.ext e1⟩
        rw [e1]; exact hi
      · simp only [G', hiS, ite_false, mul_zero] at hi
        exact absurd rfl hi
    · have e1 : (((a + J).toNat : ℕ) : ℤ) - J = a := by have := hJ a ha; omega
      simp only [G', e1, ha, ite_true])
  intro a ha
  have h3 := key ⟨(a + J).toNat, by have := hJ a ha; omega⟩
  have e1 : (((a + J).toNat : ℕ) : ℤ) - J = a := by have := hJ a ha; omega
  simpa only [G', e1, ha, ite_true] using h3

/-- On the right half plane the Mills ratio is bounded. -/
private lemma exists_norm_millsRatioC_le_sep :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ z : ℂ, 0 ≤ z.re → ‖millsRatioC z‖ ≤ D := by
  refine ⟨max 1 (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * u ^ 2)), le_max_left _ _,
    fun z hz => le_max_of_le_right ?_⟩
  have hg := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn
    (s := Set.Ioi (0 : ℝ))
  refine MeasureTheory.norm_integral_le_of_norm_le hg ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have hre : (-(z * (u : ℂ)) - (u : ℂ) ^ 2 / 2).re = -(z.re * u) - u ^ 2 / 2 := by simp [sq]
  rw [hre]
  have : 0 ≤ z.re * u := mul_nonneg hz (le_of_lt hu)
  linarith

/-- `m(-t) = √(2π) exp(t²/2) - m(t)`. -/
private lemma millsRatio_neg_sep (t : ℝ) :
    millsRatio (-t) = Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) - millsRatio t := by
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : (gaussPdf t)⁻¹ = Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) := by
    rw [gaussPdf, inv_div, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [millsRatio, millsRatio, gaussPdf_neg, gaussCdf_neg, ← h1]
  have := (gaussPdf_pos t).ne'
  field_simp

/-- A power times `exp(-γ t²)` tends to `0`. -/
private lemma tendsto_pow_mul_exp_neg_sq_sep (N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => t ^ N * Real.exp (-(γ * t ^ 2))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) γ hγ
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : t ≤ t ^ 2 := by nlinarith
    nlinarith

/-- `exp(c t)` times a power times `exp(-γ t²)` tends to `0`. -/
private lemma tendsto_exp_mul_pow_mul_exp_neg_sq_sep (N n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ => Real.exp t ^ n * (t ^ N * Real.exp (-(γ * t ^ 2)))) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_mul_exp_neg_sq_sep N (half_pos hγ)).const_mul
    (Real.exp ((n : ℝ) ^ 2 / (2 * γ)))
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← Real.exp_nat_mul, mul_left_comm, mul_left_comm (Real.exp ((n : ℝ) ^ 2 / (2 * γ))),
      ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 : (n : ℝ) ^ 2 / (2 * γ) + -(γ / 2 * t ^ 2) - (n * t + -(γ * t ^ 2))
        = (n - γ * t) ^ 2 / (2 * γ) := by field_simp; ring
    have h3 : 0 ≤ ((n : ℝ) - γ * t) ^ 2 / (2 * γ) := by positivity
    linarith

/-- A polynomial that tends to `0` at `-∞` along the reals has all coefficients zero. -/
private lemma coeffs_eq_zero_of_tendsto_neg_sep {S : Type*} [Fintype S] (n : S → ℕ)
    (hn : Function.Injective n) (b : S → ℝ)
    (h : Tendsto (fun t : ℝ => ∑ a, b a * (-t) ^ n a) atTop (𝓝 0)) : ∀ a, b a = 0 := by
  classical
  let P : Polynomial ℝ := ∑ a, Polynomial.C (b a * (-1) ^ n a) * Polynomial.X ^ n a
  have heval : ∀ t, P.eval t = ∑ a, b a * (-t) ^ n a := fun t => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun a _ => by rw [neg_pow t]; ring
  have hP : P = 0 := by
    have hT : Tendsto (fun t => P.eval t) atTop (𝓝 0) := by simpa only [heval] using h
    exact Polynomial.leadingCoeff_eq_zero.1 (Polynomial.tendsto_nhds_iff.1 hT).1
  intro a
  have hc : P.coeff (n a) = b a * (-1) ^ n a := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hn.eq_iff]
    simp
  rw [hP, Polynomial.coeff_zero] at hc
  exact (mul_eq_zero.1 hc.symm).resolve_right (pow_ne_zero _ (by norm_num))

/-- The rate of a multi-index determines it. -/
private lemma rate_injective_sep {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : LinearIndependent ℚ r)
    {α α' : ι → ℕ} (h : ∑ j, (α j : ℝ) * r j = ∑ j, (α' j : ℝ) * r j) : α = α' := by
  funext j
  have := (Fintype.linearIndependent_iff.1 hr) (fun j => (α j : ℚ) - α' j) ?_ j
  · exact_mod_cast sub_eq_zero.1 this
  · simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
    rw [h, sub_self]

/-- **Polynomials in `λ` and in Mills ratios that decay like a Gaussian vanish.** -/
private lemma coeff_eq_zero_of_mills_sep {ι S K : Type*} [Fintype ι] [Fintype S] [Fintype K]
    (x : ι → ℝ) (hpos : ∀ j, 0 < x j) (hx : LinearIndependent ℚ fun j => x j ^ 2)
    (n : S → ℕ) (hn : Function.Injective n) (e : K → ι → ℕ) (he : Function.Injective e)
    (b : K → S → ℝ) (C γ : ℝ) (hγ : 0 < γ) (N : ℕ)
    (h : ∀ᶠ t : ℝ in atTop,
      |∑ k, (∑ a, b k a * t ^ n a) * ∏ j, millsRatio (t * x j) ^ e k j|
        ≤ C * (t ^ N * Real.exp (-(γ * t ^ 2)))) :
    ∀ k a, b k a = 0 := by
  classical
  -- the entire function `Q`
  let Q : ℂ → ℂ := fun z =>
    ∑ k, (∑ a, (b k a : ℂ) * z ^ n a) * ∏ j, millsRatioC (z * (x j : ℂ)) ^ e k j
  have hQreal : ∀ t : ℝ, Q t =
      ((∑ k, (∑ a, b k a * t ^ n a) * ∏ j, millsRatio (t * x j) ^ e k j : ℝ) : ℂ) := by
    intro t
    simp only [Q, ← Complex.ofReal_mul, millsRatioC_ofReal]
    push_cast
    rfl
  have hm : Differentiable ℂ millsRatioC := fun z => (hasDerivAt_millsRatioC z).differentiableAt
  have hQd : Differentiable ℂ Q := by
    refine Differentiable.fun_sum fun k _ => Differentiable.fun_mul ?_ ?_
    · exact Differentiable.fun_sum fun a _ => (differentiable_id.pow _).const_mul _
    · exact Differentiable.fun_finsetProd fun j _ =>
        (hm.comp (differentiable_id.mul_const (x j : ℂ))).pow _
  -- polynomial growth on the right half plane
  obtain ⟨D, hD1, hD⟩ := exists_norm_millsRatioC_le_sep
  let M : ℕ := ∑ a, n a
  have hnM : ∀ a, n a ≤ M := fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)
  let A : ℝ := ∑ k, (∑ a, |b k a|) * ∏ j, D ^ e k j
  have hone : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖1 + z‖ ∧ ‖z‖ ≤ ‖1 + z‖ := by
    intro z hz
    constructor
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.add_re, Complex.one_re]
      exact (by linarith : (1 : ℝ) ≤ 1 + z.re).trans (le_abs_self _)
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      nlinarith
  have hQle : ∀ z : ℂ, 0 ≤ z.re → ‖Q z‖ ≤ A * ‖1 + z‖ ^ M := by
    intro z hz
    obtain ⟨h1, h2⟩ := hone z hz
    simp only [Q, A, Finset.sum_mul (s := (Finset.univ : Finset K))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, mul_right_comm]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 _).trans (pow_le_pow_right₀ h1 (hnM a))
    · rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (hD _ ?_) _
      rw [Complex.re_mul_ofReal]
      exact mul_nonneg hz (hpos j).le
  -- `f = Q / (1 + z)^M` is bounded on the right half plane, and decays fast on the real axis
  let f : ℂ → ℂ := fun z => Q z / (1 + z) ^ M
  have hfle : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ A := by
    intro z hz
    have h1 := (hone z hz).1
    simp only [f]
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    exact hQle z hz
  have hne : ∀ z : ℂ, 0 ≤ z.re → 1 + z ≠ 0 := fun z hz h0 => by
    have h1 := (hone z hz).1
    rw [h0, norm_zero] at h1
    linarith
  have hf0 : Set.EqOn f 0 {z : ℂ | 0 ≤ z.re} := by
    refine PhragmenLindelof.eq_zero_on_right_half_plane_of_superexponential_decay ?_ ?_ ?_
      ⟨A, fun y => hfle _ (by simp)⟩
    · have hcl : closure {z : ℂ | 0 < z.re} = {z : ℂ | 0 ≤ z.re} :=
        Complex.closure_setOfPred_lt_re 0
      refine DifferentiableOn.diffContOnCl ?_
      rw [hcl]
      intro z hz
      exact ((hQd z).fun_div (((differentiableAt_const _).fun_add differentiableAt_id).fun_pow _)
        (pow_ne_zero _ (hne z hz))).differentiableWithinAt
    · refine ⟨1, by norm_num, 0, Asymptotics.IsBigO.of_bound A ?_⟩
      refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      exact hfle z (le_of_lt hz)
    · intro n'
      have h1 := (tendsto_exp_mul_pow_mul_exp_neg_sq_sep N n' hγ).mul_const C
      rw [zero_mul] at h1
      refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ h1
      filter_upwards [h, eventually_ge_atTop 0] with t ht ht0
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : (0 : ℝ) ≤ ((t : ℂ)).re := by simpa using ht0
      have h3 := (hone t h2).1
      have h4 : ‖f t‖ ≤ ‖Q t‖ := by
        simp only [f]
        rw [norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) (one_le_pow₀ h3)
      refine h4.trans ?_
      rw [hQreal, Complex.norm_real, Real.norm_eq_abs, mul_comm _ C]
      exact ht
  -- so `Q = 0` on the right half plane, and everywhere
  have hQ0 : ∀ z, Q z = 0 := by
    have h1 : Q =ᶠ[𝓝 (1 : ℂ)] 0 := by
      have h2 : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [h2] with z hz
      have h3 := hf0 (le_of_lt hz : 0 ≤ z.re)
      exact (div_eq_zero_iff.1 h3).resolve_right (pow_ne_zero _ (hne z (le_of_lt hz)))
    have h4 : AnalyticOnNhd ℂ Q Set.univ := fun z _ => hQd.analyticAt z
    exact fun z => h4.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) h1 (Set.mem_univ z)
  -- at `-t`
  have hneg : ∀ t : ℝ, ∑ k, (∑ a, b k a * (-t) ^ n a) *
      ∏ j, (Real.sqrt (2 * Real.pi) * Real.exp ((t * x j) ^ 2 / 2) - millsRatio (t * x j)) ^ e k j
        = 0 := by
    intro t
    have h1 := hQ0 ((-t : ℝ) : ℂ)
    rw [hQreal] at h1
    have h2 := Complex.ofReal_eq_zero.1 h1
    simpa only [neg_mul, millsRatio_neg_sep] using h2
  -- the largest rate with a nonzero coefficient would dominate
  by_contra! hbad
  obtain ⟨k₀, a₀, hk₀⟩ := hbad
  let ν : K → ℝ := fun k => ∑ j, (e k j : ℝ) * x j ^ 2
  obtain ⟨k₁, hk₁, hmax⟩ := (Finset.univ.filter fun k => ∃ a, b k a ≠ 0).exists_max_image ν
    ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, a₀, hk₀⟩⟩
  obtain ⟨a₁, ha₁⟩ := (Finset.mem_filter.1 hk₁).2
  let s2 : ℝ := Real.sqrt (2 * Real.pi)
  have hs2 : s2 ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  -- each factor, divided by its exponential
  let g : ι → ℝ → ℝ := fun j t => s2 - millsRatio (t * x j) * Real.exp (-((t * x j) ^ 2 / 2))
  have hfac : ∀ j t, s2 * Real.exp ((t * x j) ^ 2 / 2) - millsRatio (t * x j)
      = Real.exp ((t * x j) ^ 2 / 2) * g j t := by
    intro j t
    have h1 : Real.exp ((t * x j) ^ 2 / 2) * Real.exp (-((t * x j) ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [g]
    linear_combination (millsRatio (t * x j)) * h1
  have hmr : ∀ j, ∀ t : ℝ, 0 ≤ t → |millsRatio (t * x j)| ≤ D := by
    intro j t ht
    have h1 := hD ((t * x j : ℝ) : ℂ) (by
      rw [Complex.ofReal_re]; exact mul_nonneg ht (hpos j).le)
    rwa [millsRatioC_ofReal, Complex.norm_real, Real.norm_eq_abs] at h1
  have hg : ∀ j, Tendsto (g j) atTop (𝓝 s2) := by
    intro j
    have h1 : Tendsto (fun t => millsRatio (t * x j) * Real.exp (-((t * x j) ^ 2 / 2))) atTop
        (𝓝 0) := by
      have h2 := (tendsto_pow_mul_exp_neg_sq_sep 0 (by have := hpos j; positivity :
        0 < x j ^ 2 / 2)).const_mul D
      rw [mul_zero] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, pow_zero, one_mul]
      refine mul_le_mul (hmr j t ht) (le_of_eq ?_) (Real.exp_pos _).le (by linarith)
      congr 1; ring
    simpa only [g, sub_zero] using h1.const_sub s2
  let R : K → ℝ → ℝ := fun k t => (∑ a, b k a * (-t) ^ n a) * ∏ j, g j t ^ e k j
  have hprod : ∀ k, Tendsto (fun t => ∏ j, g j t ^ e k j) atTop (𝓝 (∏ j, s2 ^ e k j)) := fun k =>
    tendsto_finsetProd _ fun j _ => (hg j).pow _
  have hsum : ∀ t, ∑ k, Real.exp (-((ν k₁ - ν k) / 2 * t ^ 2)) * R k t = 0 := by
    intro t
    have h1 := congrArg (Real.exp (-(ν k₁ / 2 * t ^ 2)) * ·) (hneg t)
    simp only [mul_zero] at h1
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ∏ j, (s2 * Real.exp ((t * x j) ^ 2 / 2) - millsRatio (t * x j)) ^ e k j
        = Real.exp (ν k / 2 * t ^ 2) * ∏ j, g j t ^ e k j := by
      rw [Finset.prod_congr rfl fun j _ => by rw [hfac j t, mul_pow (Real.exp _)],
        Finset.prod_mul_distrib]
      congr 1
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      simp only [ν]
      rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : Real.exp (-((ν k₁ - ν k) / 2 * t ^ 2))
        = Real.exp (-(ν k₁ / 2 * t ^ 2)) * Real.exp (ν k / 2 * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    show _ = _ * (_ * ∏ j, (s2 * Real.exp ((t * x j) ^ 2 / 2) - millsRatio (t * x j)) ^ e k j)
    rw [h2, h3]
    ring
  -- the other terms tend to `0`
  have hother : ∀ k, k ≠ k₁ →
      Tendsto (fun t => Real.exp (-((ν k₁ - ν k) / 2 * t ^ 2)) * R k t) atTop (𝓝 0) := by
    intro k hk
    by_cases hbk : ∃ a, b k a ≠ 0
    · have hlt : ν k < ν k₁ := by
        refine lt_of_le_of_ne (hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbk⟩)) fun h0 => ?_
        exact hk (he (rate_injective_sep hx h0))
      have h1 : Tendsto (fun t : ℝ => ∑ a, b k a * (-1) ^ n a *
          (t ^ n a * Real.exp (-((ν k₁ - ν k) / 2 * t ^ 2)))) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset S) fun a _ =>
          (tendsto_pow_mul_exp_neg_sq_sep (n a) (half_pos (sub_pos.2 hlt))).const_mul
            (b k a * (-1) ^ n a)
        simpa only [mul_zero, Finset.sum_const_zero] using this
      have h2 := h1.mul (hprod k)
      rw [zero_mul] at h2
      refine h2.congr fun t => ?_
      simp only [R]
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [neg_pow t]; ring
    · push Not at hbk
      simp only [R, hbk, zero_mul, Finset.sum_const_zero, mul_zero]
      exact tendsto_const_nhds
  have hlead : Tendsto (R k₁) atTop (𝓝 0) := by
    have h1 := (tendsto_finsetSum (Finset.univ.erase k₁) fun k hk =>
      hother k (Finset.ne_of_mem_erase hk)).neg
    rw [Finset.sum_const_zero, neg_zero] at h1
    refine h1.congr fun t => ?_
    have h2 := hsum t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁)] at h2
    have h3 : Real.exp (-((ν k₁ - ν k₁) / 2 * t ^ 2)) = 1 := by simp
    rw [h3, one_mul] at h2
    linarith
  have hPne : ∏ j, s2 ^ e k₁ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ hs2
  have hpoly : Tendsto (fun t : ℝ => ∑ a, b k₁ a * (-t) ^ n a) atTop (𝓝 0) := by
    have h1 := hlead.div (hprod k₁) hPne
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [(hprod k₁).eventually_ne hPne] with t ht
    exact mul_div_cancel_right₀ _ ht
  exact ha₁ (coeffs_eq_zero_of_tendsto_neg_sep n hn (b k₁) hpoly a₁)

/-- A product over `k : Fin n` of `f (r k)`, grouped by the value of `r k`. -/
private lemma prod_comp_eq_prod_pow_sep {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {n : ℕ} (r : Fin n → ι) (f : ι → M) :
    ∏ k, f (r k) = ∏ j, f j ^ (Finset.univ.filter fun k => r k = j).card := by
  rw [← Finset.prod_fiberwise Finset.univ r (fun k => f (r k))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]

/-- Expansion of a homogeneous polynomial on `ℝ^ι` in monomials:
`f (ζ, …, ζ) = ∑_r (∏_k ζ_{r k}) f (e_{r 1}, …, e_{r n})`. -/
private lemma cmm_apply_diag_eq_sum_sep {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) F) (ζ : ι → ℝ) :
    f (fun _ => ζ) =
      ∑ r : Fin n → ι, (∏ k, ζ (r k)) • f (fun k => Pi.single (r k) (1 : ℝ)) := by
  have hζ : ζ = ∑ j, ζ j • Pi.single j (1 : ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single ζ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 := f.map_sum (fun (_ : Fin n) (j : ι) => ζ j • Pi.single j (1 : ℝ))
  conv_lhs => rw [hζ]
  rw [h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [f.map_smul_univ (fun k => ζ (r k)) (fun k => Pi.single (r k) (1 : ℝ))]

/-- **The power series by multi-indices.** A function on `ℝ^κ` that is analytic at `0` is, on a
cube `|z_j| ≤ ρ`, the sum of an absolutely convergent series `∑_β z^β b_β` over the multi-indices
`β : κ → ℕ`. -/
private lemma exists_multiindex_series_sep {κ F : Type*} [Fintype κ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {G : (κ → ℝ) → F} (hG : AnalyticAt ℝ G 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : (κ → ℕ) → F, Summable (fun β => (∏ j, ρ ^ β j) * ‖b β‖) ∧
      ∀ z : κ → ℝ, (∀ j, |z j| ≤ ρ) → HasSum (fun β => (∏ j, z j ^ β j) • b β) (G z) := by
  classical
  obtain ⟨p, R, hr⟩ := hG
  obtain ⟨ρ₀, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  have hρ0' : (0 : ℝ) < ρ₀ := by exact_mod_cast hρ0
  have hc1 : (0 : ℝ) < (Fintype.card κ : ℝ) + 1 := by positivity
  set ρ : ℝ := ρ₀ / ((Fintype.card κ : ℝ) + 1) with hρdef
  have hρ : 0 < ρ := div_pos hρ0' hc1
  have hρle : ρ ≤ ρ₀ :=
    div_le_self hρ0'.le (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)])
  have hcard : (Fintype.card κ : ℝ) * ρ ≤ ρ₀ := by
    rw [hρdef, mul_div_assoc', div_le_iff₀ hc1]
    nlinarith
  clear_value ρ
  -- Words `⟨n, r⟩` in the letters `κ`, their coefficients and their multi-indices.
  let A := Σ n : ℕ, (Fin n → κ)
  let c : A → F := fun a => p a.1 (fun k => Pi.single (a.2 k) (1 : ℝ))
  let cnt : A → κ → ℕ := fun a j => (Finset.univ.filter fun k => a.2 k = j).card
  have hmono : ∀ (z : κ → ℝ) (a : A), ∏ k, z (a.2 k) = ∏ j, z j ^ cnt a j := fun z a =>
    prod_comp_eq_prod_pow_sep a.2 z
  have hcn : ∀ a, ‖c a‖ ≤ ‖p a.1‖ := fun a => by
    refine ((p a.1).le_opNorm _).trans (le_of_eq ?_)
    simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
  -- An absolutely summable majorant.
  have hsum : Summable fun a : A => (∏ j, ρ ^ cnt a j) * ‖c a‖ := by
    have hρp : (ρ₀ : ENNReal) < p.radius := hρR.trans_le hr.r_le
    refine (summable_sigma_of_nonneg fun a => by positivity).2 ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun r => by positivity) (fun n => ?_)
      (p.summable_norm_mul_pow hρp)
    rw [tsum_fintype]
    calc ∑ r : Fin n → κ, (∏ j, ρ ^ cnt ⟨n, r⟩ j) * ‖c ⟨n, r⟩‖
        ≤ ∑ r : Fin n → κ, ρ ^ n * ‖p n‖ := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← hmono (fun _ => ρ) ⟨n, r⟩]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (hcn ⟨n, r⟩) (pow_nonneg hρ.le _)
      _ = ‖p n‖ * ((Fintype.card κ : ℝ) * ρ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            mul_pow]
          push_cast
          ring
      _ ≤ ‖p n‖ * (ρ₀ : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard n)
            (norm_nonneg _)
  -- The series over the words.
  have hwords : ∀ z : κ → ℝ, (∀ j, |z j| ≤ ρ) →
      HasSum (fun a : A => (∏ j, z j ^ cnt a j) • c a) (G z) := by
    intro z hz
    have hball : z ∈ Metric.eball (0 : κ → ℝ) R := by
      have hle : ‖z‖ ≤ ρ₀ :=
        ((pi_norm_le_iff_of_nonneg hρ.le).2 fun j => by rw [Real.norm_eq_abs]; exact hz j).trans
          hρle
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
      refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hρR
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hle
    have hsm : Summable fun a : A => (∏ j, z j ^ cnt a j) • c a := by
      refine hsum.of_norm_bounded fun a => ?_
      rw [norm_smul, norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz j) _
    have h1 := hsm.hasSum.sigma fun n => hasSum_fintype _
    have h2 : HasSum (fun n => p n (fun _ => z)) (G z) := by
      simpa only [zero_add] using hr.hasSum hball
    have h3 : ∀ n, ∑ r : Fin n → κ, (∏ j, z j ^ cnt ⟨n, r⟩ j) • c ⟨n, r⟩ = p n (fun _ => z) := by
      intro n
      rw [cmm_apply_diag_eq_sum_sep]
      exact Finset.sum_congr rfl fun r _ => by rw [← hmono z ⟨n, r⟩]
    simp only [h3] at h1
    rw [← h1.unique h2]
    exact hsm.hasSum
  -- Group the words by their multi-index.
  let e := Equiv.sigmaFiberEquiv cnt
  have hsum' := (e.summable_iff).2 hsum
  have hfibn : ∀ β, Summable fun x : {a : A // cnt a = β} => ‖c x‖ := by
    intro β
    have hpos : (0 : ℝ) < ∏ j, ρ ^ β j := Finset.prod_pos fun j _ => pow_pos hρ _
    have h1 := (hsum.subtype fun a : A => cnt a = β).mul_left (∏ j, ρ ^ β j)⁻¹
    refine h1.congr fun x => ?_
    have hx : cnt x.1 = β := x.2
    simp only [Function.comp_apply]
    rw [hx, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  refine ⟨ρ, hρ, fun β => ∑' x : {a : A // cnt a = β}, c x, ?_, fun z hz => ?_⟩
  · refine Summable.of_nonneg_of_le (fun β => by positivity) (fun β => ?_) hsum'.sigma
    have hx : ∀ x : {a : A // cnt a = β},
        ((fun a : A => (∏ j, ρ ^ cnt a j) * ‖c a‖) ∘ e) ⟨β, x⟩ = (∏ j, ρ ^ β j) * ‖c x‖ := by
      intro x
      show (∏ j, ρ ^ cnt x.1 j) * ‖c x.1‖ = _
      rw [x.2]
    rw [tsum_congr hx, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hfibn β)) (by positivity)
  · refine ((e.hasSum_iff).2 (hwords z hz)).sigma fun β => ?_
    have h1 := ((hfibn β).of_norm.hasSum).const_smul (∏ j, z j ^ β j)
    refine h1.congr_fun ?_
    intro x
    show (∏ j, z j ^ cnt x.1 j) • c x.1 = _
    rw [x.2]

set_option maxHeartbeats 1000000 in
/-- **The leading-term argument for the Gaussian separation:** an absolutely convergent series in
the monomials of the small terms `1 - Φ(t x_j)` (`Sum.inl`) and `φ(t x_j)` (`Sum.inr`), with values
in `ℝ^S`. If the combination of its components with the powers `t^{n a}` is `0` for all large `t`,
then all its coefficients are `0`. -/
private lemma coeff_eq_zero_of_gauss_sep {ι S : Type*} [Fintype ι] [Fintype S]
    (x : ι → ℝ) (hpos : ∀ j, 0 < x j) (hx : LinearIndependent ℚ fun j => x j ^ 2)
    (n : S → ℕ) (hn : Function.Injective n) {ρ : ℝ} (hρ : 0 < ρ) (b : (ι ⊕ ι → ℕ) → S → ℝ)
    (hsum : Summable fun β => (∏ o, ρ ^ β o) * ‖b β‖) (z : ℝ → ι ⊕ ι → ℝ)
    (hz : ∀ t, z t = Sum.elim (fun j => 1 - gaussCdf (t * x j)) fun j => gaussPdf (t * x j))
    (hzero : ∀ᶠ t : ℝ in atTop, ∑ a, t ^ n a * ∑' β, (∏ o, z t o ^ β o) * b β a = 0) :
    ∀ β, b β = 0 := by
  classical
  by_contra! hbad
  obtain ⟨β₀, hβ₀⟩ := hbad
  -- the rate of each small term, and of a monomial
  let y : ι ⊕ ι → ℝ := Sum.elim (fun j => x j ^ 2 / 2) fun j => x j ^ 2 / 2
  have hy : ∀ o, 0 < y o := by
    rintro (j | j)
    · exact half_pos (pow_pos (hpos j) 2)
    · exact half_pos (pow_pos (hpos j) 2)
  let μ : (ι ⊕ ι → ℕ) → ℝ := fun β => ∑ o, (β o : ℝ) * y o
  let δ : (ι ⊕ ι → ℕ) → ι → ℕ := fun β j => β (Sum.inl j) + β (Sum.inr j)
  have hμδ : ∀ β, μ β = (∑ j, (δ β j : ℝ) * x j ^ 2) / 2 := fun β => by
    simp only [μ, δ, y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hδ : ∀ β β', μ β = μ β' → δ β = δ β' := fun β β' h => by
    rw [hμδ, hμδ] at h
    exact rate_injective_sep hx (by linarith)
  -- `1 - Φ = φ m`, and the bounds on the small terms
  obtain ⟨D, hD1, hD⟩ := exists_norm_millsRatioC_le_sep
  have hmr : ∀ j, ∀ t : ℝ, 0 ≤ t → |millsRatio (t * x j)| ≤ D := by
    intro j t ht
    have h1 := hD ((t * x j : ℝ) : ℂ) (by
      rw [Complex.ofReal_re]; exact mul_nonneg ht (hpos j).le)
    rwa [millsRatioC_ofReal, Complex.norm_real, Real.norm_eq_abs] at h1
  have hcdf : ∀ u, 1 - gaussCdf u = gaussPdf u * millsRatio u := fun u => by
    rw [millsRatio, mul_div_cancel₀ _ (gaussPdf_pos u).ne']
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hc1 : c ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    have := Real.two_le_pi
    linarith
  have hpdf : ∀ t j, gaussPdf (t * x j) = c * Real.exp (-(x j ^ 2 / 2 * t ^ 2)) := fun t j => by
    rw [gaussPdf, div_eq_mul_inv, mul_comm]
    congr 2
    ring
  have hzle : ∀ t, 0 ≤ t → ∀ o, |z t o| ≤ D * Real.exp (-(y o * t ^ 2)) := by
    intro t ht o
    rw [hz]
    have h1 : ∀ j, gaussPdf (t * x j) ≤ Real.exp (-(x j ^ 2 / 2 * t ^ 2)) := fun j => by
      rw [hpdf]; exact mul_le_of_le_one_left (Real.exp_pos _).le hc1
    rcases o with j | j
    · show |1 - gaussCdf (t * x j)| ≤ D * Real.exp (-(x j ^ 2 / 2 * t ^ 2))
      rw [hcdf, abs_mul, abs_of_pos (gaussPdf_pos _), mul_comm]
      exact mul_le_mul (hmr j t ht) (h1 j) (gaussPdf_pos _).le (by linarith)
    · show |gaussPdf (t * x j)| ≤ D * Real.exp (-(x j ^ 2 / 2 * t ^ 2))
      rw [abs_of_pos (gaussPdf_pos _)]
      exact (h1 j).trans (le_mul_of_one_le_left (Real.exp_pos _).le hD1)
  -- from `t₀` on, the small terms are at most `ρ`
  have hsmall : ∀ᶠ t : ℝ in atTop, ∀ o, D * Real.exp (-(y o * t ^ 2)) ≤ ρ := by
    refine eventually_all.2 fun o => ?_
    have h1 := (tendsto_pow_mul_exp_neg_sq_sep 0 (hy o)).const_mul D
    simp only [pow_zero, one_mul, mul_zero] at h1
    exact ((tendsto_order.1 h1).2 ρ hρ).mono fun t ht => ht.le
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hzero.and hsmall)
  let t₀ := max t₁ 1
  have ht₀1 : (1 : ℝ) ≤ t₀ := le_max_right _ _
  have ht₀ : ∀ t, t₀ ≤ t → t₁ ≤ t := fun t ht => (le_max_left _ _).trans ht
  -- the bound on a monomial
  have hmono : ∀ t, t₀ ≤ t → ∀ β : ι ⊕ ι → ℕ,
      |∏ o, z t o ^ β o| ≤ (∏ o, ρ ^ β o) * Real.exp (-(μ β * (t ^ 2 - t₀ ^ 2))) := by
    intro t ht β
    have h1 : Real.exp (-(μ β * (t ^ 2 - t₀ ^ 2)))
        = ∏ o, Real.exp (-(y o * (t ^ 2 - t₀ ^ 2))) ^ β o := by
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      simp only [μ]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun o _ => by ring
    rw [h1, ← Finset.prod_mul_distrib, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun o _ => abs_nonneg _) fun o _ => ?_
    rw [abs_pow, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((hzle t (by linarith) o).trans ?_) _
    have h2 : Real.exp (-(y o * t ^ 2))
        = Real.exp (-(y o * t₀ ^ 2)) * Real.exp (-(y o * (t ^ 2 - t₀ ^ 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((ht₁ t₀ (ht₀ _ le_rfl)).2 o) (Real.exp_pos _).le
  -- finitely many rates lie below any bound
  have hfin : ∀ B, {β | μ β ≤ B}.Finite := by
    intro B
    obtain ⟨y₀, hy₀, hy₀le⟩ : ∃ y₀ > 0, ∀ o, y₀ ≤ y o := by
      rcases isEmpty_or_nonempty (ι ⊕ ι) with hι | hι
      · exact ⟨1, one_pos, fun o => isEmptyElim o⟩
      · obtain ⟨o₀, ho₀⟩ := Finite.exists_min y
        exact ⟨y o₀, hy o₀, ho₀⟩
    refine (Set.Finite.pi' fun _ : ι ⊕ ι => Set.finite_Iic ⌊B / y₀⌋₊).subset fun β hβ o => ?_
    refine Set.mem_Iic.2 (Nat.le_floor ?_)
    rw [le_div_iff₀ hy₀]
    refine le_trans (mul_le_mul_of_nonneg_left (hy₀le o) (Nat.cast_nonneg _)) ?_
    refine le_trans ?_ hβ
    exact Finset.single_le_sum (f := fun o => (β o : ℝ) * y o)
      (fun o _ => mul_nonneg (Nat.cast_nonneg _) (hy o).le) (Finset.mem_univ o)
  -- the smallest rate `m` of a nonzero coefficient
  obtain ⟨β₁, hβ₁, hmin⟩ := ((hfin (μ β₀)).toFinset.filter fun β => b β ≠ 0).exists_min_image μ
    ⟨β₀, Finset.mem_filter.2 ⟨by simp, hβ₀⟩⟩
  obtain ⟨hβ₁le, hbβ₁⟩ := Finset.mem_filter.1 hβ₁
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hβ₁le
  set m := μ β₁ with hm
  have hbelow : ∀ β, μ β < m → b β = 0 := by
    intro β hβ
    by_contra hne
    refine absurd (hmin β (Finset.mem_filter.2 ⟨?_, hne⟩)) (not_le.2 hβ)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; linarith
  -- the gap to the next larger rate
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > 0, ∀ β, m < μ β → m + γ ≤ μ β := by
    let W := (hfin (m + 1)).toFinset.filter fun β => m < μ β
    by_cases hW : W.Nonempty
    · obtain ⟨β₂, hβ₂, hmin₂⟩ := W.exists_min_image μ hW
      have h2 := (Finset.mem_filter.1 hβ₂).2
      refine ⟨min 1 (μ β₂ - m), lt_min one_pos (by linarith), fun β hβ => ?_⟩
      by_cases h1 : μ β ≤ m + 1
      · have := hmin₂ β (Finset.mem_filter.2 ⟨by simpa using h1, hβ⟩)
        have := min_le_right 1 (μ β₂ - m); linarith
      · have := min_le_left 1 (μ β₂ - m); linarith
    · refine ⟨1, one_pos, fun β hβ => ?_⟩
      by_contra h1
      exact hW ⟨β, Finset.mem_filter.2 ⟨by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; linarith, hβ⟩⟩
  -- the monomials of the rate `m`: they have the same total exponents `δ β₁`
  let s : Finset (ι ⊕ ι → ℕ) := (hfin m).toFinset.filter fun β => μ β = m
  have hs : ∀ β, β ∈ s ↔ μ β = m := fun β => by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  clear_value s
  let W : ℝ → ℝ := fun t => ∏ j, gaussPdf (t * x j) ^ δ β₁ j
  have hWmon : ∀ t, ∀ β ∈ s, ∏ o, z t o ^ β o
      = W t * ∏ j, millsRatio (t * x j) ^ β (Sum.inl j) := by
    intro t β hβ
    have h1 := hδ β β₁ ((hs β).1 hβ)
    simp only [W]
    rw [hz, Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← h1]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, δ]
    rw [hcdf, mul_pow, pow_add]
    ring
  let c' : ℝ := ∏ j, c ^ δ β₁ j
  have hc' : 0 < c' := Finset.prod_pos fun j _ => pow_pos hc _
  have hW : ∀ t, W t = c' * Real.exp (-(m * t ^ 2)) := by
    intro t
    simp only [W, c', hpdf, mul_pow]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [hm, hμδ, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the series of the other monomials
  let M : ℝ := ∑' β, (∏ o, ρ ^ β o) * ‖b β‖
  have hterm : ∀ t, t₀ ≤ t → ∀ a β, ‖(∏ o, z t o ^ β o) * b β a‖ ≤ (∏ o, ρ ^ β o) * ‖b β‖ := by
    intro t ht a β
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (norm_le_pi_norm (b β) a) (norm_nonneg _) (by positivity)
    refine (hmono t ht β).trans (mul_le_of_le_one_right (by positivity) ?_)
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ?_ ?_))
    · exact Finset.sum_nonneg fun o _ => mul_nonneg (Nat.cast_nonneg _) (hy o).le
    · nlinarith
  let E : ℝ → ℝ := fun t => Real.exp (-((m + γ) * (t ^ 2 - t₀ ^ 2)))
  let R : S → ℝ → ℝ := fun a t =>
    ∑' β : ↥((s : Set (ι ⊕ ι → ℕ))ᶜ), (∏ o, z t o ^ (β : ι ⊕ ι → ℕ) o) * b β a
  have hsplit : ∀ t, t₀ ≤ t → ∀ a, ∑' β, (∏ o, z t o ^ β o) * b β a
      = ∑ β ∈ s, (∏ o, z t o ^ β o) * b β a + R a t := fun t ht a =>
    ((hsum.of_norm_bounded (hterm t ht a)).sum_add_tsum_compl (s := s)).symm
  have hR : ∀ t, t₀ ≤ t → ∀ a, |R a t| ≤ M * E t := by
    intro t ht a
    have h1 : ∀ β : ↥((s : Set (ι ⊕ ι → ℕ))ᶜ),
        ‖(∏ o, z t o ^ (β : ι ⊕ ι → ℕ) o) * b β a‖
          ≤ (∏ o, ρ ^ (β : ι ⊕ ι → ℕ) o) * ‖b β‖ * E t := by
      rintro ⟨β, hβ⟩
      simp only [Set.mem_compl_iff, Finset.mem_coe, hs] at hβ
      rcases lt_or_gt_of_ne hβ with h2 | h2
      · simp only [hbelow β h2, Pi.zero_apply, mul_zero, norm_zero, zero_mul, le_refl]
      · rw [norm_mul, Real.norm_eq_abs, mul_right_comm]
        refine mul_le_mul ?_ (norm_le_pi_norm (b β) a) (norm_nonneg _) (by positivity)
        refine (hmono t ht β).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (by positivity))
        have h3 := hgap β h2
        have h4 : 0 ≤ t ^ 2 - t₀ ^ 2 := by nlinarith
        nlinarith
    have h5 := ((hsum.subtype (· ∈ (s : Set (ι ⊕ ι → ℕ))ᶜ)).mul_right (E t))
    refine (tsum_of_norm_bounded h5.hasSum h1).trans ?_
    rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact hsum.tsum_subtype_le _ _ fun β => by positivity
  -- the leading part decays like a Gaussian
  let N : ℕ := ∑ a, n a
  have hnN : ∀ a, n a ≤ N := fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)
  have hkey := coeff_eq_zero_of_mills_sep x hpos hx n hn (K := s)
    (fun β j => (β : ι ⊕ ι → ℕ) (Sum.inl j)) (fun β β' h => Subtype.ext (by
      have h1 := hδ β β' (((hs _).1 β.2).trans ((hs _).1 β'.2).symm)
      funext o
      rcases o with j | j
      · exact congrFun h j
      · have h2 := congrFun h1 j
        have h3 : (β : ι ⊕ ι → ℕ) (Sum.inl j) = (β' : ι ⊕ ι → ℕ) (Sum.inl j) := congrFun h j
        simp only [δ] at h2
        omega)) (fun β => b β)
    (Fintype.card S * M * Real.exp ((m + γ) * t₀ ^ 2) / c') γ hγ N (by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have h1 := (ht₁ t (ht₀ t ht)).1
      have hWpos : 0 < W t := by rw [hW]; positivity
      have h2 : W t * ∑ β : s, (∑ a, b β a * t ^ n a)
            * ∏ j, millsRatio (t * x j) ^ (β : ι ⊕ ι → ℕ) (Sum.inl j)
          = -∑ a, t ^ n a * R a t := by
        have h3 : ∑ a, t ^ n a * ∑ β ∈ s, (∏ o, z t o ^ β o) * b β a
            = W t * ∑ β : s, (∑ a, b β a * t ^ n a)
              * ∏ j, millsRatio (t * x j) ^ (β : ι ⊕ ι → ℕ) (Sum.inl j) := by
          rw [Finset.sum_coe_sort s fun β => (∑ a, b β a * t ^ n a)
            * ∏ j, millsRatio (t * x j) ^ β (Sum.inl j)]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun a _ => ?_
          rw [hWmon t β hβ]
          ring
        rw [← h3, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← h1]
        exact Finset.sum_congr rfl fun a _ => by rw [hsplit t ht a, mul_add]
      have ht1 : 1 ≤ t := ht₀1.trans ht
      have h4 : |∑ a, t ^ n a * R a t| ≤ Fintype.card S * (t ^ N * (M * E t)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ n a)]
        exact mul_le_mul (pow_le_pow_right₀ ht1 (hnN a)) (hR t ht a) (abs_nonneg _) (by positivity)
      have h5 : E t = Real.exp ((m + γ) * t₀ ^ 2)
          * (Real.exp (-(m * t ^ 2)) * Real.exp (-(γ * t ^ 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      have h6 := congrArg abs h2
      rw [abs_mul, abs_of_pos hWpos, abs_neg] at h6
      refine le_of_mul_le_mul_left (a := W t) (h6.le.trans (h4.trans (le_of_eq ?_))) hWpos
      rw [h5, hW]
      field_simp)
  exact hbβ₁ (funext fun a => hkey ⟨β₁, (hs _).2 rfl⟩ a)

/-- **Lemma "Separation, Gaussian" of the note.** Let the squares of the numbers `x_j > 0` be
linearly independent over `ℚ`. If `∑_a λ^a G_a((1 - Φ(λ x_j))_j, (φ(λ x_j))_j) = 0` for all large
 `λ`, with `G_a` analytic near `0`, then every `G_a` vanishes near `0`. -/
theorem eventually_eq_zero_of_sum_zpow_mul_gauss {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hpos : ∀ j, 0 < x j) (hx : LinearIndependent ℚ fun j => x j ^ 2) (S : Finset ℤ)
    (G : ℤ → (ι → ℝ) × (ι → ℝ) → ℝ) (hG : ∀ a ∈ S, AnalyticAt ℝ (G a) 0)
    (h : ∀ᶠ lam : ℝ in atTop, ∑ a ∈ S, lam ^ a *
      G a (fun j => 1 - gaussCdf (lam * x j), fun j => gaussPdf (lam * x j)) = 0) :
    ∀ a ∈ S, ∀ᶠ ζ in 𝓝 (0 : (ι → ℝ) × (ι → ℝ)), G a ζ = 0 := by
  classical
  -- all exponents lie in `[-J, J]`; `n a = a + J`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ a ∈ S, a.natAbs ≤ J :=
    ⟨S.sup Int.natAbs, fun a ha => Finset.le_sup (f := Int.natAbs) ha⟩
  let n : S → ℕ := fun a => ((a : ℤ) + J).toNat
  have hnc : ∀ a : S, (n a : ℤ) = a + J := fun a =>
    Int.toNat_of_nonneg (by have := hJ a a.2; omega)
  have hn : Function.Injective n := fun a a' h => Subtype.ext (by
    have h1 := hnc a; have h2 := hnc a'; rw [h] at h1; omega)
  -- all `G a` as one function of one vector of variables
  let e : (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    (ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι => ℝ) (Sum.inl j)).prod
      (ContinuousLinearMap.pi fun j =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι => ℝ) (Sum.inr j))
  have hGe : AnalyticAt ℝ (fun (z : ι ⊕ ι → ℝ) (a : S) => G a (e z)) 0 :=
    analyticAt_pi_iff.2 fun a => AnalyticAt.comp_of_eq (hG a a.2) (e.analyticAt 0) (map_zero e)
  obtain ⟨ρ, hρ, b, hsum, hs⟩ := exists_multiindex_series_sep hGe
  have hcoord : ∀ z : ι ⊕ ι → ℝ, (∀ o, |z o| ≤ ρ) → ∀ a : S,
      HasSum (fun β => (∏ o, z o ^ β o) * b β a) (G a (e z)) := fun z hz a =>
    (Pi.hasSum.1 (hs z hz)) a
  -- all coefficients vanish
  let z : ℝ → ι ⊕ ι → ℝ := fun t =>
    Sum.elim (fun j => 1 - gaussCdf (t * x j)) fun j => gaussPdf (t * x j)
  have hzlim : ∀ o, Tendsto (fun t => z t o) atTop (𝓝 0) := by
    rintro (j | j)
    · have h1 := (tendsto_gaussCdf_atTop.comp (tendsto_id.atTop_mul_const (hpos j))).const_sub 1
      rw [sub_self] at h1
      exact h1
    · exact tendsto_gaussPdf_atTop.comp (tendsto_id.atTop_mul_const (hpos j))
  have hb : ∀ β, b β = 0 := by
    refine coeff_eq_zero_of_gauss_sep x hpos hx n hn hρ b hsum z (fun t => rfl) ?_
    have hsmall : ∀ᶠ t in atTop, ∀ o, |z t o| ≤ ρ := eventually_all.2 fun o => by
      have h1 := (hzlim o).abs
      rw [abs_zero] at h1
      exact ((tendsto_order.1 h1).2 ρ hρ).mono fun t ht => ht.le
    filter_upwards [h, hsmall, eventually_gt_atTop 0] with t ht hzt ht0
    rw [← mul_zero (t ^ J), ← ht, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hcoord (z t) hzt a).tsum_eq, ← zpow_natCast, hnc, zpow_add₀ ht0.ne', zpow_natCast]
    show t ^ (a : ℤ) * t ^ J * G a _ = t ^ J * (t ^ (a : ℤ) * G a (e (z t)))
    ring
  -- so every `G a` vanishes near `0`
  intro a ha
  filter_upwards [Metric.closedBall_mem_nhds (0 : (ι → ℝ) × (ι → ℝ)) hρ] with p hp
  rw [mem_closedBall_zero_iff] at hp
  have hz : ∀ o, |Sum.elim p.1 p.2 o| ≤ ρ := by
    rintro (j | j)
    · exact ((norm_le_pi_norm p.1 j).trans (norm_fst_le p)).trans hp
    · exact ((norm_le_pi_norm p.2 j).trans (norm_snd_le p)).trans hp
  have h3 := hcoord (Sum.elim p.1 p.2) hz ⟨a, ha⟩
  simp only [hb, Pi.zero_apply, mul_zero] at h3
  exact h3.unique hasSum_zero

end Skips
