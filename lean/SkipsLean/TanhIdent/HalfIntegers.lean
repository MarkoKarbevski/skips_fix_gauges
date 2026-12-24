import SkipsLean.Imports
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Meromorphic functions that take half-integer values

The arithmetic step of the proof that the function of a `tanh` network determines the network
(`TanhIdent/Main.lean`). The poles of `tanh` are the points `iπ (j + 1/2)`, `j ∈ ℤ`. Let `g_1(t) =
t^{-m}`, and look at the points `t_N = (N + 1/2)^{-1/m}`, where `g_1` takes the half-integer values
`N + 1/2`. Let finitely many further functions `g_s`, meromorphic at `0`, not grow faster than
`g_1`. For infinitely many `N` none of them takes a half-integer value at `t_N`, except when some
`g_s` is `± g_1` or `ρ g_1 + κ` with a rational `ρ` and a real `κ ≠ 0`.

The proof. If `g_s = ρ g_1` with `ρ = a / b` in lowest terms and `|ρ| < 1`, then `ρ (N + 1/2)` is
no half-integer when `b` divides `N`. So let `N` run over the multiples of the product `B` of these
denominators. If for all large `N = B k` some other `g_s` took a half-integer value, then by the
pigeonhole principle one `g_s` would do so at `B k` and at `B (k + r)`, for a fixed `r ≥ 1` and
infinitely many `k`. With `g_s = ρ_s g_1 + q`, `q` of smaller growth, the difference `ρ_s B r +
q(t_{B(k+r)}) - q(t_{Bk})` is an integer and tends to `ρ_s B r`. So `ρ_s` is rational and `q` takes
the same value at two different points whose quotient tends to `1`, infinitely often. A meromorphic
function that is not constant does not do that, so `q` is a constant, and this case was excluded.
-/

namespace Skips

open Filter
open scoped Topology

/-- The point `t_N = (N + 1/2)^{-1/m}`. -/
noncomputable def halfPoint (m N : ℕ) : ℝ := ((N : ℝ) + 1 / 2) ^ (-(1 : ℝ) / m)

/-- `t_N` is positive. -/
theorem halfPoint_pos (m N : ℕ) : 0 < halfPoint m N :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `t_N^{-m} = N + 1/2`. -/
theorem halfPoint_pow_inv {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (halfPoint m N ^ m)⁻¹ = (N : ℝ) + 1 / 2 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 / 2 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [halfPoint, ← Real.rpow_natCast, ← Real.rpow_mul h0, div_mul_cancel₀ _ hm',
    Real.rpow_neg_one, inv_inv]

/-- `t_N → 0`. -/
theorem tendsto_halfPoint {m : ℕ} (hm : 1 ≤ m) : Tendsto (halfPoint m) atTop (𝓝[>] 0) := by
  have hm' : (0 : ℝ) < 1 / m := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => halfPoint_pos m N⟩
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ((tendsto_rpow_neg_atTop hm').comp h1).congr fun N => ?_
  rw [Function.comp_apply, halfPoint, neg_div]

/-- If `x^n u(x) = y^n u(y)` with `n ≠ 0`, `u` analytic at `0` and `u 0 ≠ 0`, along points `x ≠ y`
that tend to `0` with `x / y → 1`, there is a contradiction: with `r = x / y`, dividing
`(r^n - 1) u(x) = u(y) - u(x)` by `r - 1` gives `n u(0) = 0` in the limit. -/
private theorem false_of_zpow_mul_eq_hin {n : ℤ} (hn : n ≠ 0) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hu0 : u 0 ≠ 0) {F : Filter ℕ} [F.NeBot] {x y : ℕ → ℂ} (hx : Tendsto x F (𝓝[≠] 0))
    (hy : Tendsto y F (𝓝[≠] 0)) (hxy : Tendsto (fun k => x k / y k) F (𝓝 1))
    (hne : ∀ᶠ k in F, x k ≠ y k)
    (heq : ∀ᶠ k in F, x k ^ n * u (x k) = y k ^ n * u (y k)) : False := by
  have hx0 : Tendsto x F (𝓝 0) := hx.mono_right nhdsWithin_le_nhds
  have hy0 : Tendsto y F (𝓝 0) := hy.mono_right nhdsWithin_le_nhds
  have hyn : ∀ᶠ k in F, y k ≠ 0 := hy.eventually self_mem_nhdsWithin
  have hr1 : ∀ᶠ k in F, x k / y k ≠ 1 := by
    filter_upwards [hyn, hne] with k hk hk' h
    exact hk' ((div_eq_one_iff_eq hk).1 h)
  have hr : Tendsto (fun k => x k / y k) F (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2 ⟨hxy, hr1⟩
  -- the slope of `r ↦ r^n` at `1` tends to `n`
  have hs := (hasDerivAt_zpow n (1 : ℂ) (Or.inl one_ne_zero)).tendsto_slope.comp hr
  have hux : Tendsto (fun k => u (x k)) F (𝓝 (u 0)) := hu.continuousAt.tendsto.comp hx0
  have h1 := hs.mul hux
  -- the other side is `O(y)`
  obtain ⟨C, hC⟩ := (hu.hasStrictDerivAt.hasStrictFDerivAt.isBigO_sub).bound
  have hC' := (hy0.prodMk_nhds hx0).eventually hC
  have h2 : Tendsto (fun k => (u (y k) - u (x k)) / (x k / y k - 1)) F (𝓝 0) := by
    have h3 : Tendsto (fun k => C * ‖y k‖) F (𝓝 0) := by
      simpa using hy0.norm.const_mul C
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hC', hyn, hr1] with k hk hk0 hk1
    have h4 : 0 < ‖x k / y k - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hk1)
    have h5 : ‖y k - x k‖ = ‖y k‖ * ‖x k / y k - 1‖ := by
      rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hk0, mul_one, norm_sub_rev]
    rw [norm_div, div_le_iff₀ h4, mul_assoc, ← h5]
    exact hk
  have h6 : (fun k => (slope (fun r : ℂ => r ^ n) 1 ∘ fun k => x k / y k) k * u (x k)) =ᶠ[F]
      fun k => (u (y k) - u (x k)) / (x k / y k - 1) := by
    filter_upwards [heq, hyn] with k hk hk0
    have h7 : (x k / y k) ^ n * u (x k) = u (y k) := by
      rw [div_zpow, div_mul_eq_mul_div, hk, mul_div_cancel_left₀ _ (zpow_ne_zero n hk0)]
    rw [Function.comp_apply, slope_def_field, one_zpow, div_mul_eq_mul_div, sub_mul, h7, one_mul]
  have h8 := tendsto_nhds_unique (h1.congr' h6) h2
  rw [one_zpow, mul_one] at h8
  exact mul_ne_zero (Int.cast_ne_zero.2 hn) hu0 h8

/-- **A meromorphic function that takes the same value at two points `x_k ≠ y_k`, for infinitely
many `k`, where `x_k → 0` and `x_k / y_k → 1`, is constant near `0`.** -/
theorem eventually_const_of_frequently_eq {q : ℂ → ℂ} (hq : MeromorphicAt q 0) {x y : ℕ → ℂ}
    (hx : Tendsto x atTop (𝓝[≠] 0)) (hy : Tendsto y atTop (𝓝[≠] 0))
    (hxy : Tendsto (fun k => x k / y k) atTop (𝓝 1))
    (h : ∃ᶠ k in atTop, x k ≠ y k ∧ q (x k) = q (y k)) :
    ∃ c : ℂ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), q t = c := by
  -- subtract the limit of `q` if there is one: the order of the difference is not `0`
  obtain ⟨c, hc⟩ : ∃ c : ℂ, meromorphicOrderAt (fun t => q t - c) 0 ≠ 0 := by
    rcases lt_or_ge (meromorphicOrderAt q 0) 0 with ho | ho
    · exact ⟨0, by simpa using ho.ne⟩
    · obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hq ho
      refine ⟨c, ne_of_gt ((tendsto_zero_iff_meromorphicOrderAt_pos
        (hq.fun_sub (MeromorphicAt.const c 0))).1 ?_)⟩
      simpa only [sub_self] using hc.sub_const c
  have hqc : MeromorphicAt (fun t => q t - c) 0 := hq.sub (MeromorphicAt.const c 0)
  refine ⟨c, ?_⟩
  cases hn : meromorphicOrderAt (fun t => q t - c) 0 with
  | top =>
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 hn] with t ht using sub_eq_zero.1 ht
  | coe n =>
    exfalso
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hc hn
    obtain ⟨u, hu, hu0, hqu⟩ := (meromorphicOrderAt_eq_int_iff hqc).1 hn
    have hF := frequently_iff_neBot.1 h
    have hle : atTop ⊓ 𝓟 {k | x k ≠ y k ∧ q (x k) = q (y k)} ≤ (atTop : Filter ℕ) := inf_le_left
    have hP : ∀ᶠ k in atTop ⊓ 𝓟 {k | x k ≠ y k ∧ q (x k) = q (y k)},
        x k ≠ y k ∧ q (x k) = q (y k) := mem_inf_of_right (mem_principal_self _)
    refine false_of_zpow_mul_eq_hin hn0 hu hu0 (hx.mono_left hle) (hy.mono_left hle)
      (hxy.mono_left hle) (hP.mono fun k hk => hk.1) ?_
    filter_upwards [hP, (hx.mono_left hle).eventually hqu, (hy.mono_left hle).eventually hqu]
      with k hk h1 h2
    simp only [sub_zero, smul_eq_mul] at h1 h2
    rw [← h1, ← h2, hk.2]

/-- The points `t_N` in the punctured complex plane tend to `0`. -/
private theorem tendsto_halfPoint_complex_hin {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N => (halfPoint m N : ℂ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
  · have h := (tendsto_halfPoint hm).mono_right nhdsWithin_le_nhds
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h
  · exact Complex.ofReal_ne_zero.2 (halfPoint_pos m N).ne'

/-- The complex form of `t_N^{-m} = N + 1/2`. -/
private theorem halfPoint_pow_inv_complex_hin {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ((halfPoint m N : ℂ) ^ m)⁻¹ = (N : ℂ) + 1 / 2 := by
  have h := congrArg (fun a : ℝ => (a : ℂ)) (halfPoint_pow_inv hm N)
  push_cast at h
  exact h

/-- Consecutive points are close: `0 ≤ 1 - t_{N+c} / t_N ≤ c / (N + 1/2)`. -/
private theorem one_sub_ratio_hin {m : ℕ} (hm : 1 ≤ m) (N c : ℕ) :
    0 ≤ 1 - halfPoint m (N + c) / halfPoint m N ∧
      1 - halfPoint m (N + c) / halfPoint m N ≤ (c : ℝ) / ((N : ℝ) + 1 / 2) := by
  have ha := halfPoint_pos m N
  have hb := halfPoint_pos m (N + c)
  have hx : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hc : (0 : ℝ) ≤ c := by positivity
  have hxc : (0 : ℝ) < (N : ℝ) + c + 1 / 2 := by positivity
  have ha' : halfPoint m N ^ m = ((N : ℝ) + 1 / 2)⁻¹ := by
    rw [← halfPoint_pow_inv hm N, inv_inv]
  have hb' : halfPoint m (N + c) ^ m = ((N : ℝ) + c + 1 / 2)⁻¹ := by
    have h := halfPoint_pow_inv hm (N + c)
    push_cast at h
    rw [← h, inv_inv]
  have hr0 : 0 ≤ halfPoint m (N + c) / halfPoint m N := (div_pos hb ha).le
  have hrm : (halfPoint m (N + c) / halfPoint m N) ^ m = ((N : ℝ) + 1 / 2) / (N + c + 1 / 2) := by
    rw [div_pow, ha', hb']
    field_simp
  have hm0 : m ≠ 0 := by omega
  have hr1 : halfPoint m (N + c) / halfPoint m N ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg hr0 hm0, hrm, div_le_one hxc]
    linarith
  refine ⟨by linarith, ?_⟩
  have h1 := pow_le_of_le_one hr0 hr1 hm0
  rw [hrm] at h1
  have h2 : 1 - ((N : ℝ) + 1 / 2) / (N + c + 1 / 2) = c / (N + c + 1 / 2) := by
    field_simp
    ring
  have h3 : (c : ℝ) / (N + c + 1 / 2) ≤ c / (N + 1 / 2) :=
    div_le_div_of_nonneg_left hc hx (by linarith)
  linarith

/-- `t_{N+c} / t_N → 1`. -/
private theorem tendsto_ratio_hin {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    Tendsto (fun N => halfPoint m (N + c) / halfPoint m N) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => (c : ℝ) / ((N : ℝ) + 1 / 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := squeeze_zero (fun N => (one_sub_ratio_hin hm N c).1)
    (fun N => (one_sub_ratio_hin hm N c).2) h1
  simpa using h2.const_sub 1

/-- `(N + 1/2) (t_{N+c} - t_N) → 0`. -/
private theorem tendsto_mul_sub_hin {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1 / 2) * |halfPoint m (N + c) - halfPoint m N|) atTop
      (𝓝 0) := by
  have h0 : Tendsto (fun N => (c : ℝ) * halfPoint m N) atTop (𝓝 0) := by
    simpa using ((tendsto_halfPoint hm).mono_right nhdsWithin_le_nhds).const_mul (c : ℝ)
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h0
  have ha := halfPoint_pos m N
  have hx : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  obtain ⟨h1, h2⟩ := one_sub_ratio_hin hm N c
  have h3 : |halfPoint m (N + c) - halfPoint m N| =
      halfPoint m N * (1 - halfPoint m (N + c) / halfPoint m N) := by
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one, abs_sub_comm, abs_of_nonneg]
    have h4 := mul_nonneg ha.le h1
    rwa [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h4
  rw [h3]
  rw [le_div_iff₀ hx] at h2
  nlinarith

/-- If `t^m g(t) → ρ` at `0`, the increments `g(t_{N+c}) - g(t_N)` tend to `c ρ`. -/
private theorem tendsto_increment_hin {m : ℕ} (hm : 1 ≤ m) {g : ℂ → ℂ} (hg : MeromorphicAt g 0)
    {ρ : ℂ} (hρ : Tendsto (fun t => t ^ m * g t) (𝓝[≠] 0) (𝓝 ρ)) (c : ℕ) :
    Tendsto (fun N : ℕ => g (halfPoint m (N + c) : ℂ) - g (halfPoint m N : ℂ)) atTop
      (𝓝 (c * ρ)) := by
  -- `t^m g(t)` extends to an analytic function `P` with `P 0 = ρ`
  have hmer : MeromorphicAt (fun t => t ^ m * g t) 0 :=
    ((MeromorphicAt.id 0).pow m).mul hg
  obtain ⟨P, hP, hgP⟩ := hmer.meromorphicOrderAt_nonneg_iff.1
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hmer).1 ⟨ρ, hρ⟩)
  have hP0 : P 0 = ρ := tendsto_nhds_unique
    (hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hρ.congr' hgP)
  have ht := tendsto_halfPoint_complex_hin hm
  have htc := ht.comp (tendsto_add_atTop_nat c)
  have ht0 := ht.mono_right nhdsWithin_le_nhds
  have htc0 := htc.mono_right nhdsWithin_le_nhds
  have hval : ∀ N : ℕ, (halfPoint m N : ℂ) ^ m * g (halfPoint m N) = P (halfPoint m N) →
      g (halfPoint m N) = ((N : ℂ) + 1 / 2) * P (halfPoint m N) := by
    intro N h
    rw [← h, ← halfPoint_pow_inv_complex_hin hm N, inv_mul_cancel_left₀]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (halfPoint_pos m N).ne')
  have h1 : Tendsto (fun N => (c : ℂ) * P (halfPoint m (N + c))) atTop (𝓝 (c * ρ)) := by
    rw [← hP0]
    exact (hP.continuousAt.tendsto.comp htc0).const_mul _
  obtain ⟨C, hC⟩ := (hP.hasStrictDerivAt.hasStrictFDerivAt.isBigO_sub).bound
  have hC' := (htc0.prodMk_nhds ht0).eventually hC
  have h2 : Tendsto (fun N : ℕ => ((N : ℂ) + 1 / 2) *
      (P (halfPoint m (N + c)) - P (halfPoint m N))) atTop (𝓝 0) := by
    have h3 := (tendsto_mul_sub_hin hm c).const_mul C
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hC'] with N hN
    have h4 : ‖(N : ℂ) + 1 / 2‖ = (N : ℝ) + 1 / 2 := by
      have h5 : (N : ℂ) + 1 / 2 = (((N : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h5, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h6 : ‖(halfPoint m (N + c) : ℂ) - halfPoint m N‖ =
        |halfPoint m (N + c) - halfPoint m N| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [Function.comp_apply] at hN
    rw [h6] at hN
    rw [norm_mul, h4]
    calc ((N : ℝ) + 1 / 2) * ‖P (halfPoint m (N + c)) - P (halfPoint m N)‖
        ≤ ((N : ℝ) + 1 / 2) * (C * |halfPoint m (N + c) - halfPoint m N|) := by gcongr
      _ = _ := by ring
  have h7 := h1.add h2
  rw [add_zero] at h7
  refine h7.congr' ?_
  filter_upwards [ht.eventually hgP, htc.eventually hgP] with N hN hNc
  rw [hval N hN, hval (N + c) hNc]
  push_cast
  ring

/-- A function `g`, not of faster growth than `t^{-m}`, that takes half-integer values at `t_N` and
at `t_{N+c}`, for infinitely many `N`, is `ρ t^{-m} + κ` with a rational `ρ` and a real `κ`. -/
private theorem eq_of_frequently_half_integer_hin {m : ℕ} (hm : 1 ≤ m) {g : ℂ → ℂ}
    (hg : MeromorphicAt g 0) {ρ : ℂ} (hρ : Tendsto (fun t => t ^ m * g t) (𝓝[≠] 0) (𝓝 ρ))
    {c : ℕ} (hc : 1 ≤ c)
    (h : ∃ᶠ N : ℕ in atTop, (∃ j : ℤ, g (halfPoint m N : ℂ) = (j : ℂ) + 1 / 2) ∧
      ∃ j : ℤ, g (halfPoint m (N + c) : ℂ) = (j : ℂ) + 1 / 2) :
    ∃ (r : ℚ) (κ : ℝ), ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t = (r : ℂ) * (t ^ m)⁻¹ + κ := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  -- the increments are integers near `c ρ`
  have hinc := tendsto_increment_hin hm hg hρ c
  have hball := hinc.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
  have h1 := h.and_eventually hball
  obtain ⟨N₀, ⟨⟨j₀, hj₀⟩, j₀', hj₀'⟩, hN₀⟩ := h1.exists
  have h2 : ∃ᶠ N : ℕ in atTop, (∃ j : ℤ, g (halfPoint m N : ℂ) = (j : ℂ) + 1 / 2) ∧
      g (halfPoint m (N + c) : ℂ) - g (halfPoint m N : ℂ) = ((j₀' - j₀ : ℤ) : ℂ) := by
    refine h1.mono ?_
    rintro N ⟨⟨⟨j, hj⟩, j', hj'⟩, hN⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    have h3 : g (halfPoint m (N + c) : ℂ) - g (halfPoint m N : ℂ) = ((j' - j : ℤ) : ℂ) := by
      rw [hj, hj']
      push_cast
      ring
    have h4 : g (halfPoint m (N₀ + c) : ℂ) - g (halfPoint m N₀ : ℂ) = ((j₀' - j₀ : ℤ) : ℂ) := by
      rw [hj₀, hj₀']
      push_cast
      ring
    rw [h3] at hN ⊢
    rw [h4] at hN₀
    have h5 : dist ((j' - j : ℤ) : ℂ) ((j₀' - j₀ : ℤ) : ℂ) < 1 := by
      have := dist_triangle_right ((j' - j : ℤ) : ℂ) ((j₀' - j₀ : ℤ) : ℂ) (c * ρ)
      linarith
    rw [Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at h5
    have h6 : |(j' - j) - (j₀' - j₀)| < 1 := by exact_mod_cast h5
    rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6)]
  -- so `c ρ` is this integer
  have h3 : (c : ℂ) * ρ = ((j₀' - j₀ : ℤ) : ℂ) := by
    by_contra hne
    exact h2 ((hinc.eventually_ne hne).mono fun N hN hN' => hN hN'.2)
  set r : ℚ := ((j₀' - j₀ : ℤ) : ℚ) / c with hr
  have hrρ : (r : ℂ) = ρ := by
    rw [hr]
    push_cast at h3 ⊢
    rw [← h3, mul_div_cancel_left₀ _ hc0]
  -- `g - ρ t^{-m}` takes the same value at two near points infinitely often
  have hq : MeromorphicAt (fun t => g t - (r : ℂ) * (t ^ m)⁻¹) 0 :=
    hg.sub ((MeromorphicAt.const _ 0).mul (((MeromorphicAt.id 0).pow m).inv))
  have ht := tendsto_halfPoint_complex_hin hm
  have hratio : Tendsto (fun N => (halfPoint m (N + c) : ℂ) / (halfPoint m N : ℂ)) atTop
      (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_ratio_hin hm c)
    simpa [Function.comp_def] using this
  obtain ⟨κ, hκ⟩ := eventually_const_of_frequently_eq hq (ht.comp (tendsto_add_atTop_nat c)) ht
    hratio (h2.mono fun N hN => by
      refine ⟨fun he => ?_, ?_⟩
      · have h5 := congrArg (fun t : ℂ => (t ^ m)⁻¹) he
        simp only [Function.comp_apply, halfPoint_pow_inv_complex_hin hm] at h5
        push_cast at h5
        exact hc0 (by linear_combination h5)
      · have h6 := hN.2
        simp only [Function.comp_apply, halfPoint_pow_inv_complex_hin hm]
        rw [← h3, ← hrρ] at h6
        push_cast
        linear_combination h6)
  -- `κ` is real
  obtain ⟨N, ⟨⟨j, hj⟩, -⟩, hN⟩ := (h2.and_eventually (ht.eventually hκ)).exists
  rw [halfPoint_pow_inv_complex_hin hm, hj] at hN
  refine ⟨r, (j : ℝ) + 1 / 2 - r * (N + 1 / 2), ?_⟩
  filter_upwards [hκ] with t htκ
  push_cast
  linear_combination htκ - hN

/-- For a rational `r` with `|r| < 1` whose denominator divides `N`, the number `r (N + 1/2)` is not
a half-integer. -/
private theorem mul_half_ne_hin {r : ℚ} (hr : |r| < 1) {N : ℕ} (hN : r.den ∣ N) (j : ℤ) :
    r * ((N : ℚ) + 1 / 2) ≠ (j : ℚ) + 1 / 2 := by
  intro h
  obtain ⟨n, rfl⟩ := hN
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have h1 : r * r.den = r.num := Rat.mul_den_eq_num r
  -- `a (2 b n + 1) = b (2 j + 1)`
  have h2 : (r.num : ℚ) * (2 * (r.den * n) + 1) = r.den * (2 * j + 1) := by
    push_cast at h
    rw [← h1]
    linear_combination (2 * (r.den : ℚ)) * h
  have h3 : r.num * (2 * (r.den * n) + 1) = r.den * (2 * j + 1) := by exact_mod_cast h2
  -- so the denominator divides the numerator
  have h4 : (r.den : ℤ) ∣ r.num := ⟨2 * j + 1 - 2 * r.num * n, by linear_combination h3⟩
  have h5 : r.den = 1 := by
    have h6 := Nat.Coprime.eq_one_of_dvd r.reduced.symm (Int.natCast_dvd.1 h4)
    exact h6
  have h7 : r = r.num := by rw [← h1, h5]; simp
  rw [h7] at hr
  have h8 : |r.num| < 1 := by exact_mod_cast hr
  rw [Int.abs_lt_one_iff.1 h8, h5] at h3
  push_cast at h3
  omega

/-- **For infinitely many `N` none of the functions `g_s` takes a half-integer value at `t_N`,**
where `t_N^{-m} = N + 1/2`. -/
theorem frequently_forall_ne_half_integer {S : Type*} [Finite S] {m : ℕ} (hm : 1 ≤ m)
    (g : S → ℂ → ℂ) (hg : ∀ s, MeromorphicAt (g s) 0)
    (hb : ∀ s, ∃ ρ : ℂ, ‖ρ‖ ≤ 1 ∧ Tendsto (fun t => t ^ m * g s t) (𝓝[≠] 0) (𝓝 ρ))
    (hrel : ∀ s, ∀ (ρ : ℚ) (κ : ℝ),
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), g s t = (ρ : ℂ) * (t ^ m)⁻¹ + κ) → κ = 0 ∧ |ρ| ≠ 1) :
    ∃ᶠ N : ℕ in atTop, ∀ s, ∀ j : ℤ, g s (halfPoint m N : ℂ) ≠ (j : ℂ) + 1 / 2 := by
  classical
  cases nonempty_fintype S
  -- a common denominator `B` of the rational multiples of `t^{-m}` among the functions
  set den : S → ℕ := fun s => if h : ∃ r : ℚ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), g s t = (r : ℂ) * (t ^ m)⁻¹
    then h.choose.den else 1 with hden
  set B : ℕ := ∏ s, den s with hB
  have hB1 : 1 ≤ B := by
    refine Nat.succ_le_of_lt (Finset.prod_pos fun s _ => ?_)
    simp only [hden]
    split_ifs with h
    · exact h.choose.den_pos
    · exact one_pos
  have ht := tendsto_halfPoint_complex_hin hm
  have hBk : Tendsto (fun k => B * k) atTop atTop := tendsto_id.const_mul_atTop' (r := B) hB1
  -- a rational multiple of `t^{-m}` takes no half-integer value at `t_{B k}`
  have hQ : ∀ s, (∃ r : ℚ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), g s t = (r : ℂ) * (t ^ m)⁻¹) →
      ∀ᶠ k : ℕ in atTop, ∀ j : ℤ, g s (halfPoint m (B * k) : ℂ) ≠ (j : ℂ) + 1 / 2 := by
    intro s h
    have hr := h.choose_spec
    have hdvd : h.choose.den ∣ B := by
      have h1 : den s = h.choose.den := by simp only [hden, dite_eq_left h]
      rw [← h1]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
    set r := h.choose
    -- `|r| ≤ 1` by the bound on the growth, and `|r| ≠ 1` by assumption
    obtain ⟨ρ, hρ1, hρ⟩ := hb s
    have hrρ : (r : ℂ) = ρ := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hρ
      filter_upwards [hr, self_mem_nhdsWithin] with t ht0 ht1
      have h2 : t ^ m ≠ 0 := pow_ne_zero _ ht1
      rw [ht0]
      field_simp
    have hr1 : |r| < 1 := by
      refine lt_of_le_of_ne ?_ (hrel s r 0 (by simpa using hr)).2
      rw [← hrρ, Complex.norm_ratCast] at hρ1
      exact_mod_cast hρ1
    filter_upwards [(ht.comp hBk).eventually hr] with k hk j hj
    simp only [Function.comp_apply] at hk
    rw [hj, halfPoint_pow_inv_complex_hin hm] at hk
    refine mul_half_ne_hin hr1 (hdvd.mul_right k) j ?_
    refine Rat.cast_injective (α := ℂ) ?_
    push_cast at hk ⊢
    exact hk.symm
  -- suppose that for all large `N` some function takes a half-integer value at `t_N`
  by_contra hcon
  rw [not_frequently] at hcon
  have h1 : ∀ᶠ k : ℕ in atTop, ∃ s, (¬ ∃ r : ℚ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), g s t = (r : ℂ) * (t ^ m)⁻¹) ∧
      ∃ j : ℤ, g s (halfPoint m (B * k) : ℂ) = (j : ℂ) + 1 / 2 := by
    have h2 : ∀ᶠ k : ℕ in atTop, ∀ s,
        (∃ r : ℚ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), g s t = (r : ℂ) * (t ^ m)⁻¹) →
        ∀ j : ℤ, g s (halfPoint m (B * k) : ℂ) ≠ (j : ℂ) + 1 / 2 := by
      rw [eventually_all]
      intro s
      by_cases hs : ∃ r : ℚ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), g s t = (r : ℂ) * (t ^ m)⁻¹
      · exact (hQ s hs).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k h3 => (hs h3).elim
    filter_upwards [h2, hBk.eventually hcon] with k hk hk'
    push Not at hk'
    obtain ⟨s, j, hj⟩ := hk'
    exact ⟨s, fun h => hk s h j hj, j, hj⟩
  -- the pigeonhole principle on `card S + 1` consecutive `k`
  obtain ⟨K, hK⟩ := eventually_atTop.1 h1
  have h3 : ∀ k ≥ K, ∃ p : S × Fin (Fintype.card S + 1) × Fin (Fintype.card S + 1),
      p.2.1 < p.2.2 ∧ (¬ ∃ r : ℚ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), g p.1 t = (r : ℂ) * (t ^ m)⁻¹) ∧
      (∃ j : ℤ, g p.1 (halfPoint m (B * (k + p.2.1)) : ℂ) = (j : ℂ) + 1 / 2) ∧
      ∃ j : ℤ, g p.1 (halfPoint m (B * (k + p.2.2)) : ℂ) = (j : ℂ) + 1 / 2 := by
    intro k hk
    choose f hf hf' using fun i : Fin (Fintype.card S + 1) => hK (k + i) (by omega)
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨(f a, a, b), hlt, hf a, hf' a, by simpa only [hfab] using hf' b⟩
    · exact ⟨(f b, b, a), hlt, hf b, hf' b, by simpa only [hfab] using hf' a⟩
  have h4 := (eventually_atTop.2 ⟨K, h3⟩).frequently
  rw [frequently_exists] at h4
  obtain ⟨⟨s, a, b⟩, h5⟩ := h4
  obtain ⟨-, hab, hsQ, -⟩ := h5.exists
  simp only at hab hsQ h5
  have hab' : (a : ℕ) < b := hab
  -- one function takes half-integer values at `t_N` and at `t_{N+c}`, `c = B (b - a)`
  have hc : 1 ≤ B * (b - a : ℕ) := Nat.mul_pos hB1 (by omega)
  have hN : Tendsto (fun k => B * (k + a)) atTop atTop := hBk.comp (tendsto_add_atTop_nat a)
  have h6 : ∃ᶠ N : ℕ in atTop, (∃ j : ℤ, g s (halfPoint m N : ℂ) = (j : ℂ) + 1 / 2) ∧
      ∃ j : ℤ, g s (halfPoint m (N + B * (b - a : ℕ)) : ℂ) = (j : ℂ) + 1 / 2 := by
    refine hN.frequently (h5.mono fun k hk => ⟨hk.2.2.1, ?_⟩)
    have h7 : B * (k + a) + B * (b - a : ℕ) = B * (k + b) := by
      rw [← mul_add]
      congr 1
      omega
    rw [h7]
    exact hk.2.2.2
  obtain ⟨ρ, -, hρ⟩ := hb s
  obtain ⟨r, κ, hrκ⟩ := eq_of_frequently_half_integer_hin hm (hg s) hρ hc h6
  have hκ := (hrel s r κ hrκ).1
  exact hsQ ⟨r, by simpa [hκ] using hrκ⟩

end Skips
