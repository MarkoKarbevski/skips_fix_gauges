import Diffusion.Basis.LayerNorm
import Diffusion.Design.Ops
import SkipsLean.Activations.Analytic
import SkipsLean.Activations.Gaussian
import SkipsLean.OneBlock.Tanh

/-!
# Theorem 5: the text projection

Paper, Appendix B.5, Step 4 of the proof of Theorem 5, "*The text projection.*" A text token enters
as `c = ρ(z) T_2`, `z = u T`, where `u` is its normalized embedding, `T = [γ] T_1` and `ρ` is GELU
entry by entry. The first layer reads `N(c P) ⊙ s_0`. If this row moves by a rescaling of its
entries along a direction, then `T` does not move and `T_2` moves by a multiple of the all-ones row.

* `GeluLike`: what the proof uses of the activation: it is analytic, it decays at `-∞` together with
  its derivative, and it behaves like the identity at `+∞`.
* `text_rigid`: the statement. With `y = c P`, the derivative of `y/√(‖y‖² + c₀)` along `y'` is a
  rescaling `θ` of its entries if `(‖y‖² + c₀) y' - ⟨y, y'⟩ y = (‖y‖² + c₀) y ⊙ θ`.
* `geluLike_tanhGelu`, `geluLike_gelu`: the `tanh` approximation of GELU and GELU itself are such
  activations.
-/

namespace Diffusion

open Matrix Filter Topology

/-- **What the proof uses of GELU.** -/
structure GeluLike (ρ : ℝ → ℝ) : Prop where
  /-- the activation is analytic -/
  analytic : AnalyticOnNhd ℝ ρ Set.univ
  /-- it decays at `-∞` -/
  bot : Tendsto ρ atBot (𝓝 0)
  /-- its derivative decays at `-∞`, faster than `1/z` -/
  deriv_bot : Tendsto (fun z => z * deriv ρ z) atBot (𝓝 0)
  /-- it grows like the identity at `+∞` -/
  top : Tendsto (fun z => ρ z / z) atTop (𝓝 1)
  /-- its derivative tends to `1` at `+∞` -/
  deriv_top : Tendsto (deriv ρ) atTop (𝓝 1)

/-- `z^n e^{a z} → 0` at `-∞`, for `a > 0`. -/
private theorem tendsto_pow_mul_exp_atBot {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun z : ℝ => z ^ n * Real.exp (a * z)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => (a * -z) ^ n * Real.exp (-(a * -z))) atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_neg_atBot_atTop.const_mul_atTop ha)
  have h2 := h1.const_mul (((-a) ^ n)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr fun z => ?_
  have h3 : (-a) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 ha.ne')
  rw [show a * -z = -a * z by ring, mul_pow, mul_assoc, inv_mul_cancel_left₀ h3]
  congr 2
  ring

/-- `0 < 1 + tanh w ≤ 2 e^{2w}`. -/
private theorem one_add_tanh_bounds (w : ℝ) :
    0 < 1 + Real.tanh w ∧ 1 + Real.tanh w ≤ 2 * Real.exp (2 * w) := by
  refine ⟨by linarith [Real.neg_one_lt_tanh w], ?_⟩
  have h1 := Real.exp_pos w
  have h2 := Real.exp_pos (-w)
  have h3 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [← Real.exp_add, two_mul]
  -- `1 + tanh w = 2 e^w / (e^w + e^{-w})`
  rw [Real.tanh_eq, h4, one_add_div (add_pos h1 h2).ne', div_le_iff₀ (add_pos h1 h2)]
  have h5 : Real.exp w * Real.exp w * Real.exp (-w) = Real.exp w := by rw [mul_assoc, h3, mul_one]
  nlinarith [mul_pos (mul_pos h1 h1) h1]

/-- `z^n (1 + tanh(k (z + c z³))) → 0` at `-∞`, for `k > 0` and `c ≥ 0`. -/
private theorem tendsto_pow_mul_one_add_tanh {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (n : ℕ) :
    Tendsto (fun z : ℝ => z ^ n * (1 + Real.tanh (k * (z + c * z ^ 3)))) atBot (𝓝 0) := by
  have h1 := ((tendsto_pow_mul_exp_atBot (mul_pos two_pos hk) n).const_mul 2).abs
  rw [mul_zero, abs_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
  obtain ⟨h2, h3⟩ := one_add_tanh_bounds (k * (z + c * z ^ 3))
  -- for `z ≤ 0` the argument of `tanh` is at most `k z`
  have h4 : c * z ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (by nlinarith [sq_nonneg z])
  have h5 : Real.exp (2 * (k * (z + c * z ^ 3))) ≤ Real.exp (2 * k * z) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2, show (2 : ℝ) * (z ^ n * Real.exp (2 * k * z))
    = z ^ n * (2 * Real.exp (2 * k * z)) by ring, abs_mul (z ^ n),
    abs_of_pos (mul_pos two_pos (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- `z^n (1 - tanh(k (z + c z³))) → 0` at `+∞`, for `k > 0` and `c ≥ 0`. -/
private theorem tendsto_pow_mul_one_sub_tanh {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (n : ℕ) :
    Tendsto (fun z : ℝ => z ^ n * (1 - Real.tanh (k * (z + c * z ^ 3)))) atTop (𝓝 0) := by
  -- `tanh` and its argument are odd
  have h1 := ((tendsto_pow_mul_one_add_tanh hk hc n).comp tendsto_neg_atTop_atBot).const_mul
    ((-1) ^ n)
  rw [mul_zero] at h1
  refine h1.congr fun z => ?_
  have h2 : k * (-z + c * (-z) ^ 3) = -(k * (z + c * z ^ 3)) := by ring
  rw [Function.comp_apply, h2, Real.tanh_neg, ← mul_assoc, ← mul_pow]
  ring

/-- The derivative of `z/2 (1 + tanh(k (z + c z³)))`. -/
private theorem hasDerivAt_tanhGelu_aux (k c z : ℝ) :
    HasDerivAt (fun z : ℝ => z / 2 * (1 + Real.tanh (k * (z + c * z ^ 3))))
      ((1 + Real.tanh (k * (z + c * z ^ 3))) / 2 + z / 2 *
        ((1 - Real.tanh (k * (z + c * z ^ 3))) * (1 + Real.tanh (k * (z + c * z ^ 3))) *
          (k * (1 + 3 * c * z ^ 2)))) z := by
  have h1 : HasDerivAt (fun z : ℝ => k * (z + c * z ^ 3)) (k * (1 + c * (3 * z ^ 2))) z := by
    simpa using ((hasDerivAt_id z).add ((hasDerivAt_pow 3 z).const_mul c)).const_mul k
  have h2 := ((hasDerivAt_id z).div_const 2).mul (((Skips.hasDerivAt_tanh _).comp z h1).const_add 1)
  refine h2.congr_deriv ?_
  simp only [Function.comp_apply, id]
  ring

/-- The `tanh` approximation of GELU is such an activation. -/
theorem geluLike_tanhGelu : GeluLike tanhGelu := by
  have hk : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hc : (0 : ℝ) ≤ 0.044715 := by norm_num
  have hbot := tendsto_pow_mul_one_add_tanh hk hc
  have htop := tendsto_pow_mul_one_sub_tanh hk hc
  have hd := fun z => (hasDerivAt_tanhGelu_aux (Real.sqrt (2 / Real.pi)) 0.044715 z).deriv
  unfold tanhGelu
  generalize Real.sqrt (2 / Real.pi) = k at *
  generalize (0.044715 : ℝ) = c at *
  -- `1 + tanh` tends to `0` at `-∞` and to `2` at `+∞`
  have h0 : Tendsto (fun z : ℝ => 1 + Real.tanh (k * (z + c * z ^ 3))) atBot (𝓝 0) := by
    simpa using hbot 0
  have h2 : Tendsto (fun z : ℝ => 1 + Real.tanh (k * (z + c * z ^ 3))) atTop (𝓝 2) := by
    have h1 := (htop 0).const_sub 2
    rw [sub_zero] at h1
    refine h1.congr fun z => ?_
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- a product of analytic functions
    have h1 : AnalyticOnNhd ℝ (fun z : ℝ => k * (z + c * z ^ 3)) Set.univ :=
      analyticOnNhd_const.mul (analyticOnNhd_id.add (analyticOnNhd_const.mul
        (analyticOnNhd_id.pow 3)))
    exact (analyticOnNhd_id.div analyticOnNhd_const fun _ _ => two_ne_zero).mul
      (analyticOnNhd_const.add (Skips.analyticOnNhd_tanh.comp h1 fun _ _ => trivial))
  · have h1 := (hbot 1).const_mul (1 / 2)
    rw [mul_zero] at h1
    refine h1.congr fun z => ?_
    ring
  · -- `z ρ'(z) = T(z) (z/2 + z²/2 (2 - T(z)) k (1 + 3 c z²))` with `T = 1 + tanh`
    have h1 := ((hbot 1).const_mul (1 / 2)).add ((((hbot 2).const_mul (k / 2)).add
      ((hbot 4).const_mul (3 * c * k / 2))).mul (h0.const_sub 2))
    simp only [mul_zero, zero_mul, add_zero] at h1
    refine h1.congr fun z => ?_
    rw [hd]
    ring
  · have h1 := h2.div_const 2
    rw [div_self two_ne_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with z hz
    field_simp
  · have h1 := (h2.div_const 2).add ((((htop 1).const_mul (k / 2)).add
      ((htop 3).const_mul (3 * c * k / 2))).mul h2)
    simp only [mul_zero, zero_mul, add_zero, div_self (two_ne_zero (α := ℝ))] at h1
    refine h1.congr fun z => ?_
    rw [hd]
    ring

/-- `z^2 φ(z) → 0` at `+∞` and at `-∞`, for the normal density `φ`. -/
private theorem tendsto_sq_mul_gaussPdf {l : Filter ℝ}
    (hl : Tendsto (fun z : ℝ => z ^ 2) l atTop) :
    Tendsto (fun z => z ^ 2 * Skips.gaussPdf z) l (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (hl.atTop_div_const two_pos)).const_mul (2 / Real.sqrt (2 * Real.pi))
  rw [mul_zero] at h1
  refine h1.congr fun z => ?_
  rw [Function.comp_apply, Skips.gaussPdf, pow_one, show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring]
  ring

/-- A function that is at most `z^2 φ(z)` for `z² ≥ 1` tends to zero where `z² → ∞`. -/
private theorem tendsto_of_le_gaussPdf {l : Filter ℝ} (hl : Tendsto (fun z : ℝ => z ^ 2) l atTop)
    {f : ℝ → ℝ} (hf : ∀ᶠ z in l, |f z| ≤ z ^ 2 * Skips.gaussPdf z) : Tendsto f l (𝓝 0) :=
  squeeze_zero_norm' hf (tendsto_sq_mul_gaussPdf hl)

/-- GELU itself is such an activation. -/
theorem geluLike_gelu : GeluLike Skips.gelu := by
  have htop : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hbot : Tendsto (fun z : ℝ => z ^ 2) atBot atTop := by
    refine (htop.comp tendsto_neg_atBot_atTop).congr fun z => ?_
    rw [Function.comp_apply, neg_sq]
  have hd : deriv Skips.gelu = fun z => Skips.gaussCdf z + z * Skips.gaussPdf z :=
    funext fun z => (Skips.hasDerivAt_gelu z).deriv
  -- the tail: `|z Φ(z)| ≤ φ(z)` for `z < 0`
  have htail : ∀ z < 0, |z * Skips.gaussCdf z| ≤ Skips.gaussPdf z := by
    intro z hz
    have h1 := Skips.one_sub_gaussCdf_le (neg_pos.2 hz)
    rw [Skips.gaussCdf_neg, sub_sub_cancel, Skips.gaussPdf_neg, le_div_iff₀ (neg_pos.2 hz)] at h1
    rw [abs_mul, abs_of_neg hz, abs_of_pos (Skips.gaussCdf_pos z)]
    linarith
  have hφ := Skips.gaussPdf_pos
  have hg0 : Tendsto Skips.gelu atBot (𝓝 0) := by
    refine tendsto_of_le_gaussPdf hbot ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with z hz
    exact (htail z (by linarith)).trans (le_mul_of_one_le_left (hφ z).le (by nlinarith))
  refine ⟨Skips.analyticOnNhd_gelu, hg0, ?_, ?_, ?_⟩
  · have h1 := hg0.add (tendsto_sq_mul_gaussPdf hbot)
    rw [add_zero] at h1
    refine h1.congr fun z => ?_
    rw [hd, Skips.gelu]
    ring
  · refine Skips.tendsto_gaussCdf_atTop.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with z hz
    rw [Skips.gelu, mul_div_cancel_left₀ _ hz]
  · have h1 : Tendsto (fun z => z * Skips.gaussPdf z) atTop (𝓝 0) := by
      refine tendsto_of_le_gaussPdf htop ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      rw [abs_of_pos (mul_pos (by linarith) (hφ z))]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hφ z).le
    have h2 := Skips.tendsto_gaussCdf_atTop.add h1
    rw [add_zero] at h2
    rw [hd]
    exact h2

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]

/-! ### Facts about one variable -/

/-- The activation is not constant. -/
private theorem GeluLike.exists_ne {ρ : ℝ → ℝ} (hρ : GeluLike ρ) : ∃ s s', ρ s ≠ ρ s' := by
  by_contra h
  push Not at h
  -- otherwise it is zero, against the limit of `ρ(z)/z`
  have h0 : ∀ s, ρ s = 0 := fun s =>
    tendsto_nhds_unique (tendsto_const_nhds.congr fun z => h s z) hρ.bot
  have h1 := hρ.top
  simp only [h0, zero_div] at h1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)

/-- The derivative of the activation tends to zero at `-∞`. -/
private theorem GeluLike.deriv_bot' {ρ : ℝ → ℝ} (hρ : GeluLike ρ) :
    Tendsto (deriv ρ) atBot (𝓝 0) := by
  have h1 := hρ.deriv_bot.mul (tendsto_inv_atBot_zero (𝕜 := ℝ))
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atBot (0 : ℝ)] with z hz
  rw [mul_comm z, mul_inv_cancel_right₀ hz]

/-- The derivative of the activation is not constant. -/
private theorem GeluLike.exists_deriv_ne {ρ : ℝ → ℝ} (hρ : GeluLike ρ) :
    ∃ s s', deriv ρ s ≠ deriv ρ s' := by
  by_contra h
  push Not at h
  have h0 : ∀ s, deriv ρ s = 0 := fun s =>
    tendsto_nhds_unique (tendsto_const_nhds.congr fun z => h s z) hρ.deriv_bot'
  have h1 := hρ.deriv_top
  rw [show deriv ρ = fun _ => 0 from funext h0] at h1
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)

/-- The functions `s ρ'(s)`, `ρ(s)` and `ρ(s)³` are linearly independent, as far as needed. -/
private theorem GeluLike.coeffs_eq_zero {ρ : ℝ → ℝ} (hρ : GeluLike ρ) {a b e : ℝ}
    (h : ∀ s, deriv ρ s * s * a + ρ s * b - ρ s ^ 3 * e = 0) : a = 0 ∧ e = 0 := by
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  -- divide by `s³`
  have he : e = 0 := by
    have h1 := (((hρ.deriv_top.mul (hinv.mul hinv)).mul_const a).add
      ((hρ.top.mul (hinv.mul hinv)).mul_const b)).sub ((hρ.top.pow 3).mul_const e)
    simp only [mul_zero, zero_mul, add_zero, one_pow, one_mul, zero_sub] at h1
    have h2 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (-e)) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
      have h3 := h s
      field_simp
      linear_combination h3
    linarith [tendsto_nhds_unique tendsto_const_nhds h2]
  refine ⟨?_, he⟩
  by_contra ha
  -- divide by `s`
  have hb : a + b = 0 := by
    have h1 := (hρ.deriv_top.mul_const a).add (hρ.top.mul_const b)
    rw [one_mul, one_mul] at h1
    have h2 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 (a + b)) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
      have h3 := h s
      rw [he, mul_zero, sub_zero] at h3
      field_simp
      linear_combination h3
    exact (tendsto_nhds_unique tendsto_const_nhds h2).symm
  -- so `s ρ'(s) = ρ(s)`
  have hs : ∀ s, deriv ρ s * s = ρ s := fun s => by
    have h1 := h s
    rw [he, show b = -a by linarith] at h1
    exact mul_right_cancel₀ ha (by linear_combination h1)
  -- and `ρ(s)/s` is constant for `s < 0`
  have hd : ∀ s, HasDerivAt ρ (deriv ρ s) s := fun s =>
    (hρ.analytic s trivial).differentiableAt.hasDerivAt
  have hq : ∀ s ∈ Set.Iio (0 : ℝ), HasDerivAt (fun s => ρ s / s) 0 s := fun s h0 => by
    refine ((hd s).div (hasDerivAt_id s) (ne_of_lt h0)).congr_deriv ?_
    simp only [id, mul_one, hs, sub_self, zero_div]
  have hz : ∀ s < 0, ρ s = 0 := by
    intro s h0
    have h1 : ∀ z < 0, ρ s / s = ρ z / z := fun z hz0 =>
      isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio 0).isPreconnected
        (fun s h0 => (hq s h0).differentiableAt.differentiableWithinAt)
        (fun s h0 => (hq s h0).deriv) h0 hz0
    -- its limit at `-∞` is zero
    have h2 : Tendsto (fun z => ρ z / z) atBot (𝓝 0) := by
      simpa [div_eq_mul_inv] using hρ.bot.mul (tendsto_inv_atBot_zero (𝕜 := ℝ))
    have h3 : ρ s / s = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz0
      exact h1 z hz0
    exact (div_eq_zero_iff.1 h3).resolve_right (ne_of_lt h0)
  -- an analytic function that is zero for `s < 0` is zero
  have h1 : ρ = fun _ => 0 := hρ.analytic.eq_of_eventuallyEq (z₀ := -1) analyticOnNhd_const
    (Filter.eventually_of_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.2 neg_one_lt_zero)) hz)
  obtain ⟨s, s', hss⟩ := hρ.exists_ne
  exact hss (by rw [h1])

/-! ### Rows and the matrix `P` -/

/-- The entries of `r P`. -/
private theorem vecMul_centering (r : d → ℝ) (j : d) :
    (r ᵥ* centering d) j = r j - (Fintype.card d : ℝ)⁻¹ * ∑ i, r i := by
  simp [centering, Matrix.vecMul, dotProduct, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul, mul_comm (Fintype.card d : ℝ)⁻¹]

/-- The entries of `P θ`. -/
private theorem centering_mulVec (r : d → ℝ) (j : d) :
    (centering d *ᵥ r) j = r j - (Fintype.card d : ℝ)⁻¹ * ∑ i, r i := by
  simp [centering, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- The entries of a row `r P` sum to zero. -/
private theorem sum_vecMul_centering (r : d → ℝ) : ∑ j, (r ᵥ* centering d) j = 0 := by
  simp only [vecMul_centering, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rcases isEmpty_or_nonempty d with hd | hd
  · simp
  · have h1 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [mul_inv_cancel_left₀ h1, sub_self]

/-- `r P = 0` only for multiples of the all-ones row. -/
private theorem eq_const_of_vecMul_centering {r : d → ℝ} (h : r ᵥ* centering d = 0) :
    ∃ c : ℝ, r = c • 1 := by
  refine ⟨(Fintype.card d : ℝ)⁻¹ * ∑ i, r i, funext fun j => ?_⟩
  have h1 := congrFun h j
  rw [vecMul_centering, Pi.zero_apply, sub_eq_zero] at h1
  simpa using h1

omit [DecidableEq d] in
/-- If a function takes two values, only the row zero is orthogonal to all rows `f(z)`. -/
private theorem eq_zero_of_forall_dot {f : ℝ → ℝ} (hf : ∃ s s', f s ≠ f s') {v : d → ℝ}
    (h : ∀ z : d → ℝ, (fun j => f (z j)) ⬝ᵥ v = 0) : v = 0 := by
  classical
  obtain ⟨s, s', hs⟩ := hf
  funext j
  -- change only the entry `j` of `z`
  have h1 : ∀ x, f x * v j + ∑ i ∈ Finset.univ.erase j, f 0 * v i = 0 := by
    intro x
    have h2 := h (Function.update (fun _ => 0) j x)
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h2
    rw [Function.update_self] at h2
    refine Eq.trans (congrArg _ ?_) h2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 : (f s - f s') * v j = 0 := by linear_combination h1 s - h1 s'
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hs)

/-- The rows with `r T_2 P = 0` are the multiples of `p`, where `p T_2 = 𝟏^⊤`. -/
private theorem cross_of_vecMul {T₂ S₂ : Matrix d d ℝ} (h1 : T₂ * S₂ = 1) {p : d → ℝ}
    (hp : p = 1 ᵥ* S₂) {r : d → ℝ} (h : r ᵥ* T₂ ᵥ* centering d = 0) (i j : d) :
    r i * p j = r j * p i := by
  obtain ⟨c, hc⟩ := eq_const_of_vecMul_centering h
  have h2 : r = c • p := by
    rw [hp, ← Matrix.smul_vecMul, ← hc, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  rw [h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### The equation for all rows, and the text projection -/

omit [DecidableEq d] in
/-- The equation of `text_rigid` holds for all rows `u`, since both sides are analytic. -/
private theorem text_eq_all {ρ : ℝ → ℝ} (hρ : GeluLike ρ) {c₀ : ℝ} {T T' : Matrix n d ℝ}
    {A A' : Matrix d d ℝ} {θ : d → ℝ} {O : Set (n → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    {y y' : (n → ℝ) → d → ℝ} (hy : y = fun u => (fun j => ρ ((u ᵥ* T) j)) ᵥ* A)
    (hy' : y' = fun u => (fun j => deriv ρ ((u ᵥ* T) j) * (u ᵥ* T') j) ᵥ* A
      + (fun j => ρ ((u ᵥ* T) j)) ᵥ* A')
    (h : ∀ u ∈ O, (y u ⬝ᵥ y u + c₀) • y' u - (y u ⬝ᵥ y' u) • y u
      = (y u ⬝ᵥ y u + c₀) • (y u * θ)) (u : n → ℝ) :
    (y u ⬝ᵥ y u + c₀) • y' u - (y u ⬝ᵥ y' u) • y u = (y u ⬝ᵥ y u + c₀) • (y u * θ) := by
  -- all entries are analytic
  have hρ1 : ContDiff ℝ ⊤ ρ := contDiff_omega_iff_analyticOnNhd.2 hρ.analytic
  have hρ2 : ContDiff ℝ ⊤ (deriv ρ) := contDiff_omega_iff_analyticOnNhd.2 hρ.analytic.deriv
  have hT : ∀ (T : Matrix n d ℝ) j, ContDiff ℝ ⊤ fun u : n → ℝ => (u ᵥ* T) j := fun T j =>
    ContDiff.sum fun i _ => ContDiff.mul (by fun_prop) contDiff_const
  have hM : ∀ (f : (n → ℝ) → d → ℝ) (M : Matrix d d ℝ), (∀ j, ContDiff ℝ ⊤ fun u => f u j) →
      ∀ j, ContDiff ℝ ⊤ fun u => (f u ᵥ* M) j := fun f M hf j =>
    ContDiff.sum fun i _ => (hf i).mul contDiff_const
  have h1 : ∀ j, ContDiff ℝ ⊤ fun u => y u j := by
    intro j
    rw [hy]
    exact hM _ A (fun j => hρ1.comp (hT T j)) j
  have h2 : ∀ j, ContDiff ℝ ⊤ fun u => y' u j := by
    intro j
    rw [hy']
    exact (hM _ A (fun j => (hρ2.comp (hT T j)).mul (hT T' j)) j).add
      (hM _ A' (fun j => hρ1.comp (hT T j)) j)
  have hN : ContDiff ℝ ⊤ fun u => y u ⬝ᵥ y u + c₀ :=
    (ContDiff.sum fun i _ => (h1 i).mul (h1 i)).add contDiff_const
  have hq : ContDiff ℝ ⊤ fun u => y u ⬝ᵥ y' u := ContDiff.sum fun i _ => (h1 i).mul (h2 i)
  -- so the equation for one entry extends from the open set
  obtain ⟨u₀, hu₀⟩ := hne
  funext j
  have h3 := (contDiff_omega_iff_analyticOnNhd.1
    ((hN.mul (h2 j)).sub (hq.mul (h1 j)))).eq_of_eventuallyEq (z₀ := u₀)
    (contDiff_omega_iff_analyticOnNhd.1 (hN.mul ((h1 j).mul contDiff_const)))
    (Filter.eventually_of_mem (hO.mem_nhds hu₀) fun u hu => congrFun (h u hu) j)
  exact congrFun h3 u

omit [DecidableEq d] in
/-- If the derivative of `y/√(‖y‖² + c₀)` along `y'` is `θ₀` times this row, then `y'` is a multiple
of `y`. -/
private theorem eq_smul_of_scale {c₀ θ₀ : ℝ} (hc : 0 < c₀) {y y' : d → ℝ}
    (h : (y ⬝ᵥ y + c₀) • y' - (y ⬝ᵥ y') • y = (y ⬝ᵥ y + c₀) • (y * θ₀ • 1)) :
    y' = (θ₀ * (1 + (y ⬝ᵥ y) / c₀)) • y := by
  have hN : 0 < y ⬝ᵥ y + c₀ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) hc
  have h1 : ∀ j, (y ⬝ᵥ y + c₀) * y' j - (y ⬝ᵥ y') * y j = (y ⬝ᵥ y + c₀) * (y j * θ₀) := by
    intro j
    simpa [mul_comm θ₀] using congrFun h j
  -- the product with `y`
  have h2 : c₀ * (y ⬝ᵥ y') = θ₀ * (y ⬝ᵥ y + c₀) * (y ⬝ᵥ y) := by
    have h3 : ∑ j, y j * ((y ⬝ᵥ y + c₀) * y' j - (y ⬝ᵥ y') * y j)
        = ∑ j, y j * ((y ⬝ᵥ y + c₀) * (y j * θ₀)) :=
      Finset.sum_congr rfl fun j _ => by rw [h1 j]
    have h4 : ∑ j, y j * ((y ⬝ᵥ y + c₀) * y' j - (y ⬝ᵥ y') * y j)
        = (y ⬝ᵥ y + c₀) * (y ⬝ᵥ y') - (y ⬝ᵥ y') * (y ⬝ᵥ y) := by
      rw [show (y ⬝ᵥ y + c₀) * (y ⬝ᵥ y') = ∑ j, (y ⬝ᵥ y + c₀) * (y j * y' j) from
        Finset.mul_sum _ _ _, show (y ⬝ᵥ y') * (y ⬝ᵥ y) = ∑ j, (y ⬝ᵥ y') * (y j * y j) from
        Finset.mul_sum _ _ _, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h5 : ∑ j, y j * ((y ⬝ᵥ y + c₀) * (y j * θ₀)) = θ₀ * (y ⬝ᵥ y + c₀) * (y ⬝ᵥ y) := by
      rw [show θ₀ * (y ⬝ᵥ y + c₀) * (y ⬝ᵥ y) = ∑ j, θ₀ * (y ⬝ᵥ y + c₀) * (y j * y j) from
        Finset.mul_sum _ _ _]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, h5] at h3
    linear_combination h3
  funext j
  have h3 : (y ⬝ᵥ y') = θ₀ * (y ⬝ᵥ y + c₀) * (y ⬝ᵥ y) / c₀ := by
    rw [eq_div_iff hc.ne', mul_comm, h2]
  refine mul_left_cancel₀ hN.ne' ?_
  have h4 := h1 j
  rw [h3] at h4
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp at h4 ⊢
  linear_combination h4

/-- **The direction of `T_2` and `T` without the rescaling:** Steps 1 to 3 of the proof. -/
private theorem text_scale {ρ : ℝ → ℝ} (hρ : GeluLike ρ) {c₀ : ℝ} (hc : 0 < c₀)
    {T T' : Matrix n d ℝ} {T₂ T₂' : Matrix d d ℝ} {θ : d → ℝ}
    (hT : Function.Surjective fun u : n → ℝ => u ᵥ* T) (hT₂ : IsUnit T₂) {O : Set (n → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ u ∈ O, ∀ y y' : d → ℝ, y = (fun j => ρ ((u ᵥ* T) j)) ᵥ* T₂ ᵥ* centering d →
      y' = ((fun j => deriv ρ ((u ᵥ* T) j) * (u ᵥ* T') j) ᵥ* T₂ + (fun j => ρ ((u ᵥ* T) j)) ᵥ* T₂')
        ᵥ* centering d →
      (y ⬝ᵥ y + c₀) • y' - (y ⬝ᵥ y') • y = (y ⬝ᵥ y + c₀) • (y * θ)) :
    ∃ θ₀ : ℝ, θ = θ₀ • 1 ∧ ∀ u : n → ℝ,
      (fun j => deriv ρ ((u ᵥ* T) j) * (u ᵥ* T') j) ᵥ* (T₂ * centering d)
        + (fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂' * centering d)
      = (θ₀ * (1 + ((fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂ * centering d))
          ⬝ᵥ ((fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂ * centering d)) / c₀))
        • ((fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂ * centering d)) := by
  -- the equation for all `u`
  have h1 := text_eq_all hρ (T := T) (T' := T') (A := T₂ * centering d) (A' := T₂' * centering d)
    (θ := θ) (c₀ := c₀) hO hne rfl rfl fun u hu => h u hu _ _ (by rw [Matrix.vecMul_vecMul])
      (by rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul])
  -- the entries of `y θ` sum to zero, so `P θ = 0`
  have h2 : ∀ z : d → ℝ, (fun j => ρ (z j)) ⬝ᵥ ((T₂ * centering d) *ᵥ θ) = 0 := by
    intro z
    obtain ⟨u, rfl⟩ := hT z
    have h3 := congrArg (fun r : d → ℝ => ∑ j, r j) (h1 u)
    have h4 : ∀ (r : d → ℝ) (M : Matrix d d ℝ), ∑ j, (r ᵥ* (M * centering d)) j = 0 := by
      intro r M
      rw [← Matrix.vecMul_vecMul, sum_vecMul_centering]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h4, mul_zero, add_zero,
      sub_zero] at h3
    rw [Matrix.dotProduct_mulVec]
    refine (mul_eq_zero.1 h3.symm).resolve_left (ne_of_gt ?_)
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hc
  have h3 := eq_zero_of_forall_dot hρ.exists_ne h2
  obtain ⟨S₂, hS₂⟩ := hT₂.exists_left_inv
  have h4 : centering d *ᵥ θ = 0 := by
    have h5 := congrArg (fun v => S₂ *ᵥ v) h3
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hS₂, Matrix.one_mul,
      Matrix.mulVec_zero] using h5
  have h5 : θ = ((Fintype.card d : ℝ)⁻¹ * ∑ i, θ i) • 1 := funext fun j => by
    have h6 := congrFun h4 j
    rw [centering_mulVec, Pi.zero_apply, sub_eq_zero] at h6
    simpa using h6
  refine ⟨_, h5, fun u => eq_smul_of_scale hc ?_⟩
  rw [← h5]
  exact h1 u

omit [DecidableEq d] in
/-- A multiple `M a` of `M` that converges for `M → ∞` is zero. -/
private theorem eq_zero_of_tendsto_mul {a b : ℝ} (h : Tendsto (fun M : ℝ => M * a) atTop (𝓝 b)) :
    a = 0 ∧ b = 0 := by
  have h1 := h.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at h1
  have ha : a = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with M hM
    rw [mul_comm M, mul_inv_cancel_right₀ hM]
  refine ⟨ha, ?_⟩
  simp only [ha, mul_zero] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

/-- **Step 5: all entries of `z` but one tend to `-∞`.** Let `π(z) = ρ'(z) ⊙ z X + ρ(z) R -
θ₀ (1 + ‖ρ(z) A‖²/c₀) ρ(z)` be a multiple of `p` for all `z`. -/
private theorem text_limit {ρ : ℝ → ℝ} (hρ : GeluLike ρ) {c₀ θ₀ : ℝ} {X R A : Matrix d d ℝ}
    {p : d → ℝ} (h : ∀ (z : d → ℝ) (i j : d),
      (deriv ρ (z i) * (z ᵥ* X) i + ((fun l => ρ (z l)) ᵥ* R) i
        - θ₀ * (1 + ((fun l => ρ (z l)) ᵥ* A) ⬝ᵥ ((fun l => ρ (z l)) ᵥ* A) / c₀) * ρ (z i)) * p j
      = (deriv ρ (z j) * (z ᵥ* X) j + ((fun l => ρ (z l)) ᵥ* R) j
        - θ₀ * (1 + ((fun l => ρ (z l)) ᵥ* A) ⬝ᵥ ((fun l => ρ (z l)) ᵥ* A) / c₀) * ρ (z j)) * p i)
    {j k : d} (hjk : j ≠ k) (hpk : p k ≠ 0) {m : d → ℝ} (hm : ∀ l, 0 < m l) (s : ℝ) :
    deriv ρ s * (∑ l, (if l = j then 0 else m l) * X l j) = 0 ∧
      (deriv ρ s * (s * X j j) + ρ s * R j j - θ₀ * (1 + ρ s ^ 2 * (A j ⬝ᵥ A j) / c₀) * ρ s) * p k
        = ρ s * R j k * p j := by
  -- the row `z` with the entry `s` at `j` and the entries `-M m_l` elsewhere
  let z : ℝ → d → ℝ := fun M l => if l = j then s else -(M * m l)
  let c : d → ℝ := fun i => ∑ l, (if l = j then 0 else m l) * X l i
  have hzj : ∀ M, z M j = s := fun M => ite_eq_left rfl
  have hzl : ∀ M l, l ≠ j → z M l = -(M * m l) := fun M l hl => ite_eq_right hl
  have hbot : ∀ l, Tendsto (fun M : ℝ => -(M * m l)) atTop atBot := fun l =>
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (hm l))
  -- the products with `X` are linear in `M`
  have hX : ∀ M i, (z M ᵥ* X) i = s * X j i - M * c i := by
    intro M i
    have h1 : ∀ l, z M l * X l i = (if l = j then s * X j i else 0)
        - M * ((if l = j then 0 else m l) * X l i) := by
      intro l
      by_cases hl : l = j
      · subst hl
        rw [hzj, ite_eq_left rfl, ite_eq_left rfl]
        ring
      · rw [hzl M l hl, ite_eq_right hl, ite_eq_right hl]
        ring
    show ∑ l, z M l * X l i = _
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, c,
      Finset.mul_sum]
  -- `ρ(z)` tends to the row with the only entry `ρ(s)`
  have hr : Tendsto (fun M => fun l => ρ (z M l)) atTop (𝓝 (Pi.single j (ρ s))) := by
    refine tendsto_pi_nhds.2 fun l => ?_
    by_cases hl : l = j
    · subst hl
      simp only [hzj, Pi.single_eq_same]
      exact tendsto_const_nhds
    · simp only [hzl _ l hl, Pi.single_eq_of_ne hl]
      exact hρ.bot.comp (hbot l)
  have hrow : ∀ B : Matrix d d ℝ, Tendsto (fun M => (fun l => ρ (z M l)) ᵥ* B) atTop
      (𝓝 (ρ s • B j)) := by
    intro B
    have h1 : Pi.single j (ρ s) ᵥ* B = ρ s • B j := by
      rw [Matrix.single_vecMul]
      rfl
    rw [← h1]
    exact ((continuous_id.matrix_vecMul continuous_const).tendsto _).comp hr
  have hN : Tendsto (fun M => ((fun l => ρ (z M l)) ᵥ* A) ⬝ᵥ ((fun l => ρ (z M l)) ᵥ* A)) atTop
      (𝓝 (ρ s ^ 2 * (A j ⬝ᵥ A j))) := by
    have h1 : (ρ s • A j) ⬝ᵥ (ρ s • A j) = ρ s ^ 2 * (A j ⬝ᵥ A j) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [← h1]
    exact ((continuous_id.dotProduct continuous_id).tendsto _).comp (hrow A)
  have hf : Tendsto (fun M => θ₀ * (1 + ((fun l => ρ (z M l)) ᵥ* A) ⬝ᵥ
      ((fun l => ρ (z M l)) ᵥ* A) / c₀)) atTop
      (𝓝 (θ₀ * (1 + ρ s ^ 2 * (A j ⬝ᵥ A j) / c₀))) :=
    ((hN.div_const c₀).const_add 1).const_mul θ₀
  -- the entry `k` converges
  have hk : Tendsto (fun M => deriv ρ (z M k) * (z M ᵥ* X) k) atTop (𝓝 0) := by
    have h1 := ((hρ.deriv_bot'.comp (hbot k)).mul_const (s * X j k)).add
      ((hρ.deriv_bot.comp (hbot k)).mul_const (c k / m k))
    rw [zero_mul, zero_mul, add_zero] at h1
    refine h1.congr fun M => ?_
    have h2 := (hm k).ne'
    rw [hX, hzl M k hjk.symm]
    simp only [Function.comp_apply]
    field_simp
    ring
  have h1 := (((hk.add (tendsto_pi_nhds.1 (hrow R) k)).sub
    (hf.mul (tendsto_pi_nhds.1 hr k))).mul_const (p j))
  rw [Pi.single_eq_of_ne hjk.symm, mul_zero, sub_zero, zero_add] at h1
  -- the entry `j` without the term that grows with `M` converges
  have h2 := (((tendsto_const_nhds (x := deriv ρ s * (s * X j j)) (f := atTop)).add
    (tendsto_pi_nhds.1 (hrow R) j)).sub (hf.mul_const (ρ s))).mul_const (p k)
  have h3 := h2.sub h1
  have h4 := eq_zero_of_tendsto_mul (a := deriv ρ s * c j * p k) (h3.congr fun M => by
    have h5 := h (z M) j k
    rw [hX M j, hzj] at h5
    linear_combination h5)
  refine ⟨(mul_eq_zero.1 h4.1).resolve_right hpk, ?_⟩
  have h5 := h4.2
  simp only [Pi.smul_apply, smul_eq_mul] at h5
  linear_combination h5

/-- **Steps 4 to 7:** if `y' = θ₀ (1 + ‖y‖²/c₀) y` for all rows `u`, then `θ₀ = 0`, `T' = 0` and
`T_2' P = 0`. -/
private theorem text_zero {ρ : ℝ → ℝ} (hρ : GeluLike ρ) (hd : 2 ≤ Fintype.card d) {c₀ θ₀ : ℝ}
    (hc : 0 < c₀) {T T' : Matrix n d ℝ} {T₂ T₂' : Matrix d d ℝ}
    (hT : Function.Surjective fun u : n → ℝ => u ᵥ* T) (hT₂ : IsUnit T₂)
    (hp : ∀ p : d → ℝ, p ᵥ* T₂ = 1 → ∀ j, p j ≠ 0)
    (h : ∀ u : n → ℝ, (fun j => deriv ρ ((u ᵥ* T) j) * (u ᵥ* T') j) ᵥ* (T₂ * centering d)
        + (fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂' * centering d)
      = (θ₀ * (1 + ((fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂ * centering d))
          ⬝ᵥ ((fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂ * centering d)) / c₀))
        • ((fun j => ρ ((u ᵥ* T) j)) ᵥ* (T₂ * centering d))) :
    θ₀ = 0 ∧ T' = 0 ∧ T₂' * centering d = 0 := by
  obtain ⟨S₂, hS₂⟩ := hT₂.exists_left_inv
  have hS₂' : T₂ * S₂ = 1 := mul_eq_one_comm.1 hS₂
  -- the row `p`
  obtain ⟨p, hpdef⟩ : ∃ p : d → ℝ, p = 1 ᵥ* S₂ := ⟨_, rfl⟩
  have hp0 : ∀ j, p j ≠ 0 := hp p (by rw [hpdef, Matrix.vecMul_vecMul, hS₂, Matrix.vecMul_one])
  have hcross : ∀ r : d → ℝ, r ᵥ* (T₂ * centering d) = 0 → ∀ i j, r i * p j = r j * p i :=
    fun r hr => cross_of_vecMul hS₂' hpdef (by rwa [Matrix.vecMul_vecMul])
  have hother : ∀ j : d, ∃ k, j ≠ k := fun j => by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card d by omega) j
    exact ⟨k, hk.symm⟩
  -- Step 4: `v T = 0` implies `v T' = 0`
  have hker : ∀ v : n → ℝ, v ᵥ* T = 0 → v ᵥ* T' = 0 := by
    intro v hv
    have h1 : ∀ z : d → ℝ, ∀ i j,
        deriv ρ (z i) * (v ᵥ* T') i * p j = deriv ρ (z j) * (v ᵥ* T') j * p i := by
      intro z
      obtain ⟨u, rfl⟩ := hT z
      refine hcross (fun j => deriv ρ ((u ᵥ* T) j) * (v ᵥ* T') j) ?_
      have h2 := h (u + v)
      rw [Matrix.add_vecMul T u v, hv, add_zero, ← h u] at h2
      have h3 := add_right_cancel h2
      rw [← sub_eq_zero, ← Matrix.sub_vecMul] at h3
      refine Eq.trans (congrArg (fun r => r ᵥ* (T₂ * centering d)) (funext fun j => ?_)) h3
      rw [Matrix.add_vecMul, Pi.sub_apply, Pi.add_apply]
      ring
    funext j
    obtain ⟨k, hjk⟩ := hother j
    obtain ⟨s, s', hs⟩ := hρ.exists_deriv_ne
    -- change only the entry `j` of `z`
    have h2 : ∀ x, deriv ρ x * (v ᵥ* T') j * p k = deriv ρ 0 * (v ᵥ* T') k * p j := by
      intro x
      have h3 := h1 (Function.update (fun _ => 0) j x) j k
      rwa [Function.update_self, Function.update_of_ne hjk.symm] at h3
    have h3 : (deriv ρ s - deriv ρ s') * ((v ᵥ* T') j * p k) = 0 := by
      linear_combination h2 s - h2 s'
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hs))).resolve_right
      (hp0 k)
  -- so `T' = T X`
  obtain ⟨S, hS⟩ : ∃ S : Matrix d n ℝ, S * T = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1 hT
  have hX : T' = T * (S * T') := by
    have h1 : ∀ u : n → ℝ, u ᵥ* T' = u ᵥ* (T * (S * T')) := by
      intro u
      have h2 := hker (u - u ᵥ* (T * S)) (by
        rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc, hS, Matrix.mul_one,
          sub_self])
      rw [Matrix.sub_vecMul, sub_eq_zero, Matrix.vecMul_vecMul, Matrix.mul_assoc] at h2
      exact h2
    classical
    ext i j
    have h2 := congrFun (h1 (Pi.single i 1)) j
    simpa [Matrix.single_vecMul] using h2
  generalize S * T' = X at hX
  -- the equation for all rows `z`
  have h1 : ∀ z : d → ℝ, (fun j => deriv ρ (z j) * (z ᵥ* X) j) ᵥ* (T₂ * centering d)
        + (fun j => ρ (z j)) ᵥ* (T₂' * centering d)
      = (θ₀ * (1 + ((fun j => ρ (z j)) ᵥ* (T₂ * centering d))
          ⬝ᵥ ((fun j => ρ (z j)) ᵥ* (T₂ * centering d)) / c₀))
        • ((fun j => ρ (z j)) ᵥ* (T₂ * centering d)) := by
    intro z
    obtain ⟨u, rfl⟩ := hT z
    have h2 := h u
    rw [hX, ← Matrix.vecMul_vecMul u T X] at h2
    exact h2
  -- Step 5: the rows `π(z)` are multiples of `p`
  have h2 : ∀ (z : d → ℝ) (i j : d),
      (deriv ρ (z i) * (z ᵥ* X) i + ((fun l => ρ (z l)) ᵥ* (T₂' * S₂)) i
        - θ₀ * (1 + ((fun l => ρ (z l)) ᵥ* (T₂ * centering d))
          ⬝ᵥ ((fun l => ρ (z l)) ᵥ* (T₂ * centering d)) / c₀) * ρ (z i)) * p j
      = (deriv ρ (z j) * (z ᵥ* X) j + ((fun l => ρ (z l)) ᵥ* (T₂' * S₂)) j
        - θ₀ * (1 + ((fun l => ρ (z l)) ᵥ* (T₂ * centering d))
          ⬝ᵥ ((fun l => ρ (z l)) ᵥ* (T₂ * centering d)) / c₀) * ρ (z j)) * p i := by
    intro z
    have h3 := h1 z
    rw [← sub_eq_zero, ← Matrix.smul_vecMul,
      show T₂' * centering d = T₂' * S₂ * (T₂ * centering d) by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc S₂, hS₂, Matrix.one_mul],
      ← Matrix.vecMul_vecMul _ (T₂' * S₂), ← Matrix.add_vecMul, ← Matrix.sub_vecMul] at h3
    exact hcross _ h3
  -- `X` is diagonal
  have hoff : ∀ l j, l ≠ j → X l j = 0 := by
    intro l j hlj
    obtain ⟨k, hjk⟩ := hother j
    obtain ⟨s, hs⟩ : ∃ s, deriv ρ s ≠ 0 := by
      obtain ⟨s, s', hs⟩ := hρ.exists_deriv_ne
      by_cases h0 : deriv ρ s = 0
      · exact ⟨s', fun h => hs (h0.trans h.symm)⟩
      · exact ⟨s, h0⟩
    have h3 := fun (m : d → ℝ) (hm : ∀ l, 0 < m l) =>
      (mul_eq_zero.1 (text_limit hρ h2 hjk (hp0 k) hm s).1).resolve_left hs
    -- compare `m = 𝟏` and `m = 𝟏 + e_l`
    have h4 := h3 (fun _ => 1) fun _ => one_pos
    have h5 := h3 (fun i => 1 + if i = l then 1 else 0) fun i => by split_ifs <;> norm_num
    have h6 : ∀ i, (if i = j then 0 else 1 + if i = l then (1 : ℝ) else 0) * X i j
        = (if i = j then 0 else 1) * X i j + if i = l then X i j else 0 := by
      intro i
      by_cases hi : i = l
      · subst hi
        rw [ite_eq_right hlj, ite_eq_right hlj, ite_eq_left rfl, ite_eq_left rfl]
        ring
      · rw [ite_eq_right hi, ite_eq_right hi, add_zero, add_zero]
    simp only [h6, Finset.sum_add_distrib, h4, zero_add, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h5
    exact h5
  -- Step 6: the limit equation in `s`
  have hlim : ∀ j k, j ≠ k → X j j = 0 ∧ θ₀ = 0 := by
    intro j k hjk
    have h3 := hρ.coeffs_eq_zero (a := X j j * p k)
      (b := ((T₂' * S₂) j j - θ₀) * p k - (T₂' * S₂) j k * p j)
      (e := θ₀ * ((T₂ * centering d) j ⬝ᵥ (T₂ * centering d) j) / c₀ * p k) (fun s => by
        have h4 := (text_limit hρ h2 hjk (hp0 k) (m := fun _ => 1) (fun _ => one_pos) s).2
        linear_combination h4)
    refine ⟨(mul_eq_zero.1 h3.1).resolve_right (hp0 k), ?_⟩
    have h4 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h3.2).resolve_right (hp0 k))).resolve_right hc.ne'
    refine (mul_eq_zero.1 h4).resolve_right fun h5 => ?_
    -- the row `j` of `T_2 P` is not zero
    have h6 : (T₂ * centering d) j = 0 := dotProduct_self_eq_zero.1 h5
    have h7 := hcross (Pi.single j 1) (by rw [Matrix.single_one_vecMul]; exact h6) j k
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm, one_mul, zero_mul] at h7
    exact hp0 k h7
  have hX0 : X = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hk⟩ := hother i
      exact (hlim i k hk).1
    · exact hoff i j hij
  obtain ⟨j₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨k₀, hk₀⟩ := hother j₀
  have hθ := (hlim j₀ k₀ hk₀).2
  refine ⟨hθ, by rw [hX, hX0, Matrix.mul_zero], ?_⟩
  -- Step 7: what is left is `ρ(z) T_2' P = 0`
  ext i j
  refine congrFun (eq_zero_of_forall_dot (v := fun i => (T₂' * centering d) i j) hρ.exists_ne
    fun z => ?_) i
  have h3 := congrFun (h1 z) j
  rw [hθ, hX0] at h3
  simpa [Matrix.vecMul, dotProduct] using h3

/-- **The text projection is rigid.** Let `T` map the rows `u` onto all rows `z`, let `T_2` be
invertible, and let the row `p` with `p T_2 = 𝟏^⊤` have no zero entry. For all `u` in a nonempty
open set, let the row `y/√(‖y‖² + c₀)`, `y = ρ(u T) T_2 P`, move along the direction `(T', T_2')` by
a rescaling `θ` of its entries. Then `θ = 0`, `T' = 0` and `T_2' P = 0`. -/
theorem text_rigid {ρ : ℝ → ℝ} (hρ : GeluLike ρ) (hd : 2 ≤ Fintype.card d) {c₀ : ℝ} (hc : 0 < c₀)
    {T T' : Matrix n d ℝ} {T₂ T₂' : Matrix d d ℝ} {θ : d → ℝ}
    (hT : Function.Surjective fun u : n → ℝ => u ᵥ* T) (hT₂ : IsUnit T₂)
    (hp : ∀ p : d → ℝ, p ᵥ* T₂ = 1 → ∀ j, p j ≠ 0) {O : Set (n → ℝ)} (hO : IsOpen O)
    (hne : O.Nonempty)
    (h : ∀ u ∈ O, ∀ y y' : d → ℝ, y = (fun j => ρ ((u ᵥ* T) j)) ᵥ* T₂ ᵥ* centering d →
      y' = ((fun j => deriv ρ ((u ᵥ* T) j) * (u ᵥ* T') j) ᵥ* T₂ + (fun j => ρ ((u ᵥ* T) j)) ᵥ* T₂')
        ᵥ* centering d →
      (y ⬝ᵥ y + c₀) • y' - (y ⬝ᵥ y') • y = (y ⬝ᵥ y + c₀) • (y * θ)) :
    θ = 0 ∧ T' = 0 ∧ T₂' * centering d = 0 := by
  obtain ⟨θ₀, hθ, h1⟩ := text_scale hρ hc hT hT₂ hO hne h
  obtain ⟨h2, h3, h4⟩ := text_zero hρ hd hc hT hT₂ hp h1
  exact ⟨by rw [hθ, h2, zero_smul], h3, h4⟩

end Diffusion
