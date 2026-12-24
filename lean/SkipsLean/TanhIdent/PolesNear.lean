import SkipsLean.TanhIdent.HalfIntegers
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Near a pole of `h_s`, poles of one `tanh (h_s)` that no other `tanh (h_{s'})` has

Let `h_s` be finitely many functions that are meromorphic at a point `p`, at least one of them with
a pole there. Near `p` the functions `tanh (h_s)` with a pole of `h_s` have infinitely many poles,
at the points where `h_s` takes a value `iπ (j + 1/2)`. We find an index `s₁` and points `z → p` at
which `tanh (h_{s₁})` has a pole and no other `tanh (h_s)` does, unless two of the `h_s` are
related by `h_s = ρ h_{s'} + iπ κ` with a rational `ρ` and a real `κ`, and `κ ≠ 0` or `ρ = ± 1`. So
a linear combination of the `tanh (h_s)` in which `s₁` has a nonzero coefficient has poles that
accumulate at `p`.

This takes the place of the two alignment conditions (Definitions 10 and 13) of V. Vlačić and H.
Bölcskei, *Affine Symmetries and Neural Network Identifiability* (arXiv 2006.11727v2), for `tanh`.
The poles of the `h_s` may have any order.

The proof. Let `s₁` have a pole of the largest order `m`, and among these the largest leading
coefficient. In the local coordinate `t` with `h_{s₁} = iπ t^{-m}` the statement is
`frequently_forall_ne_half_integer` for the functions `h_s / (iπ)` with `s ≠ s₁`.
-/

namespace Skips

open Filter
open scoped Topology Real

/-- `cosh w = 0` exactly at the poles `iπ (j + 1/2)` of `tanh`. -/
theorem cosh_eq_zero_iff_exists_int (w : ℂ) :
    Complex.cosh w = 0 ↔ ∃ j : ℤ, w = π * Complex.I * ((j : ℂ) + 1 / 2) := by
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k - 1, ?_⟩
    push_cast
    linear_combination (-Complex.I) * hk + w * Complex.I_sq
  · rintro ⟨j, rfl⟩
    refine ⟨-j - 1, ?_⟩
    push_cast
    linear_combination (π * ((j : ℂ) + 1 / 2)) * Complex.I_sq

/-- An analytic function that is not zero at `p` has an analytic `m`-th root near `p`. -/
private theorem exists_analytic_root_pnr {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p)
    (h0 : f p ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v p ∧ v p ≠ 0 ∧ ∀ z, v z ^ m = f z := by
  have hm0 : m ≠ 0 := by lia
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ m = f p := ⟨_, Complex.cpow_nat_inv_pow (f p) hm0⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← hc, zero_pow hm0])
  refine ⟨fun z => c * (f z / f p) ^ ((m : ℂ)⁻¹), ?_, ?_, fun z => ?_⟩
  · refine analyticAt_const.mul ((hf.div_const).cpow analyticAt_const ?_)
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · simpa [div_self h0] using hc0
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hm0, hc, mul_div_cancel₀ _ h0]

/-- A coordinate change maps the punctured neighbourhoods of `0` onto those of `p`: it has a right
inverse near `p`. -/
private theorem exists_right_inverse_pnr {χ : ℂ → ℂ} {p : ℂ} (hχ : AnalyticAt ℂ χ 0)
    (h0 : χ 0 = p) (h1 : deriv χ 0 ≠ 0) :
    Tendsto χ (𝓝[≠] 0) (𝓝[≠] p) ∧
      ∃ r : ℂ → ℂ, Tendsto r (𝓝[≠] p) (𝓝[≠] 0) ∧ ∀ᶠ z in 𝓝[≠] p, χ (r z) = z := by
  subst h0
  have hs := hχ.hasStrictDerivAt
  have hr := hs.to_localInverse h1
  have hr0 : hs.localInverse _ _ _ h1 (χ 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  refine ⟨hs.hasDerivAt.tendsto_nhdsNE h1, hs.localInverse _ _ _ h1, ?_, ?_⟩
  · have := hr.hasDerivAt.tendsto_nhdsNE (inv_ne_zero h1)
    rwa [hr0] at this
  · exact nhdsWithin_le_nhds (hs.eventually_right_inverse h1)

/-- **Local coordinate at a pole:** `h = iπ t^{-m}` in a coordinate `t` near a pole of order `m ≥
1`; `χ` is the inverse of the coordinate. -/
theorem exists_coordinate_of_pole {h : ℂ → ℂ} {p : ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hord : meromorphicOrderAt h p = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = p ∧ deriv χ 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), h (χ t) = π * Complex.I * (t ^ m)⁻¹ := by
  have hπ : (π * Complex.I : ℂ) ≠ 0 := by simp
  have hmer : MeromorphicAt h p := by
    refine meromorphicAt_of_meromorphicOrderAt_ne_zero ?_
    rw [hord]
    norm_cast
    lia
  -- `h z = (z - p)^(-m) u z` near `p`
  obtain ⟨u, hu, hup, hhu⟩ := (meromorphicOrderAt_eq_int_iff hmer).1 hord
  -- `v ^ m = π I / u`
  obtain ⟨v, hv, hvp, hvm⟩ := exists_analytic_root_pnr (f := fun z => π * Complex.I / u z)
    (analyticAt_const.div hu hup) (div_ne_zero hπ hup) hm
  -- the coordinate `ψ z = (z - p) v z`, with `ψ ^ m = π I / h`
  have hψ : AnalyticAt ℂ (fun z => (z - p) * v z) p := by fun_prop
  have hd : HasDerivAt (fun z => (z - p) * v z) (v p) p := by
    simpa using ((hasDerivAt_id p).sub_const p).fun_mul hv.differentiableAt.hasDerivAt
  have hψp : (p - p) * v p = 0 := by simp
  have hda : deriv (fun z => (z - p) * v z) p ≠ 0 := by rwa [hd.deriv]
  have hs' := hψ.hasStrictDerivAt
  have hχ := hψ.analyticAt_localInverse hda
  have hχd := (hs'.to_localInverse hda).hasDerivAt.deriv
  have hχp : hs'.localInverse _ _ _ hda ((p - p) * v p) = p :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hinv := hs'.eventually_right_inverse hda
  simp only [hψp] at hχ hχd hχp hinv
  set χ := hs'.localInverse _ _ _ hda
  have hχd0 : deriv χ 0 ≠ 0 := by
    rw [hχd]
    exact inv_ne_zero hda
  refine ⟨χ, hχ, hχp, hχd0, ?_⟩
  filter_upwards [(exists_right_inverse_pnr hχ hχp hχd0).1.eventually hhu,
    nhdsWithin_le_nhds hinv] with t ht hψt
  have e1 : t ^ m = (χ t - p) ^ m * (π * Complex.I / u (χ t)) := by
    rw [← hvm, ← mul_pow, hψt]
  rw [ht, e1, zpow_neg, zpow_natCast, smul_eq_mul, mul_inv, inv_div]
  field_simp

/-- Among finitely many meromorphic functions, one of them with a pole at `p`, there is one with a
pole such that the quotients of all of them by this one have limits of norm at most `1` at `p`. -/
private theorem exists_largest_pnr {S : Type*} [Finite S] {h : S → ℂ → ℂ} {p : ℂ}
    (hh : ∀ s, MeromorphicAt (h s) p) (hpole : ∃ s, meromorphicOrderAt (h s) p < 0) :
    ∃ s₁, meromorphicOrderAt (h s₁) p < 0 ∧
      ∀ s, ∃ ρ : ℂ, ‖ρ‖ ≤ 1 ∧ Tendsto (fun z => h s z / h s₁ z) (𝓝[≠] p) (𝓝 ρ) := by
  obtain ⟨s', hs'⟩ := hpole
  have : Nonempty S := ⟨s'⟩
  -- `s₀` has the smallest order
  obtain ⟨s₀, hs₀⟩ := Finite.exists_min fun s => meromorphicOrderAt (h s) p
  have h0 : meromorphicOrderAt (h s₀) p < 0 := (hs₀ s').trans_lt hs'
  have h0top : meromorphicOrderAt (h s₀) p ≠ ⊤ := h0.ne_top
  have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hh s₀)).1 h0top
  have hmer : ∀ s, MeromorphicAt (h s / h s₀) p := fun s => (hh s).div (hh s₀)
  -- the quotients by `h s₀` have limits `c s`, and `c s₀ = 1`
  have hlim : ∀ s, ∃ c, Tendsto (h s / h s₀) (𝓝[≠] p) (𝓝 c) := fun s => by
    refine tendsto_nhds_of_meromorphicOrderAt_nonneg (hmer s) ?_
    rw [meromorphicOrderAt_div (hh s) (hh s₀)]
    have hle : meromorphicOrderAt (h s₀) p ≤ meromorphicOrderAt (h s) p := hs₀ s
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h0top
    rw [← hn] at hle ⊢
    cases ho : meromorphicOrderAt (h s) p with
    | top => simp
    | coe k =>
      rw [ho] at hle
      norm_cast at hle ⊢
      lia
  choose c hc using hlim
  have hc0 : c s₀ = 1 := by
    refine tendsto_nhds_unique (hc s₀) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hne] with z hz
    simp [hz]
  -- `s₁` has the largest `‖c s‖`
  obtain ⟨s₁, hs₁⟩ := Finite.exists_max fun s => ‖c s‖
  have hc1 : c s₁ ≠ 0 := by
    have := hs₁ s₀
    rw [hc0, norm_one] at this
    exact norm_pos_iff.1 (by linarith)
  refine ⟨s₁, ?_, fun s => ⟨c s / c s₁, ?_, ?_⟩⟩
  · have ho := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hmer s₁)).1 ⟨_, hc1, hc s₁⟩
    have he : h s₁ =ᶠ[𝓝[≠] p] h s₁ / h s₀ * h s₀ := by
      filter_upwards [hne] with z hz
      simp [hz]
    rwa [meromorphicOrderAt_congr he, meromorphicOrderAt_mul (hmer s₁) (hh s₀), ho, zero_add]
  · rw [norm_div]
    exact div_le_one_of_le₀ (hs₁ s) (norm_nonneg _)
  · refine ((hc s).div (hc s₁) hc1).congr' ?_
    filter_upwards [hne] with z hz
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hz _ _

/-- **Poles of one `tanh (h_s)` only, near a pole of the `h_s`.** -/
theorem exists_frequently_cosh_eq_zero {S : Type*} [Finite S] (h : S → ℂ → ℂ) (p : ℂ)
    (hh : ∀ s, MeromorphicAt (h s) p) (hpole : ∃ s, meromorphicOrderAt (h s) p < 0)
    (hrel : ∀ s s', s ≠ s' → meromorphicOrderAt (h s') p < 0 → ∀ (ρ : ℚ) (κ : ℝ),
      (∀ᶠ z in 𝓝[≠] p, h s z = (ρ : ℂ) * h s' z + κ * (π * Complex.I)) → κ = 0 ∧ |ρ| ≠ 1) :
    ∃ s₁, meromorphicOrderAt (h s₁) p < 0 ∧
      ∃ᶠ z in 𝓝[≠] p, Complex.cosh (h s₁ z) = 0 ∧ ∀ s, s ≠ s₁ → Complex.cosh (h s z) ≠ 0 := by
  have hπ : (π * Complex.I : ℂ) ≠ 0 := by simp
  obtain ⟨s₁, hs₁, hquot⟩ := exists_largest_pnr hh hpole
  refine ⟨s₁, hs₁, ?_⟩
  -- the order of `h s₁` is `-m` with `m ≥ 1`
  obtain ⟨m, hm, hord⟩ : ∃ m : ℕ, 1 ≤ m ∧
      meromorphicOrderAt (h s₁) p = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hs₁.ne_top
    rw [← hn] at hs₁ ⊢
    have hn0 : n < 0 := by exact_mod_cast hs₁
    exact ⟨n.natAbs, by lia, by congr 1; lia⟩
  -- the coordinate `t` with `h s₁ = π I t^(-m)`
  obtain ⟨χ, hχ, hχ0, hχ1, hcoord⟩ := exists_coordinate_of_pole hm hord
  obtain ⟨hto, r, hr, hχr⟩ := exists_right_inverse_pnr hχ hχ0 hχ1
  have hfreq := frequently_forall_ne_half_integer (S := {s // s ≠ s₁}) hm
    (fun s t => h s (χ t) / (π * Complex.I))
    (fun s => by
      have h1 : MeromorphicAt (h s) (χ 0) := by rw [hχ0]; exact hh s.1
      exact (h1.comp_analyticAt hχ).div (MeromorphicAt.const _ _))
    (fun s => by
      obtain ⟨ρ, hρ, hlim⟩ := hquot s.1
      refine ⟨ρ, hρ, (hlim.comp hto).congr' ?_⟩
      filter_upwards [hcoord] with t ht
      simp only [Function.comp_apply, ht]
      rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm])
    (fun s ρ κ hrel' => by
      refine hrel s.1 s₁ s.2 hs₁ ρ κ ?_
      filter_upwards [hr.eventually hrel', hr.eventually hcoord, hχr] with z h1 h2 h3
      rw [h3] at h1 h2
      rw [div_eq_iff hπ] at h1
      rw [h1, h2]
      ring)
  -- the points `t_N` tend to `0`, so the points `χ t_N` tend to `p`
  have ht : Tendsto (fun N : ℕ => (halfPoint m N : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => ?_⟩
    · exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp
        ((tendsto_halfPoint hm).mono_right nhdsWithin_le_nhds)
    · exact Complex.ofReal_ne_zero.2 (halfPoint_pos m N).ne'
  refine (hto.comp ht).frequently ((hfreq.and_eventually (ht.eventually hcoord)).mono ?_)
  rintro N ⟨hN, hN1⟩
  constructor
  · refine (cosh_eq_zero_iff_exists_int _).2 ⟨N, ?_⟩
    have hp : (((halfPoint m N : ℂ)) ^ m)⁻¹ = (N : ℂ) + 1 / 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, halfPoint_pow_inv hm N]
      push_cast
      rfl
    rw [Function.comp_apply, hN1, hp, Int.cast_natCast]
  · intro s hs hcosh
    obtain ⟨j, hj⟩ := (cosh_eq_zero_iff_exists_int _).1 hcosh
    refine hN ⟨s, hs⟩ j ?_
    rw [Function.comp_apply] at hj
    rw [hj, mul_div_cancel_left₀ _ hπ]

end Skips
