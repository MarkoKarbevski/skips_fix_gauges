import SkipsLean.Imports
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# Rolle's theorem on a curve

`Γ = {F = e}` is a regular curve in a space `E` of dimension `n + 1`, where `F : E → ℝ^n`, and `X`
is a vector field with `DF(p) X(p) = 0` that does not vanish on `Γ`. A function `h` crosses zero
transversally at the points `p` of a finite set `A` on one connected piece of `Γ`: `h(p) = 0` and
`Dh(p) X(p) = J(p)` with `|J(p)| > δ`. Then `|J| = δ` at `|A| - 1` points of `Γ` at least.

The proof follows the integral curve `γ` of the field `X / (1 + ‖X‖²)`, which is bounded, so that
`γ` exists for all times. Its image is open and closed in `Γ`, so it contains the connected piece,
and `γ` is injective or periodic. Let `γ(s)` and `γ(t)`, `s < t`, be two consecutive points of
`A`. If `J` has different signs there, it takes the values `δ` and `-δ` in between. If `J` is
positive at both, then `h ∘ γ` leaves zero upwards at `s` and comes to zero from below at `t`, so
it has a zero in between at which its derivative is at most zero; there `J ≤ 0`, and `J` takes the
value `δ` in between. If `J` is negative at both, exchange `h` and `-h`.
-/

namespace Skips

open Set Filter Topology

open scoped Manifold in
/-- An integral curve in a vector space is an integral curve in the sense of manifolds. -/
private theorem isM_iff_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E}
    {γ : ℝ → E} :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (M := E) γ V ↔ ∀ t, HasDerivAt γ (V (γ t)) t := by
  refine forall_congr' fun t => ?_
  exact hasMFDerivAt_iff_hasFDerivAt

open scoped Manifold in
/-- A `C¹` bounded field on a finite-dimensional space has integral curves for all times. -/
private theorem exists_curve_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} (hV : ContDiff ℝ 1 V) {M : ℝ} (hM : ∀ p, ‖V p‖ ≤ M)
    (x : E) : ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hv := (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := E) (V := V)).2 hV
  -- Picard–Lindelöf on the ball of radius `M` gives a curve on `[-1, 1]`
  have hloc : ∀ y : E, ∃ γ : ℝ → E, γ 0 = y ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (M := E) γ V (Ioo (-1) 1) := by
    intro y
    lift M to NNReal using hM0
    obtain ⟨K, hK⟩ := (hV.contDiffOn (s := Metric.closedBall y M)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
    have hPL : IsPicardLindelof (fun _ => V) (tmin := -1) (tmax := 1) ⟨0, by simp⟩ y M 0 M K :=
      IsPicardLindelof.of_time_independent (fun z _ => hM z) hK (by simp)
    obtain ⟨γ, h0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨γ, h0, fun t ht => ?_⟩
    have h1 := (hγ t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h1
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv one_pos hloc x
  exact ⟨γ, h0, isM_iff_cr.1 hγ⟩

open scoped Manifold in
/-- Two integral curves that meet at one time are equal. -/
private theorem curve_unique_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : ContDiff ℝ 1 V) {γ γ' : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (hγ' : ∀ t, HasDerivAt γ' (V (γ' t)) t) {t₀ : ℝ}
    (h : γ t₀ = γ' t₀) : γ = γ' :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (I := 𝓘(ℝ, E)) (M := E) (v := V)
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := E) (V := V)).2 hV)
    (isM_iff_cr.2 hγ) (isM_iff_cr.2 hγ') h

/-- A shift in time of an integral curve is an integral curve. -/
private theorem curve_shift_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E}
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (a : ℝ) (t : ℝ) :
    HasDerivAt (fun s => γ (s + a)) (V (γ (t + a))) t :=
  (hγ (t + a)).comp_add_const t a

/-- An integral curve that takes a value twice is periodic. -/
private theorem curve_periodic_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : ContDiff ℝ 1 V) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) {a b : ℝ} (h : γ a = γ b) :
    Function.Periodic γ (a - b) := by
  have h1 := curve_unique_cr hV (curve_shift_cr hγ (a - b)) hγ (t₀ := b) (by simpa using h)
  exact fun t => congrFun h1 t

/-- Near a point `γ t₀` of the regular curve `{F = e}`, the curve is covered by `γ`. -/
private theorem eventually_mem_range_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : Module.finrank ℝ E = n + 1) {F : E → Fin n → ℝ}
    (hF : ContDiff ℝ 1 F) {e : Fin n → ℝ} {γ : ℝ → E} {t₀ : ℝ} {v : E}
    (hreg : Function.Surjective (fderiv ℝ F (γ t₀))) (hv : fderiv ℝ F (γ t₀) v = 0) (hv0 : v ≠ 0)
    (hγ : HasStrictDerivAt γ v t₀) (hFγ : ∀ t, F (γ t) = e) :
    ∀ᶠ q in 𝓝 (γ t₀), F q = e → q ∈ range γ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- a linear functional that does not vanish on the velocity
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv0
  -- the map `(F, l)` has an invertible derivative
  let D : E →L[ℝ] (Fin n → ℝ) × ℝ := (fderiv ℝ F (γ t₀)).prod l
  have hsurj : Function.Surjective D := by
    rintro ⟨a, b⟩
    obtain ⟨w, hw⟩ := hreg a
    refine ⟨w + ((b - l w) / l v) • v, Prod.ext ?_ ?_⟩
    · change fderiv ℝ F (γ t₀) (w + ((b - l w) / l v) • v) = a
      rw [map_add, map_smul, hv, hw, smul_zero, add_zero]
    · change l (w + ((b - l w) / l v) • v) = b
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl]
      ring
  have hdim : Module.finrank ℝ E = Module.finrank ℝ ((Fin n → ℝ) × ℝ) := by
    rw [hE, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  have hinj : Function.Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) hdim).2 hsurj
  let D' : E ≃L[ℝ] (Fin n → ℝ) × ℝ :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt (fun q => (F q, l q)) (D' : E →L[ℝ] (Fin n → ℝ) × ℝ) (γ t₀) := by
    have h1 := (hF.contDiffAt.hasStrictFDerivAt_fderiv (x := γ t₀) one_ne_zero).prodMk
      l.hasStrictFDerivAt
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  -- so it is injective on a neighbourhood `U` of the point
  let Φ := hD.toOpenPartialHomeomorph (fun q => (F q, l q))
  have hU : Φ.source ∈ 𝓝 (γ t₀) := Φ.open_source.mem_nhds hD.mem_toOpenPartialHomeomorph_source
  have hinjU : InjOn (fun q => (F q, l q)) Φ.source := Φ.injOn
  -- the values of `l ∘ γ` at times with `γ t ∈ U` are a neighbourhood of `l (γ t₀)`
  have hlγ : HasStrictDerivAt (fun t => l (γ t)) (l v) t₀ :=
    l.hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hγ
  have hW : γ ⁻¹' Φ.source ∈ 𝓝 t₀ := hγ.hasDerivAt.continuousAt hU
  have himg : (fun t => l (γ t)) '' (γ ⁻¹' Φ.source) ∈ 𝓝 (l (γ t₀)) := by
    have h2 := image_mem_map (m := fun t => l (γ t)) hW
    rwa [hlγ.map_nhds_eq hl] at h2
  filter_upwards [hU, l.continuous.continuousAt himg] with q hq hlq hFq
  obtain ⟨t, ht, htq⟩ := hlq
  exact ⟨t, hinjU ht hq (Prod.ext ((hFγ t).trans hFq.symm) htq)⟩

/-- Between two zeros of `u` at which `|w| > δ` there is a time at which `|w| = δ`, if at every
zero of `u` the derivative of `u` is a positive multiple of `w`. -/
private theorem exists_abs_eq_cr {u w c : ℝ → ℝ} (hw : Continuous w) (hc : ∀ t, 0 < c t)
    {u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, u t = 0 → u' t = c t * w t)
    {δ s t : ℝ} (hδ : 0 < δ) (hst : s < t) (hs : u s = 0) (ht : u t = 0) (hws : δ < |w s|)
    (hwt : δ < |w t|) : ∃ r, s < r ∧ r < t ∧ |w r| = δ := by
  by_contra! hno
  -- `|w| > δ` on `[s, t]`
  have hgt : ∀ r ∈ Icc s t, δ < |w r| := by
    intro r hr
    by_contra! hle
    obtain ⟨r', hr', hr'δ⟩ := intermediate_value_Icc' hr.1 (hw.abs.continuousOn) ⟨hle, hws.le⟩
    have hsr : s ≠ r' := by
      rintro rfl
      exact hws.ne' hr'δ
    have hrt : r' ≠ t := by
      rintro rfl
      exact hwt.ne' hr'δ
    exact hno r' (lt_of_le_of_ne hr'.1 hsr) (lt_of_le_of_ne (hr'.2.trans hr.2) hrt) hr'δ
  -- the case `w > 0` on `[s, t]`
  have key : ∀ (u w u' : ℝ → ℝ), (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, u t = 0 → u' t = c t * w t) → u s = 0 → u t = 0 → (∀ r ∈ Icc s t, 0 < w r) →
      False := by
    intro u w u' hu hu' hs ht hpos
    have hd : ∀ r ∈ Icc s t, u r = 0 → 0 < u' r := fun r hr h0 => by
      rw [hu' r h0]
      exact mul_pos (hc r) (hpos r hr)
    -- `u ≥ 0` on `[s, t]`, since `u` leaves zero upwards
    have hnn : ∀ r ∈ Icc s t, -u r ≤ 0 := by
      refine image_le_of_deriv_right_lt_deriv_boundary (f := fun r => -u r) (f' := fun r => -u' r)
        (B := fun _ => 0) (B' := fun _ => 0)
        (fun r _ => (hu r).neg.continuousAt.continuousWithinAt)
        (fun r _ => (hu r).neg.hasDerivWithinAt) (by simp [hs])
        (fun r => hasDerivAt_const r 0) fun r hr h0 => ?_
      have := hd r (Ico_subset_Icc_self hr) (neg_eq_zero.1 h0)
      linarith
    -- but `u < 0` just before `t`
    have hdt := hd t (right_mem_Icc.2 hst.le) ht
    have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rwa [(hu t).deriv]) ht
    have hev : ∀ᶠ r in 𝓝[<] t, r ∈ Ioo s t := Ioo_mem_nhdsLT hst
    obtain ⟨r, hr, hsr⟩ := (hev.and (hsign.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.2 hr.2), sign_eq_neg_one_iff] at hsr
    linarith [hnn r (Ioo_subset_Icc_self hr)]
  -- `w` has a constant sign on `[s, t]`
  have hne : ∀ r ∈ Icc s t, w r ≠ 0 := fun r hr h0 => by
    have := hgt r hr
    rw [h0, abs_zero] at this
    linarith
  rcases (hne s (left_mem_Icc.2 hst.le)).lt_or_gt with h | h
  · refine key (fun r => -u r) (fun r => -w r) (fun r => -u' r) (fun r => (hu r).neg)
      (fun r h0 => ?_) (by simp [hs]) (by simp [ht]) fun r hr => ?_
    · rw [hu' r (neg_eq_zero.1 h0)]
      ring
    · by_contra! hle
      obtain ⟨r', hr', h0⟩ := intermediate_value_Icc hr.1 hw.continuousOn ⟨h.le, by linarith⟩
      exact hne r' ⟨hr'.1, hr'.2.trans hr.2⟩ h0
  · refine key u w u' hu hu' hs ht fun r hr => ?_
    by_contra! hle
    obtain ⟨r', hr', h0⟩ := intermediate_value_Icc' hr.1 hw.continuousOn ⟨hle, h.le⟩
    exact hne r' ⟨hr'.1, hr'.2.trans hr.2⟩ h0

/-- The field `X`, divided by a positive `C¹` function, is bounded. -/
private theorem exists_scale_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : E → E} (hX : ContDiff ℝ 1 X) :
    ∃ c : E → ℝ, ContDiff ℝ 1 c ∧ (∀ p, 0 < c p) ∧ ∃ M : ℝ, ∀ p, ‖c p • X p‖ ≤ M := by
  -- the inverse of the linear isomorphism onto the Euclidean space is bounded
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
    ((toEuclidean (E := E)).symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)
  have hL : ∀ v : E, L (toEuclidean v) = v := fun v => toEuclidean.symm_apply_apply v
  -- `N p` is the square of a Euclidean norm of `X p`
  let N : E → ℝ := fun p => ‖toEuclidean (X p)‖ ^ 2
  have hN : ContDiff ℝ 1 N := (toEuclidean.contDiff.comp hX).norm_sq ℝ
  have hN0 : ∀ p, 0 < 1 + N p := fun p => by positivity
  refine ⟨fun p => (1 + N p)⁻¹, (contDiff_const.add hN).inv fun p => (hN0 p).ne',
    fun p => inv_pos.2 (hN0 p), ‖L‖, fun p => ?_⟩
  -- `‖X p‖ ≤ K a ≤ K (1 + a²)` for the Euclidean norm `a` of `X p`
  have h1 := L.le_opNorm (toEuclidean (X p))
  rw [hL] at h1
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (hN0 p)).le, inv_mul_le_iff₀ (hN0 p), mul_comm]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  change _ ≤ 1 + ‖toEuclidean (X p)‖ ^ 2
  nlinarith [sq_nonneg (‖toEuclidean (X p)‖ - 1), norm_nonneg (toEuclidean (X p))]

/-- An integral curve with nonzero velocity at time `0` runs once through its image on an interval
of times: the whole line if it is injective, and one least period if not. -/
private theorem exists_injOn_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : ContDiff ℝ 1 V) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (h0 : V (γ 0) ≠ 0) :
    ∃ I : Set ℝ, I.OrdConnected ∧ InjOn γ I ∧ range γ ⊆ γ '' I := by
  by_cases hinj : Function.Injective γ
  · exact ⟨univ, ordConnected_univ, hinj.injOn, image_univ.ge⟩
  -- the periods form a subgroup `H` of `ℝ`, and `γ a = γ b` puts `a - b` in it
  let H : AddSubgroup ℝ :=
    { carrier := {T | Function.Periodic γ T}
      zero_mem' := fun t => by rw [add_zero]
      add_mem' := fun ha hb => ha.add_period hb
      neg_mem' := fun ha => ha.neg }
  have hH : ∀ {a b : ℝ}, γ a = γ b → a - b ∈ H := fun h => curve_periodic_cr hV hγ h
  have hbot : H ≠ ⊥ := by
    intro hbot
    refine hinj fun a b hab => ?_
    have h1 := hH hab
    rw [hbot, AddSubgroup.mem_bot] at h1
    exact sub_eq_zero.1 h1
  -- there is no small positive period, since the velocity at time `0` is not zero
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ T, 0 < T → T < ε → γ T ≠ γ 0 := by
    have h1 := (hγ 0).eventually_ne (c := γ 0) h0
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
    refine ⟨ε, hε, fun T hT hTε => h2 ?_ hT.ne'⟩
    rwa [Real.dist_eq, sub_zero, abs_of_pos hT]
  have hdisj : Disjoint (H : Set ℝ) (Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro T hT ⟨hT0, hTε⟩
    have h1 : Function.Periodic γ T := hT
    exact hεd T hT0 hTε (by simpa using h1 0)
  obtain ⟨T, ⟨hT, hT0⟩, hmin⟩ := AddSubgroup.exists_isLeast_pos hbot hε hdisj
  have hTp : Function.Periodic γ T := hT
  -- two times in `[0, T)` with the same value differ by a period smaller than `T`
  have hlt : ∀ a ∈ Ico 0 T, ∀ b ∈ Ico 0 T, a < b → γ a ≠ γ b := by
    intro a ha b hb hab h
    have h1 := hmin ⟨hH h.symm, sub_pos.2 hab⟩
    linarith [ha.1, hb.2]
  refine ⟨Ico 0 T, ordConnected_Ico, fun a ha b hb hab => ?_, ?_⟩
  · rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hlt a ha b hb h)
    · exact h
    · exact absurd hab.symm (hlt b hb a ha h)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨y, hy, hty⟩ := hTp.exists_mem_Ico₀ hT0 t
    exact ⟨y, hy, hty.symm⟩

/-- A connected set `C` in the regular curve `{F = e}` is covered by one integral curve. -/
private theorem subset_range_cr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : Module.finrank ℝ E = n + 1) {F : E → Fin n → ℝ}
    (hF : ContDiff ℝ 1 F) {e : Fin n → ℝ}
    (hreg : ∀ p, F p = e → Function.Surjective (fderiv ℝ F p)) {V : E → E} (hV : ContDiff ℝ 1 V)
    (hVF : ∀ p, fderiv ℝ F p (V p) = 0) (hV0 : ∀ p, F p = e → V p ≠ 0) {M : ℝ}
    (hM : ∀ p, ‖V p‖ ≤ M) {C : Set E} (hC : IsPreconnected C) (hCF : ∀ p ∈ C, F p = e) {p₀ : E}
    (hp₀ : p₀ ∈ C) : ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (V (γ t)) t) ∧ (∀ t, F (γ t) = e) ∧
      C ⊆ range γ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- `F` is constant along the integral curves
  have hFc : ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (V (γ t)) t) → ∀ s t, F (γ s) = F (γ t) := by
    intro γ hγ
    have hd : ∀ t, HasDerivAt (fun s => F (γ s)) 0 t := fun t => by
      have h1 := ((hF.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)
      exact h1.congr_deriv (hVF (γ t))
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) fun t => (hd t).deriv
  -- being on a common integral curve is an equivalence relation on `C` with open classes
  have hP : ∀ q ∈ C, ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (V (γ t)) t) ∧ p₀ ∈ range γ ∧
      q ∈ range γ := by
    intro q hq
    refine hC.induction₂ (fun x y => ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (V (γ t)) t) ∧
      x ∈ range γ ∧ y ∈ range γ) ?_ ?_ ?_ hp₀ hq
    · -- the curve through `x` covers `C` near `x`
      intro x hx
      obtain ⟨γ, h0, hγ⟩ := exists_curve_cr hV hM x
      have hxe := hCF x hx
      have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
      have hs : HasStrictDerivAt γ (V (γ 0)) 0 :=
        hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall hγ)
          (hV.continuous.comp hγc).continuousAt
      have h1 := eventually_mem_range_cr hE hF (e := e) (hreg _ (by rw [h0, hxe])) (hVF _)
        (hV0 _ (by rw [h0, hxe])) hs fun t => by rw [hFc γ hγ t 0, h0, hxe]
      rw [h0] at h1
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyC
      exact ⟨γ, hγ, ⟨0, h0⟩, hy (hCF y hyC)⟩
    · -- two curves through `y` differ by a shift in time
      rintro x y z - - - ⟨γ, hγ, hx, b, hb⟩ ⟨γ', hγ', ⟨b', hb'⟩, d, hd⟩
      have h1 : (fun s => γ (s + (b - b'))) = γ' :=
        curve_unique_cr hV (curve_shift_cr hγ (b - b')) hγ' (t₀ := b')
          (by simp only [add_sub_cancel]; rw [hb, hb'])
      exact ⟨γ, hγ, hx, d + (b - b'), (congrFun h1 d).trans hd⟩
    · rintro x y - - ⟨γ, hγ, hx, hy⟩
      exact ⟨γ, hγ, hy, hx⟩
  -- all these curves are shifts of the one that starts at `p₀`
  obtain ⟨γ, h0, hγ⟩ := exists_curve_cr hV hM p₀
  refine ⟨γ, hγ, fun t => by rw [hFc γ hγ t 0, h0, hCF p₀ hp₀], fun q hq => ?_⟩
  obtain ⟨γ', hγ', ⟨a, ha⟩, b, hb⟩ := hP q hq
  have h1 : (fun s => γ (s + (0 - a))) = γ' :=
    curve_unique_cr hV (curve_shift_cr hγ (0 - a)) hγ' (t₀ := a)
      (by simp only [add_sub_cancel]; rw [h0, ha])
  exact ⟨b + (0 - a), (congrFun h1 b).trans hb⟩

/-- A finite set of times has at most one element more than a set of times that meets every open
interval between two of its elements. -/
private theorem card_le_encard_cr {T : Finset ℝ} {S : Set ℝ}
    (h : ∀ s ∈ T, ∀ t ∈ T, s < t → ∃ r ∈ S, s < r ∧ r < t) : (T.card : ℕ∞) ≤ S.encard + 1 := by
  by_cases hS : S.Finite
  · rw [hS.encard_eq_coe_toFinset_card]
    have h1 : T.card ≤ hS.toFinset.card + 1 :=
      Finset.card_le_of_interleaved fun s hs t ht hst _ => by
        obtain ⟨r, hr, h2⟩ := h s hs t ht hst
        exact ⟨r, hS.mem_toFinset.2 hr, h2⟩
    exact_mod_cast h1
  · rw [Set.Infinite.encard_eq hS, top_add]
    exact le_top

/-- **Rolle's theorem on a curve.** -/
theorem card_le_encard_abs_eq_add_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : Module.finrank ℝ E = n + 1) {F : E → Fin n → ℝ}
    (hF : ContDiff ℝ 1 F) {e : Fin n → ℝ}
    (hreg : ∀ p, F p = e → Function.Surjective (fderiv ℝ F p)) {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXF : ∀ p, fderiv ℝ F p (X p) = 0) (hX0 : ∀ p, F p = e → X p ≠ 0) {h J : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hJ : Continuous J)
    (hJh : ∀ p, F p = e → h p = 0 → J p = fderiv ℝ h p (X p)) {C : Set E} (hC : IsPreconnected C)
    (hCF : ∀ p ∈ C, F p = e) (A : Finset E) (hAC : ∀ p ∈ A, p ∈ C) (hA : ∀ p ∈ A, h p = 0) {δ : ℝ}
    (hδ : 0 < δ) (hAJ : ∀ p ∈ A, δ < |J p|) :
    (A.card : ℕ∞) ≤ {p | F p = e ∧ |J p| = δ}.encard + 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  -- the bounded field `V = c X` with `c > 0`
  obtain ⟨c, hc, hc0, M, hM⟩ := exists_scale_cr hX
  have hV : ContDiff ℝ 1 fun p => c p • X p := hc.smul hX
  have hV0 : ∀ p, F p = e → c p • X p ≠ 0 := fun p hp => smul_ne_zero (hc0 p).ne' (hX0 p hp)
  -- one integral curve `γ` covers `C`, and it runs once through its image on an interval `I`
  obtain ⟨γ, hγ, hFγ, hCγ⟩ := subset_range_cr hE hF hreg hV
    (fun p => by rw [map_smul, hXF p, smul_zero]) hV0 hM hC hCF (hAC p₀ hp₀)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  obtain ⟨I, hI, hinj, hrange⟩ := exists_injOn_cr hV hγ (hV0 _ (hFγ 0))
  -- the times `T` in `I` at which `γ` is in `A`
  classical
  obtain ⟨T, hTI, rfl⟩ := Finset.subset_set_image_iff.1
    (show (A : Set E) ⊆ γ '' I from fun p hp => hrange (hCγ (hAC p hp)))
  -- between two of these times there is a time with `|J| = δ`
  have hbet : ∀ s ∈ T, ∀ t ∈ T, s < t →
      ∃ r ∈ I ∩ γ ⁻¹' {p | F p = e ∧ |J p| = δ}, s < r ∧ r < t := by
    intro s hs t ht hst
    have hs' := Finset.mem_image_of_mem γ hs
    have ht' := Finset.mem_image_of_mem γ ht
    obtain ⟨r, hsr, hrt, hr⟩ := exists_abs_eq_cr (u := fun t => h (γ t)) (w := fun t => J (γ t))
      (c := fun t => c (γ t)) (u' := fun t => fderiv ℝ h (γ t) (c (γ t) • X (γ t)))
      (hJ.comp hγc) (fun t => hc0 _)
      (fun t => ((hh.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t))
      (fun t h0 => by rw [map_smul, smul_eq_mul, hJh _ (hFγ t) h0]) hδ hst
      (hA _ hs') (hA _ ht') (hAJ _ hs') (hAJ _ ht')
    exact ⟨r, ⟨hI.out (hTI hs) (hTI ht) ⟨hsr.le, hrt.le⟩, hFγ r, hr⟩, hsr, hrt⟩
  -- count, using that `γ` is injective on `I`
  calc ((T.image γ).card : ℕ∞) ≤ T.card := by exact_mod_cast Finset.card_image_le
    _ ≤ (I ∩ γ ⁻¹' {p | F p = e ∧ |J p| = δ}).encard + 1 := card_le_encard_cr hbet
    _ = (γ '' (I ∩ γ ⁻¹' {p | F p = e ∧ |J p| = δ})).encard + 1 := by
        rw [(hinj.mono inter_subset_left).encard_image]
    _ ≤ {p | F p = e ∧ |J p| = δ}.encard + 1 := by
        gcongr
        rintro _ ⟨r, hr, rfl⟩
        exact hr.2

end Skips
