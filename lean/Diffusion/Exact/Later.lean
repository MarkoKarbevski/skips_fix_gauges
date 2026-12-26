import Diffusion.Exact.Ends
import Diffusion.Exact.FreeNumbers
import Diffusion.Exact.LaterLayers
import Diffusion.Exact.States

/-!
# Theorem 5: the later layers of the network

Paper, Appendix B.5, Step 1, for the network Qwen-Image-2.1 at good weights `θ` and a direction `η`
along which the limit of the derivative of the output vanishes for free numbers (`FreeFlat`), at
finitely many timesteps `t j`.

* `GainsMove`: "*one scaling of the gains for each plane, which the heads share*".
* `later_heads`: the attention layers after the first one move by symmetries of their heads only.
* `later_units`: "the direction at the MLP layers is a rescaling of `s'` and one of `g'`, together
  with rescalings of the hidden units".
* `firstFlat`: so the later layers add nothing, and the equation holds for the first layer alone.

For other files: `Rich.separatesPlanes` (the positions of a rich layout tell the rotation planes
apart), `exists_lnRow_mul_eq` (the small rows that a layer reads), `fderiv_qkScore_gains` (a score
does not move along one number for every plane).
-/

namespace Diffusion.Qwen21.Design

open Matrix
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B]

/-- **The gains of the block `b` move by one number for each rotation plane,** `γ_K' = α γ_K` and
`γ_Q' = -α γ_Q`. -/
def GainsMove (θ η : N.Wts) (b : Fin N.B) : Prop :=
  ∃ α : Fin N.p → ℝ, ∀ j c, η (.gK b (j, c)) = α j * θ (.gK b (j, c))
    ∧ η (.gQ b (j, c)) = -(α j * θ (.gQ b (j, c)))

/-- **The equation of the first layer:** without the later layers, the derivative of the output
along `η` vanishes at all target tokens, for all inputs at the timestep `t` and all attention
weights. -/
def FirstFlat (θ η : N.Wts) (Λ : Layout) (t : ℝ) : Prop :=
  ∀ (u : Tokens N Λ.n) (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) (r : Fin Λ.n), Λ.kind r = .target →
    (∀ r i, IsWeights (Λ.sees r) (π r i)) →
      outDir θ η t (state₁ θ Λ u t π r) (state₁Dir θ η Λ u t 1 π r) = 0

/-! ### The angles of a rich layout -/

omit [NeZero N.B] in
/-- **The positions of a rich layout tell the rotation planes apart:** the angles between its target
tokens `R.r a` and its text tokens `R.s i` separate the planes. -/
theorem _root_.Diffusion.Qwen21.Rich.separatesPlanes {Λ : Layout} (hN : N.InScope) (R : Rich Λ) :
    SeparatesPlanes (Set.range fun x : Fin 3 × Fin 2 =>
      angles N.axis N.freq (Λ.pos (R.s x.2) - Λ.pos (R.r x.1))) := by
  -- the same target token and the two text tokens: every plane is turned by its frequency
  have h1 : ∀ j, angles N.axis N.freq (Λ.pos (R.s 1) - Λ.pos (R.r 0)) j
      - angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r 0)) j = N.freq j := by
    intro j
    simp only [angles, Pi.sub_apply, R.pos_text]
    push_cast
    ring
  -- the same text token and two target tokens: only the planes of one axis are turned
  have h2 : ∀ k : Fin 3, k ≠ 0 → ∃ a : Fin 3, ∀ j, angles N.axis N.freq
      (Λ.pos (R.s 0) - Λ.pos (R.r 0)) j - angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r a)) j
        = if N.axis j = k then N.freq j else 0 := by
    intro k hk
    have h3 : ∀ a : Fin 3, Λ.pos (R.r a) = Λ.pos (R.r 0) + Pi.single k 1 → ∀ j,
        angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r 0)) j
          - angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r a)) j
          = if N.axis j = k then N.freq j else 0 := by
      intro a ha j
      simp only [angles, Pi.sub_apply, ha, Pi.add_apply, Pi.single_apply]
      split_ifs <;> push_cast <;> ring
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact ⟨1, h3 1 R.pos_height⟩
    · exact ⟨2, h3 2 R.pos_width⟩
  have hcos : ∀ j, Real.cos (N.freq j) ≠ 1 := fun j h => by
    have h4 := Real.injOn_cos ⟨(hN.freq_pos j).le, (hN.freq_lt j).le⟩
      ⟨le_rfl, Real.pi_pos.le⟩ (h.trans Real.cos_zero.symm)
    exact (hN.freq_pos j).ne' h4
  refine separatesPlanes_of_cos_ne (fun j => ?_) fun j j' hj => ?_
  · refine ⟨_, ⟨(0, 1), rfl⟩, _, ⟨(0, 0), rfl⟩, ?_⟩
    rw [h1]
    exact (Real.sin_pos_of_pos_of_lt_pi (hN.freq_pos j) (hN.freq_lt j)).ne'
  · by_cases hax : N.axis j = N.axis j'
    · -- two planes of one axis have different frequencies
      refine ⟨_, ⟨(0, 1), rfl⟩, _, ⟨(0, 0), rfl⟩, ?_⟩
      rw [h1, h1]
      exact fun h => hN.freq_ne j j' hj hax (Real.injOn_cos
        ⟨(hN.freq_pos j).le, (hN.freq_lt j).le⟩ ⟨(hN.freq_pos j').le, (hN.freq_lt j').le⟩ h)
    · -- one of two different axes is not the first one
      by_cases h0 : N.axis j = 0
      · obtain ⟨a, ha⟩ := h2 (N.axis j') fun h => hax (h0.trans h.symm)
        refine ⟨_, ⟨(0, 0), rfl⟩, _, ⟨(a, 0), rfl⟩, ?_⟩
        rw [ha, ha, ite_eq_right hax, ite_eq_left rfl, Real.cos_zero]
        exact (hcos j').symm
      · obtain ⟨a, ha⟩ := h2 (N.axis j) h0
        refine ⟨_, ⟨(0, 0), rfl⟩, _, ⟨(a, 0), rfl⟩, ?_⟩
        rw [ha, ha, ite_eq_left rfl, ite_eq_right fun h => hax h.symm, Real.cos_zero]
        exact hcos j

/-! ### Rows that a layer reads -/

section Rows

variable {d : Type*} [Fintype d]

/-- The rows `a` with `a·u = 0`. -/
private def orth (u : d → ℝ) : Submodule ℝ (d → ℝ) where
  carrier := {a | a ⬝ᵥ u = 0}
  add_mem' {a b} ha hb := by
    show (a + b) ⬝ᵥ u = 0
    rw [add_dotProduct, show a ⬝ᵥ u = 0 from ha, show b ⬝ᵥ u = 0 from hb, add_zero]
  zero_mem' := zero_dotProduct u
  smul_mem' c a ha := by
    show (c • a) ⬝ᵥ u = 0
    rw [smul_dotProduct, show a ⬝ᵥ u = 0 from ha, smul_zero]

/-- For two independent rows there is a row that is orthogonal to the first one only. -/
private theorem exists_orth_ne {u v : d → ℝ} (h : LinearIndependent ℝ ![u, v]) :
    ∃ b : d → ℝ, b ⬝ᵥ u = 0 ∧ b ⬝ᵥ v ≠ 0 := by
  have hu : u ≠ 0 := h.ne_zero 0
  have hu' : u ⬝ᵥ u ≠ 0 := fun h0 => hu (dotProduct_self_eq_zero.1 h0)
  -- the part of `v` that is orthogonal to `u`
  set b := v - (v ⬝ᵥ u / u ⬝ᵥ u) • u with hb
  have h1 : b ⬝ᵥ u = 0 := by
    rw [hb, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hu', sub_self]
  refine ⟨b, h1, fun h2 => ?_⟩
  have h3 : b ⬝ᵥ b = 0 := by
    conv_lhs => rw [hb]
    rw [dotProduct_comm, dotProduct_sub, dotProduct_smul, ← hb, h1, h2, smul_zero, sub_zero]
  have h4 := LinearIndependent.pair_iff.1 h (-(v ⬝ᵥ u / u ⬝ᵥ u)) 1 (by
    rw [one_smul, neg_smul, neg_add_eq_sub, ← hb, dotProduct_self_eq_zero.1 h3])
  exact one_ne_zero h4.2

/-- The rows orthogonal to one of two independent rows span everything. -/
private theorem orth_sup_orth {u v : d → ℝ} (h : LinearIndependent ℝ ![u, v]) :
    orth u ⊔ orth v = ⊤ := by
  obtain ⟨b, hb, hb'⟩ := exists_orth_ne h
  refine eq_top_iff.2 fun x _ => ?_
  refine Submodule.mem_sup.2 ⟨(x ⬝ᵥ v / b ⬝ᵥ v) • b, (orth u).smul_mem _ hb,
    x - (x ⬝ᵥ v / b ⬝ᵥ v) • b, ?_, by abel⟩
  show (x - (x ⬝ᵥ v / b ⬝ᵥ v) • b) ⬝ᵥ v = 0
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hb', sub_self]

/-- **The rows that a layer with the scale `s` reads** contain all small rows `a` with
`a·(1/s) = 0`. -/
theorem exists_lnRow_mul_eq [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {s : d → ℝ} (hs : ∀ i, s i ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a : d → ℝ, a ⬝ᵥ s⁻¹ = 0 → ‖a‖ < ρ → ∃ x : d → ℝ, lnRow ε x * s = a := by
  -- the rows `a` for which `a/s` is in the image of LayerNorm
  have hO : IsOpen {a : d → ℝ | (a * s⁻¹) ⬝ᵥ (a * s⁻¹) / (Fintype.card d : ℝ) < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hO 0 (by simp)
  refine ⟨ρ, hρ, fun a ha har => ?_⟩
  have h1 : (a * s⁻¹) ᵥ* centering d = a * s⁻¹ := by
    have h2 : (a * s⁻¹) ᵥ* (Matrix.of fun _ _ => 1 : Matrix d d ℝ) = 0 := by
      funext j
      show ∑ i, a i * s⁻¹ i * 1 = 0
      simp only [mul_one]
      exact ha
    rw [centering, vecMul_sub, vecMul_one, vecMul_smul, h2, smul_zero, sub_zero]
  obtain ⟨x, hx⟩ := exists_lnRow_eq hε h1 (h (by simpa using har))
  refine ⟨x, ?_⟩
  rw [hx, mul_assoc]
  funext i
  simp [hs i]

end Rows

/-! ### The derivative of a score at fixed rows -/

section Scores

variable {d h p : Type*} [Fintype d] [Fintype h] [Fintype p] [DecidableEq p]

/-- The derivative of a score in the weights is the derivative along a direction that keeps the
rows. -/
private theorem fderiv_qkScore_eq {ε : ℝ} (hε : 0 < ε) (R : Matrix h h ℝ) (w η : ScoreWts d h)
    (a b : d → ℝ) : fderiv ℝ (fun w => qkScore ε R w a b) w η
      = fderiv ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => qkScore ε R p.1 p.2.1 p.2.2)
        (w, a, b) (η, 0, 0) := by
  have h1 := ((contDiff_qkScore (d := d) (n := 1) hε R).differentiable one_ne_zero
    (w, a, b)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ScoreWts d h => (w, a, b))
      (ContinuousLinearMap.inl ℝ (ScoreWts d h) ((d → ℝ) × (d → ℝ))) w :=
    hasFDerivAt_prodMk_left w (a, b)
  exact congrArg (fun f => f η) (h1.comp w h2).fderiv

/-- The derivative of a score in the weights is analytic in the two rows. -/
private theorem contDiff_fderiv_qkScore {ε : ℝ} (hε : 0 < ε) (R : Matrix h h ℝ)
    (w η : ScoreWts d h) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → d → ℝ}
    (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b) :
    ContDiff ℝ ⊤ fun x => fderiv ℝ (fun w => qkScore ε R w (a x) (b x)) w η := by
  simp only [fderiv_qkScore_eq hε]
  exact (((contDiff_qkScore (d := d) hε R).fderiv_right (m := ⊤) le_top).comp
    (contDiff_const.prodMk (ha.prodMk hb))).clm_apply contDiff_const

/-- **One number for every rotation plane:** a score does not move along the direction
`γ_K' = α γ_K`, `γ_Q' = -α γ_Q` with one number `α` for each plane. -/
theorem fderiv_qkScore_gains {ε : ℝ} (hε : 0 < ε) (φ : p → ℝ) {w η : ScoreWts d (p × Fin 2)}
    (hQ : η.1.1 = 0) (hK : η.1.2 = 0) {α : p → ℝ} (hγK : ∀ x, η.2.2 x = α x.1 * w.2.2 x)
    (hγQ : ∀ x, η.2.1 x = -(α x.1 * w.2.1 x)) (a b : d → ℝ) :
    fderiv ℝ (fun w => qkScore ε (rotPlanes φ) w a b) w η = 0 := by
  have hline : HasDerivAt (fun s : ℝ => w + s • η) η 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add w).congr_deriv (one_smul ℝ η)
  have h0 : w + (0 : ℝ) • η = w := by rw [zero_smul, add_zero]
  have hline' : HasDerivAt (fun s : ℝ => (w + s • η, a, b)) (η, 0, 0) 0 :=
    hline.prodMk (hasDerivAt_const (0 : ℝ) (a, b))
  have h1 := ((contDiff_qkScore (d := d) (n := 1) hε (rotPlanes φ)).differentiable one_ne_zero
    (w, a, b)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline' (by rw [h0])
  -- along the line the score is `c₀ - s² c₁`
  set C : p × Fin 2 → p × Fin 2 → ℝ := fun y x => Skips.rmsRow ε (a ᵥ* w.1.1) x * w.2.1 x
    * rotPlanes φ x y * (Skips.rmsRow ε (b ᵥ* w.1.2) y * w.2.2 y) with hC
  have h2 : ∀ s : ℝ, qkScore ε (rotPlanes φ) (w + s • η) a b
      = (∑ y, ∑ x, C y x) - s ^ 2 * ∑ y, ∑ x, α y.1 ^ 2 * C y x := by
    intro s
    have e1 : (w + s • η).1.1 = w.1.1 := by
      show w.1.1 + s • η.1.1 = _
      rw [hQ, smul_zero, add_zero]
    have e2 : (w + s • η).1.2 = w.1.2 := by
      show w.1.2 + s • η.1.2 = _
      rw [hK, smul_zero, add_zero]
    have e3 : ∀ x, (w + s • η).2.1 x = w.2.1 x + s * η.2.1 x := fun x => rfl
    have e4 : ∀ x, (w + s • η).2.2 x = w.2.2 x + s * η.2.2 x := fun x => rfl
    rw [qkScore, e1, e2, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply, e3, e4, hγK, hγQ, hC]
    -- the rotation has no entries between different planes
    by_cases hxy : x.1 = y.1
    · rw [hxy]
      ring
    · have h3 : rotPlanes φ x y = 0 := by simp [rotPlanes, hxy]
      rw [h3]
      ring
  have h3 : HasDerivAt (fun s : ℝ => qkScore ε (rotPlanes φ) (w + s • η) a b) 0 0 := by
    simp only [h2]
    refine (((hasDerivAt_pow 2 (0 : ℝ)).mul_const _).const_sub _).congr_deriv ?_
    simp
  rw [fderiv_qkScore_eq hε]
  exact h1.unique h3

end Scores

omit [NeZero N.B] in
/-- The scores of a block for hidden states that do not move. -/
private theorem scoreDir_eq (hεq : 0 < N.εq) (θ η : N.Wts) (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    (v : Fin Λ.n → Fin N.d → ℝ) (r q : Fin Λ.n) : scoreDir θ η Λ b i v 0 r q
      = fderiv ℝ (fun w => qkScore N.εq (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r))) w
        (v r) (v q)) (scoreWts θ b i) (scoreWts η b i) / Real.sqrt (2 * N.p : ℕ) := by
  rw [fderiv_qkScore_eq hεq]
  rfl

/-! ### The part of the equation that belongs to the later layers -/

section Flat

/-- What the later layers add to the derivative of the hidden state of the token `r`, for the
numbers `w` of all layers. -/
private noncomputable def laterDir (θ η : N.Wts) (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ)
    (r : Fin Λ.n) (w : Numbers N Λ.n) : Fin N.d → ℝ :=
  (∑ b, if b = 0 then 0
      else attentionDir θ η Λ t 1 b (w.1 b r) (state₁ θ Λ u t (w.1 0)) r)
    + ∑ b, swigluDir θ η (time Λ t r) 1 b (w.2 b r) (state₁ θ Λ u t (w.1 0) r)

/-- **The difference of two instances of the equation** with the same weights of the first layer. -/
private theorem flat_sub (hN : N.InScope) {θ η : N.Wts} {Λ : Layout} {t : ℝ}
    (h : FreeFlat θ η Λ t) (u : Tokens N Λ.n) {π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ}
    {w w' : Numbers N Λ.n} (hw₀ : w.1 0 = π) (hw₀' : w'.1 0 = π)
    (hw : ∀ b r i, IsWeights (Λ.sees r) (w.1 b r i))
    (hw' : ∀ b r i, IsWeights (Λ.sees r) (w'.1 b r i)) {r : Fin Λ.n} (hr : Λ.kind r = .target) :
    NormFlat (Fintype.card (Fin N.d) * N.ε) (readout θ (scale θ 4 t)) 0
      (state₁ θ Λ u t π r ᵥ* centering (Fin N.d))
      ((laterDir θ η Λ u t r w - laterDir θ η Λ u t r w') ᵥ* centering (Fin N.d)) := by
  have hd : 0 < N.d := lt_of_lt_of_le (by norm_num) hN.le_d
  have h1 := (outDir_eq_zero_iff θ η t hN.ε_pos hd _ _).1 (h u w r hr hw)
  have h2 := (outDir_eq_zero_iff θ η t hN.ε_pos hd _ _).1 (h u w' r hr hw')
  rw [hw₀] at h1
  rw [hw₀'] at h2
  have e : ∀ x y z : Fin N.d → ℝ, x + y + z = x + (y + z) := fun x y z => add_assoc x y z
  rw [e] at h1 h2
  have h3 : laterDir θ η Λ u t r w = _ + _ := rfl
  have h4 : laterDir θ η Λ u t r w' = _ + _ := rfl
  rw [hw₀] at h3
  rw [hw₀'] at h4
  simp only [Pi.one_apply] at h1 h2
  rw [← h3] at h1
  rw [← h4] at h2
  rw [Fintype.card_fin]
  unfold NormFlat at h1 h2 ⊢
  rw [add_vecMul] at h1 h2
  simp only [dotProduct_add, add_vecMul] at h1 h2
  rw [vecMul_zero, add_zero, sub_vecMul, sub_vecMul, dotProduct_sub]
  rw [readout]
  linear_combination (norm := module) h1 - h2

/-- **The equation holds for all states,** if it holds for those in an open set. -/
private theorem normFlat_of_isOpen {E d o : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype d] [Fintype o] {c : ℝ} {D : Matrix d o ℝ} {y y' : E → d → ℝ} (hy : ContDiff ℝ ⊤ y)
    (hy' : ContDiff ℝ ⊤ y') {O : Set E} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ p ∈ O, NormFlat c D 0 (y p) (y' p)) (p : E) : NormFlat c D 0 (y p) (y' p) := by
  -- the difference of the two sides is analytic
  set G : E → o → ℝ := fun p => (y p ⬝ᵥ y p + c) • (y' p ᵥ* D) - (y p ⬝ᵥ y' p) • (y p ᵥ* D) with hG
  have hD : ∀ {z : E → d → ℝ}, ContDiff ℝ ⊤ z → ContDiff ℝ ⊤ fun p => z p ᵥ* D := fun hz =>
    contDiff_vecMul_of hz fun _ _ => contDiff_const
  have h1 : ContDiff ℝ ⊤ G := (((contDiff_dotProduct_of hy hy).add contDiff_const).smul
    (hD hy')).sub ((contDiff_dotProduct_of hy hy').smul (hD hy))
  obtain ⟨p₀, hp₀⟩ := hne
  have h2 := (contDiff_omega_iff_analyticOnNhd.1 h1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ p₀) (Filter.eventually_of_mem (hO.mem_nhds hp₀)
      fun p hp => by
        have h3 := h p hp
        rw [NormFlat, vecMul_zero, add_zero] at h3
        rw [hG]
        exact sub_eq_zero.2 h3)
  rw [NormFlat, vecMul_zero, add_zero]
  exact sub_eq_zero.1 (h2 (Set.mem_univ p))

end Flat

/-! ### The SwiGLU layers -/

section Units

omit [NeZero N.B] in
/-- A SwiGLU layer adds nothing, if all numbers of its gates are zero. -/
private theorem swigluDir_zero (θ η : N.Wts) (t m : ℝ) (b : Fin N.B) (h : Fin N.d → ℝ) :
    swigluDir θ η t m b 0 h = 0 := by
  simp only [swigluDir, unitsDir, units, Pi.zero_apply, zero_mul, add_zero, zero_smul,
    Finset.sum_const_zero]

omit [NeZero N.B] in
/-- **One hidden unit with the number `z`:** what the SwiGLU layer adds, in the form of
`unit_flat`. -/
private theorem swigluDir_single (θ η : N.Wts) (t : ℝ) (b : Fin N.B) (a : Fin N.hid) (z : ℝ)
    (h : Fin N.d → ℝ) {q q' e e' g' : Fin N.d → ℝ}
    (hq : q = (mGate θ b)ᵀ a * scale θ 2 t)
    (hq' : q' = (mGate θ b)ᵀ a * (φ θ t ᵥ* mM η 2) + (mGate η b)ᵀ a * scale θ 2 t)
    (he : e = (mValue θ b)ᵀ a * scale θ 2 t)
    (he' : e' = (mValue θ b)ᵀ a * (φ θ t ᵥ* mM η 2) + (mValue η b)ᵀ a * scale θ 2 t)
    (hg' : g' = fun j => (1 - Real.tanh (mod θ 3 t j) ^ 2) * (φ θ t ᵥ* mM η 3) j) :
    swigluDir θ η t 1 b (Pi.single a z) h
      = (z * (1 - z) * (lnRow N.ε h ⬝ᵥ q') * (lnRow N.ε h ⬝ᵥ q) * (lnRow N.ε h ⬝ᵥ e)
          + z * (lnRow N.ε h ⬝ᵥ q') * (lnRow N.ε h ⬝ᵥ e)
          + z * (lnRow N.ε h ⬝ᵥ q) * (lnRow N.ε h ⬝ᵥ e')) • (mOutput θ b a * gates θ 3 t)
        + (z * (lnRow N.ε h ⬝ᵥ q) * (lnRow N.ε h ⬝ᵥ e))
          • (mOutput θ b a * g' + mOutput η b a * gates θ 3 t) := by
  -- a row that is multiplied by a scale, and a column
  have hdot : ∀ x s c : Fin N.d → ℝ, (x * s) ⬝ᵥ c = x ⬝ᵥ (c * s) := fun x s c =>
    Finset.sum_congr rfl fun i _ => by
      simp only [Pi.mul_apply]
      ring
  rw [swigluDir, unitsDir, units, Fintype.sum_eq_single a fun j hj => by
      simp only [Pi.single_eq_of_ne hj, zero_mul, add_zero, zero_smul],
    Fintype.sum_eq_single a fun j hj => by
      simp only [Pi.single_eq_of_ne hj, zero_mul, zero_smul], ← hg']
  simp only [Pi.single_eq_same, gateArgDir, mlpRead, hdot, ← dotProduct_add, ← hq, ← hq', ← he,
    ← he']
  funext i
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Units

/-! ### The attention layers -/

section Heads

/-- The derivative of the matrix `W_{V,i} W_{O,i}` of a head. -/
private def headMatDir (θ η : N.Wts) (b : Fin N.B) (i : Fin N.H) : Matrix (Fin N.d) (Fin N.d) ℝ :=
  mWV η b i * mWO θ b i + mWV θ b i * mWO η b i

omit [NeZero N.B] in
/-- The derivative of what a head writes for a row that does not move. -/
private theorem headDir_eq (θ η : N.Wts) (b : Fin N.B) (i : Fin N.H) (v : Fin N.d → ℝ) :
    headDir θ η b i v 0 = v ᵥ* headMatDir θ η b i := by
  rw [headDir, headMatDir, zero_vecMul, zero_add, vecMul_add, vecMul_vecMul, vecMul_vecMul]

omit [NeZero N.B] in
/-- **The attention weights of two tokens:** in every head `i` the token `r` gives the weight `ω i`
to the token `q`, and `1 - ω i` to itself. -/
private theorem attentionDir_two (θ η : N.Wts) (Λ : Layout) (t : ℝ) (b : Fin N.B) {r q : Fin Λ.n}
    (hqr : q ≠ r) (ω : Fin N.H → ℝ) (h : Fin Λ.n → Fin N.d → ℝ) {v : Fin Λ.n → Fin N.d → ℝ}
    (hv : v = attRead θ Λ t h) {g : Fin N.d → ℝ} (hg : g = gates θ 1 (time Λ t r)) :
    attentionDir θ η Λ t 1 b (fun i => Pi.single q (ω i) + Pi.single r (1 - ω i)) h r
      = (∑ i, v r ᵥ* headMatDir θ η b i) * g
        + (∑ i, ω i • ((v q - v r) ᵥ* (headMatDir θ η b i * diagonal g))
          + ∑ i, (ω i * (1 - ω i) * (scoreDir θ η Λ b i v 0 r q - scoreDir θ η Λ b i v 0 r r))
            • ((v q - v r) ᵥ* headGate θ b i g)) := by
  have h1 : ∀ i, (Pi.single q (ω i) + Pi.single r (1 - ω i) : Fin Λ.n → ℝ) q = ω i := fun i => by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hqr, add_zero]
  have h2 : ∀ i, (Pi.single q (ω i) + Pi.single r (1 - ω i) : Fin Λ.n → ℝ) r = 1 - ω i :=
    fun i => by rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hqr.symm, zero_add]
  have h3 : ∀ i q', q' ≠ q ∧ q' ≠ r →
      (Pi.single q (ω i) + Pi.single r (1 - ω i) : Fin Λ.n → ℝ) q' = 0 := fun i q' hq' => by
    rw [Pi.add_apply, Pi.single_eq_of_ne hq'.1, Pi.single_eq_of_ne hq'.2, add_zero]
  have h4 : ∀ i, headOut θ b i = fun v => v ᵥ* (mWV θ b i * mWO θ b i) := fun i =>
    funext fun v => vecMul_vecMul _ _ _
  rw [attentionDir, headsDir, ← hv, ← hg]
  -- one head after another
  have key : ∀ i, (∑ q', ((Pi.single q (ω i) + Pi.single r (1 - ω i) : Fin Λ.n → ℝ) q'
        • headDir θ η b i (v q') ((0 : Fin Λ.n → Fin N.d → ℝ) q')
        + softmaxDir (Pi.single q (ω i) + Pi.single r (1 - ω i) : Fin Λ.n → ℝ)
          (fun q => (1 : ℝ) * scoreDir θ η Λ b i v 0 r q) q' • headOut θ b i (v q')))
      = v r ᵥ* headMatDir θ η b i + (ω i • ((v q - v r) ᵥ* headMatDir θ η b i)
        + (ω i * (1 - ω i) * (scoreDir θ η Λ b i v 0 r q - scoreDir θ η Λ b i v 0 r r))
          • ((v q - v r) ᵥ* (mWV θ b i * mWO θ b i))) := by
    intro i
    rw [Fintype.sum_eq_add q r hqr fun q' hq' => by
        rw [softmaxDir, h3 i q' hq', zero_mul, zero_smul, zero_smul, add_zero],
      softmaxDir, softmaxDir, Fintype.sum_eq_add q r hqr fun q' hq' => by
        rw [h3 i q' hq', zero_mul], h1, h2, h4]
    simp only [Pi.zero_apply, headDir_eq, sub_vecMul]
    module
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, add_mul,
    Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  simp only [headGate, ← vecMul_vecMul, vecMul_diagonal_eq_mul, smul_mul_assoc]

/-- **The equation for one head** of a later attention layer, for a target token `r` that attends to
a token `q` and to itself: the conclusions of `heads_flat`. The states of the two tokens fill an
open set. -/
private theorem head_at (hN : N.InScope) {θ η : N.Wts} {Λ : Layout} {t : ℝ}
    (h : FreeFlat θ η Λ t) {b : Fin N.B} (hb : b ≠ 0) {r q : Fin Λ.n} (hr : Λ.kind r = .target)
    (hqr : q ≠ r) (hrq : Λ.sees r q) (hrr : Λ.sees r r)
    (hO : ∃ O : Set ((Fin N.d → ℝ) × (Fin N.d → ℝ)), IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O,
      ∃ (u : Tokens N Λ.n) (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ),
        (∀ r i, IsWeights (Λ.sees r) (π r i)) ∧ state₁ θ Λ u t π r = p.1
          ∧ state₁ θ Λ u t π q = p.2)
    {s₂ : Fin N.d → ℝ} (hs₂ : s₂ = scale θ 0 (time Λ t q))
    (hC : ∀ i, centering (Fin N.d) * diagonal s₂ * headGate θ b i (gates θ 1 t)
      * readout θ (scale θ 4 t) ≠ 0) (i : Fin N.H) :
    centering (Fin N.d) * diagonal s₂ * (headMatDir θ η b i * diagonal (gates θ 1 t))
        * centering (Fin N.d) = 0
      ∧ ∀ x y : Fin N.d → ℝ,
        fderiv ℝ (fun w => qkScore N.εq (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r))) w
          (lnRow N.ε x * scale θ 0 t) (lnRow N.ε y * s₂)) (scoreWts θ b i) (scoreWts η b i)
        = fderiv ℝ (fun w => qkScore N.εq (rotPlanes (angles N.axis N.freq 0)) w
          (lnRow N.ε x * scale θ 0 t) (lnRow N.ε x * scale θ 0 t)) (scoreWts θ b i)
            (scoreWts η b i) := by
  classical
  obtain ⟨O, hO, hne, hOs⟩ := hO
  have : Nonempty (Fin N.d) := ⟨⟨0, lt_of_lt_of_le (by norm_num) hN.le_d⟩⟩
  have ht : time Λ t r = t := ite_eq_left hr
  -- the difference of the derivatives of the two scores
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin N.H → (Fin N.d → ℝ) → (Fin N.d → ℝ) → ℝ, κ = fun i x y =>
      fderiv ℝ (fun w => qkScore N.εq (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r))) w
          (lnRow N.ε x * scale θ 0 t) (lnRow N.ε y * s₂)) (scoreWts θ b i) (scoreWts η b i)
          / Real.sqrt (2 * N.p : ℕ)
        - fderiv ℝ (fun w => qkScore N.εq (rotPlanes (angles N.axis N.freq 0)) w
          (lnRow N.ε x * scale θ 0 t) (lnRow N.ε x * scale θ 0 t)) (scoreWts θ b i)
            (scoreWts η b i) / Real.sqrt (2 * N.p : ℕ) := ⟨_, rfl⟩
  have hx : ContDiff ℝ ⊤ fun p : (Fin N.d → ℝ) × (Fin N.d → ℝ) => lnRow N.ε p.1 * scale θ 0 t :=
    (contDiff_lnRow_of hN.ε_pos contDiff_fst).mul contDiff_const
  have hy : ContDiff ℝ ⊤ fun p : (Fin N.d → ℝ) × (Fin N.d → ℝ) => lnRow N.ε p.2 * s₂ :=
    (contDiff_lnRow_of hN.ε_pos contDiff_snd).mul contDiff_const
  have hκc : ∀ i, ContDiff ℝ ⊤ fun p : (Fin N.d → ℝ) × (Fin N.d → ℝ) => κ i p.1 p.2 := fun i => by
    rw [hκ]
    exact ((contDiff_fderiv_qkScore hN.εq_pos _ _ _ hx hy).div_const _).sub
      ((contDiff_fderiv_qkScore hN.εq_pos _ _ _ hx hx).div_const _)
  have hvec : ∀ M : Matrix (Fin N.d) (Fin N.d) ℝ, ContDiff ℝ ⊤
      fun p : (Fin N.d → ℝ) × (Fin N.d → ℝ) =>
        (lnRow N.ε p.2 * s₂ - lnRow N.ε p.1 * scale θ 0 t) ᵥ* M := fun M =>
    contDiff_vecMul_of (hy.sub hx) fun _ _ => contDiff_const
  have hD0 : readout θ (scale θ 4 t) ≠ 0 := fun h0 => hC i (by rw [h0, Matrix.mul_zero])
  have h1 := heads_flat hN.ε_pos (D := readout θ (scale θ 4 t))
    (by rw [readout, ← Matrix.mul_assoc, ← Matrix.mul_assoc, centering_mul_centering])
    (C := fun i => headGate θ b i (gates θ 1 t))
    (C' := fun i => headMatDir θ η b i * diagonal (gates θ 1 t)) (s := scale θ 0 t) (s₂ := s₂)
    (κ := κ) (fun i => (hκc i).continuous) (fun x y ω => ?_) hD0 hC i
  · refine ⟨h1.1, fun x y => ?_⟩
    have h2 := h1.2 x y
    have h3 : Real.sqrt (2 * N.p : ℕ) ≠ 0 := (Real.sqrt_pos.2 (by
      have := hN.p_pos
      exact_mod_cast Nat.mul_pos two_pos this)).ne'
    simp only [hκ] at h2
    exact (div_left_inj₀ h3).1 (sub_eq_zero.1 h2)
  · -- it is enough to look at the states in an open set
    refine normFlat_of_isOpen (y := fun p : (Fin N.d → ℝ) × (Fin N.d → ℝ) =>
        p.1 ᵥ* centering (Fin N.d))
      (y' := fun p => (∑ i, ω i • ((lnRow N.ε p.2 * s₂ - lnRow N.ε p.1 * scale θ 0 t)
          ᵥ* (headMatDir θ η b i * diagonal (gates θ 1 t)))
        + ∑ i, (ω i * (1 - ω i) * κ i p.1 p.2)
          • ((lnRow N.ε p.2 * s₂ - lnRow N.ε p.1 * scale θ 0 t) ᵥ* headGate θ b i (gates θ 1 t)))
        ᵥ* centering (Fin N.d))
      (contDiff_vecMul_of contDiff_fst fun _ _ => contDiff_const)
      (contDiff_vecMul_of (ContDiff.add (ContDiff.sum fun i _ => ?_) (ContDiff.sum fun i _ => ?_))
        fun _ _ => contDiff_const) hO hne (fun p hp => ?_) (x, y)
    · exact ContDiff.smul (f := fun _ => ω i) contDiff_const (hvec _)
    · exact ContDiff.smul (f := fun p => ω i * (1 - ω i) * κ i p.1 p.2)
        (contDiff_const.mul (hκc i)) (hvec _)
    obtain ⟨u, π, hπ, hp₁, hp₂⟩ := hOs p hp
    -- compare the weights `ω` with the weights `0`
    obtain ⟨w, hw⟩ : ∃ w : (Fin N.H → ℝ) → Numbers N Λ.n, w = fun ω =>
        (Function.update (fun _ => π) b (Function.update π r fun i =>
          Pi.single q (ω i) + Pi.single r (1 - ω i)), 0) := ⟨_, rfl⟩
    have hw₂ : ∀ ω b', b' ≠ b → (w ω).1 b' = π := fun ω b' hb' => by
      rw [hw]
      show Function.update (fun _ => π) b _ b' = π
      rw [Function.update_of_ne hb']
    have hw₀ : ∀ ω, (w ω).1 0 = π := fun ω => hw₂ ω 0 hb.symm
    have hw₁ : ∀ ω b' r i, IsWeights (Λ.sees r) ((w ω).1 b' r i) := by
      intro ω b' r' i'
      rcases eq_or_ne b' b with rfl | hb'
      · rw [hw]
        show IsWeights _ (Function.update (fun _ => π) b' _ b' r' i')
        rw [Function.update_self]
        refine isWeights_update hπ r (fun i => ⟨fun q' hq' => ?_, fun _ => ?_⟩) r' i'
        · rw [Pi.add_apply, Pi.single_eq_of_ne fun e => hq' (by rwa [e]),
            Pi.single_eq_of_ne fun e => hq' (by rwa [e]), add_zero]
        · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
            Finset.mem_univ, ite_true]
          ring
      · rw [hw₂ ω b' hb']
        exact hπ r' i'
    have h2 := flat_sub hN h u (hw₀ ω) (hw₀ 0) (hw₁ ω) (hw₁ 0) hr
    -- only the layer `b` contributes to the difference
    obtain ⟨v, hv⟩ : ∃ v, v = attRead θ Λ t (state₁ θ Λ u t π) := ⟨_, rfl⟩
    have hvr : v r = lnRow N.ε p.1 * scale θ 0 t := by rw [hv, attRead, hp₁, ht]
    have hvq : v q = lnRow N.ε p.2 * s₂ := by rw [hv, attRead, hp₂, hs₂]
    have hsc : ∀ i, scoreDir θ η Λ b i v 0 r q - scoreDir θ η Λ b i v 0 r r = κ i p.1 p.2 :=
      fun i => by rw [scoreDir_eq hN.εq_pos, scoreDir_eq hN.εq_pos, hvr, hvq, sub_self, hκ]
    have h4 : ∀ ω, laterDir θ η Λ u t r (w ω) = laterDir θ η Λ u t r (fun _ => π, 0)
        - attentionDir θ η Λ t 1 b (π r) (state₁ θ Λ u t π) r
        + attentionDir θ η Λ t 1 b (fun i => Pi.single q (ω i) + Pi.single r (1 - ω i))
          (state₁ θ Λ u t π) r := by
      intro ω
      have h5 : ∀ b', (if b' = 0 then 0 else attentionDir θ η Λ t 1 b' ((w ω).1 b' r)
            (state₁ θ Λ u t ((w ω).1 0)) r)
          = (if b' = 0 then 0 else attentionDir θ η Λ t 1 b' (π r) (state₁ θ Λ u t π) r)
            + if b' = b then attentionDir θ η Λ t 1 b (fun i => Pi.single q (ω i)
                + Pi.single r (1 - ω i)) (state₁ θ Λ u t π) r
              - attentionDir θ η Λ t 1 b (π r) (state₁ θ Λ u t π) r else 0 := by
        intro b'
        rw [hw₀]
        rcases eq_or_ne b' b with rfl | hb'
        · have h6 : (w ω).1 b' r = fun i => Pi.single q (ω i) + Pi.single r (1 - ω i) := by
            rw [hw]
            show Function.update (fun _ => π) b' _ b' r = _
            rw [Function.update_self, Function.update_self]
          rw [ite_eq_right hb, ite_eq_right hb, ite_eq_left rfl, h6, add_sub_cancel]
        · rw [ite_eq_right hb', add_zero, hw₂ ω b' hb']
      have h7 : (w ω).2 = 0 := by rw [hw]
      rw [laterDir, laterDir, Finset.sum_congr rfl fun b' _ => h5 b', Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b), hw₀, h7]
      abel
    have h8 := fun ω => attentionDir_two θ η Λ t b hqr ω (state₁ θ Λ u t π) hv
      (congrArg (gates θ 1) ht.symm)
    simp only [hsc, hvr, hvq] at h8
    rw [h4, h4, add_sub_add_left_eq_sub, h8, h8, add_sub_add_left_eq_sub, hp₁] at h2
    simpa only [Pi.zero_apply, zero_smul, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
      using h2

end Heads

/-! ### The later layers -/

variable {θ η : N.Wts} {Λ : Layout} {T : Type*} [Nontrivial T] {t : T → ℝ}

omit [NeZero N.B] in
/-- **The scores of a later layer:** if the score for another token always moves as the score for
the token itself, neither moves, at all rows that are orthogonal to `1/s` and to `1/s₂`. -/
private theorem score_at (hN : N.InScope) {θ η : N.Wts} {b : Fin N.B} {i : Fin N.H}
    {s s₂ : Fin N.d → ℝ} (hs : ∀ i, s i ≠ 0) (hs₂ : ∀ i, s₂ i ≠ 0) {φ φ₀ : Fin N.p → ℝ}
    (h : ∀ x y : Fin N.d → ℝ,
      fderiv ℝ (fun w => qkScore N.εq (rotPlanes φ) w (lnRow N.ε x * s) (lnRow N.ε y * s₂))
          (scoreWts θ b i) (scoreWts η b i)
        = fderiv ℝ (fun w => qkScore N.εq (rotPlanes φ₀) w (lnRow N.ε x * s) (lnRow N.ε x * s))
          (scoreWts θ b i) (scoreWts η b i)) :
    ∀ a ∈ orth s⁻¹, ∀ b' ∈ orth s₂⁻¹, fderiv ℝ (fun w => qkScore N.εq (rotPlanes φ) w a b')
      (scoreWts θ b i) (scoreWts η b i) = 0 := by
  obtain ⟨ρ, hρ, h₁⟩ := exists_lnRow_mul_eq hN.ε_pos hs
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_lnRow_mul_eq hN.ε_pos hs₂
  refine (scores_of_self hN.εq_pos (rotPlanes φ) (rotPlanes φ₀) _ _ (orth s⁻¹) (orth s₂⁻¹) hρ
    (O := {b' | ‖(b' : Fin N.d → ℝ)‖ < ρ₂})
    (isOpen_lt (continuous_subtype_val.norm) continuous_const) ⟨0, by simpa using hρ₂⟩
    fun a ha har b' hb' => ?_).1
  obtain ⟨x, rfl⟩ := h₁ a ha har
  obtain ⟨y, hy⟩ := h₂ b' b'.2 hb'
  rw [← hy]
  exact h x y

/-- **The later attention layers** move by a symmetry of every head and by one number for every
rotation plane. -/
theorem later_heads (hN : N.InScope) (R : Rich Λ) (good : Good θ t)
    (h : ∀ j, FreeFlat θ η Λ (t j)) (b : Fin N.B) (hb : b ≠ 0) :
    (∀ i, mWQ η b i = 0 ∧ mWK η b i = 0 ∧ ∃ X : Matrix N.Head N.Head ℝ,
      mWV η b i = mWV θ b i * X ∧ mWO η b i = -(X * mWO θ b i)) ∧ GainsMove θ η b := by
  -- a target token and a text token
  have htext := fun (j : T) (a : Fin 3) (i' : Fin 2) (i : Fin N.H) =>
    head_at hN (h j) hb (R.target a) (R.ne.2.1 a i').symm (R.sees_text a i') (R.sees_target a a)
      (exists_open_text_state hN R good j a i') (s₂ := scale θ 0 0)
      (by rw [time, R.text, ite_eq_right (by decide)]) (fun i => good.head_visible b i j none) i
  -- two target tokens
  have htarget := fun (j : T) (a a' : Fin 3) (ha : a ≠ a') (i : Fin N.H) =>
    head_at hN (h j) hb (R.target a) (R.ne.2.2 a a' ha).symm (R.sees_target a a')
      (R.sees_target a a) (exists_open_target_states hN R good j ha) (s₂ := scale θ 0 (t j))
      (by rw [time, R.target, ite_eq_left rfl]) (fun i => good.head_visible b i j (some j)) i
  obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne T
  have hs₀ := good.mod_ne 0 none
  have hs := fun j => good.mod_ne 0 (some j)
  -- the scores
  have hscore : ∀ i, mWQ η b i = 0 ∧ mWK η b i = 0 ∧ GainsMove θ η b := by
    intro i
    refine scores hN.εq_pos (S := Set.range fun j => orth (scale θ 0 (t j))⁻¹) ?_
      (orth (scale θ 0 0)⁻¹) (R.separatesPlanes hN) (scoreWts θ b i) (scoreWts η b i) ?_
      (.inr ⟨⟨(scale θ 0 0)⁻¹, ?_, fun _ => Iff.rfl⟩,
        angles N.axis N.freq (Λ.pos (R.r 1) - Λ.pos (R.r 0)), ?_⟩) (good.WQ_rank b i)
      (good.WK_onto b i) (good.gQ_ne b) (good.gK_ne b) (good.gK_sq b) ?_
    · -- two hyperplanes span everything
      refine top_unique ((orth_sup_orth (good.inv_scale (some j₁) (some j₂)
        fun e => hj (Option.some.inj e))).symm.le.trans (sup_le ?_ ?_))
      · exact le_sSup ⟨j₁, rfl⟩
      · exact le_sSup ⟨j₂, rfl⟩
    · -- the scores for the text tokens
      rintro _ ⟨j, rfl⟩ a ha b' hb' _ ⟨⟨a₀, i'⟩, rfl⟩
      exact score_at hN (hs j) hs₀ (htext j a₀ i' i).2 a ha b' hb'
    · exact (good.inv_scale none (some j₁) (by simp)).ne_zero 0
    · -- the scores for another target token
      rintro _ ⟨j, rfl⟩ a ha
      obtain ⟨b', hb', hb₀⟩ := exists_orth_ne (good.inv_scale (some j) none (by simp))
      exact ⟨b', hb₀, fun y => score_at hN (hs j) (hs j) (htarget j 0 1 (by decide) i).2 a ha _
        ((orth _).smul_mem y hb')⟩
    · -- the queries take all values
      intro ξ hξ
      funext x
      obtain ⟨y, hy, hyx⟩ := good.WQ_onto b i j₁ (Pi.single x 1)
      have h1 := hξ _ ⟨j₁, rfl⟩ y hy
      rw [show y ᵥ* (scoreWts θ b i).1.1 = Pi.single x 1 from hyx,
        Fintype.sum_eq_single x fun x' hx' => by
          rw [Pi.single_eq_of_ne hx', zero_pow two_ne_zero, mul_zero],
        Pi.single_eq_same, one_pow, mul_one] at h1
      exact h1
  refine ⟨fun i => ⟨(hscore i).1, (hscore i).2.1, ?_⟩,
    (hscore ⟨0, lt_of_lt_of_le two_pos hN.two_le_H⟩).2.2⟩
  -- the matrix `W_V W_O` does not move
  have h1 : headMatDir θ η b i = 0 := eq_zero_of_heads hs₀ (hs j₁) (hs j₂)
    (good.mod_ne 1 (some j₁)) (good.mod_ne 1 (some j₂)) (good.inv_scale (some j₁) none (by simp))
    (good.inv_scale (some j₂) none (by simp)) (good.inv_gate j₁ j₂ hj)
    (htarget j₁ 0 1 (by decide) i).1 (htext j₁ 0 0 i).1 (htarget j₂ 0 1 (by decide) i).1
    (htext j₂ 0 0 i).1
  obtain ⟨X, hX, hX'⟩ := exists_head_symmetry (l := 0) (κ := 0) (good.WV_inj b i)
    (good.WO_surj b i) (WV' := mWV η b i) (WO' := mWO η b i) (h1.trans (by simp))
  have h0 : diagonal (0 : Fin N.d → ℝ) = 0 := diagonal_zero
  refine ⟨X, ?_, ?_⟩
  · rw [hX, h0, Matrix.zero_mul, sub_zero]
  · rw [hX', h0, Matrix.mul_zero, sub_zero]

omit [Nontrivial T] in
/-- **The equation for one hidden unit** at one timestep, for all hidden states of a target token:
the conclusions of `unit_flat`. -/
private theorem unit_at (hN : N.InScope) (R : Rich Λ) (good : Good θ t) {j : T}
    (h : FreeFlat θ η Λ (t j)) (b : Fin N.B) (a : Fin N.hid) :
    centering (Fin N.d) *ᵥ ((mGate θ b)ᵀ a * (φ θ (t j) ᵥ* mM η 2)
        + (mGate η b)ᵀ a * scale θ 2 (t j)) = 0
      ∧ ∃ μ : ℝ, centering (Fin N.d) *ᵥ ((mValue θ b)ᵀ a * (φ θ (t j) ᵥ* mM η 2)
          + (mValue η b)ᵀ a * scale θ 2 (t j))
          = μ • (centering (Fin N.d) *ᵥ ((mValue θ b)ᵀ a * scale θ 2 (t j)))
        ∧ (mOutput θ b a * (fun i => (1 - Real.tanh (mod θ 3 (t j) i) ^ 2)
              * (φ θ (t j) ᵥ* mM η 3) i) + mOutput η b a * gates θ 3 (t j)) ᵥ* centering (Fin N.d)
          = -μ • ((mOutput θ b a * gates θ 3 (t j)) ᵥ* centering (Fin N.d)) := by
  classical
  have : Nonempty (Fin N.d) := ⟨⟨0, lt_of_lt_of_le (by norm_num) hN.le_d⟩⟩
  have ht : time Λ (t j) (R.r 0) = t j := ite_eq_left (R.target 0)
  -- names for the columns and rows of the unit
  obtain ⟨q, hq⟩ : ∃ q, q = (mGate θ b)ᵀ a * scale θ 2 (t j) := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = (mGate θ b)ᵀ a * (φ θ (t j) ᵥ* mM η 2)
    + (mGate η b)ᵀ a * scale θ 2 (t j) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (mValue θ b)ᵀ a * scale θ 2 (t j) := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = (mValue θ b)ᵀ a * (φ θ (t j) ᵥ* mM η 2)
    + (mValue η b)ᵀ a * scale θ 2 (t j) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = fun i => (1 - Real.tanh (mod θ 3 (t j) i) ^ 2)
    * (φ θ (t j) ᵥ* mM η 3) i := ⟨_, rfl⟩
  have hsw := fun z x => swigluDir_single θ η (t j) b a z x hq hq' he he' hg'
  have hqn := good.gate_ne b j a
  have hen := good.value_ne b j a
  rw [show (mGate θ b)ᵀ a * modsAt θ t 2 (some j) = q from hq.symm] at hqn
  rw [show (mValue θ b)ᵀ a * modsAt θ t 2 (some j) = e from he.symm] at hen
  rw [← hq', ← he', ← he, ← hg']
  generalize mOutput θ b a * g' + mOutput η b a * gates θ 3 (t j) = α' at hsw ⊢
  have hα := good.output_ne b j a
  rw [show mOutput θ b a * modsAt θ t 3 (some j) = mOutput θ b a * gates θ 3 (t j) from rfl] at hα
  generalize mOutput θ b a * gates θ 3 (t j) = α at hsw hα ⊢
  refine unit_flat hN.ε_pos (D := readout θ (scale θ 4 (t j)))
    (by rw [readout, ← Matrix.mul_assoc, ← Matrix.mul_assoc, centering_mul_centering])
    (fun x z => ?_) hqn hen hα
  rw [← hsw z x]
  -- it is enough to look at the states in an open set
  obtain ⟨O, hO, hne, hOs⟩ := exists_open_text_state hN R good j 0 0
  refine normFlat_of_isOpen (E := (Fin N.d → ℝ) × (Fin N.d → ℝ))
    (y := fun p => p.1 ᵥ* centering (Fin N.d))
    (y' := fun p => swigluDir θ η (t j) 1 b (Pi.single a z) p.1 ᵥ* centering (Fin N.d))
    (contDiff_vecMul_of contDiff_fst fun _ _ => contDiff_const)
    (contDiff_vecMul_of ?_ fun _ _ => contDiff_const) hO hne (fun p hp => ?_) (x, 0)
  · -- the contribution of the unit is analytic in the state
    have h1 : ∀ v : Fin N.d → ℝ, ContDiff ℝ ⊤ fun p : (Fin N.d → ℝ) × (Fin N.d → ℝ) =>
        lnRow N.ε p.1 ⬝ᵥ v := fun v =>
      contDiff_dotProduct_of (contDiff_lnRow_of hN.ε_pos contDiff_fst) contDiff_const
    simp only [hsw]
    exact ((((((contDiff_const.mul (h1 _)).mul (h1 _)).mul (h1 _)).add
      ((contDiff_const.mul (h1 _)).mul (h1 _))).add ((contDiff_const.mul (h1 _)).mul (h1 _))).smul
        contDiff_const).add (((contDiff_const.mul (h1 _)).mul (h1 _)).smul contDiff_const)
  · -- compare the number `z` for this unit with the number `0`
    obtain ⟨u, π, hπ, h1, -⟩ := hOs p hp
    have h2 := flat_sub hN h u (w := (fun _ => π, Pi.single b fun _ => Pi.single a z))
      (w' := (fun _ => π, 0)) rfl rfl (fun _ => hπ) (fun _ => hπ) (R.target 0)
    have h3 : laterDir θ η Λ u (t j) (R.r 0) (fun _ => π, Pi.single b fun _ => Pi.single a z)
        - laterDir θ η Λ u (t j) (R.r 0) (fun _ => π, 0)
        = swigluDir θ η (t j) 1 b (Pi.single a z) p.1 := by
      rw [laterDir, laterDir, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      dsimp only
      rw [h1, ht, Fintype.sum_eq_single b fun b' hb' => by
        rw [Pi.single_eq_of_ne hb']
        exact sub_self _, Pi.single_eq_same]
      exact (congrArg _ (swigluDir_zero θ η (t j) 1 b p.1)).trans (sub_zero _)
    rw [h3, h1] at h2
    exact h2

/-- **The SwiGLU layers** move by one rescaling `l` of the scale `s'`, one rescaling `κ` of the gate
`g'`, and one rescaling of every hidden unit. -/
theorem later_units (hN : N.InScope) (R : Rich Λ) (good : Good θ t)
    (h : ∀ j, FreeFlat θ η Λ (t j)) :
    ∃ l κ : Fin N.d → ℝ, (∀ j, φ θ (t j) ᵥ* mM η 2 = l * scale θ 2 (t j))
      ∧ (∀ j i, (1 - Real.tanh (mod θ 3 (t j) i) ^ 2) * (φ θ (t j) ᵥ* mM η 3) i
        = κ i * gates θ 3 (t j) i)
      ∧ ∀ b, ∃ μ : Fin N.hid → ℝ, (∀ i a, mGate η b i a = -(l i * mGate θ b i a))
        ∧ (∀ i a, mValue η b i a = (μ a - l i) * mValue θ b i a)
        ∧ ∀ a i, mOutput η b a i = -((μ a + κ i) * mOutput θ b a i) := by
  have : Nonempty (Fin N.hid) := ⟨⟨0, lt_of_lt_of_le (by norm_num) hN.three_le_hid⟩⟩
  have hd : 4 ≤ Fintype.card (Fin N.d) := by
    rw [Fintype.card_fin]
    exact le_trans (by norm_num) hN.le_d
  -- the units of one block, at all timesteps
  have key : ∀ b, ∃ (l κ : Fin N.d → ℝ) (m : Fin N.hid → ℝ),
      (∀ j, φ θ (t j) ᵥ* mM η 2 = l * scale θ 2 (t j))
      ∧ (∀ j, (fun i => (1 - Real.tanh (mod θ 3 (t j) i) ^ 2) * (φ θ (t j) ᵥ* mM η 3) i)
        = κ * gates θ 3 (t j))
      ∧ (∀ i a, mGate η b i a = -(l i * mGate θ b i a))
      ∧ (∀ i a, mValue η b i a = (m a - l i) * mValue θ b i a)
      ∧ ∀ a i, mOutput η b a i = -((m a + κ i) * mOutput θ b a i) := by
    intro b
    choose h₁ μ h₂ h₃ using fun j a => unit_at hN R good (h j) b a
    exact units_two_timesteps (s := fun j => scale θ 2 (t j)) (g := fun j => gates θ 3 (t j)) hd
      (fun j => good.mod_ne 2 (some j)) (fun j => good.mod_ne 3 (some j)) (good.ratio 2)
      (good.ratio 3) (good.gate_rows b) (good.output_cols b) (good.value_indep b) h₁ h₂ h₃
  obtain ⟨l, κ, -, hl, hκ, -⟩ := key 0
  refine ⟨l, κ, hl, fun j => congrFun (hκ j), fun b => ?_⟩
  -- the rescalings of the scale and the gate do not depend on the block
  obtain ⟨l', κ', m, hl', hκ', h₁, h₂, h₃⟩ := key b
  obtain ⟨j⟩ : Nonempty T := inferInstance
  have e₁ : l' = l := funext fun i => by
    have h4 := congrFun ((hl' j).symm.trans (hl j)) i
    exact mul_right_cancel₀ (good.mod_ne 2 (some j) i) h4
  have e₂ : κ' = κ := funext fun i => by
    have h4 := congrFun ((hκ' j).symm.trans (hκ j)) i
    exact mul_right_cancel₀ (good.mod_ne 3 (some j) i) h4
  subst e₁ e₂
  exact ⟨m, h₁, h₂, h₃⟩

/-- **The equation of the first layer:** the later layers do not contribute. -/
theorem firstFlat (hN : N.InScope) (R : Rich Λ) (good : Good θ t)
    (h : ∀ j, FreeFlat θ η Λ (t j)) (j : T) : FirstFlat θ η Λ (t j) := by
  intro u π r hr hπ
  -- the attention weights `π` in all layers, and the number zero for all gates
  have h1 := h j u (fun _ => π, 0) r hr fun _ => hπ
  have h2 : ∀ (b : Fin N.B) (v : Fin Λ.n → Fin N.d → ℝ), b ≠ 0 →
      attentionDir θ η Λ (t j) 1 b (π r) v r = 0 := by
    intro b v hb
    obtain ⟨hw, α, hα⟩ := later_heads hN R good h b hb
    -- the scores do not move
    have h3 : ∀ i q, scoreDir θ η Λ b i (attRead θ Λ (t j) v) 0 r q = 0 := fun i q => by
      rw [scoreDir_eq hN.εq_pos, fderiv_qkScore_gains hN.εq_pos _ (hw i).1 (hw i).2.1
        (fun x => (hα x.1 x.2).1) (fun x => (hα x.1 x.2).2), zero_div]
    -- the matrices `W_V W_O` do not move
    have h4 : ∀ i, headMatDir θ η b i = 0 := fun i => by
      obtain ⟨X, hX, hX'⟩ := (hw i).2.2
      rw [headMatDir, hX, hX', Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
    rw [attentionDir, headsDir]
    simp only [h3, Pi.zero_apply, headDir_eq, h4, vecMul_zero, smul_zero, softmaxDir, mul_zero,
      Finset.sum_const_zero, sub_zero, zero_smul, add_zero, zero_mul]
  have h3 : ∑ b, swigluDir θ η (time Λ (t j) r) 1 b
      ((0 : Fin N.B → Fin Λ.n → Fin N.hid → ℝ) b r) (state₁ θ Λ u (t j) π r) = 0 :=
    Finset.sum_eq_zero fun b _ => swigluDir_zero θ η _ 1 b _
  rw [limitDir] at h1
  simp only [Pi.one_apply] at h1
  rw [Finset.sum_eq_zero fun b _ => by
      split_ifs with hb
      · rfl
      · exact h2 b _ hb, h3, add_zero, add_zero] at h1
  exact h1

end Diffusion.Qwen21.Design
