import Diffusion.Exact.Ends
import Diffusion.Exact.Good
import Diffusion.Exact.Limit
import Diffusion.Exact.Timesteps

/-!
# Theorem 5: the first layer, preparations

Paper, Appendix B.5, Steps 2 to 4: what the proof of `first_scores` and `first_rigid` uses about
LayerNorm, about open sets of rows, about rich layouts, and about the state after the first layer.

* `exists_lnRow_eq_smul`, `lnRow_invFactor`: LayerNorm is a positive multiple of the centered row,
  and its image is the open ball of radius `√d` in the rows with sum zero.
* `hyper`, `exists_open_hyper`: the rows `N(c P) ⊙ s` of an open set of rows `c` contain a
  relatively open subset of the hyperplane of the rows `z` with `z · (1/s) = 0`.
* `separatesPlanes_rich`: the positions of a rich layout separate the rotation planes.
* `wts`, `state₁_wts`, `state₁Dir_wts`: the state of a target token that attends to two other tokens
  and to itself, and its derivative.
* `eq_zero_of_independent`, `exists_independent_mem`: the identity theorem for analytic functions.
* `contDiff_scoreDir`: the derivatives of the scores are analytic in the inputs.
* `mem_span_heads`, `mem_span_heads_visible`: what the heads write for the text tokens spans the
  centered rows.
-/

namespace Diffusion.Qwen21.Design.FirstAux

open Matrix
open Skips (rmsRow)
open scoped Matrix.Norms.Elementwise

/-! ### LayerNorm -/

section LayerNorm

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The entries of `x P`. -/
theorem vecMul_centering_apply (x : d → ℝ) (j : d) :
    (x ᵥ* centering d) j = x j - (Fintype.card d : ℝ)⁻¹ * ∑ i, x i := by
  rw [centering, vecMul_sub, vecMul_one, vecMul_smul]
  simp [vecMul, dotProduct]

/-- `P P = P`, on rows. -/
theorem vecMul_centering_centering (x : d → ℝ) :
    x ᵥ* centering d ᵥ* centering d = x ᵥ* centering d := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact Subsingleton.elim _ _
  · have hd0 : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h1 : ∑ i, (x ᵥ* centering d) i = 0 := by
      simp only [vecMul_centering_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
      field_simp
      ring
    funext j
    rw [vecMul_centering_apply (x ᵥ* centering d), h1, mul_zero, sub_zero]

/-- `P P = P`. -/
theorem centering_mul_self : centering d * centering d = centering d := by
  refine Matrix.ext_of_single_vecMul fun i => ?_
  rw [← vecMul_vecMul, vecMul_centering_centering]

/-- A row with sum zero is centered. -/
theorem vecMul_centering_of_sum {x : d → ℝ} (h : ∑ i, x i = 0) : x ᵥ* centering d = x := by
  funext j
  rw [vecMul_centering_apply, h, mul_zero, sub_zero]

/-- The entries of `x P` add up to zero. -/
theorem sum_vecMul_centering (x : d → ℝ) : ∑ i, (x ᵥ* centering d) i = 0 := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp
  · have hd0 : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [vecMul_centering_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
    field_simp
    ring

/-- LayerNorm is a positive multiple of the centered row. -/
theorem exists_lnRow_eq_smul {ε : ℝ} (hε : 0 < ε) (x : d → ℝ) :
    ∃ c : ℝ, 0 < c ∧ lnRow ε x = c • (x ᵥ* centering d) := by
  refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 ?_), lnRow_eq_centering ε x⟩
  have h1 : 0 ≤ (x ᵥ* centering d) ⬝ᵥ (x ᵥ* centering d) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  positivity

/-- LayerNorm maps zero to zero. -/
theorem lnRow_zero (ε : ℝ) : lnRow ε (0 : d → ℝ) = 0 := by
  rw [lnRow_eq_centering, zero_vecMul, rmsRow, smul_zero]

/-- The entries of a normalized row add up to zero. -/
theorem sum_lnRow {ε : ℝ} (hε : 0 < ε) (x : d → ℝ) : ∑ j, lnRow ε x j = 0 := by
  obtain ⟨c, -, h⟩ := exists_lnRow_eq_smul hε x
  simp only [h, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_vecMul_centering, mul_zero]

/-- LayerNorm does not move along a row that is centered to zero. -/
theorem lnDir_eq_zero {ε : ℝ} (hε : 0 < ε) (h : d → ℝ) {h' : d → ℝ} (h0 : h' ᵥ* centering d = 0) :
    lnDir ε h h' = 0 := by
  rw [lnDir_eq hε, h0, dotProduct_zero, zero_div, zero_div, zero_smul, sub_zero, smul_zero]

/-- The factor that inverts RMSNorm at the row `y`. -/
noncomputable def invFactor (ε : ℝ) (y : d → ℝ) : ℝ :=
  Real.sqrt ε * (Real.sqrt (1 - (y ⬝ᵥ y) / (Fintype.card d : ℝ)))⁻¹

omit [DecidableEq d] in
/-- **The inverse of RMSNorm:** a row `y` with `‖y‖² < d` is the normalized row of a multiple of
`y`. -/
theorem rmsRow_invFactor {ε : ℝ} (hε : 0 < ε) {y : d → ℝ} (hy : y ⬝ᵥ y < (Fintype.card d : ℝ)) :
    rmsRow ε (invFactor ε y • y) = y := by
  have hn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hd : (0 : ℝ) < Fintype.card d := hn.trans_lt hy
  have h1 : 0 < 1 - (y ⬝ᵥ y) / (Fintype.card d : ℝ) := by
    rw [sub_pos, div_lt_one hd]
    exact hy
  have h2 := Real.sqrt_pos.2 h1
  have h3 := Real.sqrt_pos.2 hε
  have hc : 0 < invFactor ε y := mul_pos h3 (inv_pos.2 h2)
  have hc2 : invFactor ε y ^ 2 * (1 - (y ⬝ᵥ y) / (Fintype.card d : ℝ)) = ε := by
    rw [invFactor, mul_pow, inv_pow, Real.sq_sqrt hε.le, Real.sq_sqrt h1.le, mul_assoc,
      inv_mul_cancel₀ h1.ne', mul_one]
  have h4 : (invFactor ε y • y) ⬝ᵥ (invFactor ε y • y) / (Fintype.card d : ℝ) + ε
      = invFactor ε y ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -hc2
  rw [rmsRow, h4, Real.sqrt_sq hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- **The inverse of LayerNorm:** a row `y` with `‖y‖² < d` and sum zero is the normalized row of
its multiple, plus any constant row. -/
theorem lnRow_invFactor {ε : ℝ} (hε : 0 < ε) {y : d → ℝ} (hy : y ⬝ᵥ y < (Fintype.card d : ℝ))
    (h0 : ∑ i, y i = 0) (m : ℝ) : lnRow ε ((fun _ => m) + invFactor ε y • y) = y := by
  have hn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hd : (0 : ℝ) < Fintype.card d := hn.trans_lt hy
  have h1 : ((fun _ => m : d → ℝ)) ᵥ* centering d = 0 := by
    funext j
    rw [vecMul_centering_apply, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      inv_mul_cancel_left₀ hd.ne', sub_self, Pi.zero_apply]
  rw [lnRow_eq_centering, add_vecMul, h1, zero_add, smul_vecMul, vecMul_centering_of_sum h0,
    rmsRow_invFactor hε hy]

omit [DecidableEq d] in
/-- **RMSNorm and its inverse:** a normalized row `y` has `‖y‖² < d`, and its multiple by
`invFactor` is the row. -/
theorem invFactor_rmsRow [Nonempty d] {ε : ℝ} (hε : 0 < ε) (x : d → ℝ) :
    rmsRow ε x ⬝ᵥ rmsRow ε x < (Fintype.card d : ℝ)
      ∧ invFactor ε (rmsRow ε x) • rmsRow ε x = x := by
  have hd : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set q := (x ⬝ᵥ x) / (Fintype.card d : ℝ) + ε with hq
  have hq0 : 0 < q := by positivity
  have hs := Real.sqrt_pos.2 hq0
  -- the squared norm of the normalized row
  have h1 : rmsRow ε x ⬝ᵥ rmsRow ε x = (x ⬝ᵥ x) / q := by
    rw [rmsRow, ← hq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hq0.le, inv_mul_eq_div]
  have h2 : 1 - (rmsRow ε x ⬝ᵥ rmsRow ε x) / (Fintype.card d : ℝ) = ε / q := by
    rw [h1, eq_div_iff hq0.ne', sub_mul, one_mul, div_right_comm, div_mul_cancel₀ _ hq0.ne', hq]
    ring
  constructor
  · have h3 : 0 < 1 - (rmsRow ε x ⬝ᵥ rmsRow ε x) / (Fintype.card d : ℝ) := by
      rw [h2]
      positivity
    rwa [sub_pos, div_lt_one hd] at h3
  · rw [invFactor, h2, Real.sqrt_div hε.le, inv_div, mul_div_cancel₀ _ (Real.sqrt_pos.2 hε).ne',
      rmsRow, ← hq, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-! ### Open sets of rows -/

omit [DecidableEq d] in
/-- **The hyperplane** of the rows `z` with `z · u = 0`. -/
def hyper (u : d → ℝ) : Submodule ℝ (d → ℝ) where
  carrier := {z | z ⬝ᵥ u = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [add_dotProduct, ha, hb, add_zero]
  zero_mem' := zero_dotProduct u
  smul_mem' := fun c a ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [smul_dotProduct, ha, smul_zero]

omit [DecidableEq d] in
/-- The rows in the hyperplane. -/
theorem mem_hyper {u z : d → ℝ} : z ∈ hyper u ↔ z ⬝ᵥ u = 0 := Iff.rfl

omit [Fintype d] [DecidableEq d] in
/-- A row divided by `s` and multiplied by `s`. -/
theorem mul_inv_mul_self {s : d → ℝ} (hs : ∀ i, s i ≠ 0) (y : d → ℝ) : y * s * s⁻¹ = y := by
  funext i
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [mul_assoc, mul_inv_cancel₀ (hs i), mul_one]

/-- A normalized row, scaled by `s`, lies in the hyperplane of `1/s`. -/
theorem lnRow_mul_mem_hyper {ε : ℝ} (hε : 0 < ε) {s : d → ℝ} (hs : ∀ i, s i ≠ 0) (c : d → ℝ) :
    lnRow ε c * s ∈ hyper s⁻¹ := by
  rw [mem_hyper, ← sum_lnRow hε c]
  exact Finset.sum_congr rfl fun i _ => congrFun (mul_inv_mul_self hs _) i

/-- **The map `c ↦ N(c P) ⊙ s` is open** onto the hyperplane of `1/s`: the image of a nonempty open
set contains a nonempty relatively open set. -/
theorem exists_open_hyper [Nonempty d] {ε : ℝ} (hε : 0 < ε) {s : d → ℝ} (hs : ∀ i, s i ≠ 0)
    {O₀ : Set (d → ℝ)} (hO₀ : IsOpen O₀) (hne : O₀.Nonempty) :
    ∃ O : Set (hyper s⁻¹), IsOpen O ∧ O.Nonempty ∧ ∀ z ∈ O, ∃ c ∈ O₀, lnRow ε c * s = z := by
  obtain ⟨c₀, hc₀⟩ := hne
  -- the row `y = z / s` and the row that is normalized to it, with the mean `m` of `c₀`
  set m := (Fintype.card d : ℝ)⁻¹ * ∑ i, c₀ i with hm
  let y : hyper s⁻¹ → d → ℝ := fun z => (z : d → ℝ) * s⁻¹
  let ψ : hyper s⁻¹ → d → ℝ := fun z => (fun _ => m) + invFactor ε (y z) • y z
  have hy : Continuous y := continuous_subtype_val.mul continuous_const
  have hyy : Continuous fun z => y z ⬝ᵥ y z := by
    simp only [dotProduct]
    fun_prop
  let U : Set (hyper s⁻¹) := {z | y z ⬝ᵥ y z < (Fintype.card d : ℝ)}
  have hU : IsOpen U := isOpen_lt hyy continuous_const
  have hd : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have h1 : ContinuousOn (fun z => (Real.sqrt (1 - (y z ⬝ᵥ y z) / (Fintype.card d : ℝ)))⁻¹) U := by
    refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp (continuous_const.sub
      (hyy.div_const _))).continuousOn fun z hz => (Real.sqrt_pos.2 ?_).ne'
    rw [sub_pos, div_lt_one hd]
    exact hz
  have h2 : ContinuousOn (fun z => invFactor ε (y z)) U := continuousOn_const.mul h1
  have h3 : ContinuousOn (fun z => invFactor ε (y z) • y z) U := h2.smul hy.continuousOn
  have hψ : ContinuousOn ψ U := (continuousOn_const (c := (fun _ => m : d → ℝ))).add h3
  refine ⟨U ∩ ψ ⁻¹' O₀, hψ.isOpen_inter_preimage hU hO₀,
    ⟨⟨lnRow ε c₀ * s, lnRow_mul_mem_hyper hε hs c₀⟩, ?_, ?_⟩, fun z hz => ⟨ψ z, hz.2, ?_⟩⟩
  · show (lnRow ε c₀ * s * s⁻¹) ⬝ᵥ (lnRow ε c₀ * s * s⁻¹) < _
    rw [mul_inv_mul_self hs, lnRow_eq_centering]
    exact (invFactor_rmsRow hε _).1
  · show (fun _ => m) + invFactor ε (lnRow ε c₀ * s * s⁻¹) • (lnRow ε c₀ * s * s⁻¹) ∈ O₀
    rw [mul_inv_mul_self hs, lnRow_eq_centering, (invFactor_rmsRow hε _).2]
    convert hc₀ using 1
    funext j
    rw [Pi.add_apply, vecMul_centering_apply, ← hm]
    ring
  · have h4 : lnRow ε (ψ z) = y z := lnRow_invFactor hε hz.1 z.2 m
    rw [h4]
    funext i
    show (z : d → ℝ) i * (s i)⁻¹ * s i = _
    rw [mul_assoc, inv_mul_cancel₀ (hs i), mul_one]

omit [DecidableEq d] in
/-- **Small rows are normalized rows:** there is a radius `r` such that every row `y` with
`‖y ⊙ s‖ < r` is the RMSNorm of a multiple of `y`. -/
theorem exists_radius [Nonempty d] {ε : ℝ} (hε : 0 < ε) {s : d → ℝ} (hs : ∀ i, s i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : d → ℝ, ‖y * s‖ < r → ∃ c : ℝ, rmsRow ε (c • y) = y := by
  have hd : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have h1 : Continuous fun a : d → ℝ => (a * s⁻¹) ⬝ᵥ (a * s⁻¹) := by
    simp only [dotProduct]
    fun_prop
  have h2 : IsOpen {a : d → ℝ | (a * s⁻¹) ⬝ᵥ (a * s⁻¹) < (Fintype.card d : ℝ)} :=
    isOpen_lt h1 continuous_const
  obtain ⟨r, hr, h3⟩ := Metric.isOpen_iff.1 h2 0 (by
    show ((0 : d → ℝ) * s⁻¹) ⬝ᵥ ((0 : d → ℝ) * s⁻¹) < _
    rwa [zero_mul, dotProduct_zero])
  refine ⟨r, hr, fun y hy => ⟨invFactor ε y, rmsRow_invFactor hε ?_⟩⟩
  have h4 := h3 (mem_ball_zero_iff.2 hy)
  rwa [Set.mem_ofPred_eq, mul_inv_mul_self hs] at h4

omit [Fintype d] [DecidableEq d] in
/-- **Directions in an open set:** from a point of a relatively open subset of a subspace a small
step in any direction of the subspace stays in the set. -/
theorem exists_step {B : Submodule ℝ (d → ℝ)} {O : Set B} (hO : IsOpen O) {z₀ : B} (hz₀ : z₀ ∈ O)
    (z : B) : ∃ τ : ℝ, τ ≠ 0 ∧ z₀ + τ • z ∈ O := by
  have h1 : Continuous fun τ : ℝ => z₀ + τ • z := by fun_prop
  have h2 : ∀ᶠ τ in nhds (0 : ℝ), z₀ + τ • z ∈ O :=
    h1.continuousAt.eventually_mem (hO.mem_nhds (by simpa using hz₀))
  obtain ⟨τ, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  exact ⟨τ, h4, h3⟩

end LayerNorm

/-! ### Rich layouts, attention weights and the state after the first layer -/

section Planes

variable {N : Design}

/-- **The positions of a rich layout separate the rotation planes,** by the angles of the pairs of a
target token and a text token. -/
theorem separatesPlanes_rich (hN : N.InScope) {Λ : Layout} (R : Rich Λ) :
    SeparatesPlanes {ϑ : Fin N.p → ℝ |
      ∃ a i, ϑ = angles N.axis N.freq (Λ.pos (R.s i) - Λ.pos (R.r a))} := by
  -- the difference of the angles of the two text tokens is the frequency
  have h1 : ∀ j, angles N.axis N.freq (Λ.pos (R.s 1) - Λ.pos (R.r 0)) j
      - angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r 0)) j = N.freq j := by
    intro j
    simp only [angles, Pi.sub_apply, R.pos_text]
    push_cast
    ring
  -- for two target tokens it is the frequency on one axis, and zero on the others
  have h2 : ∀ j, angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r 0)) j
      - angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r 1)) j
        = if N.axis j = 1 then N.freq j else 0 := by
    intro j
    simp only [angles, Pi.sub_apply, R.pos_height, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have h3 : ∀ j, angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r 0)) j
      - angles N.axis N.freq (Λ.pos (R.s 0) - Λ.pos (R.r 2)) j
        = if N.axis j = 2 then N.freq j else 0 := by
    intro j
    simp only [angles, Pi.sub_apply, R.pos_width, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  -- the cosine of a frequency is not one
  have hcos : ∀ j, Real.cos (N.freq j) ≠ 1 := fun j h => by
    have h4 := Real.injOn_cos ⟨(hN.freq_pos j).le, (hN.freq_lt j).le⟩
      ⟨le_rfl, Real.pi_pos.le⟩ (h.trans Real.cos_zero.symm)
    exact (hN.freq_pos j).ne' h4
  refine separatesPlanes_of_cos_ne (fun j => ⟨_, ⟨0, 1, rfl⟩, _, ⟨0, 0, rfl⟩, ?_⟩)
    fun j j' hj => ?_
  · rw [h1]
    exact (Real.sin_pos_of_pos_of_lt_pi (hN.freq_pos j) (hN.freq_lt j)).ne'
  by_cases hf : N.freq j = N.freq j'
  · -- the two planes belong to different axes, and one of these is the height or the width
    have hax : N.axis j ≠ N.axis j' := fun h => hN.freq_ne j j' hj h hf
    by_cases h4 : N.axis j = 1 ∨ N.axis j' = 1
    · refine ⟨_, ⟨0, 0, rfl⟩, _, ⟨1, 0, rfl⟩, ?_⟩
      rw [h2, h2]
      rcases h4 with h4 | h4
      · rw [ite_eq_left h4, ite_eq_right fun h => hax (h4.trans h.symm), Real.cos_zero]
        exact hcos j
      · rw [ite_eq_left h4, ite_eq_right fun h => hax (h.trans h4.symm), Real.cos_zero]
        exact (hcos j').symm
    · have h5 : N.axis j = 2 ∨ N.axis j' = 2 := by omega
      refine ⟨_, ⟨0, 0, rfl⟩, _, ⟨2, 0, rfl⟩, ?_⟩
      rw [h3, h3]
      rcases h5 with h4 | h4
      · rw [ite_eq_left h4, ite_eq_right fun h => hax (h4.trans h.symm), Real.cos_zero]
        exact hcos j
      · rw [ite_eq_left h4, ite_eq_right fun h => hax (h.trans h4.symm), Real.cos_zero]
        exact (hcos j').symm
  · refine ⟨_, ⟨0, 1, rfl⟩, _, ⟨0, 0, rfl⟩, ?_⟩
    rw [h1, h1]
    exact fun h => hf (Real.injOn_cos ⟨(hN.freq_pos j).le, (hN.freq_lt j).le⟩
      ⟨(hN.freq_pos j').le, (hN.freq_lt j').le⟩ h)

end Planes

section Weights

variable {n : ℕ}

/-- **The attention weights** `x` for the token `q₁`, `y` for the token `q₂` and `1 - x - y` for the
token `r`. -/
def wts (r q₁ q₂ : Fin n) (x y : ℝ) : Fin n → ℝ :=
  Pi.single q₁ x + Pi.single q₂ y + Pi.single r (1 - x - y)

/-- A sum with these weights. -/
theorem sum_wts {V : Type*} [AddCommGroup V] [Module ℝ V] (r q₁ q₂ : Fin n) (x y : ℝ)
    (f : Fin n → V) : ∑ q, wts r q₁ q₂ x y q • f q = x • f q₁ + y • f q₂ + (1 - x - y) • f r := by
  have h1 : ∀ (a : Fin n) (c : ℝ), ∑ q, (Pi.single a c : Fin n → ℝ) q • f q = c • f a := by
    intro a c
    rw [Finset.sum_eq_single a (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  simp only [wts, Pi.add_apply, add_smul, Finset.sum_add_distrib, h1]

/-- They are attention weights of `r`, if `r` sees the three tokens. -/
theorem isWeights_wts {sees : Fin n → Prop} {r q₁ q₂ : Fin n} (hr : sees r) (h₁ : sees q₁)
    (h₂ : sees q₂) (x y : ℝ) : IsWeights sees (wts r q₁ q₂ x y) := by
  refine ⟨fun q hq => ?_, fun _ => ?_⟩
  · have e : ∀ a, sees a → q ≠ a := fun a ha h => hq (h ▸ ha)
    simp only [wts, Pi.add_apply, Pi.single_eq_of_ne (e _ hr), Pi.single_eq_of_ne (e _ h₁),
      Pi.single_eq_of_ne (e _ h₂), add_zero]
  · have h := sum_wts r q₁ q₂ x y fun _ => (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    rw [h]
    ring

/-- Attention weights of one token extend to attention weights of all tokens. -/
theorem exists_isWeights (Λ : Layout) (H : ℕ) (r : Fin Λ.n) {p : Fin H → Fin Λ.n → ℝ}
    (hp : ∀ i, IsWeights (Λ.sees r) (p i)) : ∃ π : Fin Λ.n → Fin H → Fin Λ.n → ℝ,
      (∀ r i, IsWeights (Λ.sees r) (π r i)) ∧ π r = p := by
  -- every token has attention weights
  have h1 : ∀ r', ∃ w, IsWeights (Λ.sees r') w := by
    intro r'
    by_cases h : ∃ q, Λ.sees r' q
    · obtain ⟨q, hq⟩ := h
      exact ⟨_, isWeights_wts hq hq hq 0 0⟩
    · exact ⟨0, fun _ _ => rfl, fun h' => absurd h' h⟩
  choose w hw using h1
  refine ⟨Function.update (fun r' _ => w r') r p, fun r' i => ?_, Function.update_self _ _ _⟩
  by_cases h : r' = r
  · subst h
    rw [Function.update_self]
    exact hp i
  · rw [Function.update_of_ne h]
    exact hw r'

/-- **The derivative of a sum with these weights,** for scores that move along `z`: with the mean
`m = x z(q₁) + y z(q₂) + (1 - x - y) z(r)`, only the differences to the token `r` enter. -/
theorem sum_softmaxDir_wts {V : Type*} [AddCommGroup V] [Module ℝ V] (r q₁ q₂ : Fin n) (x y : ℝ)
    (z : Fin n → ℝ) (f : Fin n → V) : ∑ q, softmaxDir (wts r q₁ q₂ x y) z q • f q
      = (x * (z q₁ - (x * z q₁ + y * z q₂ + (1 - x - y) * z r))) • (f q₁ - f r)
        + (y * (z q₂ - (x * z q₁ + y * z q₂ + (1 - x - y) * z r))) • (f q₂ - f r) := by
  have h1 := sum_wts r q₁ q₂ x y z
  simp only [smul_eq_mul] at h1
  simp only [softmaxDir, h1, mul_smul]
  rw [sum_wts r q₁ q₂ x y fun q => (z q - (x * z q₁ + y * z q₂ + (1 - x - y) * z r)) • f q]
  module

end Weights

section State

variable {N : Design} [NeZero N.B] (θ η : N.Wts)

/-- What a head of the first layer writes, behind the gate at the timestep `t`. -/
noncomputable def outAt (t : ℝ) (i : Fin N.H) : Matrix (Fin N.d) (Fin N.d) ℝ :=
  outMat (gates θ 1 t) (mWV θ 0 i) (mWO θ 0 i)

/-- Its derivative. -/
noncomputable def outAtDir (t : ℝ) (i : Fin N.H) : Matrix (Fin N.d) (Fin N.d) ℝ :=
  outMatDir (gates θ 1 t) (gatesDir θ η 1 t) (mWV θ 0 i) (mWV η 0 i) (mWO θ 0 i) (mWO η 0 i)

/-- The derivative of the matrix `P [s''] D`. -/
noncomputable def readoutDir (t : ℝ) : Matrix (Fin N.d) (Fin N.dOut) ℝ :=
  centering (Fin N.d) * (diagonal (modDir θ η 4 t) * mD θ + diagonal (scale θ 4 t) * mD η)

omit [NeZero N.B] in
/-- An entrywise product with a row, as a product with a matrix. -/
theorem mul_vecMul_centering (x g : Fin N.d → ℝ) :
    (x * g) ᵥ* centering (Fin N.d) = x ᵥ* (diagonal g * centering (Fin N.d)) := by
  rw [← vecMul_vecMul]
  congr 1
  funext j
  rw [vecMul_diagonal]
  rfl

/-- The output of a head behind the gate. -/
theorem headOut_gate (t : ℝ) (i : Fin N.H) (v : Fin N.d → ℝ) :
    (headOut θ 0 i v) ᵥ* (diagonal (gates θ 1 t) * centering (Fin N.d)) = v ᵥ* outAt θ t i := by
  show (v ᵥ* mWV θ 0 i) ᵥ* mWO θ 0 i ᵥ* _ = _
  rw [outAt, outMat]
  simp only [vecMul_vecMul, Matrix.mul_assoc]

/-- Its derivative. -/
theorem headDir_gate (t : ℝ) (i : Fin N.H) (v v' : Fin N.d → ℝ) :
    (headDir θ η 0 i v v') ᵥ* (diagonal (gates θ 1 t) * centering (Fin N.d))
      + (headOut θ 0 i v) ᵥ* (diagonal (gatesDir θ η 1 t) * centering (Fin N.d))
      = v' ᵥ* outAt θ t i + v ᵥ* outAtDir θ η t i := by
  show _ + (v ᵥ* mWV θ 0 i) ᵥ* mWO θ 0 i ᵥ* _ = _
  rw [outAt, outAtDir, outMat, outMatDir, headDir]
  simp only [vecMul_vecMul, add_vecMul, vecMul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **The state after the first layer** of a target token `r` that gives the weights `ω₁`, `ω₂` to
the tokens `q₁`, `q₂` and the others to itself. -/
theorem state₁_wts (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ) {r : Fin Λ.n} (hr : Λ.kind r = .target)
    (q₁ q₂ : Fin Λ.n) (ω₁ ω₂ : Fin N.H → ℝ) {π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ}
    (hπ : π r = fun i => wts r q₁ q₂ (ω₁ i) (ω₂ i)) :
    state₁ θ Λ u t π r ᵥ* centering (Fin N.d)
      = rows θ Λ u r ᵥ* centering (Fin N.d)
        + attRead θ Λ t (rows θ Λ u) r ᵥ* ∑ i, outAt θ t i
        + ∑ i, ω₁ i • ((attRead θ Λ t (rows θ Λ u) q₁ - attRead θ Λ t (rows θ Λ u) r)
            ᵥ* outAt θ t i)
        + ∑ i, ω₂ i • ((attRead θ Λ t (rows θ Λ u) q₂ - attRead θ Λ t (rows θ Λ u) r)
            ᵥ* outAt θ t i) := by
  have ht : time Λ t r = t := ite_eq_left hr
  rw [state₁, ht, add_vecMul, mul_vecMul_centering, heads, hπ, sum_vecMul, vecMul_sum]
  simp only [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_vecMul]
  simp only [smul_vecMul, headOut_gate]
  rw [sum_wts r q₁ q₂ (ω₁ i) (ω₂ i) fun q => attRead θ Λ t (rows θ Λ u) q ᵥ* outAt θ t i]
  simp only [sub_vecMul]
  module

/-- **Its derivative,** for scores that move along `z i`. -/
theorem state₁Dir_wts (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ) {r : Fin Λ.n}
    (hr : Λ.kind r = .target) (q₁ q₂ : Fin Λ.n) (ω₁ ω₂ : Fin N.H → ℝ)
    {π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ} (hπ : π r = fun i => wts r q₁ q₂ (ω₁ i) (ω₂ i))
    {v v' : Fin Λ.n → Fin N.d → ℝ} (hv : v = attRead θ Λ t (rows θ Λ u))
    (hv' : v' = attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u))
    {z : Fin N.H → Fin Λ.n → ℝ} (hz : z = fun i q => scoreDir θ η Λ 0 i v v' r q) :
    state₁Dir θ η Λ u t 1 π r ᵥ* centering (Fin N.d)
      = rowsDir θ η Λ u r ᵥ* centering (Fin N.d)
        + v' r ᵥ* ∑ i, outAt θ t i + v r ᵥ* ∑ i, outAtDir θ η t i
        + ∑ i, ω₁ i • ((v' q₁ - v' r) ᵥ* outAt θ t i + (v q₁ - v r) ᵥ* outAtDir θ η t i)
        + ∑ i, ω₂ i • ((v' q₂ - v' r) ᵥ* outAt θ t i + (v q₂ - v r) ᵥ* outAtDir θ η t i)
        + ∑ i, ((ω₁ i * (z i q₁ - (ω₁ i * z i q₁ + ω₂ i * z i q₂ + (1 - ω₁ i - ω₂ i) * z i r)))
              • ((v q₁ - v r) ᵥ* outAt θ t i)
            + (ω₂ i * (z i q₂ - (ω₁ i * z i q₁ + ω₂ i * z i q₂ + (1 - ω₁ i - ω₂ i) * z i r)))
              • ((v q₂ - v r) ᵥ* outAt θ t i)) := by
  have ht : time Λ t r = t := ite_eq_left hr
  rw [state₁Dir, ht, add_vecMul, add_vecMul, mul_vecMul_centering, mul_vecMul_centering, heads,
    headsDir, hπ, ← hv, ← hv', sum_vecMul, sum_vecMul, vecMul_sum, vecMul_sum]
  simp only [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_vecMul, sum_vecMul, ← Finset.sum_add_distrib]
  simp only [add_vecMul, smul_vecMul, one_mul]
  -- the terms with the weights, and the terms with their derivatives
  have h1 : ∀ q, wts r q₁ q₂ (ω₁ i) (ω₂ i) q
        • headDir θ η 0 i (v q) (v' q) ᵥ* (diagonal (gates θ 1 t) * centering (Fin N.d))
      + softmaxDir (wts r q₁ q₂ (ω₁ i) (ω₂ i)) (fun q => scoreDir θ η Λ 0 i v v' r q) q
        • headOut θ 0 i (v q) ᵥ* (diagonal (gates θ 1 t) * centering (Fin N.d))
      + wts r q₁ q₂ (ω₁ i) (ω₂ i) q
        • headOut θ 0 i (v q) ᵥ* (diagonal (gatesDir θ η 1 t) * centering (Fin N.d))
      = wts r q₁ q₂ (ω₁ i) (ω₂ i) q • (v' q ᵥ* outAt θ t i + v q ᵥ* outAtDir θ η t i)
        + softmaxDir (wts r q₁ q₂ (ω₁ i) (ω₂ i)) (z i) q • (v q ᵥ* outAt θ t i) := by
    intro q
    rw [← headDir_gate, headOut_gate, hz]
    module
  rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_add_distrib, sum_softmaxDir_wts,
    sum_wts r q₁ q₂ (ω₁ i) (ω₂ i) fun q => v' q ᵥ* outAt θ t i + v q ᵥ* outAtDir θ η t i]
  simp only [sub_vecMul]
  module

end State

/-! ### Analytic functions of the inputs -/

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {o : Type*} [Fintype o]

omit [Fintype o] in
/-- Two rows are independent, if a minor of them is not zero. -/
theorem linearIndependent_of_minor {A B : o → ℝ} {i j : o} (h : A i * B j - A j * B i ≠ 0) :
    LinearIndependent ℝ ![A, B] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h1 := congrFun hst i
  have h2 := congrFun hst j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
  constructor
  · exact (mul_eq_zero.1 (show s * (A i * B j - A j * B i) = 0 by
      linear_combination B j * h1 - B i * h2)).resolve_right h
  · exact (mul_eq_zero.1 (show t * (A i * B j - A j * B i) = 0 by
      linear_combination A i * h2 - A j * h1)).resolve_right h

omit [Fintype o] in
/-- Two independent rows have a minor that is not zero. -/
theorem exists_minor {A B : o → ℝ} (h : LinearIndependent ℝ ![A, B]) :
    ∃ i j, A i * B j - A j * B i ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero 0)
  have h1 := LinearIndependent.pair_iff.1 h (B i) (-A i) (by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -hc i j)
  exact hi (neg_eq_zero.1 h1.2)

/-- **The identity theorem** for an analytic function that vanishes wherever an analytic function
is not zero. -/
theorem eq_zero_of_ne {f m : E → ℝ} (hf : ContDiff ℝ ⊤ f) (hm : Continuous m) {u₀ : E}
    (h₀ : m u₀ ≠ 0) (h : ∀ u, m u ≠ 0 → f u = 0) (u : E) : f u = 0 := by
  have h1 : AnalyticOnNhd ℝ f Set.univ := contDiff_omega_iff_analyticOnNhd.1 hf
  have h2 := h1.eq_of_eventuallyEq (z₀ := u₀) (analyticOnNhd_const (v := 0))
    ((hm.continuousAt.eventually_ne h₀).mono h)
  exact congrFun h2 u

/-- The minors of two rows that depend analytically on a point are analytic. -/
theorem contDiff_minor {A B : E → o → ℝ} (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) (i j : o) :
    ContDiff ℝ ⊤ fun u => A u i * B u j - A u j * B u i :=
  ((contDiff_pi.1 hA i).mul (contDiff_pi.1 hB j)).sub
    ((contDiff_pi.1 hA j).mul (contDiff_pi.1 hB i))

/-- **An analytic function vanishes,** if it vanishes wherever two analytic rows are independent,
and there is such a point. -/
theorem eq_zero_of_independent {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) {A B : E → o → ℝ}
    (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) {u₀ : E}
    (h₀ : LinearIndependent ℝ ![A u₀, B u₀])
    (h : ∀ u, LinearIndependent ℝ ![A u, B u] → f u = 0) (u : E) : f u = 0 := by
  obtain ⟨i, j, hij⟩ := exists_minor h₀
  exact eq_zero_of_ne hf (contDiff_minor hA hB i j).continuous hij
    (fun u hu => h u (linearIndependent_of_minor hu)) u

/-- **Independent analytic rows are independent somewhere in every open set.** -/
theorem exists_independent_mem {A B : E → o → ℝ} (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B)
    {u₀ : E} (h₀ : LinearIndependent ℝ ![A u₀, B u₀]) {O : Set E} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ u ∈ O, LinearIndependent ℝ ![A u, B u] := by
  obtain ⟨i, j, hij⟩ := exists_minor h₀
  by_contra hc
  push Not at hc
  obtain ⟨u₁, hu₁⟩ := hne
  have h1 : AnalyticOnNhd ℝ (fun u => A u i * B u j - A u j * B u i) Set.univ :=
    contDiff_omega_iff_analyticOnNhd.1 (contDiff_minor hA hB i j)
  have h2 := h1.eq_of_eventuallyEq (z₀ := u₁) (analyticOnNhd_const (v := 0))
    (Filter.eventually_of_mem (hO.mem_nhds hu₁) fun u hu => by
      by_contra h3
      exact hc u hu (linearIndependent_of_minor h3))
  exact hij (congrFun h2 u₀)

end Identity

section Analytic

variable {N : Design} [NeZero N.B] (θ η : N.Wts)

omit [NeZero N.B] in
/-- The argument of the activation is analytic in the text. -/
theorem contDiff_textArg (hε : 0 < N.εt) : ContDiff ℝ ⊤ (textArg θ) :=
  contDiff_vecMul_of ((contDiff_rmsRow_of hε contDiff_id).mul contDiff_const)
    fun _ _ => contDiff_const

omit [NeZero N.B] in
/-- Its derivative along the direction is analytic in the text. -/
theorem contDiff_textArgDir (hε : 0 < N.εt) : ContDiff ℝ ⊤ (textArgDir θ η) := by
  have h0 : ContDiff ℝ ⊤ (rmsRow (d := Fin N.text) N.εt) := contDiff_rmsRow_of hε contDiff_id
  have h1 : ContDiff ℝ ⊤ fun c : Fin N.text → ℝ =>
      (rmsRow N.εt c * fun a => η (.gain a)) ᵥ* mT₁ θ :=
    contDiff_vecMul_of (h0.mul contDiff_const) fun _ _ => contDiff_const
  have h2 : ContDiff ℝ ⊤ fun c : Fin N.text → ℝ =>
      (rmsRow N.εt c * fun a => θ (.gain a)) ᵥ* mT₁ η :=
    contDiff_vecMul_of (h0.mul contDiff_const) fun _ _ => contDiff_const
  exact h1.add h2

omit [NeZero N.B] in
/-- The embedded row of a text token is analytic in the text. -/
theorem contDiff_textRow (hN : N.InScope) : ContDiff ℝ ⊤ (textRow θ) :=
  contDiff_vecMul_of (contDiff_pi.2 fun i => hN.act.analytic.contDiff.comp
    (contDiff_pi.1 (contDiff_textArg θ hN.εt_pos) i)) fun _ _ => contDiff_const

omit [NeZero N.B] in
/-- Its derivative along the direction is analytic in the text. -/
theorem contDiff_textRowDir (hN : N.InScope) : ContDiff ℝ ⊤ (textRowDir θ η) := by
  have h0 := contDiff_pi.1 (contDiff_textArg θ hN.εt_pos)
  have h0' := contDiff_pi.1 (contDiff_textArgDir θ η hN.εt_pos)
  have hρ : ContDiff ℝ ⊤ N.act := hN.act.analytic.contDiff
  have hρ' : ContDiff ℝ ⊤ (deriv N.act) := hN.act.analytic.deriv.contDiff
  have h1 : ContDiff ℝ ⊤ fun c : Fin N.text → ℝ =>
      (fun i => deriv N.act (textArg θ c i) * textArgDir θ η c i) ᵥ* mT₂ θ :=
    contDiff_vecMul_of (contDiff_pi.2 fun i => (hρ'.comp (h0 i)).mul (h0' i))
      fun _ _ => contDiff_const
  have h2 : ContDiff ℝ ⊤ fun c : Fin N.text → ℝ =>
      (fun i => N.act (textArg θ c i)) ᵥ* mT₂ η :=
    contDiff_vecMul_of (contDiff_pi.2 fun i => hρ.comp (h0 i)) fun _ _ => contDiff_const
  exact h1.add h2

omit [NeZero N.B] in
/-- The embedded rows are analytic in the tokens. -/
theorem contDiff_rows (hN : N.InScope) (Λ : Layout) (r : Fin Λ.n) :
    ContDiff ℝ ⊤ fun u : Tokens N Λ.n => rows θ Λ u r := by
  have h1 : ContDiff ℝ ⊤ fun u : Tokens N Λ.n => u r := contDiff_apply ℝ _ r
  by_cases hr : Λ.kind r = .text
  · simp only [rows, hr, ite_true]
    exact (contDiff_textRow θ hN).comp h1.fst
  · simp only [rows, hr, ite_false]
    exact contDiff_vecMul_of h1.snd fun _ _ => contDiff_const

omit [NeZero N.B] in
/-- Their derivatives along the direction are analytic in the tokens. -/
theorem contDiff_rowsDir (hN : N.InScope) (Λ : Layout) (r : Fin Λ.n) :
    ContDiff ℝ ⊤ fun u : Tokens N Λ.n => rowsDir θ η Λ u r := by
  have h1 : ContDiff ℝ ⊤ fun u : Tokens N Λ.n => u r := contDiff_apply ℝ _ r
  by_cases hr : Λ.kind r = .text
  · simp only [rowsDir, hr, ite_true]
    exact (contDiff_textRowDir θ η hN).comp h1.fst
  · simp only [rowsDir, hr, ite_false]
    exact contDiff_vecMul_of h1.snd fun _ _ => contDiff_const

omit [NeZero N.B] in
/-- What the first layer reads is analytic in the tokens. -/
theorem contDiff_attRead (hN : N.InScope) (Λ : Layout) (t : ℝ) (r : Fin Λ.n) :
    ContDiff ℝ ⊤ fun u : Tokens N Λ.n => attRead θ Λ t (rows θ Λ u) r :=
  (contDiff_lnRow_of hN.ε_pos (contDiff_rows θ hN Λ r)).mul contDiff_const

/-- The derivative of a function along a vector, if the point and the vector depend analytically on
a point. -/
theorem contDiff_fderiv_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G}
    (hf : ContDiff ℝ ⊤ f) {v v' : E → F} (hv : ContDiff ℝ ⊤ v) (hv' : ContDiff ℝ ⊤ v') :
    ContDiff ℝ ⊤ fun u => fderiv ℝ f (v u) (v' u) := by
  have h1 : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right le_top
  exact (h1.comp hv).clm_apply hv'

omit [NeZero N.B] in
/-- Its derivative along the direction is analytic in the tokens. -/
theorem contDiff_attReadDir (hN : N.InScope) (Λ : Layout) (t : ℝ) (r : Fin Λ.n) :
    ContDiff ℝ ⊤ fun u : Tokens N Λ.n =>
      attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u) r :=
  ((contDiff_fderiv_apply (contDiff_lnRow_of hN.ε_pos contDiff_id) (contDiff_rows θ hN Λ r)
    (contDiff_rowsDir θ η hN Λ r)).mul contDiff_const).add
  ((contDiff_lnRow_of hN.ε_pos (contDiff_rows θ hN Λ r)).mul contDiff_const)

/-- **The derivative of a score of the first layer** is analytic in the tokens. -/
theorem contDiff_scoreDir (hN : N.InScope) (Λ : Layout) (t : ℝ) (i : Fin N.H) (r q : Fin Λ.n) :
    ContDiff ℝ ⊤ fun u : Tokens N Λ.n => scoreDir θ η Λ 0 i (attRead θ Λ t (rows θ Λ u))
      (attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u)) r q := by
  refine ContDiff.div_const ?_ _
  exact contDiff_fderiv_apply (contDiff_qkScore hN.εq_pos _)
    (contDiff_const.prodMk ((contDiff_attRead θ hN Λ t r).prodMk (contDiff_attRead θ hN Λ t q)))
    (contDiff_const.prodMk ((contDiff_attReadDir θ η hN Λ t r).prodMk
      (contDiff_attReadDir θ η hN Λ t q)))

end Analytic

section Readout

variable {N : Design} [NeZero N.B] (θ : N.Wts)

/-- A head behind the gate and the readout. -/
theorem outAt_mul_readout (t : ℝ) (i : Fin N.H) (s : Fin N.d → ℝ) :
    outAt θ t i * readout θ s = headGate θ 0 i (gates θ 1 t) * readout θ s := by
  rw [outAt, outMat, headGate, readout]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (centering _) (centering _), centering_mul_self]

end Readout

/-! ### What the heads write for the text tokens -/

section Spans

variable {d H k o E : Type*} [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H] [Fintype k]
  [DecidableEq k]

/-- **The value matrix of one head maps the hyperplane onto all rows,** if a representation of the
column `u` by the value matrices of all heads uses every head. -/
theorem exists_mem_hyper [Nontrivial H] {WV : H → Matrix d k ℝ} {U : H → Matrix k d ℝ} {u : d → ℝ}
    (hU : ∀ i j, U i * WV j = if i = j then 1 else 0) (hU1 : ∑ i, WV i * U i = 1)
    (hu : ∀ i (w : H → k → ℝ), u = ∑ j, WV j *ᵥ w j → w i ≠ 0) (i : H) (q : k → ℝ) :
    ∃ z ∈ hyper u, z ᵥ* WV i = q := by
  -- a row `y` that another head sees, with `y W_{V,i} = 0` and `y u ≠ 0`
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hu j (fun j => U j *ᵥ u) (by
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.sum_mulVec, hU1, Matrix.one_mulVec]))
  have h1 : (U j x) ⬝ᵥ u ≠ 0 := hx
  have h2 : (U j x) ᵥ* WV i = 0 := by
    have h3 := congrFun (hU j i) x
    rw [ite_eq_right hj] at h3
    exact h3
  have h4 : (q ᵥ* U i) ᵥ* WV i = q := by
    rw [vecMul_vecMul, hU, ite_eq_left rfl, vecMul_one]
  refine ⟨q ᵥ* U i - ((q ᵥ* U i) ⬝ᵥ u / (U j x ⬝ᵥ u)) • U j x, ?_, ?_⟩
  · rw [mem_hyper, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]
  · rw [sub_vecMul, h4, smul_vecMul, h2, smul_zero, sub_zero]

omit [DecidableEq H] [DecidableEq k] in
/-- **The rows that the heads write for the rows of the hyperplane** add up to all centered rows. -/
theorem exists_sum_outMat {WV : H → Matrix d k ℝ} {WO : H → Matrix k d ℝ} {R : H → Matrix d k ℝ}
    {g u : d → ℝ} (hV : ∀ i (q : k → ℝ), ∃ z ∈ hyper u, z ᵥ* WV i = q)
    (hR : ∑ i, R i * WO i = 1) (hg : ∀ i, g i ≠ 0) (w : d → ℝ) :
    ∃ z : H → d → ℝ, (∀ i, z i ∈ hyper u)
      ∧ w ᵥ* centering d = ∑ i, z i ᵥ* outMat g (WV i) (WO i) := by
  choose f hf hf' using hV
  refine ⟨fun i => f i ((w * g⁻¹) ᵥ* R i), fun i => hf _ _, ?_⟩
  have h1 : ∀ i, f i ((w * g⁻¹) ᵥ* R i) ᵥ* outMat g (WV i) (WO i)
      = (w * g⁻¹) ᵥ* (R i * WO i) ᵥ* (diagonal g * centering d) := by
    intro i
    rw [outMat]
    simp only [← vecMul_vecMul, hf']
  simp only [h1]
  rw [← sum_vecMul, ← vecMul_sum, hR, vecMul_one, ← vecMul_vecMul]
  congr 1
  funext i
  rw [vecMul_diagonal, Pi.mul_apply, Pi.inv_apply, mul_assoc, inv_mul_cancel₀ (hg i), mul_one]

omit [DecidableEq d] [Fintype H] [DecidableEq H] [Fintype k] [DecidableEq k] in
/-- **The differences of the rows of an open subset of the hyperplane** give all its rows, up to a
factor. -/
theorem exists_smul_sub {u : d → ℝ} {b : E → d → ℝ} {O : Set (hyper u)} (hO : IsOpen O)
    (hne : O.Nonempty) (hb : ∀ z ∈ O, ∃ e, b e = z) {z : d → ℝ} (hz : z ∈ hyper u) :
    ∃ (c : ℝ) (e e' : E) (y : O) (y' : O), b e = y ∧ b e' = y' ∧ z = c • (b e - b e') := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨τ, hτ, h1⟩ := exists_step hO hz₀ ⟨z, hz⟩
  obtain ⟨e, he⟩ := hb _ h1
  obtain ⟨e', he'⟩ := hb _ hz₀
  refine ⟨τ⁻¹, e, e', ⟨_, h1⟩, ⟨_, hz₀⟩, he, he', ?_⟩
  rw [he, he']
  simp only [Submodule.coe_add, Submodule.coe_smul, add_sub_cancel_left]
  rw [smul_smul, inv_mul_cancel₀ hτ, one_smul]

omit [DecidableEq d] [Fintype H] [DecidableEq H] [Fintype k] [DecidableEq k] in
/-- The differences of the rows `b e` span the hyperplane. -/
theorem mem_span_sub {u : d → ℝ} {b : E → d → ℝ} {O : Set (hyper u)} (hO : IsOpen O)
    (hne : O.Nonempty) (hb : ∀ z ∈ O, ∃ e, b e = z) {z : d → ℝ} (hz : z ⬝ᵥ u = 0) :
    z ∈ Submodule.span ℝ {r | ∃ e e', r = b e - b e'} := by
  obtain ⟨c, e, e', -, -, -, -, h⟩ := exists_smul_sub hO hne hb (mem_hyper.2 hz)
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, e', rfl⟩)

omit [DecidableEq H] in
/-- **What the heads write for the differences of the rows** `b e` spans the centered rows. -/
theorem mem_span_heads {u : d → ℝ} {b : E → d → ℝ} {O : Set (hyper u)} (hO : IsOpen O)
    (hne : O.Nonempty) (hb : ∀ z ∈ O, ∃ e, b e = z) {C : H → Matrix d d ℝ}
    (hC : ∀ w : d → ℝ, ∃ z : H → d → ℝ, (∀ i, z i ∈ hyper u)
      ∧ w ᵥ* centering d = ∑ i, z i ᵥ* C i) (w : d → ℝ) :
    w ᵥ* centering d ∈ Submodule.span ℝ {r | ∃ e e' i, r = (b e - b e') ᵥ* C i} := by
  obtain ⟨z, hz, h⟩ := hC w
  rw [h]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, e, e', -, -, -, -, h1⟩ := exists_smul_sub hO hne hb (hz i)
  rw [h1, smul_vecMul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, e', i, rfl⟩)

omit [DecidableEq H] in
/-- **The same for the differences to one row** `a`, already for those `e` for which the head `i₀`
writes a row that `D` sees. -/
theorem mem_span_heads_visible {u : d → ℝ} {b : E → d → ℝ} {O : Set (hyper u)} (hO : IsOpen O)
    (hne : O.Nonempty) (hb : ∀ z ∈ O, ∃ e, b e = z) {C : H → Matrix d d ℝ}
    (hC : ∀ w : d → ℝ, ∃ z : H → d → ℝ, (∀ i, z i ∈ hyper u)
      ∧ w ᵥ* centering d = ∑ i, z i ᵥ* C i) {D : Matrix d o ℝ} {i₀ : H}
    (hD : ∃ z ∈ hyper u, (z ᵥ* C i₀) ᵥ* D ≠ 0) (a w : d → ℝ) :
    w ᵥ* centering d ∈ Submodule.span ℝ
      {r | ∃ e i, (∃ j, ((b e - a) ᵥ* C j) ᵥ* D ≠ 0) ∧ r = (b e - a) ᵥ* C i} := by
  -- the rows of `O` that are visible
  let f : hyper u → o → ℝ := fun z => (((z : d → ℝ) - a) ᵥ* C i₀) ᵥ* D
  have hf : Continuous f := by
    refine continuous_pi fun j => ?_
    simp only [f, vecMul, dotProduct]
    fun_prop
  let O' : Set (hyper u) := O ∩ {z | f z ≠ 0}
  have hO' : IsOpen O' := hO.inter (isOpen_ne_fun hf continuous_const)
  -- there is one: a step in a visible direction
  have hne' : O'.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hne
    by_cases h0 : f z₀ = 0
    · obtain ⟨z, hz, hzD⟩ := hD
      obtain ⟨τ, hτ, h1⟩ := exists_step hO hz₀ ⟨z, hz⟩
      refine ⟨_, h1, ?_⟩
      have h2 : f (z₀ + τ • ⟨z, hz⟩) = f z₀ + τ • ((z ᵥ* C i₀) ᵥ* D) := by
        simp only [f, Submodule.coe_add, Submodule.coe_smul, sub_vecMul, add_vecMul, smul_vecMul]
        abel
      show f _ ≠ 0
      rw [h2, h0, zero_add]
      exact smul_ne_zero hτ hzD
    · exact ⟨z₀, hz₀, h0⟩
  obtain ⟨z, hz, h⟩ := hC w
  rw [h]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, e, e', y, y', he, he', h1⟩ :=
    exists_smul_sub hO' hne' (fun z hz => hb z hz.1) (hz i)
  have hy : ((b e - a) ᵥ* C i₀) ᵥ* D ≠ 0 := by
    rw [he]
    exact y.2.2
  have hy' : ((b e' - a) ᵥ* C i₀) ᵥ* D ≠ 0 := by
    rw [he']
    exact y'.2.2
  have h2 : z i ᵥ* C i = c • ((b e - a) ᵥ* C i - (b e' - a) ᵥ* C i) := by
    rw [h1, smul_vecMul, ← sub_vecMul, sub_sub_sub_cancel_right]
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨e, i, ⟨i₀, hy⟩, rfl⟩)
    (Submodule.subset_span ⟨e', i, ⟨i₀, hy'⟩, rfl⟩))

end Spans

section Reads

variable {N : Design} (θ η : N.Wts)

/-- What the first layer reads at a target token with the input `x`. -/
noncomputable def imgRead (t : ℝ) (x : Fin N.dIn → ℝ) : Fin N.d → ℝ :=
  lnRow N.ε (x ᵥ* mE θ) * scale θ 0 t

/-- Its derivative. -/
noncomputable def imgReadDir (t : ℝ) (x : Fin N.dIn → ℝ) : Fin N.d → ℝ :=
  lnDir N.ε (x ᵥ* mE θ) (x ᵥ* mE η) * scale θ 0 t + lnRow N.ε (x ᵥ* mE θ) * modDir θ η 0 t

/-- What the first layer reads at a text token with the text `e`. -/
noncomputable def txtRead (e : Fin N.text → ℝ) : Fin N.d → ℝ :=
  lnRow N.ε (textRow θ e) * scale θ 0 0

/-- Its derivative. -/
noncomputable def txtReadDir (e : Fin N.text → ℝ) : Fin N.d → ℝ :=
  lnDir N.ε (textRow θ e) (textRowDir θ η e) * scale θ 0 0
    + lnRow N.ε (textRow θ e) * modDir θ η 0 0

variable {θ η} {Λ : Layout} {q : Fin Λ.n}

/-- The rows and what the first layer reads, at a target token. -/
theorem reads_target (hq : Λ.kind q = .target) (t : ℝ) (u : Tokens N Λ.n) :
    rows θ Λ u q = (u q).2 ᵥ* mE θ ∧ rowsDir θ η Λ u q = (u q).2 ᵥ* mE η
      ∧ attRead θ Λ t (rows θ Λ u) q = imgRead θ t (u q).2
      ∧ attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u) q = imgReadDir θ η t (u q).2 := by
  simp only [attRead, attReadDir, rows, rowsDir, time, hq, ite_true, reduceCtorEq, ite_false]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- What the first layer reads at a text token. -/
theorem reads_text (hq : Λ.kind q = .text) (t : ℝ) (u : Tokens N Λ.n) :
    attRead θ Λ t (rows θ Λ u) q = txtRead θ (u q).1
      ∧ attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u) q = txtReadDir θ η (u q).1 := by
  simp only [attRead, attReadDir, rows, rowsDir, time, hq, ite_true, reduceCtorEq, ite_false]
  exact ⟨rfl, rfl⟩

end Reads

end Diffusion.Qwen21.Design.FirstAux
