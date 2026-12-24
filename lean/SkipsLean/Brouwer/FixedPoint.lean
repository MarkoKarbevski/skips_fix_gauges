import SkipsLean.Brouwer.NoRetraction
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Brouwer's fixed point theorem

The second step of the proof of invariance of domain (`Brouwer/InvarianceOfDomain.lean`).

If a continuous map `f` of the closed unit ball to itself had no fixed point, a smooth map `g` close
to `f` would send the ball to itself without a fixed point. The point where the ray from `g(x)`
through `x` leaves the ball is then a `C¹` function of `x` near the ball, and it is a retraction of
the ball onto the sphere, which `not_exists_retraction_sphere` excludes.
-/

namespace Skips

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The larger root `s` of `‖x + s w‖² = 1`, a quadratic equation in `s`. -/
private noncomputable def root_fp (x w : E) : ℝ :=
  (-inner ℝ x w + √(inner ℝ x w ^ 2 + ‖w‖ ^ 2 * (1 - ‖x‖ ^ 2))) / ‖w‖ ^ 2

omit [FiniteDimensional ℝ E] in
/-- The point `x + s w` with `s` the larger root has norm `1`. -/
private lemma norm_add_root_smul_fp {x w : E} (hw : w ≠ 0)
    (hD : 0 ≤ inner ℝ x w ^ 2 + ‖w‖ ^ 2 * (1 - ‖x‖ ^ 2)) : ‖x + root_fp x w • w‖ = 1 := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have hsq := Real.sq_sqrt hD
  -- the definition of the root, without the division
  have hs : root_fp x w * ‖w‖ ^ 2 =
      -inner ℝ x w + √(inner ℝ x w ^ 2 + ‖w‖ ^ 2 * (1 - ‖x‖ ^ 2)) := by
    unfold root_fp
    exact div_mul_cancel₀ _ hw2
  -- the quadratic equation
  have h1 : ‖x + root_fp x w • w‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    generalize √(inner ℝ x w ^ 2 + ‖w‖ ^ 2 * (1 - ‖x‖ ^ 2)) = q at hs hsq
    generalize root_fp x w = s at hs
    apply mul_right_cancel₀ hw2
    have hq : q = s * ‖w‖ ^ 2 + inner ℝ x w := by linarith
    subst hq
    linear_combination hsq
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

omit [FiniteDimensional ℝ E] in
/-- For `x` on the sphere with `⟪x, w⟫ ≥ 0` the larger root is `0`. -/
private lemma root_eq_zero_fp {x w : E} (hx : ‖x‖ = 1) (hxw : 0 ≤ inner ℝ x w) :
    root_fp x w = 0 := by
  unfold root_fp
  rw [hx, one_pow, sub_self, mul_zero, add_zero, Real.sqrt_sq hxw, neg_add_cancel, zero_div]

omit [FiniteDimensional ℝ E] in
/-- If `‖x‖ ≤ 1`, `‖y‖ ≤ 1` and `y ≠ x`, the discriminant of the quadratic equation for
`w = x - y` is positive. -/
private lemma discr_pos_fp {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : y ≠ x) :
    0 < inner ℝ x (x - y) ^ 2 + ‖x - y‖ ^ 2 * (1 - ‖x‖ ^ 2) := by
  have hw : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  rcases hx.lt_or_eq with h | h
  · -- inside the ball the second term is positive
    have h2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    positivity
  · -- on the sphere `2 ⟪x, x - y⟫ = ‖x - y‖² + 1 - ‖y‖² > 0`
    have h3 := norm_sub_sq_real x y
    have h4 : 0 < inner ℝ x (x - y) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg y]
    rw [h]
    nlinarith [pow_pos h4 2]

/-- A `C¹` map of the closed unit ball to itself has a fixed point. -/
private lemma exists_fixedPoint_of_contDiff_fp [Nontrivial E] {g : E → E}
    (hg : ContDiff ℝ 1 g) (hB : ∀ x ∈ closedBall (0 : E) 1, ‖g x‖ ≤ 1) :
    ∃ x ∈ closedBall (0 : E) 1, g x = x := by
  by_contra! hne
  -- the direction `w(x) = x - g(x)` and the discriminant `D(x)` are `C¹`
  have hw : ContDiff ℝ 1 fun x => x - g x := contDiff_id.sub hg
  have hi : ContDiff ℝ 1 fun x => (inner ℝ x (x - g x) : ℝ) := contDiff_id.inner ℝ hw
  have hD : ContDiff ℝ 1 fun x =>
      (inner ℝ x (x - g x) : ℝ) ^ 2 + ‖x - g x‖ ^ 2 * (1 - ‖x‖ ^ 2) :=
    (hi.pow 2).add ((hw.norm_sq ℝ).mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  -- the open set where the retraction is `C¹`
  let U : Set E := {x | x - g x ≠ 0} ∩
    {x | 0 < (inner ℝ x (x - g x) : ℝ) ^ 2 + ‖x - g x‖ ^ 2 * (1 - ‖x‖ ^ 2)}
  have hU : IsOpen U :=
    (isOpen_ne_fun hw.continuous continuous_const).inter
      (isOpen_lt continuous_const hD.continuous)
  have hBU : closedBall (0 : E) 1 ⊆ U := fun x hx =>
    ⟨sub_ne_zero.2 (hne x hx).symm,
      discr_pos_fp (mem_closedBall_zero_iff.1 hx) (hB x hx) (hne x hx)⟩
  -- the point where the ray from `g(x)` through `x` leaves the ball
  refine not_exists_retraction_sphere hU hBU
    (r := fun x => x + root_fp x (x - g x) • (x - g x)) ?_ ?_ ?_
  · -- it is a `C¹` function on `U`
    have hroot : ContDiffOn ℝ 1 (fun x => root_fp x (x - g x)) U := by
      unfold root_fp
      refine ContDiffOn.div (hi.contDiffOn.neg.add (hD.contDiffOn.sqrt fun x hx => ne_of_gt hx.2))
        (hw.norm_sq ℝ).contDiffOn fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx.1)
    exact contDiff_id.contDiffOn.add (hroot.smul hw.contDiffOn)
  · -- it lies on the sphere
    exact fun x hx => norm_add_root_smul_fp (hBU hx).1 (le_of_lt (hBU hx).2)
  · -- it is `x` for `x` on the sphere
    intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hpos : 0 ≤ (inner ℝ x (x - g x) : ℝ) := by
      have h := real_inner_le_norm x (g x)
      have h' := hB x (sphere_subset_closedBall hx)
      rw [hx1, one_mul] at h
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hx1]
      linarith
    show x + root_fp x (x - g x) • (x - g x) = x
    rw [root_eq_zero_fp hx1 hpos, zero_smul, add_zero]

/-- The radial projection `x / max(1, ‖x‖)` onto the closed unit ball. -/
private noncomputable def proj_fp (x : E) : E := (max 1 ‖x‖)⁻¹ • x

omit [FiniteDimensional ℝ E] in
private lemma continuous_proj_fp : Continuous (proj_fp : E → E) := by
  unfold proj_fp
  exact ((continuous_const.max continuous_norm).inv₀ fun x =>
    ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))).smul continuous_id

omit [FiniteDimensional ℝ E] in
private lemma proj_mem_fp (x : E) : proj_fp x ∈ closedBall (0 : E) 1 := by
  have h : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mem_closedBall_zero_iff, proj_fp, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h,
    inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

omit [FiniteDimensional ℝ E] in
private lemma proj_eq_fp {x : E} (hx : x ∈ closedBall (0 : E) 1) : proj_fp x = x := by
  rw [proj_fp, max_eq_left (mem_closedBall_zero_iff.1 hx), inv_one, one_smul]

/-- **Brouwer's fixed point theorem:** a continuous map of the closed unit ball of a
finite-dimensional real inner product space to itself has a fixed point. -/
theorem exists_fixedPoint_closedBall {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hmaps : MapsTo f (closedBall (0 : E) 1) (closedBall (0 : E) 1)) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  have h0 : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  -- a space with one point
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, h0, Subsingleton.elim _ _⟩
  by_contra! hne
  -- by compactness `f` moves every point of the ball by at least `δ > 0`
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn ⟨0, h0⟩
    (hf.sub continuousOn_id).norm
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedBall (0 : E) 1, δ ≤ ‖f x - x‖ :=
    ⟨‖f x₀ - x₀‖, norm_pos_iff.2 (sub_ne_zero.2 (hne x₀ hx₀)), fun x hx => hmin hx⟩
  have hε : 0 < δ / 3 := by positivity
  -- a continuous extension of `f` to the whole space, with values in the ball
  have hF : Continuous fun x => f (proj_fp x) :=
    hf.comp_continuous continuous_proj_fp proj_mem_fp
  -- a smooth map within `δ / 3` of the extension
  obtain ⟨g₀, hg₀, happ, -⟩ :=
    hF.exists_contDiff_approx 1 (ε := fun _ => δ / 3) continuous_const fun _ => hε
  have hnear : ∀ x ∈ closedBall (0 : E) 1, ‖g₀ x - f x‖ < δ / 3 := fun x hx => by
    have h := happ x
    rwa [proj_eq_fp hx, dist_eq_norm] at h
  have hpos : 0 < 1 + δ / 3 := by positivity
  have hnorm : ∀ x ∈ closedBall (0 : E) 1, ‖g₀ x‖ ≤ 1 + δ / 3 := fun x hx => by
    have h1 := norm_le_norm_add_norm_sub' (g₀ x) (f x)
    have h2 := mem_closedBall_zero_iff.1 (hmaps hx)
    have h3 := hnear x hx
    linarith
  -- divided by `1 + δ / 3` it maps the ball to itself, so it has a fixed point `x`
  obtain ⟨x, hx, hgx⟩ := exists_fixedPoint_of_contDiff_fp (g := fun x => (1 + δ / 3)⁻¹ • g₀ x)
    (contDiff_const.smul (by exact_mod_cast hg₀)) fun x hx => by
      show ‖(1 + δ / 3)⁻¹ • g₀ x‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
      exact hnorm x hx
  -- then `g₀ x = (1 + δ / 3) x`, so `f` moves `x` by less than `2 δ / 3`
  have hg₀x : g₀ x - x = (δ / 3) • x := by
    have h : g₀ x = (1 + δ / 3) • x := (inv_smul_eq_iff₀ hpos.ne').1 hgx
    rw [h, add_smul, one_smul, add_sub_cancel_left]
  have h1 : ‖g₀ x - x‖ ≤ δ / 3 := by
    rw [hg₀x, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.1 hx)
  have h2 := hnear x hx
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f x) (g₀ x) x
  rw [norm_sub_rev (f x) (g₀ x)] at h3
  linarith [hδf x hx]

end Skips
