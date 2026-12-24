import SkipsLean.Imports
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Lagrange

/-!
# No continuously differentiable retraction of a ball onto its sphere

The first step of the proof of invariance of domain (`Brouwer/InvarianceOfDomain.lean`), which the
skips paper (Proposition A.32) and the absorb paper (Proposition 4.6) use.

The proof is that of J. Milnor (*Analytic proofs of the "hairy ball theorem" and the Brouwer fixed
point theorem*, Amer. Math. Monthly 85, 1978) in the form of C. A. Rogers (*A less strange version
of Milnor's proof of Brouwer's fixed-point theorem*, Amer. Math. Monthly 87, 1980). Let `r` be a
retraction of the closed unit ball `B` onto the sphere, and `f_t(x) = (1 - t) x + t r(x)` for `t`
in `[0, 1]`. The map `f_t` sends `B` to itself and fixes the sphere. For small `t` it is a
bijection of `B` with a positive Jacobian determinant, so `∫_B det Df_t` is the volume of `B`. This
integral is a polynomial in `t`, so it is the volume of `B` for every `t`. For `t = 1` the
determinant vanishes on the open ball, since `‖r(x)‖ = 1` there. So the volume of `B` would be `0`.
-/

namespace Skips

open Metric Set
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `det (1 + t A)` is a polynomial in `t` of degree at most the dimension. -/
private lemma exists_polynomial_det_nr (A : E →L[ℝ] E) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ Module.finrank ℝ E ∧
      ∀ t : ℝ, P.eval t = (1 + t • A).det := by
  classical
  -- `M` is the matrix of `A` in a basis of `E`
  let b := Module.finBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨Matrix.det ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C
    + (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).map Polynomial.C),
    ?_, fun t => ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M 1
  · -- both sides are the determinant of the matrix `1 + t M`
    have h1 : LinearMap.toMatrix b b ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = t • M + 1 := by
      have h2 : ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = t • (A : E →ₗ[ℝ] E) + LinearMap.id := by
        ext x
        simp [add_comm]
      rw [h2, map_add, map_smul, LinearMap.toMatrix_id]
    change _ = LinearMap.det ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E)
    rw [← LinearMap.det_toMatrix b, h1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring

/-- The determinant of `1 + A` is not zero if `‖A‖ < 1`. -/
private lemma det_one_add_ne_zero_nr {A : E →L[ℝ] E} (hA : ‖A‖ < 1) : (1 + A).det ≠ 0 := by
  intro h0
  -- otherwise `1 + A` has a kernel vector `x ≠ 0`, and `‖x‖ = ‖A x‖ < ‖x‖`
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.bot_lt_ker_of_det_eq_zero (f := ((1 + A : E →L[ℝ] E) : E →ₗ[ℝ] E)) h0).ne'
  have h1 : x + A x = 0 := by simpa using hx
  have h2 : ‖x‖ = ‖A x‖ := by simpa using congrArg norm (eq_neg_of_add_eq_zero_left h1)
  have h3 : ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
  have h4 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  nlinarith

/-- The determinant of `1 + A` is positive if `‖A‖ < 1`. -/
private lemma det_one_add_pos_nr {A : E →L[ℝ] E} (hA : ‖A‖ < 1) : 0 < (1 + A).det := by
  by_contra hneg
  -- `s ↦ det (1 + s A)` is continuous, `1` at `0`, and would vanish somewhere on `[0, 1]`
  have hc : Continuous fun s : ℝ => (1 + s • A).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h0 : (1 + (0 : ℝ) • A).det = 1 := by
    rw [zero_smul, add_zero]
    exact LinearMap.det_id
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Icc ((1 + (1 : ℝ) • A).det) ((1 + (0 : ℝ) • A).det) from
      ⟨by rw [one_smul]; exact not_lt.1 hneg, by rw [h0]; exact zero_le_one⟩)
  refine det_one_add_ne_zero_nr (A := s • A) ?_ hs0
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  nlinarith [hs.2, norm_nonneg A]

/-- For small `t`, the map `x ↦ x + t g(x)` is onto the ball, if `g` is Lipschitz on the ball and
zero on the sphere. -/
private lemma surjOn_nr [Nontrivial E] {g : E → E} {K : NNReal}
    (hg : LipschitzOnWith K g (closedBall (0 : E) 1)) (h0 : ∀ x ∈ sphere (0 : E) 1, g x = 0)
    {t : ℝ} (ht : 0 ≤ t) (htK : t * K < 1) :
    SurjOn (fun x => x + t • g x) (closedBall (0 : E) 1) (closedBall (0 : E) 1) := by
  classical
  intro y hy
  -- `G` is `g` on the ball and `0` outside
  let G : E → E := fun x => if x ∈ closedBall (0 : E) 1 then g x else 0
  -- a bound of `g` at a point of the ball by its distance to the sphere
  have hd : ∀ x ∈ closedBall (0 : E) 1, ‖g x‖ ≤ K * (1 - ‖x‖) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    obtain ⟨w, hw, hxw⟩ : ∃ w : E, ‖w‖ = 1 ∧ ‖x‖ • w = x := by
      by_cases hx0 : x = 0
      · obtain ⟨w, hw⟩ := exists_norm_eq E zero_le_one
        exact ⟨w, hw, by simp [hx0]⟩
      · have := norm_ne_zero_iff.2 hx0
        exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, this], by rw [smul_smul, mul_inv_cancel₀ this,
          one_smul]⟩
    have h1 := hg.norm_sub_le hx (mem_closedBall_zero_iff.2 hw.le)
    have h2 : ‖x - w‖ = 1 - ‖x‖ := by
      have h3 : x - w = (‖x‖ - 1) • w := by rw [sub_smul, one_smul, hxw]
      rw [h3, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    rwa [h0 w (mem_sphere_zero_iff_norm.2 hw), sub_zero, h2] at h1
  -- so `G` is Lipschitz on the whole space
  have hio : ∀ x ∈ closedBall (0 : E) 1, ∀ z ∉ closedBall (0 : E) 1, ‖g x‖ ≤ K * ‖x - z‖ := by
    intro x hx z hz
    have hz1 : 1 < ‖z‖ := by simpa using hz
    refine (hd x hx).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    have := norm_sub_norm_le z x
    rw [norm_sub_rev] at this
    linarith
  have hG : ∀ x z, ‖G x - G z‖ ≤ K * ‖x - z‖ := by
    intro x z
    by_cases hx : x ∈ closedBall (0 : E) 1 <;> by_cases hz : z ∈ closedBall (0 : E) 1
    · simpa only [G, ite_eq_left hx, ite_eq_left hz] using hg.norm_sub_le hx hz
    · simpa only [G, ite_eq_left hx, ite_eq_right hz, sub_zero] using hio x hx z hz
    · simpa only [G, ite_eq_right hx, ite_eq_left hz, zero_sub, norm_neg, norm_sub_rev x z]
        using hio z hz x hx
    · simp only [G, ite_eq_right hx, ite_eq_right hz, sub_zero, norm_zero]
      positivity
  -- the contraction `x ↦ y - t G(x)` has a fixed point `x`
  have hcontr : ContractingWith (t.toNNReal * K) fun x => y - t • G x := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    · rw [← NNReal.coe_lt_coe]
      simpa [Real.coe_toNNReal t ht] using htK
    · rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal t ht]
      have h1 : y - t • G x - (y - t • G z) = -(t • (G x - G z)) := by
        rw [smul_sub]; abel
      rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hG x z) ht
  have hfix : y - t • G (hcontr.fixedPoint _) = hcontr.fixedPoint _ := hcontr.fixedPoint_isFixedPt
  generalize hcontr.fixedPoint _ = x at hfix
  -- it lies in the ball, since `G = 0` outside
  by_cases hx : x ∈ closedBall (0 : E) 1
  · refine ⟨x, hx, ?_⟩
    simp only [G, ite_eq_left hx] at hfix
    change x + t • g x = y
    rw [eq_comm, ← sub_eq_iff_eq_add]
    exact hfix
  · exfalso
    simp only [G, ite_eq_right hx, smul_zero, sub_zero] at hfix
    exact hx (hfix ▸ hy)

/-- For small `t`, the integral of the Jacobian determinant of `x ↦ x + t g(x)` over the ball is the
volume of the ball. -/
private lemma integral_det_nr [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {g : E → E}
    {D : E → E →L[ℝ] E} {K : NNReal}
    (hD : ∀ x ∈ closedBall (0 : E) 1, HasFDerivAt g (D x) x)
    (hDK : ∀ x ∈ closedBall (0 : E) 1, ‖D x‖ ≤ K)
    (hg : LipschitzOnWith K g (closedBall (0 : E) 1)) (h0 : ∀ x ∈ sphere (0 : E) 1, g x = 0)
    (h1 : ∀ x ∈ closedBall (0 : E) 1, ‖x + g x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htK : t * K < 1) :
    ∫ x in closedBall (0 : E) 1, (1 + t • D x).det = volume.real (closedBall (0 : E) 1) := by
  -- the map sends the ball to itself, since `x + t g(x) = (1 - t) x + t (x + g(x))`
  have hmaps : MapsTo (fun x => x + t • g x) (closedBall (0 : E) 1) (closedBall (0 : E) 1) := by
    intro x hx
    have h2 : (1 - t) • x + t • (x + g x) ∈ closedBall (0 : E) 1 :=
      convex_closedBall (0 : E) 1 hx (mem_closedBall_zero_iff.2 (h1 x hx)) (by linarith) ht
        (by ring)
    have h3 : x + t • g x = (1 - t) • x + t • (x + g x) := by module
    change x + t • g x ∈ closedBall (0 : E) 1
    rwa [h3]
  -- it is injective on the ball
  have hinj : InjOn (fun x => x + t • g x) (closedBall (0 : E) 1) := by
    intro x hx z hz hxz
    dsimp only at hxz
    have h2 : x - z = -(t • (g x - g z)) := by
      rw [smul_sub, ← sub_eq_zero]
      rw [← sub_eq_zero] at hxz
      rw [← hxz]; abel
    have h3 : ‖x - z‖ = t * ‖g x - g z‖ := by
      conv_lhs => rw [h2]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    have h4 := mul_le_mul_of_nonneg_left (hg.norm_sub_le hx hz) ht
    by_contra hne
    have h5 : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  have himg := (surjOn_nr hg h0 ht htK).image_eq_of_mapsTo hmaps
  -- change of variables
  have hder : ∀ x ∈ closedBall (0 : E) 1,
      HasFDerivWithinAt (fun x => x + t • g x) (1 + t • D x) (closedBall (0 : E) 1) x :=
    fun x hx => ((hasFDerivAt_id x).add ((hD x hx).const_smul t)).hasFDerivWithinAt
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_closedBall (x := (0 : E)) (ε := 1)) hder hinj fun _ => (1 : ℝ)
  rw [himg] at hcv
  simp only [smul_eq_mul, mul_one, integral_const, measureReal_restrict_apply_univ] at hcv
  rw [hcv]
  -- the determinant is positive
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  refine (abs_of_pos (det_one_add_pos_nr ?_)).symm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left (hDK x hx) ht).trans_lt htK

/-- The integral of `det (1 + t D(x))` over the ball is a polynomial in `t`. So if it is a constant
`c` for all small `t ≥ 0`, it is `c` for `t = 1`. -/
private lemma integral_det_one_nr [MeasurableSpace E] [BorelSpace E]
    {D : E → E →L[ℝ] E} (hD : ContinuousOn D (closedBall (0 : E) 1)) {c δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ δ → ∫ x in closedBall (0 : E) 1, (1 + t • D x).det = c) :
    ∫ x in closedBall (0 : E) 1, (1 + D x).det = c := by
  classical
  -- `n + 1` different nodes in `[0, δ]`
  let s : Finset ℕ := Finset.range (Module.finrank ℝ E + 1)
  let v : ℕ → ℝ := fun i => δ / (i + 1)
  have hv : Set.InjOn v s := by
    intro i _ j _ hij
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : δ / ((i : ℝ) + 1) = δ / (j + 1) := hij
    rw [div_eq_div_iff hi hj] at h2
    have h3 := mul_left_cancel₀ hδ.ne' h2
    exact_mod_cast (add_right_cancel h3).symm
  have hv0 : ∀ i, 0 ≤ v i := fun i => by positivity
  have hvδ : ∀ i, v i ≤ δ := fun i => div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) i])
  -- interpolation at the nodes, with coefficients that do not depend on the linear map
  let l : ℕ → ℝ := fun i => (Lagrange.basis s v i).eval 1
  have hint : ∀ A : E →L[ℝ] E, (1 + A).det = ∑ i ∈ s, l i * (1 + v i • A).det := by
    intro A
    obtain ⟨P, hP, hPe⟩ := exists_polynomial_det_nr A
    have hdeg : P.degree < s.card := by
      rw [Finset.card_range]
      exact (Polynomial.degree_le_of_natDegree_le hP).trans_lt
        (by exact_mod_cast Nat.lt_succ_self _)
    have h1 := congrArg (Polynomial.eval 1) (Lagrange.eq_interpolate hv hdeg)
    rw [hPe 1, one_smul, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hPe, mul_comm]
  have hl : ∑ i ∈ s, l i = 1 := by
    have h1 := congrArg (Polynomial.eval 1)
      (Lagrange.sum_basis hv (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)))
    rwa [Polynomial.eval_finsetSum, Polynomial.eval_one] at h1
  -- integrate the interpolation formula
  have hi : ∀ i ∈ s, IntegrableOn (fun x => l i * (1 + v i • D x).det) (closedBall (0 : E) 1) := by
    intro i _
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_
    exact continuousOn_const.mul (ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add (hD.const_smul (v i))))
  calc ∫ x in closedBall (0 : E) 1, (1 + D x).det
      = ∫ x in closedBall (0 : E) 1, ∑ i ∈ s, l i * (1 + v i • D x).det := by
        simp only [← hint]
    _ = ∑ i ∈ s, l i * ∫ x in closedBall (0 : E) 1, (1 + v i • D x).det := by
        rw [integral_finsetSum _ hi]
        simp only [integral_const_mul]
    _ = c := by
        simp only [h _ (hv0 _) (hvδ _)]
        rw [← Finset.sum_mul, hl, one_mul]

/-- If `‖r‖ = 1` near `x`, the derivative of `r` at `x` has determinant zero. -/
private lemma det_eq_zero_nr {r : E → E} {R : E →L[ℝ] E} {x : E} (hr : HasFDerivAt r R x)
    (h1 : ∀ᶠ z in nhds x, ‖r z‖ = 1) : R.det = 0 := by
  by_contra hne
  -- `R` is onto, so `R v = r(x)` for some `v`
  have hu : IsUnit (R : E →ₗ[ℝ] E) := by
    rw [LinearMap.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 hne
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 hu).2 (r x)
  -- the derivative of `‖r‖² = 1` in the direction `v` is `2 ⟪r(x), R v⟫ = 2 ‖r(x)‖²`
  have h2 := hr.norm_sq
  have h3 : HasFDerivAt (fun z => ‖r z‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [h1] with z hz
    rw [hz, one_pow]
  have h4 := DFunLike.congr_fun (h2.unique h3) v
  have h5 : R v = r x := hv
  simp [h5, h1.self_of_nhds] at h4

/-- **The sphere is not a continuously differentiable retract of the ball:** no map that is `C¹` on
an open set around the closed unit ball sends the ball to the sphere and fixes the sphere. -/
theorem not_exists_retraction_sphere [Nontrivial E] {U : Set E} (hU : IsOpen U)
    (hB : closedBall (0 : E) 1 ⊆ U) {r : E → E} (hr : ContDiffOn ℝ 1 r U)
    (h1 : ∀ x ∈ closedBall (0 : E) 1, ‖r x‖ = 1) (h2 : ∀ x ∈ sphere (0 : E) 1, r x = x) :
    False := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  -- `g = r - id` and its derivative `D`
  let g : E → E := fun x => r x - x
  let D : E → E →L[ℝ] E := fun x => fderiv ℝ r x - 1
  have hrd : ∀ x ∈ closedBall (0 : E) 1, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hB hx))).hasFDerivAt
  have hgd : ∀ x ∈ closedBall (0 : E) 1, HasFDerivAt g (D x) x := fun x hx =>
    (hrd x hx).sub (hasFDerivAt_id x)
  have hDc : ContinuousOn D (closedBall (0 : E) 1) :=
    ((hr.continuousOn_fderiv_of_isOpen hU le_rfl).mono hB).sub continuousOn_const
  -- `D` is bounded on the ball by some `K`, so `g` is Lipschitz there
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hDc
  let K : NNReal := C.toNNReal
  have hDK : ∀ x ∈ closedBall (0 : E) 1, ‖D x‖ ≤ K := fun x hx =>
    (hC x hx).trans (Real.le_coe_toNNReal C)
  have hgK : LipschitzOnWith K g (closedBall (0 : E) 1) :=
    Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx => (hgd x hx).hasFDerivWithinAt) (fun x hx => by exact_mod_cast hDK x hx)
      (convex_closedBall 0 1)
  -- the integral of `det (1 + t D)` is the volume of the ball for `0 ≤ t ≤ 1 / (K + 2)`
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / ((K : ℝ) + 2) →
      ∫ x in closedBall (0 : E) 1, (1 + t • D x).det = volume.real (closedBall (0 : E) 1) := by
    intro t ht htK
    rw [le_div_iff₀ (by positivity)] at htK
    refine integral_det_nr hgd hDK hgK (fun x hx => ?_) (fun x hx => ?_) ht (by nlinarith) ?_
    · change r x - x = 0
      rw [h2 x hx, sub_self]
    · change ‖x + (r x - x)‖ ≤ 1
      rw [add_sub_cancel, h1 x hx]
    · rcases ht.eq_or_lt with rfl | hpos
      · simp
      · nlinarith
  -- hence also for `t = 1`
  have hone := integral_det_one_nr hDc (by positivity) hsmall
  -- but there the determinant is zero on the open ball
  have hzero : ∫ x in closedBall (0 : E) 1, (1 + D x).det = 0 := by
    have hae : closedBall (0 : E) 1 =ᵐ[volume] ball (0 : E) 1 :=
      (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1).le
        measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    rw [setIntegral_congr_set hae]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have h3 : 1 + D x = fderiv ℝ r x := add_sub_cancel _ _
    rw [h3]
    refine det_eq_zero_nr (hrd x (ball_subset_closedBall hx)) ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact h1 z (ball_subset_closedBall hz)
  -- so the volume of the ball would be zero
  have hpos : 0 < volume.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
      measure_closedBall_lt_top.ne
  rw [hzero] at hone
  exact hpos.ne hone

end Skips
