import SkipsLean.Brouwer.FixedPoint
import SkipsLean.Literature.InvarianceOfDomain
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Invariance of domain

Papers: the skips paper (proof of Proposition A.32) and the absorb paper (proof of Proposition 4.6)
use invariance of domain: an injective continuous map of `ℝ^n` to itself is open.
`Literature/InvarianceOfDomain.lean` states it as the proposition `InvarianceOfDomain`. Here it is
proved, for every open subset of a finite-dimensional real normed space.

The proof derives it from Brouwer's fixed point theorem, after W. Kulpa (*Poincaré and domain
invariance theorem*, Acta Univ. Carolin. Math. Phys. 39, 1998) and T. Tao (*Brouwer's fixed point
and invariance of domain theorems, and Hilbert's fifth problem*, blog, 13 June 2011). Let `f`
be continuous and injective on the closed unit ball `B`. The inverse of `f` on the compact set
`f(B)` extends to a continuous map `G` of the whole space, with `G(f(0)) = 0`. By Brouwer's theorem
every continuous map on `f(B)` that stays within distance `1` of `G` has a zero. If `f(0)` were not
an interior point of `f(B)`, there would be points near `f(0)` outside `f(B)`, and one could change
`G` near `f(0)` to a map on `f(B)` without a zero. (Tao approximates `G` by a polynomial. Here it is
a smooth map.)
-/

namespace Skips

open Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The inverse of a continuous injective map of the closed unit ball extends to a continuous map
of the whole space (Tietze). -/
private theorem exists_leftInverse_id {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hinj : InjOn f (closedBall (0 : E) 1)) :
    ∃ G : E → E, Continuous G ∧ ∀ x ∈ closedBall (0 : E) 1, G (f x) = x := by
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : TietzeExtension E := TietzeExtension.of_tvs ℝ
  -- the ball is compact, so `f` is a closed embedding of it
  have he : IsClosedEmbedding ((closedBall (0 : E) 1).domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding hinj.injective
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' he
    (⟨Subtype.val, continuous_subtype_val⟩ : C(closedBall (0 : E) 1, E))
  exact ⟨G, G.continuous, fun x hx => congrFun hG ⟨x, hx⟩⟩

/-- Stability of the zero: a continuous map on `f(B)` within distance `1` of the inverse `G` of `f`
has a zero (Brouwer's theorem for `x ↦ x - h(f(x))`). -/
private theorem exists_zero_id {f G h : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hG : ∀ x ∈ closedBall (0 : E) 1, G (f x) = x)
    (hh : ContinuousOn h (f '' closedBall (0 : E) 1))
    (hGh : ∀ y ∈ f '' closedBall (0 : E) 1, ‖G y - h y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall (0 : E) 1, h y = 0 := by
  have hcont : ContinuousOn (fun x => x - h (f x)) (closedBall (0 : E) 1) :=
    continuousOn_id.sub (hh.comp hf (mapsTo_image f _))
  have hmaps : MapsTo (fun x => x - h (f x)) (closedBall (0 : E) 1) (closedBall (0 : E) 1) := by
    intro x hx
    have h1 := hGh (f x) (mem_image_of_mem f hx)
    rw [hG x hx] at h1
    exact mem_closedBall_zero_iff.2 h1
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_closedBall hcont hmaps
  exact ⟨f x, mem_image_of_mem f hx, sub_eq_self.1 hfix⟩

open MeasureTheory in
/-- A small perturbation without zeros: if the continuous map `G` has no zero on the compact set
`K₁`, then arbitrarily close to `G` there is a continuous map without a zero on `K₁` and on a
given sphere. -/
private theorem exists_perturbation_id {G : E → E} (hG : Continuous G) {K₁ : Set E}
    (hK₁ : IsCompact K₁) (h0 : ∀ y ∈ K₁, G y ≠ 0) (c : E) {ε : ℝ} (hε : 0 < ε) {η : ℝ}
    (hη : 0 < η) :
    ∃ Q : E → E, Continuous Q ∧ (∀ y, ‖G y - Q y‖ < η) ∧ (∀ y ∈ K₁, Q y ≠ 0) ∧
      ∀ y ∈ sphere c ε, Q y ≠ 0 := by
  -- `‖G‖ ≥ δ₁ > 0` on the compact set `K₁`
  obtain ⟨δ₁, hδ₁, hGδ⟩ := hK₁.exists_forall_le' (a := (0 : ℝ)) hG.norm.continuousOn
    fun y hy => norm_pos_iff.2 (h0 y hy)
  obtain ⟨δ, hδ, hδ₁', hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ η :=
    ⟨min δ₁ η, lt_min hδ₁ hη, min_le_left _ _, min_le_right _ _⟩
  -- a smooth map `P` within `δ / 2` of `G`
  obtain ⟨P, hP, hPG, -⟩ := hG.exists_contDiff_approx (ε := fun _ => δ / 2) 1 continuous_const
    fun _ => half_pos hδ
  -- the image of the sphere under `P` has measure zero, so it misses a small vector `v`
  obtain ⟨v, hv, hvP⟩ : ∃ v ∈ ball (0 : E) (δ / 2), v ∉ P '' sphere c ε := by
    borelize E
    let μ : Measure E := Measure.addHaar
    have hnull : μ (P '' sphere c ε) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        (hP.differentiable (by simp)).differentiableOn
        (Measure.addHaar_sphere_of_ne_zero μ c hε.ne')
    by_contra hcon
    push Not at hcon
    have hle := measure_mono_null (μ := μ) (show ball (0 : E) (δ / 2) ⊆ P '' sphere c ε from hcon)
      hnull
    exact (measure_ball_pos μ (0 : E) (half_pos hδ)).ne' hle
  rw [mem_ball_zero_iff] at hv
  -- `Q = P - v` is within `δ` of `G`
  have hclose : ∀ y, ‖G y - (P y - v)‖ < δ := by
    intro y
    have h1 := hPG y
    rw [dist_comm, dist_eq_norm] at h1
    calc ‖G y - (P y - v)‖ = ‖(G y - P y) + v‖ := by congr 1; abel
      _ ≤ ‖G y - P y‖ + ‖v‖ := norm_add_le _ _
      _ < δ := by linarith
  refine ⟨fun y => P y - v, hP.continuous.sub continuous_const,
    fun y => (hclose y).trans_le hδη, fun y hy hQ => ?_, fun y hy hQ => ?_⟩
  · -- on `K₁`: `‖G‖ ≥ δ`
    have h1 := hclose y
    have h2 : P y - v = 0 := hQ
    rw [h2, sub_zero] at h1
    linarith [hGδ y hy]
  · -- on the sphere: `v` is not a value of `P`
    exact hvP ⟨y, hy, sub_eq_zero.1 hQ⟩

omit [FiniteDimensional ℝ E] in
/-- The radial map `Φ(y) = c + max(ε / ‖y - c‖, 1) (y - c)`: it is continuous away from `c`, fixes
the points at distance at least `ε` from `c`, and sends the other points except `c` to the
sphere. -/
private theorem exists_radial_id (c : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : E → E, ContinuousOn Φ {c}ᶜ ∧ (∀ y, ε ≤ ‖y - c‖ → Φ y = y) ∧
      ∀ y, y ≠ c → ‖y - c‖ < ε → Φ y ∈ sphere c ε := by
  refine ⟨fun y => c + max (ε / ‖y - c‖) 1 • (y - c), ?_, fun y hy => ?_, fun y hyc hy => ?_⟩
  · have hsub : ContinuousOn (fun y : E => y - c) {c}ᶜ := continuousOn_id.sub continuousOn_const
    have hdiv : ContinuousOn (fun y : E => ε / ‖y - c‖) {c}ᶜ :=
      continuousOn_const.div hsub.norm fun y hy => norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
    exact continuousOn_const.add ((hdiv.sup continuousOn_const).smul hsub)
  · have h1 : max (ε / ‖y - c‖) 1 = 1 := max_eq_right (div_le_one_of_le₀ hy (norm_nonneg _))
    simp only [h1, one_smul, add_sub_cancel]
  · have hpos : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
    have h1 : max (ε / ‖y - c‖) 1 = ε / ‖y - c‖ := max_eq_left ((one_le_div hpos).2 hy.le)
    simp only [mem_sphere_iff_norm, h1]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hε hpos), div_mul_cancel₀ _ hpos.ne']

/-- **The main step:** a continuous injective map of the closed unit ball sends the center to an
interior point of the image. -/
theorem mem_interior_image_closedBall {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hinj : InjOn f (closedBall (0 : E) 1)) :
    f 0 ∈ interior (f '' closedBall (0 : E) 1) := by
  -- `G` extends the inverse of `f`, so `G(f(0)) = 0`
  obtain ⟨G, hG, hGf⟩ := exists_leftInverse_id hf hinj
  have hzero : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hK : IsCompact (f '' closedBall (0 : E) 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hf
  by_contra hint
  -- `‖G‖ ≤ 1/10` on a ball of radius `2ε` around `f(0)`
  obtain ⟨r, hr, hGr⟩ := Metric.continuous_iff.1 hG (f 0) (1 / 10) (by norm_num)
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ r := ⟨r / 2, half_pos hr, by linarith⟩
  -- a point `c ∉ f(B)` within `ε` of `f(0)`
  obtain ⟨c, hcε, hcK⟩ : ∃ c ∈ ball (f 0) ε, c ∉ f '' closedBall (0 : E) 1 := by
    by_contra hcon
    push Not at hcon
    exact hint (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (ball_mem_nhds _ hε) hcon))
  rw [mem_ball, dist_eq_norm] at hcε
  have hsmall : ∀ y, ‖y - c‖ ≤ ε → ‖G y‖ < 1 / 10 := by
    intro y hy
    have h1 : dist y (f 0) < r := by
      rw [dist_eq_norm]
      calc ‖y - f 0‖ ≤ ‖y - c‖ + ‖c - f 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < r := by linarith
    have h2 := hGr y h1
    rwa [hGf 0 hzero, dist_zero_right] at h2
  -- `G` has no zero on the compact set `K₁` of the points of `f(B)` at distance `≥ ε` from `c`
  have hK₁ : IsCompact (f '' closedBall (0 : E) 1 ∩ {y | ε ≤ ‖y - c‖}) :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hGK₁ : ∀ y ∈ f '' closedBall (0 : E) 1 ∩ {y | ε ≤ ‖y - c‖}, G y ≠ 0 := by
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩ h0
    rw [hGf x hx] at h0
    have h1 : ε ≤ ‖f x - c‖ := hy
    rw [h0, norm_sub_rev] at h1
    linarith
  -- a map `Q` close to `G` without a zero on `K₁` and on the sphere, and the radial map `Φ`
  obtain ⟨Q, hQ, hGQ, hQK₁, hQs⟩ :=
    exists_perturbation_id hG hK₁ hGK₁ c hε (η := 1 / 10) (by norm_num)
  obtain ⟨Φ, hΦ, hΦfar, hΦnear⟩ := exists_radial_id c hε
  have hne : ∀ y ∈ f '' closedBall (0 : E) 1, y ≠ c := fun y hy h => hcK (h ▸ hy)
  -- `Q ∘ Φ` is continuous on `f(B)` and within distance `1` of `G`, so it has a zero
  obtain ⟨y, hy, hy0⟩ := exists_zero_id (h := fun y => Q (Φ y)) hf hGf
    (hQ.comp_continuousOn (hΦ.mono hne)) (by
      intro y hy
      rcases le_or_gt ε ‖y - c‖ with hfar | hnear
      · rw [hΦfar y hfar]
        linarith [hGQ y]
      · have h1 := hsmall y hnear.le
        have h2 := hsmall (Φ y) (mem_sphere_iff_norm.1 (hΦnear y (hne y hy) hnear)).le
        calc ‖G y - Q (Φ y)‖ = ‖G y - G (Φ y) + (G (Φ y) - Q (Φ y))‖ := by
              rw [sub_add_sub_cancel]
          _ ≤ ‖G y‖ + ‖G (Φ y)‖ + ‖G (Φ y) - Q (Φ y)‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
          _ ≤ 1 := by linarith [hGQ (Φ y)])
  -- but `Φ` sends `f(B)` into `K₁` and the sphere, where `Q` has no zero
  rcases le_or_gt ε ‖y - c‖ with hfar | hnear
  · have h1 : Q (Φ y) = 0 := hy0
    rw [hΦfar y hfar] at h1
    exact hQK₁ y ⟨hy, hfar⟩ h1
  · exact hQs (Φ y) (hΦnear y (hne y hy) hnear) hy0

/-- **Invariance of domain:** the image of an open set under a map that is continuous and injective
on it is open, in a finite-dimensional real normed space. -/
theorem isOpen_image_of_injOn {f : F → F} {U : Set F} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  -- linear coordinates `e : F ≃ ℝ^n` with the Euclidean norm
  let e := toEuclidean (E := F)
  -- a small ball of `ℝ^n` around `0` is sent into `U` by `w ↦ x + e⁻¹(w)`
  have hcont : Continuous fun w => x + e.symm w := continuous_const.add e.symm.continuous
  have hnhds : (fun w => x + e.symm w) ⁻¹' U ∈ 𝓝 0 :=
    (hU.preimage hcont).mem_nhds (by simpa using hx)
  obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  -- the map `A(z) = x + e⁻¹(s z)` sends the closed unit ball into `U`
  let A := fun z => x + e.symm (s • z)
  have hA : Continuous A := hcont.comp (continuous_const_smul s)
  have hAU : MapsTo A (closedBall 0 1) U := by
    intro z hz
    refine hsU (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.1 hz)
  have hAinj : Function.Injective A := by
    intro z w h
    exact smul_right_injective _ hs.ne' (e.symm.injective (add_left_cancel h))
  -- the main step for `z ↦ e(f(A(z)))`
  have hmain := mem_interior_image_closedBall (f := fun z => e (f (A z)))
    (e.continuous.comp_continuousOn (hf.comp hA.continuousOn hAU))
    fun z hz w hw h => hAinj (hinj (hAU hz) (hAU hw) (e.injective h))
  have hA0 : A 0 = x := by simp [A]
  have hpre := e.continuous.continuousAt.preimage_mem_nhds (x := f x)
    (by simpa only [hA0] using mem_interior_iff_mem_nhds.1 hmain)
  refine Filter.mem_of_superset hpre ?_
  rintro y ⟨z, hz, hzy⟩
  exact ⟨A z, hAU hz, e.injective hzy⟩

/-- **Invariance of domain, second form:** a map that is continuous and injective on an open set is
a homeomorphism of this set onto its image, and the image is open. -/
theorem isOpenEmbedding_domRestrict_of_injOn {f : F → F} {U : Set F} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpenEmbedding (U.domRestrict f) := by
  refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hf)
    hinj.injective fun V hV => ?_
  -- an open subset `V` of `U` is open in `F`, and `f` is injective on it
  have himage : U.domRestrict f '' V = f '' (Subtype.val '' V) := by
    rw [image_image]
    rfl
  have hsub : Subtype.val '' V ⊆ U := Subtype.coe_image_subset U V
  rw [himage]
  exact isOpen_image_of_injOn (hU.isOpenMap_subtype_val V hV) (hf.mono hsub) (hinj.mono hsub)

/-- The proposition `InvarianceOfDomain` holds in every dimension. -/
theorem invarianceOfDomain (n : Type*) [Fintype n] : InvarianceOfDomain n := by
  intro f hf hinj V hV
  exact isOpen_image_of_injOn hV hf.continuousOn hinj.injOn

end Skips
