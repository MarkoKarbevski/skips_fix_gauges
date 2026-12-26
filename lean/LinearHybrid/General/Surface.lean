import HyperLatent.General.Identifiable
import HyperLatent.General.Generic

/-!
# Surfaces of symmetries

Paper, Appendix C, "Local identifiability": "near almost all weights `θ` the weights with the
function of `θ` form a submanifold whose dimension is `Params` minus the functional dimension. The
maps of this paper near the identity already give a submanifold of this dimension. So no other
weights near `θ` have the same function."

* `Surface R n e`: among the points with the property `R` there is a surface of dimension `n`
  through `e`, the image of a neighborhood of `0` in `ℝⁿ` under a map with an injective derivative.
* `Surface.of_leftInverse`: how we find such surfaces. The parameters `m` of a map near the identity
  can be read off linearly from the image `φ m` of `e`: a factor `1 + m` of a column of a matrix is
  a quotient of two entries. So the derivative of `φ` is injective.
-/

namespace LinearHybrid

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A surface of dimension `n` through `e`** in the set of the points with the property `R`: a map
`φ` on `ℝⁿ` with `φ 0 = e`, a strict derivative at `0` that is injective, and values with the
property `R` near `0`. -/
def Surface (R : E → Prop) (n : ℕ) (e : E) : Prop :=
  ∃ (φ : (Fin n → ℝ) → E) (φ' : (Fin n → ℝ) →L[ℝ] E), HasStrictFDerivAt φ φ' 0 ∧ φ 0 = e
    ∧ Function.Injective φ' ∧ ∀ᶠ m in 𝓝 0, R (φ m)

/-- A larger set contains the same surfaces. -/
theorem Surface.mono {R R' : E → Prop} {n : ℕ} {e : E} (h : Surface R n e) (hR : ∀ x, R x → R' x) :
    Surface R' n e := by
  obtain ⟨φ, φ', h1, h2, h3, h4⟩ := h
  exact ⟨φ, φ', h1, h2, h3, h4.mono fun m hm => hR _ hm⟩

/-- **A surface from parameters that can be read off:** let `φ` be an analytic map on a space `M` of
dimension `n` with `φ 0 = e` and values with the property `R` near `0`, and let a linear map `ψ`
give back the parameters, `ψ (φ m) = ψ e + m` near `0`. -/
theorem Surface.of_leftInverse [FiniteDimensional ℝ E] {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [FiniteDimensional ℝ M] {R : E → Prop} {n : ℕ} {e : E}
    (hn : Module.finrank ℝ M = n) {φ : M → E} (h : AnalyticAt ℝ φ 0) (h0 : φ 0 = e)
    (ψ : E →ₗ[ℝ] M) (hψ : ∀ᶠ m in 𝓝 0, ψ (φ m) = ψ e + m) (hR : ∀ᶠ m in 𝓝 0, R (φ m)) :
    Surface R n e := by
  -- coordinates on `M`
  let c : (Fin n → ℝ) ≃L[ℝ] M := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_fin_fun, hn])
  have h1 : HasStrictFDerivAt φ (fderiv ℝ φ 0) (c 0) := by
    rw [map_zero]
    exact h.hasStrictFDerivAt
  have hc : Tendsto c (𝓝 0) (𝓝 0) := by
    have := c.continuous.tendsto 0
    rwa [map_zero] at this
  refine ⟨φ ∘ c, (fderiv ℝ φ 0).comp (c : (Fin n → ℝ) →L[ℝ] M), h1.comp 0 c.hasStrictFDerivAt, ?_,
    ?_, hc.eventually hR⟩
  · rw [Function.comp_apply, map_zero, h0]
  -- `ψ ∘ φ'` is the identity
  have h2 : ∀ m, ψ (fderiv ℝ φ 0 m) = m := by
    let ψ' : E →L[ℝ] M := LinearMap.toContinuousLinearMap ψ
    have h3 : HasFDerivAt (fun m => ψ' (φ m)) (ψ'.comp (fderiv ℝ φ 0)) 0 :=
      ψ'.hasFDerivAt.comp 0 h.differentiableAt.hasFDerivAt
    have h4 : HasFDerivAt (fun m : M => ψ' (φ m)) (ContinuousLinearMap.id ℝ M) 0 :=
      ((hasFDerivAt_id (0 : M)).const_add (ψ e)).congr_of_eventuallyEq hψ
    exact fun m => DFunLike.congr_fun (h3.unique h4) m
  exact fun m m' hm => c.injective ((h2 _).symm.trans ((congrArg ψ hm).trans (h2 _)))

end LinearHybrid
