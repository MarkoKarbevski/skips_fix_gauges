import SkipsLean.Generic.AnalyticZeroSet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Almost all weights

Paper: the theorems hold "for almost all weights". The weights that they leave out are zeros of a
function that is analytic and not zero everywhere, such as an entry of a matrix or the determinant
of a square block.

* `ae_ne_zero`: an analytic function that is not zero everywhere is not zero at almost all weights.
* `ae_apply_ne_zero`: a linear function of the weights, such as one of their entries.
* `ae_det_ne_zero`: the determinant of a square block of the weights.
-/

namespace GraphNets

open MeasureTheory

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]

/-- An analytic function of the weights that is not zero everywhere is not zero at almost all
weights. -/
theorem ae_ne_zero {f : P → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) {p₀ : P} (h : f p₀ ≠ 0) :
    ∀ᵐ θ ∂μ, f θ ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using Skips.measure_zeroSet_of_analytic μ hf ⟨p₀, h⟩

/-- A linear function of the weights is not zero at almost all weights, unless it is zero
everywhere. -/
theorem ae_apply_ne_zero (l : P →ₗ[ℝ] ℝ) {p₀ : P} (h : l p₀ ≠ 0) : ∀ᵐ θ ∂μ, l θ ≠ 0 :=
  ae_ne_zero μ ((LinearMap.toContinuousLinearMap l).analyticOnNhd _) h

/-- A square block of the weights is invertible at almost all weights, if it is for some weights. -/
theorem ae_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m] (L : P →ₗ[ℝ] Matrix m m ℝ) {p₀ : P}
    (h : (L p₀).det ≠ 0) : ∀ᵐ θ ∂μ, (L θ).det ≠ 0 := by
  refine ae_ne_zero μ (f := fun θ => (L θ).det) ?_ h
  simp only [Matrix.det_apply']
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul ?_
  refine Finset.analyticOnNhd_fun_prod _ fun i _ => ?_
  let l : P →ₗ[ℝ] ℝ := (LinearMap.proj i ∘ₗ LinearMap.proj (σ i)) ∘ₗ L
  exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _

end GraphNets
