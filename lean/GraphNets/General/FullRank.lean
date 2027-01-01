import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Kernels and blocks of full rank

* `le_finrank_ker`: directions `η` with `L η = 0` are redundant if the network reads only `L θ`.
  This counts them.
* `exists_mulVec_eq`: a matrix with an invertible square block reaches every column. By
  `ae_volume_det_ne_zero` almost all matrices with at least as many columns as rows have one.
-/

namespace GraphNets

open Matrix

/-- The kernel of a linear map has at least the dimension of the space minus the number of
conditions. -/
theorem le_finrank_ker {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (L : V →ₗ[ℝ] W) :
    Module.finrank ℝ V ≤ Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ W := by
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range L)
  omega

/-- If the columns `f` of `M` are an invertible block, every column `y` is `M u` for a `u`. -/
theorem exists_mulVec_eq {ε d : Type*} [Fintype ε] [Fintype d] [DecidableEq ε] {M : Matrix ε d ℝ}
    (f : ε ↪ d) (h : (M.submatrix id f).det ≠ 0) (y : ε → ℝ) : ∃ u, M *ᵥ u = y := by
  refine ⟨Function.extend f ((M.submatrix id f)⁻¹ *ᵥ y) 0, ?_⟩
  have h1 : M *ᵥ Function.extend f ((M.submatrix id f)⁻¹ *ᵥ y) 0
      = M.submatrix id f *ᵥ ((M.submatrix id f)⁻¹ *ᵥ y) := by
    funext e
    refine (Fintype.sum_of_injective f f.injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · simp [Function.extend_apply' _ _ _ hi]
    · simp [f.injective.extend_apply]
  rw [h1, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), one_mulVec]

end GraphNets
