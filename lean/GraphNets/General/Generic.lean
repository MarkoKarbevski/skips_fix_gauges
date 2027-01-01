import GraphNets.General.Volume
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# More on the weights of a network

* `haarVolume_piFamily`: the volume on a product of a family of spaces of weights.
* `ae_volume_mul_apply_ne_zero`: an entry of a product of two matrices of weights is not zero at
  almost all weights.
* `contDiffAt_mul_apply`, `contDiffAt_vecMul_apply`, `contDiffAt_inv_apply`: the entries of products
  and inverses of matrices are smooth in the entries of these matrices.
* `exists_combinations`: a sum `∑ w e • v e` only depends on as many numbers as there are linearly
  independent `v e`.
-/

namespace GraphNets

open Matrix MeasureTheory

/-- The volume on a product of a finite family of spaces of weights. -/
instance haarVolume_piFamily {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, MeasureSpace (E i)] [h : ∀ i, HaarVolume (E i)] :
    HaarVolume ((i : ι) → E i) := by
  have := fun i => (h i).borel
  have := fun i => (h i).countable
  have := fun i => (h i).finite
  have := fun i => (h i).haar
  exact ⟨Pi.borelSpace, inferInstance, Measure.pi.sigmaFinite _, Measure.pi.isAddHaarMeasure _⟩

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasureSpace P] [hP : HaarVolume P]

/-- An entry of a product of two matrices of weights is not zero at almost all weights, if it is not
zero for some weights. -/
theorem ae_volume_mul_apply_ne_zero {m n o : Type*} [Fintype n] (L : P →ₗ[ℝ] Matrix m n ℝ)
    (L' : P →ₗ[ℝ] Matrix n o ℝ) (i : m) (j : o) {p₀ : P} (h : (L p₀ * L' p₀) i j ≠ 0) :
    ∀ᵐ θ : P, (L θ * L' θ) i j ≠ 0 := by
  have := hP.borel
  have := hP.haar
  refine ae_ne_zero volume (f := fun θ => (L θ * L' θ) i j) ?_ h
  simp only [Matrix.mul_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun k _ => .mul ?_ ?_
  · let l : P →ₗ[ℝ] ℝ := (LinearMap.proj k ∘ₗ LinearMap.proj i) ∘ₗ L
    exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _
  · let l : P →ₗ[ℝ] ℝ := (LinearMap.proj j ∘ₗ LinearMap.proj k) ∘ₗ L'
    exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _

end

/-- The entries of a product of matrices are smooth, if those of the matrices are. -/
theorem contDiffAt_mul_apply {P l m o : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype m]
    {n : WithTop ℕ∞} {M : P → Matrix l m ℝ} {N : P → Matrix m o ℝ} {θ : P}
    (hM : ∀ i j, ContDiffAt ℝ n (fun q => M q i j) θ)
    (hN : ∀ i j, ContDiffAt ℝ n (fun q => N q i j) θ) (i : l) (j : o) :
    ContDiffAt ℝ n (fun q => (M q * N q) i j) θ := by
  simp only [Matrix.mul_apply]
  exact .sum fun k _ => (hM i k).mul (hN k j)

/-- The entries of a row times a matrix are smooth, if those of the row and of the matrix are. -/
theorem contDiffAt_vecMul_apply {P m o : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype m]
    {n : WithTop ℕ∞} {v : P → m → ℝ} {N : P → Matrix m o ℝ} {θ : P}
    (hv : ∀ i, ContDiffAt ℝ n (fun q => v q i) θ)
    (hN : ∀ i j, ContDiffAt ℝ n (fun q => N q i j) θ) (j : o) :
    ContDiffAt ℝ n (fun q => (v q ᵥ* N q) j) θ := by
  simp only [vecMul, dotProduct]
  exact .sum fun k _ => (hv k).mul (hN k j)

/-- The entries of the inverse of an invertible matrix are smooth, if those of the matrix are. -/
theorem contDiffAt_inv_apply {P m : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype m]
    [DecidableEq m] {n : WithTop ℕ∞} {M : P → Matrix m m ℝ} {θ : P}
    (hM : ∀ i j, ContDiffAt ℝ n (fun q => M q i j) θ) (h : (M θ).det ≠ 0) (i j : m) :
    ContDiffAt ℝ n (fun q => (M q)⁻¹ i j) θ := by
  have hdet : ∀ N : P → Matrix m m ℝ, (∀ i j, ContDiffAt ℝ n (fun q => N q i j) θ) →
      ContDiffAt ℝ n (fun q => (N q).det) θ := fun N hN => by
    simp only [Matrix.det_apply']
    exact .sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hN (σ i) i)
  have e : (fun q => (M q)⁻¹ i j)
      = fun q => ((M q).det)⁻¹ * ((M q).updateRow j (Pi.single i 1)).det := by
    funext q
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [e]
  refine ((hdet M hM).inv h).mul (hdet _ fun i' j' => ?_)
  by_cases hi : i' = j
  · subst hi
    simpa only [Matrix.updateRow_self] using contDiffAt_const
  · simpa only [Matrix.updateRow_ne hi] using hM i' j'

/-- **Combinations of given vectors:** there are linear functions `g` of the coefficients `w`, as
many as the vectors `v e` have linearly independent ones, which can take all values, and which are
all zero if and only if `∑ w e • v e = 0`. -/
theorem exists_combinations {η W : Type*} [Fintype η] [AddCommGroup W] [Module ℝ W] (v : η → W) :
    ∃ g : (η → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range v))) → ℝ),
      Function.Surjective g ∧ ∀ w, g w = 0 ↔ ∑ e, w e • v e = 0 := by
  have hr : LinearMap.range (Fintype.linearCombination ℝ v) = Submodule.span ℝ (Set.range v) :=
    Fintype.range_linearCombination ℝ v
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let b := Module.finBasis ℝ (Submodule.span ℝ (Set.range v))
  let L : (η → ℝ) →ₗ[ℝ] Submodule.span ℝ (Set.range v) :=
    (Fintype.linearCombination ℝ v).codRestrict _ fun w => hr.le ⟨w, rfl⟩
  refine ⟨b.equivFun.toLinearMap ∘ₗ L, b.equivFun.surjective.comp fun ⟨x, hx⟩ => ?_, fun w => ?_⟩
  · obtain ⟨w, hw⟩ := hr.ge hx
    exact ⟨w, Subtype.ext hw⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, ← Subtype.coe_inj]
    rfl

end GraphNets
