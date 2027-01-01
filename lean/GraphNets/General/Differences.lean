import GraphNets.General.LayerNorm
import Mathlib.Data.Matrix.Mul

/-!
# Differences of the entries of a row

Layer normalization only depends on the differences of the entries of a row. So of the numbers in
front of it only the differences count.

* `diffs j₀`: the matrix that takes from every entry of a row the entry `j₀`.
* `undiffs_mul_diffs`: every row of differences is possible.
* `card_ne`: there is one difference less than there are entries.
* `layerNorm_eq_of_diffs`: rows with the same differences have the same layer normalization.
-/

namespace GraphNets

open Matrix

variable {b : Type} [DecidableEq b]

/-- The matrix that takes from every entry of a row the entry `j₀`, which is then left out. -/
def diffs (j₀ : b) : Matrix b {j // j ≠ j₀} ℝ :=
  of fun i j => (if i = j.1 then 1 else 0) - if i = j₀ then 1 else 0

/-- The matrix that puts `0` at the entry `j₀`. -/
def undiffs (j₀ : b) : Matrix {j // j ≠ j₀} b ℝ := of fun j i => if i = j.1 then 1 else 0

/-- The entries of the row of differences. -/
theorem vecMul_diffs [Fintype b] (y : b → ℝ) (j₀ : b) (j : {j // j ≠ j₀}) :
    (y ᵥ* diffs j₀) j = y j - y j₀ := by
  simp [diffs, vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- Every row of differences is possible. -/
theorem undiffs_mul_diffs [Fintype b] (j₀ : b) : undiffs j₀ * diffs j₀ = 1 := by
  ext i j
  have h := vecMul_diffs (undiffs j₀ i) j₀ j
  have h0 : j₀ ≠ i.1 := i.2.symm
  rw [Matrix.mul_apply_eq_vecMul, h]
  simp [undiffs, h0, Matrix.one_apply, Subtype.ext_iff, eq_comm]

/-- There is one difference less than there are entries. -/
theorem card_ne [Fintype b] (j₀ : b) : Fintype.card {j // j ≠ j₀} = Fintype.card b - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Layer normalization only depends on the differences of the entries. -/
theorem layerNorm_eq_of_diffs [Fintype b] (δ : ℝ) {y y' : b → ℝ} (j₀ : b)
    (h : y ᵥ* diffs j₀ = y' ᵥ* diffs j₀) : layerNorm δ y = layerNorm δ y' := by
  have h1 : y = fun i => y' i + (y j₀ - y' j₀) := by
    funext i
    by_cases hi : i = j₀
    · rw [hi]
      ring
    · have h2 := congrFun h ⟨i, hi⟩
      rw [vecMul_diffs, vecMul_diffs] at h2
      linear_combination h2
  rw [h1, layerNorm_add_const]

end GraphNets
