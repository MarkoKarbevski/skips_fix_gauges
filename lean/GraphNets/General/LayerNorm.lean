import GraphNets.General.Graphs

/-!
# Layer normalization

* `layerNorm`: the row minus its mean, divided by the square root of its variance plus `δ`.
* `layerNorm_add_const`: it does not change if one number is added to all entries of the row.
-/

namespace GraphNets

/-- **Layer normalization:** the row minus its mean, divided by the square root of its variance plus
`δ`. -/
noncomputable def layerNorm {b : Type} [Fintype b] (δ : ℝ) (y : b → ℝ) : b → ℝ :=
  let mean := (Fintype.card b : ℝ)⁻¹ * ∑ i, y i
  fun i => (y i - mean) / Real.sqrt ((Fintype.card b : ℝ)⁻¹ * ∑ j, (y j - mean) ^ 2 + δ)

/-- Layer normalization does not change if one number is added to all entries of the row. -/
theorem layerNorm_add_const {b : Type} [Fintype b] (δ : ℝ) (y : b → ℝ) (c : ℝ) :
    layerNorm δ (fun i => y i + c) = layerNorm δ y := by
  rcases isEmpty_or_nonempty b with h | h
  · exact funext fun i => h.elim i
  have hb : (Fintype.card b : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : (Fintype.card b : ℝ)⁻¹ * ∑ i, (y i + c) = (Fintype.card b : ℝ)⁻¹ * ∑ i, y i + c := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  funext i
  simp only [layerNorm, hm, add_sub_add_right_eq_sub]

end GraphNets
