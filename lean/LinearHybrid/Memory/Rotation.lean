import LinearHybrid.Memory.ChangeOfBasis
import HyperLatent.Layers.Rotary

/-!
# Rotations of pairs of channels

Paper, Section 3: "Mamba-3 multiplies the memory by a rotation `𝓡_t`, which turns `d_R/2` pairs of
channels by angles computed from the token." Appendix B.1: "the matrix `J_m` […] turns pair `m` by a
right angle and is zero on the other channels".

The channels are `RotChan R U`: a pair of channels `(m, 0), (m, 1)` for every `m : R`, which is
rotated, and the other channels `U`. So `d_R = 2 |R|` and `d_k = 2 |R| + |U|`.

* `rot φ`: the rotation by the angles `φ_m`; `turn m`: the matrix `J_m`.
* `follows_rotation_iff`: Proposition 1 for `A_t = α_t 𝓡_t`.
* `finrank_commute_rot`, `finrank_commute_rot_fixed`: the matrices that commute with all rotations, or
  with one rotation by distinct angles in `(0, π)`, form a space of dimension `(d_k - d_R)² + d_R`.
-/

namespace LinearHybrid

open Matrix

variable {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

/-- **The channels of the queries and keys:** the pairs `R` that are rotated, and the others `U`. -/
abbrev RotChan (R U : Type) : Type := (R × Fin 2) ⊕ U

/-- **The rotation** that turns the pair `m` by the angle `φ m` and keeps the other channels. -/
noncomputable def rot (φ : R → ℝ) : Matrix (RotChan R U) (RotChan R U) ℝ :=
  Matrix.fromBlocks (Matrix.of fun x y => if x.1 = y.1 then
    !![Real.cos (φ x.1), -Real.sin (φ x.1); Real.sin (φ x.1), Real.cos (φ x.1)] x.2 y.2 else 0) 0 0 1

/-- **The matrix `J_m`:** it turns the pair `m` by a right angle and is zero on the other channels. -/
def turn (m : R) : Matrix (RotChan R U) (RotChan R U) ℝ :=
  Matrix.fromBlocks (Matrix.of fun x y => if x.1 = m ∧ y.1 = m then
    !![0, -1; 1, 0] x.2 y.2 else 0) 0 0 0

/-- **`A_t = α_t 𝓡_t`** (Mamba-3): exactly the matrices that commute with all `𝓡_t` satisfy (3) for
all values of the forget gate in `(0, 1)` and all angles; they are those that commute with every
`J_m`. -/
theorem follows_rotation_iff {G : Matrix (RotChan R U) (RotChan R U) ℝ} (hG : IsUnit G.det) :
    ((∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ φ : R → ℝ, G * (α • rot φ) * G⁻¹ = α • rot φ)
      ↔ ∀ φ : R → ℝ, G * rot φ = rot φ * G) ∧
    ((∀ φ : R → ℝ, G * rot φ = rot φ * G) ↔ ∀ m : R, G * turn m = turn m * G) := by
  sorry

/-- **The dimension in Proposition 1 for Mamba-3:** the matrices that commute with all rotations form
a space of dimension `(d_k - d_R)² + d_R`. -/
theorem finrank_commute_rot : Module.finrank ℝ
    (⨅ φ : R → ℝ, Skips.commutant (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ) : Submodule ℝ _)
      = Fintype.card U ^ 2 + 2 * Fintype.card R := by
  sorry

/-- The same dimension for one rotation by distinct angles in `(0, π)`, as in rotary embeddings. -/
theorem finrank_commute_rot_fixed {ϑ : R → ℝ} (hϑ : HyperLatent.Angles ϑ) : Module.finrank ℝ
    (Skips.commutant (rot ϑ : Matrix (RotChan R U) (RotChan R U) ℝ))
      = Fintype.card U ^ 2 + 2 * Fintype.card R := by
  sorry

end LinearHybrid
