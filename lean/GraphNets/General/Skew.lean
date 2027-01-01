import SkipsLean.Dimension.ExpOrbit

/-!
# Rotations of a state

A matrix `K` with `Kᵀ = -K` is skew, and the matrices `exp (t K)` are rotations: they keep the
length of every row. The space of skew matrices is `Skips.antisymmetric d`.

* `two_mul_finrank_skew_add`: its dimension is `d (d - 1) / 2`.
* `exists_rotation_curve`: for every skew matrix `K` there is a curve of rotations through `1` with
  the velocity `K`.
* `skew_eq_zero_of_mul_add_smul`: if `A K + c A = 0`, and `A` has an invertible block, then `c = 0`
  and `K = 0`.
-/

namespace GraphNets

open Matrix

variable {m d : Type*} [Fintype d] [DecidableEq d]

/-- The dimension `k` of the space of skew matrices satisfies `2 k + d = d²`. -/
theorem two_mul_finrank_skew_add :
    2 * Module.finrank ℝ (Skips.antisymmetric d) + Fintype.card d = Fintype.card d ^ 2 := by
  rw [Skips.finrank_antisymmetric, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  rcases Nat.eq_zero_or_pos (Fintype.card d) with h | h
  · simp [h]
  · rw [Nat.mul_sub, mul_one, pow_two, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h)]

/-- The matrices `exp (t K)` keep the length of a row. -/
private theorem sum_sq_vecMul_exp {K : Matrix d d ℝ} (hK : K ∈ Skips.antisymmetric d) (t : ℝ)
    (s : d → ℝ) : ∑ i, (s ᵥ* NormedSpace.exp (t • K)) i ^ 2 = ∑ i, s i ^ 2 := by
  have h1 : (t • K)ᵀ = -(t • K) := by
    rw [transpose_smul, show Kᵀ = -K from hK, smul_neg]
  have h2 := (mem_orthogonalGroup_iff d ℝ).1 (Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg h1)
  have h3 : ∀ v : d → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => by simp only [dotProduct, pow_two]
  rw [h3, h3]
  nth_rewrite 2 [← mulVec_transpose]
  rw [dotProduct_mulVec, vecMul_vecMul, h2, vecMul_one]

-- As in Mathlib's `MatrixExponential.lean`: without this option the instances of the operator
-- norm (e.g. `CompleteSpace`) are not found.
set_option backward.isDefEq.respectTransparency false in
/-- The entries of `exp (t K)` have the velocities `K i j` at `t = 0`. -/
private theorem hasDerivAt_exp_smul_apply (K : Matrix d d ℝ) (i j : d) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • K) i j) (K i j) 0 := by
  let _ : NormedRing (Matrix d d ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) K (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact (LinearMap.toContinuousLinearMap
    (LinearMap.proj (φ := fun _ : d => ℝ) j ∘ₗ
      LinearMap.proj (φ := fun _ : d => d → ℝ) i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

/-- **Curves of rotations:** for a skew matrix `K` there is a curve `G` of matrices through `1` with
the velocity `K`, which have inverses `G'` and keep the length of every row. -/
theorem exists_rotation_curve {K : Matrix d d ℝ} (hK : K ∈ Skips.antisymmetric d) :
    ∃ G G' : ℝ → Matrix d d ℝ, G 0 = 1 ∧ G' 0 = 1 ∧ (∀ t, G t * G' t = 1) ∧
      (∀ i j, HasDerivAt (fun t => G t i j) (K i j) 0) ∧
        (∀ i j, HasDerivAt (fun t => G' t i j) ((-K) i j) 0) ∧
          ∀ t (s : d → ℝ), ∑ i, (s ᵥ* G t) i ^ 2 = ∑ i, s i ^ 2 := by
  refine ⟨fun t => NormedSpace.exp (t • K), fun t => NormedSpace.exp (t • -K), by simp, by simp,
    fun t => ?_, hasDerivAt_exp_smul_apply K, hasDerivAt_exp_smul_apply (-K), sum_sq_vecMul_exp hK⟩
  dsimp only
  rw [smul_neg]
  exact (Skips.expGL (t • K)).val_inv

/-- A rotation never acts like a factor: if `A K + c A = 0` for a skew matrix `K`, and the rows `e`
of `A` are an invertible block, then `c = 0` and `K = 0`. -/
theorem skew_eq_zero_of_mul_add_smul [Nonempty d] {A : Matrix m d ℝ} {K : Matrix d d ℝ}
    (hK : K ∈ Skips.antisymmetric d) {c : ℝ} (e : d → m) (hA : (A.submatrix e id).det ≠ 0)
    (h : A * K + c • A = 0) : c = 0 ∧ K = 0 := by
  -- the invertible block gives `K = -c 1`, and the diagonal of `K` is zero
  have h1 : A.submatrix e id * (K + c • 1) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    ext i j
    exact congrFun (congrFun h (e i)) j
  have h2 : K + c • 1 = 0 := by
    have := isUnit_iff_ne_zero.2 hA
    rw [← Matrix.nonsing_inv_mul_cancel_left (A := A.submatrix e id) (K + c • 1) this, h1,
      Matrix.mul_zero]
  obtain ⟨i⟩ := ‹Nonempty d›
  have h3 : K i i = -K i i := congrFun (congrFun (show Kᵀ = -K from hK) i) i
  have h4 : K i i + c = 0 := by simpa using congrFun (congrFun h2 i) i
  have h5 : c = 0 := by linarith
  exact ⟨h5, by simpa [h5] using h2⟩

end GraphNets
