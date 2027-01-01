import GraphNets.General.Blocks
import GraphNets.General.Graphs

/-!
# Moves of affine maps

The networks of the paper are chains of affine maps `z ↦ z W + b` with activations between them. Its
moves replace the input `z` of such a map by `(z + x) X` and its output `o` by `o Y + y`, where `X`
and `Y` are changes of basis, or factors of the units. The weights take this up: they become
`X⁻¹ W Y` and `(b - x W) Y + y`.

* `affineMove`, `affineMove_apply`: these weights, and that they take the changes up.
* `affineVel`, `hasDerivAt_affineMove`: their velocity along curves of changes of basis.
* `reluRow_vecMul_diagonal`: positive factors pass through ReLU.
-/

namespace GraphNets

open Matrix

/-- Positive factors pass through ReLU. -/
theorem reluRow_vecMul_diagonal {d : Type} [Fintype d] [DecidableEq d] {c : d → ℝ}
    (hc : ∀ i, 0 < c i) (z : d → ℝ) :
    reluRow (z ᵥ* diagonal c) = reluRow z ᵥ* diagonal c := by
  funext i
  simp only [reluRow, vecMul_diagonal, max_mul_of_nonneg _ _ (hc i).le, zero_mul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The weights that take up the changes** `x` and `X` of the input and `Y` and `y` of the output.
The matrix `X'` is the inverse of `X`. -/
def affineMove (p : (ι → κ → ℝ) × (κ → ℝ)) (X' : Matrix ι ι ℝ) (x : ι → ℝ) (Y : Matrix κ κ ℝ)
    (y : κ → ℝ) : (ι → κ → ℝ) × (κ → ℝ) :=
  (fun i j => (X' * of p.1 * Y) i j, (p.2 - x ᵥ* of p.1) ᵥ* Y + y)

/-- With these weights, the changed input gives the changed output. -/
theorem affineMove_apply [DecidableEq ι] (p : (ι → κ → ℝ) × (κ → ℝ)) {X X' : Matrix ι ι ℝ}
    (hX : X * X' = 1) (x : ι → ℝ) (Y : Matrix κ κ ℝ) (y : κ → ℝ) (z : ι → ℝ) :
    ((z + x) ᵥ* X) ᵥ* of (affineMove p X' x Y y).1 + (affineMove p X' x Y y).2
      = (z ᵥ* of p.1 + p.2) ᵥ* Y + y := by
  have h : (of (affineMove p X' x Y y).1 : Matrix ι κ ℝ) = X' * of p.1 * Y := rfl
  rw [h, vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, Matrix.one_mul,
    ← vecMul_vecMul, affineMove, ← add_assoc, ← add_vecMul, add_vecMul _ z x]
  congr 2
  abel

/-- The same without a shift of the input. -/
theorem affineMove_apply_zero [DecidableEq ι] (p : (ι → κ → ℝ) × (κ → ℝ)) {X X' : Matrix ι ι ℝ}
    (hX : X * X' = 1) (Y : Matrix κ κ ℝ) (y : κ → ℝ) (z : ι → ℝ) :
    (z ᵥ* X) ᵥ* of (affineMove p X' 0 Y y).1 + (affineMove p X' 0 Y y).2
      = (z ᵥ* of p.1 + p.2) ᵥ* Y + y := by
  simpa using affineMove_apply p hX 0 Y y z

/-- The velocity of these weights, for the velocities of `X`, `x`, `Y` and `y`. -/
def affineVel (p : (ι → κ → ℝ) × (κ → ℝ)) :
    (Matrix ι ι ℝ × (ι → ℝ) × Matrix κ κ ℝ × (κ → ℝ)) →ₗ[ℝ] (ι → κ → ℝ) × (κ → ℝ) where
  toFun v := (fun i j => (of p.1 * v.2.2.1 - v.1 * of p.1) i j,
    p.2 ᵥ* v.2.2.1 - v.2.1 ᵥ* of p.1 + v.2.2.2)
  map_add' v w := by
    refine Prod.ext (funext fun i => funext fun j => ?_) ?_
    · simp [Matrix.mul_add, Matrix.add_mul]
      ring
    · simp [vecMul_add, add_vecMul]
      abel
  map_smul' c v := by
    refine Prod.ext (funext fun i => funext fun j => ?_) ?_
    · simp [mul_sub]
    · simp [vecMul_smul, smul_vecMul, smul_sub]

variable [DecidableEq ι] [DecidableEq κ] (p : (ι → κ → ℝ) × (κ → ℝ))

/-- Without changes the weights stay the same. -/
theorem affineMove_one : affineMove p 1 0 1 0 = p := by
  simp [affineMove]

/-- **The velocity** along curves of changes of basis. -/
theorem hasDerivAt_affineMove {X X' : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ}
    (hX : BasisCurve X X' K) {Y Y' : ℝ → Matrix κ κ ℝ} {L : Matrix κ κ ℝ} (hY : BasisCurve Y Y' L)
    (x : ι → ℝ) {y : ℝ → κ → ℝ} {y' : κ → ℝ} (hy : HasDerivAt y y' 0) :
    HasDerivAt (fun t : ℝ => affineMove p (X' t) (t • x) (Y t) (y t)) (affineVel p (K, x, L, y'))
      0 := by
  refine .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_) ?_
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_mul_left hX.hasDerivAt' (of p.1) i k).fun_mul (hY.hasDerivAt k j)
    have e : of p.1 * L - K * of p.1 = -K * of p.1 * (1 : Matrix κ κ ℝ)
        + (1 : Matrix ι ι ℝ) * of p.1 * L := by
      rw [Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, sub_eq_neg_add]
    refine h.congr_deriv (Eq.trans ?_ (congrFun (congrFun e i) j).symm)
    rw [Finset.sum_add_distrib, hX.zero', hY.zero]
    rfl
  · refine HasDerivAt.add (hasDerivAt_pi.2 fun j => ?_) hy
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (((hasDerivAt_id (0 : ℝ)).mul_const ((x ᵥ* of p.1) k)).const_sub (p.2 k)).fun_mul
        (hY.hasDerivAt k j)
    have e : ∀ t : ℝ, (t • x) ᵥ* of p.1 = t • (x ᵥ* of p.1) := fun t => smul_vecMul _ _ _
    simp only [e]
    refine h.congr_deriv ?_
    simp [hY.zero, Finset.sum_add_distrib, Matrix.one_apply, sub_eq_neg_add]
    rfl

/-- The velocity without a shift of the input. -/
theorem hasDerivAt_affineMove_zero {X X' : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ}
    (hX : BasisCurve X X' K) {Y Y' : ℝ → Matrix κ κ ℝ} {L : Matrix κ κ ℝ} (hY : BasisCurve Y Y' L)
    {y : ℝ → κ → ℝ} {y' : κ → ℝ} (hy : HasDerivAt y y' 0) :
    HasDerivAt (fun t : ℝ => affineMove p (X' t) 0 (Y t) (y t)) (affineVel p (K, 0, L, y')) 0 := by
  simpa only [smul_zero] using hasDerivAt_affineMove p hX hY 0 hy

/-- A shift `t x` in a changing basis has the velocity `x`. -/
theorem BasisCurve.hasDerivAt_smul_vecMul {X X' : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ}
    (hX : BasisCurve X X' K) (x : ι → ℝ) : HasDerivAt (fun t : ℝ => (t • x) ᵥ* X t) x 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).fun_smul (hX.hasDerivAt_bias x)
  simp only [smul_vecMul]
  exact h.congr_deriv (by simp [hX.zero])

end GraphNets
