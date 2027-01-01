import GraphNets.General.Basis

/-!
# Changes of basis of states with several blocks

A layer often reads two states side by side, `[s, s']`, and each of them can have its own change of
basis. Then the matrix of the change is block diagonal.

* `BasisCurve G G' K`: a curve `G` of invertible matrices through `1` with the velocity `K`, and the
  curve `G'` of its inverses.
* `exists_basisCurve`, `BasisCurve.one`, `BasisCurve.blocks`: there is one for every `K`, the
  constant one, and the one for two blocks.
* `BasisCurve.hasDerivAt_write`, `BasisCurve.hasDerivAt_read`: the velocities of the matrices that
  write and read a state.
* `eq_zero_of_mul_eq_zero`: if `K A = 0` with an invertible matrix `A`, then `K = 0`.
-/

namespace GraphNets

open Matrix

variable {ι κ d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']

/-- **A curve of changes of basis:** `G` starts at `1` with the velocity `K`, and `G'` has the
inverses. -/
structure BasisCurve (G G' : ℝ → Matrix d d ℝ) (K : Matrix d d ℝ) : Prop where
  zero : G 0 = 1
  zero' : G' 0 = 1
  mul_eq_one : ∀ t, G t * G' t = 1
  hasDerivAt : ∀ i j, HasDerivAt (fun t => G t i j) (K i j) 0
  hasDerivAt' : ∀ i j, HasDerivAt (fun t => G' t i j) ((-K) i j) 0

/-- Every matrix is the velocity of a curve of changes of basis. -/
theorem exists_basisCurve (K : Matrix d d ℝ) : ∃ G G' : ℝ → Matrix d d ℝ, BasisCurve G G' K :=
  let ⟨G, G', h1, h2, h3, h4, h5⟩ := exists_basis_curve K
  ⟨G, G', h1, h2, h3, h4, h5⟩

/-- The constant curve. -/
theorem BasisCurve.one : BasisCurve (fun _ => 1) (fun _ => 1) (0 : Matrix d d ℝ) where
  zero := rfl
  zero' := rfl
  mul_eq_one _ := Matrix.mul_one 1
  hasDerivAt _ _ := hasDerivAt_const _ _
  hasDerivAt' i j := by simpa using hasDerivAt_const _ _

/-- Two curves of changes of basis for the two blocks of a state. -/
theorem BasisCurve.blocks {G G' : ℝ → Matrix d d ℝ} {K : Matrix d d ℝ}
    {H H' : ℝ → Matrix d' d' ℝ} {L : Matrix d' d' ℝ} (hG : BasisCurve G G' K)
    (hH : BasisCurve H H' L) : BasisCurve (fun t => fromBlocks (G t) 0 0 (H t))
      (fun t => fromBlocks (G' t) 0 0 (H' t)) (fromBlocks K 0 0 L) where
  zero := by rw [hG.zero, hH.zero, fromBlocks_one]
  zero' := by rw [hG.zero', hH.zero', fromBlocks_one]
  mul_eq_one t := by simp [fromBlocks_multiply, hG.mul_eq_one, hH.mul_eq_one]
  hasDerivAt i j := by
    rcases i with i | i <;> rcases j with j | j
    exacts [hG.hasDerivAt i j, hasDerivAt_const _ _, hasDerivAt_const _ _, hH.hasDerivAt i j]
  hasDerivAt' i j := by
    rw [fromBlocks_neg, neg_zero, neg_zero]
    rcases i with i | i <;> rcases j with j | j
    exacts [hG.hasDerivAt' i j, hasDerivAt_const _ _, hasDerivAt_const _ _, hH.hasDerivAt' i j]

section

variable {G G' : ℝ → Matrix d d ℝ} {K : Matrix d d ℝ} (h : BasisCurve G G' K)
include h

/-- What reads the state in the new basis gets the same numbers as before. -/
theorem BasisCurve.vecMul_vecMul (t : ℝ) (s : d → ℝ) (A : Matrix d κ ℝ) :
    (s ᵥ* G t) ᵥ* (G' t * A) = s ᵥ* A := by
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul]

/-- The velocity `A K` of a matrix `A` that writes the state. -/
theorem BasisCurve.hasDerivAt_write [Fintype ι] (A : Matrix ι d ℝ) :
    HasDerivAt (fun (t : ℝ) (i : ι) (j : d) => (A * G t) i j) (fun i j => (A * K) i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_mul_right h.hasDerivAt A i j

/-- The velocity `b K` of a bias `b` of the state. -/
theorem BasisCurve.hasDerivAt_bias (b : d → ℝ) : HasDerivAt (fun t => b ᵥ* G t) (b ᵥ* K) 0 :=
  hasDerivAt_pi.2 fun j => hasDerivAt_vecMul h.hasDerivAt b j

/-- The velocity `-K A` of a matrix `A` that reads the state. -/
theorem BasisCurve.hasDerivAt_read [Fintype κ] (A : Matrix d κ ℝ) :
    HasDerivAt (fun (t : ℝ) (i : d) (j : κ) => (G' t * A) i j) (fun i j => (-K * A) i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_mul_left h.hasDerivAt' A i j

end

/-- If `K A = 0` for an invertible matrix `A`, then `K = 0`. -/
theorem eq_zero_of_mul_eq_zero {K : Matrix ι d ℝ} {A : Matrix d d ℝ} (hA : A.det ≠ 0)
    (h : K * A = 0) : K = 0 := by
  rw [← Matrix.mul_nonsing_inv_cancel_right (A := A) K (isUnit_iff_ne_zero.2 hA), h,
    Matrix.zero_mul]

end GraphNets
