import GraphNets.General.Blocks
import GraphNets.General.Moves

/-!
# Changes of basis for every head of attention

A state with `H × c` numbers is read by the heads `H`, each with its own `c` numbers. Each head can
have its own change of basis, and then the matrix of the change has one block for each head.

* `heads X`: this matrix, for the blocks `X j`.
* `BasisCurve.heads`, `BasisCurve.diagonal`: curves of such changes of basis, and of changes that
  multiply every number of a state by a positive factor.
* `BasisCurve.dual`: the curve of the dual bases, with the inverse and transposed matrices.
* `exists_heads_curve`: curves that keep the rows `E`, for blocks with `E (heads X) = 0`.
* `heads_dotProduct`: if queries and keys are in dual bases, the products of all heads stay the
  same.
* `heads_eq_zero_of_mul`: if `A (heads X) = 0`, and `A` has an invertible block for every head, then
  `X = 0`.
-/

namespace GraphNets

open Matrix

variable {H c d ι : Type*} [DecidableEq H]

/-- The matrix with the blocks `X j`, one for each head. -/
def heads (X : H → Matrix c c ℝ) : Matrix (H × c) (H × c) ℝ :=
  fun p q => if p.1 = q.1 then X p.1 p.2 q.2 else 0

/-- Blocks that are zero give the zero matrix. -/
theorem heads_zero : heads (0 : H → Matrix c c ℝ) = 0 := by
  ext p q
  simp [heads]

/-- The matrix for sums of blocks. -/
theorem heads_add (X Y : H → Matrix c c ℝ) : heads (X + Y) = heads X + heads Y := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [heads, h]

/-- The matrix for multiples of blocks. -/
theorem heads_smul (r : ℝ) (X : H → Matrix c c ℝ) : heads (r • X) = r • heads X := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [heads, h]

/-- The matrix for the negative blocks. -/
theorem heads_neg (X : H → Matrix c c ℝ) : heads (fun j => -X j) = -heads X := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [heads, h]

/-- Diagonal blocks give a diagonal matrix. -/
theorem heads_diagonal [DecidableEq c] (a : H × c → ℝ) :
    heads (fun j => diagonal fun l => a (j, l)) = diagonal a := by
  ext ⟨j, l⟩ ⟨j', l'⟩
  by_cases h : j = j' <;> by_cases h' : l = l' <;> simp [heads, h, h']

/-- The blocks `1` give the matrix `1`. -/
theorem heads_one [DecidableEq c] :
    heads (fun _ => (1 : Matrix c c ℝ)) = (1 : Matrix (H × c) (H × c) ℝ) :=
  heads_diagonal fun _ => 1

variable [Fintype H] [Fintype c]

/-- Every head of a row is multiplied by its own block. -/
theorem vecMul_heads (s : H × c → ℝ) (X : H → Matrix c c ℝ) (j : H) (l : c) :
    (s ᵥ* heads X) (j, l) = ((fun l => s (j, l)) ᵥ* X j) l := by
  simp only [vecMul, dotProduct, heads, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

/-- The columns of every head are multiplied by its own block. -/
theorem mul_heads (A : Matrix ι (H × c) ℝ) (X : H → Matrix c c ℝ) (i : ι) (j : H) (l : c) :
    (A * heads X) i (j, l) = (A.submatrix id (Prod.mk j) * X j) i l :=
  vecMul_heads (A i) X j l

/-- Products are taken block by block. -/
theorem heads_mul (X Y : H → Matrix c c ℝ) : heads X * heads Y = heads fun j => X j * Y j := by
  ext p ⟨j, l⟩
  rw [mul_heads, Matrix.mul_apply]
  by_cases h : p.1 = j
  · subst h
    simp only [submatrix_apply, heads, id, ite_true, Matrix.mul_apply]
  · simp only [submatrix_apply, heads, id, h, ite_false, zero_mul, Finset.sum_const_zero]

/-- Queries and keys in dual bases: the product of every head stays the same. -/
theorem heads_dotProduct [DecidableEq c] {G G' : H → Matrix c c ℝ} (h : ∀ j, G j * G' j = 1)
    (s s' : H × c → ℝ) (j : H) :
    ∑ l, (s ᵥ* (heads G')ᵀ) (j, l) * (s' ᵥ* heads G) (j, l) = ∑ l, s (j, l) * s' (j, l) := by
  have ht : (heads G')ᵀ = heads fun j => (G' j)ᵀ := by
    ext p q
    by_cases h : p.1 = q.1
    · simp [heads, h]
    · simp [heads, h, Ne.symm h]
  simp only [ht, vecMul_heads]
  change ((fun l => s (j, l)) ᵥ* (G' j)ᵀ) ⬝ᵥ ((fun l => s' (j, l)) ᵥ* G j) = _
  rw [vecMul_transpose, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one,
    dotProduct_comm]
  rfl

/-- Curves of changes of basis for the heads give one for the whole state. -/
theorem BasisCurve.heads [DecidableEq c] {G G' : H → ℝ → Matrix c c ℝ} {X : H → Matrix c c ℝ}
    (h : ∀ j, BasisCurve (G j) (G' j) (X j)) : BasisCurve (fun t => heads fun j => G j t)
      (fun t => GraphNets.heads fun j => G' j t) (GraphNets.heads X) where
  zero := by simp only [(h _).zero, heads_one]
  zero' := by simp only [(h _).zero', heads_one]
  mul_eq_one t := by simp only [heads_mul, (h _).mul_eq_one, heads_one]
  hasDerivAt p q := by
    by_cases hp : p.1 = q.1
    · simpa only [GraphNets.heads, hp, ite_true] using (h q.1).hasDerivAt p.2 q.2
    · simpa only [GraphNets.heads, hp, ite_false] using hasDerivAt_const _ _
  hasDerivAt' p q := by
    rw [← heads_neg]
    by_cases hp : p.1 = q.1
    · simpa only [GraphNets.heads, hp, ite_true] using (h q.1).hasDerivAt' p.2 q.2
    · simpa only [GraphNets.heads, hp, ite_false] using hasDerivAt_const _ _

/-- Positive factors `exp (t a)` for the numbers of a state are a change of basis. -/
theorem BasisCurve.diagonal [Fintype d] [DecidableEq d] (a : d → ℝ) :
    BasisCurve (fun t => diagonal fun i => Real.exp (t * a i))
      (fun t => Matrix.diagonal fun i => Real.exp (t * -a i)) (Matrix.diagonal a) where
  zero := by simp
  zero' := by simp
  mul_eq_one t := by simp [diagonal_mul_diagonal, ← Real.exp_add]
  hasDerivAt i j := by
    by_cases h : i = j
    · simpa [diagonal_apply, h] using hasDerivAt_exp_mul (a j)
    · simpa [diagonal_apply, h] using hasDerivAt_const _ _
  hasDerivAt' i j := by
    by_cases h : i = j
    · simpa [diagonal_apply, h] using hasDerivAt_exp_mul (-a j)
    · simpa [diagonal_apply, h] using hasDerivAt_const _ _

/-- The dual basis: the inverse and transposed matrices. -/
theorem BasisCurve.dual [Fintype d] [DecidableEq d] {G G' : ℝ → Matrix d d ℝ} {K : Matrix d d ℝ}
    (h : BasisCurve G G' K) : BasisCurve (fun t => (G' t)ᵀ) (fun t => (G t)ᵀ) (-Kᵀ) where
  zero := by rw [h.zero', transpose_one]
  zero' := by rw [h.zero, transpose_one]
  mul_eq_one t := by rw [← transpose_mul, h.mul_eq_one, transpose_one]
  hasDerivAt i j := h.hasDerivAt' j i
  hasDerivAt' i j := by simpa using h.hasDerivAt j i

/-- **Changes of basis that keep some rows:** if `E K = 0`, then the curve `G` of changes of basis
with the velocity `K` can be chosen with `E G = E`. -/
theorem exists_basisCurve_of_mul_eq_zero [Fintype d] [DecidableEq d] (E : Matrix ι d ℝ)
    {K : Matrix d d ℝ} (hK : E * K = 0) :
    ∃ G G' : ℝ → Matrix d d ℝ, BasisCurve G G' K ∧ ∀ t, E * G t = E := by
  open scoped Matrix.Norms.Elementwise in
  have h : ∀ K : Matrix d d ℝ, ∀ i j,
      HasDerivAt (fun t : ℝ => NormedSpace.exp (t • K) i j) (K i j) 0 := fun K i j => by
    have h1 : HasDerivAt (fun t : ℝ => t • K) K 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const K).congr_deriv (one_smul ℝ K)
    have h2 := Skips.hasStrictFDerivAt_matrix_exp_zero (d := d).hasFDerivAt
    rw [← zero_smul ℝ K] at h2
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (h2.comp_hasDerivAt (0 : ℝ) h1) i) j
  refine ⟨fun t => NormedSpace.exp (t • K), fun t => NormedSpace.exp (t • -K),
    ⟨by simp, by simp, fun t => ?_, h K, h (-K)⟩, fun t => ?_⟩
  · rw [smul_neg]
    exact (Skips.expGL (t • K)).val_inv
  · -- all powers of `K` in the series of `exp (t K)` vanish behind `E`, except for the first
    have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • K) ^ n) (NormedSpace.exp (t • K)) :=
      open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (t • K)
    have h2 : HasSum (fun n : ℕ => E * ((n.factorial : ℝ)⁻¹) • (t • K) ^ n)
        (E * NormedSpace.exp (t • K)) :=
      h1.map (addMonoidHomMulLeft E) (continuous_const.matrix_mul continuous_id)
    refine h2.unique ?_
    convert hasSum_single (f := fun n : ℕ => E * ((n.factorial : ℝ)⁻¹) • (t • K) ^ n) 0 ?_
    · simp
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ', Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_smul, hK, smul_zero,
        Matrix.zero_mul, smul_zero]

/-- **Changes of basis for all heads that keep some rows:** if `E (heads X) = 0`, there are curves
`G j` of changes of basis for the heads `j` with the velocities `X j` and with `E (heads G) = E`. -/
theorem exists_heads_curve [DecidableEq c] (E : Matrix ι (H × c) ℝ) {X : H → Matrix c c ℝ}
    (hX : E * heads X = 0) : ∃ G G' : ℝ → H → Matrix c c ℝ,
      BasisCurve (fun t => heads (G t)) (fun t => heads (G' t)) (heads X) ∧
        (∀ t j, G t j * G' t j = 1) ∧ ∀ t, E * heads (G t) = E := by
  have h1 : ∀ j, E.submatrix id (Prod.mk j) * X j = 0 := fun j => by
    ext i l
    exact (mul_heads E X i j l).symm.trans (congrFun (congrFun hX i) _)
  choose G G' hG hE using fun j => exists_basisCurve_of_mul_eq_zero _ (h1 j)
  refine ⟨fun t j => G j t, fun t j => G' j t, .heads hG, fun t j => (hG j).mul_eq_one t,
    fun t => ?_⟩
  ext i ⟨j, l⟩
  rw [mul_heads, hE]
  rfl

/-- If `A (heads X) = 0`, and for every head `j` the rows `e j` of its columns in `A` are an
invertible block, then `X = 0`. -/
theorem heads_eq_zero_of_mul [DecidableEq c] {A : Matrix ι (H × c) ℝ} {X : H → Matrix c c ℝ}
    (e : H → c → ι) (hA : ∀ j, (A.submatrix (e j) (Prod.mk j)).det ≠ 0) (h : A * heads X = 0) :
    X = 0 := by
  funext j
  have h1 : A.submatrix (e j) (Prod.mk j) * X j = 0 := by
    ext i l
    exact (mul_heads A X (e j i) j l).symm.trans (congrFun (congrFun h _) _)
  rw [← Matrix.nonsing_inv_mul_cancel_left (A := A.submatrix (e j) (Prod.mk j)) (X j)
    (isUnit_iff_ne_zero.2 (hA j)), h1, Matrix.mul_zero]
  rfl

end GraphNets
