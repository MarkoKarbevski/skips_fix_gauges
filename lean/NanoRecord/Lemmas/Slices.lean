import SkipsLean.Imports

/-!
# A row read in slices

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"A row read in slices".

"Let `d = H w`, and for a row `x ∈ ℝᵈ` and `i = 1, …, H` let `x|_i ∈ ℝʷ` be its entries
`(i−1)w+1, …, iw`. Let `G` be a `d × d` matrix, let `K_1, …, K_H` be `w × w` matrices, and let `μ`
and `μ'` be nonzero numbers. Then `μ' (xG)|_i = μ (x|_i) K_i` for all `x ∈ ℝᵈ` and all `i` if and
only if `G = blockdiag(G_1, …, G_H)` with `G_i = (μ/μ') K_i`. If `G` is moreover orthogonal, then
every `K_i` is `μ'/μ` times an orthogonal matrix."

The channels are the pairs `(i, e)` of a slice `i : H` and an entry `e : w` of the slice, so the
slice `x|_i` is `fun e => x (i, e)`. "`G = blockdiag(G_1, …, G_H)` with `G_i = (μ/μ') K_i`" is
written by entries: `G (i, e) (j, f)` is `(μ/μ') K_i e f` for `i = j` and `0` otherwise.

* `slice`: the slice of a row.
* `slices_iff`: the equivalence. It needs `μ' ≠ 0` only.
* `slices_orthogonal`: the statement for orthogonal `G`.
-/

namespace NanoRecord

open Matrix

variable {H w : Type*} [Fintype H] [DecidableEq H] [Fintype w] [DecidableEq w]

/-- The slice `x|_i` of a row: its entries at the channels `(i, e)`. -/
def slice (x : H × w → ℝ) (i : H) : w → ℝ :=
  fun e => x (i, e)

/-- **A row read in slices.** `μ' (xG)|_i = μ (x|_i) K_i` for all rows `x` and all slices `i`
if and only if `G` is block diagonal with the blocks `(μ/μ') K_i`. -/
theorem slices_iff (G : Matrix (H × w) (H × w) ℝ) (K : H → Matrix w w ℝ) {μ μ' : ℝ}
    (hμ' : μ' ≠ 0) :
    (∀ (x : H × w → ℝ) (i : H), μ' • slice (x ᵥ* G) i = μ • (slice x i ᵥ* K i)) ↔
      ∀ i e j f, G (i, e) (j, f) = if i = j then μ / μ' * K i e f else 0 := by
  constructor
  · intro h i e j f
    have h1 := congrFun (h (Pi.single (i, e) 1) j) f
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    change μ' * (Pi.single (i, e) 1 ᵥ* G) (j, f) = _ at h1
    rw [single_one_vecMul, row_apply] at h1
    rcases eq_or_ne i j with rfl | hij
    · have h2 : slice (Pi.single (i, e) 1 : H × w → ℝ) i = Pi.single e 1 := by
        ext e'
        simp [slice, Pi.single_apply]
      rw [h2, single_one_vecMul, row_apply] at h1
      rw [ite_eq_left rfl]
      field_simp
      linarith
    · have h2 : slice (Pi.single (i, e) 1 : H × w → ℝ) j = 0 := by
        ext e'
        simp [slice, hij.symm]
      rw [h2, zero_vecMul, Pi.zero_apply, mul_zero] at h1
      rw [ite_eq_right hij]
      exact (mul_eq_zero.mp h1).resolve_left hμ'
  · intro h x i
    ext f
    simp only [Pi.smul_apply, smul_eq_mul, slice, vecMul, dotProduct, Fintype.sum_prod_type, h]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ite_eq_left rfl]
    field_simp

/-- **Orthogonal `G`.** If `G` is orthogonal and `μ' (xG)|_i = μ (x|_i) K_i` for all rows `x` and
all slices `i`, then every `K_i` is `μ'/μ` times an orthogonal matrix. -/
theorem slices_orthogonal (G : Matrix (H × w) (H × w) ℝ) (K : H → Matrix w w ℝ) {μ μ' : ℝ}
    (hμ : μ ≠ 0) (hμ' : μ' ≠ 0) (hG : G ∈ Matrix.orthogonalGroup (H × w) ℝ)
    (h : ∀ (x : H × w → ℝ) (i : H), μ' • slice (x ᵥ* G) i = μ • (slice x i ᵥ* K i)) :
    ∀ i, ∃ O ∈ Matrix.orthogonalGroup w ℝ, K i = (μ' / μ) • O := by
  intro i
  have hb := (slices_iff G K hμ').mp h
  refine ⟨(μ / μ') • K i, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff] at hG ⊢
    ext e f
    have h1 : (G * Gᵀ) (i, e) (i, f) = (1 : Matrix (H × w) (H × w) ℝ) (i, e) (i, f) := by
      rw [hG]
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, hb] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)] at h1
    rw [Matrix.mul_apply]
    simpa [Matrix.one_apply] using h1
  · rw [smul_smul, div_mul_div_cancel₀ hμ, div_self hμ', one_smul]

end NanoRecord
