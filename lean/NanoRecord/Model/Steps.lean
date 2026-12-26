import NanoRecord.Model.Maps

/-!
# Steps 3 and 4 of the proof that the maps keep the function

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, proof of
Proposition 1, "The maps keep `F_θ`", Steps 1, 3 and 4.

* Step 1, `N(yK) = N(y) K` for an orthogonal `K`, is `Skips.rmsRow_vecMul_orthogonal` of
  `SkipsLean`.
* Step 3: `scoreNarrow_eq`, `scoreWide_eq`, `scorePaired_eq`: the product of a query with a key
  depends on the two phases only through their difference. `scoreNarrow_vecMul`,
  `scoreWide_vecMul`, `scorePaired_vecMul`: the scores are kept when the rows `q̂` and `k̂` are
  multiplied by an orthogonal matrix that commutes with the rotation (for wide rows, by
  `blockdiag(A, B)` with such an `A` and any orthogonal `B`).
* Step 4: `ybarSingle_vecMul`, `ybarPaired_vecMul`: part (i); `projClamp_vecMul`,
  `projClamp_vecMul_orthogonal`: the step with `α` in part (ii).
-/

namespace NanoRecord

open Matrix Skips

section Scores

variable {n : ℕ} {pl : Type*} [Fintype pl] [DecidableEq pl]

private theorem rotPlanes_mul (φ : pl → ℝ) (a b : ℤ) :
    rotPlanes φ a * rotPlanes φ b = rotPlanes φ (a + b) := by
  ext ⟨c, i⟩ ⟨d, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [rotPlanes, Matrix.of_apply, Fin.sum_univ_two, Int.cast_add, add_mul, Real.cos_add,
    Real.sin_add]
  rw [Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp)]
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [hcd]

omit [Fintype pl] in
private theorem rotPlanes_zero (φ : pl → ℝ) : rotPlanes φ 0 = 1 := by
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp [rotPlanes]
  · simp [rotPlanes, hcd]

omit [Fintype pl] in
private theorem rotPlanes_transpose (φ : pl → ℝ) (k : ℤ) :
    (rotPlanes φ k)ᵀ = rotPlanes φ (-k) := by
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp [rotPlanes]
  · simp [rotPlanes, hcd, Ne.symm hcd]

/-- A matrix that commutes with `𝓡` commutes with every power of `𝓡`. -/
private theorem commute_rotPlanes {K : Matrix (Rot pl) (Rot pl) ℝ} {ϑ : pl → ℝ}
    (h : K * rotPlanes ϑ 1 = rotPlanes ϑ 1 * K) (k : ℤ) :
    K * rotPlanes ϑ k = rotPlanes ϑ k * K := by
  have hinv : K * rotPlanes ϑ (-1) = rotPlanes ϑ (-1) * K := by
    calc K * rotPlanes ϑ (-1)
        = rotPlanes ϑ (-1) * (rotPlanes ϑ 1 * K) * rotPlanes ϑ (-1) := by
          rw [← Matrix.mul_assoc (rotPlanes ϑ (-1)), rotPlanes_mul, neg_add_cancel,
            rotPlanes_zero, Matrix.one_mul]
      _ = rotPlanes ϑ (-1) * K := by
          rw [← h, Matrix.mul_assoc, Matrix.mul_assoc K, rotPlanes_mul, add_neg_cancel,
            rotPlanes_zero, Matrix.mul_one]
  induction k using Int.induction_on with
  | zero => rw [rotPlanes_zero, Matrix.mul_one, Matrix.one_mul]
  | succ n ih =>
    rw [← rotPlanes_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, Matrix.mul_assoc]
  | pred n ih =>
    rw [sub_eq_add_neg, ← rotPlanes_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hinv,
      Matrix.mul_assoc]

/-- `(x A) (y B)ᵀ = (x A Bᵀ) yᵀ`. -/
private theorem vecMul_dotProduct_vecMul {v : Type*} [Fintype v] (A B : Matrix v v ℝ)
    (x y : v → ℝ) :
    (x ᵥ* A) ⬝ᵥ (y ᵥ* B) = (x ᵥ* (A * Bᵀ)) ⬝ᵥ y := by
  rw [← Matrix.mulVec_transpose B y, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

/-- `(x 𝓡^a) (y 𝓡^b)ᵀ = x 𝓡^{a−b} yᵀ`. -/
private theorem rot_dotProduct (ϑ : pl → ℝ) (a b : ℤ) (x y : Rot pl → ℝ) :
    (x ᵥ* rotPlanes ϑ a) ⬝ᵥ (y ᵥ* rotPlanes ϑ b) = (x ᵥ* rotPlanes ϑ (a - b)) ⬝ᵥ y := by
  rw [vecMul_dotProduct_vecMul, rotPlanes_transpose, rotPlanes_mul, sub_eq_add_neg]

/-- `x K 𝓡^k (y K)ᵀ = x 𝓡^k yᵀ` for an orthogonal `K` that commutes with `𝓡`. -/
private theorem rot_dotProduct_vecMul {ϑ : pl → ℝ} {K : Matrix (Rot pl) (Rot pl) ℝ}
    (hK : K ∈ Matrix.orthogonalGroup (Rot pl) ℝ) (hc : K * rotPlanes ϑ 1 = rotPlanes ϑ 1 * K)
    (k : ℤ) (x y : Rot pl → ℝ) :
    ((x ᵥ* K) ᵥ* rotPlanes ϑ k) ⬝ᵥ (y ᵥ* K) = (x ᵥ* rotPlanes ϑ k) ⬝ᵥ y := by
  have h1 : K * Kᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hK
  rw [vecMul_dotProduct_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, commute_rotPlanes hc,
    Matrix.mul_assoc, h1, Matrix.mul_one]

/-- `(x K) (y K)ᵀ = x yᵀ` for an orthogonal `K`. -/
private theorem dotProduct_vecMul_vecMul {v : Type*} [Fintype v] [DecidableEq v]
    {K : Matrix v v ℝ} (hK : K ∈ Matrix.orthogonalGroup v ℝ) (x y : v → ℝ) :
    (x ᵥ* K) ⬝ᵥ (y ᵥ* K) = x ⬝ᵥ y := by
  have h1 : K * Kᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hK
  rw [vecMul_dotProduct_vecMul, h1, Matrix.vecMul_one]

omit [DecidableEq pl] in
/-- The first `d_R` entries of `y blockdiag(A, B)` are `yʳ A`. -/
private theorem vecMul_wideBlock_zero (A B : Matrix (Rot pl) (Rot pl) ℝ) (y : Wide pl → ℝ) :
    (fun r => (y ᵥ* wideBlock A B) (0, r)) = (fun r => y (0, r)) ᵥ* A := by
  funext r
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [wideBlock]

omit [DecidableEq pl] in
/-- The last `d_R` entries of `y blockdiag(A, B)` are `yˢ B`. -/
private theorem vecMul_wideBlock_one (A B : Matrix (Rot pl) (Rot pl) ℝ) (y : Wide pl → ℝ) :
    (fun r => (y ᵥ* wideBlock A B) (1, r)) = (fun r => y (1, r)) ᵥ* B := by
  funext r
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [wideBlock]

/-- **Step 3 (i).** In the layers 1 and 8 the product of the query of `t` with the key of `s` is
`q̂_t 𝓡^{t−s} k̂_sᵀ`. -/
theorem scoreNarrow_eq (ϑ : pl → ℝ) (σ : ℝ) (qh kh : Fin n → Rot pl → ℝ) (t s : Fin n) :
    scoreNarrow ϑ σ qh kh t s
      = σ * ((qh t ᵥ* rotPlanes ϑ (((t : ℕ) : ℤ) - ((s : ℕ) : ℤ))) ⬝ᵥ kh s) := by
  unfold scoreNarrow
  rw [rot_dotProduct]

/-- **Step 3 (ii).** In the layers 3 and 10 it is
`q̂^rot_t 𝓡^{t−s} (k̂^rot_s)ᵀ + q̂^st_t (k̂^st_{s⁻})ᵀ`. -/
theorem scoreWide_eq (ϑ : pl → ℝ) (σ : ℝ) (qh kh : Fin n → Wide pl → ℝ) (t s : Fin n) :
    scoreWide ϑ σ qh kh t s
      = σ * ((((fun r => qh t (0, r)) ᵥ* rotPlanes ϑ (((t : ℕ) : ℤ) - ((s : ℕ) : ℤ))) ⬝ᵥ
            fun r => kh s (0, r))
          + (fun r => qh t (1, r)) ⬝ᵥ fun r => kh (predFin s) (1, r)) := by
  unfold scoreWide
  rw [rot_dotProduct]

/-- **Step 3 (iii).** In the layers with paired heads it is `q̂_x 𝓡^{φ_x − φ_y} k̂_yᵀ` for two
positions `x` and `y` of one sequence. -/
theorem scorePaired_eq (ϑ : pl → ℝ) (σ : ℝ) (ph : Fin n × Fin 2 → ℤ)
    (qh kh : Fin n × Fin 2 → Rot pl → ℝ) (x y : Fin n × Fin 2) :
    scorePaired ϑ σ ph qh kh x y = σ * ((qh x ᵥ* rotPlanes ϑ (ph x - ph y)) ⬝ᵥ kh y) := by
  unfold scorePaired
  rw [rot_dotProduct]

/-- The scores of the layers 1 and 8 are kept when `q̂` and `k̂` are multiplied by an orthogonal
matrix that commutes with the rotation. -/
theorem scoreNarrow_vecMul (ϑ : pl → ℝ) (σ : ℝ) {K : Matrix (Rot pl) (Rot pl) ℝ}
    (hK : K ∈ Matrix.orthogonalGroup (Rot pl) ℝ) (hc : K * rotPlanes ϑ 1 = rotPlanes ϑ 1 * K)
    (qh kh : Fin n → Rot pl → ℝ) (t s : Fin n) :
    scoreNarrow ϑ σ (fun t => qh t ᵥ* K) (fun t => kh t ᵥ* K) t s = scoreNarrow ϑ σ qh kh t s := by
  rw [scoreNarrow_eq, scoreNarrow_eq, rot_dotProduct_vecMul hK hc]

/-- The scores of the layers 3 and 10, with the key offset, are kept when `q̂` and `k̂` are
multiplied by `blockdiag(A, B)`, with `A` orthogonal and commuting with the rotation and `B`
orthogonal. -/
theorem scoreWide_vecMul (ϑ : pl → ℝ) (σ : ℝ) {A B : Matrix (Rot pl) (Rot pl) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Rot pl) ℝ) (hc : A * rotPlanes ϑ 1 = rotPlanes ϑ 1 * A)
    (hB : B ∈ Matrix.orthogonalGroup (Rot pl) ℝ) (qh kh : Fin n → Wide pl → ℝ) (t s : Fin n) :
    scoreWide ϑ σ (fun t => qh t ᵥ* wideBlock A B) (fun t => kh t ᵥ* wideBlock A B) t s
      = scoreWide ϑ σ qh kh t s := by
  rw [scoreWide_eq, scoreWide_eq]
  simp only [vecMul_wideBlock_zero, vecMul_wideBlock_one]
  rw [rot_dotProduct_vecMul hA hc, dotProduct_vecMul_vecMul hB]

/-- The scores of a sequence of paired heads are kept when `q̂` and `k̂` of both heads are
multiplied by one orthogonal matrix that commutes with the rotation. -/
theorem scorePaired_vecMul (ϑ : pl → ℝ) (σ : ℝ) (ph : Fin n × Fin 2 → ℤ)
    {K : Matrix (Rot pl) (Rot pl) ℝ} (hK : K ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : K * rotPlanes ϑ 1 = rotPlanes ϑ 1 * K) (qh kh : Fin n × Fin 2 → Rot pl → ℝ)
    (x y : Fin n × Fin 2) :
    scorePaired ϑ σ ph (fun x => qh x ᵥ* K) (fun x => kh x ᵥ* K) x y
      = scorePaired ϑ σ ph qh kh x y := by
  rw [scorePaired_eq, scorePaired_eq, rot_dotProduct_vecMul hK hc]

end Scores

section Values

variable {n : ℕ}

/-- **Step 4 (i), one sequence per head.** If the values of every head `i` are multiplied by a
matrix `L i`, so are its weighted sums. -/
theorem ybarSingle_vecMul {hd v : Type*} [Fintype v] (sees : Fin n → Fin n → Prop)
    [DecidableRel sees] (sc : hd → Fin n → Fin n → ℝ) (vals : Fin n → hd → v → ℝ)
    (L : hd → Matrix v v ℝ) (t : Fin n) (i : hd) :
    ybarSingle sees sc (fun s i => vals s i ᵥ* L i) t i = ybarSingle sees sc vals t i ᵥ* L i := by
  unfold ybarSingle
  rw [Matrix.sum_vecMul]
  exact Finset.sum_congr rfl fun s _ => (Matrix.smul_vecMul _ _ _).symm

/-- **Step 4 (i), paired heads.** If the values of both heads of every pair `j` are multiplied
by one matrix `L j`, so are their weighted sums. -/
theorem ybarPaired_vecMul {P v : Type*} [Fintype v] (sees : Fin n × Fin 2 → Fin n × Fin 2 → Prop)
    [DecidableRel sees] (sc : P → Fin n × Fin 2 → Fin n × Fin 2 → ℝ)
    (vals : Fin n → Head P → v → ℝ) (L : P → Matrix v v ℝ) (t : Fin n) (i : Head P) :
    ybarPaired sees sc (fun s i => vals s i ᵥ* L i.2) t i
      = ybarPaired sees sc vals t i ᵥ* L i.2 := by
  unfold ybarPaired
  rw [Matrix.sum_vecMul]
  exact Finset.sum_congr rfl fun y _ => (Matrix.smul_vecMul _ _ _).symm

/-- **Step 4 (ii), the step with `α`.** For `L = κ O` with `O` orthogonal: if `‖v‖² > 10⁻⁸`
before and after the multiplication by `L`, the step commutes with `L`. -/
theorem projClamp_vecMul {v : Type*} [Fintype v] [DecidableEq v] {O : Matrix v v ℝ}
    (hO : O ∈ Matrix.orthogonalGroup v ℝ) (κ α : ℝ) (y vv : v → ℝ)
    (h1 : (1e-8 : ℝ) < vv ⬝ᵥ vv)
    (h2 : (1e-8 : ℝ) < (vv ᵥ* (κ • O)) ⬝ᵥ (vv ᵥ* (κ • O))) :
    projClamp α (y ᵥ* (κ • O)) (vv ᵥ* (κ • O)) = projClamp α y vv ᵥ* (κ • O) := by
  have h3 : ∀ x z : v → ℝ,
      (x ᵥ* (κ • O)) ⬝ᵥ (z ᵥ* (κ • O)) = κ ^ 2 * (x ⬝ᵥ z) := fun x z => by
    rw [Matrix.vecMul_smul, Matrix.vecMul_smul, smul_dotProduct, dotProduct_smul,
      dotProduct_vecMul_vecMul hO, smul_eq_mul, smul_eq_mul]
    ring
  have hκ : κ ^ 2 ≠ 0 := by
    intro h0
    rw [h3, h0, zero_mul] at h2
    norm_num at h2
  unfold projClamp
  rw [max_eq_left h1.le, max_eq_left h2.le, h3, h3, mul_div_mul_left _ _ hκ, Matrix.sub_vecMul,
    Matrix.smul_vecMul]

/-- The step with `α` commutes with every orthogonal matrix, with no condition on `‖v‖`. -/
theorem projClamp_vecMul_orthogonal {v : Type*} [Fintype v] [DecidableEq v] {O : Matrix v v ℝ}
    (hO : O ∈ Matrix.orthogonalGroup v ℝ) (α : ℝ) (y vv : v → ℝ) :
    projClamp α (y ᵥ* O) (vv ᵥ* O) = projClamp α y vv ᵥ* O := by
  unfold projClamp
  rw [dotProduct_vecMul_vecMul hO, dotProduct_vecMul_vecMul hO, Matrix.sub_vecMul,
    Matrix.smul_vecMul]

end Values

end NanoRecord
