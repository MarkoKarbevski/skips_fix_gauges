import Diffusion.Basis.TwoTimesteps

/-!
# Two timesteps fix the basis, with errors

Paper, **Proposition 18** (Two timesteps, with errors): "Let `s_1, …, s_S` be scales, `W` a matrix
with `d` rows and rank `d` whose smallest singular value is `ς`, and `Q` an orthogonal matrix. For scales
`s'_1, …, s'_S` and a matrix `W'` let `ε² = ∑_j ‖Q^⊤ diag(s_j) W - diag(s'_j) W'‖_F²`.
(i) Let `θ_il` be the angle between the lines of `σ_i` and `σ_l`, and `‖σ_i‖ ≤ σ̄` for all `i`. Then
`∑_k ∑_{i<l} Q_ik² Q_lk² ‖σ_i‖² ‖σ_l‖² sin² θ_il ≤ σ̄² ε² / ς²`.
(ii) If `‖σ_i‖ ≥ σ̲ > 0` and `sin θ_il ≥ γ > 0` for all `i ≠ l`, and `ε < γ ς σ̲² / (2 σ̄)`,
there is a signed permutation matrix `Π` with `‖Q - Π‖_F ≤ 2 σ̄ / (γ ς σ̲²) · ε`."

Here `σ_i = (s_{1,i}, …, s_{S,i})`.

* `wedgeSq x y = ‖x‖² ‖y‖² - ⟨x, y⟩²`, which is `‖x‖² ‖y‖² sin² θ` for the angle `θ` of the two
  lines.
* `absorbError`: the number `ε²`.
* The hypothesis on `W` is `ς² ‖v‖² ≤ ‖v W‖²` for all rows `v`, with `ς > 0`. It implies that `W` has rank `d`.
* `sum_wedge_le`: part (i). The sum over `i < l` is one half of the sum over all pairs.
* `exists_signedPerm_near`: part (ii).
-/

namespace Diffusion

open Matrix

variable {S d n : Type*} [Fintype S] [Fintype d] [DecidableEq d] [Fintype n]

/-- `‖x‖² ‖y‖² - ⟨x, y⟩²`, which is `‖x‖² ‖y‖² sin² θ` for the angle `θ` between the lines of `x`
and `y`. -/
def wedgeSq (x y : S → ℝ) : ℝ :=
  (∑ j, x j ^ 2) * (∑ j, y j ^ 2) - (∑ j, x j * y j) ^ 2

/-- The square `ε²` of the error with which the matrices `diag(s'_j) W'` replace the matrices
`Q^⊤ diag(s_j) W`, in the Frobenius norm. -/
def absorbError (s s' : S → d → ℝ) (W W' : Matrix d n ℝ) (Q : Matrix d d ℝ) : ℝ :=
  ∑ j, ∑ k, ∑ r, ((Qᵀ * diagonal (s j) * W - diagonal (s' j) * W') k r) ^ 2

/-- A vector `x` is a multiple of a vector `u` that is a unit vector or zero; the second part says
`‖u‖² u = u`. -/
private theorem exists_direction (x : S → ℝ) :
    ∃ (u : S → ℝ) (c : ℝ), (∀ j, x j = c * u j) ∧ ∀ j, (∑ i, u i ^ 2) * u j = u j := by
  by_cases hx : ∑ i, x i ^ 2 = 0
  · -- `x = 0`: take `u = 0`
    refine ⟨fun _ => 0, 0, fun j => ?_, fun j => by simp⟩
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 hx j
      (Finset.mem_univ j)
    simpa using h
  · -- `x ≠ 0`: take `u = x / ‖x‖`
    have hpos : 0 < ∑ i, x i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) (Ne.symm hx)
    have hr : Real.sqrt (∑ i, x i ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine ⟨fun j => x j / Real.sqrt (∑ i, x i ^ 2), Real.sqrt (∑ i, x i ^ 2),
      fun j => by field_simp, fun j => ?_⟩
    have h1 : ∑ i, (x i / Real.sqrt (∑ i, x i ^ 2)) ^ 2 = 1 := by
      simp only [div_pow]
      rw [← Finset.sum_div, Real.sq_sqrt hpos.le, div_self hx]
    rw [h1, one_mul]

/-- The projection `z ↦ z - ⟨u, z⟩ u` does not make a vector longer. -/
private theorem sum_sq_proj_le {u : S → ℝ} (hu : ∀ j, (∑ i, u i ^ 2) * u j = u j) (z : S → ℝ) :
    ∑ j, (z j - (∑ i, u i * z i) * u j) ^ 2 ≤ ∑ j, z j ^ 2 := by
  set β := ∑ i, u i * z i with hβ
  clear_value β
  have h1 : (∑ i, u i ^ 2) * β = β := by
    rw [hβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hu j]
  have h2 : ∑ j, (z j - β * u j) ^ 2
      = ∑ j, z j ^ 2 - 2 * β * (∑ j, u j * z j) + β ^ 2 * ∑ j, u j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : β ^ 2 * ∑ j, u j ^ 2 = β ^ 2 := by linear_combination β * h1
  rw [h2, ← hβ, h3]
  nlinarith [sq_nonneg β]

/-- The inner product of two vectors is that of their components along `u` plus that of the rest. -/
private theorem sum_mul_split {u : S → ℝ} (hu : ∀ j, (∑ i, u i ^ 2) * u j = u j) (v w : S → ℝ) :
    ∑ j, v j * w j = (∑ i, u i * v i) * (∑ i, u i * w i)
      + ∑ j, (v j - (∑ i, u i * v i) * u j) * (w j - (∑ i, u i * w i) * u j) := by
  set α := ∑ i, u i * v i with hα
  set β := ∑ i, u i * w i with hβ
  clear_value α β
  have h1 : (∑ i, u i ^ 2) * β = β := by
    rw [hβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hu j]
  have h2 : ∑ j, (v j - α * u j) * (w j - β * u j)
      = ∑ j, v j * w j - β * (∑ j, u j * v j) - α * (∑ j, u j * w j)
        + α * β * ∑ j, u j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, ← hα, ← hβ]
  linear_combination (-α) * h1

omit [DecidableEq d] in
/-- For vectors `a_i = α_i u + b_i` with `b_i` orthogonal to `u`, half of the sum of all
`wedgeSq a_i a_l` is at most `(∑ ‖b_i‖²) (∑ ‖a_i‖²)`. -/
private theorem sum_wedge_le_mul {u : S → ℝ} (hu : ∀ j, (∑ i, u i ^ 2) * u j = u j)
    (a : d → S → ℝ) :
    (1 / 2 : ℝ) * ∑ i, ∑ l, wedgeSq (a i) (a l)
      ≤ (∑ i, ∑ j, (a i j - (∑ m, u m * a i m) * u j) ^ 2) * ∑ i, ∑ j, a i j ^ 2 := by
  set α : d → ℝ := fun i => ∑ m, u m * a i m with hα
  set b : d → S → ℝ := fun i j => a i j - α i * u j with hb
  set g : d → ℝ := fun i => ∑ j, b i j ^ 2 with hg
  have hin : ∀ i l, ∑ j, a i j * a l j = α i * α l + ∑ j, b i j * b l j :=
    fun i l => sum_mul_split hu (a i) (a l)
  have hsq : ∀ i, ∑ j, a i j ^ 2 = α i ^ 2 + g i := by
    intro i
    have h := hin i i
    simp only [← pow_two] at h
    exact h
  -- one pair
  have hpair : ∀ i l, wedgeSq (a i) (a l) ≤ α i ^ 2 * g l + g i * α l ^ 2 + g i * g l
      - 2 * ∑ j, (α i * b i j) * (α l * b l j) := by
    intro i l
    have h1 : ∑ j, (α i * b i j) * (α l * b l j) = α i * α l * ∑ j, b i j * b l j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [wedgeSq, hsq, hsq, hin, h1]
    nlinarith [sq_nonneg (∑ j, b i j * b l j)]
  -- the sum of the inner products of the vectors `α_i b_i` is the square of a norm
  have hcross : ∑ i, ∑ l, ∑ j, (α i * b i j) * (α l * b l j) = ∑ j, (∑ i, α i * b i j) ^ 2 := by
    simp only [pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset S))]
    rw [Finset.sum_comm]
  have hcross0 : 0 ≤ ∑ j, (∑ i, α i * b i j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum : ∑ i, ∑ l, wedgeSq (a i) (a l)
      ≤ 2 * ((∑ i, α i ^ 2) * ∑ i, g i) + (∑ i, g i) * ∑ i, g i := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hpair i l).trans ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hcross]
    nlinarith
  have hA : ∑ i, ∑ j, a i j ^ 2 = ∑ i, α i ^ 2 + ∑ i, g i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsq i
  rw [hA]
  show _ ≤ (∑ i, g i) * _
  nlinarith [mul_self_nonneg (∑ i, g i)]

omit [DecidableEq d] in
/-- Part (i) for one column: `a_i` are the columns of a matrix `A`, and `A W` is compared with the
matrix `x y^⊤` of rank one. -/
private theorem column_bound {W : Matrix d n ℝ} {ς : ℝ}
    (hW : ∀ v : d → ℝ, ς ^ 2 * ∑ i, v i ^ 2 ≤ ∑ r, (v ᵥ* W) r ^ 2)
    (a : d → S → ℝ) (x : S → ℝ) (y : n → ℝ) :
    ς ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ l, wedgeSq (a i) (a l))
      ≤ (∑ j, ∑ r, (∑ i, a i j * W i r - x j * y r) ^ 2) * ∑ i, ∑ j, a i j ^ 2 := by
  obtain ⟨u, c, hx, hu⟩ := exists_direction x
  have hA : 0 ≤ ∑ i, ∑ j, a i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- the rows of `B = (I - u u^⊤) A` with the hypothesis on `W`
  have h1 : ς ^ 2 * ∑ i, ∑ j, (a i j - (∑ m, u m * a i m) * u j) ^ 2
      ≤ ∑ j, ∑ r, (∑ i, (a i j - (∑ m, u m * a i m) * u j) * W i r) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hW fun i => a i j - (∑ m, u m * a i m) * u j
  -- `B W = (I - u u^⊤) (A W - x y^⊤)`, since `(I - u u^⊤) x = 0`
  have h2 : ∀ j r, ∑ i, (a i j - (∑ m, u m * a i m) * u j) * W i r
      = (∑ i, a i j * W i r - x j * y r)
        - (∑ m, u m * (∑ i, a i m * W i r - x m * y r)) * u j := by
    intro j r
    have e1 : ∑ m, u m * (∑ i, a i m * W i r - x m * y r)
        = ∑ i, (∑ m, u m * a i m) * W i r - c * y r * ∑ m, u m ^ 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
      · exact Finset.sum_congr rfl fun m _ => by rw [hx m]; ring
    have e2 : ∑ i, (a i j - (∑ m, u m * a i m) * u j) * W i r
        = ∑ i, a i j * W i r - (∑ i, (∑ m, u m * a i m) * W i r) * u j := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, hx j]
    linear_combination (-(c * y r)) * hu j
  -- the projection does not make the columns longer
  have h3 : ∑ j, ∑ r, (∑ i, (a i j - (∑ m, u m * a i m) * u j) * W i r) ^ 2
      ≤ ∑ j, ∑ r, (∑ i, a i j * W i r - x j * y r) ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset S))]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [h2]
    exact sum_sq_proj_le hu fun j => ∑ i, a i j * W i r - x j * y r
  calc ς ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ l, wedgeSq (a i) (a l))
      ≤ ς ^ 2 * ((∑ i, ∑ j, (a i j - (∑ m, u m * a i m) * u j) ^ 2) * ∑ i, ∑ j, a i j ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_wedge_le_mul hu a) (sq_nonneg ς)
    _ = (ς ^ 2 * ∑ i, ∑ j, (a i j - (∑ m, u m * a i m) * u j) ^ 2) * ∑ i, ∑ j, a i j ^ 2 := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1.trans h3) hA

/-- The columns of an orthogonal matrix have norm one. -/
private theorem col_norm {Q : Matrix d d ℝ} (hQ : Q ∈ orthogonalGroup d ℝ) (k : d) :
    ∑ i, Q i k ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff' d ℝ).1 hQ) k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa [pow_two] using h

/-- The rows of an orthogonal matrix have norm one. -/
private theorem row_norm {Q : Matrix d d ℝ} (hQ : Q ∈ orthogonalGroup d ℝ) (i : d) :
    ∑ k, Q i k ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff d ℝ).1 hQ) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa [pow_two] using h

/-- **Proposition 18 (i).** The hypothesis `hW` says that no singular value of `W` is below `ς`. -/
theorem sum_wedge_le {s s' : S → d → ℝ} {W W' : Matrix d n ℝ} {Q : Matrix d d ℝ} {ς σ : ℝ}
    (hς : 0 < ς) (hW : ∀ v : d → ℝ, ς ^ 2 * ∑ i, v i ^ 2 ≤ ∑ r, (v ᵥ* W) r ^ 2)
    (hQ : Q ∈ orthogonalGroup d ℝ) (hσ : ∀ i, ∑ j, s j i ^ 2 ≤ σ ^ 2) :
    ∑ k, (1 / 2 : ℝ) * ∑ i, ∑ l, Q i k ^ 2 * Q l k ^ 2 * wedgeSq (fun j => s j i) (fun j => s j l)
      ≤ σ ^ 2 * absorbError s s' W W' Q / ς ^ 2 := by
  rw [le_div_iff₀ (pow_pos hς 2), Finset.sum_mul, absorbError, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  -- the vectors `a_i = Q_ik σ_i`
  have hcol := column_bound hW (fun i j => Q i k * s j i) (fun j => s' j k) (fun r => W' k r)
  have hw : ∀ i l, wedgeSq (fun j => Q i k * s j i) (fun j => Q l k * s j l)
      = Q i k ^ 2 * Q l k ^ 2 * wedgeSq (fun j => s j i) (fun j => s j l) := by
    intro i l
    have e : ∀ j, Q i k * s j i * (Q l k * s j l) = Q i k * Q l k * (s j i * s j l) :=
      fun j => by ring
    simp only [wedgeSq, mul_pow, e, ← Finset.mul_sum]
    ring
  -- the rows `k` of the matrices of the error
  have he : ∀ j r, (Qᵀ * diagonal (s j) * W - diagonal (s' j) * W') k r
      = ∑ i, Q i k * s j i * W i r - s' j k * W' k r := by
    intro j r
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  -- `‖A‖² = ∑ Q_ik² ‖σ_i‖² ≤ σ²`
  have hA : ∑ i, ∑ j, (Q i k * s j i) ^ 2 ≤ σ ^ 2 := by
    calc ∑ i, ∑ j, (Q i k * s j i) ^ 2 = ∑ i, Q i k ^ 2 * ∑ j, s j i ^ 2 := by
          simp only [mul_pow, ← Finset.mul_sum]
      _ ≤ ∑ i, Q i k ^ 2 * σ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hσ i) (sq_nonneg _)
      _ = σ ^ 2 := by rw [← Finset.sum_mul, col_norm hQ k, one_mul]
  simp only [hw] at hcol
  simp only [he]
  rw [mul_comm]
  refine hcol.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hA
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun r _ => sq_nonneg _)

/-- **Proposition 18 (ii).** The hypothesis `hγ` says that `sin θ_il ≥ γ`. -/
theorem exists_signedPerm_near {s s' : S → d → ℝ} {W W' : Matrix d n ℝ} {Q : Matrix d d ℝ}
    {ς σ τ γ ε : ℝ} (hς : 0 < ς) (hτ : 0 < τ) (hγ0 : 0 < γ) (hσ0 : 0 < σ) (hε : 0 ≤ ε)
    (hW : ∀ v : d → ℝ, ς ^ 2 * ∑ i, v i ^ 2 ≤ ∑ r, (v ᵥ* W) r ^ 2)
    (hQ : Q ∈ orthogonalGroup d ℝ) (hσ : ∀ i, ∑ j, s j i ^ 2 ≤ σ ^ 2)
    (hτs : ∀ i, τ ^ 2 ≤ ∑ j, s j i ^ 2)
    (hγ : ∀ i l, i ≠ l → γ ^ 2 * ((∑ j, s j i ^ 2) * ∑ j, s j l ^ 2)
      ≤ wedgeSq (fun j => s j i) fun j => s j l)
    (herr : absorbError s s' W W' Q ≤ ε ^ 2) (hsmall : ε < γ * ς * τ ^ 2 / (2 * σ)) :
    ∃ Q' : Matrix d d ℝ, IsSignedPerm Q' ∧
      Real.sqrt (∑ i, ∑ k, (Q i k - Q' i k) ^ 2) ≤ 2 * σ / (γ * ς * τ ^ 2) * ε := by
  have hKpos : 0 < γ * ς * τ ^ 2 := by positivity
  -- the largest entry of every column, in the row `p k`
  have hmax : ∀ k, ∃ i, ∀ l, Q l k ^ 2 ≤ Q i k ^ 2 := fun k =>
    haveI : Nonempty d := ⟨k⟩
    Finite.exists_max fun i => Q i k ^ 2
  choose p hp using hmax
  have hle1 : ∀ k, Q (p k) k ^ 2 ≤ 1 := fun k => by
    rw [← col_norm hQ k]
    exact Finset.single_le_sum (f := fun i => Q i k ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ (p k))
  -- the sum over the pairs of one column is at least `1 - max_i Q_ik²`
  have hcolumn : ∀ k, γ ^ 2 * τ ^ 4 * (1 - Q (p k) k ^ 2)
      ≤ ∑ i, ∑ l, Q i k ^ 2 * Q l k ^ 2 * wedgeSq (fun j => s j i) (fun j => s j l) := by
    intro k
    have hterm : ∀ i l, γ ^ 2 * τ ^ 4 * (Q i k ^ 2 * Q l k ^ 2)
        - (if i = l then γ ^ 2 * τ ^ 4 * (Q (p k) k ^ 2 * Q i k ^ 2) else 0)
        ≤ Q i k ^ 2 * Q l k ^ 2 * wedgeSq (fun j => s j i) (fun j => s j l) := by
      intro i l
      by_cases hil : i = l
      · -- equal indices: the wedge is zero
        subst hil
        have h0 : wedgeSq (fun j => s j i) (fun j => s j i) = 0 := by
          simp only [wedgeSq, ← pow_two, sub_self]
        rw [h0, ite_eq_left rfl, mul_zero, ← mul_sub, ← sub_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hp k i)) (sq_nonneg _))
      · -- different indices: the wedge is at least `γ² τ⁴`
        rw [ite_eq_right hil, sub_zero]
        have h1 : τ ^ 2 * τ ^ 2 ≤ (∑ j, s j i ^ 2) * ∑ j, s j l ^ 2 :=
          mul_le_mul (hτs i) (hτs l) (by positivity) ((sq_nonneg τ).trans (hτs i))
        have h2 : γ ^ 2 * τ ^ 4 ≤ wedgeSq (fun j => s j i) (fun j => s j l) := by
          refine le_trans ?_ (hγ i l hil)
          calc γ ^ 2 * τ ^ 4 = γ ^ 2 * (τ ^ 2 * τ ^ 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg γ)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
      hterm i l)
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, col_norm hQ k, mul_one]
    ring
  -- the sum over the columns, with part (i)
  have htotal : ∑ k, (1 - Q (p k) k ^ 2) ≤ 2 * (σ / (γ * ς * τ ^ 2) * ε) ^ 2 := by
    have h1 := sum_wedge_le (s' := s') (W' := W') hς hW hQ hσ
    have h2 : σ ^ 2 * absorbError s s' W W' Q / ς ^ 2 ≤ σ ^ 2 * ε ^ 2 / ς ^ 2 := by gcongr
    have h3 : (1 / 2 : ℝ) * (γ ^ 2 * τ ^ 4 * ∑ k, (1 - Q (p k) k ^ 2)) ≤ σ ^ 2 * ε ^ 2 / ς ^ 2 := by
      refine le_trans ?_ (h1.trans h2)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcolumn k) (by norm_num)
    have h4 : 2 * (σ / (γ * ς * τ ^ 2) * ε) ^ 2
        = 2 * (σ ^ 2 * ε ^ 2 / ς ^ 2) / (γ ^ 2 * τ ^ 4) := by
      field_simp
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  -- the right side is less than `1/2`
  have hhalf : 2 * (σ / (γ * ς * τ ^ 2) * ε) ^ 2 < 1 / 2 := by
    have h1 : σ / (γ * ς * τ ^ 2) * ε < 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hsmall
      rw [div_mul_eq_mul_div, div_lt_iff₀ hKpos]
      linarith
    have h0 : 0 ≤ σ / (γ * ς * τ ^ 2) * ε := by positivity
    nlinarith
  have hbig : ∀ k, 1 / 2 < Q (p k) k ^ 2 := by
    intro k
    have h : 1 - Q (p k) k ^ 2 ≤ ∑ l, (1 - Q (p l) l ^ 2) :=
      Finset.single_le_sum (f := fun l => 1 - Q (p l) l ^ 2)
        (fun l _ => sub_nonneg.2 (hle1 l)) (Finset.mem_univ k)
    linarith
  -- two columns do not have their largest entries in the same row
  have hinj : Function.Injective p := by
    intro k l hkl
    by_contra hne
    have h2 : Q (p k) k ^ 2 + Q (p k) l ^ 2 ≤ ∑ j, Q (p k) j ^ 2 := by
      rw [← Finset.sum_pair hne (f := fun j => Q (p k) j ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
    rw [row_norm hQ] at h2
    have h3 := hbig k
    have h4 := hbig l
    rw [← hkl] at h4
    linarith
  -- the signs of the largest entries
  set e : d → ℝ := fun k => if 0 ≤ Q (p k) k then 1 else -1 with he
  have he1 : ∀ k, e k = 1 ∨ e k = -1 := fun k => by
    by_cases h : 0 ≤ Q (p k) k <;> simp [he, h]
  have hee : ∀ k, e k * Q (p k) k = |Q (p k) k| := fun k => by
    by_cases h : 0 ≤ Q (p k) k
    · simp [he, h, abs_of_nonneg h]
    · simp [he, h, abs_of_neg (not_le.1 h)]
  refine ⟨fun i k => if i = p k then e k else 0,
    ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj), e, he1, fun i k => rfl⟩, ?_⟩
  -- the distance of one column is `2 (1 - |Q_{p k, k}|)`
  have hdist : ∀ k, ∑ i, (Q i k - if i = p k then e k else 0) ^ 2 ≤ 2 * (1 - Q (p k) k ^ 2) := by
    intro k
    have h1 : ∀ i, (Q i k - if i = p k then e k else 0) ^ 2
        = Q i k ^ 2 + if i = p k then 1 - 2 * (e k * Q i k) else 0 := by
      intro i
      by_cases h : i = p k
      · have h2 : e k ^ 2 = 1 := by rcases he1 k with h | h <;> rw [h] <;> norm_num
        rw [ite_eq_left h, ite_eq_left h]
        linear_combination h2
      · rw [ite_eq_right h, ite_eq_right h, sub_zero, add_zero]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      col_norm hQ k, hee]
    have h3 : |Q (p k) k| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
      rw [← pow_two]; exact hle1 k)
    nlinarith [sq_abs (Q (p k) k), abs_nonneg (Q (p k) k)]
  -- the sum over the columns
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Finset.sum_comm]
  calc ∑ k, ∑ i, (Q i k - if i = p k then e k else 0) ^ 2
      ≤ ∑ k, 2 * (1 - Q (p k) k ^ 2) := Finset.sum_le_sum fun k _ => hdist k
    _ = 2 * ∑ k, (1 - Q (p k) k ^ 2) := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 * (σ / (γ * ς * τ ^ 2) * ε) ^ 2) := by linarith
    _ = (2 * σ / (γ * ς * τ ^ 2) * ε) ^ 2 := by ring

end Diffusion
