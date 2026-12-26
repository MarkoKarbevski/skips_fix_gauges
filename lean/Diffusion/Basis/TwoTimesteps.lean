import SkipsLean.Imports

/-!
# Two timesteps fix the basis

Paper, **Theorem 1** (Two timesteps fix the basis): "Let `s₁, s₂ ∈ ℝ^{1×d}` be two scales without
zero entries for which the squares of the ratios `s_{2,i}/s_{1,i}`, `i = 1, …, d`, are pairwise
different. Let `W` be a matrix with `d` rows and rank `d`, and let `Q₁` and `Q₂` be orthogonal. If
there are scales `s₁', s₂'` without zero entries and a matrix `W'` with
`Q_j^⊤ diag(s_j) W = diag(s_j') W'` for `j = 1, 2`, then `Q₁` and `Q₂` are signed permutation
matrices. If `Q₁ = Q₂`, it is enough that the ratios are pairwise different. Every signed
permutation matrix occurs as `Q₁ = Q₂`. The same holds for gates `g₁, g₂`, a matrix `W` with `d`
columns and rank `d`, and the equations `W diag(g_j) Q_j = W' diag(g_j')`."

* `IsSignedPerm`: signed permutation matrices.
* `isSignedPerm_of_scales`, `isSignedPerm_of_scales_eq`, `exists_scales_of_isSignedPerm`: the
  theorem for scales, for two matrices, for one, and the converse.
* `isSignedPerm_of_gates`, `isSignedPerm_of_gates_eq`, `exists_gates_of_isSignedPerm`: the same for
  gates.
-/

namespace Diffusion

open Matrix

variable {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]

/-- **Signed permutation matrices:** column `k` has the entry `1` or `-1` in the row `π k` of a
permutation `π`, and zeros elsewhere. -/
def IsSignedPerm (Q : Matrix d d ℝ) : Prop :=
  ∃ (π : Equiv.Perm d) (e : d → ℝ), (∀ k, e k = 1 ∨ e k = -1) ∧
    ∀ i k, Q i k = if i = π k then e k else 0

/-- An orthogonal matrix whose columns have at most one nonzero entry each is a signed permutation
matrix. -/
theorem isSignedPerm_of_columns {Q : Matrix d d ℝ} (hQ : Q ∈ orthogonalGroup d ℝ)
    (h : ∀ i j k, Q i k ≠ 0 → Q j k ≠ 0 → i = j) : IsSignedPerm Q := by
  have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' d ℝ).1 hQ
  have hQ2 : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff d ℝ).1 hQ
  -- every column has norm one, so it has a nonzero entry
  have hcol : ∀ k, ∃ i, Q i k ≠ 0 := by
    intro k
    by_contra hk
    push Not at hk
    have h1 := congrFun (congrFun hQ1 k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [Matrix.transpose_apply, hk, mul_zero, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  choose p hp using hcol
  -- the other entries of the column vanish
  have hzero : ∀ i k, i ≠ p k → Q i k = 0 := fun i k hik => by
    by_contra hne
    exact hik (h i (p k) k hne (hp k))
  -- the entry in the row `p k` is `1` or `-1`
  have hone : ∀ k, Q (p k) k = 1 ∨ Q (p k) k = -1 := by
    intro k
    have h1 := congrFun (congrFun hQ1 k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (p k)
      (fun i _ hi => by rw [hzero i k hi, mul_zero]) (fun hk => absurd (Finset.mem_univ _) hk),
      Matrix.transpose_apply] at h1
    exact mul_self_eq_one_iff.1 h1
  -- two columns do not share a row, since the rows have norm one
  have hinj : Function.Injective p := by
    intro k l hkl
    by_contra hne
    have h1 := congrFun (congrFun hQ2 (p k)) (p k)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [Matrix.transpose_apply] at h1
    have h2 : Q (p k) k * Q (p k) k + Q (p k) l * Q (p k) l
        ≤ ∑ j, Q (p k) j * Q (p k) j := by
      rw [← Finset.sum_pair hne (f := fun j => Q (p k) j * Q (p k) j)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => mul_self_nonneg _
    have h3 : Q (p k) k * Q (p k) k = 1 := by
      rcases hone k with h | h <;> rw [h] <;> norm_num
    have h4 : Q (p k) l * Q (p k) l = 1 := by
      rw [hkl]
      rcases hone l with h | h <;> rw [h] <;> norm_num
    linarith
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj), fun k => Q (p k) k, hone,
    fun i k => ?_⟩
  show Q i k = if i = p k then Q (p k) k else 0
  by_cases hik : i = p k
  · rw [ite_eq_left hik, hik]
  · rw [ite_eq_right hik, hzero i k hik]

/-- The equation of the theorem without the matrix `W`: `Q₂^⊤ diag(r) = diag(ρ) Q₁^⊤` for the
entrywise ratios `r = s₂/s₁` and `ρ = s₂'/s₁'`, entry by entry. -/
private theorem ratio_equation {s₁ s₂ s₁' s₂' : d → ℝ} (h₁ : ∀ i, s₁ i ≠ 0)
    (h₁' : ∀ i, s₁' i ≠ 0) {W W' : Matrix d n ℝ} (hW : W.rank = Fintype.card d)
    {Q₁ Q₂ : Matrix d d ℝ} (e₁ : Q₁ᵀ * diagonal s₁ * W = diagonal s₁' * W')
    (e₂ : Q₂ᵀ * diagonal s₂ * W = diagonal s₂' * W') (i k : d) :
    Q₂ i k * (s₂ i / s₁ i) = s₂' k / s₁' k * Q₁ i k := by
  -- `W` has a right inverse
  obtain ⟨V, hV⟩ : ∃ V : Matrix n d ℝ, W * V = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hW)
  have e₁' : Q₁ᵀ * diagonal s₁ = diagonal s₁' * (W' * V) := by
    rw [← Matrix.mul_assoc, ← e₁, Matrix.mul_assoc, hV, Matrix.mul_one]
  have e₂' : Q₂ᵀ * diagonal s₂ = diagonal s₂' * (W' * V) := by
    rw [← Matrix.mul_assoc, ← e₂, Matrix.mul_assoc, hV, Matrix.mul_one]
  have a₁ := congrFun (congrFun e₁' k) i
  have a₂ := congrFun (congrFun e₂' k) i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at a₁ a₂
  have h1 := h₁ i
  have h2 := h₁' k
  field_simp
  calc Q₂ i k * s₂ i * s₁' k = s₂' k * (s₁' k * (W' * V) k i) := by rw [a₂]; ring
    _ = s₁ i * s₂' k * Q₁ i k := by rw [← a₁]; ring

/-- **Theorem 1 (Two timesteps fix the basis), for scales.** -/
theorem isSignedPerm_of_scales {s₁ s₂ s₁' s₂' : d → ℝ} (h₁ : ∀ i, s₁ i ≠ 0) (h₂ : ∀ i, s₂ i ≠ 0)
    (h₁' : ∀ i, s₁' i ≠ 0) (h₂' : ∀ i, s₂' i ≠ 0)
    (hr : Function.Injective fun i => (s₂ i / s₁ i) ^ 2) {W W' : Matrix d n ℝ}
    (hW : W.rank = Fintype.card d) {Q₁ Q₂ : Matrix d d ℝ} (hQ₁ : Q₁ ∈ orthogonalGroup d ℝ)
    (hQ₂ : Q₂ ∈ orthogonalGroup d ℝ) (e₁ : Q₁ᵀ * diagonal s₁ * W = diagonal s₁' * W')
    (e₂ : Q₂ᵀ * diagonal s₂ * W = diagonal s₂' * W') : IsSignedPerm Q₁ ∧ IsSignedPerm Q₂ := by
  set r : d → ℝ := fun i => s₂ i / s₁ i with hrdef
  set ρ : d → ℝ := fun k => s₂' k / s₁' k with hρdef
  have key : ∀ i k, Q₂ i k * r i = ρ k * Q₁ i k := ratio_equation h₁ h₁' hW e₁ e₂
  have hr0 : ∀ i, r i ≠ 0 := fun i => div_ne_zero (h₂ i) (h₁ i)
  have hρ0 : ∀ k, ρ k ≠ 0 := fun k => div_ne_zero (h₂' k) (h₁' k)
  -- "Multiply each side by its transpose": `Q₂^⊤ diag(r)² Q₂ = diag(ρ)²`, so `diag(r)² Q₂ = Q₂
  -- diag(ρ)²`
  have m : diagonal r * Q₂ = Q₁ * diagonal ρ := by
    ext i k
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm, key i k, mul_comm]
  have hQ1 : Q₁ᵀ * Q₁ = 1 := (mem_orthogonalGroup_iff' d ℝ).1 hQ₁
  have hQ2 : Q₂ * Q₂ᵀ = 1 := (mem_orthogonalGroup_iff d ℝ).1 hQ₂
  have m2 : Q₂ᵀ * (diagonal r * diagonal r) * Q₂ = diagonal ρ * diagonal ρ := by
    have h := congrArg (fun M => Mᵀ * M) m
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose] at h
    calc Q₂ᵀ * (diagonal r * diagonal r) * Q₂ = Q₂ᵀ * diagonal r * (diagonal r * Q₂) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal ρ * Q₁ᵀ * (Q₁ * diagonal ρ) := h
      _ = diagonal ρ * (Q₁ᵀ * Q₁) * diagonal ρ := by simp only [Matrix.mul_assoc]
      _ = diagonal ρ * diagonal ρ := by rw [hQ1, Matrix.mul_one]
  have m3 : diagonal r * diagonal r * Q₂ = Q₂ * (diagonal ρ * diagonal ρ) := by
    rw [← m2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have e : ∀ i k, r i ^ 2 * Q₂ i k = Q₂ i k * ρ k ^ 2 := by
    intro i k
    have h := congrFun (congrFun m3 i) k
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at h
    rw [pow_two, pow_two]
    exact h
  -- "each of them has only one nonzero entry"
  have c₂ : ∀ i j k, Q₂ i k ≠ 0 → Q₂ j k ≠ 0 → i = j := by
    intro i j k hi hj
    refine hr ?_
    show r i ^ 2 = r j ^ 2
    have hi' := e i k
    have hj' := e j k
    rw [mul_comm] at hi' hj'
    exact (mul_left_cancel₀ hi hi').trans (mul_left_cancel₀ hj hj').symm
  -- "Then `Q₁^⊤ = diag(ρ)⁻¹ Q₂^⊤ diag(r)` has the same zeros"
  have z : ∀ i k, Q₁ i k ≠ 0 → Q₂ i k ≠ 0 := by
    intro i k h1 h2
    have h := key i k
    rw [h2, zero_mul] at h
    exact (mul_ne_zero (hρ0 k) h1) h.symm
  exact ⟨isSignedPerm_of_columns hQ₁ fun i j k hi hj => c₂ i j k (z i k hi) (z j k hj),
    isSignedPerm_of_columns hQ₂ c₂⟩

/-- **Theorem 1 for one matrix:** "If `Q₁ = Q₂`, it is enough that the ratios are pairwise
different." -/
theorem isSignedPerm_of_scales_eq {s₁ s₂ s₁' s₂' : d → ℝ} (h₁ : ∀ i, s₁ i ≠ 0)
    (h₁' : ∀ i, s₁' i ≠ 0) (hr : Function.Injective fun i => s₂ i / s₁ i) {W W' : Matrix d n ℝ}
    (hW : W.rank = Fintype.card d) {Q : Matrix d d ℝ} (hQ : Q ∈ orthogonalGroup d ℝ)
    (e₁ : Qᵀ * diagonal s₁ * W = diagonal s₁' * W')
    (e₂ : Qᵀ * diagonal s₂ * W = diagonal s₂' * W') : IsSignedPerm Q := by
  refine isSignedPerm_of_columns hQ fun i j k hi hj => hr ?_
  -- "the equation says that `(ρ_k - r_i) Q_ik = 0` for all `i` and `k`"
  have e := ratio_equation h₁ h₁' hW e₁ e₂
  have hi' := e i k
  have hj' := e j k
  rw [mul_comm] at hi' hj'
  exact (mul_right_cancel₀ hi hi').trans (mul_right_cancel₀ hj hj').symm

/-- A signed permutation matrix is orthogonal. -/
theorem IsSignedPerm.mem_orthogonalGroup {Q : Matrix d d ℝ} (hQ : IsSignedPerm Q) :
    Q ∈ orthogonalGroup d ℝ := by
  obtain ⟨π, e, he, hQe⟩ := hQ
  refine (mem_orthogonalGroup_iff' d ℝ).2 ?_
  ext k l
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hQe]
  rw [Finset.sum_eq_single (π k) (fun i _ hi => by rw [ite_eq_right hi, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, Matrix.one_apply_eq]
    rcases he k with h | h <;> rw [h] <;> norm_num
  · rw [ite_eq_right fun h => hkl (π.injective h), mul_zero, Matrix.one_apply_ne hkl]

omit [Fintype n] in
/-- **Theorem 1, the converse:** "Every signed permutation matrix occurs as `Q₁ = Q₂`", for any two
scales, with `W' = Q^⊤ W`. -/
theorem exists_scales_of_isSignedPerm {Q : Matrix d d ℝ} (hQ : IsSignedPerm Q) {s₁ s₂ : d → ℝ}
    (h₁ : ∀ i, s₁ i ≠ 0) (h₂ : ∀ i, s₂ i ≠ 0) (W : Matrix d n ℝ) :
    ∃ (s₁' s₂' : d → ℝ) (W' : Matrix d n ℝ), (∀ i, s₁' i ≠ 0) ∧ (∀ i, s₂' i ≠ 0) ∧
      Qᵀ * diagonal s₁ * W = diagonal s₁' * W' ∧ Qᵀ * diagonal s₂ * W = diagonal s₂' * W' := by
  obtain ⟨π, e, he, hQe⟩ := hQ
  -- `Q^⊤ diag(s) = diag(s ∘ π) Q^⊤`
  have key : ∀ s : d → ℝ, Qᵀ * diagonal s = diagonal (fun k => s (π k)) * Qᵀ := by
    intro s
    ext k i
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, hQe]
    by_cases h : i = π k
    · rw [ite_eq_left h, h, mul_comm]
    · rw [ite_eq_right h, zero_mul, mul_zero]
  exact ⟨fun k => s₁ (π k), fun k => s₂ (π k), Qᵀ * W, fun k => h₁ _, fun k => h₂ _,
    by rw [key, Matrix.mul_assoc], by rw [key, Matrix.mul_assoc]⟩

/-- **Theorem 1 for gates.** "The statement on gates is the transpose." -/
theorem isSignedPerm_of_gates {g₁ g₂ g₁' g₂' : d → ℝ} (h₁ : ∀ i, g₁ i ≠ 0) (h₂ : ∀ i, g₂ i ≠ 0)
    (h₁' : ∀ i, g₁' i ≠ 0) (h₂' : ∀ i, g₂' i ≠ 0)
    (hr : Function.Injective fun i => (g₂ i / g₁ i) ^ 2) {W W' : Matrix n d ℝ}
    (hW : W.rank = Fintype.card d) {Q₁ Q₂ : Matrix d d ℝ} (hQ₁ : Q₁ ∈ orthogonalGroup d ℝ)
    (hQ₂ : Q₂ ∈ orthogonalGroup d ℝ) (e₁ : W * diagonal g₁ * Q₁ = W' * diagonal g₁')
    (e₂ : W * diagonal g₂ * Q₂ = W' * diagonal g₂') : IsSignedPerm Q₁ ∧ IsSignedPerm Q₂ := by
  refine isSignedPerm_of_scales h₁ h₂ h₁' h₂' hr (W := Wᵀ) (W' := W'ᵀ)
    ((Matrix.rank_transpose W).trans hW) hQ₁ hQ₂ ?_ ?_
  · have h := congrArg Matrix.transpose e₁
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose, ← Matrix.mul_assoc] at h
  · have h := congrArg Matrix.transpose e₂
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose, ← Matrix.mul_assoc] at h

/-- **Theorem 1 for gates and one matrix.** -/
theorem isSignedPerm_of_gates_eq {g₁ g₂ g₁' g₂' : d → ℝ} (h₁ : ∀ i, g₁ i ≠ 0)
    (h₁' : ∀ i, g₁' i ≠ 0) (hr : Function.Injective fun i => g₂ i / g₁ i) {W W' : Matrix n d ℝ}
    (hW : W.rank = Fintype.card d) {Q : Matrix d d ℝ} (hQ : Q ∈ orthogonalGroup d ℝ)
    (e₁ : W * diagonal g₁ * Q = W' * diagonal g₁')
    (e₂ : W * diagonal g₂ * Q = W' * diagonal g₂') : IsSignedPerm Q := by
  refine isSignedPerm_of_scales_eq (s₂' := g₂') h₁ h₁' hr (W := Wᵀ) (W' := W'ᵀ)
    ((Matrix.rank_transpose W).trans hW) hQ ?_ ?_
  · have h := congrArg Matrix.transpose e₁
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose, ← Matrix.mul_assoc] at h
  · have h := congrArg Matrix.transpose e₂
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose, ← Matrix.mul_assoc] at h

omit [Fintype n] in
/-- **Theorem 1 for gates, the converse,** with `W' = W Q`. -/
theorem exists_gates_of_isSignedPerm {Q : Matrix d d ℝ} (hQ : IsSignedPerm Q) {g₁ g₂ : d → ℝ}
    (h₁ : ∀ i, g₁ i ≠ 0) (h₂ : ∀ i, g₂ i ≠ 0) (W : Matrix n d ℝ) :
    ∃ (g₁' g₂' : d → ℝ) (W' : Matrix n d ℝ), (∀ i, g₁' i ≠ 0) ∧ (∀ i, g₂' i ≠ 0) ∧
      W * diagonal g₁ * Q = W' * diagonal g₁' ∧ W * diagonal g₂ * Q = W' * diagonal g₂' := by
  obtain ⟨g₁', g₂', W', h₁', h₂', e₁, e₂⟩ := exists_scales_of_isSignedPerm hQ h₁ h₂ Wᵀ
  refine ⟨g₁', g₂', W'ᵀ, h₁', h₂', ?_, ?_⟩
  · have h := congrArg Matrix.transpose e₁
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.transpose_transpose, ← Matrix.mul_assoc] at h
  · have h := congrArg Matrix.transpose e₂
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.transpose_transpose, ← Matrix.mul_assoc] at h

end Diffusion
