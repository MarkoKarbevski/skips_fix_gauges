import HyperLatent.Sinkhorn.Derivative

/-!
# Finitely many steps of the Sinkhorn iteration

Paper, Section 4.2: the map `𝒮` "rescales the rows and columns of the entrywise exponential `e^Ω` to
a doubly stochastic matrix […]. The iteration of Sinkhorn and Knopp (1967) converges to it, and the
models use `20` steps." Appendix D.2: "Each step normalizes the columns and then the rows of the
matrix to sum one, starting from `e^Ω`. Let `𝒮_K(Ω)` be the matrix after `K` steps, which converges
to `𝒮(Ω)` as `K → ∞`."

* `normCols`, `normRows`: the matrix whose columns, or rows, are divided by their sums.
* `sinkhornStep`: one step, first the columns and then the rows; `sinkhornIter K Ω`: the matrix
  `𝒮_K(Ω)` after `K` steps from `e^Ω`.
* `columnLogits n`: the space of the matrices `𝟏 μ'^⊤`. The first normalization of the columns
  removes it from the logits exactly (`sinkhornIter_add`). Its dimension is `n`.
* `mem_columnLogits_of_sum_col` (Lemma 16): nothing else is removed. If the sum of one column of
  `𝒮_K(Ω)` does not move along `X`, at any `Ω`, then `X = 𝟏 μ'^⊤`.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

section Steps

variable {p q : Type*} [Fintype p] [Fintype q]

/-- The columns of a matrix, divided by their sums. -/
noncomputable def normCols (M : Matrix p q ℝ) : Matrix p q ℝ :=
  Matrix.of fun i j => M i j / ∑ k, M k j

/-- The rows of a matrix, divided by their sums. -/
noncomputable def normRows (M : Matrix p q ℝ) : Matrix p q ℝ :=
  Matrix.of fun i j => M i j / ∑ k, M i k

/-- **One step of the iteration of Sinkhorn and Knopp:** it normalizes the columns, then the
rows. -/
noncomputable def sinkhornStep (M : Matrix p q ℝ) : Matrix p q ℝ := normRows (normCols M)

end Steps

variable {n : ℕ}

/-- **The matrix `𝒮_K(Ω)`** after the first `K` steps of the iteration, starting from the entrywise
exponential `e^Ω`. -/
noncomputable def sinkhornIter (K : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sinkhornStep^[K] (Ω.map Real.exp)

/-- **The space of the matrices `𝟏 μ'^⊤`:** a number is added to every column of the logits. -/
def columnLogits (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | ∃ μ' : Fin n → ℝ, ∀ i j, X i j = μ' j}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨μ, h⟩ ⟨ρ, h'⟩
    exact ⟨μ + ρ, fun i j => by simp only [Matrix.add_apply, h, h', Pi.add_apply]⟩
  smul_mem' := by
    rintro c X ⟨μ, h⟩
    exact ⟨c • μ, fun i j => by simp only [Matrix.smul_apply, h, Pi.smul_apply]⟩

/-- **The logits with columns that add up to zero:** `X ↦ X - 𝟏 (𝟏^⊤ X / n)`, a projection whose
kernel is the space of the matrices `𝟏 μ'^⊤`. -/
noncomputable def centerCols (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun X := Matrix.of fun i j => X i j - (∑ k, X k j) / n
  map_add' X Y := by
    ext i j
    simp only [Matrix.add_apply, of_apply, Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- The entries of `centerCols n X`. -/
theorem centerCols_apply (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerCols n X i j = X i j - (∑ k, X k j) / n := rfl

/-- An index of `Fin n` shows that `n ≠ 0`, also as a real number. -/
private theorem cast_ne_zero_it (i : Fin n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 i.pos.ne'

/-- The columns of `centerCols n X` add up to zero. -/
theorem sum_col_centerCols (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i, centerCols n X i j = 0 := by
  simp only [centerCols_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (cast_ne_zero_it j), sub_self]

/-- `centerCols n` is a projection. -/
theorem centerCols_centerCols (X : Matrix (Fin n) (Fin n) ℝ) :
    centerCols n (centerCols n X) = centerCols n X := by
  ext i j
  rw [centerCols_apply (centerCols n X), sum_col_centerCols, zero_div, sub_zero]

/-- The kernel of `centerCols n` is the space of the matrices `𝟏 μ'^⊤`. -/
theorem centerCols_eq_zero_iff {X : Matrix (Fin n) (Fin n) ℝ} :
    centerCols n X = 0 ↔ X ∈ columnLogits n := by
  constructor
  · -- `X` is the matrix of the means of its columns
    intro h
    refine ⟨fun j => (∑ k, X k j) / n, fun i j => ?_⟩
    have h1 : centerCols n X i j = 0 := by rw [h]; rfl
    rw [centerCols_apply] at h1
    exact sub_eq_zero.1 h1
  · rintro ⟨μ', h⟩
    ext i j
    simp only [centerCols_apply, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Matrix.zero_apply]
    rw [mul_div_cancel_left₀ _ (cast_ne_zero_it i), sub_self]

/-- The space of the matrices `𝟏 μ'^⊤` has the dimension `n`. -/
theorem finrank_columnLogits (n : ℕ) : Module.finrank ℝ (columnLogits n) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Module.finrank_zero_of_subsingleton
  -- the space is the range of the injective map `μ' ↦ 𝟏 μ'^⊤`
  let f : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun μ' => Matrix.of fun _ j => μ' j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range f = columnLogits n := by
    ext X
    constructor
    · rintro ⟨μ', rfl⟩
      exact ⟨μ', fun _ _ => rfl⟩
    · rintro ⟨μ', h⟩
      exact ⟨μ', by ext i j; exact (h i j).symm⟩
  have hinj : Function.Injective f := fun μ ρ h =>
    funext fun j => congrFun (congrFun h ⟨0, hpos⟩) j
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-! ### The entries and the sums of the rows and columns after one step -/

section StepLemmas

variable {p q : Type*} [Fintype p] [Fintype q] {M : Matrix p q ℝ}

omit [Fintype q] in
/-- The normalization of the columns keeps positive entries positive. -/
private theorem normCols_pos_it (h : ∀ i j, 0 < M i j) (i : p) (j : q) : 0 < normCols M i j :=
  div_pos (h i j) (Finset.sum_pos (fun k _ => h k j) ⟨i, Finset.mem_univ i⟩)

omit [Fintype p] in
/-- The normalization of the rows keeps positive entries positive. -/
private theorem normRows_pos_it (h : ∀ i j, 0 < M i j) (i : p) (j : q) : 0 < normRows M i j :=
  div_pos (h i j) (Finset.sum_pos (fun k _ => h i k) ⟨j, Finset.mem_univ j⟩)

/-- One step keeps positive entries positive. -/
private theorem sinkhornStep_pos_it (h : ∀ i j, 0 < M i j) (i : p) (j : q) :
    0 < sinkhornStep M i j :=
  normRows_pos_it (normCols_pos_it h) i j

/-- Every number of steps keeps positive entries positive. -/
private theorem iterate_pos_it (h : ∀ i j, 0 < M i j) (K : ℕ) :
    ∀ i j, 0 < sinkhornStep^[K] M i j := by
  induction K with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact sinkhornStep_pos_it ih

omit [Fintype q] in
/-- A normalized column adds up to one. -/
private theorem sum_col_normCols_it {j : q} (h : ∑ k, M k j ≠ 0) : ∑ i, normCols M i j = 1 := by
  simp only [normCols, of_apply, ← Finset.sum_div]
  exact div_self h

omit [Fintype p] in
/-- A normalized row adds up to one. -/
private theorem sum_row_normRows_it {i : p} (h : ∑ k, M i k ≠ 0) : ∑ j, normRows M i j = 1 := by
  simp only [normRows, of_apply, ← Finset.sum_div]
  exact div_self h

/-- After one step the rows of a matrix with positive entries add up to one. -/
private theorem sum_row_sinkhornStep_it [Nonempty q] (h : ∀ i j, 0 < M i j) (i : p) :
    ∑ j, sinkhornStep M i j = 1 :=
  sum_row_normRows_it
    (Finset.sum_pos (fun k _ => normCols_pos_it h i k) Finset.univ_nonempty).ne'

/-- After `K ≥ 1` steps the rows of a matrix with positive entries add up to one. -/
private theorem sum_row_iterate_it [Nonempty q] (h : ∀ i j, 0 < M i j) {K : ℕ} (hK : 1 ≤ K)
    (i : p) : ∑ j, sinkhornStep^[K] M i j = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [Function.iterate_succ_apply']
  exact sum_row_sinkhornStep_it (iterate_pos_it h k) i

end StepLemmas

section Square

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

omit [DecidableEq ι] in
/-- The normalization of the columns does not change a matrix whose columns add up to one. -/
private theorem normCols_eq_self_it (h : ∀ j, ∑ i, M i j = 1) : normCols M = M := by
  ext i j
  simp only [normCols, of_apply, h, div_one]

omit [DecidableEq ι] in
/-- The normalization of the rows does not change a matrix whose rows add up to one. -/
private theorem normRows_eq_self_it (h : ∀ i, ∑ j, M i j = 1) : normRows M = M := by
  ext i j
  simp only [normRows, of_apply, h, div_one]

/-- No number of steps changes a doubly stochastic matrix. -/
private theorem iterate_eq_self_it (h : M ∈ doublyStochastic ℝ ι) (K : ℕ) :
    sinkhornStep^[K] M = M := by
  refine Function.iterate_fixed ?_ K
  rw [sinkhornStep, normCols_eq_self_it (sum_col_of_mem_doublyStochastic h),
    normRows_eq_self_it (sum_row_of_mem_doublyStochastic h)]

end Square

/-- The entries of `e^Ω` are positive. -/
private theorem map_exp_pos_it (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 < Ω.map Real.exp i j := Real.exp_pos _

/-- The entries of `𝒮_K(Ω)` are positive. -/
theorem sinkhornIter_pos (K : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 < sinkhornIter K Ω i j :=
  iterate_pos_it (map_exp_pos_it Ω) K i j

/-- The rows of `𝒮_K(Ω)` add up to one, as every step ends with them. -/
theorem sum_row_sinkhornIter {K : ℕ} (hK : 1 ≤ K) (Ω : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, sinkhornIter K Ω i j = 1 :=
  have : Nonempty (Fin n) := ⟨i⟩
  sum_row_iterate_it (map_exp_pos_it Ω) hK i

/-- **The first step removes `𝟏 μ'^⊤` exactly:** `𝒮_K(Ω + 𝟏 μ'^⊤) = 𝒮_K(Ω)`. -/
theorem sinkhornIter_add {K : ℕ} (hK : 1 ≤ K) (Ω : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ columnLogits n) :
    sinkhornIter K (Ω + X) = sinkhornIter K Ω := by
  obtain ⟨μ', h⟩ := hX
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  -- the factor `e^{μ'_j}` of the column `j` cancels in the first normalization
  have h1 : normCols ((Ω + X).map Real.exp) = normCols (Ω.map Real.exp) := by
    ext i j
    simp only [normCols, of_apply, Matrix.map_apply, Matrix.add_apply, h, Real.exp_add,
      ← Finset.sum_mul]
    exact mul_div_mul_right _ _ (Real.exp_pos _).ne'
  rw [sinkhornIter, sinkhornIter, Function.iterate_succ_apply, Function.iterate_succ_apply,
    sinkhornStep, h1, sinkhornStep]

/-- A matrix-valued map is analytic if its entries are. -/
private theorem analytic_of_entries_it {P p q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype p] [Fintype q] {f : P → Matrix p q ℝ}
    (h : ∀ i j, AnalyticOnNhd ℝ (fun x => f x i j) Set.univ) : AnalyticOnNhd ℝ f Set.univ :=
  AnalyticOnNhd.pi fun i => AnalyticOnNhd.pi fun j => h i j

/-- One step keeps analytic positive entries analytic. -/
private theorem analytic_sinkhornStep_it {P p q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype p] [Fintype q] {f : P → Matrix p q ℝ}
    (h : ∀ i j, AnalyticOnNhd ℝ (fun x => f x i j) Set.univ) (hpos : ∀ x i j, 0 < f x i j)
    (i : p) (j : q) : AnalyticOnNhd ℝ (fun x => sinkhornStep (f x) i j) Set.univ := by
  have h1 : ∀ i j, AnalyticOnNhd ℝ (fun x => normCols (f x) i j) Set.univ := fun i j x hx =>
    (h i j x hx).fun_div (Finset.analyticAt_fun_sum _ fun k _ => h k j x hx)
      (Finset.sum_pos (fun k _ => hpos x k j) ⟨i, Finset.mem_univ i⟩).ne'
  exact fun x hx => (h1 i j x hx).fun_div (Finset.analyticAt_fun_sum _ fun k _ => h1 i k x hx)
    (Finset.sum_pos (fun k _ => normCols_pos_it (hpos x) i k) ⟨j, Finset.mem_univ j⟩).ne'

/-- **The map `𝒮_K` is analytic.** -/
theorem analyticOnNhd_sinkhornIter (K : ℕ) :
    AnalyticOnNhd ℝ (sinkhornIter K : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      Set.univ := by
  refine analytic_of_entries_it ?_
  induction K with
  | zero =>
    intro i j Ω _
    have h1 : AnalyticAt ℝ (fun Ω : Fin n → Fin n → ℝ => Ω i j) Ω :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i)).analyticAt Ω
    exact h1.rexp
  | succ k ih =>
    intro i j
    have h1 := analytic_sinkhornStep_it ih (sinkhornIter_pos k) i j
    simp only [sinkhornIter, Function.iterate_succ_apply']
    exact h1

/-- `𝒮_K(0) = 𝟏 𝟏^⊤ / n`. -/
theorem sinkhornIter_zero {K : ℕ} (hK : 1 ≤ K) (i j : Fin n) :
    sinkhornIter K (0 : Matrix (Fin n) (Fin n) ℝ) i j = (n : ℝ)⁻¹ := by
  have hn := cast_ne_zero_it i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  -- the first step gives the matrix `𝟏 𝟏^⊤ / n`, which is doubly stochastic
  have h1 : sinkhornStep ((0 : Matrix (Fin n) (Fin n) ℝ).map Real.exp)
      = Matrix.of fun _ _ => (n : ℝ)⁻¹ := by
    ext i j
    simp only [sinkhornStep, normRows, normCols, of_apply, Matrix.map_apply, Matrix.zero_apply,
      Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_div]
    rw [mul_inv_cancel₀ hn, div_one]
  have h2 : (Matrix.of fun _ _ => (n : ℝ)⁻¹) ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.2 ⟨fun _ _ => inv_nonneg.2 (Nat.cast_nonneg n),
      fun _ => ?_, fun _ => ?_⟩ <;>
    simp only [of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn]
  rw [sinkhornIter, Function.iterate_succ_apply, h1, iterate_eq_self_it h2, of_apply]

/-! ### Going back from a doubly stochastic result -/

section Descent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- If the columns of an invertible matrix add up to one before and after the normalization of the
rows, then its rows already add up to one: with their sums `ρ`, `∑_i (1/ρ_i - 1) M_ij = 0`. -/
private theorem sum_row_eq_one_it (hdet : M.det ≠ 0) (hcol : ∀ j, ∑ i, M i j = 1)
    (h : ∀ j, ∑ i, normRows M i j = 1) (i : ι) : ∑ j, M i j = 1 := by
  have h1 : (fun i => (∑ k, M i k)⁻¹ - 1) ᵥ* M = 0 := by
    ext j
    have h2 : ∀ i, ((∑ k, M i k)⁻¹ - 1) * M i j = normRows M i j - M i j := fun i => by
      rw [normRows, of_apply, div_eq_inv_mul, sub_one_mul]
    simp only [vecMul, dotProduct, h2, Finset.sum_sub_distrib, h, hcol, sub_self, Pi.zero_apply]
  have h3 := congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h1) i
  exact inv_eq_one.1 (sub_eq_zero.1 h3)

/-- The same for the columns. -/
private theorem sum_col_eq_one_it (hdet : M.det ≠ 0) (hrow : ∀ i, ∑ j, M i j = 1)
    (h : ∀ i, ∑ j, normCols M i j = 1) (j : ι) : ∑ i, M i j = 1 :=
  sum_row_eq_one_it (M := Mᵀ) (by rwa [det_transpose]) hrow h j

/-- The normalization of the columns keeps an invertible matrix invertible. -/
private theorem det_normCols_it (hpos : ∀ i j, 0 < M i j) (hdet : M.det ≠ 0) :
    (normCols M).det ≠ 0 := by
  have h1 : normCols M = M * diagonal fun j => (∑ k, M k j)⁻¹ := by
    ext i j
    rw [mul_diagonal, normCols, of_apply, div_eq_mul_inv]
  rw [h1, det_mul, det_diagonal]
  exact mul_ne_zero hdet (Finset.prod_ne_zero_iff.2 fun j _ =>
    inv_ne_zero (Finset.sum_pos (fun k _ => hpos k j) ⟨j, Finset.mem_univ j⟩).ne')

/-- One step keeps an invertible matrix invertible. -/
private theorem det_sinkhornStep_it (hpos : ∀ i j, 0 < M i j) (hdet : M.det ≠ 0) :
    (sinkhornStep M).det ≠ 0 := by
  have h1 : sinkhornStep M = (normCols (normCols M)ᵀ)ᵀ := rfl
  rw [h1, det_transpose]
  exact det_normCols_it (fun i j => normCols_pos_it hpos j i)
    (by rw [det_transpose]; exact det_normCols_it hpos hdet)

/-- If one step gives a doubly stochastic matrix, then so does its first half. -/
private theorem normCols_mem_of_step_it (hpos : ∀ i j, 0 < M i j) (hdet : M.det ≠ 0)
    (h : sinkhornStep M ∈ doublyStochastic ℝ ι) : normCols M ∈ doublyStochastic ℝ ι := by
  have hcol : ∀ j, ∑ i, normCols M i j = 1 := fun j =>
    sum_col_normCols_it (Finset.sum_pos (fun k _ => hpos k j) ⟨j, Finset.mem_univ j⟩).ne'
  exact mem_doublyStochastic_iff_sum.2 ⟨fun i j => (normCols_pos_it hpos i j).le,
    sum_row_eq_one_it (det_normCols_it hpos hdet) hcol (sum_col_of_mem_doublyStochastic h), hcol⟩

/-- The descent for all numbers of steps. -/
private theorem descent_it (k : ℕ) (hpos : ∀ i j, 0 < M i j) (hdet : M.det ≠ 0)
    (h : sinkhornStep^[k + 1] M ∈ doublyStochastic ℝ ι) : normCols M ∈ doublyStochastic ℝ ι := by
  induction k generalizing M with
  | zero => exact normCols_mem_of_step_it hpos hdet h
  | succ k ih =>
    -- the normalized columns of `N = sinkhornStep M` are doubly stochastic, so `N` is
    rw [Function.iterate_succ_apply] at h
    have hN := sinkhornStep_pos_it hpos
    have hNd := det_sinkhornStep_it hpos hdet
    have h1 := ih hN hNd h
    have hrow : ∀ i, ∑ j, sinkhornStep M i j = 1 := fun i =>
      have : Nonempty ι := ⟨i⟩
      sum_row_sinkhornStep_it hpos i
    exact normCols_mem_of_step_it hpos hdet (mem_doublyStochastic_iff_sum.2
      ⟨fun i j => (hN i j).le, hrow,
        sum_col_eq_one_it hNd hrow (sum_row_of_mem_doublyStochastic h1)⟩)

end Descent

/-- **A doubly stochastic result comes from doubly stochastic columns:** if `𝒮_K(Ω)` is doubly
stochastic and `e^Ω` is invertible, then already the first normalization of the columns of `e^Ω` is
doubly stochastic, and no later step changes it. -/
theorem normCols_mem_doublyStochastic {K : ℕ} (hK : 1 ≤ K) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit (Ω.map Real.exp).det)
    (h : sinkhornIter K Ω ∈ doublyStochastic ℝ (Fin n)) :
    normCols (Ω.map Real.exp) ∈ doublyStochastic ℝ (Fin n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  exact descent_it k (map_exp_pos_it Ω) hΩ.ne_zero h

/-! ### The iteration at matrices with zeros -/

section Zeros

variable {p q : Type*} [Fintype p] [Fintype q] {M : Matrix p q ℝ}

/-- A matrix with nonnegative entries, and a positive entry in every row and every column. At such a
matrix all sums that occur in the iteration are positive. -/
private structure GoodIt (M : Matrix p q ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  row : ∀ i, ∃ j, 0 < M i j
  col : ∀ j, ∃ i, 0 < M i j

omit [Fintype q] in
/-- The sums of the columns are positive. -/
private theorem GoodIt.sum_col_pos (h : GoodIt M) (j : q) : 0 < ∑ i, M i j :=
  let ⟨i, hi⟩ := h.col j
  Finset.sum_pos' (fun k _ => h.nonneg k j) ⟨i, Finset.mem_univ i, hi⟩

omit [Fintype p] [Fintype q] in
/-- The transposed matrix. -/
private theorem GoodIt.transpose (h : GoodIt M) : GoodIt Mᵀ :=
  ⟨fun i j => h.nonneg j i, h.col, h.row⟩

omit [Fintype q] in
/-- The normalization of the columns keeps the property. -/
private theorem GoodIt.normCols (h : GoodIt M) : GoodIt (normCols M) :=
  ⟨fun i j => div_nonneg (h.nonneg i j) (h.sum_col_pos j).le,
    fun i => let ⟨j, hj⟩ := h.row i; ⟨j, div_pos hj (h.sum_col_pos j)⟩,
    fun j => let ⟨i, hi⟩ := h.col j; ⟨i, div_pos hi (h.sum_col_pos j)⟩⟩

/-- One step keeps the property. -/
private theorem GoodIt.sinkhornStep (h : GoodIt M) : GoodIt (sinkhornStep M) :=
  h.normCols.transpose.normCols.transpose

omit [Fintype q] in
/-- The normalization of the columns is continuous at such a matrix. -/
private theorem GoodIt.continuousAt_normCols (h : GoodIt M) :
    ContinuousAt (HyperLatent.normCols : Matrix p q ℝ → Matrix p q ℝ) M := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have h1 : ∀ i, Continuous fun N : Matrix p q ℝ => N i j := fun i => continuous_id.matrix_elem i j
  exact (h1 i).continuousAt.div (continuous_finsetSum _ fun k _ => h1 k).continuousAt
    (h.sum_col_pos j).ne'

omit [Fintype p] in
/-- The normalization of the rows is continuous at such a matrix. -/
private theorem GoodIt.continuousAt_normRows (h : GoodIt M) :
    ContinuousAt (HyperLatent.normRows : Matrix p q ℝ → Matrix p q ℝ) M := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have h1 : ∀ j, Continuous fun N : Matrix p q ℝ => N i j := fun j => continuous_id.matrix_elem i j
  exact (h1 j).continuousAt.div (continuous_finsetSum _ fun k _ => h1 k).continuousAt
    (h.transpose.sum_col_pos i).ne'

/-- One step is continuous at such a matrix. -/
private theorem GoodIt.continuousAt_sinkhornStep (h : GoodIt M) :
    ContinuousAt (HyperLatent.sinkhornStep : Matrix p q ℝ → Matrix p q ℝ) M :=
  ContinuousAt.comp (g := HyperLatent.normRows) (f := HyperLatent.normCols)
    h.normCols.continuousAt_normRows h.continuousAt_normCols

/-- Every number of steps is continuous at such a matrix. -/
private theorem GoodIt.continuousAt_iterate (h : GoodIt M) (K : ℕ) :
    ContinuousAt (HyperLatent.sinkhornStep^[K] : Matrix p q ℝ → Matrix p q ℝ) M := by
  induction K generalizing M with
  | zero => exact continuousAt_id
  | succ k ih => exact (ih h.sinkhornStep).comp h.continuousAt_sinkhornStep

variable {a b : Type*} {ρ : a → p} {κ : b → q} {A : Matrix a b ℝ}

/-- `A` is a diagonal block of `M`: it stands in the rows `ρ` and the columns `κ`, and the other
entries of these rows and columns are zero. -/
private structure BlockIt (ρ : a → p) (κ : b → q) (M : Matrix p q ℝ) (A : Matrix a b ℝ) :
    Prop where
  block : ∀ i j, M (ρ i) (κ j) = A i j
  row : ∀ i, ∀ j ∉ Set.range κ, M (ρ i) j = 0
  col : ∀ j, ∀ i ∉ Set.range ρ, M i (κ j) = 0

omit [Fintype p] [Fintype q] in
/-- The transposed matrices. -/
private theorem BlockIt.transpose (h : BlockIt ρ κ M A) : BlockIt κ ρ Mᵀ Aᵀ :=
  ⟨fun i j => h.block j i, h.col, h.row⟩

variable [Fintype a]

omit [Fintype q] in
/-- The column of the block and the column of the matrix have the same sum. -/
private theorem BlockIt.sum_col (hρ : Function.Injective ρ) (h : BlockIt ρ κ M A) (j : b) :
    ∑ i, M i (κ j) = ∑ i, A i j :=
  (Fintype.sum_of_injective ρ hρ _ _ (h.col j) fun i => (h.block i j).symm).symm

omit [Fintype q] in
/-- The normalization of the columns acts in the block by itself. -/
private theorem BlockIt.normCols (hρ : Function.Injective ρ) (h : BlockIt ρ κ M A) :
    BlockIt ρ κ (normCols M) (normCols A) where
  block i j := by
    simp only [HyperLatent.normCols, of_apply, h.sum_col hρ, h.block]
  row i j hj := by
    simp only [HyperLatent.normCols, of_apply, h.row i j hj, zero_div]
  col j i hi := by
    simp only [HyperLatent.normCols, of_apply, h.col j i hi, zero_div]

/-- Every number of steps acts in the block by itself. -/
private theorem BlockIt.iterate [Fintype b] (hρ : Function.Injective ρ) (hκ : Function.Injective κ)
    (h : BlockIt ρ κ M A) (K : ℕ) : BlockIt ρ κ (sinkhornStep^[K] M) (sinkhornStep^[K] A) := by
  induction K with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((ih.normCols hρ).transpose.normCols hκ).transpose

end Zeros

/-- The matrix `e^Ω`, cut off to the block of the rows `R` and the columns `C` and to the
complementary block; the other entries are zero. -/
private noncomputable def cutIt (R C : Finset (Fin n)) (Ω : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => if i ∈ R ↔ k ∈ C then Real.exp (Ω i k) else 0

/-- For two nonempty sets with the same number of elements, every `i` has a `k` that lies in the
second set if and only if `i` lies in the first. -/
private theorem exists_mem_iff_it {R C : Finset (Fin n)} (hRC : R.card = C.card)
    (hC : C.Nonempty) (i : Fin n) : ∃ k, i ∈ R ↔ k ∈ C := by
  by_cases hi : i ∈ R
  · obtain ⟨k, hk⟩ := hC
    exact ⟨k, iff_of_true hi hk⟩
  · by_contra hno
    -- otherwise `C` is everything, and so is `R`
    have h1 : ∀ k, k ∈ C := fun k => by_contra fun hk => hno ⟨k, iff_of_false hi hk⟩
    have h2 : C = Finset.univ := Finset.eq_univ_iff_forall.2 h1
    rw [h2, Finset.card_univ] at hRC
    exact hi (Finset.eq_univ_iff_forall.1 (Finset.eq_univ_of_card R hRC) i)

/-- The matrix that is cut off has a positive entry in every row and every column. -/
private theorem goodIt_cutIt {R C : Finset (Fin n)} (hRC : R.card = C.card) (hR : R.Nonempty)
    (hC : C.Nonempty) (Ω : Matrix (Fin n) (Fin n) ℝ) : GoodIt (cutIt R C Ω) := by
  refine ⟨fun i k => ?_, fun i => ?_, fun k => ?_⟩
  · rw [cutIt, of_apply]
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  · obtain ⟨k, hk⟩ := exists_mem_iff_it hRC hC i
    exact ⟨k, by rw [cutIt, of_apply, ite_eq_left hk]; exact Real.exp_pos _⟩
  · obtain ⟨i, hi⟩ := exists_mem_iff_it hRC.symm hR k
    exact ⟨i, by rw [cutIt, of_apply, ite_eq_left hi.symm]; exact Real.exp_pos _⟩

/-- The matrix that is cut off is a limit of matrices `e^{Ω'}`: subtract `t → ∞` from the logits
outside of the two blocks. -/
private theorem tendsto_cutIt (R C : Finset (Fin n)) (Ω : Matrix (Fin n) (Fin n) ℝ) :
    Filter.Tendsto (fun t : ℝ =>
      (Ω + Matrix.of fun i k => if i ∈ R ↔ k ∈ C then 0 else -t).map Real.exp)
      Filter.atTop (nhds (cutIt R C Ω)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
  by_cases h : i ∈ R ↔ k ∈ C
  · simp only [cutIt, of_apply, Matrix.map_apply, Matrix.add_apply, ite_eq_left h, add_zero]
    exact tendsto_const_nhds
  · simp only [cutIt, of_apply, Matrix.map_apply, Matrix.add_apply, ite_eq_right h]
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_atBot_add_const_left _ _ Filter.tendsto_neg_atTop_atBot)

/-- If a translation of the logits by `X` does not change the sum of the column `j` of `𝒮_K`, then
it does not change the sum of this column for a diagonal block either. -/
private theorem sum_col_block_it {K : ℕ} {j : Fin n} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ Ω : Matrix (Fin n) (Fin n) ℝ,
      ∑ r, sinkhornIter K (Ω + X) r j = ∑ r, sinkhornIter K Ω r j)
    {ρ κ : Fin 2 → Fin n} (hρ : Function.Injective ρ) (hκ : Function.Injective κ) (hj : κ 0 = j)
    (Ω : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, sinkhornStep^[K] (((Ω + X).submatrix ρ κ).map Real.exp) i 0
      = ∑ i, sinkhornStep^[K] ((Ω.submatrix ρ κ).map Real.exp) i 0 := by
  classical
  set R : Finset (Fin n) := Finset.univ.image ρ with hR
  set C : Finset (Fin n) := Finset.univ.image κ with hC
  have hRC : R.card = C.card := by
    rw [hR, hC, Finset.card_image_of_injective _ hρ, Finset.card_image_of_injective _ hκ]
  have hRn : R.Nonempty := Finset.univ_nonempty.image ρ
  have hCn : C.Nonempty := Finset.univ_nonempty.image κ
  have hRm : ∀ i, i ∈ R ↔ i ∈ Set.range ρ := fun i => by
    simp only [hR, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hCm : ∀ k, k ∈ C ↔ k ∈ Set.range κ := fun k => by
    simp only [hC, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  -- the block of the matrix that is cut off
  have hblock : ∀ Ω : Matrix (Fin n) (Fin n) ℝ,
      BlockIt ρ κ (cutIt R C Ω) ((Ω.submatrix ρ κ).map Real.exp) := fun Ω => by
    refine ⟨fun i k => ?_, fun i k hk => ?_, fun k i hi => ?_⟩
    · exact ite_eq_left (iff_of_true ((hRm _).2 ⟨i, rfl⟩) ((hCm _).2 ⟨k, rfl⟩))
    · exact ite_eq_right fun h => hk ((hCm _).1 (h.1 ((hRm _).2 ⟨i, rfl⟩)))
    · exact ite_eq_right fun h => hi ((hRm _).1 (h.2 ((hCm _).2 ⟨k, rfl⟩)))
  have hsum : ∀ Ω : Matrix (Fin n) (Fin n) ℝ, ∑ r, sinkhornStep^[K] (cutIt R C Ω) r j
      = ∑ i, sinkhornStep^[K] ((Ω.submatrix ρ κ).map Real.exp) i 0 := fun Ω => by
    rw [← hj]
    exact ((hblock Ω).iterate hρ hκ K).sum_col hρ 0
  -- the sum of the column `j` is continuous at the matrix that is cut off
  have hlim : ∀ Ω : Matrix (Fin n) (Fin n) ℝ, Filter.Tendsto (fun t : ℝ => ∑ r, sinkhornIter K
      (Ω + Matrix.of fun i k => if i ∈ R ↔ k ∈ C then 0 else -t) r j) Filter.atTop
      (nhds (∑ r, sinkhornStep^[K] (cutIt R C Ω) r j)) := fun Ω => by
    have h1 := ((goodIt_cutIt hRC hRn hCn Ω).continuousAt_iterate K).tendsto.comp
      (tendsto_cutIt R C Ω)
    exact tendsto_finsetSum _ fun r _ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 r) j
  rw [← hsum, ← hsum]
  refine tendsto_nhds_unique (hlim (Ω + X)) ((hlim Ω).congr fun t => ?_)
  rw [add_right_comm, hX]

/-! ### Matrices with two rows and two columns -/

/-- For a matrix `(a, b; c, d)` with positive entries, the first column of the result of `K ≥ 1`
steps adds up to one if and only if `a d = b c` or `a b = c d`. -/
private theorem sum_col_two_it {K : ℕ} (hK : 1 ≤ K) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 < A i j) : ∑ i, sinkhornStep^[K] A i 0 = 1
      ↔ A 0 0 * A 1 1 = A 0 1 * A 1 0 ∨ A 0 0 * A 0 1 = A 1 0 * A 1 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  -- as the rows add up to one, the second column adds up to one if the first does
  have hds : ∀ m, ∑ i, sinkhornStep^[m + 1] A i 0 = 1 →
      sinkhornStep^[m + 1] A ∈ doublyStochastic ℝ (Fin 2) := fun m h => by
    have hr := sum_row_iterate_it hA (Nat.le_add_left 1 m)
    refine mem_doublyStochastic_iff_sum.2
      ⟨fun i j => (iterate_pos_it hA _ i j).le, hr, Fin.forall_fin_two.2 ⟨h, ?_⟩⟩
    have h0 := hr 0
    have h1 := hr 1
    rw [Fin.sum_univ_two] at h h0 h1 ⊢
    linarith
  constructor
  · -- the descent: the normalized columns of `A` are doubly stochastic, if `A` is invertible
    intro h
    by_cases hdet : A.det = 0
    · rw [det_fin_two] at hdet
      exact Or.inl (sub_eq_zero.1 hdet)
    · have h1 := sum_row_of_mem_doublyStochastic (descent_it k hA hdet (hds k h)) 0
      simp only [normCols, of_apply, Fin.sum_univ_two] at h1
      right
      field_simp at h1
      linarith
  · -- the first step gives a doubly stochastic matrix
    intro h
    have h1 : ∑ i, sinkhornStep A i 0 = 1 := by
      simp only [sinkhornStep, normRows, normCols, of_apply, Fin.sum_univ_two]
      have h2 : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 0 * A 0 1 - A 1 0 * A 1 1) = 0 := by
        rcases h with h | h
        · rw [h, sub_self, zero_mul]
        · rw [h, sub_self, mul_zero]
      field_simp
      linear_combination -h2
    have h2 : sinkhornStep A ∈ doublyStochastic ℝ (Fin 2) := hds 0 h1
    have h3 : sinkhornStep^[k + 1] A = sinkhornStep A := by
      rw [Function.iterate_succ_apply, iterate_eq_self_it h2]
    rw [h3]
    exact sum_col_of_mem_doublyStochastic h2 0

/-- For two rows `r ≠ r'` and a column `m ≠ j`, the differences of the entries of `X` in the two
rows vanish in the columns `j` and `m`. -/
private theorem eq_rows_it {K : ℕ} (hK : 1 ≤ K) {j : Fin n} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ Ω : Matrix (Fin n) (Fin n) ℝ,
      ∑ r, sinkhornIter K (Ω + X) r j = ∑ r, sinkhornIter K Ω r j)
    {r r' m : Fin n} (hr : r ≠ r') (hm : m ≠ j) : X r j = X r' j ∧ X r m = X r' m := by
  have hinj : ∀ {x y : Fin n}, x ≠ y → Function.Injective ![x, y] := fun {x y} h => by
    intro i k hik
    fin_cases i <;> fin_cases k <;> first | rfl | exact absurd hik h | exact absurd hik.symm h
  -- the logits `x_1`, `x_2` in the row `r`, and zeros elsewhere: on the lines `x_1 = x_2` and
  -- `x_1 = -x_2` the sum is one, so it is one after the translation by `X`
  have key : ∀ x₁ x₂ : ℝ, x₁ = x₂ ∨ x₁ + x₂ = 0 →
      x₁ + X r j + X r' m = x₂ + X r m + X r' j ∨
        x₁ + X r j + (x₂ + X r m) = X r' j + X r' m := fun x₁ x₂ hx => by
    set Ω : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i k => if i = r then (if k = j then x₁ else x₂) else 0 with hΩ
    have e1 : Ω r j = x₁ := by rw [hΩ, of_apply, ite_eq_left rfl, ite_eq_left rfl]
    have e2 : Ω r m = x₂ := by rw [hΩ, of_apply, ite_eq_left rfl, ite_eq_right hm]
    have e3 : ∀ k, Ω r' k = 0 := fun k => by rw [hΩ, of_apply, ite_eq_right hr.symm]
    have h1 := sum_col_block_it hX (hinj hr) (hinj hm.symm) rfl Ω
    have h2 := (sum_col_two_it hK (A := (Ω.submatrix ![r, r'] ![j, m]).map Real.exp)
      fun _ _ => Real.exp_pos _).2 (by
        show Real.exp (Ω r j) * Real.exp (Ω r' m) = Real.exp (Ω r m) * Real.exp (Ω r' j)
          ∨ Real.exp (Ω r j) * Real.exp (Ω r m) = Real.exp (Ω r' j) * Real.exp (Ω r' m)
        simp only [← Real.exp_add, Real.exp_eq_exp, e1, e2, e3, add_zero]
        exact hx)
    have h3 := (sum_col_two_it hK (A := ((Ω + X).submatrix ![r, r'] ![j, m]).map Real.exp)
      fun _ _ => Real.exp_pos _).1 (h1.trans h2)
    have h4 : Real.exp (Ω r j + X r j) * Real.exp (Ω r' m + X r' m)
          = Real.exp (Ω r m + X r m) * Real.exp (Ω r' j + X r' j)
        ∨ Real.exp (Ω r j + X r j) * Real.exp (Ω r m + X r m)
          = Real.exp (Ω r' j + X r' j) * Real.exp (Ω r' m + X r' m) := h3
    simp only [← Real.exp_add, Real.exp_eq_exp, e1, e2, e3, zero_add] at h4
    exact h4
  -- three points of the two lines
  have h0 := key 0 0 (Or.inl rfl)
  have h1 := key 1 1 (Or.inl rfl)
  have h2 := key 1 (-1) (Or.inr (add_neg_cancel 1))
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    constructor <;> linarith

/-- **One column sum of `𝒮_K` sees all logits but `𝟏 μ'^⊤`:** if the sum of the column `j` of
`𝒮_K(Ω)` does not move along `X`, for all `Ω`, then `X = 𝟏 μ'^⊤`. -/
theorem mem_columnLogits_of_sum_col {K : ℕ} (hK : 1 ≤ K) (j : Fin n)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ Ω : Matrix (Fin n) (Fin n) ℝ, ∑ r, fderiv ℝ (sinkhornIter K) Ω X r j = 0) :
    X ∈ columnLogits n := by
  -- the sum of the column `j` is constant along the lines `Ω + s X`
  have hline : ∀ Ω : Matrix (Fin n) (Fin n) ℝ,
      ∑ r, sinkhornIter K (Ω + X) r j = ∑ r, sinkhornIter K Ω r j := fun Ω => by
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∑ r, sinkhornIter K (Ω + s • X) r j) 0 s :=
      fun s => by
        have h1 := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
          hasDerivAt_line_apply (analyticOnNhd_sinkhornIter K (Ω + s • X)
            (Set.mem_univ _)).differentiableAt X r j
        rw [hX] at h1
        have h2 := HasDerivAt.comp_sub_const s s (by rwa [sub_self])
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
        simp only [add_assoc, ← add_smul, add_sub_cancel]
    have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) 1 0
    simpa only [one_smul, zero_smul, add_zero] using h1
  -- so any two rows of `X` are equal
  refine ⟨fun k => X j k, fun i k => ?_⟩
  by_cases hij : i = j
  · rw [hij]
  by_cases hk : k = j
  · rw [hk]
    exact (eq_rows_it hK hline hij hij).1
  · exact (eq_rows_it hK hline hij hk).2

end HyperLatent
