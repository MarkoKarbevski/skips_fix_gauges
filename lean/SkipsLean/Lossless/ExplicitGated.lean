import SkipsLean.Lossless.Explicit

/-!
# The explicit reductions of a transformer are lossless: attention blocks and gated blocks

Paper (extended abstract): Appendix B, "Exact reduction inside the layers", part (iii): "The maps of
(i) and (ii) and the changes of basis can be applied together, without changing the function", for
almost all weights. The entries and their values are in `Lossless/Explicit.lean`, their number in
`Lossless/ExplicitCount.lean`.

Proof. Without skips, take the changes of basis one after the other. The rows `rowE` of `E` form an
invertible matrix `M` for almost all weights, and `G_0 = M⁻¹` turns them into the identity; it
replaces the read of the first block by `M W_read`. In every head the rows `rowHead` of the queries
form an invertible matrix `B`; `W_Q ↦ W_Q B⁻¹`, `W_K ↦ W_K Bᵀ` keeps the scores, and in the same way
the rows of the values become the identity, with `W_O ↦ B_V W_O`. In a gated block
`(e_u, a_u) ↦ (e_u/λ, λ a_u)` with `λ` the entry of `e_u` in the row `rowValue`. These maps change
the write of the block on the left. Then the rows `rowWrite` of the new write form an invertible
matrix, and `G_1` turns them into the identity. And so on, block by block: no later map moves an
entry that is already fixed. With identity skips, one change of basis `G` at all hidden states
turns the columns `colD` of the readout into the identity first (`G⁻¹ D` at these columns), and the
maps inside the blocks follow. Under pre-RMSNorm the changes of basis are orthogonal, from a QR
decomposition, which holds for every `ε`, and the square matrices become triangular. The conditions
of invertibility hold at almost all weights, because each is the nonvanishing of a polynomial in
the weights that is not zero.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### How the conditions become polynomials

With `M_0` the rows `rowE` of `E`, the change of basis is `G_0 = M_0⁻¹`, so the read of the first
block becomes `M_0 W_read`, without an inverse; the maps inside the block multiply the write by the
rows `rowHead` of the values and by the entries `λ`, which are entries of this read; the rows
`rowWrite` of the new write form `M_1`, again a polynomial in the weights; and so on. Under
pre-RMSNorm, `Q_ℓ⁻¹` is, up to a positive number in front of every row, a polynomial in `M_ℓ`
(`orthoRows`: Gram–Schmidt with an adjugate in the place of the divisions), and such numbers only
multiply the determinants and the rows of the next write. So every condition is that a polynomial
in the weights is not zero, and all of them hold at the weights with the fixed values, where every
square matrix is the identity. With identity skips one matrix serves all hidden states: the
adjugate of the columns `colD` of `D`, or, under pre-RMSNorm, `orthoRows` of their transpose. -/

/-! ### Matrices whose entries are analytic -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m n p : Type*}

/-- Every entry of the matrix `F x` is an analytic function of `x`. -/
def EntriesAnalytic (F : P → Matrix m n ℝ) : Prop :=
  ∀ i j, AnalyticOnNhd ℝ (fun x => F x i j) Set.univ

/-- Products of matrices keep analytic entries. -/
theorem EntriesAnalytic.mul [Fintype n] {F : P → Matrix m n ℝ}
    {G : P → Matrix n p ℝ} (hF : EntriesAnalytic F) (hG : EntriesAnalytic G) :
    EntriesAnalytic fun x => F x * G x := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ => (hF i k).mul (hG k j)

/-- The transpose keeps analytic entries. -/
theorem EntriesAnalytic.transpose {F : P → Matrix m n ℝ}
    (hF : EntriesAnalytic F) : EntriesAnalytic fun x => (F x)ᵀ := fun i j => hF j i

/-- A determinant is a polynomial in the entries. -/
theorem EntriesAnalytic.det [Fintype n] [DecidableEq n] {F : P → Matrix n n ℝ}
    (hF : EntriesAnalytic F) : AnalyticOnNhd ℝ (fun x => (F x).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ => hF (s i) i)

/-- The entries of the adjugate are determinants. -/
theorem EntriesAnalytic.adjugate [Fintype n] [DecidableEq n] {F : P → Matrix n n ℝ}
    (hF : EntriesAnalytic F) : EntriesAnalytic fun x => (F x).adjugate := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine EntriesAnalytic.det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact analyticOnNhd_const
  · simp only [Matrix.updateRow_ne ha]
    exact hF a b

end Analytic

/-! ### Orthogonal rows by a polynomial formula -/

section GramSchmidt

variable {d : Type*} [Fintype d] [LinearOrder d]

/-- The Gram matrix `M Mᵀ` of the rows up to `j`, completed by the identity. -/
def gramUpTo (M : Matrix d d ℝ) (j : d) : Matrix d d ℝ :=
  Matrix.of fun a b => if a ≤ j ∧ b ≤ j then (M * Mᵀ) a b else if a = b then 1 else 0

/-- Gram–Schmidt without division: row `j` is a combination of the rows `i ≤ j` of `M`, with
coefficients from the adjugate of their Gram matrix, and it is orthogonal to the rows `i < j`. -/
noncomputable def orthoRows (M : Matrix d d ℝ) : Matrix d d ℝ :=
  Matrix.of fun j b => ∑ i, if i ≤ j then (gramUpTo M j).adjugate j i * M i b else 0

/-- The identity stays the identity. -/
theorem orthoRows_one : orthoRows (1 : Matrix d d ℝ) = 1 := by
  have h : ∀ j : d, gramUpTo (1 : Matrix d d ℝ) j = 1 := by
    intro j
    ext a b
    simp only [gramUpTo, Matrix.of_apply, Matrix.transpose_one, Matrix.mul_one, Matrix.one_apply,
      ite_self]
  ext j b
  simp only [orthoRows, Matrix.of_apply, h, Matrix.adjugate_one]
  rw [Finset.sum_eq_single j]
  · simp only [le_refl, ite_true, Matrix.one_apply_eq, one_mul]
  · intro i _ hi
    rw [Matrix.one_apply_ne (Ne.symm hi), zero_mul, ite_self]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Row `j` of `orthoRows M` is orthogonal to the rows `k < j` of `M`. -/
theorem orthoRows_mul_transpose (M : Matrix d d ℝ) {j k : d} (hkj : k < j) :
    (orthoRows M * Mᵀ) j k = 0 := by
  -- the entry is the entry `(j, k)` of `adj K * K = det K`, `K` the Gram matrix
  have h : (orthoRows M * Mᵀ) j k = ((gramUpTo M j).adjugate * gramUpTo M j) j k := by
    simp only [Matrix.mul_apply, orthoRows, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ≤ j
    · simp only [hi, ite_true, gramUpTo, Matrix.of_apply, hkj.le, and_self, Matrix.mul_apply,
        Finset.mul_sum, mul_assoc]
    · have hik : i ≠ k := fun e => hi (e ▸ hkj.le)
      simp only [hi, ite_false, zero_mul, Finset.sum_const_zero, gramUpTo, Matrix.of_apply,
        false_and, hik, mul_zero]
  rw [h, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_ne hkj.ne', smul_zero]

/-- The rows of `orthoRows M` are orthogonal to each other. -/
theorem orthoRows_mul_self (M : Matrix d d ℝ) {j k : d} (hkj : k < j) :
    (orthoRows M * (orthoRows M)ᵀ) j k = 0 := by
  -- row `k` is a combination of the rows `i ≤ k < j` of `M`
  have h : (orthoRows M * (orthoRows M)ᵀ) j k
      = ∑ i, if i ≤ k then (gramUpTo M k).adjugate k i * (orthoRows M * Mᵀ) j i else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    conv_lhs =>
      enter [2, b]
      rw [show orthoRows M k b
        = ∑ i, if i ≤ k then (gramUpTo M k).adjugate k i * M i b else 0 from rfl]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ≤ k
    · simp only [hi, ite_true, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · simp only [hi, ite_false, mul_zero, Finset.sum_const_zero]
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ≤ k
  · rw [orthoRows_mul_transpose M (hi.trans_lt hkj), mul_zero, ite_self]
  · simp only [hi, ite_false]

/-- **QR with a polynomial formula:** if `orthoRows M` is invertible, its rows become an
orthogonal matrix `Q⁻¹` when they are divided by their norms, and `M Q` is lower triangular. -/
theorem exists_orthogonal_of_orthoRows (M : Matrix d d ℝ)
    (h : (orthoRows M).det ≠ 0) : ∃ (Q : GL d ℝ) (δ : d → ℝ), (∀ i, δ i ≠ 0) ∧
      (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
      (↑Q⁻¹ : Matrix d d ℝ) = Matrix.diagonal δ * orthoRows M ∧
      ∀ i j, i < j → (M * (Q : Matrix d d ℝ)) i j = 0 := by
  set N := orthoRows M with hN
  -- the squared norm of row `j` is positive: an invertible matrix has no zero row
  have hpos : ∀ j, 0 < (N * Nᵀ) j j := by
    intro j
    have h0 : (N * Nᵀ) j j = ∑ b, N j b * N j b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h0]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => mul_self_nonneg _) fun h1 => h ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (N j b)).1 h1.symm
    exact Matrix.det_eq_zero_of_row_eq_zero j fun b => mul_self_eq_zero.1 (h2 b (Finset.mem_univ b))
  have hoff : ∀ j k, j ≠ k → (N * Nᵀ) j k = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · have hs : (N * Nᵀ)ᵀ = N * Nᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← hs, Matrix.transpose_apply]
      exact orthoRows_mul_self M hlt
    · exact orthoRows_mul_self M hlt
  let δ : d → ℝ := fun j => (Real.sqrt ((N * Nᵀ) j j))⁻¹
  have hδ : ∀ j, δ j ≠ 0 := fun j => inv_ne_zero (Real.sqrt_pos.2 (hpos j)).ne'
  -- the rows divided by their norms are orthonormal
  have h1 : (Matrix.diagonal δ * N) * (Matrix.diagonal δ * N)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc N, ← Matrix.mul_assoc]
    ext j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.one_apply_eq]
      have h2 := Real.mul_self_sqrt (hpos j).le
      have h3 := (Real.sqrt_pos.2 (hpos j)).ne'
      show (Real.sqrt ((N * Nᵀ) j j))⁻¹ * (N * Nᵀ) j j * (Real.sqrt ((N * Nᵀ) j j))⁻¹ = 1
      rw [mul_assoc, mul_comm ((N * Nᵀ) j j), ← mul_assoc, ← mul_inv, h2,
        inv_mul_cancel₀ (hpos j).ne']
    · rw [hoff j k hjk, Matrix.one_apply_ne hjk, mul_zero, zero_mul]
  have h2 : (Matrix.diagonal δ * N)ᵀ * (Matrix.diagonal δ * N) = 1 :=
    mul_eq_one_comm.1 h1
  refine ⟨⟨(Matrix.diagonal δ * N)ᵀ, Matrix.diagonal δ * N, h2, h1⟩, δ, hδ, ?_, rfl, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff d ℝ, Matrix.transpose_transpose]
    exact h2
  · intro i j hij
    show (M * (Matrix.diagonal δ * N)ᵀ) i j = 0
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc,
      Matrix.mul_diagonal]
    have h3 : (M * Nᵀ) i j = (N * Mᵀ) j i := by
      rw [← Matrix.transpose_apply (N * Mᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [h3, orthoRows_mul_transpose M hij, zero_mul]

/-- The formula is a polynomial, so it keeps analytic entries. -/
theorem EntriesAnalytic.orthoRows {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {F : P → Matrix d d ℝ} (hF : EntriesAnalytic F) :
    EntriesAnalytic fun x => orthoRows (F x) := by
  intro j b
  have hG : EntriesAnalytic fun x => gramUpTo (F x) j := by
    intro a c
    by_cases h : a ≤ j ∧ c ≤ j
    · simp only [gramUpTo, Matrix.of_apply, h, and_self, ite_true]
      exact hF.mul hF.transpose a c
    · simp only [gramUpTo, Matrix.of_apply, h, ite_false]
      exact analyticOnNhd_const
  simp only [Skips.orthoRows, Matrix.of_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
  by_cases hi : i ≤ j
  · simp only [hi, ite_true]
    exact (hG.adjugate j i).mul (hF i b)
  · simp only [hi, ite_false]
    exact analyticOnNhd_const

end GramSchmidt


/-! ### The maps inside one block -/

section Block

variable {d d' : Type*} {I K U : Type*} [Fintype K]

/-- The rows `r` of the queries of head `i` of the read `X`. -/
def queryRowsGated (r : K → d) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ) (i : I) :
    Matrix K K ℝ :=
  Matrix.of fun k k' => X (r k) (.inl (i, .inl k'))

/-- The rows `r` of the values of head `i` of the read `X`. -/
def valueRowsGated (r : K → d) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ) (i : I) :
    Matrix K K ℝ :=
  Matrix.of fun k k' => X (r k) (.inl (i, .inr (.inr k')))

/-- The read after the maps inside the block: `W_Q B⁻¹`, `W_K Bᵀ`, `W_V B_V⁻¹` with `B`, `B_V` the
rows `r` of the queries and of the values, and `a_u / λ` with `λ` the entry of `a_u` in row `j₀`. -/
noncomputable def insideReadGated [DecidableEq K] (r : K → d) (j₀ : d)
    (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ) :
    Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ :=
  Matrix.of fun a p => match p with
    | .inl (i, .inl k) => ∑ k', X a (.inl (i, .inl k')) * (queryRowsGated r X i)⁻¹ k' k
    | .inl (i, .inr (.inl k)) => ∑ k', X a (.inl (i, .inr (.inl k'))) * queryRowsGated r X i k k'
    | .inl (i, .inr (.inr k)) =>
      ∑ k', X a (.inl (i, .inr (.inr k'))) * (valueRowsGated r X i)⁻¹ k' k
    | .inr (.inl u) => X a (.inr (.inl u))
    | .inr (.inr u) => X a (.inr (.inr u)) * (X j₀ (.inr (.inr u)))⁻¹

/-- The write after the maps inside the block: `B_V W_O` and `λ` times the row of the unit. -/
def insideWriteGated (r : K → d) (j₀ : d) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ)
    (W : Matrix ((I × K) ⊕ U) d' ℝ) : Matrix ((I × K) ⊕ U) d' ℝ :=
  Matrix.of fun p b => match p with
    | .inl (i, k) => ∑ k', valueRowsGated r X i k k' * W (.inl (i, k')) b
    | .inr u => X j₀ (.inr (.inr u)) * W (.inr u) b

/-- The row of the read that gives the row `p` of the new write. -/
def insideRowGated (r : K → d) (j₀ : d) : (I × K) ⊕ U → d
  | .inl (_, k) => r k
  | .inr _ => j₀

/-- The map of the write commutes with a change of basis on the right. -/
private theorem writeNF_mul_exg [Fintype d'] {d'' : Type*} (r : K → d) (j₀ : d)
    (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ) (W : Matrix ((I × K) ⊕ U) d' ℝ)
    (G : Matrix d' d'' ℝ) : insideWriteGated r j₀ X (W * G) = insideWriteGated r j₀ X W * G := by
  ext p b
  rcases p with ⟨i, k⟩ | u
  · simp only [insideWriteGated, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [insideWriteGated, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Multiplying the rows of the read by numbers multiplies the rows of the new write. -/
private theorem writeNF_diagonal_exg [Fintype d] [DecidableEq d] (r : K → d) (j₀ : d) (δ : d → ℝ)
    (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ) (W : Matrix ((I × K) ⊕ U) d' ℝ)
    (p : (I × K) ⊕ U) (b : d') : insideWriteGated r j₀ (Matrix.diagonal δ * X) W p b
      = δ (insideRowGated r j₀ p) * insideWriteGated r j₀ X W p b := by
  rcases p with ⟨i, k⟩ | u
  · simp only [insideWriteGated, valueRowsGated, insideRowGated, Matrix.of_apply,
      Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
  · simp only [insideWriteGated, insideRowGated, Matrix.of_apply, Matrix.diagonal_mul, mul_assoc]

/-- Multiplying the rows of the read by nonzero numbers keeps the square matrix of the queries of a
head invertible. -/
private theorem det_headQ_diagonal_exg [DecidableEq K] [Fintype d] [DecidableEq d] (r : K → d)
    {δ : d → ℝ} (hδ : ∀ j, δ j ≠ 0) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ) (i : I)
    (h : (queryRowsGated r X i).det ≠ 0) :
    (queryRowsGated r (Matrix.diagonal δ * X) i).det ≠ 0 := by
  have e : queryRowsGated r (Matrix.diagonal δ * X) i
      = Matrix.diagonal (fun k => δ (r k)) * queryRowsGated r X i := by
    ext k k'
    simp only [queryRowsGated, Matrix.of_apply, Matrix.diagonal_mul]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hδ _) h

/-- The same for the values. -/
private theorem det_headV_diagonal_exg [DecidableEq K] [Fintype d] [DecidableEq d] (r : K → d)
    {δ : d → ℝ} (hδ : ∀ j, δ j ≠ 0) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ (U ⊕ U)) ℝ) (i : I)
    (h : (valueRowsGated r X i).det ≠ 0) :
    (valueRowsGated r (Matrix.diagonal δ * X) i).det ≠ 0 := by
  have e : valueRowsGated r (Matrix.diagonal δ * X) i
      = Matrix.diagonal (fun k => δ (r k)) * valueRowsGated r X i := by
    ext k k'
    simp only [valueRowsGated, Matrix.of_apply, Matrix.diagonal_mul]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hδ _) h

end Block

/-! ### Networks: the entries fixed inside the layers -/

section Network

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ}

/-- **The maps inside one block keep the map of the block.** -/
private theorem block_NF_exg [∀ ℓ, DecidableEq (dh ℓ)] (ℓ : Fin L) (r : dh ℓ → d) (j₀ : d)
    (X : Matrix d ((H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ⊕ (hid ℓ ⊕ hid ℓ)) ℝ)
    (W : Matrix ((H ℓ × dh ℓ) ⊕ hid ℓ) d ℝ) (hQ : ∀ i, (queryRowsGated r X i).det ≠ 0)
    (hV : ∀ i, (valueRowsGated r X i).det ≠ 0) (hv : ∀ u, X j₀ (.inr (.inr u)) ≠ 0)
    (h : Matrix T d ℝ) :
    (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * insideReadGated r j₀ X)
        * insideWriteGated r j₀ X W
      = (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * X) * W := by
  have e1 := f_sum_mul (Arch.attention (T := T) (d := d) sees χ H dh) (Arch.gated σ χ hid) ℓ h
    (insideReadGated r j₀ X) (insideWriteGated r j₀ X W)
  have e2 := f_sum_mul (Arch.attention (T := T) (d := d) sees χ H dh) (Arch.gated σ χ hid) ℓ h X W
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine congrArg₂ (· + ·) ?_ ?_
  · -- the heads: `W_Q B⁻¹ (W_K Bᵀ)ᵀ = W_Q W_Kᵀ` and `W_V B_V⁻¹ B_V W_O = W_V W_O`
    rw [f_attention_mul, f_attention_mul]
    have hQK : ∀ i, ((insideReadGated r j₀ X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * (((insideReadGated r j₀ X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)))))ᵀ
        = (X.submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * ((X.submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)))))ᵀ := by
      intro i
      have a1 : ((insideReadGated r j₀ X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
          = (X.submatrix id Sum.inl).submatrix id
            (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
            * (queryRowsGated r X i)⁻¹ := by
        ext a k; rw [Matrix.mul_apply]; rfl
      have a2 : ((insideReadGated r j₀ X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
          = (X.submatrix id Sum.inl).submatrix id
            (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
            * (queryRowsGated r X i)ᵀ := by
        ext a k; rw [Matrix.mul_apply]; rfl
      rw [a1, a2, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (queryRowsGated r X i)⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hQ i)), Matrix.one_mul]
    have hVO : ∀ i, ((insideReadGated r j₀ X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * ((insideWriteGated r j₀ X W).submatrix Sum.inl id).submatrix
          (fun k => ((i, k) : H ℓ × dh ℓ)) id
        = (X.submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * (W.submatrix Sum.inl id).submatrix (fun k => ((i, k) : H ℓ × dh ℓ)) id := by
      intro i
      have a1 : ((insideReadGated r j₀ X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
          = (X.submatrix id Sum.inl).submatrix id
            (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
            * (valueRowsGated r X i)⁻¹ := by
        ext a k; rw [Matrix.mul_apply]; rfl
      have a2 : ((insideWriteGated r j₀ X W).submatrix Sum.inl id).submatrix
          (fun k => ((i, k) : H ℓ × dh ℓ)) id
          = valueRowsGated r X i
            * (W.submatrix Sum.inl id).submatrix (fun k => ((i, k) : H ℓ × dh ℓ)) id := by
        ext k b; rw [Matrix.mul_apply]; rfl
      rw [a1, a2, Matrix.mul_assoc, ← Matrix.mul_assoc (valueRowsGated r X i)⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hV i)), Matrix.one_mul]
    simp only [attentionBlock, hQK, hVO]
  · -- the gated units: the factor `λ⁻¹` of the value cancels the factor `λ` of the write
    ext t b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have a1 : (h * (insideReadGated r j₀ X).submatrix id Sum.inr) t (Sum.inr u)
        = (h * X.submatrix id Sum.inr) t (Sum.inr u) * (X j₀ (.inr (.inr u)))⁻¹ := by
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      rfl
    show σ ((h * X.submatrix id Sum.inr) t (Sum.inl u))
        * (h * (insideReadGated r j₀ X).submatrix id Sum.inr) t (Sum.inr u)
        * (X j₀ (.inr (.inr u)) * W (.inr u) b)
      = σ ((h * X.submatrix id Sum.inr) t (Sum.inl u))
        * (h * X.submatrix id Sum.inr) t (Sum.inr u) * W (.inr u) b
    rw [a1]
    have := hv u
    field_simp


omit [Fintype T] [Fintype dOut] in
/-- Two parameters with the same `E`, the same `D` and the same output of every block on every
hidden state have the same hidden states (induction along the network) and the same function. -/
theorem hidden_eval_eq_of_blocks {A : Arch T d L} (θ₁ θ₂ : Params A dIn dOut)
    (hE : θ₂.E = θ₁.E) (hD : θ₂.D = θ₁.D)
    (hb : ∀ ℓ (h : Matrix T d ℝ),
      A.f ℓ (h * θ₂.read ℓ) * θ₂.write ℓ = A.f ℓ (h * θ₁.read ℓ) * θ₁.write ℓ)
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    (∀ j, hidden A S θ₂ x j = hidden A S θ₁ x j) ∧ eval A S θ₂ x = eval A S θ₁ x := by
  have hh : ∀ j : Fin (L + 1), hidden A S θ₂ x j = hidden A S θ₁ x j := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hidden_zero, hidden_zero, hE]
    | succ ℓ ih => rw [hidden_succ, hidden_succ, ih, hb]
  exact ⟨hh, by rw [eval, eval, hh, hD]⟩

variable (R : ReductionRows dIn d dOut H dh hid)

omit [Fintype dOut] in
/-- **Parts (i) and (ii) in every block:** if the rows `rowHead` of the queries and of the values
of every head form invertible matrices and the entries `rowValue` of the values are not zero, the
maps inside the blocks give the entries of `insideGated` their values and keep the function. -/
private theorem exists_inside_exg [∀ ℓ, DecidableEq (dh ℓ)]
    (θ : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut)
    (hQ : ∀ ℓ i, (queryRowsGated (R.rowHead ℓ) (θ.read ℓ) i).det ≠ 0)
    (hV : ∀ ℓ i, (valueRowsGated (R.rowHead ℓ) (θ.read ℓ) i).det ≠ 0)
    (hv : ∀ ℓ u, θ.read ℓ R.rowValue (.inr (.inr u)) ≠ 0) :
    ∃ θ' : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut,
      θ'.E = θ.E ∧ θ'.D = θ.D ∧
      (∀ ℓ, θ'.write ℓ = insideWriteGated (R.rowHead ℓ) R.rowValue (θ.read ℓ) (θ.write ℓ)) ∧
      (∀ e, insideGated sees σ χ R e → θ'.entry e = fixedValueGated sees σ χ R e) ∧
      ∀ S x, (∀ j, hidden _ S θ' x j = hidden _ S θ x j) ∧ eval _ S θ' x = eval _ S θ x := by
  let θ' : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut :=
    ⟨θ.E, fun ℓ => insideReadGated (R.rowHead ℓ) R.rowValue (θ.read ℓ),
      fun ℓ => insideWriteGated (R.rowHead ℓ) R.rowValue (θ.read ℓ) (θ.write ℓ), θ.D⟩
  have hb : ∀ ℓ (h : Matrix T d ℝ),
      (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * θ'.read ℓ) * θ'.write ℓ
        = (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * θ.read ℓ)
          * θ.write ℓ := fun ℓ h =>
    block_NF_exg ℓ (R.rowHead ℓ) R.rowValue (θ.read ℓ) (θ.write ℓ) (hQ ℓ) (hV ℓ) (hv ℓ) h
  refine ⟨θ', rfl, rfl, fun ℓ => rfl, ?_, fun S x => hidden_eval_eq_of_blocks θ θ' rfl rfl hb S x⟩
  -- the rows of `W_Q B⁻¹` and `W_V B_V⁻¹` are those of `B B⁻¹ = 1`, and `λ / λ = 1`
  · have key : ∀ (ℓ : Fin L) (B : Matrix (dh ℓ) (dh ℓ) ℝ), B.det ≠ 0 → ∀ k₀ k,
        ∑ k', B k₀ k' * B⁻¹ k' k = if k₀ = k then 1 else 0 := by
      intro ℓ B hB k₀ k
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB),
        Matrix.one_apply]
    rintro (⟨x, j⟩ | ⟨ℓ, j, ((⟨i, k | k | k⟩) | (u | u))⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩) he
    · exact he.elim
    · obtain ⟨k₀, rfl⟩ := he
      refine (key ℓ _ (hQ ℓ i) k₀ k).trans ?_
      simp only [fixedValueGated, (R.rowHead ℓ).injective.eq_iff]
    · exact he.elim
    · obtain ⟨k₀, rfl⟩ := he
      refine (key ℓ _ (hV ℓ i) k₀ k).trans ?_
      simp only [fixedValueGated, (R.rowHead ℓ).injective.eq_iff]
    · exact he.elim
    · obtain rfl : j = R.rowValue := he
      exact mul_inv_cancel₀ (hv ℓ u)
    · exact he.elim
    · exact he.elim

/-- The conditions of invertibility for matrices `N ℓ` that stand, up to numbers in front of the
rows, for the inverses of the changes of basis at the hidden states. -/
def GenericGated [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (N : Fin (L + 1) → Matrix d d ℝ)
    (θ : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut) : Prop :=
  (∀ ℓ, (N ℓ).det ≠ 0) ∧
  (∀ ℓ i, (queryRowsGated (R.rowHead ℓ) (N ℓ.castSucc * θ.read ℓ) i).det ≠ 0) ∧
  (∀ ℓ i, (valueRowsGated (R.rowHead ℓ) (N ℓ.castSucc * θ.read ℓ) i).det ≠ 0) ∧
  ∀ ℓ u, (N ℓ.castSucc * θ.read ℓ) R.rowValue (.inr (.inr u)) ≠ 0

omit [Fintype dOut] in
/-- **Changes of basis at the hidden states, then the maps inside the blocks:** with
`K_ℓ⁻¹ = diag(δ_ℓ) N_ℓ`, the write of block `ℓ` becomes that of the maps inside the block for the
read `N_{ℓ-1} W_read`, times `G_ℓ`, with numbers in front of the rows. -/
theorem exists_cob_insideGated [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (N : Fin (L + 1) → Matrix d d ℝ)
    (θ : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut)
    (hN : GenericGated R N θ) (G K : Fin (L + 1) → GL d ℝ) (δ : Fin (L + 1) → d → ℝ)
    (hδ : ∀ ℓ i, δ ℓ i ≠ 0)
    (hK : ∀ ℓ, (↑(K ℓ)⁻¹ : Matrix d d ℝ) = Matrix.diagonal (δ ℓ) * N ℓ) :
    ∃ θ' : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut,
      θ'.E = θ.E * (G 0 : Matrix d d ℝ) ∧
      θ'.D = (↑(K (Fin.last L))⁻¹ : Matrix d d ℝ) * θ.D ∧
      (∀ ℓ p b, θ'.write ℓ p b = δ ℓ.castSucc (insideRowGated (R.rowHead ℓ) R.rowValue p)
        * (insideWriteGated (R.rowHead ℓ) R.rowValue (N ℓ.castSucc * θ.read ℓ) (θ.write ℓ)
          * (G ℓ.succ : Matrix d d ℝ)) p b) ∧
      (∀ e, insideGated sees σ χ R e → θ'.entry e = fixedValueGated sees σ χ R e) ∧
      ∀ S x, (∀ j, hidden _ S θ' x j = hidden _ S (θ.cob G K) x j) ∧
        eval _ S θ' x = eval _ S (θ.cob G K) x := by
  -- the read after the changes of basis is `diag(δ) (N W_read)`
  have hr : ∀ ℓ, (θ.cob G K).read ℓ
      = Matrix.diagonal (δ ℓ.castSucc) * (N ℓ.castSucc * θ.read ℓ) := by
    intro ℓ
    show (↑(K ℓ.castSucc)⁻¹ : Matrix d d ℝ) * θ.read ℓ = _
    rw [hK, Matrix.mul_assoc]
  obtain ⟨θ', h1, h2, h3, h4, h5⟩ := exists_inside_exg R (θ.cob G K)
    (fun ℓ i => by rw [hr]; exact det_headQ_diagonal_exg _ (hδ _) _ i (hN.2.1 ℓ i))
    (fun ℓ i => by rw [hr]; exact det_headV_diagonal_exg _ (hδ _) _ i (hN.2.2.1 ℓ i))
    (fun ℓ u => by
      rw [hr, Matrix.diagonal_mul]
      exact mul_ne_zero (hδ _ _) (hN.2.2.2 ℓ u))
  refine ⟨θ', h1, h2, fun ℓ p b => ?_, h4, h5⟩
  rw [h3, hr, writeNF_diagonal_exg]
  congr 1
  exact congrFun (congrFun (writeNF_mul_exg _ _ _ (θ.write ℓ) (G ℓ.succ : Matrix d d ℝ)) p) b

/-! ### Almost all weights -/

/-- The weights with the fixed values at all entries. -/
private noncomputable def point_exg :
    Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut :=
  Params.entryEquiv.symm (fixedValueGated sees σ χ R)

omit [Fintype T] in
/-- An entry of the weights is an analytic function of the weights. -/
theorem analyticOnNhd_params_entry {A : Arch T d L} (e : Params.Entry A dIn dOut) :
    AnalyticOnNhd ℝ (fun θ : Params A dIn dOut => θ.entry e) Set.univ := by
  let l : Params A dIn dOut →ₗ[ℝ] ℝ := LinearMap.proj e ∘ₗ Params.entryEquiv.toLinearMap
  exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _

/-- **The conditions hold at almost all weights** if the matrices `N ℓ` have analytic entries and
are the identity at the weights with the fixed values. -/
private theorem ae_generic_exg [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure]
    (N : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut →
      Fin (L + 1) → Matrix d d ℝ)
    (hN : ∀ ℓ, EntriesAnalytic fun θ => N θ ℓ) (h1 : ∀ ℓ, N (point_exg R) ℓ = 1) :
    ∀ᵐ θ ∂μ, GenericGated R (N θ) θ := by
  have hae : ∀ g : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut → ℝ,
      AnalyticOnNhd ℝ g Set.univ → g (point_exg R) ≠ 0 → ∀ᵐ θ ∂μ, g θ ≠ 0 := by
    intro g hg h0
    rw [ae_iff]
    simpa only [ne_eq, not_not] using measure_zeroSet_of_analytic μ hg ⟨_, h0⟩
  have hX : ∀ ℓ, EntriesAnalytic fun θ :
      Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut =>
        N θ ℓ.castSucc * θ.read ℓ := fun ℓ =>
    (hN _).mul fun i j => analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))
  refine (ae_all_iff.2 fun ℓ => ?_).and ((ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_).and
    ((ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_).and
      (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun u => ?_)))
  · refine hae _ (hN ℓ).det ?_
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · refine hae _ (EntriesAnalytic.det fun k k' => hX ℓ _ _) ?_
    have e : queryRowsGated (R.rowHead ℓ) (N (point_exg R) ℓ.castSucc
        * (point_exg R : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn
          dOut).read ℓ) i = 1 := by
      rw [h1, Matrix.one_mul]
      ext k k'
      simp only [queryRowsGated, Matrix.of_apply, Matrix.one_apply]
      show fixedValueGated sees σ χ R (.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inl k')⟩)) = _
      simp only [fixedValueGated, (R.rowHead ℓ).injective.eq_iff]
    rw [e, Matrix.det_one]
    exact one_ne_zero
  · refine hae _ (EntriesAnalytic.det fun k k' => hX ℓ _ _) ?_
    have e : valueRowsGated (R.rowHead ℓ) (N (point_exg R) ℓ.castSucc
        * (point_exg R : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn
          dOut).read ℓ) i = 1 := by
      rw [h1, Matrix.one_mul]
      ext k k'
      simp only [valueRowsGated, Matrix.of_apply, Matrix.one_apply]
      show fixedValueGated sees σ χ R (.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr k'))⟩)) = _
      simp only [fixedValueGated, (R.rowHead ℓ).injective.eq_iff]
    rw [e, Matrix.det_one]
    exact one_ne_zero
  · refine hae _ (hX ℓ _ _) ?_
    rw [h1, Matrix.one_mul]
    exact one_ne_zero


/-! ### The matrices `N ℓ` without skips -/

/-- **The square matrices along a network without skips:** `N_0 = Ψ(E)` at the rows `rowE`, and
`N_ℓ = Ψ(W)` at the rows `rowWrite` of the write `W` of block `ℓ` after the maps inside the block,
for the read `N_{ℓ-1} W_read`. All are polynomials in the weights if `Ψ` is one. -/
noncomputable def chainGated (Ψ : Matrix d d ℝ → Matrix d d ℝ)
    (θ : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut) :
    Fin (L + 1) → Matrix d d ℝ :=
  Fin.induction (motive := fun _ => Matrix d d ℝ) (Ψ (θ.E.submatrix R.rowE id)) fun ℓ M =>
    Ψ ((insideWriteGated (R.rowHead ℓ) R.rowValue (M * θ.read ℓ) (θ.write ℓ)).submatrix
      (R.rowWrite ℓ) id)

omit [Fintype dIn] [Fintype dOut] in
/-- `N_0`. -/
theorem chainGated_zero (Ψ : Matrix d d ℝ → Matrix d d ℝ)
    (θ : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut) :
    chainGated R Ψ θ 0 = Ψ (θ.E.submatrix R.rowE id) := rfl

omit [Fintype dIn] [Fintype dOut] in
/-- `N_ℓ` from `N_{ℓ-1}`. -/
theorem chainGated_succ (Ψ : Matrix d d ℝ → Matrix d d ℝ)
    (θ : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut) (ℓ : Fin L) :
    chainGated R Ψ θ ℓ.succ = Ψ ((insideWriteGated (R.rowHead ℓ) R.rowValue
      (chainGated R Ψ θ ℓ.castSucc * θ.read ℓ) (θ.write ℓ)).submatrix (R.rowWrite ℓ) id) := by
  simp only [chainGated, Fin.induction_succ]

/-- The conditions along a network without skips hold at almost all weights. -/
theorem ae_genericGated_chain [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut →
      Matrix d d ℝ, EntriesAnalytic F → EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, GenericGated R (chainGated R Ψ θ) θ := by
  refine ae_generic_exg R μ (chainGated R Ψ) (fun ℓ => ?_) fun ℓ => ?_
  · -- the entries are analytic, by induction along the network
    induction ℓ using Fin.induction with
    | zero => exact hΨ _ fun i j => analyticOnNhd_params_entry (.inl (R.rowE i, j))
    | succ ℓ ih =>
      simp only [chainGated_succ]
      have hX := ih.mul (G := fun θ => θ.read ℓ)
        fun i j => analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))
      have hW : EntriesAnalytic fun θ :
          Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut =>
            θ.write ℓ := fun p b => analyticOnNhd_params_entry (.inr (.inr (.inl ⟨ℓ, p, b⟩)))
      have hY : EntriesAnalytic fun θ :
          Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut =>
            insideWriteGated (R.rowHead ℓ) R.rowValue (chainGated R Ψ θ ℓ.castSucc * θ.read ℓ)
              (θ.write ℓ) := by
        rintro (⟨i, k⟩ | u) b
        · simp only [insideWriteGated, valueRowsGated, Matrix.of_apply]
          exact Finset.analyticOnNhd_fun_sum _ fun k' _ => (hX _ _).mul (hW _ _)
        · simp only [insideWriteGated, Matrix.of_apply]
          exact (hX _ _).mul (hW _ _)
      exact hΨ _ fun i j => hY (R.rowWrite ℓ i) j
  · -- at the weights with the fixed values all matrices are the identity
    induction ℓ using Fin.induction with
    | zero =>
      rw [chainGated_zero, ← hΨ1]
      congr 1
      ext i j
      show fixedValueGated sees σ χ R (.inl (R.rowE i, j)) = _
      simp only [fixedValueGated, R.rowE.injective.eq_iff, Matrix.one_apply]
    | succ ℓ ih =>
      rw [chainGated_succ, ih, Matrix.one_mul, ← hΨ1]
      congr 1
      ext i j
      have hw : ∀ p, insideWriteGated (R.rowHead ℓ) R.rowValue
          ((point_exg R : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn
            dOut).read ℓ)
          ((point_exg R : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn
            dOut).write ℓ) p j = fixedValueGated sees σ χ R (.inr (.inr (.inl ⟨ℓ, p, j⟩))) := by
        rintro (⟨i, k⟩ | u)
        · show ∑ k', fixedValueGated sees σ χ R
              (.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr k'))⟩))
            * fixedValueGated sees σ χ R (.inr (.inr (.inl ⟨ℓ, .inl (i, k'), j⟩))) = _
          simp only [fixedValueGated, (R.rowHead ℓ).injective.eq_iff]
          rw [Finset.sum_eq_single k]
          · simp only [ite_true, one_mul]
          · intro k' _ hk'
            simp only [Ne.symm hk', ite_false, zero_mul]
          · exact fun h => absurd (Finset.mem_univ k) h
        · show fixedValueGated sees σ χ R (.inr (.inl ⟨ℓ, R.rowValue, .inr (.inr u)⟩))
            * fixedValueGated sees σ χ R (.inr (.inr (.inl ⟨ℓ, .inr u, j⟩))) = _
          simp only [fixedValueGated, one_mul]
      refine (hw (R.rowWrite ℓ i)).trans ?_
      simp only [fixedValueGated, (R.rowWrite ℓ).injective.eq_iff, Matrix.one_apply]

/-- With one change of basis that depends on the readout alone, the conditions hold at almost all
weights. -/
theorem ae_genericGated_readout [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut →
      Matrix d d ℝ, EntriesAnalytic F → EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, GenericGated R (fun _ => Ψ (θ.D.submatrix id R.colD)) θ := by
  refine ae_generic_exg R μ (fun θ _ => Ψ (θ.D.submatrix id R.colD))
    (fun _ => hΨ _ fun i j => analyticOnNhd_params_entry (.inr (.inr (.inr (i, R.colD j)))))
    fun _ => ?_
  rw [← hΨ1]
  congr 1
  ext i j
  show fixedValueGated sees σ χ R (.inr (.inr (.inr (i, R.colD j)))) = _
  simp only [fixedValueGated, R.colD.injective.eq_iff, Matrix.one_apply, eq_comm]

end Network

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ) (R : ReductionRows dIn d dOut H dh hid)

/-! ### The reductions are lossless -/

open Classical in
/-- **Part (iii) without skips and without normalization:** for almost all weights, some weights
with the fixed values compute the same function. -/
theorem isLosslessReduction_skiplessGated
    (μ : Measure (Params (Arch.attentionGated (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionGated sees σ id H dh hid) 0 μ
      (Finset.univ.filter fun e => insideGated sees σ id R e ∨ basisSkiplessGated sees σ id R e)
      (fixedValueGated sees σ id R) := by
  filter_upwards [ae_genericGated_chain R μ (fun M => M) rfl fun F hF => hF] with θ hθ
  -- `G_ℓ = N_ℓ⁻¹`
  choose U hU using fun ℓ => (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hθ.1 ℓ))
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_insideGated R _ θ hθ (fun ℓ => (U ℓ)⁻¹)
    (fun ℓ => (U ℓ)⁻¹) (fun _ _ => 1) (fun _ _ => one_ne_zero) fun ℓ => by
      rw [inv_inv, hU, Matrix.diagonal_one, Matrix.one_mul]
  refine ⟨θ', fun e he => ?_, funext fun x => (hev 0 x).2.trans (eval_cob_skipless θ _ x rfl)⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact hin e h
  -- the rows `ρ` of a matrix `M` with `M ρ = N_ℓ` become those of `N_ℓ N_ℓ⁻¹ = 1`
  have key : ∀ (ℓ : Fin (L + 1)) (i j : d),
      ((chainGated R (fun M => M) θ ℓ) * ((U ℓ)⁻¹ : GL d ℝ).1) i j = if i = j then 1 else 0 := by
    intro ℓ i j
    rw [← hU, Units.mul_inv, Matrix.one_apply]
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · obtain ⟨i, rfl⟩ := h
    show θ'.E (R.rowE i) j = _
    rw [hE]
    refine (key 0 i j).trans ?_
    simp only [fixedValueGated, R.rowE.injective.eq_iff]
  · rcases p with _ | _ <;> exact h.elim
  · obtain ⟨i, rfl⟩ := h
    show θ'.write ℓ (R.rowWrite ℓ i) j = _
    rw [hw, one_mul]
    refine Eq.trans ?_ ((key ℓ.succ i j).trans ?_)
    · rw [chainGated_succ]
      rfl
    · simp only [fixedValueGated, (R.rowWrite ℓ).injective.eq_iff]
  · exact h.elim

open Classical in
/-- **Part (iii) with identity skips and without normalization.** -/
theorem isLosslessReduction_residualGated
    (μ : Measure (Params (Arch.attentionGated (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionGated sees σ id H dh hid) 1 μ
      (Finset.univ.filter fun e => insideGated sees σ id R e ∨ basisResidualGated sees σ id R e)
      (fixedValueGated sees σ id R) := by
  filter_upwards [ae_genericGated_readout R μ Matrix.adjugate Matrix.adjugate_one
    fun F hF => hF.adjugate, ae_isUnit_det_submatrix μ] with θ hθ hθD
  -- `G` is the square matrix `M` of the columns `colD`, and `M⁻¹ = adj(M) / det M`
  have hdet := hθD.2.1 R.colD
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hinv : (↑U⁻¹ : Matrix d d ℝ) = Matrix.diagonal (fun _ => (θ.D.submatrix id R.colD).det⁻¹)
      * (θ.D.submatrix id R.colD).adjugate := by
    rw [Matrix.coe_units_inv, hU, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_eq_diagonal_mul]
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_insideGated R _ θ hθ (fun _ => U) (fun _ => U)
    (fun _ _ => (θ.D.submatrix id R.colD).det⁻¹)
    (fun _ _ => inv_ne_zero (isUnit_iff_ne_zero.1 hdet)) fun _ => hinv
  refine ⟨θ', fun e he => ?_, funext fun x => (hev 1 x).2.trans (eval_cob_residual θ x rfl U)⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact hin e h
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact h.elim
  · rcases p with _ | _ <;> exact h.elim
  · exact h.elim
  · obtain ⟨j, rfl⟩ := h
    show θ'.D i (R.colD j) = _
    rw [hD]
    have h1 : ((↑U⁻¹ : Matrix d d ℝ) * θ.D.submatrix id R.colD) i j = if i = j then 1 else 0 := by
      rw [← hU, Units.inv_mul, Matrix.one_apply]
    refine h1.trans ?_
    simp only [fixedValueGated, R.colD.injective.eq_iff, eq_comm]

open Classical in
/-- **Part (iii) without skips under pre-RMSNorm,** for every `ε`. -/
theorem isLosslessReduction_skiplessGated_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm ε) R e ∨ basisSkiplessGatedRMS sees σ (rmsNorm ε) R e)
      (fixedValueGated sees σ (rmsNorm ε) R) := by
  filter_upwards [ae_genericGated_chain R μ orthoRows orthoRows_one
    fun F hF => hF.orthoRows] with θ hθ
  -- an orthogonal matrix at every hidden state, from the square matrix `M ℓ` at the chosen rows
  let M : Fin (L + 1) → Matrix d d ℝ := Fin.cases (θ.E.submatrix R.rowE id) fun ℓ =>
    (insideWriteGated (R.rowHead ℓ) R.rowValue (chainGated R orthoRows θ ℓ.castSucc * θ.read ℓ)
      (θ.write ℓ)).submatrix (R.rowWrite ℓ) id
  have hM : ∀ ℓ, chainGated R orthoRows θ ℓ = orthoRows (M ℓ) := by
    intro ℓ
    induction ℓ using Fin.cases with
    | zero => rfl
    | succ ℓ => exact chainGated_succ R orthoRows θ ℓ
  choose Q δ hδ hQ hinv htri using fun ℓ =>
    exists_orthogonal_of_orthoRows (M ℓ) (by rw [← hM]; exact hθ.1 ℓ)
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_insideGated R _ θ hθ Q Q δ hδ
    fun ℓ => by rw [hM]; exact hinv ℓ
  refine ⟨θ', fun e he => ?_, funext fun x =>
    (hev 0 x).2.trans (eval_cob_rmsNorm θ x ε rfl Q hQ)⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact hin e h
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · obtain ⟨i, rfl, hij⟩ := h
    show θ'.E (R.rowE i) j = _
    rw [hE]
    refine (htri 0 i j hij).trans ?_
    simp only [fixedValueGated, R.rowE.injective.eq_iff, hij.ne, ite_false]
  · rcases p with _ | _ <;> exact h.elim
  · obtain ⟨i, rfl, hij⟩ := h
    show θ'.write ℓ (R.rowWrite ℓ i) j = _
    rw [hw]
    refine (mul_eq_zero_of_right _ (htri ℓ.succ i j hij)).trans ?_
    simp only [fixedValueGated, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
  · exact h.elim

open Classical in
/-- **Part (iii) with identity skips under pre-RMSNorm,** for every `ε`. -/
theorem isLosslessReduction_residualGated_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm ε) R e ∨ basisResidualGatedRMS sees σ (rmsNorm ε) R e)
      (fixedValueGated sees σ (rmsNorm ε) R) := by
  filter_upwards [ae_genericGated_readout R μ (fun M => orthoRows Mᵀ)
    (by rw [Matrix.transpose_one]; exact orthoRows_one)
    fun F hF => hF.transpose.orthoRows] with θ hθ
  -- one orthogonal matrix, from the columns `colD` of the readout
  obtain ⟨Q, δ, hδ, hQ, hinv, htri⟩ :=
    exists_orthogonal_of_orthoRows (θ.D.submatrix id R.colD)ᵀ (hθ.1 0)
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_insideGated R _ θ hθ (fun _ => Q) (fun _ => Q)
    (fun _ => δ) (fun _ => hδ) fun _ => hinv
  refine ⟨θ', fun e he => ?_, funext fun x =>
    (hev 1 x).2.trans (eval_cob_residual_rmsNorm θ x ε rfl Q hQ)⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact hin e h
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact h.elim
  · rcases p with _ | _ <;> exact h.elim
  · exact h.elim
  · obtain ⟨j, rfl, hij⟩ := h
    show θ'.D i (R.colD j) = _
    rw [hD]
    -- `(Q⁻¹ D)_{ij} = (Dᵀ Q)_{ji} = 0` for `j < i`
    have h1 : ((↑Q⁻¹ : Matrix d d ℝ) * θ.D.submatrix id R.colD) i j = 0 := by
      have h2 := htri j i hij
      rw [coe_inv_of_mem_orthogonalGroup Q hQ]
      rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose] at h2
      exact h2
    refine h1.trans ?_
    simp only [fixedValueGated, R.colD.injective.eq_iff, hij.ne, ite_false]

end Skips
