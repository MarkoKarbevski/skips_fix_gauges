import SkipsLean.Lossless.ExplicitGated

/-!
# The explicit reductions of a transformer are lossless: attention blocks and MLP blocks

Paper (extended abstract): Appendix B, "Exact reduction inside the layers", part (iii): "The maps of
(i) and (ii) and the changes of basis can be applied together, without changing the function", for
almost all weights. The entries and their values are in `Lossless/Explicit.lean`, their number in
`Lossless/ExplicitCount.lean`.

Proof. Without skips, take the changes of basis one after the other. The rows `rowE` of `E` form an
invertible matrix `M` for almost all weights, and `G_0 = M⁻¹` turns them into the identity; it
replaces the read of the first block by `M W_read`. In every head the rows `rowHead` of the queries
form an invertible matrix `B`; `W_Q ↦ W_Q B⁻¹`, `W_K ↦ W_K Bᵀ` keeps the scores, and in the same way
the rows of the values become the identity, with `W_O ↦ B_V W_O`. These maps change the write of
the block on the left. Then the rows `rowWrite` of the new write form an invertible matrix, and
`G_1` turns them into the identity. And so on, block by block: no later map moves an entry that is
already fixed. With identity skips, one change of basis `G` at all hidden states turns the columns
`colD` of the readout into the identity first (`G⁻¹ D` at these columns), and the maps inside the
blocks follow. Under pre-RMSNorm the changes of basis are orthogonal, from a QR decomposition,
which holds for every `ε`, and the square matrices become triangular. The conditions of
invertibility hold at almost all weights, because each is the nonvanishing of a polynomial in the
weights that is not zero.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### How the conditions become polynomials

With `M_0` the rows `rowE` of `E`, the change of basis is `G_0 = M_0⁻¹`, so the read of the first
block becomes `M_0 W_read`, without an inverse; the maps inside the block multiply the write by the
rows `rowHead` of the values, which are entries of this read; the rows `rowWrite` of the new write
form `M_1`, again a polynomial in the weights; and so on. Under pre-RMSNorm, `Q_ℓ⁻¹` is, up to a
positive number in front of every row, a polynomial in `M_ℓ` (`orthoRows` of
`Lossless/ExplicitGated.lean`: Gram–Schmidt with an adjugate in the place of the divisions), and
such numbers only multiply the determinants and the rows of the next write. So every condition is
that a polynomial in the weights is not zero, and all of them hold at the weights with the fixed
values, where every square matrix is the identity. With identity skips one matrix serves all hidden
states: the adjugate of the columns `colD` of `D`, or, under pre-RMSNorm, `orthoRows` of their
transpose. -/

/-! ### The maps inside one block -/

section Block

variable {d d' : Type*} {I K U : Type*} [Fintype K]

/-- The rows `r` of the queries of head `i` of the read `X`. -/
def queryRowsMlp (r : K → d) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ) (i : I) :
    Matrix K K ℝ :=
  Matrix.of fun k k' => X (r k) (.inl (i, .inl k'))

/-- The rows `r` of the values of head `i` of the read `X`. -/
def valueRowsMlp (r : K → d) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ) (i : I) :
    Matrix K K ℝ :=
  Matrix.of fun k k' => X (r k) (.inl (i, .inr (.inr k')))

/-- The read after the maps inside the block: `W_Q B⁻¹`, `W_K Bᵀ`, `W_V B_V⁻¹` with `B`, `B_V` the
rows `r` of the queries and of the values; the columns of the hidden units stay. -/
noncomputable def insideReadMlp [DecidableEq K] (r : K → d)
    (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ) :
    Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ :=
  Matrix.of fun a p => match p with
    | .inl (i, .inl k) => ∑ k', X a (.inl (i, .inl k')) * (queryRowsMlp r X i)⁻¹ k' k
    | .inl (i, .inr (.inl k)) => ∑ k', X a (.inl (i, .inr (.inl k'))) * queryRowsMlp r X i k k'
    | .inl (i, .inr (.inr k)) => ∑ k', X a (.inl (i, .inr (.inr k'))) * (valueRowsMlp r X i)⁻¹ k' k
    | .inr u => X a (.inr u)

/-- The write after the maps inside the block: `B_V W_O`; the rows of the hidden units stay. -/
def insideWriteMlp (r : K → d) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ)
    (W : Matrix ((I × K) ⊕ U) d' ℝ) : Matrix ((I × K) ⊕ U) d' ℝ :=
  Matrix.of fun p b => match p with
    | .inl (i, k) => ∑ k', valueRowsMlp r X i k k' * W (.inl (i, k')) b
    | .inr u => W (.inr u) b

/-- The factor of the row `p` of the new write when row `j` of the read gets the factor `δ j`. -/
def insideFactorMlp (r : K → d) (δ : d → ℝ) : (I × K) ⊕ U → ℝ
  | .inl (_, k) => δ (r k)
  | .inr _ => 1

omit [Fintype K] in
/-- Without factors on the read there are none on the write. -/
theorem insideFactorMlp_one (r : K → d) (p : (I × K) ⊕ U) :
    insideFactorMlp r (fun _ => (1 : ℝ)) p = 1 := by
  rcases p with ⟨_, _⟩ | _ <;> rfl

omit [Fintype K] in
/-- Nonzero factors on the read give nonzero factors on the write. -/
theorem insideFactorMlp_ne_zero (r : K → d) {δ : d → ℝ} (hδ : ∀ j, δ j ≠ 0)
    (p : (I × K) ⊕ U) : insideFactorMlp r δ p ≠ 0 := by
  rcases p with ⟨_, k⟩ | _
  · exact hδ (r k)
  · exact one_ne_zero

/-- The map of the write commutes with a change of basis on the right. -/
private theorem writeNF_mul_exm [Fintype d'] {d'' : Type*} (r : K → d)
    (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ) (W : Matrix ((I × K) ⊕ U) d' ℝ)
    (G : Matrix d' d'' ℝ) : insideWriteMlp r X (W * G) = insideWriteMlp r X W * G := by
  ext p b
  rcases p with ⟨i, k⟩ | u
  · simp only [insideWriteMlp, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [insideWriteMlp, Matrix.of_apply, Matrix.mul_apply]

/-- Multiplying the rows of the read by numbers multiplies the rows of the new write. -/
private theorem writeNF_diagonal_exm [Fintype d] [DecidableEq d] (r : K → d) (δ : d → ℝ)
    (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ) (W : Matrix ((I × K) ⊕ U) d' ℝ)
    (p : (I × K) ⊕ U) (b : d') : insideWriteMlp r (Matrix.diagonal δ * X) W p b
      = insideFactorMlp r δ p * insideWriteMlp r X W p b := by
  rcases p with ⟨i, k⟩ | u
  · simp only [insideWriteMlp, valueRowsMlp, insideFactorMlp, Matrix.of_apply, Matrix.diagonal_mul,
      Finset.mul_sum, mul_assoc]
  · simp only [insideWriteMlp, insideFactorMlp, Matrix.of_apply, one_mul]

/-- Multiplying the rows of the read by nonzero numbers keeps the square matrix of the queries of a
head invertible. -/
private theorem det_headQ_diagonal_exm [DecidableEq K] [Fintype d] [DecidableEq d] (r : K → d)
    {δ : d → ℝ} (hδ : ∀ j, δ j ≠ 0) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ) (i : I)
    (h : (queryRowsMlp r X i).det ≠ 0) :
    (queryRowsMlp r (Matrix.diagonal δ * X) i).det ≠ 0 := by
  have e : queryRowsMlp r (Matrix.diagonal δ * X) i
      = Matrix.diagonal (fun k => δ (r k)) * queryRowsMlp r X i := by
    ext k k'
    simp only [queryRowsMlp, Matrix.of_apply, Matrix.diagonal_mul]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hδ _) h

/-- The same for the values. -/
private theorem det_headV_diagonal_exm [DecidableEq K] [Fintype d] [DecidableEq d] (r : K → d)
    {δ : d → ℝ} (hδ : ∀ j, δ j ≠ 0) (X : Matrix d ((I × (K ⊕ (K ⊕ K))) ⊕ U) ℝ) (i : I)
    (h : (valueRowsMlp r X i).det ≠ 0) :
    (valueRowsMlp r (Matrix.diagonal δ * X) i).det ≠ 0 := by
  have e : valueRowsMlp r (Matrix.diagonal δ * X) i
      = Matrix.diagonal (fun k => δ (r k)) * valueRowsMlp r X i := by
    ext k k'
    simp only [valueRowsMlp, Matrix.of_apply, Matrix.diagonal_mul]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hδ _) h

end Block

/-! ### Networks: the entries fixed inside the layers -/

section Network

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ}

/-- **The maps inside one block keep the map of the block.** -/
private theorem block_NF_exm [∀ ℓ, DecidableEq (dh ℓ)] (ℓ : Fin L) (r : dh ℓ → d)
    (X : Matrix d ((H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ⊕ hid ℓ) ℝ)
    (W : Matrix ((H ℓ × dh ℓ) ⊕ hid ℓ) d ℝ) (hQ : ∀ i, (queryRowsMlp r X i).det ≠ 0)
    (hV : ∀ i, (valueRowsMlp r X i).det ≠ 0)
    (h : Matrix T d ℝ) :
    (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * insideReadMlp r X)
        * insideWriteMlp r X W
      = (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * X) * W := by
  have e1 := f_sum_mul (Arch.attention (T := T) (d := d) sees χ H dh) (Arch.mlp σ χ hid) ℓ h
    (insideReadMlp r X) (insideWriteMlp r X W)
  have e2 := f_sum_mul (Arch.attention (T := T) (d := d) sees χ H dh) (Arch.mlp σ χ hid) ℓ h X W
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine congrArg₂ (· + ·) ?_ ?_
  · -- the heads: `W_Q B⁻¹ (W_K Bᵀ)ᵀ = W_Q W_Kᵀ` and `W_V B_V⁻¹ B_V W_O = W_V W_O`
    rw [f_attention_mul, f_attention_mul]
    have hQK : ∀ i, ((insideReadMlp r X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * (((insideReadMlp r X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)))))ᵀ
        = (X.submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * ((X.submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)))))ᵀ := by
      intro i
      have a1 : ((insideReadMlp r X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
          = (X.submatrix id Sum.inl).submatrix id
            (fun k => ((i, Sum.inl k) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
            * (queryRowsMlp r X i)⁻¹ := by
        ext a k; rw [Matrix.mul_apply]; rfl
      have a2 : ((insideReadMlp r X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
          = (X.submatrix id Sum.inl).submatrix id
            (fun k => ((i, Sum.inr (Sum.inl k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
            * (queryRowsMlp r X i)ᵀ := by
        ext a k; rw [Matrix.mul_apply]; rfl
      rw [a1, a2, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (queryRowsMlp r X i)⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hQ i)), Matrix.one_mul]
    have hVO : ∀ i, ((insideReadMlp r X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * ((insideWriteMlp r X W).submatrix Sum.inl id).submatrix
          (fun k => ((i, k) : H ℓ × dh ℓ)) id
        = (X.submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
        * (W.submatrix Sum.inl id).submatrix (fun k => ((i, k) : H ℓ × dh ℓ)) id := by
      intro i
      have a1 : ((insideReadMlp r X).submatrix id Sum.inl).submatrix id
          (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
          = (X.submatrix id Sum.inl).submatrix id
            (fun k => ((i, Sum.inr (Sum.inr k)) : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))))
            * (valueRowsMlp r X i)⁻¹ := by
        ext a k; rw [Matrix.mul_apply]; rfl
      have a2 : ((insideWriteMlp r X W).submatrix Sum.inl id).submatrix
          (fun k => ((i, k) : H ℓ × dh ℓ)) id
          = valueRowsMlp r X i
            * (W.submatrix Sum.inl id).submatrix (fun k => ((i, k) : H ℓ × dh ℓ)) id := by
        ext k b; rw [Matrix.mul_apply]; rfl
      rw [a1, a2, Matrix.mul_assoc, ← Matrix.mul_assoc (valueRowsMlp r X i)⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hV i)), Matrix.one_mul]
    simp only [attentionBlock, hQK, hVO]
  · -- the hidden units: the same columns of the read and the same rows of the write
    rfl

variable (R : ReductionRows dIn d dOut H dh hid)

omit [Fintype dOut] in
/-- **Part (i) in every block:** if the rows `rowHead` of the queries and of the values
of every head form invertible matrices, the maps inside the blocks give the entries of `insideMlp`
their values and keep the function. -/
private theorem exists_inside_exm [∀ ℓ, DecidableEq (dh ℓ)]
    (θ : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut)
    (hQ : ∀ ℓ i, (queryRowsMlp (R.rowHead ℓ) (θ.read ℓ) i).det ≠ 0)
    (hV : ∀ ℓ i, (valueRowsMlp (R.rowHead ℓ) (θ.read ℓ) i).det ≠ 0) :
    ∃ θ' : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut,
      θ'.E = θ.E ∧ θ'.D = θ.D ∧
      (∀ ℓ, θ'.write ℓ = insideWriteMlp (R.rowHead ℓ) (θ.read ℓ) (θ.write ℓ)) ∧
      (∀ e, insideMlp sees σ χ R e → θ'.entry e = fixedValueMlp sees σ χ R e) ∧
      ∀ S x, (∀ j, hidden _ S θ' x j = hidden _ S θ x j) ∧ eval _ S θ' x = eval _ S θ x := by
  let θ' : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut :=
    ⟨θ.E, fun ℓ => insideReadMlp (R.rowHead ℓ) (θ.read ℓ),
      fun ℓ => insideWriteMlp (R.rowHead ℓ) (θ.read ℓ) (θ.write ℓ), θ.D⟩
  have hb : ∀ ℓ (h : Matrix T d ℝ),
      (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * θ'.read ℓ) * θ'.write ℓ
        = (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid).f ℓ (h * θ.read ℓ)
          * θ.write ℓ := fun ℓ h =>
    block_NF_exm ℓ (R.rowHead ℓ) (θ.read ℓ) (θ.write ℓ) (hQ ℓ) (hV ℓ) h
  refine ⟨θ', rfl, rfl, fun ℓ => rfl, ?_, fun S x => hidden_eval_eq_of_blocks θ θ' rfl rfl hb S x⟩
  -- the rows of `W_Q B⁻¹` and `W_V B_V⁻¹` are those of `B B⁻¹ = 1`
  · have key : ∀ (ℓ : Fin L) (B : Matrix (dh ℓ) (dh ℓ) ℝ), B.det ≠ 0 → ∀ k₀ k,
        ∑ k', B k₀ k' * B⁻¹ k' k = if k₀ = k then 1 else 0 := by
      intro ℓ B hB k₀ k
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB),
        Matrix.one_apply]
    rintro (⟨x, j⟩ | ⟨ℓ, j, ((⟨i, k | k | k⟩) | u)⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩) he
    · exact he.elim
    · obtain ⟨k₀, rfl⟩ := he
      refine (key ℓ _ (hQ ℓ i) k₀ k).trans ?_
      simp only [fixedValueMlp, (R.rowHead ℓ).injective.eq_iff]
    · exact he.elim
    · obtain ⟨k₀, rfl⟩ := he
      refine (key ℓ _ (hV ℓ i) k₀ k).trans ?_
      simp only [fixedValueMlp, (R.rowHead ℓ).injective.eq_iff]
    · exact he.elim
    · exact he.elim
    · exact he.elim

/-- The conditions of invertibility for matrices `N ℓ` that stand, up to numbers in front of the
rows, for the inverses of the changes of basis at the hidden states. -/
def GenericMlp [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (N : Fin (L + 1) → Matrix d d ℝ)
    (θ : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut) : Prop :=
  (∀ ℓ, (N ℓ).det ≠ 0) ∧
  (∀ ℓ i, (queryRowsMlp (R.rowHead ℓ) (N ℓ.castSucc * θ.read ℓ) i).det ≠ 0) ∧
  ∀ ℓ i, (valueRowsMlp (R.rowHead ℓ) (N ℓ.castSucc * θ.read ℓ) i).det ≠ 0

omit [Fintype dOut] in
/-- **Changes of basis at the hidden states, then the maps inside the blocks:** with
`K_ℓ⁻¹ = diag(δ_ℓ) N_ℓ`, the write of block `ℓ` becomes that of the maps inside the block for the
read `N_{ℓ-1} W_read`, times `G_ℓ`, with numbers in front of the rows. -/
theorem exists_cob_insideMlp [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (N : Fin (L + 1) → Matrix d d ℝ)
    (θ : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut)
    (hN : GenericMlp R N θ) (G K : Fin (L + 1) → GL d ℝ) (δ : Fin (L + 1) → d → ℝ)
    (hδ : ∀ ℓ i, δ ℓ i ≠ 0)
    (hK : ∀ ℓ, (↑(K ℓ)⁻¹ : Matrix d d ℝ) = Matrix.diagonal (δ ℓ) * N ℓ) :
    ∃ θ' : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut,
      θ'.E = θ.E * (G 0 : Matrix d d ℝ) ∧
      θ'.D = (↑(K (Fin.last L))⁻¹ : Matrix d d ℝ) * θ.D ∧
      (∀ ℓ p b, θ'.write ℓ p b = insideFactorMlp (R.rowHead ℓ) (δ ℓ.castSucc) p
        * (insideWriteMlp (R.rowHead ℓ) (N ℓ.castSucc * θ.read ℓ) (θ.write ℓ)
          * (G ℓ.succ : Matrix d d ℝ)) p b) ∧
      (∀ e, insideMlp sees σ χ R e → θ'.entry e = fixedValueMlp sees σ χ R e) ∧
      ∀ S x, (∀ j, hidden _ S θ' x j = hidden _ S (θ.cob G K) x j) ∧
        eval _ S θ' x = eval _ S (θ.cob G K) x := by
  -- the read after the changes of basis is `diag(δ) (N W_read)`
  have hr : ∀ ℓ, (θ.cob G K).read ℓ
      = Matrix.diagonal (δ ℓ.castSucc) * (N ℓ.castSucc * θ.read ℓ) := by
    intro ℓ
    show (↑(K ℓ.castSucc)⁻¹ : Matrix d d ℝ) * θ.read ℓ = _
    rw [hK, Matrix.mul_assoc]
  obtain ⟨θ', h1, h2, h3, h4, h5⟩ := exists_inside_exm R (θ.cob G K)
    (fun ℓ i => by rw [hr]; exact det_headQ_diagonal_exm _ (hδ _) _ i (hN.2.1 ℓ i))
    (fun ℓ i => by rw [hr]; exact det_headV_diagonal_exm _ (hδ _) _ i (hN.2.2 ℓ i))
  refine ⟨θ', h1, h2, fun ℓ p b => ?_, h4, h5⟩
  rw [h3, hr, writeNF_diagonal_exm]
  congr 1
  exact congrFun (congrFun (writeNF_mul_exm _ _ (θ.write ℓ) (G ℓ.succ : Matrix d d ℝ)) p) b

/-! ### Almost all weights -/

/-- The weights with the fixed values at all entries. -/
private noncomputable def point_exm :
    Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut :=
  Params.entryEquiv.symm (fixedValueMlp sees σ χ R)

/-- **The conditions hold at almost all weights** if the matrices `N ℓ` have analytic entries and
are the identity at the weights with the fixed values. -/
private theorem ae_generic_exm [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure]
    (N : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut →
      Fin (L + 1) → Matrix d d ℝ)
    (hN : ∀ ℓ, EntriesAnalytic fun θ => N θ ℓ) (h1 : ∀ ℓ, N (point_exm R) ℓ = 1) :
    ∀ᵐ θ ∂μ, GenericMlp R (N θ) θ := by
  have hae : ∀ g : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut → ℝ,
      AnalyticOnNhd ℝ g Set.univ → g (point_exm R) ≠ 0 → ∀ᵐ θ ∂μ, g θ ≠ 0 := by
    intro g hg h0
    rw [ae_iff]
    simpa only [ne_eq, not_not] using measure_zeroSet_of_analytic μ hg ⟨_, h0⟩
  have hX : ∀ ℓ, EntriesAnalytic fun θ :
      Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut =>
        N θ ℓ.castSucc * θ.read ℓ := fun ℓ =>
    (hN _).mul fun i j => analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))
  refine (ae_all_iff.2 fun ℓ => ?_).and ((ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_).and
    (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_))
  · refine hae _ (hN ℓ).det ?_
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · refine hae _ (EntriesAnalytic.det fun k k' => hX ℓ _ _) ?_
    have e : queryRowsMlp (R.rowHead ℓ) (N (point_exm R) ℓ.castSucc
        * (point_exm R : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn
          dOut).read ℓ) i = 1 := by
      rw [h1, Matrix.one_mul]
      ext k k'
      simp only [queryRowsMlp, Matrix.of_apply, Matrix.one_apply]
      show fixedValueMlp sees σ χ R (.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inl k')⟩)) = _
      simp only [fixedValueMlp, (R.rowHead ℓ).injective.eq_iff]
    rw [e, Matrix.det_one]
    exact one_ne_zero
  · refine hae _ (EntriesAnalytic.det fun k k' => hX ℓ _ _) ?_
    have e : valueRowsMlp (R.rowHead ℓ) (N (point_exm R) ℓ.castSucc
        * (point_exm R : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn
          dOut).read ℓ) i = 1 := by
      rw [h1, Matrix.one_mul]
      ext k k'
      simp only [valueRowsMlp, Matrix.of_apply, Matrix.one_apply]
      show fixedValueMlp sees σ χ R (.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr k'))⟩)) = _
      simp only [fixedValueMlp, (R.rowHead ℓ).injective.eq_iff]
    rw [e, Matrix.det_one]
    exact one_ne_zero


/-! ### The matrices `N ℓ` without skips -/

/-- **The square matrices along a network without skips:** `N_0 = Ψ(E)` at the rows `rowE`, and
`N_ℓ = Ψ(W)` at the rows `rowWrite` of the write `W` of block `ℓ` after the maps inside the block,
for the read `N_{ℓ-1} W_read`. All are polynomials in the weights if `Ψ` is one. -/
noncomputable def chainMlp (Ψ : Matrix d d ℝ → Matrix d d ℝ)
    (θ : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut) :
    Fin (L + 1) → Matrix d d ℝ :=
  Fin.induction (motive := fun _ => Matrix d d ℝ) (Ψ (θ.E.submatrix R.rowE id)) fun ℓ M =>
    Ψ ((insideWriteMlp (R.rowHead ℓ) (M * θ.read ℓ) (θ.write ℓ)).submatrix
      (R.rowWrite ℓ) id)

omit [Fintype dIn] [Fintype dOut] in
/-- `N_0`. -/
theorem chainMlp_zero (Ψ : Matrix d d ℝ → Matrix d d ℝ)
    (θ : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut) :
    chainMlp R Ψ θ 0 = Ψ (θ.E.submatrix R.rowE id) := rfl

omit [Fintype dIn] [Fintype dOut] in
/-- `N_ℓ` from `N_{ℓ-1}`. -/
theorem chainMlp_succ (Ψ : Matrix d d ℝ → Matrix d d ℝ)
    (θ : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut) (ℓ : Fin L) :
    chainMlp R Ψ θ ℓ.succ = Ψ ((insideWriteMlp (R.rowHead ℓ)
      (chainMlp R Ψ θ ℓ.castSucc * θ.read ℓ) (θ.write ℓ)).submatrix (R.rowWrite ℓ) id) := by
  simp only [chainMlp, Fin.induction_succ]

/-- The conditions along a network without skips hold at almost all weights. -/
theorem ae_genericMlp_chain [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut →
      Matrix d d ℝ, EntriesAnalytic F → EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, GenericMlp R (chainMlp R Ψ θ) θ := by
  refine ae_generic_exm R μ (chainMlp R Ψ) (fun ℓ => ?_) fun ℓ => ?_
  · -- the entries are analytic, by induction along the network
    induction ℓ using Fin.induction with
    | zero => exact hΨ _ fun i j => analyticOnNhd_params_entry (.inl (R.rowE i, j))
    | succ ℓ ih =>
      simp only [chainMlp_succ]
      have hX := ih.mul (G := fun θ => θ.read ℓ)
        fun i j => analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))
      have hW : EntriesAnalytic fun θ :
          Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut =>
            θ.write ℓ := fun p b => analyticOnNhd_params_entry (.inr (.inr (.inl ⟨ℓ, p, b⟩)))
      have hY : EntriesAnalytic fun θ :
          Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut =>
            insideWriteMlp (R.rowHead ℓ) (chainMlp R Ψ θ ℓ.castSucc * θ.read ℓ)
              (θ.write ℓ) := by
        rintro (⟨i, k⟩ | u) b
        · simp only [insideWriteMlp, valueRowsMlp, Matrix.of_apply]
          exact Finset.analyticOnNhd_fun_sum _ fun k' _ => (hX _ _).mul (hW _ _)
        · simp only [insideWriteMlp, Matrix.of_apply]
          exact hW _ _
      exact hΨ _ fun i j => hY (R.rowWrite ℓ i) j
  · -- at the weights with the fixed values all matrices are the identity
    induction ℓ using Fin.induction with
    | zero =>
      rw [chainMlp_zero, ← hΨ1]
      congr 1
      ext i j
      show fixedValueMlp sees σ χ R (.inl (R.rowE i, j)) = _
      simp only [fixedValueMlp, R.rowE.injective.eq_iff, Matrix.one_apply]
    | succ ℓ ih =>
      rw [chainMlp_succ, ih, Matrix.one_mul, ← hΨ1]
      congr 1
      ext i j
      have hw : ∀ p, insideWriteMlp (R.rowHead ℓ)
          ((point_exm R : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn
            dOut).read ℓ)
          ((point_exm R : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn
            dOut).write ℓ) p j = fixedValueMlp sees σ χ R (.inr (.inr (.inl ⟨ℓ, p, j⟩))) := by
        rintro (⟨i, k⟩ | u)
        · show ∑ k', fixedValueMlp sees σ χ R
              (.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr k'))⟩))
            * fixedValueMlp sees σ χ R (.inr (.inr (.inl ⟨ℓ, .inl (i, k'), j⟩))) = _
          simp only [fixedValueMlp, (R.rowHead ℓ).injective.eq_iff]
          rw [Finset.sum_eq_single k]
          · simp only [ite_true, one_mul]
          · intro k' _ hk'
            simp only [Ne.symm hk', ite_false, zero_mul]
          · exact fun h => absurd (Finset.mem_univ k) h
        · rfl
      refine (hw (R.rowWrite ℓ i)).trans ?_
      simp only [fixedValueMlp, (R.rowWrite ℓ).injective.eq_iff, Matrix.one_apply]

/-- With one change of basis that depends on the readout alone, the conditions hold at almost all
weights. -/
theorem ae_genericMlp_readout [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut →
      Matrix d d ℝ, EntriesAnalytic F → EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, GenericMlp R (fun _ => Ψ (θ.D.submatrix id R.colD)) θ := by
  refine ae_generic_exm R μ (fun θ _ => Ψ (θ.D.submatrix id R.colD))
    (fun _ => hΨ _ fun i j => analyticOnNhd_params_entry (.inr (.inr (.inr (i, R.colD j)))))
    fun _ => ?_
  rw [← hΨ1]
  congr 1
  ext i j
  show fixedValueMlp sees σ χ R (.inr (.inr (.inr (i, R.colD j)))) = _
  simp only [fixedValueMlp, R.colD.injective.eq_iff, Matrix.one_apply, eq_comm]

end Network

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ) (R : ReductionRows dIn d dOut H dh hid)

/-! ### The reductions are lossless -/

open Classical in
/-- **Part (iii) without skips and without normalization:** for almost all weights, some weights
with the fixed values compute the same function. -/
theorem isLosslessReduction_skiplessMlp
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionMlp sees σ id H dh hid) 0 μ
      (Finset.univ.filter fun e => insideMlp sees σ id R e ∨ basisSkiplessMlp sees σ id R e)
      (fixedValueMlp sees σ id R) := by
  filter_upwards [ae_genericMlp_chain R μ (fun M => M) rfl fun F hF => hF] with θ hθ
  -- `G_ℓ = N_ℓ⁻¹`
  choose U hU using fun ℓ => (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hθ.1 ℓ))
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_insideMlp R _ θ hθ (fun ℓ => (U ℓ)⁻¹)
    (fun ℓ => (U ℓ)⁻¹) (fun _ _ => 1) (fun _ _ => one_ne_zero) fun ℓ => by
      rw [inv_inv, hU, Matrix.diagonal_one, Matrix.one_mul]
  refine ⟨θ', fun e he => ?_, funext fun x => (hev 0 x).2.trans (eval_cob_skipless θ _ x rfl)⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact hin e h
  -- the rows `ρ` of a matrix `M` with `M ρ = N_ℓ` become those of `N_ℓ N_ℓ⁻¹ = 1`
  have key : ∀ (ℓ : Fin (L + 1)) (i j : d),
      ((chainMlp R (fun M => M) θ ℓ) * ((U ℓ)⁻¹ : GL d ℝ).1) i j = if i = j then 1 else 0 := by
    intro ℓ i j
    rw [← hU, Units.mul_inv, Matrix.one_apply]
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · obtain ⟨i, rfl⟩ := h
    show θ'.E (R.rowE i) j = _
    rw [hE]
    refine (key 0 i j).trans ?_
    simp only [fixedValueMlp, R.rowE.injective.eq_iff]
  · rcases p with _ | _ <;> exact h.elim
  · obtain ⟨i, rfl⟩ := h
    show θ'.write ℓ (R.rowWrite ℓ i) j = _
    rw [hw, insideFactorMlp_one, one_mul]
    refine Eq.trans ?_ ((key ℓ.succ i j).trans ?_)
    · rw [chainMlp_succ]
      rfl
    · simp only [fixedValueMlp, (R.rowWrite ℓ).injective.eq_iff]
  · exact h.elim

open Classical in
/-- **Part (iii) with identity skips and without normalization.** -/
theorem isLosslessReduction_residualMlp
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionMlp sees σ id H dh hid) 1 μ
      (Finset.univ.filter fun e => insideMlp sees σ id R e ∨ basisResidualMlp sees σ id R e)
      (fixedValueMlp sees σ id R) := by
  filter_upwards [ae_genericMlp_readout R μ Matrix.adjugate Matrix.adjugate_one
    fun F hF => hF.adjugate, ae_isUnit_det_submatrix μ] with θ hθ hθD
  -- `G` is the square matrix `M` of the columns `colD`, and `M⁻¹ = adj(M) / det M`
  have hdet := hθD.2.1 R.colD
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hinv : (↑U⁻¹ : Matrix d d ℝ) = Matrix.diagonal (fun _ => (θ.D.submatrix id R.colD).det⁻¹)
      * (θ.D.submatrix id R.colD).adjugate := by
    rw [Matrix.coe_units_inv, hU, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_eq_diagonal_mul]
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_insideMlp R _ θ hθ (fun _ => U) (fun _ => U)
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
    simp only [fixedValueMlp, R.colD.injective.eq_iff, eq_comm]

open Classical in
/-- **Part (iii) without skips under pre-RMSNorm,** for every `ε`. -/
theorem isLosslessReduction_skiplessMlp_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm ε) R e ∨ basisSkiplessMlpRMS sees σ (rmsNorm ε) R e)
      (fixedValueMlp sees σ (rmsNorm ε) R) := by
  filter_upwards [ae_genericMlp_chain R μ orthoRows orthoRows_one
    fun F hF => hF.orthoRows] with θ hθ
  -- an orthogonal matrix at every hidden state, from the square matrix `M ℓ` at the chosen rows
  let M : Fin (L + 1) → Matrix d d ℝ := Fin.cases (θ.E.submatrix R.rowE id) fun ℓ =>
    (insideWriteMlp (R.rowHead ℓ) (chainMlp R orthoRows θ ℓ.castSucc * θ.read ℓ)
      (θ.write ℓ)).submatrix (R.rowWrite ℓ) id
  have hM : ∀ ℓ, chainMlp R orthoRows θ ℓ = orthoRows (M ℓ) := by
    intro ℓ
    induction ℓ using Fin.cases with
    | zero => rfl
    | succ ℓ => exact chainMlp_succ R orthoRows θ ℓ
  choose Q δ hδ hQ hinv htri using fun ℓ =>
    exists_orthogonal_of_orthoRows (M ℓ) (by rw [← hM]; exact hθ.1 ℓ)
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_insideMlp R _ θ hθ Q Q δ hδ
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
    simp only [fixedValueMlp, R.rowE.injective.eq_iff, hij.ne, ite_false]
  · rcases p with _ | _ <;> exact h.elim
  · obtain ⟨i, rfl, hij⟩ := h
    show θ'.write ℓ (R.rowWrite ℓ i) j = _
    rw [hw]
    refine (mul_eq_zero_of_right _ (htri ℓ.succ i j hij)).trans ?_
    simp only [fixedValueMlp, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
  · exact h.elim

open Classical in
/-- **Part (iii) with identity skips under pre-RMSNorm,** for every `ε`. -/
theorem isLosslessReduction_residualMlp_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm ε) R e ∨ basisResidualMlpRMS sees σ (rmsNorm ε) R e)
      (fixedValueMlp sees σ (rmsNorm ε) R) := by
  filter_upwards [ae_genericMlp_readout R μ (fun M => orthoRows Mᵀ)
    (by rw [Matrix.transpose_one]; exact orthoRows_one)
    fun F hF => hF.transpose.orthoRows] with θ hθ
  -- one orthogonal matrix, from the columns `colD` of the readout
  obtain ⟨Q, δ, hδ, hQ, hinv, htri⟩ :=
    exists_orthogonal_of_orthoRows (θ.D.submatrix id R.colD)ᵀ (hθ.1 0)
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_insideMlp R _ θ hθ (fun _ => Q) (fun _ => Q)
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
    simp only [fixedValueMlp, R.colD.injective.eq_iff, hij.ne, ite_false]

end Skips
