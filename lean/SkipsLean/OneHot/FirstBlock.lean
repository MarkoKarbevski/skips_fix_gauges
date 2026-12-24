import SkipsLean.OneHot.Defs

/-!
# The first attention block on one-hot inputs

Paper (extended abstract): the appendix on language models. The network is
`suffix A.tail S θ.tail 0` after its first block, an attention block with the position kernel `K`
and the bias `b`. The heads get the values and outputs `blockVal e i`, `(blockVal e i)ᵀ` for
`e : d ≃ H × d_h`, whose products are the projections `blockProj e i` with sum `1`, and the queries
`λ Q_i` and keys `Km_i`.

* `firstBlock_eq`, `exists_firstDot`: the output of the block and its derivative, written with the
  attention weights as free variables, as Laurent polynomials in `λ`.
* `headsOut_pair`, `pairHeadsDot_pair`: a token `t` that gives the weight `ω_i` to a token `s`,
  while all other tokens attend to themselves only.
* `headsOut_rowsEq`, `pairHeadsDot_rowsEq`: contexts of equal words.
* `exists_queries_keys`, `finrank_headDirections_le`: a choice of the queries and the keys, and the
  symmetries inside the heads.
* `eval_oneHot`, `fderiv_eval_oneHot`: the network on a context, and its derivative in the weights.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

/-! ### Helpers for an attention block with free attention weights

They are the private lemmas of `PositionDepth/DataAttention.lean`, copied. -/

section Helpers

open Filter
open scoped Topology

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### The attention weights, written with their entries off the diagonal -/

section Weights

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type}

/-- Helper: the rows of `offWeights` sum to `1`. -/
private theorem offWeights_row_sum_fbk (y : H → OffDiag sees → ℝ) (i : H) (t : T) :
    ∑ s, offWeights sees y i t s = 1 := by
  -- the entries off the diagonal in row `t`, as a sum over all pairs
  have h1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0)
      = ∑ s, if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0 := by
    let G : T × T → ℝ := fun q =>
      if h : q.1 ≠ q.2 ∧ sees q.1 q.2 then (if q.1 = t then y i ⟨q, h⟩ else 0) else 0
    have e1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) = ∑ p : OffDiag sees, G p.1 :=
      Finset.sum_congr rfl fun p _ => by
        show _ = dite _ _ _
        rw [dite_eq_left p.2]
    have e2 : ∑ p : OffDiag sees, G p.1
        = ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q :=
      (Finset.sum_subtype _ (fun q => by simp) G).symm
    have e3 : ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q
        = ∑ q, G q := by
      refine Finset.sum_filter_of_ne fun q _ hq => ?_
      by_contra h
      exact hq (dite_eq_right h)
    rw [e1, e2, e3, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [G, ite_true]
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [G, hr, ite_false, dite_eq_ite, ite_self]
    · exact fun h => absurd (Finset.mem_univ t) h
  have h2 : ∀ s, offWeights sees y i t s
      = (if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0)
        + if s = t then 1 - ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) else 0 := by
    intro s
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h : t = s
    · subst h
      simp
    · by_cases h' : sees t s
      · simp [h, h', Ne.symm h]
      · simp [h, h', Ne.symm h]
  simp only [h2]
  rw [Finset.sum_add_distrib, ← h1, Finset.sum_ite_eq' Finset.univ t]
  simp

/-- Helper: a matrix with row sums `1` that is `0` at the pairs that the mask excludes is
`offWeights` of its entries off the diagonal. -/
private theorem offWeights_eq_fbk (P : H → Matrix T T ℝ) (h1 : ∀ i t, ∑ s, P i t s = 1)
    (h0 : ∀ i t s, ¬ sees t s → P i t s = 0) (i : H) :
    offWeights sees (fun i p => P i p.1.1 p.1.2) i = P i := by
  have hoff : ∀ t s, t ≠ s → offWeights sees (fun i p => P i p.1.1 p.1.2) i t s = P i t s := by
    intro t s h
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h' : sees t s
    · simp [h, h']
    · simp [h, h', h0 i t s h']
  ext t s
  by_cases h : t = s
  · subst h
    -- both rows sum to `1`, and they agree off the diagonal
    have e1 := offWeights_row_sum_fbk (sees := sees) (fun i p => P i p.1.1 p.1.2) i t
    have e2 := h1 i t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at e1 e2
    rw [Finset.sum_congr rfl fun s hs => hoff t s (Finset.ne_of_mem_erase hs).symm] at e1
    linarith
  · exact hoff t s h

/-- Helper: the attention weights of the scores `Z_i` are `offWeights` of their entries off the
diagonal. -/
private theorem attnWeights_eq_fbk (hrefl : ∀ t, sees t t) (Z : H → Matrix T T ℝ) :
    offWeights sees (fun i p => attnWeights sees (Z i) p.1.1 p.1.2)
      = fun i => attnWeights sees (Z i) := by
  funext i
  refine offWeights_eq_fbk (fun i => attnWeights sees (Z i)) (fun i t => ?_) (fun i t s h => ?_) i
  · have hpos : 0 < ∑ r, if sees t r then Real.exp (Z i t r) else 0 :=
      Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
        ⟨t, Finset.mem_univ t, by rw [ite_eq_left (hrefl t)]; positivity⟩
    refine Eq.trans ?_ (div_self hpos.ne')
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [attnWeights, Matrix.of_apply]
    split_ifs <;> simp
  · simp [attnWeights, h]

end Weights

/-! ### The derivative of the output: linear in the direction, of degree `1` in `λ` -/

section Dot

omit [DecidableEq d] in
private theorem weightDot_add_fbk (P Q Q' : Matrix T T ℝ) :
    weightDot P (Q + Q') = weightDot P Q + weightDot P Q' := by
  ext t s
  show P t s * (Q t s + Q' t s - ∑ r, P t r * (Q t r + Q' t r))
    = P t s * (Q t s - ∑ r, P t r * Q t r) + P t s * (Q' t s - ∑ r, P t r * Q' t r)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private theorem weightDot_smul_fbk (c : ℝ) (P Q : Matrix T T ℝ) :
    weightDot P (c • Q) = c • weightDot P Q := by
  ext t s
  show P t s * (c * Q t s - ∑ r, P t r * (c * Q t r)) = c * (P t s * (Q t s - ∑ r, P t r * Q t r))
  have h : ∑ r, P t r * (c * Q t r) = c * ∑ r, P t r * Q t r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h]
  ring

variable {H : Type} [Fintype H]

omit [DecidableEq d] in
/-- Helper: `ẇ` is additive in the direction. -/
private theorem pairHeadsDot_add_fbk (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd Γd' : H → T → T → Matrix d d ℝ) (Cd Cd' : H → Matrix d d ℝ) (π : H → Matrix T T ℝ)
    (nd nd' n : Matrix T d ℝ) :
    pairHeadsDot Γ C (fun i t s => Γd i t s + Γd' i t s) (fun i => Cd i + Cd' i) π (nd + nd') n
      = pairHeadsDot Γ C Γd Cd π nd n + pairHeadsDot Γ C Γd' Cd' π nd' n := by
  unfold pairHeadsDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pairScoreDot Γ (fun i t s => Γd i t s + Γd' i t s) (nd + nd') n i
      = pairScoreDot Γ Γd nd n i + pairScoreDot Γ Γd' nd' n i := by
    ext t s
    show ((nd t + nd' t) ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ (nd s + nd' s)
        + (n t ᵥ* (Γd i t s + Γd' i t s)) ⬝ᵥ n s
      = ((nd t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ nd s + (n t ᵥ* Γd i t s) ⬝ᵥ n s)
        + ((nd' t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ nd' s + (n t ᵥ* Γd' i t s) ⬝ᵥ n s)
    simp only [Matrix.add_vecMul, Matrix.vecMul_add, add_dotProduct, dotProduct_add]
    ring
  rw [h, weightDot_add_fbk]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

omit [DecidableEq d] in
/-- Helper: `ẇ` is homogeneous in the direction. -/
private theorem pairHeadsDot_smul_fbk (c : ℝ) (Γ : H → T → T → Matrix d d ℝ)
    (C : H → Matrix d d ℝ) (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (π : H → Matrix T T ℝ) (nd n : Matrix T d ℝ) :
    pairHeadsDot Γ C (fun i t s => c • Γd i t s) (fun i => c • Cd i) π (c • nd) n
      = c • pairHeadsDot Γ C Γd Cd π nd n := by
  unfold pairHeadsDot
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pairScoreDot Γ (fun i t s => c • Γd i t s) (c • nd) n i
      = c • pairScoreDot Γ Γd nd n i := by
    ext t s
    show ((c • nd t) ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ (c • nd s)
        + (n t ᵥ* (c • Γd i t s)) ⬝ᵥ n s
      = c * ((nd t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ nd s + (n t ᵥ* Γd i t s) ⬝ᵥ n s)
    simp only [Matrix.smul_vecMul, Matrix.vecMul_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [h, weightDot_smul_fbk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add]

omit [DecidableEq d] in
/-- Helper: `ẇ` has degree `1` in `λ`, when `Γ = λ Γ₁` and `Γ̇ = Γ̇₀ + λ Γ̇₁`. -/
private theorem pairHeadsDot_affine_fbk (lam : ℝ) (Γ₁ : H → T → T → Matrix d d ℝ)
    (C : H → Matrix d d ℝ) (D₀ D₁ : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (π : H → Matrix T T ℝ) (nd n : Matrix T d ℝ) :
    pairHeadsDot (fun i t s => lam • Γ₁ i t s) C (fun i t s => D₀ i t s + lam • D₁ i t s) Cd π nd n
      = pairHeadsDot (fun _ _ _ => 0) C D₀ Cd π nd n
        + lam • ∑ i, weightDot (π i) (pairScoreDot Γ₁ D₁ nd n i) * n * C i := by
  unfold pairHeadsDot
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pairScoreDot (fun i t s => lam • Γ₁ i t s) (fun i t s => D₀ i t s + lam • D₁ i t s)
        nd n i
      = pairScoreDot (fun _ _ _ => 0) D₀ nd n i + lam • pairScoreDot Γ₁ D₁ nd n i := by
    ext t s
    show (nd t ᵥ* (lam • Γ₁ i t s)) ⬝ᵥ n s + (n t ᵥ* (lam • Γ₁ i t s)) ⬝ᵥ nd s
        + (n t ᵥ* (D₀ i t s + lam • D₁ i t s)) ⬝ᵥ n s
      = ((nd t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ nd s
          + (n t ᵥ* D₀ i t s) ⬝ᵥ n s)
        + lam * ((nd t ᵥ* Γ₁ i t s) ⬝ᵥ n s + (n t ᵥ* Γ₁ i t s) ⬝ᵥ nd s + (n t ᵥ* D₁ i t s) ⬝ᵥ n s)
    simp only [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_zero, add_dotProduct,
      smul_dotProduct, zero_dotProduct, smul_eq_mul]
    ring
  rw [h, weightDot_add_fbk, weightDot_smul_fbk]
  simp only [Matrix.add_mul, Matrix.smul_mul]
  abel

variable {dh : Type} [Fintype dh]

/-! The matrix `Γ(t, s)` is linear in the queries and in the keys. -/

omit [Fintype T] [Fintype d] [DecidableEq d] in
private theorem kernelProd_add_left_fbk (K : T → T → Matrix dh dh ℝ) (X X' Y : Matrix d dh ℝ)
    (t s : T) : kernelProd K (X + X') Y t s = kernelProd K X Y t s + kernelProd K X' Y t s := by
  simp only [kernelProd, Matrix.add_mul, smul_add]

omit [Fintype T] [Fintype d] [DecidableEq d] in
private theorem kernelProd_add_right_fbk (K : T → T → Matrix dh dh ℝ) (X Y Y' : Matrix d dh ℝ)
    (t s : T) : kernelProd K X (Y + Y') t s = kernelProd K X Y t s + kernelProd K X Y' t s := by
  simp only [kernelProd, Matrix.transpose_add, Matrix.mul_add, smul_add]

omit [Fintype T] [Fintype d] [DecidableEq d] in
private theorem kernelProd_smul_left_fbk (K : T → T → Matrix dh dh ℝ) (c : ℝ) (X Y : Matrix d dh ℝ)
    (t s : T) : kernelProd K (c • X) Y t s = c • kernelProd K X Y t s := by
  unfold kernelProd
  rw [Matrix.smul_mul, Matrix.smul_mul, smul_comm]

omit [Fintype T] [Fintype d] [DecidableEq d] in
private theorem kernelProd_smul_right_fbk (K : T → T → Matrix dh dh ℝ) (c : ℝ)
    (X Y : Matrix d dh ℝ) (t s : T) :
    kernelProd K X (c • Y) t s = c • kernelProd K X Y t s := by
  unfold kernelProd
  rw [Matrix.transpose_smul, Matrix.mul_smul, smul_comm]

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees]

/-- Helper: the directions of `(n, R, V)`, with the columns of the read and the rows of the write
named by heads and coordinates. -/
private abbrev Dir_fbk (T d : Type*) (H dh : Type) :=
  Matrix T d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ

omit [DecidableEq d] in
/-- Helper: `dotAttentionPos` with `Γ = λ Γ₁` and `Γ̇ = Γ̇₀ + λ Γ̇₁`. -/
private theorem dotAttentionPos_eq_fbk (K : T → T → Matrix dh dh ℝ) (Q Km VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Dir_fbk T d H dh) :
    dotAttentionPos sees K Q Km VV OO lam p q
      = pairHeadsDot (fun i t s => lam • kernelProd K (Q i) (Km i) t s) (fun i => VV i * OO i)
        (fun i t s => kernelProd K (headPart Sum.inl q.2.1 i) (Km i) t s
          + lam • kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) q.2.1 i) t s)
        (fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
        (offWeights sees p.2) q.1 p.1 := by
  unfold dotAttentionPos
  congr 1
  · funext i t s
    exact kernelProd_smul_left_fbk K lam _ _ t s
  · funext i t s
    rw [kernelProd_smul_left_fbk K lam]

/-- Helper: `dotAttentionPos` as a linear map of the direction. -/
private noncomputable def dotLin_fbk (K : T → T → Matrix dh dh ℝ) (Q Km VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    Dir_fbk T d H dh →ₗ[ℝ] Matrix T d ℝ where
  toFun q := dotAttentionPos sees K Q Km VV OO lam p q
  map_add' q q' := by
    unfold dotAttentionPos
    refine Eq.trans ?_ (pairHeadsDot_add_fbk _ _ _ _ _ _ _ _ _ _)
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i, headPart f (q + q').2.1 i
        = headPart f q.2.1 i + headPart f q'.2.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (q + q').2.2 i = headOutPart q.2.2 i + headOutPart q'.2.2 i :=
      fun _ => rfl
    congr 1
    · funext i t s
      rw [h1, h1, kernelProd_add_left_fbk, kernelProd_add_right_fbk]
      abel
    · funext i
      rw [h1, h2, Matrix.add_mul, Matrix.mul_add]
      abel
  map_smul' c q := by
    unfold dotAttentionPos
    refine Eq.trans ?_ (pairHeadsDot_smul_fbk c _ _ _ _ _ _ _)
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i, headPart f (c • q).2.1 i
        = c • headPart f q.2.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (c • q).2.2 i = c • headOutPart q.2.2 i := fun _ => rfl
    congr 1
    · funext i t s
      rw [h1, h1, kernelProd_smul_left_fbk K c, kernelProd_smul_right_fbk K c, smul_add]
    · funext i
      rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_add]

omit [DecidableEq d] in
/-- Helper: `dotAttentionPos` is a polynomial of degree at most `1` in `λ`. -/
private theorem dotAttentionPos_affine_fbk (K : T → T → Matrix dh dh ℝ)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) (q : Dir_fbk T d H dh) :
    dotAttentionPos sees K Q Km VV OO 0 p q + lam • (dotAttentionPos sees K Q Km VV OO 1 p q
      - dotAttentionPos sees K Q Km VV OO 0 p q) = dotAttentionPos sees K Q Km VV OO lam p q := by
  simp only [dotAttentionPos_eq_fbk, pairHeadsDot_affine_fbk]
  simp only [zero_smul, one_smul, add_zero, add_sub_cancel_left]
end Dot

/-! ### Analytic functions with values in matrices -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- An entry of an analytic matrix-valued function is analytic. -/
private theorem anEntry_fbk {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : AnalyticAt ℝ M p) (i : m) (j : n) : AnalyticAt ℝ (fun q => M q i j) p :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

/-- A matrix-valued function with analytic entries is analytic. -/
private theorem anMk_fbk {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun q => M q i j) p) : AnalyticAt ℝ M p :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j

private theorem anConst_fbk {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    AnalyticAt ℝ (fun _ : P => M) p := analyticAt_const

private theorem anMul_fbk {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {M : P → Matrix m n ℝ} {N : P → Matrix n o ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q * N q) p :=
  anMk_fbk fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (anEntry_fbk hM i k).fun_mul (anEntry_fbk hN k j)

private theorem anTranspose_fbk {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => (M q)ᵀ) p :=
  anMk_fbk fun i j => anEntry_fbk hM j i

private theorem anAdd_fbk {m n : Type*} [Fintype m] [Fintype n] {M N : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q + N q) p :=
  anMk_fbk fun i j => (anEntry_fbk hM i j).fun_add (anEntry_fbk hN i j)

private theorem anSmul_fbk {m n : Type*} [Fintype m] [Fintype n] {c : P → ℝ} {M : P → Matrix m n ℝ}
    (hc : AnalyticAt ℝ c p) (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => c q • M q) p :=
  anMk_fbk fun i j => hc.fun_mul (anEntry_fbk hM i j)

private theorem anSum_fbk {H m n : Type*} [Fintype H] [Fintype m] [Fintype n]
    {M : H → P → Matrix m n ℝ} (hM : ∀ i, AnalyticAt ℝ (M i) p) :
    AnalyticAt ℝ (fun q => ∑ i, M i q) p :=
  anMk_fbk fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => anEntry_fbk (hM k) i j

private theorem anWeightDot_fbk {M N : P → Matrix T T ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => weightDot (M q) (N q)) p :=
  anMk_fbk fun t s => (anEntry_fbk hM t s).fun_mul ((anEntry_fbk hN t s).fun_sub
    (Finset.analyticAt_fun_sum _ fun r _ => (anEntry_fbk hM t r).fun_mul (anEntry_fbk hN t r)))

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

/-- Helper: `offWeights` is analytic (affine) in `y`. -/
private theorem anOffWeights_fbk {y : P → H → OffDiag sees → ℝ} (hy : AnalyticAt ℝ y p) (i : H) :
    AnalyticAt ℝ (fun q => offWeights sees (y q) i) p := by
  have h1 : ∀ r, AnalyticAt ℝ (fun q => y q i r) p := fun r =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hy i) r
  refine anMk_fbk fun t s => ?_
  simp only [offWeights, Matrix.of_apply]
  by_cases h : t ≠ s ∧ sees t s
  · simp only [dite_eq_left h]
    exact h1 _
  · simp only [dite_eq_right h]
    by_cases h' : t = s
    · simp only [ite_eq_left h']
      refine analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun r _ => ?_)
      by_cases h2 : r.1.1 = t
      · simp only [ite_eq_left h2]
        exact h1 r
      · simp only [ite_eq_right h2]
        exact analyticAt_const
    · simp only [ite_eq_right h']
      exact analyticAt_const

omit [DecidableEq d] in
/-- Helper: the output with free weights is analytic. -/
private theorem analyticOnNhd_out_fbk (C : H → Matrix d d ℝ) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      headsOut C (offWeights sees x.2) x.1) Set.univ := fun _ _ =>
  anSum_fbk fun i => anMul_fbk (anMul_fbk (anOffWeights_fbk analyticAt_snd i) analyticAt_fst)
    (anConst_fbk _)

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: `n_t G m_s^⊤` is the entry `(t, s)` of `n G m^⊤`. -/
private theorem bil_eq_fbk (n m : Matrix T d ℝ) (G : Matrix d d ℝ) (t s : T) :
    (n t ᵥ* G) ⬝ᵥ m s = (n * G * mᵀ) t s := rfl

omit [DecidableEq T] [DecidableEq d] in
private theorem anBil_fbk {n m : P → Matrix T d ℝ} {G : P → Matrix d d ℝ} (hn : AnalyticAt ℝ n p)
    (hG : AnalyticAt ℝ G p) (hm : AnalyticAt ℝ m p) (t s : T) :
    AnalyticAt ℝ (fun q => (n q t ᵥ* G q) ⬝ᵥ m q s) p :=
  anEntry_fbk (anMul_fbk (anMul_fbk hn hG) (anTranspose_fbk hm)) t s

omit [DecidableEq d] in
/-- Helper: `ẇ` with free weights is analytic in the hidden state and the weights. -/
private theorem analyticOnNhd_dotAttentionPos_fbk {dh : Type} [Fintype dh]
    (K : T → T → Matrix dh dh ℝ) (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (q : Dir_fbk T d H dh) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      dotAttentionPos sees K Q Km VV OO lam x q) Set.univ := fun x _ => by
  have hn : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.1) x :=
    analyticAt_fst
  have hw := fun i => anOffWeights_fbk (sees := sees) (H := H)
    (y := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.2) (p := x) analyticAt_snd i
  -- the scores move along a quadratic polynomial in the hidden state
  have hs : ∀ (Γ Γd : H → T → T → Matrix d d ℝ) (i : H),
      AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        pairScoreDot Γ Γd q.1 x.1 i) x := fun Γ Γd i => anMk_fbk fun t s =>
    ((anBil_fbk (anConst_fbk q.1) (anConst_fbk (Γ i t s)) hn t s).fun_add
      (anBil_fbk hn (anConst_fbk (Γ i t s)) (anConst_fbk q.1) t s)).fun_add
      (anBil_fbk hn (anConst_fbk (Γd i t s)) hn t s)
  exact anSum_fbk fun i => anAdd_fbk (anAdd_fbk
    (anMul_fbk (anMul_fbk (anWeightDot_fbk (hw i) (hs _ _ i)) hn) (anConst_fbk _))
    (anMul_fbk (anMul_fbk (hw i) (anConst_fbk _)) (anConst_fbk _)))
    (anMul_fbk (anMul_fbk (hw i) hn) (anConst_fbk _))

end Analytic

/-! ### The block and its derivative -/

section Block

variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh] {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- Helper: the read and the write of the block, with their columns and rows named by heads and
coordinates; the first factor is left as it is. -/
private noncomputable def dirEquiv_fbk (M : Type*) [AddCommGroup M] [Module ℝ M]
    (hb : IsAttentionPosBlock A k sees H dh K b) :
    (M × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) ≃ₗ[ℝ]
      (M × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) :=
  (LinearEquiv.refl ℝ M).prodCongr ((Matrix.reindexLinearEquiv ℝ ℝ (Equiv.refl d) hb.er).prodCongr
    (Matrix.reindexLinearEquiv ℝ ℝ hb.ew (Equiv.refl d)))

/-- Helper: an attention block with a kernel and a bias as a function of the hidden state, the read
and the write. -/
private noncomputable def attnMap_fbk (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (q : Dir_fbk T d H dh) : Matrix T d ℝ :=
  attentionPosBlock sees K b (headPart Sum.inl q.2.1) (headPart (Sum.inr ∘ Sum.inl) q.2.1)
    (headPart (Sum.inr ∘ Sum.inr) q.2.1) (headOutPart q.2.2) q.1

omit [DecidableEq d] in
/-- Helper: the block of `A` is the attention block of its heads. -/
private theorem block_eq_fbk (hb : IsAttentionPosBlock A k sees H dh K b)
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    A.f k (q.1 * q.2.1) * q.2.2 = attnMap_fbk sees K b (dirEquiv_fbk (Matrix T d ℝ) hb q) := by
  have h1 := f_attentionPos_mul (T := T) (d := d) (L := 1) sees
    (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H) (fun _ => dh) (fun _ => K) (fun _ => b) 0 q.1
    (q.2.1.submatrix id hb.er.symm) (q.2.2.submatrix hb.ew.symm id)
  refine Eq.trans ?_ h1
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp hb.ew]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hb.f_eq]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq d] in
/-- Helper: the attention block, written with `pairWeights`. -/
private theorem attnMap_eq_fbk (q : Dir_fbk T d H dh) : attnMap_fbk sees K b q
    = headsOut (fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * headOutPart q.2.2 i)
      (pairWeights sees (fun i => kernelProd K (headPart Sum.inl q.2.1 i)
        (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) b q.1) q.1 :=
  attentionPosBlock_eq_headsOut sees K b _ _ _ _ q.1

omit [DecidableEq d] in
/-- Helper: an attention block is analytic in the hidden state, the read and the write. -/
private theorem analyticAt_attnMap_fbk (q : Dir_fbk T d H dh) :
    AnalyticAt ℝ (attnMap_fbk sees K b : Dir_fbk T d H dh → Matrix T d ℝ) q := by
  have hn : AnalyticAt ℝ (fun q : Dir_fbk T d H dh => q.1) q := analyticAt_fst
  have hR : AnalyticAt ℝ (fun q : Dir_fbk T d H dh => q.2.1) q :=
    analyticAt_fst.comp analyticAt_snd
  have hW : AnalyticAt ℝ (fun q : Dir_fbk T d H dh => q.2.2) q :=
    analyticAt_snd.comp analyticAt_snd
  have hp : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i,
      AnalyticAt ℝ (fun q : Dir_fbk T d H dh => headPart f q.2.1 i) q := fun f i =>
    anMk_fbk fun a m => anEntry_fbk hR a (i, f m)
  have ho : ∀ i, AnalyticAt ℝ (fun q : Dir_fbk T d H dh => headOutPart q.2.2 i) q := fun i =>
    anMk_fbk fun m a => anEntry_fbk hW (i, m) a
  -- the scores: a polynomial and the constant bias
  have hs : ∀ i, AnalyticAt ℝ (fun q : Dir_fbk T d H dh =>
      pairScores (kernelProd K (headPart Sum.inl q.2.1 i)
        (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) (b i) q.1) q := fun i => anMk_fbk fun t s =>
    (anBil_fbk hn (anSmul_fbk analyticAt_const (anMul_fbk (anMul_fbk (hp _ i)
      (anConst_fbk (K t s))) (anTranspose_fbk (hp _ i)))) hn t s).fun_add analyticAt_const
  have hw : ∀ i, AnalyticAt ℝ (fun q : Dir_fbk T d H dh => attnWeights sees
      (pairScores (kernelProd K (headPart Sum.inl q.2.1 i)
        (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) (b i) q.1)) q := fun i => by
    have h := (analyticOnNhd_attnWeights (T := T) sees _ (Set.mem_univ _)).comp (hs i)
    exact h
  have e : (attnMap_fbk sees K b : Dir_fbk T d H dh → Matrix T d ℝ) = _ :=
    funext fun q => attnMap_eq_fbk q
  rw [e]
  exact anSum_fbk fun i => anMul_fbk (anMul_fbk (hw i) hn) (anMul_fbk (hp _ i) (ho i))

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_fbk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_fbk {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the transpose of a curve of matrices. -/
private theorem hasDerivAt_transpose_fbk {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {τ : ℝ} (hA : HasDerivAt A A' τ) :
    HasDerivAt (fun s => (A s)ᵀ) A'ᵀ τ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA j) i

omit [Fintype d] [DecidableEq d] in
/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights_fbk {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
    (hZ : HasDerivAt Z Z' τ) :
    HasDerivAt (fun s => attnWeights sees (Z s)) (weightDot (attnWeights sees (Z τ)) Z') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  by_cases hts : sees t s
  swap
  · have h0 : ∀ y : Matrix T T ℝ, attnWeights sees y t s = 0 := fun y => by
      simp [attnWeights, hts]
    show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
      (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
    simp only [h0, zero_mul]
    exact hasDerivAt_const _ _
  -- numerator and denominator
  have hentry : ∀ r, HasDerivAt (fun σ => Z σ t r) (Z' t r) τ := fun r =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hZ t) r
  have hterm : ∀ r, HasDerivAt (fun σ => if sees t r then Real.exp (Z σ t r) else 0)
      (if sees t r then Real.exp (Z τ t r) * Z' t r else 0) τ := by
    intro r
    by_cases hr : sees t r
    · simp only [hr, ite_true]
      exact (hentry r).exp
    · simp only [hr, ite_false]
      exact hasDerivAt_const _ _
  have hS := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => hterm r
  have hpos : 0 < ∑ r, if sees t r then Real.exp (Z τ t r) else 0 :=
    Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
      ⟨s, Finset.mem_univ s, by rw [ite_eq_left hts]; positivity⟩
  have hq := (hentry s).exp.div hS hpos.ne'
  have hfun : (fun σ => attnWeights sees (Z σ) t s)
      = fun σ => Real.exp (Z σ t s) / ∑ r, if sees t r then Real.exp (Z σ t r) else 0 := by
    funext σ
    simp [attnWeights, hts]
  show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
    (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
  rw [hfun]
  refine hq.congr_deriv ?_
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ r, if sees t r then Real.exp (Z τ t r) else 0 := ⟨_, rfl⟩
  have hsum : ∑ r, attnWeights sees (Z τ) t r * Z' t r
      = (∑ r, if sees t r then Real.exp (Z τ t r) * Z' t r else 0) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : sees t r
    · simp only [attnWeights, Matrix.of_apply, hr, ite_true, ← hD]
      ring
    · simp [attnWeights, hr]
  have hP : attnWeights sees (Z τ) t s = Real.exp (Z τ t s) / D := by
    simp only [attnWeights, Matrix.of_apply, hts, ite_true, ← hD]
  rw [hsum, hP, ← hD]
  have hD0 : D ≠ 0 := by rw [hD]; exact hpos.ne'
  field_simp

omit [DecidableEq d] [Fintype H] in
/-- Helper: **the derivative of the scores** along curves of `n` and `Γ_i(t, s)`; the bias is
constant. -/
private theorem hasDerivAt_pairScores_fbk {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {Γd : H → T → T → Matrix d d ℝ} {τ : ℝ}
    (hn : HasDerivAt n nd τ) (hΓ : ∀ i t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ) (i : H) :
    HasDerivAt (fun σ => pairScores (Γ σ i) (b i) (n σ)) (pairScoreDot (Γ τ) Γd nd (n τ) i) τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  have h := (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_matMul_fbk
    (hasDerivAt_matMul_fbk hn (hΓ i t s)) (hasDerivAt_transpose_fbk hn)) t) s).add_const (b i t s)
  refine HasDerivAt.congr_deriv h ?_
  show ((nd * Γ τ i t s + n τ * Γd i t s) * (n τ)ᵀ + n τ * Γ τ i t s * ndᵀ) t s
    = (nd * Γ τ i t s * (n τ)ᵀ) t s + (n τ * Γ τ i t s * ndᵀ) t s
      + (n τ * Γd i t s * (n τ)ᵀ) t s
  rw [Matrix.add_mul, Matrix.add_apply, Matrix.add_apply]
  ring

omit [DecidableEq d] in
/-- Helper: **the derivative of the output of the heads** along curves of `n`, `Γ_i(t, s)` and `C_i`
is `pairHeadsDot`. -/
private theorem hasDerivAt_headsOut_fbk {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {C : ℝ → H → Matrix d d ℝ}
    {Γd : H → T → T → Matrix d d ℝ} {Cd : H → Matrix d d ℝ} {τ : ℝ} (hn : HasDerivAt n nd τ)
    (hΓ : ∀ i t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ)
    (hC : ∀ i, HasDerivAt (fun s => C s i) (Cd i) τ) :
    HasDerivAt (fun s => headsOut (C s) (pairWeights sees (Γ s) b (n s)) (n s))
      (pairHeadsDot (Γ τ) (C τ) Γd Cd (pairWeights sees (Γ τ) b (n τ)) nd (n τ)) τ := by
  unfold headsOut pairHeadsDot
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hP := hasDerivAt_attnWeights_fbk (sees := sees) (hasDerivAt_pairScores_fbk (b := b) hn hΓ i)
  have h := hasDerivAt_matMul_fbk (hasDerivAt_matMul_fbk hP hn) (hC i)
  refine h.congr_deriv ?_
  rw [Matrix.add_mul]
  rfl

omit [DecidableEq d] in
/-- Helper: **the derivative of an attention block** in the hidden state, the read and the write,
for the queries `λ Q_i`, the keys `Km_i`, the values `VV_i` and the outputs `OO_i`, written with its
attention weights. -/
private theorem fderiv_attnMap_fbk [DecidableEq T] (Q Km VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (q₀ q : Dir_fbk T d H dh)
    (hQ : headPart Sum.inl q₀.2.1 = fun i => lam • Q i)
    (hK : headPart (Sum.inr ∘ Sum.inl) q₀.2.1 = Km)
    (hV : headPart (Sum.inr ∘ Sum.inr) q₀.2.1 = VV) (hO : headOutPart q₀.2.2 = OO)
    (y : H → OffDiag sees → ℝ) (hy : offWeights sees y
      = pairWeights sees (fun i => kernelProd K (lam • Q i) (Km i)) b q₀.1) :
    fderiv ℝ (attnMap_fbk sees K b : Dir_fbk T d H dh → Matrix T d ℝ) q₀ q
      = dotAttentionPos sees K Q Km VV OO lam (q₀.1, y) q := by
  have h1 : HasDerivAt (fun τ : ℝ => attnMap_fbk sees K b (q₀ + τ • q))
      (fderiv ℝ (attnMap_fbk sees K b : Dir_fbk T d H dh → Matrix T d ℝ) q₀ q) 0 :=
    (analyticAt_attnMap_fbk q₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line_fbk q₀ q) (by simp only [zero_smul, add_zero])
  have h2 := hasDerivAt_headsOut_fbk (sees := sees) (b := b) (τ := 0)
    (n := fun τ : ℝ => q₀.1 + τ • q.1) (hasDerivAt_line_fbk q₀.1 q.1)
    (Γ := fun τ i => kernelProd K (lam • Q i + τ • headPart Sum.inl q.2.1 i)
          (Km i + τ • headPart (Sum.inr ∘ Sum.inl) q.2.1 i))
    (C := fun τ i => (VV i + τ • headPart (Sum.inr ∘ Sum.inr) q.2.1 i)
          * (OO i + τ • headOutPart q.2.2 i))
    (Γd := fun i t s => kernelProd K (headPart Sum.inl q.2.1 i) (Km i) t s
        + kernelProd K (lam • Q i) (headPart (Sum.inr ∘ Sum.inl) q.2.1 i) t s)
    (Cd := fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
    (fun i t s => by
      have := (hasDerivAt_matMul_fbk (hasDerivAt_matMul_fbk (hasDerivAt_line_fbk (lam • Q i)
        (headPart Sum.inl q.2.1 i)) (hasDerivAt_const (0 : ℝ) (K t s)))
        (hasDerivAt_transpose_fbk (hasDerivAt_line_fbk (Km i)
          (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)))).const_smul ((Real.sqrt (Fintype.card dh))⁻¹)
      simp only [zero_smul, add_zero, Matrix.mul_zero, smul_add] at this
      exact this)
    (fun i => by
      have := hasDerivAt_matMul_fbk (hasDerivAt_line_fbk (VV i)
        (headPart (Sum.inr ∘ Sum.inr) q.2.1 i)) (hasDerivAt_line_fbk (OO i)
        (headOutPart q.2.2 i))
      simp only [zero_smul, add_zero] at this
      exact this)
  simp only [zero_smul, add_zero] at h2
  rw [← hy] at h2
  -- the two curves agree
  have hfun : (fun τ : ℝ => attnMap_fbk sees K b (q₀ + τ • q))
      = fun τ : ℝ => headsOut (fun i => (VV i + τ • headPart (Sum.inr ∘ Sum.inr) q.2.1 i)
          * (OO i + τ • headOutPart q.2.2 i))
        (pairWeights sees (fun i => kernelProd K (lam • Q i + τ • headPart Sum.inl q.2.1 i)
          (Km i + τ • headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) b (q₀.1 + τ • q.1))
        (q₀.1 + τ • q.1) := by
    funext τ
    have e : ∀ i, lam • Q i = headPart Sum.inl q₀.2.1 i := fun i => (congrFun hQ i).symm
    simp only [e]
    rw [← hK, ← hV, ← hO]
    exact attnMap_eq_fbk (q₀ + τ • q)
  rw [hfun] at h1
  exact h1.unique h2

end Block

/-! ### The data -/

section Data

variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh] {K : T → T → Matrix dh dh ℝ}
  {b : H → T → T → ℝ}

/-- Helper: the read with the queries `λ Q_i`, the keys `Km_i` and the values `VV_i`. -/
private def readOf_fbk (Q Km VV : H → Matrix d dh ℝ) (lam : ℝ) :
    Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ := Matrix.of fun a j =>
  Sum.elim (fun m => (lam • Q j.1) a m) (Sum.elim (fun m => Km j.1 a m) fun m => VV j.1 a m) j.2

/-- Helper: the write with the outputs `OO_i`. -/
private def writeOf_fbk (OO : H → Matrix dh d ℝ) : Matrix (H × dh) d ℝ :=
  Matrix.of fun p b => OO p.1 p.2 b

omit [Fintype d] [DecidableEq d] in
/-- Helper: the read and the write with their own names of the columns and rows. -/
private theorem dirEquiv_readOf_fbk (hb : IsAttentionPosBlock A k sees H dh K b) (n : Matrix T d ℝ)
    (X : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (Y : Matrix (H × dh) d ℝ) :
    dirEquiv_fbk (Matrix T d ℝ) hb (n, X.submatrix id hb.er, Y.submatrix hb.ew id) = (n, X, Y) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext a j
    show X a (hb.er (hb.er.symm j)) = X a j
    rw [Equiv.apply_symm_apply]
  · ext p b
    show Y (hb.ew (hb.ew.symm p)) b = Y p b
    rw [Equiv.apply_symm_apply]

omit [DecidableEq d] in
/-- Helper: the derivative of the block of `A` is that of the attention block of its heads. -/
private theorem fderiv_block_fbk (hb : IsAttentionPosBlock A k sees H dh K b)
    (q₀ q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) q₀ q
      = fderiv ℝ (attnMap_fbk sees K b : Dir_fbk T d H dh → Matrix T d ℝ)
          (dirEquiv_fbk (Matrix T d ℝ) hb q₀) (dirEquiv_fbk (Matrix T d ℝ) hb q) := by
  have hf : (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
      A.f k (q.1 * q.2.1) * q.2.2)
      = fun q => attnMap_fbk sees K b (dirEquiv_fbk (Matrix T d ℝ) hb q) :=
    funext fun q => block_eq_fbk hb q
  rw [hf]
  have hE := (LinearMap.toContinuousLinearMap
    (dirEquiv_fbk (Matrix T d ℝ) hb).toLinearMap).hasFDerivAt (x := q₀)
  have hc := HasFDerivAt.comp q₀ (analyticAt_attnMap_fbk (sees := sees) (K := K) (b := b)
    (dirEquiv_fbk (Matrix T d ℝ) hb q₀)).differentiableAt.hasFDerivAt hE
  exact DFunLike.congr_fun hc.fderiv q

variable [DecidableEq T]

/-- Helper: the coefficients of `λ^0` and `λ^1` in the derivative of the output. -/
private noncomputable def dotCoeff_fbk (hb : IsAttentionPosBlock A k sees H dh K b)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (a : ℤ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap
    ((if a = 0 then dotLin_fbk K Q Km VV OO 0 p
        else dotLin_fbk K Q Km VV OO 1 p - dotLin_fbk K Q Km VV OO 0 p)
      ∘ₗ (dirEquiv_fbk (Matrix T d ℝ) hb).toLinearMap)

omit [DecidableEq d] in
/-- Helper: the derivative of the output for `λ` is the sum of its two coefficients. -/
private theorem sum_dotCoeff_fbk (hb : IsAttentionPosBlock A k sees H dh K b)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • dotCoeff_fbk hb Q Km VV OO a p) q
      = dotAttentionPos sees K Q Km VV OO lam p (dirEquiv_fbk (Matrix T d ℝ) hb q) := by
  rw [Finset.sum_pair (by decide), zpow_zero, zpow_one, one_smul]
  exact dotAttentionPos_affine_fbk K Q Km VV OO lam p _

omit [DecidableEq d] in
/-- Helper: the coefficients are analytic in the hidden state and the free weights. -/
private theorem analyticOnNhd_dotCoeff_fbk (hb : IsAttentionPosBlock A k sees H dh K b)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (a : ℤ)
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    AnalyticOnNhd ℝ (fun p => dotCoeff_fbk hb Q Km VV OO a p q) Set.univ := by
  have h := fun lam => analyticOnNhd_dotAttentionPos_fbk (sees := sees) K Q Km VV OO lam
    (dirEquiv_fbk (Matrix T d ℝ) hb q)
  by_cases ha : a = 0
  · subst ha
    exact h 0
  · have e : (fun p => dotCoeff_fbk hb Q Km VV OO a p q)
        = fun p => dotAttentionPos sees K Q Km VV OO 1 p (dirEquiv_fbk (Matrix T d ℝ) hb q)
          - dotAttentionPos sees K Q Km VV OO 0 p (dirEquiv_fbk (Matrix T d ℝ) hb q) := by
      funext p
      unfold dotCoeff_fbk
      rw [ite_eq_right ha]
      rfl
    rw [e]
    exact (h 1).sub (h 0)

omit [DecidableEq d] [Fintype H] in
/-- Helper: the attention weights of the block with the queries `λ Q_i` at `n` are `offWeights` of
the free family. -/
private theorem offWeights_family_fbk (hrefl : ∀ t, sees t t) (K : T → T → Matrix dh dh ℝ)
    (b : H → T → T → ℝ) (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (n : Matrix T d ℝ) :
    offWeights sees (fun i p => pairWeights sees
        (fun i t s => lam • kernelProd K (Q i) (Km i) t s) b n i p.1.1 p.1.2)
      = pairWeights sees (fun i => kernelProd K (lam • Q i) (Km i)) b n := by
  refine (attnWeights_eq_fbk hrefl fun i =>
    pairScores (fun t s => lam • kernelProd K (Q i) (Km i) t s) (b i) n).trans ?_
  funext i
  have h : (fun t s => lam • kernelProd K (Q i) (Km i) t s) = kernelProd K (lam • Q i) (Km i) :=
    funext fun t => funext fun s => (kernelProd_smul_left_fbk K lam (Q i) (Km i) t s).symm
  rw [h]
  rfl

omit [DecidableEq d] in
/-- Helper: the output of the block, written with the free family. -/
private theorem block_family_fbk (hb : IsAttentionPosBlock A k sees H dh K b)
    (hrefl : ∀ t, sees t t) (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) :
    A.f k (n * (readOf_fbk Q Km VV lam).submatrix id hb.er) * (writeOf_fbk OO).submatrix hb.ew id
      = headsOut (fun i => VV i * OO i) (offWeights sees fun i p => pairWeights sees
        (fun i t s => lam • kernelProd K (Q i) (Km i) t s) b n i p.1.1 p.1.2) n := by
  refine (block_eq_fbk hb (n, (readOf_fbk Q Km VV lam).submatrix id hb.er,
    (writeOf_fbk OO).submatrix hb.ew id)).trans ?_
  rw [dirEquiv_readOf_fbk, offWeights_family_fbk hrefl, attnMap_eq_fbk]
  rfl

omit [DecidableEq d] in
/-- Helper: the derivative of the block, written with the free family. -/
private theorem fderiv_family_fbk (hb : IsAttentionPosBlock A k sees H dh K b)
    (hrefl : ∀ t, sees t t) (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) :
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) (n, (readOf_fbk Q Km VV lam).submatrix id hb.er,
          (writeOf_fbk OO).submatrix hb.ew id)
      = ∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • dotCoeff_fbk hb Q Km VV OO a
        (n, fun i p => pairWeights sees
          (fun i t s => lam • kernelProd K (Q i) (Km i) t s) b n i p.1.1 p.1.2) := by
  refine ContinuousLinearMap.ext fun q => ?_
  refine (fderiv_block_fbk hb _ q).trans
    (Eq.trans ?_ (sum_dotCoeff_fbk hb Q Km VV OO lam _ q).symm)
  rw [dirEquiv_readOf_fbk]
  exact fderiv_attnMap_fbk Q Km VV OO lam (n, readOf_fbk Q Km VV lam, writeOf_fbk OO) _
    rfl rfl rfl rfl _ (offWeights_family_fbk hrefl K b Q Km lam n)

end Data

end Helpers

section Values

variable {d H dh : Type*} [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H] [Fintype dh]
  [DecidableEq dh]

/-- The value matrix of head `i`: the block of coordinates of `ℝ^d` that belongs to it. -/
def blockVal (e : d ≃ H × dh) (i : H) : Matrix d dh ℝ :=
  Matrix.of fun k j => if e k = (i, j) then 1 else 0

theorem blockVal_mul_transpose (e : d ≃ H × dh) (i : H) :
    blockVal e i * (blockVal e i)ᵀ = blockProj e i := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [blockVal, blockProj, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Prod.ext_iff]
  -- only the coordinate `j = (e a).2` can contribute
  rw [Finset.sum_eq_single (e a).2]
  · by_cases h : a = b
    · subst h
      by_cases h1 : (e a).1 = i <;> simp [h1]
    · by_cases h1 : (e a).1 = i
      · have h2 : ¬((e b).1 = i ∧ (e b).2 = (e a).2) := fun h2 =>
          h (e.injective (Prod.ext (h1.trans h2.1.symm) h2.2.symm))
        simp [h, h2]
      · simp [h, h1]
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem sum_blockProj (e : d ≃ H × dh) : ∑ i, blockProj e i = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst h
    simp [blockProj]
  · simp [blockProj, h]

theorem blockProj_mul_blockProj (e : d ≃ H × dh) (i i' : H) :
    blockProj e i * blockProj e i' = if i = i' then blockProj e i else 0 := by
  unfold blockProj
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : i = i'
  · subst h
    rw [ite_eq_left rfl]
    refine congrArg _ (funext fun a => ?_)
    split_ifs <;> simp
  · rw [ite_eq_right h, ← Matrix.diagonal_zero]
    refine congrArg _ (funext fun a => ?_)
    by_cases h1 : (e a).1 = i
    · have h2 : (e a).1 ≠ i' := fun h2 => h (h1.symm.trans h2)
      simp [h2]
    · simp [h1]

theorem blockProj_ne_zero [Nonempty dh] (e : d ≃ H × dh) (i : H) : blockProj e i ≠ 0 := by
  intro h
  obtain ⟨j⟩ := ‹Nonempty dh›
  -- the diagonal entry at the coordinate `(i, j)` is `1`
  have h1 := congrFun (congrFun h (e.symm (i, j))) (e.symm (i, j))
  simp [blockProj] at h1

end Values

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The read of the block with the queries `λ Q_i`, the keys `Km_i` and the values `blockVal e i`.
-/
def firstRead (hb : IsAttentionPosBlock A k sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh
ℝ) (lam : ℝ) : Matrix d (A.r k) ℝ := (Matrix.of fun a j => Sum.elim (fun m => lam * Q j.1 a m)
(Sum.elim (fun m => Km j.1 a m) fun m => blockVal e j.1 a m) j.2 : Matrix d (H × (dh ⊕ (dh ⊕ dh)))
ℝ).submatrix id hb.er

/-- The write of the block with the outputs `(blockVal e i)ᵀ`. -/
def firstWrite (hb : IsAttentionPosBlock A k sees H dh K b) (e : d ≃ H × dh) :
    Matrix (A.w k) d ℝ :=
  (Matrix.of fun p a => blockVal e p.1 a p.2 : Matrix (H × dh) d ℝ).submatrix hb.ew id

/-- The attention weights off the diagonal, for the queries `λ Q_i`, at the rows `n`. -/
noncomputable def firstWeights (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (Q Km : H → Matrix d dh ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) : H → OffDiag sees → ℝ :=
  fun i p => pairWeights sees (fun i t s => lam • kernelProd K (Q i) (Km i) t s) b n i p.1.1 p.1.2

/-- The derivative of the output of the block with the attention weights `p.2`, at the rows `p.1`,
when the rows, the read and the write move along `q`. -/
noncomputable def firstDir (hb : IsAttentionPosBlock A k sees H dh K b) (e : d ≃ H × dh)
    (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) : Matrix T d ℝ :=
  dotAttentionPos sees K Q Km (blockVal e) (fun i => (blockVal e i)ᵀ) lam p
    (q.1, q.2.1.submatrix id hb.er.symm, q.2.2.submatrix hb.ew.symm id)

omit [DecidableEq d] in
/-- The attention weights lie in the ball of radius `2`. -/
theorem firstWeights_mem_ball (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (n : Matrix T d ℝ) :
    firstWeights sees K b Q Km lam n ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 := by
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_) one_lt_two
  obtain ⟨⟨t, s⟩, hts, hs⟩ := p
  -- the weight is one of the terms of a sum of nonnegative terms, divided by the sum
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = pairScores (fun t s => lam • kernelProd K (Q i) (Km i) t s) (b i) n :=
    ⟨_, rfl⟩
  have h0 : ∀ r, 0 ≤ if sees t r then Real.exp (Z t r) else 0 := fun r => by
    split_ifs <;> positivity
  have h1 : (if sees t s then Real.exp (Z t s) else 0)
      ≤ ∑ r, if sees t r then Real.exp (Z t r) else 0 :=
    Finset.single_le_sum (f := fun r => if sees t r then Real.exp (Z t r) else 0)
      (fun r _ => h0 r) (Finset.mem_univ s)
  show ‖attnWeights sees (pairScores (fun t s => lam • kernelProd K (Q i) (Km i) t s) (b i) n)
    t s‖ ≤ 1
  rw [← hZ]
  have e : attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
      / ∑ r, if sees t r then Real.exp (Z t r) else 0 := by
    simp [attnWeights, hs]
  rw [e, Real.norm_of_nonneg (div_nonneg (h0 s) (Finset.sum_nonneg fun r _ => h0 r))]
  exact div_le_one_of_le₀ h1 (Finset.sum_nonneg fun r _ => h0 r)

omit [DecidableEq d] in
/-- The attention weights are analytic in the rows. -/
theorem analyticOnNhd_firstWeights (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (Q Km : H → Matrix d dh ℝ) (lam : ℝ) :
    AnalyticOnNhd ℝ (firstWeights sees K b Q Km lam) Set.univ := by
  intro n _
  have hn : AnalyticAt ℝ (fun n : Matrix T d ℝ => n) n := analyticAt_id
  -- the scores are quadratic in the rows, and the softmax is analytic
  have hs : ∀ i, AnalyticAt ℝ (fun n : Matrix T d ℝ =>
      pairScores (fun t s => lam • kernelProd K (Q i) (Km i) t s) (b i) n) n := fun i =>
    anMk_fbk fun t s => (anBil_fbk hn (anConst_fbk _) hn t s).fun_add analyticAt_const
  have hw : ∀ i, AnalyticAt ℝ (fun n : Matrix T d ℝ => attnWeights sees
      (pairScores (fun t s => lam • kernelProd K (Q i) (Km i) t s) (b i) n)) n := fun i => by
    have h := (analyticOnNhd_attnWeights (T := T) sees _ (Set.mem_univ _)).comp (hs i)
    exact h
  exact analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun p =>
    anEntry_fbk (hw i) p.1.1 p.1.2

omit [DecidableEq d] in
/-- The output of the heads is analytic in the rows and the free weights. -/
theorem analyticOnNhd_headsOut_offWeights (C : H → Matrix d d ℝ) :
    AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      headsOut C (offWeights sees p.2) p.1) Set.univ := by
  exact analyticOnNhd_out_fbk C

/-- **The output of the block,** written with its attention weights. -/
theorem firstBlock_eq (hb : IsAttentionPosBlock A k sees H dh K b) (hrefl : ∀ t, sees t t)
    (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (n : Matrix T d ℝ) :
    A.f k (n * firstRead hb e Q Km lam) * firstWrite hb e
      = headsOut (blockProj e) (offWeights sees (firstWeights sees K b Q Km lam n)) n := by
  refine (block_family_fbk hb hrefl Q Km (blockVal e) (fun i => (blockVal e i)ᵀ) lam n).trans ?_
  simp only [blockVal_mul_transpose]
  rfl

/-- **The derivative of the block,** as a Laurent polynomial in `λ` with coefficients that are
analytic in the rows and in the attention weights as free variables. -/
theorem exists_firstDot (hb : IsAttentionPosBlock A k sees H dh K b) (hrefl : ∀ t, sees t t)
    (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ) :
    ∃ Dt : ℤ → Matrix T d ℝ × (H → OffDiag sees → ℝ) →
        ((Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ),
      (∀ a q, AnalyticOnNhd ℝ (fun p => Dt a p q) Set.univ) ∧
      (∀ lam p q, (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Dt a p) q = firstDir hb e Q Km lam p q) ∧
      ∀ lam n, fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
          A.f k (q.1 * q.2.1) * q.2.2) (n, firstRead hb e Q Km lam, firstWrite hb e)
        = ∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Dt a (n, firstWeights sees K b Q Km lam n) := by
  refine ⟨dotCoeff_fbk hb Q Km (blockVal e) (fun i => (blockVal e i)ᵀ),
    fun a q => analyticOnNhd_dotCoeff_fbk hb Q Km _ _ a q, fun lam p q => ?_, fun lam n => ?_⟩
  · refine (sum_dotCoeff_fbk hb Q Km (blockVal e) (fun i => (blockVal e i)ᵀ) lam p q).trans ?_
    unfold firstDir
    rfl
  · have h := fderiv_family_fbk hb hrefl Q Km (blockVal e) (fun i => (blockVal e i)ᵀ) lam n
    have h1 : (readOf_fbk Q Km (blockVal e) lam).submatrix id hb.er = firstRead hb e Q Km lam := rfl
    have h2 : (writeOf_fbk fun i => (blockVal e i)ᵀ).submatrix hb.ew id = firstWrite hb e := rfl
    rw [h1, h2] at h
    exact h

/-! ### Two kinds of contexts -/

/-- The weights with which token `t` gives the weight `ω i` in head `i` to token `s`, and every
other token attends to itself only. -/
def pairWeight (sees : T → T → Prop) (t s : T) (ω : H → ℝ) : H → OffDiag sees → ℝ :=
  fun i p => if p.1 = (t, s) then ω i else 0

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] [DecidableEq H] in
/-- Helper: a row of a sum of matrices. -/
private theorem sum_row_fbk (f : H → Matrix T d ℝ) (r : T) : (∑ i, f i) r = ∑ i, f i r := by
  funext a
  exact (Matrix.sum_apply r a Finset.univ f).trans (Finset.sum_apply a Finset.univ _).symm

omit [Fintype H] [DecidableEq H] in
/-- Helper: the weights `pairWeight`: a sum over row `r` is `f r`, plus `ω_i (f s - f t)` for
`r = t`. -/
private theorem sum_pairWeight_fbk {t s : T} (hts : t ≠ s) (hs : sees t s) (ω : H → ℝ) (i : H)
    (r : T) (f : T → ℝ) : ∑ q, offWeights sees (pairWeight sees t s ω) i r q * f q
      = f r + if r = t then ω i * (f s - f t) else 0 := by
  -- the sum of the weights off the diagonal in row `r`
  have h1 : (∑ p : OffDiag sees, if p.1.1 = r then pairWeight sees t s ω i p else 0)
      = if r = t then ω i else 0 := by
    rw [Finset.sum_eq_single (⟨(t, s), hts, hs⟩ : OffDiag sees)]
    · simp [pairWeight, eq_comm]
    · intro p _ hp
      have h2 : p.1 ≠ (t, s) := fun h2 => hp (Subtype.ext h2)
      simp [pairWeight, h2]
    · exact fun h => absurd (Finset.mem_univ _) h
  -- the entries of the weights
  have h2 : ∀ q, offWeights sees (pairWeight sees t s ω) i r q
      = (if q = r then 1 else 0)
        + if r = t then ω i * ((if q = s then 1 else 0) - if q = t then 1 else 0) else 0 := by
    intro q
    unfold offWeights
    rw [Matrix.of_apply, h1]
    by_cases hrq : r = q
    · subst hrq
      by_cases hr : r = t
      · subst hr
        simp [hts]
        ring
      · simp [hr]
    · by_cases hr : r = t
      · subst hr
        by_cases hq : q = s
        · subst hq
          simp [hs, hrq, Ne.symm hrq, pairWeight]
        · simp [hrq, Ne.symm hrq, pairWeight, hq]
      · simp [hrq, Ne.symm hrq, pairWeight, hr]
  simp only [h2, add_mul, Finset.sum_add_distrib]
  by_cases hr : r = t
  · simp [hr, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  · simp [hr]

omit [Fintype H] [DecidableEq H] [Fintype d] [DecidableEq d] in
/-- Helper: the rows of `π_i M` for the weights `pairWeight`. -/
private theorem pairWeight_mul_row_fbk {t s : T} (hts : t ≠ s) (hs : sees t s) (ω : H → ℝ) (i : H)
    (M : Matrix T d ℝ) (r : T) : (offWeights sees (pairWeight sees t s ω) i * M) r
      = M r + if r = t then ω i • (M s - M t) else 0 := by
  funext a
  rw [Matrix.mul_apply, sum_pairWeight_fbk hts hs]
  by_cases hr : r = t <;> simp [hr]

/-- The output when token `t` attends to itself and to `s`, and the others to themselves only. -/
theorem headsOut_pair {P : H → Matrix d d ℝ} (hP : ∑ i, P i = 1) {t s : T} (hts : t ≠ s)
    (hs : sees t s) (ω : H → ℝ) (n : Matrix T d ℝ) :
    headsOut P (offWeights sees (pairWeight sees t s ω)) n t
        = n t + ∑ i, ω i • ((n s - n t) ᵥ* P i) ∧
      ∀ t', t' ≠ t → headsOut P (offWeights sees (pairWeight sees t s ω)) n t' = n t' := by
  -- the rows of the output of the heads
  have h1 : ∀ r, headsOut P (offWeights sees (pairWeight sees t s ω)) n r
      = n r + ∑ i, (if r = t then ω i • (n s - n t) else 0) ᵥ* P i := by
    intro r
    unfold headsOut
    rw [sum_row_fbk]
    simp only [Matrix.mul_apply_eq_vecMul (_ * n), pairWeight_mul_row_fbk hts hs, Matrix.add_vecMul]
    rw [Finset.sum_add_distrib, ← Matrix.vecMul_sum, hP, Matrix.vecMul_one]
  refine ⟨?_, fun t' ht' => ?_⟩
  · rw [h1]
    simp only [ite_true, Matrix.smul_vecMul]
  · rw [h1]
    simp only [ite_eq_right ht', Matrix.zero_vecMul, Finset.sum_const_zero, add_zero]

omit [Fintype H] [DecidableEq H] [Fintype d] [DecidableEq d] in
/-- Helper: the change of the weights `pairWeight` moves only row `t`, along
`ω_i (1 - ω_i) (X_{ts} - X_{tt}) (M_s - M_t)`. -/
private theorem weightDot_pairWeight_row_fbk {t s : T} (hts : t ≠ s) (hs : sees t s) (ω : H → ℝ)
    (i : H) (X : Matrix T T ℝ) (M : Matrix T d ℝ) (r : T) :
    (weightDot (offWeights sees (pairWeight sees t s ω) i) X * M) r
      = if r = t then (ω i * (1 - ω i) * (X t s - X t t)) • (M s - M t) else 0 := by
  funext a
  rw [Matrix.mul_apply]
  have h1 : ∀ q, weightDot (offWeights sees (pairWeight sees t s ω) i) X r q * M q a
      = offWeights sees (pairWeight sees t s ω) i r q
        * ((X r q - ∑ q', offWeights sees (pairWeight sees t s ω) i r q' * X r q') * M q a) :=
    fun q => mul_assoc _ _ _
  simp only [h1]
  rw [sum_pairWeight_fbk hts hs ω i r fun q => (X r q
    - ∑ q', offWeights sees (pairWeight sees t s ω) i r q' * X r q') * M q a]
  simp only [sum_pairWeight_fbk hts hs]
  by_cases hr : r = t
  · subst hr
    simp only [ite_true, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · simp [hr]

/-- The derivative of the output when token `t` attends to itself and to `s`, and the others to
themselves only. -/
theorem pairHeadsDot_pair {P : H → Matrix d d ℝ} (hP : ∑ i, P i = 1) (Γ Γd : H → T → T → Matrix d d
ℝ) (Cd : H → Matrix d d ℝ) {t s : T} (hts : t ≠ s) (hs : sees t s) (ω : H → ℝ) (x n : Matrix T d ℝ)
: pairHeadsDot Γ P Γd Cd (offWeights sees (pairWeight sees t s ω)) x n t = x t + n t ᵥ* ∑ i, Cd i +
headsChange P Cd (fun i => Γ i t s) (fun i => Γd i t s) (fun i => Γ i t t) (fun i => Γd i t t) ω (n
t) (n s) (x t) (x s) ∧ ∀ t', t' ≠ t → pairHeadsDot Γ P Γd Cd (offWeights sees (pairWeight sees t s
ω)) x n t' = x t' + n t' ᵥ* ∑ i, Cd i := by
  -- the rows of the derivative, one head after the other
  have h1 : ∀ r, pairHeadsDot Γ P Γd Cd (offWeights sees (pairWeight sees t s ω)) x n r
      = x r + n r ᵥ* ∑ i, Cd i + ∑ i, ((if r = t then
          (ω i * (1 - ω i) * (pairScoreDot Γ Γd x n i t s - pairScoreDot Γ Γd x n i t t))
            • (n s - n t) else 0) ᵥ* P i
        + (if r = t then ω i • (x s - x t) else 0) ᵥ* P i
        + (if r = t then ω i • (n s - n t) else 0) ᵥ* Cd i) := by
    intro r
    have h2 : x r = ∑ i, x r ᵥ* P i := by rw [← Matrix.vecMul_sum, hP, Matrix.vecMul_one]
    conv_rhs => rw [h2, Matrix.vecMul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold pairHeadsDot
    rw [sum_row_fbk]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (weightDot (offWeights sees (pairWeight sees t s ω) i) (pairScoreDot Γ Γd x n i) * n * P i)
        r + (offWeights sees (pairWeight sees t s ω) i * x * P i) r
        + (offWeights sees (pairWeight sees t s ω) i * n * Cd i) r = _
    rw [Matrix.mul_apply_eq_vecMul (_ * n), Matrix.mul_apply_eq_vecMul (_ * x),
      Matrix.mul_apply_eq_vecMul (_ * n), weightDot_pairWeight_row_fbk hts hs,
      pairWeight_mul_row_fbk hts hs, pairWeight_mul_row_fbk hts hs, Matrix.add_vecMul,
      Matrix.add_vecMul]
    abel
  refine ⟨?_, fun t' ht' => ?_⟩
  · rw [h1]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have h3 : pairScoreDot Γ Γd x n i t s - pairScoreDot Γ Γd x n i t t
        = scoreChange (Γ i t s) (Γd i t s) (Γ i t t) (Γd i t t) (n t) (n s) (x t) (x s) := rfl
    simp only [ite_true, h3, Matrix.smul_vecMul, smul_add]
    abel
  · rw [h1]
    simp only [ite_eq_right ht', Matrix.zero_vecMul, add_zero, Finset.sum_const_zero]

omit [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H] in
/-- Helper: weights with row sums `1` do not change a matrix with equal rows. -/
private theorem offWeights_mul_rowsEq_fbk (y : H → OffDiag sees → ℝ) (i : H) (v : d → ℝ) :
    offWeights sees y i * rowsEq T v = rowsEq T v := by
  ext t a
  rw [Matrix.mul_apply]
  show ∑ s, offWeights sees y i t s * v a = v a
  rw [← Finset.sum_mul, offWeights_row_sum_fbk, one_mul]

/-- A context of equal words: the attention weights do not matter. -/
theorem headsOut_rowsEq {P : H → Matrix d d ℝ} (hP : ∑ i, P i = 1) (y : H → OffDiag sees → ℝ)
    (n : d → ℝ) : headsOut P (offWeights sees y) (rowsEq T n) = rowsEq T n := by
  unfold headsOut
  simp only [offWeights_mul_rowsEq_fbk]
  rw [← Matrix.mul_sum, hP, Matrix.mul_one]

omit [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H] in
/-- Helper: the rows of `weightDot` sum to `0`, so the change of the weights does not move a matrix
with equal rows. -/
private theorem weightDot_mul_rowsEq_fbk (y : H → OffDiag sees → ℝ) (i : H) (X : Matrix T T ℝ)
    (v : d → ℝ) : weightDot (offWeights sees y i) X * rowsEq T v = 0 := by
  ext t a
  rw [Matrix.mul_apply]
  show ∑ s, offWeights sees y i t s * (X t s - ∑ r, offWeights sees y i t r * X t r) * v a = 0
  rw [← Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, offWeights_row_sum_fbk, one_mul, sub_self, zero_mul]

/-- The derivative of the output at a context of equal words. -/
theorem pairHeadsDot_rowsEq {P : H → Matrix d d ℝ} (hP : ∑ i, P i = 1)
    (Γ Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ) (y : H → OffDiag sees → ℝ)
    (x n : d → ℝ) :
    pairHeadsDot Γ P Γd Cd (offWeights sees y) (rowsEq T x) (rowsEq T n)
      = rowsEq T (x + n ᵥ* ∑ i, Cd i) := by
  unfold pairHeadsDot
  simp only [weightDot_mul_rowsEq_fbk, offWeights_mul_rowsEq_fbk, Matrix.zero_mul, zero_add]
  rw [Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.mul_sum, hP, Matrix.mul_one]
  rfl

/-! ### The choice of the queries and the keys, and the symmetries inside the heads -/

/-! Helpers for the generic queries and keys: `x (0, i, k, a)` and `x (1, i, k, a)` are the entries
of the query and key matrices of head `i`, as in `PositionDepth/GenericWeights.lean`. -/

open MeasureTheory in
omit [DecidableEq dh] [DecidableEq H] in
/-- Helper: for almost all weights the `d × d` matrix `[W_1 | … | W_H]` of the queries (`j = 0`) or
of the keys (`j = 1`) is invertible. -/
private theorem ae_det_fbk (e : d ≃ H × dh) (j : Fin 2) :
    ∀ᵐ x : (Fin 2 × H × dh × d) → ℝ,
      (Matrix.of fun a b : d => x (j, (e b).1, (e b).2, a)).det ≠ 0 := by
  classical
  refine ae_ne_zero_of_analytic volume ?_ ⟨fun p => if e p.2.2.2 = (p.2.1, p.2.2.1) then 1 else 0,
    ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun k _ => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 × H × dh × d => ℝ) _).analyticOnNhd _)
  · -- at the blocks of coordinates the matrix is `1`
    have h1 : (Matrix.of fun a b : d => if e a = ((e b).1, (e b).2) then (1 : ℝ) else 0) = 1 := by
      ext a b
      simp [Matrix.one_apply, e.injective.eq_iff]
    show (Matrix.of fun a b : d => if e a = ((e b).1, (e b).2) then (1 : ℝ) else 0).det ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero

omit [Fintype H] [DecidableEq H] [Fintype dh] in
/-- Helper: if `[W_1 | … | W_H]` is invertible, every `W_i` has a left inverse. -/
private theorem exists_left_inv_block_fbk (e : d ≃ H × dh) {W : H → Matrix d dh ℝ}
    (h : (Matrix.of fun a b : d => W (e b).1 a (e b).2).det ≠ 0) (i : H) :
    ∃ W' : Matrix dh d ℝ, W' * W i = 1 := by
  obtain ⟨M, hM⟩ : ∃ M, M = Matrix.of fun a b : d => W (e b).1 a (e b).2 := ⟨_, rfl⟩
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (by rw [hM]; exact h))
  refine ⟨M⁻¹.submatrix (fun k => e.symm (i, k)) id, ?_⟩
  ext k k'
  have h2 := congrFun (congrFun h1 (e.symm (i, k))) (e.symm (i, k'))
  rw [Matrix.mul_apply] at h2 ⊢
  have h3 : ∀ a, W i a k' = M a (e.symm (i, k')) := fun a => by simp [hM]
  simp only [Matrix.submatrix_apply, id, h3]
  rw [h2]
  simp [Matrix.one_apply]

omit [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh] in
/-- Helper: if `[W_1 | … | W_H]` is invertible, only `g = 0` has `g W_i = 0` for all `i`. -/
private theorem eq_zero_of_blocks_fbk (e : d ≃ H × dh) {W : H → Matrix d dh ℝ}
    (h : (Matrix.of fun a b : d => W (e b).1 a (e b).2).det ≠ 0) {g : d → ℝ}
    (hg : ∀ i, g ᵥ* W i = 0) : g = 0 :=
  Matrix.eq_zero_of_vecMul_eq_zero h (funext fun b => congrFun (hg (e b).1) (e b).2)

omit [Fintype d] [DecidableEq d] in
/-- Helper: a matrix with a left inverse has the rank of its number of columns. -/
private theorem rank_of_left_inv_fbk [Fintype d] {W : Matrix d dh ℝ} {W' : Matrix dh d ℝ}
    (h : W' * W = 1) : W.rank = Fintype.card dh := by
  refine le_antisymm (Matrix.rank_le_card_width _) ?_
  have h1 := Matrix.rank_mul_le_right W' W
  rwa [h, Matrix.rank_one] at h1

omit [DecidableEq T] in
/-- **Generic queries and keys.** -/
theorem exists_queries_keys (hd : 2 ≤ Fintype.card d)
    (hH : Fintype.card H * Fintype.card dh = Fintype.card d) (K : T → T → Matrix dh dh ℝ)
    (hK : ∀ t s, t ≠ s → K t s ≠ 0) (t₁ s₁ : T) (hR : IsUnit (K t₁ s₁).det) :
    ∃ Q Km : H → Matrix d dh ℝ, (∀ i, (Q i).rank = Fintype.card dh) ∧
      (∀ i, (Km i).rank = Fintype.card dh) ∧
      (∀ g : d → ℝ, (∀ i, g ᵥ* kernelProd K (Q i) (Km i) t₁ s₁ = 0) → g = 0) ∧
      (∀ y : d → ℝ, (∀ i, kernelProd K (Q i) (Km i) t₁ s₁ *ᵥ y = 0) → y = 0) ∧
      ∀ t s, t ≠ s → LinearIndependent ℚ
        (Sum.elim (fun i => kernelProd K (Q i) (Km i) t s)
          fun i => (kernelProd K (Q i) (Km i) s t)ᵀ) := by
  -- `d ≃ H × d_h`, and the heads have positive width
  have hdh : Nonempty dh := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Fintype.card_eq_zero (α := dh), mul_zero] at hH
    omega
  obtain ⟨e⟩ : Nonempty (d ≃ H × dh) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_prod, hH])⟩
  obtain ⟨x, ⟨hx0, hx1⟩, hx2⟩ := (((ae_det_fbk e 0).and (ae_det_fbk e 1)).and
    (ae_linearIndependent_kernelProd (H := H) hd K hK)).exists
  obtain ⟨Q, hQ⟩ : ∃ Q : H → Matrix d dh ℝ, Q = fun i => Matrix.of fun a k => x (0, i, k, a) :=
    ⟨_, rfl⟩
  obtain ⟨Km, hKm⟩ : ∃ Q : H → Matrix d dh ℝ, Q = fun i => Matrix.of fun a k => x (1, i, k, a) :=
    ⟨_, rfl⟩
  have hQd : (Matrix.of fun a b : d => Q (e b).1 a (e b).2).det ≠ 0 := by rw [hQ]; exact hx0
  have hKd : (Matrix.of fun a b : d => Km (e b).1 a (e b).2).det ≠ 0 := by rw [hKm]; exact hx1
  choose Q' hQ' using exists_left_inv_block_fbk e hQd
  choose Km' hKm' using exists_left_inv_block_fbk e hKd
  have hcs : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  refine ⟨Q, Km, fun i => rank_of_left_inv_fbk (hQ' i), fun i => rank_of_left_inv_fbk (hKm' i),
    fun g hg => eq_zero_of_blocks_fbk e hQd fun i => ?_,
    fun y hy => eq_zero_of_blocks_fbk e hKd fun i => ?_, fun t s hts => ?_⟩
  · -- `g Q_i K Km_i^⊤ = 0`, and `K Km_i^⊤` has a right inverse
    have h1 := hg i
    rw [kernelProd, Matrix.vecMul_smul] at h1
    have h2 := congrArg (· ᵥ* ((Km' i)ᵀ * (K t₁ s₁)⁻¹)) ((smul_eq_zero.1 h1).resolve_left hcs)
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    have h3 : Q i * K t₁ s₁ * (Km i)ᵀ * ((Km' i)ᵀ * (K t₁ s₁)⁻¹) = Q i := by
      have h4 : (Km i)ᵀ * (Km' i)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hKm', Matrix.transpose_one]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Km i)ᵀ, h4, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
    rwa [h3] at h2
  · -- `Q_i K Km_i^⊤ y = 0`, and `Q_i K` has a left inverse
    have h1 := hy i
    rw [kernelProd, Matrix.smul_mulVec] at h1
    have h2 := congrArg (((K t₁ s₁)⁻¹ * Q' i) *ᵥ ·) ((smul_eq_zero.1 h1).resolve_left hcs)
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
    have h3 : (K t₁ s₁)⁻¹ * Q' i * (Q i * K t₁ s₁ * (Km i)ᵀ) = (Km i)ᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q' i), ← Matrix.mul_assoc (Q' i), hQ',
        Matrix.one_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
    rw [h3, Matrix.mulVec_transpose] at h2
    exact h2
  · rw [hQ, hKm]
    exact hx2 t s hts

section Dimension

/-! Helpers for the symmetries inside the heads: the private lemmas of `ResidualZero/Heads.lean`,
copied. -/

variable {T d : Type*} [Fintype T] [Fintype d] [DecidableEq d]

omit [Fintype T] [DecidableEq d] in
/-- Helper: if `P` has a left inverse and `Q` a right inverse, then `p Q + P q = 0` only for
`p = P G`, `q = -G Q`. -/
private theorem factor_fbk {m : Type} [Fintype m] [DecidableEq m]
    {P p : Matrix d m ℝ} {Q q : Matrix m d ℝ} {P' : Matrix m d ℝ} {Q' : Matrix d m ℝ}
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (h : p * Q + P * q = 0) :
    ∃ G : Matrix m m ℝ, p = P * G ∧ q = -(G * Q) := by
  have h1 := congrArg (· * Q') h
  simp only [Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.zero_mul] at h1
  have h2 : p = -(P * (q * Q')) := eq_neg_of_add_eq_zero_left h1
  refine ⟨-(q * Q'), by rw [Matrix.mul_neg]; exact h2, ?_⟩
  rw [h2] at h
  have h3 := congrArg (P' * ·) h
  simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_zero] at h3
  rw [← Matrix.mul_assoc P', ← Matrix.mul_assoc P', ← Matrix.mul_assoc P', hP, Matrix.one_mul,
    Matrix.one_mul] at h3
  rw [Matrix.neg_mul, neg_neg]
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h3))

omit [Fintype T] [DecidableEq d] in
/-- **The queries and the keys of one head:** if `A R W_K^⊤ + W_Q R B^⊤ = 0` and
`A R² W_K^⊤ + W_Q R² B^⊤ = 0`, with `W_Q`, `W_K` of full rank and `R` invertible, then `A = W_Q G`
and `B^⊤ = -G W_K^⊤` for a matrix `G` that commutes with `R`. -/
private theorem factor_commutant_fbk {dh : Type} [Fintype dh] [DecidableEq dh]
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) {Q K A B : Matrix d dh ℝ} {Q' K' : Matrix dh d ℝ}
    (hQ : Q' * Q = 1) (hK : K' * K = 1) (h1 : A * R * Kᵀ + Q * R * Bᵀ = 0)
    (h2 : A * (R * R) * Kᵀ + Q * (R * R) * Bᵀ = 0) :
    ∃ G : commutant R, A = Q * (G : Matrix dh dh ℝ) ∧ Bᵀ = -((G : Matrix dh dh ℝ) * Kᵀ) := by
  have hKt : Kᵀ * K'ᵀ = 1 := by rw [← Matrix.transpose_mul, hK, Matrix.transpose_one]
  -- the first pair gives `A = W_Q G` and `R B^⊤ = -G R W_K^⊤`
  obtain ⟨G, hA, hB⟩ := factor_fbk (P := Q) (p := A) (Q := R * Kᵀ) (q := R * Bᵀ) (P' := Q')
    (Q' := K'ᵀ * R⁻¹) hQ (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ, hKt, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hR])
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact h1)
  -- the second pair gives `G R² = R G R`
  have h3 : G * (R * R) = R * (G * R) := by
    have e1 : Q * (G * (R * R) - R * (G * R)) * Kᵀ = 0 := by
      have e2 : Q * (R * R) * Bᵀ = Q * (R * (R * Bᵀ)) := by simp only [Matrix.mul_assoc]
      rw [e2, hB, hA] at h2
      rw [← h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    have e3 : Q' * (Q * (G * (R * R) - R * (G * R)) * Kᵀ) * K'ᵀ = 0 := by
      rw [e1, Matrix.mul_zero, Matrix.zero_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hKt,
      Matrix.mul_one] at e3
    exact sub_eq_zero.1 e3
  have hG : G * R = R * G := by
    have e1 := congrArg (· * R⁻¹) h3
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one] using e1
  refine ⟨⟨G, hG⟩, hA, ?_⟩
  have e2 := congrArg (R⁻¹ * ·) hB
  simp only [← Matrix.mul_assoc, hG] at e2
  simpa only [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
    using e2

/-- Helper: the changes of basis `(G, G')` inside one head, with `G` in the commutant of `R`, as
directions `((W_Q G, -W_K G^⊤), (V G', -G' O))`. -/
private def headDir_fbk {m : Type} [Fintype m] (R : Matrix m m ℝ) (Q Km V : Matrix d m ℝ)
    (O : Matrix m d ℝ) : (commutant R × Matrix m m ℝ) →ₗ[ℝ]
      (Matrix d m ℝ × Matrix d m ℝ) × (Matrix d m ℝ × Matrix m d ℝ) where
  toFun x := ((Q * (x.1 : Matrix m m ℝ), -(Km * (x.1 : Matrix m m ℝ)ᵀ)), (V * x.2, -(x.2 * O)))
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact Matrix.mul_add _ _ _
    · show -(Km * ((x.1 : Matrix m m ℝ) + (y.1 : Matrix m m ℝ))ᵀ)
        = -(Km * (x.1 : Matrix m m ℝ)ᵀ) + -(Km * (y.1 : Matrix m m ℝ)ᵀ)
      rw [Matrix.transpose_add, Matrix.mul_add, neg_add]
    · exact Matrix.mul_add _ _ _
    · show -((x.2 + y.2) * O) = -(x.2 * O) + -(y.2 * O)
      rw [Matrix.add_mul, neg_add]
  map_smul' c x := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact Matrix.mul_smul _ _ _
    · show -(Km * (c • (x.1 : Matrix m m ℝ))ᵀ) = c • -(Km * (x.1 : Matrix m m ℝ)ᵀ)
      rw [Matrix.transpose_smul, Matrix.mul_smul, smul_neg]
    · exact Matrix.mul_smul _ _ _
    · show -((c • x.2) * O) = c • -(x.2 * O)
      rw [Matrix.smul_mul, smul_neg]

variable {I : Type} [Fintype I] {dh : I → Type} [∀ i, Fintype (dh i)]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the directions of the changes of basis inside all heads have at most the dimension
`∑_i (c_i + d_{h,i}²)`. -/
private theorem finrank_headDirs_fbk (R : ∀ i, Matrix (dh i) (dh i) ℝ)
    (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) :
    Module.finrank ℝ (LinearMap.range (LinearMap.pi fun i =>
      headDir_fbk (R i) (Q i) (Km i) (V i) (O i) ∘ₗ
        LinearMap.proj (φ := fun i => commutant (R i) × Matrix (dh i) (dh i) ℝ) i))
      ≤ ∑ i, (Module.finrank ℝ (commutant (R i)) + Fintype.card (dh i) ^ 2) := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

omit [Fintype T] [DecidableEq d] in
/-- Helper: a direction of one head with `Γ̇(t, s₁) = Γ̇(t, s₂) = 0` and `Ċ = 0` is a change of
basis inside the head. -/
private theorem mem_headDir_fbk {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    {R : Matrix m m ℝ} (hR : IsUnit R.det) {K : T → T → Matrix m m ℝ} {t s₁ s₂ : T}
    (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R) {Q Km V : Matrix d m ℝ} {O : Matrix m d ℝ}
    (hQ : ∃ M : Matrix m d ℝ, M * Q = 1) (hKm : ∃ M : Matrix m d ℝ, M * Km = 1)
    (hV : ∃ M : Matrix m d ℝ, M * V = 1) (hO : ∃ M : Matrix d m ℝ, O * M = 1)
    (x : (Matrix d m ℝ × Matrix d m ℝ) × (Matrix d m ℝ × Matrix m d ℝ))
    (h1 : kernelProd K x.1.1 Km t s₁ + kernelProd K Q x.1.2 t s₁ = 0)
    (h2 : kernelProd K x.1.1 Km t s₂ + kernelProd K Q x.1.2 t s₂ = 0)
    (h3 : x.2.1 * O + V * x.2.2 = 0) : ∃ g, headDir_fbk R Q Km V O g = x := by
  have hcs : (Real.sqrt (Fintype.card m))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  obtain ⟨Q', hQ'⟩ := hQ
  obtain ⟨K', hK'⟩ := hKm
  obtain ⟨V', hV'⟩ := hV
  obtain ⟨O', hO'⟩ := hO
  simp only [kernelProd, hK1, hK2, ← smul_add] at h1 h2
  obtain ⟨G, hA, hB⟩ := factor_commutant_fbk hR hQ' hK' ((smul_eq_zero.1 h1).resolve_left hcs)
    ((smul_eq_zero.1 h2).resolve_left hcs)
  obtain ⟨G', hV2, hO2⟩ := factor_fbk hV' hO' h3
  refine ⟨(G, G'), Prod.ext (Prod.ext hA.symm ?_) (Prod.ext hV2.symm hO2.symm)⟩
  have e := congrArg Matrix.transpose hB
  rw [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose] at e
  exact e.symm

end Dimension

omit [DecidableEq H] [Fintype H] [DecidableEq d] [DecidableEq dh] in
/-- Helper: the read and the write, given by the four matrices of every head. -/
private def headSplit_fbk : (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) →ₗ[ℝ]
    (H → (Matrix d dh ℝ × Matrix d dh ℝ) × (Matrix d dh ℝ × Matrix dh d ℝ)) where
  toFun p i := ((headPart Sum.inl p.1 i, headPart (Sum.inr ∘ Sum.inl) p.1 i),
    (headPart (Sum.inr ∘ Sum.inr) p.1 i, headOutPart p.2 i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh] in
private theorem headSplit_injective_fbk :
    Function.Injective (headSplit_fbk (d := d) (H := H) (dh := dh)) := by
  intro p q h
  refine Prod.ext ?_ ?_
  · ext a ⟨i, j⟩
    have h1 := congrFun h i
    rcases j with j | j | j
    · exact congrFun (congrFun (congrArg (fun x => x.1.1) h1) a) j
    · exact congrFun (congrFun (congrArg (fun x => x.1.2) h1) a) j
    · exact congrFun (congrFun (congrArg (fun x => x.2.1) h1) a) j
  · ext ⟨i, j⟩ a
    exact congrFun (congrFun (congrArg (fun x => x.2.2) (congrFun h i)) j) a

omit [DecidableEq d] in
/-- Helper: a matrix with as many columns as its rank has a left inverse. -/
private theorem exists_left_inv_fbk {M : Matrix d dh ℝ} (h : M.rank = Fintype.card dh) :
    ∃ M' : Matrix dh d ℝ, M' * M = 1 :=
  Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 h)

omit [DecidableEq d] [Fintype H] [Fintype dh] in
/-- Helper: the columns of `blockVal e i` are orthonormal. -/
private theorem transpose_mul_blockVal_fbk (e : d ≃ H × dh) (i : H) :
    (blockVal e i)ᵀ * blockVal e i = 1 := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm (i, j))]
  · simp [blockVal, Matrix.one_apply]
  · intro a _ ha
    have h : e a ≠ (i, j) := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [blockVal, h]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype T] [DecidableEq T] in
/-- **The symmetries inside the heads:** the directions of the read and the write that keep the
products `C_i` and, at the pairs `(t, s₁)` and `(t, s₂)`, the score matrices fixed to first order,
have dimension at most `H (c + d_h²)`, `c` the dimension of the matrices that commute with `R`. -/
theorem finrank_headDirections_le (e : d ≃ H × dh) (K : T → T → Matrix dh dh ℝ) (t s₁ s₂ : T)
    (R : Matrix dh dh ℝ) (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (Q Km : H → Matrix d dh ℝ) (hQ : ∀ i, (Q i).rank = Fintype.card dh)
    (hKm : ∀ i, (Km i).rank = Fintype.card dh)
    (U : Submodule ℝ (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ))
    (hU : ∀ p ∈ U, ∀ i,
      (∀ s, s = s₁ ∨ s = s₂ → kernelProd K (headPart Sum.inl p.1 i) (Km i) t s
        + kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) p.1 i) t s = 0) ∧
      headPart (Sum.inr ∘ Sum.inr) p.1 i * (blockVal e i)ᵀ + blockVal e i * headOutPart p.2 i = 0) :
    Module.finrank ℝ U
      ≤ Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) := by
  rcases isEmpty_or_nonempty dh with hdh | hdh
  · -- heads of width `0` have no weights
    have h1 : Module.finrank ℝ (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) = 0 := by
      rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix]
      simp
    exact (Submodule.finrank_le U).trans (by rw [h1]; exact Nat.zero_le _)
  -- in every head the direction is a change of basis inside the head
  have hmem : ∀ p ∈ U, headSplit_fbk p ∈ LinearMap.range (LinearMap.pi fun i : H =>
      headDir_fbk R (Q i) (Km i) (blockVal e i) (blockVal e i)ᵀ ∘ₗ
        LinearMap.proj (φ := fun _ : H => commutant R × Matrix dh dh ℝ) i) := by
    intro p hp
    have h3 : ∀ i, ∃ g, headDir_fbk R (Q i) (Km i) (blockVal e i) (blockVal e i)ᵀ g
        = headSplit_fbk p i := fun i =>
      mem_headDir_fbk hR hK1 hK2 (exists_left_inv_fbk (hQ i)) (exists_left_inv_fbk (hKm i))
        ⟨_, transpose_mul_blockVal_fbk e i⟩ ⟨_, transpose_mul_blockVal_fbk e i⟩ _
        ((hU p hp i).1 s₁ (Or.inl rfl)) ((hU p hp i).1 s₂ (Or.inr rfl)) (hU p hp i).2
    choose g hg using h3
    exact ⟨g, funext hg⟩
  -- so `U` embeds in the space of these changes of basis
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := headSplit_fbk.restrict (p := U) hmem) fun x y hxy => ?_).trans
    ((finrank_headDirs_fbk (fun _ : H => R) Q Km (blockVal e) fun i => (blockVal e i)ᵀ).trans
      (le_of_eq ?_))
  · exact Subtype.ext (headSplit_injective_fbk (congrArg Subtype.val hxy))
  · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### The network on a context -/

section Network

variable {V dOut : Type*} [Fintype V] [DecidableEq V] [Fintype dOut]

/-- The weights of the network after the first block. -/
def Params.tail {A : Arch T d (L + 1)} {dIn : Type*} (θ : Params A dIn dOut) :
    Params A.tail (Fin 0) dOut where
  E := 0
  read := fun ℓ => θ.read ℓ.succ
  write := fun ℓ => θ.write ℓ.succ
  D := θ.D

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype V] [DecidableEq V] [Fintype dOut] in
/-- Helper: the network after `h_{ℓ+1}` is the network `A.tail` after its hidden state `ℓ`. -/
private theorem suffix_succ_fbk (A : Arch T d (L + 1)) (S : Fin (L + 1) → Matrix d d ℝ)
    (θ : Params A V dOut) (j : Fin (L + 1)) :
    suffix A S θ j.succ = suffix A.tail (fun ℓ => S ℓ.succ) θ.tail j := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [Fin.succ_last]
    simp only [suffix, Fin.reverseInduction_last]
    rfl
  | cast ℓ ih =>
    rw [Fin.succ_castSucc]
    simp only [suffix, Fin.reverseInduction_castSucc] at ih ⊢
    rw [ih]
    rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq V] [Fintype dOut] in
/-- Helper: the output is the network after `h_0`, at `h_0 = x E`. -/
private theorem eval_eq_suffix_fbk (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Params A V dOut) (x : Matrix T V ℝ) : eval A S θ x = suffix A S θ 0 (x * θ.E) := by
  have h : ∀ k : Fin (L + 1), suffix A S θ k (hidden A S θ x k) = eval A S θ x := by
    intro k
    induction k using Fin.reverseInduction with
    | last => simp only [suffix, Fin.reverseInduction_last, eval]
    | cast ℓ ih =>
      rw [← ih, hidden_succ]
      simp only [suffix, Fin.reverseInduction_castSucc]
  rw [← h 0, hidden_zero]

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- Helper: token `t` of the context `c` reads row `c t` of the table. -/
private theorem oneHot_mul_fbk (c : T → V) (E : Matrix V d ℝ) :
    oneHot c * E = Matrix.of fun t => E (c t) := by
  ext t a
  rw [Matrix.mul_apply]
  simp [oneHot]

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- **The network on a context:** the first block, then the network after it. -/
theorem eval_oneHot (A : Arch T d (L + 1)) (S : Fin (L + 1) → Matrix d d ℝ) (θ : Params A V dOut)
    (c : T → V) {h : Matrix T d ℝ} (hh : h = Matrix.of fun t => θ.E (c t)) :
    eval A S θ (oneHot c) = suffix A.tail (fun ℓ => S ℓ.succ) θ.tail 0
      (h * S 0 + A.f 0 (A.χ h * θ.read 0) * θ.write 0) := by
  rw [eval_eq_suffix_fbk, oneHot_mul_fbk, ← hh, ← suffix_succ_fbk]
  -- the first block of the network after `h_0`
  show suffix A S θ (0 : Fin (L + 1)).castSucc h = _
  simp only [suffix, Fin.reverseInduction_castSucc]

omit [Fintype T] [Fintype d] [DecidableEq T] [DecidableEq d] in
/-- Helper: the product of two differentiable matrix-valued functions is differentiable. -/
private theorem differentiable_matMul_fbk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℝ}
    {g : E → Matrix n p ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ fun x => f x * g x := by
  refine differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ =>
    (differentiable_pi.1 (differentiable_pi.1 hf i) k).mul
      (differentiable_pi.1 (differentiable_pi.1 hg k) j)

omit [Fintype T] [Fintype d] [DecidableEq T] [DecidableEq d] in
/-- Helper: the chain rule for `θ ↦ G (tl θ, J (l θ) + B (χ (l θ), r θ))`, with linear `l`, `r`,
`tl`, `J`: the derivative in the state, plus the derivative in the weights of `G`. -/
private theorem fderiv_chain_fbk {E X Y Q P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : E →L[ℝ] X) (r : E →L[ℝ] Q) (tl : E →L[ℝ] P) (J : X →L[ℝ] Y) (χ : X → X) (B : X × Q → Y)
    (G : P × Y → F) (θ η : E) (h₁ : Y) (hh₁ : J (l θ) + B (χ (l θ), r θ) = h₁)
    (hχ : DifferentiableAt ℝ χ (l θ)) (hB : DifferentiableAt ℝ B (χ (l θ), r θ))
    (hG : DifferentiableAt ℝ G (tl θ, h₁)) :
    fderiv ℝ (fun θ' => G (tl θ', J (l θ') + B (χ (l θ'), r θ'))) θ η
      = fderiv ℝ (fun h' => G (tl θ, h')) h₁
          (J (l η) + fderiv ℝ B (χ (l θ), r θ) (fderiv ℝ χ (l θ) (l η), r η))
        + fderiv ℝ (fun p => G (p, h₁)) (tl θ) (tl η) := by
  subst hh₁
  -- the inner map
  have h1 : HasFDerivAt (fun θ' => χ (l θ')) ((fderiv ℝ χ (l θ)).comp l) θ :=
    hχ.hasFDerivAt.comp θ l.hasFDerivAt
  have h2 := HasFDerivAt.comp (f := fun θ' => (χ (l θ'), r θ')) θ hB.hasFDerivAt
    (h1.prodMk r.hasFDerivAt)
  have h3 := ((J.comp l).hasFDerivAt (x := θ)).add h2
  have h4 := HasFDerivAt.comp (f := fun θ' => (tl θ', J (l θ') + B (χ (l θ'), r θ'))) θ
    hG.hasFDerivAt (tl.hasFDerivAt.prodMk h3)
  -- the two partial derivatives of `G`
  have h5 := HasFDerivAt.comp (f := fun h' => (tl θ, h')) (J (l θ) + B (χ (l θ), r θ))
    hG.hasFDerivAt (hasFDerivAt_prodMk_right (tl θ) (J (l θ) + B (χ (l θ), r θ)))
  have h6 := HasFDerivAt.comp (f := fun p => (p, J (l θ) + B (χ (l θ), r θ))) (tl θ)
    hG.hasFDerivAt (hasFDerivAt_prodMk_left (tl θ) (J (l θ) + B (χ (l θ), r θ)))
  refine (DFunLike.congr_fun h4.fderiv η).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (DFunLike.congr_fun h5.fderiv _)
    (DFunLike.congr_fun h6.fderiv _)).symm
  show fderiv ℝ G _ (tl η, J (l η) + fderiv ℝ B (χ (l θ), r θ) (fderiv ℝ χ (l θ) (l η), r η))
    = fderiv ℝ G _ (0, J (l η) + fderiv ℝ B (χ (l θ), r θ) (fderiv ℝ χ (l θ) (l η), r η))
      + fderiv ℝ G _ (tl η, 0)
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]

omit [Fintype T] [Fintype d] [DecidableEq T] [DecidableEq d] in
/-- Helper: the same for linear maps on finite-dimensional spaces, given by their values. -/
private theorem fderiv_chain_lin_fbk {E X Y Q P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : E →ₗ[ℝ] X) (r : E →ₗ[ℝ] Q) (tl : E →ₗ[ℝ] P) (J : X →ₗ[ℝ] Y) (χ : X → X) (B : X × Q → Y)
    (G : P × Y → F) (θ η : E) (h₁ : Y) (hh₁ : J (l θ) + B (χ (l θ), r θ) = h₁)
    (hχ : DifferentiableAt ℝ χ (l θ)) (hB : DifferentiableAt ℝ B (χ (l θ), r θ))
    (hG : DifferentiableAt ℝ G (tl θ, h₁)) :
    fderiv ℝ (fun θ' => G (tl θ', J (l θ') + B (χ (l θ'), r θ'))) θ η
      = fderiv ℝ (fun h' => G (tl θ, h')) h₁
          (J (l η) + fderiv ℝ B (χ (l θ), r θ) (fderiv ℝ χ (l θ) (l η), r η))
        + fderiv ℝ (fun p => G (p, h₁)) (tl θ) (tl η) :=
  fderiv_chain_fbk (LinearMap.toContinuousLinearMap l) (LinearMap.toContinuousLinearMap r)
    (LinearMap.toContinuousLinearMap tl) (LinearMap.toContinuousLinearMap J) χ B G θ η h₁ hh₁ hχ hB
    hG

/-- Helper: the rows of the table that a context reads, as a linear map of the weights. -/
private def rowsLin_fbk (A : Arch T d (L + 1)) (c : T → V) :
    Params A V dOut →ₗ[ℝ] Matrix T d ℝ where
  toFun θ := Matrix.of fun t => θ.E (c t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Helper: the read and the write of the first block, as a linear map of the weights. -/
private def blockLin_fbk (A : Arch T d (L + 1)) :
    Params A V dOut →ₗ[ℝ] Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ where
  toFun θ := (θ.read 0, θ.write 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Helper: the weights after the first block, as a linear map of the weights. -/
private def tailLin_fbk (A : Arch T d (L + 1)) :
    Params A V dOut →ₗ[ℝ] Params A.tail (Fin 0) dOut where
  toFun θ := θ.tail
  map_add' θ θ' := by
    show (⟨0, _, _, _⟩ : Params A.tail (Fin 0) dOut) = ⟨0 + 0, _, _, _⟩
    rw [add_zero]
    rfl
  map_smul' a θ := by
    show (⟨0, _, _, _⟩ : Params A.tail (Fin 0) dOut) = ⟨a • 0, _, _, _⟩
    rw [smul_zero]
    rfl

/-- Helper: `h ↦ h M`, as a linear map. -/
private def mulLin_fbk (T : Type*) {d : Type*} [Fintype d] (M : Matrix d d ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ where
  toFun h := h * M
  map_add' h h' := Matrix.add_mul h h' M
  map_smul' a h := Matrix.smul_mul a h M

omit [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- Helper: `fderiv_chain_fbk` for the weights of a network, with any map `B` in place of the first
block and any map `G` in place of the network after it. -/
private theorem fderiv_params_fbk (A : Arch T d (L + 1)) (M : Matrix d d ℝ)
    (B : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ → Matrix T d ℝ)
    (G : Params A.tail (Fin 0) dOut × Matrix T d ℝ → Matrix T dOut ℝ) (θ η : Params A V dOut)
    (c : T → V) (h₁ : Matrix T d ℝ)
    (hh₁ : (Matrix.of fun t => θ.E (c t)) * M
      + B (A.χ (Matrix.of fun t => θ.E (c t)), θ.read 0, θ.write 0) = h₁)
    (hχ : DifferentiableAt ℝ A.χ (Matrix.of fun t => θ.E (c t)))
    (hB : DifferentiableAt ℝ B (A.χ (Matrix.of fun t => θ.E (c t)), θ.read 0, θ.write 0))
    (hG : DifferentiableAt ℝ G (θ.tail, h₁)) :
    fderiv ℝ (fun θ' : Params A V dOut => G (θ'.tail, (Matrix.of fun t => θ'.E (c t)) * M
        + B (A.χ (Matrix.of fun t => θ'.E (c t)), θ'.read 0, θ'.write 0))) θ η
      = fderiv ℝ (fun h' : Matrix T d ℝ => G (θ.tail, h')) h₁
          ((Matrix.of fun t => η.E (c t)) * M
            + fderiv ℝ B (A.χ (Matrix.of fun t => θ.E (c t)), θ.read 0, θ.write 0)
                (fderiv ℝ A.χ (Matrix.of fun t => θ.E (c t)) (Matrix.of fun t => η.E (c t)),
                  η.read 0, η.write 0))
        + fderiv ℝ (fun θ' : Params A.tail (Fin 0) dOut => G (θ', h₁)) θ.tail η.tail := by
  -- the four linear maps, given by their values
  obtain ⟨l, hl⟩ : ∃ l : Params A V dOut →ₗ[ℝ] Matrix T d ℝ,
      ∀ θ', l θ' = Matrix.of fun t => θ'.E (c t) := ⟨rowsLin_fbk A c, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Params A V dOut →ₗ[ℝ] Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ,
      ∀ θ', r θ' = (θ'.read 0, θ'.write 0) := ⟨blockLin_fbk A, fun _ => rfl⟩
  obtain ⟨tl, htl⟩ : ∃ tl : Params A V dOut →ₗ[ℝ] Params A.tail (Fin 0) dOut,
      ∀ θ', tl θ' = θ'.tail := ⟨tailLin_fbk A, fun _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ, ∀ h, J h = h * M :=
    ⟨mulLin_fbk T M, fun _ => rfl⟩
  simp only [← hl, ← hr, ← htl, ← hJ] at hh₁ hχ hB hG ⊢
  exact fderiv_chain_lin_fbk l r tl J A.χ B G θ η h₁ hh₁ hχ hB hG

/-- **The derivative of the network on a context** in all weights. -/
theorem fderiv_eval_oneHot (A : Arch T d (L + 1)) (S : Fin (L + 1) → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ η : Params A V dOut) (c : T → V)
    {h h₁ : Matrix T d ℝ} (hh : h = Matrix.of fun t => θ.E (c t))
    (hh₁ : h₁ = h * S 0 + A.f 0 (A.χ h * θ.read 0) * θ.write 0)
    (hχ : DifferentiableAt ℝ A.χ h)
    (hs : DifferentiableAt ℝ (fun p : Params A.tail (Fin 0) dOut × Matrix T d ℝ =>
      suffix A.tail (fun ℓ => S ℓ.succ) p.1 0 p.2) (θ.tail, h₁)) :
    fderiv ℝ (fun θ' : Params A V dOut => eval A S θ' (oneHot c)) θ η
      = fderiv ℝ (fun h' : Matrix T d ℝ => suffix A.tail (fun ℓ => S ℓ.succ) θ.tail 0 h') h₁
          ((Matrix.of fun t => η.E (c t)) * S 0
            + fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
                A.f 0 (q.1 * q.2.1) * q.2.2) (A.χ h, θ.read 0, θ.write 0)
                (fderiv ℝ A.χ h (Matrix.of fun t => η.E (c t)), η.read 0, η.write 0))
        + fderiv ℝ (fun θ' : Params A.tail (Fin 0) dOut =>
            suffix A.tail (fun ℓ => S ℓ.succ) θ' 0 h₁) θ.tail η.tail := by
  -- the first block is differentiable in the rows, the read and the write
  have hB : Differentiable ℝ (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
      A.f 0 (q.1 * q.2.1) * q.2.2) := by
    have h1 : Differentiable ℝ (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
        q.1 * q.2.1) :=
      differentiable_matMul_fbk differentiable_fst (differentiable_fst.comp differentiable_snd)
    have h2 : Differentiable ℝ (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
        A.f 0 (q.1 * q.2.1)) := by
      have hf0 : Differentiable ℝ (A.f 0) := fun x => (hf 0 x (Set.mem_univ x)).differentiableAt
      have h3 := hf0.comp h1
      exact h3
    exact differentiable_matMul_fbk h2 (differentiable_snd.comp differentiable_snd)
  have hfun : (fun θ' : Params A V dOut => eval A S θ' (oneHot c))
      = fun θ' : Params A V dOut => suffix A.tail (fun ℓ => S ℓ.succ) θ'.tail 0
        ((Matrix.of fun t => θ'.E (c t)) * S 0
          + A.f 0 (A.χ (Matrix.of fun t => θ'.E (c t)) * θ'.read 0) * θ'.write 0) :=
    funext fun θ' => eval_oneHot A S θ' c rfl
  rw [hfun]
  subst hh
  exact fderiv_params_fbk A (S 0)
    (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
      A.f 0 (q.1 * q.2.1) * q.2.2)
    (fun p : Params A.tail (Fin 0) dOut × Matrix T d ℝ =>
      suffix A.tail (fun ℓ => S ℓ.succ) p.1 0 p.2) θ η c h₁ hh₁.symm hχ (hB _) hs

end Network

end Skips
