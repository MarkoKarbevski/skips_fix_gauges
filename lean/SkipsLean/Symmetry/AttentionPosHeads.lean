import SkipsLean.Network.AttentionPos
import SkipsLean.Symmetry.AttentionHeads

/-!
# The symmetries inside the heads of an attention block with a position kernel

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 2, "The layer symmetries": "For an invertible `Γ ∈ C(R)`, the map
`W_{Q,i} ↦ W_{Q,i} Γ`, `W_{K,i} ↦ W_{K,i} Γ^{-⊤}` leaves every score unchanged, since
`Γ R^m Γ^{-1} = R^m`. Between the values and the output every invertible matrix is a symmetry, as
without position encoding. So a head has layer symmetries of dimension `c_R + d_h²`", where
`C(R) = {Γ : Γ R = R Γ}` is the commutant of the rotation `R` and `c_R` its dimension. That the
commutant is a symmetry under rotary embeddings is Corollary 4 of Wang and Wang (2025); Tran et
al. (2026, Theorem 4.2) prove for one attention layer with rotary embeddings that these, with the
permutations of the heads, are all its symmetries.

Stated here for networks of blocks with a position kernel `K` and a position bias `b`
(`Arch.attentionPos`, `Network/AttentionPos.lean`), any depth, any mask, any map `χ`, any stream
matrices. The parameters are those of `Arch.attention`, carried by `Params.toPos`, so that the
changes of basis `Params.headsQK`, `Params.headsVO` and their directions `headDirQK`, `headDirVO`
of `Symmetry/AttentionHeads.lean` serve here. A change of basis between queries and keys must
commute with the kernel at every pair of tokens `t`, `s` such that `t` sees `s`; the scores of
the other pairs do not enter the block.

* `commutant R`: the matrices that commute with `R`, a subspace.
* `eval_headsQK_toPos`, `eval_headsVO_toPos`: the two changes of basis preserve the function.
* `headDirQK_toPos_mem_flat`, `headDirVO_toPos_mem_flat`: their directions are flat.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

/-- **The commutant of a matrix `R`:** the matrices `Γ` with `Γ R = R Γ`, as a subspace. -/
def commutant {n : Type*} [Fintype n] (R : Matrix n n ℝ) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {Γ | Γ * R = R * Γ}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.add_mul, Matrix.mul_add, ha, hb]
  zero_mem' := by simp
  smul_mem' := fun c {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Matrix.smul_mul, Matrix.mul_smul, ha]

@[simp] theorem mem_commutant {n : Type*} [Fintype n] (R Γ : Matrix n n ℝ) :
    Γ ∈ commutant R ↔ Γ * R = R * Γ := Iff.rfl

/-- Every matrix commutes with `1`: the commutant of `1` has dimension `d_h²`, the number of the
papers for heads without rotary embeddings. -/
theorem finrank_commutant_one (n : Type*) [Fintype n] [DecidableEq n] :
    Module.finrank ℝ (commutant (1 : Matrix n n ℝ)) = Fintype.card n ^ 2 := by
  have htop : commutant (1 : Matrix n n ℝ) = ⊤ :=
    eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
variable (θ : Params (Arch.attention sees χ H dh) dIn dOut)

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- Helper (the private `eval_eq_of_blocks_ath` of `Symmetry/AttentionHeads.lean`): two
parameters with the same `E`, the same `D` and the same output of every block on every hidden
state compute the same function (induction along the hidden states). -/
private theorem eval_eq_of_blocks_aph {A : Arch T d L} (θ₁ θ₂ : Params A dIn dOut)
    (hE : θ₂.E = θ₁.E) (hD : θ₂.D = θ₁.D)
    (hb : ∀ ℓ (h : Matrix T d ℝ),
      A.f ℓ (h * θ₂.read ℓ) * θ₂.write ℓ = A.f ℓ (h * θ₁.read ℓ) * θ₁.write ℓ)
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    eval A S θ₂ x = eval A S θ₁ x := by
  -- the hidden states agree, by induction along the network
  have hh : ∀ ℓ : Fin (L + 1), hidden A S θ₂ x ℓ = hidden A S θ₁ x ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [hidden_zero, hidden_zero, hE]
    | succ ℓ ih => rw [hidden_succ, hidden_succ, ih, hb]
  -- hence the outputs agree
  rw [eval, eval, hh, hD]

/-- Helper: the attention weights only read the scores of the pairs `t`, `s` such that `t` sees
`s`. -/
private theorem attnWeights_congr_aph {Z Z' : Matrix T T ℝ}
    (hZ : ∀ t s, sees t s → Z t s = Z' t s) : attnWeights sees Z = attnWeights sees Z' := by
  ext t s
  unfold attnWeights
  simp only [Matrix.of_apply]
  -- the normalizations agree: they sum over the seen tokens only
  have hsum : (∑ s', if sees t s' then Real.exp (Z t s') else 0)
      = ∑ s', if sees t s' then Real.exp (Z' t s') else 0 :=
    Finset.sum_congr rfl fun s' _ => by
      by_cases h' : sees t s'
      · rw [ite_eq_left h', ite_eq_left h', hZ t s' h']
      · rw [ite_eq_right h', ite_eq_right h']
  rw [hsum]
  -- and so do the numerators of the seen tokens
  by_cases h' : sees t s
  · rw [ite_eq_left h', ite_eq_left h', hZ t s h']
  · rw [ite_eq_right h', ite_eq_right h']

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the query matrices of `θ.headsQK Kq` are `W_{Q,i} Kq_i`. -/
private theorem headsQK_query_aph (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
        * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the key matrices of `θ.headsQK Kq` are `W_{K,i} Kq_i^{-⊤}`. -/
private theorem headsQK_key_aph (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
        * (((Kq ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)ᵀ := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the value matrices of `θ.headsQK Kq` are those of `θ`. -/
private theorem headsQK_value_aph (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the query matrices of `θ.headsVO Kv` are those of `θ`. -/
private theorem headsVO_query_aph (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k)) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the key matrices of `θ.headsVO Kv` are those of `θ`. -/
private theorem headsVO_key_aph (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the value matrices of `θ.headsVO Kv` are `W_{V,i} Kv_i`. -/
private theorem headsVO_value_aph (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
        * (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the output matrices of `θ.headsVO Kv` are `Kv_i^{-1} W_{O,i}`. -/
private theorem headsVO_output_aph (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).write ℓ).submatrix (fun k : dh ℓ => (i, k)) id
      = (((Kv ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)
        * (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id := by
  ext k b
  rfl

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the score with the moved query `q Kq` and the moved key `k Kq^{-⊤}` is the old one,
when `Kq` commutes with the kernel `M`: `(q Kq) M (Kq^{-1} kᵀ) = q (Kq M Kq^{-1}) kᵀ = q M kᵀ`. -/
private theorem dotProduct_conj_aph {n : Type*} [Fintype n] [DecidableEq n] (G : GL n ℝ)
    (M : Matrix n n ℝ) (hG : (G : Matrix n n ℝ) * M = M * (G : Matrix n n ℝ)) (q k : n → ℝ) :
    (q ᵥ* (G : Matrix n n ℝ)) ⬝ᵥ (M *ᵥ (k ᵥ* ((G⁻¹ : GL n ℝ) : Matrix n n ℝ)ᵀ))
      = q ⬝ᵥ (M *ᵥ k) := by
  -- move `G` to the right of the dot product and collect the matrices
  rw [Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  -- `G M G^{-1} = M G G^{-1} = M`
  rw [hG, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

omit [DecidableEq d] in
/-- Helper: the weights of the scores with the queries `h W_Q G` and the keys `h W_K G^{-⊤}` are
those with `h W_Q` and `h W_K`, when `G` commutes with the kernel at the seen pairs. -/
private theorem attnWeights_posScores_conj_aph {n : Type*} [Fintype n] [DecidableEq n]
    (G : GL n ℝ) (Kn : T → T → Matrix n n ℝ)
    (hG : ∀ t s, sees t s → (G : Matrix n n ℝ) * Kn t s = Kn t s * (G : Matrix n n ℝ))
    (c : ℝ) (bb : T → T → ℝ) (h : Matrix T d ℝ) (WQ WK : Matrix d n ℝ) :
    attnWeights sees (posScores c Kn bb (h * (WQ * (G : Matrix n n ℝ)))
        (h * (WK * ((G⁻¹ : GL n ℝ) : Matrix n n ℝ)ᵀ)))
      = attnWeights sees (posScores c Kn bb (h * WQ) (h * WK)) := by
  -- only the scores of the seen pairs enter, and there they agree
  apply attnWeights_congr_aph
  intro t s hts
  simp only [posScores, Matrix.of_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul (h * WQ),
    Matrix.mul_apply_eq_vecMul (h * WK), dotProduct_conj_aph G (Kn t s) (hG t s hts)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a change of basis between queries and keys that commutes with the kernel at the seen
pairs leaves the output of every block with a position kernel unchanged. -/
private theorem block_headsQK_aph (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ)
    (hK : ∀ ℓ i t s, sees t s →
      (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * K ℓ t s = K ℓ t s * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
    (ℓ : Fin L) (h : Matrix T d ℝ) :
    (Arch.attentionPos sees χ H dh K b).f ℓ (h * ((θ.headsQK Kq).toPos K b).read ℓ)
        * ((θ.headsQK Kq).toPos K b).write ℓ
      = (Arch.attentionPos sees χ H dh K b).f ℓ (h * (θ.toPos K b).read ℓ)
        * (θ.toPos K b).write ℓ := by
  rw [Params.toPos_read, Params.toPos_read, Params.toPos_write, Params.toPos_write,
    f_attentionPos_mul, f_attentionPos_mul]
  -- the write does not move
  have hw : (θ.headsQK Kq).write ℓ = θ.write ℓ := rfl
  rw [hw]
  unfold attentionPosBlock
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  -- the values do not move, and the weights agree since the scores agree at the seen pairs
  rw [headsQK_query_aph, headsQK_key_aph, headsQK_value_aph,
    attnWeights_posScores_conj_aph (Kq ℓ i) (K ℓ) (hK ℓ i)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the change of basis between values and outputs leaves the output of every block with
a position kernel unchanged: `W_{V,i} Kv Kv^{-1} W_{O,i} = W_{V,i} W_{O,i}`. -/
private theorem block_headsVO_aph (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L)
    (h : Matrix T d ℝ) :
    (Arch.attentionPos sees χ H dh K b).f ℓ (h * ((θ.headsVO Kv).toPos K b).read ℓ)
        * ((θ.headsVO Kv).toPos K b).write ℓ
      = (Arch.attentionPos sees χ H dh K b).f ℓ (h * (θ.toPos K b).read ℓ)
        * (θ.toPos K b).write ℓ := by
  rw [Params.toPos_read, Params.toPos_read, Params.toPos_write, Params.toPos_write,
    f_attentionPos_mul, f_attentionPos_mul]
  unfold attentionPosBlock
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  -- the scores do not move, and `W_{V,i} Kv Kv^{-1} W_{O,i} = W_{V,i} W_{O,i}`
  have hVO : (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
        * (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
        * ((((Kv ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)
          * (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id)
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
        * (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ), Units.mul_inv,
      Matrix.one_mul]
  rw [headsVO_query_aph, headsVO_key_aph, headsVO_value_aph, headsVO_output_aph, hVO]

omit [DecidableEq d] [Fintype dOut] in
/-- **The change of basis between the queries and the keys of every head preserves the function
of a network with a position kernel, when it commutes with the kernel:** if `Kq ℓ i` commutes
with `K ℓ t s` for all tokens `t`, `s` such that `t` sees `s`, then
`(W_{Q,i}, W_{K,i}) ↦ (W_{Q,i} Kq, W_{K,i} Kq^{-⊤})` does not change the function. -/
theorem eval_headsQK_toPos (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ)
    (hK : ∀ ℓ i t s, sees t s →
      (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * K ℓ t s = K ℓ t s * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    eval (Arch.attentionPos sees χ H dh K b) S ((θ.headsQK Kq).toPos K b) x
      = eval (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) x := by
  -- `E` and `D` do not move, and every block computes the same map
  refine eval_eq_of_blocks_aph (θ.toPos K b) ((θ.headsQK Kq).toPos K b) ?_ ?_
    (block_headsQK_aph K b θ Kq hK) S x
  · rw [Params.toPos_E, Params.toPos_E]
    rfl
  · rw [Params.toPos_D, Params.toPos_D]
    rfl

omit [DecidableEq d] [Fintype dOut] in
/-- **The change of basis between the values and the outputs of every head preserves the function
of a network with a position kernel and a position bias**, for every invertible matrix. -/
theorem eval_headsVO_toPos (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (S : Fin L → Matrix d d ℝ)
    (x : Matrix T dIn ℝ) :
    eval (Arch.attentionPos sees χ H dh K b) S ((θ.headsVO Kv).toPos K b) x
      = eval (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) x := by
  -- `E` and `D` do not move, and every block computes the same map
  refine eval_eq_of_blocks_aph (θ.toPos K b) ((θ.headsVO Kv).toPos K b) ?_ ?_
    (block_headsVO_aph K b θ Kv) S x
  · rw [Params.toPos_E, Params.toPos_E]
    rfl
  · rw [Params.toPos_D, Params.toPos_D]
    rfl

/-- Helper (the private `expGL_ath` of `Symmetry/AttentionHeads.lean`): the change of basis
`exp (τ X)`, an element of `GL n ℝ` with inverse `exp (-τ X)`. -/
private noncomputable def expGL_aph {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ)
    (τ : ℝ) : GL n ℝ where
  val := NormedSpace.exp (τ • X)
  inv := NormedSpace.exp (τ • (-X))
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl X).neg_right.smul_left τ).smul_right τ),
      smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl X).neg_left.smul_left τ).smul_right τ),
      smul_neg, neg_add_cancel, NormedSpace.exp_zero]

/-- Helper: at `τ = 0` the change of basis `exp (τ X)` is the identity. -/
private theorem expGL_zero_aph {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    expGL_aph X 0 = 1 :=
  Units.ext (by simp [expGL_aph])

/-- Helper: if `X` commutes with `M`, so does `exp (τ X)`. -/
private theorem expGL_commute_aph {n : Type*} [Fintype n] [DecidableEq n] (X M : Matrix n n ℝ)
    (hX : X * M = M * X) (τ : ℝ) :
    (expGL_aph X τ : Matrix n n ℝ) * M = M * (expGL_aph X τ : Matrix n n ℝ) :=
  -- `τ X` commutes with `M`, hence so does its exponential (a limit of polynomials in `τ X`)
  (((show Commute X M from hX).smul_left τ).exp_left).eq

/-- Helper: the entry `(a, b)` of `exp (τ X)` has derivative `X a b` at `τ = 0`. The derivative
only sees the topology, so it may be computed with the operator norm, under which matrices form a
Banach algebra: there the derivative of `exp (τ X)` is `exp (τ X) X`, which is `X` at `τ = 0`. -/
private theorem hasDerivAt_exp_entry_aph {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (a b : n) :
    HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • X) a b) (X a b) 0 := by
  have h := open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h' : HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • X)) X 0 := h
  -- entry by entry
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h' a) b

/-- Helper: `τ ↦ ∑_{k'} c_{k'} exp(τ X)_{k' k}` has derivative `∑_{k'} c_{k'} X_{k' k}` at `0`. -/
private theorem hasDerivAt_sum_mul_expGL_aph {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (c : n → ℝ) (k : n) :
    HasDerivAt (fun τ => ∑ k', c k' * (expGL_aph X τ : Matrix n n ℝ) k' k)
      (∑ k', c k' * X k' k) 0 :=
  HasDerivAt.fun_sum fun k' _ => (hasDerivAt_exp_entry_aph X k' k).const_mul (c k')

/-- Helper: `τ ↦ ∑_{k'} c_{k'} (exp(τ X)⁻¹)_{k k'}` has derivative `-∑_{k'} c_{k'} X_{k k'}` at
`0`, since `exp(τ X)⁻¹ = exp(-τ X)`. -/
private theorem hasDerivAt_sum_mul_expGL_inv_aph {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (c : n → ℝ) (k : n) :
    HasDerivAt (fun τ => ∑ k', c k' * (((expGL_aph X τ)⁻¹ : GL n ℝ) : Matrix n n ℝ) k k')
      (-∑ k', c k' * X k k') 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k' _ =>
    (hasDerivAt_exp_entry_aph (-X) k k').const_mul (c k')
  refine h.congr_deriv ?_
  simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Helper: `τ ↦ ∑_{k'} (exp(τ X)⁻¹)_{k k'} c_{k'}` has derivative `-∑_{k'} X_{k k'} c_{k'}` at
`0`. -/
private theorem hasDerivAt_sum_expGL_inv_mul_aph {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (c : n → ℝ) (k : n) :
    HasDerivAt (fun τ => ∑ k', (((expGL_aph X τ)⁻¹ : GL n ℝ) : Matrix n n ℝ) k k' * c k')
      (-∑ k', X k k' * c k') 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k' _ =>
    (hasDerivAt_exp_entry_aph (-X) k k').mul_const (c k')
  refine h.congr_deriv ?_
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the curve `τ ↦ θ.headsQK (exp (τ Γ))` passes through `θ` at `τ = 0`. -/
private theorem headsQK_expGL_zero_aph (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    θ.headsQK (fun ℓ i => expGL_aph (Γ ℓ i) 0) = θ := by
  simp only [expGL_zero_aph]
  apply Params.ext'
  · rfl
  · intro ℓ
    ext a ⟨i, k | k | k⟩
    · show ∑ k', θ.read ℓ a (i, Sum.inl k') * ((1 : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ) k' k
        = θ.read ℓ a (i, Sum.inl k)
      simp [Matrix.one_apply]
    · show ∑ k', θ.read ℓ a (i, Sum.inr (Sum.inl k'))
          * (((1 : GL (dh ℓ) ℝ)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ) k k'
        = θ.read ℓ a (i, Sum.inr (Sum.inl k))
      simp [Matrix.one_apply]
    · rfl
  · intro ℓ
    rfl
  · rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the curve `τ ↦ θ.headsVO (exp (τ Γ))` passes through `θ` at `τ = 0`. -/
private theorem headsVO_expGL_zero_aph (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    θ.headsVO (fun ℓ i => expGL_aph (Γ ℓ i) 0) = θ := by
  simp only [expGL_zero_aph]
  apply Params.ext'
  · rfl
  · intro ℓ
    ext a ⟨i, k | k | k⟩
    · rfl
    · rfl
    · show ∑ k', θ.read ℓ a (i, Sum.inr (Sum.inr k'))
          * ((1 : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ) k' k
        = θ.read ℓ a (i, Sum.inr (Sum.inr k))
      simp [Matrix.one_apply]
  · intro ℓ
    ext ⟨i, k⟩ b
    show ∑ k', (((1 : GL (dh ℓ) ℝ)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ) k k'
        * θ.write ℓ (i, k') b = θ.write ℓ (i, k) b
    simp [Matrix.one_apply]
  · rfl

omit [DecidableEq d] in
/-- Helper: the curve `τ ↦ θ.headsQK (exp (τ Γ))` has velocity `headDirQK θ Γ` at `τ = 0`. The
derivative is taken entry by entry, through the linear equivalence of the parameters with the
tuples of their components. -/
private theorem hasDerivAt_headsQK_aph (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    HasDerivAt (fun τ : ℝ => θ.headsQK fun ℓ i => expGL_aph (Γ ℓ i) τ) (headDirQK θ Γ) 0 := by
  have hprod : HasDerivAt
      (fun τ : ℝ => Params.linearEquivProd (θ.headsQK fun ℓ i => expGL_aph (Γ ℓ i) τ))
      (Params.linearEquivProd (headDirQK θ Γ)) 0 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
    · -- the embedding does not move
      exact hasDerivAt_const (0 : ℝ) θ.E
    · -- the queries are `W_Q exp(τ Γ)`, the keys `W_K exp(-τ Γ)ᵀ`, the values do not move
      refine hasDerivAt_pi.2 fun ℓ => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun p => ?_
      obtain ⟨i, k | k | k⟩ := p
      · exact hasDerivAt_sum_mul_expGL_aph (Γ ℓ i) (fun k' => θ.read ℓ a (i, Sum.inl k')) k
      · exact hasDerivAt_sum_mul_expGL_inv_aph (Γ ℓ i)
          (fun k' => θ.read ℓ a (i, Sum.inr (Sum.inl k'))) k
      · exact hasDerivAt_const (0 : ℝ) (θ.read ℓ a (i, Sum.inr (Sum.inr k)))
    · -- the writes and the readout do not move
      exact hasDerivAt_const (0 : ℝ) θ.write
    · exact hasDerivAt_const (0 : ℝ) θ.D
  -- back from the tuples of components to the parameters
  exact (LinearMap.toContinuousLinearMap
    (Params.linearEquivProd (A := Arch.attention sees χ H dh) (dIn := dIn)
      (dOut := dOut)).symm.toLinearMap).hasFDerivAt.comp_hasDerivAt 0 hprod

omit [DecidableEq d] in
/-- Helper: the curve `τ ↦ θ.headsVO (exp (τ Γ))` has velocity `headDirVO θ Γ` at `τ = 0`. -/
private theorem hasDerivAt_headsVO_aph (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    HasDerivAt (fun τ : ℝ => θ.headsVO fun ℓ i => expGL_aph (Γ ℓ i) τ) (headDirVO θ Γ) 0 := by
  have hprod : HasDerivAt
      (fun τ : ℝ => Params.linearEquivProd (θ.headsVO fun ℓ i => expGL_aph (Γ ℓ i) τ))
      (Params.linearEquivProd (headDirVO θ Γ)) 0 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
    · -- the embedding does not move
      exact hasDerivAt_const (0 : ℝ) θ.E
    · -- the queries and keys do not move, the values are `W_V exp(τ Γ)`
      refine hasDerivAt_pi.2 fun ℓ => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun p => ?_
      obtain ⟨i, k | k | k⟩ := p
      · exact hasDerivAt_const (0 : ℝ) (θ.read ℓ a (i, Sum.inl k))
      · exact hasDerivAt_const (0 : ℝ) (θ.read ℓ a (i, Sum.inr (Sum.inl k)))
      · exact hasDerivAt_sum_mul_expGL_aph (Γ ℓ i)
          (fun k' => θ.read ℓ a (i, Sum.inr (Sum.inr k'))) k
    · -- the outputs are `exp(-τ Γ) W_O`
      refine hasDerivAt_pi.2 fun ℓ => hasDerivAt_pi.2 fun p => hasDerivAt_pi.2 fun b => ?_
      obtain ⟨i, k⟩ := p
      exact hasDerivAt_sum_expGL_inv_mul_aph (Γ ℓ i) (fun k' => θ.write ℓ (i, k') b) k
    · -- the readout does not move
      exact hasDerivAt_const (0 : ℝ) θ.D
  -- back from the tuples of components to the parameters
  exact (LinearMap.toContinuousLinearMap
    (Params.linearEquivProd (A := Arch.attention sees χ H dh) (dIn := dIn)
      (dOut := dOut)).symm.toLinearMap).hasFDerivAt.comp_hasDerivAt 0 hprod

omit [DecidableEq d] [(ℓ : Fin L) → DecidableEq (dh ℓ)] in
/-- Helper: a curve `γ` of parameters of `Arch.attention` with velocity `η` at `0`, read as
parameters of `Arch.attentionPos`, has velocity `η.toPos K b` (`Params.toPos` is linear). -/
private theorem hasDerivAt_toPos_aph (γ : ℝ → Params (Arch.attention sees χ H dh) dIn dOut)
    (η : Params (Arch.attention sees χ H dh) dIn dOut) (hγ : HasDerivAt γ η 0) :
    HasDerivAt (fun τ => (γ τ).toPos K b) (η.toPos K b) 0 :=
  (LinearMap.toContinuousLinearMap
    (Params.posEquiv (sees := sees) (χ := χ) (dIn := dIn) (dOut := dOut) K
      b).toLinearMap).hasFDerivAt.comp_hasDerivAt 0 hγ

omit [DecidableEq d] in
/-- **The directions of the changes of basis between queries and keys that commute with the
kernel are flat:** if `Γ ℓ i` commutes with `K ℓ t s` for all tokens `t`, `s` such that `t` sees
`s`, then `η_{Q,i} = W_{Q,i} Γ_i`, `η_{K,i} = −W_{K,i} Γ_i^⊤` is a flat direction. -/
theorem headDirQK_toPos_mem_flat (S : Fin L → Matrix d d ℝ)
    (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
    (hΓ : ∀ ℓ i t s, sees t s → Γ ℓ i * K ℓ t s = K ℓ t s * Γ ℓ i) :
    (headDirQK θ Γ).toPos K b ∈ flat (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) := by
  -- the curve `τ ↦ θ.headsQK (exp (τ Γ))`, read with the kernel, passes through `θ` with
  -- velocity `headDirQK θ Γ`, and it preserves the function at every `τ`, since `exp (τ Γ)`
  -- commutes with the kernel at the seen pairs
  refine mem_flat_of_hasDerivAt' (θ.toPos K b)
    (fun τ => (θ.headsQK fun ℓ i => expGL_aph (Γ ℓ i) τ).toPos K b) ((headDirQK θ Γ).toPos K b)
    (hasDerivAt_toPos_aph K b _ _ (hasDerivAt_headsQK_aph θ Γ)) ?_
    (Filter.Eventually.of_forall fun τ x => eval_headsQK_toPos K b θ _
      (fun ℓ i t s hts => expGL_commute_aph (Γ ℓ i) (K ℓ t s) (hΓ ℓ i t s hts) τ) S x)
  show (θ.headsQK fun ℓ i => expGL_aph (Γ ℓ i) 0).toPos K b = θ.toPos K b
  rw [headsQK_expGL_zero_aph]

omit [DecidableEq d] in
/-- **The directions of the changes of basis between values and outputs are flat**, for every
kernel and bias. -/
theorem headDirVO_toPos_mem_flat (S : Fin L → Matrix d d ℝ)
    (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    (headDirVO θ Γ).toPos K b ∈ flat (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) := by
  -- the curve `τ ↦ θ.headsVO (exp (τ Γ))`, read with the kernel, passes through `θ` with
  -- velocity `headDirVO θ Γ`, and it preserves the function at every `τ`
  refine mem_flat_of_hasDerivAt' (θ.toPos K b)
    (fun τ => (θ.headsVO fun ℓ i => expGL_aph (Γ ℓ i) τ).toPos K b) ((headDirVO θ Γ).toPos K b)
    (hasDerivAt_toPos_aph K b _ _ (hasDerivAt_headsVO_aph θ Γ)) ?_
    (Filter.Eventually.of_forall fun τ x => eval_headsVO_toPos K b θ _ S x)
  show (θ.headsVO fun ℓ i => expGL_aph (Γ ℓ i) 0).toPos K b = θ.toPos K b
  rw [headsVO_expGL_zero_aph]

end Skips
