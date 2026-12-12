import SkipsLean.Symmetry.AttentionPosHeads
import SkipsLean.Symmetry.InsideBlocksKinds

/-!
# Attention blocks with a position kernel: the symmetries inside the heads, as curves

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 2, "The layer symmetries": for an invertible `Γ` that commutes with
the position kernel, `(W_Q, W_K) ↦ (W_Q Γ, W_K Γ^{−⊤})` keeps every score, and
`(W_V, W_O) ↦ (W_V Γ', Γ'^{−1} W_O)` keeps every output; "a head has layer symmetries of
dimension `c_R + d_h²`".

Here these symmetries are put in the form `InsideBlocks` (`Symmetry/InsideBlocks.lean`: a curve
of parameters through `θ` that keeps `E`, `D` and the map of every block), which the upper
bounds for networks with two kinds of block use (`Symmetry/InsideBlocksSum.lean`), for
`Arch.attentionPos sees χ H dh K b` at the parameter `θ.toPos K b`:

* `insideBlocks_headDirQK_toPos`: the direction `headDirQK θ Γ`, when every `Γ ℓ i` commutes with
  `K ℓ t s` whenever `t` sees `s`;
* `insideBlocks_headDirVO_toPos`: the direction `headDirVO θ Γ'`, for every `Γ'`;
* `attnPos_part`: under the rank conditions on the queries and the values, if every matrix that
  commutes with `R ℓ` commutes with `K ℓ t s` whenever `t` sees `s`, these directions span a
  space of dimension `∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, `c_ℓ` the dimension of the commutant of `R ℓ`,
  in which a direction whose read of a block is `0` has the write of that block `0`.
The twins without a kernel: `insideBlocks_headDirQK`, `insideBlocks_headDirVO`
(`Symmetry/InsideBlocksKinds.lean`) and `attn_part_ubt` (`Dimension/UpperBoundTransformer.lean`).
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

section HeadCurvesIbp

variable (θ : Params (Arch.attention sees χ H dh) dIn dOut)


/-- Helper: the attention weights only read the scores of the pairs `t`, `s` such that `t` sees
`s`. -/
private theorem attnWeights_congr_ibp {Z Z' : Matrix T T ℝ}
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
private theorem headsQK_query_ibp (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
        * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the key matrices of `θ.headsQK Kq` are `W_{K,i} Kq_i^{-⊤}`. -/
private theorem headsQK_key_ibp (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
        * (((Kq ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)ᵀ := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the value matrices of `θ.headsQK Kq` are those of `θ`. -/
private theorem headsQK_value_ibp (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the query matrices of `θ.headsVO Kv` are those of `θ`. -/
private theorem headsVO_query_ibp (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k)) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the key matrices of `θ.headsVO Kv` are those of `θ`. -/
private theorem headsVO_key_ibp (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the value matrices of `θ.headsVO Kv` are `W_{V,i} Kv_i`. -/
private theorem headsVO_value_ibp (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
        * (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the output matrices of `θ.headsVO Kv` are `Kv_i^{-1} W_{O,i}`. -/
private theorem headsVO_output_ibp (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).write ℓ).submatrix (fun k : dh ℓ => (i, k)) id
      = (((Kv ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)
        * (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id := by
  ext k b
  rfl

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the score with the moved query `q Kq` and the moved key `k Kq^{-⊤}` is the old one,
when `Kq` commutes with the kernel `M`: `(q Kq) M (Kq^{-1} kᵀ) = q (Kq M Kq^{-1}) kᵀ = q M kᵀ`. -/
private theorem dotProduct_conj_ibp {n : Type*} [Fintype n] [DecidableEq n] (G : GL n ℝ)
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
private theorem attnWeights_posScores_conj_ibp {n : Type*} [Fintype n] [DecidableEq n]
    (G : GL n ℝ) (Kn : T → T → Matrix n n ℝ)
    (hG : ∀ t s, sees t s → (G : Matrix n n ℝ) * Kn t s = Kn t s * (G : Matrix n n ℝ))
    (c : ℝ) (bb : T → T → ℝ) (h : Matrix T d ℝ) (WQ WK : Matrix d n ℝ) :
    attnWeights sees (posScores c Kn bb (h * (WQ * (G : Matrix n n ℝ)))
        (h * (WK * ((G⁻¹ : GL n ℝ) : Matrix n n ℝ)ᵀ)))
      = attnWeights sees (posScores c Kn bb (h * WQ) (h * WK)) := by
  -- only the scores of the seen pairs enter, and there they agree
  apply attnWeights_congr_ibp
  intro t s hts
  simp only [posScores, Matrix.of_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul (h * WQ),
    Matrix.mul_apply_eq_vecMul (h * WK), dotProduct_conj_ibp G (Kn t s) (hG t s hts)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a change of basis between queries and keys that commutes with the kernel at the seen
pairs leaves the output of every block with a position kernel unchanged. -/
private theorem block_headsQK_ibp (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ)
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
  rw [headsQK_query_ibp, headsQK_key_ibp, headsQK_value_ibp,
    attnWeights_posScores_conj_ibp (Kq ℓ i) (K ℓ) (hK ℓ i)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the change of basis between values and outputs leaves the output of every block with
a position kernel unchanged: `W_{V,i} Kv Kv^{-1} W_{O,i} = W_{V,i} W_{O,i}`. -/
private theorem block_headsVO_ibp (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L)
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
  rw [headsVO_query_ibp, headsVO_key_ibp, headsVO_value_ibp, headsVO_output_ibp, hVO]


/-- Helper (the private `expGL_ath` of `Symmetry/AttentionHeads.lean`): the change of basis
`exp (τ X)`, an element of `GL n ℝ` with inverse `exp (-τ X)`. -/
private noncomputable def expGL_ibp {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ)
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
private theorem expGL_zero_ibp {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    expGL_ibp X 0 = 1 :=
  Units.ext (by simp [expGL_ibp])

/-- Helper: if `X` commutes with `M`, so does `exp (τ X)`. -/
private theorem expGL_commute_ibp {n : Type*} [Fintype n] [DecidableEq n] (X M : Matrix n n ℝ)
    (hX : X * M = M * X) (τ : ℝ) :
    (expGL_ibp X τ : Matrix n n ℝ) * M = M * (expGL_ibp X τ : Matrix n n ℝ) :=
  -- `τ X` commutes with `M`, hence so does its exponential (a limit of polynomials in `τ X`)
  (((show Commute X M from hX).smul_left τ).exp_left).eq

/-- Helper: the entry `(a, b)` of `exp (τ X)` has derivative `X a b` at `τ = 0`. The derivative
only sees the topology, so it may be computed with the operator norm, under which matrices form a
Banach algebra: there the derivative of `exp (τ X)` is `exp (τ X) X`, which is `X` at `τ = 0`. -/
private theorem hasDerivAt_exp_entry_ibp {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (a b : n) :
    HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • X) a b) (X a b) 0 := by
  have h := open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h' : HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • X)) X 0 := h
  -- entry by entry
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h' a) b

/-- Helper: `τ ↦ ∑_{k'} c_{k'} exp(τ X)_{k' k}` has derivative `∑_{k'} c_{k'} X_{k' k}` at `0`. -/
private theorem hasDerivAt_sum_mul_expGL_ibp {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (c : n → ℝ) (k : n) :
    HasDerivAt (fun τ => ∑ k', c k' * (expGL_ibp X τ : Matrix n n ℝ) k' k)
      (∑ k', c k' * X k' k) 0 :=
  HasDerivAt.fun_sum fun k' _ => (hasDerivAt_exp_entry_ibp X k' k).const_mul (c k')

/-- Helper: `τ ↦ ∑_{k'} c_{k'} (exp(τ X)⁻¹)_{k k'}` has derivative `-∑_{k'} c_{k'} X_{k k'}` at
`0`, since `exp(τ X)⁻¹ = exp(-τ X)`. -/
private theorem hasDerivAt_sum_mul_expGL_inv_ibp {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (c : n → ℝ) (k : n) :
    HasDerivAt (fun τ => ∑ k', c k' * (((expGL_ibp X τ)⁻¹ : GL n ℝ) : Matrix n n ℝ) k k')
      (-∑ k', c k' * X k k') 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k' _ =>
    (hasDerivAt_exp_entry_ibp (-X) k k').const_mul (c k')
  refine h.congr_deriv ?_
  simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Helper: `τ ↦ ∑_{k'} (exp(τ X)⁻¹)_{k k'} c_{k'}` has derivative `-∑_{k'} X_{k k'} c_{k'}` at
`0`. -/
private theorem hasDerivAt_sum_expGL_inv_mul_ibp {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (c : n → ℝ) (k : n) :
    HasDerivAt (fun τ => ∑ k', (((expGL_ibp X τ)⁻¹ : GL n ℝ) : Matrix n n ℝ) k k' * c k')
      (-∑ k', X k k' * c k') 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k' _ =>
    (hasDerivAt_exp_entry_ibp (-X) k k').mul_const (c k')
  refine h.congr_deriv ?_
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the curve `τ ↦ θ.headsQK (exp (τ Γ))` passes through `θ` at `τ = 0`. -/
private theorem headsQK_expGL_zero_ibp (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    θ.headsQK (fun ℓ i => expGL_ibp (Γ ℓ i) 0) = θ := by
  simp only [expGL_zero_ibp]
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
private theorem headsVO_expGL_zero_ibp (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    θ.headsVO (fun ℓ i => expGL_ibp (Γ ℓ i) 0) = θ := by
  simp only [expGL_zero_ibp]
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
private theorem hasDerivAt_headsQK_ibp (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    HasDerivAt (fun τ : ℝ => θ.headsQK fun ℓ i => expGL_ibp (Γ ℓ i) τ) (headDirQK θ Γ) 0 := by
  have hprod : HasDerivAt
      (fun τ : ℝ => Params.linearEquivProd (θ.headsQK fun ℓ i => expGL_ibp (Γ ℓ i) τ))
      (Params.linearEquivProd (headDirQK θ Γ)) 0 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
    · -- the embedding does not move
      exact hasDerivAt_const (0 : ℝ) θ.E
    · -- the queries are `W_Q exp(τ Γ)`, the keys `W_K exp(-τ Γ)ᵀ`, the values do not move
      refine hasDerivAt_pi.2 fun ℓ => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun p => ?_
      obtain ⟨i, k | k | k⟩ := p
      · exact hasDerivAt_sum_mul_expGL_ibp (Γ ℓ i) (fun k' => θ.read ℓ a (i, Sum.inl k')) k
      · exact hasDerivAt_sum_mul_expGL_inv_ibp (Γ ℓ i)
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
private theorem hasDerivAt_headsVO_ibp (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    HasDerivAt (fun τ : ℝ => θ.headsVO fun ℓ i => expGL_ibp (Γ ℓ i) τ) (headDirVO θ Γ) 0 := by
  have hprod : HasDerivAt
      (fun τ : ℝ => Params.linearEquivProd (θ.headsVO fun ℓ i => expGL_ibp (Γ ℓ i) τ))
      (Params.linearEquivProd (headDirVO θ Γ)) 0 := by
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
    · -- the embedding does not move
      exact hasDerivAt_const (0 : ℝ) θ.E
    · -- the queries and keys do not move, the values are `W_V exp(τ Γ)`
      refine hasDerivAt_pi.2 fun ℓ => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun p => ?_
      obtain ⟨i, k | k | k⟩ := p
      · exact hasDerivAt_const (0 : ℝ) (θ.read ℓ a (i, Sum.inl k))
      · exact hasDerivAt_const (0 : ℝ) (θ.read ℓ a (i, Sum.inr (Sum.inl k)))
      · exact hasDerivAt_sum_mul_expGL_ibp (Γ ℓ i)
          (fun k' => θ.read ℓ a (i, Sum.inr (Sum.inr k'))) k
    · -- the outputs are `exp(-τ Γ) W_O`
      refine hasDerivAt_pi.2 fun ℓ => hasDerivAt_pi.2 fun p => hasDerivAt_pi.2 fun b => ?_
      obtain ⟨i, k⟩ := p
      exact hasDerivAt_sum_expGL_inv_mul_ibp (Γ ℓ i) (fun k' => θ.write ℓ (i, k') b) k
    · -- the readout does not move
      exact hasDerivAt_const (0 : ℝ) θ.D
  -- back from the tuples of components to the parameters
  exact (LinearMap.toContinuousLinearMap
    (Params.linearEquivProd (A := Arch.attention sees χ H dh) (dIn := dIn)
      (dOut := dOut)).symm.toLinearMap).hasFDerivAt.comp_hasDerivAt 0 hprod

omit [DecidableEq d] [(ℓ : Fin L) → DecidableEq (dh ℓ)] in
/-- Helper: a curve `γ` of parameters of `Arch.attention` with velocity `η` at `0`, read as
parameters of `Arch.attentionPos`, has velocity `η.toPos K b` (`Params.toPos` is linear). -/
private theorem hasDerivAt_toPos_ibp (γ : ℝ → Params (Arch.attention sees χ H dh) dIn dOut)
    (η : Params (Arch.attention sees χ H dh) dIn dOut) (hγ : HasDerivAt γ η 0) :
    HasDerivAt (fun τ => (γ τ).toPos K b) (η.toPos K b) 0 :=
  (LinearMap.toContinuousLinearMap
    (Params.posEquiv (sees := sees) (χ := χ) (dIn := dIn) (dOut := dOut) K
      b).toLinearMap).hasFDerivAt.comp_hasDerivAt 0 hγ

end HeadCurvesIbp

section HeadSpaceIbp

variable (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)

/-- Helper (the twin's `headDirQKLin_uba`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  toFun := headDirQK θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib, neg_add]
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]

/-- Helper (the twin's `headDirVOLin_uba`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  toFun := headDirVO θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.add_write, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, neg_add]
    · simp [headDirVO]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

/-- Helper: the inclusion of the families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into
all families of `d_h × d_h` matrices. -/
private def commIncl_ibp :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the inclusion of the commuting families is injective. -/
private theorem commIncl_injective_ibp : Function.Injective (commIncl_ibp (H := H) R) :=
  fun _ _ h => funext fun ℓ => funext fun i => Subtype.ext (congrFun (congrFun h ℓ) i)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form a space of dimension
`∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_ibp :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

/-- Helper: the head directions with a position kernel, `(Γ, Γ') ↦ headDirQK θ Γ + headDirVO θ Γ'`
read as parameters of `Arch.attentionPos`, for `Γ ℓ i ∈ C(R ℓ)`. -/
private noncomputable def headLin_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) →ₗ[ℝ]
      Params (Arch.attentionPos sees χ H dh K b) dIn dOut :=
  (Params.posEquiv K b).toLinearMap ∘ₗ
    ((headDirQKLin_ibp θ).coprod (headDirVOLin_ibp θ)) ∘ₗ
      (commIncl_ibp R).prodMap LinearMap.id

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the value of `headLin_ibp`. -/
private theorem headLin_apply_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (p : (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) :
    headLin_ibp K b R θ p = (headDirQK θ (commIncl_ibp R p.1) + headDirVO θ p.2).toPos K b :=
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: `toPos` is additive. -/
private theorem toPos_add_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (x y : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (x + y).toPos K b = x.toPos K b + y.toPos K b :=
  (Params.posEquiv K b).map_add x y

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the change-of-basis direction at `θ.toPos K b` is that at `θ`, read with the
kernel. -/
private theorem cobDir_toPos_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (X : Fin (L + 1) → Matrix d d ℝ) :
    cobDir (θ.toPos K b) X = (cobDir θ X).toPos K b := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [cobDir, Params.toPos_E, Params.toPos_read, Params.toPos_write, Params.toPos_D]

omit [DecidableEq d] in
/-- Helper: the head directions are flat when `hcomm` holds: `Γ ℓ i ∈ C(R ℓ)` commutes with the
kernel at the seen pairs. -/
private theorem headLin_mem_flat_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (S : Fin L → Matrix d d ℝ)
    (p : (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) :
    headLin_ibp K b R θ p ∈ flat (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) := by
  rw [headLin_apply_ibp, toPos_add_ibp]
  exact Submodule.add_mem _
    (headDirQK_toPos_mem_flat K b θ S _ fun ℓ i t s hts => hcomm ℓ _ (p.1 ℓ i).2 t s hts)
    (headDirVO_toPos_mem_flat K b θ S p.2)

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the head directions leave `E` alone. -/
private theorem headLin_E_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (p : (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) :
    (headLin_ibp K b R θ p).E = 0 := by
  rw [headLin_apply_ibp, Params.toPos_E]
  exact add_zero (0 : Matrix dIn d ℝ)

/-- Helper (the private `cancel_left_of_rank_ubs` of `Residual/UpperBoundSymmetries.lean`): a
matrix `M` of rank equal to its number of columns cancels on the left. -/
private theorem cancel_left_of_rank_ibp {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ} (h : M * X = M * Y) : X = Y := by
  -- `v ↦ M v` is injective: `rank M + dim ker M = card n`
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [Matrix.rank] at hM
    omega
  -- compare `X` and `Y` column by column
  ext i j
  have hcol : M.mulVecLin (fun l => X l j) = M.mulVecLin (fun l => Y l j) := by
    funext p
    have := congrFun (congrFun h p) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (hinj hcol) i

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the twin's `headDirLin_injective_uba`): if the query and the value matrix of every
head have rank `d_h`, the direction `headDirQK θ Γ + headDirVO θ Γ'` determines `Γ` and `Γ'`. -/
private theorem headDirLin_injective_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    Function.Injective ((headDirQKLin_ibp θ).coprod (headDirVOLin_ibp θ)) := by
  rintro ⟨Γ, Γ'⟩ ⟨Δ, Δ'⟩ h
  have h' : headDirQK θ Γ + headDirVO θ Γ' = headDirQK θ Δ + headDirVO θ Δ' := h
  -- the entry `(a, p)` of the read of block `ℓ`
  have hr : ∀ ℓ a p, (headDirQK θ Γ + headDirVO θ Γ').read ℓ a p
      = (headDirQK θ Δ + headDirVO θ Δ').read ℓ a p := fun ℓ a p => by rw [h']
  refine Prod.ext ?_ ?_ <;> funext ℓ i
  · -- the query columns of head `i`: `W_{Q,i} Γ_i = W_{Q,i} Δ_i`, and `W_{Q,i}` has rank `d_h`
    refine cancel_left_of_rank_ibp _ (hQ ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inl k)
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      add_zero] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this
  · -- the value columns of head `i`: `W_{V,i} Γ'_i = W_{V,i} Δ'_i`
    refine cancel_left_of_rank_ibp _ (hV ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inr (Sum.inr k))
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      zero_add] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: under the rank conditions on the heads, the head directions determine `(Γ, Γ')`. -/
private theorem headLin_injective_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    Function.Injective (headLin_ibp K b R θ) :=
  -- a composition of injective maps
  (Params.posEquiv K b).injective.comp ((headDirLin_injective_ibp θ hQ hV).comp
    ((commIncl_injective_ibp R).prodMap Function.injective_id))

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: if the value matrices of the heads of block `ℓ` have rank `d_h` and the read of block
`ℓ` of `headDirQK θ Γ + headDirVO θ Γ'` is `0`, its write of block `ℓ` is `0`: the value columns
of head `i` give `W_{V,i} Γ'_{ℓ,i} = 0`, so `Γ'_{ℓ,i} = 0`, and the write is `−Γ'_{ℓ,i} W_{O,i}`
at the rows of head `i`. -/
private theorem headDir_write_eq_zero_ibp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) (ℓ : Fin L)
    (h0 : (headDirQK θ Γ + headDirVO θ Γ').read ℓ = 0) :
    (headDirQK θ Γ + headDirVO θ Γ').write ℓ = 0 := by
  -- `Γ'_{ℓ,i} = 0` for every head `i` of block `ℓ`
  have hΓ : ∀ i, Γ' ℓ i = 0 := fun i => by
    refine cancel_left_of_rank_ibp _ (hV ℓ i) (Matrix.ext fun a k => ?_)
    have := congrFun (congrFun h0 a) (i, Sum.inr (Sum.inr k))
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      zero_add, Matrix.zero_apply] at this
    rw [Matrix.mul_zero, Matrix.zero_apply]
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this
  -- hence the write `−Γ'_{ℓ,i} W_{O,i}` is `0`
  ext p b
  simp [headDirQK, headDirVO, hΓ]
end HeadSpaceIbp

omit [DecidableEq d] in
/-- **The changes of basis of the queries and keys are symmetries inside the blocks,** when
`Γ ℓ i` commutes with the position kernel at every pair of tokens in use. -/
theorem insideBlocks_headDirQK_toPos (θ : Params (Arch.attention sees χ H dh) dIn dOut)
    (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
    (hΓ : ∀ ℓ i t s, sees t s → Γ ℓ i * K ℓ t s = K ℓ t s * Γ ℓ i) :
    InsideBlocks (Arch.attentionPos sees χ H dh K b) (θ.toPos K b)
      ((headDirQK θ Γ).toPos K b) := by
  -- the curve `τ ↦ θ.headsQK (exp (τ Γ))`, read with the kernel: through `θ.toPos K b`, with
  -- velocity `(headDirQK θ Γ).toPos K b`
  refine ⟨fun τ => (θ.headsQK fun ℓ i => expGL_ibp (Γ ℓ i) τ).toPos K b, ?_,
    hasDerivAt_toPos_ibp K b _ _ (hasDerivAt_headsQK_ibp θ Γ), ?_⟩
  · show (θ.headsQK fun ℓ i => expGL_ibp (Γ ℓ i) 0).toPos K b = θ.toPos K b
    rw [headsQK_expGL_zero_ibp]
  -- it keeps `E`, `D`, and the map of every block, since `exp (τ Γ)` commutes with the kernel
  refine Filter.Eventually.of_forall fun τ => ⟨?_, ?_, fun ℓ n => ?_⟩
  · rw [Params.toPos_E, Params.toPos_E]
    rfl
  · rw [Params.toPos_D, Params.toPos_D]
    rfl
  · have hb := block_headsQK_ibp K b θ (fun ℓ i => expGL_ibp (Γ ℓ i) τ)
      (fun ℓ i t s hts => expGL_commute_ibp (Γ ℓ i) (K ℓ t s) (hΓ ℓ i t s hts) τ) ℓ n
    exact hb

omit [DecidableEq d] in
/-- **The changes of basis of the values and outputs are symmetries inside the blocks,** with
any position kernel. -/
theorem insideBlocks_headDirVO_toPos (θ : Params (Arch.attention sees χ H dh) dIn dOut)
    (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    InsideBlocks (Arch.attentionPos sees χ H dh K b) (θ.toPos K b)
      ((headDirVO θ Γ).toPos K b) := by
  -- the curve `τ ↦ θ.headsVO (exp (τ Γ))`, read with the kernel: through `θ.toPos K b`, with
  -- velocity `(headDirVO θ Γ).toPos K b`
  refine ⟨fun τ => (θ.headsVO fun ℓ i => expGL_ibp (Γ ℓ i) τ).toPos K b, ?_,
    hasDerivAt_toPos_ibp K b _ _ (hasDerivAt_headsVO_ibp θ Γ), ?_⟩
  · show (θ.headsVO fun ℓ i => expGL_ibp (Γ ℓ i) 0).toPos K b = θ.toPos K b
    rw [headsVO_expGL_zero_ibp]
  -- it keeps `E`, `D`, and the map of every block
  refine Filter.Eventually.of_forall fun τ => ⟨?_, ?_, fun ℓ n => ?_⟩
  · rw [Params.toPos_E, Params.toPos_E]
    rfl
  · rw [Params.toPos_D, Params.toPos_D]
    rfl
  · have hb := block_headsVO_ibp K b θ (fun ℓ i => expGL_ibp (Γ ℓ i) τ) ℓ n
    exact hb

omit [DecidableEq d] in
/-- **The space of the symmetries inside the heads, with a position kernel:** if every matrix
that commutes with `R ℓ` commutes with `K ℓ t s` whenever `t` sees `s`, and the query and value
matrices of every head have rank `d_h`, the directions of the changes of basis inside the heads
span a space of directions of symmetries inside the blocks, of dimension
`∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, in which a direction whose read of a block is `0` has the write of
that block `0`. -/
theorem attnPos_part (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    ∃ V : Submodule ℝ (Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut),
      V ≤ Submodule.span ℝ
        {η | InsideBlocks (Arch.attentionPos sees χ H dh K b) (θ.toPos K b) η} ∧
      (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
      Module.finrank ℝ V
        = ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  refine ⟨LinearMap.range (headLin_ibp K b R θ), ?_, ?_, ?_⟩
  · -- each of the two summands is a direction of a symmetry inside the blocks
    rintro _ ⟨p, rfl⟩
    rw [headLin_apply_ibp, toPos_add_ibp]
    exact Submodule.add_mem _
      (Submodule.subset_span (insideBlocks_headDirQK_toPos K b θ _
        fun ℓ i t s hts => hcomm ℓ _ (p.1 ℓ i).2 t s hts))
      (Submodule.subset_span (insideBlocks_headDirVO_toPos K b θ p.2))
  · -- a direction whose read of a block is `0` has the write of that block `0`
    rintro _ ⟨p, rfl⟩ ℓ h0
    rw [headLin_apply_ibp, Params.toPos_read] at h0
    rw [headLin_apply_ibp, Params.toPos_write]
    exact headDir_write_eq_zero_ibp θ hV _ _ ℓ h0
  · -- the map `(Γ, Γ') ↦ (headDirQK θ Γ + headDirVO θ Γ').toPos K b` is injective
    rw [LinearMap.finrank_range_of_inj (headLin_injective_ibp K b R θ hQ hV), finrank_heads_ibp]

end Skips
