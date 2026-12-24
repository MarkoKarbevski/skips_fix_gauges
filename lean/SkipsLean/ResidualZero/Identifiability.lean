import SkipsLean.ResidualZero.Theorem
import SkipsLean.ResidualZero.Attention
import SkipsLean.Lossless.RMSNormZero
import SkipsLean.Residual.LocalIdentifiabilityTransformer
import SkipsLean.Residual.LocalIdentifiabilityTransformerPosGated

/-!
# Residual networks under pre-RMSNorm with `ε = 0` are locally identifiable up to their symmetries

Paper (skips paper), Corollary 4.9, and the corollary "Residual networks are locally identifiable"
of the extended abstract, for `ε = 0`, where a change of basis may also change the scale:
`G = c Q`, `c > 0`, `Q` orthogonal, acts on the writes by `G` and on the reads by `Q⁻¹`, and `N_0`
loses the scale (`Symmetry/Normalized.lean`).

At almost all weights `θ` of the residual network, all weights `θ'` near `θ` with the same function
come from `θ` by symmetries inside the blocks and by one such change of basis, the same at all
hidden states, all near the identity. "The same function" asks for equal outputs only at the inputs
at which both networks are defined (`inputsDefined`, `Lossless/RMSNormZero.lean`).

The proof is that of `ε > 0` (`Residual/LocalIdentifiabilityTransformer.lean`): the symmetries have
the dimension `g + s`, `g = d(d-1)/2 + 1`, at almost all weights the Jacobian on some batch of
inputs at which the network is defined has the rank `P - g - s` (`ResidualZero/`), and near such
weights the outputs on this batch are analytic. So the orbit of the symmetries fills the level set
of the outputs on this batch near `θ`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

section Helpers

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ : ℝ → ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: the two parts of the parameters of a network of `A.sum B` (copies of the private
helpers of `Residual/LocalIdentifiabilityTransformer.lean`) -/

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `sumOf_cob_lit`): the change of basis of the hidden states acts part by
part. -/
private theorem sumOf_cob_idz {A B : Arch T d L} (a : Params A dIn dOut) (b' : Params B dIn dOut)
    (G G' : Fin (L + 1) → GL d ℝ) :
    Params.sumOf (a.cob G G') (b'.cob G G') = (Params.sumOf a b').cob G G' := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · ext k p
    rcases p with j | j <;> rfl
  · ext p k
    rcases p with i | i <;> rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the first part of `Params.sumOf a b` is `a`. -/
private theorem sumFst_sumOf_idz {A B : Arch T d L} (a : Params A dIn dOut)
    (b' : Params B dIn dOut) : (Params.sumOf a b').sumFst = a := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · ext k j
    rfl
  · ext j k
    rfl

/-- Helper (the private `sumOfLin_lit`): `(a, b) ↦ Params.sumOf a b` is linear. -/
private noncomputable def sumOfLin_idz {A B : Arch T d L} :
    (Params A dIn dOut × Params B dIn dOut) →ₗ[ℝ] Params (A.sum B) dIn dOut where
  toFun p := Params.sumOf p.1 p.2
  map_add' p q := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
    · ext k j
      rcases j with j | j <;> rfl
    · ext j k
      rcases j with j | j <;> rfl
  map_smul' c p := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
    · ext k j
      rcases j with j | j <;> rfl
    · ext j k
      rcases j with j | j <;> rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- Helper (the private `eval_eq_of_blocks_lit`): two parameters with the same `E`, the same `D`
and the same output of every block on every hidden state compute the same function. -/
private theorem eval_eq_of_blocks_idz {A : Arch T d L} (θ₁ θ₂ : Params A dIn dOut)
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

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- Helper (the private `eval_sumOf_lit`): two networks of `A.sum B` whose first parts have the
same `E` and `D`, and whose two parts have the same output of every block on every hidden state,
compute the same function. -/
private theorem eval_sumOf_idz {A B : Arch T d L} (a a' : Params A dIn dOut)
    (b₁ b₁' : Params B dIn dOut) (hE : a'.E = a.E) (hD : a'.D = a.D)
    (hA : ∀ ℓ (h : Matrix T d ℝ),
      A.f ℓ (h * a'.read ℓ) * a'.write ℓ = A.f ℓ (h * a.read ℓ) * a.write ℓ)
    (hB : ∀ ℓ (h : Matrix T d ℝ),
      B.f ℓ (h * b₁'.read ℓ) * b₁'.write ℓ = B.f ℓ (h * b₁.read ℓ) * b₁.write ℓ)
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    eval (A.sum B) S (Params.sumOf a' b₁') x = eval (A.sum B) S (Params.sumOf a b₁) x := by
  refine eval_eq_of_blocks_idz (Params.sumOf a b₁) (Params.sumOf a' b₁') hE hD
    (fun ℓ h => ?_) S x
  -- the block of the sum is the sum of the blocks
  rw [f_sum_mul, f_sum_mul]
  exact congrArg₂ (· + ·) (hA ℓ h) (hB ℓ h)

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_rescale_lit`): the rescaling of the values by `c ≠ 0` keeps the
map of every gated block: hidden unit `i` contributes `σ(z_i) (c⁻¹ u_i) (c a_i) = σ(z_i) u_i a_i`.
-/
private theorem block_rescale_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut) (c : ∀ ℓ, hid ℓ → ℝ)
    (hc : ∀ ℓ i, c ℓ i ≠ 0) (ℓ : Fin L) (n : Matrix T d ℝ) :
    (Arch.gated σ χ hid).f ℓ (n * (θ.rescale c).read ℓ) * (θ.rescale c).write ℓ
      = (Arch.gated σ χ hid).f ℓ (n * θ.read ℓ) * θ.write ℓ := by
  -- the gates are the same
  have hz : ∀ t i, (n * (θ.rescale c).read ℓ) t (Sum.inl i) = (n * θ.read ℓ) t (Sum.inl i) :=
    fun _ _ => rfl
  -- the values are divided by `c`
  have hu : ∀ t i, (n * (θ.rescale c).read ℓ) t (Sum.inr i)
      = (c ℓ i)⁻¹ * (n * θ.read ℓ) t (Sum.inr i) := by
    intro t i
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show n t j * ((c ℓ i)⁻¹ * θ.read ℓ j (Sum.inr i))
      = (c ℓ i)⁻¹ * (n t j * θ.read ℓ j (Sum.inr i))
    ring
  -- compare term by term
  ext t k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show σ ((n * (θ.rescale c).read ℓ) t (Sum.inl i)) * (n * (θ.rescale c).read ℓ) t (Sum.inr i)
      * (c ℓ i * θ.write ℓ i k)
    = σ ((n * θ.read ℓ) t (Sum.inl i)) * (n * θ.read ℓ) t (Sum.inr i) * θ.write ℓ i k
  rw [hz, hu]
  -- `c⁻¹ c = 1`
  calc _ = ((c ℓ i)⁻¹ * c ℓ i)
        * (σ ((n * θ.read ℓ) t (Sum.inl i)) * (n * θ.read ℓ) t (Sum.inr i) * θ.write ℓ i k) := by
        ring
    _ = _ := by rw [inv_mul_cancel₀ (hc ℓ i), one_mul]

/-! ### Helpers: the changes of basis inside the heads keep the map of every block with a kernel
(copies of the private helpers of `Symmetry/InsideBlocksAttentionPos.lean`) -/

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `attnWeights_congr_ibp`): the attention weights only read the scores of
the pairs `t`, `s` such that `t` sees `s`. -/
private theorem attnWeights_congr_idz {Z Z' : Matrix T T ℝ}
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
/-- Helper (the private `headsQK_query_ibp`): the query matrices of `θ.headsQK Kq` are
`W_{Q,i} Kq_i`. -/
private theorem headsQK_query_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
        * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsQK_key_ibp`): the key matrices of `θ.headsQK Kq` are
`W_{K,i} Kq_i^{-⊤}`. -/
private theorem headsQK_key_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
        * (((Kq ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)ᵀ := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsQK_value_ibp`): the value matrices of `θ.headsQK Kq` are those of
`θ`. -/
private theorem headsQK_value_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsVO_query_ibp`): the query matrices of `θ.headsVO Kv` are those of
`θ`. -/
private theorem headsVO_query_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k)) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsVO_key_ibp`): the key matrices of `θ.headsVO Kv` are those of
`θ`. -/
private theorem headsVO_key_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsVO_value_ibp`): the value matrices of `θ.headsVO Kv` are
`W_{V,i} Kv_i`. -/
private theorem headsVO_value_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
        * (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsVO_output_ibp`): the output matrices of `θ.headsVO Kv` are
`Kv_i^{-1} W_{O,i}`. -/
private theorem headsVO_output_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).write ℓ).submatrix (fun k : dh ℓ => (i, k)) id
      = (((Kv ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)
        * (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id := by
  ext k a
  rfl

/-- Helper (the private `dotProduct_conj_ibp`): the score with the moved query `q Kq` and the
moved key `k Kq^{-⊤}` is the old one, when `Kq` commutes with the kernel `M`. -/
private theorem dotProduct_conj_idz {n : Type*} [Fintype n] [DecidableEq n] (G : GL n ℝ)
    (M : Matrix n n ℝ) (hG : (G : Matrix n n ℝ) * M = M * (G : Matrix n n ℝ)) (q k : n → ℝ) :
    (q ᵥ* (G : Matrix n n ℝ)) ⬝ᵥ (M *ᵥ (k ᵥ* ((G⁻¹ : GL n ℝ) : Matrix n n ℝ)ᵀ))
      = q ⬝ᵥ (M *ᵥ k) := by
  -- move `G` to the right of the dot product and collect the matrices
  rw [Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  -- `G M G^{-1} = M G G^{-1} = M`
  rw [hG, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `attnWeights_posScores_conj_ibp`): the weights of the scores with the
queries `h W_Q G` and the keys `h W_K G^{-⊤}` are those with `h W_Q` and `h W_K`, when `G`
commutes with the kernel at the seen pairs. -/
private theorem attnWeights_posScores_conj_idz {n : Type*} [Fintype n] [DecidableEq n]
    (G : GL n ℝ) (Kn : T → T → Matrix n n ℝ)
    (hG : ∀ t s, sees t s → (G : Matrix n n ℝ) * Kn t s = Kn t s * (G : Matrix n n ℝ))
    (c : ℝ) (bb : T → T → ℝ) (h : Matrix T d ℝ) (WQ WK : Matrix d n ℝ) :
    attnWeights sees (posScores c Kn bb (h * (WQ * (G : Matrix n n ℝ)))
        (h * (WK * ((G⁻¹ : GL n ℝ) : Matrix n n ℝ)ᵀ)))
      = attnWeights sees (posScores c Kn bb (h * WQ) (h * WK)) := by
  -- only the scores of the seen pairs enter, and there they agree
  apply attnWeights_congr_idz
  intro t s hts
  simp only [posScores, Matrix.of_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul (h * WQ),
    Matrix.mul_apply_eq_vecMul (h * WK), dotProduct_conj_idz G (Kn t s) (hG t s hts)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_headsQK_ibp`): a change of basis between queries and keys that
commutes with the kernel at the seen pairs leaves the output of every block with a position kernel
unchanged. -/
private theorem block_headsQK_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ)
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
  rw [headsQK_query_idz, headsQK_key_idz, headsQK_value_idz,
    attnWeights_posScores_conj_idz (Kq ℓ i) (K ℓ) (hK ℓ i)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_headsVO_ibp`): the change of basis between values and outputs
leaves the output of every block with a position kernel unchanged:
`W_{V,i} Kv Kv^{-1} W_{O,i} = W_{V,i} W_{O,i}`. -/
private theorem block_headsVO_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (h : Matrix T d ℝ) :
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
  rw [headsVO_query_idz, headsVO_key_idz, headsVO_value_idz, headsVO_output_idz, hVO]

omit [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the private `cob_toPos_lip` of `Residual/LocalIdentifiabilityAttentionPos.lean`): the
change of basis at the hidden states commutes with reading the parameters with the kernel. -/
private theorem cob_toPos_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (G G' : Fin (L + 1) → GL d ℝ) :
    (θ.cob G G').toPos K b = (θ.toPos K b).cob G G' := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.cob, Params.toPos_E, Params.toPos_read, Params.toPos_write, Params.toPos_D]

/-! ### Helpers: the derivative of the orbit map is injective -/

/-- Helper (the private `cancel_left_of_rank_lit`): a matrix `M` of rank equal to its number of
columns cancels on the left, `M X = M Y → X = Y` (its kernel is `0` by rank–nullity). -/
private theorem cancel_left_of_rank_idz {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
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

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
  [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the private `headDir_injective_lit`): if the query and the value matrix of every head
have rank `d_h`, the direction `headDirQK θ Γ + headDirVO θ Γ'` determines `Γ` and `Γ'`. -/
private theorem headDir_injective_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    {Γ Γ' Δ Δ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ}
    (h : headDirQK θ Γ + headDirVO θ Γ' = headDirQK θ Δ + headDirVO θ Δ') :
    Γ = Δ ∧ Γ' = Δ' := by
  -- the entry `(a, p)` of the read of block `ℓ`
  have hr : ∀ ℓ a p, (headDirQK θ Γ + headDirVO θ Γ').read ℓ a p
      = (headDirQK θ Δ + headDirVO θ Δ').read ℓ a p := fun ℓ a p => by rw [h]
  refine ⟨?_, ?_⟩ <;> funext ℓ i
  · -- the query columns of head `i`: `W_{Q,i} Γ_i = W_{Q,i} Δ_i`, and `W_{Q,i}` has rank `d_h`
    refine cancel_left_of_rank_idz _ (hQ ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inl k)
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      add_zero] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this
  · -- the value columns of head `i`: `W_{V,i} Γ'_i = W_{V,i} Δ'_i`
    refine cancel_left_of_rank_idz _ (hV ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inr (Sum.inr k))
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      zero_add] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this

/-- Helper (the private `commIncl_lip`): the inclusion of the families of matrices `Γ ℓ i` of the
commutants `C(R ℓ)` into all families of `d_h × d_h` matrices. -/
private noncomputable def commIncl_idz (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →L[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Γ ℓ i => (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the private `commIncl_injective_lip`): the inclusion of the commuting families is
injective. -/
private theorem commIncl_injective_idz (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Function.Injective (commIncl_idz (H := H) R) :=
  fun _ _ h => funext fun ℓ => funext fun i => Subtype.ext (congrFun (congrFun h ℓ) i)

/-- Helper (the private `expGL_comm_lip`): if `Γ` commutes with `R`, so does `exp Γ`. -/
private theorem expGL_comm_idz {n : Type*} [Fintype n] [DecidableEq n] {Γ R : Matrix n n ℝ}
    (hΓ : Γ * R = R * Γ) : (expGL Γ : Matrix n n ℝ) * R = R * (expGL Γ : Matrix n n ℝ) :=
  -- `exp Γ` is a limit of polynomials in `Γ`
  ((show Commute Γ R from hΓ).exp_left).eq

/-! ### Helpers: neighborhoods of `0` in the chart of the symmetries (copies of the private
helpers of `Residual/LocalIdentifiabilityTransformer.lean`) -/

/-- Helper: for a continuous linear map `g` into the square matrices, the points `m` with
`exp (g m) ∈ V` form a neighborhood of `0`, when `V` is a neighborhood of `1`. -/
private theorem exp_preimage_mem_nhds_idz {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {n : Type*} [Fintype n] [DecidableEq n] (g : M →L[ℝ] Matrix n n ℝ) {V : Set (Matrix n n ℝ)}
    (hV : V ∈ 𝓝 (1 : Matrix n n ℝ)) :
    (fun m => NormedSpace.exp (g m)) ⁻¹' V ∈ 𝓝 (0 : M) := by
  -- `m ↦ exp (g m)` is continuous at `0`, with value `exp 0 = 1`
  have hc : ContinuousAt (fun m => NormedSpace.exp (g m)) 0 :=
    ContinuousAt.comp_of_eq (f := fun m => g m)
      (hasStrictFDerivAt_matrix_exp_zero (d := n)).continuousAt g.continuous.continuousAt
      (map_zero g)
  refine hc.preimage_mem_nhds ?_
  have h1 : NormedSpace.exp (g 0) = (1 : Matrix n n ℝ) := by
    rw [map_zero, NormedSpace.exp_zero]
  rw [h1]
  exact hV

omit [∀ ℓ, Fintype (H ℓ)] in
/-- Helper: for a continuous linear map `g` into the families of `d_h × d_h` matrices, the points
`m` with `exp (g m) ∈ W` (head by head) form a neighborhood of `0`, when `W` is a neighborhood of
`1`. -/
private theorem exp_heads_preimage_mem_nhds_idz {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] (g : M →L[ℝ] ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
    {W : Set (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)}
    (hW : W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) :
    (fun m => fun ℓ i => NormedSpace.exp (g m ℓ i)) ⁻¹' W ∈ 𝓝 (0 : M) := by
  -- head by head, `m ↦ exp (g m ℓ i)` is continuous at `0`, with value `exp 0 = 1`
  have hc : ContinuousAt (fun m => fun ℓ (i : H ℓ) => NormedSpace.exp (g m ℓ i)) 0 :=
    continuousAt_pi.2 fun ℓ => continuousAt_pi.2 fun i =>
      ContinuousAt.comp_of_eq (f := fun m => g m ℓ i)
        (hasStrictFDerivAt_matrix_exp_zero (d := dh ℓ)).continuousAt
        ((continuous_apply i).comp ((continuous_apply ℓ).comp g.continuous)).continuousAt
        (by simp only [map_zero, Pi.zero_apply])
  refine hc.preimage_mem_nhds ?_
  have h1 : (fun ℓ (i : H ℓ) => NormedSpace.exp (g 0 ℓ i))
      = (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) := by
    funext ℓ i
    simp only [map_zero, Pi.zero_apply, NormedSpace.exp_zero, Pi.one_apply]
  rw [h1]
  exact hW

omit [∀ ℓ, Fintype (hid ℓ)] in
/-- Helper: for a continuous linear map `g` into the families of reals, one for each hidden unit,
the points `m` with `e^{g m} ∈ W` form a neighborhood of `0`, when `W` is a neighborhood of `1`. -/
private theorem rexp_preimage_mem_nhds_idz {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (g : M →L[ℝ] ∀ ℓ, hid ℓ → ℝ) {W : Set (∀ ℓ, hid ℓ → ℝ)}
    (hW : W ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ)) :
    (fun m => fun ℓ i => Real.exp (g m ℓ i)) ⁻¹' W ∈ 𝓝 (0 : M) := by
  have hc : Continuous (fun m => fun ℓ (i : hid ℓ) => Real.exp (g m ℓ i)) :=
    continuous_pi fun ℓ => continuous_pi fun i => Real.continuous_exp.comp
      ((continuous_apply i).comp ((continuous_apply ℓ).comp g.continuous))
  refine hc.continuousAt.preimage_mem_nhds ?_
  have h1 : (fun ℓ (i : hid ℓ) => Real.exp (g 0 ℓ i)) = (1 : ∀ ℓ, hid ℓ → ℝ) := by
    funext ℓ i
    simp only [map_zero, Pi.zero_apply, Real.exp_zero, Pi.one_apply]
  rw [h1]
  exact hW

/-! ### Helpers: generic parameters (copies of the private helpers of
`Dimension/UpperBoundTransformerPosGated.lean`) -/

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `analyticOnNhd_det_upg`): the determinant of a square matrix that depends
linearly on the parameters is an analytic function of the parameters. -/
private theorem analyticOnNhd_det_idz {A : Arch T d L} {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ) :
    AnalyticOnNhd ℝ (fun θ => (Φ θ).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ =>
      analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp Φ))

/-- Helper (the private `exists_submatrix_eq_one_upg`): a matrix whose submatrix on the rows `r`
and the columns `c` (both injective) is the identity. -/
private theorem exists_submatrix_eq_one_idz {m p n : Type*} [DecidableEq n] {r : n → m}
    (hr : Function.Injective r) {c : n → p} (hc : Function.Injective c) :
    ∃ M : Matrix m p ℝ, M.submatrix r c = 1 := by
  classical
  refine ⟨Matrix.of fun a b => if ∃ x, r x = a ∧ c x = b then 1 else 0, ?_⟩
  ext x y
  simp [Matrix.one_apply, hr.eq_iff, hc.eq_iff]

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `ae_rank_read_cols_upg`): at generic parameters, `n ≤ d` distinct columns
`c` of the read of block `ℓ` form a matrix of rank `n`. -/
private theorem ae_rank_read_cols_idz {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) {n : Type*} [Fintype n] [DecidableEq n] {c : n → A.r ℓ}
    (hc : Function.Injective c) (hn : Fintype.card n ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, ((θ.read ℓ).submatrix id c).rank = Fintype.card n := by
  -- `n` rows `ρ`, and the square submatrix of the read on the rows `ρ` and the columns `c`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨M, hM⟩ := exists_submatrix_eq_one_idz ρ.injective hc
  let Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun θ => ((θ.read ℓ).submatrix id c).submatrix ρ id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- it is the identity at the parameter whose read `ℓ` is `M`, so its determinant is not
  -- identically zero, and it is nonzero almost everywhere
  have hne : ∃ θ, (Φ θ).det ≠ 0 := by
    refine ⟨⟨0, Pi.single ℓ M, 0, 0⟩, ?_⟩
    show ((Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ M ℓ).submatrix ρ c).det ≠ 0
    rw [Pi.single_eq_same, hM, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [ae_ne_zero_of_analytic μ (analyticOnNhd_det_idz Φ) hne] with θ hθ
  -- an invertible `n × n` submatrix gives rank `≥ n`, and the rank is at most the width `n`
  have h1 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank = Fintype.card n :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hθ))
  have h2 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank
      ≤ ((θ.read ℓ).submatrix id c).rank :=
    Matrix.rank_submatrix_le _ ρ id
  have h3 := Matrix.rank_le_card_width ((θ.read ℓ).submatrix id c)
  omega

omit [DecidableEq d] in
/-- Helper (the private `ae_rank_QV_upg`): at generic parameters the query matrix and the value
matrix of every head of the first part have rank `d_h`, when `d_h ≤ d`. -/
private theorem ae_rank_QV_idz {B : Arch T d L} {χ : Matrix T d ℝ → Matrix T d ℝ}
    (μ : Measure
      (Params ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).sum B) dIn dOut))
    [μ.IsAddHaarMeasure] (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, (∀ ℓ (i : H ℓ),
        ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
          = Fintype.card (dh ℓ)) ∧
      ∀ ℓ (i : H ℓ),
        ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
          = Fintype.card (dh ℓ) := by
  classical
  -- finitely many conditions, two for each head of each block
  refine (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_).and
    (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_)
  · exact ae_rank_read_cols_idz μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inl k))
      (fun _ _ h => Sum.inl_injective (Prod.mk.inj (Sum.inl_injective h)).2) (hdh ℓ)
  · exact ae_rank_read_cols_idz μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inr (Sum.inr k)))
      (fun _ _ h => Sum.inr_injective (Sum.inr_injective (Prod.mk.inj (Sum.inl_injective h)).2))
      (hdh ℓ)

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_headsQK_ath`): the change of basis between queries and keys
leaves the output of every attention block unchanged:
`W_{Q,i} K (W_{K,i} K^{-⊤})ᵀ = W_{Q,i} W_{K,i}ᵀ`. -/
private theorem block_headsQK_plain_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (K : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (h : Matrix T d ℝ) :
    (Arch.attention sees χ H dh).f ℓ (h * (θ.headsQK K).read ℓ) * (θ.headsQK K).write ℓ
      = (Arch.attention sees χ H dh).f ℓ (h * θ.read ℓ) * θ.write ℓ := by
  rw [f_attention_mul, f_attention_mul]
  unfold attentionBlock
  congr 1
  funext i
  dsimp only
  rw [headsQK_query_idz, headsQK_key_idz, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (K ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ), Units.mul_inv,
    Matrix.one_mul]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_headsVO_ath`): the change of basis between values and outputs
leaves the output of every attention block unchanged: `W_{V,i} K' K'^{-1} W_{O,i} = W_{V,i}
W_{O,i}`. -/
private theorem block_headsVO_plain_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (K : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (h : Matrix T d ℝ) :
    (Arch.attention sees χ H dh).f ℓ (h * (θ.headsVO K).read ℓ) * (θ.headsVO K).write ℓ
      = (Arch.attention sees χ H dh).f ℓ (h * θ.read ℓ) * θ.write ℓ := by
  rw [f_attention_mul, f_attention_mul]
  unfold attentionBlock
  congr 1
  funext i
  dsimp only
  rw [headsVO_value_idz, headsVO_output_idz, Matrix.mul_assoc,
    ← Matrix.mul_assoc (K ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ), Units.mul_inv, Matrix.one_mul]

/-! ### Helpers: `ε = 0`, the scale and the domain -/

omit [Fintype T] [Fintype dOut] in
/-- Helper (the private `eval_cob_residual_rmsNorm_zero_rb0` of
`Dimension/UpperBoundResidualRMSNormZero.lean`): with identity skips, the same `G = c Q` (`c > 0`,
`Q` orthogonal) at all hidden states, `G` at the writes and `Q⁻¹` at the reads, keeps the
function. -/
private theorem eval_cob_zero_idz {A : Arch T d L} (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (hA : A.χ = rmsNorm 0) (G Q : GL d ℝ) {c : ℝ} (hc : 0 < c)
    (hQ : (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ)
    (hG : (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)) :
    eval A 1 (θ.cob (fun _ => G) (fun _ => Q)) x = eval A 1 θ x := by
  -- RMSNorm with `ε = 0` loses the scale `c`: `χ (h G) = χ (h) Q`
  have hχ : ∀ (_ : Fin (L + 1)) (h : Matrix T d ℝ),
      A.χ (h * (G : Matrix d d ℝ)) = A.χ h * (Q : Matrix d d ℝ) := by
    intro _ h
    rw [hA, hG]
    exact rmsNorm_zero_mul_smul_orthogonal hc hQ h
  -- the identity skips stay `G⁻¹ I G = I`
  have hskip : cobSkip (1 : Fin L → Matrix d d ℝ) (fun _ => G) = 1 := by
    funext ℓ
    simp only [cobSkip, Pi.one_apply, Matrix.mul_one, Units.inv_mul]
  have h := eval_cob (M := 1) (θ := θ) (G := fun _ => G) (K := fun _ => Q) (x := x) hχ
  rwa [hskip] at h

/-- The invertible matrix `e^s Q`. -/
private noncomputable def scaleGL_idz (s : ℝ) (Q : GL d ℝ) : GL d ℝ where
  val := Real.exp s • (Q : Matrix d d ℝ)
  inv := Real.exp (-s) • (↑Q⁻¹ : Matrix d d ℝ)
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul, Units.mul_inv]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul, Units.inv_mul]

/-- Helper: for a continuous linear map `g` into the square matrices, the points `(s, m)` with
`e^s exp (g m) ∈ V` form a neighborhood of `0`, when `V` is a neighborhood of `1`. -/
private theorem scale_preimage_mem_nhds_idz {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (g : M →L[ℝ] Matrix d d ℝ) {V : Set (Matrix d d ℝ)} (hV : V ∈ 𝓝 (1 : Matrix d d ℝ)) :
    (fun q : ℝ × M => Real.exp q.1 • NormedSpace.exp (g q.2)) ⁻¹' V ∈ 𝓝 (0 : ℝ × M) := by
  -- `(s, m) ↦ e^s exp (g m)` is continuous at `0`, with value `1`
  have hc : ContinuousAt (fun m => NormedSpace.exp (g m)) 0 :=
    ContinuousAt.comp_of_eq (f := fun m => g m)
      (hasStrictFDerivAt_matrix_exp_zero (d := d)).continuousAt g.continuous.continuousAt
      (map_zero g)
  have h1 : NormedSpace.exp (g 0) = (1 : Matrix d d ℝ) := by
    rw [map_zero, NormedSpace.exp_zero]
  have h2 : Tendsto (fun q : ℝ × M => NormedSpace.exp (g q.2)) (𝓝 0) (𝓝 (1 : Matrix d d ℝ)) := by
    have h3 : Tendsto (fun m => NormedSpace.exp (g m)) (𝓝 0) (𝓝 (1 : Matrix d d ℝ)) := by
      rw [← h1]
      exact hc
    exact h3.comp ((continuous_snd (X := ℝ) (Y := M)).tendsto 0)
  have h4 : Tendsto (fun q : ℝ × M => Real.exp q.1) (𝓝 0) (𝓝 1) := by
    have h5 := (Real.continuous_exp.comp (continuous_fst (X := ℝ) (Y := M))).tendsto 0
    rwa [Function.comp_apply, Prod.fst_zero, Real.exp_zero] at h5
  have h6 := h4.smul h2
  rw [one_smul] at h6
  exact h6 hV

/-- The embedding and the writes of `θ`, the reads and the readout replaced by `0`. -/
private def writesLin_idz {A : Arch T d L} :
    Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun θ := ⟨θ.E, 0, θ.write, 0⟩
  map_add' _ _ := Params.ext' rfl (fun ℓ => (add_zero (0 : Matrix d (A.r ℓ) ℝ)).symm)
    (fun _ => rfl) (add_zero (0 : Matrix d dOut ℝ)).symm
  map_smul' c _ := Params.ext' rfl (fun ℓ => (smul_zero (A := Matrix d (A.r ℓ) ℝ) c).symm)
    (fun _ => rfl) (smul_zero (A := Matrix d dOut ℝ) c).symm

/-- The reads and the readout of `θ`, the embedding and the writes replaced by `0`. -/
private def readsLin_idz {A : Arch T d L} :
    Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun θ := ⟨0, θ.read, 0, θ.D⟩
  map_add' _ _ := Params.ext' (add_zero (0 : Matrix dIn d ℝ)).symm (fun _ => rfl)
    (fun ℓ => (add_zero (0 : Matrix (A.w ℓ) d ℝ)).symm) rfl
  map_smul' c _ := Params.ext' (smul_zero (A := Matrix dIn d ℝ) c).symm (fun _ => rfl)
    (fun ℓ => (smul_zero (A := Matrix (A.w ℓ) d ℝ) c).symm) rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The two halves of the weights add up to the weights. -/
private theorem writesLin_add_readsLin_idz {A : Arch T d L} (θ : Params A dIn dOut) :
    writesLin_idz θ + readsLin_idz θ = θ :=
  Params.ext' (add_zero θ.E) (fun ℓ => zero_add (θ.read ℓ)) (fun ℓ => add_zero (θ.write ℓ))
    (zero_add θ.D)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- After the change of basis `Q`, the embedding and the writes times `e^s`: this is the change of
basis `e^s Q` at the writes and `Q` at the reads. -/
private theorem scale_cob_idz {A : Arch T d L} (η : Params A dIn dOut) (s : ℝ) (Q : GL d ℝ) :
    Real.exp s • writesLin_idz (η.cob (fun _ => Q) (fun _ => Q))
        + readsLin_idz (η.cob (fun _ => Q) (fun _ => Q))
      = η.cob (fun _ => scaleGL_idz s Q) (fun _ => Q) := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · show Real.exp s • (η.E * (Q : Matrix d d ℝ)) + 0 = η.E * (Real.exp s • (Q : Matrix d d ℝ))
    rw [Matrix.mul_smul, add_zero]
  · show Real.exp s • (0 : Matrix d (A.r ℓ) ℝ) + (↑Q⁻¹ : Matrix d d ℝ) * η.read ℓ
      = (↑Q⁻¹ : Matrix d d ℝ) * η.read ℓ
    rw [smul_zero, zero_add]
  · show Real.exp s • (η.write ℓ * (Q : Matrix d d ℝ)) + 0
      = η.write ℓ * (Real.exp s • (Q : Matrix d d ℝ))
    rw [Matrix.mul_smul, add_zero]
  · show Real.exp s • (0 : Matrix d dOut ℝ) + (↑Q⁻¹ : Matrix d d ℝ) * η.D
      = (↑Q⁻¹ : Matrix d d ℝ) * η.D
    rw [smul_zero, zero_add]

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `analyticAt_params_linear_llz` of `Lossless/RMSNormZero.lean`): a linear map
of the weights is analytic. -/
private theorem analyticAt_params_linear_idz {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `analyticAt_matMul_llz`): the product of two matrix-valued maps that are
analytic at a point is analytic there. -/
private theorem analyticAt_matMul_idz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => f y * g y) y := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f y, g y)).comp₂ hf hg

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `analyticAt_rmsNorm_zero_comp_llz`): RMSNorm with `ε = 0` after a map that
is analytic at a point, where its value has no zero row. -/
private theorem analyticAt_rmsNorm_zero_comp_idz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → Matrix T d ℝ} {y : E} (hf : AnalyticAt ℝ f y)
    (h0 : ∀ t, f y t ≠ 0) : AnalyticAt ℝ (fun y => rmsNorm 0 (f y)) y :=
  (analyticAt_rmsNorm_zero (f y) h0).comp hf

omit [DecidableEq d] in
/-- Helper (the private `analyticAt_hidden_llz`): at weights at which the network is defined at `x`,
the hidden states of `x` are analytic in the weights. -/
private theorem analyticAt_hidden_idz {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : x ∈ inputsDefined A S θ) (j : Fin (L + 1)) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A S θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    simp only [hidden_zero]
    exact analyticAt_matMul_idz analyticAt_const (analyticAt_params_linear_idz
      (F := Matrix dIn d ℝ)
      { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ)
  | succ ℓ ih =>
    have hN : AnalyticAt ℝ (fun θ' => rmsNorm 0 (hidden A S θ' x ℓ.castSucc)) θ :=
      analyticAt_rmsNorm_zero_comp_idz ih (h ℓ.castSucc)
    simp only [hidden_succ, hA]
    exact (analyticAt_matMul_idz ih analyticAt_const).add (analyticAt_matMul_idz
      ((hf ℓ _ trivial).comp (analyticAt_matMul_idz hN (analyticAt_params_linear_idz
        (F := Matrix d (A.r ℓ) ℝ)
        { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ)))
      (analyticAt_params_linear_idz (F := Matrix (A.w ℓ) d ℝ)
        { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ))

omit [DecidableEq d] in
/-- Helper (the private `analyticAt_eval_llz`): at such weights the output at `x` is analytic in the
weights. -/
private theorem analyticAt_eval_idz {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : x ∈ inputsDefined A S θ) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ := by
  have hN : AnalyticAt ℝ (fun θ' => rmsNorm 0 (hidden A S θ' x (Fin.last L))) θ :=
    analyticAt_rmsNorm_zero_comp_idz (analyticAt_hidden_idz hA hf θ x h _) (h (Fin.last L))
  simp only [eval, hA]
  exact analyticAt_matMul_idz hN (analyticAt_params_linear_idz (F := Matrix d dOut ℝ)
    { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ)

omit [DecidableEq d] in
/-- Helper (the private `eventually_mem_inputsDefined_llz`): the network is defined at `x` for all
weights near such weights. -/
private theorem eventually_mem_inputsDefined_idz {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : x ∈ inputsDefined A S θ) : ∀ᶠ θ' in 𝓝 θ, x ∈ inputsDefined A S θ' := by
  refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun t => ?_
  have h1 := analyticAt_pi_iff.1 (analyticAt_hidden_idz hA hf θ x h j) t
  exact h1.continuousAt.eventually_ne (h j t)

/-! ### A family of symmetries of the dimension of the redundancy fills the level set -/

/-- `exists_mem_orbit_of_eval_eq` (`Dimension/OrbitNetwork.lean`) for `ε = 0`: let the residual
network with the weights `θ` be defined at the inputs of the batch `X`, and let the family `Φ` pass
through `θ = Φ 0`, be strictly differentiable at `0` with an injective derivative, and keep the
function. If the rank of the Jacobian on `X` is `P - dim M`, then every `θ'` near `θ` with the same
function, on the inputs at which both networks are defined, is `Φ m` with `m` near `0`. -/
private theorem exists_mem_orbit_zero_idz {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) {n : ℕ}
    {X : Fin n → Matrix T dIn ℝ} (hX : NonzeroOn A X θ)
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {Φ : M → Params A dIn dOut} {Φ' : M →L[ℝ] Params A dIn dOut}
    (hΦ : HasStrictFDerivAt Φ Φ' 0) (hΦ0 : Φ 0 = θ) (hinj : Function.Injective Φ')
    (hconst : ∀ m, ∀ x : Matrix T dIn ℝ, eval A 1 (Φ m) x = eval A 1 θ x)
    (hrk : jacobianRank A 1 X θ + Module.finrank ℝ M = Module.finrank ℝ (Params A dIn dOut)) :
    ∀ V ∈ 𝓝 (0 : M), ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined A 1 θ, x ∈ inputsDefined A 1 θ' → eval A 1 θ' x = eval A 1 θ x) →
        ∃ m ∈ V, Φ m = θ' := by
  intro V hV
  -- the outputs `F` on the batch are analytic near `θ`, hence strictly differentiable at `θ`
  have hFa : AnalyticAt ℝ (evalBatch A 1 X) θ :=
    AnalyticAt.pi fun i => analyticAt_eval_idz hA hf θ (X i) (hX i)
  have hF := hFa.hasStrictFDerivAt
  -- rank–nullity: the kernel of the Jacobian has the dimension of `M`
  have hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (evalBatch A 1 X) θ).toLinearMap)
      = Module.finrank ℝ M := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (evalBatch A 1 X) θ).toLinearMap
    have h' : jacobianRank A 1 X θ
        = Module.finrank ℝ (LinearMap.range (fderiv ℝ (evalBatch A 1 X) θ).toLinearMap) := rfl
    omega
  -- the family keeps the outputs on the batch
  have hconst' : ∀ᶠ m in 𝓝 (0 : M), evalBatch A 1 X (Φ m) = evalBatch A 1 X θ :=
    Eventually.of_forall fun m => funext fun i => hconst m (X i)
  -- the family fills the level set near `θ`
  obtain ⟨U, hU, hUV⟩ := exists_mem_orbit_of_level_set hF hΦ hΦ0 hinj hconst' hdim V hV
  -- near `θ` the networks are defined at the inputs of the batch
  have hdef : ∀ᶠ θ' in 𝓝 θ, ∀ i, X i ∈ inputsDefined A 1 θ' :=
    Filter.eventually_all.2 fun i => eventually_mem_inputsDefined_idz hA hf θ (X i) (hX i)
  exact ⟨U ∩ {θ' | ∀ i, X i ∈ inputsDefined A 1 θ'}, inter_mem hU hdef,
    fun θ' hθ' heq => hUV θ' hθ'.1 (funext fun i => heq (X i) (hX i) (hθ'.2 i))⟩

/-- The derivative at `0` of `(s, p) ↦ e^s w(Ψ p) + r(Ψ p)`, `w` and `r` linear. -/
private theorem hasStrictFDerivAt_exp_smul_add_idz {M P : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] [NormedAddCommGroup P] [NormedSpace ℝ P] {Ψ : M → P} {Ψ' : M →L[ℝ] P}
    (hΨ : HasStrictFDerivAt Ψ Ψ' 0) (w r : P →L[ℝ] P) :
    ∃ Φ' : (ℝ × M) →L[ℝ] P,
      HasStrictFDerivAt (fun q : ℝ × M => Real.exp q.1 • w (Ψ q.2) + r (Ψ q.2)) Φ' 0
        ∧ ∀ q, Φ' q = q.1 • w (Ψ 0) + (w (Ψ' q.2) + r (Ψ' q.2)) := by
  -- `q ↦ e^s` and `q ↦ Ψ p` for `q = (s, p)`
  have h1 : HasStrictFDerivAt (fun q : ℝ × M => Real.exp q.1)
      (Real.exp (0 : ℝ × M).1 • ContinuousLinearMap.fst ℝ ℝ M) 0 :=
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × M))).exp
  have hΨ' : HasStrictFDerivAt Ψ Ψ' (ContinuousLinearMap.snd ℝ ℝ M 0) := by
    rw [map_zero]
    exact hΨ
  have h2 : HasStrictFDerivAt (fun q : ℝ × M => Ψ q.2)
      (Ψ'.comp (ContinuousLinearMap.snd ℝ ℝ M)) 0 :=
    hΨ'.comp (0 : ℝ × M) (ContinuousLinearMap.snd ℝ ℝ M).hasStrictFDerivAt
  have h3 := w.hasStrictFDerivAt.comp (0 : ℝ × M) h2
  have h4 := r.hasStrictFDerivAt.comp (0 : ℝ × M) h2
  refine ⟨_, (h1.fun_smul h3).fun_add h4, fun q => ?_⟩
  show (Real.exp (0 : ℝ) • w (Ψ' q.2) + (Real.exp (0 : ℝ) • q.1) • w (Ψ 0)) + r (Ψ' q.2) = _
  rw [Real.exp_zero, one_smul, one_smul, add_comm (w (Ψ' q.2)), add_assoc]

omit [Fintype T] in
/-- **A family of symmetries, and the scale.** Let `Ψ` be a family of weights through `θ = Ψ 0`,
strictly differentiable at `0`, whose derivative moves the embedding by `E (ι p)`, `ι p`
antisymmetric, `E` of rank `d ≥ 1`. Then the family `(s, p) ↦ e^s (E, W_write) + (W_read, D)` of
`Ψ p` is strictly differentiable at `0`, and its derivative is injective if that of `Ψ` is. -/
private theorem hasStrictFDerivAt_scale_idz [Nonempty d] {A : Arch T d L} (θ : Params A dIn dOut)
    (hE : θ.E.rank = Fintype.card d) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ψ : M → Params A dIn dOut} {Ψ' : M →L[ℝ] Params A dIn dOut}
    (hΨ : HasStrictFDerivAt Ψ Ψ' 0) (hΨ0 : Ψ 0 = θ) (ι : M → antisymmetric d)
    (hι : ∀ p, (Ψ' p).E = θ.E * (ι p : Matrix d d ℝ))
    (hinj : ∀ p, Ψ' p = 0 → p = 0) :
    ∃ Φ' : (ℝ × M) →L[ℝ] Params A dIn dOut,
      HasStrictFDerivAt
        (fun q : ℝ × M => Real.exp q.1 • writesLin_idz (Ψ q.2) + readsLin_idz (Ψ q.2)) Φ' 0
        ∧ Function.Injective Φ' := by
  -- the two linear maps, as continuous linear maps
  let πw := LinearMap.toContinuousLinearMap
    (writesLin_idz (T := T) (d := d) (A := A) (dIn := dIn) (dOut := dOut))
  let πr := LinearMap.toContinuousLinearMap
    (readsLin_idz (T := T) (d := d) (A := A) (dIn := dIn) (dOut := dOut))
  -- the derivative at `(s, p)` is `s (E, W_write) + Ψ' p`
  obtain ⟨Φ', hΦ, hΦv⟩ := hasStrictFDerivAt_exp_smul_add_idz hΨ πw πr
  have hval : ∀ q : ℝ × M, Φ' q = q.1 • writesLin_idz θ + Ψ' q.2 := by
    intro q
    rw [hΦv, hΨ0]
    exact congrArg (q.1 • writesLin_idz θ + ·) (writesLin_add_readsLin_idz (Ψ' q.2))
  refine ⟨Φ', hΦ, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  rw [hval] at hq
  obtain ⟨s, p⟩ := q
  dsimp only at hq
  -- its embedding part is `E (s 1 + ι p) = 0`, so `s 1 + ι p = 0`
  have h6 : θ.E * (s • (1 : Matrix d d ℝ) + (ι p : Matrix d d ℝ))
      = θ.E * (0 : Matrix d d ℝ) := by
    have h7 := congrArg Params.E hq
    change s • θ.E + (Ψ' p).E = 0 at h7
    rw [hι] at h7
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero]
    exact h7
  have h8 : s • (1 : Matrix d d ℝ) + (ι p : Matrix d d ℝ) = 0 :=
    cancel_left_of_rank_idz θ.E hE h6
  -- the diagonal of an antisymmetric matrix vanishes, so `s = 0`
  have hs : s = 0 := by
    obtain ⟨k⟩ := (inferInstance : Nonempty d)
    have h9 := congrFun (congrFun h8 k) k
    have h10 := congrFun (congrFun (show (ι p : Matrix d d ℝ)ᵀ = -(ι p : Matrix d d ℝ)
      from (ι p).2) k) k
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h10
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h9
    linarith
  -- and then `Ψ' p = 0`, so `p = 0`
  rw [hs, zero_smul, zero_add] at hq
  rw [hs, hinj p hq]
  rfl

/-- `P` reads the weights of attention blocks as weights of `A` (with a position kernel, or as they
are): it commutes with the change of basis of the hidden states, keeps the embedding and the
readout, and the changes of basis inside the heads, the one of the queries and keys commuting with
`R`, keep the map of every block of `A`. -/
private structure IsHeadsPart_idz {χ : Matrix T d ℝ → Matrix T d ℝ} {A : Arch T d L}
    (P : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut ≃ₗ[ℝ] Params A dIn dOut)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) : Prop where
  cob : ∀ η (G G' : Fin (L + 1) → GL d ℝ), P (η.cob G G') = (P η).cob G G'
  E : ∀ η, (P η).E = η.E
  D : ∀ η, (P η).D = η.D
  block : ∀ η (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
    (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
      = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) → ∀ ℓ (h : Matrix T d ℝ),
    A.f ℓ (h * (P ((η.headsQK Kq).headsVO Kv)).read ℓ) * (P ((η.headsQK Kq).headsVO Kv)).write ℓ
      = A.f ℓ (h * (P η).read ℓ) * (P η).write ℓ

omit [Fintype dIn] [Fintype dOut] in
/-- Attention blocks with a position kernel, whose values at the seen pairs commute with the
matrices that commute with `R`. -/
private theorem isHeadsPart_pos_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    IsHeadsPart_idz (dIn := dIn) (dOut := dOut)
      (Params.posEquiv (T := T) (d := d) (sees := sees) (χ := χ) K b) R where
  cob η G G' := cob_toPos_idz K b η G G'
  E η := Params.toPos_E K b η
  D η := Params.toPos_D K b η
  block η Kq Kv hKq ℓ h := (block_headsVO_idz K b (η.headsQK Kq) Kv ℓ h).trans
    (block_headsQK_idz K b η Kq (fun ℓ i t s hts => hcomm ℓ _ (hKq ℓ i) t s hts) ℓ h)

omit [Fintype dIn] [Fintype dOut] in
/-- Attention blocks without a position encoding: `P` is the identity, and `R` is any matrix. -/
private theorem isHeadsPart_plain_idz {χ : Matrix T d ℝ → Matrix T d ℝ}
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    IsHeadsPart_idz (LinearEquiv.refl ℝ
      (Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)) R where
  cob _ _ _ := rfl
  E _ := rfl
  D _ := rfl
  block η Kq Kv _ ℓ h := (block_headsVO_plain_idz (η.headsQK Kq) Kv ℓ h).trans
    (block_headsQK_plain_idz η Kq ℓ h)

/-- **The orbit of the symmetries fills the level set near `θ`, for `ε = 0`, once for all kinds of
blocks.** The first part of the blocks is made of attention blocks: `P` reads the weights of
`Arch.attention` as weights of `A` (with a position kernel, or as they are), and the changes of
basis inside the heads that commute with `R` keep the map of every block of `A`. The second part has
the symmetries `ρ y`, `y` near `0`, with `ρ 0 = θ.sumSnd`. The symmetries are parametrized by
`(s, Z, Γ, Γ', y)`: the scale `e^s`, the orthogonal matrix `exp Z`, the changes of basis `exp Γ` and
`exp Γ'` inside the heads, and `y`. -/
private theorem exists_orbit_zero_idz [Nonempty d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {A B : Arch T d L}
    (P : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut ≃ₗ[ℝ] Params A dIn dOut)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hAP : IsHeadsPart_idz P R)
    (hAχ : (A.sum B).χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ ((A.sum B).f ℓ) Set.univ)
    (θ : Params (A.sum B) dIn dOut)
    (θA : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hθA : P θA = θ.sumFst) (hE : θA.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ), ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
      = Fintype.card (dh ℓ))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ρ : Y → Params B dIn dOut) (hρ0 : ρ 0 = θ.sumSnd)
    (ΦB : ((Fin (L + 1) → Matrix d d ℝ) × Y) →L[ℝ] Params B dIn dOut)
    (hΦB : HasStrictFDerivAt
      (fun p : (Fin (L + 1) → Matrix d d ℝ) × Y => cobExp (ρ p.2) p.1) ΦB 0)
    (hΦBi : ∀ y, (∀ ℓ, (ΦB (0, y)).read ℓ = 0) → y = 0)
    (hρ : ∀ y ℓ (h : Matrix T d ℝ), B.f ℓ (h * (ρ y).read ℓ) * (ρ y).write ℓ
      = B.f ℓ (h * θ.sumSnd.read ℓ) * θ.sumSnd.write ℓ)
    {n : ℕ} {X : Fin n → Matrix T dIn ℝ} (hX : NonzeroOn (A.sum B) X θ)
    (hrk : jacobianRank (A.sum B) 1 X θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + Module.finrank ℝ Y))
      = Module.finrank ℝ (Params (A.sum B) dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ WY ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined (A.sum B) 1 θ, x ∈ inputsDefined (A.sum B) 1 θ' →
        eval (A.sum B) 1 θ' x = eval (A.sum B) 1 θ x) →
        ∃ (c : ℝ) (G Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (y : Y),
          0 < c ∧ (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
            ∧ (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)
            ∧ (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ y ∈ WY
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf (P ((θA.headsQK Kq).headsVO Kv)) (ρ y)).cob
                (fun _ => G) (fun _ => Q) := by
  intro V hVn W hWn WY hWY
  -- the coordinates `Z` (antisymmetric), `Γ` (in the commutants), `Γ'`, `y` of `p`
  let πZ : (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × Y) →L[ℝ] Matrix d d ℝ :=
    (antisymmetric d).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let πQ : (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × Y) →L[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (commIncl_idz R).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let πV : (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × Y) →L[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let πY : (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × Y) →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  -- the embeddings `p ↦ (fun _ => Z, Γ, Γ')` and `p ↦ (fun _ => Z, y)`
  let ιA : (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × Y) →L[ℝ] (Fin (L + 1) → Matrix d d ℝ)
        × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (ContinuousLinearMap.pi fun _ : Fin (L + 1) => πZ).prod (πQ.prod πV)
  let ιB : (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × Y) →L[ℝ] (Fin (L + 1) → Matrix d d ℝ) × Y :=
    (ContinuousLinearMap.pi fun _ : Fin (L + 1) => πZ).prod πY
  -- the attention part read as weights of `A`, and the two parts put together
  let P' : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut
      →L[ℝ] Params A dIn dOut := LinearMap.toContinuousLinearMap P.toLinearMap
  have hP : ∀ η, P' η = P η := fun _ => rfl
  let Sm := LinearMap.toContinuousLinearMap (sumOfLin_idz (A := A) (B := B) (dIn := dIn)
    (dOut := dOut))
  -- the family without the scale
  let Ψ : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × Y → Params (A.sum B) dIn dOut :=
    fun p => Params.sumOf (P' (cobExpHeads θA (ιA p))) (cobExp (ρ (ιB p).2) (ιB p).1)
  -- it is strictly differentiable at `0` (chain rule)
  obtain ⟨ΦA, hΦA, hΦAv⟩ := hasStrictFDerivAt_cobExpHeads θA
  have hA0 : HasStrictFDerivAt (cobExpHeads θA) ΦA (ιA 0) := by
    rw [map_zero]
    exact hΦA
  have hB0 : HasStrictFDerivAt
      (fun p : (Fin (L + 1) → Matrix d d ℝ) × Y => cobExp (ρ p.2) p.1) ΦB (ιB 0) := by
    rw [map_zero]
    exact hΦB
  have hc := Sm.hasStrictFDerivAt.comp
    (0 : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y)
    ((P'.hasStrictFDerivAt.comp (0 : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y)
      (hA0.comp (0 : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
        × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y) ιA.hasStrictFDerivAt)).prodMk
      (hB0.comp (0 : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
        × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y) ιB.hasStrictFDerivAt))
  have hΨ : HasStrictFDerivAt Ψ (Sm.comp ((P'.comp (ΦA.comp ιA)).prod (ΦB.comp ιB))) 0 := hc
  -- it passes through `θ`
  have hΨ0 : Ψ 0 = θ := by
    show Params.sumOf (P' (cobExpHeads θA (ιA 0))) (cobExp (ρ (ιB 0).2) (ιB 0).1) = θ
    rw [map_zero, map_zero, cobExpHeads_zero, Prod.fst_zero, Prod.snd_zero, hρ0, cobExp_zero, hP,
      hθA]
    exact Params.sumOf_sumFst_sumSnd θ
  have hEθ : θ.E = θA.E := by
    rw [← hAP.E θA, hθA]
    rfl
  -- its derivative at `p` is made of its two parts
  have hS : ∀ p, Sm.comp ((P'.comp (ΦA.comp ιA)).prod (ΦB.comp ιB)) p
      = Params.sumOf (P (ΦA (ιA p))) (ΦB (ιB p)) := fun _ => rfl
  -- it moves the embedding by `E Z`
  have hιE : ∀ p, (Sm.comp ((P'.comp (ΦA.comp ιA)).prod (ΦB.comp ιB)) p).E
      = θ.E * ((p.1 : antisymmetric d) : Matrix d d ℝ) := by
    intro p
    rw [hS]
    show (P (ΦA (ιA p))).E = _
    rw [hAP.E, hΦAv, hEθ]
    show θA.E * ((p.1 : antisymmetric d) : Matrix d d ℝ) + 0 + 0 = _
    rw [add_zero, add_zero]
  -- it is injective: the embedding gives `Z`, the heads give `Γ` and `Γ'`, the second part `y`
  have hker : ∀ p, Sm.comp ((P'.comp (ΦA.comp ιA)).prod (ΦB.comp ιB)) p = 0 → p = 0 := by
    intro p hp
    have hZ : (p.1 : Matrix d d ℝ) = 0 := by
      refine cancel_left_of_rank_idz θA.E hE ?_
      rw [← hEθ, ← hιE p, hp, Matrix.mul_zero]
      rfl
    rw [hS] at hp
    have h1 : P (ΦA (ιA p)) = 0 := by
      have h := congrArg Params.sumFst hp
      rw [sumFst_sumOf_idz] at h
      exact h
    have h2 : ΦA (ιA p) = 0 := P.injective (h1.trans (map_zero P).symm)
    have h3 : ∀ ℓ, (ΦB (ιB p)).read ℓ = 0 := fun ℓ => Matrix.ext fun k j =>
      congrFun (congrFun (congrArg (fun η => η.read ℓ) hp) k) (Sum.inr j)
    have hB1 : ιB p = (0, p.2.2.2) := Prod.ext (funext fun _ => hZ) rfl
    rw [hB1] at h3
    have hy : p.2.2.2 = 0 := hΦBi _ h3
    have hA1 : ιA p = (0, commIncl_idz R p.2.1, p.2.2.1) := Prod.ext (funext fun _ => hZ) rfl
    have h4 : ΦA (0, commIncl_idz R p.2.1, p.2.2.1) = ΦA (0, 0, 0) := by
      rw [← hA1, h2]
      exact (map_zero ΦA).symm
    rw [hΦAv, hΦAv, add_assoc, add_assoc] at h4
    obtain ⟨hΓ, hΓ'⟩ := headDir_injective_idz θA hQ hV (add_left_cancel h4)
    have hΓ0 : p.2.1 = 0 := commIncl_injective_idz R (hΓ.trans (map_zero (commIncl_idz R)).symm)
    exact Prod.ext (Subtype.ext hZ) (Prod.ext hΓ0 (Prod.ext hΓ' hy))
  -- with the scale: the family `(s, p) ↦ e^s (E, W_write) + (W_read, D)` of `Ψ p`
  obtain ⟨Φ', hΦ, hinj⟩ := hasStrictFDerivAt_scale_idz θ (by rw [hEθ]; exact hE) hΨ hΨ0
    (fun p => p.1) hιE hker
  -- at `(s, p)`, it is `θ` after the symmetries inside the blocks and the change of basis
  -- `e^s exp Z` at the writes, `exp Z` at the reads
  have hform : ∀ q : ℝ × (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y),
      Real.exp q.1 • writesLin_idz (Ψ q.2) + readsLin_idz (Ψ q.2)
      = (Params.sumOf (P ((θA.headsQK fun ℓ i =>
            expGL (q.2.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
          fun ℓ i => expGL (q.2.2.2.1 ℓ i))) (ρ q.2.2.2.2)).cob
        (fun _ => scaleGL_idz q.1 (expGL (q.2.1 : Matrix d d ℝ)))
        (fun _ => expGL (q.2.1 : Matrix d d ℝ)) := by
    intro q
    rw [← scale_cob_idz, ← sumOf_cob_idz, ← hAP.cob]
    rfl
  -- the matrices `exp Z` are orthogonal
  have horth : ∀ Z : antisymmetric d,
      ((expGL (Z : Matrix d d ℝ) : GL d ℝ) : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ :=
    fun Z => exp_mem_orthogonalGroup_of_transpose_eq_neg Z.2
  -- so it keeps the function
  have hconst : ∀ q : ℝ × (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y), ∀ x : Matrix T dIn ℝ,
      eval (A.sum B) 1 (Real.exp q.1 • writesLin_idz (Ψ q.2) + readsLin_idz (Ψ q.2)) x
        = eval (A.sum B) 1 θ x := by
    intro q x
    rw [hform q, eval_cob_zero_idz _ x hAχ _ _ (Real.exp_pos q.1) (horth q.2.1) rfl]
    have h1 := eval_sumOf_idz θ.sumFst
      (P ((θA.headsQK fun ℓ i => expGL (q.2.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
          fun ℓ i => expGL (q.2.2.2.1 ℓ i))) θ.sumSnd (ρ q.2.2.2.2)
      (by rw [hAP.E, ← hθA, hAP.E]; rfl) (by rw [hAP.D, ← hθA, hAP.D]; rfl)
      (fun ℓ h => by
        rw [hAP.block θA _ _ (fun ℓ i => expGL_comm_idz (q.2.2.1 ℓ i).2) ℓ h, hθA])
      (hρ q.2.2.2.2) 1 x
    rw [Params.sumOf_sumFst_sumSnd] at h1
    exact h1
  -- the `q` form a space of dimension `1 + d (d - 1) / 2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + dim Y`
  have hdim : Module.finrank ℝ (ℝ × (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y))
      = (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + Module.finrank ℝ Y) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      finrank_antisymmetric, Module.finrank_self, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]
    ring
  -- the `q` with `e^s exp Z ∈ V`, `exp Z ∈ V`, `exp Γ, exp Γ' ∈ W`, `y ∈ WY` form a neighborhood
  -- of `0`
  have hsnd : Tendsto (fun q : ℝ × (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y) => q.2) (𝓝 0) (𝓝 0) :=
    (continuous_snd (X := ℝ) (Y := antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y)).tendsto 0
  have hV1 := hsnd (exp_preimage_mem_nhds_idz πZ hVn)
  have hV2 := scale_preimage_mem_nhds_idz πZ hVn
  have hW1 := hsnd (exp_heads_preimage_mem_nhds_idz πQ hWn)
  have hW2 := hsnd (exp_heads_preimage_mem_nhds_idz πV hWn)
  have hW3 : πY ⁻¹' WY ∈ 𝓝 (0 : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × Y) := by
    refine πY.continuous.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact hWY
  -- the orbit fills the level set near `θ`
  obtain ⟨U, hU, hUV⟩ := exists_mem_orbit_zero_idz hAχ hf θ hX hΦ
    (by
      show Real.exp 0 • writesLin_idz (Ψ 0) + readsLin_idz (Ψ 0) = θ
      rw [Real.exp_zero, one_smul, writesLin_add_readsLin_idz, hΨ0])
    hinj hconst (by rw [hdim]; exact hrk) _
    (inter_mem hV2 (inter_mem hV1 (inter_mem hW1 (inter_mem hW2 (hsnd hW3)))))
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  -- `c = e^s`, `Q = exp Z`, `G = e^s exp Z`, `Kq = exp Γ` (it commutes with `R ℓ`), `Kv = exp Γ'`
  obtain ⟨q, ⟨hqV2, hqV1, hqW1, hqW2, hqY⟩, hqθ⟩ := hUV θ' hθ' heq
  exact ⟨Real.exp q.1, scaleGL_idz q.1 (expGL (q.2.1 : Matrix d d ℝ)),
    expGL (q.2.1 : Matrix d d ℝ), fun ℓ i => expGL (q.2.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ),
    fun ℓ i => expGL (q.2.2.2.1 ℓ i), q.2.2.2.2, Real.exp_pos _, horth q.2.1, rfl, hqV2, hqV1,
    hqW1, hqW2, hqY, fun ℓ i => expGL_comm_idz (q.2.2.1 ℓ i).2, hqθ.symm.trans (hform q)⟩

/-- `exists_orbit_zero_idz` when the second part is made of MLP blocks: no symmetries inside
them. -/
private theorem exists_orbit_mlp_idz [Nonempty d] {A : Arch T d L}
    {P : Params (Arch.attention (T := T) (d := d) sees (rmsNorm 0) H dh) dIn dOut
      ≃ₗ[ℝ] Params A dIn dOut}
    {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ} (hAP : IsHeadsPart_idz P R) (hAχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (θ : Params (A.sum (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid)) dIn dOut)
    (θA : Params (Arch.attention (T := T) (d := d) sees (rmsNorm 0) H dh) dIn dOut)
    (hθA : P θA = θ.sumFst) (hE : θA.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ), ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
      = Fintype.card (dh ℓ))
    {n : ℕ} {X : Fin n → Matrix T dIn ℝ}
    (hX : NonzeroOn (A.sum (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid)) X θ)
    (hrk : jacobianRank (A.sum (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid)) 1 X θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (A.sum (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid)) dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined (A.sum (Arch.mlp σ (rmsNorm 0) hid)) 1 θ,
        x ∈ inputsDefined (A.sum (Arch.mlp σ (rmsNorm 0) hid)) 1 θ' →
        eval (A.sum (Arch.mlp σ (rmsNorm 0) hid)) 1 θ' x
          = eval (A.sum (Arch.mlp σ (rmsNorm 0) hid)) 1 θ x) →
        ∃ (c : ℝ) (G Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          0 < c ∧ (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
            ∧ (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)
            ∧ (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf (P ((θA.headsQK Kq).headsVO Kv)) θ.sumSnd).cob
                (fun _ => G) (fun _ => Q) := by
  intro V hVn W hWn
  -- the family of the second part is constant, over the space `Fin 0 → ℝ` of dimension `0`
  obtain ⟨ΦB, hΦB, -⟩ := hasStrictFDerivAt_cobExp θ.sumSnd
  have hΦB' : HasStrictFDerivAt (cobExp θ.sumSnd)
      ΦB (ContinuousLinearMap.fst ℝ (Fin (L + 1) → Matrix d d ℝ) (Fin 0 → ℝ) 0) := by
    rw [map_zero]
    exact hΦB
  have hB := hΦB'.comp (0 : (Fin (L + 1) → Matrix d d ℝ) × (Fin 0 → ℝ))
    (ContinuousLinearMap.fst ℝ (Fin (L + 1) → Matrix d d ℝ) (Fin 0 → ℝ)).hasStrictFDerivAt
  obtain ⟨U, hU, hUV⟩ := exists_orbit_zero_idz P R hAP hAχ
    (fun ℓ => analyticOnNhd_f_sum (hf ℓ) (analyticOnNhd_f_mlp hσ ℓ)) θ θA hθA hE hQ hV
    (Y := Fin 0 → ℝ) (fun _ => θ.sumSnd) rfl _ hB (fun y _ => Subsingleton.elim _ _)
    (fun _ _ _ => rfl) hX (by rw [Module.finrank_fin_fun, add_zero]; exact hrk) V hVn W hWn
    Set.univ univ_mem
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  obtain ⟨c, G, Q, Kq, Kv, -, h1, h2, h3, h4, h5, h6, h7, -, h8, h9⟩ := hUV θ' hθ' heq
  exact ⟨c, G, Q, Kq, Kv, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- `exists_orbit_zero_idz` when the second part is made of gated blocks: the symmetries inside them
are the rescalings `e^α` of the values, and `α` is read off the value columns, which are not
zero. -/
private theorem exists_orbit_gated_idz [Nonempty d] {A : Arch T d L}
    {P : Params (Arch.attention (T := T) (d := d) sees (rmsNorm 0) H dh) dIn dOut
      ≃ₗ[ℝ] Params A dIn dOut}
    {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ} (hAP : IsHeadsPart_idz P R) (hAχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (θ : Params (A.sum (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid)) dIn dOut)
    (θA : Params (Arch.attention (T := T) (d := d) sees (rmsNorm 0) H dh) dIn dOut)
    (hθA : P θA = θ.sumFst) (hE : θA.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ), ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
      = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0)
    {n : ℕ} {X : Fin n → Matrix T dIn ℝ}
    (hX : NonzeroOn (A.sum (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid)) X θ)
    (hrk : jacobianRank (A.sum (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid)) 1 X θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ
          (Params (A.sum (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid)) dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ), ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined (A.sum (Arch.gated σ (rmsNorm 0) hid)) 1 θ,
        x ∈ inputsDefined (A.sum (Arch.gated σ (rmsNorm 0) hid)) 1 θ' →
        eval (A.sum (Arch.gated σ (rmsNorm 0) hid)) 1 θ' x
          = eval (A.sum (Arch.gated σ (rmsNorm 0) hid)) 1 θ x) →
        ∃ (c : ℝ) (G Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ, hid ℓ → ℝ),
          0 < c ∧ (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
            ∧ (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)
            ∧ (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf (P ((θA.headsQK Kq).headsVO Kv)) (θ.sumSnd.rescale a)).cob
                (fun _ => G) (fun _ => Q) := by
  intro V hVn W hWn Wc hWc
  obtain ⟨ΦB, hΦB, hΦBv⟩ := hasStrictFDerivAt_cobExpRescale θ.sumSnd
  -- the value column `e_i` moves by `-α_i e_i`, which gives `α`
  have hα : ∀ α : ∀ ℓ, hid ℓ → ℝ, (∀ ℓ, (ΦB (0, α)).read ℓ = 0) → α = 0 := by
    intro α h
    funext ℓ i
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hv ℓ i)
    have h1 := congrFun (congrFun (h ℓ) k) (Sum.inr i)
    rw [hΦBv] at h1
    change -((0 : Matrix d d ℝ) * θ.sumSnd.read ℓ) k (Sum.inr i)
      + -(α ℓ i) * θ.sumSnd.read ℓ k (Sum.inr i) = 0 at h1
    rw [Matrix.zero_mul, Matrix.zero_apply, neg_zero, zero_add] at h1
    exact neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hk)
  -- at `α = 0` the rescaling is the identity
  have h0 : θ.sumSnd.rescale (fun ℓ i => Real.exp ((0 : ∀ ℓ, hid ℓ → ℝ) ℓ i)) = θ.sumSnd :=
    (cobExp_zero _).symm.trans (cobExpRescale_zero θ.sumSnd)
  obtain ⟨U, hU, hUV⟩ := exists_orbit_zero_idz P R hAP hAχ
    (fun ℓ => analyticOnNhd_f_sum (hf ℓ) (analyticOnNhd_f_gated hσ ℓ)) θ θA hθA hE hQ hV
    (Y := ∀ ℓ, hid ℓ → ℝ) (fun α => θ.sumSnd.rescale fun ℓ i => Real.exp (α ℓ i)) h0 ΦB hΦB hα
    (fun α ℓ h => block_rescale_idz θ.sumSnd (fun ℓ i => Real.exp (α ℓ i))
      (fun ℓ i => (Real.exp_pos _).ne') ℓ h) hX
    (by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_fintype_fun_eq_card]
      exact hrk) V hVn W hWn _
    (rexp_preimage_mem_nhds_idz (ContinuousLinearMap.id ℝ (∀ ℓ, hid ℓ → ℝ)) hWc)
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  obtain ⟨c, G, Q, Kq, Kv, α, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hUV θ' hθ' heq
  exact ⟨c, G, Q, Kq, Kv, fun ℓ i => Real.exp (α ℓ i), h1, h2, h3, h4, h5, h6, h7, h8,
    fun ℓ i => Real.exp_pos _, h9, h10⟩

/-- Helper (the private `finrank_commutant_one_rzb` of `ResidualZero/Bias.lean`): every matrix
commutes with `1`, so the commutant of `1` has dimension `d_h²`. -/
private theorem finrank_commutant_one_idz (p : Type) [Fintype p] [DecidableEq p] :
    Module.finrank ℝ (commutant (1 : Matrix p p ℝ)) = Fintype.card p ^ 2 := by
  have htop : commutant (1 : Matrix p p ℝ) = ⊤ :=
    eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

omit [∀ ℓ, Fintype (H ℓ)] in
/-- The count of the symmetries inside the heads, for `R = 1`: `2 ∑_ℓ H_ℓ d_{h,ℓ}²`. -/
private theorem sum_heads_one_idz (a : Fin L → ℕ) :
    ∑ ℓ, a ℓ * (Module.finrank ℝ (commutant (1 : Matrix (dh ℓ) (dh ℓ) ℝ))
        + Fintype.card (dh ℓ) ^ 2)
      = 2 * ∑ ℓ, a ℓ * Fintype.card (dh ℓ) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [finrank_commutant_one_idz]
  ring

end Helpers

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}

/-- **Residual networks of attention blocks and tanh or GELU blocks, pre-RMSNorm with `ε = 0`:** at
almost all weights `θ`, all `θ'` near `θ` with the same function come from `θ` by the changes of
basis inside the heads, and by one change of basis `G = c Q` at all hidden states, all near the
identity. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionMlp_residual_rmsNorm_zero
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ,
        x ∈ inputsDefined (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ' →
        eval (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ' x
          = eval (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ x) →
        ∃ (c : ℝ) (G Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          0 < c ∧ (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
            ∧ (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)
            ∧ (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ θ' = (Params.sumOf
                ((θ.sumFst.headsQK Kq).headsVO Kv)
                θ.sumSnd).cob (fun _ => G) (fun _ => Q) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- the batch of inputs on which the network is defined and the rank of the Jacobian is `P - g - s`
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    hdh h12 htt hs
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    exacts [analyticOnNhd_tanh, analyticOnNhd_gelu]
  -- at almost all weights `E` has rank `d`, the query and value matrices of every head rank `d_h`
  filter_upwards [hX, ae_rank_E_ubt μ hdIn, ae_rank_QV_ubt μ hdh]
    with θ hθX hE hQV V hV W hW
  -- the attention blocks as they are, and every matrix commutes with `R = 1`
  obtain ⟨U, hU, hUV⟩ := exists_orbit_mlp_idz (isHeadsPart_plain_idz fun _ => 1) rfl
    (fun ℓ => analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ) hσa θ θ.sumFst rfl hE hQV.1
    hQV.2 hθX.1 (by rw [sum_heads_one_idz]; exact hθX.2) V hV W hW
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  obtain ⟨c, G, Q, Kq, Kv, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := hUV θ' hθ' heq
  exact ⟨c, G, Q, Kq, Kv, h1, h2, h3, h4, h5, h6, h7, h9⟩

/-- **Residual networks of attention blocks and SwiGLU or GeGLU blocks, pre-RMSNorm with `ε = 0`:**
at almost all weights `θ`, all `θ'` near `θ` with the same function come from `θ` by the changes
of basis inside the heads and the rescalings of the gated units, and by one change of basis
`G = c Q` at all hidden states, all near the identity. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionGated_residual_rmsNorm_zero
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ,
        x ∈ inputsDefined (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ' →
        eval (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ' x
          = eval (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ x) →
        ∃ (c : ℝ) (G Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ, hid ℓ → ℝ),
          0 < c ∧ (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
            ∧ (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)
            ∧ (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ θ' = (Params.sumOf
                ((θ.sumFst.headsQK Kq).headsVO Kv)
                (θ.sumSnd.rescale a)).cob (fun _ => G) (fun _ => Q) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- the batch of inputs on which the network is defined and the rank of the Jacobian is `P - g - s`
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    hdh h12 htt hs
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    exacts [analyticOnNhd_silu, analyticOnNhd_gelu]
  -- at almost all weights `E` has rank `d`, the query and value matrices of every head rank `d_h`,
  -- and no value column of a gated unit vanishes
  filter_upwards [hX, ae_rank_E_ubt μ hdIn, ae_rank_QV_ubt μ hdh, ae_value_ne_zero_ubt μ]
    with θ hθX hE hQV hv V hV W hW Wc hWc
  -- the attention blocks as they are, and every matrix commutes with `R = 1`
  obtain ⟨U, hU, hUV⟩ := exists_orbit_gated_idz (isHeadsPart_plain_idz fun _ => 1) rfl
    (fun ℓ => analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ) hσa θ θ.sumFst rfl hE hQV.1
    hQV.2 hv hθX.1 (by rw [sum_heads_one_idz]; exact hθX.2) V hV W hW Wc hWc
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  obtain ⟨c, G, Q, Kq, Kv, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10⟩ := hUV θ' hθ' heq
  exact ⟨c, G, Q, Kq, Kv, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

section Position

variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- **Residual networks of attention blocks with a position kernel and a position bias, as rotary
embeddings, and tanh or GELU blocks, pre-RMSNorm with `ε = 0`:** at almost all weights `θ`, all
`θ'` near `θ` with the same function come from `θ` by the changes of basis inside the heads, and
by one change of basis `G = c Q` at all hidden states, all near the identity. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPosMlp_residual_rmsNorm_zero
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ,
        x ∈ inputsDefined (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ' →
        eval (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ x) →
        ∃ (c : ℝ) (G Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          0 < c ∧ (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
            ∧ (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)
            ∧ (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                θ.sumSnd).cob (fun _ => G) (fun _ => Q) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- the batch of inputs on which the network is defined and the rank of the Jacobian is `P - g - s`
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    hdh htt hK
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    exacts [analyticOnNhd_tanh, analyticOnNhd_gelu]
  -- at almost all weights `E` has rank `d`, the query and value matrices of every head rank `d_h`
  filter_upwards [hX, ae_rank_E_ubt μ hdIn, ae_rank_QV_idz K b μ hdh]
    with θ hθX hE hQV V hV W hW
  -- the attention blocks read with the kernel, which commutes with the commutant of `R`
  exact exists_orbit_mlp_idz (isHeadsPart_pos_idz K b R hK.comm) rfl
    (fun ℓ => analyticOnNhd_f_attentionPos sees (rmsNorm 0) H dh K b ℓ) hσa θ θ.sumFst.ofPos
    (Params.toPos_ofPos θ.sumFst) hE hQV.1 hQV.2 hθX.1 hθX.2 V hV W hW

/-- **Residual networks of attention blocks with a position kernel and a position bias, as rotary
embeddings, and SwiGLU or GeGLU blocks, pre-RMSNorm with `ε = 0`:** at almost all weights `θ`,
all `θ'` near `θ` with the same function come from `θ` by the changes of basis inside the heads
and the rescalings of the gated units, and by one change of basis `G = c Q` at all hidden
states, all near the identity. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual_rmsNorm_zero
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x ∈ inputsDefined (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ,
        x ∈ inputsDefined (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ' →
        eval (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ x) →
        ∃ (c : ℝ) (G Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ, hid ℓ → ℝ),
          0 < c ∧ (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
            ∧ (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ)
            ∧ (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale a)).cob (fun _ => G) (fun _ => Q) := by
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- the batch of inputs on which the network is defined and the rank of the Jacobian is `P - g - s`
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    hdh htt hK
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    exacts [analyticOnNhd_silu, analyticOnNhd_gelu]
  -- at almost all weights `E` has rank `d`, the query and value matrices of every head rank `d_h`,
  -- and no value column of a gated unit vanishes
  filter_upwards [hX, ae_rank_E_ubt μ hdIn, ae_rank_QV_idz K b μ hdh, ae_value_ne_zero_ubt μ]
    with θ hθX hE hQV hv V hV W hW Wc hWc
  -- the attention blocks read with the kernel, which commutes with the commutant of `R`
  exact exists_orbit_gated_idz (isHeadsPart_pos_idz K b R hK.comm) rfl
    (fun ℓ => analyticOnNhd_f_attentionPos sees (rmsNorm 0) H dh K b ℓ) hσa θ θ.sumFst.ofPos
    (Params.toPos_ofPos θ.sumFst) hE hQV.1 hQV.2 hv hθX.1 hθX.2 V hV W hW Wc hWc

end Position

end Skips
