import SkipsLean.Residual.LocalIdentifiabilityTransformer
import SkipsLean.Residual.LocalIdentifiabilityAttentionPos
import SkipsLean.Residual.DepthTransformerPosGated
import SkipsLean.Residual.DepthTransformerPosGatedRMS

/-!
# Residual networks of attention blocks with a position kernel and gated blocks: identifiability

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2, last sentence: "So the network is locally identifiable up to its
symmetries (Corollary 4.9)", for the networks of Theorem 2: the attention blocks with rotary
embeddings "in any order with the MLP blocks allowed there". Skips paper, Corollary 4.9
(Residual networks are locally identifiable): "Let the blocks be analytic, with or without
pre-RMSNorm, and let `θ` be generic parameters of the residual network. Every `θ′` near `θ` with
the same function is obtained from `θ` by symmetries inside the blocks and by one matrix
`G ∈ G`, all close to the identity. The matrix `G` is the same at all hidden states".

Here for `Arch.attentionPosGated` (`Network/TransformerPos.lean`; with MLP blocks:
`Residual/LocalIdentifiabilityTransformerPos.lean`),
in the form of `Residual/LocalIdentifiabilityTransformer.lean` (the twin without a kernel) and
of `Residual/LocalIdentifiabilityAttentionPos.lean` (attention blocks with a kernel alone): the
symmetries of `θ` are written with `Params.sumOf`; the changes of basis inside the heads act on
the attention part `θ.sumFst` (seen as parameters of `Arch.attention` by `Params.ofPos`), the one
of the queries and keys commuting with `R ℓ`; the rescalings of the values of gated units act on
the second part `θ.sumSnd`; and one change of basis acts at all hidden states (orthogonal under
pre-RMSNorm).

* At one parameter with the functional dimension of Theorem 2 and the rank conditions:
  `exists_cob_heads_of_eval_eq_residual_attentionPosGated` and `…_rmsNorm`.
* At almost every parameter, for every activation with the conclusion of Lemma B.3
  (`GatedUnitsRescale`): `ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual` and
  `…_rmsNorm`; named for SwiGLU and GeGLU blocks.
* For rotary embeddings with the standard angles together with SwiGLU blocks.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ σ' : ℝ → ℝ} {ε : ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: the two parts of the parameters of a network of `A.sum B` (copies of the private
helpers of `Residual/LocalIdentifiabilityTransformer.lean`) -/

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `sumOf_cob_lit`): the change of basis of the hidden states acts part by
part. -/
private theorem sumOf_cob_lgp {A B : Arch T d L} (a : Params A dIn dOut) (b' : Params B dIn dOut)
    (G G' : Fin (L + 1) → GL d ℝ) :
    Params.sumOf (a.cob G G') (b'.cob G G') = (Params.sumOf a b').cob G G' := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · ext k p
    rcases p with j | j <;> rfl
  · ext p k
    rcases p with i | i <;> rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the first part of `Params.sumOf a b` is `a`. -/
private theorem sumFst_sumOf_lgp {A B : Arch T d L} (a : Params A dIn dOut)
    (b' : Params B dIn dOut) : (Params.sumOf a b').sumFst = a := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · ext k j
    rfl
  · ext j k
    rfl

/-- Helper (the private `sumOfLin_lit`): `(a, b) ↦ Params.sumOf a b` is linear. -/
private noncomputable def sumOfLin_lgp {A B : Arch T d L} :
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
private theorem eval_eq_of_blocks_lgp {A : Arch T d L} (θ₁ θ₂ : Params A dIn dOut)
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
private theorem eval_sumOf_lgp {A B : Arch T d L} (a a' : Params A dIn dOut)
    (b₁ b₁' : Params B dIn dOut) (hE : a'.E = a.E) (hD : a'.D = a.D)
    (hA : ∀ ℓ (h : Matrix T d ℝ),
      A.f ℓ (h * a'.read ℓ) * a'.write ℓ = A.f ℓ (h * a.read ℓ) * a.write ℓ)
    (hB : ∀ ℓ (h : Matrix T d ℝ),
      B.f ℓ (h * b₁'.read ℓ) * b₁'.write ℓ = B.f ℓ (h * b₁.read ℓ) * b₁.write ℓ)
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    eval (A.sum B) S (Params.sumOf a' b₁') x = eval (A.sum B) S (Params.sumOf a b₁) x := by
  refine eval_eq_of_blocks_lgp (Params.sumOf a b₁) (Params.sumOf a' b₁') hE hD
    (fun ℓ h => ?_) S x
  -- the block of the sum is the sum of the blocks
  rw [f_sum_mul, f_sum_mul]
  exact congrArg₂ (· + ·) (hA ℓ h) (hB ℓ h)

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_rescale_lit`): the rescaling of the values by `c ≠ 0` keeps the
map of every gated block: hidden unit `i` contributes `σ(z_i) (c⁻¹ u_i) (c a_i) = σ(z_i) u_i a_i`.
-/
private theorem block_rescale_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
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
private theorem attnWeights_congr_lgp {Z Z' : Matrix T T ℝ}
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
private theorem headsQK_query_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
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
private theorem headsQK_key_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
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
private theorem headsQK_value_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsQK Kq).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inr k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsVO_query_ibp`): the query matrices of `θ.headsVO Kv` are those of
`θ`. -/
private theorem headsVO_query_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k)) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsVO_key_ibp`): the key matrices of `θ.headsVO Kv` are those of
`θ`. -/
private theorem headsVO_key_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = (θ.read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k))) := by
  ext a k
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `headsVO_value_ibp`): the value matrices of `θ.headsVO Kv` are
`W_{V,i} Kv_i`. -/
private theorem headsVO_value_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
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
private theorem headsVO_output_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (ℓ : Fin L) (i : H ℓ) :
    ((θ.headsVO Kv).write ℓ).submatrix (fun k : dh ℓ => (i, k)) id
      = (((Kv ℓ i)⁻¹ : GL (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ)
        * (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id := by
  ext k a
  rfl

/-- Helper (the private `dotProduct_conj_ibp`): the score with the moved query `q Kq` and the
moved key `k Kq^{-⊤}` is the old one, when `Kq` commutes with the kernel `M`. -/
private theorem dotProduct_conj_lgp {n : Type*} [Fintype n] [DecidableEq n] (G : GL n ℝ)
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
private theorem attnWeights_posScores_conj_lgp {n : Type*} [Fintype n] [DecidableEq n]
    (G : GL n ℝ) (Kn : T → T → Matrix n n ℝ)
    (hG : ∀ t s, sees t s → (G : Matrix n n ℝ) * Kn t s = Kn t s * (G : Matrix n n ℝ))
    (c : ℝ) (bb : T → T → ℝ) (h : Matrix T d ℝ) (WQ WK : Matrix d n ℝ) :
    attnWeights sees (posScores c Kn bb (h * (WQ * (G : Matrix n n ℝ)))
        (h * (WK * ((G⁻¹ : GL n ℝ) : Matrix n n ℝ)ᵀ)))
      = attnWeights sees (posScores c Kn bb (h * WQ) (h * WK)) := by
  -- only the scores of the seen pairs enter, and there they agree
  apply attnWeights_congr_lgp
  intro t s hts
  simp only [posScores, Matrix.of_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul (h * WQ),
    Matrix.mul_apply_eq_vecMul (h * WK), dotProduct_conj_lgp G (Kn t s) (hG t s hts)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_headsQK_ibp`): a change of basis between queries and keys that
commutes with the kernel at the seen pairs leaves the output of every block with a position kernel
unchanged. -/
private theorem block_headsQK_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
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
  rw [headsQK_query_lgp, headsQK_key_lgp, headsQK_value_lgp,
    attnWeights_posScores_conj_lgp (Kq ℓ i) (K ℓ) (hK ℓ i)]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the private `block_headsVO_ibp`): the change of basis between values and outputs
leaves the output of every block with a position kernel unchanged:
`W_{V,i} Kv Kv^{-1} W_{O,i} = W_{V,i} W_{O,i}`. -/
private theorem block_headsVO_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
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
  rw [headsVO_query_lgp, headsVO_key_lgp, headsVO_value_lgp, headsVO_output_lgp, hVO]

omit [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the private `cob_toPos_lip` of `Residual/LocalIdentifiabilityAttentionPos.lean`): the
change of basis at the hidden states commutes with reading the parameters with the kernel. -/
private theorem cob_toPos_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (G G' : Fin (L + 1) → GL d ℝ) :
    (θ.cob G G').toPos K b = (θ.toPos K b).cob G G' := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.cob, Params.toPos_E, Params.toPos_read, Params.toPos_write, Params.toPos_D]

/-! ### Helpers: the derivative of the orbit map is injective -/

/-- Helper (the private `cancel_left_of_rank_lit`): a matrix `M` of rank equal to its number of
columns cancels on the left, `M X = M Y → X = Y` (its kernel is `0` by rank–nullity). -/
private theorem cancel_left_of_rank_lgp {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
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
private theorem headDir_injective_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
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
    refine cancel_left_of_rank_lgp _ (hQ ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inl k)
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      add_zero] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this
  · -- the value columns of head `i`: `W_{V,i} Γ'_i = W_{V,i} Δ'_i`
    refine cancel_left_of_rank_lgp _ (hV ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inr (Sum.inr k))
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      zero_add] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this

/-- Helper (the private `commIncl_lip`): the inclusion of the families of matrices `Γ ℓ i` of the
commutants `C(R ℓ)` into all families of `d_h × d_h` matrices. -/
private noncomputable def commIncl_lgp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →L[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Γ ℓ i => (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the private `commIncl_injective_lip`): the inclusion of the commuting families is
injective. -/
private theorem commIncl_injective_lgp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Function.Injective (commIncl_lgp (H := H) R) :=
  fun _ _ h => funext fun ℓ => funext fun i => Subtype.ext (congrFun (congrFun h ℓ) i)

/-- Helper (the private `expGL_comm_lip`): if `Γ` commutes with `R`, so does `exp Γ`. -/
private theorem expGL_comm_lgp {n : Type*} [Fintype n] [DecidableEq n] {Γ R : Matrix n n ℝ}
    (hΓ : Γ * R = R * Γ) : (expGL Γ : Matrix n n ℝ) * R = R * (expGL Γ : Matrix n n ℝ) :=
  -- `exp Γ` is a limit of polynomials in `Γ`
  ((show Commute Γ R from hΓ).exp_left).eq

/-! ### Helpers: neighborhoods of `0` in the chart of the symmetries (copies of the private
helpers of `Residual/LocalIdentifiabilityTransformer.lean`) -/

/-- Helper: for a continuous linear map `g` into the square matrices, the points `m` with
`exp (g m) ∈ V` form a neighborhood of `0`, when `V` is a neighborhood of `1`. -/
private theorem exp_preimage_mem_nhds_lgp {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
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
private theorem exp_heads_preimage_mem_nhds_lgp {M : Type*} [NormedAddCommGroup M]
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
private theorem rexp_preimage_mem_nhds_lgp {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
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
private theorem analyticOnNhd_det_lgp {A : Arch T d L} {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ) :
    AnalyticOnNhd ℝ (fun θ => (Φ θ).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ =>
      analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp Φ))

/-- Helper (the private `exists_submatrix_eq_one_upg`): a matrix whose submatrix on the rows `r`
and the columns `c` (both injective) is the identity. -/
private theorem exists_submatrix_eq_one_lgp {m p n : Type*} [DecidableEq n] {r : n → m}
    (hr : Function.Injective r) {c : n → p} (hc : Function.Injective c) :
    ∃ M : Matrix m p ℝ, M.submatrix r c = 1 := by
  classical
  refine ⟨Matrix.of fun a b => if ∃ x, r x = a ∧ c x = b then 1 else 0, ?_⟩
  ext x y
  simp [Matrix.one_apply, hr.eq_iff, hc.eq_iff]

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `ae_rank_read_cols_upg`): at generic parameters, `n ≤ d` distinct columns
`c` of the read of block `ℓ` form a matrix of rank `n`. -/
private theorem ae_rank_read_cols_lgp {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) {n : Type*} [Fintype n] [DecidableEq n] {c : n → A.r ℓ}
    (hc : Function.Injective c) (hn : Fintype.card n ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, ((θ.read ℓ).submatrix id c).rank = Fintype.card n := by
  -- `n` rows `ρ`, and the square submatrix of the read on the rows `ρ` and the columns `c`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨M, hM⟩ := exists_submatrix_eq_one_lgp ρ.injective hc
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
  filter_upwards [ae_ne_zero_of_analytic μ (analyticOnNhd_det_lgp Φ) hne] with θ hθ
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
private theorem ae_rank_QV_lgp {B : Arch T d L} {χ : Matrix T d ℝ → Matrix T d ℝ}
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
  · exact ae_rank_read_cols_lgp μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inl k))
      (fun _ _ h => Sum.inl_injective (Prod.mk.inj (Sum.inl_injective h)).2) (hdh ℓ)
  · exact ae_rank_read_cols_lgp μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inr (Sum.inr k)))
      (fun _ _ h => Sum.inr_injective (Sum.inr_injective (Prod.mk.inj (Sum.inl_injective h)).2))
      (hdh ℓ)

/-! ### The orbit of the symmetries fills the level set -/

/-- **The argument common to the two pointwise statements.** As `exists_orbit_gated_lit` of
`Residual/LocalIdentifiabilityTransformer.lean`, with the kernel steps of
`Residual/LocalIdentifiabilityAttentionPos.lean`: the map `(n, Γ, Γ', α) ↦
sumOf ((cobExpHeads θ_A (fun _ => ι₀ n, Γ, Γ')).toPos K b) (cobExpRescale θ_B (fun _ => ι₀ n, α))`,
`θ_A = θ.sumFst.ofPos`, `Γ ℓ i` in the commutant of `R ℓ`, keeps the function (the change of basis
of the queries and keys commutes with the kernel); its derivative has the first part
`toPos (cobDir θ_A (fun _ => ι₀ n) + headDirQK θ_A Γ + headDirVO θ_A Γ')` (`toPos` is injective),
which gives `(n, Γ, Γ')`, then the value columns of the second part give `α`. -/
private theorem exists_orbit_gated_lgp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hχ : AnalyticOnNhd ℝ χ Set.univ)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0)
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (ι₀ : N →L[ℝ] Matrix d d ℝ) (hι₀ : Function.Injective ι₀)
    (hfd : funDim (Arch.attentionPosGated sees σ χ H dh hid K b) 1 θ
        + (Module.finrank ℝ N + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut))
    (hpres : ∀ (n : N)
      (η : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut)
      (x : Matrix T dIn ℝ), eval (Arch.attentionPosGated sees σ χ H dh hid K b) 1
        (η.cob (fun _ => expGL (ι₀ n)) (fun _ => expGL (ι₀ n))) x
        = eval (Arch.attentionPosGated sees σ χ H dh hid K b) 1 η x) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ), ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPosGated sees σ χ H dh hid K b) 1 θ' x
        = eval (Arch.attentionPosGated sees σ χ H dh hid K b) 1 θ x) →
        ∃ (n : N) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          NormedSpace.exp (ι₀ n) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos K b)
                (θ.sumSnd.rescale c)).cob (fun _ => expGL (ι₀ n)) (fun _ => expGL (ι₀ n)) := by
  intro V hVn W hWn Wc hWc
  -- the attention part of `θ`, as parameters of `Arch.attention`
  set θA : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut :=
    Params.ofPos (K := K) (b := b) θ.sumFst with hθA
  -- its query and value matrices are those of `θ.sumFst`
  have hQA : ∀ ℓ (i : H ℓ), ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ) := fun ℓ i => by
    rw [hθA, Params.ofPos_read]
    exact hQ ℓ i
  have hVA : ∀ ℓ (i : H ℓ),
      ((θA.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ) := fun ℓ i => by
    rw [hθA, Params.ofPos_read]
    exact hV ℓ i
  -- the coordinates `n`, `Γ` (in the commutants), `Γ'`, `α` of `p = (n, Γ, Γ', α)`
  let πN : (N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ)) →L[ℝ] N := ContinuousLinearMap.fst ℝ _ _
  let πQ : (N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ)) →L[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (commIncl_lgp R).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let πV : (N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ)) →L[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let πα : (N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ)) →L[ℝ] (∀ ℓ, hid ℓ → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  -- the embeddings `p ↦ (fun _ => ι₀ n, Γ, Γ')` and `p ↦ (fun _ => ι₀ n, α)`
  let ιA : (N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ)) →L[ℝ] (Fin (L + 1) → Matrix d d ℝ)
        × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (ContinuousLinearMap.pi fun _ : Fin (L + 1) => ι₀.comp πN).prod (πQ.prod πV)
  let ιB : (N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ)) →L[ℝ] (Fin (L + 1) → Matrix d d ℝ) × (∀ ℓ, hid ℓ → ℝ) :=
    (ContinuousLinearMap.pi fun _ : Fin (L + 1) => ι₀.comp πN).prod πα
  -- reading the parameters of the attention part with the kernel, a continuous linear map
  let P : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut
      →L[ℝ] Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut :=
    LinearMap.toContinuousLinearMap (Params.posEquiv K b).toLinearMap
  have hP : ∀ θ₁, P θ₁ = θ₁.toPos K b := fun _ => rfl
  -- the two parts put together, a continuous linear map
  let Sm := LinearMap.toContinuousLinearMap (sumOfLin_lgp
    (A := Arch.attentionPos (T := T) (d := d) sees χ H dh K b)
    (B := Arch.gated (T := T) (d := d) σ χ hid) (dIn := dIn) (dOut := dOut))
  -- the orbit map: the changes of basis inside the heads of the first part, read with the
  -- kernel, the rescalings of the values of the second, then the change of basis `exp (ι₀ n)`
  let Φ : N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ) →
      Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut :=
    fun p => Params.sumOf (P (cobExpHeads θA (ιA p))) (cobExpRescale θ.sumSnd (ιB p))
  -- it is strictly differentiable at `0` (chain rule)
  obtain ⟨ΦA, hΦA, hΦAv⟩ := hasStrictFDerivAt_cobExpHeads θA
  obtain ⟨ΦB, hΦB, hΦBv⟩ := hasStrictFDerivAt_cobExpRescale θ.sumSnd
  have hA0 : HasStrictFDerivAt (cobExpHeads θA) ΦA (ιA 0) := by
    rw [map_zero]
    exact hΦA
  have hB0 : HasStrictFDerivAt (cobExpRescale θ.sumSnd) ΦB (ιB 0) := by
    rw [map_zero]
    exact hΦB
  have hc := Sm.hasStrictFDerivAt.comp
    (0 : N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ))
    ((P.hasStrictFDerivAt.comp (0 : N × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ))
      (hA0.comp (0 : N × (∀ ℓ, H ℓ → commutant (R ℓ))
        × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ)) ιA.hasStrictFDerivAt)).prodMk
      (hB0.comp (0 : N × (∀ ℓ, H ℓ → commutant (R ℓ))
        × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ)) ιB.hasStrictFDerivAt))
  have hΦ : HasStrictFDerivAt Φ (Sm.comp ((P.comp (ΦA.comp ιA)).prod (ΦB.comp ιB))) 0 := hc
  -- it passes through `θ`: `toPos` undoes `ofPos`
  have hΦ0 : Φ 0 = θ := by
    show Params.sumOf (P (cobExpHeads θA (ιA 0))) (cobExpRescale θ.sumSnd (ιB 0)) = θ
    rw [map_zero, map_zero, cobExpHeads_zero, cobExpRescale_zero, hP, hθA, Params.toPos_ofPos]
    exact Params.sumOf_sumFst_sumSnd θ
  -- its derivative is injective: `toPos` is injective, the first part gives `(n, Γ, Γ')` as for
  -- attention blocks, then the value column `e_i` of the second part moves by
  -- `-ι₀ n e_i - α_i e_i`, which gives `α`
  have hS : ∀ p, (Sm.comp ((P.comp (ΦA.comp ιA)).prod (ΦB.comp ιB)) p).sumFst = P (ΦA (ιA p)) :=
    fun p => sumFst_sumOf_lgp _ _
  have hinj : Function.Injective (Sm.comp ((P.comp (ΦA.comp ιA)).prod (ΦB.comp ιB))) := by
    rintro ⟨n, Γ, Γ', α⟩ ⟨n', Δ, Δ', β⟩ h
    have h1 := congrArg Params.sumFst h
    rw [hS, hS] at h1
    have h2 : ΦA (ιA (n, Γ, Γ', α)) = ΦA (ιA (n', Δ, Δ', β)) :=
      (Params.posEquiv K b).injective h1
    rw [hΦAv, hΦAv] at h2
    change cobDir θA (fun _ => ι₀ n) + headDirQK θA (commIncl_lgp R Γ) + headDirVO θA Γ'
      = cobDir θA (fun _ => ι₀ n') + headDirQK θA (commIncl_lgp R Δ) + headDirVO θA Δ' at h2
    -- the `E` component `E ι₀ n` gives `n`
    have h0 : θ.E * ι₀ n = θ.E * ι₀ n' := by
      have hE0 := congrArg Params.E h2
      change θ.E * ι₀ n + 0 + 0 = θ.E * ι₀ n' + 0 + 0 at hE0
      simpa only [add_zero] using hE0
    have hn : ι₀ n = ι₀ n' := cancel_left_of_rank_lgp θ.E hE h0
    -- the value columns of the gated part give `α`
    have hα : α = β := by
      funext ℓ i
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (hv ℓ i)
      have h3 : (ΦB (ιB (n, Γ, Γ', α))).read ℓ k (Sum.inr i)
          = (ΦB (ιB (n', Δ, Δ', β))).read ℓ k (Sum.inr i) :=
        congrFun (congrFun (congrArg (fun η => η.read ℓ) h) k) (Sum.inr (Sum.inr i))
      rw [hΦBv, hΦBv] at h3
      change -(ι₀ n * θ.sumSnd.read ℓ) k (Sum.inr i) + -(α ℓ i) * θ.sumSnd.read ℓ k (Sum.inr i)
        = -(ι₀ n' * θ.sumSnd.read ℓ) k (Sum.inr i)
          + -(β ℓ i) * θ.sumSnd.read ℓ k (Sum.inr i) at h3
      rw [hn, add_right_inj] at h3
      exact neg_inj.mp (mul_right_cancel₀ hk h3)
    -- the heads give `Γ` and `Γ'` (Lemma B.1)
    rw [hn, add_assoc, add_assoc] at h2
    obtain ⟨hΓ, hΓ'⟩ := headDir_injective_lgp θA hQA hVA (add_left_cancel h2)
    rw [hι₀ hn, commIncl_injective_lgp R hΓ, hΓ', hα]
  -- at `p`, it is `θ` after the changes of basis `exp Γ`, `exp Γ'` inside the heads, the
  -- rescalings `e^α` and the change of basis `exp (ι₀ n)` at all hidden states
  have hform : ∀ p : N × (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, hid ℓ → ℝ), Φ p
      = (Params.sumOf (((θA.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
          fun ℓ i => expGL (p.2.2.1 ℓ i)).toPos K b)
          (θ.sumSnd.rescale fun ℓ i => Real.exp (p.2.2.2 ℓ i))).cob
        (fun _ => expGL (ι₀ p.1)) (fun _ => expGL (ι₀ p.1)) := by
    intro p
    have e1 : cobExpHeads θA (ιA p)
        = ((θA.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
            fun ℓ i => expGL (p.2.2.1 ℓ i)).cob (fun _ => expGL (ι₀ p.1))
            (fun _ => expGL (ι₀ p.1)) := rfl
    have e2 : cobExpRescale θ.sumSnd (ιB p)
        = (θ.sumSnd.rescale fun ℓ i => Real.exp (p.2.2.2 ℓ i)).cob (fun _ => expGL (ι₀ p.1))
            (fun _ => expGL (ι₀ p.1)) := rfl
    show Params.sumOf (P (cobExpHeads θA (ιA p))) (cobExpRescale θ.sumSnd (ιB p)) = _
    rw [e1, e2, hP, cob_toPos_lgp, sumOf_cob_lgp]
  -- so it keeps the function: the changes inside the heads keep every attention block (the one
  -- of the queries and keys commutes with the kernel), the rescalings keep every gated block,
  -- and the change of basis at all hidden states keeps the function
  have hconst : ∀ᶠ p in 𝓝 (0 : N × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ)), ∀ x : Matrix T dIn ℝ,
      eval (Arch.attentionPosGated sees σ χ H dh hid K b) 1 (Φ p) x
        = eval (Arch.attentionPosGated sees σ χ H dh hid K b) 1 θ x := by
    refine Eventually.of_forall fun p x => ?_
    rw [hform p, hpres]
    -- `exp Γ_{ℓ,i}` commutes with `R ℓ`, hence with the kernel at the seen pairs
    have hK : ∀ ℓ i t' s', sees t' s' →
        (expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ) * K ℓ t' s'
          = K ℓ t' s' * (expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) : Matrix (dh ℓ) (dh ℓ) ℝ) :=
      fun ℓ i t' s' hts => hcomm ℓ _ (expGL_comm_lgp (p.2.1 ℓ i).2) t' s' hts
    -- every attention block keeps its map
    have hA : ∀ ℓ (h : Matrix T d ℝ),
        (Arch.attentionPos sees χ H dh K b).f ℓ (h * (((θA.headsQK fun ℓ i =>
            expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
            fun ℓ i => expGL (p.2.2.1 ℓ i)).toPos K b).read ℓ)
          * (((θA.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
            fun ℓ i => expGL (p.2.2.1 ℓ i)).toPos K b).write ℓ
        = (Arch.attentionPos sees χ H dh K b).f ℓ (h * θ.sumFst.read ℓ)
          * θ.sumFst.write ℓ := by
      intro ℓ h
      have e1 := block_headsVO_lgp K b
        (θA.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
        (fun ℓ i => expGL (p.2.2.1 ℓ i)) ℓ h
      have e2 := block_headsQK_lgp K b θA
        (fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) hK ℓ h
      rw [hθA, Params.toPos_ofPos] at e2
      exact e1.trans e2
    -- `E` and `D` do not move
    have hEA : (((θA.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
        fun ℓ i => expGL (p.2.2.1 ℓ i)).toPos K b).E = θ.sumFst.E := by
      rw [Params.toPos_E]
      exact Params.ofPos_E θ.sumFst
    have hDA : (((θA.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
        fun ℓ i => expGL (p.2.2.1 ℓ i)).toPos K b).D = θ.sumFst.D := by
      rw [Params.toPos_D]
      exact Params.ofPos_D θ.sumFst
    have h1 := eval_sumOf_lgp θ.sumFst
      (((θA.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
        fun ℓ i => expGL (p.2.2.1 ℓ i)).toPos K b)
      θ.sumSnd (θ.sumSnd.rescale fun ℓ i => Real.exp (p.2.2.2 ℓ i)) hEA hDA hA
      (fun ℓ h => block_rescale_lgp θ.sumSnd (fun ℓ i => Real.exp (p.2.2.2 ℓ i))
        (fun ℓ i => (Real.exp_pos _).ne') ℓ h) 1 x
    rw [Params.sumOf_sumFst_sumSnd] at h1
    exact h1
  -- the `p` form a space of dimension `dim N + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ`
  have hdim : Module.finrank ℝ (N × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ))
      = Module.finrank ℝ N + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]
    ring
  -- the `p` with `exp (ι₀ n) ∈ V`, `exp Γ, exp Γ' ∈ W`, `e^α ∈ Wc` form a neighborhood of `0`
  have hV' := exp_preimage_mem_nhds_lgp (ι₀.comp πN) hVn
  have hW1 := exp_heads_preimage_mem_nhds_lgp πQ hWn
  have hW2 := exp_heads_preimage_mem_nhds_lgp πV hWn
  have hW3 := rexp_preimage_mem_nhds_lgp πα hWc
  -- the orbit fills the level set near `θ`
  obtain ⟨U, hU, hUV⟩ := exists_mem_orbit_of_eval_eq
    (Arch.attentionPosGated sees σ χ H dh hid K b) 1
    (fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_gated hσa ℓ)) hχ θ hΦ hΦ0 hinj hconst (by rw [hdim]; exact hfd) _
    (inter_mem hV' (inter_mem hW1 (inter_mem hW2 hW3)))
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  -- `Kq = exp Γ` (it commutes with `R ℓ`), `Kv = exp Γ'`, `c = e^α`
  obtain ⟨p, ⟨hpV, hpW1, hpW2, hpW3⟩, hpθ⟩ := hUV θ' hθ' heq
  exact ⟨p.1, fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ),
    fun ℓ i => expGL (p.2.2.1 ℓ i), fun ℓ i => Real.exp (p.2.2.2 ℓ i), hpV, hpW1, hpW2, hpW3,
    fun ℓ i => Real.exp_pos _, fun ℓ i => expGL_comm_lgp (p.2.1 ℓ i).2,
    hpθ.symm.trans (hform p)⟩

/-! ### Attention blocks with a position kernel and gated blocks -/

/-- **From the equality condition to local identifiability, attention blocks with a position
kernel and gated blocks, without normalization, at one parameter:** if `E` has rank `d`, the query
and value matrices of every head have rank `d_h`, no value column of a gated unit vanishes, every
matrix that commutes with `R ℓ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`, and `θ` has the
functional dimension of Theorem 2 of the note, then every `θ'` near `θ` with the same function is
`θ` after changes of basis inside the heads, near the identity, with the one of the queries and
keys commuting with `R ℓ`, rescalings of the values of the gated units, near `1`, and the change
of basis by one invertible `G` near the identity at all hidden states. -/
theorem exists_cob_heads_of_eval_eq_residual_attentionPosGated
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0)
    (hfd : funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
          dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  intro V hVn W hWn Wc hWc
  -- the `d × d` matrices form a space of dimension `d²`
  have hdimM : Module.finrank ℝ (Matrix d d ℝ) = Fintype.card d ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  -- the orbit of the changes of basis inside the heads, of the rescalings of the values and of
  -- one change of basis `exp m` at all hidden states fills the level set near `θ`
  obtain ⟨U, hU, hUV⟩ := exists_orbit_gated_lgp K b hσa analyticOnNhd_id R hcomm θ hE hQ hV hv
    (ContinuousLinearMap.id ℝ (Matrix d d ℝ)) (fun _ _ h => h) (by rw [hdimM]; exact hfd)
    (fun _ η x => eval_cob_residual η x rfl _) V hVn W hWn Wc hWc
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  -- `G = exp m`
  obtain ⟨m, Kq, Kv, c, hm, hKq, hKv, hc, hc0, hKR, hθ'⟩ := hUV θ' hθ' heq
  exact ⟨expGL m, Kq, Kv, c, hm, hKq, hKv, hc, hc0, hKR, hθ'⟩

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
gated blocks, without normalization:** under the hypotheses of
`ae_funDim_attentionPosGated_residual`, at almost every parameter `θ`, every `θ'` near `θ` with
the same function is `θ` after changes of basis inside the heads, near the identity, with the one
of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near
`1`, and the change of basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  -- `d ≥ 2`, so `d` is not empty
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- at generic parameters `E` has rank `d`, the query and value matrices of every head have
  -- rank `d_h`, no value column of a gated unit vanishes, and `fd(θ) = P - d² - s` (Theorem 2)
  filter_upwards [ae_rank_E_ubt μ hdIn, ae_rank_QV_lgp K b μ hdh, ae_value_ne_zero_ubt μ,
    ae_funDim_attentionPosGated_residual K b hσ hσa hU μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2
      htt ht1 ht2 R hR hK1 hK2 hcomm] with θ hE hQV hv hfd
  -- the pointwise statement at `θ`
  exact exists_cob_heads_of_eval_eq_residual_attentionPosGated K b hσa R hcomm θ hE hQV.1 hQV.2
    hv hfd

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
SwiGLU blocks, without normalization:** at almost every parameter `θ`, every `θ'` near `θ` with
the same function is `θ` after changes of basis inside the heads, near the identity, with the one
of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near
`1`, and the change of basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual [DecidableEq T]
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees silu id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees silu id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  -- SiLU is analytic and the values of its gated units are determined up to rescaling
  -- (Lemma B.3)
  exact ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual K b (σ' := siluDeriv)
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh hdh0
    t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
GeGLU blocks, without normalization:** at almost every parameter `θ`, every `θ'` near `θ` with the
same function is `θ` after changes of basis inside the heads, near the identity, with the one of
the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near `1`,
and the change of basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_geglu_residual [DecidableEq T]
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees gelu id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees gelu id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees gelu id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  -- GELU is analytic and the values of its gated units are determined up to rescaling
  -- (Lemma B.3)
  exact ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual K b (σ' := geluDeriv)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh hdh0
    t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

/-- **From the equality condition to local identifiability, attention blocks with a position
kernel and gated blocks, under pre-RMSNorm with `ε > 0`, at one parameter:** if `E` has rank `d`,
the query and value matrices of every head have rank `d_h`, no value column of a gated unit
vanishes, every matrix that commutes with `R ℓ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`,
and `θ` has the functional dimension of Theorem 2 of the note, then every `θ'` near `θ` with the
same function is `θ` after changes of basis inside the heads, near the identity, with the one of
the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near `1`,
and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem exists_cob_heads_of_eval_eq_residual_attentionPosGated_rmsNorm (hε : 0 < ε)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0)
    (hfd : funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
          dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  intro V hVn W hWn Wc hWc
  -- the antisymmetric matrices, inside all the matrices
  let ι₀ : antisymmetric d →L[ℝ] Matrix d d ℝ := (antisymmetric d).subtypeL
  -- the changes of basis `exp m`, `m` antisymmetric, are orthogonal
  have horth : ∀ m : antisymmetric d,
      ((expGL (ι₀ m) : GL d ℝ) : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ :=
    fun m => exp_mem_orthogonalGroup_of_transpose_eq_neg m.2
  -- the orbit of the changes of basis inside the heads, of the rescalings of the values and of
  -- one orthogonal change of basis `exp m` at all hidden states fills the level set near `θ`
  obtain ⟨U, hU, hUV⟩ := exists_orbit_gated_lgp K b hσa (analyticOnNhd_rmsNorm hε) R hcomm θ hE
    hQ hV hv ι₀ Subtype.val_injective (by rw [finrank_antisymmetric]; exact hfd)
    (fun m η x => eval_cob_residual_rmsNorm η x ε rfl _ (horth m)) V hVn W hWn Wc hWc
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  -- `Q = exp m`
  obtain ⟨m, Kq, Kv, c, hm, hKq, hKv, hc, hc0, hKR, hθ'⟩ := hUV θ' hθ' heq
  exact ⟨expGL (ι₀ m), Kq, Kv, c, horth m, hm, hKq, hKv, hc, hc0, hKR, hθ'⟩

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
gated blocks, under pre-RMSNorm with `ε > 0`:** under the hypotheses of
`ae_funDim_attentionPosGated_residual_rmsNorm`, at almost every parameter `θ`, every `θ'` near `θ`
with the same function is `θ` after changes of basis inside the heads, near the identity, with the
one of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units,
near `1`, and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual_rmsNorm [DecidableEq T]
    (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  -- `d ≥ 2`, so `d` is not empty
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- at generic parameters `E` has rank `d`, the query and value matrices of every head have
  -- rank `d_h`, no value column of a gated unit vanishes, and `fd(θ) = P - d(d-1)/2 - s`
  -- (Theorem 2 under pre-RMSNorm)
  filter_upwards [ae_rank_E_ubt μ hdIn, ae_rank_QV_lgp K b μ hdh, ae_value_ne_zero_ubt μ,
    ae_funDim_attentionPosGated_residual_rmsNorm K b hε hσ hσa hU μ hd hdIn hdOut hdh hdh0 t s₁
      s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm] with θ hE hQV hv hfd
  -- the pointwise statement at `θ`
  exact exists_cob_heads_of_eval_eq_residual_attentionPosGated_rmsNorm K b hε hσa R hcomm θ hE
    hQV.1 hQV.2 hv hfd

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
SwiGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter `θ`, every `θ'` near
`θ` with the same function is `θ` after changes of basis inside the heads, near the identity, with
the one of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units,
near `1`, and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual_rmsNorm [DecidableEq T]
    (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees silu (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  -- SiLU is analytic and the values of its gated units are determined up to rescaling
  -- (Lemma B.3)
  exact ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual_rmsNorm K b (σ' := siluDeriv)
    hε hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh hdh0
    t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
GeGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter `θ`, every `θ'` near `θ`
with the same function is `θ` after changes of basis inside the heads, near the identity, with the
one of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units,
near `1`, and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_geglu_residual_rmsNorm [DecidableEq T]
    (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees gelu (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees gelu (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  -- GELU is analytic and the values of its gated units are determined up to rescaling
  -- (Lemma B.3)
  exact ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual_rmsNorm K b (σ' := geluDeriv)
    hε hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh hdh0
    t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

end Skips

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Rotary embeddings with the standard angles, with SwiGLU blocks -/

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : Fin (n + 3) → Fin (n + 3) → Prop} [DecidableRel sees]
variable {H hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)] {ε : ℝ}

/-- **Theorem 2 of the note, local identifiability, for a transformer with rotary embeddings and
SwiGLU blocks, without normalization:** `L` blocks in any order, the attention blocks with heads
of width `d_h = 2 m_ℓ ≥ 2` and rotary embeddings with the standard angles, on the tokens at the
positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and itself. At almost every
parameter `θ`, every `θ'` near `θ` with the same function is `θ` after changes of basis inside the
heads, near the identity, with the one of the queries and keys commuting with the rotation,
rescalings of the values of the gated units, near `1`, and the change of basis by one invertible
`G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_swiglu_residual
    (m : Fin L → ℕ) (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix (Fin (n + 3)) dIn ℝ,
        eval (Arch.attentionPosGated sees silu id H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu id H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (Fin (m ℓ) × Fin 2) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix _ _ ℝ) * rotaryPow (standardAngle (m ℓ)) 1
                = rotaryPow (standardAngle (m ℓ)) 1 * (Kq ℓ i : Matrix _ _ ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos
                  (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  -- the rotary matrices are orthogonal, hence invertible
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1` and `0` differ from `2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  -- the statement for a position kernel and SwiGLU blocks
  exact ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual
    (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b μ hd hdIn hdOut hdh' hdh0
    2 1 0 h1 h2 h22 h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm

/-- **Theorem 2 of the note, local identifiability, for a transformer with rotary embeddings and
SwiGLU blocks, under pre-RMSNorm with `ε > 0`:** `L` blocks in any order, the attention blocks
with heads of width `d_h = 2 m_ℓ ≥ 2` and rotary embeddings with the standard angles, on the
tokens at the positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and itself. At
almost every parameter `θ`, every `θ'` near `θ` with the same function is `θ` after changes of
basis inside the heads, near the identity, with the one of the queries and keys commuting with the
rotation, rescalings of the values of the gated units, near `1`, and the change of basis by one
orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_swiglu_residual_rmsNorm (hε : 0 < ε)
    (m : Fin L → ℕ) (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix (Fin (n + 3)) dIn ℝ,
        eval (Arch.attentionPosGated sees silu (rmsNorm ε) H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu (rmsNorm ε) H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (Fin (m ℓ) × Fin 2) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix _ _ ℝ) * rotaryPow (standardAngle (m ℓ)) 1
                = rotaryPow (standardAngle (m ℓ)) 1 * (Kq ℓ i : Matrix _ _ ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos
                  (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  -- the rotary matrices are orthogonal, hence invertible
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1` and `0` differ from `2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  -- the statement for a position kernel and SwiGLU blocks under pre-RMSNorm
  exact ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual_rmsNorm
    (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hε μ hd hdIn hdOut hdh'
    hdh0 2 1 0 h1 h2 h22 h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm


end Skips
