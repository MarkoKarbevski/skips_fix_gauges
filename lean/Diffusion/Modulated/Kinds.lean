import Diffusion.Modulated.Compare
import SkipsLean.Network.TransformerPos
import SkipsLean.Symmetry.AttentionPosHeads
import SkipsLean.OneBlock.Common

/-!
# The layer symmetries of attention and MLP layers

Paper, Appendix B.3: "Here `X^j_ℓ` stands for the layer symmetries of layer `ℓ`. For a head they
replace `W_{Q,i}`, `W_{K,i}`, `W_{V,i}` by `W_{Q,i} X`, `-W_{K,i} X^⊤`, `W_{V,i} X'` and `W_{O,i}`
by `X' W_{O,i}`, where `X` commutes with the rotations, and for a hidden unit of a gated layer they
multiply `e_j` and `a_j` by a number. For `tanh` and GELU layers and for the gate columns `c_j`
these terms are zero."

The kinds are the architectures `Arch.attentionPos`, `Arch.mlp` and `Arch.gated` of `SkipsLean`, and
their sums. For each of them:

* `LayerSyms.attention`, `LayerSyms.mlp`, `LayerSyms.gated`, `LayerSyms.sum`: the linear space of
  the layer symmetries, and that the map of the layer has the derivative that makes them flat;
* `finrank_attention_alg`, `finrank_mlp_alg`, `finrank_gated_alg`, `finrank_sum_alg`: its dimension;
* `exists_rigid_attention`, `exists_rigid_mlp`, `exists_rigid_gated`, `Rigid.sum_left`,
  `Rigid.sum_right`: a matrix that reads and two scales at which equation (8) has only the trivial
  solution.
-/

namespace Diffusion

open Matrix Skips
open scoped Matrix.Norms.Elementwise

variable {T d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### Derivatives along a line -/

/-- The derivative along a direction is the derivative along the line. -/
private theorem fderiv_eq_of_line {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {N v : V} {w : W}
    (hf : DifferentiableAt ℝ f N) (h : HasDerivAt (fun τ : ℝ => f (N + τ • v)) w 0) :
    fderiv ℝ f N v = w := by
  have h1 : HasDerivAt (fun τ : ℝ => N + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add N
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  exact h2.unique h

/-! ### `tanh` and GELU layers -/

section Mlp

variable {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

omit [Fintype d] [DecidableEq d] in
/-- **`tanh` and GELU layers have no layer symmetries.** -/
def LayerSyms.mlp (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ) (hid : Fin L → Type)
    [∀ ℓ, Fintype (hid ℓ)] : LayerSyms (Arch.mlp (T := T) (d := d) σ χ hid) where
  alg _ := ⊥
  fderiv_f ℓ X hX N := by
    rw [(Submodule.mem_bot ℝ).1 hX, Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero,
      Matrix.mul_zero, map_zero]

omit [Fintype T] [Fintype d] [DecidableEq d] in
theorem finrank_mlp_alg (ℓ : Fin L) :
    Module.finrank ℝ ((LayerSyms.mlp (T := T) (d := d) σ χ hid).alg ℓ) = 0 :=
  finrank_bot ℝ _

end Mlp

/-! ### Gated layers -/

section Gated

/-- The pair of matrices of the rescalings of hidden units: the value column of unit `j` moves along
`c_j e_j`, its output row along `-c_j a_j`, and the gate columns do not move. -/
def unitPair (m : Type*) [DecidableEq m] :
    (m → ℝ) →ₗ[ℝ] Matrix (m ⊕ m) (m ⊕ m) ℝ × Matrix m m ℝ where
  toFun c := (fromBlocks 0 0 0 (diagonal c), diagonal c)
  map_add' c c' := by
    refine Prod.ext ?_ (Matrix.diagonal_add c c').symm
    show fromBlocks 0 0 0 (diagonal (c + c')) = fromBlocks 0 0 0 (diagonal c)
      + fromBlocks (0 : Matrix m m ℝ) 0 0 (diagonal c')
    rw [Matrix.fromBlocks_add, Matrix.diagonal_add]
    simp
  map_smul' r c := by
    refine Prod.ext ?_ (Matrix.diagonal_smul r c)
    show fromBlocks 0 0 0 (diagonal (r • c)) = r • fromBlocks (0 : Matrix m m ℝ) 0 0 (diagonal c)
    rw [Matrix.fromBlocks_smul, Matrix.diagonal_smul]
    simp

theorem unitPair_injective (m : Type*) [DecidableEq m] : Function.Injective (unitPair m) :=
  fun _ _ h => Matrix.diagonal_injective (congrArg Prod.snd h)

variable {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]
  [∀ ℓ, DecidableEq (hid ℓ)]

/-- The columns of a product with the first matrix of `unitPair`. -/
theorem mul_unitPair_inl {n m : Type*} [Fintype m] [DecidableEq m] (M : Matrix n (m ⊕ m) ℝ)
    (c : m → ℝ) (t : n) (j : m) : (M * (unitPair m c).1) t (Sum.inl j) = 0 := by
  simp [unitPair, Matrix.mul_apply, Fintype.sum_sum_type]

theorem mul_unitPair_inr {n m : Type*} [Fintype m] [DecidableEq m] (M : Matrix n (m ⊕ m) ℝ)
    (c : m → ℝ) (t : n) (j : m) :
    (M * (unitPair m c).1) t (Sum.inr j) = M t (Sum.inr j) * c j := by
  simp [unitPair, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]

omit [Fintype d] [DecidableEq d] in
/-- **SwiGLU and GeGLU layers:** one rescaling for every hidden unit. -/
def LayerSyms.gated (χ : Matrix T d ℝ → Matrix T d ℝ) (hid : Fin L → Type)
    [∀ ℓ, Fintype (hid ℓ)] [∀ ℓ, DecidableEq (hid ℓ)] (hσ : Differentiable ℝ σ) :
    LayerSyms (Arch.gated (T := T) (d := d) σ χ hid) where
  alg ℓ := LinearMap.range (unitPair (hid ℓ))
  fderiv_f ℓ X hX N := by
    obtain ⟨c, rfl⟩ := hX
    refine fderiv_eq_of_line (differentiable_f_gated hσ ℓ N) ?_
    refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => ?_
    -- the gate stays, and the value moves along `c_j` times itself
    have h : (fun τ : ℝ => (Arch.gated (T := T) (d := d) σ χ hid).f ℓ
          (N + τ • (N * (unitPair (hid ℓ) c).1)) t j)
        = fun τ : ℝ => σ (N t (Sum.inl j)) * (N t (Sum.inr j) + τ * (N t (Sum.inr j) * c j)) := by
      funext τ
      show σ (N t (Sum.inl j) + τ * (N * (unitPair (hid ℓ) c).1) t (Sum.inl j))
        * (N t (Sum.inr j) + τ * (N * (unitPair (hid ℓ) c).1) t (Sum.inr j)) = _
      rw [mul_unitPair_inl, mul_unitPair_inr, mul_zero, add_zero]
    have e : ((Arch.gated (T := T) (d := d) σ χ hid).f ℓ N * (unitPair (hid ℓ) c).2) t j
        = σ (N t (Sum.inl j)) * (N t (Sum.inr j) * c j) := by
      show ((Arch.gated (T := T) (d := d) σ χ hid).f ℓ N * diagonal c) t j = _
      rw [Matrix.mul_diagonal]
      show σ (N t (Sum.inl j)) * N t (Sum.inr j) * c j = _
      ring
    rw [h, e]
    have h1 : HasDerivAt (fun τ : ℝ => N t (Sum.inr j) + τ * (N t (Sum.inr j) * c j))
        (N t (Sum.inr j) * c j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (N t (Sum.inr j) * c j)).const_add
        (N t (Sum.inr j))
    exact h1.const_mul _

omit [Fintype d] [DecidableEq d] in
theorem finrank_gated_alg (hσ : Differentiable ℝ σ) (ℓ : Fin L) :
    Module.finrank ℝ ((LayerSyms.gated (T := T) (d := d) χ hid hσ).alg ℓ)
      = Fintype.card (hid ℓ) := by
  rw [LayerSyms.gated, LinearMap.finrank_range_of_inj (unitPair_injective _),
    Module.finrank_fintype_fun_eq_card]

end Gated

/-! ### Attention layers -/

section Attention

/-- The matrix that acts on the columns of head `i` by `X i`. -/
def headMat {H n : Type*} [DecidableEq H] (X : H → Matrix n n ℝ) : Matrix (H × n) (H × n) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then X p.1 p.2 q.2 else 0

theorem mul_headMat {l H n : Type*} [Fintype H] [DecidableEq H] [Fintype n]
    (M : Matrix l (H × n) ℝ) (X : H → Matrix n n ℝ) (t : l) (i : H) (k : n) :
    (M * headMat X) t (i, k) = ∑ k', M t (i, k') * X i k' k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [headMat]
  · intro j _ hj
    exact Finset.sum_eq_zero fun k' _ => by simp [headMat, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem headMat_add {H n : Type*} [DecidableEq H] (X X' : H → Matrix n n ℝ) :
    headMat (fun i => X i + X' i) = headMat X + headMat X' := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [headMat, h]

theorem headMat_smul {H n : Type*} [DecidableEq H] (r : ℝ) (X : H → Matrix n n ℝ) :
    headMat (fun i => r • X i) = r • headMat X := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [headMat, h]

/-- The matrix that acts on the columns of the queries by `Y`, of the keys by `-Y^⊤`, and of the
values by `Y'`. -/
def headBlock {n : Type*} (Y Y' : Matrix n n ℝ) : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ :=
  fromBlocks Y 0 0 (fromBlocks (-Yᵀ) 0 0 Y')

theorem headBlock_add {n : Type*} (Y₁ Y₂ Y₁' Y₂' : Matrix n n ℝ) :
    headBlock (Y₁ + Y₂) (Y₁' + Y₂') = headBlock Y₁ Y₁' + headBlock Y₂ Y₂' := by
  unfold headBlock
  rw [Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.transpose_add, neg_add]
  simp only [add_zero]

theorem headBlock_smul {n : Type*} (r : ℝ) (Y Y' : Matrix n n ℝ) :
    headBlock (r • Y) (r • Y') = r • headBlock Y Y' := by
  unfold headBlock
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.transpose_smul, smul_neg]
  simp only [smul_zero]

/-- **The layer symmetries of the heads,** as pairs of matrices: `W_{Q,i} Y_i`, `-W_{K,i} Y_i^⊤`,
`W_{V,i} Y'_i` and `Y'_i W_{O,i}`, where `Y_i` commutes with `R`. -/
def headPair (H : Type*) {n : Type*} [DecidableEq H] [Fintype n] (R : Matrix n n ℝ) :
    (H → commutant R × Matrix n n ℝ) →ₗ[ℝ]
      Matrix (H × (n ⊕ (n ⊕ n))) (H × (n ⊕ (n ⊕ n))) ℝ × Matrix (H × n) (H × n) ℝ where
  toFun Z := (headMat fun i => headBlock (Z i).1 (Z i).2, headMat fun i => (Z i).2)
  map_add' Z Z' := by
    have h1 : (fun i => headBlock (((Z + Z') i).1 : Matrix n n ℝ) ((Z + Z') i).2)
        = fun i => headBlock ((Z i).1 : Matrix n n ℝ) (Z i).2
          + headBlock ((Z' i).1 : Matrix n n ℝ) (Z' i).2 :=
      funext fun i => headBlock_add _ _ _ _
    have h2 : (fun i => ((Z + Z') i).2) = fun i => (Z i).2 + (Z' i).2 := rfl
    rw [h1, h2, headMat_add, headMat_add, Prod.mk_add_mk]
  map_smul' r Z := by
    have h1 : (fun i => headBlock (((r • Z) i).1 : Matrix n n ℝ) ((r • Z) i).2)
        = fun i => r • headBlock ((Z i).1 : Matrix n n ℝ) (Z i).2 :=
      funext fun i => headBlock_smul _ _ _
    have h2 : (fun i => ((r • Z) i).2) = fun i => r • (Z i).2 := rfl
    rw [h1, h2, headMat_smul, headMat_smul, RingHom.id_apply, Prod.smul_mk]

theorem headPair_injective (H : Type*) {n : Type*} [DecidableEq H] [Fintype n]
    (R : Matrix n n ℝ) : Function.Injective (headPair H R) := by
  intro Z Z' h
  funext i
  refine Prod.ext (Subtype.ext (Matrix.ext fun a b => ?_)) (Matrix.ext fun a b => ?_)
  · have h1 := congrFun (congrFun (congrArg Prod.fst h) (i, Sum.inl a)) (i, Sum.inl b)
    simpa [headPair, headMat, headBlock] using h1
  · have h1 := congrFun (congrFun (congrArg Prod.snd h) (i, a)) (i, b)
    simpa [headPair, headMat] using h1

variable {n H : Type*} [DecidableEq H] [Fintype H] [Fintype n] {R : Matrix n n ℝ}

/-- The columns of the queries, keys and values of a product with the first matrix of `headPair`. -/
theorem mul_headPair_query {l : Type*} (M : Matrix l (H × (n ⊕ (n ⊕ n))) ℝ)
    (Z : H → commutant R × Matrix n n ℝ) (t : l) (i : H) (k : n) :
    (M * (headPair H R Z).1) t (i, Sum.inl k)
      = ∑ k', M t (i, Sum.inl k') * ((Z i).1 : Matrix n n ℝ) k' k := by
  refine (mul_headMat M (fun i => headBlock (Z i).1 (Z i).2) t i _).trans ?_
  rw [Fintype.sum_sum_type]
  simp [headBlock]

theorem mul_headPair_key {l : Type*} (M : Matrix l (H × (n ⊕ (n ⊕ n))) ℝ)
    (Z : H → commutant R × Matrix n n ℝ) (t : l) (i : H) (k : n) :
    (M * (headPair H R Z).1) t (i, Sum.inr (Sum.inl k))
      = -∑ k', M t (i, Sum.inr (Sum.inl k')) * ((Z i).1 : Matrix n n ℝ) k k' := by
  refine (mul_headMat M (fun i => headBlock (Z i).1 (Z i).2) t i _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [headBlock]

theorem mul_headPair_value {l : Type*} (M : Matrix l (H × (n ⊕ (n ⊕ n))) ℝ)
    (Z : H → commutant R × Matrix n n ℝ) (t : l) (i : H) (k : n) :
    (M * (headPair H R Z).1) t (i, Sum.inr (Sum.inr k))
      = ∑ k', M t (i, Sum.inr (Sum.inr k')) * (Z i).2 k' k := by
  refine (mul_headMat M (fun i => headBlock (Z i).1 (Z i).2) t i _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [headBlock]

/-- The attention weights only read the scores of the pairs that the mask allows. -/
private theorem attnWeights_congr {sees : T → T → Prop} [DecidableRel sees] {S S' : Matrix T T ℝ}
    (h : ∀ t s, sees t s → S t s = S' t s) : attnWeights sees S = attnWeights sees S' := by
  have hsum : ∀ t, (∑ s', if sees t s' then Real.exp (S t s') else 0)
      = ∑ s', if sees t s' then Real.exp (S' t s') else 0 := fun t =>
    Finset.sum_congr rfl fun s' _ => by
      by_cases h' : sees t s'
      · rw [ite_eq_left h', ite_eq_left h', h t s' h']
      · rw [ite_eq_right h', ite_eq_right h']
  ext t s
  simp only [attnWeights, Matrix.of_apply, hsum]
  by_cases h' : sees t s
  · rw [ite_eq_left h', ite_eq_left h', h t s h']
  · rw [ite_eq_right h', ite_eq_right h']

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- **A score along the layer symmetry of queries and keys:** if `Y` commutes with the kernel `Kr`,
the score of the query `q (1 + τ Y)` and the key `k (1 - τ Y^⊤)` differs from the score of `q` and
`k` by a multiple of `τ²`. -/
private theorem score_line (Kr Y : Matrix n n ℝ) (hY : Y * Kr = Kr * Y) (q k : n → ℝ) (τ : ℝ) :
    (q + τ • (q ᵥ* Y)) ⬝ᵥ (Kr *ᵥ (k - τ • (Y *ᵥ k)))
      = q ⬝ᵥ (Kr *ᵥ k) - τ ^ 2 * ((q ᵥ* Y) ⬝ᵥ (Kr *ᵥ (Y *ᵥ k))) := by
  have h : (q ᵥ* Y) ⬝ᵥ (Kr *ᵥ k) = q ⬝ᵥ (Kr *ᵥ (Y *ᵥ k)) := by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hY]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, h]
  simp only [smul_eq_mul]
  ring

/-- The scores of `Arch.attentionPos` with vectors in the place of the double sum. -/
private theorem score_eq (Kr : Matrix n n ℝ) (q k : n → ℝ) :
    ∑ a, ∑ a', q a * Kr a a' * k a' = q ⬝ᵥ (Kr *ᵥ k) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

variable {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
  {Hd dh : Fin L → Type} [∀ ℓ, Fintype (Hd ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, DecidableEq (Hd ℓ)]

omit [Fintype d] [DecidableEq d] in
/-- **Attention layers:** the layer symmetries of the heads, where the matrices that commute with
`R` commute with the kernel at every pair of tokens that the mask allows. -/
def LayerSyms.attention (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (Hd dh : Fin L → Type) [∀ ℓ, Fintype (Hd ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, DecidableEq (Hd ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, Hd ℓ → T → T → ℝ) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hK : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ) :
    LayerSyms (Arch.attentionPos (T := T) (d := d) sees χ Hd dh K b) where
  alg ℓ := LinearMap.range (headPair (Hd ℓ) (R ℓ))
  fderiv_f ℓ X hX N := by
    obtain ⟨Z, rfl⟩ := hX
    refine fderiv_eq_of_line (differentiable_f_attentionPos sees χ Hd dh K b ℓ N) ?_
    refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 ?_
    rintro ⟨i, k⟩
    set c : ℝ := (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
    -- the queries, keys and values of head `i`, and its scores
    let q : T → dh ℓ → ℝ := fun t' a => N t' (i, Sum.inl a)
    let ky : T → dh ℓ → ℝ := fun s' a => N s' (i, Sum.inr (Sum.inl a))
    let v : T → dh ℓ → ℝ := fun s' a => N s' (i, Sum.inr (Sum.inr a))
    let S₀ : Matrix T T ℝ := Matrix.of fun t' s' => c * (q t' ⬝ᵥ (K ℓ t' s' *ᵥ ky s')) + b ℓ i t' s'
    let S₂ : Matrix T T ℝ := Matrix.of fun t' s' => c * ((q t' ᵥ* ((Z i).1 : Matrix _ _ ℝ))
      ⬝ᵥ (K ℓ t' s' *ᵥ (((Z i).1 : Matrix _ _ ℝ) *ᵥ ky s')))
    -- the output of the layer along the line
    have hline : (fun τ : ℝ => (Arch.attentionPos (T := T) (d := d) sees χ Hd dh K b).f ℓ
          (N + τ • (N * (headPair (Hd ℓ) (R ℓ) Z).1)) t (i, k))
        = fun τ : ℝ => ∑ s, attnWeights sees (S₀ - τ ^ 2 • S₂) t s
            * (v s k + τ * ∑ k', v s k' * (Z i).2 k' k) := by
      funext τ
      have hw : attnWeights sees (Matrix.of fun t' s' => c * (∑ a, ∑ a',
            (N + τ • (N * (headPair (Hd ℓ) (R ℓ) Z).1)) t' (i, Sum.inl a) * K ℓ t' s' a a'
              * (N + τ • (N * (headPair (Hd ℓ) (R ℓ) Z).1)) s' (i, Sum.inr (Sum.inl a')))
            + b ℓ i t' s') = attnWeights sees (S₀ - τ ^ 2 • S₂) := by
        refine attnWeights_congr fun t' s' hts => ?_
        have hq : (fun a => (N + τ • (N * (headPair (Hd ℓ) (R ℓ) Z).1)) t' (i, Sum.inl a))
            = q t' + τ • (q t' ᵥ* ((Z i).1 : Matrix _ _ ℝ)) := by
          funext a
          show N t' (i, Sum.inl a) + τ * (N * (headPair (Hd ℓ) (R ℓ) Z).1) t' (i, Sum.inl a) = _
          rw [mul_headPair_query]
          rfl
        have hk : (fun a => (N + τ • (N * (headPair (Hd ℓ) (R ℓ) Z).1)) s'
              (i, Sum.inr (Sum.inl a)))
            = ky s' - τ • (((Z i).1 : Matrix _ _ ℝ) *ᵥ ky s') := by
          funext a
          show N s' (i, Sum.inr (Sum.inl a))
            + τ * (N * (headPair (Hd ℓ) (R ℓ) Z).1) s' (i, Sum.inr (Sum.inl a)) = _
          rw [mul_headPair_key, mul_neg, ← sub_eq_add_neg]
          show _ = ky s' a - τ * ∑ k', ((Z i).1 : Matrix _ _ ℝ) a k' * ky s' k'
          simp only [mul_comm (N s' _)]
          rfl
        have h1 := score_eq (K ℓ t' s')
          (fun a => (N + τ • (N * (headPair (Hd ℓ) (R ℓ) Z).1)) t' (i, Sum.inl a))
          (fun a => (N + τ • (N * (headPair (Hd ℓ) (R ℓ) Z).1)) s' (i, Sum.inr (Sum.inl a)))
        rw [hq, hk, score_line _ _ (hK ℓ _ (Z i).1.2 t' s' hts)] at h1
        rw [Matrix.of_apply, h1]
        show _ = c * (q t' ⬝ᵥ (K ℓ t' s' *ᵥ ky s')) + b ℓ i t' s'
          - τ ^ 2 * (c * ((q t' ᵥ* ((Z i).1 : Matrix _ _ ℝ))
            ⬝ᵥ (K ℓ t' s' *ᵥ (((Z i).1 : Matrix _ _ ℝ) *ᵥ ky s'))))
        ring
      show ∑ s, attnWeights sees _ t s * _ = _
      rw [hw]
      refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
      show N s (i, Sum.inr (Sum.inr k))
        + τ * (N * (headPair (Hd ℓ) (R ℓ) Z).1) s (i, Sum.inr (Sum.inr k)) = _
      rw [mul_headPair_value]
    -- the weights do not move to first order
    have hS : HasDerivAt (fun τ : ℝ => S₀ - τ ^ 2 • S₂) 0 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      refine hasDerivAt_pi.2 fun t' => hasDerivAt_pi.2 fun s' => ?_
      show HasDerivAt (fun τ : ℝ => S₀ t' s' - τ ^ 2 * S₂ t' s') 0 0
      simpa using (h1.mul_const (S₂ t' s')).const_sub (S₀ t' s')
    have hW : HasDerivAt (fun τ : ℝ => attnWeights sees (S₀ - τ ^ 2 • S₂)) 0 0 := by
      have h1 : DifferentiableAt ℝ (attnWeights sees) (S₀ - (0 : ℝ) ^ 2 • S₂) :=
        ((analyticOnNhd_attnWeights sees) _ (Set.mem_univ _)).differentiableAt
      exact (h1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hS).congr_deriv (map_zero _)
    rw [hline]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset T)) fun s _ =>
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 hW t) s).fun_mul
        (((hasDerivAt_id (0 : ℝ)).mul_const (∑ k', v s k' * (Z i).2 k' k)).const_add (v s k))
    refine hsum.congr_deriv ?_
    -- both sides are the sum over the tokens and over the columns of the values
    show _ = ((Arch.attentionPos (T := T) (d := d) sees χ Hd dh K b).f ℓ N
      * headMat fun i => (Z i).2) t (i, k)
    rw [mul_headMat]
    have h0 : ∀ k', (Arch.attentionPos (T := T) (d := d) sees χ Hd dh K b).f ℓ N t (i, k')
        = ∑ s, attnWeights sees S₀ t s * v s k' := by
      intro k'
      show ∑ s, attnWeights sees _ t s * _ = _
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 2
      refine congrArg _ (Matrix.ext fun t' s' => ?_)
      show c * (∑ a, ∑ a', q t' a * K ℓ t' s' a a' * ky s' a') + b ℓ i t' s' = _
      rw [score_eq]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k' _ =>
      congrArg (· * (Z i).2 k' k) (h0 k').symm)
    have h2 : (S₀ - (0 : ℝ) ^ 2 • S₂) = S₀ := by
      rw [zero_pow two_ne_zero, zero_smul, sub_zero]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h2, Matrix.zero_apply, zero_mul, zero_add, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ => (mul_assoc _ _ _).symm

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- The dimension of the symmetries of the heads: `r_R + d_h²` for each head, with `r_R` the
dimension of the matrices that commute with `R`. -/
theorem finrank_headPair (H : Type*) {n : Type*} [DecidableEq H] [Fintype H] [Fintype n]
    (R : Matrix n n ℝ) : Module.finrank ℝ (LinearMap.range (headPair H R))
      = Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card n ^ 2) := by
  rw [LinearMap.finrank_range_of_inj (headPair_injective H R), Module.finrank_pi_fintype]
  have h : Module.finrank ℝ (commutant R × Matrix n n ℝ)
      = Module.finrank ℝ (commutant R) + Fintype.card n ^ 2 := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  rw [Finset.sum_congr rfl fun i _ => h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Attention

/-! ### Layers of two kinds -/

section Sum

/-- Two pairs of matrices as one pair of block matrices. -/
def sumPair (a a' w w' : Type*) :
    ((Matrix a a ℝ × Matrix w w ℝ) × (Matrix a' a' ℝ × Matrix w' w' ℝ)) →ₗ[ℝ]
      Matrix (a ⊕ a') (a ⊕ a') ℝ × Matrix (w ⊕ w') (w ⊕ w') ℝ where
  toFun X := (fromBlocks X.1.1 0 0 X.2.1, fromBlocks X.1.2 0 0 X.2.2)
  map_add' X X' := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Matrix.fromBlocks_add, add_zero]
  map_smul' r X := by
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Matrix.fromBlocks_smul, smul_zero,
      RingHom.id_apply]

theorem sumPair_injective (a a' w w' : Type*) : Function.Injective (sumPair a a' w w') := by
  intro X X' h
  obtain ⟨h1, -, -, h2⟩ := Matrix.fromBlocks_inj.1 (congrArg Prod.fst h)
  obtain ⟨h3, -, -, h4⟩ := Matrix.fromBlocks_inj.1 (congrArg Prod.snd h)
  exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)

variable {A B : Arch T d L}

/-- The symmetries of two kinds of layers, side by side. -/
def LayerSyms.sum (YA : LayerSyms A) (YB : LayerSyms B) (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) : LayerSyms (A.sum B) where
  alg ℓ := LinearMap.range ((sumPair (A.r ℓ) (B.r ℓ) (A.w ℓ) (B.w ℓ)).comp
    ((YA.alg ℓ).subtype.prodMap (YB.alg ℓ).subtype))
  fderiv_f ℓ X hX N := by
    obtain ⟨⟨X₁, X₂⟩, rfl⟩ := hX
    refine fderiv_eq_of_line (differentiable_f_sum (hA ℓ) (hB ℓ) N) ?_
    -- the two parts of the numbers that the layer reads, along the line
    have e₁ : (N * (fromBlocks X₁.1.1 0 0 X₂.1.1)).submatrix id Sum.inl
        = N.submatrix id Sum.inl * X₁.1.1 := by
      ext t j
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have e₂ : (N * (fromBlocks X₁.1.1 0 0 X₂.1.1)).submatrix id Sum.inr
        = N.submatrix id Sum.inr * X₂.1.1 := by
      ext t j
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    have line : ∀ {V W : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
        [NormedSpace ℝ W] {f : V → W} (_ : Differentiable ℝ f) (M v : V),
        HasDerivAt (fun τ : ℝ => f (M + τ • v)) (fderiv ℝ f M v) 0 := by
      intro V W _ _ _ _ f hf M v
      have h1 : HasDerivAt (fun τ : ℝ => M + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add M
      exact (hf M).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
    have h₁ := (line (hA ℓ) (N.submatrix id Sum.inl)
      (N.submatrix id Sum.inl * X₁.1.1)).congr_deriv (YA.fderiv_f ℓ _ X₁.2 _)
    have h₂ := (line (hB ℓ) (N.submatrix id Sum.inr)
      (N.submatrix id Sum.inr * X₂.1.1)).congr_deriv (YB.fderiv_f ℓ _ X₂.2 _)
    refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 ?_
    rintro (j | j)
    · refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 h₁ t) j).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · show _ = ((A.sum B).f ℓ N * fromBlocks X₁.1.2 0 0 X₂.1.2) t (Sum.inl j)
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp
      · refine Filter.Eventually.of_forall fun τ => ?_
        show A.f ℓ ((N + τ • (N * fromBlocks X₁.1.1 0 0 X₂.1.1)).submatrix id Sum.inl) t j = _
        rw [← e₁]
        rfl
    · refine (hasDerivAt_pi.1 (hasDerivAt_pi.1 h₂ t) j).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · show _ = ((A.sum B).f ℓ N * fromBlocks X₁.1.2 0 0 X₂.1.2) t (Sum.inr j)
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
        simp
      · refine Filter.Eventually.of_forall fun τ => ?_
        show B.f ℓ ((N + τ • (N * fromBlocks X₁.1.1 0 0 X₂.1.1)).submatrix id Sum.inr) t j = _
        rw [← e₂]
        rfl

omit [Fintype d] [DecidableEq d] in
theorem finrank_sum_alg (YA : LayerSyms A) (YB : LayerSyms B)
    (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) (ℓ : Fin L) :
    Module.finrank ℝ ((YA.sum YB hA hB).alg ℓ)
      = Module.finrank ℝ (YA.alg ℓ) + Module.finrank ℝ (YB.alg ℓ) := by
  have h : Function.Injective ((sumPair (A.r ℓ) (B.r ℓ) (A.w ℓ) (B.w ℓ)).comp
      ((YA.alg ℓ).subtype.prodMap (YB.alg ℓ).subtype)) := by
    intro X X' h
    have h1 := sumPair_injective _ _ _ _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  exact (LinearMap.finrank_range_of_inj h).trans Module.finrank_prod

end Sum

/-! ### Rigid reads -/

section Rigid

omit [Fintype d] in
/-- **Two scales `1` and `s`,** with pairwise different positive entries, and a matrix with the
columns of the identity: equation (8) has only the trivial solution. -/
private theorem eq_zero_of_identity {s μ : d → ℝ} (hs : Function.Injective s) (hs0 : ∀ a, 0 < s a)
    {Ξ : Matrix d d ℝ} (hΞ : Ξᵀ = -Ξ)
    (h : ∀ a b, (s a - s b) * Ξ a b + s a * (μ a * if a = b then 1 else 0) = 0) :
    Ξ = 0 ∧ μ = 0 := by
  have h0 : ∀ a, Ξ a a = 0 := fun a => by
    have h1 := congrFun (congrFun hΞ a) a
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h1
    linarith
  constructor
  · ext a b
    by_cases hab : a = b
    · rw [← hab]
      exact h0 a
    · have h1 := h a b
      rw [ite_eq_right hab, mul_zero, mul_zero, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 fun he => hab (hs he))
  · funext a
    have h1 := h a a
    rw [sub_self, zero_mul, zero_add, ite_eq_left rfl, mul_one] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hs0 a).ne'

omit [DecidableEq d] in
/-- A scale with pairwise different positive entries. -/
private theorem exists_scale : ∃ s : d → ℝ, Function.Injective s ∧ ∀ a, 0 < s a := by
  refine ⟨fun a => ((Fintype.equivFin d a : ℕ) : ℝ) + 1, fun a b h => ?_, fun a => by positivity⟩
  have h1 : ((Fintype.equivFin d a : ℕ) : ℝ) = (Fintype.equivFin d b : ℕ) := by
    simpa using h
  exact (Fintype.equivFin d).injective (Fin.ext (Nat.cast_injective h1))

/-- The matrix with the columns `u_{ψ c}` of the identity. -/
private def cols {r : Type*} (ψ : r → d) : Matrix d r ℝ :=
  Matrix.of fun a c => if a = ψ c then 1 else 0

private theorem mul_cols {r : Type*} (Ξ : Matrix d d ℝ) (s : d → ℝ) (ψ : r → d) (a : d) (c : r) :
    (Ξ * (diagonal s * cols ψ)) a c = Ξ a (ψ c) * s (ψ c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ψ c)]
  · rw [Matrix.diagonal_mul]
    simp [cols]
  · intro b _ hb
    rw [Matrix.diagonal_mul]
    simp [cols, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`tanh` and GELU layers with at least `d` hidden units have a rigid read.** -/
theorem exists_rigid_mlp {m w : Type*} [Fintype m] (h : Fintype.card d ≤ Fintype.card m) :
    ∃ (W : Matrix d m ℝ) (s₁ s₂ : d → ℝ),
      Rigid (⊥ : Submodule ℝ (Matrix m m ℝ × Matrix w w ℝ)) W s₁ s₂ := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨s, hs, hs0⟩ := exists_scale (d := d)
  -- the columns of the identity at the hidden units `e a`, and zero elsewhere
  let W : Matrix d m ℝ := Matrix.of fun a j => if e a = j then 1 else 0
  refine ⟨W, 1, s, fun Ξ hΞ μ X hX he => ?_⟩
  rw [(Submodule.mem_bot ℝ).1 hX] at he ⊢
  have hW : ∀ (u : d → ℝ) a b, (Ξ * (diagonal u * W)) a (e b) = Ξ a b * u b := by
    intro u a b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.diagonal_mul]
      simp [W]
    · intro b' _ hb'
      rw [Matrix.diagonal_mul]
      simp [W, hb']
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  obtain ⟨h1, h2⟩ := eq_zero_of_identity (μ := μ) hs hs0 hΞ fun a b => by
    have h3 := he a (e b)
    rw [hW, hW, Prod.fst_zero, Matrix.mul_zero, Matrix.zero_apply] at h3
    have h4 : W a (e b) = if a = b then 1 else 0 := by simp [W]
    rw [h4] at h3
    simp only [Pi.one_apply] at h3
    linear_combination h3
  exact ⟨h1, h2, rfl⟩

/-- **SwiGLU and GeGLU layers with at least `d` hidden units have a rigid read.** -/
theorem exists_rigid_gated {m : Type*} [Fintype m] [DecidableEq m] [Nonempty d]
    (h : Fintype.card d ≤ Fintype.card m) : ∃ (W : Matrix d (m ⊕ m) ℝ) (s₁ s₂ : d → ℝ),
      Rigid (LinearMap.range (unitPair m)) W s₁ s₂ := by
  obtain ⟨W, s₁, s₂, hW⟩ := exists_rigid_mlp (w := m) h
  obtain ⟨s, hs, hs0⟩ := exists_scale (d := d)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  -- the gate columns are those of the identity, and all value columns are `1`
  let W : Matrix d (m ⊕ m) ℝ := Matrix.of fun a j =>
    Sum.elim (fun j => if e a = j then 1 else 0) (fun _ => 1) j
  refine ⟨W, 1, s, fun Ξ hΞ μ X hX he => ?_⟩
  obtain ⟨c, rfl⟩ := hX
  have hW : ∀ (u : d → ℝ) a b, (Ξ * (diagonal u * W)) a (Sum.inl (e b)) = Ξ a b * u b := by
    intro u a b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.diagonal_mul]
      simp [W]
    · intro b' _ hb'
      rw [Matrix.diagonal_mul]
      simp [W, hb']
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  obtain ⟨h1, h2⟩ := eq_zero_of_identity (μ := μ) hs hs0 hΞ fun a b => by
    have h3 := he a (Sum.inl (e b))
    rw [hW, hW, mul_unitPair_inl] at h3
    have h4 : W a (Sum.inl (e b)) = if a = b then 1 else 0 := by simp [W]
    rw [h4] at h3
    simp only [Pi.one_apply] at h3
    linear_combination h3
  refine ⟨h1, h2, ?_⟩
  -- then the value columns do not move
  have hc : c = 0 := by
    funext j
    obtain ⟨a⟩ := ‹Nonempty d›
    have h3 := he a (Sum.inr j)
    rw [h1, h2, mul_unitPair_inr, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply] at h3
    have h4 : W a (Sum.inr j) = 1 := rfl
    rw [h4] at h3
    simp only [Pi.one_apply, Pi.zero_apply] at h3
    have h5 : s a * c j = 0 := by linear_combination -h3
    exact (mul_eq_zero.1 h5).resolve_left (hs0 a).ne'
  rw [hc, map_zero]

omit [DecidableEq d] in
/-- `d` coordinates are covered by `H` blocks of `d_h ≤ d` coordinates if `d ≤ H d_h`. -/
private theorem exists_cover {H n : Type*} [Fintype H] [Fintype n]
    (h1 : Fintype.card n ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card n) :
    ∃ ψ : H → n → d, (∀ i, Function.Injective (ψ i)) ∧ ∀ a, ∃ i k, ψ i k = a := by
  let eH := Fintype.equivFin H
  let en := Fintype.equivFin n
  let ed := Fintype.equivFin d
  have pos : ∀ k : n, 0 < Fintype.card d := fun k =>
    lt_of_lt_of_le (Fintype.card_pos_iff.2 ⟨k⟩) h1
  refine ⟨fun i k => ed.symm ⟨((eH i : ℕ) * Fintype.card n + en k) % Fintype.card d,
    Nat.mod_lt _ (pos k)⟩, fun i k k' h => ?_, fun a => ?_⟩
  · have h3 := congrArg Fin.val (ed.symm.injective h)
    have h4 : (en k : ℕ) ≡ en k' [MOD Fintype.card d] := Nat.ModEq.add_left_cancel' _ h3
    exact en.injective (Fin.ext (h4.eq_of_lt_of_lt ((en k).2.trans_le h1) ((en k').2.trans_le h1)))
  · have hn : 0 < Fintype.card n := by
      by_contra h
      have h0 : Fintype.card n = 0 := by omega
      rw [h0, Nat.mul_zero] at h2
      exact absurd (Fintype.card_pos_iff.2 ⟨a⟩) (by omega)
    have hi : (ed a : ℕ) / Fintype.card n < Fintype.card H :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (ed a).2.trans_le h2)
    refine ⟨eH.symm ⟨(ed a : ℕ) / Fintype.card n, hi⟩,
      en.symm ⟨(ed a : ℕ) % Fintype.card n, Nat.mod_lt _ hn⟩, ?_⟩
    apply ed.injective
    refine Fin.ext ?_
    simp only [Equiv.apply_symm_apply]
    rw [Nat.div_add_mod', Nat.mod_eq_of_lt (ed a).2]

/-- **Attention layers with `d_h ≤ d ≤ H d_h` have a rigid read.** "Take `M_i` diagonal, with
nonzero entries `m_c` at the `d_h` indices `c` of the `i`-th block of coordinates and zeros
elsewhere." Here all `m_c` are `1`: the columns of `W_{Q,i}`, `W_{K,i}` and `W_{V,i}` are those of
the identity at the `i`-th block. -/
theorem exists_rigid_attention {H n : Type*} [Fintype H] [DecidableEq H] [Fintype n]
    (R : Matrix n n ℝ) (h1 : Fintype.card n ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card n) :
    ∃ (W : Matrix d (H × (n ⊕ (n ⊕ n))) ℝ) (s₁ s₂ : d → ℝ),
      Rigid (LinearMap.range (headPair H R)) W s₁ s₂ := by
  obtain ⟨ψ, hψ, hcov⟩ := exists_cover (H := H) h1 h2
  obtain ⟨s, hs, hs0⟩ := exists_scale (d := d)
  let φ : H × (n ⊕ (n ⊕ n)) → d := fun p => ψ p.1 (Sum.elim id (Sum.elim id id) p.2)
  refine ⟨cols φ, 1, s, fun Ξ hΞ μ X hX he => ?_⟩
  obtain ⟨Z, rfl⟩ := hX
  have h0 : ∀ a, Ξ a a = 0 := fun a => by
    have h3 := congrFun (congrFun hΞ a) a
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h3
    linarith
  -- the equation at the column `k` of the queries, keys and values of head `i`
  have eqs : ∀ a i k,
      (s a - s (ψ i k)) * Ξ a (ψ i k) + s a * (μ a * (if a = ψ i k then 1 else 0)
          - ∑ k', (if a = ψ i k' then 1 else 0) * ((Z i).1 : Matrix n n ℝ) k' k) = 0
        ∧ (s a - s (ψ i k)) * Ξ a (ψ i k) + s a * (μ a * (if a = ψ i k then 1 else 0)
          + ∑ k', (if a = ψ i k' then 1 else 0) * ((Z i).1 : Matrix n n ℝ) k k') = 0
        ∧ (s a - s (ψ i k)) * Ξ a (ψ i k) + s a * (μ a * (if a = ψ i k then 1 else 0)
          - ∑ k', (if a = ψ i k' then 1 else 0) * (Z i).2 k' k) = 0 := by
    intro a i k
    have e₁ := he a (i, Sum.inl k)
    have e₂ := he a (i, Sum.inr (Sum.inl k))
    have e₃ := he a (i, Sum.inr (Sum.inr k))
    rw [mul_cols, mul_cols, mul_headPair_query] at e₁
    rw [mul_cols, mul_cols, mul_headPair_key] at e₂
    rw [mul_cols, mul_cols, mul_headPair_value] at e₃
    change s a * (Ξ a (ψ i k) * 1) - 1 * (Ξ a (ψ i k) * s (ψ i k))
      + 1 * s a * (μ a * (if a = ψ i k then 1 else 0)
        - ∑ k', (if a = ψ i k' then 1 else 0) * ((Z i).1 : Matrix n n ℝ) k' k) = 0 at e₁
    change s a * (Ξ a (ψ i k) * 1) - 1 * (Ξ a (ψ i k) * s (ψ i k))
      + 1 * s a * (μ a * (if a = ψ i k then 1 else 0)
        - -∑ k', (if a = ψ i k' then 1 else 0) * ((Z i).1 : Matrix n n ℝ) k k') = 0 at e₂
    change s a * (Ξ a (ψ i k) * 1) - 1 * (Ξ a (ψ i k) * s (ψ i k))
      + 1 * s a * (μ a * (if a = ψ i k then 1 else 0)
        - ∑ k', (if a = ψ i k' then 1 else 0) * (Z i).2 k' k) = 0 at e₃
    exact ⟨by linear_combination e₁, by linear_combination e₂, by linear_combination e₃⟩
  -- a sum over the columns of head `i` at a row of its block
  have sums : ∀ i j (y : n → ℝ), ∑ k', (if ψ i j = ψ i k' then 1 else 0) * y k' = y j := by
    intro i j y
    rw [Finset.sum_eq_single j]
    · simp
    · intro k' _ hk'
      rw [ite_eq_right fun h => hk' (hψ i h).symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the symmetries of queries and keys are antisymmetric
  have hY : ∀ i j k, ((Z i).1 : Matrix n n ℝ) j k = -((Z i).1 : Matrix n n ℝ) k j := by
    intro i j k
    obtain ⟨e₁, e₂, -⟩ := eqs (ψ i j) i k
    rw [sums i j fun k' => ((Z i).1 : Matrix n n ℝ) k' k] at e₁
    rw [sums i j fun k' => ((Z i).1 : Matrix n n ℝ) k k'] at e₂
    have h3 : s (ψ i j) * (((Z i).1 : Matrix n n ℝ) j k + ((Z i).1 : Matrix n n ℝ) k j) = 0 := by
      linear_combination e₂ - e₁
    linarith [(mul_eq_zero.1 h3).resolve_left (hs0 _).ne']
  -- so they vanish
  have hY0 : ∀ i j k, ((Z i).1 : Matrix n n ℝ) j k = 0 := by
    intro i j k
    by_cases hjk : j = k
    · subst hjk
      linarith [hY i j j]
    · have hne : ψ i j ≠ ψ i k := fun h => hjk (hψ i h)
      obtain ⟨e₁, -, -⟩ := eqs (ψ i j) i k
      obtain ⟨e₂, -, -⟩ := eqs (ψ i k) i j
      rw [sums i j fun k' => ((Z i).1 : Matrix n n ℝ) k' k, ite_eq_right hne] at e₁
      rw [sums i k fun k' => ((Z i).1 : Matrix n n ℝ) k' j, ite_eq_right hne.symm] at e₂
      have h3 := congrFun (congrFun hΞ (ψ i j)) (ψ i k)
      rw [Matrix.transpose_apply, Matrix.neg_apply] at h3
      have h4 : (s (ψ i j) + s (ψ i k)) * ((Z i).1 : Matrix n n ℝ) j k = 0 := by
        have h5 := hY i k j
        rw [h3, h5] at e₂
        linear_combination e₂ - e₁
      exact (mul_eq_zero.1 h4).resolve_left (add_pos (hs0 _) (hs0 _)).ne'
  -- and the equation is that of the identity
  have key : ∀ a b, (s a - s b) * Ξ a b + s a * (μ a * if a = b then 1 else 0) = 0 := by
    intro a b
    obtain ⟨i, k, rfl⟩ := hcov b
    obtain ⟨e₁, -, -⟩ := eqs a i k
    have h3 : ∑ k', (if a = ψ i k' then 1 else 0) * ((Z i).1 : Matrix n n ℝ) k' k = 0 :=
      Finset.sum_eq_zero fun k' _ => by rw [hY0, mul_zero]
    rw [h3, sub_zero] at e₁
    exact e₁
  obtain ⟨hΞ0, hμ0⟩ := eq_zero_of_identity hs hs0 hΞ key
  refine ⟨hΞ0, hμ0, ?_⟩
  have hZ : Z = 0 := by
    funext i
    refine Prod.ext (Subtype.ext (Matrix.ext fun j k => hY0 i j k)) (Matrix.ext fun j k => ?_)
    obtain ⟨-, -, e₃⟩ := eqs (ψ i j) i k
    rw [sums i j fun k' => (Z i).2 k' k, hΞ0, hμ0] at e₃
    simp only [Matrix.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add, zero_sub] at e₃
    have h3 : s (ψ i j) * (Z i).2 j k = 0 := by linear_combination -e₃
    exact (mul_eq_zero.1 h3).resolve_left (hs0 _).ne'
  rw [hZ, map_zero]

variable {a a' w w' : Type*} [Fintype a] [Fintype a']
  {alg : Submodule ℝ (Matrix a a ℝ × Matrix w w ℝ)}
  {alg' : Submodule ℝ (Matrix a' a' ℝ × Matrix w' w' ℝ)}

omit [DecidableEq d] in
/-- **A layer of two kinds of which the second one is empty** has a rigid read if the first one has.
-/
theorem exists_rigid_sum_left [DecidableEq d] [IsEmpty a'] [IsEmpty w']
    (h : ∃ (W : Matrix d a ℝ) (s₁ s₂ : d → ℝ), Rigid alg W s₁ s₂) :
    ∃ (W : Matrix d (a ⊕ a') ℝ) (s₁ s₂ : d → ℝ), Rigid (LinearMap.range ((sumPair a a' w w').comp
      (alg.subtype.prodMap alg'.subtype))) W s₁ s₂ := by
  obtain ⟨W, s₁, s₂, h⟩ := h
  refine ⟨Matrix.of fun i j => Sum.elim (W i) isEmptyElim j, s₁, s₂, fun Ξ hΞ μ X hX he => ?_⟩
  obtain ⟨⟨X₁, X₂⟩, rfl⟩ := hX
  obtain ⟨h1, h2, h3⟩ := h Ξ hΞ μ X₁.1 X₁.2 fun i k => by
    have h4 := he i (Sum.inl k)
    have h5 : ((Matrix.of fun i j => Sum.elim (W i) (isEmptyElim : a' → ℝ) j)
        * fromBlocks X₁.1.1 0 0 X₂.1.1) i (Sum.inl k) = (W * X₁.1.1) i k := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply]
    change _ + s₁ i * s₂ i * (μ i * W i k - ((Matrix.of fun i j =>
      Sum.elim (W i) (isEmptyElim : a' → ℝ) j) * fromBlocks X₁.1.1 0 0 X₂.1.1) i (Sum.inl k)) = 0
      at h4
    rw [h5] at h4
    exact h4
  refine ⟨h1, h2, ?_⟩
  have h6 : X₁ = 0 := Subtype.ext h3
  have h7 : X₂ = 0 := Subtype.ext (Prod.ext (Matrix.ext fun i => isEmptyElim i)
    (Matrix.ext fun i => isEmptyElim i))
  rw [h6, h7]
  exact map_zero _

omit [DecidableEq d] in
/-- **A layer of two kinds of which the first one is empty** has a rigid read if the second one has.
-/
theorem exists_rigid_sum_right [DecidableEq d] [IsEmpty a] [IsEmpty w]
    (h : ∃ (W : Matrix d a' ℝ) (s₁ s₂ : d → ℝ), Rigid alg' W s₁ s₂) :
    ∃ (W : Matrix d (a ⊕ a') ℝ) (s₁ s₂ : d → ℝ), Rigid (LinearMap.range ((sumPair a a' w w').comp
      (alg.subtype.prodMap alg'.subtype))) W s₁ s₂ := by
  obtain ⟨W, s₁, s₂, h⟩ := h
  refine ⟨Matrix.of fun i j => Sum.elim isEmptyElim (W i) j, s₁, s₂, fun Ξ hΞ μ X hX he => ?_⟩
  obtain ⟨⟨X₁, X₂⟩, rfl⟩ := hX
  obtain ⟨h1, h2, h3⟩ := h Ξ hΞ μ X₂.1 X₂.2 fun i k => by
    have h4 := he i (Sum.inr k)
    have h5 : ((Matrix.of fun i j => Sum.elim (isEmptyElim : a → ℝ) (W i) j)
        * fromBlocks X₁.1.1 0 0 X₂.1.1) i (Sum.inr k) = (W * X₂.1.1) i k := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Matrix.mul_apply]
    change _ + s₁ i * s₂ i * (μ i * W i k - ((Matrix.of fun i j =>
      Sum.elim (isEmptyElim : a → ℝ) (W i) j) * fromBlocks X₁.1.1 0 0 X₂.1.1) i (Sum.inr k)) = 0
      at h4
    rw [h5] at h4
    exact h4
  refine ⟨h1, h2, ?_⟩
  have h6 : X₂ = 0 := Subtype.ext h3
  have h7 : X₁ = 0 := Subtype.ext (Prod.ext (Matrix.ext fun i => isEmptyElim i)
    (Matrix.ext fun i => isEmptyElim i))
  rw [h6, h7]
  exact map_zero _

end Rigid

end Diffusion
