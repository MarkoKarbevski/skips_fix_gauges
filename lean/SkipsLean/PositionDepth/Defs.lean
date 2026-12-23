import SkipsLean.DepthMixed.AttentionFree
import SkipsLean.EqualRows.CountAttention
import SkipsLean.Network.TransformerPos

/-!
# Attention blocks with a position kernel, written with one matrix for every pair of tokens

`Network/AttentionPos.lean` has one block for rotary position embeddings and for a fixed position
bias: the score of token `s` for token `t` in head `i` is `q_t K(t, s) k_s^⊤ / √d_h + b_i(t, s)`,
with a fixed kernel `K` and a fixed bias `b`. So a head enters the block through the matrices
`Γ_i(t, s) = W_{Q,i} K(t, s) W_{K,i}^⊤ / √d_h`, one for every pair of tokens, and through
`C_i = W_{V,i} W_{O,i}`. This file has the definitions of `DepthMixed/AttentionFree.lean` and
`EqualRows/CountAttention.lean` for such scores. For `K = 1` and `b = 0` they are the old ones.

* `kernelProd K WQ WK t s`: the matrix `Γ(t, s)`.
* `pairScores Γ b n`: the scores `n_t Γ(t, s) n_s^⊤ + b(t, s)`; `pairWeights`: their softmax.
* `pairScoreDot`, `pairHeadsDot`: the derivative of the scores and of the output of the block,
  written with the attention weights `π`; the bias does not enter them.
* `pairHeadsLHS`: the left side of the identity for the block with the weights `π`.
* `dotAttentionPos`: the derivative of the output with the queries `λ Q_i`, along a direction of the
  input, the read and the write.
* `IsAttentionPosBlock`: block `k` of a network is an attention block with the kernel `K` and the
  bias `b`, up to the names of its columns and rows.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d]

/-- The matrix `Γ(t, s) = W_Q K(t, s) W_K^⊤ / √d_h` through which the queries and the keys of a head
enter the score of token `s` for token `t`. -/
noncomputable def kernelProd {dh : Type*} [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (WQ WK : Matrix d dh ℝ) (t s : T) : Matrix d d ℝ :=
  (Real.sqrt (Fintype.card dh))⁻¹ • (WQ * K t s * WKᵀ)

/-- The scores `n_t Γ(t, s) n_s^⊤ + b(t, s)` of one head. -/
def pairScores (Γ : T → T → Matrix d d ℝ) (b : T → T → ℝ) (n : Matrix T d ℝ) : Matrix T T ℝ :=
  Matrix.of fun t s => (n t ᵥ* Γ t s) ⬝ᵥ n s + b t s

/-- The attention weights of all heads at `n`. -/
noncomputable def pairWeights (sees : T → T → Prop) [DecidableRel sees] {H : Type*}
    (Γ : H → T → T → Matrix d d ℝ) (b : H → T → T → ℝ) (n : Matrix T d ℝ) (i : H) : Matrix T T ℝ :=
  attnWeights sees (pairScores (Γ i) (b i) n)

/-- The derivative of the scores of head `i`, when `n` moves along `nd` and `Γ_i` along `Γd_i`. -/
def pairScoreDot {H : Type*} (Γ Γd : H → T → T → Matrix d d ℝ) (nd n : Matrix T d ℝ) (i : H) :
    Matrix T T ℝ :=
  Matrix.of fun t s => (nd t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ nd s
    + (n t ᵥ* Γd i t s) ⬝ᵥ n s

/-- The derivative `ẇ(n, π)` of the output of the heads, written with the weights `π`. -/
def pairHeadsDot {H : Type*} [Fintype H] (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ) (π : H → Matrix T T ℝ)
    (nd n : Matrix T d ℝ) : Matrix T d ℝ :=
  ∑ i, (weightDot (π i) (pairScoreDot Γ Γd nd n i) * n * C i + π i * nd * C i + π i * n * Cd i)

/-- The left side of the identity for an attention block with the weights `π`, before the network
`𝓑_{>k}`: `𝐃𝓑(out) ẇ + 𝐃_θ 𝓑(out) η`. -/
noncomputable def pairHeadsLHS {dIn dOut : Type*} [Fintype dIn] [Fintype dOut] (A : Arch T d L)
    (θ : Params A dIn dOut) (k : Fin (L + 1)) (η : Params A dIn dOut) {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ) (Γd : H → T → T → Matrix d d ℝ)
    (Cd : H → Matrix d d ℝ) (Z : Matrix d d ℝ) (π : H → Matrix T T ℝ) (n : Matrix T d ℝ) :
    Matrix T dOut ℝ :=
  fderiv ℝ (fun h : Matrix T d ℝ => suffix A 0 θ k h) (headsOut C π n)
      (pairHeadsDot Γ C Γd Cd π (tangentRMS Z n) n)
    + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' k (headsOut C π n)) θ η

/-- The derivative of the output of an attention block with the weights `y`, in the input, the read
and the write along `(u, ρ, ω)`, when the queries are `λ Q_i`, the keys `Km_i`, the values `VV_i`
and the outputs `OO_i`. -/
noncomputable def dotAttentionPos [DecidableEq T] (sees : T → T → Prop) [DecidableRel sees]
    {H dh : Type} [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Matrix T d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) :
    Matrix T d ℝ :=
  pairHeadsDot (fun i => kernelProd K (lam • Q i) (Km i)) (fun i => VV i * OO i)
    (fun i t s => kernelProd K (headPart Sum.inl q.2.1 i) (Km i) t s
      + kernelProd K (lam • Q i) (headPart (Sum.inr ∘ Sum.inl) q.2.1 i) t s)
    (fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
    (offWeights sees p.2) q.1 p.1

/-- Block `k` of `A` is an attention block with the heads `H` of width `dh`, the position kernel `K`
and the position bias `b`: its map is that of `Arch.attentionPos`, up to the names `er`, `ew` of the
columns of the read and the rows of the write. -/
structure IsAttentionPosBlock (A : Arch T d L) (k : Fin L) (sees : T → T → Prop)
    [DecidableRel sees] (H dh : Type) [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (b : H → T → T → ℝ) where
  er : A.r k ≃ H × (dh ⊕ (dh ⊕ dh))
  ew : A.w k ≃ H × dh
  f_eq : ∀ (M : Matrix T (A.r k) ℝ) (t : T) (p : A.w k), A.f k M t p
    = ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
          * (∑ j, ∑ j', M t' (er.symm ((ew p).1, Sum.inl j)) * K t' s' j j'
              * M s' (er.symm ((ew p).1, Sum.inr (Sum.inl j'))))
          + b (ew p).1 t' s') t s
        * M s (er.symm ((ew p).1, Sum.inr (Sum.inr (ew p).2)))

/-- A block of `Arch.attentionPos ⊕ B` without columns and rows from `B` is an attention block with
the kernel and the bias. -/
def isAttentionPosBlock_sum {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
    {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) (B : Arch T d L)
    (ℓ : Fin L) (hr : IsEmpty (B.r ℓ)) (hw : IsEmpty (B.w ℓ)) :
    IsAttentionPosBlock ((Arch.attentionPos sees χ H dh K b).sum B) ℓ sees (H ℓ) (dh ℓ) (K ℓ)
      (b ℓ) where
  er := Equiv.sumEmpty _ _
  ew := Equiv.sumEmpty _ _
  f_eq := by
    rintro M t (p | p)
    · rfl
    · exact isEmptyElim p

/-! ### The attention block, written with `pairWeights` -/

omit [Fintype T] in
/-- The scores of a head with a kernel and a bias are `pairScores` of `kernelProd`. -/
theorem posScores_eq_pairScores {dh : Type*} [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (b : T → T → ℝ) (WQ WK : Matrix d dh ℝ) (h : Matrix T d ℝ) :
    posScores (Real.sqrt (Fintype.card dh))⁻¹ K b (h * WQ) (h * WK)
      = pairScores (kernelProd K WQ WK) b h := by
  ext t s
  simp only [posScores, pairScores, kernelProd, Matrix.of_apply, vecMul_smul, smul_dotProduct,
    smul_eq_mul]
  congr 2
  -- `(x W_K^⊤) · h_s = x · (h_s W_K)` with `x = h_t W_Q K(t, s)`
  have h1 : ∀ x : dh → ℝ, (x ᵥ* WKᵀ) ⬝ᵥ h s = x ⬝ᵥ (h s ᵥ* WK) := fun x => by
    rw [vecMul_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  rw [← vecMul_vecMul, h1, ← vecMul_vecMul, dotProduct_mulVec]
  rfl

/-- An attention block with a kernel and a bias is `headsOut` with the weights `pairWeights`. -/
theorem attentionPosBlock_eq_headsOut (sees : T → T → Prop) [DecidableRel sees] {H dh : Type*}
    [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (WQ WK WV : H → Matrix d dh ℝ) (WO : H → Matrix dh d ℝ) (h : Matrix T d ℝ) :
    attentionPosBlock sees K b WQ WK WV WO h
      = headsOut (fun i => WV i * WO i)
          (pairWeights sees (fun i => kernelProd K (WQ i) (WK i)) b h) h := by
  simp only [attentionPosBlock, headsOut, pairWeights, posScores_eq_pairScores]

end Skips
