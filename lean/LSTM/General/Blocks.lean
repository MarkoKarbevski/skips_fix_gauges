import LSTM.General.Links
import LinearHybrid.General.Chained

/-!
# Layers with any skip

Paper, equation (2): "A network of `L` layers maps `x` to `y` by `h_0 = x E`,
`h_ℓ = h_{ℓ-1} A_ℓ + 𝓛_ℓ(χ(h_{ℓ-1}))`, `y = χ(h_L) D`". Here one step of this recursion, a layer
together with its normalization and its skip, is a `Block`: a map `h ↦ h A + 𝓛(χ(h))` that depends
on the weights of the layer and of its skip. Theorem 1 and Proposition 3 follow from two properties
of the blocks.

* `Block.HasSymmetries`: Appendix B.1. The changes of basis that the block lets through (`Link.Rel`)
  can be undone by its weights, and at generic weights there are `sym` further flat directions.
* `Block.Passes`: Appendix B.4, "One more layer". Whatever comes after the block, there are weights
  of the block with which (G1) and (G2) pass to the hidden state before it. In (G2) two dimensions
  are followed, that of the pairs `(Z, η)` and that of the directions `η` with `Z = 0`.

A sequence can have any number `T ≥ 2` of tokens. The blocks are causal, so a direction that is flat
for `T` tokens is flat for two tokens, and `Block.Passes` is about two tokens.
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

/-- **A layer together with its normalization and its skip:** the space of its weights, and for
every number `T` of tokens the map from the hidden state before it to the one behind it. -/
structure Block (d : Type) where
  Wt : Type
  [normedWt : NormedAddCommGroup Wt]
  [spaceWt : NormedSpace ℝ Wt]
  [finiteWt : FiniteDimensional ℝ Wt]
  out : ∀ T : ℕ, Wt → Matrix (Fin T) d ℝ → Matrix (Fin T) d ℝ

attribute [instance] Block.normedWt Block.spaceWt Block.finiteWt

variable {d : Type} {L : ℕ}

/-- The weights of all blocks of a network. -/
abbrev BlockWts (b : Fin L → Block d) : Type := ∀ ℓ, (b ℓ).Wt

/-- **The hidden states** `h_0 = u`, `h_ℓ = b_ℓ(h_{ℓ-1})`. -/
def hidden (b : Fin L → Block d) (T : ℕ) (w : BlockWts b) (u : Matrix (Fin T) d ℝ) :
    Fin (L + 1) → Matrix (Fin T) d ℝ :=
  Fin.induction u fun ℓ h => (b ℓ).out T (w ℓ) h

variable [Fintype d]

/-- **The symmetries of a block,** as the upper bound uses them. It is analytic in its weights and
the hidden state together, and causal: the first `T'` rows of its output depend only on the first
`T'` rows of the hidden state. At generic weights it does not move along the directions of a space
of dimension at least `sym`. And changes of basis `Z` before and `Z'` behind it that `k` lets
through can be undone by its weights, to first order: `D_q b(q, h)[ρ(Z, Z')] + D_h b(q, h)[h Z] =
b(q, h) Z'` for all `h`, with a direction `ρ(Z, Z')` that is linear in the pair. -/
structure Block.HasSymmetries (b : Block d) (𝔤 : Submodule ℝ (Matrix d d ℝ)) (k : Link)
    (sym : ℕ) : Prop where
  analytic : ∀ T, AnalyticOnNhd ℝ (fun p : b.Wt × Matrix (Fin T) d ℝ => b.out T p.1 p.2) Set.univ
  causal : ∀ (T T' : ℕ) (hT : T' ≤ T) (q : b.Wt) (h : Matrix (Fin T) d ℝ),
    (b.out T q h).submatrix (Fin.castLE hT) id = b.out T' q (h.submatrix (Fin.castLE hT) id)
  generic_flat : Generically fun q : b.Wt => ∃ V : Submodule ℝ b.Wt, sym ≤ Module.finrank ℝ V
    ∧ ∀ η ∈ V, ∀ (T : ℕ) (h : Matrix (Fin T) d ℝ), fderiv ℝ (fun q' => b.out T q' h) q η = 0
  changeOfBasis : ∀ q : b.Wt, ∃ ρ : (Matrix d d ℝ × Matrix d d ℝ) →ₗ[ℝ] b.Wt,
    ∀ Z ∈ 𝔤, ∀ Z' ∈ 𝔤, k.Rel Z Z' → ∀ (T : ℕ) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q' => b.out T q' h) q (ρ (Z, Z')) + fderiv ℝ (b.out T q) h (h * Z)
        = b.out T q h * Z'

/-- **The part of the network that starts one block earlier,** for two tokens. The later weights are
now those of the block and those after it. -/
noncomputable def beforeBlock (r : Rest (Fin 2) d) (b : Block d) (q : b.Wt) : Rest (Fin 2) d where
  Y := r.Y
  U := b.Wt × r.U
  B h := r.B (b.out 2 q h)
  R h := ((fderiv ℝ r.B (b.out 2 q h)).toLinearMap.comp
    (fderiv ℝ (fun q' => b.out 2 q' h) q).toLinearMap).coprod (r.R (b.out 2 q h))

open Classical in
/-- **What the step of the induction needs of a block** (see the header), with `g = dim 𝔤`. Let `r`
be the part of the network after the block. Its pairs `(Z', η')` count if the layer does not write
its cells directly; otherwise `Z' = 0`, and only the directions `η'` with `(0, η')` count. The
matrix `Z` before the block is new, unless the block has an identity skip, which forces `Z = Z'`. -/
def Block.Passes (b : Block d) (g : ℕ) (k : Link) (sym : ℕ) : Prop :=
  ∀ r : Rest (Fin 2) d, r.Analytic → r.Regular → ∃ q : b.Wt, (beforeBlock r b q).Regular ∧
    Module.finrank ℝ (beforeBlock r b q).pairs ≤ sym + (if k.tied then 0 else g)
      + (if k.plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs) ∧
    Module.finrank ℝ (commonKer (beforeBlock r b q).R) ≤ sym
      + (if k.tied ∨ k.plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs)

end LSTM
