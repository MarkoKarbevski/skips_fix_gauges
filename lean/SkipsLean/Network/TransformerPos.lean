import SkipsLean.Network.AttentionPos
import SkipsLean.Network.Transformer

/-!
# Networks of attention blocks with a position kernel and MLP blocks

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2: "let the attention blocks have rotary embeddings […], in any
order with the MLP blocks allowed there".

The networks of `Network/Transformer.lean` with the attention blocks of
`Network/AttentionPos.lean` (a fixed position kernel `K` and a fixed position bias `b` on the
scores) in place of the attention blocks of `Network/Attention.lean`: the sum (`Arch.sum`,
`Network/Sum.lean`) of the two architectures, so that block `ℓ` has the heads `H ℓ` of width
`dh ℓ` and the hidden units `hid ℓ` (an attention block if `hid ℓ` is empty, an MLP block if
`H ℓ` is empty).
-/

namespace Skips

open Matrix

variable {T d : Type*} {L : ℕ} [Fintype T]

/-- **A network of attention blocks with the position kernel `K` and the position bias `b`, and
MLP blocks with the activation `σ`,** in any order. -/
noncomputable abbrev Arch.attentionPosMlp (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh hid : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) : Arch T d L :=
  (Arch.attentionPos sees χ H dh K b).sum (Arch.mlp σ χ hid)

/-- **A network of attention blocks with the position kernel `K` and the position bias `b`, and
gated blocks with the gate activation `σ`,** in any order. -/
noncomputable abbrev Arch.attentionPosGated (sees : T → T → Prop) [DecidableRel sees]
    (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh hid : Fin L → Type)
    [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) : Arch T d L :=
  (Arch.attentionPos sees χ H dh K b).sum (Arch.gated σ χ hid)

end Skips
