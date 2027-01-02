import Batteries.Tactic.OpenPrivate
import LinearHybrid.Layers.ChainedOld

/-!
# Attention with any mask in networks without skips

`LinearHybrid/Layers/ChainedOld.lean` proves the step of the induction for networks without skips
for causal softmax attention. The data of the step (`SkipsLean/PositionDepth`) are available for
every mask with which each token attends to itself, with a position kernel and a position bias. Here
is the step in this generality. It is used for attention on a batch of inputs, whose mask is a block
mask.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

open private chained_of_blockData_co attentionEquiv_co attentionLayer_out_co
  from LinearHybrid.Layers.ChainedOld

/-- **The step for attention,** if every token attends to itself, and the layer is in the scope of
`HyperLatent/Layers/Kinds.lean`: `d_h ≤ d ≤ H d_h`, a token `t` attends to two other tokens `s₁`,
`s₂` (possibly the same one) at which the kernel is `𝓡` and `𝓡²`, and the kernel does not vanish at
different tokens. -/
theorem attentionLayer_chained {T d : Type} [Fintype T] [Fintype d] {sees : T → T → Prop}
    [DecidableRel sees] (hrefl : ∀ t, sees t t) {H dh : Type} [Fintype H] [Fintype dh]
    [DecidableEq dh] {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} {Rot : Matrix dh dh ℝ}
    (hd : 2 ≤ Fintype.card d) {t : T}
    (h : (LayerKind.attention sees H dh K b Rot).Scope d t) :
    Chained (attentionLayer d sees H dh K b) (LayerKind.attention sees H dh K b Rot).sym := by
  classical
  have hsym := (LayerKind.attention sees H dh K b Rot).hasSymmetries hd t h
  obtain ⟨hdh, hH, ⟨-, s₁, s₂, h1, h2, ht1, ht2, hK1, hK2⟩, hR, -, hK0⟩ := h
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := hd0
  have hone : (1 : d → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h i₀)
  let A : Skips.Arch T d 1 := Skips.Arch.attentionPos (L := 1) sees
    (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H) (fun _ => dh) (fun _ => K) fun _ => b
  have hb : Skips.IsAttentionPosBlock A 0 sees H dh K b :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩
  have h0 := Skips.nonempty_blockData_attentionPos (A := A) (k := 0) false sees hrefl H dh K b hb t
    s₁ s₂ h1 h2 ht1 ht2 Rot hR hK1 hK2 hK0 hd hdh hH 1 hone Set.univ Filter.univ_mem
  have h3 := fun (ε : ℝ) (hε : 0 < ε) => Skips.nonempty_blockDataRMS_attentionPos (A := A) (k := 0)
    hε sees hrefl H dh K b hb t s₁ s₂ h1 h2 ht1 ht2 Rot hR hK1 hK2 hK0 hd hdh hH 1 hone Set.univ
      Filter.univ_mem
  exact chained_of_blockData_co A (attentionEquiv_co d H dh) (attentionLayer_out_co sees H dh K b)
    hsym.analytic h0 h3

end MoE
