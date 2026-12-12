import SkipsLean.OneBlock.AttentionBiasesPosDim
import SkipsLean.Residual.AttentionAlibi

/-!
# One attention block with linear biases (ALiBi) and bias vectors: the dimension

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 2: "ALiBi (Press et al., 2022) is the case of a causal mask and
`b_i(t, s) = −μ_i (t − s)` with a slope `μ_i` per head, fixed before training." Theorem 3: "Let
every head have a fixed bias `b_i(t, s)` on its scores, as in ALiBi. Then Theorem B.1 for
attention blocks, Lemma A.27 and Theorem 4.7 hold as stated, with `2 d_h²` layer symmetries per
head, on sequences of at least two tokens." Theorem B.1 (i) of the skips paper is stated "with
or without biases".

The statements for any fixed bias on the scores, any mask and bias vectors on the weights are
in `OneBlock/AttentionBiasesPosDim.lean`. Here they are stated for ALiBi itself
(`Residual/AttentionAlibi.lean`: sequences of `n + 2` tokens, the causal mask, the bias
`alibiBias slope`) with bias vectors (`Network/Biases.lean`), `P` counting the bias vectors:

* `ae_funDimB_attentionAlibi_oneBlock`: `fd = P − 2 d² − 2 d − 2 H d_h² − 2 H d_h` without the
  skip;
* `ae_funDimB_attentionAlibi_oneBlock_residual`: `fd = P − d² − 2 d − 2 H d_h² − 2 H d_h` with
  it;
* `ae_funDimB_attentionAlibi_oneBlock_residual_eq_add`: the skip raises the functional dimension
  by exactly `d²`.

Under the causal mask every token sees itself, and the second token sees itself and the first
one, which is what the general statements ask of the mask.
-/

namespace Skips

open MeasureTheory

variable {n : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]

/-- **Theorem 3 of the note for ALiBi with bias vectors, one block without the skip:** at
generic weights and bias vectors `fd + (2 d² + 2 d + 2 H d_h² + 2 H d_h) = P`. -/
theorem ae_funDimB_attentionAlibi_oneBlock (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (ParamsB (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0)) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 0 p
        + (2 * Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ (ParamsB (Arch.attentionPos (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) id H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut) :=
  ae_funDimB_attentionBias_oneBlock (sees := fun t s : Fin (n + 2) => s ≤ t) (alibiBias slope)
    (fun t => ⟨t, le_refl t⟩) μ hd hdIn hdOut hdh hH 0 1 Fin.zero_ne_one (le_refl _)
    (Fin.zero_le _)

/-- **Theorem 3 of the note for ALiBi with bias vectors, one block with the skip:** at generic
weights and bias vectors `fd + (d² + 2 d + 2 H d_h² + 2 H d_h) = P`. -/
theorem ae_funDimB_attentionAlibi_oneBlock_residual (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (ParamsB (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0)) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 p
        + (Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ (ParamsB (Arch.attentionPos (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) id H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut) :=
  ae_funDimB_attentionBias_oneBlock_residual (sees := fun t s : Fin (n + 2) => s ≤ t)
    (alibiBias slope) (fun t => ⟨t, le_refl t⟩) μ hd hdIn hdOut hdh hH 0 1 Fin.zero_ne_one
    (le_refl _) (Fin.zero_le _)

/-- **Theorem 3 of the note for ALiBi with bias vectors, one block:** at generic weights and
bias vectors the skip raises the functional dimension by exactly `d²`. -/
theorem ae_funDimB_attentionAlibi_oneBlock_residual_eq_add (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (ParamsB (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0)) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 p
      = funDimB (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 0 p + Fintype.card d ^ 2 :=
  ae_funDimB_attentionBias_oneBlock_residual_eq_add
    (sees := fun t s : Fin (n + 2) => s ≤ t) (alibiBias slope) (fun t => ⟨t, le_refl t⟩) μ
    hd hdIn hdOut hdh hH 0 1 Fin.zero_ne_one (le_refl _) (Fin.zero_le _)

end Skips
