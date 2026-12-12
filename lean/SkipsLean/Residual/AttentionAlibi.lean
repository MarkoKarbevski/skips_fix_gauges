import SkipsLean.OneBlock.AttentionRotary
import SkipsLean.Residual.DepthAttentionRotary
import SkipsLean.Residual.DepthAttentionRotaryRMS

/-!
# Attention with linear biases (ALiBi): the named case of Theorem 3 of the note

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 2: "ALiBi (Press et al., 2022) is the case of a causal mask and
`b_i(t, s) = −μ_i (t − s)` with a slope `μ_i` per head, fixed before training." Theorem 3: "Let
every head have a fixed bias `b_i(t, s)` on its scores, as in ALiBi. Then Theorem B.1 for
attention blocks, Lemma A.27 and Theorem 4.7 hold as stated, with `2 d_h²` layer symmetries per
head, on sequences of at least two tokens."

The statements for any fixed bias `b` and any mask are in `OneBlock/AttentionRotary.lean`,
`Residual/DepthAttentionRotary.lean` and `Residual/DepthAttentionRotaryRMS.lean`
(`ae_funDim_attentionBias_…`). Here they are stated for ALiBi itself: sequences of `n + 2`
tokens, the causal mask (token `t` sees the tokens `s ≤ t`), and the bias `alibiBias slope`,
`b ℓ i t s = −slope ℓ i * (t − s)`, for any slopes. The second token sees itself and the first
one, which is all that the general statements ask of the mask.

* `ae_funDim_attentionAlibi_oneBlock`, `…_oneBlock_residual`: one block,
  `fd = P − 2 d² − 2 H d_h²` without the skip and `fd = P − d² − 2 H d_h²` with it;
  `…_oneBlock_residual_eq_add`: the skip raises the functional dimension by exactly `d²`
  (`ae_funDim_attentionBias_oneBlock_residual_eq_add` for any fixed bias and any mask).
* `ae_funDim_attentionAlibi_residual`, `…_residual_ge_add`: any depth, no normalization.
* `ae_funDim_attentionAlibi_residual_rmsNorm`, `…_rmsNorm_ge_add`: pre-RMSNorm with `ε > 0`.
-/

namespace Skips

open MeasureTheory

/-- The bias of ALiBi on sequences of `n + 2` tokens: head `i` of block `ℓ` adds
`−slope ℓ i * (t − s)` to the score of token `s` for token `t`. -/
def alibiBias {L n : ℕ} {H : Fin L → Type} (slope : ∀ ℓ, H ℓ → ℝ) :
    ∀ ℓ, H ℓ → Fin (n + 2) → Fin (n + 2) → ℝ :=
  fun ℓ i t s => -(slope ℓ i * (((t : ℕ) : ℝ) - ((s : ℕ) : ℝ)))

section OneBlock

variable {n : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]

/-- **Theorem 3 of the note for ALiBi, one block without the skip:** at almost every parameter
`fd + (2 d² + 2 H d_h²) = P`. -/
theorem ae_funDim_attentionAlibi_oneBlock (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 0 θ
        + (2 * Fintype.card d ^ 2 + 2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) id H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut) :=
  ae_funDim_attentionBias_oneBlock (sees := fun t s : Fin (n + 2) => s ≤ t) (alibiBias slope) μ
    hd hdIn hdOut hdh hH 1 0 Fin.zero_ne_one (le_refl _) (Fin.zero_le _)

/-- **Theorem 3 of the note for ALiBi, one block with the skip:** at almost every parameter
`fd + (d² + 2 H d_h²) = P`. -/
theorem ae_funDim_attentionAlibi_oneBlock_residual (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 θ
        + (Fintype.card d ^ 2 + 2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) id H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut) :=
  ae_funDim_attentionBias_oneBlock_residual (sees := fun t s : Fin (n + 2) => s ≤ t)
    (alibiBias slope) μ hd hdIn hdOut hdh hH 1 0 Fin.zero_ne_one (le_refl _) (Fin.zero_le _)

/-- **Theorem 3 of the note for one block with any fixed bias on the scores:** at almost every
parameter the skip raises the functional dimension by exactly `d²` (Theorem B.1 (i) of the skips
paper: "the skip raises the functional dimension by exactly `d_model²`"). Token `t` sees itself
and another token `s`. -/
theorem ae_funDim_attentionBias_oneBlock_residual_eq_add {T : Type*} [Fintype T]
    [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s : T) (hst : s ≠ t) (htt : sees t t) (hts : sees t s) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 θ
      = funDim (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 θ + Fintype.card d ^ 2 := by
  -- `fd₀ + 2 d² + 2 H d_h² = P = fd₁ + d² + 2 H d_h²` at almost every `θ`
  filter_upwards [ae_funDim_attentionBias_oneBlock b μ hd hdIn hdOut hdh hH t s hst htt hts,
    ae_funDim_attentionBias_oneBlock_residual b μ hd hdIn hdOut hdh hH t s hst htt hts]
    with θ h0 h1
  omega

/-- **Theorem 3 of the note for ALiBi, one block:** at almost every parameter the skip raises
the functional dimension by exactly `d²`. -/
theorem ae_funDim_attentionAlibi_oneBlock_residual_eq_add (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 θ
      = funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 0 θ + Fintype.card d ^ 2 :=
  ae_funDim_attentionBias_oneBlock_residual_eq_add (sees := fun t s : Fin (n + 2) => s ≤ t)
    (alibiBias slope) μ hd hdIn hdOut hdh hH 1 0 Fin.zero_ne_one (le_refl _) (Fin.zero_le _)

end OneBlock

section Depth

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] {ε : ℝ}

/-- **Theorem 3 of the note for ALiBi, residual networks without normalization:** `L` attention
blocks; at almost every parameter `fd + (d² + 2 ∑_ℓ H_ℓ d_{h,ℓ}²) = P`. -/
theorem ae_funDim_attentionAlibi_residual (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 θ
        + (Fintype.card d ^ 2 + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) id H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut) :=
  ae_funDim_attentionBias_residual (sees := fun t s : Fin (n + 2) => s ≤ t) (alibiBias slope) μ
    hd hdIn hdOut hdh hdh0 1 0 Fin.zero_ne_one (le_refl _) (Fin.zero_le _)

/-- **Theorem 3 of the note for ALiBi, the gain:** if moreover every block has total width
`H d_h ≥ d`, at almost every parameter the skips raise the functional dimension by at least
`L d²`. -/
theorem ae_funDim_attentionAlibi_residual_ge_add (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t) id
      H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 0 θ
        + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) id H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 θ :=
  ae_funDim_attentionBias_residual_ge_add (sees := fun t s : Fin (n + 2) => s ≤ t)
    (alibiBias slope) μ hd hdIn hdOut hdh hdh0 hH 1 0 Fin.zero_ne_one (le_refl _)
    (Fin.zero_le _)

/-- **Theorem 3 of the note for ALiBi under pre-RMSNorm:** `L` attention blocks, `ε > 0`; at
almost every parameter `fd + (d(d−1)/2 + 2 ∑_ℓ H_ℓ d_{h,ℓ}²) = P`. -/
theorem ae_funDim_attentionAlibi_residual_rmsNorm (hε : 0 < ε) (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t)
      (rmsNorm ε) H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) (rmsNorm ε) H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) (rmsNorm ε) H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut) :=
  ae_funDim_attentionBias_residual_rmsNorm (sees := fun t s : Fin (n + 2) => s ≤ t) hε
    (alibiBias slope) μ hd hdIn hdOut hdh hdh0 1 0 Fin.zero_ne_one (le_refl _) (Fin.zero_le _)

/-- **Theorem 3 of the note for ALiBi under pre-RMSNorm, the gain:** if moreover every block
has total width `H d_h ≥ d`, at almost every parameter the skips raise the functional dimension
by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionAlibi_residual_rmsNorm_ge_add (hε : 0 < ε)
    (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 2)) (d := d) (fun t s => s ≤ t)
      (rmsNorm ε) H dh (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) (rmsNorm ε) H dh
          (fun _ _ _ => 1) (alibiBias slope)) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPos (fun t s : Fin (n + 2) => s ≤ t) (rmsNorm ε) H dh
          (fun _ _ _ => 1) (alibiBias slope)) 1 θ :=
  ae_funDim_attentionBias_residual_rmsNorm_ge_add (sees := fun t s : Fin (n + 2) => s ≤ t) hε
    (alibiBias slope) μ hd hdIn hdOut hdh hdh0 hH 1 0 Fin.zero_ne_one (le_refl _)
    (Fin.zero_le _)

end Depth

end Skips
