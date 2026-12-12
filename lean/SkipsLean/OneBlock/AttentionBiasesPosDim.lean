import SkipsLean.OneBlock.AttentionBiasesDim
import SkipsLean.OneBlock.AttentionPosDim
import SkipsLean.Symmetry.AttentionPosHeadsBiases

/-!
# One attention block with a position bias on the scores and bias vectors: the dimension

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 3: "Let every head have a fixed bias `b_i(t, s)` on its scores, as
in ALiBi. Then Theorem B.1 for attention blocks, Lemma A.27 and Theorem 4.7 hold as stated, with
`2 d_h²` layer symmetries per head, on sequences of at least two tokens." Theorem B.1 (i) of the
skips paper: "Let the network have no normalization, with or without biases, and let the block
have width at least `d_model`, where the width of an attention block is `H d_h`. For generic
parameters the skipless network has functional dimension `P − 2 d_model² − s` and the residual
network `P − d_model² − s`; with biases on the embedding, the block and the readout, counted in
`P`, both values are `2 d_model` lower, and `2 d_model + 2 H d_h` lower for attention. Both
networks satisfy the equality condition, and the skip raises the functional dimension by exactly
`d_model²`." The note's proof of Theorem 3: "So equation (16) holds with `log κ_i` in the place
of `log k`. These constants are biases of the tanh units, which Lemma B.3 allows […]. With biases
on the queries and keys, the key biases still shift all scores of a token equally."

Here, for one attention block with a fixed bias `b 0 i t s` on the scores and no kernel
(`Arch.attentionPos sees id H dh (fun _ _ _ => 1) b`), with bias vectors (`Network/Biases.lean`),
the twins of the statements of `OneBlock/AttentionBiasesDim.lean`: for a mask in which every
token sees at least one token and a token `t₂` that sees itself and another token `t₁`,

* `funDimB_attentionBias_oneBlock`, `funDimB_attentionBias_oneBlock_residual`:
  `fd = P − 2 d² − 2 d − 2 H d_h² − 2 H d_h` without the skip and
  `fd = P − d² − 2 d − 2 H d_h² − 2 H d_h` with it, `P` counting the bias vectors, under the
  conditions `OneBlockGenericAttention` on the weights;
* `ae_funDimB_attentionBias_oneBlock`, `…_residual`, `…_residual_eq_add`: the same at generic
  weights and bias vectors for `d_in, d_out ≥ d ≥ 2`, `d_h ≤ d`, `H d_h ≥ d`, and the skip raises
  the functional dimension by exactly `d²`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-- **Theorem 3 of the note with bias vectors, the skipless network, at one parameter:** under
the conditions `OneBlockGenericAttention` on the weights, for a mask in which every token sees
at least one token and a token that sees itself and another token, the skipless network of one
attention block with a position bias and bias vectors has
`fd = P − 2 d² − 2 d − 2 H d_h² − 2 H d_h`, with `P` counting the bias vectors. -/
theorem funDimB_attentionBias_oneBlock [DecidableEq T] (hsee : ∀ t, ∃ s, sees t s)
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁)
    (p : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
      dIn dOut)
    (hp : OneBlockGenericAttention p.1.ofPos) :
    funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 p
        + (2 * Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  sorry

/-- **Theorem 3 of the note with bias vectors, the residual network, at one parameter:** under
the same conditions, the residual network has `fd = P − d² − 2 d − 2 H d_h² − 2 H d_h`, with `P`
counting the bias vectors. -/
theorem funDimB_attentionBias_oneBlock_residual [DecidableEq T] (hsee : ∀ t, ∃ s, sees t s)
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁)
    (p : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
      dIn dOut)
    (hp : OneBlockGenericAttention p.1.ofPos) :
    funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 p
        + (Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  sorry

/-- **Theorem 3 of the note with bias vectors, the skipless network:** for `d_in, d_out ≥ d ≥ 2`,
`H` heads of width `d_h ≤ d` with `H d_h ≥ d`, a mask in which every token sees at least one
token and a token that sees itself and another token, at generic weights and bias vectors the
skipless network has `fd = P − 2 d² − 2 d − 2 H d_h² − 2 H d_h`. -/
theorem ae_funDimB_attentionBias_oneBlock [DecidableEq T] (hsee : ∀ t, ∃ s, sees t s)
    (μ : Measure
      (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 p
        + (2 * Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  sorry

/-- **Theorem 3 of the note with bias vectors, the residual network:** under the same
hypotheses, at generic weights and bias vectors the residual network has
`fd = P − d² − 2 d − 2 H d_h² − 2 H d_h`. -/
theorem ae_funDimB_attentionBias_oneBlock_residual [DecidableEq T]
    (hsee : ∀ t, ∃ s, sees t s)
    (μ : Measure
      (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 p
        + (Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  sorry

/-- **Theorem 3 of the note with bias vectors, "the skip raises the functional dimension by
exactly `d_model²`":** under the same hypotheses, at generic weights and bias vectors. -/
theorem ae_funDimB_attentionBias_oneBlock_residual_eq_add [DecidableEq T]
    (hsee : ∀ t, ∃ s, sees t s)
    (μ : Measure
      (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 p
      = funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 p
        + Fintype.card d ^ 2 := by
  sorry

end Skips
