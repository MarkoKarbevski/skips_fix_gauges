import SkipsLean.ResidualZero.Theorem
import SkipsLean.PositionDepth.Rotary

/-!
# Residual transformers with rotary embeddings under pre-RMSNorm with `ε = 0`

The theorems of `ResidualZero/Theorem.lean` for rotary embeddings (Su et al., 2021) with the
standard angles: heads of width `d_h = 2 m`, the queries and the keys of the token at position `p`
rotated by `p` times the angles `10000^{-2j/d_h}`. Some token `t` sees itself and the tokens one and
two positions before it. A head has `d_h + d_h²` dimensions of symmetries. The scores can also have
any fixed bias `b`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H hid : Fin L → Type} {m : Fin L → ℕ} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {pos : T → ℕ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

/-- `d_h = |Fin m × Fin 2| = 2 m`. -/
private theorem card_width_rzr (k : ℕ) : Fintype.card (Fin k × Fin 2) = 2 * k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **Residual networks of attention blocks with rotary embeddings and `tanh` blocks or GELU blocks
attain the bound under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - ∑ H (d_h + d_h²)`. A block may have heads and hidden units in
parallel, or either alone. -/
theorem ae_funDim_attentionRotaryMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1)
    (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params
            (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn
            dOut) := by
  have h := ae_funDim_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    (fun ℓ => by rw [card_width_rzr]; exact hm ℓ) htt (kernelAt_rotary m h1 h2 ht1 ht2)
  simp only [finrank_commutant_rotaryPow_standard, card_width_rzr] at h
  exact h

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionRotaryMlp_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionRotaryMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1)
    (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) X θ ∧
      jacobianRank (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
            + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
        = Module.finrank ℝ (Params
              (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn
              dOut) := by
  have h := exists_batch_ae_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    (fun ℓ => by rw [card_width_rzr]; exact hm ℓ) htt (kernelAt_rotary m h1 h2 ht1 ht2)
  simp only [finrank_commutant_rotaryPow_standard, card_width_rzr] at h
  exact h

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks with rotary
embeddings and `tanh` blocks or GELU blocks, in any order:** at almost every parameter the identity
skips raise the functional dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionRotaryMlp_residual_rmsNorm_zero_eq_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 1 θ
      = funDim (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  exact ae_funDim_attentionPosMlp_residual_rmsNorm_zero_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)

/-- **Residual networks of attention blocks with rotary embeddings and SwiGLU blocks or GeGLU blocks
attain the bound under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - ∑ H (d_h + d_h²) - ∑ d_hidden`. A block may have heads and hidden
units in parallel, or either alone. -/
theorem ae_funDim_attentionRotaryGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1)
    (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
            (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn
            dOut) := by
  have h := ae_funDim_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    (fun ℓ => by rw [card_width_rzr]; exact hm ℓ) htt (kernelAt_rotary m h1 h2 ht1 ht2)
  simp only [finrank_commutant_rotaryPow_standard, card_width_rzr] at h
  exact h

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionRotaryGated_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionRotaryGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1)
    (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) X θ ∧
      jacobianRank (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
            + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params
              (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn
              dOut) := by
  have h := exists_batch_ae_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    (fun ℓ => by rw [card_width_rzr]; exact hm ℓ) htt (kernelAt_rotary m h1 h2 ht1 ht2)
  simp only [finrank_commutant_rotaryPow_standard, card_width_rzr] at h
  exact h

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks with rotary
embeddings and SwiGLU blocks or GeGLU blocks, in any order:** at almost every parameter the identity
skips raise the functional dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionRotaryGated_residual_rmsNorm_zero_eq_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 1 θ
      = funDim (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  exact ae_funDim_attentionPosGated_residual_rmsNorm_zero_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)

end Skips
