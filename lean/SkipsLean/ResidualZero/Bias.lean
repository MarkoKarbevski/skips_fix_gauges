import SkipsLean.ResidualZero.Theorem
import SkipsLean.PositionDepth.Bias

/-!
# Residual transformers with a position bias under pre-RMSNorm with `ε = 0`

The theorems of `ResidualZero/Theorem.lean` for a fixed bias `b_i(t, s)` on the scores and no
kernel, as in ALiBi (Press et al., 2022): some token sees itself and another one. A head has
`2 d_h²` dimensions of symmetries, as without the bias.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {b : ∀ ℓ, H ℓ → T → T → ℝ}

/-- Every matrix commutes with `1`: the commutant of `1` has dimension `d_h²`. -/
private theorem finrank_commutant_one_rzb (p : Type) [Fintype p] [DecidableEq p] :
    Module.finrank ℝ (commutant (1 : Matrix p p ℝ)) = Fintype.card p ^ 2 := by
  have htop : commutant (1 : Matrix p p ℝ) = ⊤ :=
    eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-- `∑_ℓ a_ℓ (c_ℓ² + c_ℓ²) = 2 ∑_ℓ a_ℓ c_ℓ²`. -/
private theorem sum_two_rzb (a c : Fin L → ℕ) :
    ∑ ℓ, a ℓ * (c ℓ ^ 2 + c ℓ ^ 2) = 2 * ∑ ℓ, a ℓ * c ℓ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- **Residual networks of attention blocks with a position bias and `tanh` blocks or GELU blocks
attain the bound under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - 2 ∑ H d_h²`. A block may have heads and hidden units in parallel, or
either alone. -/
theorem ae_funDim_attentionBiasMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
            (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
            dIn dOut) := by
  have h := ae_funDim_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt
    (kernelAt_one h12 hs)
  simp only [finrank_commutant_one_rzb] at h
  rw [sum_two_rzb] at h
  exact h

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionBiasMlp_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionBiasMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) X θ ∧
      jacobianRank (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
            + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
        = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh
                hid (fun _ _ _ => 1) b) dIn dOut) := by
  have h := exists_batch_ae_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt
    (kernelAt_one h12 hs)
  simp only [finrank_commutant_one_rzb] at h
  rw [sum_two_rzb] at h
  exact h

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks with a
position bias and `tanh` blocks or GELU blocks, in any order:** at almost every parameter the
identity skips raise the functional dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionBiasMlp_residual_rmsNorm_zero_eq_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 θ
      = funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  exact ae_funDim_attentionPosMlp_residual_rmsNorm_zero_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)

/-- **Residual networks of attention blocks with a position bias and SwiGLU blocks or GeGLU blocks
attain the bound under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - 2 ∑ H d_h² - ∑ d_hidden`. A block may have heads and hidden units in
parallel, or either alone. -/
theorem ae_funDim_attentionBiasGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
              hid (fun _ _ _ => 1) b) dIn dOut) := by
  have h := ae_funDim_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt
    (kernelAt_one h12 hs)
  simp only [finrank_commutant_one_rzb] at h
  rw [sum_two_rzb] at h
  exact h

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionBiasGated_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionBiasGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) X θ ∧
      jacobianRank (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
            + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
                hid (fun _ _ _ => 1) b) dIn dOut) := by
  have h := exists_batch_ae_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt
    (kernelAt_one h12 hs)
  simp only [finrank_commutant_one_rzb] at h
  rw [sum_two_rzb] at h
  exact h

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks with a
position bias and SwiGLU blocks or GeGLU blocks, in any order:** at almost every parameter the
identity skips raise the functional dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionBiasGated_residual_rmsNorm_zero_eq_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 θ
      = funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  exact ae_funDim_attentionPosGated_residual_rmsNorm_zero_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)

end Skips
