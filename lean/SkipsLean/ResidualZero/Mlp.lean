import SkipsLean.ResidualZero.Rank
import SkipsLean.ResidualZero.Blocks
import SkipsLean.Depth.GeluZero
import SkipsLean.Depth.TanhZero

/-!
# Residual networks of MLP blocks under pre-RMSNorm with `ε = 0`

The theorems of `ResidualZero/Theorem.lean` for networks without attention, with at least one token:
`tanh`, GELU, SwiGLU and GeGLU blocks of any widths. For GELU blocks the value is also in
`Residual/DepthGeluRMSZero.lean`, with another proof.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)] {σ : ℝ → ℝ}

/-- **Residual networks of `tanh` blocks or GELU blocks attain the bound under pre-RMSNorm with
`ε = 0`:** blocks of any widths and any number of tokens; at almost every parameter
`fd = P - (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_mlp_residual_rmsNorm_zero [Nonempty T] (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDim (Arch.mlp σ (rmsNorm 0) hid) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid).f ℓ)
      Set.univ := fun ℓ => by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
    · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_mlp_le (T := T) (dIn := dIn) (dOut := dOut) (hid := hid)
    hσ hd (rmsNorm 0)
  exact ae_funDim_eq_of_sphereDirs rfl hf hd hdIn hdOut θ₀ _ h₀ μ
    (ae_funDim_add_le_residual_rmsNorm_zero μ rfl hdIn)

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_mlp_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_mlp_residual_rmsNorm_zero [Nonempty T] (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.mlp σ (rmsNorm 0) hid) X θ ∧
      jacobianRank (Arch.mlp σ (rmsNorm 0) hid) 1 X θ
          + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid).f ℓ)
      Set.univ := fun ℓ => by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
    · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_mlp_le (T := T) (dIn := dIn) (dOut := dOut) (hid := hid)
    hσ hd (rmsNorm 0)
  exact exists_batch_ae_eq_of_sphereDirs rfl hf hd hdIn hdOut θ₀ _ h₀ μ
    (ae_funDim_add_le_residual_rmsNorm_zero μ rfl hdIn)

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, `tanh` blocks or GELU blocks
with at least `d` hidden units:** at almost every parameter the identity skips raise the functional
dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_mlp_residual_rmsNorm_zero_eq_add [Nonempty T] (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.mlp σ (rmsNorm 0) hid) 1 θ
      = funDim (Arch.mlp σ (rmsNorm 0) hid) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  have h0 : ∀ᵐ θ ∂μ, funDim (Arch.mlp σ (rmsNorm 0) hid) 0 θ
        + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
    rcases hσ with rfl | rfl
    · exact ae_funDim_tanh_skipless_rmsNorm_zero μ hd hdIn hdOut hhid
    · exact ae_funDim_gelu_skipless_rmsNorm_zero μ hd hdIn hdOut hhid
  filter_upwards [ae_funDim_mlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut, h0] with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = g at h0 h1 ⊢
  omega

/-- **Residual networks of SwiGLU blocks or GeGLU blocks attain the bound under pre-RMSNorm with
`ε = 0`:** blocks of any widths and any number of tokens; at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - ∑ d_hidden`. -/
theorem ae_funDim_gated_residual_rmsNorm_zero [Nonempty T] (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDim (Arch.gated σ (rmsNorm 0) hid) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (hid ℓ))
      = Module.finrank ℝ (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid).f ℓ)
      Set.univ := fun ℓ => by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
    · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_gated_le (T := T) (dIn := dIn) (dOut := dOut) (hid := hid)
    hσ hd (rmsNorm 0)
  exact ae_funDim_eq_of_sphereDirs rfl hf hd hdIn hdOut θ₀ _ h₀ μ
    (ae_funDim_add_le_residual_gated_rmsNorm_zero μ hdIn)

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_gated_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_gated_residual_rmsNorm_zero [Nonempty T] (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.gated σ (rmsNorm 0) hid) X θ ∧
      jacobianRank (Arch.gated σ (rmsNorm 0) hid) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (hid ℓ))
        = Module.finrank ℝ (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid).f ℓ)
      Set.univ := fun ℓ => by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
    · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_gated_le (T := T) (dIn := dIn) (dOut := dOut) (hid := hid)
    hσ hd (rmsNorm 0)
  exact exists_batch_ae_eq_of_sphereDirs rfl hf hd hdIn hdOut θ₀ _ h₀ μ
    (ae_funDim_add_le_residual_gated_rmsNorm_zero μ hdIn)

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, SwiGLU blocks or GeGLU blocks
with at least `d` hidden units:** at almost every parameter the identity skips raise the functional
dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_gated_residual_rmsNorm_zero_eq_add [Nonempty T] (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.gated σ (rmsNorm 0) hid) 1 θ
      = funDim (Arch.gated σ (rmsNorm 0) hid) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  have h0 : ∀ᵐ θ ∂μ, funDim (Arch.gated σ (rmsNorm 0) hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (hid ℓ))
      = Module.finrank ℝ (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
    rcases hσ with rfl | rfl
    · exact ae_funDim_swiglu_skipless_rmsNorm_zero μ hd hdIn hdOut hhid
    · exact ae_funDim_geglu_skipless_rmsNorm_zero μ hd hdIn hdOut hhid
  filter_upwards [ae_funDim_gated_residual_rmsNorm_zero hσ μ hd hdIn hdOut, h0] with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = g at h0 h1 ⊢
  omega

end Skips
