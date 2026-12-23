import SkipsLean.ResidualZero.Bias

/-!
# Residual transformers under pre-RMSNorm with `ε = 0`, attention without a position encoding

The theorems of `ResidualZero/Bias.lean` with the bias `0`: attention blocks as in
`Network/Attention.lean`. Some token sees itself and another one.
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

omit [Fintype d] [DecidableEq d] in
/-- With the kernel `1` and the bias `0`, a network of attention and MLP blocks is the one without a
position encoding. -/
theorem attentionPosMlp_one_zero (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)
      = Arch.attentionMlp sees σ χ H dh hid := by
  have h : Arch.attentionPos (T := T) (d := d) sees χ H dh (fun _ _ _ => 1) (fun _ _ _ _ => 0)
      = Arch.attention sees χ H dh :=
    congrArg (fun f => (⟨fun ℓ => H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)), fun ℓ => H ℓ × dh ℓ, f, χ⟩ :
      Arch T d L)) (funext fun ℓ => f_attentionPos_one_zero sees χ H dh ℓ)
  exact congrArg (fun A : Arch T d L => A.sum (Arch.mlp σ χ hid)) h

omit [Fintype d] [DecidableEq d] in
/-- The same with gated blocks. -/
theorem attentionPosGated_one_zero (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)
      = Arch.attentionGated sees σ χ H dh hid := by
  have h : Arch.attentionPos (T := T) (d := d) sees χ H dh (fun _ _ _ => 1) (fun _ _ _ _ => 0)
      = Arch.attention sees χ H dh :=
    congrArg (fun f => (⟨fun ℓ => H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)), fun ℓ => H ℓ × dh ℓ, f, χ⟩ :
      Arch T d L)) (funext fun ℓ => f_attentionPos_one_zero sees χ H dh ℓ)
  exact congrArg (fun A : Arch T d L => A.sum (Arch.gated σ χ hid)) h

/-- **Residual networks of attention blocks and `tanh` blocks or GELU blocks attain the bound under
pre-RMSNorm with `ε = 0`:** at almost every parameter `fd = P - (d (d - 1) / 2 + 1) - 2 ∑ H d_h²`. A
block may have heads and hidden units in parallel, or either alone. -/
theorem ae_funDim_attentionMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ
          (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut) := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    ae_funDim_attentionBiasMlp_residual_rmsNorm_zero hσ μ' hd hdIn hdOut hdh h12 htt hs
  revert μ
  rw [← attentionPosMlp_one_zero]
  exact fun μ hμ => h μ hμ

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionMlp_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) X θ ∧
      jacobianRank (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
            + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
        = Module.finrank ℝ (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid)
              dIn dOut) := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    exists_batch_ae_attentionBiasMlp_residual_rmsNorm_zero hσ μ' hd hdIn hdOut hdh h12 htt hs
  revert μ
  rw [← attentionPosMlp_one_zero]
  exact fun μ hμ => h μ hμ

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks and `tanh`
blocks or GELU blocks, in any order:** at almost every parameter the identity skips raise the
functional dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionMlp_residual_rmsNorm_zero_eq_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ
      = funDim (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    ae_funDim_attentionBiasMlp_residual_rmsNorm_zero_eq_add hσ μ' hd hdIn hdOut hk hrefl h12 hs
  revert μ
  rw [← attentionPosMlp_one_zero]
  exact fun μ hμ => h μ hμ

/-- **Residual networks of attention blocks and SwiGLU blocks or GeGLU blocks attain the bound under
pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - 2 ∑ H d_h² - ∑ d_hidden`. A block may have heads and hidden units in
parallel, or either alone. -/
theorem ae_funDim_attentionGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid)
            dIn dOut) := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    ae_funDim_attentionBiasGated_residual_rmsNorm_zero hσ μ' hd hdIn hdOut hdh h12 htt hs
  revert μ
  rw [← attentionPosGated_one_zero]
  exact fun μ hμ => h μ hμ

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionGated_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) X θ ∧
      jacobianRank (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
            + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params
              (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut) := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    exists_batch_ae_attentionBiasGated_residual_rmsNorm_zero hσ μ' hd hdIn hdOut hdh h12 htt hs
  revert μ
  rw [← attentionPosGated_one_zero]
  exact fun μ hμ => h μ hμ

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks and SwiGLU
blocks or GeGLU blocks, in any order:** at almost every parameter the identity skips raise the
functional dimension by exactly `L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionGated_residual_rmsNorm_zero_eq_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ
      = funDim (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    ae_funDim_attentionBiasGated_residual_rmsNorm_zero_eq_add hσ μ' hd hdIn hdOut hk hrefl h12 hs
  revert μ
  rw [← attentionPosGated_one_zero]
  exact fun μ hμ => h μ hμ

end Skips
