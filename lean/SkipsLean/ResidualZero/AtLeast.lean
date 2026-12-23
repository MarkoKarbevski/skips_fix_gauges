import SkipsLean.ResidualZero.Attention
import SkipsLean.ResidualZero.Rotary

/-!
# The gain of the skips for `ε = 0` when only one token has to see itself

The exact gain in the other files of this folder asks that every token sees itself, because the
value without skips does. The upper bound without skips holds for every mask
(`PositionDepth/UpperBoundZero.lean`), so the identity skips raise the functional dimension by at
least `L (d (d - 1) / 2 + 1)` as soon as one token sees itself and another one (with rotary
embeddings, the two tokens before it).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} {m : Fin L → ℕ} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ} {pos : T → ℕ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks with a position kernel and a position bias and `tanh` blocks or GELU blocks,** in
any order or in parallel, when every block has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionPosMlp_residual_rmsNorm_zero_ge_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_funDim_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK,
    ae_funDim_add_le_skipless_attentionPosMlp_rmsNorm_zero (sees := sees) (σ := σ) K b R hK.comm μ
      hdIn hdh hW] with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = g at h0 h1 ⊢
  omega

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks with a position kernel and a position bias and SwiGLU blocks or GeGLU blocks,** in
any order or in parallel, when every block has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionPosGated_residual_rmsNorm_zero_ge_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_funDim_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK,
    ae_funDim_add_le_skipless_attentionPosGated_rmsNorm_zero (sees := sees) (σ := σ) K b R hK.comm μ
      hdIn hdh hW] with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = g at h0 h1 ⊢
  omega

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks with rotary embeddings and `tanh` blocks or GELU blocks,** in any order or in
parallel, when every block has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionRotaryMlp_residual_rmsNorm_zero_ge_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * (2 * m ℓ) + Fintype.card (hid ℓ)) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 1 θ := by
  have hw : ∀ k : ℕ, Fintype.card (Fin k × Fin 2) = 2 * k := fun k => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  exact ae_funDim_attentionPosMlp_residual_rmsNorm_zero_ge_add hσ μ hd hdIn hdOut
    (fun ℓ => by rw [hw]; exact hm ℓ) (fun ℓ => by rw [hw]; exact hW ℓ) htt
    (kernelAt_rotary m h1 h2 ht1 ht2)

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks with rotary embeddings and SwiGLU blocks or GeGLU blocks,** in any order or in
parallel, when every block has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionRotaryGated_residual_rmsNorm_zero_ge_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * (2 * m ℓ) + Fintype.card (hid ℓ)) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 1 θ := by
  have hw : ∀ k : ℕ, Fintype.card (Fin k × Fin 2) = 2 * k := fun k => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  exact ae_funDim_attentionPosGated_residual_rmsNorm_zero_ge_add hσ μ hd hdIn hdOut
    (fun ℓ => by rw [hw]; exact hm ℓ) (fun ℓ => by rw [hw]; exact hW ℓ) htt
    (kernelAt_rotary m h1 h2 ht1 ht2)

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks with a position bias and `tanh` blocks or GELU blocks,** in any order or in
parallel, when every block has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionBiasMlp_residual_rmsNorm_zero_ge_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 θ := by
  exact ae_funDim_attentionPosMlp_residual_rmsNorm_zero_ge_add hσ μ hd hdIn hdOut hdh hW htt
    (kernelAt_one h12 hs)

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks with a position bias and SwiGLU blocks or GeGLU blocks,** in any order or in
parallel, when every block has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionBiasGated_residual_rmsNorm_zero_ge_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 θ := by
  exact ae_funDim_attentionPosGated_residual_rmsNorm_zero_ge_add hσ μ hd hdIn hdOut hdh hW htt
    (kernelAt_one h12 hs)

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks and `tanh` blocks or GELU blocks,** in any order or in parallel, when every block
has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionMlp_residual_rmsNorm_zero_ge_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    ae_funDim_attentionBiasMlp_residual_rmsNorm_zero_ge_add hσ μ' hd hdIn hdOut hdh hW h12 htt hs
  revert μ
  rw [← attentionPosMlp_one_zero]
  exact fun μ hμ => h μ hμ

/-- **The gain of the skips is at least `L (d (d - 1) / 2 + 1)` under pre-RMSNorm with `ε = 0`,
attention blocks and SwiGLU blocks or GeGLU blocks,** in any order or in parallel, when every block
has width at least `d`: at almost every parameter. -/
theorem ae_funDim_attentionGated_residual_rmsNorm_zero_ge_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDim (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ := by
  -- with the kernel `1` and the bias `0` the two networks are the same
  have h := fun μ' : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid (fun _ _ _ => 1) (fun _ _ _ _ => 0)) dIn dOut) => fun _ : μ'.IsAddHaarMeasure =>
    ae_funDim_attentionBiasGated_residual_rmsNorm_zero_ge_add hσ μ' hd hdIn hdOut hdh hW h12 htt hs
  revert μ
  rw [← attentionPosGated_one_zero]
  exact fun μ hμ => h μ hμ

end Skips
