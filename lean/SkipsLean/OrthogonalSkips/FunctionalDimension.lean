import SkipsLean.OrthogonalSkips.Family
import SkipsLean.Residual.DepthTransformerRMS
import SkipsLean.Residual.DepthTransformerGatedRMS
import SkipsLean.Residual.DepthTransformerPosRMS
import SkipsLean.Residual.DepthTransformerPosGatedRMS
import SkipsLean.ResidualZero.Attention
import SkipsLean.ResidualZero.Theorem

/-!
# The functional dimension of networks with orthogonal learned skips

The value for the networks of the papers under pre-RMSNorm with `ε ≥ 0`: for all orthogonal skips
`S` and at almost all weights `θ`, the family of `OrthogonalSkips/Family.lean` has the functional
dimension `P - g - s`. Here `P` is the number of the weights, `s` the dimension of the symmetries
inside the blocks, and `g` the dimension of one change of basis: `g = d(d-1)/2` for `ε > 0`, and
`g = d(d-1)/2 + 1` for `ε = 0`, where the scale is free too. This is the value of the residual
network. As the family has `P + L d(d-1)/2` parameters, `L d(d-1)/2 + g + s` directions are
redundant: one rotation for each of the `L + 1` hidden states, for `ε = 0` one scale, and the
symmetries inside the blocks.

For `ε = 0` a network is defined at the inputs that give no zero row to a normalization. As
`funDim`, `funDimOrthSkips` takes the largest rank over all batches, with the value `0` of the
library for the normalization of a zero row.

Each theorem applies `ae_funDimOrthSkips` to the theorem on the residual network, for `ε > 0`
(`Residual/DepthTransformer…RMS.lean`) and for `ε = 0` (`ResidualZero/`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ} {ε : ℝ}

/-- **Attention blocks and tanh or GELU blocks with orthogonal learned skips, pre-RMSNorm with
`ε ≥ 0`:** `fd = P - g - 2 ∑ H d_h²` for all orthogonal skips and almost all weights. -/
theorem ae_funDimOrthSkips_attentionMlp (hε : 0 ≤ ε) (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, funDimOrthSkips (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) S θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + if ε = 0 then 1 else 0)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ
          (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut) := by
  refine ae_funDimOrthSkips rfl μ (p := fun r => r + _ = _) ?_ S hS
  rcases hε.eq_or_lt with rfl | hε
  · -- `ε = 0`: the change of basis of the residual network may also change the scale
    simp only [ite_true]
    exact ae_funDim_attentionMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs
  · -- `ε > 0`: it is orthogonal
    simp only [ite_eq_right hε.ne', add_zero]
    rcases hσ with rfl | rfl
    · exact ae_funDim_attention_tanh_residual_rmsNorm hε μ hd hdIn hdOut hdh hdh0 t₁ t₂ h12
        htt hs
    · exact ae_funDim_attention_gelu_residual_rmsNorm hε μ hd hdIn hdOut hdh hdh0 t₁ t₂ h12
        htt hs

/-- **Attention blocks and SwiGLU or GeGLU blocks with orthogonal learned skips, pre-RMSNorm with
`ε ≥ 0`:** `fd = P - g - 2 ∑ H d_h² - ∑ d_hidden` for all orthogonal skips and almost all
weights. -/
theorem ae_funDimOrthSkips_attentionGated (hε : 0 ≤ ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, funDimOrthSkips (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) S θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + if ε = 0 then 1 else 0)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid)
          dIn dOut) := by
  refine ae_funDimOrthSkips rfl μ (p := fun r => r + _ = _) ?_ S hS
  rcases hε.eq_or_lt with rfl | hε
  · -- `ε = 0`: the change of basis of the residual network may also change the scale
    simp only [ite_true]
    exact ae_funDim_attentionGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs
  · -- `ε > 0`: it is orthogonal
    simp only [ite_eq_right hε.ne', add_zero]
    rcases hσ with rfl | rfl
    · exact ae_funDim_attention_swiglu_residual_rmsNorm hε μ hd hdIn hdOut hdh hdh0 t₁ t₂
        h12 htt hs
    · exact ae_funDim_attention_geglu_residual_rmsNorm hε μ hd hdIn hdOut hdh hdh0 t₁ t₂
        h12 htt hs

section Position

variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- **The same for attention blocks with a position kernel and a position bias,** as rotary
embeddings, and tanh or GELU blocks: `fd = P - g - ∑ H (c + d_h²)`, `c` the dimension of the
matrices that commute with `R`. -/
theorem ae_funDimOrthSkips_attentionPosMlp (hε : 0 ≤ ε) (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, funDimOrthSkips (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) S θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + if ε = 0 then 1 else 0)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  classical
  refine ae_funDimOrthSkips rfl μ (p := fun r => r + _ = _) ?_ S hS
  rcases hε.eq_or_lt with rfl | hε
  · -- `ε = 0`: the change of basis of the residual network may also change the scale
    simp only [ite_true]
    exact ae_funDim_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK
  · -- `ε > 0`: it is orthogonal
    simp only [ite_eq_right hε.ne', add_zero]
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPos_tanh_residual_rmsNorm K b hε μ hd hdIn hdOut hdh hdh0
        t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
        hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPos_gelu_residual_rmsNorm K b hε μ hd hdIn hdOut hdh hdh0
        t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
        hK.eq₁ hK.eq₂ hK.comm

/-- **The same for attention blocks with a position kernel and a position bias** and SwiGLU or GeGLU
blocks: `fd = P - g - ∑ H (c + d_h²) - ∑ d_hidden`. -/
theorem ae_funDimOrthSkips_attentionPosGated (hε : 0 ≤ ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, funDimOrthSkips (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) S θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + if ε = 0 then 1 else 0)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  classical
  refine ae_funDimOrthSkips rfl μ (p := fun r => r + _ = _) ?_ S hS
  rcases hε.eq_or_lt with rfl | hε
  · -- `ε = 0`: the change of basis of the residual network may also change the scale
    simp only [ite_true]
    exact ae_funDim_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK
  · -- `ε > 0`: it is orthogonal
    simp only [ite_eq_right hε.ne', add_zero]
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPos_swiglu_residual_rmsNorm K b hε μ hd hdIn hdOut hdh hdh0
        t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
        hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPos_geglu_residual_rmsNorm K b hε μ hd hdIn hdOut hdh hdh0
        t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
        hK.eq₁ hK.eq₂ hK.comm

end Position

end Skips
