import SkipsLean.Depth.GeluN
import SkipsLean.Depth.GeluZero
import SkipsLean.Residual.DepthMlp
import SkipsLean.Residual.DepthGeluRMSZero

/-!
# The gain of the skip connections for GELU blocks is exact

Note of 21 December 2026 ("GELU networks: the two cases left open"), Corollary C (The gain is
exact): "Let every block be a GELU block with at least `d_model` hidden units,
`d_in, d_out ≥ d_model ≥ 2`, and no biases. At generic parameters the skips raise the functional
dimension by exactly `L d_model²` without normalization, and by exactly
`L (d_model(d_model − 1)/2 + 1)` under pre-RMSNorm with `ε = 0`." Proof: "Without normalization,
the residual GELU network has the generic functional dimension `P − d_model²` (Theorem 4) and the
skipless one `P − (L+1) d_model²` (Theorem A); the difference is `L d_model²`. With `ε = 0`, the
residual network has `P − d_model(d_model − 1)/2 − 1` (Theorem B) and the skipless one
`P − (L+1)(d_model(d_model − 1)/2 + 1)` (Theorem 5.2 (ii) of the dimension paper); the difference is
`L (d_model(d_model − 1)/2 + 1)`."

Stated here as `Residual/ExactGain.lean` states Corollary 4.8 of the skips paper for `tanh`,
SwiGLU and GeGLU blocks: at almost every parameter, the residual and the skipless network with
the same weights. Theorem 4 for GELU blocks without normalization is `ae_funDim_gelu_residual`
(`Residual/DepthMlp.lean`), Theorem 5.2 (ii) with `ε = 0` is
`ae_funDim_gelu_skipless_rmsNorm_zero` (`Depth/GeluZero.lean`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-- **Corollary C of the note, without normalization:** for GELU blocks with at least `d` hidden
units and `d_in, d_out ≥ d ≥ 2`, at generic parameters the skips raise the functional dimension by
exactly `L d²`. -/
theorem ae_funDim_gelu_residual_eq_add [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.mlp gelu id hid) 1 θ
      = funDim (Arch.mlp gelu id hid) 0 θ + L * Fintype.card d ^ 2 := by
  -- `fd_1 + d² = P` (Theorem 4), `fd_0 + (L+1) d² = P` (Theorem A)
  filter_upwards [ae_funDim_gelu_residual μ hd hdIn hdOut,
    ae_funDim_gelu_skipless μ hd hdIn hdOut hhid] with θ h1 h0
  have h : (L + 1) * Fintype.card d ^ 2 = L * Fintype.card d ^ 2 + Fintype.card d ^ 2 := by ring
  omega

/-- **Corollary C of the note, under pre-RMSNorm with `ε = 0`:** for GELU blocks with at least `d`
hidden units and `d_in, d_out ≥ d ≥ 2`, at generic parameters the skips raise the functional
dimension by exactly `L (d (d − 1)/2 + 1)`, `L` times the dimension of `CO(d)`. -/
theorem ae_funDim_gelu_residual_rmsNorm_zero_eq_add [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.mlp gelu (rmsNorm 0) hid) 1 θ
      = funDim (Arch.mlp gelu (rmsNorm 0) hid) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  -- `fd_1 + dim CO(d) = P` (Theorem B), `fd_0 + (L+1) dim CO(d) = P` (Theorem 5.2 (ii))
  filter_upwards [ae_funDim_gelu_residual_rmsNorm_zero μ hd hdIn hdOut,
    ae_funDim_gelu_skipless_rmsNorm_zero μ hd hdIn hdOut hhid] with θ h1 h0
  have h : (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      = L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by ring
  omega

end Skips
