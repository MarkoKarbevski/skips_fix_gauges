import SkipsLean.Residual.DifferentClasses
import SkipsLean.Residual.DifferentClassesRMS
import SkipsLean.Residual.DifferentClassesTransformer

/-!
# A residual network stays away from all skipless networks of the same widths: the named blocks

Paper (skips paper), Theorem A.28 (iv): "almost every choice of weights of the residual network `F`
has a finite set `X` of inputs and a `δ > 0` such that every such skipless network `G` has
`‖G(x) - F(x)‖ ≥ δ` at some `x ∈ X`."

The general theorems of `Residual/DifferentClasses.lean`, `Residual/DifferentClassesRMS.lean` and
`Residual/DifferentClassesTransformer.lean` have this form, with the property of definable sets as a
hypothesis. `Tame/Networks.lean` proves this property for tanh, GELU, SwiGLU and GeGLU blocks, alone
or with attention blocks. Here are the theorems for these networks, without normalization and under
pre-RMSNorm with `ε > 0`, with no hypothesis left. In Lean the batch `X` does not depend on the
weights. For attention blocks alone: `Residual/DifferentClassesAttention.lean`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut] {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)] {sees : T → T → Prop} [DecidableRel sees]
  {ε : ℝ}

/-- **Theorem A.28 (iv) of the skips paper for tanh blocks, without normalization:** there is a
finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless network `η`
of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_tanh [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.mlp (T := T) (d := d) Real.tanh id hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.mlp Real.tanh id hid) 1 θ (X i)
          - eval (Arch.mlp Real.tanh id hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_mlp (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_mlp isPfaffianOne_tanh ℓ) preservesPfaffian_id X)
        hasDerivAt_tanh analyticOnNhd_tanh
    (tanh_unitsRigid _ _ _)
    μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for GELU blocks, without normalization:** there is a
finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless network `η`
of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_gelu [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.mlp gelu id hid) 1 θ (X i)
          - eval (Arch.mlp gelu id hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_mlp (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_mlp isPfaffianOne_gelu ℓ) preservesPfaffian_id X)
        hasDerivAt_gelu analyticOnNhd_gelu
    (gelu_unitsRigid _ _ _)
    μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for SwiGLU blocks, without normalization:** there is a
finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless network `η`
of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_swiglu [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) silu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.gated (T := T) (d := d) silu id hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.gated silu id hid) 1 θ (X i)
          - eval (Arch.gated silu id hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_gated (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_gated isPfaffianOne_silu ℓ) preservesPfaffian_id X)
        hasDerivAt_silu analyticOnNhd_silu
    (silu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for GeGLU blocks, without normalization:** there is a
finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless network `η`
of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_geglu [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) gelu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.gated (T := T) (d := d) gelu id hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.gated gelu id hid) 1 θ (X i)
          - eval (Arch.gated gelu id hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_gated (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_gated isPfaffianOne_gelu ℓ) preservesPfaffian_id X)
        hasDerivAt_gelu analyticOnNhd_gelu
    (gelu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for tanh blocks, under pre-RMSNorm with `ε > 0`:** there
is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless network
`η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_tanh_rmsNorm
    (hε : 0 < ε) [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.mlp (T := T) (d := d) Real.tanh (rmsNorm ε) hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.mlp Real.tanh (rmsNorm ε) hid) 1 θ (X i)
          - eval (Arch.mlp Real.tanh (rmsNorm ε) hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_mlp_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_mlp isPfaffianOne_tanh ℓ) (preservesPfaffian_rmsNorm hε) X)
        hasDerivAt_tanh
    analyticOnNhd_tanh (tanh_unitsRigid _ _ _) μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for GELU blocks, under pre-RMSNorm with `ε > 0`:** there
is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless network
`η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_gelu_rmsNorm
    (hε : 0 < ε) [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm ε) hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.mlp gelu (rmsNorm ε) hid) 1 θ (X i)
          - eval (Arch.mlp gelu (rmsNorm ε) hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_mlp_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_mlp isPfaffianOne_gelu ℓ) (preservesPfaffian_rmsNorm hε) X)
        hasDerivAt_gelu
    analyticOnNhd_gelu (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for SwiGLU blocks, under pre-RMSNorm with `ε > 0`:**
there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless
network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_swiglu_rmsNorm
    (hε : 0 < ε) [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) silu (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.gated (T := T) (d := d) silu (rmsNorm ε) hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.gated silu (rmsNorm ε) hid) 1 θ (X i)
          - eval (Arch.gated silu (rmsNorm ε) hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_gated_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_gated isPfaffianOne_silu ℓ) (preservesPfaffian_rmsNorm hε) X)
        hasDerivAt_silu
    analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for GeGLU blocks, under pre-RMSNorm with `ε > 0`:** there
is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for every skipless network
`η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_geglu_rmsNorm
    (hε : 0 < ε) [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) gelu (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hL : 0 < L) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.gated (T := T) (d := d) gelu (rmsNorm ε) hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.gated gelu (rmsNorm ε) hid) 1 θ (X i)
          - eval (Arch.gated gelu (rmsNorm ε) hid) 0 η (X i)‖ := by
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_gated_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_gated isPfaffianOne_gelu ℓ) (preservesPfaffian_rmsNorm hε) X)
        hasDerivAt_gelu
    analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hL

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and tanh blocks, without
normalization:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_tanh
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionMlp sees Real.tanh id H dh hid) 1 θ (X i)
          - eval (Arch.attentionMlp sees Real.tanh id H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionMlp (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_tanh ℓ)) preservesPfaffian_id X)
    hasDerivAt_tanh analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and tanh blocks, under pre-RMSNorm
with `ε > 0`:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_tanh_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params
        (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 1 θ (X i)
          - eval (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionMlp_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_tanh ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_tanh analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and GELU blocks, without
normalization:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_gelu
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionMlp sees gelu id H dh hid) 1 θ (X i)
          - eval (Arch.attentionMlp sees gelu id H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionMlp (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_gelu ℓ)) preservesPfaffian_id X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and GELU blocks, under pre-RMSNorm
with `ε > 0`:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_gelu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 1 θ (X i)
          - eval (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionMlp_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_gelu ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and SwiGLU blocks, without
normalization:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_swiglu
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionGated sees silu id H dh hid) 1 θ (X i)
          - eval (Arch.attentionGated sees silu id H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionGated (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_silu ℓ)) preservesPfaffian_id X)
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and SwiGLU blocks, under pre-RMSNorm
with `ε > 0`:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_swiglu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 1 θ (X i)
          - eval (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionGated_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_silu ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and GeGLU blocks, without
normalization:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_geglu
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionGated sees gelu id H dh hid) 1 θ (X i)
          - eval (Arch.attentionGated sees gelu id H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionGated (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_gelu ℓ)) preservesPfaffian_id X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and GeGLU blocks, under pre-RMSNorm
with `ε > 0`:** there is a finite batch `X` such that for almost every `θ` some `δ > 0` has, for
every skipless network `η` of the same widths, `‖F_θ(x) - G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attention_geglu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 1 θ (X i)
          - eval (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 0 η (X i)‖ := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionGated_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_gelu ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

end Skips
