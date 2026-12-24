import SkipsLean.OneHot.Softmax
import SkipsLean.OneHot.UpperBound
import SkipsLean.PositionDepth.Theorem
import SkipsLean.ResidualZero.Theorem
import SkipsLean.Dimension.UpperBoundTransformerRescale

/-!
# The functional dimension of the networks of the paper with a softmax at the end

Paper (extended abstract): the appendix on language models, the last sentence of the proposition on
the softmax output: the values and the bounds of the theorems on residual and on skipless networks
hold with a softmax at the end, with `P - d` in the place of `P`, for `d < d_out`.

* `ae_funDimSoftmax_add_le`, `ae_funDimOneHotSoftmax_add_le`: an upper bound for almost all weights
  of the network with one output less gives one for the network with the softmax, lower by `d`.
* `ae_funDimSoftmax_attentionPos…`: the values on real inputs, for attention blocks with a position
  kernel and a position bias in any order with `tanh`, GELU, SwiGLU or GeGLU blocks, with identity
  skips and without skips, without normalization, for `ε > 0` and for `ε = 0`, under the
  hypotheses of the theorems for the linear output: with identity skips one token that sees itself
  and another one is enough, and without normalization and for `ε > 0` the widths `dh ℓ` are asked
  to be positive in every block.
* `ae_funDimSoftmax_add_le_skipless_…`: the bounds without skips for every mask, also with ReLU,
  ReLU² and ReGLU blocks.
* `ae_funDimOneHotSoftmax_add_le_skipless_…_rmsNorm_zero`: the upper bound on one-hot inputs without
  skips for `ε = 0`, at almost all weights.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

section General

variable {T d dIn dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  [DecidableEq dOut]

/-- **An upper bound with a softmax at the end:** `d` less than for the linear output. -/
theorem ae_funDimSoftmax_add_le (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (o : dOut) {r : ℕ}
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (μ' : Measure (Params A dIn {j : dOut // j ≠ o})) [μ'.IsAddHaarMeasure]
    (h : ∀ᵐ θ' ∂μ', funDim A S θ' + r ≤ Module.finrank ℝ (Params A dIn {j : dOut // j ≠ o})) :
    ∀ᵐ θ ∂μ, funDimSoftmax A S θ + (Fintype.card d + r)
      ≤ Module.finrank ℝ (Params A dIn dOut) := by
  filter_upwards [ae_subLogit A o μ μ' h] with θ hθ
  rw [funDimSoftmax_eq A S o θ, finrank_params_subLogit A o]
  omega

/-- The same on one-hot inputs. -/
theorem ae_funDimOneHotSoftmax_add_le [DecidableEq T] [Fintype V] [DecidableEq V] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (o : dOut) {r : ℕ} (μ : Measure (Params A V dOut))
    [μ.IsAddHaarMeasure] (μ' : Measure (Params A V {j : dOut // j ≠ o})) [μ'.IsAddHaarMeasure]
    (h : ∀ᵐ θ' ∂μ', funDimOneHot A S θ' + r
      ≤ Module.finrank ℝ (Params A V {j : dOut // j ≠ o})) :
    ∀ᵐ θ ∂μ, funDimOneHotSoftmax A S θ + (Fintype.card d + r)
      ≤ Module.finrank ℝ (Params A V dOut) := by
  filter_upwards [ae_subLogit A o μ μ' h] with θ hθ
  rw [funDimOneHotSoftmax_eq A S o θ, finrank_params_subLogit A o]
  omega

omit [Fintype d] [Fintype dIn] [Fintype T] in
/-- Helper: more outputs than `n` leave at least `n` outputs besides one of them. -/
private theorem exists_output_smn (dOut : Type*) [Fintype dOut] [DecidableEq dOut] {n : ℕ}
    (h : n < Fintype.card dOut) : ∃ o : dOut, n ≤ Fintype.card {j : dOut // j ≠ o} := by
  obtain ⟨o⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  exact ⟨o, by omega⟩

end General

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] [DecidableEq dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-! ### The values on real inputs -/

/-- Identity skips, no normalization, `tanh` or GELU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosMlp_residual
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
        + (Fintype.card d + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  classical
  refine ae_funDimSoftmax (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) 1 o μ
    Measure.addHaar ?_
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosMlp_residual K b hasDerivAt_tanh
      analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm
  · exact ae_funDim_attentionPosMlp_residual K b hasDerivAt_gelu
      analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm

/-- Identity skips, no normalization, SwiGLU or GeGLU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosGated_residual
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        + (Fintype.card d + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  classical
  refine ae_funDimSoftmax (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) 1 o μ
    Measure.addHaar ?_
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosGated_residual K b hasDerivAt_silu
      analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm
  · exact ae_funDim_attentionPosGated_residual K b hasDerivAt_gelu
      analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm

/-- Identity skips, `ε > 0`, `tanh` or GELU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosMlp_residual_rmsNorm
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  classical
  refine ae_funDimSoftmax (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    1 o μ Measure.addHaar ?_
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_tanh
      analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm
  · exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_gelu
      analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm

/-- Identity skips, `ε > 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosGated_residual_rmsNorm
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  classical
  refine ae_funDimSoftmax (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K
      b) 1 o μ
    Measure.addHaar ?_
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_silu
      analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm
  · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_gelu
      analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
      Measure.addHaar hd hdIn ho hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit
      hK.eq₁ hK.eq₂ hK.comm

/-- Identity skips, `ε = 0`, `tanh` or GELU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosMlp_residual_rmsNorm_zero
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ
        + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) 1
    o μ
    Measure.addHaar (ae_funDim_attentionPosMlp_residual_rmsNorm_zero hσ Measure.addHaar hd hdIn ho
      hdh htt hK)

/-- Identity skips, `ε = 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosGated_residual_rmsNorm_zero
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ
        + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    1 o μ
    Measure.addHaar (ae_funDim_attentionPosGated_residual_rmsNorm_zero hσ Measure.addHaar hd hdIn ho
      hdh htt hK)

/-- No skips, no normalization, `tanh` or GELU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosMlp_skipless
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) 0 o μ
    Measure.addHaar (ae_funDim_attentionPosMlp_skipless hσ Measure.addHaar hd hdIn ho hk
      hrefl hK)

/-- No skips, no normalization, SwiGLU or GeGLU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosGated_skipless
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) 0 o μ
    Measure.addHaar (ae_funDim_attentionPosGated_skipless hσ Measure.addHaar hd hdIn ho hk
      hrefl hK)

/-- No skips, `ε > 0`, `tanh` or GELU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosMlp_skipless_rmsNorm
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) 0
    o μ
    Measure.addHaar (ae_funDim_attentionPosMlp_skipless_rmsNorm hε hσ Measure.addHaar hd hdIn ho hk
      hrefl hK)

/-- No skips, `ε > 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosGated_skipless_rmsNorm
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    0 o μ
    Measure.addHaar (ae_funDim_attentionPosGated_skipless_rmsNorm hε hσ Measure.addHaar hd hdIn ho
      hk
      hrefl hK)

/-- No skips, `ε = 0`, `tanh` or GELU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosMlp_skipless_rmsNorm_zero
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) 0
    o μ
    Measure.addHaar (ae_funDim_attentionPosMlp_skipless_rmsNorm_zero hσ Measure.addHaar hd hdIn ho
      hk
      hrefl hK)

/-- No skips, `ε = 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem ae_funDimSoftmax_attentionPosGated_skipless_rmsNorm_zero
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d < Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  obtain ⟨o, ho⟩ := exists_output_smn dOut hdOut
  exact ae_funDimSoftmax (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    0 o μ
    Measure.addHaar (ae_funDim_attentionPosGated_skipless_rmsNorm_zero hσ Measure.addHaar hd hdIn
      ho hk
      hrefl hK)

/-! ### The bounds without skips, for every mask -/

/-- Attention blocks and MLP blocks with any activation, no normalization, with a softmax at
the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attentionPosMlp
    [Nonempty dOut]
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) 0 o
      μ
    Measure.addHaar (ae_funDim_add_le_skipless_attentionPosMlp K b R hcomm Measure.addHaar
      hdIn hdh hW)

/-- Attention blocks and gated blocks with any gate, no normalization, with a softmax at
the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attentionPosGated
    [Nonempty dOut] [Nonempty d]
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn
        dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) 0
    o μ Measure.addHaar (ae_funDim_add_le_skipless_attentionPosGated K b R hcomm Measure.addHaar
      hdIn hdh hW)

/-- Attention blocks and MLP blocks with any activation, under pre-RMSNorm, with a softmax at
the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attentionPosMlp_rmsNorm
    [Nonempty dOut] (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
    K b) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attentionPosMlp_rmsNorm K b R ε hcomm Measure.addHaar
      hdIn hdh hW)

/-- Attention blocks and gated blocks with any gate, under pre-RMSNorm, with a softmax at
the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attentionPosGated_rmsNorm
    [Nonempty dOut] [Nonempty d] (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh
      hid K b) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attentionPosGated_rmsNorm K b R ε hcomm
      Measure.addHaar
      hdIn hdh hW)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Attention blocks and ReLU blocks, no normalization, with a softmax at the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attention_relu
    [Nonempty dOut] [Nonempty d]
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees relu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionMlp sees relu id H dh hid) 0 θ
        + (Fintype.card d + ((L + 1) * Fintype.card d ^ 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees relu id H dh hid) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionMlp (T := T) (d := d) sees relu id H dh hid) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attention_relu Measure.addHaar hdIn hdh hW)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Attention blocks and ReLU blocks, under pre-RMSNorm, with a softmax at the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attention_relu_rmsNorm
    [Nonempty dOut] [Nonempty d] (ε : ℝ)
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees relu (rmsNorm ε) H dh hid) dIn
        dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionMlp sees relu (rmsNorm ε) H dh hid) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees relu (rmsNorm ε) H dh hid) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionMlp (T := T) (d := d) sees relu (rmsNorm ε) H dh
      hid) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attention_relu_rmsNorm ε Measure.addHaar hdIn hdh hW)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Attention blocks and ReLU² blocks, no normalization, with a softmax at the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attention_reluSq
    [Nonempty dOut] [Nonempty d]
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees reluSq id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionMlp sees reluSq id H dh hid) 0 θ
        + (Fintype.card d + ((L + 1) * Fintype.card d ^ 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees reluSq id H dh hid) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionMlp (T := T) (d := d) sees reluSq id H dh hid) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attention_reluSq Measure.addHaar hdIn hdh hW)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Attention blocks and ReLU² blocks, under pre-RMSNorm, with a softmax at the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attention_reluSq_rmsNorm
    [Nonempty dOut] [Nonempty d] (ε : ℝ)
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees reluSq (rmsNorm ε) H dh hid) dIn
        dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionMlp sees reluSq (rmsNorm ε) H dh hid) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees reluSq (rmsNorm ε) H dh hid) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionMlp (T := T) (d := d) sees reluSq (rmsNorm ε) H dh
      hid) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attention_reluSq_rmsNorm ε Measure.addHaar hdIn hdh
      hW)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Attention blocks and ReGLU blocks, no normalization, with a softmax at the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attention_reglu
    [Nonempty dOut] [Nonempty d]
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees relu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionGated sees relu id H dh hid) 0 θ
        + (Fintype.card d + ((L + 1) * Fintype.card d ^ 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + 2 * ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees relu id H dh hid) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionGated (T := T) (d := d) sees relu id H dh hid) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attention_reglu Measure.addHaar hdIn hdh hW)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Attention blocks and ReGLU blocks, under pre-RMSNorm, with a softmax at the end. -/
theorem ae_funDimSoftmax_add_le_skipless_attention_reglu_rmsNorm
    [Nonempty dOut] [Nonempty d] (ε : ℝ)
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees relu (rmsNorm ε) H dh hid) dIn
        dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimSoftmax (Arch.attentionGated sees relu (rmsNorm ε) H dh hid) 0 θ
        + (Fintype.card d + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + 2 * ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees relu (rmsNorm ε) H dh hid) dIn dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimSoftmax_add_le (Arch.attentionGated (T := T) (d := d) sees relu (rmsNorm ε) H dh
      hid) 0 o μ
    Measure.addHaar (ae_funDim_add_le_skipless_attention_reglu_rmsNorm ε Measure.addHaar hdIn hdh
      hW)

/-! ### The bound on one-hot inputs without skips for `ε = 0` -/

section OneHot

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- Attention blocks and MLP blocks, one-hot inputs, `ε = 0`, with a softmax at the end. -/
theorem ae_funDimOneHotSoftmax_add_le_skipless_attentionPosMlp_rmsNorm_zero
    [Nonempty dOut] (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V
        dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card d + (Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
          + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimOneHotSoftmax_add_le (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H
      dh hid K b) 0 o μ
    Measure.addHaar (ae_funDimOneHot_add_le_skipless_attentionPosMlp_rmsNorm_zero K b R hd hcomm
      Measure.addHaar hdIn hdh hW)

/-- Attention blocks and gated blocks, one-hot inputs, `ε = 0`, with a softmax at the end. -/
theorem ae_funDimOneHotSoftmax_add_le_skipless_attentionPosGated_rmsNorm_zero
    [Nonempty dOut] (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
        V dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card d + (Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
          + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  obtain ⟨o⟩ := ‹Nonempty dOut›
  exact ae_funDimOneHotSoftmax_add_le (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0)
      H dh hid K b) 0 o μ
    Measure.addHaar (ae_funDimOneHot_add_le_skipless_attentionPosGated_rmsNorm_zero K b R hd hcomm
      Measure.addHaar hdIn hdh hW)

end OneHot

end Skips
