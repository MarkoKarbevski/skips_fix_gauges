import Diffusion.Modulated.Kinds
import Diffusion.Modulated.Theorem
import SkipsLean.PositionDepth.Theorem

/-!
# The functional dimension of modulated transformers

Paper, **Theorem 2**, for networks of attention layers with a position kernel (plain heads or rotary
embeddings) and MLP layers with the activation `σ` or gated MLP layers with the gate activation `σ`,
in any order and of any widths in the scope.

(F2) of the paper, the functional dimension of the network without conditioning, is in `SkipsLean`,
with and without skips. The layer symmetries and the rigid reads are in `Modulated/Kinds.lean`, and
the comparison of the timesteps for any layers in `Modulated/Theorem.lean`. Here they are put
together:

* `ae_funDimOn_mlp`, `ae_funDimOn_gated`: two or more timesteps;
* `ae_funDimOn_mlp_one`, `ae_funDimOn_gated_one`: one timestep.

`skips = true` is the residual network, and `skips = false` the skipless one. `Diffusion/Main.lean`
has the theorem with the widths and counts of the paper written out.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- **The matrices on the stream:** the identity with skips, and zero without. -/
def stream (L : ℕ) (d : Type*) [DecidableEq d] (skips : Bool) : Fin L → Matrix d d ℝ :=
  if skips then 1 else 0

/-- **Which scales and gates are free** in Theorem 2. "In Theorem 2 every layer has a scale and a
gate of its own, or layers share them, and all `K` entries are free. For the residual network it is
enough that one scale or gate is free; those that are fixed do not count in `K`." -/
def Sharing.Enough {L : ℕ} {I G : Type*} (c : Sharing L I G) (skips : Bool) : Prop :=
  if skips then Nonempty (I ⊕ G)
  else (∀ ℓ, ∃ i, c.scale ℓ = some i) ∧ ∀ ℓ, ∃ i, c.gate ℓ = some i

/-- The number of the changes of basis at one timestep: `d (d - 1)/2` with skips, and
`(L + 1) d (d - 1)/2` without. -/
def basisDim (L n : ℕ) (skips : Bool) : ℕ :=
  (if skips then 1 else L + 1) * (n * (n - 1) / 2)

section Abstract

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-- **Theorem 2 at two or more timesteps, with and without skips, for any layers.** -/
theorem ae_funDimOn_modFam {ε : ℝ} (hε : 0 < ε) (hA : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (skips : Bool) (c : Sharing L I G)
    (hc : c.Enough skips) (Y : LayerSyms A)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂) (hS : 2 ≤ S)
    (ν : Measure (Params A dIn dOut)) [ν.IsAddHaarMeasure]
    (hF2 : ∀ᵐ θ ∂ν, funDim A (stream L d skips) θ + (basisDim L (Fintype.card d) skips
        + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ)) = Module.finrank ℝ (Params A dIn dOut))
    (μ : Measure (ModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam A (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ))
      = Module.finrank ℝ (ModParams A I G S dIn dOut) := by
  cases skips with
  | false => exact ae_funDimOn_modFam_skipless hε hA hf c hc.1 hc.2 Y hdIn hdOut hw hr hS ν hF2 μ
  | true =>
    refine ae_funDimOn_modFam_residual hε hA hf c hc Y hdIn hdOut hw hr hS ν ?_ μ
    have h1 : stream L d true = 1 := rfl
    simpa only [h1, basisDim, ite_true, one_mul] using hF2

end Abstract

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}
variable {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-! ### (F2): the networks without conditioning -/

/-- **(F2) for networks of attention layers and `tanh` or GELU layers,** with and without skips. -/
theorem ae_funDim_mlp (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (ν : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)) [ν.IsAddHaarMeasure] :
    ∀ᵐ θ ∂ν, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) (stream L d skips) θ
        + (basisDim L (Fintype.card d) skips + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  classical
  cases skips with
  | false =>
    exact ae_funDim_attentionPosMlp_skipless_rmsNorm hε hσ ν hd hdIn hdOut hk (hrefl rfl) hK
  | true =>
    simp only [basisDim, ite_true, one_mul]
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_tanh analyticOnNhd_tanh
        (tanh_unitsRigid _ _ _) ν hd hdIn hdOut hk.width_head hdh t s₁ s₂ hK.ne₁ hK.ne₂ hself
        hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_gelu analyticOnNhd_gelu
        (gelu_unitsRigid _ _ _) ν hd hdIn hdOut hk.width_head hdh t s₁ s₂ hK.ne₁ hK.ne₂ hself
        hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm

/-- **(F2) for networks of attention layers and SwiGLU or GeGLU layers,** with and without skips. -/
theorem ae_funDim_gated (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (ν : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)) [ν.IsAddHaarMeasure] :
    ∀ᵐ θ ∂ν, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) (stream L d skips) θ
        + (basisDim L (Fintype.card d) skips + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  classical
  cases skips with
  | false =>
    exact ae_funDim_attentionPosGated_skipless_rmsNorm hε hσ ν hd hdIn hdOut hk (hrefl rfl) hK
  | true =>
    simp only [basisDim, ite_true, one_mul]
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_silu analyticOnNhd_silu
        (silu_gatedUnitsRescale _ _ _) ν hd hdIn hdOut hk.width_head hdh t s₁ s₂ hK.ne₁ hK.ne₂
        hself hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_gelu analyticOnNhd_gelu
        (gelu_gatedUnitsRescale _ _ _) ν hd hdIn hdOut hk.width_head hdh t s₁ s₂ hK.ne₁ hK.ne₂
        hself hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm

/-! ### Two or more timesteps -/

/-- **Theorem 2 for attention layers and `tanh` or GELU layers, at two or more timesteps,** with and
without skips: `Params - K - layer symmetries`. -/
theorem ae_funDimOn_mlp (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (ModParams (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b)
          (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (ModParams
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
          I G S dIn dOut) := by
  classical
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_tanh
    · exact analyticOnNhd_gelu
  have hσd : Differentiable ℝ σ := fun z => (hσa z trivial).differentiableAt
  -- the symmetries inside the layers and their number
  let Y := (LayerSyms.attention (T := T) (d := d) sees (rmsNorm ε) H dh K b R hK.comm).sum
    (LayerSyms.mlp σ (rmsNorm ε) hid)
    (fun ℓ => differentiable_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
    fun ℓ => differentiable_f_mlp hσd ℓ
  have hY : ∑ ℓ, Module.finrank ℝ (Y.alg ℓ) = ∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [finrank_sum_alg, finrank_mlp_alg, add_zero]
    exact finrank_headPair (H ℓ) (R ℓ)
  have hF2 := ae_funDim_mlp (b := b) hε hσ skips hd hdIn hdOut hk hdh hself hrefl hK
    Measure.addHaar
  rw [← hY] at hF2 ⊢
  refine ae_funDimOn_modFam hε rfl (fun ℓ => analyticOnNhd_f_sum
      (analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ) (analyticOnNhd_f_mlp hσa ℓ))
    skips c hc Y hdIn hdOut (fun ℓ => ?_) (fun ℓ => ?_) hS Measure.addHaar hF2 μ
  · show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hk.width_total ℓ
  · rcases hk.kind ℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_rigid_sum_left (exists_rigid_attention (R ℓ) (hk.width_head ℓ) h2)
    · exact exists_rigid_sum_right (exists_rigid_mlp h2)

/-- **Theorem 2 for attention layers and SwiGLU or GeGLU layers, at two or more timesteps,** with
and without skips: `Params - K - layer symmetries`. -/
theorem ae_funDimOn_gated (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (ModParams (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
      K b) I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b)
          (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (ModParams
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
          I G S dIn dOut) := by
  classical
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_silu
    · exact analyticOnNhd_gelu
  have hσd : Differentiable ℝ σ := fun z => (hσa z trivial).differentiableAt
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the symmetries inside the layers and their number
  let Y := (LayerSyms.attention (T := T) (d := d) sees (rmsNorm ε) H dh K b R hK.comm).sum
    (LayerSyms.gated (rmsNorm ε) hid hσd)
    (fun ℓ => differentiable_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
    fun ℓ => differentiable_f_gated hσd ℓ
  have hY : ∑ ℓ, Module.finrank ℝ (Y.alg ℓ) = ∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
      + ∑ ℓ, Fintype.card (hid ℓ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [finrank_sum_alg, finrank_gated_alg]
    exact congrArg (· + _) (finrank_headPair (H ℓ) (R ℓ))
  have hF2 := ae_funDim_gated (b := b) hε hσ skips hd hdIn hdOut hk hdh hself hrefl hK
    Measure.addHaar
  rw [← hY] at hF2 ⊢
  refine ae_funDimOn_modFam hε rfl (fun ℓ => analyticOnNhd_f_sum
      (analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ) (analyticOnNhd_f_gated hσa ℓ))
    skips c hc Y hdIn hdOut (fun ℓ => ?_) (fun ℓ => ?_) hS Measure.addHaar hF2 μ
  · show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hk.width_total ℓ
  · rcases hk.kind ℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_rigid_sum_left (exists_rigid_attention (R ℓ) (hk.width_head ℓ) h2)
    · exact exists_rigid_sum_right (exists_rigid_gated h2)

/-! ### One timestep -/

/-- **Theorem 2 for attention layers and `tanh` or GELU layers, at one timestep:** `d (d - 1)/2`
further parameters are redundant with skips, and `(L + 1) d (d - 1)/2` without. Any sharing of the
scales and gates is allowed. -/
theorem ae_funDimOn_mlp_one (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂) (c : Sharing L I G)
    (μ : Measure (ModParams (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      I G 1 dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b)
          (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G)
          + (basisDim L (Fintype.card d) skips + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
      = Module.finrank ℝ (ModParams
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
          I G 1 dIn dOut) := by
  have hσd : Differentiable ℝ σ := by
    rcases hσ with rfl | rfl
    · exact fun z => (hasDerivAt_tanh z).differentiableAt
    · exact fun z => (hasDerivAt_gelu z).differentiableAt
  exact ae_funDimOn_modFam_one (fun ℓ => differentiable_f_sum
      (differentiable_f_attentionPos sees (rmsNorm ε) H dh K b ℓ) (differentiable_f_mlp hσd ℓ))
    (differentiable_rmsNorm hε) c (stream L d skips) _ Measure.addHaar
    (ae_funDim_mlp hε hσ skips hd hdIn hdOut hk hdh hself hrefl hK Measure.addHaar) μ

/-- **Theorem 2 for attention layers and SwiGLU or GeGLU layers, at one timestep.** -/
theorem ae_funDimOn_gated_one (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂) (c : Sharing L I G)
    (μ : Measure (ModParams (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
      K b) I G 1 dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b)
          (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G)
          + (basisDim L (Fintype.card d) skips + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ))))
      = Module.finrank ℝ (ModParams
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
          I G 1 dIn dOut) := by
  have hσd : Differentiable ℝ σ := by
    rcases hσ with rfl | rfl
    · exact fun z => (hasDerivAt_silu z).differentiableAt
    · exact fun z => (hasDerivAt_gelu z).differentiableAt
  exact ae_funDimOn_modFam_one (fun ℓ => differentiable_f_sum
      (differentiable_f_attentionPos sees (rmsNorm ε) H dh K b ℓ) (differentiable_f_gated hσd ℓ))
    (differentiable_rmsNorm hε) c (stream L d skips) _ Measure.addHaar
    (ae_funDim_gated hε hσ skips hd hdIn hdOut hk hdh hself hrefl hK Measure.addHaar) μ

end Diffusion
