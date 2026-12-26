import Diffusion.Modulated.Kinds
import Diffusion.Modulated.Theorem
import SkipsLean.PositionDepth.Theorem

/-!
# The functional dimension of modulated transformers

Paper, **Theorem 2**, for networks of attention layers with a position kernel (plain heads or rotary
embeddings) and MLP layers with the activation `σ` or gated MLP layers with the gate activation `σ`,
in any order and of any widths in the scope.

The theorems use of the layers of a network only what `Admissible` collects: that they are analytic,
(F2) of the paper, the layer symmetries, and a rigid read for every layer. (F2), the functional
dimension of the network without conditioning, is in `SkipsLean`, with and without skips. The layer
symmetries and the rigid reads are in `Modulated/Kinds.lean`.

* `Admissible.ae_flatOn`: at two or more timesteps the flat directions at almost all parameters are
  the rescalings and the layer symmetries. `Admissible.ae_funDimOn`: Theorem 2 at two or more
  timesteps.
* `Admissible.ae_funDimOn_one`: Theorem 2 at one timestep.
* `Admissible.mlp`, `Admissible.gated`: networks of attention and MLP layers are admissible;
  `symCount_mlp`, `symCount_gated`: the number of their layer symmetries.

`skips = true` is the residual network, and `skips = false` the skipless one. `Diffusion/Main.lean`
has the theorems with the widths and counts of the paper written out.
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

/-- The number of the changes of basis at one timestep: `n (n - 1)/2` with skips, and
`(L + 1) n (n - 1)/2` without, for hidden states of width `n`. -/
def basisDim (L n : ℕ) (skips : Bool) : ℕ :=
  (if skips then 1 else L + 1) * (n * (n - 1) / 2)

section Abstract

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-- **What the theorems use of the layers of a network,** with or without skips. -/
structure Admissible (A : Arch T d L) (dIn dOut : Type*) [Fintype dIn] [Fintype dOut]
    (skips : Bool) where
  /-- the constant of the RMSNorm -/
  ε : ℝ
  eps_pos : 0 < ε
  norm : A.χ = rmsNorm ε
  analytic : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ
  le_dIn : Fintype.card d ≤ Fintype.card dIn
  le_dOut : Fintype.card d ≤ Fintype.card dOut
  le_width : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ)
  /-- the layer symmetries -/
  syms : LayerSyms A
  rigid : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (syms.alg ℓ) W s₁ s₂
  /-- (F2): the functional dimension without conditioning -/
  plain : ∀ (ν : Measure (Params A dIn dOut)) [ν.IsAddHaarMeasure],
    ∀ᵐ θ ∂ν, funDim A (stream L d skips) θ + (basisDim L (Fintype.card d) skips
      + ∑ ℓ, Module.finrank ℝ (syms.alg ℓ)) = Module.finrank ℝ (Params A dIn dOut)

namespace Admissible

variable {A : Arch T d L} {skips : Bool} (N : Admissible A dIn dOut skips)
variable {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-- **The number of layer symmetries.** -/
noncomputable def symCount : ℕ := ∑ ℓ, Module.finrank ℝ (N.syms.alg ℓ)

include N in
/-- The maps of the layers are differentiable. -/
theorem differentiable_f (ℓ : Fin L) : Differentiable ℝ (A.f ℓ) :=
  fun x => (N.analytic ℓ x trivial).differentiableAt

include N in
/-- The normalization is differentiable. -/
theorem differentiable_χ : Differentiable ℝ A.χ := by
  rw [N.norm]
  exact differentiable_rmsNorm N.eps_pos

/-- **At two or more timesteps, with and without skips,** the flat directions at almost all
parameters are the rescalings and the layer symmetries. -/
theorem ae_flatOn (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (ModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GoodAt c N.syms p
      ∧ flatOn (modFam A (stream L d skips) c) p = LinearMap.range (symLin c N.syms p) := by
  have hF2 := N.plain Measure.addHaar
  cases skips with
  | false =>
    exact ae_flatOn_modFam_skipless N.eps_pos N.norm N.analytic c hc.1 hc.2 N.syms N.le_dIn
      N.le_dOut N.le_width N.rigid hS Measure.addHaar hF2 μ
  | true =>
    refine ae_flatOn_modFam_residual N.eps_pos N.norm N.analytic c hc N.syms N.le_dIn
      N.le_dOut N.le_width N.rigid hS Measure.addHaar ?_ μ
    have h1 : stream L d true = 1 := rfl
    simpa only [h1, basisDim, ite_true, one_mul] using hF2

/-- **Theorem 2 at two or more timesteps:** `Params - K - layer symmetries`, with and without skips.
-/
theorem ae_funDimOn (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (ModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam A (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.symCount)
      = Module.finrank ℝ (ModParams A I G S dIn dOut) := by
  filter_upwards [N.ae_flatOn c hc hS μ] with p hp
  have h1 := funDimOn_add_finrank_flatOn (modFam A (stream L d skips) c) p
    fun z => differentiableAt_modFam N.differentiable_f N.differentiable_χ _ c p z
  rw [hp.2, finrank_range_symLin hp.1 ⟨0, by omega⟩] at h1
  exact h1

/-- **Theorem 2 at one timestep:** `d (d - 1)/2` further parameters are redundant with skips, and
`(L + 1) d (d - 1)/2` without. Any sharing of the scales and gates is allowed. -/
theorem ae_funDimOn_one (c : Sharing L I G)
    (μ : Measure (ModParams A I G 1 dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam A (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G)
          + (basisDim L (Fintype.card d) skips + N.symCount))
      = Module.finrank ℝ (ModParams A I G 1 dIn dOut) :=
  ae_funDimOn_modFam_one N.differentiable_f N.differentiable_χ c (stream L d skips) _
    Measure.addHaar (N.plain Measure.addHaar) μ

end Admissible

end Abstract

/-! ### Attention and MLP layers -/

section Kinds

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (H ℓ)] [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  [∀ ℓ, DecidableEq (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} (b : ∀ ℓ, H ℓ → T → T → ℝ)
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

private theorem analyticOnNhd_mlp_act (hσ : σ = Real.tanh ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_tanh
  · exact analyticOnNhd_gelu

private theorem analyticOnNhd_gate_act (hσ : σ = silu ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_silu
  · exact analyticOnNhd_gelu

/-- The layer symmetries of attention layers and layers without gates. -/
private noncomputable def symsMlp (hσ : Differentiable ℝ σ) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) : LayerSyms
      (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) :=
  (LayerSyms.attention (T := T) (d := d) sees (rmsNorm ε) H dh K b R hK.comm).sum
    (LayerSyms.mlp σ (rmsNorm ε) hid)
    (fun ℓ => differentiable_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
    fun ℓ => differentiable_f_mlp hσ ℓ

/-- The layer symmetries of attention layers and gated layers. -/
private noncomputable def symsGated (hσ : Differentiable ℝ σ) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) : LayerSyms
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) :=
  (LayerSyms.attention (T := T) (d := d) sees (rmsNorm ε) H dh K b R hK.comm).sum
    (LayerSyms.gated (rmsNorm ε) hid hσ)
    (fun ℓ => differentiable_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
    fun ℓ => differentiable_f_gated hσ ℓ

omit [DecidableEq d] [∀ ℓ, DecidableEq (hid ℓ)] in
private theorem finrank_symsMlp (hσ : Differentiable ℝ σ) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∑ ℓ, Module.finrank ℝ ((symsMlp (d := d) (hid := hid) (ε := ε) b hσ hK).alg ℓ)
      = ∑ ℓ, Fintype.card (H ℓ)
        * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [symsMlp, finrank_sum_alg, finrank_mlp_alg, add_zero]
  exact finrank_headPair (H ℓ) (R ℓ)

omit [DecidableEq d] in
private theorem finrank_symsGated (hσ : Differentiable ℝ σ) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∑ ℓ, Module.finrank ℝ ((symsGated (d := d) (hid := hid) (ε := ε) b hσ hK).alg ℓ)
      = ∑ ℓ, Fintype.card (H ℓ)
        * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + ∑ ℓ, Fintype.card (hid ℓ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [symsGated, finrank_sum_alg, finrank_gated_alg]
  exact congrArg (· + _) (finrank_headPair (H ℓ) (R ℓ))

/-- **Networks of attention layers and `tanh` or GELU layers are admissible,** with and without
skips. The token `t` "attends to itself and to another token", or with rotary embeddings "to itself
and to the two tokens before it" (`KernelAt`), and "without skips, every token attends to itself".
-/
noncomputable def Admissible.mlp (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    Admissible (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut skips where
  ε := ε
  eps_pos := hε
  norm := rfl
  analytic ℓ := analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
    (analyticOnNhd_f_mlp (analyticOnNhd_mlp_act hσ) ℓ)
  le_dIn := hdIn
  le_dOut := hdOut
  le_width ℓ := by
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hk.width_total ℓ
  syms := symsMlp b (fun z => (analyticOnNhd_mlp_act hσ z trivial).differentiableAt) hK
  rigid ℓ := by
    rcases hk.kind ℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_rigid_sum_left (exists_rigid_attention (R ℓ) (hk.width_head ℓ) h2)
    · exact exists_rigid_sum_right (exists_rigid_mlp h2)
  plain ν _ := by
    classical
    suffices h : ∀ᵐ θ ∂ν, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b)
          (stream L d skips) θ + (basisDim L (Fintype.card d) skips + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε)
          H dh hid K b) dIn dOut) by
      filter_upwards [h] with θ hθ
      refine Eq.trans ?_ hθ
      congr 2
      exact finrank_symsMlp b _ hK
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

/-- **Networks of attention layers and SwiGLU or GeGLU layers are admissible,** with and without
skips. -/
noncomputable def Admissible.gated (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    Admissible (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut skips where
  ε := ε
  eps_pos := hε
  norm := rfl
  analytic ℓ := analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
    (analyticOnNhd_f_gated (analyticOnNhd_gate_act hσ) ℓ)
  le_dIn := hdIn
  le_dOut := hdOut
  le_width ℓ := by
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hk.width_total ℓ
  syms := symsGated b (fun z => (analyticOnNhd_gate_act hσ z trivial).differentiableAt) hK
  rigid ℓ := by
    have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
    rcases hk.kind ℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact exists_rigid_sum_left (exists_rigid_attention (R ℓ) (hk.width_head ℓ) h2)
    · exact exists_rigid_sum_right (exists_rigid_gated h2)
  plain ν _ := by
    classical
    suffices h : ∀ᵐ θ ∂ν, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b)
          (stream L d skips) θ + (basisDim L (Fintype.card d) skips + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε)
          H dh hid K b) dIn dOut) by
      filter_upwards [h] with θ hθ
      refine Eq.trans ?_ hθ
      congr 2
      exact finrank_symsGated b _ hK
    cases skips with
    | false =>
      exact ae_funDim_attentionPosGated_skipless_rmsNorm hε hσ ν hd hdIn hdOut hk (hrefl rfl) hK
    | true =>
      simp only [basisDim, ite_true, one_mul]
      rcases hσ with rfl | rfl
      · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_silu
          analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) ν hd hdIn hdOut hk.width_head hdh
          t s₁ s₂ hK.ne₁ hK.ne₂ hself hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
      · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_gelu
          analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _) ν hd hdIn hdOut hk.width_head hdh
          t s₁ s₂ hK.ne₁ hK.ne₂ hself hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm

omit [∀ ℓ, DecidableEq (hid ℓ)] in
/-- **The layer symmetries of attention layers and `tanh` or GELU layers:** those of the heads. -/
theorem symCount_mlp (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    (Admissible.mlp b hε hσ skips hd hdIn hdOut hk hdh hself hrefl hK).symCount
      = ∑ ℓ, Fintype.card (H ℓ)
        * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) :=
  finrank_symsMlp (hid := hid) (ε := ε) b
    (fun z => (analyticOnNhd_mlp_act hσ z trivial).differentiableAt) hK

/-- **The layer symmetries of attention layers and SwiGLU or GeGLU layers:** those of the heads, and
one for each hidden unit. -/
theorem symCount_gated (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (skips : Bool)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh : ∀ ℓ, 0 < Fintype.card (dh ℓ)) {t s₁ s₂ : T} (hself : sees t t)
    (hrefl : skips = false → ∀ t, sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    (Admissible.gated b hε hσ skips hd hdIn hdOut hk hdh hself hrefl hK).symCount
      = ∑ ℓ, Fintype.card (H ℓ)
        * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + ∑ ℓ, Fintype.card (hid ℓ) :=
  finrank_symsGated (hid := hid) (ε := ε) b
    (fun z => (analyticOnNhd_gate_act hσ z trivial).differentiableAt) hK

end Kinds

end Diffusion
