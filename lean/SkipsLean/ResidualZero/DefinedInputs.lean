import SkipsLean.ResidualZero.Attention
import SkipsLean.EqualRows.Theorem
import SkipsLean.Dimension.AdmissibleInputsZero

/-!
# For `ε = 0` the values hold with the inputs at which the network is defined

Paper (extended abstract), Appendix B, "RMSNorm with `ε = 0`": "a network is defined at the inputs
at which no row of a hidden state `h_0, …, h_L` vanishes, and the functional dimension is taken over
these inputs."

The library states the values for `ε = 0` with `funDim`, the largest rank over all batches, where
the normalization of a zero row is the zero row. Here is the comparison with `funDimAdm` over the
inputs at which the network is defined (`inputsDefined`): at almost all weights the two are equal,
for residual networks (`S = 1`) and for skipless networks (`S = 0`) of attention blocks, with a
position kernel and a position bias, and `tanh`, GELU, SwiGLU or GeGLU blocks. For skipless
networks that mix the kinds of block: `ae_funDimAdm_ofBlocks_rmsNorm_zero` in
`EqualRows/MixedKinds.lean`.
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
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- **Identity skips, `tanh` or GELU blocks.** -/
theorem ae_funDimAdm_attentionPosMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1
        (inputsDefined (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1) θ
      = funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ := by
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionPosMlp_residual_rmsNorm_zero (b := b)
    (hid := hid) hσ μ hd hdIn hdOut hdh htt hK
  filter_upwards [hX, ae_funDim_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK]
    with θ h1 h2
  exact funDimAdm_eq_funDim_of_batch X (fun i j t => h1.1 i j t)
    (Nat.le_of_add_le_add_right (h2.trans h1.2.symm).le)

/-- **Identity skips, SwiGLU or GeGLU blocks.** -/
theorem ae_funDimAdm_attentionPosGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1
        (inputsDefined (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1) θ
      = funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ := by
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionPosGated_residual_rmsNorm_zero (b := b)
    (hid := hid) hσ μ hd hdIn hdOut hdh htt hK
  filter_upwards [hX,
    ae_funDim_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK] with θ h1 h2
  exact funDimAdm_eq_funDim_of_batch X (fun i j t => h1.1 i j t)
    (Nat.le_of_add_le_add_right (h2.trans h1.2.symm).le)

/-- **No skips, `tanh` or GELU blocks.** -/
theorem ae_funDimAdm_attentionPosMlp_skipless_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0
        (inputsDefined (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0) θ
      = funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ := by
  obtain ⟨ξ, -, hX⟩ := exists_ae_exists_batch_attentionPosMlp_skipless_rmsNorm_zero (b := b)
    hσ μ hd hdIn hdOut hk hrefl hK
  filter_upwards [hX,
    ae_funDim_attentionPosMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl hK] with θ h1 h2
  obtain ⟨n, X, -, hdef, hr⟩ := h1 Set.univ Filter.univ_mem
  exact funDimAdm_eq_funDim_of_batch X (fun i j t => hdef i j t)
    (Nat.le_of_add_le_add_right (h2.trans hr.symm).le)

/-- **No skips, SwiGLU or GeGLU blocks.** -/
theorem ae_funDimAdm_attentionPosGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0
        (inputsDefined (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0) θ
      = funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ := by
  obtain ⟨ξ, -, hX⟩ := exists_ae_exists_batch_attentionPosGated_skipless_rmsNorm_zero (b := b)
    hσ μ hd hdIn hdOut hk hrefl hK
  filter_upwards [hX,
    ae_funDim_attentionPosGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl hK] with θ h1 h2
  obtain ⟨n, X, -, hdef, hr⟩ := h1 Set.univ Filter.univ_mem
  exact funDimAdm_eq_funDim_of_batch X (fun i j t => hdef i j t)
    (Nat.le_of_add_le_add_right (h2.trans hr.symm).le)

/-! ### Networks without a position kernel and a bias on the scores -/

/-- **Identity skips, `tanh` or GELU blocks.** -/
theorem ae_funDimAdm_attentionMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1
        (inputsDefined (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1) θ
      = funDim (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 θ := by
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh
    h12 htt hs
  filter_upwards [hX,
    ae_funDim_attentionMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs] with θ h1 h2
  exact funDimAdm_eq_funDim_of_batch X (fun i j t => h1.1 i j t)
    (Nat.le_of_add_le_add_right (h2.trans h1.2.symm).le)

/-- **Identity skips, SwiGLU or GeGLU blocks.** -/
theorem ae_funDimAdm_attentionGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1
        (inputsDefined (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1) θ
      = funDim (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 θ := by
  obtain ⟨n, X, -, hX⟩ := exists_batch_ae_attentionGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut
    hdh h12 htt hs
  filter_upwards [hX,
    ae_funDim_attentionGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs] with θ h1 h2
  exact funDimAdm_eq_funDim_of_batch X (fun i j t => h1.1 i j t)
    (Nat.le_of_add_le_add_right (h2.trans h1.2.symm).le)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **No skips, `tanh` or GELU blocks.** -/
theorem ae_funDimAdm_attentionMlp_skipless_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 0
        (inputsDefined (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 0) θ
      = funDim (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 0 θ := by
  rcases hσ with rfl | rfl
  · obtain ⟨ξ, -, hX⟩ := exists_ae_exists_batch_attention_tanh_skipless_rmsNorm_zero μ hd
      hdIn hdOut hk hrefl t₁ t₂ h12 hs
    filter_upwards [hX, ae_funDim_attention_tanh_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl
      t₁ t₂ h12 hs] with θ h1 h2
    obtain ⟨n, X, -, hdef, hr⟩ := h1 Set.univ Filter.univ_mem
    exact funDimAdm_eq_funDim_of_batch X (fun i j t => hdef i j t)
      (Nat.le_of_add_le_add_right (h2.trans hr.symm).le)
  · obtain ⟨ξ, -, hX⟩ := exists_ae_exists_batch_attention_gelu_skipless_rmsNorm_zero μ hd
      hdIn hdOut hk hrefl t₁ t₂ h12 hs
    filter_upwards [hX, ae_funDim_attention_gelu_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl
      t₁ t₂ h12 hs] with θ h1 h2
    obtain ⟨n, X, -, hdef, hr⟩ := h1 Set.univ Filter.univ_mem
    exact funDimAdm_eq_funDim_of_batch X (fun i j t => hdef i j t)
      (Nat.le_of_add_le_add_right (h2.trans hr.symm).le)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **No skips, SwiGLU or GeGLU blocks.** -/
theorem ae_funDimAdm_attentionGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 0
        (inputsDefined (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 0) θ
      = funDim (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 0 θ := by
  rcases hσ with rfl | rfl
  · obtain ⟨ξ, -, hX⟩ := exists_ae_exists_batch_attention_swiglu_skipless_rmsNorm_zero μ hd
      hdIn hdOut hk hrefl t₁ t₂ h12 hs
    filter_upwards [hX, ae_funDim_attention_swiglu_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl
      t₁ t₂ h12 hs] with θ h1 h2
    obtain ⟨n, X, -, hdef, hr⟩ := h1 Set.univ Filter.univ_mem
    exact funDimAdm_eq_funDim_of_batch X (fun i j t => hdef i j t)
      (Nat.le_of_add_le_add_right (h2.trans hr.symm).le)
  · obtain ⟨ξ, -, hX⟩ := exists_ae_exists_batch_attention_geglu_skipless_rmsNorm_zero μ hd
      hdIn hdOut hk hrefl t₁ t₂ h12 hs
    filter_upwards [hX, ae_funDim_attention_geglu_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl
      t₁ t₂ h12 hs] with θ h1 h2
    obtain ⟨n, X, -, hdef, hr⟩ := h1 Set.univ Filter.univ_mem
    exact funDimAdm_eq_funDim_of_batch X (fun i j t => hdef i j t)
      (Nat.le_of_add_le_add_right (h2.trans hr.symm).le)

end Skips
