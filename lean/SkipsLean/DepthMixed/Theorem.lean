import SkipsLean.DepthMixed.Rank
import SkipsLean.DepthMixed.AttentionBlockStep
import SkipsLean.DepthMixed.MlpTanhStep
import SkipsLean.DepthMixed.MlpGeluStep
import SkipsLean.DepthMixed.GatedStep
import SkipsLean.Dimension.UpperBoundTransformer
import SkipsLean.Residual.ExactGainTransformer

/-!
# Skipless transformers under pre-RMSNorm attain the bound at any depth

The equality in Theorem 5.2 of the dimension paper (Theorem 5 of the extended abstract) for networks
of attention blocks and MLP blocks in any number and any order, under pre-RMSNorm with `ε > 0`, where
the MLP blocks are all `tanh`, all GELU, all SwiGLU or all GeGLU blocks, or are absent. The attention
blocks have any number of heads, of width at most `d` and of total width at least `d`; every token
sees itself and some token sees another one (no mask, a causal mask, a sliding window). The
dimension is `P - (L + 1) d (d - 1) / 2 - 2 ∑ H d_h²`, minus the number of hidden units if the MLP
blocks are gated.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ}

/-- Every block is an attention block of total width at least `d`, without hidden units, or an MLP
block with at least `d` hidden units, without heads; the heads have width at most `d`. -/
structure AttentionOrMlp (d : Type*) [Fintype d] (H dh hid : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] : Prop where
  width_head : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d
  kind : ∀ ℓ,
    (IsEmpty (hid ℓ) ∧ Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ)) ∨
    (IsEmpty (H ℓ) ∧ Fintype.card d ≤ Fintype.card (hid ℓ))

omit [DecidableEq d] in
/-- Every block has total width at least `d`. -/
theorem AttentionOrMlp.width_total (hk : AttentionOrMlp d H dh hid) (ℓ : Fin L) :
    Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ) := by
  rcases hk.kind ℓ with h | h <;> omega

/-- A block of `Arch.attention ⊕ B` without hidden units is an attention block. -/
def isAttentionBlock_sum {χ : Matrix T d ℝ → Matrix T d ℝ} (B : Arch T d L) (ℓ : Fin L)
    (hr : IsEmpty (B.r ℓ)) (hw : IsEmpty (B.w ℓ)) :
    IsAttentionBlock ((Arch.attention sees χ H dh).sum B) ℓ sees (H ℓ) (dh ℓ) where
  er := Equiv.sumEmpty _ _
  ew := Equiv.sumEmpty _ _
  f_eq := by
    rintro M t (p | p)
    · rfl
    · exact isEmptyElim p

/-- A block of `Arch.attention ⊕ Arch.mlp` without heads is an MLP block. -/
def isMlpBlock_sum {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L)
    (hH : IsEmpty (H ℓ)) :
    IsMlpBlock (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) ℓ σ (hid ℓ) where
  er := Equiv.emptySum _ _
  ew := Equiv.emptySum _ _
  f_eq := by
    rintro M t (p | p)
    · exact isEmptyElim p.1
    · rfl

/-- A block of `Arch.attention ⊕ Arch.gated` without heads is a gated block. -/
def isGatedBlock_sum {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L)
    (hH : IsEmpty (H ℓ)) :
    IsGatedBlock (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) ℓ σ (hid ℓ) where
  er := Equiv.emptySum _ _
  ew := Equiv.emptySum _ _
  f_eq := by
    rintro M t (p | p)
    · exact isEmptyElim p.1
    · rfl

/-- **Attention blocks and `tanh` blocks in any order, under pre-RMSNorm:** at almost every
parameter `fd = P - (L + 1) d (d - 1) / 2 - 2 ∑ H d_h²`. -/
theorem ae_funDim_attention_tanh_skipless_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ) (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  -- the lower bound, from the steps of the blocks
  have h1 := ae_finrank_le_funDim_of_hasBlockStep hε
    (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) rfl hf hdIn hdOut
    (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)) (fun ℓ => by
      rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
      · exact hasBlockStep_attention hε rfl hf ℓ sees hrefl t₁ t₂ h12 hs (H ℓ) (dh ℓ)
          (isAttentionBlock_sum _ ℓ h0 h0) hd (hk.width_head ℓ) hW
      · have hz : 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) = 0 := by
          rw [Fintype.card_eq_zero (α := H ℓ), zero_mul, mul_zero]
        rw [hz]
        exact hasBlockStep_tanh hε rfl hf ℓ (hid ℓ) (isMlpBlock_sum ℓ h0) hd hW) μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionMlp_rmsNorm (sees := sees) (σ := Real.tanh) ε μ hdIn
    hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and GELU blocks in any order, under pre-RMSNorm:** at almost every parameter
`fd = P - (L + 1) d (d - 1) / 2 - 2 ∑ H d_h²`. -/
theorem ae_funDim_attention_gelu_skipless_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ) (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  -- the lower bound, from the steps of the blocks
  have h1 := ae_finrank_le_funDim_of_hasBlockStep hε
    (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) rfl hf hdIn hdOut
    (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)) (fun ℓ => by
      rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
      · exact hasBlockStep_attention hε rfl hf ℓ sees hrefl t₁ t₂ h12 hs (H ℓ) (dh ℓ)
          (isAttentionBlock_sum _ ℓ h0 h0) hd (hk.width_head ℓ) hW
      · have hz : 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) = 0 := by
          rw [Fintype.card_eq_zero (α := H ℓ), zero_mul, mul_zero]
        rw [hz]
        exact hasBlockStep_gelu hε rfl hf ℓ (hid ℓ) (isMlpBlock_sum ℓ h0) hd hW) μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionMlp_rmsNorm (sees := sees) (σ := gelu) ε μ hdIn
    hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and SwiGLU blocks in any order, under pre-RMSNorm:** at almost every
parameter `fd = P - (L + 1) d (d - 1) / 2 - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attention_swiglu_skipless_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ) (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  -- the lower bound, from the steps of the blocks
  have h1 := ae_finrank_le_funDim_of_hasBlockStep hε
    (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) rfl hf hdIn hdOut
    (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ))
    (fun ℓ => by
      rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
      · have hz : 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)
            = 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) := by
          rw [Fintype.card_eq_zero (α := hid ℓ), add_zero]
        rw [hz]
        exact hasBlockStep_attention hε rfl hf ℓ sees hrefl t₁ t₂ h12 hs (H ℓ) (dh ℓ)
          (isAttentionBlock_sum _ ℓ (isEmpty_sum.2 ⟨h0, h0⟩) h0) hd (hk.width_head ℓ) hW
      · have hz : 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)
            = Fintype.card (hid ℓ) := by
          rw [Fintype.card_eq_zero (α := H ℓ), zero_mul, mul_zero, zero_add]
        rw [hz]
        exact hasBlockStep_swiglu hε rfl hf ℓ (hid ℓ) (isGatedBlock_sum ℓ h0) hd hW) μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionGated_rmsNorm (sees := sees) (σ := silu) ε μ hdIn
    hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and GeGLU blocks in any order, under pre-RMSNorm:** at almost every
parameter `fd = P - (L + 1) d (d - 1) / 2 - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attention_geglu_skipless_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ) (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  -- the lower bound, from the steps of the blocks
  have h1 := ae_finrank_le_funDim_of_hasBlockStep hε
    (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) rfl hf hdIn hdOut
    (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ))
    (fun ℓ => by
      rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
      · have hz : 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)
            = 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) := by
          rw [Fintype.card_eq_zero (α := hid ℓ), add_zero]
        rw [hz]
        exact hasBlockStep_attention hε rfl hf ℓ sees hrefl t₁ t₂ h12 hs (H ℓ) (dh ℓ)
          (isAttentionBlock_sum _ ℓ (isEmpty_sum.2 ⟨h0, h0⟩) h0) hd (hk.width_head ℓ) hW
      · have hz : 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)
            = Fintype.card (hid ℓ) := by
          rw [Fintype.card_eq_zero (α := H ℓ), zero_mul, mul_zero, zero_add]
        rw [hz]
        exact hasBlockStep_geglu hε rfl hf ℓ (hid ℓ) (isGatedBlock_sum ℓ h0) hd hW) μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionGated_rmsNorm (sees := sees) (σ := gelu) ε μ hdIn
    hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **The gain of the skips is exact, attention blocks and `tanh` blocks under pre-RMSNorm:** at
almost every parameter the identity skips raise the functional dimension by exactly
`L d (d - 1) / 2`. -/
theorem ae_funDim_attention_tanh_residual_rmsNorm_eq_add (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 1 θ
      = funDim (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2) := by
  filter_upwards [ae_funDim_attention_tanh_skipless_rmsNorm hε μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionMlp_residual_rmsNorm_eq_add_of_skipless hε hasDerivAt_tanh analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
      μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs] with θ h1 h2
  exact h2 h1

/-- **The gain of the skips is exact, attention blocks and GELU blocks under pre-RMSNorm:** at
almost every parameter the identity skips raise the functional dimension by exactly
`L d (d - 1) / 2`. -/
theorem ae_funDim_attention_gelu_residual_rmsNorm_eq_add (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 1 θ
      = funDim (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2) := by
  filter_upwards [ae_funDim_attention_gelu_skipless_rmsNorm hε μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionMlp_residual_rmsNorm_eq_add_of_skipless hε hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
      μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs] with θ h1 h2
  exact h2 h1

/-- **The gain of the skips is exact, attention blocks and SwiGLU blocks under pre-RMSNorm:** at
almost every parameter the identity skips raise the functional dimension by exactly
`L d (d - 1) / 2`. -/
theorem ae_funDim_attention_swiglu_residual_rmsNorm_eq_add (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 1 θ
      = funDim (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2) := by
  filter_upwards [ae_funDim_attention_swiglu_skipless_rmsNorm hε μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionGated_residual_rmsNorm_eq_add_of_skipless hε hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
      μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs] with θ h1 h2
  exact h2 h1

/-- **The gain of the skips is exact, attention blocks and GeGLU blocks under pre-RMSNorm:** at
almost every parameter the identity skips raise the functional dimension by exactly
`L d (d - 1) / 2`. -/
theorem ae_funDim_attention_geglu_residual_rmsNorm_eq_add (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 1 θ
      = funDim (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2) := by
  filter_upwards [ae_funDim_attention_geglu_skipless_rmsNorm hε μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionGated_residual_rmsNorm_eq_add_of_skipless hε hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
      μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs] with θ h1 h2
  exact h2 h1

end Skips
