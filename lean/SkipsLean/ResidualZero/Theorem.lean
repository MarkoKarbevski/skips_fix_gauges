import SkipsLean.ResidualZero.Rank
import SkipsLean.ResidualZero.Blocks

/-!
# Residual transformers under pre-RMSNorm with `ε = 0` attain the bound, and the gain is exact

Residual networks of attention blocks with a fixed position kernel and a fixed position bias on the
scores (`Network/AttentionPos.lean`) and MLP blocks (all `tanh`, all GELU, all SwiGLU or all GeGLU),
in any number, with heads of width at most `d` and MLP blocks of any width, under pre-RMSNorm with
`ε = 0`: the functional dimension is
`P - (d (d - 1) / 2 + 1) - ∑ H (c + d_h²)`, minus the number of hidden units if the MLP blocks are
gated. The skipless network has `P - (L + 1) (d (d - 1) / 2 + 1)` minus the same symmetries
(`PositionDepth/Theorem.lean`), so the identity skips raise the functional dimension by exactly
`L (d (d - 1) / 2 + 1)`.

For the residual value one token `t` sees itself and two other tokens as in `KernelAt`, and the
heads have width at most `d`. For the gain every token sees itself and every block is an attention
block of total width at least `d` or an MLP block with at least `d` hidden units (`AttentionOrMlp`),
as the skipless value asks. `AtLeast.lean` has the gain of at least this number when only the token
`t` sees itself. `Rotary.lean`, `Bias.lean` and `Attention.lean` have the statements for rotary
embeddings, for a position bias alone and for plain attention, `Mlp.lean` those without attention.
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

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analyticOnNhd_mlp_rzt (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analyticOnNhd_gated_rzt (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)

/-- **Residual networks of attention blocks with a position kernel and a position bias and `tanh`
blocks or GELU blocks attain the bound under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - ∑ H (c + d_h²)`, `c` the dimension of the matrices that commute with
`R`. A block may have heads and hidden units in parallel, or either alone. -/
theorem ae_funDim_attentionPosMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
            (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one choice of weights at which only the symmetries inside the blocks are left
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_attentionPosMlp_le (dIn := dIn) (dOut := dOut) (hid := hid)
    (b := b) hσ hd hdh htt hK (rmsNorm 0)
  exact ae_funDim_eq_of_sphereDirs rfl (fun ℓ => analyticOnNhd_mlp_rzt hσ _ ℓ) hd hdIn hdOut θ₀ _
    h₀ μ
    (ae_funDim_add_le_residual_attentionPosMlp_rmsNorm_zero (sees := sees) (σ := σ) K b R hK.comm
      μ hdIn hdh)

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionPosMlp_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionPosMlp_residual_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) X θ ∧
      jacobianRank (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
            + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn
              dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one choice of weights at which only the symmetries inside the blocks are left
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_attentionPosMlp_le (dIn := dIn) (dOut := dOut) (hid := hid)
    (b := b) hσ hd hdh htt hK (rmsNorm 0)
  exact exists_batch_ae_eq_of_sphereDirs rfl (fun ℓ => analyticOnNhd_mlp_rzt hσ _ ℓ) hd hdIn hdOut
    θ₀ _ h₀ μ
    (ae_funDim_add_le_residual_attentionPosMlp_rmsNorm_zero (sees := sees) (σ := σ) K b R hK.comm
      μ hdIn hdh)

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks with a
position kernel and a position bias and `tanh` blocks or GELU blocks, in any order:** at almost
every parameter the identity skips raise the functional dimension by exactly
`L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionPosMlp_residual_rmsNorm_zero_eq_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ
      = funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  filter_upwards [ae_funDim_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hk.width_head
      (hrefl t) hK,
    ae_funDim_attentionPosMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl hK]
    with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = g at h0 h1 ⊢
  omega

/-- **Residual networks of attention blocks with a position kernel and a position bias and SwiGLU
blocks or GeGLU blocks attain the bound under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (d (d - 1) / 2 + 1) - ∑ H (c + d_h²) - ∑ d_hidden`, `c` the dimension of the matrices that
commute with `R`. A block may have heads and hidden units in parallel, or either alone. -/
theorem ae_funDim_attentionPosGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ
        + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (∑ ℓ,
            Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) + ∑
            ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
            (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn
            dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one choice of weights at which only the symmetries inside the blocks are left
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_attentionPosGated_le (dIn := dIn) (dOut := dOut) (hid := hid)
    (b := b) hσ hd hdh htt hK (rmsNorm 0)
  exact ae_funDim_eq_of_sphereDirs rfl (fun ℓ => analyticOnNhd_gated_rzt hσ _ ℓ) hd hdIn hdOut θ₀ _
    h₀ μ
    (ae_funDim_add_le_residual_attentionPosGated_rmsNorm_zero (sees := sees) (σ := σ) K b R hK.comm
      μ hdIn hdh)

/-- **The same on one batch of inputs at which the network is defined:** there is a finite batch `X`
of inputs without a zero row such that at almost every parameter no hidden state of the residual
network at an input of `X` has a zero row, and the rank of the Jacobian on `X` is the value of
`ae_funDim_attentionPosGated_residual_rmsNorm_zero`. -/
theorem exists_batch_ae_attentionPosGated_residual_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ,
      NonzeroOn (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) X θ ∧
      jacobianRank (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 X θ
          + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (∑ ℓ,
              Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn
              dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one choice of weights at which only the symmetries inside the blocks are left
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_attentionPosGated_le (dIn := dIn) (dOut := dOut) (hid := hid)
    (b := b) hσ hd hdh htt hK (rmsNorm 0)
  exact exists_batch_ae_eq_of_sphereDirs rfl (fun ℓ => analyticOnNhd_gated_rzt hσ _ ℓ) hd hdIn hdOut
    θ₀ _ h₀ μ
    (ae_funDim_add_le_residual_attentionPosGated_rmsNorm_zero (sees := sees) (σ := σ) K b R hK.comm
      μ hdIn hdh)

/-- **The gain of the skips is exact under pre-RMSNorm with `ε = 0`, attention blocks with a
position kernel and a position bias and SwiGLU blocks or GeGLU blocks, in any order:** at almost
every parameter the identity skips raise the functional dimension by exactly
`L (d (d - 1) / 2 + 1)`. -/
theorem ae_funDim_attentionPosGated_residual_rmsNorm_zero_eq_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ
      = funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
          + L * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  filter_upwards [ae_funDim_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hk.width_head
      (hrefl t) hK,
    ae_funDim_attentionPosGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl hK]
    with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = g at h0 h1 ⊢
  omega

end Skips
