import SkipsLean.Residual.AttentionAlibi
import SkipsLean.Residual.DepthTransformerPos
import SkipsLean.Residual.DepthTransformerPosRMS
import SkipsLean.Residual.DepthTransformerPosGated
import SkipsLean.Residual.DepthTransformerPosGatedRMS

/-!
# Transformers with linear biases (ALiBi): the named cases with GELU and SwiGLU blocks

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 2: "ALiBi (Press et al., 2022) is the case of a causal mask and
`b_i(t, s) = −μ_i (t − s)` with a slope `μ_i` per head, fixed before training." Theorem 3: "Let
every head have a fixed bias `b_i(t, s)` on its scores, as in ALiBi. Then Theorem B.1 for
attention blocks, Lemma A.27 and Theorem 4.7 hold as stated, with `2 d_h²` layer symmetries per
head, on sequences of at least two tokens."

The statements for attention blocks with any kernel and any bias together with MLP blocks and
with gated blocks are in `Residual/DepthTransformerPos.lean`, `…PosRMS.lean`, `…PosGated.lean`
and `…PosGatedRMS.lean`. Here they are stated for ALiBi itself (`Residual/AttentionAlibi.lean`:
sequences of `n + 2` tokens, the causal mask, the bias `alibiBias slope`, no kernel), for
attention blocks in any order with GELU blocks (`Arch.attentionPosMlp`) and with SwiGLU blocks
(`Arch.attentionPosGated`), `P` the number of parameters:

* `ae_funDim_attentionAlibi_gelu_residual`: `fd = P − d² − 2 ∑_ℓ H_ℓ d_{h,ℓ}²`, and
  `…_residual_ge_add`: the skips raise the functional dimension by at least `L d²`;
* `ae_funDim_attentionAlibi_gelu_residual_rmsNorm`: `fd = P − d(d−1)/2 − 2 ∑_ℓ H_ℓ d_{h,ℓ}²`
  under pre-RMSNorm with `ε > 0`, and `…_rmsNorm_ge_add`: at least `L d(d−1)/2`;
* `ae_funDim_attentionAlibi_swiglu_residual`, `…_ge_add`, `…_rmsNorm`, `…_rmsNorm_ge_add`: the
  same with SwiGLU blocks, where the count has `∑_ℓ d_hidden,ℓ` more (the rescalings of the
  values of gated units).
-/

namespace Skips

open MeasureTheory

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {ε : ℝ}

/-- Every matrix commutes with `1`: the commutant of `1` has dimension `d_h²`. -/
private theorem finrank_commutant_one_tfa (p : Type) [Fintype p] [DecidableEq p] :
    Module.finrank ℝ (commutant (1 : Matrix p p ℝ)) = Fintype.card p ^ 2 := by
  have htop : commutant (1 : Matrix p p ℝ) = ⊤ :=
    eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-- `∑_ℓ a_ℓ (c_ℓ² + c_ℓ²) = 2 ∑_ℓ a_ℓ c_ℓ²`. -/
private theorem sum_two_tfa (a c : Fin L → ℕ) :
    ∑ ℓ, a ℓ * (c ℓ ^ 2 + c ℓ ^ 2) = 2 * ∑ ℓ, a ℓ * c ℓ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-! ### ALiBi with GELU blocks -/

/-- **Theorem 3 of the note for ALiBi with GELU blocks, without normalization:** attention blocks
with the bias of ALiBi in any order with GELU blocks; at almost every parameter `fd + (d² + 2 ∑_ℓ
H_ℓ d_{h,ℓ}²) = P`. -/
theorem ae_funDim_attentionAlibi_gelu_residual (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) gelu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp (fun t s : Fin (n + 2) => s ≤ t)
          gelu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ
        + (Fintype.card d ^ 2
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) gelu id H dh hid (fun _ _ _ => 1) (alibiBias slope))
          dIn dOut) := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  have h := ae_funDim_attentionPos_gelu_residual
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope) μ
    hd hdIn hdOut hdh hdh0
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm
  filter_upwards [h] with θ hθ
  simp only [finrank_commutant_one_tfa] at hθ
  rw [sum_two_tfa] at hθ
  exact hθ

/-- **Theorem 3 of the note for ALiBi with GELU blocks, without normalization, the gain:** if
moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every parameter the skips
raise the functional dimension by at least `L d²`. -/
theorem ae_funDim_attentionAlibi_gelu_residual_ge_add (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) gelu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp (fun t s : Fin (n + 2) => s ≤ t)
          gelu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) 0 θ
        + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPosMlp (fun t s : Fin (n + 2) => s ≤ t)
          gelu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  exact ae_funDim_attentionPosMlp_residual_ge_add
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _) μ
    hd hdIn hdOut hdh hdh0 hW
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm

/-- **Theorem 3 of the note for ALiBi with GELU blocks, under pre-RMSNorm with `ε > 0`:** attention
blocks with the bias of ALiBi in any order with GELU blocks; at almost every parameter `fd +
(d(d−1)/2 + 2 ∑_ℓ H_ℓ d_{h,ℓ}²) = P`. -/
theorem ae_funDim_attentionAlibi_gelu_residual_rmsNorm (hε : 0 < ε) (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) gelu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp (fun t s : Fin (n + 2) => s ≤ t)
          gelu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) gelu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope))
          dIn dOut) := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  have h := ae_funDim_attentionPos_gelu_residual_rmsNorm
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope) hε μ
    hd hdIn hdOut hdh hdh0
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm
  filter_upwards [h] with θ hθ
  simp only [finrank_commutant_one_tfa] at hθ
  rw [sum_two_tfa] at hθ
  exact hθ

/-- **Theorem 3 of the note for ALiBi with GELU blocks, under pre-RMSNorm with `ε > 0`, the gain:**
if moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every parameter the skips
raise the functional dimension by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionAlibi_gelu_residual_rmsNorm_ge_add (hε : 0 < ε) (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) gelu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp (fun t s : Fin (n + 2) => s ≤ t)
          gelu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPosMlp (fun t s : Fin (n + 2) => s ≤ t)
          gelu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  exact ae_funDim_attentionPosMlp_residual_rmsNorm_ge_add
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope) hε
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _) μ
    hd hdIn hdOut hdh hdh0 hW
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm

/-! ### ALiBi with SwiGLU blocks -/

/-- **Theorem 3 of the note for ALiBi with SwiGLU blocks, without normalization:** attention blocks
with the bias of ALiBi in any order with SwiGLU blocks; at almost every parameter `fd + (d² + 2 ∑_ℓ
H_ℓ d_{h,ℓ}² + ∑_ℓ d_hidden,ℓ) = P`. -/
theorem ae_funDim_attentionAlibi_swiglu_residual (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) silu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated (fun t s : Fin (n + 2) => s ≤ t)
          silu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ
        + (Fintype.card d ^ 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionPosGated (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) silu id H dh hid (fun _ _ _ => 1) (alibiBias slope))
          dIn dOut) := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  have h := ae_funDim_attentionPos_swiglu_residual
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope) μ
    hd hdIn hdOut hdh hdh0
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm
  filter_upwards [h] with θ hθ
  simp only [finrank_commutant_one_tfa] at hθ
  rw [sum_two_tfa] at hθ
  exact hθ

/-- **Theorem 3 of the note for ALiBi with SwiGLU blocks, without normalization, the gain:** if
moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every parameter the skips
raise the functional dimension by at least `L d²`. -/
theorem ae_funDim_attentionAlibi_swiglu_residual_ge_add (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) silu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated (fun t s : Fin (n + 2) => s ≤ t)
          silu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) 0 θ
        + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPosGated (fun t s : Fin (n + 2) => s ≤ t)
          silu id H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  exact ae_funDim_attentionPosGated_residual_ge_add
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope)
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ
    hd hdIn hdOut hdh hdh0 hW
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm

/-- **Theorem 3 of the note for ALiBi with SwiGLU blocks, under pre-RMSNorm with `ε > 0`:**
attention blocks with the bias of ALiBi in any order with SwiGLU blocks; at almost every parameter
`fd + (d(d−1)/2 + 2 ∑_ℓ H_ℓ d_{h,ℓ}² + ∑_ℓ d_hidden,ℓ) = P`. -/
theorem ae_funDim_attentionAlibi_swiglu_residual_rmsNorm (hε : 0 < ε) (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) silu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated (fun t s : Fin (n + 2) => s ≤ t)
          silu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionPosGated (T := Fin (n + 2)) (d := d)
          (fun t s => s ≤ t) silu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope))
          dIn dOut) := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  have h := ae_funDim_attentionPos_swiglu_residual_rmsNorm
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope) hε μ
    hd hdIn hdOut hdh hdh0
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm
  filter_upwards [h] with θ hθ
  simp only [finrank_commutant_one_tfa] at hθ
  rw [sum_two_tfa] at hθ
  exact hθ

/-- **Theorem 3 of the note for ALiBi with SwiGLU blocks, under pre-RMSNorm with `ε > 0`, the
gain:** if moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every parameter
the skips raise the functional dimension by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionAlibi_swiglu_residual_rmsNorm_ge_add (hε : 0 < ε) (slope : ∀ ℓ, H ℓ → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 2)) (d := d)
      (fun t s => s ≤ t) silu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated (fun t s : Fin (n + 2) => s ≤ t)
          silu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPosGated (fun t s : Fin (n + 2) => s ≤ t)
          silu (rmsNorm ε) H dh hid (fun _ _ _ => 1) (alibiBias slope)) 1 θ := by
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s' : Fin (n + 2), s' ≤ t' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  exact ae_funDim_attentionPosGated_residual_rmsNorm_ge_add
    (sees := fun t s : Fin (n + 2) => s ≤ t) (fun _ _ _ => 1) (alibiBias slope) hε
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ
    hd hdIn hdOut hdh hdh0 hW
    1 0 0 Fin.zero_ne_one Fin.zero_ne_one (le_refl _) (Fin.zero_le _) (Fin.zero_le _)
    (fun _ => 1) (fun _ => by simp) (fun _ => rfl) (fun _ => (Matrix.mul_one 1).symm) hcomm

end Skips
