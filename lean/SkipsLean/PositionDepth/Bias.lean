import SkipsLean.PositionDepth.Theorem

/-!
# Skipless transformers with a position bias attain the bound

The theorems of `PositionDepth/Theorem.lean` for a fixed bias `b_i(t, s)` on the scores and no
kernel, as in ALiBi (Press et al., 2022): every token sees itself and some token sees another one. A
head has `2 d_h²` dimensions of symmetries, as without the bias.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {b : ∀ ℓ, H ℓ → T → T → ℝ}

omit [Fintype T] [DecidableRel sees] in
/-- **The kernel `1` satisfies the conditions,** at a token `t₂` that sees another token `t₁`. -/
theorem kernelAt_one {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    KernelAt (dh := dh) sees (fun _ _ _ => 1) (fun _ => 1) t₂ t₁ t₁ where
  ne₁ := h12
  ne₂ := h12
  sees₁ := hs
  sees₂ := hs
  isUnit := fun _ => by simp
  eq₁ := fun _ => rfl
  eq₂ := fun _ => (Matrix.mul_one 1).symm
  ne_zero := fun _ _ _ _ _ => one_ne_zero
  comm := fun _ Γ hΓ _ _ _ => hΓ

/-- Every matrix commutes with `1`: the commutant of `1` has dimension `d_h²`. -/
private theorem finrank_commutant_one_bias (p : Type) [Fintype p] [DecidableEq p] :
    Module.finrank ℝ (commutant (1 : Matrix p p ℝ)) = Fintype.card p ^ 2 := by
  have htop : commutant (1 : Matrix p p ℝ) = ⊤ :=
    eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-- `∑_ℓ a_ℓ (c_ℓ² + c_ℓ²) = 2 ∑_ℓ a_ℓ c_ℓ²`. -/
private theorem sum_two_bias (a c : Fin L → ℕ) :
    ∑ ℓ, a ℓ * (c ℓ ^ 2 + c ℓ ^ 2) = 2 * ∑ ℓ, a ℓ * c ℓ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-! ### Without normalization -/

/-- **Attention blocks with a position bias, in any order with `tanh` blocks or GELU blocks,
without normalization:** at almost every parameter
`fd = P - (L + 1) d² - 2 ∑ H d_h²`. -/
theorem ae_funDim_attentionBiasMlp_skipless (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid (fun _ _ _ => 1) b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn dOut)
            := by
  filter_upwards [ae_funDim_attentionPosMlp_skipless hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)] with θ h
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-- **Attention blocks with a position bias, in any order with SwiGLU blocks or GeGLU blocks,
without normalization:** at almost every parameter
`fd = P - (L + 1) d² - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attentionBiasGated_skipless (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid (fun _ _ _ => 1) b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn
            dOut) := by
  filter_upwards [ae_funDim_attentionPosGated_skipless hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)] with θ h
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-! ### Under pre-RMSNorm with `ε > 0` -/

/-- **Attention blocks with a position bias, in any order with `tanh` blocks or GELU blocks,
under pre-RMSNorm with `ε > 0`:** at almost every parameter
`fd = P - (L + 1) d (d - 1) / 2 - 2 ∑ H d_h²`. -/
theorem ae_funDim_attentionBiasMlp_skipless_rmsNorm (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b)
            dIn dOut) := by
  filter_upwards [ae_funDim_attentionPosMlp_skipless_rmsNorm hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)] with θ h
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-- **Attention blocks with a position bias, in any order with SwiGLU blocks or GeGLU blocks,
under pre-RMSNorm with `ε > 0`:** at almost every parameter
`fd = P - (L + 1) d (d - 1) / 2 - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attentionBiasGated_skipless_rmsNorm (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b)
            dIn dOut) := by
  filter_upwards [ae_funDim_attentionPosGated_skipless_rmsNorm hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)] with θ h
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-! ### Under pre-RMSNorm with `ε = 0` -/

/-- **Attention blocks with a position bias, in any order with `tanh` blocks or GELU blocks,
under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - 2 ∑ H d_h²`. -/
theorem ae_funDim_attentionBiasMlp_skipless_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
            dIn dOut) := by
  filter_upwards [ae_funDim_attentionPosMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)] with θ h
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-- **Attention blocks with a position bias, in any order with SwiGLU blocks or GeGLU blocks,
under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attentionBiasGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
            dIn dOut) := by
  filter_upwards [ae_funDim_attentionPosGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)] with θ h
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-! ### For `ε = 0`, on inputs at which the network is defined -/

/-- **The same in the paper's own sense, for `ε = 0`:** there is a row `ξ ≠ 0` such that for almost
every parameter there are finite batches, arbitrarily close to the input with all tokens `ξ`, on
whose inputs no hidden state has a zero row and on which the rank of the Jacobian is the value of
`ae_funDim_attentionBiasMlp_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attentionBiasMlp_skipless_rmsNorm_zero
  (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 θ
          (X i) j t ≠ 0) ∧
        jacobianRank (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
          = Module.finrank ℝ (Params
            (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
              dIn dOut) := by
  have h := exists_ae_exists_batch_attentionPosMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs)
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-- **The same in the paper's own sense, for `ε = 0`:** there is a row `ξ ≠ 0` such that for almost
every parameter there are finite batches, arbitrarily close to the input with all tokens `ξ`, on
whose inputs no hidden state has a zero row and on which the rank of the Jacobian is the value of
`ae_funDim_attentionBiasGated_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attentionBiasGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0
          θ (X i) j t ≠ 0) ∧
        jacobianRank (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
              + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
            (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1)
              b) dIn dOut) := by
  have h := exists_ae_exists_batch_attentionPosGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk
    hrefl
    (kernelAt_one h12 hs)
  simp only [finrank_commutant_one_bias] at h
  rw [sum_two_bias] at h
  exact h

/-! ### The gain of the skips -/

/-- **The gain of the skips is exact, attention blocks with a position bias and `tanh` blocks or
GELU blocks, without normalization:** at almost every parameter the identity skips raise the
functional dimension by exactly `L d²`. The width of the heads is asked to be positive in every
block, also where there are no heads. -/
theorem ae_funDim_attentionBiasMlp_residual_eq_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid (fun _ _ _ => 1) b) 1 θ
      = funDim (Arch.attentionPosMlp sees σ id H dh hid (fun _ _ _ => 1) b) 0 θ + L * Fintype.card
        d ^ 2 :=
  ae_funDim_attentionPosMlp_residual_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs) hdh0

/-- **The gain of the skips is exact, attention blocks with a position bias and SwiGLU blocks or
GeGLU blocks, without normalization:** at almost every parameter the identity skips raise the
functional dimension by exactly `L d²`. The width of the heads is asked to be positive in every
block, also where there are no heads. -/
theorem ae_funDim_attentionBiasGated_residual_eq_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid (fun _ _ _ => 1) b) 1 θ
      = funDim (Arch.attentionPosGated sees σ id H dh hid (fun _ _ _ => 1) b) 0 θ + L *
        Fintype.card d ^ 2 :=
  ae_funDim_attentionPosGated_residual_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs) hdh0

/-- **The gain of the skips is exact, attention blocks with a position bias and `tanh` blocks or
GELU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter the identity skips raise
the functional dimension by exactly `L d (d - 1) / 2`. The width of the heads is asked to be
positive in every block, also where there are no heads. -/
theorem ae_funDim_attentionBiasMlp_residual_rmsNorm_eq_add (hε : 0 < ε)
  (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 1 θ
      = funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 0 θ + L *
        (Fintype.card d * (Fintype.card d - 1) / 2) :=
  ae_funDim_attentionPosMlp_residual_rmsNorm_eq_add hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs) hdh0

/-- **The gain of the skips is exact, attention blocks with a position bias and SwiGLU blocks or
GeGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter the identity skips raise
the functional dimension by exactly `L d (d - 1) / 2`. The width of the heads is asked to be
positive in every block, also where there are no heads. -/
theorem ae_funDim_attentionBiasGated_residual_rmsNorm_eq_add (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 1 θ
      = funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 0 θ + L *
        (Fintype.card d * (Fintype.card d - 1) / 2) :=
  ae_funDim_attentionPosGated_residual_rmsNorm_eq_add hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_one h12 hs) hdh0

end Skips
