import SkipsLean.PositionDepth.Theorem
import SkipsLean.Symmetry.RotaryCommutant

/-!
# Skipless transformers with rotary embeddings attain the bound

The theorems of `PositionDepth/Theorem.lean` for rotary embeddings (Su et al., 2021) with the
standard angles: heads of width `d_h = 2 m`, the queries and the keys of the token at position `p`
rotated by `p` times the angles `10000^{-2j/d_h}`. Every token sees itself, and some token `t` sees
the tokens one and two positions before it (so there are at least three tokens). A head has
`d_h + d_h²` dimensions of symmetries. The scores can also have any fixed bias `b`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H hid : Fin L → Type} {m : Fin L → ℕ} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {pos : T → ℕ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

/-- A network of attention blocks with rotary embeddings (heads of width `d_h = 2 m_ℓ`, the standard
angles `10000^{-2j/d_h}`, the positions `pos`) and a fixed bias `b` on the scores (`b = 0`: rotary
embeddings alone), and MLP blocks with the activation `σ`, in any order. -/
noncomputable abbrev Arch.attentionRotaryMlp (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H : Fin L → Type) (m : Fin L → ℕ) (hid : Fin L → Type)
    [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)] (pos : T → ℕ) (b : ∀ ℓ, H ℓ → T → T → ℝ) :
    Arch T d L :=
  Arch.attentionPosMlp sees σ χ H (fun ℓ => Fin (m ℓ) × Fin 2) hid
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos) b

/-- The same with gated blocks with the gate activation `σ`. -/
noncomputable abbrev Arch.attentionRotaryGated (sees : T → T → Prop) [DecidableRel sees]
    (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ) (H : Fin L → Type) (m : Fin L → ℕ)
    (hid : Fin L → Type) [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)] (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) : Arch T d L :=
  Arch.attentionPosGated sees σ χ H (fun ℓ => Fin (m ℓ) × Fin 2) hid
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos) b

omit [Fintype T] [DecidableRel sees] in
/-- **Rotary embeddings satisfy the conditions on the kernel** at a token `t` and the tokens one and
two positions before it, if `t` sees them; `R ℓ` is the rotation by the angles of block `ℓ`. -/
theorem kernelAt_rotary (m : Fin L → ℕ) {pos : T → ℕ} {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1)
    (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    KernelAt (dh := fun ℓ => Fin (m ℓ) × Fin 2) sees
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos)
      (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) t s₁ s₂ := by
  -- the rotations are orthogonal, hence invertible
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hpow : ∀ ℓ (k : ℕ), IsUnit (rotaryPow (standardAngle (m ℓ)) 1 ^ k) := fun ℓ k =>
    ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (hR ℓ))).pow k
  refine ⟨fun h => ?_, fun h => ?_, ht1, ht2,
    fun ℓ => Matrix.isUnit_det_of_right_inverse (hR ℓ),
    fun ℓ => (rotKernel_eq_pow _ (hR ℓ) pos t s₁ 1 h1).trans (pow_one _),
    fun ℓ => (rotKernel_eq_pow _ (hR ℓ) pos t s₂ 2 h2).trans (pow_two _),
    fun ℓ hne t' s' _ h0 => ?_,
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ pos t' s'⟩
  · rw [h] at h1; omega
  · rw [h] at h2; omega
  · -- the kernel is a product of invertible matrices
    have h3 : IsUnit (rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos t' s') :=
      (hpow ℓ (pos t')).mul ((Matrix.isUnit_transpose _).2 (hpow ℓ (pos s')))
    rw [h0] at h3
    exact not_isUnit_zero h3

/-- `d_h = |Fin m × Fin 2| = 2 m`. -/
private theorem card_width_rot (k : ℕ) : Fintype.card (Fin k × Fin 2) = 2 * k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-! ### Without normalization -/

/-- **Attention blocks with rotary embeddings, in any order with `tanh` blocks or GELU blocks,
without normalization:** at almost every parameter
`fd = P - (L + 1) d² - ∑ H (d_h + d_h²)`. -/
theorem ae_funDim_attentionRotaryMlp_skipless (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ id H m hid pos b) dIn
      dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ id H m hid pos b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryMlp (T := T) (d := d) sees σ id H m hid pos b) dIn dOut) := by
  filter_upwards [ae_funDim_attentionPosMlp_skipless hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)] with θ h
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-- **Attention blocks with rotary embeddings, in any order with SwiGLU blocks or GeGLU blocks,
without normalization:** at almost every parameter
`fd = P - (L + 1) d² - ∑ H (d_h + d_h²) - ∑ d_hidden`. -/
theorem ae_funDim_attentionRotaryGated_skipless (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ id H m hid pos b) dIn
      dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ id H m hid pos b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryGated (T := T) (d := d) sees σ id H m hid pos b) dIn dOut) := by
  filter_upwards [ae_funDim_attentionPosGated_skipless hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)] with θ h
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-! ### Under pre-RMSNorm with `ε > 0` -/

/-- **Attention blocks with rotary embeddings, in any order with `tanh` blocks or GELU blocks,
under pre-RMSNorm with `ε > 0`:** at almost every parameter
`fd = P - (L + 1) d (d - 1) / 2 - ∑ H (d_h + d_h²)`. -/
theorem ae_funDim_attentionRotaryMlp_skipless_rmsNorm (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm ε) H m hid pos
      b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut) :=
            by
  filter_upwards [ae_funDim_attentionPosMlp_skipless_rmsNorm hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)] with θ h
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-- **Attention blocks with rotary embeddings, in any order with SwiGLU blocks or GeGLU blocks,
under pre-RMSNorm with `ε > 0`:** at almost every parameter
`fd = P - (L + 1) d (d - 1) / 2 - ∑ H (d_h + d_h²) - ∑ d_hidden`. -/
theorem ae_funDim_attentionRotaryGated_skipless_rmsNorm (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm ε) H m hid
      pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut)
            := by
  filter_upwards [ae_funDim_attentionPosGated_skipless_rmsNorm hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)] with θ h
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-! ### Under pre-RMSNorm with `ε = 0` -/

/-- **Attention blocks with rotary embeddings, in any order with `tanh` blocks or GELU blocks,
under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - ∑ H (d_h + d_h²)`. -/
theorem ae_funDim_attentionRotaryMlp_skipless_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos
      b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut) :=
            by
  filter_upwards [ae_funDim_attentionPosMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)] with θ h
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-- **Attention blocks with rotary embeddings, in any order with SwiGLU blocks or GeGLU blocks,
under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - ∑ H (d_h + d_h²) - ∑ d_hidden`. -/
theorem ae_funDim_attentionRotaryGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid
      pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut)
            := by
  filter_upwards [ae_funDim_attentionPosGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)] with θ h
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-! ### For `ε = 0`, on inputs at which the network is defined -/

/-- **The same in the paper's own sense, for `ε = 0`:** there is a row `ξ ≠ 0` such that for almost
every parameter there are finite batches, arbitrarily close to the input with all tokens `ξ`, on
whose inputs no hidden state has a zero row and on which the rank of the Jacobian is the value of
`ae_funDim_attentionRotaryMlp_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attentionRotaryMlp_skipless_rmsNorm_zero
  (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos
      b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 0 θ (X i) j t ≠
          0) ∧
        jacobianRank (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
          = Module.finrank ℝ (Params
            (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut)
              := by
  have h := exists_ae_exists_batch_attentionPosMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-- **The same in the paper's own sense, for `ε = 0`:** there is a row `ξ ≠ 0` such that for almost
every parameter there are finite batches, arbitrarily close to the input with all tokens `ξ`, on
whose inputs no hidden state has a zero row and on which the rank of the Jacobian is the value of
`ae_funDim_attentionRotaryGated_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attentionRotaryGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid
      pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 0 θ (X i) j t
          ≠ 0) ∧
        jacobianRank (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
            (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn
              dOut) := by
  have h := exists_ae_exists_batch_attentionPosGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk
    hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2)
  simp only [finrank_commutant_rotaryPow_standard, card_width_rot] at h
  exact h

/-! ### The gain of the skips -/

/-- **The gain of the skips is exact, attention blocks with rotary embeddings and `tanh` blocks or
GELU blocks, without normalization:** at almost every parameter the identity skips raise the
functional dimension by exactly `L d²`. The width of the heads is asked to be positive in every
block, also where there are no heads. -/
theorem ae_funDim_attentionRotaryMlp_residual_eq_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ id H m hid pos b) dIn
      dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ id H m hid pos b) 1 θ
      = funDim (Arch.attentionRotaryMlp sees σ id H m hid pos b) 0 θ + L * Fintype.card d ^ 2 :=
  ae_funDim_attentionPosMlp_residual_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2) (fun ℓ => by rw [card_width_rot]; have := hm ℓ; omega)

/-- **The gain of the skips is exact, attention blocks with rotary embeddings and SwiGLU blocks or
GeGLU blocks, without normalization:** at almost every parameter the identity skips raise the
functional dimension by exactly `L d²`. The width of the heads is asked to be positive in every
block, also where there are no heads. -/
theorem ae_funDim_attentionRotaryGated_residual_eq_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ id H m hid pos b) dIn
      dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ id H m hid pos b) 1 θ
      = funDim (Arch.attentionRotaryGated sees σ id H m hid pos b) 0 θ + L * Fintype.card d ^ 2 :=
  ae_funDim_attentionPosGated_residual_eq_add hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2) (fun ℓ => by rw [card_width_rot]; have := hm ℓ; omega)

/-- **The gain of the skips is exact, attention blocks with rotary embeddings and `tanh` blocks or
GELU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter the identity skips raise
the functional dimension by exactly `L d (d - 1) / 2`. The width of the heads is asked to be
positive in every block, also where there are no heads. -/
theorem ae_funDim_attentionRotaryMlp_residual_rmsNorm_eq_add (hε : 0 < ε)
  (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm ε) H m hid pos
      b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 1 θ
      = funDim (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 0 θ + L *
        (Fintype.card d * (Fintype.card d - 1) / 2) :=
  ae_funDim_attentionPosMlp_residual_rmsNorm_eq_add hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2) (fun ℓ => by rw [card_width_rot]; have := hm ℓ; omega)

/-- **The gain of the skips is exact, attention blocks with rotary embeddings and SwiGLU blocks or
GeGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter the identity skips raise
the functional dimension by exactly `L d (d - 1) / 2`. The width of the heads is asked to be
positive in every block, also where there are no heads. -/
theorem ae_funDim_attentionRotaryGated_residual_rmsNorm_eq_add (hε : 0 < ε)
  (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm ε) H m hid
      pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2)
    (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 1 θ
      = funDim (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 0 θ + L *
        (Fintype.card d * (Fintype.card d - 1) / 2) :=
  ae_funDim_attentionPosGated_residual_rmsNorm_eq_add hε hσ μ hd hdIn hdOut hk hrefl
    (kernelAt_rotary m h1 h2 ht1 ht2) (fun ℓ => by rw [card_width_rot]; have := hm ℓ; omega)

end Skips
