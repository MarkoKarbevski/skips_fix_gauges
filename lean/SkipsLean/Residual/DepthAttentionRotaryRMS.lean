import SkipsLean.Residual.DepthAttentionPosRMSDim
import SkipsLean.Symmetry.RotaryCommutant

/-!
# Residual networks of attention blocks with rotary embeddings under pre-RMSNorm

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026).

Theorem 2, residual networks of attention blocks under pre-RMSNorm with `ε > 0`: "for almost all
weights the residual network has functional dimension […] `P − d_model (d_model − 1)/2 − s`
under pre-RMSNorm with `ε > 0`", with `s` "counting `d_h² + c_R` for every head", "and the skips
raise the functional dimension by at least […] `L d_model (d_model − 1)/2`", on sequences of at
least three tokens. Theorem 1 (ii) is
the case of one block. Theorem 3: with a fixed bias on the scores and no rotation, the same
holds "with `2 d_h²` layer symmetries per head, on sequences of at least two tokens".

These are the cases of `Residual/DepthAttentionPosRMSDim.lean` with the kernel of rotary
embeddings and with no kernel. Heads of width `1 ≤ d_h ≤ d`, any numbers of heads,
`d_in, d_out ≥ d ≥ 2`, `ε > 0`.

* `ae_funDim_attentionRotary_residual_rmsNorm`, `…_ge_add`: orthogonal matrices `R ℓ` and
  positions `pos`, on a token `t` that sees itself, a token one position before it and a token
  two positions before it.
* `ae_funDim_attentionRotaryStandard_residual_rmsNorm`, `…_ge_add`: the rotary matrices with the
  standard angles on the tokens `Fin (n + 3)` at the positions `0, 1, 2, …`:
  `fd + (d(d−1)/2 + ∑_ℓ H_ℓ (d_{h,ℓ} + d_{h,ℓ}²)) = P`.
* `ae_funDim_attentionBias_residual_rmsNorm`, `…_ge_add`: a position bias alone (ALiBi), on a
  token `t` that sees itself and another token: `fd + (d(d−1)/2 + 2 ∑_ℓ H_ℓ d_{h,ℓ}²) = P`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] {ε : ℝ}

/-! ### Rotary embeddings with orthogonal matrices -/

/-- **Theorem 2 of the note under pre-RMSNorm** (Theorem 1 (ii) for one block): `L` attention
blocks with rotary embeddings (an orthogonal `R ℓ` in block `ℓ`, positions `pos`) and any
position bias, `ε > 0`. If token `t` sees itself, a token `s₁` one position before it and a
token `s₂` two positions before it, then at almost every parameter
`fd + (d(d−1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)) = P`. -/
theorem ae_funDim_attentionRotary_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = 1) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh
      (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hp1 : pos t = pos s₁ + 1) (hp2 : pos t = pos s₂ + 2) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh
          (fun ℓ => rotKernel (R ℓ) pos) b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh
          (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut) := by
  -- every `R ℓ` is invertible: `R ℓ * (R ℓ)ᵀ = 1`
  have hdet : ∀ ℓ, IsUnit (R ℓ).det := fun ℓ => Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `s₁`, `s₂` lie one and two positions before `t`, so they differ from `t`
  have h1 : s₁ ≠ t := by rintro rfl; omega
  have h2 : s₂ ≠ t := by rintro rfl; omega
  -- the kernel of block `ℓ` at `(t, s₁)` is `R ℓ`, at `(t, s₂)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (R ℓ) pos t s₁ = R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₁ 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (R ℓ) pos t s₂ = R ℓ * R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₂ 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (R ℓ) pos t' s' = rotKernel (R ℓ) pos t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel (R ℓ) (hR ℓ) Γ hΓ pos t' s'
  exact ae_funDim_attentionPos_residual_rmsNorm (fun ℓ => rotKernel (R ℓ) pos) b hε μ hd hdIn
    hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hdet hK1 hK2 hcomm

/-- **Theorem 2 of the note under pre-RMSNorm, the gain:** if moreover every block has total
width `H d_h ≥ d`, at almost every parameter the skips raise the functional dimension by at
least `L d(d−1)/2`. -/
theorem ae_funDim_attentionRotary_residual_rmsNorm_ge_add [DecidableEq T] (hε : 0 < ε)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = 1) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh
      (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hp1 : pos t = pos s₁ + 1) (hp2 : pos t = pos s₂ + 2) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh
          (fun ℓ => rotKernel (R ℓ) pos) b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPos sees (rmsNorm ε) H dh
          (fun ℓ => rotKernel (R ℓ) pos) b) 1 θ := by
  -- every `R ℓ` is invertible: `R ℓ * (R ℓ)ᵀ = 1`
  have hdet : ∀ ℓ, IsUnit (R ℓ).det := fun ℓ => Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `s₁`, `s₂` lie one and two positions before `t`, so they differ from `t`
  have h1 : s₁ ≠ t := by rintro rfl; omega
  have h2 : s₂ ≠ t := by rintro rfl; omega
  -- the kernel of block `ℓ` at `(t, s₁)` is `R ℓ`, at `(t, s₂)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (R ℓ) pos t s₁ = R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₁ 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (R ℓ) pos t s₂ = R ℓ * R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₂ 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (R ℓ) pos t' s' = rotKernel (R ℓ) pos t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel (R ℓ) (hR ℓ) Γ hΓ pos t' s'
  exact ae_funDim_attentionPos_residual_rmsNorm_ge_add (fun ℓ => rotKernel (R ℓ) pos) b hε μ hd
    hdIn hdOut hdh hdh0 hH t s₁ s₂ h1 h2 htt ht1 ht2 R hdet hK1 hK2 hcomm

/-! ### A position bias alone (ALiBi) -/

/-- **Theorem 3 of the note under pre-RMSNorm:** `L` attention blocks with a fixed position bias
`b` on the scores and no kernel, `ε > 0`. If token `t` sees itself and another token `s`, then
at almost every parameter `fd + (d(d−1)/2 + 2 ∑_ℓ H_ℓ d_{h,ℓ}²) = P`, as without the bias. -/
theorem ae_funDim_attentionBias_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s : T) (hst : s ≠ t) (htt : sees t t) (hts : sees t s) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh (fun _ _ _ => 1) b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh
          (fun _ _ _ => 1) b) dIn dOut) := by
  -- the kernel `1` with `R ℓ = 1` and `s₁ = s₂ = s`: every matrix commutes with `1`
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s', sees t' s' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  -- the commutant of `1` is everything, of dimension `d_h²`
  have hc : ∀ ℓ, Module.finrank ℝ (commutant (1 : Matrix (dh ℓ) (dh ℓ) ℝ))
      = Fintype.card (dh ℓ) ^ 2 := fun ℓ => by
    have htop : commutant (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = ⊤ :=
      eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
    rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  -- `∑_ℓ H_ℓ (d_h² + d_h²) = 2 ∑_ℓ H_ℓ d_h²`
  have hs : ∑ ℓ, Fintype.card (H ℓ) * (Fintype.card (dh ℓ) ^ 2 + Fintype.card (dh ℓ) ^ 2)
      = 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have h := ae_funDim_attentionPos_residual_rmsNorm (fun _ _ _ => 1) b hε μ hd hdIn hdOut hdh
    hdh0 t s s hst hst htt hts hts (fun _ => 1) (fun _ => by simp) (fun _ => rfl)
    (fun _ => (Matrix.mul_one 1).symm) hcomm
  filter_upwards [h] with θ hθ
  simp only [hc] at hθ
  rw [hs] at hθ
  exact hθ

/-- **Theorem 3 of the note under pre-RMSNorm, the gain:** if moreover every block has total
width `H d_h ≥ d`, at almost every parameter the skips raise the functional dimension by at
least `L d(d−1)/2`. -/
theorem ae_funDim_attentionBias_residual_rmsNorm_ge_add [DecidableEq T] (hε : 0 < ε)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ))
    (t s : T) (hst : s ≠ t) (htt : sees t t) (hts : sees t s) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh (fun _ _ _ => 1) b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPos sees (rmsNorm ε) H dh (fun _ _ _ => 1) b) 1 θ := by
  -- the kernel `1` with `R ℓ = 1` and `s₁ = s₂ = s`: every matrix commutes with `1`
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * 1 = 1 * Γ →
      ∀ t' s', sees t' s' → Γ * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) = 1 * Γ :=
    fun _ Γ hΓ _ _ _ => hΓ
  exact ae_funDim_attentionPos_residual_rmsNorm_ge_add (fun _ _ _ => 1) b hε μ hd hdIn hdOut
    hdh hdh0 hH t s s hst hst htt hts hts (fun _ => 1) (fun _ => by simp) (fun _ => rfl)
    (fun _ => (Matrix.mul_one 1).symm) hcomm

end Skips

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### The rotary matrix of Su et al. with the standard angles on the positions `0, 1, 2, …` -/

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : Fin (n + 3) → Fin (n + 3) → Prop} [DecidableRel sees]
variable {H : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] {ε : ℝ}

/-- **Theorem 2 of the note for the standard angles under pre-RMSNorm:** `L` attention blocks
with heads of width `d_h = 2 m_ℓ ≥ 2` and rotary embeddings with the angles `10000^{−2j/d_h}`,
on the tokens at the positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and
itself, `ε > 0`. At almost every parameter
`fd + (d(d−1)/2 + ∑_ℓ H_ℓ (d_{h,ℓ} + d_{h,ℓ}²)) = P`. -/
theorem ae_funDim_attentionRotaryStandard_residual_rmsNorm (hε : 0 < ε) (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees (rmsNorm ε) H
      (fun ℓ => Fin (m ℓ) × Fin 2)
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2)
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees
          (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2)
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut) := by
  -- the rotary matrices are orthogonal; `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the commutant of the rotary matrix with the standard angles has dimension `2 m ℓ`
  have hc : ∀ ℓ, Module.finrank ℝ (commutant (rotaryPow (standardAngle (m ℓ)) 1)) = 2 * m ℓ :=
    fun ℓ => by
      rw [finrank_commutant_rotaryPow (standardAngle (m ℓ)) (sin_standardAngle_ne_zero (m ℓ))
        (cos_standardAngle_ne (m ℓ)), Fintype.card_fin]
  have h := ae_funDim_attentionRotary_residual_rmsNorm (dh := fun ℓ => Fin (m ℓ) × Fin 2) hε
    (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hR Fin.val b μ hd hdIn hdOut hdh' hdh0
    2 1 0 h22 h21 h20 hp1 hp2
  filter_upwards [h] with θ hθ
  simp only [hc, hcard] at hθ
  exact hθ

/-- **Theorem 2 of the note for the standard angles under pre-RMSNorm, the gain:** if moreover
every block has total width `H d_h ≥ d`, at almost every parameter the skips raise the
functional dimension by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionRotaryStandard_residual_rmsNorm_ge_add (hε : 0 < ε)
    (m : Fin L → ℕ) (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees (rmsNorm ε) H
      (fun ℓ => Fin (m ℓ) × Fin 2)
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * (2 * m ℓ))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2)
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPos sees (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2)
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ := by
  -- the rotary matrices are orthogonal; `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  have hH' : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (Fin (m ℓ) × Fin 2) :=
    fun ℓ => (hcard ℓ).symm ▸ hH ℓ
  exact ae_funDim_attentionRotary_residual_rmsNorm_ge_add (dh := fun ℓ => Fin (m ℓ) × Fin 2) hε
    (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hR Fin.val b μ hd hdIn hdOut hdh' hdh0 hH'
    2 1 0 h22 h21 h20 hp1 hp2

end Skips
