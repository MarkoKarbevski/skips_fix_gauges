import SkipsLean.OneBlock.AttentionPosDim
import SkipsLean.Symmetry.RotaryCommutant

/-!
# One attention block with rotary embeddings, or with a position bias: the functional dimension

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026).

Theorem 1 (i): "Under the hypotheses of Theorem B.1 for an attention block, let the block have
rotary embeddings with a fixed orthogonal `R`, on sequences of at least three tokens, causal or
not, without biases. Let `s_R = H (d_h² + c_R)`. (i) Without normalization and with
`H d_h ≥ d_model`: for generic parameters the skipless network has functional dimension
`P − 2 d_model² − s_R` and the residual network `P − d_model² − s_R`. Both satisfy the equality
condition, and the skip raises the functional dimension by exactly `d_model²`." Section 1: "For
the standard angles `c_R = d_h`. So the functional dimension is larger by `d_h² − d_h` per head
than without position encoding."

Theorem 3, for one block without normalization: "Let every head have a fixed bias `b_i(t, s)` on
its scores, as in ALiBi. Then Theorem B.1 for attention blocks […] hold[s] as stated, with
`2 d_h²` layer symmetries per head, on sequences of at least two tokens."

These are the cases of `OneBlock/AttentionPosDim.lean` with the kernel of rotary embeddings
(`rotKernel R pos`, `Network/AttentionPos.lean`) and with no kernel.

* Rotary embeddings with an orthogonal `R` and positions `pos`: a token `t` that sees itself, a
  token `s₁` one position before it and a token `s₂` two positions before it ("at least three
  tokens"; under the causal mask and without a mask, `t` is the third token). A position bias `b`
  may be present as well. `ae_funDim_attentionRotary_oneBlock`, `…_residual`,
  `…_residual_eq_add`.
* The rotary matrix `rotaryPow ϑ 1` with `sin ϑ_c ≠ 0` and pairwise different `cos ϑ_c`, and
  with the standard angles, on the tokens `Fin (n + 3)` at the positions `0, 1, 2, …`:
  `fd + (2 d² + H (d_h + d_h²)) = P` without the skip and `fd + (d² + H (d_h + d_h²)) = P` with
  it, `d_h = 2 |pl|`. `ae_funDim_attentionRotaryPow_oneBlock`, `…_residual`,
  `ae_funDim_attentionRotaryStandard_oneBlock`, `…_residual`.
* A position bias alone (ALiBi), on a token `t` that sees itself and another token `s`:
  `fd + (2 d² + 2 H d_h²) = P` and `fd + (d² + 2 H d_h²) = P`.
  `ae_funDim_attentionBias_oneBlock`, `…_residual`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]

/-! ### Rotary embeddings with an orthogonal matrix -/

/-- **Theorem 1 (i) of the note, without the skip:** one attention block with rotary embeddings
(an orthogonal `R 0`, positions `pos`) and any position bias. If token `t` sees itself, a token
`s₁` one position before it and a token `s₂` two positions before it, then at almost every
parameter `fd + (2 d² + H (c_R + d_h²)) = P`, with `c_R` the dimension of the commutant of
`R 0`. -/
theorem ae_funDim_attentionRotary_oneBlock [DecidableEq T]
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : R 0 * (R 0)ᵀ = 1) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s₁ s₂ : T) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hp1 : pos t = pos s₁ + 1) (hp2 : pos t = pos s₂ + 2) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh (fun ℓ => rotKernel (R ℓ) pos) b) 0 θ
        + (2 * Fintype.card d ^ 2
          + Fintype.card (H 0) * (Module.finrank ℝ (commutant (R 0)) + Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
          (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut) := by
  -- `R 0` is invertible: `R 0 * (R 0)ᵀ = 1`
  have hdet : IsUnit (R 0).det := Matrix.isUnit_det_of_right_inverse hR
  -- `s₁`, `s₂` lie one and two positions before `t`, so they differ from `t`
  have h1 : s₁ ≠ t := by rintro rfl; omega
  have h2 : s₂ ≠ t := by rintro rfl; omega
  -- the kernel at `(t, s₁)` is `R 0`, at `(t, s₂)` it is `R 0 * R 0`
  have hK1 : rotKernel (R 0) pos t s₁ = R 0 :=
    (rotKernel_eq_pow (R 0) hR pos t s₁ 1 hp1).trans (pow_one _)
  have hK2 : rotKernel (R 0) pos t s₂ = R 0 * R 0 :=
    (rotKernel_eq_pow (R 0) hR pos t s₂ 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R 0` commutes with every kernel
  have hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R 0 = R 0 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (R 0) pos t' s' = rotKernel (R 0) pos t' s' * Γ :=
    fun Γ hΓ t' s' _ => commute_rotKernel (R 0) hR Γ hΓ pos t' s'
  exact ae_funDim_attentionPos_oneBlock (K := fun ℓ => rotKernel (R ℓ) pos)
    (b := b) μ hd hdIn hdOut hdh hH
    t s₁ s₂ h1 h2 htt ht1 ht2 (R 0) hdet hK1 hK2 hcomm

/-- **Theorem 1 (i) of the note, with the skip:** `fd + (d² + H (c_R + d_h²)) = P` at almost
every parameter. -/
theorem ae_funDim_attentionRotary_oneBlock_residual [DecidableEq T]
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : R 0 * (R 0)ᵀ = 1) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s₁ s₂ : T) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hp1 : pos t = pos s₁ + 1) (hp2 : pos t = pos s₂ + 2) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh (fun ℓ => rotKernel (R ℓ) pos) b) 1 θ
        + (Fintype.card d ^ 2
          + Fintype.card (H 0) * (Module.finrank ℝ (commutant (R 0)) + Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
          (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut) := by
  -- `R 0` is invertible: `R 0 * (R 0)ᵀ = 1`
  have hdet : IsUnit (R 0).det := Matrix.isUnit_det_of_right_inverse hR
  -- `s₁`, `s₂` lie one and two positions before `t`, so they differ from `t`
  have h1 : s₁ ≠ t := by rintro rfl; omega
  have h2 : s₂ ≠ t := by rintro rfl; omega
  -- the kernel at `(t, s₁)` is `R 0`, at `(t, s₂)` it is `R 0 * R 0`
  have hK1 : rotKernel (R 0) pos t s₁ = R 0 :=
    (rotKernel_eq_pow (R 0) hR pos t s₁ 1 hp1).trans (pow_one _)
  have hK2 : rotKernel (R 0) pos t s₂ = R 0 * R 0 :=
    (rotKernel_eq_pow (R 0) hR pos t s₂ 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R 0` commutes with every kernel
  have hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R 0 = R 0 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (R 0) pos t' s' = rotKernel (R 0) pos t' s' * Γ :=
    fun Γ hΓ t' s' _ => commute_rotKernel (R 0) hR Γ hΓ pos t' s'
  exact ae_funDim_attentionPos_oneBlock_residual (K := fun ℓ => rotKernel (R ℓ) pos)
    (b := b) μ hd hdIn hdOut hdh hH
    t s₁ s₂ h1 h2 htt ht1 ht2 (R 0) hdet hK1 hK2 hcomm

/-- **Under rotary embeddings the skip raises the functional dimension by exactly `d²`**
(Theorem 1 (i) of the note), at almost every parameter. -/
theorem ae_funDim_attentionRotary_oneBlock_residual_eq_add [DecidableEq T]
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : R 0 * (R 0)ᵀ = 1) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun ℓ => rotKernel (R ℓ) pos) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s₁ s₂ : T) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hp1 : pos t = pos s₁ + 1) (hp2 : pos t = pos s₂ + 2) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh (fun ℓ => rotKernel (R ℓ) pos) b) 1 θ
      = funDim (Arch.attentionPos sees id H dh (fun ℓ => rotKernel (R ℓ) pos) b) 0 θ
        + Fintype.card d ^ 2 := by
  -- `R 0` is invertible: `R 0 * (R 0)ᵀ = 1`
  have hdet : IsUnit (R 0).det := Matrix.isUnit_det_of_right_inverse hR
  -- `s₁`, `s₂` lie one and two positions before `t`, so they differ from `t`
  have h1 : s₁ ≠ t := by rintro rfl; omega
  have h2 : s₂ ≠ t := by rintro rfl; omega
  -- the kernel at `(t, s₁)` is `R 0`, at `(t, s₂)` it is `R 0 * R 0`
  have hK1 : rotKernel (R 0) pos t s₁ = R 0 :=
    (rotKernel_eq_pow (R 0) hR pos t s₁ 1 hp1).trans (pow_one _)
  have hK2 : rotKernel (R 0) pos t s₂ = R 0 * R 0 :=
    (rotKernel_eq_pow (R 0) hR pos t s₂ 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R 0` commutes with every kernel
  have hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R 0 = R 0 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (R 0) pos t' s' = rotKernel (R 0) pos t' s' * Γ :=
    fun Γ hΓ t' s' _ => commute_rotKernel (R 0) hR Γ hΓ pos t' s'
  exact ae_funDim_attentionPos_oneBlock_residual_eq_add (K := fun ℓ => rotKernel (R ℓ) pos)
    (b := b) μ hd hdIn hdOut hdh hH
    t s₁ s₂ h1 h2 htt ht1 ht2 (R 0) hdet hK1 hK2 hcomm

/-! ### A position bias alone (ALiBi) -/

/-- **Theorem 3 of the note for one block, without the skip:** one attention block with a fixed
position bias on its scores and no kernel. If token `t` sees itself and another token `s`, then
at almost every parameter `fd + (2 d² + 2 H d_h²) = P`, as without the bias. -/
theorem ae_funDim_attentionBias_oneBlock [DecidableEq T] (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s : T) (hst : s ≠ t) (htt : sees t t) (hts : sees t s) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 θ
        + (2 * Fintype.card d ^ 2 + 2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
          (fun _ _ _ => 1) b) dIn dOut) := by
  -- every matrix commutes with `1`: the commutant of `1` is everything, of dimension `d_h²`
  have hc : Module.finrank ℝ (commutant (1 : Matrix (dh 0) (dh 0) ℝ))
      = Fintype.card (dh 0) ^ 2 := by
    have htop : commutant (1 : Matrix (dh 0) (dh 0) ℝ) = ⊤ :=
      eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
    rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  -- the kernel `1` with `R = 1` and `s₁ = s₂ = s`
  have hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * 1 = 1 * Γ →
      ∀ t' s', sees t' s' → Γ * (1 : Matrix (dh 0) (dh 0) ℝ) = 1 * Γ :=
    fun Γ hΓ _ _ _ => hΓ
  have h := ae_funDim_attentionPos_oneBlock (K := fun _ _ _ => 1)
    (b := b) μ hd hdIn hdOut hdh hH
    t s s hst hst htt hts hts 1 (by simp) rfl (Matrix.mul_one 1).symm hcomm
  filter_upwards [h] with θ hθ
  rw [hc] at hθ
  rw [← hθ]
  ring

/-- **Theorem 3 of the note for one block, with the skip:** `fd + (d² + 2 H d_h²) = P` at almost
every parameter. -/
theorem ae_funDim_attentionBias_oneBlock_residual [DecidableEq T] (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s : T) (hst : s ≠ t) (htt : sees t t) (hts : sees t s) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 θ
        + (Fintype.card d ^ 2 + 2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := T) (d := d) sees id H dh
          (fun _ _ _ => 1) b) dIn dOut) := by
  -- every matrix commutes with `1`: the commutant of `1` is everything, of dimension `d_h²`
  have hc : Module.finrank ℝ (commutant (1 : Matrix (dh 0) (dh 0) ℝ))
      = Fintype.card (dh 0) ^ 2 := by
    have htop : commutant (1 : Matrix (dh 0) (dh 0) ℝ) = ⊤ :=
      eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
    rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  -- the kernel `1` with `R = 1` and `s₁ = s₂ = s`
  have hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * 1 = 1 * Γ →
      ∀ t' s', sees t' s' → Γ * (1 : Matrix (dh 0) (dh 0) ℝ) = 1 * Γ :=
    fun Γ hΓ _ _ _ => hΓ
  have h := ae_funDim_attentionPos_oneBlock_residual (K := fun _ _ _ => 1)
    (b := b) μ hd hdIn hdOut hdh hH
    t s s hst hst htt hts hts 1 (by simp) rfl (Matrix.mul_one 1).symm hcomm
  filter_upwards [h] with θ hθ
  rw [hc] at hθ
  rw [← hθ]
  ring

end Skips

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### The rotary matrix of Su et al. on the positions `0, 1, 2, …` -/

variable {n : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
variable {sees : Fin (n + 3) → Fin (n + 3) → Prop} [DecidableRel sees]
variable {H : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] {pl : Type} [Fintype pl] [DecidableEq pl]

/-- **Theorem 1 (i) of the note for the rotary matrix, without the skip:** the tokens are the
positions `0, …, n + 2`, the head dimension is `d_h = 2 |pl|`, the rotary matrix rotates the plane
`c` by `ϑ_c`, with `sin ϑ_c ≠ 0` and pairwise different `cos ϑ_c`, and the third token sees the
first three (as under the causal mask and without a mask). At almost every parameter
`fd + (2 d² + H (d_h + d_h²)) = P`. -/
theorem ae_funDim_attentionRotaryPow_oneBlock (ϑ : pl → ℝ) (hsin : ∀ c, Real.sin (ϑ c) ≠ 0)
    (hcos : ∀ c c', c ≠ c' → Real.cos (ϑ c) ≠ Real.cos (ϑ c'))
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
      (fun _ => pl × Fin 2) (fun _ => rotKernel (rotaryPow ϑ 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : 2 * Fintype.card pl ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * (2 * Fintype.card pl))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H (fun _ => pl × Fin 2)
          (fun _ => rotKernel (rotaryPow ϑ 1) Fin.val) b) 0 θ
        + (2 * Fintype.card d ^ 2
          + Fintype.card (H 0) * (2 * Fintype.card pl + (2 * Fintype.card pl) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
          (fun _ => pl × Fin 2) (fun _ => rotKernel (rotaryPow ϑ 1) Fin.val) b) dIn dOut) := by
  -- the rotary matrix is orthogonal, and its commutant has dimension `2 |pl|`
  have hR := rotaryPow_one_mul_transpose ϑ
  have hc := finrank_commutant_rotaryPow ϑ hsin hcos
  -- `d_h = |pl × Fin 2| = 2 |pl|`
  have hcard : Fintype.card (pl × Fin 2) = 2 * Fintype.card pl := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have hdh' : Fintype.card (pl × Fin 2) ≤ Fintype.card d := hcard ▸ hdh
  have hH' : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (pl × Fin 2) := hcard ▸ hH
  have h := ae_funDim_attentionRotary_oneBlock (dh := fun _ => pl × Fin 2)
    (fun _ => rotaryPow ϑ 1) hR
    Fin.val b μ hd hdIn hdOut hdh' hH' 2 1 0 h22 h21 h20 hp1 hp2
  filter_upwards [h] with θ hθ
  simp only [hc, hcard] at hθ
  exact hθ

/-- **Theorem 1 (i) of the note for the rotary matrix, with the skip:**
`fd + (d² + H (d_h + d_h²)) = P` at almost every parameter. -/
theorem ae_funDim_attentionRotaryPow_oneBlock_residual (ϑ : pl → ℝ)
    (hsin : ∀ c, Real.sin (ϑ c) ≠ 0)
    (hcos : ∀ c c', c ≠ c' → Real.cos (ϑ c) ≠ Real.cos (ϑ c'))
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
      (fun _ => pl × Fin 2) (fun _ => rotKernel (rotaryPow ϑ 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : 2 * Fintype.card pl ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * (2 * Fintype.card pl))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H (fun _ => pl × Fin 2)
          (fun _ => rotKernel (rotaryPow ϑ 1) Fin.val) b) 1 θ
        + (Fintype.card d ^ 2
          + Fintype.card (H 0) * (2 * Fintype.card pl + (2 * Fintype.card pl) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
          (fun _ => pl × Fin 2) (fun _ => rotKernel (rotaryPow ϑ 1) Fin.val) b) dIn dOut) := by
  -- the rotary matrix is orthogonal, and its commutant has dimension `2 |pl|`
  have hR := rotaryPow_one_mul_transpose ϑ
  have hc := finrank_commutant_rotaryPow ϑ hsin hcos
  -- `d_h = |pl × Fin 2| = 2 |pl|`
  have hcard : Fintype.card (pl × Fin 2) = 2 * Fintype.card pl := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have hdh' : Fintype.card (pl × Fin 2) ≤ Fintype.card d := hcard ▸ hdh
  have hH' : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (pl × Fin 2) := hcard ▸ hH
  have h := ae_funDim_attentionRotary_oneBlock_residual (dh := fun _ => pl × Fin 2)
    (fun _ => rotaryPow ϑ 1) hR
    Fin.val b μ hd hdIn hdOut hdh' hH' 2 1 0 h22 h21 h20 hp1 hp2
  filter_upwards [h] with θ hθ
  simp only [hc, hcard] at hθ
  exact hθ

/-- **Theorem 1 (i) of the note for the standard angles of Su et al., without the skip:** heads of
dimension `d_h = 2 m` with the rotary matrix of the angles `10000^{−2j/d_h}`, `j = 0, …, m − 1`,
on the positions `0, …, n + 2`. At almost every parameter `fd + (2 d² + H (d_h + d_h²)) = P`. -/
theorem ae_funDim_attentionRotaryStandard_oneBlock (m : ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
      (fun _ => Fin m × Fin 2) (fun _ => rotKernel (rotaryPow (standardAngle m) 1) Fin.val) b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : 2 * m ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * (2 * m))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H (fun _ => Fin m × Fin 2)
          (fun _ => rotKernel (rotaryPow (standardAngle m) 1) Fin.val) b) 0 θ
        + (2 * Fintype.card d ^ 2 + Fintype.card (H 0) * (2 * m + (2 * m) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
          (fun _ => Fin m × Fin 2) (fun _ => rotKernel (rotaryPow (standardAngle m) 1) Fin.val) b)
          dIn dOut) := by
  -- the standard angles have nonzero sines and pairwise different cosines
  have h := ae_funDim_attentionRotaryPow_oneBlock (standardAngle m)
    (sin_standardAngle_ne_zero m)
    (cos_standardAngle_ne m) b μ hd hdIn hdOut (by simpa using hdh) (by simpa using hH)
    h22 h21 h20
  -- `|Fin m| = m`
  simpa only [Fintype.card_fin] using h

/-- **Theorem 1 (i) of the note for the standard angles of Su et al., with the skip:**
`fd + (d² + H (d_h + d_h²)) = P` at almost every parameter. -/
theorem ae_funDim_attentionRotaryStandard_oneBlock_residual (m : ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
      (fun _ => Fin m × Fin 2) (fun _ => rotKernel (rotaryPow (standardAngle m) 1) Fin.val) b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : 2 * m ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * (2 * m))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H (fun _ => Fin m × Fin 2)
          (fun _ => rotKernel (rotaryPow (standardAngle m) 1) Fin.val) b) 1 θ
        + (Fintype.card d ^ 2 + Fintype.card (H 0) * (2 * m + (2 * m) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPos (T := Fin (n + 3)) (d := d) sees id H
          (fun _ => Fin m × Fin 2) (fun _ => rotKernel (rotaryPow (standardAngle m) 1) Fin.val) b)
          dIn dOut) := by
  -- the standard angles have nonzero sines and pairwise different cosines
  have h := ae_funDim_attentionRotaryPow_oneBlock_residual (standardAngle m)
    (sin_standardAngle_ne_zero m)
    (cos_standardAngle_ne m) b μ hd hdIn hdOut (by simpa using hdh) (by simpa using hH)
    h22 h21 h20
  -- `|Fin m| = m`
  simpa only [Fintype.card_fin] using h

end Skips
