import SkipsLean.OneHot.QuadricsGeneric

/-!
# Changes of basis after the first layer, for a vocabulary of exactly `d_model` words

Paper (extended abstract), Appendix G.2, after the proposition "Changes of basis after the first
layer", which asks for `d_model + 1` words: "With exactly `d_model` words, parts (i) and (iii) still
hold, and part (ii) can fail."

Part (iii) is in `OneHot/LaterStates.lean` with the hypothesis `card d ≤ card V`, and the example
for part (ii) in `OneHot/Remarks.lean`. Here is part (i): without normalization, two matrices that
agree on all rows of a hidden state after the first block are equal. The rows lie on no common
quadric (`QuadricFree`), so they lie on no common hyperplane through the origin.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

section General

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

omit [DecidableEq d] [Fintype dOut] [Fintype T] in
/-- Two matrices that agree on rows without a common quadric are equal. -/
theorem QuadricFree.eq_of_vecMul_eq {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {θ : Params A V dOut} {j : Fin (L + 1)} (h : QuadricFree A S θ j) {G M : Matrix d d ℝ}
    (hN : ∀ (c : T → V) (t : T), hidden A S θ (oneHot c) j t ᵥ* G
      = hidden A S θ (oneHot c) j t ᵥ* M) : G = M := by
  -- the quadratic form `r ↦ |r (G - M)|²` vanishes at all rows
  have h0 : (G - M) * (G - M)ᵀ = 0 := by
    refine h _ (by rw [Matrix.transpose_mul, Matrix.transpose_transpose]) fun c t => ?_
    have h1 : hidden A S θ (oneHot c) j t ᵥ* (G - M) = 0 := by
      rw [Matrix.vecMul_sub, hN c t, sub_self]
    rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul, zero_dotProduct]
  have h2 : G - M = 0 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at h0
    exact Matrix.self_mul_conjTranspose_eq_zero.1 h0
  exact sub_eq_zero.1 h2

end General

variable {T : Type u} {d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dOut] [Fintype V] [DecidableEq V]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

/-- **Part (i) with `d_model` words,** without skips and with identity skips, `tanh` or GELU. -/
theorem ae_eq_of_vecMul_eq_attentionPosMlp_of_card_le (hσ : σ = Real.tanh ∨ σ = gelu)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ),
      (∀ (c : T → V) (t : T),
        hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot c)
          ℓ.succ t ᵥ* G
          = hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot c)
            ℓ.succ t ᵥ* M) → G = M := by
  filter_upwards [ae_quadricFree_attentionPosMlp hσ (Or.inl rfl) hS hd hdV hk h0 hrefl hst hts μ]
    with θ hθ ℓ G M hN
  exact (hθ ℓ).eq_of_vecMul_eq hN

/-- **Part (i) with `d_model` words,** without skips and with identity skips, SwiGLU or GeGLU. -/
theorem ae_eq_of_vecMul_eq_attentionPosGated_of_card_le (hσ : σ = silu ∨ σ = gelu)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ),
      (∀ (c : T → V) (t : T),
        hidden (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot c)
          ℓ.succ t ᵥ* G
          = hidden (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot c)
            ℓ.succ t ᵥ* M) → G = M := by
  filter_upwards [ae_quadricFree_attentionPosGated hσ (Or.inl rfl) hS hd hdV hk h0 hrefl hst hts μ]
    with θ hθ ℓ G M hN
  exact (hθ ℓ).eq_of_vecMul_eq hN

end Skips
