import SkipsLean.Lossless.ExplicitVariants
import SkipsLean.ResidualZero.Attention
import SkipsLean.EqualRows.Theorem

/-!
# The explicit reductions reach the bound for `ε = 0`

Paper (extended abstract): Appendix B, "RMSNorm with `ε = 0`": "The reductions then reach the bound
of part (i) for `ε = 0` as well."

`ReachesBoundZero A S μ I c`: fixing the values `c` at the entries in `I` is lossless for `ε = 0`
(the reduced network is defined at the same inputs and agrees there), and the number of these
entries and the functional dimension add up to the number of parameters, at almost all weights. For
these networks the functional dimension over the inputs at which the network is defined is the same:
`ResidualZero/DefinedInputs.lean`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- A lossless parameter reduction for `ε = 0` that reaches the bound of the proposition "No
lossless reduction goes further". -/
def ReachesBoundZero (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (μ : Measure (Params A dIn dOut))
    (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ) : Prop :=
  IsLosslessReductionSameInputs A S μ I c ∧
    ∀ᵐ θ ∂μ, I.card + funDim A S θ = Module.finrank ℝ (Params A dIn dOut)

omit [Fintype T] in
/-- A lossless reduction that fixes `k` entries reaches the bound if the functional dimension is
`P - k` at almost all weights. The predicate `p` may be decided in any way. -/
private theorem reachesBoundZero_of_card_erz {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {μ : Measure (Params A dIn dOut)} {p : Params.Entry A dIn dOut → Prop} {inst : DecidablePred p}
    {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReductionSameInputs A S μ (Finset.univ.filter p) c) {k k' : ℕ}
    (hp : Nat.card {e // p e} = k) (hk : k' = k)
    (hr : ∀ᵐ θ ∂μ, funDim A S θ + k' = Module.finrank ℝ (Params A dIn dOut)) :
    ReachesBoundZero A S μ (Finset.univ.filter p) c := by
  have hI : (Finset.univ.filter p).card = k := by
    rw [← hp, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨h, ?_⟩
  filter_upwards [hr] with θ hθ
  rw [hI, ← hk, add_comm]
  exact hθ

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  {sees : T → T → Prop} [DecidableRel sees] (R : ReductionRows dIn d dOut H dh hid)

open Classical in
/-- **`ε = 0`, attention blocks and SwiGLU blocks in any order, without skips:** the explicit
reduction with the entries of `scaleSkiplessGated` reaches the bound. -/
theorem reachesBoundZero_attention_swiglu_skipless [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees silu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionGated sees silu (rmsNorm 0) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees silu (rmsNorm 0) R e
          ∨ basisSkiplessGatedRMS sees silu (rmsNorm 0) R e
          ∨ scaleSkiplessGated sees silu R (rmsNorm 0) i₀ e)
      (fixedValueGated sees silu (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_skiplessGated sees silu R hi₀ μ
  have h2 := card_fixedSkiplessGatedZero sees silu R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attention_swiglu_skipless_rmsNorm_zero μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **`ε = 0`, attention blocks and GeGLU blocks in any order, without skips:** the explicit
reduction with the entries of `scaleSkiplessGated` reaches the bound. -/
theorem reachesBoundZero_attention_geglu_skipless [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionGated sees gelu (rmsNorm 0) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees gelu (rmsNorm 0) R e
          ∨ basisSkiplessGatedRMS sees gelu (rmsNorm 0) R e
          ∨ scaleSkiplessGated sees gelu R (rmsNorm 0) i₀ e)
      (fixedValueGated sees gelu (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_skiplessGated sees gelu R hi₀ μ
  have h2 := card_fixedSkiplessGatedZero sees gelu R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attention_geglu_skipless_rmsNorm_zero μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **`ε = 0`, attention blocks and `tanh` blocks in any order, without skips:** the explicit
reduction with the entries of `scaleSkiplessMlp` reaches the bound. -/
theorem reachesBoundZero_attention_tanh_skipless [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees Real.tanh (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionMlp sees Real.tanh (rmsNorm 0) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees Real.tanh (rmsNorm 0) R e
          ∨ basisSkiplessMlpRMS sees Real.tanh (rmsNorm 0) R e
          ∨ scaleSkiplessMlp sees Real.tanh R (rmsNorm 0) i₀ e)
      (fixedValueMlp sees Real.tanh (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_skiplessMlp sees Real.tanh R hi₀ μ
  have h2 := card_fixedSkiplessMlpZero sees Real.tanh R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attention_tanh_skipless_rmsNorm_zero μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **`ε = 0`, attention blocks and GELU blocks in any order, without skips:** the explicit
reduction with the entries of `scaleSkiplessMlp` reaches the bound. -/
theorem reachesBoundZero_attention_gelu_skipless [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionMlp sees gelu (rmsNorm 0) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees gelu (rmsNorm 0) R e
          ∨ basisSkiplessMlpRMS sees gelu (rmsNorm 0) R e
          ∨ scaleSkiplessMlp sees gelu R (rmsNorm 0) i₀ e)
      (fixedValueMlp sees gelu (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_skiplessMlp sees gelu R hi₀ μ
  have h2 := card_fixedSkiplessMlpZero sees gelu R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attention_gelu_skipless_rmsNorm_zero μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **`ε = 0`, attention blocks and SwiGLU blocks in any order, with identity skips:** the explicit
reduction with the entries of `scaleResidualGated` reaches the bound. -/
theorem reachesBoundZero_attention_swiglu_residual [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees silu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionGated sees silu (rmsNorm 0) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees silu (rmsNorm 0) R e
          ∨ basisResidualGatedRMS sees silu (rmsNorm 0) R e
          ∨ scaleResidualGated sees silu R (rmsNorm 0) i₀ e)
      (fixedValueGated sees silu (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_residualGated sees silu R hi₀ μ
  have h2 := card_fixedResidualGatedZero sees silu R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attentionGated_residual_rmsNorm_zero (.inl rfl) μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h12 htt hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **`ε = 0`, attention blocks and GeGLU blocks in any order, with identity skips:** the explicit
reduction with the entries of `scaleResidualGated` reaches the bound. -/
theorem reachesBoundZero_attention_geglu_residual [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionGated sees gelu (rmsNorm 0) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees gelu (rmsNorm 0) R e
          ∨ basisResidualGatedRMS sees gelu (rmsNorm 0) R e
          ∨ scaleResidualGated sees gelu R (rmsNorm 0) i₀ e)
      (fixedValueGated sees gelu (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_residualGated sees gelu R hi₀ μ
  have h2 := card_fixedResidualGatedZero sees gelu R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attentionGated_residual_rmsNorm_zero (.inr rfl) μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h12 htt hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **`ε = 0`, attention blocks and `tanh` blocks in any order, with identity skips:** the explicit
reduction with the entries of `scaleResidualMlp` reaches the bound. -/
theorem reachesBoundZero_attention_tanh_residual [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees Real.tanh (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionMlp sees Real.tanh (rmsNorm 0) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees Real.tanh (rmsNorm 0) R e
          ∨ basisResidualMlpRMS sees Real.tanh (rmsNorm 0) R e
          ∨ scaleResidualMlp sees Real.tanh R (rmsNorm 0) i₀ e)
      (fixedValueMlp sees Real.tanh (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_residualMlp sees Real.tanh R hi₀ μ
  have h2 := card_fixedResidualMlpZero sees Real.tanh R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attentionMlp_residual_rmsNorm_zero (.inl rfl) μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h12 htt hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **`ε = 0`, attention blocks and GELU blocks in any order, with identity skips:** the explicit
reduction with the entries of `scaleResidualMlp` reaches the bound. -/
theorem reachesBoundZero_attention_gelu_residual [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionMlp sees gelu (rmsNorm 0) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees gelu (rmsNorm 0) R e
          ∨ basisResidualMlpRMS sees gelu (rmsNorm 0) R e
          ∨ scaleResidualMlp sees gelu R (rmsNorm 0) i₀ e)
      (fixedValueMlp sees gelu (rmsNorm 0) R) := by
  have h1 := isLosslessReductionSameInputs_residualMlp sees gelu R hi₀ μ
  have h2 := card_fixedResidualMlpZero sees gelu R i₀ (rmsNorm 0)
  have h3 := ae_funDim_attentionMlp_residual_rmsNorm_zero (.inr rfl) μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h12 htt hs
  refine reachesBoundZero_of_card_erz h1 h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

end Skips
