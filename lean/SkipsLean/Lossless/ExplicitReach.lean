import SkipsLean.Lossless.Tight
import SkipsLean.Lossless.ExplicitGated
import SkipsLean.Lossless.ExplicitMlp
import SkipsLean.Lossless.ExplicitCount
import SkipsLean.Residual.DepthTransformerRMS
import SkipsLean.Residual.DepthTransformerGatedRMS
import SkipsLean.DepthMixed.Theorem
import SkipsLean.EqualRows.Theorem

/-!
# The explicit reductions reach the bound

Paper (extended abstract): Appendix B, "Exact reduction inside the layers", parts (iii) and (iv),
with the proposition "No lossless reduction goes further".

"(iii) […] These are the numbers that Theorems 4 and 5 subtract from Params." "(iv) No entry that
remains is redundant. […] For almost all values of the entries that are not fixed, the Jacobian of
the reduced network in these entries has full column rank on some batch of inputs: the reduced
network has as many parameters as its functional dimension."

`ReachesBound A S μ I c` says all three: fixing the values `c` at the entries in `I` is lossless;
the number of these entries and the functional dimension add up to the number of parameters, at
almost all weights; and for almost all values of the entries that are not fixed, the Jacobian of the
reduced network in these entries has a trivial kernel on some batch, and the reduced network has as
many parameters as its functional dimension.

The networks are residual networks (`S = 1`) and skipless networks (`S = 0`) of attention blocks and
`tanh`, GELU, SwiGLU or GeGLU blocks, in any order, without normalization or under pre-RMSNorm with
`ε > 0`: sixteen theorems. The bounds on the widths come from the injections in `ReductionRows`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn]
  [Fintype dOut]

open Classical in
/-- A lossless parameter reduction that reaches the bound of the proposition "No lossless reduction
goes further", and whose reduced networks have no redundant parameter. -/
def ReachesBound (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (μ : Measure (Params A dIn dOut))
    (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ) : Prop :=
  IsLosslessReduction A S μ I c ∧
    (∀ᵐ θ ∂μ, I.card + funDim A S θ = Module.finrank ℝ (Params A dIn dOut)) ∧
      (∀ᵐ β : {e // e ∉ I} → ℝ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
        LinearMap.ker (fderiv ℝ (fun β' => evalBatch A S X (Params.fill I c β')) β).toLinearMap
          = ⊥) ∧
        ∀ᵐ β : {e // e ∉ I} → ℝ, funDim A S (Params.fill I c β) = Fintype.card {e // e ∉ I}

open Classical in
/-- A lossless reduction that fixes `k` entries reaches the bound if the functional dimension is
`P - k` at almost all weights. -/
theorem reachesBound_of_card {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {μ : Measure (Params A dIn dOut)} [μ.IsAddHaarMeasure] {p : Params.Entry A dIn dOut → Prop}
    {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReduction A S μ (Finset.univ.filter p) c)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {k k' : ℕ}
    (hp : Nat.card {e // p e} = k) (hk : k' = k)
    (hr : ∀ᵐ θ ∂μ, funDim A S θ + k' = Module.finrank ℝ (Params A dIn dOut)) :
    ReachesBound A S μ (Finset.univ.filter p) c := by
  have hI : (Finset.univ.filter p).card = k := by
    rw [← hp, Nat.card_eq_fintype_card, Fintype.card_subtype]
  subst hk
  have hr' : ∀ᵐ θ ∂μ, funDim A S θ = Module.finrank ℝ (Params A dIn dOut) - k' := by
    filter_upwards [hr] with θ hθ
    omega
  have hle : k' ≤ Module.finrank ℝ (Params A dIn dOut) := by
    obtain ⟨θ, hθ⟩ := hr.exists
    omega
  obtain ⟨h1, h2⟩ := h.ae_funDim_fill hf hχ hr' (by omega)
  refine ⟨h, ?_, h.ae_exists_ker_eq_bot hf hχ hr' (by omega), ?_⟩
  · filter_upwards [hr] with θ hθ
    omega
  · filter_upwards [h2] with β hβ
    exact hβ.trans h1.symm

/-- The same for any way to decide the predicate `p`: the statements below decide a disjunction by
its parts, `reachesBound_of_card` as a whole. -/
theorem reachesBound_of_card_of_decidable {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {μ : Measure (Params A dIn dOut)} [μ.IsAddHaarMeasure] {p : Params.Entry A dIn dOut → Prop}
    {inst : DecidablePred p} {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReduction A S μ (Finset.univ.filter p) c)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {k k' : ℕ}
    (hp : Nat.card {e // p e} = k) (hk : k' = k)
    (hr : ∀ᵐ θ ∂μ, funDim A S θ + k' = Module.finrank ℝ (Params A dIn dOut)) :
    ReachesBound A S μ (Finset.univ.filter p) c := by
  obtain rfl : inst = fun e => Classical.propDecidable (p e) := Subsingleton.elim _ _
  exact reachesBound_of_card h hf hχ hp hk hr

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  {sees : T → T → Prop} [DecidableRel sees] (R : ReductionRows dIn d dOut H dh hid)

open Classical in
/-- **Attention blocks and SwiGLU blocks in any order, without skips, without normalization:** the
explicit reduction reaches the bound. -/
theorem reachesBound_attention_swiglu_skipless
    (μ : Measure (Params (Arch.attentionGated (d := d) sees silu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees silu id H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees silu id R e
          ∨ basisSkiplessGated sees silu id R e)
      (fixedValueGated sees silu id R) := by
  have h1 := isLosslessReduction_skiplessGated sees silu R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  have h2 := card_fixedSkiplessGated sees silu R id
  have h3 := ae_funDim_attention_swiglu_skipless μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GeGLU blocks in any order, without skips, without normalization:** the
explicit reduction reaches the bound. -/
theorem reachesBound_attention_geglu_skipless
    (μ : Measure (Params (Arch.attentionGated (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees gelu id H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees gelu id R e
          ∨ basisSkiplessGated sees gelu id R e)
      (fixedValueGated sees gelu id R) := by
  have h1 := isLosslessReduction_skiplessGated sees gelu R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  have h2 := card_fixedSkiplessGated sees gelu R id
  have h3 := ae_funDim_attention_geglu_skipless μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and `tanh` blocks in any order, without skips, without normalization:** the
explicit reduction reaches the bound. -/
theorem reachesBound_attention_tanh_skipless
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees Real.tanh id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees Real.tanh id H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees Real.tanh id R e
          ∨ basisSkiplessMlp sees Real.tanh id R e)
      (fixedValueMlp sees Real.tanh id R) := by
  have h1 := isLosslessReduction_skiplessMlp sees Real.tanh R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  have h2 := card_fixedSkiplessMlp sees Real.tanh R id
  have h3 := ae_funDim_attention_tanh_skipless μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GELU blocks in any order, without skips, without normalization:** the
explicit reduction reaches the bound. -/
theorem reachesBound_attention_gelu_skipless
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees gelu id H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees gelu id R e
          ∨ basisSkiplessMlp sees gelu id R e)
      (fixedValueMlp sees gelu id R) := by
  have h1 := isLosslessReduction_skiplessMlp sees gelu R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  have h2 := card_fixedSkiplessMlp sees gelu R id
  have h3 := ae_funDim_attention_gelu_skipless μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and SwiGLU blocks in any order, with identity skips, without
normalization:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_swiglu_residual
    (μ : Measure (Params (Arch.attentionGated (d := d) sees silu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees silu id H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees silu id R e
          ∨ basisResidualGated sees silu id R e)
      (fixedValueGated sees silu id R) := by
  have h1 := isLosslessReduction_residualGated sees silu R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  have h2 := card_fixedResidualGated sees silu R id
  have h3 := ae_funDim_attention_swiglu_residual μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GeGLU blocks in any order, with identity skips, without normalization:**
the explicit reduction reaches the bound. -/
theorem reachesBound_attention_geglu_residual
    (μ : Measure (Params (Arch.attentionGated (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees gelu id H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees gelu id R e
          ∨ basisResidualGated sees gelu id R e)
      (fixedValueGated sees gelu id R) := by
  have h1 := isLosslessReduction_residualGated sees gelu R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  have h2 := card_fixedResidualGated sees gelu R id
  have h3 := ae_funDim_attention_geglu_residual μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and `tanh` blocks in any order, with identity skips, without
normalization:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_tanh_residual
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees Real.tanh id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees Real.tanh id H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees Real.tanh id R e
          ∨ basisResidualMlp sees Real.tanh id R e)
      (fixedValueMlp sees Real.tanh id R) := by
  have h1 := isLosslessReduction_residualMlp sees Real.tanh R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  have h2 := card_fixedResidualMlp sees Real.tanh R id
  have h3 := ae_funDim_attention_tanh_residual μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GELU blocks in any order, with identity skips, without normalization:**
the explicit reduction reaches the bound. -/
theorem reachesBound_attention_gelu_residual
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees gelu id H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees gelu id R e
          ∨ basisResidualMlp sees gelu id R e)
      (fixedValueMlp sees gelu id R) := by
  have h1 := isLosslessReduction_residualMlp sees gelu R μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  have h2 := card_fixedResidualMlp sees gelu R id
  have h3 := ae_funDim_attention_gelu_residual μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf analyticOnNhd_id h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and SwiGLU blocks in any order, without skips, under pre-RMSNorm with `ε >
0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_swiglu_skipless_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees silu (rmsNorm ε) R e
          ∨ basisSkiplessGatedRMS sees silu (rmsNorm ε) R e)
      (fixedValueGated sees silu (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_skiplessGated_rmsNorm sees silu R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  have h2 := card_fixedSkiplessGatedRMS sees silu R (rmsNorm ε)
  have h3 := ae_funDim_attention_swiglu_skipless_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GeGLU blocks in any order, without skips, under pre-RMSNorm with `ε >
0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_geglu_skipless_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees gelu (rmsNorm ε) R e
          ∨ basisSkiplessGatedRMS sees gelu (rmsNorm ε) R e)
      (fixedValueGated sees gelu (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_skiplessGated_rmsNorm sees gelu R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  have h2 := card_fixedSkiplessGatedRMS sees gelu R (rmsNorm ε)
  have h3 := ae_funDim_attention_geglu_skipless_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and `tanh` blocks in any order, without skips, under pre-RMSNorm with `ε >
0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_tanh_skipless_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees Real.tanh (rmsNorm ε) R e
          ∨ basisSkiplessMlpRMS sees Real.tanh (rmsNorm ε) R e)
      (fixedValueMlp sees Real.tanh (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_skiplessMlp_rmsNorm sees Real.tanh R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  have h2 := card_fixedSkiplessMlpRMS sees Real.tanh R (rmsNorm ε)
  have h3 := ae_funDim_attention_tanh_skipless_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GELU blocks in any order, without skips, under pre-RMSNorm with `ε >
0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_gelu_skipless_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees gelu (rmsNorm ε) R e
          ∨ basisSkiplessMlpRMS sees gelu (rmsNorm ε) R e)
      (fixedValueMlp sees gelu (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_skiplessMlp_rmsNorm sees gelu R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  have h2 := card_fixedSkiplessMlpRMS sees gelu R (rmsNorm ε)
  have h3 := ae_funDim_attention_gelu_skipless_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl t₁ t₂ h12 hs
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and SwiGLU blocks in any order, with identity skips, under pre-RMSNorm with
`ε > 0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_swiglu_residual_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees silu (rmsNorm ε) R e
          ∨ basisResidualGatedRMS sees silu (rmsNorm ε) R e)
      (fixedValueGated sees silu (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_residualGated_rmsNorm sees silu R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  have h2 := card_fixedResidualGatedRMS sees silu R (rmsNorm ε)
  have h3 := ae_funDim_attention_swiglu_residual_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GeGLU blocks in any order, with identity skips, under pre-RMSNorm with
`ε > 0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_geglu_residual_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees gelu (rmsNorm ε) R e
          ∨ basisResidualGatedRMS sees gelu (rmsNorm ε) R e)
      (fixedValueGated sees gelu (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_residualGated_rmsNorm sees gelu R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  have h2 := card_fixedResidualGatedRMS sees gelu R (rmsNorm ε)
  have h3 := ae_funDim_attention_geglu_residual_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and `tanh` blocks in any order, with identity skips, under pre-RMSNorm with
`ε > 0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_tanh_residual_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees Real.tanh (rmsNorm ε) R e
          ∨ basisResidualMlpRMS sees Real.tanh (rmsNorm ε) R e)
      (fixedValueMlp sees Real.tanh (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_residualMlp_rmsNorm sees Real.tanh R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  have h2 := card_fixedResidualMlpRMS sees Real.tanh R (rmsNorm ε)
  have h3 := ae_funDim_attention_tanh_residual_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **Attention blocks and GELU blocks in any order, with identity skips, under pre-RMSNorm with `ε
> 0`:** the explicit reduction reaches the bound. -/
theorem reachesBound_attention_gelu_residual_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ReachesBound (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees gelu (rmsNorm ε) R e
          ∨ basisResidualMlpRMS sees gelu (rmsNorm ε) R e)
      (fixedValueMlp sees gelu (rmsNorm ε) R) := by
  have h1 := isLosslessReduction_residualMlp_rmsNorm sees gelu R ε μ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm ε) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  have h2 := card_fixedResidualMlpRMS sees gelu R (rmsNorm ε)
  have h3 := ae_funDim_attention_gelu_residual_rmsNorm hε μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0
    t₁ t₂ h12 hs2 hs1
  refine reachesBound_of_card_of_decidable h1 hf (analyticOnNhd_rmsNorm hε) h2 ?_ h3
  simp only [Finset.mul_sum, mul_left_comm]

end Skips
