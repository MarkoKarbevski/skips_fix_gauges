import MoE.Reads

/-!
# Language models with mixtures of experts in which every token uses all experts

The layers are those of `Dense.lean`. A language model ends with a softmax, and every token of its
input is a word, so the rows of the input are one-hot.

* `funDim_residual_moe_softmax`, `funDim_skipless_moe_softmax`: **a softmax at the end,** for
  `d_out ≥ d + 1`: `d` more parameters are redundant, with and without skips.
* `funDimWords_residual_moe`: **one-hot inputs, with skips.** The first layer is causal softmax
  attention with `H d_h = d`, with or without rotary embeddings; the later layers are attention
  without an output gate, MLP layers and mixtures of experts, in any order. If the vocabulary is
  large enough, the functional dimension is `Params - dim 𝔤 - layer symmetries`, the value for real
  inputs.
* `funDimWords_skipless_moe`: **one-hot inputs, without skips:** it is
  `Params - d² - L dim 𝔤 - layer symmetries` for `L` layers.
* `funDimWords_moe_gain`: on one-hot inputs the skips raise the functional dimension by
  `d² + (L - 1) dim 𝔤`. Without normalization this is `L d²`.
* `funDimWords_residual_moe_of_gated`: one-hot inputs, with skips, when the first layer is a linear
  attention layer or a softmax attention layer with an output gate.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid MeasureTheory
open scoped Matrix.Norms.Elementwise

open private exists_output from LinearHybrid.MainWords

/-! ### A softmax at the end, real inputs -/

section Softmax

variable {T d dIn dOut L : ℕ} {κ : Fin L → MixLayer}

/-- **A softmax at the end, with skips:** `Params - d - dim 𝔤 - layer symmetries`. -/
theorem funDim_residual_moe_softmax (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d + 1 ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (residualFam (mixSpec κ T d) χ θ x)) θ
        + (d + (χ.dim d + ∑ ℓ, (κ ℓ).sym d))
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  obtain ⟨o, ho⟩ := exists_output (d := Fin d) (dOut := Fin dOut)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have h1 := ae_funDimOf_softmaxFam (residualRead (mixSpec κ T d) χ) o μ fun μ' _ =>
    ae_funDimOf_residualFam_of_isolated (mixSpec κ T d) (fun ℓ => (κ ℓ).sym d) χ hχ
      (card_fin_le hIn) ho (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
        (fun ℓ => (κ ℓ).isolated hd hT (hκ ℓ)) μ'
  filter_upwards [h1] with θ h2
  rw [finrank_mixParams, Fintype.card_fin] at h2
  exact h2

/-- **A softmax at the end, without skips:** `Params - d - (L+1) dim 𝔤 - layer symmetries`. -/
theorem funDim_skipless_moe_softmax (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d + 1 ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (skiplessFam (mixSpec κ T d) χ θ x)) θ
        + (d + ((L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym d))
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  obtain ⟨o, ho⟩ := exists_output (d := Fin d) (dOut := Fin dOut)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have h1 := ae_funDimOf_softmaxFam (skiplessRead (mixSpec κ T d) χ) o μ fun μ' _ =>
    ae_funDimOf_skiplessFam_of_chained (mixSpec κ T d) (fun ℓ => (κ ℓ).sym d) χ hχ
      (card_fin_le hIn) ho (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
        (fun ℓ => (κ ℓ).chained hd hT (hκ ℓ) (hw ℓ)) μ'
  filter_upwards [h1] with θ h2
  rw [finrank_mixParams, Fintype.card_fin] at h2
  exact h2

end Softmax

/-! ### The first layer -/

/-- **Causal softmax attention can be the first layer** of the theorems on one-hot inputs, if
`H d_h = d` and the sequences have at least two tokens, and three with rotary embeddings. -/
theorem nonempty_attentionFirst {T d H p u : ℕ} {ϑ : Fin p → ℝ} (hT : 2 ≤ T) (hp : 1 ≤ p → 3 ≤ T)
    (hϑ : Angles ϑ) (hH : H * (2 * p + u) = d) (hd : 2 ≤ d) :
    Nonempty (AttentionFirst ((MixLayer.hybrid (.softmax H p u ϑ)).spec T d)
      (MixLayer.readForm T d (.hybrid (.softmax H p u ϑ)) trivial)
      ((MixLayer.hybrid (.softmax H p u ϑ)).sym d)) := by
  have hc : Fintype.card (RotChan (Fin p) (Fin u)) = 2 * p + u := by
    rw [card_rotChan, Fintype.card_fin, Fintype.card_fin]
  have hne : Nonempty (RotChan (Fin p) (Fin u)) := by
    refine Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [← hH, ← hc, h0, Nat.mul_zero] at hd
    omega
  let K : Fin T → Fin T → Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ :=
    fun t s => rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m
  -- the last token sees two tokens before it, or the one before it if there are no rotations
  obtain ⟨t, s₁, s₂, h1, h2, ht1, ht2, hK1, hK2⟩ : ∃ t s₁ s₂ : Fin T, s₁ ≠ t ∧ s₂ ≠ t ∧ s₁ ≤ t
      ∧ s₂ ≤ t ∧ K t s₁ = rot ϑ ∧ K t s₂ = rot ϑ * rot ϑ := by
    have h1 : (⟨T - 2, by omega⟩ : Fin T) ≤ ⟨T - 1, by omega⟩ :=
      Fin.le_def.2 (by dsimp only; omega)
    have e1 : T - 1 - (T - 2) = 1 := by omega
    by_cases hp0 : 1 ≤ p
    · have hT3 := hp hp0
      have h2 : (⟨T - 3, by omega⟩ : Fin T) ≤ ⟨T - 1, by omega⟩ :=
        Fin.le_def.2 (by dsimp only; omega)
      have e2 : T - 1 - (T - 3) = 2 := by omega
      refine ⟨⟨T - 1, by omega⟩, ⟨T - 2, by omega⟩, ⟨T - 3, by omega⟩, ?_, ?_, h1, h2, ?_, ?_⟩
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · dsimp only [K]
        rw [kernel_eq_pow ϑ h1, e1, pow_one]
      · dsimp only [K]
        rw [kernel_eq_pow ϑ h2, e2, pow_two]
    · -- without rotations the kernel is `1`
      have hR' : IsEmpty (Fin p) := by
        rw [Nat.lt_one_iff.1 (not_le.1 hp0)]
        infer_instance
      refine ⟨⟨T - 1, by omega⟩, ⟨T - 2, by omega⟩, ⟨T - 2, by omega⟩, ?_, ?_, h1, h1, ?_, ?_⟩
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · dsimp only [K]
        rw [SoftmaxHead.rot_eq_one, SoftmaxHead.rot_eq_one]
      · dsimp only [K]
        rw [SoftmaxHead.rot_eq_one, SoftmaxHead.rot_eq_one, Matrix.one_mul]
  exact ⟨{
    sees := fun t s => s ≤ t
    refl := fun _ => le_rfl
    H := Fin H
    dh := RotChan (Fin p) (Fin u)
    K := K
    b := 0
    er := Equiv.refl _
    ew := Equiv.refl _
    f_eq := fun _ _ _ => rfl
    width := by rw [hc, Fintype.card_fin, Fintype.card_fin, hH]
    t := t
    s₁ := s₁
    s₂ := s₂
    ne₁ := h1
    ne₂ := h2
    sees₁ := ht1
    sees₂ := ht2
    R := rot ϑ
    unit := isUnit_rot ϑ
    kernel₁ := hK1
    kernel₂ := hK2
    kernel_ne := fun r s _ h => by
      have h2 := isUnit_rot (R := Fin p) (U := Fin u) fun m => ((r : ℝ) - (s : ℝ)) * ϑ m
      rw [show (rot fun m => ((r : ℝ) - (s : ℝ)) * ϑ m :
        Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ) = 0 from h,
        Matrix.det_zero] at h2
      exact not_isUnit_zero h2
    sym_eq := by
      show H * (u ^ 2 + 2 * p + (2 * p + u) ^ 2) = _
      rw [finrank_commute_rot_fixed hϑ, hc, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin] }⟩

/-! ### One-hot inputs -/

section Words

variable {T d L H p u : ℕ} {ϑ : Fin p → ℝ} {κ : Fin (L + 1) → MixLayer}

/-- The first layer of a network, from its name. -/
private theorem first_of_eq {κ₀ : MixLayer} (h0 : κ₀ = .hybrid (.softmax H p u ϑ))
    (hr : κ₀.Reads) (hT : 2 ≤ T) (hd : 2 ≤ d) (hκ : κ₀.InScope T d) (hH : H * (2 * p + u) = d) :
    Nonempty (AttentionFirst (κ₀.spec T d) (κ₀.readForm T d hr) (κ₀.sym d)) := by
  subst h0
  exact nonempty_attentionFirst hT hκ.2.2.1 hκ.2.2.2 hH hd

/-- **One-hot inputs, with skips:** if the vocabulary is large enough, the functional dimension is
`Params - dim 𝔤 - layer symmetries` at almost all weights, as on real inputs, and with a softmax at
the end it is smaller by `d`. There is one bound on the vocabulary for all numbers of outputs and
for both parts. -/
theorem funDimWords_residual_moe {ν : Normalization} (hν : ν.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, (κ ℓ).Reads)
    (h0 : κ 0 = .hybrid (.softmax H p u ϑ)) (hH : H * (2 * p + u) = d) :
    ∃ n₀ : ℕ, ∀ nVocab, n₀ ≤ nVocab →
      (∀ dOut, d ≤ dOut → ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut)
        (LayerWts (mixSpec κ T d)))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (residualFam (mixSpec κ T d) (constNorm (L + 1) ν)) θ
              + (ν.dim d + ∑ ℓ, (κ ℓ).sym d)
            = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut) ∧
      ∀ dOut, d + 1 ≤ dOut → ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut)
        (LayerWts (mixSpec κ T d)))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (fun θ x =>
              Skips.softmaxRows (residualFam (mixSpec κ T d) (constNorm (L + 1) ν) θ x)) θ
              + (d + (ν.dim d + ∑ ℓ, (κ ℓ).sym d))
            = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  obtain ⟨a⟩ := first_of_eq h0 (hr 0) hT hd (hκ 0) hH
  obtain ⟨n₀, h⟩ := exists_ae_funDimWords_residual (κ := mixSpec κ T d)
    (fun ℓ => (κ ℓ).readForm T d (hr ℓ)) hν (hd.trans_eq (Fintype.card_fin d).symm)
      (fun ℓ => (κ ℓ).sym d) (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
        (fun ℓ => (κ ℓ).isolated hd hT (hκ ℓ)) a
  refine ⟨n₀, fun nVocab hn => ?_⟩
  obtain ⟨h1, h2⟩ := h (Fin nVocab) (hn.trans_eq (Fintype.card_fin _).symm)
  refine ⟨fun dOut hOut μ _ => ?_, fun dOut hOut μ _ => ?_⟩
  · filter_upwards [h1 (Fin dOut) (card_fin_le hOut) μ] with θ hθ
    rw [finrank_mixParams, Fintype.card_fin] at hθ
    exact hθ
  · filter_upwards [h2 (Fin dOut) (by rw [Fintype.card_fin, Fintype.card_fin]; omega) μ] with θ hθ
    rw [finrank_mixParams, Fintype.card_fin] at hθ
    exact hθ

/-- **One-hot inputs, without skips:** with `L + 1` layers, if the vocabulary is large enough, the
functional dimension is `Params - d² - (L + 1) dim 𝔤 - layer symmetries` at almost all weights, and
with a softmax at the end it is smaller by `d`. -/
theorem funDimWords_skipless_moe {ν : Normalization} (hν : ν.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d) (hr : ∀ ℓ, (κ ℓ).Reads)
    (h0 : κ 0 = .hybrid (.softmax H p u ϑ)) (hH : H * (2 * p + u) = d) :
    ∃ n₀ : ℕ, ∀ nVocab, n₀ ≤ nVocab →
      (∀ dOut, d ≤ dOut → ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut)
        (LayerWts (mixSpec κ T d)))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (skiplessFam (mixSpec κ T d) (constNorm (L + 1) ν)) θ
              + (d ^ 2 + (L + 1) * ν.dim d + ∑ ℓ, (κ ℓ).sym d)
            = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut) ∧
      ∀ dOut, d + 1 ≤ dOut → ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut)
        (LayerWts (mixSpec κ T d)))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (fun θ x =>
              Skips.softmaxRows (skiplessFam (mixSpec κ T d) (constNorm (L + 1) ν) θ x)) θ
              + (d + (d ^ 2 + (L + 1) * ν.dim d + ∑ ℓ, (κ ℓ).sym d))
            = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  obtain ⟨a⟩ := first_of_eq h0 (hr 0) hT hd (hκ 0) hH
  obtain ⟨n₀, h⟩ := exists_ae_funDimWords_skipless (κ := mixSpec κ T d)
    (fun ℓ => (κ ℓ).readForm T d (hr ℓ)) hν (hd.trans_eq (Fintype.card_fin d).symm)
      (fun ℓ => (κ ℓ).sym d) (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
        (fun ℓ => (κ ℓ).chained hd hT (hκ ℓ) (hw ℓ)) a
  refine ⟨n₀, fun nVocab hn => ?_⟩
  obtain ⟨h1, h2⟩ := h (Fin nVocab) (hn.trans_eq (Fintype.card_fin _).symm)
  refine ⟨fun dOut hOut μ _ => ?_, fun dOut hOut μ _ => ?_⟩
  · filter_upwards [h1 (Fin dOut) (card_fin_le hOut) μ] with θ hθ
    rw [finrank_mixParams, Fintype.card_fin] at hθ
    exact hθ
  · filter_upwards [h2 (Fin dOut) (by rw [Fintype.card_fin, Fintype.card_fin]; omega) μ] with θ hθ
    rw [finrank_mixParams, Fintype.card_fin] at hθ
    exact hθ

/-- **The gain of the skips on one-hot inputs:** with `L + 1` layers, exactly `d² + L dim 𝔤`. -/
theorem funDimWords_moe_gain {ν : Normalization} (hν : ν.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d) (hr : ∀ ℓ, (κ ℓ).Reads)
    (h0 : κ 0 = .hybrid (.softmax H p u ϑ)) (hH : H * (2 * p + u) = d) :
    ∃ n₀ : ℕ, ∀ nVocab, n₀ ≤ nVocab → ∀ dOut, d ≤ dOut →
      ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut) (LayerWts (mixSpec κ T d))))
        [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (residualFam (mixSpec κ T d) (constNorm (L + 1) ν)) θ
          = funDimWords (skiplessFam (mixSpec κ T d) (constNorm (L + 1) ν)) θ
            + (d ^ 2 + L * ν.dim d) := by
  obtain ⟨n₁, h1⟩ := funDimWords_residual_moe hν hT hd hκ hr h0 hH
  obtain ⟨n₂, h2⟩ := funDimWords_skipless_moe hν hT hd hκ hw hr h0 hH
  refine ⟨max n₁ n₂, fun nVocab hn dOut hOut μ _ => ?_⟩
  filter_upwards [(h1 nVocab ((le_max_left _ _).trans hn)).1 dOut hOut μ,
    (h2 nVocab ((le_max_right _ _).trans hn)).1 dOut hOut μ] with θ h3 h4
  have h5 : (L + 1) * ν.dim d = L * ν.dim d + ν.dim d := by ring
  omega

/-- **One-hot inputs, with skips, when the first layer is a linear attention layer or a softmax
attention layer with an output gate** whose values have at least `d` channels. The other layers are
any layers of `Dense.lean` in their scope. -/
theorem funDimWords_residual_moe_of_gated (χ : HiddenNorm (L + 1)) (hχ : χ.Pos) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hκ : ∀ ℓ, (κ ℓ).InScope T d) {κ₀ : HybridLayer} (h0 : κ 0 = .hybrid κ₀)
    (hg : κ₀.IsGated) (hw : κ₀.Wide d) :
    ∃ n₀ : ℕ, ∀ nVocab, n₀ ≤ nVocab → ∀ dOut, d ≤ dOut →
      ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut) (LayerWts (mixSpec κ T d))))
        [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (residualFam (mixSpec κ T d) χ) θ + (χ.dim d + ∑ ℓ, (κ ℓ).sym d)
          = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have hw0 : ReadsWords (mixSpec κ T d 0) := by
    show ReadsWords ((κ 0).spec T d)
    have hs := hκ 0
    rw [h0] at hs ⊢
    exact κ₀.readsWords hd hT hs hg hw
  obtain ⟨n₀, h⟩ := exists_ae_funDimWords_residualFam (mixSpec κ T d) (fun ℓ => (κ ℓ).sym d) χ hχ
    (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ)) (fun ℓ => (κ ℓ).isolated hd hT (hκ ℓ)) hw0
  refine ⟨n₀, fun nVocab hn dOut hOut μ _ => ?_⟩
  filter_upwards [h (Fin nVocab) (hn.trans_eq (Fintype.card_fin _).symm) (Fin dOut)
    (card_fin_le hOut) μ] with θ hθ
  rw [finrank_mixParams, Fintype.card_fin] at hθ
  exact hθ

end Words

end MoE
