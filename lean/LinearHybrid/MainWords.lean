import LinearHybrid.MainSkipless
import LinearHybrid.Words.FirstLayer
import LinearHybrid.Words.Network

/-!
# Language models: Proposition 9 and Theorem 10

Paper, Proposition 9 (Softmax output): "For `d_out ≥ d + 1`, the values of Theorems 3 and 4 hold
with a softmax at the end, with `Params - d` in the place of `Params`."

Theorem 10 (One-hot inputs): "Let the first layer of a residual network of Theorem 3 be a linear
attention layer or a softmax attention layer with an output gate, whose values have at least `d`
channels, all heads together. If the vocabulary is large enough, with a bound that depends only on
`T`, `d`, the layers and the normalizations, then for almost all weights the functional dimension on
one-hot inputs is the value of Theorem 3. With a softmax at the end and `d_out ≥ d + 1`, it is
smaller by `d`."

The MLP layers may be of different kinds. As in Appendix A, the hidden states have the width
`d ≥ 2`, the outputs have at least this width, and the sequences have at least two tokens.

* `funDim_hybrid_softmax`, `funDim_skipless_softmax`: **Proposition 9,** for the two theorems, with
  the forms `…_none` and `…_rms` for the two cases.
* `HybridLayer.IsGated`: the layers that Theorem 10 allows as the first one;
  `HybridLayer.readsWords`: they have the property that its proof needs.
* `funDimWords_hybrid`, `funDimWords_hybrid_none`, `funDimWords_hybrid_rms`: **Theorem 10.** The
  functional dimension on one-hot inputs is `funDimWords`, the rank of the Jacobian of the outputs
  on all sequences of `T` words, and the number `n_vocab` of words is the width of the input. There
  is one bound on the vocabulary for all numbers of outputs and for both parts of the theorem.
* `funDimWords_eq_funDimOf_hybrid`: the functional dimension on one-hot inputs is that on real
  inputs.
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

/-! ### Helpers: networks that end with the readout -/

section Readout

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-- What the readout of a residual network reads, as a function of `E` and the weights of the
layers. -/
noncomputable def residualRead (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (p : Matrix dIn d ℝ × LayerWts κ) (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  χ.map (Fin.last L) (residualHidden (lyr κ p.2) χ.map (x * p.1) (Fin.last L))

/-- What the readout of a network without skips reads. -/
noncomputable def skiplessRead (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (p : Matrix dIn d ℝ × LayerWts κ) (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  χ.map (Fin.last L) (skiplessHidden (lyr κ p.2) χ.map (x * p.1) (Fin.last L))

/-- If there are more than `d` outputs, there is an output `o`, and at least `d` others. -/
private theorem exists_output (hOut : Fintype.card d < Fintype.card dOut) [DecidableEq dOut] :
    ∃ o : dOut, Fintype.card d ≤ Fintype.card {j : dOut // j ≠ o} := by
  obtain ⟨o⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  exact ⟨o, by omega⟩

end Readout

/-! ### Proposition 9 -/

section Softmax

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer}

/-- **Proposition 9 for Theorem 3,** both cases in one statement: with a softmax at the end, `d`
more parameters are redundant. -/
theorem funDim_hybrid_softmax (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d + 1 ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (residualFam (hybridSpec κ T d) χ θ x)) θ
        + (d + (χ.dim d + ∑ ℓ, (κ ℓ).sym))
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  obtain ⟨o, ho⟩ := exists_output (d := Fin d) (dOut := Fin dOut)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have h1 := ae_funDimOf_softmaxFam (residualRead (hybridSpec κ T d) χ) o μ fun μ' _ =>
    ae_funDimOf_residualFam_of_isolated (hybridSpec κ T d) (fun ℓ => (κ ℓ).sym) χ hχ
      (card_fin_le hIn) ho (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
        (fun ℓ => (κ ℓ).isolated hd hT (hκ ℓ)) μ'
  filter_upwards [h1] with θ h2
  rw [finrank_hybridParams, Fintype.card_fin] at h2
  exact h2

/-- **Proposition 9 for Theorem 3 without normalization:** the functional dimension is
`(Params - d) - d² - layer symmetries`. The right side is `Params`, the number of parameters. -/
theorem funDim_hybrid_softmax_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d + 1 ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (residualFam (hybridSpec κ T d) .none θ x)) θ
        + d + d ^ 2 + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_hybrid_softmax .none (fun _ => trivial) hT hd hIn hOut hκ μ] with θ h
  rw [← h, add_assoc, add_assoc]
  rfl

/-- **Proposition 9 for Theorem 3 under pre-RMSNorm:** the functional dimension is
`(Params - d) - d (d - 1)/2 - layer symmetries`. -/
theorem funDim_hybrid_softmax_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d + 1 ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (residualFam (hybridSpec κ T d) (.rms ε) θ x)) θ
        + d + d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_hybrid_softmax (.rms ε) hε hT hd hIn hOut hκ μ] with θ h
  rw [← h, add_assoc, add_assoc]
  rfl

/-- **Proposition 9 for Theorem 4,** both cases in one statement. -/
theorem funDim_skipless_softmax (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d + 1 ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (skiplessFam (hybridSpec κ T d) χ θ x)) θ
        + (d + ((L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym))
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  obtain ⟨o, ho⟩ := exists_output (d := Fin d) (dOut := Fin dOut)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  have h1 := ae_funDimOf_softmaxFam (skiplessRead (hybridSpec κ T d) χ) o μ fun μ' _ =>
    ae_funDimOf_skiplessFam_of_chained (hybridSpec κ T d) (fun ℓ => (κ ℓ).sym) χ hχ
      (card_fin_le hIn) ho (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
        (fun ℓ => (κ ℓ).chained hd hT (hκ ℓ) (hw ℓ)) μ'
  filter_upwards [h1] with θ h2
  rw [finrank_hybridParams, Fintype.card_fin] at h2
  exact h2

/-- **Proposition 9 for Theorem 4 without normalization:** the functional dimension is
`(Params - d) - (L+1) d² - layer symmetries`. -/
theorem funDim_skipless_softmax_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d + 1 ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (skiplessFam (hybridSpec κ T d) .none θ x)) θ
        + d + (L + 1) * d ^ 2 + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_skipless_softmax .none (fun _ => trivial) hT hd hIn hOut hκ hw μ] with θ h
  rw [← h, add_assoc, add_assoc]
  rfl

/-- **Proposition 9 for Theorem 4 under pre-RMSNorm:** the functional dimension is
`(Params - d) - (L+1) d (d - 1)/2 - layer symmetries`. -/
theorem funDim_skipless_softmax_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d + 1 ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) (Fin dIn) ℝ) =>
        Skips.softmaxRows (skiplessFam (hybridSpec κ T d) (.rms ε) θ x)) θ
        + d + (L + 1) * (d * (d - 1) / 2) + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_skipless_softmax (.rms ε) hε hT hd hIn hOut hκ hw μ] with θ h
  rw [← h, add_assoc, add_assoc]
  rfl

end Softmax

/-! ### Theorem 10 -/

namespace HybridLayer

/-- **The layers that Theorem 10 allows as the first one:** "a linear attention layer or a softmax
attention layer with an output gate". -/
def IsGated : HybridLayer → Prop
  | gatedDeltaNet .. => True
  | kimiLinear .. => True
  | kimiK3 .. => True
  | mamba2 .. => True
  | mamba3 .. => True
  | mamba3Norm .. => True
  | gatedSoftmax .. => True
  | softmax .. => False
  | tanh _ => False
  | gelu _ => False
  | swiglu _ => False
  | geglu _ => False

variable {T d : ℕ}

/-- Helper: at least `d` output channels in all heads together. -/
private theorem card_channels_le {H V : ℕ} (h : d ≤ H * V) :
    Fintype.card (Fin d) ≤ Fintype.card (Fin H × Fin V) := by
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- **These layers can read words,** if their values have at least `d` channels, all heads
together. -/
theorem readsWords (κ : HybridLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) (hg : κ.IsGated)
    (hw : κ.Wide d) : ReadsWords (κ.spec T d) := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  have hd' : 2 ≤ Fintype.card (Fin d) := card_fin_le' hd
  have hd1 : 1 ≤ Fintype.card (Fin d) := card_fin_le' (by omega)
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨hdk, hdv, hc, hcT, hgrp, hq, hk, hε⟩ := h
    have hK0 : Nonempty (Fin dk) := nonempty_fin hdk
    have h1 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dv) (grp := grp) hq hk
        (Forget.perHead_symmetric (H := Fin H) (K := Fin dk))) hε
    have h2 := Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_varies (n := T) (V := Fin dv) (grp := grp) (F := Forget.perHead (Fin H) (Fin dk))
        hd' hc hT hq hk fun _ _ _ _ => Real.exp_pos _) hε
    exact gated_readsWords (a := a) h1.analytic h2
      (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
        (Or.inl (Gate.full_spans (card_channels_le hw))) hd' (card_channels_le hw)
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨hdh, hc, hcT, hr1, hr, hrH, hq, hk, hε⟩ := h
    have hK0 : Nonempty (Fin dh) := nonempty_fin hdh
    have hr' : r ≤ Fintype.card (Fin d) := card_fin_le' hr
    have hF := Forget.perChannel_symmetric (d := Fin d) (H := Fin H) (K := Fin dh) hr'
    have h1 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H)) hq hk hF) hε
    have h2 := Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_varies (n := T) (V := Fin dh) (grp := (id : Fin H → Fin H))
        (F := Forget.perChannel r (Fin H) (Fin dh)) hd' hc hT hq hk
          fun _ _ _ _ => Real.exp_pos _) hε
    have h3 := deltaCore_normed_centered (n := T) (c := c) (d := Fin d) (V := Fin dh)
      (grp := (id : Fin H → Fin H)) (by omega) hc hq hk hF.analytic hε (card_channels_le hw)
    exact gated_readsWords (a := .sigmoid) h1.analytic h2
      (Gate.lowRank_symmetric (d := Fin d) (J := Fin H × Fin dh) hr').analytic
        (Gate.lowRank_rigid hr1 hr' (by
          simpa only [Fintype.card_prod, Fintype.card_fin] using hrH)) (Or.inr h3) hd'
            (card_channels_le hw)
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨hdh, hc, hcT, hr1, hr, hrH, hq, hk, hε⟩ := h
    have hK0 : Nonempty (Fin dh) := nonempty_fin hdh
    have hr' : r ≤ Fintype.card (Fin d) := card_fin_le' hr
    have h1 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H)) hq hk
        (Forget.bounded_symmetric (H := Fin H) (K := Fin dh) hr')) hε
    have h2 := Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_varies (n := T) (V := Fin dh) (grp := (id : Fin H → Fin H))
        (F := Forget.bounded r (Fin H) (Fin dh)) hd' hc hT hq hk
          fun _ _ _ _ => Real.exp_pos _) hε
    exact gated_readsWords (a := .sigmoid) h1.analytic h2
      (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dh)).analytic (Gate.full_rigid hd1)
        (Or.inl (Gate.full_spans (card_channels_le hw))) hd' (card_channels_le hw)
  | mamba2 H G c dk dv grp ε =>
    have hs := (hasSymmetries (.mamba2 H G c dk dv grp ε) hd hT h).analytic
    obtain ⟨hdk, hdv, hc, hcT, hgrp, hε⟩ := h
    have hK0 : Nonempty (Fin dk) := nonempty_fin hdk
    exact gatedNorm_readsWords (a := .silu) (grp := fun hj : Fin H × Fin dv => grp hj.1)
      (mamba2Core_analytic (n := T)) (mamba2Core_varies hd' hc hT)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
          (Or.inl (Gate.full_spans (card_channels_le hw))) hd' (card_channels_le hw) hε hs
            mamba2Core_const_ne_zero
  | mamba3 H p u dv εq εk =>
    obtain ⟨hH, hdk, hdv, hdd, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hR0 : Nonempty (RotChan (Fin p) (Fin u)) := Fintype.card_pos_iff.1 (by
      rw [card_rotChan, Fintype.card_fin, Fintype.card_fin]
      exact hdk)
    exact gated_readsWords (a := .silu) (mamba3Core_analytic (n := T) (H := Fin H) (R := Fin p)
      (U := Fin u) (V := Fin dv) hq hk) (mamba3Core_varies hT)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
          (Or.inl (Gate.full_spans (card_channels_le hw))) hd' (card_channels_le hw)
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨hH, hdk, hdv, hdvd, hdd, hq, hk, hε⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hR0 : Nonempty (RotChan (Fin p) (Fin u)) := Fintype.card_pos_iff.1 (by
      rw [card_rotChan, Fintype.card_fin, Fintype.card_fin]
      exact hdk)
    have h1 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := id)
      (mamba3Core_fixed (n := T) (H := Fin H) (R := Fin p) (U := Fin u) (V := Fin dv) hq hk) hε
    exact gated_readsWords (a := .silu) h1.analytic
      (Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := id) (mamba3Core_varies hT) hε)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
          (Or.inl (Gate.full_spans (card_channels_le hw))) hd' (card_channels_le hw)
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    obtain ⟨hH, hdv, hdh, hgrp, hT3, hϑ, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    exact gated_readsWords (a := .sigmoid) (softmaxCore_analytic (n := T) (R := Fin p)
      (U := Fin u) (V := Fin dv) (grp := grp) (ϑ := ϑ) hq hk) (softmaxCore_varies hT)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
          (Or.inl (Gate.full_spans (card_channels_le hw))) hd' (card_channels_le hw)
  | softmax H p u ϑ => exact hg.elim
  | tanh m => exact hg.elim
  | gelu m => exact hg.elim
  | swiglu m => exact hg.elim
  | geglu m => exact hg.elim

end HybridLayer

section OneHot

variable {T d L : ℕ} {κ : Fin (L + 1) → HybridLayer}

/-- **Theorem 10,** both cases of the normalization in one statement: `χ` is `.none` or `.rms ε`,
and `χ.dim d` is `d²` or `d (d - 1)/2`. The number `n₀` depends only on `T`, `d`, the layers `κ` and
their normalizations `χ`. For every vocabulary of at least `n₀` words and for almost all weights,
the functional dimension on one-hot inputs is the value of Theorem 3, and with a softmax at the end
it is smaller by `d`. -/
theorem funDimWords_hybrid (χ : HiddenNorm (L + 1)) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hg : (κ 0).IsGated) (hw : (κ 0).Wide d) :
    ∃ n₀ : ℕ, ∀ nVocab dOut : ℕ, n₀ ≤ nVocab →
      ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut) (LayerWts (hybridSpec κ T d))))
        [μ.IsAddHaarMeasure],
        (d ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (residualFam (hybridSpec κ T d) χ) θ
            + (χ.dim d + ∑ ℓ, (κ ℓ).sym)
          = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut)
        ∧ (d + 1 ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (fun θ (x : Matrix (Fin T) (Fin nVocab) ℝ) =>
              Skips.softmaxRows (residualFam (hybridSpec κ T d) χ θ x)) θ
            + (d + (χ.dim d + ∑ ℓ, (κ ℓ).sym))
          = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut) := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  obtain ⟨n₀, hn₀⟩ := exists_ae_funDimWords_residualFam (hybridSpec κ T d) (fun ℓ => (κ ℓ).sym) χ hχ
    (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ)) (fun ℓ => (κ ℓ).isolated hd hT (hκ ℓ))
      ((κ 0).readsWords hd hT (hκ 0) hg hw)
  refine ⟨n₀, fun nVocab dOut hn μ _ => ⟨fun hOut => ?_, fun hOut => ?_⟩⟩
  · filter_upwards [hn₀ (Fin nVocab) (by rwa [Fintype.card_fin]) (Fin dOut) (card_fin_le hOut) μ]
      with θ h
    rw [finrank_hybridParams, Fintype.card_fin] at h
    exact h
  · obtain ⟨o, ho⟩ := exists_output (d := Fin d) (dOut := Fin dOut)
      (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    have h1 := ae_funDimWords_softmaxFam (residualRead (hybridSpec κ T d) χ) o μ fun μ' _ =>
      hn₀ (Fin nVocab) (by rwa [Fintype.card_fin]) {j : Fin dOut // j ≠ o} ho μ'
    filter_upwards [h1] with θ h2
    rw [finrank_hybridParams, Fintype.card_fin] at h2
    exact h2

/-- **Theorem 10 without normalization.** "If the vocabulary is large enough, […] then for almost
all weights the functional dimension on one-hot inputs is the value of Theorem 3", `Params - d² -
layer symmetries`. "With a softmax at the end and `d_out ≥ d + 1`, it is smaller by `d`." -/
theorem funDimWords_hybrid_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (hg : (κ 0).IsGated) (hw : (κ 0).Wide d) :
    ∃ n₀ : ℕ, ∀ nVocab dOut : ℕ, n₀ ≤ nVocab →
      ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut) (LayerWts (hybridSpec κ T d))))
        [μ.IsAddHaarMeasure],
        (d ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (residualFam (hybridSpec κ T d) .none) θ
            + d ^ 2 + ∑ ℓ, (κ ℓ).sym
          = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut)
        ∧ (d + 1 ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (fun θ (x : Matrix (Fin T) (Fin nVocab) ℝ) =>
              Skips.softmaxRows (residualFam (hybridSpec κ T d) .none θ x)) θ
            + d + d ^ 2 + ∑ ℓ, (κ ℓ).sym
          = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut) := by
  obtain ⟨n₀, hn₀⟩ := funDimWords_hybrid (κ := κ) .none (fun _ => trivial) hT hd hκ hg hw
  refine ⟨n₀, fun nVocab dOut hn μ _ => ⟨fun hOut => ?_, fun hOut => ?_⟩⟩
  · filter_upwards [(hn₀ nVocab dOut hn μ).1 hOut] with θ h
    rw [← h, add_assoc]
    rfl
  · filter_upwards [(hn₀ nVocab dOut hn μ).2 hOut] with θ h
    rw [← h, add_assoc, add_assoc]
    rfl

/-- **Theorem 10 under pre-RMSNorm:** the value of Theorem 3 is `Params - d (d - 1)/2 - layer
symmetries`. -/
theorem funDimWords_hybrid_rms {ε : Fin (L + 1 + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hg : (κ 0).IsGated) (hw : (κ 0).Wide d) :
    ∃ n₀ : ℕ, ∀ nVocab dOut : ℕ, n₀ ≤ nVocab →
      ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut) (LayerWts (hybridSpec κ T d))))
        [μ.IsAddHaarMeasure],
        (d ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (residualFam (hybridSpec κ T d) (.rms ε)) θ
            + d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut)
        ∧ (d + 1 ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (fun θ (x : Matrix (Fin T) (Fin nVocab) ℝ) =>
              Skips.softmaxRows (residualFam (hybridSpec κ T d) (.rms ε) θ x)) θ
            + d + d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          = nVocab * d + ∑ ℓ, (κ ℓ).params d + d * dOut) := by
  obtain ⟨n₀, hn₀⟩ := funDimWords_hybrid (κ := κ) (.rms ε) hε hT hd hκ hg hw
  refine ⟨n₀, fun nVocab dOut hn μ _ => ⟨fun hOut => ?_, fun hOut => ?_⟩⟩
  · filter_upwards [(hn₀ nVocab dOut hn μ).1 hOut] with θ h
    rw [← h, add_assoc]
    rfl
  · filter_upwards [(hn₀ nVocab dOut hn μ).2 hOut] with θ h
    rw [← h, add_assoc, add_assoc]
    rfl

/-- **Words see as much as real inputs:** for every vocabulary that is large enough and for almost
all weights, the functional dimension on one-hot inputs is the functional dimension, the largest
rank of the Jacobian over all batches of real inputs. -/
theorem funDimWords_eq_funDimOf_hybrid (χ : HiddenNorm (L + 1)) (hχ : χ.Pos) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hg : (κ 0).IsGated) (hw : (κ 0).Wide d) :
    ∃ n₀ : ℕ, ∀ nVocab dOut : ℕ, n₀ ≤ nVocab → d ≤ dOut →
      ∀ (μ : Measure (NetParams (Fin d) (Fin nVocab) (Fin dOut) (LayerWts (hybridSpec κ T d))))
        [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (residualFam (hybridSpec κ T d) χ) θ
          = Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ := by
  obtain ⟨n₀, hn₀⟩ := funDimWords_hybrid (κ := κ) χ hχ hT hd hκ hg hw
  refine ⟨max n₀ d, fun nVocab dOut hn hOut μ _ => ?_⟩
  filter_upwards [(hn₀ nVocab dOut ((le_max_left _ _).trans hn) μ).1 hOut,
    funDim_hybrid χ hχ hT hd ((le_max_right _ _).trans hn) hOut hκ μ] with θ h1 h2
  omega

end OneHot

end LinearHybrid
