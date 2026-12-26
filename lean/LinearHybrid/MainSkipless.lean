import LinearHybrid.Layers.ChainedOld
import LinearHybrid.Layers.GatedChained
import LinearHybrid.Main
import LinearHybrid.Networks.Skipless

/-!
# Theorem 4 and Corollary 5

Paper, Theorem 4 (Hybrids without skips): "Let the values in every linear attention layer, and in
every softmax attention layer with an output gate, have at least `d` channels, all heads together.
For almost all weights, the functional dimension of a skipless network with the layers of Theorem 3
is `Params - (L+1) d² - layer symmetries` without normalization and `Params - (L+1) d (d - 1)/2 -
layer symmetries` under pre-RMSNorm."

Corollary 5 (What the skips add): "For these networks, identity skips raise the functional dimension
by exactly `L d²` without normalization and by exactly `L d (d - 1)/2` under pre-RMSNorm."

* `HybridLayer.chained`: every layer in the scope has the property `Chained`, from which the lower
  bound follows.
* `funDim_skipless_none`, `funDim_skipless_rms`: **Theorem 4.** The MLP layers may be of different
  kinds. As in Appendix A, the hidden states have the width `d ≥ 2`, inputs and outputs have at
  least this width, and the sequences have at least two tokens.
* `funDim_residual_eq_skipless`, `…_none`, `…_rms`: **Corollary 5.**
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

/-- Helper: a comparison of widths as one of the numbers of indices. -/
private theorem card_fin_le {k m : ℕ} (h : k ≤ m) :
    Fintype.card (Fin k) ≤ Fintype.card (Fin m) := by
  rwa [Fintype.card_fin, Fintype.card_fin]

/-- Helper: a lower bound on a width as one on the number of indices. -/
private theorem card_fin_le' {k m : ℕ} (h : k ≤ m) : k ≤ Fintype.card (Fin m) := by
  rwa [Fintype.card_fin]

/-- Helper: a width that is at least one gives an index. -/
private theorem nonempty_fin {m : ℕ} (h : 1 ≤ m) : Nonempty (Fin m) := ⟨⟨0, h⟩⟩

/-- Helper: at least `d` output channels in all heads together. -/
private theorem card_out_le {d H V : ℕ} (h : d ≤ H * V) :
    Fintype.card (Fin d) ≤ Fintype.card (Fin H × Fin V) := by
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

namespace HybridLayer

variable {T d : ℕ}

/-- Helper: the number of channels with a convolution. -/
private theorem card_chan_fin (G H K V : ℕ) :
    Fintype.card (Chan (Fin G) (Fin H) (Fin K) (Fin V)) = 2 * (G * K) + H * V := by
  simp only [card_chan, Fintype.card_fin]

/-- **The step of the induction for every layer in the scope,** which is what the lower bound of
Theorem 4 uses. -/
theorem chained (κ : HybridLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) (hw : κ.Wide d) :
    Chained (κ.spec T d) κ.sym := by
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have hd' : 2 ≤ Fintype.card (Fin d) := card_fin_le' hd
  have hd1 : 1 ≤ Fintype.card (Fin d) := card_fin_le' (by omega)
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨hdk, hdv, hc, hcT, hgrp, hq, hk, hε⟩ := h
    have hK0 : Nonempty (Fin dk) := nonempty_fin hdk
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have hF := Forget.perHead_rigid (d := Fin d) (H := Fin H) (K := Fin dk) hd1
    have hKa := deltaCore_analytic (n := T) (c := c) (V := Fin dv) (grp := grp) hq hk hF.analytic
    have h1 := Core.normed_rigid (gi := Prod.snd) hKa
      (deltaCore_normRigid (d := Fin d) hd' hc hcT hT hgrp hq hk hF) hε
    have h2 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dv) (grp := grp) hq hk
        (Forget.perHead_symmetric (H := Fin H) (K := Fin dk))) hε
    have h3 := Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_varies (n := T) (V := Fin dv) (grp := grp) (F := Forget.perHead (Fin H) (Fin dk))
        hd' hc hT hq hk fun _ _ _ _ => Real.exp_pos _) hε
    have h4 := gated_chained_of_spans (a := a) h2 h1 h3
      (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
        (Gate.full_spans (card_out_le hw)) (card_out_le hw)
    rw [card_chan_fin, Fintype.card_fin, add_zero, add_zero] at h4
    exact h4
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨hdh, hc, hcT, hr1, hr, hrH, hq, hk, hε⟩ := h
    have hK0 : Nonempty (Fin dh) := nonempty_fin hdh
    have hr' : r ≤ Fintype.card (Fin d) := card_fin_le' hr
    have hF := Forget.perChannel_rigid (d := Fin d) (H := Fin H) (K := Fin dh) hr1 hr'
      (by simpa only [Fintype.card_fin] using hrH)
    have hKa := deltaCore_analytic (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H))
      hq hk hF.analytic
    have h1 := Core.normed_rigid (gi := Prod.snd) hKa
      (deltaCore_normRigid (d := Fin d) hd' hc hcT hT Function.surjective_id hq hk hF) hε
    have h2 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H)) hq hk
        (Forget.perChannel_symmetric (H := Fin H) (K := Fin dh) hr')) hε
    have h3 := Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_varies (n := T) (V := Fin dh) (grp := (id : Fin H → Fin H))
        (F := Forget.perChannel r (Fin H) (Fin dh)) hd' hc hT hq hk
          fun _ _ _ _ => Real.exp_pos _) hε
    have hw' : d ≤ H * dh := hw
    have hV : Fintype.card (Fin d) ≤ Fintype.card (Fin H) * Fintype.card (Fin dh) := by
      simpa only [Fintype.card_fin] using hw'
    have h4 := Core.normed_sees (d := Fin d) (grp := Prod.fst) (gi := Prod.snd) hKa
      (deltaCore_sees (n := T) (V := Fin dh) (grp := (id : Fin H → Fin H))
        (F := Forget.perChannel r (Fin H) (Fin dh)) hc hq hk hV) hε
    have h5 := gated_chained_of_sees (a := .sigmoid) h2 h1 h3
      (Core.normed_causal deltaCore_causal) h4
        (Gate.lowRank_symmetric (d := Fin d) (J := Fin H × Fin dh) hr').analytic
          (Gate.lowRank_rigid hr1 hr' (by
            simpa only [Fintype.card_prod, Fintype.card_fin] using hrH)) (card_out_le hw)
    rw [card_chan_fin, Fintype.card_fin] at h5
    have h6 : (kimiLinear H c dh r εq εk ε).sym
        = 2 * (H * dh) + H * dh + r ^ 2 + dh + r ^ 2 := by
      simp only [sym, channels]
      ring
    rw [h6]
    exact h5
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨hdh, hc, hcT, hr1, hr, hrH, hq, hk, hε⟩ := h
    have hK0 : Nonempty (Fin dh) := nonempty_fin hdh
    have hr' : r ≤ Fintype.card (Fin d) := card_fin_le' hr
    have hF := Forget.bounded_rigid (d := Fin d) (H := Fin H) (K := Fin dh) hr1 hr'
      (by simpa only [Fintype.card_fin] using hrH)
    have hKa := deltaCore_analytic (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H))
      hq hk hF.analytic
    have h1 := Core.normed_rigid (gi := Prod.snd) hKa
      (deltaCore_normRigid (d := Fin d) hd' hc hcT hT Function.surjective_id hq hk hF) hε
    have h2 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H)) hq hk
        (Forget.bounded_symmetric (H := Fin H) (K := Fin dh) hr')) hε
    have h3 := Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_varies (n := T) (V := Fin dh) (grp := (id : Fin H → Fin H))
        (F := Forget.bounded r (Fin H) (Fin dh)) hd' hc hT hq hk
          fun _ _ _ _ => Real.exp_pos _) hε
    have h4 := gated_chained_of_spans (a := .sigmoid) h2 h1 h3
      (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dh)).analytic (Gate.full_rigid hd1)
        (Gate.full_spans (card_out_le hw)) (card_out_le hw)
    rw [card_chan_fin, Fintype.card_fin, Fintype.card_fin, add_zero] at h4
    have h5 : (kimiK3 H c dh r εq εk ε).sym = 2 * (H * dh) + H * dh + (r ^ 2 + H) + dh := by
      simp only [sym, channels]
      ring
    rw [h5]
    exact h4
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨hdk, hdv, hc, hcT, hgrp, hε⟩ := h
    have hK0 : Nonempty (Fin dk) := nonempty_fin hdk
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have hw' : d ≤ H * dv := hw
    have hV : Fintype.card (Fin d) ≤ Fintype.card (Fin H) * Fintype.card (Fin dv) := by
      simpa only [Fintype.card_fin] using hw'
    have h1 := gatedNorm_chained (a := .silu) (grp := fun hj : Fin H × Fin dv => grp hj.1)
      (mamba2Core_fixed (d := Fin d) (n := T) (c := c) (K := Fin dk) (V := Fin dv) (grp := grp))
        (mamba2Core_rigid (d := Fin d) (K := Fin dk) (V := Fin dv) hd' hc hcT hT hgrp)
          (mamba2Core_varies hd' hc hT) mamba2Core_causal (mamba2Core_sees hc hV)
            (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)) (Gate.full_rigid hd1)
              (card_out_le hw) hε
    rw [card_chan_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, add_zero] at h1
    exact h1
  | mamba3 H p u dv εq εk =>
    obtain ⟨hH, hdk, hdv, hdd, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have hR0 : Nonempty (RotChan (Fin p) (Fin u)) := Fintype.card_pos_iff.1 (by
      rw [card_rotChan, Fintype.card_fin, Fintype.card_fin]
      exact hdk)
    have h1 := gated_chained_of_spans (a := .silu) (mamba3Core_symmetric (d := Fin d) (n := T)
      (H := Fin H) (R := Fin p) (U := Fin u) (V := Fin dv) hq hk)
        (mamba3Core_rigid (d := Fin d) hT (by simpa only [Fintype.card_fin] using hdd) hq hk)
          (mamba3Core_varies hT) (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
            (Gate.full_rigid hd1) (Gate.full_spans (card_out_le hw)) (card_out_le hw)
    simp only [Fintype.card_fin, add_zero] at h1
    exact h1
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨hH, hdk, hdv, hdvd, hdd, hq, hk, hε⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have hR0 : Nonempty (RotChan (Fin p) (Fin u)) := Fintype.card_pos_iff.1 (by
      rw [card_rotChan, Fintype.card_fin, Fintype.card_fin]
      exact hdk)
    have h1 := Core.normed_rigid (gi := id) (mamba3Core_analytic (n := T) (H := Fin H) (R := Fin p)
      (U := Fin u) (V := Fin dv) hq hk) (mamba3Core_normRigid (d := Fin d) hT
        (by simpa only [Fintype.card_fin] using hdd) (card_fin_le hdvd) hq hk) hε
    have h2 := Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := id)
      (mamba3Core_fixed (n := T) (H := Fin H) (R := Fin p) (U := Fin u) (V := Fin dv) hq hk) hε
    have h3 := gated_chained_of_spans (a := .silu) h2 h1
      (Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := id) (mamba3Core_varies hT) hε)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
          (Gate.full_spans (card_out_le hw)) (card_out_le hw)
    simp only [Fintype.card_prod, Fintype.card_fin, add_zero] at h3
    have h4 : (mamba3Norm H p u dv εq εk ε).sym = p + u + 1 + H * dv := by
      simp only [sym]
      ring
    rw [h4]
    exact h3
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    obtain ⟨hH, hdv, hdh, hgrp, hT3, hϑ, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have h1 := gated_chained_of_spans (a := .sigmoid) (softmaxCore_symmetric (d := Fin d) (n := T)
      (R := Fin p) (U := Fin u) (V := Fin dv) (ϑ := ϑ) hgrp hq hk)
        (softmaxCore_rigid (d := Fin d) hgrp hT (fun ⟨i⟩ => hT3 (by have := i.2; omega)) hϑ
          (by simpa only [Fintype.card_fin] using hdh) hd1 hq hk) (softmaxCore_varies hT)
            (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
              (Gate.full_spans (card_out_le hw)) (card_out_le hw)
    simp only [Fintype.card_fin, add_zero] at h1
    exact h1
  | softmax H p u ϑ =>
    obtain ⟨-, hdh, hT3, hϑ⟩ := h
    have hw' : d ≤ H * (2 * p + u) := hw
    have h1 := softmaxLayer_chained (n := T) (d := Fin d) (H := Fin H) (R := Fin p) (U := Fin u) hd'
      hT (fun ⟨i⟩ => hT3 (by have := i.2; omega)) hϑ (by simpa only [Fintype.card_fin] using hdh)
        (by simpa only [Fintype.card_fin] using hw')
    simp only [Fintype.card_fin] at h1
    exact h1
  | tanh m => exact mlpLayer_tanh_chained hd' (Fin m) (card_fin_le h)
  | gelu m => exact mlpLayer_gelu_chained hd' (Fin m) (card_fin_le h)
  | swiglu m =>
    have h1 := gatedLayer_silu_chained (T := Fin T) hd' (Fin m) (card_fin_le h)
    rw [Fintype.card_fin] at h1
    exact h1
  | geglu m =>
    have h1 := gatedLayer_gelu_chained (T := Fin T) hd' (Fin m) (card_fin_le h)
    rw [Fintype.card_fin] at h1
    exact h1

end HybridLayer

/-! ### Theorem 4 -/

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer}

/-- **Theorem 4,** both cases in one statement: `χ` is `.none`, or `.rms ε` with an own constant `ε
ℓ > 0` for the RMSNorm of every layer and of the readout, and `χ.dim d` is `d²` or `d (d - 1)/2`. -/
theorem funDim_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (hybridSpec κ T d) χ) θ
        + ((L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym)
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have h1 := ae_funDimOf_skiplessFam_of_chained (hybridSpec κ T d) (fun ℓ => (κ ℓ).sym) χ hχ
    (card_fin_le hIn) (card_fin_le hOut) (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
      (fun ℓ => (κ ℓ).chained hd hT (hκ ℓ) (hw ℓ)) μ
  filter_upwards [h1] with θ h2
  rw [finrank_hybridParams, Fintype.card_fin] at h2
  exact h2

/-- **Theorem 4 without normalization.** "For almost all weights, the functional dimension of a
skipless network with the layers of Theorem 3 is `Params - (L+1) d² - layer symmetries` without
normalization." The right side is `Params`, the number of parameters. -/
theorem funDim_skipless_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (hybridSpec κ T d) .none) θ + (L + 1) * d ^ 2
        + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_skipless .none (fun _ => trivial) hT hd hIn hOut hκ hw μ] with θ h
  rw [← h, add_assoc]
  rfl

/-- **Theorem 4 under pre-RMSNorm.** "For almost all weights, the functional dimension of a skipless
network with the layers of Theorem 3 is […] `Params - (L+1) d (d - 1)/2 - layer symmetries` under
pre-RMSNorm." -/
theorem funDim_skipless_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (hybridSpec κ T d) (.rms ε)) θ
        + (L + 1) * (d * (d - 1) / 2) + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_skipless (.rms ε) hε hT hd hIn hOut hκ hw μ] with θ h
  rw [← h, add_assoc]
  rfl

/-! ### Corollary 5 -/

/-- **Corollary 5,** both cases in one statement: at almost all weights, the network with identity
skips has a functional dimension that is larger by exactly `L dim 𝔤` than that of the network
without skips with the same weights. -/
theorem funDim_residual_eq_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ
      = Skips.funDimOf (skiplessFam (hybridSpec κ T d) χ) θ + L * χ.dim d := by
  filter_upwards [funDim_hybrid χ hχ hT hd hIn hOut hκ μ,
    funDim_skipless χ hχ hT hd hIn hOut hκ hw μ] with θ h1 h2
  have h3 : (L + 1) * χ.dim d = L * χ.dim d + χ.dim d := by ring
  omega

/-- **Corollary 5 without normalization:** "identity skips raise the functional dimension by exactly
`L d²`." -/
theorem funDim_residual_eq_skipless_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) .none) θ
      = Skips.funDimOf (skiplessFam (hybridSpec κ T d) .none) θ + L * d ^ 2 :=
  funDim_residual_eq_skipless .none (fun _ => trivial) hT hd hIn hOut hκ hw μ

/-- **Corollary 5 under pre-RMSNorm:** "[…] and by exactly `L d (d - 1)/2` under pre-RMSNorm." -/
theorem funDim_residual_eq_skipless_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) (.rms ε)) θ
      = Skips.funDimOf (skiplessFam (hybridSpec κ T d) (.rms ε)) θ + L * (d * (d - 1) / 2) :=
  funDim_residual_eq_skipless (.rms ε) hε hT hd hIn hOut hκ hw μ

end LinearHybrid
