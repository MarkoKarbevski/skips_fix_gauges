import LinearHybrid.HybridLayer
import HyperLatent.PaperForms

/-!
# Theorem 3

Paper, Theorem 3 (Functional dimension of hybrids): "Let the layers of a residual network be Gated
DeltaNet, Kimi Delta Attention, Mamba-2, Mamba-3, softmax attention with or without an output gate,
or MLP layers of one kind, `tanh`, GELU, SwiGLU or GeGLU, in any number and order (Appendix A). For
almost all weights, its functional dimension is `Params - d² - layer symmetries` without
normalization and `Params - d (d - 1)/2 - layer symmetries` under pre-RMSNorm."

A network is given by its layers `κ ℓ` (`HybridLayer`). Its weights are a point `θ` of the space
`NetParams`, the functional dimension at `θ` is `Skips.funDimOf F θ`, the largest rank of the
Jacobian of `θ ↦ (F θ x_1, …, F θ x_m)` over all finite batches of inputs, and "for almost all
weights" is `∀ᵐ θ ∂μ` for any additive Haar measure `μ` on the weights, such as the Lebesgue
measure.

* `HybridLayer.hasSymmetries`, `HybridLayer.isolated`: every layer in the scope has the two
  properties from which the theorem follows, the symmetries for the upper bound and `Isolated` for
  the lower bound.
* `HybridLayer.finrank_wt`: the number of parameters of a layer.
* `funDim_hybrid_none`, `funDim_hybrid_rms`: **Theorem 3.** The MLP layers may be of different
  kinds. As in Appendix A, the hidden states have the width `d ≥ 2`, inputs and outputs have at
  least this width, and the sequences have at least two tokens.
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

namespace HybridLayer

variable {T d : ℕ}

/-- Helper: the number of channels with a convolution. -/
private theorem card_chan_fin (G H K V : ℕ) :
    Fintype.card (Chan (Fin G) (Fin H) (Fin K) (Fin V)) = 2 * (G * K) + H * V := by
  simp only [card_chan, Fintype.card_fin]

/-- **The symmetries of every layer in the scope,** as the upper bound uses them. -/
theorem hasSymmetries (κ : HybridLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) :
    (κ.spec T d).HasSymmetries κ.sym := by
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨-, -, -, -, -, hq, hk, hε⟩ := h
    have h1 := Core.normed_symmetric (grp := Prod.fst) (gi := Prod.snd) (deltaCore_fixed
      (d := Fin d) (n := T) (c := c) (K := Fin dk) (V := Fin dv) (grp := grp) hq hk
        (Forget.perHead_symmetric (H := Fin H) (K := Fin dk))) hε
    have h2 := gated_hasSymmetries (a := a) h1 (Gate.full_symmetric (J := Fin H × Fin dv))
    rw [card_chan_fin, Fintype.card_fin, add_zero, add_zero] at h2
    exact h2
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨-, -, -, -, hr, -, hq, hk, hε⟩ := h
    have h1 := Core.normed_symmetric (grp := Prod.fst) (gi := Prod.snd) (deltaCore_fixed
      (d := Fin d) (n := T) (c := c) (K := Fin dh) (V := Fin dh) (grp := id) hq hk
        (Forget.perChannel_symmetric (H := Fin H) (K := Fin dh) (card_fin_le' hr))) hε
    have h2 := gated_hasSymmetries (a := .sigmoid) h1
      (Gate.lowRank_symmetric (J := Fin H × Fin dh) (card_fin_le' hr))
    rw [card_chan_fin, Fintype.card_fin] at h2
    have h3 : (kimiLinear H c dh r εq εk ε).sym
        = 2 * (H * dh) + H * dh + r ^ 2 + dh + r ^ 2 := by
      simp only [sym, channels]
      ring
    rw [h3]
    exact h2
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨-, -, -, -, hr, -, hq, hk, hε⟩ := h
    have h1 := Core.normed_symmetric (grp := Prod.fst) (gi := Prod.snd) (deltaCore_fixed
      (d := Fin d) (n := T) (c := c) (K := Fin dh) (V := Fin dh) (grp := id) hq hk
        (Forget.bounded_symmetric (H := Fin H) (K := Fin dh) (card_fin_le' hr))) hε
    have h2 := gated_hasSymmetries (a := .sigmoid) h1 (Gate.full_symmetric (J := Fin H × Fin dh))
    rw [card_chan_fin, Fintype.card_fin, Fintype.card_fin, add_zero] at h2
    have h3 : (kimiK3 H c dh r εq εk ε).sym = 2 * (H * dh) + H * dh + (r ^ 2 + H) + dh := by
      simp only [sym, channels]
      ring
    rw [h3]
    exact h2
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨-, -, -, -, -, hε⟩ := h
    have h1 := gatedNorm_hasSymmetries (a := .silu) (mamba2Core_fixed (d := Fin d) (n := T)
      (c := c) (K := Fin dk) (V := Fin dv) (grp := grp)) (Gate.full_symmetric (J := Fin H × Fin dv))
        (grp := fun hj => grp hj.1) hε
    rw [card_chan_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, add_zero] at h1
    exact h1
  | mamba3 H p u dv εq εk =>
    obtain ⟨hH, -, -, -, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have h1 := gated_hasSymmetries (a := .silu) (mamba3Core_symmetric (d := Fin d) (n := T)
      (H := Fin H) (R := Fin p) (U := Fin u) (V := Fin dv) hq hk)
        (Gate.full_symmetric (J := Fin H × Fin dv))
    simp only [Fintype.card_fin, add_zero] at h1
    exact h1
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨hH, -, -, -, -, hq, hk, hε⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have h1 := Core.normed_symmetric (grp := Prod.fst) (gi := id) (mamba3Core_fixed (d := Fin d)
      (n := T) (H := Fin H) (R := Fin p) (U := Fin u) (V := Fin dv) hq hk) hε
    have h2 := gated_hasSymmetries (a := .silu) h1 (Gate.full_symmetric (J := Fin H × Fin dv))
    simp only [Fintype.card_prod, Fintype.card_fin, add_zero] at h2
    have h3 : (mamba3Norm H p u dv εq εk ε).sym = p + u + 1 + H * dv := by
      simp only [sym]
      ring
    rw [h3]
    exact h2
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    obtain ⟨hH, -, -, hgrp, -, -, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have h1 := gated_hasSymmetries (a := .sigmoid) (softmaxCore_symmetric (d := Fin d) (n := T)
      (R := Fin p) (U := Fin u) (V := Fin dv) (ϑ := ϑ) hgrp hq hk)
        (Gate.full_symmetric (J := Fin H × Fin dv))
    simp only [Fintype.card_fin, add_zero] at h1
    exact h1
  | softmax H p u ϑ =>
    obtain ⟨-, hdh, -, hϑ⟩ := h
    have h1 := softmaxLayer_hasSymmetries (n := T) (d := Fin d) (H := Fin H) (R := Fin p)
      (U := Fin u) hϑ (by simpa only [Fintype.card_fin] using hdh)
    simp only [Fintype.card_fin] at h1
    exact h1
  | tanh m =>
    exact LayerKind.hasSymmetries (.tanh (Fin m)) (card_fin_le' hd) (⟨0, by omega⟩ : Fin T)
      (card_fin_le h)
  | gelu m =>
    exact LayerKind.hasSymmetries (.gelu (Fin m)) (card_fin_le' hd) (⟨0, by omega⟩ : Fin T)
      (card_fin_le h)
  | swiglu m =>
    have h1 := LayerKind.hasSymmetries (.swiglu (Fin m)) (card_fin_le' hd) (⟨0, by omega⟩ : Fin T)
      (card_fin_le h)
    rw [show (LayerKind.swiglu (Fin m) : LayerKind (Fin T)).sym = m from Fintype.card_fin m] at h1
    exact h1
  | geglu m =>
    have h1 := LayerKind.hasSymmetries (.geglu (Fin m)) (card_fin_le' hd) (⟨0, by omega⟩ : Fin T)
      (card_fin_le h)
    rw [show (LayerKind.geglu (Fin m) : LayerKind (Fin T)).sym = m from Fintype.card_fin m] at h1
    exact h1

/-- **Every layer in the scope can be isolated,** which is what the lower bound uses. For the linear
attention layers and for softmax attention with an output gate this is what the lower bound needs of
Lemma 7: the input of the layer does not move, the weights are special ones, and only the dimension
of the space of directions is bounded. For the other layers it follows from the steps "Hidden units"
and "Heads" of the companion paper. -/
theorem isolated (κ : HybridLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) :
    Isolated (κ.spec T d) κ.sym := by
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
    have h2 := gated_isolated (a := a) (Core.normed_symmetric (d := Fin d) (gi := Prod.snd)
      (deltaCore_fixed (c := c) hq hk Forget.perHead_symmetric) hε).analytic
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic h1 (Gate.full_rigid hd1)
    rw [card_chan_fin, Fintype.card_fin, add_zero, add_zero] at h2
    exact h2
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
    have h2 := gated_isolated (a := .sigmoid) (Core.normed_symmetric (d := Fin d) (gi := Prod.snd)
      (deltaCore_fixed (c := c) hq hk (Forget.perChannel_symmetric hr')) hε).analytic
        (Gate.lowRank_symmetric (d := Fin d) (J := Fin H × Fin dh) hr').analytic h1
          (Gate.lowRank_rigid hr1 hr' (by
            simpa only [Fintype.card_prod, Fintype.card_fin] using hrH))
    rw [card_chan_fin, Fintype.card_fin] at h2
    have h3 : (kimiLinear H c dh r εq εk ε).sym
        = 2 * (H * dh) + H * dh + r ^ 2 + dh + r ^ 2 := by
      simp only [sym, channels]
      ring
    rw [h3]
    exact h2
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
    have h2 := gated_isolated (a := .sigmoid) (Core.normed_symmetric (d := Fin d) (gi := Prod.snd)
      (deltaCore_fixed (c := c) hq hk (Forget.bounded_symmetric hr')) hε).analytic
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dh)).analytic h1 (Gate.full_rigid hd1)
    rw [card_chan_fin, Fintype.card_fin, Fintype.card_fin, add_zero] at h2
    have h3 : (kimiK3 H c dh r εq εk ε).sym = 2 * (H * dh) + H * dh + (r ^ 2 + H) + dh := by
      simp only [sym, channels]
      ring
    rw [h3]
    exact h2
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨hdk, hdv, hc, hcT, hgrp, hε⟩ := h
    have hK0 : Nonempty (Fin dk) := nonempty_fin hdk
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have h1 := gatedNorm_isolated (a := .silu) (grp := fun hj : Fin H × Fin dv => grp hj.1)
      (mamba2Core_analytic (n := T))
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
          (mamba2Core_rigid (d := Fin d) (K := Fin dk) (V := Fin dv) hd' hc hcT hT hgrp)
            (Gate.full_rigid hd1) hε
    rw [card_chan_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, add_zero] at h1
    exact h1
  | mamba3 H p u dv εq εk =>
    obtain ⟨hH, hdk, hdv, hdd, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have hR0 : Nonempty (RotChan (Fin p) (Fin u)) := Fintype.card_pos_iff.1 (by
      rw [card_rotChan, Fintype.card_fin, Fintype.card_fin]
      exact hdk)
    have h1 := gated_isolated (a := .silu) (mamba3Core_analytic (n := T) (H := Fin H) (R := Fin p)
      (U := Fin u) (V := Fin dv) hq hk)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
          (mamba3Core_rigid (d := Fin d) hT (by simpa only [Fintype.card_fin] using hdd) hq hk)
            (Gate.full_rigid hd1)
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
    have h2 := gated_isolated (a := .silu) (Core.normed_symmetric (d := Fin d) (gi := id)
      (mamba3Core_fixed hq hk) hε).analytic
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic h1 (Gate.full_rigid hd1)
    simp only [Fintype.card_prod, Fintype.card_fin, add_zero] at h2
    have h3 : (mamba3Norm H p u dv εq εk ε).sym = p + u + 1 + H * dv := by
      simp only [sym]
      ring
    rw [h3]
    exact h2
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    obtain ⟨hH, hdv, hdh, hgrp, hT3, hϑ, hq, hk⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have h1 := gated_isolated (a := .sigmoid) (softmaxCore_analytic (n := T) (R := Fin p)
      (U := Fin u) (V := Fin dv) (grp := grp) (ϑ := ϑ) hq hk)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
          (softmaxCore_rigid (d := Fin d) hgrp hT (fun ⟨i⟩ => hT3 (by have := i.2; omega)) hϑ
            (by simpa only [Fintype.card_fin] using hdh) hd1 hq hk) (Gate.full_rigid hd1)
    simp only [Fintype.card_fin, add_zero] at h1
    exact h1
  | softmax H p u ϑ =>
    obtain ⟨hdh1, hdh, hT3, hϑ⟩ := h
    have h1 := softmaxLayer_isolated (n := T) (d := Fin d) (H := Fin H) (R := Fin p) (U := Fin u)
      hd' hT (fun ⟨i⟩ => hT3 (by have := i.2; omega)) hϑ
        (by simpa only [Fintype.card_fin] using hdh1) (by simpa only [Fintype.card_fin] using hdh)
    simp only [Fintype.card_fin] at h1
    exact h1
  | tanh m =>
    obtain ⟨q, ⟨F⟩⟩ := LayerKind.exists_freeForm (.tanh (Fin m)) hd' (⟨0, by omega⟩ : Fin T)
      (card_fin_le h) 1 one_ne_zero
    exact isolated_of_freeForm F
  | gelu m =>
    obtain ⟨q, ⟨F⟩⟩ := LayerKind.exists_freeForm (.gelu (Fin m)) hd' (⟨0, by omega⟩ : Fin T)
      (card_fin_le h) 1 one_ne_zero
    exact isolated_of_freeForm F
  | swiglu m =>
    obtain ⟨q, ⟨F⟩⟩ := LayerKind.exists_freeForm (.swiglu (Fin m)) hd' (⟨0, by omega⟩ : Fin T)
      (card_fin_le h) 1 one_ne_zero
    have h1 := isolated_of_freeForm F
    rw [show (LayerKind.swiglu (Fin m) : LayerKind (Fin T)).sym = m from Fintype.card_fin m] at h1
    exact h1
  | geglu m =>
    obtain ⟨q, ⟨F⟩⟩ := LayerKind.exists_freeForm (.geglu (Fin m)) hd' (⟨0, by omega⟩ : Fin T)
      (card_fin_le h) 1 one_ne_zero
    have h1 := isolated_of_freeForm F
    rw [show (LayerKind.geglu (Fin m) : LayerKind (Fin T)).sym = m from Fintype.card_fin m] at h1
    exact h1

/-! ### The number of parameters -/

/-- Helper: the dimension of a space of matrices with rows and columns numbered by finite types. -/
private theorem finrank_matrix' (m n : Type) [Fintype m] [Fintype n] :
    Module.finrank ℝ (Matrix m n ℝ) = Fintype.card m * Fintype.card n := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one]

/-- Helper: the dimension of a space of functions on a finite type. -/
private theorem finrank_fun' (n : Type) [Fintype n] :
    Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_fintype_fun_eq_card ℝ

/-- Helper: the number of columns of Mamba-3. -/
private theorem card_mamba3Col (H p u dv : ℕ) :
    Fintype.card (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv))
      = 2 * (2 * p + u) + H * dv + 3 * H + p := by
  let e : Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv) ≃ RotChan (Fin p) (Fin u)
      ⊕ RotChan (Fin p) (Fin u) ⊕ (Fin H × Fin dv) ⊕ Fin H ⊕ Fin H ⊕ Fin H ⊕ Fin p :=
    { toFun := fun
        | .q l => .inl l
        | .k l => .inr (.inl l)
        | .v h j => .inr (.inr (.inl (h, j)))
        | .step h => .inr (.inr (.inr (.inl h)))
        | .decay h => .inr (.inr (.inr (.inr (.inl h))))
        | .mix h => .inr (.inr (.inr (.inr (.inr (.inl h)))))
        | .angle m => .inr (.inr (.inr (.inr (.inr (.inr m)))))
      invFun := fun
        | .inl l => .q l
        | .inr (.inl l) => .k l
        | .inr (.inr (.inl x)) => .v x.1 x.2
        | .inr (.inr (.inr (.inl h))) => .step h
        | .inr (.inr (.inr (.inr (.inl h)))) => .decay h
        | .inr (.inr (.inr (.inr (.inr (.inl h))))) => .mix h
        | .inr (.inr (.inr (.inr (.inr (.inr m))))) => .angle m
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with x | x | x | x | x | x | x <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Helper: the number of columns of softmax attention with an output gate. -/
private theorem card_softmaxCol (G H p u dv : ℕ) :
    Fintype.card (SoftmaxCol (Fin G) (Fin H) (RotChan (Fin p) (Fin u)) (Fin dv))
      = H * (2 * p + u) + G * (2 * p + u) + G * dv := by
  let e : SoftmaxCol (Fin G) (Fin H) (RotChan (Fin p) (Fin u)) (Fin dv)
      ≃ (Fin H × RotChan (Fin p) (Fin u)) ⊕ (Fin G × RotChan (Fin p) (Fin u)) ⊕ (Fin G × Fin dv) :=
    { toFun := fun
        | .q h l => .inl (h, l)
        | .k g l => .inr (.inl (g, l))
        | .v g j => .inr (.inr (g, j))
      invFun := fun
        | .inl x => .q x.1 x.2
        | .inr (.inl x) => .k x.1 x.2
        | .inr (.inr x) => .v x.1 x.2
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with x | x | x <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The number of parameters of a layer** is the dimension of the space of its weights. -/
theorem finrank_wt (κ : HybridLayer) (T d : ℕ) :
    Module.finrank ℝ (κ.spec T d).Wt = κ.params d := by
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    show Module.finrank ℝ (((Matrix (Fin d)
        (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) ⊕ Fin H ⊕ Fin H) ℝ
      × ((Matrix (Fin c) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)) ℝ × ((Fin H → ℝ) × (Fin H → ℝ)))
        × (Fin dv → ℝ))) × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ)))
      × Matrix (Fin H × Fin dv) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', finrank_fun', Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, card_chan_fin, params, channels]
    ring
  | kimiLinear H c dh r εq εk ε =>
    show Module.finrank ℝ (((Matrix (Fin d)
        (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ
      × ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ
          × ((Fin H → ℝ) × (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ))
        × (Fin dh → ℝ))) × (Matrix (Fin d) (Fin r) ℝ × Matrix (Fin r) (Fin H × Fin dh) ℝ))
      × Matrix (Fin H × Fin dh) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', finrank_fun', Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, card_chan_fin, params, channels]
    ring
  | kimiK3 H c dh r εq εk ε =>
    show Module.finrank ℝ (((Matrix (Fin d)
        (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ
      × ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ
          × ((Fin H → ℝ) × (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ))
        × (Fin dh → ℝ))) × (Matrix (Fin d) (Fin H × Fin dh) ℝ × (Fin 0 → ℝ)))
      × Matrix (Fin H × Fin dh) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', finrank_fun', Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, card_chan_fin, params, channels]
    ring
  | mamba2 H G c dk dv grp ε =>
    show Module.finrank ℝ ((((Matrix (Fin d) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) ⊕ Fin H) ℝ
      × (Matrix (Fin c) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)) ℝ
          × (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) → ℝ) × (Fin H → ℝ) × (Fin H → ℝ) × (Fin H → ℝ)))
        × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) × (Fin H × Fin dv → ℝ))
      × Matrix (Fin H × Fin dv) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', finrank_fun', Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, card_chan_fin, params, channels]
    ring
  | mamba3 H p u dv εq εk =>
    show Module.finrank ℝ (((Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ
      × Mamba3Params (Fin H) (Fin p) (Fin u)) × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ)))
      × Matrix (Fin H × Fin dv) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      card_rotChan, card_mamba3Col, params, Module.finrank_self, mul_one]
    ring
  | mamba3Norm H p u dv εq εk ε =>
    show Module.finrank ℝ (((Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ
      × (Mamba3Params (Fin H) (Fin p) (Fin u) × (Fin H × Fin dv → ℝ)))
        × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ)))
      × Matrix (Fin H × Fin dv) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin,
      card_rotChan, card_mamba3Col, params, Module.finrank_self, mul_one]
    ring
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    show Module.finrank ℝ (((Matrix (Fin d)
        (SoftmaxCol (Fin G) (Fin H) (RotChan (Fin p) (Fin u)) (Fin dv)) ℝ
      × ((RotChan (Fin p) (Fin u) → ℝ) × (RotChan (Fin p) (Fin u) → ℝ)))
        × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ)))
      × Matrix (Fin H × Fin dv) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', finrank_fun', Fintype.card_prod,
      Fintype.card_fin, card_rotChan, card_softmaxCol, params]
    ring
  | softmax H p u ϑ =>
    show Module.finrank ℝ (((Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ)
      × (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ)
        × (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ))
      × Matrix (Fin H × RotChan (Fin p) (Fin u)) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_fin, card_rotChan, params]
    ring
  | tanh m =>
    show Module.finrank ℝ (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', Fintype.card_fin, params]
    ring
  | gelu m =>
    show Module.finrank ℝ (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', Fintype.card_fin, params]
    ring
  | swiglu m =>
    show Module.finrank ℝ ((Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)
      × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', Fintype.card_fin, params]
    ring
  | geglu m =>
    show Module.finrank ℝ ((Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)
      × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, finrank_matrix', Fintype.card_fin, params]
    ring

end HybridLayer

/-! ### Theorem 3 -/

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer}

/-- The layers of a network of width `d` on sequences of `T` tokens. -/
noncomputable abbrev hybridSpec (κ : Fin L → HybridLayer) (T d : ℕ) :
    Fin L → LayerSpec (Fin T) (Fin d) := fun ℓ => (κ ℓ).spec T d

/-- The number of parameters of a network: the entries of `E` and `D`, and those of the layers. -/
theorem finrank_hybridParams (κ : Fin L → HybridLayer) (T : ℕ) :
    Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d)))
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [finrank_netParams, Module.finrank_pi_fintype]
  congr 2
  exact Finset.sum_congr rfl fun ℓ _ => (κ ℓ).finrank_wt T d

/-- **Theorem 3,** both cases in one statement: `χ` is `.none`, or `.rms ε` with an own constant `ε
ℓ > 0` for the RMSNorm of every layer and of the readout, and `χ.dim d` is `d²` or `d (d - 1)/2`. -/
theorem funDim_hybrid (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ + (χ.dim d + ∑ ℓ, (κ ℓ).sym)
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have h1 := ae_funDimOf_residualFam_of_isolated (hybridSpec κ T d) (fun ℓ => (κ ℓ).sym) χ hχ
    (card_fin_le hIn) (card_fin_le hOut) (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
      (fun ℓ => (κ ℓ).isolated hd hT (hκ ℓ)) μ
  filter_upwards [h1] with θ h2
  rw [finrank_hybridParams, Fintype.card_fin] at h2
  exact h2

/-- **Theorem 3 without normalization.** "For almost all weights, its functional dimension is
`Params - d² - layer symmetries` without normalization." The right side is `Params`, the number of
parameters. -/
theorem funDim_hybrid_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) .none) θ + d ^ 2 + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_hybrid .none (fun _ => trivial) hT hd hIn hOut hκ μ] with θ h
  rw [← h, add_assoc]
  rfl

/-- **Theorem 3 under pre-RMSNorm.** "For almost all weights, its functional dimension is […]
`Params - d (d - 1)/2 - layer symmetries` under pre-RMSNorm." Every RMSNorm has its own constant: `ε
ℓ` on the hidden state `ℓ`, which the next layer or the readout reads. -/
theorem funDim_hybrid_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) (.rms ε)) θ + d * (d - 1) / 2
        + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_hybrid (.rms ε) hε hT hd hIn hOut hκ μ] with θ h
  rw [← h, add_assoc]
  rfl

end LinearHybrid
