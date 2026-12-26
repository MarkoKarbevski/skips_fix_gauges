import LinearHybrid.Layers.OneLayer
import LinearHybrid.MainWords

/-!
# Lemma 7

Paper, Lemma 7 (One layer): "For almost all weights of a new layer the following holds for free
numbers. Suppose that the output `y = 𝓛(v; ς)` determines its motion: for almost all `v` and `ς`,
`ẏ` is a function of `y`. Then `Z ∈ 𝔤`, and up to a direction of the layer symmetries, every matrix
or column `W` that acts on `v` moves by `-Z W`, `W_O` moves by `W_O Z'` with a `d × d` matrix `Z'`,
and no other parameter moves. In particular `ẏ = y Z'`."

The *new layers* are the linear attention layers and the softmax attention layers with an output
gate (`HybridLayer.IsGated`). Only the numbers of their output gates are free here
(`Layers/OneLayer.lean` compares this with the paper). In the place of "a direction of the layer
symmetries" the statement has a direction along which the layer does not move, for any input. At
almost all weights the two are the same: these directions form a space of the dimension of the layer
symmetries (`HybridLayer.finrank_still`), and the maps inside the layer keep it and give a surface
of this dimension (`HybridLayer.Inside.out_eq`, `HybridLayer.generically_surface`).

* `HybridLayer.free`: the layer with free numbers of its output gates; `HybridLayer.free_extends`.
* `HybridLayer.oneLayer`: **Lemma 7.**
* `HybridLayer.finrank_still`: for almost all weights, the directions along which a layer does not
  move form a space whose dimension is that of the layer symmetries, for every layer of Theorem 3.
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

/-! ### Helpers: the general step with the measure as an explicit argument -/

section Helpers

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d] [Nonempty T] [Nonempty J] [Nonempty d]
  {K : Core T J} {G : Gate J} {a : Act} {s₁ s₂ : ℕ}

/-- `gated_oneLayer`, where the measure is a Haar measure by an explicit hypothesis. -/
private theorem gated_oneLayer' (hK : K.Symmetric d s₁) (hKr : K.Rigid d s₁) (hvar : K.Varies d)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hGr : G.Rigid d s₂) (χ : Normalization)
    (ν : Measure (Matrix T d ℝ × (T × (gatedFree (d := d) K G a).J → ℝ)))
    (hν : ν.IsAddHaarMeasure) : Generically fun q => (gatedFree (d := d) K G a).OneLayer χ ν q :=
  gated_oneLayer hK hKr hvar hG hGr χ ν

/-- `gatedNorm_oneLayer`, where the measure is a Haar measure by an explicit hypothesis. -/
private theorem gatedNorm_oneLayer' {B : Type} [DecidableEq B] {grp : J → B} {ε : B → ℝ}
    (hK : K.Fixed d s₁) (hKr : K.Rigid d s₁) (hvar : K.Varies d)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hGr : G.Rigid d s₂) (hε : ∀ b, 0 < ε b)
    (χ : Normalization)
    (ν : Measure (Matrix T d ℝ × (T × (gatedNormFree (d := d) K G a grp ε).J → ℝ)))
    (hν : ν.IsAddHaarMeasure) :
    Generically fun q => (gatedNormFree (d := d) K G a grp ε).OneLayer χ ν q :=
  gatedNorm_oneLayer hK hKr hvar hG hGr hε χ ν

end Helpers

namespace HybridLayer

variable {T d : ℕ}

/-- **A new layer with free numbers of its output gates.** -/
noncomputable def free (T d : ℕ) : (κ : HybridLayer) → κ.IsGated → FreeLayer (κ.spec T d)
  | gatedDeltaNet _ _ _ _ _ _ _ _ _ _, _ => gatedFree _ _ _
  | kimiLinear _ _ _ _ _ _ _, _ => gatedFree _ _ _
  | kimiK3 _ _ _ _ _ _ _, _ => gatedFree _ _ _
  | mamba2 _ _ _ _ _ _ _, _ => gatedNormFree _ _ _ _ _
  | mamba3 _ _ _ _ _ _, _ => gatedFree _ _ _
  | mamba3Norm _ _ _ _ _ _ _, _ => gatedFree _ _ _
  | gatedSoftmax _ _ _ _ _ _ _ _ _, _ => gatedFree _ _ _
  | softmax _ _ _ _, hg => hg.elim
  | tanh _, hg => hg.elim
  | gelu _, hg => hg.elim
  | swiglu _, hg => hg.elim
  | geglu _, hg => hg.elim

/-- **At the true numbers** the output and its motion are those of the layer. -/
theorem free_extends (κ : HybridLayer) (hd : 2 ≤ d) (h : κ.InScope T d) (hg : κ.IsGated) :
    (free T d κ hg).Extends := by
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨-, -, -, -, -, hq, hk, hε⟩ := h
    exact gatedFree_extends (Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dv) (grp := grp) hq hk
        (Forget.perHead_symmetric (H := Fin H) (K := Fin dk))) hε).analytic
          (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨-, -, -, -, hr, -, hq, hk, hε⟩ := h
    have hr' : r ≤ Fintype.card (Fin d) := card_fin_le' hr
    exact gatedFree_extends (Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H)) hq hk
        (Forget.perChannel_symmetric (H := Fin H) (K := Fin dh) hr')) hε).analytic
          (Gate.lowRank_symmetric (d := Fin d) (J := Fin H × Fin dh) hr').analytic
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨-, -, -, -, hr, -, hq, hk, hε⟩ := h
    have hr' : r ≤ Fintype.card (Fin d) := card_fin_le' hr
    exact gatedFree_extends (Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := Prod.snd)
      (deltaCore_fixed (n := T) (c := c) (V := Fin dh) (grp := (id : Fin H → Fin H)) hq hk
        (Forget.bounded_symmetric (H := Fin H) (K := Fin dh) hr')) hε).analytic
          (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dh)).analytic
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨-, -, -, -, -, hε⟩ := h
    exact gatedNormFree_extends (mamba2Core_analytic (n := T))
      (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic hε
  | mamba3 H p u dv εq εk =>
    obtain ⟨-, -, -, -, hq, hk⟩ := h
    exact gatedFree_extends (mamba3Core_analytic (n := T) (H := Fin H) (R := Fin p) (U := Fin u)
      (V := Fin dv) hq hk) (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨hH, -, -, -, -, hq, hk, hε⟩ := h
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    exact gatedFree_extends (Core.normed_symmetric (d := Fin d) (grp := Prod.fst) (gi := id)
      (mamba3Core_fixed (n := T) (H := Fin H) (R := Fin p) (U := Fin u) (V := Fin dv) hq hk)
        hε).analytic (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    obtain ⟨-, -, -, -, -, -, hq, hk⟩ := h
    exact gatedFree_extends (softmaxCore_analytic (n := T) (R := Fin p) (U := Fin u) (V := Fin dv)
      (grp := grp) (ϑ := ϑ) hq hk)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
  | softmax H p u ϑ => exact hg.elim
  | tanh m => exact hg.elim
  | gelu m => exact hg.elim
  | swiglu m => exact hg.elim
  | geglu m => exact hg.elim

/-- **Lemma 7 (One layer).** Let `q` be generic weights of a new layer with at least one channel,
and let `v` move as in equation (6). If for almost all inputs `v` and numbers `ς` of the output
gates the motion of the output is a function of the output, then `Z ∈ 𝔤`, and up to a direction `η₀`
along which the layer does not move, every matrix or column `W` that acts on `v` moves by `-Z W`,
`W_O` moves by `W_O Z'`, and no other parameter moves. In particular the output moves by `y Z'`, at
all inputs and numbers. `FreeLayer.OneLayer` spells this out. -/
theorem oneLayer (κ : HybridLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) (hg : κ.IsGated)
    (h0 : Nonempty (κ.spec T d).w) (χ : Normalization)
    (ν : Measure (Matrix (Fin T) (Fin d) ℝ × (Fin T × (free T d κ hg).J → ℝ)))
    [hν : ν.IsAddHaarMeasure] :
    Generically fun q : (κ.spec T d).Wt => (free T d κ hg).OneLayer χ ν q := by
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have hd' : 2 ≤ Fintype.card (Fin d) := card_fin_le' hd
  have hd1 : 1 ≤ Fintype.card (Fin d) := card_fin_le' (by omega)
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨hdk, hdv, hc, hcT, hgrp, hq, hk, hε⟩ := h
    have hJ : Nonempty (Fin H × Fin dv) := h0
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
    exact gated_oneLayer' (a := a) h2 h1 h3
      (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1) χ ν hν
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨hdh, hc, hcT, hr1, hr, hrH, hq, hk, hε⟩ := h
    have hJ : Nonempty (Fin H × Fin dh) := h0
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
    exact gated_oneLayer' (a := .sigmoid) h2 h1 h3
      (Gate.lowRank_symmetric (d := Fin d) (J := Fin H × Fin dh) hr').analytic
        (Gate.lowRank_rigid hr1 hr' (by
          simpa only [Fintype.card_prod, Fintype.card_fin] using hrH)) χ ν hν
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨hdh, hc, hcT, hr1, hr, hrH, hq, hk, hε⟩ := h
    have hJ : Nonempty (Fin H × Fin dh) := h0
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
    exact gated_oneLayer' (a := .sigmoid) h2 h1 h3
      (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dh)).analytic (Gate.full_rigid hd1) χ ν hν
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨hdk, hdv, hc, hcT, hgrp, hε⟩ := h
    have hJ : Nonempty (Fin H × Fin dv) := h0
    have hK0 : Nonempty (Fin dk) := nonempty_fin hdk
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    exact gatedNorm_oneLayer' (a := .silu) (grp := fun hj : Fin H × Fin dv => grp hj.1)
      (mamba2Core_fixed (d := Fin d) (n := T) (c := c) (K := Fin dk) (V := Fin dv) (grp := grp))
        (mamba2Core_rigid (d := Fin d) (K := Fin dk) (V := Fin dv) hd' hc hcT hT hgrp)
          (mamba2Core_varies hd' hc hT)
            (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
              hε χ ν hν
  | mamba3 H p u dv εq εk =>
    obtain ⟨hH, hdk, hdv, hdd, hq, hk⟩ := h
    have hJ : Nonempty (Fin H × Fin dv) := h0
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    have hR0 : Nonempty (RotChan (Fin p) (Fin u)) := Fintype.card_pos_iff.1 (by
      rw [card_rotChan, Fintype.card_fin, Fintype.card_fin]
      exact hdk)
    exact gated_oneLayer' (a := .silu) (mamba3Core_symmetric (d := Fin d) (n := T)
      (H := Fin H) (R := Fin p) (U := Fin u) (V := Fin dv) hq hk)
        (mamba3Core_rigid (d := Fin d) hT (by simpa only [Fintype.card_fin] using hdd) hq hk)
          (mamba3Core_varies hT) (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic
            (Gate.full_rigid hd1) χ ν hν
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨hH, hdk, hdv, hdvd, hdd, hq, hk, hε⟩ := h
    have hJ : Nonempty (Fin H × Fin dv) := h0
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
    exact gated_oneLayer' (a := .silu) h2 h1
      (Core.normed_varies (d := Fin d) (grp := Prod.fst) (gi := id) (mamba3Core_varies hT) hε)
        (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
          χ ν hν
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    obtain ⟨hH, hdv, hdh, hgrp, hT3, hϑ, hq, hk⟩ := h
    have hJ : Nonempty (Fin H × Fin dv) := h0
    have hH0 : Nonempty (Fin H) := nonempty_fin hH
    have hV0 : Nonempty (Fin dv) := nonempty_fin hdv
    exact gated_oneLayer' (a := .sigmoid) (softmaxCore_symmetric (d := Fin d) (n := T)
      (R := Fin p) (U := Fin u) (V := Fin dv) (ϑ := ϑ) hgrp hq hk)
        (softmaxCore_rigid (d := Fin d) hgrp hT (fun ⟨i⟩ => hT3 (by have := i.2; omega)) hϑ
          (by simpa only [Fintype.card_fin] using hdh) hd1 hq hk) (softmaxCore_varies hT)
            (Gate.full_symmetric (d := Fin d) (J := Fin H × Fin dv)).analytic (Gate.full_rigid hd1)
              χ ν hν
  | softmax H p u ϑ => exact hg.elim
  | tanh m => exact hg.elim
  | gelu m => exact hg.elim
  | swiglu m => exact hg.elim
  | geglu m => exact hg.elim

/-- **The directions of the layer symmetries:** at generic weights `q` of a layer of Theorem 3, the
directions along which the layer does not move, for any input, form a space whose dimension is the
number of layer symmetries. -/
theorem finrank_still (κ : HybridLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) :
    Generically fun q : (κ.spec T d).Wt => Module.finrank ℝ (⨅ v : Matrix (Fin T) (Fin d) ℝ,
      LinearMap.ker (fderiv ℝ (fun q' => (κ.spec T d).out q' v) q).toLinearMap :
        Submodule ℝ (κ.spec T d).Wt) = κ.sym := by
  have h1 := κ.hasSymmetries hd hT h
  -- at some weights there are no more directions than symmetries
  obtain ⟨q₀, hq₀⟩ := κ.isolated hd hT h .none trivial (Fin 0 → ℝ) (fun _ => 0)
    fun u => analyticOnNhd_const
  let D : (κ.spec T d).Wt → Matrix (Fin T) (Fin d) ℝ → (κ.spec T d).Wt →ₗ[ℝ]
      Matrix (Fin T) (Fin d) ℝ := fun q v =>
    (fderiv ℝ (fun q' => (κ.spec T d).out q' v) q).toLinearMap
  have h2 : Module.finrank ℝ (commonKer (D q₀)) ≤ κ.sym := by
    have h3 : Module.finrank ℝ (commonKer fun _ : Matrix (Fin T) (Fin d) ℝ =>
        (0 : (Fin 0 → ℝ) →ₗ[ℝ] Matrix (Fin T) (Fin d) ℝ)) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [h3, add_zero] at hq₀
    let f : commonKer (D q₀) →ₗ[ℝ] commonKer fun h => (motion (κ.spec T d) .none q₀ h).coprod
        (0 : (Fin 0 → ℝ) →ₗ[ℝ] Matrix (Fin T) (Fin d) ℝ) :=
      { toFun := fun x => ⟨(x.1, 0), mem_commonKer.2 fun v => by
          have h4 : D q₀ v x.1 = 0 := mem_commonKer.1 x.2 v
          show D q₀ v x.1 + 0 = 0
          rw [h4, add_zero]⟩
        map_add' := fun x x' => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
        map_smul' := fun c x => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) }
    refine (LinearMap.finrank_le_finrank_of_injective (f := f) fun x x' hx => ?_).trans hq₀
    exact Subtype.ext (congrArg (fun z => (z.1.1 : (κ.spec T d).Wt)) hx)
  -- hence at generic weights, and there are at least as many
  have h3 := generically_finrank_commonKer_le D (fun v η q _ =>
    analyticAt_fderiv_apply (b := fun q : (κ.spec T d).Wt => q)
      ((h1.analytic (q, v) (Set.mem_univ _)).comp_of_eq (f := fun q : (κ.spec T d).Wt => (q, v))
        (analyticAt_id.prod analyticAt_const) rfl) analyticAt_id analyticAt_const) q₀
  refine (h3.and h1.generic_flat).mono fun q hq => ?_
  obtain ⟨V, hV, hV'⟩ := hq.2
  refine le_antisymm (hq.1.trans h2) (hV.trans (Submodule.finrank_mono fun η hη => ?_))
  exact (Submodule.mem_iInf _).2 fun v => LinearMap.mem_ker.2 (hV' η hη v)

end HybridLayer

end LinearHybrid
