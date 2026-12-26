import Diffusion.Skipless.Defs
import Diffusion.Gains.Defs
import SkipsLean.PositionDepth.MixedTheorem

/-!
# The kinds of layers without gains in a network without skips

Paper, Appendix B.2, the case without skips. For attention layers with plain scores and for MLP
layers the data of the step is in the companion library (`Skips.BlockDataRMS`,
`SkipsLean/PositionDepth/DataAttentionRMS.lean`, `EqualRows/DataMlpRMS.lean`,
`EqualRows/DataGatedRMS.lean`). Here it is put in the form `LayerData`.

* `GainKind.layer`: a layer of any kind of `GainKind` as a `LayerSpec`; its inner weights are the
  matrix that reads and the gains.
* `nonempty_layerData_plain`: the data for the kinds without gains.
-/

namespace Diffusion

open Matrix Skips
open HyperLatent (LayerSpec)
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d]

/-- **A layer of a network with gains as a layer of `HyperLatent`:** the inner weights are the
matrix `W_read` and the gains. -/
noncomputable def GainKind.layer (d : Type) [Fintype d] (κ : GainKind T) : LayerSpec T d where
  In := Matrix d κ.r ℝ × (κ.Γ → ℝ)
  w := κ.w
  f q v := κ.f q.2 (v * q.1)

/-! ### Helpers: the data in the companion library -/

/-- Helper: the heads of an attention block of total width at least `d ≥ 2` have positive width. -/
private theorem nonempty_width_pl {H p : Type} [Fintype H] [Fintype p]
    (hd : 2 ≤ Fintype.card d) (hW : Fintype.card d ≤ Fintype.card H * Fintype.card p) :
    Nonempty p := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [Fintype.card_eq_zero (α := p), mul_zero] at hW
  omega

omit [Fintype T] in
/-- Helper: the scope of a layer without gains, without skips, is the one of the companion library:
the layer is wide enough, and its mask and kernel satisfy the conditions on the tokens. -/
private theorem wide_and_tokens_pl {s : PosBlockSpec T} {t : T}
    (hs : (GainKind.plain s).Scope d t false) : s.Wide d ∧ s.Tokens := by
  cases s with
  | attention sees H dh K b R =>
    obtain ⟨hw, -, hrefl, s₁, s₂, hK⟩ := hs
    exact ⟨hw, hrefl rfl, t, s₁, s₂, hK⟩
  | tanh hid => exact ⟨hs, trivial⟩
  | gelu hid => exact ⟨hs, trivial⟩
  | swiglu hid => exact ⟨hs, trivial⟩
  | geglu hid => exact ⟨hs, trivial⟩

/-- Helper: **the case distinction:** the network with the one block `s` has a `BlockDataRMS` with
`s.sym` dimensions of symmetries, near the rows `1` and with no condition on the outputs. -/
private theorem nonempty_blockDataRMS_pl [DecidableEq d] [Nonempty T] {ε : ℝ} (hε : 0 < ε)
    (hd : 2 ≤ Fintype.card d) (s : PosBlockSpec T) (hs : s.Wide d) (ht : s.Tokens) :
    Nonempty (BlockDataRMS (Arch.ofPosBlocks (d := d) (rmsNorm ε) (fun _ : Fin 1 => s)) 0 ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + s.sym) Set.univ) := by
  classical
  -- the row `1` is not zero, since `d` is not empty
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hv : (fun _ : d => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary d))
  have hO : (Set.univ : Set (Matrix T d ℝ)) ∈ nhds (rowsEq T fun _ : d => (1 : ℝ)) :=
    Filter.univ_mem
  cases s with
  | attention sees H dh K b R =>
    obtain ⟨hrefl, t, s₁, s₂, hK⟩ := ht
    exact nonempty_blockDataRMS_attentionPos hε sees hrefl H dh K b
      ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩ t s₁ s₂ hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂ R
      (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 (nonempty_width_pl hd hs.2)) hd hs.1 hs.2
      _ hv _ hO
  | tanh hid =>
    exact nonempty_blockDataRMS_tanh hε hid ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩ hd hs
      _ hv _ hO
  | gelu hid =>
    exact nonempty_blockDataRMS_gelu hε hid ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩ hd hs
      _ hv _ hO
  | swiglu hid =>
    exact nonempty_blockDataRMS_swiglu hε hid ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩ hd hs
      _ hv _ hO
  | geglu hid =>
    exact nonempty_blockDataRMS_geglu hε hid ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩ hd hs
      _ hv _ hO

/-! ### Helpers: the empty family of gains -/

/-- Helper: `(x, ((ρ, γ), ω)) ↦ (x, ρ, ω)` is a continuous linear equivalence, since the space of
the empty family of gains `γ` has one point. -/
private noncomputable def dropGains (X R V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (X × ((R × (Empty → ℝ)) × V)) ≃L[ℝ] X × R × V :=
  (ContinuousLinearEquiv.refl ℝ X).prodCongr
    ((ContinuousLinearEquiv.prodUnique ℝ R (Empty → ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ V))

/-- Helper: `dropGains` for the weights of a layer without gains. -/
private noncomputable def dropWt (d : Type) [Fintype d] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (s : PosBlockSpec T) :
    (X × ((GainKind.plain s).layer d).Wt) ≃L[ℝ] X × Matrix d s.r ℝ × Matrix s.w d ℝ :=
  dropGains X (Matrix d s.r ℝ) (Matrix s.w d ℝ)

/-- Helper: the derivative of a layer without gains, in its input and its weights, is the one of the
block `(v, R, V) ↦ f(v R) V`. -/
private theorem fderiv_layer_pl (s : PosBlockSpec T)
    (p : Matrix T d ℝ × ((GainKind.plain s).layer d).Wt) :
    fderiv ℝ (fun p : Matrix T d ℝ × ((GainKind.plain s).layer d).Wt =>
        ((GainKind.plain s).layer d).out p.2 p.1) p
      = (fderiv ℝ (fun q : Matrix T d ℝ × Matrix d s.r ℝ × Matrix s.w d ℝ =>
          s.f (q.1 * q.2.1) * q.2.2) (dropWt d (Matrix T d ℝ) s p)).comp
        (dropWt d (Matrix T d ℝ) s).toContinuousLinearMap :=
  (dropWt d (Matrix T d ℝ) s).comp_right_fderiv
    (f := fun q : Matrix T d ℝ × Matrix d s.r ℝ × Matrix s.w d ℝ => s.f (q.1 * q.2.1) * q.2.2)

/-- Helper: a sum of maps `c_a A_a` after a map `e` is the sum of the maps `c_a (A_a ∘ e)`. -/
private theorem sum_smul_comp_pl {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S : Finset ℤ) (c : ℤ → ℝ) (A : ℤ → F →L[ℝ] G) (e : E →L[ℝ] F) (x : E) :
    (∑ a ∈ S, c a • (A a).comp e) x = (∑ a ∈ S, c a • A a) (e x) := by
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]

/-- Helper: the count of the companion library, in the form `FreeCount`: along `dropWt` the linear
map `Zp` and the space `K` are pulled back, and the set `U` is open and dense everywhere. -/
private theorem freeCount_pl {ε : ℝ} {s : PosBlockSpec T} {Y : Type} {B : Set (Matrix T d ℝ)}
    {W : Set Y} {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d s.r ℝ × Matrix s.w d ℝ → Matrix T d ℝ}
    {dotl' : Matrix T d ℝ × Y → Matrix T d ℝ × ((GainKind.plain s).layer d).Wt → Matrix T d ℝ}
    {N : ℕ} (h : FreeCountRMS ε B W out dotl Set.univ N)
    (hdot : ∀ p u, dotl' p u = dotl p (dropWt d (Matrix T d ℝ) s u)) :
    FreeCount ((GainKind.plain s).layer d) ε B W out dotl' N := by
  obtain ⟨Zp, K, hK, h⟩ := h
  let e := (dropWt d (Matrix d d ℝ) s).toLinearEquiv
  refine ⟨Zp ∘ₗ e.toLinearMap, K.comap e.toLinearMap, ?_, fun p U F hU hUd hF => ?_⟩
  · -- the pulled back space has at most the dimension of `K`
    refine le_trans (LinearMap.finrank_le_finrank_of_injective
      (f := e.toLinearMap.restrict (p := K.comap e.toLinearMap) (q := K) fun x hx => hx) ?_) hK
    exact fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy))
  · -- the statement for `(Z, ρ, ω)` is the one for `(Z, ((ρ, γ), ω))`
    simp only [hdot] at hF ⊢
    exact h (e p) U F hU (by rw [hUd.closure_eq]) hF

/-! ### The data -/

/-- **The data of the layers without gains,** from the companion library. -/
theorem nonempty_layerData_plain [DecidableEq d] {ε : ℝ} (hε : 0 < ε) (hd : 2 ≤ Fintype.card d)
    {s : PosBlockSpec T} {t : T} (hs : (GainKind.plain s).Scope d t false) :
    Nonempty (LayerData ((GainKind.plain s).layer d) ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + s.sym)) := by
  -- the data in the companion library, for the network with the one block `s`
  have : Nonempty T := ⟨t⟩
  obtain ⟨hw, ht⟩ := wide_and_tokens_pl hs
  obtain ⟨D⟩ := nonempty_blockDataRMS_pl hε hd s hw ht
  let _ := D.normedY
  let _ := D.spaceY
  let _ := D.finiteY
  -- the same data, with the empty family of gains `0` and the derivatives after `dropWt`
  let e := (dropWt d (Matrix T d ℝ) s).toContinuousLinearMap
  refine ⟨{
    Y := D.Y
    B := D.B
    isOpen_B := D.isOpen_B
    isPreconnected_B := D.isPreconnected_B
    W := D.W
    isOpen_W := D.isOpen_W
    isPreconnected_W := D.isPreconnected_W
    q := fun lam => ((D.R lam, 0), D.V lam)
    scale := fun _ => LinearMap.id
    scale_injective := fun _ _ => Function.injective_id
    wf := D.wf
    isFree := D.isFree
    out := D.out
    analytic_out := D.analytic_out
    S := D.S
    dot := fun a p => (D.dot a p).comp e
    analytic_dot := fun a ha u => D.analytic_dot a ha (e u)
    out_eq := D.out_eq
    dot_eq := ?_
    out_open := D.out_open
    injective := ?_
    count := ?_ }⟩
  · -- the derivative, by the chain rule along `dropWt`
    filter_upwards [D.dot_eq] with lam h1 h hh u η
    refine (congrArg (fun A => A (u, η)) (fderiv_layer_pl s _)).trans (Eq.trans ?_
      (sum_smul_comp_pl D.S (fun a => lam ^ a) (fun a => D.dot a _) e (u, η)).symm)
    exact congrArg (fun A => A (e (u, η))) (h1 h hh)
  · -- the derivative in the input
    obtain ⟨lam, hlam, h, hh, y, hy, hinj⟩ := D.injective
    refine ⟨lam, hlam, h, hh, y, hy, fun u hu => hinj u ?_⟩
    exact (sum_smul_comp_pl D.S (fun a => lam ^ a) (fun a => D.dot a _) e _).symm.trans hu
  · -- the count
    obtain ⟨lam, hlam, hc⟩ := D.count
    exact ⟨lam, hlam, freeCount_pl hc fun p u =>
      sum_smul_comp_pl D.S (fun a => lam ^ a) (fun a => D.dot a p) e u⟩

end Diffusion
