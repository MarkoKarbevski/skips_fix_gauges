import MoE.Inference
import MoE.SkiplessNet
import Batteries.Tactic.OpenPrivate

/-!
# The skips raise the functional dimension by at least `L dim 𝔤`

Without skips, the changes of basis at the `L + 1` hidden states and the symmetries inside the
layers keep the function of a network with top-`k` mixtures of experts, whatever the tokens select.
So its functional dimension is at most `Params - (L + 1) dim 𝔤 - layer symmetries`, for almost all
weights and with no condition on the selections (`ae_funDimOn_moe_skipless_le`). With skips it is
`Params - dim 𝔤 - layer symmetries` (`MoE/Inference.lean`), so **the skips raise it by at least
`L dim 𝔤`** (`ae_funDimOn_moe_gain_le`).

* `ae_funDimOf_skiplessFam_le_of_spans`: the bound for abstract layers.
* `funDimOn_le_batch`: the functional dimension over the inputs without ties is at most the one of
  the network on a batch in which every combination of patterns occurs.
* `MoEKind.WideExperts`: the experts of a mixture have at least `d` hidden units together.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

open private hasDerivAt_comp_line_skl hasDerivAt_line_skl hasDerivAt_matrix_mul_skl
  fderiv_out_write netE_skl netWt_skl netWt_surjective_skl fderiv_skiplessFam_eq_zero
  from LinearHybrid.Networks.Skipless

section Abstract

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-- **The upper bound for abstract layers:** at almost all weights the directions of the symmetries,
one change of basis for every hidden state and the symmetries inside the layers, are flat and
independent, if no change of basis of the output of a layer is without effect. -/
theorem ae_funDimOf_skiplessFam_le_of_spans (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hsp : ∀ ℓ, Generically fun q : (κ ℓ).Wt =>
      ∀ Y : Matrix d d ℝ, (∀ v, (κ ℓ).out q v * Y = 0) → Y = 0)
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam κ χ) θ
        + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) := by
  classical
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- for almost all weights `E` has rank `d`, every layer has its space of flat directions, and no
  -- change of basis of the output of a layer is without effect
  have hgE : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      θ.1.rank = Fintype.card d :=
    (generically_rank_eq_card hIn).comp_linearMap (netE_skl κ) fun E => ⟨(E, 0, 0), rfl⟩
  have hgw : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      ∀ ℓ, ∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (θ.2.1 ℓ) η = 0 :=
    Generically.all fun ℓ => (hsym ℓ).generic_flat.comp_linearMap (netWt_skl κ ℓ)
      (netWt_surjective_skl κ ℓ)
  have hgo : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      ∀ ℓ, ∀ Y : Matrix d d ℝ, (∀ v, (κ ℓ).out (θ.2.1 ℓ) v * Y = 0) → Y = 0 :=
    Generically.all fun ℓ => (hsp ℓ).comp_linearMap
      (netWt_skl κ ℓ) (netWt_surjective_skl κ ℓ)
  filter_upwards [((hgE.and hgw).and hgo).ae μ] with θ hθ
  obtain ⟨⟨hE, hV⟩, hO⟩ := hθ
  choose V hVdim hVflat using hV
  choose ρ hρ using fun ℓ => (hsym ℓ).changeOfBasis (θ.2.1 ℓ)
  -- the directions with one `Y_ℓ ∈ 𝔤` for every hidden state and `σ_ℓ ∈ V_ℓ`
  let Wd : ∀ ℓ : Fin L, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt := fun ℓ =>
    { toFun := fun Z => (0, (θ.2.1 ℓ).2 * Z)
      map_add' := fun Z Z' => Prod.ext (add_zero 0).symm (Matrix.mul_add _ _ _)
      map_smul' := fun c Z => Prod.ext (smul_zero c).symm (Matrix.mul_smul _ _ _) }
  let Φ : ((Fin (L + 1) → χ.lie d) × ∀ ℓ, V ℓ) →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ) :=
    { toFun := fun p => (θ.1 * (p.1 0 : Matrix d d ℝ),
        fun ℓ => ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
          + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
          + (p.2 ℓ : (κ ℓ).Wt), -((p.1 (Fin.last L) : Matrix d d ℝ) * θ.2.2))
      map_add' := fun p p' => by
        refine Prod.ext (Matrix.mul_add _ _ _) (Prod.ext (funext fun ℓ => ?_) ?_)
        · show ρ ℓ ((p.1 ℓ.castSucc : Matrix d d ℝ) + (p'.1 ℓ.castSucc : Matrix d d ℝ))
            + Wd ℓ (((p.1 ℓ.succ : Matrix d d ℝ) + (p'.1 ℓ.succ : Matrix d d ℝ))
              - ((p.1 ℓ.castSucc : Matrix d d ℝ) + (p'.1 ℓ.castSucc : Matrix d d ℝ)))
            + ((p.2 ℓ : (κ ℓ).Wt) + (p'.2 ℓ : (κ ℓ).Wt))
            = (ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
                + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
                + (p.2 ℓ : (κ ℓ).Wt))
              + (ρ ℓ (p'.1 ℓ.castSucc : Matrix d d ℝ)
                + Wd ℓ ((p'.1 ℓ.succ : Matrix d d ℝ) - (p'.1 ℓ.castSucc : Matrix d d ℝ))
                + (p'.2 ℓ : (κ ℓ).Wt))
          rw [add_sub_add_comm, map_add, map_add]
          abel
        · exact (congrArg Neg.neg (Matrix.add_mul _ _ _)).trans (neg_add _ _)
      map_smul' := fun c p => by
        refine Prod.ext (Matrix.mul_smul _ _ _) (Prod.ext (funext fun ℓ => ?_) ?_)
        · show ρ ℓ (c • (p.1 ℓ.castSucc : Matrix d d ℝ))
            + Wd ℓ (c • (p.1 ℓ.succ : Matrix d d ℝ) - c • (p.1 ℓ.castSucc : Matrix d d ℝ))
            + c • (p.2 ℓ : (κ ℓ).Wt)
            = c • (ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
                + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
                + (p.2 ℓ : (κ ℓ).Wt))
          rw [← smul_sub, map_smul, map_smul, smul_add, smul_add]
        · exact (congrArg Neg.neg (Matrix.smul_mul _ _ _)).trans (smul_neg _ _).symm }
  -- the motion of the layer `ℓ` along these directions
  have hmove : ∀ p ℓ v, fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) ((Φ p).2.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1 ℓ)) v (v * (p.1 ℓ.castSucc : Matrix d d ℝ))
        = (κ ℓ).out (θ.2.1 ℓ) v * (p.1 ℓ.succ : Matrix d d ℝ) := by
    intro p ℓ v
    show fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) (ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
      + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
      + (p.2 ℓ : (κ ℓ).Wt)) + _ = _
    have h1 := hρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ) v
    have h2 : fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ)
        (Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ)))
          = (κ ℓ).out (θ.2.1 ℓ) v
            * ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ)) :=
      fderiv_out_write (hκ ℓ) _ _ _
    rw [map_add, map_add, hVflat ℓ _ (p.2 ℓ).2 v, add_zero, h2, add_right_comm, h1,
      ← Matrix.mul_add, add_sub_cancel]
  -- they are independent
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have e : Φ p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
    have e1 : θ.1 * (p.1 0 : Matrix d d ℝ) = 0 :=
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ) => η.1) e
    have e2 : ∀ ℓ, (Φ p).2.1 ℓ = 0 := fun ℓ =>
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ) => η.2.1 ℓ) e
    -- `Y_ℓ = 0`, one hidden state after the other
    have hY : ∀ ℓ, (p.1 ℓ : Matrix d d ℝ) = 0 := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero =>
        rw [← Matrix.one_mul (p.1 0 : Matrix d d ℝ), ← hEp, Matrix.mul_assoc, e1, Matrix.mul_zero]
      | succ ℓ ih =>
        refine hO ℓ _ fun v => ?_
        rw [← hmove p ℓ v, e2 ℓ, ih, Matrix.mul_zero, map_zero, map_zero, add_zero]
    refine Prod.ext (funext fun ℓ => Subtype.ext (hY ℓ)) (funext fun ℓ => Subtype.ext ?_)
    have h : ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
      + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
      + (p.2 ℓ : (κ ℓ).Wt) = 0 := e2 ℓ
    rw [hY, hY, sub_zero, map_zero, map_zero, zero_add, zero_add] at h
    exact h
  -- they are flat
  have hflat : ∀ η ∈ LinearMap.range Φ, ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (fun θ' => skiplessFam κ χ θ' x) θ η = 0 := by
    rintro _ ⟨p, rfl⟩ x
    exact fderiv_skiplessFam_eq_zero κ hκ hχ θ (Φ p) (Y := fun ℓ => (p.1 ℓ : Matrix d d ℝ))
      (fun ℓ => (p.1 ℓ).2) rfl rfl (hmove p) x
  -- the count of the directions
  have hdim : (L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
      ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      HiddenNorm.finrank_lie, smul_eq_mul]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ => hVdim ℓ) _
  have h := funDimOf_add_finrank_le (skiplessFam κ χ) θ (fun x =>
    (analyticOnNhd_skiplessFam hκ hχ x θ (Set.mem_univ _)).differentiableAt) _ hflat
  omega

/-- **The functional dimension over the inputs without ties is at most the one of a batch** in which
every combination of patterns occurs: at an input without ties, the network moves as the one with
fixed patterns. -/
theorem funDimOn_le_batch {b : Bool} {s : Fin L → Routed T d} {χ : HiddenNorm L}
    (hs : ∀ ℓ, (s ℓ).Calm) (hχ : χ.Pos) {n : ℕ} (pat : Fin (n + 1) → ∀ ℓ, (s ℓ).Pat)
    (hpat : Function.Surjective pat) (θ : NetParams d dIn dOut (RoutedWts s)) :
    funDimOn (routedFam b s χ) {x | Admissible b s χ θ x} θ
      ≤ Skips.funDimOf (batchFam b s χ pat) θ := by
  have hdiffB : ∀ x, DifferentiableAt ℝ (fun θ' => batchFam (dOut := dOut) b s χ pat θ' x) θ :=
    fun x => (analyticOnNhd_netFam (fun ℓ => (hs ℓ).analytic_batch n fun i => pat i ℓ) hχ x θ
      (Set.mem_univ _)).differentiableAt
  have hfix : ∀ x ∈ {x | Admissible b s χ θ x}, HasFDerivAt (fun θ' => routedFam b s χ θ' x)
      (fderiv ℝ (fun θ' => fixedFam b s χ (patternAt b s χ θ x) θ' x) θ) θ := by
    intro x hx
    have h1 : DifferentiableAt ℝ (fun θ' => fixedFam (dOut := dOut) b s χ
        (patternAt b s χ θ x) θ' x) θ :=
      (analyticOnNhd_netFam (fun ℓ => (hs ℓ).analytic _) hχ x θ (Set.mem_univ _)).differentiableAt
    refine h1.hasFDerivAt.congr_of_eventuallyEq ?_
    have h2 : Tendsto (fun θ' : NetParams d dIn dOut (RoutedWts s) => (θ', x)) (𝓝 θ) (𝓝 (θ, x)) :=
      (Continuous.prodMk_left x).tendsto θ
    filter_upwards [h2.eventually (eventually_fixed (fun ℓ => (hs ℓ).analytic)
      (fun ℓ => (hs ℓ).calm_nhds) hχ hx)] with θ' hθ'
    exact hθ'.2.2
  have h1 := funDimOn_add_finrank (routedFam b s χ) {x | Admissible b s χ θ x} θ
    fun x hx => (hfix x hx).differentiableAt
  have h2 := funDimOf_add_finrank_flatOf (batchFam b s χ pat) θ hdiffB
  have h3 : flatOf (batchFam b s χ pat) θ
      ≤ flatOn (routedFam b s χ) {x | Admissible b s χ θ x} θ := by
    intro η hη
    refine mem_flatOn.2 fun x hx => ?_
    obtain ⟨i, hi⟩ := hpat (patternAt b s χ θ x)
    -- the input `x` in every block
    let X : Matrix (Fin (n + 1) × T) dIn ℝ := Matrix.of fun p => x p.2
    let l : Matrix (Fin (n + 1) × T) dOut ℝ →L[ℝ] Matrix T dOut ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => block v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have h4 := (l.hasFDerivAt.comp θ (hdiffB X).hasFDerivAt).fderiv
    have h5 : (l ∘ fun θ' => batchFam b s χ pat θ' X) = fun θ' => fixedFam b s χ (pat i) θ' x :=
      funext fun θ' => batchFam_apply pat θ' X i
    rw [h5] at h4
    rw [(hfix x hx).fderiv, ← hi]
    have h6 := DFunLike.congr_fun h4 η
    refine h6.trans ?_
    have h7 : fderiv ℝ (fun θ' => batchFam b s χ pat θ' X) θ η = 0 := mem_flatOf.1 hη X
    exact (congrArg l h7).trans (map_zero l)
  have h4 := Submodule.finrank_mono h3
  omega

end Abstract

namespace MoEKind

variable {T : Type} [Fintype T]

/-- **The experts have at least `d` hidden units together.** -/
def WideExperts (d : Type) [Fintype d] : MoEKind T → Prop
  | ordinary _ => True
  | @experts _ _ _ J _ _ _ _ _ => Fintype.card d ≤ Fintype.card J

/-- If all patterns occur, the symmetries of the layer are those with all experts in use. -/
private theorem symOf_univ {d : Type} [Fintype d] [Nonempty T] (κ : MoEKind T) {t : T}
    (h : κ.Scope d t) : κ.symOf d Set.univ = κ.sym (Fintype.card d) := by
  classical
  cases κ with
  | ordinary κ => rfl
  | experts ρ X J k r ex =>
    obtain ⟨hX, -, -, h2⟩ := h
    have hall : ∀ S : Finset X, S ∈ selected (T := T) Set.univ := fun S =>
      ⟨fun _ => S, Set.mem_univ _, t, rfl⟩
    have h3 : Module.finrank ℝ ((ρ.gating X).still (selected (T := T) Set.univ)) = ρ.shift := by
      cases ρ with
      | softmaxSelected =>
        exact finrank_still_softmaxSelected_of_linked fun x y =>
          Relation.EqvGen.rel x y ⟨_, hall Finset.univ, Finset.mem_univ x, Finset.mem_univ y⟩
      | softmaxAll =>
        obtain ⟨x⟩ := hX
        exact finrank_still_softmaxAll ⟨_, hall Finset.univ, x, Finset.mem_univ x⟩
      | sigmoidSelected =>
        exact finrank_still_sigmoidSelected fun x =>
          ⟨_, hall Finset.univ, by rw [Finset.card_univ]; exact (h2 rfl).2, Finset.mem_univ x⟩
    show moeSym (ρ.gating X) ex (selected (T := T) Set.univ) (Fintype.card d) = _
    rw [moeSym_of_all _ fun j => ⟨_, hall Finset.univ, Finset.mem_univ _⟩, h3]
    rfl

/-- **There is a pattern for which the outputs of the layer span every direction:** the one in which
every token uses all experts. -/
private theorem exists_spans {d : Type} [Fintype d] [Nonempty T] (κ : MoEKind T)
    (hd : 2 ≤ Fintype.card d) {t : T} (h : κ.SkiplessScope d t) (hw : κ.WideExperts d) :
    ∃ π : (κ.routed d).Pat, Generically fun q : (κ.routed d).Wt =>
      ∀ Y : Matrix d d ℝ, (∀ v, ((κ.routed d).batch fun _ : Fin 1 => π).out q v * Y = 0) →
        Y = 0 := by
  classical
  have hg := κ.goodSkipless hd h
  have h1 : ∀ π : (κ.routed d).Pat, κ.Linked d (Set.range fun _ : Fin 1 => π) →
      Generically fun q : (κ.routed d).Wt => ∀ Y : Matrix d d ℝ,
        (∀ v, ((κ.routed d).batch fun _ : Fin 1 => π).out q v * Y = 0) → Y = 0 := fun π hπ =>
    generically_out_mul_eq_zero (hg.analytic_batch 0 _) (hg.chained 0 _ hπ)
  cases κ with
  | ordinary κ => exact ⟨(), h1 () trivial⟩
  | experts ρ X J k r ex =>
    refine ⟨fun _ : T => Finset.univ, h1 _ ⟨⟨_, 0, rfl⟩, ?_⟩⟩
    have hS : ∀ S ∈ selected (T := T) (Set.range fun _ : Fin 1 => fun _ : T =>
        (Finset.univ : Finset X)), S = Finset.univ := by
      rintro _ ⟨_, ⟨_, rfl⟩, _, rfl⟩
      rfl
    have hJ : Fintype.card d ≤ shared ex Finset.univ Finset.univ := by
      refine le_trans (show Fintype.card d ≤ Fintype.card J from hw) (le_of_eq ?_)
      rw [shared, Finset.filter_true_of_mem fun j _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        Finset.card_univ]
    refine ⟨fun S hS' => by rw [hS S hS']; exact hJ, fun S hS' S' hS'' => ?_⟩
    rw [hS S hS', hS S' hS'']
    exact Relation.EqvGen.refl _

end MoEKind

/-! ### The theorems -/

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **The bound without skips,** for almost all weights and whatever the tokens select: the
functional dimension over the inputs without ties is at most the number of parameters minus
`(L + 1) dim 𝔤` minus the symmetries of the layers with all experts in use. -/
theorem ae_funDimOn_moe_skipless_le (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t) (hw : ∀ ℓ, (κ ℓ).WideExperts d)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ,
      funDimOn (routedFam false (moeLayers d κ) χ) {x | Admissible false (moeLayers d κ) χ θ x} θ
          + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
        ≤ Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  classical
  have hgood := fun ℓ => (κ ℓ).goodSkipless hd (hκ ℓ)
  choose π₀ hπ₀ using fun ℓ => (κ ℓ).exists_spans hd (hκ ℓ) (hw ℓ)
  -- a batch in which every combination of patterns occurs
  have := Fintype.ofFinite (∀ ℓ, (moeLayers d κ ℓ).Pat)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos_iff.2 ⟨π₀⟩ : 0 < Fintype.card (∀ ℓ, (moeLayers d κ ℓ).Pat)).ne'
  let pat : Fin (n + 1) ≃ ∀ ℓ, (moeLayers d κ ℓ).Pat :=
    (finCongr hn.symm).trans (Fintype.equivFin _).symm
  have hrange : ∀ ℓ, (Set.range fun i => pat i ℓ) = Set.univ := fun ℓ =>
    Set.eq_univ_of_forall fun π => ⟨pat.symm (Function.update π₀ ℓ π), by
      show pat (pat.symm _) ℓ = π
      rw [Equiv.apply_symm_apply, Function.update_self]⟩
  have hsym : ∀ ℓ, ((moeLayers d κ ℓ).batch fun i => pat i ℓ).HasSymmetries
      ((κ ℓ).sym (Fintype.card d)) := by
    intro ℓ
    have h1 := (hgood ℓ).symmetric n fun i => pat i ℓ
    rw [hrange ℓ, (κ ℓ).symOf_univ (hκ ℓ).scope] at h1
    exact h1
  -- the outputs of the batch span every direction, since those of one block do
  have hsp : ∀ ℓ, Generically fun q : ((moeLayers d κ ℓ).batch fun i => pat i ℓ).Wt =>
      ∀ Y : Matrix d d ℝ,
        (∀ v, ((moeLayers d κ ℓ).batch fun i => pat i ℓ).out q v * Y = 0) → Y = 0 := by
    intro ℓ
    refine (hπ₀ ℓ).mono fun q hq Y hY => hq Y fun v => ?_
    let i₀ := pat.symm π₀
    have hi₀ : pat i₀ = π₀ := pat.apply_symm_apply π₀
    have h1 := hY (Matrix.of fun p => v (0, p.2))
    refine Matrix.ext fun p j => ?_
    have h2 := congrFun (congrFun h1 (i₀, p.2)) j
    have hp : p = (0, p.2) := Prod.ext (Subsingleton.elim _ _) rfl
    rw [hp]
    have h3 : ((moeLayers d κ ℓ).batch fun i => pat i ℓ).out q (Matrix.of fun p => v (0, p.2))
        (i₀, p.2) = ((moeLayers d κ ℓ).batch fun _ : Fin 1 => π₀ ℓ).out q v (0, p.2) := by
      show (fun m => ∑ w, (moeLayers d κ ℓ).f (pat i₀ ℓ) q.1 _ p.2 w * q.2 w m) = _
      rw [hi₀]
      rfl
    have h4 : ∀ (M : Matrix (Fin (n + 1) × T) d ℝ) (M' : Matrix (Fin 1 × T) d ℝ),
        M (i₀, p.2) = M' (0, p.2) → (M * Y) (i₀, p.2) j = (M' * Y) (0, p.2) j := by
      intro M M' hM
      show ∑ w, M (i₀, p.2) w * Y w j = ∑ w, M' (0, p.2) w * Y w j
      rw [hM]
    exact (h4 _ _ h3).symm.trans h2
  have hbound := ae_funDimOf_skiplessFam_le_of_spans (dIn := dIn) (dOut := dOut)
    (fun ℓ => (moeLayers d κ ℓ).batch fun i => pat i ℓ) (fun ℓ => (κ ℓ).sym (Fintype.card d)) χ hχ
      hIn hsym hsp μ
  filter_upwards [hbound] with θ hθ
  have h1 := funDimOn_le_batch (b := false) (s := moeLayers d κ) (χ := χ)
    (fun ℓ => (hgood ℓ).toCalm) hχ pat pat.surjective θ
  exact (Nat.add_le_add_right h1 _).trans hθ

/-- **The skips raise the functional dimension by at least `L dim 𝔤`,** for almost all weights, if
every token attends to itself: `L d²` without normalization, and `L d (d - 1)/2` under pre-RMSNorm.
Every mixture has at most `d + 1` experts and at least `d` hidden units. -/
theorem ae_funDimOn_moe_gain_le (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t)
    (hE : ∀ ℓ, (κ ℓ).FewExperts d) (hk : ∀ ℓ, (κ ℓ).Several) (hw : ∀ ℓ, (κ ℓ).WideExperts d)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ,
      funDimOn (routedFam false (moeLayers d κ) χ) {x | Admissible false (moeLayers d κ) χ θ x} θ
          + L * χ.dim (Fintype.card d)
        ≤ funDimOn (routedFam true (moeLayers d κ) χ)
            {x | Admissible true (moeLayers d κ) χ θ x} θ := by
  filter_upwards [ae_funDimOn_moe_eq κ χ hχ hd hIn hOut t (fun ℓ => (hκ ℓ).scope) hE hk μ,
    ae_funDimOn_moe_skipless_le κ χ hχ hd hIn t hκ hw μ] with θ h1 h2
  have h3 : (L + 1) * χ.dim (Fintype.card d)
      = L * χ.dim (Fintype.card d) + χ.dim (Fintype.card d) := by ring
  omega

end MoE
