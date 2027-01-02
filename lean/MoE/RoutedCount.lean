import MoE.Routed
import MoE.FunDimOn

/-!
# The functional dimension of networks that choose patterns

Let the layers of a network, with or without skips, choose patterns. Suppose that for fixed patterns
on a finite batch of inputs the functional dimension is known for almost all weights, and depends
only on the sets `𝒬_ℓ` of the patterns that are used in the layers `ℓ`:

  `Params - base - ∑_ℓ sym ℓ 𝒬_ℓ`.

Then for almost all weights `θ`, over the inputs without ties, the network has the functional
dimension

  `Params - base - ∑_ℓ sym ℓ (seen ℓ θ)`,

where `seen ℓ θ` are the patterns that occur in the layer `ℓ` at some input without ties
(`ae_funDimOn_of_count`).

The proof. There are finitely many patterns, so for almost all weights the count holds for all fixed
patterns on all finite batches. Take a batch of inputs without ties at which every pattern of
`seen ℓ θ` occurs, for every `ℓ`, and that already decides which directions are flat. Near these
inputs the patterns do not change. So a direction is flat for the network if and only if it is flat
for the network with these fixed patterns: one inclusion holds as the outputs are analytic in the
inputs, the other one as the batch decides.

* `ae_funDimOn_routed`: **with skips,** `base = dim 𝔤`, if the layers with fixed patterns can be
  isolated (`Routed.Good`).
* `ae_funDimOn_routed_skipless`: **without skips,** `base = (L + 1) dim 𝔤`, for almost all weights
  at which the patterns that occur have a property `ok` with which the layers are chained
  (`Routed.GoodSkipless`).
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-- **What the count uses of every layer that chooses patterns:** with fixed patterns it is
analytic, on one input and on a finite batch, and a calm choice is locally constant. -/
structure Routed.Calm (s : Routed T d) : Prop where
  analytic : ∀ π, AnalyticOnNhd ℝ (fun p : (s.fixed π).Wt × Matrix T d ℝ =>
    (s.fixed π).out p.1 p.2) Set.univ
  analytic_batch : ∀ (n : ℕ) (π : Fin (n + 1) → s.Pat),
    AnalyticOnNhd ℝ (fun p : (s.batch π).Wt × Matrix (Fin (n + 1) × T) d ℝ =>
      (s.batch π).out p.1 p.2) Set.univ
  calm_nhds : ∀ R v, s.calm R v → ∀ᶠ p : s.In × Matrix T d ℝ in 𝓝 (R, v),
    s.calm p.1 p.2 ∧ s.route p.1 p.2 = s.route R v

/-- **With skips:** on every finite batch of inputs, the layer with the fixed patterns `π i` has the
symmetries `sym {π i}` and can be isolated up to them. -/
structure Routed.Good (s : Routed T d) (sym : Set s.Pat → ℕ) : Prop extends s.Calm where
  symmetric : ∀ (n : ℕ) (π : Fin (n + 1) → s.Pat), (s.batch π).HasSymmetries (sym (Set.range π))
  isolated : ∀ (n : ℕ) (π : Fin (n + 1) → s.Pat), Isolated (s.batch π) (sym (Set.range π))

/-- **Without skips:** on every finite batch of inputs whose patterns `{π i}` have the property
`ok`, the layer with the fixed patterns `π i` has the symmetries `sym {π i}` and is chained up to
them. -/
structure Routed.GoodSkipless (s : Routed T d) (sym : Set s.Pat → ℕ) (ok : Set s.Pat → Prop) : Prop
    extends s.Calm where
  symmetric : ∀ (n : ℕ) (π : Fin (n + 1) → s.Pat), (s.batch π).HasSymmetries (sym (Set.range π))
  chained : ∀ (n : ℕ) (π : Fin (n + 1) → s.Pat), ok (Set.range π) →
    Chained (s.batch π) (sym (Set.range π))

variable {b : Bool} {s : Fin L → Routed T d} {χ : HiddenNorm L}

/-- **The flat directions of the network are those of the network with fixed patterns** on a batch
`X` of inputs without ties, if the batch decides which directions are flat. -/
private theorem flatOn_eq {ι : Type} [Fintype ι]
    (han : ∀ ℓ π, AnalyticOnNhd ℝ (fun p : ((s ℓ).fixed π).Wt × Matrix T d ℝ =>
      ((s ℓ).fixed π).out p.1 p.2) Set.univ)
    (hcalm : ∀ ℓ R v, (s ℓ).calm R v → ∀ᶠ p : (s ℓ).In × Matrix T d ℝ in 𝓝 (R, v),
      (s ℓ).calm p.1 p.2 ∧ (s ℓ).route p.1 p.2 = (s ℓ).route R v)
    (hχ : χ.Pos) (θ : NetParams d dIn dOut (RoutedWts s)) (X : ι → Matrix T dIn ℝ)
    (hX : ∀ i, Admissible b s χ θ (X i))
    (hbatch : ∀ ℓ, AnalyticOnNhd ℝ (fun p : ((s ℓ).batch fun i => patternAt b s χ θ (X i) ℓ).Wt
      × Matrix (ι × T) d ℝ =>
        ((s ℓ).batch fun i => patternAt b s χ θ (X i) ℓ).out p.1 p.2) Set.univ)
    (hdec : ∀ η, (∀ i, fderiv ℝ (fun θ' => routedFam b s χ θ' (X i)) θ η = 0) →
      η ∈ flatOn (routedFam b s χ) {x | Admissible b s χ θ x} θ) :
    flatOn (routedFam b s χ) {x | Admissible b s χ θ x} θ
      = flatOf (batchFam b s χ fun i => patternAt b s χ θ (X i)) θ := by
  set pat : ι → ∀ ℓ, (s ℓ).Pat := fun i => patternAt b s χ θ (X i) with hpat
  -- the network on the batch is analytic in the weights and the inputs together
  have hjoint : AnalyticOnNhd ℝ (fun p : NetParams d dIn dOut (RoutedWts s)
      × Matrix (ι × T) dIn ℝ => batchFam b s χ pat p.1 p.2) Set.univ :=
    analyticOnNhd_net_joint hbatch hχ
  have hdiff : ∀ x : Matrix (ι × T) dIn ℝ,
      DifferentiableAt ℝ (fun θ' => batchFam b s χ pat θ' x) θ := fun x =>
    ((hjoint (θ, x) (Set.mem_univ _)).comp_of_eq
      (f := fun θ' : NetParams d dIn dOut (RoutedWts s) => (θ', x))
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
  -- its motion in the block `i` is that of the network at the input `i` with fixed patterns
  have hblock : ∀ (x : Matrix (ι × T) dIn ℝ) (η) (i : ι),
      block (fderiv ℝ (fun θ' => batchFam b s χ pat θ' x) θ η) i
        = fderiv ℝ (fun θ' => fixedFam b s χ (pat i) θ' (block x i)) θ η := by
    intro x η i
    let l : Matrix (ι × T) dOut ℝ →L[ℝ] Matrix T dOut ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun v => block v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have h1 := (l.hasFDerivAt.comp θ (hdiff x).hasFDerivAt).fderiv
    have h2 : (l ∘ fun θ' => batchFam b s χ pat θ' x)
        = fun θ' => fixedFam b s χ (pat i) θ' (block x i) :=
      funext fun θ' => batchFam_apply pat θ' x i
    rw [h2] at h1
    exact (DFunLike.congr_fun h1 η).symm
  -- near an input without ties the network moves as the one with fixed patterns
  have hloc : ∀ i, ∀ᶠ x in 𝓝 (X i), Admissible b s χ θ x ∧ ∀ η,
      fderiv ℝ (fun θ' => routedFam b s χ θ' x) θ η
        = fderiv ℝ (fun θ' => fixedFam b s χ (pat i) θ' x) θ η := by
    intro i
    have h1 := (eventually_eventually_nhds.2 (eventually_fixed han hcalm hχ (hX i)))
    have h2 : Tendsto (fun x : Matrix T dIn ℝ => (θ, x)) (𝓝 (X i)) (𝓝 (θ, X i)) :=
      (Continuous.prodMk continuous_const continuous_id).tendsto _
    filter_upwards [h2.eventually h1] with x hx
    refine ⟨hx.self_of_nhds.1, fun η => ?_⟩
    have h3 : Tendsto (fun θ' : NetParams d dIn dOut (RoutedWts s) => (θ', x)) (𝓝 θ)
        (𝓝 (θ, x)) := (Continuous.prodMk continuous_id continuous_const).tendsto _
    have h4 : (fun θ' => routedFam b s χ θ' x) =ᶠ[𝓝 θ] fun θ' => fixedFam b s χ (pat i) θ' x := by
      filter_upwards [h3.eventually hx] with θ' hθ'
      exact hθ'.2.2
    rw [h4.fderiv_eq]
  refine le_antisymm (fun η hη => mem_flatOf.2 fun x => ?_) fun η hη => hdec η fun i => ?_
  · -- the motion at the batch `x` is analytic in `x` and vanishes near the batch `X`
    have h1 : AnalyticOnNhd ℝ (fun x : Matrix (ι × T) dIn ℝ =>
        fderiv ℝ (fun θ' => batchFam b s χ pat θ' x) θ η) Set.univ := fun x _ =>
      analyticAt_fderiv_partial hjoint θ η x
    let X' : Matrix (ι × T) dIn ℝ := Matrix.of fun p => X p.1 p.2
    have h2 : ∀ᶠ x in 𝓝 X', fderiv ℝ (fun θ' => batchFam b s χ pat θ' x) θ η = 0 := by
      have h3 : ∀ i, ∀ᶠ x in 𝓝 X', fderiv ℝ (fun θ' => fixedFam b s χ (pat i) θ' (block x i)) θ η
          = 0 := by
        intro i
        have h4 : Tendsto (fun x : Matrix (ι × T) dIn ℝ => block x i) (𝓝 X') (𝓝 (X i)) := by
          have h5 : Continuous fun x : Matrix (ι × T) dIn ℝ => block x i :=
            continuous_pi fun t => continuous_apply (i, t)
          exact h5.tendsto X'
        filter_upwards [h4.eventually (hloc i)] with x hx
        rw [← hx.2]
        exact mem_flatOn.1 hη _ hx.1
      filter_upwards [eventually_all.2 h3] with x hx
      funext p
      have h4 := hblock x η p.1
      rw [hx p.1] at h4
      exact congrFun h4 p.2
    exact h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ X') h2 (Set.mem_univ x)
  · rw [(hloc i).self_of_nhds.2]
    have h1 := hblock (Matrix.of fun p => X p.1 p.2) η i
    rw [mem_flatOf.1 hη] at h1
    exact h1.symm

/-- **The functional dimension of a network that chooses patterns** (see the header). `ok` is a
property of the patterns that are used, and the count is known for patterns with this property. -/
theorem ae_funDimOn_of_count (sym : ∀ ℓ, Set (s ℓ).Pat → ℕ) (ok : ∀ ℓ, Set (s ℓ).Pat → Prop)
    (base : ℕ) (hs : ∀ ℓ, (s ℓ).Calm) (hχ : χ.Pos)
    (μ : Measure (NetParams d dIn dOut (RoutedWts s)))
    (hcount : ∀ (n : ℕ) (pat : Fin (n + 1) → ∀ ℓ, (s ℓ).Pat),
      (∀ ℓ, ok ℓ (Set.range fun i => pat i ℓ)) → ∀ᵐ θ ∂μ, Skips.funDimOf (batchFam b s χ pat) θ
          + (base + ∑ ℓ, sym ℓ (Set.range fun i => pat i ℓ))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts s))) :
    ∀ᵐ θ ∂μ, (∃ x, Admissible b s χ θ x) → (∀ ℓ, ok ℓ (seen b s χ θ ℓ)) →
      funDimOn (routedFam b s χ) {x | Admissible b s χ θ x} θ
          + (base + ∑ ℓ, sym ℓ (seen b s χ θ ℓ))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts s)) := by
  classical
  -- the count for all fixed patterns on all finite batches
  have hall : ∀ᵐ θ ∂μ, ∀ (n : ℕ) (pat : Fin (n + 1) → ∀ ℓ, (s ℓ).Pat),
      (∀ ℓ, ok ℓ (Set.range fun i => pat i ℓ)) → Skips.funDimOf (batchFam b s χ pat) θ
          + (base + ∑ ℓ, sym ℓ (Set.range fun i => pat i ℓ))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts s)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun pat => by
      by_cases hok : ∀ ℓ, ok ℓ (Set.range fun i => pat i ℓ)
      · filter_upwards [hcount n pat hok] with θ h _
        exact h
      · exact Eventually.of_forall fun θ h => absurd h hok
  filter_upwards [hall] with θ hθ hadm hok
  obtain ⟨x₀, hx₀⟩ := hadm
  have han := fun ℓ => (hs ℓ).analytic
  have hcalm := fun ℓ => (hs ℓ).calm_nhds
  -- the outputs at the inputs without ties are differentiable
  have hdiff : ∀ x ∈ {x | Admissible b s χ θ x},
      DifferentiableAt ℝ (fun θ' => routedFam b s χ θ' x) θ := by
    intro x hx
    have h1 : Tendsto (fun θ' : NetParams d dIn dOut (RoutedWts s) => (θ', x)) (𝓝 θ)
        (𝓝 (θ, x)) := (Continuous.prodMk continuous_id continuous_const).tendsto _
    have h2 : (fun θ' => routedFam b s χ θ' x)
        =ᶠ[𝓝 θ] fun θ' => fixedFam b s χ (patternAt b s χ θ x) θ' x := by
      filter_upwards [h1.eventually (eventually_fixed han hcalm hχ hx)] with θ' hθ'
      exact hθ'.2.2
    exact ((analyticOnNhd_netFam (fun ℓ => han ℓ _) hχ x θ
      (Set.mem_univ _)).differentiableAt).congr_of_eventuallyEq h2
  -- a batch that decides, with one more input for every pattern that occurs
  obtain ⟨n₁, X₁, hX₁⟩ := exists_batch fun x : {x | Admissible b s χ θ x} =>
    (fderiv ℝ (fun θ' => routedFam b s χ θ' (x : Matrix T dIn ℝ)) θ).toLinearMap
  have hfin : ∀ ℓ, Finite (seen b s χ θ ℓ) := fun ℓ => Subtype.finite
  have := fun ℓ => Fintype.ofFinite (seen b s χ θ ℓ)
  let I : Type := Option (Fin n₁ ⊕ Σ ℓ, seen b s χ θ ℓ)
  let X₂ : I → Matrix T dIn ℝ := fun i => match i with
    | none => x₀
    | some (.inl i) => X₁ i
    | some (.inr p) => p.2.2.choose
  have hX₂ : ∀ i, Admissible b s χ θ (X₂ i) := by
    rintro (_ | i | p)
    · exact hx₀
    · exact (X₁ i).2
    · exact p.2.2.choose_spec.1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e : Fin (n + 1) ≃ I := (finCongr hn.symm).trans (Fintype.equivFin I).symm
  let X : Fin (n + 1) → Matrix T dIn ℝ := fun i => X₂ (e i)
  have hX : ∀ i, Admissible b s χ θ (X i) := fun i => hX₂ (e i)
  have hrange : ∀ ℓ, (Set.range fun i => patternAt b s χ θ (X i) ℓ) = seen b s χ θ ℓ := by
    intro ℓ
    ext π
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨X i, hX i, rfl⟩
    · intro hπ
      refine ⟨e.symm (some (.inr ⟨ℓ, π, hπ⟩)), ?_⟩
      show patternAt b s χ θ (X₂ (e (e.symm _))) ℓ = π
      rw [e.apply_symm_apply]
      exact hπ.choose_spec.2
  -- both networks have the same flat directions
  have hflat := flatOn_eq han hcalm hχ θ X hX
    (fun ℓ => (hs ℓ).analytic_batch n fun i => patternAt b s χ θ (X i) ℓ) fun η hη =>
      mem_flatOn.2 fun x hx => hX₁ η (fun i => by
        have h1 := hη (e.symm (some (.inl i)))
        have h2 : X (e.symm (some (.inl i))) = X₁ i := by
          show X₂ (e (e.symm _)) = _
          rw [e.apply_symm_apply]
        rw [h2] at h1
        exact h1) ⟨x, hx⟩
  have h1 := funDimOn_add_finrank (routedFam b s χ) {x | Admissible b s χ θ x} θ hdiff
  have h2 := funDimOf_add_finrank_flatOf
    (batchFam b s χ fun i => patternAt b s χ θ (X i)) θ fun x =>
    (analyticOnNhd_netFam (fun ℓ => (hs ℓ).analytic_batch n
      fun i => patternAt b s χ θ (X i) ℓ) hχ x θ (Set.mem_univ _)).differentiableAt
  have h3 := hθ n (fun i => patternAt b s χ θ (X i)) fun ℓ => by
    rw [hrange]
    exact hok ℓ
  simp only [hrange] at h3
  rw [hflat] at h1
  omega

/-- **With skips:** for almost all weights, over the inputs without ties, the functional dimension
is `Params - dim 𝔤 - ∑_ℓ sym ℓ (seen ℓ θ)`. -/
theorem ae_funDimOn_routed [Nonempty T] (sym : ∀ ℓ, Set (s ℓ).Pat → ℕ)
    (hs : ∀ ℓ, (s ℓ).Good (sym ℓ)) (hχ : χ.Pos) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (NetParams d dIn dOut (RoutedWts s))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (∃ x, Admissible true s χ θ x) →
      funDimOn (routedFam true s χ) {x | Admissible true s χ θ x} θ
          + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ (seen true s χ θ ℓ))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts s)) := by
  filter_upwards [ae_funDimOn_of_count (b := true) sym (fun _ _ => True) (χ.dim (Fintype.card d))
    (fun ℓ => (hs ℓ).toCalm) hχ μ fun n pat _ =>
      ae_funDimOf_residualFam_of_isolated (T := Fin (n + 1) × T)
        (fun ℓ => (s ℓ).batch fun i => pat i ℓ) (fun ℓ => sym ℓ (Set.range fun i => pat i ℓ)) χ hχ
          hIn hOut (fun ℓ => (hs ℓ).symmetric n _) (fun ℓ => (hs ℓ).isolated n _) μ] with θ hθ h
  exact hθ h fun _ => trivial

/-- **Without skips:** for almost all weights at which the patterns that occur have the property
`ok`, over the inputs without ties, the functional dimension is
`Params - (L + 1) dim 𝔤 - ∑_ℓ sym ℓ (seen ℓ θ)`. -/
theorem ae_funDimOn_routed_skipless [Nonempty T] (sym : ∀ ℓ, Set (s ℓ).Pat → ℕ)
    (ok : ∀ ℓ, Set (s ℓ).Pat → Prop) (hs : ∀ ℓ, (s ℓ).GoodSkipless (sym ℓ) (ok ℓ)) (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (NetParams d dIn dOut (RoutedWts s))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (∃ x, Admissible false s χ θ x) → (∀ ℓ, ok ℓ (seen false s χ θ ℓ)) →
      funDimOn (routedFam false s χ) {x | Admissible false s χ θ x} θ
          + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ (seen false s χ θ ℓ))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts s)) :=
  ae_funDimOn_of_count (b := false) sym ok ((L + 1) * χ.dim (Fintype.card d))
    (fun ℓ => (hs ℓ).toCalm) hχ μ fun n pat hok =>
      ae_funDimOf_skiplessFam_of_chained (T := Fin (n + 1) × T)
        (fun ℓ => (s ℓ).batch fun i => pat i ℓ) (fun ℓ => sym ℓ (Set.range fun i => pat i ℓ)) χ hχ
          hIn hOut (fun ℓ => (hs ℓ).symmetric n _) (fun ℓ => (hs ℓ).chained n _ (hok ℓ)) μ

end MoE
