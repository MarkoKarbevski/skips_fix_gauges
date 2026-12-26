import LinearHybrid.General.Isolated
import HyperLatent.General.Families

/-!
# A part of a layer

If a layer is the sum of two layers with weights of their own, and the sum can be isolated, then so
can each of the two (`isolated_of_sum`). The reason is that a layer has at least its generic number
of flat directions at all weights (`le_finrank_flatOf`).

The use is for softmax attention without an output gate: a layer with too few heads for the theorem
of `HyperLatent` is a part of one with enough heads.
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d]

/-- **At all parameters, an analytic family has at least its generic number of flat directions.** -/
theorem le_finrank_flatOf_of_generic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ}
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) {m : ℕ}
    (h : Generically fun q => m ≤ Module.finrank ℝ (flatOf F q)) (p : P) :
    m ≤ Module.finrank ℝ (flatOf F p) := by
  let _ : MeasurableSpace P := borel _
  have _ : BorelSpace P := ⟨rfl⟩
  -- parameters at which the functional dimension is at least that at `p`
  obtain ⟨q, h1, h2⟩ := ((ae_funDimOf_ge (Measure.addHaar : Measure P) F hF p).and
    (h.ae Measure.addHaar)).exists
  have h3 := funDimOf_add_finrank_flatOf F p fun x => (hF x p (Set.mem_univ _)).differentiableAt
  have h4 := funDimOf_add_finrank_flatOf F q fun x => (hF x q (Set.mem_univ _)).differentiableAt
  omega

/-- At all weights, a layer has at least its generic number of flat directions. -/
theorem le_finrank_flatOf {s : LayerSpec T d} {sym : ℕ} (hs : s.HasSymmetries sym) (q : s.Wt) :
    sym ≤ Module.finrank ℝ (flatOf s.out q) := by
  refine le_finrank_flatOf_of_generic (F := s.out) (fun v q' _ => ?_)
    (hs.generic_flat.mono fun q' => ?_) q
  · exact (hs.analytic (q', v) (Set.mem_univ _)).comp_of_eq (f := fun q' : s.Wt => (q', v))
      (analyticAt_id.prod analyticAt_const) rfl
  · rintro ⟨V, hV, hVf⟩
    exact hV.trans (Submodule.finrank_mono fun η hη => mem_flatOf.2 (hVf η hη))

/-- **A part of a layer:** if `s'` is the sum of `s` and `s₀`, with separate weights, and `s'` can
be isolated up to `sym + sym₀` symmetries, where `s₀` has `sym₀` symmetries, then `s` can be
isolated up to `sym` symmetries. -/
theorem isolated_of_sum {s s₀ s' : LayerSpec T d} {sym sym₀ : ℕ} (e : (s.Wt × s₀.Wt) ≃ₗ[ℝ] s'.Wt)
    (he : ∀ q q₀ v, s'.out (e (q, q₀)) v = s.out q v + s₀.out q₀ v)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (hs₀ : s₀.HasSymmetries sym₀) (h : Isolated s' (sym + sym₀)) : Isolated s sym := by
  intro χ hχ U _ _ _ R hR
  obtain ⟨q', hq'⟩ := h χ hχ U R hR
  obtain ⟨⟨q, q₀⟩, rfl⟩ := e.surjective q'
  refine ⟨q, ?_⟩
  -- the motion of the sum
  have h1 : ∀ v η η₀, fderiv ℝ (fun q' => s'.out q' v) (e (q, q₀)) (e (η, η₀))
      = fderiv ℝ (fun q' => s.out q' v) q η + fderiv ℝ (fun q' => s₀.out q' v) q₀ η₀ := by
    intro v η η₀
    have e1 : DifferentiableAt ℝ (fun q' => s.out q' v) q :=
      ((hs (q, v) (Set.mem_univ _)).comp_of_eq (f := fun q' : s.Wt => (q', v))
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
    have e2 : DifferentiableAt ℝ (fun q' => s₀.out q' v) q₀ :=
      ((hs₀.analytic (q₀, v) (Set.mem_univ _)).comp_of_eq (f := fun q' : s₀.Wt => (q', v))
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
    let i : s'.Wt →L[ℝ] s.Wt × s₀.Wt := e.symm.toLinearMap.toContinuousLinearMap
    have e3 : ∀ p, i (e p) = p := e.symm_apply_apply
    have e4 : (fun q' => s'.out q' v) = fun q' => s.out (i q').1 v + s₀.out (i q').2 v := by
      funext q'
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective q'
      rw [he, e3]
    have e5 : HasFDerivAt (fun q' => s.out (i q').1 v + s₀.out (i q').2 v)
        ((fderiv ℝ (fun q' => s.out q' v) q).comp ((ContinuousLinearMap.fst ℝ _ _).comp i)
          + (fderiv ℝ (fun q' => s₀.out q' v) q₀).comp ((ContinuousLinearMap.snd ℝ _ _).comp i))
        (e (q, q₀)) := by
      refine HasFDerivAt.add ?_ ?_
      · refine HasFDerivAt.comp (e (q, q₀)) (g := fun q' => s.out q' v) (f := fun q' => (i q').1) ?_
          ((ContinuousLinearMap.fst ℝ s.Wt s₀.Wt).comp i).hasFDerivAt
        rw [show (i (e (q, q₀))).1 = q from congrArg Prod.fst (e3 _)]
        exact e1.hasFDerivAt
      · refine HasFDerivAt.comp (e (q, q₀)) (g := fun q' => s₀.out q' v)
          (f := fun q' => (i q').2) ?_
          ((ContinuousLinearMap.snd ℝ s.Wt s₀.Wt).comp i).hasFDerivAt
        rw [show (i (e (q, q₀))).2 = q₀ from congrArg Prod.snd (e3 _)]
        exact e2.hasFDerivAt
    rw [e4, e5.fderiv]
    show fderiv ℝ (fun q' => s.out q' v) q (i (e (η, η₀))).1
      + fderiv ℝ (fun q' => s₀.out q' v) q₀ (i (e (η, η₀))).2 = _
    rw [e3]
  -- a solution for the part, and a flat direction of the other part, give a solution for the sum
  let l : commonKer (fun h => (motion s χ q h).coprod (R h)) × flatOf s₀.out q₀ →ₗ[ℝ]
      commonKer (fun h => (motion s' χ (e (q, q₀)) h).coprod (R h)) :=
    LinearMap.codRestrict _ ((e.toLinearMap.comp
      (((LinearMap.fst ℝ s.Wt U).comp ((Submodule.subtype _).comp (LinearMap.fst ℝ _ _))).prod
        ((Submodule.subtype _).comp (LinearMap.snd ℝ _ _)))).prod
          ((LinearMap.snd ℝ s.Wt U).comp ((Submodule.subtype _).comp (LinearMap.fst ℝ _ _)))) (by
      rintro ⟨⟨⟨η, u⟩, hη⟩, ⟨η₀, hη₀⟩⟩
      refine mem_commonKer.2 fun h => ?_
      have h2 : fderiv ℝ (fun q' => s.out q' (χ.map h)) q η + R h u = 0 := mem_commonKer.1 hη h
      show fderiv ℝ (fun q' => s'.out q' (χ.map h)) (e (q, q₀)) (e (η, η₀)) + R h u = 0
      have h3 : fderiv ℝ (fun q' => s₀.out q' (χ.map h)) q₀ η₀ = 0 := mem_flatOf.1 hη₀ (χ.map h)
      rw [h1, h3, add_zero, h2])
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 ?_
    rintro ⟨⟨⟨η, u⟩, hη⟩, ⟨η₀, hη₀⟩⟩ hx
    have h2 : e (η, η₀) = 0 := congrArg Prod.fst (congrArg Subtype.val hx)
    have h3 : u = 0 := congrArg Prod.snd (congrArg Subtype.val hx)
    have h4 : (η, η₀) = (0 : s.Wt × s₀.Wt) := (map_eq_zero_iff e e.injective).1 h2
    have h5 : η = 0 := congrArg Prod.fst h4
    have h6 : η₀ = 0 := congrArg Prod.snd h4
    exact Prod.ext (Subtype.ext (Prod.ext h5 h3)) (Subtype.ext h6)
  have h2 := LinearMap.finrank_le_finrank_of_injective hl
  rw [Module.finrank_prod] at h2
  have h3 := le_finrank_flatOf hs₀ q₀
  omega

end LinearHybrid
