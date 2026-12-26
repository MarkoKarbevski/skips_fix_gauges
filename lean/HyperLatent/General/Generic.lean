import SkipsLean.Generic.AnalyticZeroSet

/-!
# Properties of generic points

"For almost all weights" in the paper always means: outside the zero set of an analytic function
that does not vanish everywhere. `Generically P` states this for a property `P` of the points of a
finite-dimensional space. It implies that `P` holds almost everywhere for every additive Haar
measure (`Generically.ae`), and it passes to products of spaces without any measure
(`Generically.comp_linearMap`), which is why single layers are treated with it.
-/

namespace HyperLatent

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The property `P` holds at generic points:** where an analytic function that is not zero
everywhere does not vanish. -/
def Generically (P : E → Prop) : Prop :=
  ∃ G : E → ℝ, AnalyticOnNhd ℝ G Set.univ ∧ (∃ x, G x ≠ 0) ∧ ∀ x, G x ≠ 0 → P x

namespace Generically

variable {P Q : E → Prop}

/-- A generic property holds somewhere. -/
theorem exists_mem (h : Generically P) : ∃ x, P x := by
  obtain ⟨G, _, ⟨x, hx⟩, hP⟩ := h
  exact ⟨x, hP x hx⟩

/-- A generic property holds almost everywhere. -/
theorem ae [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h : Generically P)
    (μ : Measure E) [μ.IsAddHaarMeasure] : ∀ᵐ x ∂μ, P x := by
  obtain ⟨G, hG, hne, hP⟩ := h
  -- the zero set of `G` is null
  have h0 : ∀ᵐ x ∂μ, G x ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using Skips.measure_zeroSet_of_analytic μ hG hne
  exact h0.mono hP

theorem mono (h : Generically P) (hPQ : ∀ x, P x → Q x) : Generically Q := by
  obtain ⟨G, hG, hne, hP⟩ := h
  exact ⟨G, hG, hne, fun x hx => hPQ x (hP x hx)⟩

/-- A property that holds everywhere is generic. -/
theorem of_forall (h : ∀ x, P x) : Generically P := by
  -- the constant function `1`
  exact ⟨fun _ => 1, analyticOnNhd_const, ⟨0, one_ne_zero⟩, fun x _ => h x⟩

/-- Two generic properties hold together at generic points. -/
theorem and (hP : Generically P) (hQ : Generically Q) : Generically fun x => P x ∧ Q x := by
  obtain ⟨G, hG, ⟨x, hx⟩, hP⟩ := hP
  obtain ⟨H, hH, ⟨y, hy⟩, hQ⟩ := hQ
  refine ⟨fun z => G z * H z, hG.mul hH, ?_, fun z hz =>
    ⟨hP z (left_ne_zero_of_mul hz), hQ z (right_ne_zero_of_mul hz)⟩⟩
  by_contra hall
  push Not at hall
  -- on the line through `x` and `y`, a product of two analytic functions of one variable that
  -- are not zero everywhere is not zero everywhere
  have hl : AnalyticOnNhd ℝ (fun t : ℝ => x + t • (y - x)) Set.univ :=
    analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
  have hGl : AnalyticOnNhd ℝ (fun t : ℝ => G (x + t • (y - x))) Set.univ :=
    hG.comp hl (Set.mapsTo_univ _ _)
  have hHl : AnalyticOnNhd ℝ (fun t : ℝ => H (x + t • (y - x))) Set.univ :=
    hH.comp hl (Set.mapsTo_univ _ _)
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hGl hHl (fun t _ => hall _)
    isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ 0)
    rw [zero_smul, add_zero] at h0
    exact hx h0
  · have h1 := h 1 (Set.mem_univ 1)
    rw [one_smul, add_sub_cancel] at h1
    exact hy h1

/-- Finitely many generic properties hold together at generic points. -/
theorem all {ι : Type*} [Finite ι] {P : ι → E → Prop} (h : ∀ i, Generically (P i)) :
    Generically fun x => ∀ i, P i x := by
  classical
  have := Fintype.ofFinite ι
  -- one property after the other, by induction on the set of indices
  have key : ∀ s : Finset ι, Generically fun x => ∀ i ∈ s, P i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact of_forall fun x i hi => absurd hi (Finset.notMem_empty i)
    | insert i s _ ih =>
      refine ((h i).and ih).mono fun x hx j hj => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hx.1
      · exact hx.2 j hj
  exact (key Finset.univ).mono fun x hx i => hx i (Finset.mem_univ i)

/-- A property of a coordinate of the point: `P (l x)` for a continuous linear map `l` onto the
space of `P`. -/
theorem comp_linearMap {P : F → Prop} (h : Generically P) (l : E →L[ℝ] F)
    (hl : Function.Surjective l) : Generically fun x => P (l x) := by
  obtain ⟨G, hG, ⟨y, hy⟩, hP⟩ := h
  obtain ⟨x, rfl⟩ := hl y
  exact ⟨fun x => G (l x), hG.comp (l.analyticOnNhd Set.univ) (Set.mapsTo_univ _ _), ⟨x, hy⟩,
    fun x hx => hP (l x) hx⟩

end Generically

end HyperLatent
