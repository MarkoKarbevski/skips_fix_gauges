import LinearHybrid.General.FreeNumbers
import LinearHybrid.General.Isolated

/-!
# Analytic families of linear maps at generic parameters

* `generically_injective`: if a linear map that depends analytically on a parameter is injective at
  one parameter, it is injective at generic parameters.
* `generically_finrank_commonKer_le`: the common kernel of a family of linear maps that depend
  analytically on a parameter is at generic parameters no larger than at any given one.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **An analytic family of linear maps that is injective at one parameter** is injective at generic
parameters. -/
theorem generically_injective (J : P → U →ₗ[ℝ] E)
    (hJ : ∀ u, AnalyticOnNhd ℝ (fun p => J p u) Set.univ) {p₀ : P} (h : Function.Injective (J p₀)) :
    Generically fun p => Function.Injective (J p) := by
  classical
  obtain ⟨L, hL⟩ := (J p₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  let b := Module.finBasis ℝ U
  -- the determinant of `L ∘ J p`
  refine ⟨fun p => (LinearMap.toMatrix b b (L ∘ₗ J p)).det, ?_, ⟨p₀, ?_⟩, fun p hp => ?_⟩
  · have h1 : ∀ i j, AnalyticOnNhd ℝ (fun p => LinearMap.toMatrix b b (L ∘ₗ J p) i j) Set.univ := by
      intro i j
      have h2 : (fun p => LinearMap.toMatrix b b (L ∘ₗ J p) i j)
          = fun p => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ L) (J p (b j)) :=
        funext fun p => by
          rw [LinearMap.toMatrix_apply]
          rfl
      rw [h2]
      exact fun p hp => (ContinuousLinearMap.analyticAt _ _).comp (hJ (b j) p hp)
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => h1 _ _)
  · show (LinearMap.toMatrix b b (L ∘ₗ J p₀)).det ≠ 0
    rw [hL, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  · have h1 : LinearMap.ker (L ∘ₗ J p) = ⊥ := by
      have h2 : IsUnit (LinearMap.det (L ∘ₗ J p)) := by
        rw [isUnit_iff_ne_zero, ← LinearMap.det_toMatrix b]
        exact hp
      exact LinearMap.ker_eq_bot.2 (LinearEquiv.ofIsUnitDet (f := L ∘ₗ J p) (v := b) (v' := b) (by
        rw [LinearMap.det_toMatrix]
        exact h2)).injective
    exact fun x y hxy => LinearMap.ker_eq_bot.1 h1 (congrArg L hxy)

/-- **The common kernel at generic parameters is no larger than at `p₀`,** for linear maps `J p x`
that are analytic in the parameter `p`. -/
theorem generically_finrank_commonKer_le {X : Type*} (J : P → X → U →ₗ[ℝ] E)
    (hJ : ∀ x u, AnalyticOnNhd ℝ (fun p => J p x u) Set.univ) (p₀ : P) :
    Generically fun p =>
      Module.finrank ℝ (commonKer (J p)) ≤ Module.finrank ℝ (commonKer (J p₀)) := by
  classical
  -- finitely many maps give the common kernel at `p₀`, and `C` is a complement of it
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq fun x => LinearMap.ker (J p₀ x)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (commonKer (J p₀))
  let M : P → C →ₗ[ℝ] (s → E) := fun p => LinearMap.pi fun x => J p x ∘ₗ C.subtype
  have h1 : Function.Injective (M p₀) := by
    refine (injective_iff_map_eq_zero (M p₀)).2 fun c hc => ?_
    have h2 : (c : U) ∈ commonKer (J p₀) := by
      rw [commonKer, ← hs]
      exact (Submodule.mem_iInf _).2 fun x => (Submodule.mem_iInf _).2 fun hx =>
        LinearMap.mem_ker.2 (congrFun hc ⟨x, hx⟩)
    have h3 : (c : U) ∈ (⊥ : Submodule ℝ U) := by
      rw [← hC.inf_eq_bot]
      exact ⟨h2, c.2⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 h3)
  refine (generically_injective M (fun c => AnalyticOnNhd.pi fun x => hJ x c) h1).mono
    fun p hp => ?_
  refine finrank_le_of_disjoint_compl hC ((Submodule.eq_bot_iff _).2 fun u hu => ?_)
  have h2 : (⟨u, hu.2⟩ : C) = 0 := (injective_iff_map_eq_zero (M p)).1 hp _
    (funext fun x => mem_commonKer.1 hu.1 x)
  exact congrArg Subtype.val h2

end LinearHybrid
