import SkipsLean.Dimension.SubmersionNull
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A family with fewer numbers than the functional dimension misses almost every function

Paper (extended abstract): the proposition "No lossless reduction goes further", part (ii), and
its proof in the appendix, for any family of functions.

`F θ : 𝒳 → 𝒴` is a family of functions with parameters `θ` in a finite-dimensional space `P`. In
the applications it is a network, and at almost every `θ` the Jacobian of the outputs on some finite
batch has rank at least `r`: this is the functional dimension. `G β : 𝒳 → 𝒴` is any other family,
with parameters `β` in a set `V` of a space `B` of dimension less than `r`, and `G β x` is locally
Lipschitz in `β` for every input `x`. Then for almost every `θ` no `β` has `G β = F θ`.

The functions may be defined on a part of the inputs only, as a network under RMSNorm with `ε = 0`
is: `D θ` is the set of the inputs at which `F θ` is defined, and `V x` the set of the `β` for which
`G β` is defined at `x`. `ae_forall_exists_ne_of_locallyLipschitzOn` is for such functions,
`ae_forall_ne_of_locallyLipschitzOn` for functions that are defined everywhere.

The proof: near `θ₀`, a linear map `π` of the outputs on a batch to `ℝ^m`, `m ≥ r`, gives a map
`π ∘ F_X` whose derivative is onto. The values of `π ∘ G_X` have Hausdorff dimension at most
`dim B < m`, so they form a set of measure zero, and so does its preimage under `π ∘ F_X`
(`Dimension/SubmersionNull.lean`). Sard's theorem is not used. The step that needs only that the
values of `π ∘ G_X` form a null set is a theorem of its own, `ae_forall_exists_ne_of_null_images`;
`Lossless/Pieces.lean` applies it to families that jump, and to families with no condition.
-/

namespace Skips

open MeasureTheory Filter Topology
open scoped NNReal

/-- For a linear map `A : E → Y` of rank `m`, a linear `π : Y → ℝ^m` with `π ∘ A` onto. -/
private theorem exists_surjective_comp_ll {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (A : E →L[ℝ] Y) :
    ∃ π : Y →L[ℝ] (Fin (Module.finrank ℝ (LinearMap.range A.toLinearMap)) → ℝ),
      Function.Surjective (π.comp A) := by
  set R := LinearMap.range A.toLinearMap
  -- a left inverse `p` of the inclusion `R → Y`, and coordinates `e` on `R`
  obtain ⟨p, hp⟩ := R.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype R)
  let e : R ≃ₗ[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun ℝ).symm
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ p), fun v => ?_⟩
  obtain ⟨w, hw⟩ := (e.symm v).2
  refine ⟨w, ?_⟩
  have hpv : p (e.symm v : Y) = e.symm v := LinearMap.congr_fun hp (e.symm v)
  show e (p (A w)) = v
  have hw' : A w = (e.symm v : Y) := hw
  rw [hw', hpv, LinearEquiv.apply_symm_apply]

/-- The linear maps onto a finite-dimensional space form an open set: with a right inverse `N` of
`A`, the determinant of `A' ∘ N` is continuous in `A'` and equal to `1` at `A`. -/
private theorem eventually_surjective_ll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (A : E →L[ℝ] (Fin m → ℝ)) (hA : Function.Surjective A) :
    ∀ᶠ A' in 𝓝 A, Function.Surjective (A' : E →L[ℝ] (Fin m → ℝ)) := by
  obtain ⟨N, hN⟩ := (A : E →ₗ[ℝ] (Fin m → ℝ)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hA)
  let N' : (Fin m → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap N
  have hc : Continuous fun A' : E →L[ℝ] (Fin m → ℝ) => (A'.comp N').det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have h1 : (A.comp N').det ≠ 0 := by
    have h : A.comp N' = ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
      ext v i
      exact congrFun (LinearMap.congr_fun hN _) i
    have h2 : (ContinuousLinearMap.id ℝ (Fin m → ℝ)).det = 1 := LinearMap.det_id
    rw [h, h2]
    exact one_ne_zero
  filter_upwards [hc.continuousAt.eventually_ne h1] with A' hA' v
  have hbij := (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det
    ((A'.comp N' : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))).2
      (isUnit_iff_ne_zero.2 hA'))
  obtain ⟨w, hw⟩ := hbij.2 v
  exact ⟨N' w, hw⟩

/-- **The image of a set of dimension less than `m` in `ℝ^m` under a locally Lipschitz map is
null.** -/
theorem volume_image_eq_zero_of_locallyLipschitzOn {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] {m : ℕ} (hm : Module.finrank ℝ B < m)
    {g : B → Fin m → ℝ} {V : Set B} (hg : LocallyLipschitzOn V g) : volume (g '' V) = 0 := by
  -- the image has Hausdorff dimension at most `dim B < m`
  have h1 : dimH (g '' V) ≤ Module.finrank ℝ B := by
    refine (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
      ((dimH_mono (Set.subset_univ V)).trans (Real.dimH_univ_eq_finrank B).le)
    obtain ⟨K, t, ht, hK⟩ := hg hx
    exact ⟨K, t, ht, hK⟩
  have h2 : dimH (g '' V) < ((m : ℝ≥0) : ENNReal) := by
    refine h1.trans_lt ?_
    exact_mod_cast hm
  -- the volume of `ℝ^m` is the Hausdorff measure of dimension `m`
  refine measure_zero_of_dimH_lt (d := (m : ℝ≥0)) ?_ h2
  have h3 := hausdorffMeasure_pi_real (ι := Fin m)
  rw [Fintype.card_fin] at h3
  rw [NNReal.coe_natCast, h3]

/-- Finitely many locally Lipschitz maps, followed by a linear map of the tuple of their values. -/
private theorem locallyLipschitzOn_comp_pi_ll {B 𝒴 Z : Type*} [NormedAddCommGroup B]
    [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
    (π : (Fin n → 𝒴) →L[ℝ] Z) {g : B → Fin n → 𝒴} {V : Set B}
    (hg : ∀ i, LocallyLipschitzOn V fun β => g β i) : LocallyLipschitzOn V fun β => π (g β) := by
  intro β hβ
  -- on the intersection of the neighbourhoods, the largest of the constants serves
  choose K t ht hK using fun i => hg i hβ
  refine ⟨‖π‖₊ * Finset.univ.sup K, ⋂ i, t i, Filter.iInter_mem.2 ht, ?_⟩
  refine π.lipschitzWith.comp_lipschitzOnWith ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  refine ((hK i).dist_le_mul x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.2 (Finset.le_sup (f := K) (Finset.mem_univ i))) dist_nonneg

/-- **The core of the proposition, part (ii):** no condition on how `G β` depends on `β`, only that
the values of `G` on every finite batch, seen through any linear map to `ℝ^m` with `m ≥ r`, form a
null set. `D θ` is the set of the inputs at which `F θ` is defined and `V x` the set of the `β` for
which `G β` is defined at `x`. If at almost every `θ` there is a finite batch of inputs at which
`F θ'` is defined for all `θ'` near `θ`, and on which the outputs are `C¹` near `θ` with a Jacobian
of rank at least `r`, then for almost every `θ` every `G β` differs from `F θ`: at some input at
which `F θ` is defined, `G β` is not defined or has another value. -/
theorem ae_forall_exists_ne_of_null_images {P B 𝒳 𝒴 : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup 𝒴]
    [NormedSpace ℝ 𝒴] [FiniteDimensional ℝ 𝒴] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → 𝒳 → 𝒴) (D : P → Set 𝒳) (G : B → 𝒳 → 𝒴) (V : 𝒳 → Set B) (r : ℕ)
    (hG : ∀ (n : ℕ) (X : Fin n → 𝒳) (m : ℕ) (π : (Fin n → 𝒴) →L[ℝ] (Fin m → ℝ)), r ≤ m →
      volume ((fun β => π fun i => G β (X i)) '' ⋂ i, V (X i)) = 0)
    (hF : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → 𝒳), (∀ᶠ θ' in 𝓝 θ, ∀ i, X i ∈ D θ') ∧
      ContDiffAt ℝ 1 (fun θ' => fun i => F θ' (X i)) θ ∧
      r ≤ Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => F θ' (X i)) θ).toLinearMap)) :
    ∀ᵐ θ ∂μ, ∀ β, ∃ x ∈ D θ, β ∈ V x → G β x ≠ F θ x := by
  -- it suffices that the bad `θ` near a `θ₀` as in `hF` form a null set
  set S := {θ | ∃ (n : ℕ) (X : Fin n → 𝒳), (∀ᶠ θ' in 𝓝 θ, ∀ i, X i ∈ D θ') ∧
      ContDiffAt ℝ 1 (fun θ' => fun i => F θ' (X i)) θ ∧
      r ≤ Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => F θ' (X i)) θ).toLinearMap)} with hS
  set N := {θ | ¬ ∀ β, ∃ x ∈ D θ, β ∈ V x → G β x ≠ F θ x} with hN
  have hloc : μ (S ∩ N) = 0 := by
    refine measure_null_of_locally_null _ fun θ₀ hθ₀ => ?_
    obtain ⟨n, X, hD, hC, hr⟩ := hθ₀.1
    set f : P → Fin n → 𝒴 := fun θ' => fun i => F θ' (X i) with hf
    -- a linear map `π` of the outputs with `π ∘ Df(θ₀)` onto `ℝ^m`
    obtain ⟨π, hπ⟩ := exists_surjective_comp_ll (fderiv ℝ f θ₀)
    -- an open `U ∋ θ₀` on which the batch is in the domain, `f` is `C¹` and `π ∘ Df` is onto
    have hC' : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 1 f θ := hC.eventually (by simp)
    have hsurj : ∀ᶠ θ in 𝓝 θ₀, Function.Surjective (π.comp (fderiv ℝ f θ)) := by
      have h1 : ContinuousAt (fderiv ℝ f) θ₀ := (hC.fderiv_right (m := 0) le_rfl).continuousAt
      have h2 : ContinuousAt (fun θ => π.comp (fderiv ℝ f θ)) θ₀ :=
        ContinuousAt.comp (g := fun A : P →L[ℝ] (Fin n → 𝒴) => π.comp A)
          (continuous_const.clm_comp continuous_id).continuousAt h1
      exact h2.eventually (eventually_surjective_ll _ hπ)
    obtain ⟨U, hU, hUo, hθU⟩ := mem_nhds_iff.1 ((hD.and hC').and hsurj)
    have hfU : ContDiffOn ℝ 1 (fun θ => π (f θ)) U := fun θ hθ =>
      (π.contDiff.contDiffAt.comp θ (hU hθ).1.2).contDiffWithinAt
    have hsU : ∀ θ ∈ U, Function.Surjective (fderiv ℝ (fun θ => π (f θ)) θ) := fun θ hθ => by
      have h1 : DifferentiableAt ℝ f θ := (hU hθ).1.2.differentiableAt one_ne_zero
      have h2 : fderiv ℝ (fun θ => π (f θ)) θ = π.comp (fderiv ℝ f θ) :=
        (π.hasFDerivAt.comp θ h1.hasFDerivAt).fderiv
      rw [h2]
      exact (hU hθ).2
    -- the values of `π ∘ G_X` form a null set `C`
    have hC0 : volume ((fun β => π fun i => G β (X i)) '' ⋂ i, V (X i)) = 0 := hG n X _ π hr
    have hnull := measure_inter_preimage_eq_zero_of_surjective_fderiv μ volume
      (fun θ => π (f θ)) U hUo hfU hsU _ hC0
    -- the bad `θ` in `U` lie in the preimage of `C`
    refine ⟨S ∩ N ∩ U, inter_mem_nhdsWithin _ (hUo.mem_nhds hθU), measure_mono_null ?_ hnull⟩
    rintro θ ⟨⟨-, hθN⟩, hθU'⟩
    refine ⟨hθU', ?_⟩
    simp only [hN, Set.mem_ofPred_eq] at hθN
    push Not at hθN
    obtain ⟨β, hβ⟩ := hθN
    have hX := (hU hθU').1.1
    refine ⟨β, Set.mem_iInter.2 fun i => (hβ _ (hX i)).1, ?_⟩
    show π (fun i => G β (X i)) = π (f θ)
    congr 1
    funext i
    exact (hβ _ (hX i)).2
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ => ?_) (measure_union_null (ae_iff.1 hF) hloc)
  by_cases hθS : θ ∈ S
  · exact Or.inr ⟨hθS, hθ⟩
  · exact Or.inl hθS

/-- **The proposition, part (ii), for functions that may be defined on a part of the inputs.** `D θ`
is the set of the inputs at which `F θ` is defined and `V x` the set of the `β` for which `G β` is
defined at `x`. If at almost every `θ` there is a finite batch of inputs at which `F θ'` is defined
for all `θ'` near `θ`, and on which the outputs are `C¹` near `θ` with a Jacobian of rank more than
`dim B`, then for almost every `θ` every `G β` differs from `F θ`: at some input at which `F θ` is
defined, `G β` is not defined or has another value. -/
theorem ae_forall_exists_ne_of_locallyLipschitzOn {P B 𝒳 𝒴 : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup 𝒴]
    [NormedSpace ℝ 𝒴] [FiniteDimensional ℝ 𝒴] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → 𝒳 → 𝒴) (D : P → Set 𝒳) (G : B → 𝒳 → 𝒴) (V : 𝒳 → Set B)
    (hG : ∀ x, LocallyLipschitzOn (V x) fun β => G β x)
    (hF : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → 𝒳), (∀ᶠ θ' in 𝓝 θ, ∀ i, X i ∈ D θ') ∧
      ContDiffAt ℝ 1 (fun θ' => fun i => F θ' (X i)) θ ∧
      Module.finrank ℝ B < Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => F θ' (X i)) θ).toLinearMap)) :
    ∀ᵐ θ ∂μ, ∀ β, ∃ x ∈ D θ, β ∈ V x → G β x ≠ F θ x := by
  refine ae_forall_exists_ne_of_null_images μ F D G V (Module.finrank ℝ B + 1)
    (fun n X m π hm => ?_) hF
  refine volume_image_eq_zero_of_locallyLipschitzOn hm ?_
  exact locallyLipschitzOn_comp_pi_ll π fun i => (hG (X i)).mono (Set.iInter_subset _ i)

/-- **The proposition, part (ii):** let `G β`, `β ∈ V`, be functions that depend on `β` in a locally
Lipschitz way at every input, with `V` in a space of dimension less than the rank of the Jacobian of
the outputs of `F` on some finite batch, at almost every `θ`. Then for almost every `θ` no `β ∈ V`
has `G β = F θ`. -/
theorem ae_forall_ne_of_locallyLipschitzOn {P B 𝒳 𝒴 : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup 𝒴]
    [NormedSpace ℝ 𝒴] [FiniteDimensional ℝ 𝒴] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → 𝒳 → 𝒴) (G : B → 𝒳 → 𝒴) (V : Set B)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x)
    (hF : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → 𝒳),
      ContDiffAt ℝ 1 (fun θ' => fun i => F θ' (X i)) θ ∧
      Module.finrank ℝ B < Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => F θ' (X i)) θ).toLinearMap)) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ F θ := by
  have h := ae_forall_exists_ne_of_locallyLipschitzOn μ F (fun _ => Set.univ) G (fun _ => V) hG
    (hF.mono fun θ ⟨n, X, h1, h2⟩ => ⟨n, X, by simp, h1, h2⟩)
  filter_upwards [h] with θ hθ β hβ heq
  obtain ⟨x, -, hx⟩ := hθ β
  exact hx hβ (congrFun heq x)

end Skips
