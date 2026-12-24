import SkipsLean.Lossless.Theorem

/-!
# A lossless reduction that reaches the bound leaves no redundant entry

Paper (extended abstract): Appendix B, "Exact reduction inside the layers", part (iv), "No entry
that remains is redundant": "For almost all values of the entries that are not fixed, the Jacobian
of the reduced network in these entries has full column rank on some batch of inputs: the reduced
network has as many parameters as its functional dimension."

It holds for every lossless parameter reduction that fixes as many entries as the proposition "No
lossless reduction goes further" allows, `P - r`, where `r` is the functional dimension at almost
all weights. The reduced network then has `r` free entries. If the Jacobian in the free entries had
a rank below `r` on every batch at all values of the free entries, the values of `r` of the outputs
on a batch, over all reduced networks, would form a null set, by Sard's theorem in equal dimensions
(in Mathlib). But they contain the values of these outputs at almost all weights, which do not.

`Params.fill I c β`: the weights with the fixed values `c` at the entries in `I` and the numbers
`β` at the other entries.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- For a linear map `A : E → Y` whose rank is the size of `ι`, a linear `π : Y → ℝ^ι` with `π ∘ A`
onto. -/
private theorem exists_surjective_comp_tight {E Y ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : E →L[ℝ] Y) (hA : Module.finrank ℝ (LinearMap.range A.toLinearMap) = Fintype.card ι) :
    ∃ π : Y →L[ℝ] (ι → ℝ), Function.Surjective (π.comp A) := by
  set R := LinearMap.range A.toLinearMap
  -- a left inverse `p` of the inclusion `R → Y`, and coordinates `e` on `R`
  obtain ⟨p, hp⟩ := R.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype R)
  let e : R ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (hA.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ p), fun v => ?_⟩
  obtain ⟨w, hw⟩ := (e.symm v).2
  refine ⟨w, ?_⟩
  have hpv : p (e.symm v : Y) = e.symm v := LinearMap.congr_fun hp (e.symm v)
  show e (p (A w)) = v
  have hw' : A w = (e.symm v : Y) := hw
  rw [hw', hpv, LinearEquiv.apply_symm_apply]

/-- The linear maps onto `ℝ^ι` form an open set: with a right inverse `N` of `A`, the determinant
of `A' ∘ N` is continuous in `A'` and equal to `1` at `A`. -/
private theorem eventually_surjective_tight {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] (ι → ℝ)) (hA : Function.Surjective A) :
    ∀ᶠ A' in nhds A, Function.Surjective (A' : E →L[ℝ] (ι → ℝ)) := by
  obtain ⟨N, hN⟩ := (A : E →ₗ[ℝ] (ι → ℝ)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hA)
  let N' : (ι → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap N
  have hc : Continuous fun A' : E →L[ℝ] (ι → ℝ) => (A'.comp N').det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have h1 : (A.comp N').det ≠ 0 := by
    have h : A.comp N' = ContinuousLinearMap.id ℝ (ι → ℝ) :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hN v
    have h2 : (ContinuousLinearMap.id ℝ (ι → ℝ)).det = 1 := LinearMap.det_id
    rw [h, h2]
    exact one_ne_zero
  filter_upwards [hc.continuousAt.eventually_ne h1] with A' hA' v
  have hbij := (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det
    ((A'.comp N' : (ι → ℝ) →L[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))).2
      (isUnit_iff_ne_zero.2 hA'))
  obtain ⟨w, hw⟩ := hbij.2 v
  exact ⟨N' w, hw⟩

/-- The determinant of the derivative of an analytic map `ℝ^ι → ℝ^ι` is analytic. -/
private theorem analyticOnNhd_det_fderiv_tight {ι : Type*} [Fintype ι]
    {Ψ : (ι → ℝ) → ι → ℝ} (hΨ : AnalyticOnNhd ℝ Ψ Set.univ) :
    AnalyticOnNhd ℝ (fun β => (fderiv ℝ Ψ β).det) Set.univ := by
  classical
  -- the determinant is that of the matrix of the derivative, a polynomial in its entries
  have h1 : (fun β => (fderiv ℝ Ψ β).det)
      = fun β => (Matrix.of fun i j => fderiv ℝ Ψ β (Pi.single j 1) i).det := by
    funext β
    show LinearMap.det (fderiv ℝ Ψ β).toLinearMap = _
    rw [← LinearMap.det_toMatrix']
    rfl
  rw [h1]
  -- each entry is a linear function of the derivative, which is analytic
  have h2 : ∀ i j, AnalyticOnNhd ℝ (fun β => fderiv ℝ Ψ β (Pi.single j 1) i) Set.univ := by
    intro i j
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j (1 : ℝ)))).analyticOnNhd _).comp
        hΨ.fderiv (Set.mapsTo_univ _ _)
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ => h2 (σ i) i)

/-- Let the outputs `f` depend on the weights `θ` in an analytic way, with a Jacobian of rank `|ι|`
at one `θ₀`, and let `γ` be an analytic family of weights with parameters in `ℝ^ι` that reaches the
outputs of almost all weights. Then the Jacobian of `f ∘ γ` has the kernel `0` at almost every
parameter. -/
private theorem ae_ker_eq_bot_of_reach_tight {P Y ι : Type*} [Fintype ι] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (μ : Measure P)
    [μ.IsAddHaarMeasure] {f : P → Y} (hf : AnalyticOnNhd ℝ f Set.univ) {γ : (ι → ℝ) → P}
    (hγ : AnalyticOnNhd ℝ γ Set.univ) (hreach : ∀ᵐ θ ∂μ, ∃ β, f (γ β) = f θ) {θ₀ : P}
    (hθ₀ : Module.finrank ℝ (LinearMap.range (fderiv ℝ f θ₀).toLinearMap) = Fintype.card ι) :
    ∀ᵐ β : ι → ℝ, LinearMap.ker (fderiv ℝ (fun β' => f (γ β')) β).toLinearMap = ⊥ := by
  -- a linear map `π` of the outputs with `π ∘ Df(θ₀)` onto `ℝ^ι`
  obtain ⟨π, hπ⟩ := exists_surjective_comp_tight (ι := ι) (fderiv ℝ f θ₀) hθ₀
  have hΦ : AnalyticOnNhd ℝ (fun θ => π (f θ)) Set.univ :=
    (π.analyticOnNhd _).comp hf (Set.mapsTo_univ _ _)
  have hg : AnalyticOnNhd ℝ (fun β => f (γ β)) Set.univ := hf.comp hγ (Set.mapsTo_univ _ _)
  have hΨ : AnalyticOnNhd ℝ (fun β => π (f (γ β))) Set.univ :=
    (π.analyticOnNhd _).comp hg (Set.mapsTo_univ _ _)
  have hΦ₀ : Function.Surjective (fderiv ℝ (fun θ => π (f θ)) θ₀) := by
    have h1 : fderiv ℝ (fun θ => π (f θ)) θ₀ = π.comp (fderiv ℝ f θ₀) :=
      (π.hasFDerivAt.comp θ₀ (hf θ₀ (Set.mem_univ _)).differentiableAt.hasFDerivAt).fderiv
    rw [h1]
    exact hπ
  -- the determinant of the derivative of `Ψ = π ∘ f ∘ γ` is not zero at some `β`
  have hne : ∃ β, (fderiv ℝ (fun β => π (f (γ β))) β).det ≠ 0 := by
    by_contra h0
    push Not at h0
    -- otherwise the values of `Ψ` form a null set, by Sard's theorem in equal dimensions
    have hN : volume ((fun β => π (f (γ β))) '' Set.univ) = 0 :=
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (f' := fderiv ℝ (fun β => π (f (γ β))))
        (fun β _ => (hΨ β (Set.mem_univ _)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        fun β _ => h0 β
    -- near `θ₀` the derivative of `π ∘ f` is onto
    obtain ⟨U, hU, hUo, hθU⟩ := mem_nhds_iff.1
      ((hΦ.fderiv θ₀ (Set.mem_univ _)).continuousAt.eventually
        (eventually_surjective_tight _ hΦ₀))
    -- so the weights in `U` with outputs in this null set form a null set
    have hnull := measure_inter_preimage_eq_zero_of_surjective_fderiv μ volume
      (fun θ => π (f θ)) U hUo
      (fun θ _ => (hΦ θ (Set.mem_univ _)).contDiffAt.contDiffWithinAt) (fun θ hθ => hU hθ) _ hN
    -- but these are almost all weights in `U`
    have hU0 : μ U = 0 := by
      refine measure_mono_null (fun θ hθ => ?_) (measure_union_null (ae_iff.1 hreach) hnull)
      by_cases hβ : ∃ β, f (γ β) = f θ
      · obtain ⟨β, hβ⟩ := hβ
        exact Or.inr ⟨hθ, β, Set.mem_univ _, congrArg π hβ⟩
      · exact Or.inl hβ
    exact hUo.measure_ne_zero μ ⟨θ₀, hθU⟩ hU0
  -- the determinant is analytic, so it is not zero at almost every `β`
  have hae := measure_zeroSet_of_analytic (volume : Measure (ι → ℝ))
    (analyticOnNhd_det_fderiv_tight hΨ) hne
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hae] with β hβ
  -- there `π ∘ D(f ∘ γ)` is injective, and so is `D(f ∘ γ)`
  have h1 : fderiv ℝ (fun β => π (f (γ β))) β = π.comp (fderiv ℝ (fun β' => f (γ β')) β) :=
    (π.hasFDerivAt.comp β (hg β (Set.mem_univ _)).differentiableAt.hasFDerivAt).fderiv
  have h2 : LinearMap.ker (fderiv ℝ (fun β => π (f (γ β))) β).toLinearMap = ⊥ := by
    by_contra h3
    exact hβ (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h3)
  rw [eq_bot_iff, ← h2]
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have hv' : fderiv ℝ (fun β' => f (γ β')) β v = 0 := hv
  show fderiv ℝ (fun β => π (f (γ β))) β v = 0
  rw [h1]
  show π (fderiv ℝ (fun β' => f (γ β')) β v) = 0
  rw [hv', map_zero]

/-- The weights with the fixed values `c` at the entries in `I` and the numbers `β` at the entries
that are not fixed. -/
noncomputable def Params.fill {A : Arch T d L} (I : Finset (Params.Entry A dIn dOut))
    (c : Params.Entry A dIn dOut → ℝ) (β : {e // e ∉ I} → ℝ) : Params A dIn dOut := by
  classical
  exact Params.entryEquiv.symm fun e => if h : e ∉ I then β ⟨e, h⟩ else c e

variable {A : Arch T d L} {S : Fin L → Matrix d d ℝ} [DecidableEq (Params.Entry A dIn dOut)]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq (Params.Entry A dIn dOut)] in
/-- `fill` has the fixed values at the entries in `I`. -/
theorem Params.entry_fill_of_mem {I : Finset (Params.Entry A dIn dOut)}
    (c : Params.Entry A dIn dOut → ℝ) (β : {e // e ∉ I} → ℝ) {e : Params.Entry A dIn dOut}
    (he : e ∈ I) : (Params.fill I c β).entry e = c e := by
  unfold Params.fill
  rw [Params.entry_entryEquiv_symm]
  exact dite_eq_right fun h => h he

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq (Params.Entry A dIn dOut)] in
/-- `fill` has the numbers `β` at the entries that are not fixed. -/
theorem Params.entry_fill_of_notMem {I : Finset (Params.Entry A dIn dOut)}
    (c : Params.Entry A dIn dOut → ℝ) (β : {e // e ∉ I} → ℝ) (e : {e // e ∉ I}) :
    (Params.fill I c β).entry e.1 = β e := by
  unfold Params.fill
  rw [Params.entry_entryEquiv_symm]
  exact dite_eq_left e.2

variable {I : Finset (Params.Entry A dIn dOut)}

omit [Fintype T] [DecidableEq (Params.Entry A dIn dOut)] in
/-- The weights `fill I c β` depend on `β` in an analytic way: they are affine in `β`. -/
private theorem analyticOnNhd_fill_tight [Fintype {e // e ∉ I}] (c : Params.Entry A dIn dOut → ℝ) :
    AnalyticOnNhd ℝ (fun β : {e // e ∉ I} → ℝ => Params.fill I c β) Set.univ := by
  classical
  -- each number is a coordinate of `β` or a constant
  have h1 : AnalyticOnNhd ℝ (fun β : {e // e ∉ I} → ℝ =>
      fun e : Params.Entry A dIn dOut => if h : e ∉ I then β ⟨e, h⟩ else c e) Set.univ := by
    refine AnalyticOnNhd.pi fun e => ?_
    by_cases h : e ∉ I
    · simp only [h, not_false_eq_true, dite_true]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {e // e ∉ I} => ℝ)
        ⟨e, h⟩).analyticOnNhd _
    · simp only [h, dite_false]
      exact analyticOnNhd_const
  -- the weights are a linear function of the numbers at their entries
  have h2 := ((LinearMap.toContinuousLinearMap (Params.entryEquiv (A := A) (dIn := dIn)
    (dOut := dOut)).symm.toLinearMap).analyticOnNhd Set.univ).comp h1 (Set.mapsTo_univ _ _)
  refine h2.congr isOpen_univ fun β _ => ?_
  unfold Params.fill
  show Params.entryEquiv.symm _ = Params.entryEquiv.symm _
  congr!

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq (Params.Entry A dIn dOut)] in
/-- Weights with the values `c` at the entries in `I` are `fill` of their other entries. -/
private theorem fill_entry_tight {c : Params.Entry A dIn dOut → ℝ} {θ : Params A dIn dOut}
    (hθ : ∀ e ∈ I, θ.entry e = c e) : Params.fill I c (fun e => θ.entry e.1) = θ := by
  refine Params.entryEquiv.injective (funext fun e => ?_)
  show (Params.fill I c _).entry e = θ.entry e
  by_cases he : e ∈ I
  · rw [Params.entry_fill_of_mem c _ he, hθ e he]
  · exact Params.entry_fill_of_notMem c _ ⟨e, he⟩

omit [Fintype T] in
/-- A reduction that fixes `P - r` entries leaves `r` entries free. -/
private theorem card_free_tight {r : ℕ}
    (hI : I.card + r = Module.finrank ℝ (Params A dIn dOut)) :
    Fintype.card {e // e ∉ I} = r := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Params.card_entry]
  omega

/-- **No entry that remains is redundant:** let `r` be the functional dimension at almost all
weights, and let a lossless parameter reduction fix exactly `P - r` entries. For almost all values
`β` of the other entries, the Jacobian of the reduced network in these entries has the kernel `0`
on some batch of inputs. -/
theorem IsLosslessReduction.ae_exists_ker_eq_bot {μ : Measure (Params A dIn dOut)}
    [μ.IsAddHaarMeasure] {I : Finset (Params.Entry A dIn dOut)}
    {c : Params.Entry A dIn dOut → ℝ} (h : IsLosslessReduction A S μ I c)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, funDim A S θ = r)
    (hI : I.card + r = Module.finrank ℝ (Params A dIn dOut)) :
    ∀ᵐ β : {e // e ∉ I} → ℝ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      LinearMap.ker (fderiv ℝ (fun β' => evalBatch A S X (Params.fill I c β')) β).toLinearMap
        = ⊥ := by
  -- weights `θ₀` and a batch `X` on which the rank of the Jacobian is `r`
  obtain ⟨θ₀, hθ₀⟩ := hr.exists
  obtain ⟨n, X, hX⟩ := exists_jacobianRank_eq_funDim (S := S) θ₀
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ (evalBatch A S X) θ₀).toLinearMap)
      = Fintype.card {e // e ∉ I} := (hX.trans hθ₀).trans (card_free_tight hI).symm
  -- the outputs on the batch are analytic in the weights
  have hB : AnalyticOnNhd ℝ (evalBatch A S X : Params A dIn dOut → Fin n → Matrix T dOut ℝ)
      Set.univ := AnalyticOnNhd.pi fun i => analyticOnNhd_eval_params A S hf hχ (X i)
  -- the reduced networks have the outputs of almost all networks
  have hreach : ∀ᵐ θ ∂μ, ∃ β, evalBatch A S X (Params.fill I c β) = evalBatch A S X θ := by
    filter_upwards [h] with θ ⟨θ', hθ', heq⟩
    refine ⟨fun e => θ'.entry e.1, ?_⟩
    rw [fill_entry_tight hθ']
    funext i
    exact congrFun heq (X i)
  filter_upwards [ae_ker_eq_bot_of_reach_tight μ hB (analyticOnNhd_fill_tight c) hreach hrank]
    with β hβ
  exact ⟨n, X, hβ⟩

/-- **The reduced network has as many parameters as its functional dimension:** under the same
hypotheses, for almost all values `β` of the entries that are not fixed, the reduced weights
`fill I c β` have the functional dimension `r`, the number of these entries. -/
theorem IsLosslessReduction.ae_funDim_fill {μ : Measure (Params A dIn dOut)}
    [μ.IsAddHaarMeasure] {I : Finset (Params.Entry A dIn dOut)}
    {c : Params.Entry A dIn dOut → ℝ} (h : IsLosslessReduction A S μ I c)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, funDim A S θ = r)
    (hI : I.card + r = Module.finrank ℝ (Params A dIn dOut)) :
    Fintype.card {e // e ∉ I} = r ∧
      ∀ᵐ β : {e // e ∉ I} → ℝ, funDim A S (Params.fill I c β) = r := by
  refine ⟨card_free_tight hI, ?_⟩
  filter_upwards [h.ae_exists_ker_eq_bot hf hχ hr hI] with β ⟨n, X, hβ⟩
  refine le_antisymm ?_ ?_
  · -- `r` is the largest value: the value at any weights is a lower bound at almost all weights
    obtain ⟨θ, h1, h2⟩ := ((ae_funDim_ge A S hf hχ μ (Params.fill I c β)).and hr).exists
    exact h1.trans_eq h2
  · -- the Jacobian in the free entries has rank `r`, and the one in all weights has at least that
    have hB : AnalyticOnNhd ℝ (evalBatch A S X : Params A dIn dOut → Fin n → Matrix T dOut ℝ)
        Set.univ := AnalyticOnNhd.pi fun i => analyticOnNhd_eval_params A S hf hχ (X i)
    have h1 : fderiv ℝ (fun β' => evalBatch A S X (Params.fill I c β')) β
        = (fderiv ℝ (evalBatch A S X) (Params.fill I c β)).comp
          (fderiv ℝ (fun β' => Params.fill I c β') β) :=
      ((hB _ (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp β
        (analyticOnNhd_fill_tight c β (Set.mem_univ _)).differentiableAt.hasFDerivAt).fderiv
    have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hβ)
    rw [Module.finrank_fintype_fun_eq_card, card_free_tight hI, h1] at h2
    refine h2.symm.trans_le (le_trans ?_ (jacobianRank_le_funDim _ X))
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

end Skips
