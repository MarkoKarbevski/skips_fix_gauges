import SkipsLean.Tame.Sard
import SkipsLean.Tame.Slices
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# The connected components of the fibers of an analytic map

`G : ℝ^ι → ℝ^κ` is real-analytic. Let `c` be a value at which every point of the fiber `G = c` is
regular, and let `a` be any point. A point of a connected component of the fiber that is nearest
to `a` satisfies the equations of Lagrange, `x - a = ∑ λ_k ∇G_k(x)`, `G(x) = c`. These are
`|ι| + |κ|` equations in `|ι| + |κ|` unknowns, `lagrange G (x, λ) = (a, c)`. For almost every
`(a, c)` all solutions are nondegenerate, by Sard's theorem. So a bound on the number of the
nondegenerate solutions, for all right-hand sides, bounds the number of the connected components
of almost every fiber: they are at most as many as the nondegenerate zeros of this square system.
-/

namespace Skips

open MeasureTheory

/-- The nondegenerate solutions of the square system `f x = v`: those at which the derivative of `f`
is bijective. -/
def nondegZeros {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ι → ℝ) (v : ι → ℝ) : Set (ι → ℝ) :=
  {x | f x = v ∧ Function.Bijective (fderiv ℝ f x)}

/-- **The system of Lagrange** of a map `G : ℝ^ι → ℝ^κ`: `(x, λ) ↦ (x - ∑ λ_k ∇G_k(x), G(x))`. -/
noncomputable def lagrange {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (G : (ι → ℝ) → κ → ℝ) (u : ι ⊕ κ → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim
    (fun j => u (.inl j) -
      ∑ k, u (.inr k) * fderiv ℝ G (fun i => u (.inl i)) (Pi.single j 1) k)
    (fun k => G (fun i => u (.inl i)) k)

section Helpers

open Set Filter Topology

/-- Points of `T` that meet every connected component of `Z` bound the number of the components. -/
private lemma isUnionOfConnected_of_points_fib {X : Type*} [TopologicalSpace X] {Z T : Set X}
    {N : ℕ} (hT : T.encard ≤ N) (h : ∀ z ∈ Z, ∃ t ∈ T, t ∈ connectedComponentIn Z z) :
    IsUnionOfConnected N Z := by
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hT
  -- number the points of `T`, and pad with empty sets
  have e : T ≃ Fin T.ncard := hfin.equivFin.trans (finCongr (_root_.Nat.card_coe_set_eq T))
  refine ⟨fun j => if hj : j.1 < T.ncard then
    connectedComponentIn Z (e.symm ⟨j.1, hj⟩ : T) else ∅, fun j => ?_, ?_⟩
  · by_cases hj : j.1 < T.ncard
    · simp only [hj, dite_true]; exact isPreconnected_connectedComponentIn
    · simp only [hj, dite_false]; exact isPreconnected_empty
  · ext z
    simp only [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨t, htT, ht⟩ := h z hz
      have hlt : (e ⟨t, htT⟩).1 < T.ncard := (e ⟨t, htT⟩).2
      refine ⟨⟨(e ⟨t, htT⟩).1, hlt.trans_le hcard⟩, ?_⟩
      simp only [hlt, dite_true, Fin.eta, Equiv.symm_apply_apply]
      rw [← connectedComponentIn_eq ht]
      exact mem_connectedComponentIn hz
    · rintro ⟨j, hj⟩
      by_cases hj' : j.1 < T.ncard
      · simp only [hj', dite_true] at hj
        exact connectedComponentIn_subset _ _ hj
      · simp only [hj', dite_false] at hj
        exact absurd hj (notMem_empty z)

/-- A fiber is locally connected at a regular point: its points near `x` lie in the connected
component of `x`. -/
private lemma eventually_mem_component_fib {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasStrictFDerivAt f f' x)
    (hf' : Function.Surjective f') :
    ∀ᶠ y in 𝓝 x, f y = f x → y ∈ connectedComponentIn (f ⁻¹' {f x}) x := by
  have hr : f'.range = ⊤ := LinearMap.range_eq_top.2 hf'
  -- the implicit function theorem straightens the fiber
  set e := hf.implicitToOpenPartialHomeomorph f f' hr with he
  have hfst : ∀ y, (e y).1 = f y := fun y => hf.implicitToOpenPartialHomeomorph_fst hr y
  have hself : e x = (f x, 0) := hf.implicitToOpenPartialHomeomorph_self hr
  have hxs : x ∈ e.source := hf.mem_implicitToOpenPartialHomeomorph_source hr
  have hT : IsOpen {k : f'.ker | (f x, k) ∈ e.target} :=
    e.open_target.preimage (Continuous.prodMk_right (f x))
  have h0 : (0 : f'.ker) ∈ {k : f'.ker | (f x, k) ∈ e.target} := by
    show (f x, (0 : f'.ker)) ∈ e.target
    rw [← hself]; exact e.map_source hxs
  obtain ⟨r, hr0, hB⟩ := Metric.isOpen_iff.1 hT 0 h0
  -- the image of a ball is a connected part of the fiber
  set S : Set E := (fun k : f'.ker => e.symm (f x, k)) '' Metric.ball 0 r with hS
  have hSc : IsPreconnected S := by
    refine ((convex_ball (0 : f'.ker) r).isPreconnected).image _ ?_
    exact e.continuousOn_symm.comp (Continuous.prodMk_right (f x)).continuousOn fun k hk => hB hk
  have hSZ : S ⊆ f ⁻¹' {f x} := by
    rintro _ ⟨k, hk, rfl⟩
    show f (e.symm (f x, k)) = f x
    rw [← hfst, e.right_inv (hB hk)]
  have hxS : x ∈ S := ⟨0, Metric.mem_ball_self hr0, by
    show e.symm (f x, 0) = x
    rw [← hself, e.left_inv hxs]⟩
  have hsub := hSc.subset_connectedComponentIn hxS hSZ
  have hcont : Tendsto (fun y => (e y).2) (𝓝 x) (𝓝 0) := by
    have h1 := (continuous_snd.tendsto _).comp (e.continuousAt hxs).tendsto
    rw [hself] at h1; exact h1
  filter_upwards [e.open_source.mem_nhds hxs, hcont (Metric.ball_mem_nhds _ hr0)] with y hy1 hy2 hy3
  refine hsub ⟨(e y).2, hy2, ?_⟩
  show e.symm (f x, (e y).2) = y
  rw [← hy3, ← hfst y]
  exact e.left_inv hy1

/-- The derivative of the sum of the squares of the differences to `a` is
`v ↦ ∑ 2 (x_i - a_i) v_i`. -/
private lemma hasStrictFDerivAt_sq_fib {ι : Type*} [Fintype ι] (a x : ι → ℝ) :
    HasStrictFDerivAt (fun y : ι → ℝ => ∑ i, (y i - a i) ^ 2)
      (∑ i, (2 * (x i - a i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x := by
  refine HasStrictFDerivAt.fun_sum fun i _ => ?_
  have h1 : HasStrictFDerivAt (fun y : ι → ℝ => y i - a i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasStrictFDerivAt.sub_const _
  refine (h1.pow 2).congr_fderiv ?_
  ext v; simp

/-- A nonempty closed set has a point nearest to `a`, for the sum of the squares. -/
private lemma exists_nearest_fib {ι : Type*} [Fintype ι] {D : Set (ι → ℝ)} (hD : IsClosed D)
    (hne : D.Nonempty) (a : ι → ℝ) :
    ∃ x ∈ D, ∀ y ∈ D, ∑ i, (x i - a i) ^ 2 ≤ ∑ i, (y i - a i) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hc : Continuous fun y : ι → ℝ => ∑ i, (y i - a i) ^ 2 := by fun_prop
  refine hc.continuousOn.exists_isMinOn' hD hx₀ (Filter.Eventually.filter_mono inf_le_left ?_)
  -- outside of a ball the function is larger than at `x₀`
  set M := ∑ i, (x₀ i - a i) ^ 2 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine Filter.mem_cocompact.2 ⟨Metric.closedBall a (Real.sqrt M), isCompact_closedBall _ _,
    fun y hy => ?_⟩
  by_contra hlt
  refine hy ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
  intro i
  rw [Real.dist_eq]
  refine Real.abs_le_sqrt ?_
  have h1 : (y i - a i) ^ 2 ≤ ∑ i, (y i - a i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (y i - a i) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact h1.trans (not_le.1 hlt).le

/-- **Every connected component of a regular fiber has a point that solves the system of
Lagrange.** -/
private lemma exists_lagrange_fib {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {G : (ι → ℝ) → κ → ℝ} (hG : ContDiff ℝ 1 G) {c : κ → ℝ}
    (hreg : ∀ x, G x = c → Function.Surjective (fderiv ℝ G x)) (a : ι → ℝ) {z : ι → ℝ}
    (hz : G z = c) :
    ∃ u : ι ⊕ κ → ℝ, lagrange G u = Sum.elim a c ∧
      (fun i => u (.inl i)) ∈ connectedComponentIn (G ⁻¹' {c}) z := by
  have hZ : IsClosed (G ⁻¹' {c}) := isClosed_singleton.preimage hG.continuous
  have hzZ : z ∈ G ⁻¹' {c} := hz
  -- the component is closed: its closure is connected, and lies in the fiber
  have hD : IsClosed (connectedComponentIn (G ⁻¹' {c}) z) := by
    refine isClosed_of_closure_subset ?_
    refine (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hzZ)) ?_
    exact closure_minimal (connectedComponentIn_subset _ _) hZ
  obtain ⟨x, hxD, hmin⟩ := exists_nearest_fib hD ⟨z, mem_connectedComponentIn hzZ⟩ a
  have hxc : G x = c := connectedComponentIn_subset _ _ hxD
  have hGx : HasStrictFDerivAt G (fderiv ℝ G x) x :=
    hG.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  -- `x` is a local minimum on the fiber
  have hloc : IsLocalMinOn (fun y : ι → ℝ => ∑ i, (y i - a i) ^ 2) {y | G y = G x} x := by
    have h1 := eventually_mem_component_fib hGx (hreg x hxc)
    refine eventually_nhdsWithin_iff.2 (h1.mono fun y hy hyx => hmin y ?_)
    have h2 := hy hyx
    rw [hxc, ← connectedComponentIn_eq hxD] at h2
    exact h2
  obtain ⟨Λ, Λ₀, hne, hsum⟩ := IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt
    (Or.inl hloc) hGx (hasStrictFDerivAt_sq_fib a x)
  -- the multiplier of the distance is not zero, as `DG(x)` is onto
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    refine hne ?_
    rw [h0, Prod.mk_eq_zero]
    refine ⟨LinearMap.ext fun w => ?_, rfl⟩
    obtain ⟨v, rfl⟩ := hreg x hxc w
    simpa [h0] using hsum v
  classical
  refine ⟨Sum.elim x fun k => -(2 * Λ₀)⁻¹ * Λ (Pi.single k 1), ?_, by simpa using hxD⟩
  funext b
  rcases b with j | k
  · have h1 := hsum (Pi.single j 1)
    have h2 : Λ (fderiv ℝ G x (Pi.single j 1)) =
        ∑ k, fderiv ℝ G x (Pi.single j 1) k * Λ (Pi.single k 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (fderiv ℝ G x (Pi.single j 1))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_eq_mul, ← map_smul]
    have h3 : (∑ i, (2 * (x i - a i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i :
        (ι → ℝ) →L[ℝ] ℝ) (Pi.single j 1) = 2 * (x j - a j) := by
      rw [_root_.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · simp
    rw [h2, h3] at h1
    show x j - ∑ k, -(2 * Λ₀)⁻¹ * Λ (Pi.single k 1) * fderiv ℝ G x (Pi.single j 1) k = a j
    have h4 : ∑ k, -(2 * Λ₀)⁻¹ * Λ (Pi.single k 1) * fderiv ℝ G x (Pi.single j 1) k =
        -(2 * Λ₀)⁻¹ * ∑ k, fderiv ℝ G x (Pi.single j 1) k * Λ (Pi.single k 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4, eq_neg_of_add_eq_zero_left h1, smul_eq_mul]
    field_simp; ring
  · show G x k = c k
    rw [hxc]

/-- The system of Lagrange of an analytic map is analytic. -/
private lemma analyticOnNhd_lagrange_fib {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {G : (ι → ℝ) → κ → ℝ} (hG : AnalyticOnNhd ℝ G Set.univ) :
    AnalyticOnNhd ℝ (lagrange G) Set.univ := by
  -- the projection to the first block of variables
  let L : (ι ⊕ κ → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)
  have hL : AnalyticOnNhd ℝ (fun u : ι ⊕ κ → ℝ => L u) Set.univ := L.analyticOnNhd _
  have hp : ∀ b : ι ⊕ κ, AnalyticOnNhd ℝ (fun u : ι ⊕ κ → ℝ => u b) Set.univ := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ κ => ℝ) b).analyticOnNhd _
  refine AnalyticOnNhd.pi fun b => ?_
  rcases b with j | k
  · show AnalyticOnNhd ℝ (fun u : ι ⊕ κ → ℝ => u (.inl j) -
      ∑ k, u (.inr k) * fderiv ℝ G (L u) (Pi.single j 1) k) Set.univ
    refine (hp _).fun_sub (Finset.analyticOnNhd_fun_sum _ fun k _ => (hp _).mul ?_)
    -- an entry of the derivative of `G`
    let M : ((ι → ℝ) →L[ℝ] (κ → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).comp
        (ContinuousLinearMap.apply ℝ (κ → ℝ) (Pi.single j (1 : ℝ)))
    have h1 : AnalyticOnNhd ℝ (fun u : ι ⊕ κ → ℝ => fderiv ℝ G (L u)) Set.univ :=
      hG.fderiv.comp hL fun _ _ => Set.mem_univ _
    exact (M.analyticOnNhd Set.univ).comp h1 fun _ _ => Set.mem_univ _
  · show AnalyticOnNhd ℝ (fun u : ι ⊕ κ → ℝ => G (L u) k) Set.univ
    have h1 : AnalyticOnNhd ℝ (fun u : ι ⊕ κ → ℝ => G (L u)) Set.univ :=
      hG.comp hL fun _ _ => Set.mem_univ _
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).analyticOnNhd Set.univ).comp
      h1 fun _ _ => Set.mem_univ _

/-- Sard's theorem: almost every value of an analytic map is regular. -/
private lemma ae_regular_fib {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype κ] {g : E → κ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    ∀ᵐ v : κ → ℝ, ∀ x, g x = v → Function.Surjective (fderiv ℝ g x) := by
  have h := sardCriticalValues E (κ → ℝ) volume g hg
  refine ae_iff.2 (measure_mono_null (fun v hv => ?_) h)
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨x, hx, hs⟩ := hv
  exact ⟨x, hs, hx⟩

/-- Fubini: if a property holds at almost every point of `ℝ^ι × ℝ^κ`, then for almost every second
half there is a first half with the property. -/
private lemma ae_exists_elim_fib {ι κ : Type*} [Fintype ι] [Fintype κ] {P : (ι ⊕ κ → ℝ) → Prop}
    (h : ∀ᵐ v, P v) : ∀ᵐ c : κ → ℝ, ∃ a : ι → ℝ, P (Sum.elim a c) := by
  have h1 := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : ι ⊕ κ => ℝ)).quasiMeasurePreserving.ae h
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (κ → ℝ)))
    (ν := (volume : Measure (ι → ℝ)))).quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with c hc
  obtain ⟨a, ha⟩ := hc.exists
  refine ⟨a, ?_⟩
  have h3 : (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ).symm (Prod.swap (c, a)) =
      Sum.elim a c := by
    funext b; rcases b with j | k <;> rfl
  rw [← h3]; exact ha

/-- The restriction of the coordinates to a subset pulls null sets back to null sets. -/
private lemma ae_restrict_fib {r : ℕ} (p : Fin r → Prop) [inst : Fintype {i // p i}]
    {P : ({i // p i} → ℝ) → Prop} (h : ∀ᵐ c, P c) : ∀ᵐ c : Fin r → ℝ, P fun i => c i := by
  classical
  obtain rfl : inst = Subtype.fintype p := Subsingleton.elim _ _
  have h0 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin r => ℝ) p
  have h1 : ∀ᵐ z : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ), P z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  exact h0.quasiMeasurePreserving.ae h1

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **If the system of Lagrange of `G` has at most `N` nondegenerate solutions for every right-hand
side, then almost every fiber of `G` is a union of at most `N` connected sets.** -/
theorem ae_isUnionOfConnected_fiber {κ : Type*} [Fintype κ] {G : (ι → ℝ) → κ → ℝ}
    (hG : AnalyticOnNhd ℝ G Set.univ) (N : ℕ)
    (hN : ∀ v, (nondegZeros (lagrange G) v).encard ≤ N) :
    ∀ᵐ c : κ → ℝ, IsUnionOfConnected N (G ⁻¹' {c}) := by
  have hGc : ContDiff ℝ 1 G := contDiffOn_univ.1 (hG.contDiffOn uniqueDiffOn_univ)
  -- for almost every `c` the fiber is regular, and there is a point `a` such that all solutions of
  -- the system of Lagrange with the right-hand side `(a, c)` are nondegenerate
  filter_upwards [ae_regular_fib hG,
    ae_exists_elim_fib (ae_regular_fib (analyticOnNhd_lagrange_fib hG))] with c hc ⟨a, ha⟩
  refine isUnionOfConnected_of_points_fib
    (T := (fun u : ι ⊕ κ → ℝ => fun i => u (.inl i)) '' nondegZeros (lagrange G) (Sum.elim a c))
    ((Set.encard_image_le _ _).trans (hN _)) fun z hz => ?_
  obtain ⟨u, hu, hmem⟩ := exists_lagrange_fib hGc hc a hz
  have hs := ha u hu
  exact ⟨_, ⟨u, ⟨hu, LinearMap.injective_iff_surjective.2 hs, hs⟩, rfl⟩, hmem⟩

/-- **The closure of the image of an analytic map** `G : ℝ^ι → ℝ^r` whose image has measure zero has
measure zero, if one number `N` bounds the nondegenerate solutions of the systems of Lagrange of the
maps `x ↦ (G_i(x))_{i ∈ I}`, for all sets `I` of coordinates and all right-hand sides. -/
theorem volume_closure_range_eq_zero {r : ℕ} {G : (ι → ℝ) → Fin r → ℝ}
    (hG : AnalyticOnNhd ℝ G Set.univ) (N : ℕ)
    (hN : ∀ (I : Finset (Fin r)) (v : ι ⊕ I → ℝ),
      (nondegZeros (lagrange fun x (i : I) => G x i) v).encard ≤ N)
    (h0 : volume (Set.range G) = 0) : volume (closure (Set.range G)) = 0 := by
  refine volume_closure_eq_zero_of_slices N (fun I => ?_) h0
  -- the map `x ↦ (G_i(x))_{i ∈ I}` is analytic
  have hI : AnalyticOnNhd ℝ (fun x (i : I) => G x i) Set.univ := AnalyticOnNhd.pi fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i.1).analyticOnNhd Set.univ).comp
      hG fun _ _ => Set.mem_univ _
  filter_upwards [ae_restrict_fib (fun i => i ∈ I)
    (ae_isUnionOfConnected_fiber hI N (hN I))] with c hc
  obtain ⟨C, hC, hCU⟩ := hc
  -- the slice is the image of a fiber of that map
  refine ⟨fun j => G '' C j, fun j => (hC j).image _
    (continuousOn_univ.1 hG.continuousOn).continuousOn, ?_⟩
  rw [← Set.image_iUnion, ← hCU]
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    exact ⟨x, funext fun i => hy i.1 i.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, fun i hi => congrFun hx ⟨i, hi⟩⟩

end Skips
