import LinearHybrid.General.Chained
import LinearHybrid.General.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The motion of the word vectors is affine

Paper, proof of Theorem 10. "Closed gates": "As `D𝓑_1(h)` is injective, this equation determines
`ḣ`. So `δ_0` is analytic." "One open gate": "Let `∂_k δ_0 = ω̇_k + ϑ_k ω_k` with a function `ϑ_k`
of `e`. For `j ≠ k` the mixed derivative `∂_j ∂_k δ_0` is a multiple of `ω_k` and of `ω_j`, so it is
zero. As the rows `ω_k` span `ℝ^{1 × d}`, all second derivatives of `δ_0` vanish. So the `ϑ_k` are
constants, and […] `δ_0(e) = c + e Z`, `ω_k Z = ω̇_k + ϑ_k ω_k`".

* `analyticOnNhd_of_rest`: the first of these steps.
* `fderiv_fderiv_eq_zero_of_odd`: a function that is odd around a point, along small steps `±M(y)
  ω`, has the second derivative `0` along `ω` there.
* `exists_affine`: the last step.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d]

/-- **A motion that the later part of the network determines is analytic:** if every state with
equal rows `e` moves by equal rows `δ(e)` such that the output stands still along a direction `u` of
the later weights, and the derivative of the output is injective at these states, then `δ` is
analytic. -/
theorem analyticOnNhd_of_rest [Nonempty T] {r : Rest T d} (hr : r.Analytic) {𝒬 : Set (d → ℝ)}
    (h𝒬 : IsOpen 𝒬)
    (hinj : ∀ e ∈ 𝒬, Function.Injective (fderiv ℝ r.B (Matrix.of fun _ => e))) {u : r.U}
    {δ : (d → ℝ) → d → ℝ}
    (hδ : ∀ e ∈ 𝒬, fderiv ℝ r.B (Matrix.of fun _ => e) (Matrix.of fun _ => δ e)
      + r.R (Matrix.of fun _ => e) u = 0) : AnalyticOnNhd ℝ δ 𝒬 := by
  intro e₀ he₀
  obtain ⟨t₀⟩ := ‹Nonempty T›
  -- the states with equal rows, as a continuous linear map
  let C : (d → ℝ) →L[ℝ] Matrix T d ℝ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have hC : ∀ e, C e = Matrix.of fun _ => e := fun e => rfl
  let D : (d → ℝ) → (d → ℝ) →L[ℝ] r.Y := fun e => (fderiv ℝ r.B (C e)).comp C
  have hD : Function.Injective (D e₀) := fun x x' h => by
    have h1 : C x = C x' := hinj e₀ he₀ h
    exact congrFun h1 t₀
  -- a left inverse at `e₀`
  obtain ⟨L₀, hL₀⟩ := (D e₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hD)
  let L : r.Y →L[ℝ] (d → ℝ) := LinearMap.toContinuousLinearMap L₀
  let A : (d → ℝ) → (d → ℝ) →L[ℝ] (d → ℝ) := fun e => L.comp (D e)
  have hA₀ : A e₀ = 1 := ContinuousLinearMap.ext fun x => DFunLike.congr_fun hL₀ x
  have hAa : AnalyticAt ℝ A e₀ := by
    classical
    -- a linear map is given by its values on the unit rows
    have h1 : A = fun e => ∑ i, (ContinuousLinearMap.smulRightL ℝ (d → ℝ) (d → ℝ)
        (ContinuousLinearMap.proj i)) (A e (Pi.single i 1)) := by
      refine funext fun e => ContinuousLinearMap.ext fun x => ?_
      rw [sum_apply]
      have h2 : x = ∑ i, x i • (Pi.single i (1 : ℝ) : d → ℝ) := by
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      conv_lhs => rw [h2, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    rw [h1]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    refine (ContinuousLinearMap.analyticAt _ _).comp_of_eq
      (f := fun e => A e (Pi.single i 1)) ?_ rfl
    exact (L.analyticAt _).comp_of_eq (analyticAt_fderiv_apply (b := fun e : d → ℝ => C e)
      (hr.output _ (Set.mem_univ _)) (C.analyticAt e₀) analyticAt_const) rfl
  -- near `e₀` the motion is the solution of a linear equation
  have hunit : ∀ᶠ e in 𝓝 e₀, IsUnit (A e) := by
    refine hAa.continuousAt.eventually (Units.isOpen.mem_nhds ?_)
    show IsUnit (A e₀)
    rw [hA₀]
    exact isUnit_one
  have hinv : AnalyticAt ℝ (fun e => Ring.inverse (A e)) e₀ := by
    have h1 : AnalyticAt ℝ (Ring.inverse : ((d → ℝ) →L[ℝ] (d → ℝ)) → _) (A e₀) := by
      rw [hA₀]
      exact analyticAt_inverse (𝕜 := ℝ) (1 : ((d → ℝ) →L[ℝ] (d → ℝ))ˣ)
    exact h1.comp_of_eq hAa rfl
  have hR : AnalyticAt ℝ (fun e => -(L (r.R (C e) u))) e₀ :=
    ((L.analyticAt _).comp_of_eq ((hr.motion u _ (Set.mem_univ _)).comp_of_eq
      (C.analyticAt e₀) rfl) rfl).fun_neg
  have hsol : AnalyticAt ℝ (fun e => Ring.inverse (A e) (-(L (r.R (C e) u)))) e₀ :=
    ((ContinuousLinearMap.id ℝ ((d → ℝ) →L[ℝ] (d → ℝ))).analyticAt_bilinear _).comp₂ hinv hR
  refine hsol.congr ?_
  filter_upwards [hunit, h𝒬.mem_nhds he₀] with e he heQ
  have h1 : A e (δ e) = -(L (r.R (C e) u)) := by
    have h2 : D e (δ e) = -(r.R (C e) u) := eq_neg_of_add_eq_zero_left (hδ e heQ)
    show L (D e (δ e)) = _
    rw [h2, map_neg]
  rw [← h1]
  exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ he) (δ e)

/-- **An odd function has no second derivative:** if `δ(e + M(y) ω) + δ(e - M(y) ω) = 2 δ(e)` for
all small `y`, with numbers `M(y)` that tend to `0` and are not zero for `y ≠ 0`, then the second
derivative of `δ` at `e` along `ω` vanishes. -/
theorem fderiv_fderiv_eq_zero_of_odd {δ : (d → ℝ) → d → ℝ} {e : d → ℝ} (hδ : AnalyticAt ℝ δ e)
    (ω : d → ℝ) {M : ℝ → ℝ} (hM : Tendsto M (𝓝 0) (𝓝 0)) (hM0 : ∀ᶠ y in 𝓝[≠] 0, M y ≠ 0)
    (hodd : ∀ᶠ y in 𝓝 (0 : ℝ), δ (e + M y • ω) + δ (e - M y • ω) = (2 : ℝ) • δ e) :
    fderiv ℝ (fun e' => fderiv ℝ δ e' ω) e ω = 0 := by
  -- lines through `e` along `±ω`
  have hline : ∀ (c s : ℝ), HasDerivAt (fun s : ℝ => e + (c * s) • ω) (c • ω) s := by
    intro c s
    have h1 := (((hasDerivAt_id s).const_mul c).smul_const ω).const_add e
    rwa [mul_one] at h1
  have hlc : ∀ c : ℝ, Tendsto (fun s : ℝ => e + (c * s) • ω) (𝓝 0) (𝓝 e) := by
    intro c
    have h1 := (hline c 0).continuousAt.tendsto
    rwa [mul_zero, zero_smul, add_zero] at h1
  have hla : ∀ c : ℝ, AnalyticAt ℝ (fun s : ℝ => δ (e + (c * s) • ω)) 0 := by
    intro c
    refine hδ.comp_of_eq (f := fun s : ℝ => e + (c * s) • ω) ?_ (by rw [mul_zero, zero_smul,
      add_zero])
    exact analyticAt_const.fun_add ((analyticAt_const.fun_mul analyticAt_id).fun_smul
      analyticAt_const)
  -- the sum of the values on both sides is constant near `0`
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), δ (e + (1 * s) • ω) + δ (e + (-1 * s) • ω) = (2 : ℝ) • δ e := by
    refine (((hla 1).fun_add (hla (-1))).frequently_eq_iff_eventually_eq analyticAt_const).1 ?_
    have h2 : Tendsto M (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hM.mono_left nhdsWithin_le_nhds, hM0⟩
    refine h2.frequently (Eventually.frequently ?_)
    filter_upwards [hodd.filter_mono nhdsWithin_le_nhds] with y hy
    rw [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg]
    exact hy
  -- the first derivative
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ δ (e + (1 * s) • ω) ω
      - fderiv ℝ δ (e + (-1 * s) • ω) ω = 0 := by
    have hdiff : ∀ c : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ δ (e + (c * s) • ω) := fun c =>
      (hlc c).eventually (hδ.eventually_analyticAt.mono fun _ h => h.differentiableAt)
    filter_upwards [h1.eventually_nhds, hdiff 1, hdiff (-1)] with s hs hs1 hs2
    have h3 := (hs1.hasFDerivAt.comp_hasDerivAt s (hline 1 s)).fun_add
      (hs2.hasFDerivAt.comp_hasDerivAt s (hline (-1) s))
    have h4 := h3.unique ((hasDerivAt_const s ((2 : ℝ) • δ e)).congr_of_eventuallyEq hs)
    rw [one_smul, neg_one_smul, map_neg, ← sub_eq_add_neg] at h4
    exact h4
  -- the second derivative
  have h3 : DifferentiableAt ℝ (fun e' => fderiv ℝ δ e' ω) e :=
    (analyticAt_fderiv_apply (b := fun e' : d → ℝ => e') hδ analyticAt_id
      analyticAt_const).differentiableAt
  have h4 : ∀ c : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ δ (e + (c * s) • ω) ω)
      (fderiv ℝ (fun e' => fderiv ℝ δ e' ω) e (c • ω)) 0 := fun c =>
    h3.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline c 0) (by rw [mul_zero, zero_smul, add_zero])
  have h5 := ((h4 1).fun_sub (h4 (-1))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : d → ℝ)).congr_of_eventuallyEq h2)
  rw [one_smul, neg_one_smul, map_neg, sub_neg_eq_add, ← two_smul ℝ] at h5
  exact (smul_eq_zero.1 h5).resolve_left two_ne_zero

/-- **The motion of the word vectors is affine:** let `δ` be analytic on an open convex set, and let
the rows `Ω k` span the space, no two of them parallel. Suppose that near some point, which may
depend on `k`, the derivative of `δ` along `Ω k` is `Ω' k` plus a multiple of `Ω k`, and the second
derivative along `Ω k` vanishes. Then `δ(e) = c + e Z`, and these multiples are constants. -/
theorem exists_affine {J : Type} [Finite J] {Ω Ω' : J → d → ℝ}
    (hpar : ∀ j k, j ≠ k → LinearIndependent ℝ ![Ω j, Ω k])
    (hspan : ∀ x : d → ℝ, (∀ k, Ω k ⬝ᵥ x = 0) → x = 0) {𝒬 : Set (d → ℝ)} (h𝒬 : IsOpen 𝒬)
    (h𝒬c : Convex ℝ 𝒬) (hne : 𝒬.Nonempty) {δ : (d → ℝ) → d → ℝ} (hδ : AnalyticOnNhd ℝ δ 𝒬)
    (h1 : ∀ k, ∃ e₀ ∈ 𝒬, ∀ᶠ e in 𝓝 e₀, ∃ ϑ : ℝ, fderiv ℝ δ e (Ω k) = Ω' k + ϑ • Ω k)
    (h2 : ∀ k, ∃ e₀ ∈ 𝒬, ∀ᶠ e in 𝓝 e₀, fderiv ℝ (fun e' => fderiv ℝ δ e' (Ω k)) e (Ω k) = 0) :
    ∃ (c : d → ℝ) (Z : Matrix d d ℝ) (ϑ : J → ℝ), (∀ e ∈ 𝒬, δ e = c + e ᵥ* Z)
      ∧ ∀ k, Ω k ᵥ* Z = Ω' k + ϑ k • Ω k := by
  classical
  have := Fintype.ofFinite J
  have h𝒬p : IsPreconnected 𝒬 := h𝒬c.isPreconnected
  -- the part of a vector that is orthogonal to `Ω k`
  let π : J → (d → ℝ) →ₗ[ℝ] (d → ℝ) := fun k =>
    { toFun := fun v => v - ((v ⬝ᵥ Ω k) / (Ω k ⬝ᵥ Ω k)) • Ω k
      map_add' := fun v v' => by
        rw [add_dotProduct, add_div, add_smul]
        abel
      map_smul' := fun a v => by
        rw [smul_dotProduct, smul_eq_mul, mul_div_assoc, mul_smul, RingHom.id_apply, smul_sub] }
  have hπ : ∀ k v, π k v = 0 → ∃ ϑ : ℝ, v = ϑ • Ω k := fun k v h => ⟨_, sub_eq_zero.1 h⟩
  have hπ' : ∀ k (ϑ : ℝ), π k (ϑ • Ω k) = 0 := by
    intro k ϑ
    show ϑ • Ω k - ((ϑ • Ω k ⬝ᵥ Ω k) / (Ω k ⬝ᵥ Ω k)) • Ω k = 0
    by_cases h0 : Ω k ⬝ᵥ Ω k = 0
    · rw [dotProduct_self_eq_zero.1 h0, smul_zero, smul_zero, sub_zero]
    · rw [smul_dotProduct, smul_eq_mul, mul_div_cancel_right₀ _ h0, sub_self]
  -- the derivative and the second derivative are analytic
  have hδ1 : ∀ w, AnalyticOnNhd ℝ (fun e => fderiv ℝ δ e w) 𝒬 := fun w e he =>
    analyticAt_fderiv_apply (b := fun e' : d → ℝ => e') (hδ e he) analyticAt_id analyticAt_const
  have hδ2 : ∀ v w, AnalyticOnNhd ℝ (fun e => fderiv ℝ (fun e' => fderiv ℝ δ e' w) e v) 𝒬 :=
    fun v w e he => analyticAt_fderiv_apply (b := fun e' : d → ℝ => e') (hδ1 w e he) analyticAt_id
      analyticAt_const
  have hD2 : ∀ e ∈ 𝒬, ∀ v w, fderiv ℝ (fun e' => fderiv ℝ δ e' w) e v
      = fderiv ℝ (fderiv ℝ δ) e v w := by
    intro e he v w
    have h3 := (((ContinuousLinearMap.apply ℝ (d → ℝ) w).hasFDerivAt).comp e
      (hδ e he).fderiv.differentiableAt.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h3 v
  -- the conditions near one point hold everywhere
  have h1' : ∀ k, ∀ e ∈ 𝒬, π k (fderiv ℝ δ e (Ω k) - Ω' k) = 0 := by
    intro k e he
    obtain ⟨e₀, he₀, h3⟩ := h1 k
    have h4 : AnalyticOnNhd ℝ (fun e => LinearMap.toContinuousLinearMap (π k)
        (fderiv ℝ δ e (Ω k) - Ω' k)) 𝒬 := fun e he =>
      (ContinuousLinearMap.analyticAt _ _).comp_of_eq ((hδ1 _ e he).fun_sub analyticAt_const) rfl
    refine h4.eqOn_zero_of_preconnected_of_eventuallyEq_zero h𝒬p he₀ (h3.mono fun e h => ?_) he
    obtain ⟨ϑ, hϑ⟩ := h
    show π k _ = 0
    rw [hϑ, add_sub_cancel_left]
    exact hπ' k ϑ
  have h2' : ∀ k, ∀ e ∈ 𝒬, fderiv ℝ (fun e' => fderiv ℝ δ e' (Ω k)) e (Ω k) = 0 := by
    intro k e he
    obtain ⟨e₀, he₀, h3⟩ := h2 k
    exact (hδ2 _ _).eqOn_zero_of_preconnected_of_eventuallyEq_zero h𝒬p he₀ h3 he
  -- the second derivatives along `Ω j` and `Ω k` are multiples of both rows, so they vanish
  have h3 : ∀ e ∈ 𝒬, ∀ v k, ∃ ϑ : ℝ, fderiv ℝ (fderiv ℝ δ) e v (Ω k) = ϑ • Ω k := by
    intro e he v k
    refine hπ k _ ?_
    rw [← hD2 e he]
    have h4 : HasFDerivAt (fun e => LinearMap.toContinuousLinearMap (π k)
        (fderiv ℝ δ e (Ω k) - Ω' k)) ((LinearMap.toContinuousLinearMap (π k)).comp
          (fderiv ℝ (fun e' => fderiv ℝ δ e' (Ω k)) e)) e :=
      (LinearMap.toContinuousLinearMap (π k)).hasFDerivAt.comp e
        ((hδ1 _ e he).differentiableAt.hasFDerivAt.sub_const _)
    have h5 : HasFDerivAt (fun e => LinearMap.toContinuousLinearMap (π k)
        (fderiv ℝ δ e (Ω k) - Ω' k)) (0 : (d → ℝ) →L[ℝ] (d → ℝ)) e :=
      (hasFDerivAt_const (0 : d → ℝ) e).congr_of_eventuallyEq
        (Filter.eventually_of_mem (h𝒬.mem_nhds he) fun e he => h1' k e he)
    exact DFunLike.congr_fun (h4.unique h5) v
  have h4 : ∀ e ∈ 𝒬, ∀ j k, fderiv ℝ (fderiv ℝ δ) e (Ω j) (Ω k) = 0 := by
    intro e he j k
    by_cases hjk : j = k
    · subst hjk
      rw [← hD2 e he]
      exact h2' j e he
    · obtain ⟨ϑ, hϑ⟩ := h3 e he (Ω j) k
      obtain ⟨ϑ', hϑ'⟩ := h3 e he (Ω k) j
      have h5 := ContDiffAt.isSymmSndFDerivAt_of_omega (𝕜 := ℝ) (hδ e he).contDiffAt (Ω j) (Ω k)
      have h6 := LinearIndependent.pair_iff.1 (hpar j k hjk) ϑ' (-ϑ) (by
        rw [neg_smul, ← hϑ, ← hϑ', h5, add_neg_cancel])
      rw [hϑ, neg_eq_zero.1 h6.2, zero_smul]
  -- the rows `Ω k` span the space
  have hspan' : Submodule.span ℝ (Set.range Ω) = ⊤ := by
    let W : Matrix J d ℝ := Matrix.of Ω
    have h5 : Function.Injective W.mulVec := (injective_iff_map_eq_zero W.mulVecLin).2
      fun x hx => hspan x fun k => congrFun hx k
    have h6 : LinearIndependent ℝ W.col := Matrix.mulVec_injective_iff.1 h5
    refine Submodule.eq_top_of_finrank_eq ?_
    have h7 := Matrix.rank_eq_finrank_span_row W
    have h8 := Matrix.rank_eq_finrank_span_cols W
    rw [Module.finrank_fintype_fun_eq_card]
    exact (h7.symm.trans h8).trans (linearIndependent_iff_card_eq_finrank_span.1 h6).symm
  have h5 : ∀ e ∈ 𝒬, fderiv ℝ (fderiv ℝ δ) e = 0 := by
    intro e he
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h6 : ∀ j, ∀ w, fderiv ℝ (fderiv ℝ δ) e (Ω j) w = 0 := by
      intro j w
      have h7 : Submodule.span ℝ (Set.range Ω)
          ≤ LinearMap.ker (fderiv ℝ (fderiv ℝ δ) e (Ω j)).toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨k, rfl⟩
        exact h4 e he j k
      exact h7 (hspan' ▸ Submodule.mem_top)
    have h7 : Submodule.span ℝ (Set.range Ω)
        ≤ LinearMap.ker (fderiv ℝ (fderiv ℝ δ) e).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      exact ContinuousLinearMap.ext (h6 j)
    have h8 : fderiv ℝ (fderiv ℝ δ) e v = 0 := h7 (hspan' ▸ Submodule.mem_top)
    rw [h8]
    rfl
  -- so `δ` is affine
  obtain ⟨a, ha⟩ := hne
  let L : (d → ℝ) →L[ℝ] (d → ℝ) := fderiv ℝ δ a
  have h6 : ∀ e ∈ 𝒬, fderiv ℝ δ e = L := fun e he =>
    h𝒬.is_const_of_fderiv_eq_zero h𝒬p
      (fun e he => (hδ e he).fderiv.differentiableAt.differentiableWithinAt) h5 he ha
  obtain ⟨c, hc⟩ := h𝒬.exists_eq_add_of_fderiv_eq h𝒬p
    (fun e he => (hδ e he).differentiableAt.differentiableWithinAt)
    L.differentiable.differentiableOn fun e he => (h6 e he).trans L.fderiv.symm
  choose ϑ hϑ using fun k => hπ k _ (h1' k a ha)
  have h7 : ∀ x, x ᵥ* (LinearMap.toMatrix' L.toLinearMap)ᵀ = L x := by
    intro x
    rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨c, (LinearMap.toMatrix' L.toLinearMap)ᵀ, ϑ, fun e he => ?_, fun k => ?_⟩
  · rw [h7, add_comm]
    exact hc he
  · rw [h7]
    exact sub_eq_iff_eq_add'.1 (hϑ k)

end LinearHybrid
