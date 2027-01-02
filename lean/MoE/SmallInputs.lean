import MoE.Residual

/-!
# Every selection occurs: networks with skips at small inputs

A residual network with top-`k` routing may send its tokens to some experts only. Here is the proof
that with at most `d + 1` experts this happens at exceptional weights only: **for almost all
weights, every set of `k` experts is selected in every layer, at some input without ties**
(`ae_allSelected` in `MoE/Inference.lean`). This file has the first half of the proof.

The idea. Every layer maps the hidden state `0` to `0`, and near `0` it is close to a linear map: to
`0` itself for a mixture of SwiGLU experts, whatever it selects. So at a small input `x` the hidden
state that the layer `ℓ` reads is `Λ_ℓ x + o(x)`, where `Λ_ℓ` is a product of factors `I + c A_i`,
one for each layer before `ℓ`, and of the embedding. For almost all weights `Λ_ℓ` is onto. So the
hidden states at small inputs point in every direction. The selection depends only on the direction
of the hidden state, and a router with at most `d` columns puts any `k` of them on top in some
direction.

* `Routed.Tame`: what the argument uses of a layer. `MoEKind.tame`: all layers have it.
* `ae_exists_layerInput_mem`: **for almost all weights the inputs of every layer reach every open
  cone,** at inputs without ties.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Derivatives at zero -/

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A choice between finitely many maps** with the same derivative at `0` has this derivative
too, however the choice is made. -/
theorem hasFDerivAt_choice {P : Type*} [Finite P] {f : P → E → F} {A : E →L[ℝ] F}
    (h0 : ∀ π, f π 0 = 0) (h : ∀ π, HasFDerivAt (f π) A 0) (r : E → P) :
    HasFDerivAt (fun v => f (r v) v) A 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ π, ‖f π v - A v‖ ≤ c * ‖v‖ := eventually_all.2 fun π => by
    have h2 := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 (h π)) hc
    filter_upwards [h2] with v hv
    rwa [zero_add, h0, sub_zero] at hv
  filter_upwards [h1] with v hv
  rw [zero_add, h0, sub_zero]
  exact hv _

/-- The chain rule at `0`. -/
theorem hasFDerivAt_comp_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G}
    {f : E → F} {g' : F →L[ℝ] G} {f' : E →L[ℝ] F} (hg : HasFDerivAt g g' 0)
    (hf : HasFDerivAt f f' 0) (h0 : f 0 = 0) : HasFDerivAt (fun x => g (f x)) (g'.comp f') 0 := by
  have h1 : HasFDerivAt g g' (f 0) := h0.symm ▸ hg
  exact h1.comp 0 hf

/-- A product of two functions that vanish at `0`, and of a third one, is flat at `0`. -/
theorem hasFDerivAt_mul_flat {p u w : E → ℝ} (c : ℝ) (hp : DifferentiableAt ℝ p 0)
    (hu : DifferentiableAt ℝ u 0) (hw : DifferentiableAt ℝ w 0) (hu0 : u 0 = 0) (hw0 : w 0 = 0) :
    HasFDerivAt (fun v => p v * (u v * w v) * c) (0 : E →L[ℝ] ℝ) 0 := by
  have h1 := (hp.hasFDerivAt.mul (hu.hasFDerivAt.mul hw.hasFDerivAt)).mul_const c
  refine h1.congr_fderiv ?_
  simp only [Pi.mul_apply, hu0, hw0, zero_smul, add_zero, smul_zero, mul_zero]

/-- **Near `0` a map follows its derivative:** if the derivative takes the value `y` in an open cone
`D`, the map takes values in `D` on a nonempty open set. -/
theorem exists_isOpen_of_cone {g : E → F} {A : E →L[ℝ] F} (h0 : g 0 = 0) (hg : HasFDerivAt g A 0)
    {D : Set F} (hD : IsOpen D) (hcone : ∀ c : ℝ, 0 < c → ∀ y ∈ D, c • y ∈ D) {x₁ : E}
    (hx₁ : A x₁ ∈ D) : ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, g x ∈ D := by
  -- the quotients `g (s x) / s` converge as `s → 0+` and `x → x₁`
  have h1 : Tendsto (fun p : ℝ × E => p.1⁻¹ • g (p.1 • p.2)) (𝓝[>] 0 ×ˢ 𝓝 x₁) (𝓝 (A x₁)) := by
    have h2 : Tendsto (fun p : ℝ × E => p.1) (𝓝[>] 0 ×ˢ 𝓝 x₁) (𝓝[>] 0) := tendsto_fst
    have h3 : Tendsto (fun p : ℝ × E => p.1) (𝓝[>] 0 ×ˢ 𝓝 x₁) (𝓝 0) :=
      h2.mono_right nhdsWithin_le_nhds
    have h4 : Tendsto (fun p : ℝ × E => p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x₁) (𝓝 x₁) := tendsto_snd
    have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 x₁, 0 < p.1 :=
      h2.eventually eventually_mem_nhdsWithin
    have h6 : Tendsto (fun p : ℝ × E => p.1 • p.2) (𝓝[>] 0 ×ˢ 𝓝 x₁) (𝓝 0) := by
      simpa only [zero_smul] using h3.smul h4
    have h7 : Tendsto (fun p : ℝ × E => p.1⁻¹ • p.1 • p.2) (𝓝[>] 0 ×ˢ 𝓝 x₁) (𝓝 x₁) := by
      refine h4.congr' ?_
      filter_upwards [hpos] with p hp
      rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    have h5 := (hasFDerivWithinAt_univ.2 hg).lim h6 (Eventually.of_forall fun _ => Set.mem_univ _)
      h7
    refine h5.congr fun p => ?_
    rw [zero_add, h0, sub_zero]
  have h2 : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 x₁, 0 < p.1 ∧ g (p.1 • p.2) ∈ D := by
    have hpos : ∀ᶠ p : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 x₁, 0 < p.1 :=
      (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝 x₁)).eventually eventually_mem_nhdsWithin
    filter_upwards [h1.eventually (hD.mem_nhds hx₁), hpos] with p hp hp0
    refine ⟨hp0, ?_⟩
    have h3 := hcone p.1 hp0 _ hp
    rwa [smul_smul, mul_inv_cancel₀ hp0.ne', one_smul] at h3
  obtain ⟨s, hs⟩ := h2.curry.exists
  have hs0 : 0 < s := hs.self_of_nhds.1
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hs
  refine ⟨(fun x => s⁻¹ • x) ⁻¹' V, hVo.preimage (continuous_const_smul _), ⟨s • x₁, ?_⟩,
    fun x hx => ?_⟩
  · show s⁻¹ • s • x₁ ∈ V
    rwa [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  · have h3 := (hV _ hx).2
    rwa [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul] at h3

end Calculus

/-! ### The normalizations at zero -/

section Normalizations

variable {T d : Type} [Fintype T] [Fintype d]

omit [Fintype T] in
private theorem map_zero' (ν : Normalization) : ν.map (0 : Matrix T d ℝ) = 0 := by
  cases ν with
  | none => rfl
  | rms ε => exact Matrix.ext fun t i => mul_zero _

/-- **Near `0` a normalization is a multiple of the identity,** with a factor that is not zero. -/
theorem exists_hasFDerivAt_map {ν : Normalization} (hν : ν.Pos) : ∃ c : ℝ, c ≠ 0 ∧
    HasFDerivAt (ν.map : Matrix T d ℝ → Matrix T d ℝ)
      (c • ContinuousLinearMap.id ℝ (Matrix T d ℝ)) 0 := by
  cases ν with
  | none =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    exact hasFDerivAt_id _
  | rms ε =>
    have hε : 0 < ε := hν
    refine ⟨(Real.sqrt ε)⁻¹, inv_ne_zero (Real.sqrt_pos.2 hε).ne', ?_⟩
    have h1 : DifferentiableAt ℝ (Normalization.map (T := T) (m := d) (.rms ε)) 0 :=
      (Normalization.analyticOnNhd_map (T := T) (d := d) hν 0 (Set.mem_univ _)).differentiableAt
    have h2 : fderiv ℝ (Normalization.map (T := T) (m := d) (.rms ε)) 0
        = (Real.sqrt ε)⁻¹ • ContinuousLinearMap.id ℝ (Matrix T d ℝ) := by
      refine ContinuousLinearMap.ext fun w => ?_
      -- the derivative along `s w`
      have h3 : HasDerivAt (fun s : ℝ => s • w) w 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const w).congr_deriv (one_smul ℝ w)
      have h4 : HasDerivAt (fun s : ℝ => Normalization.map (T := T) (m := d) (.rms ε) (s • w))
          (fderiv ℝ (Normalization.map (T := T) (m := d) (.rms ε)) 0 w) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1.hasFDerivAt h3 (zero_smul ℝ w).symm
      refine Matrix.ext fun t i => ?_
      have h5 : HasDerivAt (fun s : ℝ => Skips.rmsRow ε ((s • w) t) i)
          (fderiv ℝ (Normalization.map (T := T) (m := d) (.rms ε)) 0 w t i) 0 :=
        hasDerivAt_pi.1 (hasDerivAt_pi.1 h4 t) i
      have h6 := hasDerivAt_rmsRow (K := d) hε (v := fun s : ℝ => (s • w) t) (v' := w t) (s := 0)
        (fun l => hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) l) i
      have h7 := h5.unique h6
      rw [h7]
      have h8 : ((0 : ℝ) • w) t = 0 := by rw [zero_smul]; rfl
      simp only [h8, zero_dotProduct, zero_div, zero_add, Pi.zero_apply, mul_zero, sub_zero]
      rfl
    rw [← h2]
    exact h1.hasFDerivAt

end Normalizations

/-! ### The layers at zero -/

section Tame

variable {T d : Type} [Fintype T] [Fintype d]

/-- **What the argument uses of a layer:** it maps `0` to `0` for every pattern, and near `0` it is
close to a linear map `A q` that does not depend on the chosen pattern, is analytic in the weights
`q`, and vanishes if the write is zero. -/
structure Routed.Tame (s : Routed T d) : Prop where
  zero : ∀ π R, s.f π R 0 = 0
  slope : ∃ A : s.Wt → Matrix T d ℝ →L[ℝ] Matrix T d ℝ, (∀ q, HasFDerivAt (s.out q) (A q) 0) ∧
    (∀ v, AnalyticOnNhd ℝ (fun q => A q v) Set.univ) ∧ ∀ q, q.2 = 0 → A q = 0

theorem Routed.Tame.out_zero {s : Routed T d} (hs : s.Tame) (q : s.Wt) : s.out q 0 = 0 := by
  rw [Routed.out, hs.zero, Matrix.zero_mul]

/-- **At generic weights the layer with its skip is invertible near `0`:** the linear map
`v ↦ v + A (c v)` is onto. -/
theorem Routed.Tame.generically_surjective {s : Routed T d} (hs : s.Tame) (c : ℝ) :
    Generically fun q : s.Wt => ∃ B : Matrix T d ℝ →L[ℝ] Matrix T d ℝ,
      HasFDerivAt (s.out q) B 0 ∧ Function.Surjective fun v => v + B (c • v) := by
  classical
  obtain ⟨A, hA, han, h0⟩ := hs.slope
  let b := Module.finBasis ℝ (Matrix T d ℝ)
  let M : s.Wt → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ := fun q =>
    LinearMap.id + c • (A q).toLinearMap
  have hM : ∀ q v, M q v = v + A q (c • v) := fun q v => by
    show v + c • A q v = _
    rw [map_smul]
  refine ⟨fun q => (LinearMap.toMatrix b b (M q)).det, ?_, ⟨(0, 0), ?_⟩, fun q hq => ?_⟩
  · -- the determinant is a polynomial in the entries
    simp only [Matrix.det_apply']
    refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => ?_)
    have h1 : (fun q => LinearMap.toMatrix b b (M q) (σ i) i)
        = fun q => (LinearMap.toContinuousLinearMap (b.coord (σ i))) (b i + c • A q (b i)) := by
      funext q
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [h1]
    exact (ContinuousLinearMap.analyticOnNhd _ _).comp
      (analyticOnNhd_const.add (analyticOnNhd_const.smul (han (b i)))) (Set.mapsTo_univ _ _)
  · have h1 : M (0, 0) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      rw [hM, h0 _ rfl]
      exact add_zero v
    show (LinearMap.toMatrix b b (M (0, 0))).det ≠ 0
    rw [h1, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  · have h1 : IsUnit (LinearMap.det (M q)) := by
      rw [← LinearMap.det_toMatrix b]
      exact isUnit_iff_ne_zero.2 hq
    have h2 : Function.Surjective (M q) :=
      ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h1)).2
    exact ⟨A q, hA q, fun v => by
      obtain ⟨u, hu⟩ := h2 v
      exact ⟨u, (hM q u).symm.trans hu⟩⟩

/-- An analytic layer that maps `0` to `0`. -/
theorem ordinary_tame' {κ : LayerSpec T d} (h0 : ∀ R, κ.f R 0 = 0)
    (han : AnalyticOnNhd ℝ (fun p : κ.Wt × Matrix T d ℝ => κ.out p.1 p.2) Set.univ) :
    (ordinary κ).Tame where
  zero _ := h0
  slope := by
    show ∃ A : κ.Wt → Matrix T d ℝ →L[ℝ] Matrix T d ℝ, (∀ q, HasFDerivAt (κ.out q) (A q) 0) ∧
      (∀ v, AnalyticOnNhd ℝ (fun q : κ.Wt => A q v) Set.univ) ∧ ∀ q : κ.Wt, q.2 = 0 → A q = 0
    refine ⟨fun q => fderiv ℝ (κ.out q) 0, fun q => ?_, fun v q _ => ?_, fun q hq => ?_⟩
    · have h1 : AnalyticAt ℝ (fun v => κ.out q v) 0 :=
        (han (q, 0) (Set.mem_univ _)).comp_of_eq (f := fun v : Matrix T d ℝ => (q, v))
          (analyticAt_const.prod analyticAt_id) rfl
      exact h1.differentiableAt.hasFDerivAt
    · have h1 : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × κ.Wt => κ.out p.2 p.1) Set.univ :=
        fun p _ => (han (p.2, p.1) (Set.mem_univ _)).comp_of_eq
          (f := fun p : Matrix T d ℝ × κ.Wt => (p.2, p.1)) (analyticAt_snd.prod analyticAt_fst) rfl
      exact analyticAt_fderiv_partial h1 0 v q
    · have h1 : κ.out q = fun _ => 0 := funext fun v => by
        show κ.f q.1 v * q.2 = 0
        rw [hq, Matrix.mul_zero]
      show fderiv ℝ (κ.out q) 0 = 0
      rw [h1]
      exact fderiv_const_apply _

omit [Fintype T] in
private theorem zero_mul_apply {m : Type} (M : Matrix d m ℝ) (t : T) (j : m) :
    ((0 : Matrix T d ℝ) * M) t j = 0 := by rw [Matrix.zero_mul]; rfl

omit [Fintype T] in
private theorem mlpLayer_zero {σ : ℝ → ℝ} (hσ : σ 0 = 0) {hid : Type} [Fintype hid]
    (G : Matrix d hid ℝ) : (mlpLayer T d σ hid).f G 0 = 0 := by
  refine Matrix.ext fun t j => ?_
  show σ (((0 : Matrix T d ℝ) * G) t j) = 0
  rw [Matrix.zero_mul]
  exact hσ

omit [Fintype T] in
private theorem gatedLayer_zero {σ : ℝ → ℝ} {hid : Type} [Fintype hid]
    (R : Matrix d hid ℝ × Matrix d hid ℝ) : (gatedLayer T d σ hid).f R 0 = 0 := by
  refine Matrix.ext fun t j => ?_
  show σ (((0 : Matrix T d ℝ) * R.1) t j) * ((0 : Matrix T d ℝ) * R.2) t j = 0
  rw [Matrix.zero_mul, Matrix.zero_mul]
  exact mul_zero _

/-- **Attention, latent attention and MLP layers** map `0` to `0`. -/
theorem kind_zero (κ : LayerKind T) (R : (κ.spec d).In) : (κ.spec d).f R 0 = 0 := by
  cases κ with
  | attention sees H dh K b Rot =>
    refine Matrix.ext fun t p => Finset.sum_eq_zero fun s _ => ?_
    exact mul_eq_zero_of_right _ (zero_mul_apply (R.2.2 p.1) s p.2)
  | tanh hid => exact mlpLayer_zero Real.tanh_zero R
  | gelu hid => exact mlpLayer_zero (σ := Skips.gelu) (zero_mul (Skips.gaussCdf 0)) R
  | swiglu hid => exact gatedLayer_zero R
  | geglu hid => exact gatedLayer_zero R
  | mla sees H dh dc dq dR K Rot ν ν' =>
    refine Matrix.ext fun t p => Finset.sum_eq_zero fun s _ => ?_
    show _ * (ν.map ((0 : Matrix T d ℝ) * MlaIn.DKV R) * MlaIn.UV R p.1) s p.2 = 0
    rw [Matrix.zero_mul, map_zero', Matrix.zero_mul]
    exact mul_eq_zero_of_right _ rfl
  | mlaDirect sees H dh dc dR K Rot ν =>
    refine Matrix.ext fun t p => Finset.sum_eq_zero fun s _ => ?_
    show _ * (ν.map ((0 : Matrix T d ℝ) * DirectIn.DKV R) * DirectIn.UV R p.1) s p.2 = 0
    rw [Matrix.zero_mul, map_zero', Matrix.zero_mul]
    exact mul_eq_zero_of_right _ rfl

section Experts

variable {X J : Type} [Fintype X] [Fintype J] {g : Gating X} {ex : J → X}

/-- The units of the experts for the selection `σ`. -/
private noncomputable def units' (g : Gating X) (ex : J → X) (σ : T → Finset X)
    (R : Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) (v : Matrix T d ℝ) : Matrix T J ℝ :=
  Matrix.of fun t j => g.p (σ t) ((v * R.1) t) (ex j)
    * (Skips.silu ((v * R.2.1) t j) * (v * R.2.2) t j)

omit [Fintype T] [Fintype J] in
private theorem units'_zero (σ : T → Finset X)
    (R : Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) : units' g ex σ R 0 = 0 := by
  refine Matrix.ext fun t j => ?_
  rw [units', Matrix.of_apply, zero_mul_apply R.2.2 t j, mul_zero, mul_zero]
  rfl

/-- Every unit is a product of two factors that vanish at `0`. -/
private theorem hasFDerivAt_units' (σ : T → Finset X)
    (R : Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) (W : Matrix J d ℝ) :
    HasFDerivAt (fun v : Matrix T d ℝ => units' g ex σ R v * W)
      (0 : Matrix T d ℝ →L[ℝ] Matrix T d ℝ) 0 := by
  refine hasFDerivAt_pi'.2 fun t => hasFDerivAt_pi'.2 fun i => ?_
  have hlin : ∀ {m : Type} [Fintype m] (M : Matrix d m ℝ) (j : m),
      DifferentiableAt ℝ (fun v : Matrix T d ℝ => (v * M) t j) 0 := fun M j =>
    (analyticAt_entry (analyticAt_matrix_mul analyticAt_id analyticAt_const) t j).differentiableAt
  have h1 : ∀ j : J, HasFDerivAt (fun v : Matrix T d ℝ => units' g ex σ R v t j * W j i)
      (0 : Matrix T d ℝ →L[ℝ] ℝ) 0 := by
    intro j
    have h2 : DifferentiableAt ℝ (fun v : Matrix T d ℝ => g.p (σ t) ((v * R.1) t) (ex j)) 0 := by
      have h3 : DifferentiableAt ℝ (fun v : Matrix T d ℝ => (v * R.1) t) 0 :=
        differentiableAt_pi.2 fun x => hlin R.1 x
      exact ((g.analytic (σ t) (ex j) _ (Set.mem_univ _)).differentiableAt).comp
        (0 : Matrix T d ℝ) h3
    have h4 : DifferentiableAt ℝ (fun v : Matrix T d ℝ => Skips.silu ((v * R.2.1) t j)) 0 :=
      ((Skips.analyticOnNhd_silu _ (Set.mem_univ _)).differentiableAt).comp
        (0 : Matrix T d ℝ) (hlin R.2.1 j)
    exact hasFDerivAt_mul_flat (W j i) h2 h4 (hlin R.2.2 j)
      ((congrArg Skips.silu (zero_mul_apply R.2.1 t j)).trans (zero_div _))
        (zero_mul_apply R.2.2 t j)
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j).congr_fderiv
    (Finset.sum_const_zero.trans (ContinuousLinearMap.ext fun _ => rfl))

/-- **A mixture of SwiGLU experts is flat at `0`:** its value and its derivative are zero, whatever
it selects. -/
theorem topkMoE_tame {k : ℕ} {r : TopK X k} : (topkMoE T d .silu g r ex).Tame where
  zero σ R := units'_zero σ R
  slope := ⟨fun _ => 0,
    fun q : (Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) × Matrix J d ℝ => hasFDerivAt_choice
    (f := fun (σ : T → Finset X) (v : Matrix T d ℝ) => units' g ex σ q.1 v * q.2)
      (fun σ => by rw [units'_zero, Matrix.zero_mul]) (fun σ => hasFDerivAt_units' σ q.1 q.2)
        fun v => (topkMoE T d .silu g r ex).route q.1 v,
    fun _ => analyticOnNhd_const, fun _ _ => rfl⟩

end Experts

/-- **All layers have the property that the argument uses.** -/
theorem MoEKind.tame [Nonempty T] (κ : MoEKind T) (hd : 2 ≤ Fintype.card d) {t : T}
    (h : κ.Scope d t) : (κ.routed d).Tame := by
  have hg := κ.good hd h
  cases κ with
  | ordinary κ => exact ordinary_tame' (kind_zero κ) (hg.analytic ())
  | experts ρ X J k r ex => exact topkMoE_tame

end Tame

/-! ### Every open cone of hidden states is reached -/

section Cones

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}
  {s : Fin L → Routed T d} {χ : HiddenNorm L}

omit [Fintype dOut] in
/-- **Near the input `0` every hidden state is close to a linear map of the input that is onto,** if
the embedding is onto and every layer with its skip is invertible near `0`. -/
private theorem exists_hasFDerivAt_hidden (hs : ∀ ℓ, (s ℓ).Tame) {c : Fin (L + 1) → ℝ}
    (hc : ∀ ℓ, HasFDerivAt (χ.map ℓ : Matrix T d ℝ → Matrix T d ℝ)
      (c ℓ • ContinuousLinearMap.id ℝ (Matrix T d ℝ)) 0)
    {θ : NetParams d dIn dOut (RoutedWts s)}
    (hE : Function.Surjective fun x : Matrix T dIn ℝ => x * θ.1)
    (hq : ∀ ℓ : Fin L, ∃ B : Matrix T d ℝ →L[ℝ] Matrix T d ℝ, HasFDerivAt ((s ℓ).out (θ.2.1 ℓ)) B 0
      ∧ Function.Surjective fun v => v + B (c ℓ.castSucc • v)) (m : Fin (L + 1)) :
    routedHidden true s χ θ 0 m = 0 ∧ ∃ Λ : Matrix T dIn ℝ →L[ℝ] Matrix T d ℝ,
      Function.Surjective Λ ∧ HasFDerivAt (fun x => routedHidden true s χ θ x m) Λ 0 := by
  induction m using Fin.induction with
  | zero =>
    have h1 : ∀ x : Matrix T dIn ℝ, routedHidden true s χ θ x 0 = x * θ.1 := fun _ => rfl
    let l : Matrix T dIn ℝ →ₗ[ℝ] Matrix T d ℝ :=
      { toFun := fun x => x * θ.1
        map_add' := fun x y => Matrix.add_mul x y θ.1
        map_smul' := fun a x => Matrix.smul_mul a x θ.1 }
    exact ⟨by rw [h1, Matrix.zero_mul], LinearMap.toContinuousLinearMap l, hE,
      (LinearMap.toContinuousLinearMap l).hasFDerivAt⟩
  | succ ℓ ih =>
    obtain ⟨h0, Λ, hΛ, hd⟩ := ih
    obtain ⟨B, hB, hsur⟩ := hq ℓ
    have h1 : ∀ x : Matrix T dIn ℝ, routedHidden true s χ θ x ℓ.succ
        = routedHidden true s χ θ x ℓ.castSucc + (s ℓ).out (θ.2.1 ℓ)
          (χ.map ℓ.castSucc (routedHidden true s χ θ x ℓ.castSucc)) := fun x =>
      netHidden_succ _ _ _ _ _
    have h2 : χ.map ℓ.castSucc (0 : Matrix T d ℝ) = 0 := map_zero' _
    refine ⟨by rw [h1, h0, h2, (hs ℓ).out_zero, add_zero],
      Λ + B.comp ((c ℓ.castSucc • ContinuousLinearMap.id ℝ (Matrix T d ℝ)).comp Λ), ?_, ?_⟩
    · intro v
      obtain ⟨u, hu⟩ := hsur v
      obtain ⟨x, rfl⟩ := hΛ u
      exact ⟨x, hu⟩
    · simp only [h1]
      have h3 : HasFDerivAt (fun x => χ.map ℓ.castSucc (routedHidden true s χ θ x ℓ.castSucc))
          ((c ℓ.castSucc • ContinuousLinearMap.id ℝ (Matrix T d ℝ)).comp Λ) 0 :=
        hasFDerivAt_comp_zero (hc ℓ.castSucc) hd h0
      exact hd.add (hasFDerivAt_comp_zero hB h3 (by
        show χ.map ℓ.castSucc (routedHidden true s χ θ 0 ℓ.castSucc) = 0
        rw [h0, h2]))

/-- **For almost all weights the inputs of every layer reach every open cone** of a network with
skips, at inputs without ties. -/
theorem ae_exists_layerInput_mem [Nonempty d] (hs : ∀ ℓ, (s ℓ).Tame)
    (han : ∀ ℓ π, AnalyticOnNhd ℝ (fun p : ((s ℓ).fixed π).Wt × Matrix T d ℝ =>
      ((s ℓ).fixed π).out p.1 p.2) Set.univ) (hf : ∀ ℓ, (s ℓ).FewTies) (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card dIn)
    (μ : Measure (NetParams d dIn dOut (RoutedWts s))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin L) (D : Set (Matrix T d ℝ)), IsOpen D → D.Nonempty →
      (∀ c : ℝ, 0 < c → ∀ v ∈ D, c • v ∈ D) →
        ∃ x, Admissible true s χ θ x ∧ layerInput true s χ θ x ℓ ∈ D := by
  classical
  have : TopologicalSpace.SeparableSpace (Matrix T dIn ℝ) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (T → dIn → ℝ))
  have : BaireSpace (Matrix T dIn ℝ) := inferInstanceAs (BaireSpace (T → dIn → ℝ))
  choose c hc0 hc using fun ℓ => exists_hasFDerivAt_map (T := T) (d := d) (hχ ℓ)
  have hIn0 : Nonempty dIn := Fintype.card_pos_iff.1 (lt_of_lt_of_le Fintype.card_pos hIn)
  -- the embedding is onto
  have hE : ∀ᵐ θ ∂μ, Function.Surjective fun x : Matrix T dIn ℝ => x * θ.1 := by
    have h1 := (generically_rank_mlf (m := dIn) (n := d) hIn).comp_linearMap
      (E := NetParams d dIn dOut (RoutedWts s)) (ContinuousLinearMap.fst ℝ _ _)
        fun M => ⟨(M, 0), rfl⟩
    filter_upwards [h1.ae μ] with θ hθ
    intro v
    -- a matrix of full column rank has a left inverse
    obtain ⟨B, hB'⟩ := exists_left_inverse_mlh hθ
    have hB : B * θ.1 = 1 := hB'
    exact ⟨v * B, by
      show v * B * θ.1 = v
      rw [Matrix.mul_assoc, hB, Matrix.mul_one]⟩
  -- every layer with its skip is invertible near `0`
  have hq : ∀ᵐ θ ∂μ, ∀ ℓ : Fin L, ∃ B : Matrix T d ℝ →L[ℝ] Matrix T d ℝ,
      HasFDerivAt ((s ℓ).out (θ.2.1 ℓ)) B 0 ∧
        Function.Surjective fun v => v + B (c ℓ.castSucc • v) := by
    refine ae_all_iff.2 fun ℓ => ?_
    let l : NetParams d dIn dOut (RoutedWts s) →L[ℝ] (s ℓ).Wt :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (s ℓ).Wt) ℓ).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    exact (((hs ℓ).generically_surjective (c ℓ.castSucc)).comp_linearMap l fun q =>
      ⟨(0, Pi.single ℓ q, 0), Pi.single_eq_same (M := fun ℓ => (s ℓ).Wt) ℓ q⟩).ae μ
  -- countably many inputs without ties, in every open set of inputs
  have hadm : ∀ᵐ θ ∂μ, ∀ n : ℕ, (∀ t, TopologicalSpace.denseSeq (Matrix T dIn ℝ) n t ≠ 0) →
      Admissible true s χ θ (TopologicalSpace.denseSeq (Matrix T dIn ℝ) n) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : ∀ t, TopologicalSpace.denseSeq (Matrix T dIn ℝ) n t ≠ 0
    · filter_upwards [ae_admissible (dOut := dOut) han hf hχ h μ] with θ hθ _
      exact hθ
    · exact Eventually.of_forall fun θ h' => absurd h' h
  have hN : IsOpen {x : Matrix T dIn ℝ | ∀ t, x t ≠ 0} ∧
      Dense {x : Matrix T dIn ℝ | ∀ t, x t ≠ 0} := by
    have h1 : ∀ t, IsOpen {x : Matrix T dIn ℝ | x t ≠ 0} := fun t =>
      isOpen_ne.preimage (continuous_apply t)
    have h2 : ∀ t, Dense {x : Matrix T dIn ℝ | x t ≠ 0} := fun t =>
      (dense_compl_singleton (0 : dIn → ℝ)).preimage (isOpenMap_eval t)
    have h3 : {x : Matrix T dIn ℝ | ∀ t, x t ≠ 0} = ⋂ t, {x : Matrix T dIn ℝ | x t ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h3]
    exact ⟨isOpen_iInter_of_finite h1, dense_iInter_of_isOpen h1 h2⟩
  filter_upwards [hE, hq, hadm] with θ h1 h2 h3 ℓ D hD hne hcone
  obtain ⟨h4, Λ, hΛ, h5⟩ := exists_hasFDerivAt_hidden hs hc h1 h2 ℓ.castSucc
  -- the input of the layer is close to a linear map that is onto
  have h6 : HasFDerivAt (fun x => layerInput true s χ θ x ℓ)
      ((c ℓ.castSucc • ContinuousLinearMap.id ℝ (Matrix T d ℝ)).comp Λ) 0 :=
    hasFDerivAt_comp_zero (hc ℓ.castSucc) h5 h4
  have h7 : layerInput true s χ θ 0 ℓ = 0 := by
    rw [layerInput, h4]
    exact map_zero' _
  obtain ⟨v, hv⟩ := hne
  obtain ⟨x₁, hx₁⟩ := hΛ ((c ℓ.castSucc)⁻¹ • v)
  obtain ⟨U, hU, hUne, hUD⟩ := exists_isOpen_of_cone h7 h6 hD hcone (x₁ := x₁) (by
    show c ℓ.castSucc • Λ x₁ ∈ D
    rw [hx₁, smul_smul, mul_inv_cancel₀ (hc0 _), one_smul]
    exact hv)
  -- one of the countably many inputs lies in this set
  obtain ⟨n, hxU, hxN⟩ := (TopologicalSpace.denseRange_denseSeq
    (Matrix T dIn ℝ)).exists_mem_open (hU.inter hN.1) (hN.2.inter_open_nonempty U hU hUne)
  exact ⟨_, h3 n hxN, hUD _ hxU⟩

end Cones

end MoE
