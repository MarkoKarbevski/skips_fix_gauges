import MoE.Isolated
import MoE.Layer

/-!
# The numbers of a mixture of experts

For SwiGLU experts the unit `j` of the layer is `SiLU(v_t c_j) p_tj ω_j` with the number

  `p_tj = p_{σ t}(v_t R)_{ex j} (v_t e_j)`,

the gate of its expert times the value `v_t e_j`. These numbers are the core of a layer with output
gates (`LinearHybrid/Layers/Core.lean`). Along a direction `(Ṙ, ė)`,

  `ṗ_tj = D p_{ex j}(v_t R)[v_t Ṙ] (v_t e_j) + p_{ex j}(v_t R) (v_t ė_j)`.

* `moeCore_symmetric`: **the symmetries.** `ṗ_tj = ϑ_j p_tj` holds for `ė_j = ϑ_j e_j` and for every
  `Ṙ` whose rows are motions of the logits that no gate sees. This gives `d dim(still) + |J|`
  independent pairs.
* `moeCore_rigid`: **there are no others.** Let `ṗ_tj = ϑ_j p_tj` for all inputs, and put the row
  `s y` in the place of `v_t`. Divided by `s`, the equation reads

  `D p(s y R)[y Ṙ] s (y e_j) + p(s y R) (y (ė_j - ϑ_j e_j)) = 0`.

  At `s = 0` the first term is zero and `p(0) ≠ 0`, so `ė_j = ϑ_j e_j`. What remains is
  `D p(y R)[y Ṙ] (y e_j) = 0` for all rows `y`, so `D p(y R)[y Ṙ] = 0` for all `y`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T X J d : Type} [Fintype T] [Fintype X] [Fintype J] [Fintype d]

/-- **The numbers of a mixture of experts** (see the header). Its columns are those of the router
and the value columns of the units. -/
noncomputable def moeCore (g : Gating X) (σ : T → Finset X) (ex : J → X) : Core T J where
  C := X ⊕ J
  E := Fin 0 → ℝ
  p Z _ := Matrix.of fun t j => g.p (σ t) (fun x => Z t (.inl x)) (ex j) * Z t (.inr j)

variable {g : Gating X} {σ : T → Finset X} {ex : J → X}

/-- The router of the weights `θ`. -/
def router (θ : (moeCore g σ ex).Wt d) : Matrix d X ℝ := Matrix.of fun i x => θ.1 i (.inl x)

/-- The value column of the unit `j`. -/
def value (θ : (moeCore g σ ex).Wt d) (j : J) : d → ℝ := fun i => θ.1 i (.inr j)

omit [Fintype T] in
theorem moeCore_val (θ : (moeCore g σ ex).Wt d) (v : Matrix T d ℝ) (t : T) (j : J) :
    (moeCore g σ ex).val θ v t j = g.p (σ t) (v t ᵥ* router θ) (ex j) * (v t ⬝ᵥ value θ j) := rfl

theorem moeCore_analytic : (moeCore g σ ex).Analytic := by
  intro x _
  refine analyticAt_matrix fun t j => ?_
  have h1 : ∀ c, AnalyticAt ℝ (fun x : Matrix T (X ⊕ J) ℝ × (Fin 0 → ℝ) => x.1 t c) x := fun c =>
    analyticAt_entry analyticAt_fst t c
  have h2 : AnalyticAt ℝ (fun x : Matrix T (X ⊕ J) ℝ × (Fin 0 → ℝ) =>
      (fun y => x.1 t (.inl y) : X → ℝ)) x := analyticAt_pi_iff.2 fun y => h1 (.inl y)
  exact ((g.analytic (σ t) (ex j) _ (Set.mem_univ _)).comp_of_eq h2 rfl).fun_mul (h1 (.inr j))

/-- **The motion of the numbers.** -/
theorem moeCore_dot (θ η : (moeCore g σ ex).Wt d) (v : Matrix T d ℝ) (t : T) (j : J) :
    (moeCore g σ ex).dot θ v η t j
      = fderiv ℝ (fun z => g.p (σ t) z (ex j)) (v t ᵥ* router θ) (v t ᵥ* router η)
          * (v t ⬝ᵥ value θ j)
        + g.p (σ t) (v t ᵥ* router θ) (ex j) * (v t ⬝ᵥ value η j) := by
  have h1 := moeCore_analytic.hasDerivAt_line θ η v t j
  -- the logits and the value move along lines
  have h2 : HasDerivAt (fun s : ℝ => v t ᵥ* router (θ + s • η)) (v t ᵥ* router η) 0 := by
    have e : (fun s : ℝ => v t ᵥ* router (θ + s • η))
        = fun s : ℝ => v t ᵥ* router θ + s • (v t ᵥ* router η) := funext fun s => by
      have e1 : router (θ + s • η) = router θ + s • router η := rfl
      rw [e1, vecMul_add, vecMul_smul]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v t ᵥ* router η)).const_add
      (v t ᵥ* router θ)
  have h3 : HasDerivAt (fun s : ℝ => v t ⬝ᵥ value (θ + s • η) j) (v t ⬝ᵥ value η j) 0 := by
    have e : (fun s : ℝ => v t ⬝ᵥ value (θ + s • η) j)
        = fun s : ℝ => v t ⬝ᵥ value θ j + s * (v t ⬝ᵥ value η j) := funext fun s => by
      have e1 : value (θ + s • η) j = value θ j + s • value η j := rfl
      rw [e1, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v t ⬝ᵥ value η j)).const_add
      (v t ⬝ᵥ value θ j)
  have h4 := (g.analytic (σ t) (ex j) (v t ᵥ* router θ)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by
      rw [zero_smul, add_zero])
  have h5 := h4.fun_mul h3
  simp only [zero_smul, add_zero, Function.comp_apply] at h5
  exact h1.unique h5

/-! ### The symmetries -/

/-- A motion of the router whose rows are invisible is invisible for every input row. -/
theorem vecMul_mem_still {𝒮 : Set (Finset X)} {R : Matrix d X ℝ} (h : ∀ i, R i ∈ g.still 𝒮)
    (y : d → ℝ) : y ᵥ* R ∈ g.still 𝒮 := by
  have e : y ᵥ* R = ∑ i, y i • R i := by
    funext x
    simp only [vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

/-- **The symmetries of the numbers:** the invisible motions of the router and one rescaling for
every unit. -/
theorem moeCore_symmetric : (moeCore g σ ex).Symmetric d
    (Fintype.card d * Module.finrank ℝ (g.still (Set.range σ)) + Fintype.card J) := by
  refine ⟨moeCore_analytic, Generically.of_forall fun θ => ?_⟩
  let l : ((d → g.still (Set.range σ)) × (J → ℝ)) →ₗ[ℝ] (moeCore g σ ex).constPairs θ :=
    { toFun := fun x => ⟨((Matrix.of fun i => Sum.elim (x.1 i : X → ℝ) fun j => x.2 j * value θ j i,
          0), x.2), fun v t j => by
        have h1 : v t ᵥ* router (((Matrix.of fun i => Sum.elim (x.1 i : X → ℝ)
            fun j => x.2 j * value θ j i, 0)) : (moeCore g σ ex).Wt d) ∈ g.still (Set.range σ) :=
          vecMul_mem_still (fun i => (x.1 i).2) (v t)
        have h2 : v t ⬝ᵥ value (((Matrix.of fun i => Sum.elim (x.1 i : X → ℝ)
            fun j => x.2 j * value θ j i, 0)) : (moeCore g σ ex).Wt d) j
              = x.2 j * (v t ⬝ᵥ value θ j) := by
          show ∑ i, v t i * (x.2 j * value θ j i) = x.2 j * ∑ i, v t i * value θ j i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [moeCore_dot, moeCore_val, h2]
        by_cases hx : ex j ∈ σ t
        · rw [h1 (σ t) ⟨t, rfl⟩ (ex j) hx]
          ring
        · -- the gate of an expert that is not selected is zero
          have h3 : (fun z => g.p (σ t) z (ex j)) = fun _ => 0 :=
            funext fun z => g.zero_off _ _ _ hx
          rw [h3, g.zero_off _ _ _ hx, fderiv_fun_const]
          simp⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (Prod.ext (Matrix.ext fun i c => by
          rcases c with c | j
          · rfl
          · exact add_mul _ _ _) (add_zero (0 : Fin 0 → ℝ)).symm) rfl)
      map_smul' := fun c x => Subtype.ext (Prod.ext (Prod.ext (Matrix.ext fun i c' => by
          rcases c' with c' | j
          · rfl
          · exact mul_assoc _ _ _) (smul_zero c).symm) rfl) }
  have hl : Function.Injective l := by
    intro x y h
    have h1 := congrArg (fun z : (moeCore g σ ex).constPairs θ =>
      (z : (moeCore g σ ex).Wt d × (J → ℝ))) h
    have h2 : x.2 = y.2 :=
      congrArg (fun z : (moeCore g σ ex).Wt d × (J → ℝ) => z.2) h1
    refine Prod.ext (funext fun i => Subtype.ext (funext fun c => ?_)) h2
    exact congrFun (congrFun (congrArg (fun z => z.1.1) h1) i) (.inl c)
  have h2 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_fintype_fun_eq_card] at h2

/-! ### There are no others -/

/-- **The step for one unit** (see the header): `P` is the gate of its expert as a function of the
logits, `e` its value column. -/
theorem one_unit {P : (X → ℝ) → ℝ} (hP : AnalyticOnNhd ℝ P Set.univ) (hP0 : P 0 ≠ 0)
    {R₀ R : Matrix d X ℝ} {e e' : d → ℝ} (he : e ≠ 0) {ϑ : ℝ}
    (h : ∀ y : d → ℝ, fderiv ℝ P (y ᵥ* R₀) (y ᵥ* R) * (y ⬝ᵥ e) + P (y ᵥ* R₀) * (y ⬝ᵥ e')
      = ϑ * (P (y ᵥ* R₀) * (y ⬝ᵥ e))) :
    e' = ϑ • e ∧ ∀ y : d → ℝ, fderiv ℝ P (y ᵥ* R₀) (y ᵥ* R) = 0 := by
  classical
  have hlin : ∀ M : Matrix d X ℝ, Continuous fun y : d → ℝ => y ᵥ* M := fun M =>
    LinearMap.continuous_of_finiteDimensional (Matrix.vecMulLinear M)
  have hPc : Continuous fun y : d → ℝ => P (y ᵥ* R₀) :=
    (continuousOn_univ.1 hP.continuousOn).comp (hlin R₀)
  have hF : Continuous fun y : d → ℝ => fderiv ℝ P (y ᵥ* R₀) (y ᵥ* R) :=
    ((continuousOn_univ.1 hP.fderiv.continuousOn).comp (hlin R₀)).clm_apply (hlin R)
  -- the coefficient of the first order
  have h1 : ∀ y : d → ℝ, y ⬝ᵥ (e' - ϑ • e) = 0 := by
    intro y
    have hs : Continuous fun s : ℝ => s • y := continuous_id.smul continuous_const
    have h2 : (fun s : ℝ => fderiv ℝ P ((s • y) ᵥ* R₀) ((s • y) ᵥ* R) * (y ⬝ᵥ e)
        + P ((s • y) ᵥ* R₀) * (y ⬝ᵥ (e' - ϑ • e))) = fun _ => 0 := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        (((hF.comp hs).mul continuous_const).add ((hPc.comp hs).mul continuous_const))
          continuous_const fun s hs0 => ?_
      have h3 := h (s • y)
      have h4 : s ≠ 0 := hs0
      simp only [smul_dotProduct, smul_eq_mul] at h3
      refine mul_left_cancel₀ h4 ?_
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linear_combination h3
    have h3 := congrFun h2 0
    simp only [zero_smul, zero_vecMul, map_zero, zero_mul, zero_add] at h3
    exact (mul_eq_zero.1 h3).resolve_left hP0
  have h2 : e' = ϑ • e := sub_eq_zero.1 (dotProduct_eq_zero _ fun y => by
    rw [dotProduct_comm]
    exact h1 y)
  refine ⟨h2, fun y => ?_⟩
  -- what remains vanishes where `y e ≠ 0`, hence everywhere
  have h3 : ∀ y : d → ℝ, y ⬝ᵥ e ≠ 0 → fderiv ℝ P (y ᵥ* R₀) (y ᵥ* R) = 0 := by
    intro y hy
    have h4 := h y
    rw [h2, dotProduct_smul, smul_eq_mul] at h4
    exact (mul_eq_zero.1 (by linear_combination h4 :
      fderiv ℝ P (y ᵥ* R₀) (y ᵥ* R) * (y ⬝ᵥ e) = 0)).resolve_right hy
  have hee : e ⬝ᵥ e ≠ 0 := fun h0 => he (dotProduct_self_eq_zero.1 h0)
  have hs : Continuous fun s : ℝ => y + s • e :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h5 : (fun s : ℝ => fderiv ℝ P ((y + s • e) ᵥ* R₀) ((y + s • e) ᵥ* R)) = fun _ => 0 := by
    refine Continuous.ext_on (dense_compl_singleton (-(y ⬝ᵥ e) / (e ⬝ᵥ e))) (hF.comp hs)
      continuous_const fun s hs0 => h3 _ fun h6 => hs0 ?_
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h6
    exact (eq_div_iff hee).2 (by linear_combination h6)
  have h6 := congrFun h5 0
  simpa only [zero_smul, add_zero] using h6

/-- **The numbers have no other symmetries,** if every unit belongs to an expert that some token
selects, and every selected expert has a unit. -/
theorem moeCore_rigid [Nonempty d] (hg : g.Rigid (Set.range σ) d) (hal : ∀ j, ∃ t, ex j ∈ σ t)
    (hex : ∀ t, ∀ x ∈ σ t, ∃ j, ex j = x) : CoreRigid (moeCore g σ ex) d
      (Fintype.card d * Module.finrank ℝ (g.still (Set.range σ)) + Fintype.card J) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hg
  obtain ⟨i₀⟩ := ‹Nonempty d›
  -- the router `R₀`, and value columns with all entries `1`
  let θ : (moeCore g σ ex).Wt d := (Matrix.of fun i => Sum.elim (R₀ i) fun _ => 1, 0)
  have hval : ∀ j, value θ j = fun _ => 1 := fun j => rfl
  have hv1 : (fun _ => 1 : d → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h i₀)
  have hrout : router θ = R₀ := rfl
  refine ⟨θ, ?_, fun j => ?_⟩
  · -- a pair is given by the rows of `Ṙ` and by `ϑ`
    have key : ∀ x ∈ (moeCore g σ ex).constPairs θ, (∀ j, value x.1 j = x.2 j • value θ j) ∧
        ∀ i, router x.1 i ∈ g.still (Set.range σ) := by
      intro x hx
      have h1 : ∀ t j, ex j ∈ σ t → value x.1 j = x.2 j • value θ j ∧ ∀ y : d → ℝ,
          fderiv ℝ (fun z => g.p (σ t) z (ex j)) (y ᵥ* R₀) (y ᵥ* router x.1) = 0 := by
        intro t j hj
        refine one_unit (g.analytic (σ t) (ex j)) (g.ne_zero _ _ hj) (by rw [hval]; exact hv1)
          fun y => ?_
        have h2 := hx (Matrix.of fun _ => y) t j
        rw [moeCore_dot, moeCore_val] at h2
        exact h2
      refine ⟨fun j => ?_, hR₀ (router x.1) ?_⟩
      · obtain ⟨t, ht⟩ := hal j
        exact (h1 t j ht).1
      · rintro _ ⟨t, rfl⟩ x' hx' y
        obtain ⟨j, rfl⟩ := hex t x' hx'
        exact (h1 t j hx').2 y
    let l : (moeCore g σ ex).constPairs θ →ₗ[ℝ] (d → g.still (Set.range σ)) × (J → ℝ) :=
      { toFun := fun x => (fun i => ⟨router x.1.1 i, (key x.1 x.2).2 i⟩, x.1.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hl : Function.Injective l := by
      intro x y h
      have h1 : x.1.2 = y.1.2 :=
        congrArg (fun z : (d → g.still (Set.range σ)) × (J → ℝ) => z.2) h
      have h2 : ∀ i, router x.1.1 i = router y.1.1 i := fun i =>
        congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
      refine Subtype.ext (Prod.ext (Prod.ext (Matrix.ext fun i c => ?_)
        (Subsingleton.elim (α := Fin 0 → ℝ) _ _)) h1)
      rcases c with c | j
      · exact congrFun (h2 i) c
      · have h3 := congrFun ((key x.1 x.2).1 j) i
        have h4 := congrFun ((key y.1 y.2).1 j) i
        rw [← h1] at h4
        exact h3.trans h4.symm
    have h2 := LinearMap.finrank_le_finrank_of_injective hl
    rwa [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Module.finrank_fintype_fun_eq_card] at h2
  · -- at a small row the gate is near `p(0) ≠ 0`
    obtain ⟨t, ht⟩ := hal j
    refine ⟨t, ?_⟩
    have h1 : Continuous fun s : ℝ => g.p (σ t) ((s • (Pi.single i₀ 1 : d → ℝ)) ᵥ* R₀) (ex j) :=
      (continuousOn_univ.1 (g.analytic (σ t) (ex j)).continuousOn).comp
        ((LinearMap.continuous_of_finiteDimensional (Matrix.vecMulLinear R₀)).comp
          (continuous_id.smul continuous_const))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ),
        g.p (σ t) ((s • (Pi.single i₀ 1 : d → ℝ)) ᵥ* R₀) (ex j) ≠ 0 := by
      refine h1.continuousAt.eventually_ne ?_
      rw [zero_smul, zero_vecMul]
      exact g.ne_zero _ _ ht
    obtain ⟨s, hs, hs0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    refine ⟨Matrix.of fun _ => s • Pi.single i₀ 1, ?_⟩
    rw [moeCore_val, hrout, hval]
    refine mul_ne_zero hs ?_
    show (s • (Pi.single i₀ 1 : d → ℝ)) ⬝ᵥ (fun _ => 1) ≠ 0
    rw [smul_dotProduct, single_dotProduct, smul_eq_mul, mul_one, mul_one]
    exact hs0

/-- **The numbers have no other symmetries when every token uses every expert,** also if the factors
`ϑ_tj` may depend on the token: the value column moves by `ϑ_tj` times itself for every `t`. -/
theorem moeCore_rigid_all [Nonempty T] [Nonempty d] (hg : g.Rigid (Set.range σ) d)
    (hal : ∀ t x, x ∈ σ t) (hex : Function.Surjective ex) : (moeCore g σ ex).Rigid d
      (Fintype.card d * Module.finrank ℝ (g.still (Set.range σ)) + Fintype.card J) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hg
  obtain ⟨i₀⟩ := ‹Nonempty d›
  obtain ⟨t₀⟩ := ‹Nonempty T›
  let θ : (moeCore g σ ex).Wt d := (Matrix.of fun i => Sum.elim (R₀ i) fun _ => 1, 0)
  have hval : ∀ j, value θ j = fun _ => 1 := fun j => rfl
  have hv1 : (fun _ => 1 : d → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h i₀)
  have hrout : router θ = R₀ := rfl
  refine ⟨θ, ?_, fun t j => ?_⟩
  · have h1 : ∀ x ∈ (moeCore g σ ex).pairs θ, ∀ t j, value x.1 j = x.2 t j • value θ j ∧
        ∀ y : d → ℝ, fderiv ℝ (fun z => g.p (σ t) z (ex j)) (y ᵥ* R₀) (y ᵥ* router x.1) = 0 := by
      intro x hx t j
      refine one_unit (g.analytic (σ t) (ex j)) (g.ne_zero _ _ (hal t _)) (by rw [hval]; exact hv1)
        fun y => ?_
      have h2 := hx (Matrix.of fun _ => y) t j
      rw [moeCore_dot, moeCore_val] at h2
      exact h2
    have h2 : ∀ x ∈ (moeCore g σ ex).pairs θ, ∀ i, router x.1 i ∈ g.still (Set.range σ) := by
      intro x hx
      refine hR₀ (router x.1) ?_
      rintro _ ⟨t, rfl⟩ x' - y
      obtain ⟨j, rfl⟩ := hex x'
      exact (h1 x hx t j).2 y
    have h3 : ∀ x ∈ (moeCore g σ ex).pairs θ, ∀ t j, x.2 t j = value x.1 j i₀ := by
      intro x hx t j
      have h4 := congrFun (h1 x hx t j).1 i₀
      rw [hval] at h4
      exact ((mul_one _).symm.trans h4.symm)
    let l : (moeCore g σ ex).pairs θ →ₗ[ℝ] (d → g.still (Set.range σ)) × (J → ℝ) :=
      { toFun := fun x => (fun i => ⟨router x.1.1 i, h2 x.1 x.2 i⟩, x.1.2 t₀)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hl : Function.Injective l := by
      intro x y h
      have e1 : x.1.2 t₀ = y.1.2 t₀ :=
        congrArg (fun z : (d → g.still (Set.range σ)) × (J → ℝ) => z.2) h
      have e2 : ∀ i, router x.1.1 i = router y.1.1 i := fun i =>
        congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
      have e3 : ∀ j, value x.1.1 j = value y.1.1 j := fun j => by
        rw [(h1 x.1 x.2 t₀ j).1, (h1 y.1 y.2 t₀ j).1, e1]
      refine Subtype.ext (Prod.ext (Prod.ext (Matrix.ext fun i c => ?_)
        (Subsingleton.elim (α := Fin 0 → ℝ) _ _)) (funext fun t => funext fun j => ?_))
      · rcases c with c | j
        · exact congrFun (e2 i) c
        · exact congrFun (e3 j) i
      · rw [h3 x.1 x.2, h3 y.1 y.2, e3]
    have h4 := LinearMap.finrank_le_finrank_of_injective hl
    rwa [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Module.finrank_fintype_fun_eq_card] at h4
  · have h1 : Continuous fun s : ℝ => g.p (σ t) ((s • (Pi.single i₀ 1 : d → ℝ)) ᵥ* R₀) (ex j) :=
      (continuousOn_univ.1 (g.analytic (σ t) (ex j)).continuousOn).comp
        ((LinearMap.continuous_of_finiteDimensional (Matrix.vecMulLinear R₀)).comp
          (continuous_id.smul continuous_const))
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ),
        g.p (σ t) ((s • (Pi.single i₀ 1 : d → ℝ)) ᵥ* R₀) (ex j) ≠ 0 := by
      refine h1.continuousAt.eventually_ne ?_
      rw [zero_smul, zero_vecMul]
      exact g.ne_zero _ _ (hal t _)
    obtain ⟨s, hs, hs0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    refine ⟨Matrix.of fun _ => s • Pi.single i₀ 1, ?_⟩
    rw [moeCore_val, hrout, hval]
    refine mul_ne_zero hs ?_
    show (s • (Pi.single i₀ 1 : d → ℝ)) ⬝ᵥ (fun _ => 1) ≠ 0
    rw [smul_dotProduct, single_dotProduct, smul_eq_mul, mul_one, mul_one]
    exact hs0

end MoE
