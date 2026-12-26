import HyperLatent.Manifold.FirstOrder
import HyperLatent.Layers.FreeForm
import HyperLatent.Sinkhorn.TrivialLogits
import SkipsLean.Depth.SuffixRMS

/-!
# Free numbers in mHC (Theorem 5, the steps after "Small writes")

Paper, Appendix D, proof of Theorem 5. By Lemma 6 the equation `Ψ(u) = 0` may be studied with
independent `u`, gates `a_k`, `b_k` and numbers `w_k` of the layers. "The matrices `A_ℓ` remain
functions of `u`", with the logits `Ω_ℓ = (û f) Φ`, for a column `f ≠ 0` and the matrix
`Φ_rm = η_r η'_m` of Lemma 13.

As the numbers `b_k` are free, every `Ψ_k` vanishes by itself: it depends on the numbers of the
layers up to `k`, and `Ψ_j = 0` where `b_j = 0`. This isolates one layer after the other, and
special values of the free numbers, `b_j = 0` in the earlier layers and `a_k = (1, 0, …, 0)`,
isolate the parameters of the layer `k`.

Every RMSNorm has its own constant: in the formulas `N` is the RMSNorm of the layer that reads, with
the constant `ε k.castSucc` for the layer `k`, and `û` in the gates and logits of the layer `k` has
the constant `εg k`.

* `FreeNums`, `freeData`: the first-order quantities at free numbers.
* `eq_zero_of_psi_freeData`: the solutions of `Ψ = 0` at free numbers have no component at the
  connection parameters that are left, and move no layer.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

section Helpers

/-! ### Real-analytic functions -/

section Analytic

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Helper: a vector-valued analytic function that vanishes where a continuous function `g`, which
is not zero everywhere, does not vanish is zero. -/
private theorem eq_zero_of_ne_zero_mk {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) {g : E → ℝ}
    (hg : Continuous g) {x₀ : E} (hx₀ : g x₀ ≠ 0) (h : ∀ x, g x ≠ 0 → f x = 0) (x : E) : f x = 0 :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀)
    (Filter.eventually_of_mem ((isOpen_ne_fun hg continuous_const).mem_nhds hx₀) h) (Set.mem_univ x)

/-- Helper: **a product of two functions that vanishes everywhere:** if the continuous factor `c` is
not zero everywhere, the analytic factor `f` vanishes everywhere. -/
private theorem eq_zero_of_smul_mk {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) {c : E → ℝ}
    (hc : Continuous c) (h : ∀ x, c x • f x = 0) {x₀ : E} (hx₀ : c x₀ ≠ 0) (x : E) : f x = 0 :=
  eq_zero_of_ne_zero_mk hf hc hx₀ (fun x hx => (smul_eq_zero.1 (h x)).resolve_left hx) x

/-- Helper: an analytic function on the whole space is continuous. -/
private theorem continuous_mk {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) : Continuous f :=
  continuousOn_univ.1 hf.continuousOn

/-- Helper: the derivative of an analytic map along a fixed vector is analytic. -/
private theorem analyticOnNhd_fderiv_apply_mk [CompleteSpace F] {f : E → F}
    (hf : AnalyticOnNhd ℝ f Set.univ) (p : E) :
    AnalyticOnNhd ℝ (fun u => fderiv ℝ f u p) Set.univ := fun u _ =>
  ((ContinuousLinearMap.apply ℝ F p).analyticAt _).comp_of_eq (hf.fderiv u (Set.mem_univ u)) rfl

/-- Helper: linear maps `A(z)` that are analytic at every vector, applied to an analytic vector
`r(z)`. -/
private theorem analyticOnNhd_apply_mk [FiniteDimensional ℝ E] {A : G → E →ₗ[ℝ] F}
    (hA : ∀ e, AnalyticOnNhd ℝ (fun z => A z e) Set.univ) {r : G → E}
    (hr : AnalyticOnNhd ℝ r Set.univ) : AnalyticOnNhd ℝ (fun z => A z (r z)) Set.univ := by
  let b := Module.finBasis ℝ E
  -- the expansion of `r(z)` in a basis
  have h1 : (fun z => A z (r z)) = fun z => ∑ i, b.repr (r z) i • A z (b i) := by
    funext z
    conv_lhs => rw [← b.sum_repr (r z)]
    simp only [map_sum, map_smul]
  rw [h1]
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
  have h2 : AnalyticOnNhd ℝ (fun z => b.repr (r z) i) Set.univ := fun z hz =>
    ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp_of_eq (hr z hz) rfl
  exact fun z hz => (h2 z hz).fun_smul (hA (b i) z hz)

/-- Helper: a linear map after an analytic function. -/
private theorem analyticOnNhd_linear_mk [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] F) {r : G → E}
    (hr : AnalyticOnNhd ℝ r Set.univ) : AnalyticOnNhd ℝ (fun z => l (r z)) Set.univ := fun z hz =>
  ((LinearMap.toContinuousLinearMap l).analyticAt _).comp_of_eq (hr z hz) rfl

end Analytic

/-! ### RMSNorm -/

section Norm

variable {T d : Type} [Fintype T] [Fintype d] {ε : ℝ}

/-- The derivative `DN(u)` of RMSNorm as a linear map. -/
private noncomputable def dN_mk (ε : ℝ) (u : Matrix T d ℝ) : Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ :=
  (fderiv ℝ ((Normalization.rms ε).map : Matrix T d ℝ → Matrix T d ℝ) u).toLinearMap

/-- Helper: row `t` of `DN(u)[p]`. -/
private theorem dN_apply_mk (hε : 0 < ε) (u p : Matrix T d ℝ) (t : T) :
    dN_mk ε u p t = (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ • p t
      - ((u t ⬝ᵥ p t) / (Fintype.card d : ℝ)
          * (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ ^ 3) • u t := by
  classical
  exact congrFun (Skips.fderiv_rmsNorm_apply hε u p) t

/-- Helper: RMSNorm is analytic. -/
private theorem analytic_N_mk (hε : 0 < ε) :
    AnalyticOnNhd ℝ ((Normalization.rms ε).map : Matrix T d ℝ → Matrix T d ℝ) Set.univ :=
  Skips.analyticOnNhd_rmsNorm hε

/-- Helper: `u ↦ DN(u)[p]` is analytic. -/
private theorem analytic_dN_mk (hε : 0 < ε) (p : Matrix T d ℝ) :
    AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => dN_mk ε u p) Set.univ :=
  analyticOnNhd_fderiv_apply_mk (analytic_N_mk hε) p

/-- Helper: `DN(u)` is injective. -/
private theorem dN_injective_mk (hε : 0 < ε) (u : Matrix T d ℝ) :
    Function.Injective (dN_mk ε u) := by
  classical
  exact Skips.injective_fderiv_rmsNorm hε u

/-- Helper: row `t` of `DN(u)[p]` depends on the rows `u_t` and `p_t` only. -/
private theorem dN_row_mk (hε : 0 < ε) {u u' p p' : Matrix T d ℝ} {t : T}
    (hu : u t = u' t) (hp : p t = p' t) : dN_mk ε u p t = dN_mk ε u' p' t := by
  rw [dN_apply_mk hε, dN_apply_mk hε, hu, hp]

/-- Helper: a row of `DN(u)[p]` vanishes where the row of `p` does. -/
private theorem dN_row_zero_mk (hε : 0 < ε) {u p : Matrix T d ℝ} {t : T} (hp : p t = 0) :
    dN_mk ε u p t = 0 := by
  rw [dN_row_mk hε (u' := u) (p' := 0) rfl hp, map_zero]
  rfl

/-- Helper: `(DN(u)[c u'])_t` is a positive multiple of `c u'_t` when `u_t` is `2 u'_t`. -/
private theorem exists_dN_two_mk (hε : 0 < ε) {u u' p : Matrix T d ℝ} {t : T} {c : ℝ}
    (hu : u t = (2 : ℝ) • u' t) (hp : p t = c • u' t) :
    ∃ r : ℝ, r ≠ 0 ∧ dN_mk ε u p t = (r * c) • u' t := by
  have h0 : 0 ≤ (u t ⬝ᵥ u t) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (u t j)) (Nat.cast_nonneg _)
  have hpos : 0 < (u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε := by linarith
  have hs := Real.sqrt_pos.2 hpos
  have hsq := Real.sq_sqrt hpos.le
  refine ⟨ε * (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ ^ 3,
    mul_ne_zero hε.ne' (pow_ne_zero _ (inv_ne_zero hs.ne')), ?_⟩
  rw [dN_apply_mk hε]
  set s := Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε) with hsdef
  have h1 : (u t ⬝ᵥ p t) * 2 = c * (u t ⬝ᵥ u t) := by
    rw [hp, hu]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have h2 : (u t ⬝ᵥ u t) / (Fintype.card d : ℝ) = s ^ 2 - ε := by linarith
  rw [hp] at h1 ⊢
  rw [hu, smul_smul, smul_smul, ← sub_smul, ← hu]
  congr 1
  have h3 : (u t ⬝ᵥ c • u' t) / (Fintype.card d : ℝ) * 2 = c * (s ^ 2 - ε) := by
    rw [← h2, div_mul_eq_mul_div, h1, mul_div_assoc]
  have h4 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  linear_combination (-(s⁻¹ ^ 3)) * h3 + (-(c * s⁻¹ * (s * s⁻¹ + 1))) * h4

omit [Fintype T] in
/-- Helper: row `t` of `N(u)` depends on the row `u_t` only. -/
private theorem N_row_mk (ε : ℝ) {u u' : Matrix T d ℝ} {t : T} (hu : u t = u' t) :
    (Normalization.rms ε).map u t = (Normalization.rms ε).map u' t :=
  congrArg (Skips.rmsRow ε) hu

omit [Fintype T] in
/-- Helper: a row of `N(u)` is a positive multiple of the row of `u`. -/
private theorem N_apply_mk (ε : ℝ) (u : Matrix T d ℝ) (t : T) :
    Skips.rmsNorm ε u t = (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ • u t := rfl

/-- Helper: `0 < 1 / √(‖v‖² / d + ε)`. -/
private theorem inv_sqrt_pos_mk (hε : 0 < ε) (v : d → ℝ) :
    0 < (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))⁻¹ := by
  have h0 : 0 ≤ (v ⬝ᵥ v) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)) (Nat.cast_nonneg _)
  exact inv_pos.2 (Real.sqrt_pos.2 (by linarith))

/-- Helper: the values of `N` are the points of an open set around `0`. -/
private theorem range_N_mk (hε : 0 < ε) :
    Set.range ((Normalization.rms ε).map : Matrix T d ℝ → Matrix T d ℝ) ∈ 𝓝 0 := by
  classical
  have h1 : IsOpen (Set.range (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)) :=
    (Skips.isOpenMap_rmsNorm hε).isOpen_range
  exact h1.mem_nhds ⟨0, funext fun t => (N_apply_mk ε (0 : Matrix T d ℝ) t).trans (smul_zero _)⟩

/-- Helper: **an identity at the values `N(u)` holds for all `v`,** if it is analytic. -/
private theorem eq_zero_of_N_mk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hε : 0 < ε) {f : Matrix T d ℝ → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (h : ∀ u, f ((Normalization.rms ε).map u) = 0) (v : Matrix T d ℝ) : f v = 0 := by
  refine hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) (Filter.eventually_of_mem (range_N_mk hε) ?_) (Set.mem_univ v)
  rintro _ ⟨u, rfl⟩
  exact h u

/-- Helper: a function that is not zero everywhere is not zero at some `N(α u)`, for numbers
`α_t ≠ 0`, if it is analytic. -/
private theorem exists_N_ne_zero_mk (hε : 0 < ε) {f : Matrix T d ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ v, f v ≠ 0) {α : T → ℝ} (hα : ∀ t, α t ≠ 0) :
    ∃ u, f ((Normalization.rms ε).map (scaleRows α u)) ≠ 0 := by
  by_contra hcon
  obtain ⟨v, hv⟩ := hne
  refine hv (eq_zero_of_N_mk hε hf (fun u => ?_) v)
  have h1 : scaleRows α (scaleRows (fun t => (α t)⁻¹) u) = u := by
    refine funext fun t => ?_
    show α t • (α t)⁻¹ • u t = u t
    rw [smul_smul, mul_inv_cancel₀ (hα t), one_smul]
  have h2 := not_not.1 (not_exists.1 hcon (scaleRows (fun t => (α t)⁻¹) u))
  rwa [h1] at h2

end Norm

/-! ### One layer and two layers at free numbers -/

section Layers

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] {t : T} {e₀ : d → ℝ} {ε : ℝ}

/-- The matrix with the row `r` at the token `t` and zero rows elsewhere. -/
private def rowEmb_mk (t : T) : (d → ℝ) →ₗ[ℝ] Matrix T d ℝ :=
  LinearMap.single ℝ (fun _ : T => d → ℝ) t

omit [Fintype T] [Fintype d] in
/-- Helper: the row `t` of `rowEmb_mk t r` is `r`. -/
private theorem rowEmb_self_mk (t : T) (r : d → ℝ) : (rowEmb_mk t r : Matrix T d ℝ) t = r :=
  Pi.single_eq_same (M := fun _ : T => d → ℝ) t r

omit [Fintype T] [Fintype d] in
/-- Helper: the other rows of `rowEmb_mk t r` vanish. -/
private theorem rowEmb_ne_mk {t t' : T} (h : t' ≠ t) (r : d → ℝ) :
    (rowEmb_mk t r : Matrix T d ℝ) t' = 0 :=
  Pi.single_eq_of_ne (M := fun _ : T => d → ℝ) h r

/-- The map `M ↦ M_t` as a linear map. -/
private def rowOf_mk (t : T) : Matrix T d ℝ →ₗ[ℝ] (d → ℝ) :=
  LinearMap.proj (φ := fun _ : T => d → ℝ) t

/-- The map `r ↦ r B`. -/
private def mulB_mk {c : Type} (B : Matrix d c ℝ) : (d → ℝ) →ₗ[ℝ] (c → ℝ) where
  toFun r := r ᵥ* B
  map_add' _ _ := Matrix.add_vecMul _ _ _
  map_smul' c r := Matrix.smul_vecMul c r B

/-- Helper: the direction `(DN(u)[p])_t`, where `p` has only the row `p_t = r`, takes all values. -/
private theorem exists_dN_row_mk (hε : 0 < ε) (u : Matrix T d ℝ) (t : T) (r : d → ℝ) :
    ∃ r', dN_mk ε u (rowEmb_mk t r') t = r := by
  let l : (d → ℝ) →ₗ[ℝ] (d → ℝ) := rowOf_mk t ∘ₗ dN_mk ε u ∘ₗ rowEmb_mk t
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun r' hr' => ?_
    have h1 : dN_mk ε u (rowEmb_mk t r') = 0 := by
      refine funext fun t' => ?_
      by_cases h : t' = t
      · subst h
        exact hr'
      · exact dN_row_zero_mk hε (rowEmb_ne_mk h r')
    have h3 := dN_injective_mk hε u (h1.trans (map_zero _).symm)
    rw [← rowEmb_self_mk t r', h3]
    rfl
  exact LinearMap.injective_iff_surjective.1 hl r

/-- Helper: a matrix `B` with `r B = 0` for all rows `r` is zero. -/
private theorem absurd_mk {c : Type} [Fintype c] {B : Matrix d c ℝ} (hB : B ≠ 0)
    (h : ∀ r : d → ℝ, r ᵥ* B = 0) : False := by
  classical
  exact hB (funext fun j => (Matrix.single_one_vecMul j B).symm.trans (h _))

variable {s : LayerSpec T d} {q : s.Wt} {sym : ℕ} (G : FreeForm s q t e₀ sym)

/-- Helper: the output of a layer at the input `N(u)` is analytic in the state and the numbers. -/
private theorem analytic_out_mk (hε : 0 < ε) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (∀ t', G.Y t') =>
      G.o ((Normalization.rms ε).map x.1, x.2) t) Set.univ := by
  refine analyticOnNhd_linear_mk (rowOf_mk t) (r := fun x : Matrix T d ℝ × (∀ t', G.Y t') =>
    G.o ((Normalization.rms ε).map x.1, x.2)) fun x _ => ?_
  exact (G.analytic_o _ (Set.mem_univ _)).comp_of_eq
    (((analytic_N_mk hε x.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd)
    rfl

/-- Helper: the output of a layer at the input `N(u)` is analytic in the state. -/
private theorem analytic_out_state_mk (hε : 0 < ε) (w : ∀ t', G.Y t') :
    AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => G.o ((Normalization.rms ε).map u, w) t) Set.univ :=
  analyticOnNhd_linear_mk (rowOf_mk t) (r := fun u : Matrix T d ℝ =>
    G.o ((Normalization.rms ε).map u, w)) fun u _ =>
      (G.analytic_o _ (Set.mem_univ _)).comp_of_eq
        ((analytic_N_mk hε u (Set.mem_univ _)).prod analyticAt_const) rfl

omit [DecidableEq T] in
/-- Helper: `v ↦ (v, y)` is analytic. -/
private theorem analytic_pair_mk {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) :
    AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (v, y)) Set.univ :=
  fun _ _ => analyticAt_id.prod analyticAt_const

/-- Helper: the derivative of a layer in its weights is analytic in the input. -/
private theorem analytic_weights_mk (η : s.Wt) (y : ∀ t', G.Y t') :
    AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (G.P₀ (v, y) + G.P₁ (v, y)) η) Set.univ := fun v hv =>
  ((G.analytic_P₀ η _ (Set.mem_univ _)).comp_of_eq (analytic_pair_mk y v hv) rfl).fun_add
    ((G.analytic_P₁ η _ (Set.mem_univ _)).comp_of_eq (analytic_pair_mk y v hv) rfl)

/-- **Lemma 11 at a fixed row:** a linear map that vanishes at the row `t` of all outputs of a layer
at the inputs `N(u)` with `u_t = u₀_t` and at all numbers is zero. -/
private theorem reach_ker_mk (hε : 0 < ε) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : (d → ℝ) →ₗ[ℝ] E) {u₀ : Matrix T d ℝ} (hu₀ : G.g ((Normalization.rms ε).map u₀) ≠ 0)
    (h : ∀ u : Matrix T d ℝ, u t = u₀ t → ∀ w,
      l (G.o ((Normalization.rms ε).map u, w) t) = 0) (r : d → ℝ) : l r = 0 := by
  -- the other rows of the input are arbitrary, by analyticity
  have h2 : ∀ (v' : Matrix T d ℝ), v' t = (Normalization.rms ε).map u₀ t → ∀ w,
      l (G.o (v', w) t) = 0 := by
    intro v' hv' w
    let ρ : Matrix T d ℝ → Matrix T d ℝ := fun s => s.updateRow t ((Normalization.rms ε).map u₀ t)
    have hρ : AnalyticOnNhd ℝ ρ Set.univ := by
      refine AnalyticOnNhd.pi fun t' => ?_
      by_cases ht' : t' = t
      · have e : (fun s => ρ s t') = fun _ => (Normalization.rms ε).map u₀ t := funext fun s => by
          rw [ht']; exact Matrix.updateRow_self
        rw [e]
        exact analyticOnNhd_const
      · have e : (fun s => ρ s t') = fun s : Matrix T d ℝ => s t' := funext fun s =>
          Matrix.updateRow_ne ht'
        rw [e]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t').analyticOnNhd _
    have h3 := eq_zero_of_N_mk hε (f := fun s => (l ∘ₗ rowOf_mk t) (G.o (ρ s, w)))
      (analyticOnNhd_linear_mk (l ∘ₗ rowOf_mk t) fun s hs =>
        (G.analytic_o _ (Set.mem_univ _)).comp_of_eq ((hρ s hs).prod analyticAt_const) rfl)
      (fun u => ?_) v'
    · have e : ρ v' = v' := by
        show v'.updateRow t ((Normalization.rms ε).map u₀ t) = v'
        rw [← hv']
        exact Matrix.updateRow_eq_self v' t
      rw [e] at h3
      exact h3
    · -- `N(u)` with the row `N(u₀)_t` is a value of `N`, at a state with the row `(u₀)_t`
      let u' : Matrix T d ℝ := u.updateRow t (u₀ t)
      have hu't : u' t = u₀ t := Matrix.updateRow_self
      have e : ρ ((Normalization.rms ε).map u) = (Normalization.rms ε).map u' := by
        refine funext fun t' => ?_
        by_cases ht' : t' = t
        · subst ht'
          exact (Matrix.updateRow_self).trans (N_row_mk ε hu't.symm)
        · exact (Matrix.updateRow_ne ht').trans (N_row_mk ε (Matrix.updateRow_ne ht').symm)
      show l (G.o (ρ ((Normalization.rms ε).map u), w) t) = 0
      rw [e]
      exact h u' hu't w
  -- Lemma 11: the differences of the outputs span all rows
  have h3 : LinearMap.ker l = ⊤ := by
    refine top_le_iff.1 ((G.reaches ((Normalization.rms ε).map u₀) hu₀).symm.trans_le
      (Submodule.span_le.2 ?_))
    rintro _ ⟨v', hv', y, z, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    rw [map_sub, h2 v' hv', h2 v' hv', sub_zero]
  exact LinearMap.mem_ker.1 (h3 ▸ Submodule.mem_top)

/-- Helper: the exceptional inputs of a layer are not all inputs `N(α u)`. -/
private theorem exists_g_ne_zero_mk (hε : 0 < ε) {α : T → ℝ} (hα : ∀ t, α t ≠ 0) :
    ∃ u, G.g ((Normalization.rms ε).map (scaleRows α u)) ≠ 0 :=
  exists_N_ne_zero_mk hε G.analytic_g G.g_ne_zero hα

/-- Helper: the exceptional inputs of a layer are not all inputs `N(u)`. -/
private theorem exists_g_mk (hε : 0 < ε) : ∃ u, G.g ((Normalization.rms ε).map u) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_g_ne_zero_mk G hε (α := fun _ => 1) fun _ => one_ne_zero
  exact ⟨_, hu⟩

/-- Helper: a linear map that vanishes at the row `t` of all outputs of a layer is zero. -/
private theorem reach_ker_all_mk (hε : 0 < ε) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : (d → ℝ) →ₗ[ℝ] E) (h : ∀ u w, l (G.o ((Normalization.rms ε).map u, w) t) = 0)
    (r : d → ℝ) : l r = 0 := by
  obtain ⟨u₀, hu₀⟩ := exists_g_mk G hε
  exact reach_ker_mk G hε l hu₀ (fun u _ w => h u w) r

/-- **The write gates of a layer:** if `c(u) o(N(u); w)_t = 0` for all states and numbers, the
continuous function `c` is zero. -/
private theorem gate_zero_mk [Nonempty d] (hε : 0 < ε) {c : Matrix T d ℝ → ℝ} (hc : Continuous c)
    (h : ∀ u w, c u • G.o ((Normalization.rms ε).map u, w) t = 0) (u : Matrix T d ℝ) :
    c u = 0 := by
  by_contra hu
  -- else all outputs vanish at the token `t`
  have h1 : ∀ u w, (LinearMap.id : (d → ℝ) →ₗ[ℝ] (d → ℝ))
      (G.o ((Normalization.rms ε).map u, w) t) = 0 := fun u' w =>
    eq_zero_of_smul_mk (analytic_out_state_mk G hε w) hc (fun u => h u w) hu u'
  have h2 := congrFun (reach_ker_all_mk G hε LinearMap.id h1 (fun _ => 1)) (Classical.arbitrary d)
  exact one_ne_zero h2

/-- **The read gates of a layer:** if `c(u) u_t B = 0` at all states `u` for which `N(α u)` is not
an exceptional input, the analytic function `c` is zero. -/
private theorem read_zero_mk (hε : 0 < ε) {α : T → ℝ} (hα : ∀ t, α t ≠ 0) {c : Matrix T d ℝ → ℝ}
    (hc : AnalyticOnNhd ℝ c Set.univ)
    (h : ∀ u, G.g ((Normalization.rms ε).map (scaleRows α u)) ≠ 0 → c u • (u t ᵥ* G.B) = 0)
    (u : Matrix T d ℝ) : c u = 0 := by
  by_contra hu
  have hB : AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => u t ᵥ* G.B) Set.univ :=
    analyticOnNhd_linear_mk (mulB_mk G.B ∘ₗ rowOf_mk t) analyticOnNhd_id
  obtain ⟨u₁, hu₁⟩ := exists_g_ne_zero_mk G hε hα
  have hgc : Continuous fun u : Matrix T d ℝ =>
      G.g ((Normalization.rms ε).map (scaleRows α u)) := by
    have h1 : Continuous fun u : Matrix T d ℝ => scaleRows α u :=
      continuous_pi fun t' => (continuous_apply t').const_smul (α t')
    exact (continuous_mk G.analytic_g).comp ((continuous_mk (analytic_N_mk hε)).comp h1)
  have h1 : ∀ u, c u • (u t ᵥ* G.B) = 0 := eq_zero_of_ne_zero_mk
    (fun u hu => (hc u hu).fun_smul (hB u hu)) hgc hu₁ h
  have h2 := eq_zero_of_smul_mk hB (continuous_mk hc) h1 hu
  refine absurd_mk G.B_ne_zero fun r => ?_
  have h3 := h2 (rowEmb_mk t r)
  rwa [rowEmb_self_mk] at h3

/-- **The mixing between two layers** with the RMSNorms `N` (constant `ε`) and `N'` (constant `ε'`):
if `c(u, w) (DN'(u)[p])_t B' = 0`, where `p` has only the row `p_t = o(N(u); w)_t`, at all states
`u` for which `N'(u)` is not an exceptional input of the second layer and at all numbers `w` of the
first layer, the analytic function `c` is zero. -/
private theorem mix_zero_mk (hε : 0 < ε) {ε' : ℝ} (hε' : 0 < ε')
    {s' : LayerSpec T d} {q' : s'.Wt} {sym' : ℕ} (G' : FreeForm s' q' t e₀ sym')
    {c : Matrix T d ℝ × (∀ t', G.Y t') → ℝ}
    (hc : AnalyticOnNhd ℝ c Set.univ)
    (h : ∀ u w, G'.g ((Normalization.rms ε').map u) ≠ 0 → c (u, w) • (dN_mk ε' u
      (rowEmb_mk t (G.o ((Normalization.rms ε).map u, w) t)) t ᵥ* G'.B) = 0)
    (x : Matrix T d ℝ × (∀ t', G.Y t')) : c x = 0 := by
  by_contra hx
  -- the second factor is analytic
  have h0 : AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (∀ t', G.Y t') => dN_mk ε' x.1
      (rowEmb_mk t (G.o ((Normalization.rms ε).map x.1, x.2) t)) t ᵥ* G'.B) Set.univ := by
    refine analyticOnNhd_linear_mk (mulB_mk G'.B ∘ₗ rowOf_mk t)
      (r := fun x : Matrix T d ℝ × (∀ t', G.Y t') => dN_mk ε' x.1
        (rowEmb_mk t (G.o ((Normalization.rms ε).map x.1, x.2) t))) ?_
    exact analyticOnNhd_apply_mk (A := fun x : Matrix T d ℝ × (∀ t', G.Y t') => dN_mk ε' x.1)
      (fun e x _ => (analytic_dN_mk hε' e x.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl)
      (analyticOnNhd_linear_mk (rowEmb_mk t) (analytic_out_mk G hε))
  obtain ⟨u₁, hu₁⟩ := exists_g_mk G' hε'
  have hgc : Continuous fun x : Matrix T d ℝ × (∀ t', G.Y t') =>
      G'.g ((Normalization.rms ε').map x.1) :=
    (continuous_mk G'.analytic_g).comp ((continuous_mk (analytic_N_mk hε')).comp continuous_fst)
  -- so it vanishes everywhere
  have h1 := eq_zero_of_ne_zero_mk (fun x hx => (hc x hx).fun_smul (h0 x hx)) hgc
    (x₀ := (u₁, 0)) hu₁ (fun x hx => h x.1 x.2 hx)
  have h2 := eq_zero_of_smul_mk h0 (continuous_mk hc) h1 hx
  -- by Lemma 11 at a fixed row, `(DN'(u₀)[p])_t B' = 0` for all `p` with only the row `p_t`
  obtain ⟨u₀, hu₀⟩ := exists_g_mk G hε
  have h3 := reach_ker_mk G hε (mulB_mk G'.B ∘ₗ rowOf_mk t ∘ₗ dN_mk ε' u₀ ∘ₗ rowEmb_mk t) hu₀
    fun u hu w => (congrArg (· ᵥ* G'.B) (dN_row_mk hε' hu.symm rfl)).trans (h2 (u, w))
  refine absurd_mk G'.B_ne_zero fun r => ?_
  obtain ⟨r', rfl⟩ := exists_dN_row_mk hε' u₀ t r
  exact h3 r'

end Layers

end Helpers

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] {n L : ℕ}
  {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ} {sym : Fin L → ℕ}

/-- **The free numbers of all layers:** the gates `a_k` and `b_k` of every token, and the numbers of
the layer `k`. -/
abbrev FreeNums (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) (n : ℕ) : Type :=
  ∀ k, ((T → Fin n → ℝ) × (T → Fin n → ℝ)) × ∀ t', (F k).Y t'

/-- **The first-order quantities at free numbers,** when all streams are `u`, the layers are at the
scales `lam`, and the logits are `mat(û φ̄^res)`. The layer `k` reads through the normalization
`χ k.castSucc`, and `û` in its logits has the constant `εg k`. -/
noncomputable def freeData (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) (χ : HiddenNorm L)
    (εg : Fin L → ℝ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (lam : Fin L → ℝ)
    (u : Matrix T d ℝ) (y : FreeNums F n) : FirstOrder κ n where
  a k := (y k).1.1
  b k := (y k).1.2
  Ω k := mixLogits (εg k) (φ k) u
  o k := (F k).o (layerInput (χ k.castSucc) (y k).1.1 u, (y k).2)
  P k := (F k).P₀ (layerInput (χ k.castSucc) (y k).1.1 u, (y k).2)
    + lam k • (F k).P₁ (layerInput (χ k.castSucc) (y k).1.1 u, (y k).2)
  V k := (F k).V₀ (layerInput (χ k.castSucc) (y k).1.1 u, (y k).2)
    + lam k • (F k).V₁ (layerInput (χ k.castSucc) (y k).1.1 u, (y k).2)

/-- The matrix `φ̄^res` with `mat(v φ̄^res) = (v f) Φ`, for the matrix `Φ_rm = η_r η'_m`. -/
def resPoint (f : d → ℝ) (η η' : Fin n → ℝ) : Matrix d (Fin n × Fin n) ℝ :=
  Matrix.of fun j e => f j * (η e.1 * η' e.2)

/-! ### The parameters of the gates -/

section Gates

variable {T d c : Type} [Fintype T] [Fintype d] {n : ℕ} {εg : ℝ}

omit [Fintype T] in
/-- Helper: `(û φ)_te = (u_t φ_e) / √(‖u_t‖² / d + ε)`. -/
private theorem N_mul_mk (φ : Matrix d c ℝ) (u : Matrix T d ℝ) (t : T) (e : c) :
    (Skips.rmsNorm εg u * φ) t e
      = (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + εg))⁻¹ * ∑ j, u t j * φ j e := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

omit [Fintype T] in
/-- Helper: **the parameters `φ̄` and `β` of a gate:** if `û φ + β` vanishes for all states, `φ` and
`β` vanish (here for one column). -/
private theorem coeff_zero_mk (hεg : 0 < εg) (φ : Matrix d c ℝ) (β : ℝ) (t : T) (e : c)
    (h : ∀ u : Matrix T d ℝ, (Skips.rmsNorm εg u * φ) t e + β = 0) : (∀ j, φ j e = 0) ∧ β = 0 := by
  classical
  -- the state `u = 0`
  have h0 : β = 0 := by
    have h1 := h 0
    rw [N_mul_mk] at h1
    simpa only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] using h1
  refine ⟨fun j => ?_, h0⟩
  have h1 := h (Matrix.of fun _ => Pi.single j 1)
  rw [N_mul_mk, h0, add_zero] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left (inv_sqrt_pos_mk hεg _).ne'
  rw [Finset.sum_eq_single j (fun k _ hk => by
      rw [of_apply, Pi.single_eq_of_ne hk, zero_mul]) (fun hj => absurd (Finset.mem_univ j) hj),
    of_apply, Pi.single_eq_same, one_mul] at h2
  exact h2

omit [Fintype T] in
/-- Helper: `vec(Δ) ψ` at a token where the rows of `Δ` are `β_m r`. -/
private theorem stack_mul_mk (ψ : Matrix (Fin n × d) c ℝ) {Δ : Fin n → Matrix T d ℝ} {t : T}
    {β : Fin n → ℝ} {r : d → ℝ} (hΔ : ∀ m, Δ m t = β m • r) (e : c) :
    (stackRows Δ * ψ) t e = ∑ m, β m * ∑ j, r j * ψ (m, j) e := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : stackRows Δ t (m, j) = β m * r j := congrFun (hΔ m) j
  rw [h, mul_assoc]

omit [Fintype T] in
/-- Helper: `vec(Δ) ψ` at a token where the rows of `Δ` vanish. -/
private theorem stack_mul_zero_mk (ψ : Matrix (Fin n × d) c ℝ) {Δ : Fin n → Matrix T d ℝ} {t : T}
    (hΔ : ∀ m, Δ m t = 0) (e : c) : (stackRows Δ * ψ) t e = 0 := by
  rw [stack_mul_mk ψ (β := 0) (r := 0) (fun m => by rw [hΔ, smul_zero])]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

omit [Fintype T] [Fintype d] in
/-- Helper: a matrix `φ` with `φ̄ = 0` and `ψ = 0` vanishes. -/
private theorem eq_zero_of_blocks_mk {φ : Matrix (Fin n × d) c ℝ} (h1 : blockSum φ = 0)
    (h2 : blockDiff φ = 0) : φ = 0 := by
  have h3 : φ = blockDiff φ + blockConst n (blockSum φ) := (sub_add_cancel _ _).symm
  rw [h3, h2, h1, zero_add]
  ext p e
  exact zero_div _

/-! ### The logits of the mixing matrices -/

/-- The matrices `X` with `Π X Π = X`. -/
private noncomputable def centered_mk (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.eqLocus (centerLogits n) LinearMap.id

/-- Helper: `𝒦` and `𝒦'` have the intersection `0`. -/
private theorem eq_zero_of_centered_mk {X : Matrix (Fin n) (Fin n) ℝ} (h : X ∈ centered_mk n)
    (h' : X ∈ trivialLogits n) : X = 0 := by
  have h1 : centerLogits n X = X := h
  rw [← h1]
  exact centerLogits_eq_zero_iff.2 h'

omit [Fintype T] [Fintype d] in
/-- Helper: the rows of `φ̄^res` are centered if those of `φ^res` are. -/
private theorem centered_blockSum_mk {φ : Matrix (Fin n × d) (Fin n × Fin n) ℝ}
    (h : ∀ p, logitRow φ p ∈ centered_mk n) (j : d) :
    logitRow (blockSum φ) j ∈ centered_mk n := by
  have h1 : logitRow (blockSum φ) j = ∑ i, logitRow φ (i, j) := by
    ext r m
    rw [Matrix.sum_apply]
    rfl
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => h (i, j)

omit [Fintype T] [Fintype d] in
/-- Helper: the rows of `ψ^res` are centered if those of `φ^res` are. -/
private theorem centered_blockDiff_mk {φ : Matrix (Fin n × d) (Fin n × Fin n) ℝ}
    (h : ∀ p, logitRow φ p ∈ centered_mk n) (p : Fin n × d) :
    logitRow (blockDiff φ) p ∈ centered_mk n := by
  have h1 : logitRow (blockDiff φ) p
      = logitRow φ p - (n : ℝ)⁻¹ • logitRow (blockSum φ) p.2 := by
    ext r m
    show φ p (r, m) - blockSum φ p.2 (r, m) / n = φ p (r, m) - (n : ℝ)⁻¹ * blockSum φ p.2 (r, m)
    rw [div_eq_inv_mul]
  rw [h1]
  exact Submodule.sub_mem _ (h p) (Submodule.smul_mem _ _ (centered_blockSum_mk h p.2))

/-- The logits `mat(r φ)` of a row `r`. -/
private def rowLogits_mk (φ : Matrix d (Fin n × Fin n) ℝ) :
    (d → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun r := ∑ j, r j • logitRow φ j
  map_add' r r' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a r := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

omit [Fintype T] in
/-- Helper: the entries of `mat(r φ)`. -/
private theorem rowLogits_apply_mk (φ : Matrix d (Fin n × Fin n) ℝ) (r : d → ℝ) (i m : Fin n) :
    rowLogits_mk φ r i m = ∑ j, r j * φ j (i, m) := by
  show (∑ j, r j • logitRow φ j) i m = _
  rw [Matrix.sum_apply]
  rfl

omit [Fintype T] in
/-- Helper: `mat(r φ)` is centered if the rows of `φ` are. -/
private theorem centered_rowLogits_mk {φ : Matrix d (Fin n × Fin n) ℝ}
    (h : ∀ j, logitRow φ j ∈ centered_mk n) (r : d → ℝ) : rowLogits_mk φ r ∈ centered_mk n :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)

omit [Fintype T] in
/-- Helper: a matrix `φ` with `mat(r φ) = 0` for all rows `r` vanishes. -/
private theorem eq_zero_of_rowLogits_mk {φ : Matrix d (Fin n × Fin n) ℝ}
    (h : ∀ r, rowLogits_mk φ r = 0) : φ = 0 := by
  classical
  ext j e
  have h1 := congrFun (congrFun (h (Pi.single j 1)) e.1) e.2
  rw [rowLogits_apply_mk, Finset.sum_eq_single j (fun k _ hk => by
      rw [Pi.single_eq_of_ne hk, zero_mul]) (fun hj => absurd (Finset.mem_univ j) hj),
    Pi.single_eq_same, one_mul] at h1
  exact h1

/-- The block `i` of a matrix `ψ`. -/
private def block_mk (ψ : Matrix (Fin n × d) c ℝ) (i : Fin n) : Matrix d c ℝ :=
  Matrix.of fun j e => ψ (i, j) e

variable {f : d → ℝ} {η η' : Fin n → ℝ}

omit [Fintype T] in
/-- Helper: the logits are `Ω = (û_t f) Φ`. -/
private theorem mixLogits_resPoint_mk (u : Matrix T d ℝ) (t : T) :
    mixLogits εg (resPoint f η η') u t = (Skips.rmsNorm εg u t ⬝ᵥ f) • Matrix.vecMulVec η η' := by
  ext r m
  show (Skips.rmsNorm εg u * resPoint f η η') t (r, m) = (∑ j, _ * f j) * (η r * η' m)
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- Helper: the logits are analytic in the state. -/
private theorem analytic_mixLogits_mk (hεg : 0 < εg) (t : T) :
    AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => mixLogits εg (resPoint f η η') u t) Set.univ := by
  let l : (d → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun r => (r ⬝ᵥ f) • Matrix.vecMulVec η η'
      map_add' := fun r r' => by rw [add_dotProduct, add_smul]
      map_smul' := fun a r => by rw [smul_dotProduct, smul_assoc, RingHom.id_apply] }
  have h1 : (fun u : Matrix T d ℝ => mixLogits εg (resPoint f η η') u t)
      = fun u => (l ∘ₗ rowOf_mk t) ((Normalization.rms εg).map u) :=
    funext fun u => mixLogits_resPoint_mk u t
  rw [h1]
  exact analyticOnNhd_linear_mk _ (analytic_N_mk hεg)

/-- The change `D𝒮(Ω)[X]` of the mixing matrix, applied to a column `b`, as a linear map of `X`. -/
private noncomputable def dS_mk (Ω : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) where
  toFun X := fderiv ℝ sinkhorn Ω X *ᵥ b
  map_add' X Y := by rw [map_add, Matrix.add_mulVec]
  map_smul' a X := by rw [map_smul, Matrix.smul_mulVec, RingHom.id_apply]

/-- Helper: the change of the mixing matrix is analytic in the state and in the change of the
logits. -/
private theorem analytic_dS_mk (hεg : 0 < εg) (t : T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : E → Matrix T d ℝ} (hz : AnalyticOnNhd ℝ z Set.univ)
    {X : E → Matrix (Fin n) (Fin n) ℝ} (hX : AnalyticOnNhd ℝ X Set.univ) (b : Fin n → ℝ) :
    AnalyticOnNhd ℝ (fun x => dS_mk (mixLogits εg (resPoint f η η') (z x) t) b (X x)) Set.univ := by
  let l : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun M => M *ᵥ b
      map_add' := fun M M' => Matrix.add_mulVec M M' b
      map_smul' := fun a M => Matrix.smul_mulVec a M b }
  refine analyticOnNhd_apply_mk (fun e => ?_) hX
  have h1 := analyticOnNhd_fderiv_apply_mk (analyticOnNhd_sinkhorn (n := n)) e
  have h2 : AnalyticOnNhd ℝ (fun x => mixLogits εg (resPoint f η η') (z x) t) Set.univ :=
    fun x hx => (analytic_mixLogits_mk hεg t (z x) (Set.mem_univ _)).comp_of_eq (hz x hx) rfl
  exact analyticOnNhd_linear_mk l fun x hx => (h1 _ (Set.mem_univ _)).comp_of_eq (h2 x hx) rfl

/-- Helper: the numbers `û_t f` take all values near `0`. -/
private theorem exists_state_mk [DecidableEq T] (hεg : 0 < εg) (hf : f ≠ 0) (t : T) :
    ∀ᶠ z in 𝓝 (0 : ℝ), ∃ u : Matrix T d ℝ, Skips.rmsNorm εg u t ⬝ᵥ f = z := by
  have hff : f ⬝ᵥ f ≠ 0 := fun h => hf (dotProduct_self_eq_zero.1 h)
  -- the rows `z f / ‖f‖²`
  let ρ : ℝ → Matrix T d ℝ := fun z => rowEmb_mk t ((z * (f ⬝ᵥ f)⁻¹) • f)
  have hρ : Continuous ρ :=
    (LinearMap.toContinuousLinearMap (rowEmb_mk (d := d) t)).continuous.comp
      ((continuous_id.mul continuous_const).smul continuous_const)
  have h0 : ρ 0 = 0 := by
    show rowEmb_mk t ((0 * (f ⬝ᵥ f)⁻¹) • f) = 0
    rw [zero_mul, zero_smul, map_zero]
  have h1 : ∀ᶠ z in 𝓝 (0 : ℝ), ρ z ∈ Set.range (Normalization.rms εg).map := by
    refine hρ.continuousAt.preimage_mem_nhds ?_
    rw [h0]
    exact range_N_mk hεg
  filter_upwards [h1] with z hz
  obtain ⟨u, hu⟩ := hz
  refine ⟨u, ?_⟩
  have h2 : Skips.rmsNorm εg u t = (z * (f ⬝ᵥ f)⁻¹) • f :=
    (congrFun hu t).trans (rowEmb_self_mk t _)
  rw [h2, smul_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hff, mul_one]

/-- **The block differences of `φ^res`:** if `D𝒮(Ω)[∑_i b_i X_i(o)] b = 0` for all columns `b` and
all outputs `o` of a layer, where `X_i(o) = mat(o ψ_(i))`, and the rows of `ψ` are centered, then
`ψ = 0`. -/
private theorem resDiff_zero_mk [DecidableEq T] {t : T} {e₀ : d → ℝ} {s : LayerSpec T d} {q : s.Wt}
    {sym : ℕ} (G : FreeForm s q t e₀ sym) {ε : ℝ} (hε : 0 < ε) (hεg : 0 < εg) (hf : f ≠ 0)
    (hη : ∑ r, η r = 0) (hη' : ∑ m, η' m = 0)
    (h3 : 3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η')
    {ψ : Matrix (Fin n × d) (Fin n × Fin n) ℝ} (hψ : ∀ p, logitRow ψ p ∈ centered_mk n)
    (h : ∀ (b : Fin n → ℝ) u w, dS_mk (mixLogits εg (resPoint f η η') u t) b
      (∑ i, b i • rowLogits_mk (block_mk ψ i) (G.o ((Normalization.rms ε).map u, w) t)) = 0) :
    ψ = 0 := by
  -- the change of the logits as a linear map of the output
  let l : (Fin n → ℝ) → (d → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := fun b =>
    ∑ i, b i • rowLogits_mk (block_mk ψ i)
  have hl : ∀ b r, l b r = ∑ i, b i • rowLogits_mk (block_mk ψ i) r := fun b r => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply]
  -- Lemma 11 at a fixed row: the output may be any row, first for almost all states
  have h1 : ∀ b r (u : Matrix T d ℝ),
      dS_mk (mixLogits εg (resPoint f η η') u t) b (l b r) = 0 := by
    intro b r
    obtain ⟨u₁, hu₁⟩ := exists_g_mk G hε
    refine eq_zero_of_ne_zero_mk (analytic_dS_mk hεg t analyticOnNhd_id analyticOnNhd_const b)
      ((continuous_mk G.analytic_g).comp (continuous_mk (analytic_N_mk hε))) hu₁ fun u₀ hu₀ => ?_
    refine reach_ker_mk G hε (dS_mk (mixLogits εg (resPoint f η η') u₀ t) b ∘ₗ l b) hu₀
      (fun u hu w => ?_) r
    have h2 : mixLogits εg (resPoint f η η') u₀ t = mixLogits εg (resPoint f η η') u t := by
      rw [mixLogits_resPoint_mk, mixLogits_resPoint_mk]
      exact congrArg (fun v => (v ⬝ᵥ f) • Matrix.vecMulVec η η') (N_row_mk εg hu.symm)
    rw [LinearMap.comp_apply, hl, h2]
    exact h b u w
  -- Lemma 13: all `X_i(r)` lie in `𝒦`
  have h2 : ∀ i r, rowLogits_mk (block_mk ψ i) r = 0 := by
    intro i r
    refine eq_zero_of_centered_mk (centered_rowLogits_mk (fun j => hψ (i, j)) r)
      (mem_trivialLogits_of_fderiv_sinkhorn η η' hη hη' h3
        (fun i => rowLogits_mk (block_mk ψ i) r) ?_ i)
    filter_upwards [exists_state_mk (T := T) hεg hf t] with z hz b
    obtain ⟨u, hu⟩ := hz
    have h4 := h1 b r u
    rw [mixLogits_resPoint_mk, hu, hl] at h4
    exact h4
  ext p e
  exact congrFun (congrFun (eq_zero_of_rowLogits_mk (h2 p.1)) p.2) e

omit [Fintype T] in
/-- **The block sum of `φ^res` and the bias:** if `D𝒮(Ω)[mat(û φ̄) + β] b = 0` for all columns `b`
and all states, and the rows of `φ̄` and `β` are centered, then `φ̄ = 0` and `β = 0`. -/
private theorem resSum_zero_mk (hεg : 0 < εg) (t : T) {φ : Matrix d (Fin n × Fin n) ℝ}
    {β : Matrix (Fin n) (Fin n) ℝ} (hφ : ∀ j, logitRow φ j ∈ centered_mk n) (hβ : β ∈ centered_mk n)
    (h : ∀ (b : Fin n → ℝ) (u : Matrix T d ℝ), dS_mk (mixLogits εg (resPoint f η η') u t) b
      (rowLogits_mk φ (Skips.rmsNorm εg u t) + β) = 0) : φ = 0 ∧ β = 0 := by
  -- the change of the logits lies in `𝒦`, and it is centered
  have h1 : ∀ u : Matrix T d ℝ, rowLogits_mk φ (Skips.rmsNorm εg u t) + β = 0 := by
    intro u
    refine eq_zero_of_centered_mk (Submodule.add_mem _ (centered_rowLogits_mk hφ _) hβ) ?_
    rw [← ker_fderiv_sinkhorn (mixLogits εg (resPoint f η η') u t), LinearMap.mem_ker]
    refine funext fun i => funext fun j => ?_
    have h2 := congrFun (h (Pi.single j 1) u) i
    have h4 : (fderiv ℝ sinkhorn (mixLogits εg (resPoint f η η') u t)
        (rowLogits_mk φ (Skips.rmsNorm εg u t) + β) *ᵥ Pi.single j 1) i = 0 := h2
    rw [mulVec_single_one] at h4
    exact h4
  have h2 : ∀ r m : Fin n, (∀ j, φ j (r, m) = 0) ∧ β r m = 0 := fun r m => by
    refine coeff_zero_mk hεg φ (β r m) t (r, m) fun u => ?_
    have h4 := congrFun (congrFun (h1 u) r) m
    rw [Matrix.add_apply, rowLogits_apply_mk] at h4
    exact h4
  exact ⟨by ext j e; exact (h2 e.1 e.2).1 j, by ext r m; exact (h2 r m).2⟩

end Gates

/-! ### The changes `Δ` and `Γ` where write gates vanish -/

section Changes

variable {T d : Type} [Fintype T] [Fintype d] {n L : ℕ} {κ : Fin L → LayerSpec T d}
  (D D' : FirstOrder κ n) {εg : Fin L → ℝ} {u : Matrix T d ℝ} {Z : Fin L → GateIn n d}

omit [Fintype T] [Fintype d] in
/-- Helper: the rows of `Δ_k = A_k Δ_{k-1} + b_k o_k`. -/
private theorem delta_succ_mk (k : Fin L) (i : Fin n) (t : T) :
    D.delta k.succ i t
      = ∑ m, sinkhorn (D.Ω k t) i m • D.delta k.castSucc m t + D.b k t i • D.o k t := by
  have h : D.delta k.succ = (D.conn k).step (D.delta k.castSucc) (D.o k) := by
    simp only [FirstOrder.delta, Fin.induction_succ]
  funext j
  rw [h, Pi.add_apply, Finset.sum_apply]
  rfl

omit [Fintype T] in
/-- Helper: the rows of `Γ_k = A_k Γ_{k-1} + Ȧ_k Δ_{k-1}`. -/
private theorem gamma_succ_mk (k : Fin L) (i : Fin n) (t : T) :
    D.gamma εg u Z k.succ i t = ∑ m, sinkhorn (D.Ω k t) i m • D.gamma εg u Z k.castSucc m t
      + ∑ m, D.mixDir εg u Z k t i m • D.delta k.castSucc m t := by
  have h : D.gamma εg u Z k.succ = fun i => Matrix.of fun t j =>
      ∑ m, sinkhorn (D.Ω k t) i m * D.gamma εg u Z k.castSucc m t j
        + ∑ m, D.mixDir εg u Z k t i m * D.delta k.castSucc m t j := by
    simp only [FirstOrder.gamma, Fin.induction_succ]
  funext j
  rw [h, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

omit [Fintype T] [Fintype d] in
/-- Helper: `Δ` vanishes at a token at which no earlier layer writes. -/
private theorem delta_row_zero_mk {t : T} (p : Fin (L + 1))
    (h : ∀ j : Fin L, (j : ℕ) < p → D.b j t = 0) (i : Fin n) : D.delta p i t = 0 := by
  induction p using Fin.induction generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [delta_succ_mk, h k (by rw [Fin.val_succ]; omega), Pi.zero_apply, zero_smul, add_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [ih (fun j hj => h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)), smul_zero]

omit [Fintype T] in
/-- Helper: `Γ` vanishes at a token at which no layer writes but the last one before it. -/
private theorem gamma_row_zero_mk {t : T} (p : Fin (L + 1))
    (h : ∀ j : Fin L, (j : ℕ) + 1 < p → D.b j t = 0) (i : Fin n) :
    D.gamma εg u Z p i t = 0 := by
  induction p using Fin.induction generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [gamma_succ_mk]
    have h1 : ∀ m, D.gamma εg u Z k.castSucc m t = 0 :=
      ih fun j hj => h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)
    have h2 : ∀ m, D.delta k.castSucc m t = 0 := delta_row_zero_mk D k.castSucc fun j hj =>
      h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)
    simp only [h1, h2, smul_zero, Finset.sum_const_zero, add_zero]

omit [Fintype T] [Fintype d] in
/-- Helper: `Δ` before the layer `k`, at a token at which only the layer `m = k - 1` writes. -/
private theorem delta_row_single_mk {t : T} {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : ∀ j : Fin L, (j : ℕ) < m → D.b j t = 0) (i : Fin n) :
    D.delta k.castSucc i t = D.b m t i • D.o m t := by
  have h1 : k.castSucc = m.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; exact hmk.symm)
  rw [h1, delta_succ_mk]
  have h2 : ∀ i, D.delta m.castSucc i t = 0 := delta_row_zero_mk D m.castSucc h
  simp only [h2, smul_zero, Finset.sum_const_zero, zero_add]

omit [Fintype T] in
/-- Helper: `Γ` before the layer `k`, at a token at which of the layers before `ℓ = k - 1` only the
layer `m = k - 2` writes: `Γ = Ȧ_ℓ b_m o_m`. -/
private theorem gamma_row_single_mk {t : T} {k ℓ m : Fin L} (hℓk : (ℓ : ℕ) + 1 = k)
    (hmℓ : (m : ℕ) + 1 = ℓ) (h : ∀ j : Fin L, (j : ℕ) < m → D.b j t = 0) (i : Fin n) :
    D.gamma εg u Z k.castSucc i t = (D.mixDir εg u Z ℓ t *ᵥ D.b m t) i • D.o m t := by
  have h1 : k.castSucc = ℓ.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; exact hℓk.symm)
  rw [h1, gamma_succ_mk]
  have h2 : ∀ i, D.gamma εg u Z ℓ.castSucc i t = 0 := gamma_row_zero_mk D ℓ.castSucc fun j hj =>
    h j (by rw [Fin.val_castSucc] at hj; omega)
  simp only [h2, delta_row_single_mk D hmℓ h, smul_zero, Finset.sum_const_zero, zero_add, smul_smul]
  rw [← Finset.sum_smul]
  rfl

omit [Fintype T] [Fintype d] in
/-- Helper: `Δ` before a layer depends on the earlier layers only. -/
private theorem delta_congr_mk (p : Fin (L + 1)) (h : ∀ j : Fin L, (j : ℕ) < p →
    D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j) : D.delta p = D'.delta p := by
  induction p using Fin.induction with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := h k (by rw [Fin.val_succ]; omega)
    refine funext fun i => funext fun t => ?_
    rw [delta_succ_mk, delta_succ_mk, h1, h2, h3,
      ih fun j hj => h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)]

omit [Fintype T] in
/-- Helper: `Γ` before a layer depends on the earlier layers only. -/
private theorem gamma_congr_mk (p : Fin (L + 1)) (h : ∀ j : Fin L, (j : ℕ) < p →
    D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j) :
    D.gamma εg u Z p = D'.gamma εg u Z p := by
  induction p using Fin.induction with
  | zero => rfl
  | succ k ih =>
    obtain ⟨-, h2, -⟩ := h k (by rw [Fin.val_succ]; omega)
    have h4 : ∀ j : Fin L, (j : ℕ) < k.castSucc →
        D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j := fun j hj =>
      h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)
    have h5 : D.mixDir εg u Z k = D'.mixDir εg u Z k := funext fun t => by
      rw [FirstOrder.mixDir, FirstOrder.mixDir, h2, delta_congr_mk D D' _ h4]
    refine funext fun i => funext fun t => ?_
    rw [gamma_succ_mk, gamma_succ_mk, ih h4, delta_congr_mk D D' _ h4, h5, h2]

omit [Fintype T] in
/-- Helper: what a layer reads depends on its read gates and on the earlier layers only. -/
private theorem inputDir_congr_mk (k : Fin L) (ha : D.a k = D'.a k) (h : ∀ j : Fin L, (j : ℕ) < k →
    D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j) :
    D.inputDir εg u Z k = D'.inputDir εg u Z k := by
  have h1 : D.readDir εg u Z k = D'.readDir εg u Z k := funext fun t => funext fun i => by
    rw [FirstOrder.readDir, FirstOrder.readDir, ha, delta_congr_mk D D' k.castSucc h]
  rw [FirstOrder.inputDir, FirstOrder.inputDir, h1, ha, gamma_congr_mk D D' k.castSucc h]

omit [Fintype T] in
/-- Helper: the rows of what a layer reads. -/
private theorem inputDir_row_mk (k : Fin L) (t : T) :
    D.inputDir εg u Z k t = (∑ i, D.readDir εg u Z k t i) • u t
      + ∑ i, D.a k t i • D.gamma εg u Z k.castSucc i t := by
  funext j
  rw [Pi.add_apply, Finset.sum_apply]
  rfl

omit [Fintype T] in
/-- Helper: the rows of what a layer reads through one stream, with the gate `s`. -/
private theorem inputDir_row_single_mk (k : Fin L) (t : T) {i : Fin n} {s : ℝ}
    (ha : D.a k t = Pi.single i s) :
    D.inputDir εg u Z k t = (s * (1 - s) * FirstOrder.gateDir (εg k) u (D.delta k.castSucc)
      (Z k).1.1 (Z k).1.2.1 t i) • u t + s • D.gamma εg u Z k.castSucc i t := by
  rw [inputDir_row_mk]
  congr 1
  · rw [Finset.sum_eq_single i (fun m _ hm => by
        rw [FirstOrder.readDir, ha, Pi.single_eq_of_ne hm, zero_mul, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi), FirstOrder.readDir, ha, Pi.single_eq_same]
  · rw [Finset.sum_eq_single i (fun m _ hm => by rw [ha, Pi.single_eq_of_ne hm, zero_smul])
      (fun hi => absurd (Finset.mem_univ i) hi), ha, Pi.single_eq_same]

end Changes

/-! ### The equation layer by layer -/

section Terms

variable {T d : Type} [Fintype T] [Fintype d] {n L : ℕ} {κ : Fin L → LayerSpec T d}
  (D : FirstOrder κ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {u : Matrix T d ℝ}
  {wd : LayerWts κ} {Z : Fin L → GateIn n d}

/-- The outer bracket `𝓛̇_k(v_k) + D𝓛_k(v_k)[DN(ā_k u)[ǡ_k u + a_k Γ_{k-1}]]` of `Ψ_k`. -/
private noncomputable def layerTerm_mk (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (wd : LayerWts κ) (Z : Fin L → GateIn n d) (k : Fin L) : Matrix T d ℝ :=
  D.P k (wd k) + D.V k (dN_mk (ε k.castSucc) (scaleRows (fun t => ∑ i, D.a k t i) u)
    (D.inputDir εg u Z k))

omit [Fintype T] in
/-- Helper: the rows of `Ψ_k`. -/
private theorem psiLayer_row_mk (k : Fin L) (t : T) :
    D.psiLayer (.rms ε) εg u k (wd, Z) t = (∑ i, D.b k t i) • layerTerm_mk D ε εg u wd Z k t
      + (∑ i, D.writeDir εg u Z k t i) • D.o k t := rfl

omit [Fintype T] in
/-- Helper: the rows of `Ψ_k` where the layer writes to one stream, with the gate `s`. -/
private theorem psiLayer_row_single_mk (k : Fin L) (t : T) {i : Fin n} {s : ℝ}
    (hb : D.b k t = Pi.single i s) :
    D.psiLayer (.rms ε) εg u k (wd, Z) t = s • layerTerm_mk D ε εg u wd Z k t
      + (s * (1 - s / 2) * FirstOrder.gateDir (εg k) u (D.delta k.castSucc) (Z k).2.1.1
        (Z k).2.1.2.1 t i) • D.o k t := by
  rw [psiLayer_row_mk]
  congr 1
  · rw [Finset.sum_eq_single i (fun m _ hm => by rw [hb, Pi.single_eq_of_ne hm])
      (fun hi => absurd (Finset.mem_univ i) hi), hb, Pi.single_eq_same]
  · rw [Finset.sum_eq_single i (fun m _ hm => by
        rw [FirstOrder.writeDir, hb, Pi.single_eq_of_ne hm, zero_mul, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi), FirstOrder.writeDir, hb, Pi.single_eq_same]

omit [Fintype T] in
/-- Helper: `Ψ_k = 0` where the layer `k` does not write. -/
private theorem psiLayer_zero_mk (k : Fin L) (hb : D.b k = 0) :
    D.psiLayer (.rms ε) εg u k (wd, Z) = 0 := by
  refine funext fun t => ?_
  rw [psiLayer_row_mk]
  simp only [FirstOrder.writeDir, hb, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul,
    add_zero]
  rfl

end Terms

section FreeLayers

variable (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ)
  (f : d → ℝ) (η η' : Fin n → ℝ)

/-- The first-order quantities at the state `u`, the gates `a` and `b` and the numbers `w`. -/
private noncomputable def dat_mk (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ)
    (w : ∀ k t', (F k).Y t') : FirstOrder κ n :=
  freeData F (.rms ε) εg (fun _ => resPoint f η η') 1 u fun k => ((a k, b k), w k)

/-- **`Ψ = 0` at all states and all free numbers.** -/
private def PsiZero_mk (wd : LayerWts κ) (Z : Fin L → GateIn n d) : Prop :=
  ∀ u a b w, ∑ k, (dat_mk F ε εg f η η' u a b w).psiLayer (.rms ε) εg u k (wd, Z) = 0

variable {F ε εg f η η'} {wd : LayerWts κ} {Z : Fin L → GateIn n d}

/-- **Every `Ψ_k` vanishes by itself:** it depends on the numbers of the layers up to `k`, and
`Ψ_j = 0` where `b_j = 0`. -/
private theorem psiLayer_eq_zero_mk (h : PsiZero_mk F ε εg f η η' wd Z) (k : Fin L) :
    ∀ u a b w, (dat_mk F ε εg f η η' u a b w).psiLayer (.rms ε) εg u k (wd, Z) = 0 := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro u a b w
    -- the later layers do not write
    let b' : Fin L → T → Fin n → ℝ := fun j => if j ≤ k then b j else 0
    have h1 := h u a b' w
    rw [Finset.sum_eq_single k (fun j _ hj => ?_) (fun hk => absurd (Finset.mem_univ k) hk)] at h1
    · -- `Ψ_k` is the same at `b` and at `b'`
      have hb : ∀ j : Fin L, j ≤ k → b' j = b j := fun j hj => ite_eq_left hj
      have h2 : (dat_mk F ε εg f η η' u a b' w).inputDir εg u Z k
          = (dat_mk F ε εg f η η' u a b w).inputDir εg u Z k :=
        inputDir_congr_mk _ _ k rfl fun j hj => ⟨hb j (Fin.le_def.2 hj.le), rfl, rfl⟩
      have h3 : (dat_mk F ε εg f η η' u a b' w).delta k.castSucc
          = (dat_mk F ε εg f η η' u a b w).delta k.castSucc :=
        delta_congr_mk _ _ k.castSucc fun j hj => ⟨hb j (Fin.le_def.2 (le_of_lt hj)), rfl, rfl⟩
      have h4 : (dat_mk F ε εg f η η' u a b' w).b k = (dat_mk F ε εg f η η' u a b w).b k :=
        hb k le_rfl
      have h5 : (dat_mk F ε εg f η η' u a b' w).writeDir εg u Z k
          = (dat_mk F ε εg f η η' u a b w).writeDir εg u Z k := funext fun t' => funext fun i => by
        rw [FirstOrder.writeDir, FirstOrder.writeDir, h3, h4]
      have h6 : layerTerm_mk (dat_mk F ε εg f η η' u a b' w) ε εg u wd Z k
          = layerTerm_mk (dat_mk F ε εg f η η' u a b w) ε εg u wd Z k := by
        rw [layerTerm_mk, layerTerm_mk, h2]
        rfl
      rw [← h1]
      refine funext fun t' => ?_
      rw [psiLayer_row_mk, psiLayer_row_mk, h4, h5, h6]
      rfl
    · rcases lt_or_gt_of_ne hj with hj | hj
      · exact ih j hj u a b' w
      · exact psiLayer_zero_mk _ j (ite_eq_right (not_le.2 hj))

/-- Helper: the outer bracket of `Ψ_k` does not depend on the write gates of the layer `k`. -/
private theorem layerTerm_update_mk (k : Fin L) (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ)
    (w : ∀ k t', (F k).Y t') (b' : T → Fin n → ℝ) :
    layerTerm_mk (dat_mk F ε εg f η η' u a (Function.update b k b') w) ε εg u wd Z k
      = layerTerm_mk (dat_mk F ε εg f η η' u a b w) ε εg u wd Z k := by
  have h1 : (dat_mk F ε εg f η η' u a (Function.update b k b') w).inputDir εg u Z k
      = (dat_mk F ε εg f η η' u a b w).inputDir εg u Z k :=
    inputDir_congr_mk _ _ k rfl fun j hj =>
      ⟨Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj)) _ _, rfl, rfl⟩
  rw [layerTerm_mk, layerTerm_mk, h1]
  rfl

/-- **The outer bracket of every `Ψ_k` vanishes:** take `b_k = 2 e_i` at every token. -/
private theorem layerTerm_eq_zero_mk (hn : 1 ≤ n) (h : PsiZero_mk F ε εg f η η' wd Z) (k : Fin L)
    (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ) (w : ∀ k t', (F k).Y t') :
    layerTerm_mk (dat_mk F ε εg f η η' u a b w) ε εg u wd Z k = 0 := by
  let b' : T → Fin n → ℝ := fun _ => Pi.single ⟨0, hn⟩ 2
  rw [← layerTerm_update_mk k u a b w b']
  refine funext fun t' => ?_
  have h1 := congrFun (psiLayer_eq_zero_mk h k u a (Function.update b k b') w) t'
  rw [psiLayer_row_single_mk (i := ⟨0, hn⟩) (s := 2) _ k t'
    (congrFun (Function.update_self k b' b) t')] at h1
  rw [div_self two_ne_zero, sub_self, mul_zero, zero_mul, zero_smul, add_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **The part of `Ψ_k` with the output:** take `b_k = e_i`. -/
private theorem write_factor_mk (hn : 1 ≤ n) (h : PsiZero_mk F ε εg f η η' wd Z) (k : Fin L)
    (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ) (w : ∀ k t', (F k).Y t') (t' : T)
    (i : Fin n) : FirstOrder.gateDir (εg k) u ((dat_mk F ε εg f η η' u a b w).delta k.castSucc)
      (Z k).2.1.1 (Z k).2.1.2.1 t' i • (dat_mk F ε εg f η η' u a b w).o k t' = 0 := by
  let b' : T → Fin n → ℝ := fun _ => Pi.single i 1
  have h1 := congrFun (psiLayer_eq_zero_mk h k u a (Function.update b k b') w) t'
  rw [psiLayer_row_single_mk (i := i) (s := 1) _ k t'
    (congrFun (Function.update_self k b' b) t'), layerTerm_eq_zero_mk hn h] at h1
  have h2 : (dat_mk F ε εg f η η' u a (Function.update b k b') w).delta k.castSucc
      = (dat_mk F ε εg f η η' u a b w).delta k.castSucc :=
    delta_congr_mk _ _ k.castSucc fun j hj =>
      ⟨Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj)) _ _, rfl, rfl⟩
  have h3 : (0 : Matrix T d ℝ) t' = 0 := rfl
  rw [h2, h3, smul_zero, zero_add, mul_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (by norm_num)

/-! ### The weights of the layers, and what a layer sees -/

omit [Fintype T] [DecidableEq T] [Fintype d] in
/-- Helper: the input of a layer whose read gates add up to one at every token is `N(u)`. -/
private theorem scaleRows_one_mk {α : T → ℝ} (hα : ∀ t', α t' = 1) (u : Matrix T d ℝ) :
    scaleRows α u = u := by
  refine funext fun t' => ?_
  show α t' • u t' = u t'
  rw [hα, one_smul]

/-- Helper: the sum of the entries of a multiple of a unit vector. -/
private theorem sum_single_mk (i : Fin n) (s : ℝ) : ∑ m, (Pi.single i s : Fin n → ℝ) m = s := by
  rw [Finset.sum_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

/-- **The weights do not move the layers:** take `a_k = e_1` at every token and `b_j = 0`; then
`𝓛̇_k(N(u); w) = 0`, and the values `N(u)` form an open set. -/
private theorem weights_mk (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n)
    (h : PsiZero_mk F ε εg f η η' wd Z) (k : Fin L) (v : Matrix T d ℝ) (y : ∀ t', (F k).Y t') :
    ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (wd k) = 0 := by
  refine eq_zero_of_N_mk (hε k.castSucc) (analytic_weights_mk (F k) (wd k) y) (fun u => ?_) v
  let a : Fin L → T → Fin n → ℝ := fun _ _ => Pi.single ⟨0, hn⟩ 1
  let w : ∀ k t', (F k).Y t' := Function.update 0 k y
  have h1 := layerTerm_eq_zero_mk hn h k u a 0 w
  have h2 : (dat_mk F ε εg f η η' u a 0 w).inputDir εg u Z k = 0 := funext fun t' => by
    rw [inputDir_row_single_mk (i := ⟨0, hn⟩) (s := 1) _ k t' rfl,
      gamma_row_zero_mk _ k.castSucc (fun _ _ => rfl), sub_self, mul_zero, zero_mul, zero_smul,
      smul_zero, add_zero]
    rfl
  have h3 : layerInput (.rms (ε k.castSucc)) (a k) u = (Normalization.rms (ε k.castSucc)).map u :=
    congrArg (fun v => (Normalization.rms (ε k.castSucc)).map v)
      (scaleRows_one_mk (α := fun t' => ∑ i, a k t' i) (fun _ => sum_single_mk _ _) u)
  have h4 : w k = y := Function.update_self _ _ _
  rw [layerTerm_mk, h2, map_zero, map_zero, add_zero] at h1
  have h5 : ((F k).P₀ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)
      + (1 : ℝ) • (F k).P₁ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)) (wd k) = 0 := h1
  rwa [h3, h4, one_smul] at h5

/-- **What the layer `k` sees:** where only the row `t` of what the layer reads moves, and the input
is not exceptional, `p_t B_k = 0` for `p = DN(ā_k u)[ǡ_k u + a_k Γ_{k-1}]`. -/
private theorem sees_mk (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n)
    (h : PsiZero_mk F ε εg f η η' wd Z) (k : Fin L) (u : Matrix T d ℝ)
    (a b : Fin L → T → Fin n → ℝ) (w : ∀ k t', (F k).Y t')
    (hg : (F k).g ((Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t' => ∑ i, a k t' i) u)) ≠ 0)
    (hrow : ∀ t', t' ≠ t → (dat_mk F ε εg f η η' u a b w).inputDir εg u Z k t' = 0) :
    dN_mk (ε k.castSucc) (scaleRows (fun t' => ∑ i, a k t' i) u)
      ((dat_mk F ε εg f η η' u a b w).inputDir εg u Z k) t ᵥ* (F k).B = 0 := by
  -- the derivative along `p` vanishes at all numbers of the layer
  have h1 : ∀ y : ∀ t', (F k).Y t', ((F k).V₀ (layerInput (.rms (ε k.castSucc)) (a k) u, y)
      + (F k).V₁ (layerInput (.rms (ε k.castSucc)) (a k) u, y))
        (dN_mk (ε k.castSucc) (scaleRows (fun t' => ∑ i, a k t' i) u)
          ((dat_mk F ε εg f η η' u a b w).inputDir εg u Z k)) = 0 := by
    intro y
    have h2 := layerTerm_eq_zero_mk hn h k u a b (Function.update w k y)
    have h3 : (dat_mk F ε εg f η η' u a b (Function.update w k y)).inputDir εg u Z k
        = (dat_mk F ε εg f η η' u a b w).inputDir εg u Z k :=
      inputDir_congr_mk _ _ k rfl fun j hj => ⟨rfl, rfl, by
        show (F j).o (layerInput (.rms (ε j.castSucc)) (a j) u, Function.update w k y j)
          = (F j).o (layerInput (.rms (ε j.castSucc)) (a j) u, w j)
        rw [Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj))]⟩
    rw [layerTerm_mk, h3] at h2
    have h4 : ((F k).P₀ (layerInput (.rms (ε k.castSucc)) (a k) u, Function.update w k y k)
          + (1 : ℝ) • (F k).P₁ (layerInput (.rms (ε k.castSucc)) (a k) u, Function.update w k y k))
            (wd k)
        + ((F k).V₀ (layerInput (.rms (ε k.castSucc)) (a k) u, Function.update w k y k)
          + (1 : ℝ) • (F k).V₁ (layerInput (.rms (ε k.castSucc)) (a k) u, Function.update w k y k))
          (dN_mk (ε k.castSucc) (scaleRows (fun t' => ∑ i, a k t' i) u)
            ((dat_mk F ε εg f η η' u a b w).inputDir εg u Z k)) = 0 := h2
    rwa [Function.update_self, one_smul, one_smul, weights_mk hε hn h, zero_add] at h4
  refine (F k).sees _ hg _ (fun t' ht' => dN_row_zero_mk (hε k.castSucc) (hrow t' ht'))
    fun y y' => ?_
  exact congrFun ((h1 y).trans (h1 y').symm) t

/-! ### The gates -/

omit [Fintype T] [DecidableEq T] in
/-- Helper: the change of a gate at a token where the rows of `Δ` vanish. -/
private theorem gateDir_zero_mk {c : Type} {εg : ℝ} {u : Matrix T d ℝ}
    {Δ : Fin n → Matrix T d ℝ} {t' : T} (hΔ : ∀ m, Δ m t' = 0)
    (φ : Matrix (Fin n × d) c ℝ) (β : c → ℝ) (e : c) :
    FirstOrder.gateDir εg u Δ φ β t' e = (Skips.rmsNorm εg u * blockSum φ) t' e + β e := by
  show (Skips.rmsNorm εg u * blockSum φ) t' e + β e
    + rmsFactor εg u t' * (stackRows Δ * blockDiff φ) t' e = _
  rw [stack_mul_zero_mk _ hΔ, mul_zero, add_zero]

omit [Fintype T] [DecidableEq T] in
/-- Helper: the change of a gate at a token where the rows of `Δ` are `b_m r`. -/
private theorem gateDir_single_mk {c : Type} {εg : ℝ} {u : Matrix T d ℝ}
    {Δ : Fin n → Matrix T d ℝ} {t' : T} {b : Fin n → ℝ} {r : d → ℝ}
    (hΔ : ∀ m, Δ m t' = b m • r) (φ : Matrix (Fin n × d) c ℝ) (β : c → ℝ) (e : c) :
    FirstOrder.gateDir εg u Δ φ β t' e = (Skips.rmsNorm εg u * blockSum φ) t' e + β e
      + rmsFactor εg u t' * ∑ m, b m * ∑ j, r j * blockDiff φ (m, j) e := by
  rw [← stack_mul_mk _ hΔ]
  rfl

omit [Fintype T] [DecidableEq T] in
/-- Helper: the change of a gate at a token where only the row `Δ_i = r` does not vanish, if `φ̄`
and `β` vanish. -/
private theorem gateDir_stream_mk {c : Type} {εg : ℝ} {u : Matrix T d ℝ}
    {Δ : Fin n → Matrix T d ℝ} {t' : T} {i : Fin n} {r : d → ℝ}
    (hΔ : ∀ m, Δ m t' = (Pi.single i 1 : Fin n → ℝ) m • r)
    {φ : Matrix (Fin n × d) c ℝ} {β : c → ℝ} {e : c} (hφ : ∀ j, blockSum φ j e = 0) (hβ : β e = 0) :
    FirstOrder.gateDir εg u Δ φ β t' e = rmsFactor εg u t' * ∑ j, r j * blockDiff φ (i, j) e := by
  rw [gateDir_single_mk hΔ, N_mul_mk, hβ, Finset.sum_eq_zero fun j _ => by rw [hφ, mul_zero],
    mul_zero, zero_add, zero_add, Finset.sum_eq_single i (fun m _ hm => by
      rw [Pi.single_eq_of_ne hm, zero_mul]) (fun hi => absurd (Finset.mem_univ i) hi),
    Pi.single_eq_same, one_mul]

/-- The function `r ↦ r ψ_(i),e` for a column `e` of the block `i` of `ψ`. -/
private def colMap_mk {c : Type} (ψ : Matrix (Fin n × d) c ℝ) (i : Fin n) (e : c) :
    (d → ℝ) →ₗ[ℝ] ℝ where
  toFun r := ∑ j, r j * ψ (i, j) e
  map_add' r r' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a r := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

omit [Fintype T] [DecidableEq T] in
/-- Helper: `ψ_(i),je = 0` if `r ψ_(i),e = 0` for all rows `r`. -/
private theorem colMap_zero_mk {c : Type} {ψ : Matrix (Fin n × d) c ℝ} {i : Fin n} {e : c}
    (h : ∀ r, colMap_mk ψ i e r = 0) (j : d) : ψ (i, j) e = 0 := by
  classical
  have h1 : ∑ k, (Pi.single j 1 : d → ℝ) k * ψ (i, k) e = 0 := h (Pi.single j 1)
  rwa [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul])
    (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same, one_mul] at h1

omit [DecidableEq T] in
/-- Helper: `u ↦ (û φ)_te + β` is analytic. -/
private theorem analytic_gate_mk {c : Type} {εg : ℝ} (hεg : 0 < εg) (φ : Matrix d c ℝ) (β : ℝ)
    (t' : T) (e : c) : AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => (Skips.rmsNorm εg u * φ) t' e + β)
      Set.univ := by
  let l : (d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun r => ∑ j, r j * φ j e
      map_add' := fun r r' => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a r => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  exact fun u hu => (analyticOnNhd_linear_mk (l ∘ₗ rowOf_mk t') (analytic_N_mk hεg) u hu).fun_add
    analyticAt_const

/-- **The write gates, the block sum and the bias:** at `b_j = 0` for `j < k`,
`(û φ̄̇^post + β̇^post)_i o_k = 0`. -/
private theorem writeSum_mk [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (h : PsiZero_mk F ε εg f η η' wd Z) (k : Fin L) (i : Fin n) :
    (∀ j, blockSum (Z k).2.1.1 j i = 0) ∧ (Z k).2.1.2.1 i = 0 := by
  refine coeff_zero_mk (hεg k) _ _ t i ?_
  refine gate_zero_mk (F k) (hε k.castSucc) (continuous_mk (analytic_gate_mk (hεg k) _ _ t i))
    fun u y => ?_
  let a : Fin L → T → Fin n → ℝ := fun _ _ => Pi.single ⟨0, hn⟩ 1
  let w : ∀ k t', (F k).Y t' := Function.update 0 k y
  have h1 := write_factor_mk hn h k u a 0 w t i
  rw [gateDir_zero_mk (delta_row_zero_mk _ k.castSucc fun _ _ => rfl)] at h1
  have h2 : (dat_mk F ε εg f η η' u a 0 w).o k
      = (F k).o ((Normalization.rms (ε k.castSucc)).map u, y) := by
    show (F k).o (layerInput (.rms (ε k.castSucc)) (a k) u, w k) = _
    have e : w k = y := Function.update_self _ _ _
    rw [e]
    exact congrArg (fun v => (F k).o ((Normalization.rms (ε k.castSucc)).map v, y))
      (scaleRows_one_mk (fun _ => sum_single_mk _ _) u)
  rwa [h2] at h1

/-- **The write gates, the block differences:** let only the layer `m = k - 1` write, to the stream
`i'`; then `(o_m ψ̇^post_(i'))_i o_k = 0`, and the outputs `o_m` span `ℝ^d`. -/
private theorem writeDiff_mk [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (h : PsiZero_mk F ε εg f η η' wd Z) {k m : Fin L} (hmk : (m : ℕ) + 1 = k) :
    blockDiff (Z k).2.1.1 = 0 := by
  have hne : m ≠ k := fun e => by rw [e] at hmk; omega
  ext ⟨i', j⟩ i
  refine colMap_zero_mk (fun r => ?_) j
  refine reach_ker_all_mk (F m) (hε m.castSucc) (colMap_mk (blockDiff (Z k).2.1.1) i' i)
    (fun u y => ?_) r
  -- `c(u) = o_m(N(u); y)_t ψ̇^post_(i'),i` is continuous, and `c(u) o_k = 0`
  refine gate_zero_mk (F k) (hε k.castSucc) (c := fun u => colMap_mk (blockDiff (Z k).2.1.1) i' i
    ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
    (continuous_mk (analyticOnNhd_linear_mk _ (analytic_out_state_mk (F m) (hε m.castSucc) y)))
    (fun u y' => ?_) u
  let a : Fin L → T → Fin n → ℝ := fun _ _ => Pi.single ⟨0, hn⟩ 1
  let b : Fin L → T → Fin n → ℝ := Function.update 0 m fun _ => Pi.single i' 1
  have hb : ∀ j : Fin L, j ≠ m → b j = 0 := fun j hj => Function.update_of_ne hj _ _
  let w : ∀ k t', (F k).Y t' := Function.update (Function.update 0 m y) k y'
  have h1 := write_factor_mk hn h k u a b w t i
  have hs := scaleRows_one_mk (α := fun t' => ∑ i, a k t' i) (fun _ => sum_single_mk _ _) u
  have h2 : (dat_mk F ε εg f η η' u a b w).o k
      = (F k).o ((Normalization.rms (ε k.castSucc)).map u, y') := by
    show (F k).o (layerInput (.rms (ε k.castSucc)) (a k) u, w k) = _
    have e : w k = y' := Function.update_self _ _ _
    rw [e]
    exact congrArg (fun v => (F k).o ((Normalization.rms (ε k.castSucc)).map v, y')) hs
  have h3 : (dat_mk F ε εg f η η' u a b w).o m
      = (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) := by
    show (F m).o (layerInput (.rms (ε m.castSucc)) (a m) u, w m) = _
    have e : w m = y := (Function.update_of_ne hne _ _).trans (Function.update_self _ _ _)
    rw [e]
    exact congrArg (fun v => (F m).o ((Normalization.rms (ε m.castSucc)).map v, y)) hs
  have h4 : ∀ l, (dat_mk F ε εg f η η' u a b w).delta k.castSucc l t
      = (Pi.single i' 1 : Fin n → ℝ) l
        • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := by
    intro l
    rw [delta_row_single_mk _ hmk (fun j hj => ?_), h3]
    · have e : (dat_mk F ε εg f η η' u a b w).b m = fun _ => Pi.single i' 1 :=
        Function.update_self _ _ _
      rw [e]
    · exact congrFun (hb j (Fin.ne_of_lt (Fin.lt_def.2 hj))) t
  obtain ⟨h5, h6⟩ := writeSum_mk hε hεg hn h k i
  rw [gateDir_stream_mk h4 h5 h6, h2, mul_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (inv_sqrt_pos_mk (hεg k) (u t)).ne'

/-! ### The read gates -/

/-- The read gates `s e_i` at the token `t` and `e_1` at the other tokens. -/
private def readAt_mk (t : T) (i₀ i : Fin n) (s : ℝ) : T → Fin n → ℝ := fun t' =>
  if t' = t then Pi.single i s else Pi.single i₀ 1

omit [Fintype T] in
/-- Helper: the sums of the gates `readAt_mk`. -/
private theorem sum_readAt_mk (t : T) (i₀ i : Fin n) (s : ℝ) (t' : T) :
    ∑ m, readAt_mk t i₀ i s t' m = if t' = t then s else 1 := by
  unfold readAt_mk
  by_cases h : t' = t
  · simp only [h, ite_true, sum_single_mk]
  · simp only [h, ite_false, sum_single_mk]

/-- Helper: **what the layer `k` sees through one stream:** let it read `s e_i` at the token `t` and
`e_1` at the others, and let the earlier layers write at the token `t` only. Then only the row
`r = s (1 - s) θ_i u_t + s Γ_i` moves, and `(DN(ā_k u)[r])_t B_k = 0`. -/
private theorem sees_row_mk (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n) (h : PsiZero_mk F ε εg f η η' wd Z)
    (k : Fin L) (u : Matrix T d ℝ) {a b : Fin L → T → Fin n → ℝ} (w : ∀ k t', (F k).Y t')
    {i : Fin n} {s : ℝ} (ha : a k = readAt_mk t ⟨0, hn⟩ i s)
    (hb : ∀ j : Fin L, (j : ℕ) < k → ∀ t', t' ≠ t → b j t' = 0)
    (hg : (F k).g ((Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t' => if t' = t then s else 1) u)) ≠ 0) :
    dN_mk (ε k.castSucc) (scaleRows (fun t' => if t' = t then s else 1) u) (rowEmb_mk t
      ((s * (1 - s) * FirstOrder.gateDir (εg k) u
          ((dat_mk F ε εg f η η' u a b w).delta k.castSucc) (Z k).1.1 (Z k).1.2.1 t i) • u t
        + s • (dat_mk F ε εg f η η' u a b w).gamma εg u Z k.castSucc i t)) t ᵥ* (F k).B = 0 := by
  have hs : (fun t' => ∑ i, a k t' i) = fun t' => if t' = t then s else 1 := funext fun t' => by
    rw [ha, sum_readAt_mk]
  have h1 := sees_mk hε hn h k u a b w (by rw [hs]; exact hg) fun t' ht' => by
    -- the other rows do not move
    have e : (dat_mk F ε εg f η η' u a b w).a k t' = Pi.single ⟨0, hn⟩ 1 := by
      show a k t' = _
      rw [ha]
      exact ite_eq_right ht'
    rw [inputDir_row_single_mk _ k t' e, gamma_row_zero_mk _ k.castSucc fun j hj =>
      hb j (by rw [Fin.val_castSucc] at hj; omega) t' ht', sub_self, mul_zero, zero_mul, zero_smul,
      smul_zero, add_zero]
  have e : (dat_mk F ε εg f η η' u a b w).a k t = Pi.single i s := by
    show a k t = _
    rw [ha]
    exact ite_eq_left rfl
  rw [hs] at h1
  rw [← h1]
  refine congrArg (· ᵥ* (F k).B) (dN_row_mk (hε k.castSucc) rfl ?_)
  rw [rowEmb_self_mk, inputDir_row_single_mk _ k t e]

/-- **The read gates of the layer `k`:** at `a_k = 2 e_i` at the token `t`, the row that moves is
`-2 θ_i u_t`, and `DN(2 u_t)[u_t]` is a multiple of `u_t` that is not zero. So `θ_i u_t B_k = 0`. -/
private theorem read_gate_mk (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n) (h : PsiZero_mk F ε εg f η η' wd Z)
    (k : Fin L) (u : Matrix T d ℝ) {a b : Fin L → T → Fin n → ℝ} (w : ∀ k t', (F k).Y t')
    {i : Fin n} (ha : a k = readAt_mk t ⟨0, hn⟩ i 2)
    (hb : ∀ j : Fin L, (j : ℕ) < k → ∀ t', t' ≠ t → b j t' = 0)
    (hb' : ∀ j : Fin L, (j : ℕ) + 1 < k → b j t = 0)
    (hg : (F k).g ((Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t' => if t' = t then 2 else 1) u)) ≠ 0) :
    FirstOrder.gateDir (εg k) u ((dat_mk F ε εg f η η' u a b w).delta k.castSucc) (Z k).1.1
      (Z k).1.2.1 t i • (u t ᵥ* (F k).B) = 0 := by
  have h1 := sees_row_mk hε hn h k u w ha hb hg
  rw [gamma_row_zero_mk _ k.castSucc (by rw [Fin.val_castSucc]; exact hb'), smul_zero,
    add_zero] at h1
  have h2 : scaleRows (fun t' => if t' = t then (2 : ℝ) else 1) u t = (2 : ℝ) • u t := by
    show (if t = t then (2 : ℝ) else 1) • u t = _
    rw [ite_eq_left rfl]
  obtain ⟨r, hr, h3⟩ := exists_dN_two_mk (hε k.castSucc) h2 (rowEmb_self_mk t _)
  rw [h3, Matrix.smul_vecMul, mul_smul, mul_smul] at h1
  have h4 := (smul_eq_zero.1 h1).resolve_left hr
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

/-- **The read gates, the block sum and the bias:** at `b_j = 0` for `j < k`. -/
private theorem readSum_mk (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (h : PsiZero_mk F ε εg f η η' wd Z) (k : Fin L) (i : Fin n) :
    (∀ j, blockSum (Z k).1.1 j i = 0) ∧ (Z k).1.2.1 i = 0 := by
  refine coeff_zero_mk (hεg k) _ _ t i ?_
  refine read_zero_mk (F k) (hε k.castSucc) (α := fun t' => if t' = t then 2 else 1) (fun t' => ?_)
    (analytic_gate_mk (hεg k) _ _ t i) fun u hu => ?_
  · split_ifs
    · exact two_ne_zero
    · exact one_ne_zero
  have h1 := read_gate_mk hε hn h k u (a := fun _ => readAt_mk t ⟨0, hn⟩ i 2) (b := 0) 0 rfl
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) hu
  rwa [gateDir_zero_mk (delta_row_zero_mk _ k.castSucc fun _ _ => rfl)] at h1

/-- **The read gates, the block differences:** let only the layer `m = k - 1` write, at the token
`t` to the stream `i'`. -/
private theorem readDiff_mk (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (h : PsiZero_mk F ε εg f η η' wd Z) {k m : Fin L} (hmk : (m : ℕ) + 1 = k) :
    blockDiff (Z k).1.1 = 0 := by
  have hne : m ≠ k := fun e => by rw [e] at hmk; omega
  ext ⟨i', j⟩ i
  refine colMap_zero_mk (fun r => ?_) j
  refine reach_ker_all_mk (F m) (hε m.castSucc) (colMap_mk (blockDiff (Z k).1.1) i' i)
    (fun u y => ?_) r
  -- `c(u) = o_m(N(u); y)_t ψ̇^pre_(i'),i` is analytic, and `c(u) u_t B_k = 0`
  refine read_zero_mk (F k) (hε k.castSucc) (α := fun t' => if t' = t then 2 else 1) (fun t' => ?_)
    (c := fun u => colMap_mk (blockDiff (Z k).1.1) i' i
      ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
    (analyticOnNhd_linear_mk _ (analytic_out_state_mk (F m) (hε m.castSucc) y)) (fun u hu => ?_) u
  · split_ifs
    · exact two_ne_zero
    · exact one_ne_zero
  let a : Fin L → T → Fin n → ℝ := fun j =>
    if j = k then readAt_mk t ⟨0, hn⟩ i 2 else fun _ => Pi.single ⟨0, hn⟩ 1
  let b : Fin L → T → Fin n → ℝ := Function.update 0 m (Pi.single t (Pi.single i' 1))
  have hb : ∀ j : Fin L, j ≠ m → b j = 0 := fun j hj => Function.update_of_ne hj _ _
  have hbm : b m = Pi.single t (Pi.single i' 1) := Function.update_self _ _ _
  let w : ∀ k t', (F k).Y t' := Function.update 0 m y
  have h1 := read_gate_mk hε hn h k u (a := a) (b := b) w (ite_eq_left rfl) (fun j hj t' ht' => ?_)
    (fun j hj => congrFun (hb j fun e => by rw [e] at hj; omega) t) hu
  · have ham : a m = fun _ => Pi.single ⟨0, hn⟩ 1 := ite_eq_right hne
    have h3 : (dat_mk F ε εg f η η' u a b w).o m
        = (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) := by
      show (F m).o (layerInput (.rms (ε m.castSucc)) (a m) u, w m) = _
      have e : w m = y := Function.update_self _ _ _
      rw [e, ham]
      exact congrArg (fun v => (F m).o ((Normalization.rms (ε m.castSucc)).map v, y))
        (scaleRows_one_mk (α := fun _ => ∑ i, (Pi.single ⟨0, hn⟩ 1 : Fin n → ℝ) i)
          (fun _ => sum_single_mk _ _) u)
    have h4 : ∀ l, (dat_mk F ε εg f η η' u a b w).delta k.castSucc l t
        = (Pi.single i' 1 : Fin n → ℝ) l
          • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := by
      intro l
      rw [delta_row_single_mk _ hmk (fun j hj => ?_), h3]
      · have e : (dat_mk F ε εg f η η' u a b w).b m t = Pi.single i' 1 :=
          (congrFun hbm t).trans (Pi.single_eq_same (M := fun _ : T => Fin n → ℝ) t _)
        rw [e]
      · exact congrFun (hb j (Fin.ne_of_lt (Fin.lt_def.2 hj))) t
    obtain ⟨h5, h6⟩ := readSum_mk hε hεg hn h k i
    rw [gateDir_stream_mk h4 h5 h6, mul_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (inv_sqrt_pos_mk (hεg k) (u t)).ne'
  · by_cases e : j = m
    · rw [e, hbm]
      exact Pi.single_eq_of_ne (M := fun _ : T => Fin n → ℝ) ht' _
    · exact congrFun (hb j e) t'

/-! ### The mixing matrices -/

omit [Fintype T] [DecidableEq T] in
/-- Helper: the change `Ȧ_ℓ b'` of the mixing at a token where the rows of `Δ` are `b_m r`. -/
private theorem mixDir_mulVec_mk {D : FirstOrder κ n} {u : Matrix T d ℝ} {ℓ : Fin L} {t' : T}
    {b : Fin n → ℝ} {r : d → ℝ} (hΔ : ∀ m, D.delta ℓ.castSucc m t' = b m • r) (b' : Fin n → ℝ) :
    D.mixDir εg u Z ℓ t' *ᵥ b' = dS_mk (D.Ω ℓ t') b'
      (rowLogits_mk (blockSum (Z ℓ).2.2.1) (Skips.rmsNorm (εg ℓ) u t') + (Z ℓ).2.2.2.1
        + rmsFactor (εg ℓ) u t'
          • ∑ i, b i • rowLogits_mk (block_mk (blockDiff (Z ℓ).2.2.1) i) r) := by
  refine congrArg (fun X => fderiv ℝ sinkhorn (D.Ω ℓ t') X *ᵥ b') ?_
  ext i j
  rw [of_apply, gateDir_single_mk hΔ, Matrix.add_apply, Matrix.add_apply, rowLogits_apply_mk,
    Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, rowLogits_apply_mk, smul_eq_mul]
  rfl

/-- Helper: **what the layer `k` sees of the mixing in the layer `ℓ = k - 1`** when only the layer
`m = ℓ - 1` writes, at the token `t`, and the layer `k` reads the stream `i` there:
`(Ȧ_ℓ b)_i (DN(u)[o_m])_t B_k = 0`. -/
private theorem mix_eq_mk (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n) (h : PsiZero_mk F ε εg f η η' wd Z)
    {k ℓ m : Fin L} (hℓk : (ℓ : ℕ) + 1 = k) (hmℓ : (m : ℕ) + 1 = ℓ) (β : Fin n → ℝ) (i : Fin n)
    (u : Matrix T d ℝ) (y : ∀ t', (F m).Y t')
    (hg : (F k).g ((Normalization.rms (ε k.castSucc)).map u) ≠ 0) :
    dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) β
      (rowLogits_mk (blockSum (Z ℓ).2.2.1) (Skips.rmsNorm (εg ℓ) u t) + (Z ℓ).2.2.2.1
        + rmsFactor (εg ℓ) u t • ∑ i, β i • rowLogits_mk (block_mk (blockDiff (Z ℓ).2.2.1) i)
          ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) i
      • (dN_mk (ε k.castSucc) u (rowEmb_mk t
        ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) t ᵥ* (F k).B)
        = 0 := by
  have hne : m ≠ k := fun e => by rw [e] at hmℓ; omega
  let a : Fin L → T → Fin n → ℝ := fun j =>
    if j = k then readAt_mk t ⟨0, hn⟩ i 1 else fun _ => Pi.single ⟨0, hn⟩ 1
  let b : Fin L → T → Fin n → ℝ := Function.update 0 m (Pi.single t β)
  have hb : ∀ j : Fin L, j ≠ m → b j = 0 := fun j hj => Function.update_of_ne hj _ _
  have hbm : b m = Pi.single t β := Function.update_self _ _ _
  let w : ∀ k t', (F k).Y t' := Function.update 0 m y
  have hs : scaleRows (fun t' => if t' = t then (1 : ℝ) else 1) u = u :=
    scaleRows_one_mk (fun _ => ite_self _) u
  have h1 := sees_row_mk hε hn h k u (a := a) (b := b) w (ite_eq_left rfl) (fun j hj t' ht' => ?_)
    (by rw [hs]; exact hg)
  · have ham : a m = fun _ => Pi.single ⟨0, hn⟩ 1 := ite_eq_right hne
    have h3 : (dat_mk F ε εg f η η' u a b w).o m
        = (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) := by
      show (F m).o (layerInput (.rms (ε m.castSucc)) (a m) u, w m) = _
      have e : w m = y := Function.update_self _ _ _
      rw [e, ham]
      exact congrArg (fun v => (F m).o ((Normalization.rms (ε m.castSucc)).map v, y))
        (scaleRows_one_mk (α := fun _ => ∑ i, (Pi.single ⟨0, hn⟩ 1 : Fin n → ℝ) i)
          (fun _ => sum_single_mk _ _) u)
    have h4 : (dat_mk F ε εg f η η' u a b w).b m t = β :=
      (congrFun hbm t).trans (Pi.single_eq_same (M := fun _ : T => Fin n → ℝ) t _)
    have h5 : ∀ j : Fin L, (j : ℕ) < m → (dat_mk F ε εg f η η' u a b w).b j t = 0 := fun j hj =>
      congrFun (hb j (Fin.ne_of_lt (Fin.lt_def.2 hj))) t
    have h6 : ∀ l, (dat_mk F ε εg f η η' u a b w).delta ℓ.castSucc l t
        = β l • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := fun l => by
      rw [delta_row_single_mk _ hmℓ h5, h3, h4]
    rw [gamma_row_single_mk _ hℓk hmℓ h5, h3, h4, mixDir_mulVec_mk h6, hs, sub_self, mul_zero,
      zero_mul, zero_smul, zero_add, one_smul, map_smul, map_smul] at h1
    rw [← Matrix.smul_vecMul]
    exact h1
  · by_cases e : j = m
    · rw [e, hbm]
      exact Pi.single_eq_of_ne (M := fun _ : T => Fin n → ℝ) ht' _
    · exact congrFun (hb j e) t'

/-- Helper: the change of the mixing matrix is linear in the column `b`. -/
private theorem dS_smul_mk (Ω : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (b : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : dS_mk Ω (c • b) X = c • dS_mk Ω b X :=
  Matrix.mulVec_smul (fderiv ℝ sinkhorn Ω X) c b

/-- Helper: **the powers of the size of `b`:** the parts of `mix_eq_mk` that are linear and
quadratic in the write gates `b` vanish. -/
private theorem mix_parts_mk (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (h : PsiZero_mk F ε εg f η η' wd Z) {k ℓ m : Fin L} (hℓk : (ℓ : ℕ) + 1 = k)
    (hmℓ : (m : ℕ) + 1 = ℓ) (β : Fin n → ℝ) (i : Fin n)
    (u : Matrix T d ℝ) (y : ∀ t', (F m).Y t')
    (hg : (F k).g ((Normalization.rms (ε k.castSucc)).map u) ≠ 0) :
    dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) β
        (rowLogits_mk (blockSum (Z ℓ).2.2.1) (Skips.rmsNorm (εg ℓ) u t) + (Z ℓ).2.2.2.1) i
      • (dN_mk (ε k.castSucc) u (rowEmb_mk t
        ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) t ᵥ* (F k).B) = 0
    ∧ dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) β
        (∑ i, β i • rowLogits_mk (block_mk (blockDiff (Z ℓ).2.2.1) i)
          ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) i
      • (dN_mk (ε k.castSucc) u (rowEmb_mk t
        ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) t ᵥ* (F k).B)
        = 0 := by
  have h1 := mix_eq_mk hε hn h hℓk hmℓ β i u y hg
  have h2 := mix_eq_mk hε hn h hℓk hmℓ ((2 : ℝ) • β) i u y hg
  have hc : rmsFactor (εg ℓ) u t ≠ 0 := (inv_sqrt_pos_mk (hεg ℓ) (u t)).ne'
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, dS_smul_mk, map_add, map_smul,
    Pi.add_apply] at h1 h2
  generalize dN_mk (ε k.castSucc) u (rowEmb_mk t
      ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) t ᵥ* (F k).B
    = R at h1 h2 ⊢
  rw [map_add, Pi.add_apply]
  generalize dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) β
    (rowLogits_mk (blockSum (Z ℓ).2.2.1) (Skips.rmsNorm (εg ℓ) u t)) i = p₁ at h1 h2 ⊢
  generalize dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) β (Z ℓ).2.2.2.1 i = p₂ at h1 h2 ⊢
  generalize dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) β
    (∑ i, β i • rowLogits_mk (block_mk (blockDiff (Z ℓ).2.2.1) i)
      ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) i = p₃ at h1 h2 ⊢
  simp only [smul_eq_mul] at h1 h2
  constructor
  · funext j
    have e1 := congrFun h1 j
    have e2 := congrFun h2 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
    linear_combination 2 * e1 - (1 / 2) * e2
  · funext j
    have e1 := congrFun h1 j
    have e2 := congrFun h2 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
    refine (mul_eq_zero.1 (?_ : rmsFactor (εg ℓ) u t * (p₃ * R j) = 0)).resolve_left hc
    linear_combination (1 / 2) * e2 - e1

/-- **The mixing in the layer `ℓ`** with `1 ≤ ℓ` and `ℓ + 1 < L`: `φ̇^res = 0` and `β̇^res = 0`. -/
private theorem mixing_mk (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n) (hf : f ≠ 0)
    (hη : ∑ r, η r = 0) (hη' : ∑ m, η' m = 0)
    (h3 : 3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η')
    (h : PsiZero_mk F ε εg f η η' wd Z) {k ℓ m : Fin L} (hℓk : (ℓ : ℕ) + 1 = k)
    (hmℓ : (m : ℕ) + 1 = ℓ) (hφ : ∀ p, logitRow (Z ℓ).2.2.1 p ∈ centered_mk n)
    (hβ : (Z ℓ).2.2.2.1 ∈ centered_mk n) : (Z ℓ).2.2.1 = 0 ∧ (Z ℓ).2.2.2.1 = 0 := by
  -- the part that is quadratic in the write gates
  have h1 : ∀ (b : Fin n → ℝ) u y, dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) b
      (∑ i, b i • rowLogits_mk (block_mk (blockDiff (Z ℓ).2.2.1) i)
        ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)) = 0 := by
    intro b u y
    funext i
    refine mix_zero_mk (F m) (hε m.castSucc) (hε k.castSucc) (F k)
      (c := fun x => dS_mk (mixLogits (εg ℓ) (resPoint f η η') x.1 t) b
        (∑ i, b i • rowLogits_mk (block_mk (blockDiff (Z ℓ).2.2.1) i)
          ((F m).o ((Normalization.rms (ε m.castSucc)).map x.1, x.2) t)) i) ?_
      (fun u y hg => (mix_parts_mk hε hεg hn h hℓk hmℓ b i u y hg).2) (u, y)
    refine analyticOnNhd_linear_mk (LinearMap.proj (φ := fun _ : Fin n => ℝ) i)
      (analytic_dS_mk (hεg ℓ) t analyticOnNhd_fst ?_ b)
    exact Finset.analyticOnNhd_fun_sum _ fun j _ x hx =>
      (analyticOnNhd_linear_mk _ (analytic_out_mk (F m) (hε m.castSucc)) x hx).fun_const_smul
  -- the part that is linear in the write gates
  have h2 : ∀ (b : Fin n → ℝ) (u : Matrix T d ℝ), dS_mk (mixLogits (εg ℓ) (resPoint f η η') u t) b
      (rowLogits_mk (blockSum (Z ℓ).2.2.1) (Skips.rmsNorm (εg ℓ) u t) + (Z ℓ).2.2.2.1) = 0 := by
    intro b u
    funext i
    refine mix_zero_mk (F m) (hε m.castSucc) (hε k.castSucc) (F k)
      (c := fun x => dS_mk (mixLogits (εg ℓ) (resPoint f η η') x.1 t) b
        (rowLogits_mk (blockSum (Z ℓ).2.2.1) (Skips.rmsNorm (εg ℓ) x.1 t) + (Z ℓ).2.2.2.1) i) ?_
      (fun u y hg => (mix_parts_mk hε hεg hn h hℓk hmℓ b i u y hg).1) (u, 0)
    refine analyticOnNhd_linear_mk (LinearMap.proj (φ := fun _ : Fin n => ℝ) i)
      (analytic_dS_mk (hεg ℓ) t analyticOnNhd_fst ?_ b)
    have h4 : AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (∀ t', (F m).Y t') =>
        (Normalization.rms (εg ℓ)).map x.1) Set.univ := fun x _ =>
      (analytic_N_mk (hεg ℓ) x.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl
    exact fun x hx => (analyticOnNhd_linear_mk
      (rowLogits_mk (blockSum (Z ℓ).2.2.1) ∘ₗ rowOf_mk t) h4 x hx).fun_add analyticAt_const
  obtain ⟨h4, h5⟩ := resSum_zero_mk (hεg ℓ) t (centered_blockSum_mk hφ) hβ h2
  exact ⟨eq_zero_of_blocks_mk h4
    (resDiff_zero_mk (F m) (hε m.castSucc) (hεg ℓ) hf hη hη' h3 (centered_blockDiff_mk hφ) h1), h5⟩

end FreeLayers

/-- **The solutions of `Ψ = 0` at free numbers,** with RMSNorms that have a constant
`ε ℓ` for every hidden state and `εg ℓ` for the gates of every layer: a direction `(ẇ, ζ)`, with `ζ`
among the directions of the connection parameters that are left, for which `Ψ` vanishes at all
states and all free numbers, has `ζ = 0`, and `𝓛̇_k(v; w) = 0` for every layer and all `v` and
`w`. -/
theorem eq_zero_of_psi_freeData (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) (hn : 1 ≤ n)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {f : d → ℝ} (hf : f ≠ 0) {η η' : Fin n → ℝ}
    (hη : ∑ r, η r = 0) (hη' : ∑ m, η' m = 0)
    (h3 : 3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η')
    (wd : LayerWts κ) (ζ : ∀ ℓ : Fin L, layerGateDirs n d ℓ)
    (h : ∀ u y, (freeData F (.rms ε) εg (fun _ => resPoint f η η') 1 u y).psi (.rms ε) εg u
      (gateIncl κ n (wd, ζ)) = 0) :
    ζ = 0 ∧ ∀ k v (y : ∀ t', (F k).Y t'), ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (wd k) = 0 := by
  have : Nonempty d := by
    by_contra hd
    exact hf (funext fun j => absurd ⟨j⟩ hd)
  have hZ : PsiZero_mk F ε εg f η η' wd fun ℓ => (ζ ℓ : GateIn n d) := fun u a b w =>
    h u fun k => ((a k, b k), w k)
  refine ⟨funext fun ℓ => Subtype.ext ?_, fun k v y => weights_mk hε hn hZ k v y⟩
  obtain ⟨⟨hs1, hs2, hs3⟩, h0, hends, hφ, hβ⟩ := (ζ ℓ).2
  -- the block differences of the gates: by `layerGateDirs` in the first layer
  have hd : blockDiff (ζ ℓ : GateIn n d).1.1 = 0 ∧ blockDiff (ζ ℓ : GateIn n d).2.1.1 = 0 := by
    by_cases hℓ : (ℓ : ℕ) = 0
    · exact h0 hℓ
    · have hmℓ : ((⟨ℓ - 1, by omega⟩ : Fin L) : ℕ) + 1 = ℓ := by
        show (ℓ : ℕ) - 1 + 1 = ℓ
        omega
      exact ⟨readDiff_mk hε hεg hn hZ hmℓ, writeDiff_mk hε hεg hn hZ hmℓ⟩
  -- the mixing matrices: by `layerGateDirs` in the first and in the last layer
  have hr : (ζ ℓ : GateIn n d).2.2.1 = 0 ∧ (ζ ℓ : GateIn n d).2.2.2.1 = 0 := by
    by_cases hℓ : (ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L
    · exact hends hℓ
    · have hℓL := ℓ.2
      have hmℓ : ((⟨ℓ - 1, by omega⟩ : Fin L) : ℕ) + 1 = ℓ := by
        show (ℓ : ℕ) - 1 + 1 = ℓ
        omega
      exact mixing_mk hε hεg hn hf hη hη' h3 hZ (k := ⟨ℓ + 1, by omega⟩) rfl hmℓ hφ hβ
  have hpre : (ζ ℓ : GateIn n d).1.1 = 0 := eq_zero_of_blocks_mk
    (by ext j i; exact (readSum_mk hε hεg hn hZ ℓ i).1 j) hd.1
  have hpost : (ζ ℓ : GateIn n d).2.1.1 = 0 := eq_zero_of_blocks_mk
    (by ext j i; exact (writeSum_mk hε hεg hn hZ ℓ i).1 j) hd.2
  exact Prod.ext
    (Prod.ext hpre (Prod.ext (funext fun i => (readSum_mk hε hεg hn hZ ℓ i).2) hs1))
    (Prod.ext (Prod.ext hpost (Prod.ext (funext fun i => (writeSum_mk hε hεg hn hZ ℓ i).2) hs2))
      (Prod.ext hr.1 (Prod.ext hr.2 hs3)))

end HyperLatent
