import HyperLatent.Layers.FreeNumbers
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Free variables (Lemma 6), for almost all weights

Paper, Appendix B.2. "Let `u` have the rows `u_1, …, u_T ∈ ℝ^{1 × d}`, and let a layer read the rows
`v(u_t)`, where `v(u_t)` is a positive multiple of `u_t`, analytic in `u_t`, and `Dv(0)` is
invertible." The groups of numbers are (a) the attention weights of all heads of an attention or MLA
layer, (b) the numbers of all hidden units of an MLP layer, and (c) "the sigmoids `σ(N(u_t) f + β)`
for finitely many columns `f` and numbers `β`, and all `t`."

**Lemma 6** (Free variables): "Let `w_λ(u)` be the numbers of one of the groups at the scale `λ`.
Let `𝓣_λ(u, w)` be linear maps on a space of finite dimension that are polynomial in `λ` and `1/λ`,
with coefficients that are analytic in `u`, in `w` and in further variables, on which `w_λ(u)` does
not depend. In (b) and (c), let there be a row `u°` with `u° g_j > 0`, or `u° f > 0`, for all
columns. For almost all such weights and for arbitrarily large rational numbers `λ`, the common
kernel of the maps `𝓣_λ(u, w_λ(u))`, for all `u` and all further variables, has at most the
dimension of the common kernel of all maps `𝓣_1(u, w)`, where `u`, `w` and the further variables are
independent."

* `RowMap`: the maps `v`.
* `LayerKind.ae_free_variables`: Lemma 6 for the groups (a) and (b) of one layer.
* `ae_free_sigmoids`: Lemma 6 for the group (c).

The numbers of a layer, their free values and the scale are defined in
`HyperLatent/Layers/FreeNumbers.lean`. In the proofs of Theorems 2, 4 and 5 the lemma has the form
`FreeOn.exists_finrank_le` and `exists_scales` (`HyperLatent/General/Free.lean`).
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

/-- **The maps `v` from a row `u_t` to the row that a layer reads:** `v(u)` is a positive multiple
of `u`, analytic in `u`, and the derivative `Dv(0)` is invertible. -/
structure RowMap (f : (d → ℝ) → d → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ f Set.univ
  pos : ∀ u, ∃ c : ℝ, 0 < c ∧ f u = c • u
  injective : Function.Injective (fderiv ℝ f 0)

omit [DecidableEq d] in
/-- The identity is such a map: networks without normalization. -/
theorem rowMap_id : RowMap (fun u : d → ℝ => u) := by
  refine ⟨analyticOnNhd_id, fun u => ⟨1, one_pos, (one_smul ℝ u).symm⟩, ?_⟩
  rw [fderiv_fun_id]
  exact Function.injective_id

omit [DecidableEq d] in
/-- RMSNorm is such a map, for `ε > 0`: `N(u) = u / √(‖u‖²/d + ε)`. -/
theorem rowMap_rmsRow {ε : ℝ} (hε : 0 < ε) : RowMap (Skips.rmsRow ε : (d → ℝ) → d → ℝ) := by
  -- the number under the root is positive
  have hpos : ∀ u : d → ℝ, 0 < (u ⬝ᵥ u) / (Fintype.card d : ℝ) + ε := fun u =>
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
      (Nat.cast_nonneg _)) hε
  refine ⟨?_, fun u => ⟨_, inv_pos.2 (Real.sqrt_pos.2 (hpos u)), rfl⟩, ?_⟩
  · -- `N` on a matrix with one row
    let l : (d → ℝ) →L[ℝ] (Unit → d → ℝ) :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
    let l' : (Unit → d → ℝ) →L[ℝ] (d → ℝ) := ContinuousLinearMap.proj ()
    intro u _
    have h1 : AnalyticAt ℝ (fun h : Unit → d → ℝ => (Skips.rmsNorm ε h : Unit → d → ℝ)) (l u) :=
      Skips.analyticOnNhd_rmsNorm (T := Unit) hε _ trivial
    exact (l'.analyticAt _).comp_of_eq (h1.comp_of_eq (l.analyticAt u) rfl) rfl
  · -- the derivative at `0` is the factor `1 / √ε` at `0`
    let g : (d → ℝ) → ℝ := fun u => (Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ) + ε))⁻¹
    have hq : DifferentiableAt ℝ (fun u : d → ℝ => (u ⬝ᵥ u) / (Fintype.card d : ℝ) + ε) 0 := by
      simp only [dotProduct]
      fun_prop
    have hg : DifferentiableAt ℝ g 0 :=
      (hq.sqrt (hpos 0).ne').fun_inv (Real.sqrt_pos.2 (hpos 0)).ne'
    have h1 : HasFDerivAt (Skips.rmsRow ε : (d → ℝ) → d → ℝ)
        (g 0 • ContinuousLinearMap.id ℝ (d → ℝ) + (fderiv ℝ g 0).smulRight (0 : d → ℝ)) 0 :=
      hg.hasFDerivAt.smul (hasFDerivAt_id (0 : d → ℝ))
    rw [h1.fderiv]
    intro p p' h
    have h2 : g 0 • p + fderiv ℝ g 0 p • (0 : d → ℝ) = g 0 • p' + fderiv ℝ g 0 p' • (0 : d → ℝ) := h
    rw [smul_zero, smul_zero, add_zero, add_zero] at h2
    exact smul_right_injective _ (inv_pos.2 (Real.sqrt_pos.2 (hpos 0))).ne' h2

section Helpers

open Filter Topology

/-! ### The states that the layers read -/

section Rows

variable {f : (d → ℝ) → d → ℝ}

/-- Helper: the determinant of the derivative `Df(u)`. -/
private noncomputable def jac_fv (f : (d → ℝ) → d → ℝ) (u : d → ℝ) : ℝ :=
  (LinearMap.toMatrix' (fderiv ℝ f u).toLinearMap).det

/-- Helper: `det Df(u)` is not zero if and only if `Df(u)` is injective. -/
private theorem jac_ne_zero_iff_fv (u : d → ℝ) :
    jac_fv f u ≠ 0 ↔ Function.Injective (fderiv ℝ f u) := by
  rw [jac_fv, LinearMap.det_toMatrix', ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot]
  exact LinearMap.ker_eq_bot

/-- Helper: `det Df(u)` is analytic in `u`. -/
private theorem analyticOnNhd_jac_fv (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (jac_fv f) Set.univ := by
  have h1 : ∀ i j, AnalyticOnNhd ℝ (fun u => fderiv ℝ f u (Pi.single j 1) i) Set.univ := by
    intro i j u _
    have h2 := ((ContinuousLinearMap.apply ℝ (d → ℝ) (Pi.single j (1 : ℝ) : d → ℝ)).analyticAt
      _).comp_of_eq (hf.fderiv u trivial) rfl
    exact analyticAt_pi_iff.1 h2 i
  have h3 : jac_fv f = fun u => ∑ π : Equiv.Perm d, ((Equiv.Perm.sign π : ℤ) : ℝ)
      * ∏ i, fderiv ℝ f u (Pi.single i 1) (π i) := by
    funext u
    rw [jac_fv, Matrix.det_apply']
    simp only [LinearMap.toMatrix'_apply]
    rfl
  rw [h3]
  exact Finset.analyticOnNhd_fun_sum _ fun π _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ => h1 _ _)

/-- Helper: **`Df(u)` is invertible for some `u` in every nonempty open set of rows:** its
determinant is analytic and not zero at `0`. -/
private theorem exists_jac_ne_zero_fv (hf : RowMap f) {O : Set (d → ℝ)} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ u ∈ O, jac_fv f u ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨u₀, hu₀⟩ := hne
  have h1 := (analyticOnNhd_jac_fv hf.analytic).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ u₀) (Filter.eventually_of_mem (hO.mem_nhds hu₀) hall)
  exact (jac_ne_zero_iff_fv 0).2 hf.injective (h1 (Set.mem_univ 0))

/-- Helper (inverse function theorem): `f` has an analytic local inverse at a row `u` at which
`Df(u)` is invertible. -/
private theorem exists_inverse_row_fv (hf : AnalyticOnNhd ℝ f Set.univ) {u : d → ℝ}
    (hu : jac_fv f u ≠ 0) : ∃ g : (d → ℝ) → d → ℝ, AnalyticAt ℝ g (f u) ∧ g (f u) = u ∧
      ∀ᶠ v in 𝓝 (f u), f (g v) = v := by
  let e : (d → ℝ) ≃L[ℝ] (d → ℝ) := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f u).toLinearMap
    ((jac_ne_zero_iff_fv u).1 hu)).toContinuousLinearEquiv
  have he : fderiv ℝ f u = e := ContinuousLinearMap.ext fun v => rfl
  have h1 : HasStrictFDerivAt f (e : (d → ℝ) →L[ℝ] d → ℝ) u := by
    rw [← he]
    exact (hf u trivial).hasStrictFDerivAt
  let F := h1.toOpenPartialHomeomorph f
  have hs : u ∈ F.source := h1.mem_toOpenPartialHomeomorph_source
  exact ⟨F.symm, F.analyticAt_symm' hs (hf u trivial) he, F.left_inv hs,
    F.eventually_right_inverse (F.map_source hs)⟩

/-- Helper: the state with the rows `f(u_r)`. -/
private def rows_fv (f : (d → ℝ) → d → ℝ) (u : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun r => f (u r)

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: the state that a layer reads is analytic in `u`. -/
private theorem analyticOnNhd_rows_fv (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (rows_fv f : Matrix T d ℝ → Matrix T d ℝ) Set.univ := by
  intro u _
  exact AnalyticAt.pi fun r => (hf (u r) trivial).comp_of_eq
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).analyticAt u) rfl

omit [DecidableEq T] in
/-- Helper: **the numbers of a layer are free in `(u, z)`,** where `u` is the hidden state, all
`Df(u_r)` are invertible, and `z` are the further variables. -/
private theorem freeOn_rows_fv {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (hf : AnalyticOnNhd ℝ f Set.univ)
    {N : Set (Matrix T d ℝ)} {wf : ℝ → Matrix T d ℝ → Y} (h : FreeOn N wf) :
    FreeOn {p : Matrix T d ℝ × Z | (∀ r, jac_fv f (p.1 r) ≠ 0) ∧ rows_fv f p.1 ∈ N}
      fun lam p => wf lam (rows_fv f p.1) := by
  refine h.comp (fun p => rows_fv f p.1) (fun p hp => hp.2) fun p hp => ?_
  choose g hga hg1 hg2 using fun r => exists_inverse_row_fv hf (hp.1 r)
  -- the local inverse, row by row
  refine ⟨fun v => Matrix.of fun r => g r (v r), ?_, funext fun r => hg1 r, ?_⟩
  · exact AnalyticAt.pi fun r => (hga r).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).analyticAt _) rfl
  · have h1 : ∀ᶠ v : T → d → ℝ in 𝓝 (rows_fv f p.1), ∀ r, f (g r (v r)) = v r :=
      eventually_all.2 fun r => ((continuous_apply (A := fun _ : T => d → ℝ) r).tendsto
        (rows_fv f p.1)).eventually (hg2 r)
    exact h1.mono fun v hv => funext hv

omit [DecidableEq T] in
/-- Helper: this set of pairs `(u, z)` is open. -/
private theorem isOpen_rows_fv {Z : Type*} [TopologicalSpace Z]
    (hf : AnalyticOnNhd ℝ f Set.univ) {N : Set (Matrix T d ℝ)} (hN : IsOpen N) :
    IsOpen {p : Matrix T d ℝ × Z | (∀ r, jac_fv f (p.1 r) ≠ 0) ∧ rows_fv f p.1 ∈ N} := by
  have h1 : Continuous (jac_fv f) := continuousOn_univ.1 (analyticOnNhd_jac_fv hf).continuousOn
  have h2 : Continuous (rows_fv f : Matrix T d ℝ → Matrix T d ℝ) :=
    continuousOn_univ.1 (analyticOnNhd_rows_fv hf).continuousOn
  have h3 : IsOpen {u : Matrix T d ℝ | ∀ r, jac_fv f (u r) ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun r => isOpen_ne_fun
      (h1.comp (continuous_apply (A := fun _ : T => d → ℝ) r)) continuous_const
  exact (h3.inter (hN.preimage h2)).preimage continuous_fst

end Rows

/-! ### Lemma 6 on an open set of states -/

section Engine

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper (copied from `HyperLatent/General/Free.lean`): in a finite-dimensional space, finitely
many submodules of a family have the same intersection as the whole family. -/
private theorem exists_finset_iInf_eq_fv {ι : Type*} (N : ι → Submodule ℝ V) :
    ∃ s : Finset ι, ⨅ i ∈ s, N i = ⨅ i, N i := by
  classical
  -- a finite intersection that is minimal among the finite intersections
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := WellFounded.has_min
    (wellFounded_lt (α := Submodule ℝ V)) (Set.range fun s : Finset ι => ⨅ i ∈ s, N i)
    ⟨_, ∅, rfl⟩
  refine ⟨s, le_antisymm (le_iInf fun i => ?_) (le_iInf₂ fun i _ => iInf_le N i)⟩
  have h1 : (⨅ j ∈ insert i s, N j) ≤ ⨅ j ∈ s, N j :=
    le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_insert_of_mem hj)
  have h2 : (⨅ j ∈ insert i s, N j) = ⨅ j ∈ s, N j := by
    by_contra hne
    exact hs _ ⟨insert i s, rfl⟩ (lt_of_le_of_ne h1 hne)
  exact h2.ge.trans (iInf₂_le i (Finset.mem_insert_self i s))

/-- Helper (copied from `HyperLatent/General/Free.lean`): a subspace that meets a complement of `K`
only in `0` has at most the dimension of `K`. -/
private theorem finrank_le_of_disjoint_compl_fv {K C N : Submodule ℝ V} (hC : IsCompl K C)
    (hN : N ⊓ C = ⊥) : Module.finrank ℝ N ≤ Module.finrank ℝ K := by
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq N C
  have h3 := Submodule.finrank_le (N ⊔ C)
  rw [hN, finrank_bot] at h2
  omega

/-- Helper: **`FreeOn.exists_finrank_le` for maps into any normed space `E`:** finitely many
continuous linear functions on `E` give the same common kernel for independent numbers. -/
private theorem exists_finrank_le_fv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Set X} (hB : IsOpen B) {wf : ℝ → X → Y}
    (hfree : FreeOn B wf) (S : Finset ℤ) (Φ : ℤ → X × Y → V →L[ℝ] E)
    (hΦ : ∀ a ∈ S, AnalyticOnNhd ℝ (Φ a) (B ×ˢ Set.univ)) :
    ∃ᶠ lam : ℝ in atTop, Module.finrank ℝ
      (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)).toLinearMap :
        Submodule ℝ V)
      ≤ Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)),
        LinearMap.ker (∑ a ∈ S, Φ a p).toLinearMap : Submodule ℝ V) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq_fv
    fun i : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)) × (E →L[ℝ] ℝ) =>
      LinearMap.ker (i.2 ∘L ∑ a ∈ S, Φ a i.1).toLinearMap
  -- the map `Λ : E → ℝ^s` of these functions
  let Λ : E →L[ℝ] (s → ℝ) := ContinuousLinearMap.pi fun i => i.1.2
  have hΛ : ∀ (c : ℤ → ℝ) (q : X × Y) (v : V), (∑ a ∈ S, c a • (Λ ∘L Φ a q)) v
      = Λ ((∑ a ∈ S, c a • Φ a q) v) := fun c q v => by
    simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul,
      ContinuousLinearMap.comp_apply]
  have h1 := hfree.exists_finrank_le hB S (fun a p => Λ ∘L Φ a p) (fun a ha p hp =>
    ((ContinuousLinearMap.compL ℝ V E (s → ℝ) Λ).analyticAt _).comp_of_eq (hΦ a ha p hp) rfl) _
    le_rfl
  refine h1.mono fun lam hl => (Submodule.finrank_mono ?_).trans
    (hl.trans (Submodule.finrank_mono ?_))
  · refine le_iInf fun h => (iInf_le _ h).trans fun v hv => ?_
    have h2 : (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)) v = 0 := hv
    show (∑ a ∈ S, lam ^ a • (Λ ∘L Φ a (h, wf lam h))) v = 0
    rw [hΛ, h2, map_zero]
  · intro v hv
    -- all functions vanish at the values, so the values are `0`
    have h2 : v ∈ ⨅ i : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)) × (E →L[ℝ] ℝ),
        LinearMap.ker (i.2 ∘L ∑ a ∈ S, Φ a i.1).toLinearMap := by
      rw [← hs]
      refine (Submodule.mem_iInf _).2 fun i => (Submodule.mem_iInf _).2 fun hi => ?_
      have h3 : (∑ a ∈ S, Λ ∘L Φ a i.1) v = 0 := (Submodule.mem_iInf _).1 hv i.1
      have h4 := hΛ (fun _ => 1) i.1 v
      simp only [one_smul] at h4
      exact congrFun (h4.symm.trans h3) ⟨i, hi⟩
    refine (Submodule.mem_iInf _).2 fun p => ?_
    exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l =>
      (Submodule.mem_iInf _).1 h2 (p, l)

/-- Helper: **"The determinant is continuous in `λ`, so `λ` can be rational."** Finitely many of the
maps give the common kernel at one `λ`, and injective maps form an open set. -/
private theorem exists_rat_fv {ι : Type*} (M : ℝ → ι → V →L[ℝ] E)
    (hM : ∀ x v, ContinuousOn (fun lam => M lam x v) (Set.Ioi 0)) (r : ℕ)
    (h : ∃ᶠ lam : ℝ in atTop,
      Module.finrank ℝ (⨅ x, LinearMap.ker (M lam x).toLinearMap : Submodule ℝ V) ≤ r) :
    ∃ᶠ lam : ℚ in atTop,
      Module.finrank ℝ (⨅ x, LinearMap.ker (M lam x).toLinearMap : Submodule ℝ V) ≤ r := by
  classical
  refine frequently_atTop.2 fun a => ?_
  obtain ⟨lam, hlam, hr⟩ := frequently_atTop.1 h (max (a + 1) 1)
  have hpos : 0 < lam := one_pos.trans_le ((le_max_right _ _).trans hlam)
  have hgt : (a : ℝ) < lam := (lt_add_one _).trans_le ((le_max_left _ _).trans hlam)
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq_fv fun x => LinearMap.ker (M lam x).toLinearMap
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl
    (⨅ x, LinearMap.ker (M lam x).toLinearMap : Submodule ℝ V)
  -- the maps at the points of `s`, on the complement `C`
  let L : ℝ → C →L[ℝ] (s → E) := fun mu =>
    ContinuousLinearMap.pi fun x => M mu x ∘L C.subtypeL
  have hL : ContinuousAt L lam := continuousAt_clm_apply.2 fun c => continuousAt_pi.2 fun x =>
    (hM x c).continuousAt (Ioi_mem_nhds hpos)
  have hinj : Function.Injective (L lam) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have h1 : (c : V) ∈ (⨅ x, LinearMap.ker (M lam x).toLinearMap : Submodule ℝ V) := by
      rw [← hs]
      exact (Submodule.mem_iInf _).2 fun x => (Submodule.mem_iInf _).2 fun hx =>
        congrFun hc ⟨x, hx⟩
    have h2 : (c : V) ∈ (⊥ : Submodule ℝ V) := by
      rw [← hC.inf_eq_bot]; exact ⟨h1, c.2⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 h2)
  have h3 : ∀ᶠ mu in 𝓝 lam, Function.Injective (L mu) :=
    hL.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  obtain ⟨U, hU, hUo, hlamU⟩ := eventually_nhds_iff.1 (h3.and (lt_mem_nhds hgt))
  -- a rational number near `λ`
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hUo ⟨lam, hlamU⟩
  refine ⟨q, (Rat.cast_lt.1 (hU _ hq).2).le, (finrank_le_of_disjoint_compl_fv hC ?_).trans hr⟩
  refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
  have h4 : L q ⟨c, hc.2⟩ = 0 := funext fun x => (Submodule.mem_iInf _).1 hc.1 x.1
  exact congrArg Subtype.val ((injective_iff_map_eq_zero _).1 (hU _ hq).1 _ h4)

variable {f : (d → ℝ) → d → ℝ} {Y Y₀ Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [DecidableEq T] in
/-- Helper: **Lemma 6 for one group of numbers `e(w_λ(v))`** of the state `v` with the rows
`f(u_r)`. The numbers `w_λ` are free at the states of an open set `N`, one of these states has the
rows `f(u_r)` with invertible `Df(u_r)`, and the values of the analytic map `e` contain the free
values `F`. -/
private theorem exists_finrank_le_rows_fv (hf : AnalyticOnNhd ℝ f Set.univ)
    {N : Set (Matrix T d ℝ)} (hN : IsOpen N) {wf : ℝ → Matrix T d ℝ → Y₀} (hfree : FreeOn N wf)
    (hwf : ∀ v, Continuous fun lam => wf lam v) {u₁ : Matrix T d ℝ}
    (hu₁ : ∀ r, jac_fv f (u₁ r) ≠ 0) (hu₁N : rows_fv f u₁ ∈ N) {e : Y₀ → Y}
    (he : AnalyticOnNhd ℝ e Set.univ) {F : Y → Prop} (hF : ∀ w, F w → ∃ y, e y = w)
    (S : Finset ℤ) (𝒯 : ℤ → Matrix T d ℝ × Y × Z → V →L[ℝ] E)
    (h𝒯 : ∀ a ∈ S, AnalyticOnNhd ℝ (𝒯 a) Set.univ) :
    ∃ᶠ lam : ℚ in atTop,
      Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker (∑ a ∈ S, (lam : ℝ) ^ a •
          𝒯 a (p.1, e (wf lam (rows_fv f p.1)), p.2)).toLinearMap : Submodule ℝ V)
        ≤ Module.finrank ℝ (⨅ p : Matrix T d ℝ × {w : Y // F w} × Z, LinearMap.ker
          (∑ a ∈ S, 𝒯 a (p.1, (p.2.1 : Y), p.2.2)).toLinearMap : Submodule ℝ V) := by
  -- the maps as functions of `((u, z), y)`
  let j : (Matrix T d ℝ × Z) × Y₀ → Matrix T d ℝ × Y × Z := fun q => (q.1.1, e q.2, q.1.2)
  have hj : AnalyticOnNhd ℝ j Set.univ := fun q _ =>
    (analyticAt_fst.comp_of_eq analyticAt_fst rfl).prod
      (((he q.2 trivial).comp_of_eq analyticAt_snd rfl).prod
        (analyticAt_snd.comp_of_eq analyticAt_fst rfl))
  have hΦ : ∀ a ∈ S, AnalyticOnNhd ℝ (fun q => 𝒯 a (j q)) Set.univ := fun a ha q _ =>
    (h𝒯 a ha (j q) trivial).comp_of_eq (hj q trivial) rfl
  let U : Set (Matrix T d ℝ × Z) := {p | (∀ r, jac_fv f (p.1 r) ≠ 0) ∧ rows_fv f p.1 ∈ N}
  have hU : IsOpen U := isOpen_rows_fv hf hN
  have h1 := exists_finrank_le_fv hU (freeOn_rows_fv (Z := Z) hf hfree) S
    (fun a q => 𝒯 a (j q)) fun a ha => (hΦ a ha).mono (Set.subset_univ _)
  refine exists_rat_fv (fun lam (p : Matrix T d ℝ × Z) =>
    ∑ a ∈ S, lam ^ a • 𝒯 a (p.1, e (wf lam (rows_fv f p.1)), p.2)) (fun p v => ?_) _
    (h1.mono fun lam hl => (Submodule.finrank_mono ?_).trans
      (hl.trans (Submodule.finrank_mono ?_)))
  · -- the maps are continuous in `λ`
    simp only [_root_.sum_apply, _root_.smul_apply]
    refine continuousOn_finsetSum _ fun a ha => ContinuousOn.smul (fun lam hlam =>
      (continuousAt_zpow₀ _ _ (Or.inl (ne_of_gt hlam))).continuousWithinAt) ?_
    have h2 : Continuous (fun q => 𝒯 a (j q)) := continuousOn_univ.1 (hΦ a ha).continuousOn
    have h3 : Continuous fun lam => 𝒯 a (j (p, wf lam (rows_fv f p.1))) :=
      h2.comp (continuous_const.prodMk (hwf _))
    exact (h3.clm_apply continuous_const).continuousOn
  · -- the common kernel over all states lies in the one over the open set
    exact le_iInf fun p => iInf_le (fun p : Matrix T d ℝ × Z => LinearMap.ker (∑ a ∈ S,
      lam ^ a • 𝒯 a (p.1, e (wf lam (rows_fv f p.1)), p.2)).toLinearMap) p.1
  · -- the identity theorem: a vector of the common kernel over the open set is in all kernels
    intro v hv
    have h2 : AnalyticOnNhd ℝ (fun q => (∑ a ∈ S, 𝒯 a (j q)) v) Set.univ := fun q _ =>
      ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp_of_eq
        (Finset.analyticAt_fun_sum _ fun a ha => hΦ a ha q trivial) rfl
    have h3 : ∀ᶠ q in 𝓝 ((u₁, (0 : Z)), (0 : Y₀)), (∑ a ∈ S, 𝒯 a (j q)) v = 0 := by
      filter_upwards [(hU.prod isOpen_univ).mem_nhds
        (Set.mk_mem_prod (show (u₁, (0 : Z)) ∈ U from ⟨hu₁, hu₁N⟩) (Set.mem_univ (0 : Y₀)))]
        with q hq
      exact (Submodule.mem_iInf _).1 hv ⟨q, hq⟩
    refine (Submodule.mem_iInf _).2 fun p => ?_
    obtain ⟨y, hy⟩ := hF _ p.2.1.2
    have h4 := h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) h3 (Set.mem_univ ((p.1, p.2.2), y))
    have h5 : j ((p.1, p.2.2), y) = (p.1, (p.2.1 : Y), p.2.2) :=
      Prod.ext rfl (Prod.ext hy rfl)
    simp only [h5, Pi.zero_apply] at h4
    exact h4

end Engine

/-! ### Group (a): the attention weights -/

section Heads

variable {H : Type} (sees : T → T → Prop) [DecidableRel sees] (ref : T → T)

/-- Helper: the attention weights without the one of the token `ref r` for each token `r`. -/
private abbrev Red_fv (H : Type) : Type := ∀ r : T, H → {s : T // sees r s ∧ s ≠ ref r} → ℝ

/-- Helper: **all attention weights,** from these: the weights of `r` add up to `1`. -/
private def full_fv (y : Red_fv sees ref H) : H → T → T → ℝ := fun i r s =>
  if h : sees r s ∧ s ≠ ref r then y r i ⟨s, h⟩
  else if sees r s then 1 - ∑ s', y r i s' else 0

/-- Helper: the attention weights of every head are given by those without the token `ref r`. -/
private theorem full_eq_fv {w : H → T → T → ℝ} (hw : IsWeights sees w) :
    full_fv sees ref (fun r i s => w i r s) = w := by
  funext i r s
  unfold full_fv
  by_cases h : sees r s ∧ s ≠ ref r
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    by_cases hs : sees r s
    · have hsr : s = ref r := not_not.1 fun h1 => h ⟨hs, h1⟩
      rw [ite_eq_left hs, ← (hw i r).2 ⟨s, hs⟩, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
        sub_eq_iff_eq_add]
      -- the other tokens to which `r` attends
      refine congrArg (w i r s + ·) ?_
      rw [← Finset.sum_filter_of_ne (p := fun s' => sees r s') fun s' _ h1 =>
        by_contra fun h2 => h1 ((hw i r).1 s' h2)]
      refine Finset.sum_subtype _ (fun s' => ?_) (w i r)
      rw [Finset.mem_filter, Finset.mem_erase, hsr]
      exact ⟨fun h1 => ⟨h1.2, h1.1.1⟩, fun h1 => ⟨⟨h1.2, Finset.mem_univ _⟩, h1.1⟩⟩
    · rw [ite_eq_right hs, (hw i r).1 s hs]

/-- Helper: these are affine functions, so they are analytic. -/
private theorem analyticOnNhd_full_fv [Fintype H] :
    AnalyticOnNhd ℝ (full_fv sees ref : Red_fv sees ref H → H → T → T → ℝ) Set.univ := by
  intro y _
  have h1 : ∀ r i s', AnalyticAt ℝ (fun y : Red_fv sees ref H => y r i s') y := fun r i s' =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1
      (analyticAt_id (𝕜 := ℝ) (z := y)) r) i) s'
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun r => AnalyticAt.pi fun s => ?_
  unfold full_fv
  split_ifs with h h'
  · exact h1 r i ⟨s, h⟩
  · exact analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun s' _ => h1 r i s')
  · exact analyticAt_const

omit [DecidableEq T] in
/-- Helper: the denominator of the softmax is positive for a token that attends to some token. -/
private theorem den_pos_fv (Z : Matrix T T ℝ) {r s : T} (hs : sees r s) :
    0 < ∑ s', if sees r s' then Real.exp (Z r s') else 0 := by
  refine Finset.sum_pos' (fun s' _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · rw [ite_eq_left hs]
    exact Real.exp_pos _

omit [DecidableEq T] in
/-- Helper: the softmax gives attention weights. -/
private theorem isWeights_attn_fv (Z : H → Matrix T T ℝ) :
    IsWeights sees fun i => Skips.attnWeights sees (Z i) := by
  refine fun i r => ⟨fun s hs => ite_eq_right hs, fun ⟨s, hs⟩ => ?_⟩
  have h1 : ∀ s', Skips.attnWeights sees (Z i) r s'
      = (if sees r s' then Real.exp (Z i r s') else 0)
        / ∑ s'', if sees r s'' then Real.exp (Z i r s'') else 0 := fun s' => by
    simp only [Skips.attnWeights, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [zero_div]
  simp only [h1, ← Finset.sum_div]
  exact div_self (den_pos_fv sees (Z i) hs).ne'

omit [DecidableEq T] in
/-- Helper: the attention weights are continuous in the scale `λ` of the scores. -/
private theorem continuous_attn_fv (Z b : T → T → ℝ) (r s : T) : Continuous fun lam : ℝ =>
    Skips.attnWeights sees (Matrix.of fun r r' => lam * Z r r' + b r r') r s := by
  by_cases hs : sees r s
  · have h1 : ∀ s', Continuous fun lam : ℝ => Real.exp (lam * Z r s' + b r s') := fun s' => by
      fun_prop
    have h2 : Continuous fun lam : ℝ =>
        ∑ s', if sees r s' then Real.exp (lam * Z r s' + b r s') else 0 :=
      continuous_finsetSum _ fun s' _ => by
        by_cases hs' : sees r s'
        · simpa only [hs', ite_true] using h1 s'
        · simpa only [hs', ite_false] using continuous_const
    have h3 := (h1 s).div h2 fun lam =>
      (den_pos_fv sees (Matrix.of fun r r' => lam * Z r r' + b r r') hs).ne'
    simp only [Skips.attnWeights, Matrix.of_apply, hs, ite_true]
    exact h3
  · simp only [Skips.attnWeights, Matrix.of_apply, hs, ite_false]
    exact continuous_const

omit [DecidableEq T] [DecidableEq d] in
/-- Helper (from `indep_hf` in `HyperLatent/Layers/HeadForm.lean`): if no combination of the scores
vanishes for all inputs, none is constant on an open set: it is analytic, and it vanishes at
`v = 0`. -/
private theorem indep_fv [Fintype H] {sc : H → T → T → (d → ℝ) → (d → ℝ) → ℝ}
    (hsc : ∀ i r r', AnalyticOnNhd ℝ (fun p : (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2) Set.univ)
    (hodd : ∀ i r r' a b, sc i r r' a (-b) = -sc i r r' a b) (κ : H → T → T → ℤ)
    (hκ : ∃ v : Matrix T d ℝ, ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * sc i r r' (v r) (v r') ≠ 0)
    {O : Set (Matrix T d ℝ)} (hO : IsOpen O) (hne : O.Nonempty) (c : ℝ) :
    ∃ v ∈ O, ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * sc i r r' (v r) (v r') ≠ c := by
  by_contra hall
  push Not at hall
  obtain ⟨v₀, hv₀⟩ := hne
  have hrow : ∀ r : T, AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => v r) Set.univ := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).analyticOnNhd _
  have han : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
      ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * sc i r r' (v r) (v r')) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun r _ =>
      Finset.analyticOnNhd_fun_sum _ fun r' _ => analyticOnNhd_const.mul ((hsc i r r').comp
        ((hrow r).prod (hrow r')) (Set.mapsTo_univ _ _))
  -- the combination is `c` everywhere
  have heq := han.eq_of_eventuallyEq analyticOnNhd_const
    (z₀ := v₀) (Filter.eventually_of_mem (hO.mem_nhds hv₀) hall)
  have h0 : ∀ i r r', sc i r r' (0 : d → ℝ) 0 = 0 := fun i r r' => by
    have h2 := hodd i r r' 0 0
    rw [neg_zero] at h2
    exact self_eq_neg.1 h2
  have hc : (0 : ℝ) = c := by
    have h2 := congrFun heq (0 : Matrix T d ℝ)
    have h3 : ∀ r, (0 : Matrix T d ℝ) r = 0 := fun _ => rfl
    simp only [h3, h0, mul_zero, Finset.sum_const_zero] at h2
    exact h2
  obtain ⟨v, hv⟩ := hκ
  exact hv ((congrFun heq v).trans hc.symm)

variable {V E Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Helper: the dimension of a common kernel, when the numbers are written in another way. -/
private theorem finrank_congr_fv {Y : Type*} (S : Finset ℤ)
    (𝒯 : ℤ → Matrix T d ℝ × Y × Z → V →L[ℝ] E) (c : ℤ → ℝ) {num num' : Matrix T d ℝ → Y}
    (h : ∀ u, num u = num' u) :
    Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker
        (∑ a ∈ S, c a • 𝒯 a (p.1, num p.1, p.2)).toLinearMap : Submodule ℝ V)
      = Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker
        (∑ a ∈ S, c a • 𝒯 a (p.1, num' p.1, p.2)).toLinearMap : Submodule ℝ V) := by
  rw [funext h]

/-- Helper: **Lemma 6 for the attention weights of a layer of heads** with the scores `sc_i(a, b)`
and the bias `b`, if no combination of the scores with integer coefficients vanishes for all
inputs. -/
private theorem exists_finrank_le_heads_fv [Nonempty T] [Nonempty d] [Fintype H]
    {f : (d → ℝ) → d → ℝ} (hf : RowMap f) {sc : H → T → T → (d → ℝ) → (d → ℝ) → ℝ}
    (hsc : ∀ i r r', AnalyticOnNhd ℝ (fun p : (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2) Set.univ)
    (hodd : ∀ i r r' a b, sc i r r' a (-b) = -sc i r r' a b)
    (hind : ∀ κ : H → T → T → ℤ, (∀ i r, ∑ r', κ i r r' = 0) → κ ≠ 0 →
      ∃ v : Matrix T d ℝ, ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * sc i r r' (v r) (v r') ≠ 0)
    (b : H → T → T → ℝ) (S : Finset ℤ) (𝒯 : ℤ → Matrix T d ℝ × (H → T → T → ℝ) × Z → V →L[ℝ] E)
    (h𝒯 : ∀ a ∈ S, AnalyticOnNhd ℝ (𝒯 a) Set.univ) :
    ∃ᶠ lam : ℚ in atTop,
      Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker (∑ a ∈ S, (lam : ℝ) ^ a •
          𝒯 a (p.1, fun i => Skips.attnWeights sees (Matrix.of fun r r' =>
            (lam : ℝ) * sc i r r' (f (p.1 r)) (f (p.1 r')) + b i r r'), p.2)).toLinearMap :
          Submodule ℝ V)
        ≤ Module.finrank ℝ (⨅ p : Matrix T d ℝ × {w : H → T → T → ℝ // IsWeights sees w} × Z,
          LinearMap.ker (∑ a ∈ S, 𝒯 a (p.1, (p.2.1 : H → T → T → ℝ), p.2.2)).toLinearMap :
          Submodule ℝ V) := by
  classical
  -- a token to which each token attends
  have href : ∀ r, ∃ s, (∃ r', sees r r') → sees r s := fun r => by
    by_cases h : ∃ r', sees r r'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r, fun h' => absurd h' h⟩
  choose ref href using href
  have : Nontrivial (Matrix T d ℝ) := inferInstanceAs (Nontrivial (T → d → ℝ))
  have hrow : ∀ r : T, AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => v r) Set.univ := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).analyticOnNhd _
  have hfree := freeOn_softmax sees ref href
    (fun i r r' (v : Matrix T d ℝ) => sc i r r' (v r) (v r')) b (N := Set.univ)
    (fun i r r' => (hsc i r r').comp ((hrow r).prod (hrow r')) (Set.mapsTo_univ _ _))
    fun κ _ hsum hne O _ hO hO0 c => indep_fv hsc hodd κ (hind κ hsum hne) hO hO0 c
  -- the derivatives `Df(u_r)` are invertible for some rows
  obtain ⟨u₁, -, hu₁⟩ := exists_jac_ne_zero_fv hf isOpen_univ Set.univ_nonempty
  have h := exists_finrank_le_rows_fv hf.analytic isOpen_univ hfree (fun v => continuous_pi fun r =>
    continuous_pi fun i => continuous_pi fun s => continuous_attn_fv sees _ _ r s)
    (u₁ := Matrix.of fun _ => u₁) (fun _ => hu₁) (Set.mem_univ _)
    (analyticOnNhd_full_fv sees ref) (F := IsWeights sees)
    (fun w hw => ⟨_, full_eq_fv sees ref hw⟩) S 𝒯 h𝒯
  have h1 : ∀ (lam : ℝ) (v : Matrix T d ℝ), full_fv sees ref (fun r i s => Skips.attnWeights sees
      (Matrix.of fun r r' => lam * sc i r r' (v r) (v r') + b i r r') r s)
      = fun i => Skips.attnWeights sees
        (Matrix.of fun r r' => lam * sc i r r' (v r) (v r') + b i r r') := fun lam v =>
    full_eq_fv sees ref (isWeights_attn_fv sees fun i =>
      Matrix.of fun r r' => lam * sc i r r' (v r) (v r') + b i r r')
  exact h.mono fun lam hl =>
    (finrank_congr_fv S 𝒯 _ fun u => (h1 lam (rows_fv f u)).symm).le.trans hl

end Heads

/-! ### Groups (b) and (c): the numbers of the hidden units, and the gates -/

section Units

variable {hid : Type} [Fintype hid]

/-- Helper: `freeOn_of_freeFamily` also when there is only one state. -/
private theorem freeOn_of_freeFamily_fv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : Set X} {W : Set Y} {wf : ℝ → X → Y}
    (hW : IsOpen W) (hWne : W.Nonempty)
    (h : ∀ B : Set X, IsOpen B → B ⊆ N → Skips.FreeFamily B W wf) : FreeOn N wf := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · rintro m O _ hON S ψ hψ hz a ha ⟨x, y⟩ hp
    let l : (Fin m → X × Y) →L[ℝ] (Fin m → X) × (Fin m → Y) :=
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.fst ℝ X Y).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X × Y) i)).prod
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.snd ℝ X Y).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X × Y) i))
    -- the only tuple of states is `x`
    have hO : ∀ k : Fin m → X, k ∈ O := fun k => Subsingleton.elim x k ▸ hp.1
    have hN : ∀ i : Fin m, N = Set.univ := fun i =>
      Set.eq_univ_of_forall fun k => Subsingleton.elim (x i) k ▸ hON x hp.1 i
    have hψ' : ∀ b ∈ S, AnalyticOnNhd ℝ (ψ b) Set.univ := fun b hb q _ =>
      hψ b hb q ⟨hO q.1, trivial⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · -- no state: the numbers do not occur
      have h1 := (h ∅ isOpen_empty (Set.empty_subset _)).free 0 S (fun b q => ψ b (l q))
        (fun b hb q _ => (hψ' b hb (l q) trivial).comp_of_eq (l.analyticAt q) rfl)
        (fun k _ => (hz x hp.1).mono fun lam hlam => by
          refine (Finset.sum_congr rfl fun b _ => ?_).trans hlam
          exact congrArg (fun q => lam ^ b * ψ b q) (Subsingleton.elim _ _)) a ha
        (fun i => i.elim0) fun i => i.elim0
      exact (congrArg (ψ a) (Subsingleton.elim _ _)).trans h1
    · have h1 := fun (w : Fin m → Y) (hw : ∀ i, w i ∈ W) =>
        (h Set.univ isOpen_univ (hN ⟨0, hm⟩).ge).free m S (fun b q => ψ b (l q))
          (fun b hb q _ => (hψ' b hb (l q) trivial).comp_of_eq (l.analyticAt q) rfl)
          (fun k _ => hz k (hO k)) a ha (fun i => (x i, w i)) fun i => ⟨trivial, hw i⟩
      -- the numbers range over all of `Y` by analyticity
      obtain ⟨w₀, hw₀⟩ := hWne
      have h2 : AnalyticOnNhd ℝ (fun w : Fin m → Y => ψ a (x, w)) Set.univ := fun w _ =>
        (hψ' a ha (x, w) trivial).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have h3 : (fun w : Fin m → Y => ψ a (x, w)) =ᶠ[𝓝 fun _ => w₀] 0 := by
        have h4 : ∀ᶠ w : Fin m → Y in 𝓝 fun _ => w₀, ∀ i, w i ∈ W := eventually_all.2 fun i =>
          (continuous_apply i).continuousAt.eventually_mem (hW.mem_nhds hw₀)
        filter_upwards [h4] with w hw using h1 w hw
      exact h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ _) h3 (Set.mem_univ y)
  · exact freeOn_of_freeFamily hW hWne h

variable {V E Z Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [DecidableEq T] in
/-- Helper: **Lemma 6 for hidden units with the columns `g_j` of `G`:** the numbers are a free
family on every open set of states at which the units read numbers above some `δ > 0`, and there is
a row `u₀` with `u₀ g_j > 0` for all `j`. -/
private theorem exists_finrank_le_units_fv (hd : 2 ≤ Fintype.card d) {f : (d → ℝ) → d → ℝ}
    (hf : RowMap f) {G : Matrix d hid ℝ} {u₀ : d → ℝ} (hu₀ : ∀ j, 0 < (u₀ ᵥ* G) j)
    {wf : ℝ → Matrix T d ℝ → Y} (hwf : ∀ v, Continuous fun lam => wf lam v) {W : Set Y}
    (hW : IsOpen W) (hWne : W.Nonempty)
    (hfree : ∀ δ : ℝ, 0 < δ → ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      (∀ h ∈ B, ∀ t j, δ ≤ (h * G) t j) → Skips.FreeFamily B W wf)
    (S : Finset ℤ) (𝒯 : ℤ → Matrix T d ℝ × Y × Z → V →L[ℝ] E)
    (h𝒯 : ∀ a ∈ S, AnalyticOnNhd ℝ (𝒯 a) Set.univ) :
    ∃ᶠ lam : ℚ in atTop,
      Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker (∑ a ∈ S, (lam : ℝ) ^ a •
          𝒯 a (p.1, wf lam (Matrix.of fun r => f (p.1 r)), p.2)).toLinearMap : Submodule ℝ V)
        ≤ Module.finrank ℝ (⨅ p : Matrix T d ℝ × {_w : Y // True} × Z,
          LinearMap.ker (∑ a ∈ S, 𝒯 a (p.1, (p.2.1 : Y), p.2.2)).toLinearMap :
          Submodule ℝ V) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- a row `u₁ ≠ 0` with `u₁ g_j > 0` and with `Df(u₁)` invertible
  have hO : IsOpen {u : d → ℝ | ∀ j, 0 < (u ᵥ* G) j} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    simp only [Matrix.vecMul, dotProduct]
    fun_prop
  obtain ⟨u₂, hu₂, hu₂0⟩ := (dense_compl_singleton (0 : d → ℝ)).exists_mem_open hO ⟨u₀, hu₀⟩
  obtain ⟨u₁, ⟨hu₁, hu₁0⟩, hjac⟩ := exists_jac_ne_zero_fv hf (hO.inter isOpen_compl_singleton)
    ⟨u₂, hu₂0, hu₂⟩
  -- `f(u₁)` is a positive multiple of `u₁`, so the units read positive numbers
  obtain ⟨c, hc, hfc⟩ := hf.pos u₁
  have hread : ∀ j, 0 < (f u₁ ᵥ* G) j := fun j => by
    rw [hfc, Matrix.smul_vecMul]
    exact mul_pos hc (hu₁ j)
  obtain ⟨δ, hδG, hδ⟩ : ∃ δ : ℝ, (∀ j, δ < (f u₁ ᵥ* G) j) ∧ 0 < δ :=
    ((eventually_all.2 fun j => (gt_mem_nhds (hread j)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  let N : Set (Matrix T d ℝ) := {v | ∀ t, v t ≠ 0 ∧ ∀ j, δ < (v * G) t j}
  have hN : IsOpen N := by
    have h1 : ∀ t, IsOpen {v : Matrix T d ℝ | v t ≠ 0} := fun t =>
      isOpen_ne_fun (continuous_apply (A := fun _ : T => d → ℝ) t) continuous_const
    have h2 : ∀ t j, IsOpen {v : Matrix T d ℝ | δ < (v * G) t j} := fun t j => by
      refine isOpen_lt continuous_const ?_
      simp only [Matrix.mul_apply]
      fun_prop
    simp only [N, Set.ofPred_forall, Set.ofPred_and]
    exact isOpen_iInter_of_finite fun t => (h1 t).inter (isOpen_iInter_of_finite fun j => h2 t j)
  have hfreeN : FreeOn N wf := freeOn_of_freeFamily_fv hW hWne fun B hB hBN =>
    hfree δ hδ B hB (fun h hh t => (hBN hh t).1) fun h hh t j => ((hBN hh t).2 j).le
  have hN₁ : rows_fv f (Matrix.of fun _ => u₁ : Matrix T d ℝ) ∈ N := fun t => by
    refine ⟨?_, hδG⟩
    show f u₁ ≠ 0
    rw [hfc]
    exact smul_ne_zero hc.ne' hu₁0
  exact exists_finrank_le_rows_fv hf.analytic hN hfreeN hwf (fun _ => hjac) hN₁
    (e := fun y => y) analyticOnNhd_id (F := fun _ => True) (fun w _ => ⟨w, rfl⟩) S 𝒯 h𝒯

/-- Helper: the Möbius map `M_c(w) = w / (w + c (1 - w))` on every entry, with the numbers `c_j`. -/
private noncomputable def moeb_fv {J : Type} (c : J → ℝ) (w : Matrix T J ℝ) : Matrix T J ℝ :=
  Matrix.of fun t j => w t j / (w t j + c j * (1 - w t j))

/-- Helper: the matrices at which the denominators of `M_c` are positive. -/
private def moebDom_fv (T : Type) {J : Type} (c : J → ℝ) : Set (Matrix T J ℝ) :=
  {w | ∀ t j, 0 < w t j + c j * (1 - w t j)}

omit [Fintype T] [DecidableEq T] in
/-- Helper: `M_c` maps its domain to that of `M_{1/c}`, and `M_{1/c}` is its inverse. -/
private theorem moeb_moeb_fv {J : Type} {c c' : J → ℝ} (hc : ∀ j, c' j * c j = 1)
    {w : Matrix T J ℝ} (hw : w ∈ moebDom_fv T c) :
    moeb_fv c w ∈ moebDom_fv T c' ∧ moeb_fv c' (moeb_fv c w) = w := by
  have h1 : ∀ t j, moeb_fv c w t j + c' j * (1 - moeb_fv c w t j)
      = (w t j + c j * (1 - w t j))⁻¹ := fun t j => by
    have h2 := (hw t j).ne'
    show w t j / (w t j + c j * (1 - w t j)) + c' j * (1 - w t j / (w t j + c j * (1 - w t j))) = _
    field_simp
    linear_combination (1 - w t j) * hc j
  refine ⟨fun t j => ?_, ?_⟩
  · rw [h1]
    exact inv_pos.2 (hw t j)
  · ext t j
    show moeb_fv c w t j / (moeb_fv c w t j + c' j * (1 - moeb_fv c w t j)) = w t j
    rw [h1, div_inv_eq_mul]
    exact div_mul_cancel₀ _ (hw t j).ne'

omit [DecidableEq T] in
/-- Helper: the domain of `M_c` is open, convex, and contains the matrix of ones. -/
private theorem moebDom_props_fv {J : Type} [Fintype J] (c : J → ℝ) :
    IsOpen (moebDom_fv T c) ∧ IsPreconnected (moebDom_fv T c)
      ∧ (Matrix.of fun _ _ => 1) ∈ moebDom_fv T c := by
  refine ⟨?_, ?_, fun t j => ?_⟩
  · simp only [moebDom_fv, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ?_
    fun_prop
  · have hconv : Convex ℝ (moebDom_fv T c) := ?_
    · exact hconv.isPreconnected
    intro x hx y hy a b ha hb hab t j
    show 0 < (a * x t j + b * y t j) + c j * (1 - (a * x t j + b * y t j))
    have h1 : (a * x t j + b * y t j) + c j * (1 - (a * x t j + b * y t j))
        = a * (x t j + c j * (1 - x t j)) + b * (y t j + c j * (1 - y t j)) := by
      linear_combination (-c j) * hab
    rw [h1]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      rw [this, zero_mul, zero_add, one_mul]
      exact hy t j
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx t j)) (mul_nonneg hb (hy t j).le)
  · show 0 < (1 : ℝ) + c j * (1 - 1)
    rw [sub_self, mul_zero, add_zero]
    exact one_pos

omit [DecidableEq T] in
/-- Helper: `M_c` is analytic on its domain. -/
private theorem analyticOnNhd_moeb_fv {J : Type} [Fintype J] (c : J → ℝ) :
    AnalyticOnNhd ℝ (moeb_fv c : Matrix T J ℝ → Matrix T J ℝ) (moebDom_fv T c) := by
  intro w hw
  refine AnalyticAt.pi fun t => AnalyticAt.pi fun j => ?_
  have h1 : AnalyticAt ℝ (fun w : Matrix T J ℝ => w t j) w :=
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℝ) (z := w)) t) j
  exact h1.fun_div (h1.fun_add (analyticAt_const.fun_mul (analyticAt_const.fun_sub h1)))
    (hw t j).ne'

/-- Helper: a free family of numbers stays one under an analytic change of the numbers with an
inverse. -/
private theorem freeFamily_change_fv {X Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {B : Set X} {W : Set Y} {W' : Set Y'} {wf : ℝ → X → Y} (h : Skips.FreeFamily B W wf)
    {M : Y → Y'} {M' : Y' → Y} (hM : AnalyticOnNhd ℝ M W) (hMW : ∀ w ∈ W, M w ∈ W')
    (hMW' : ∀ w ∈ W', M' w ∈ W ∧ M (M' w) = w) :
    Skips.FreeFamily B W' fun lam x => M (wf lam x) := by
  refine ⟨h.mem.mono fun lam hl x hx => hMW _ (hl x hx), fun m S ψ hψ hz a ha p hp => ?_⟩
  -- the functions of the old numbers
  let c : (Fin m → X × Y) → Fin m → X × Y' := fun q i => ((q i).1, M (q i).2)
  have hc : ∀ q ∈ {q : Fin m → X × Y | ∀ i, q i ∈ B ×ˢ W}, AnalyticAt ℝ c q := fun q hq => by
    refine AnalyticAt.pi fun i => ?_
    have h1 : AnalyticAt ℝ (fun q : Fin m → X × Y => q i) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X × Y) i).analyticAt q
    exact (analyticAt_fst.comp_of_eq h1 rfl).prod
      ((hM _ (hq i).2).comp_of_eq (analyticAt_snd.comp_of_eq h1 rfl) rfl)
  have h1 := h.free m S (fun b q => ψ b (c q)) (fun b hb q hq =>
    (hψ b hb (c q) fun i => ⟨(hq i).1, hMW _ (hq i).2⟩).comp_of_eq (hc q hq) rfl) hz a ha
    (fun i => ((p i).1, M' (p i).2)) fun i => ⟨(hp i).1, (hMW' _ (hp i).2).1⟩
  have h2 : c (fun i => ((p i).1, M' (p i).2)) = p :=
    funext fun i => Prod.ext rfl (hMW' _ (hp i).2).2
  rwa [h2] at h1

/-- Helper: `σ(x + β) = M(σ(x))` with `c = e^{-β}`. -/
private theorem sigmoid_add_fv (x β : ℝ) : Real.sigmoid (x + β)
    = Real.sigmoid x / (Real.sigmoid x + Real.exp (-β) * (1 - Real.sigmoid x)) := by
  have h1 : 0 < Real.exp (-x) := Real.exp_pos _
  have h2 : 0 < Real.exp (-β) := Real.exp_pos _
  have h3 : Real.exp (-(x + β)) = Real.exp (-x) * Real.exp (-β) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : 1 + Real.exp (-x) ≠ 0 := by positivity
  have h5 : 1 + Real.exp (-x) * Real.exp (-β) ≠ 0 := by positivity
  simp only [Real.sigmoid_def, h3]
  field_simp
  rw [add_sub_cancel_left, mul_comm (Real.exp (-β)), div_self h5]

/-- Helper: almost everywhere in a coordinate of the weights is almost everywhere in the weights. -/
private theorem ae_coord_fv {P U : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] (hB : BorelSpace P) (μ : Measure P)
    (hμ : μ.IsAddHaarMeasure) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] (ν : Measure U) [ν.IsAddHaarMeasure] (l : P →ₗ[ℝ] U)
    (hl : Function.Surjective l) {Q : U → Prop} (hQ : ∀ᵐ v ∂ν, Q v) : ∀ᵐ p ∂μ, Q (l p) := by
  -- a measurable null set that contains the exceptions
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have h1 : ∀ᵐ v ∂ν, v ∈ tᶜ := compl_mem_ae_iff.2 ht0
  refine ((ae_comp_linearMap_mem_iff l μ ν hl htm.compl).2 h1).mono fun p hp => ?_
  by_contra h
  exact hp (ht h)

/-- Helper: **the numbers `A(λ v G)` are a free family** on every open set of states without zero
rows at which the hidden units read numbers above some `δ > 0`. -/
private def FreeNums_fv (T : Type) [Fintype T] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Matrix T hid ℝ → Y) (W : Set Y) (G : Matrix d hid ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
    (∀ h ∈ B, ∀ t j, δ ≤ (h * G) t j) → Skips.FreeFamily B W fun lam h => A (lam • (h * G))

omit [DecidableEq T] in
/-- Helper: **Lemma 6 for the numbers `A(λ v G)` of the hidden units,** for almost all weights: the
matrix `G` with the columns `g_j` is a coordinate `l q` of the weights `q`. It is enough that the
numbers are a free family for almost all `G`. -/
private theorem ae_free_units_fv (hd : 2 ≤ Fintype.card d) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {mP : MeasurableSpace P} (hB : BorelSpace P)
    (μ : Measure P) (hμ : μ.IsAddHaarMeasure) (l : P →ₗ[ℝ] Matrix d hid ℝ)
    (hl : Function.Surjective l) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Matrix T hid ℝ → Y} (hA : Continuous A) {W : Set Y} (hW : IsOpen W) (hWne : W.Nonempty)
    (hfree : ∀ᵐ G : d → hid → ℝ, FreeNums_fv T A W G) {num : ℝ → P → Matrix T d ℝ → Y}
    (hnum : ∀ lam q v, num lam q v = A (v * (lam • l q))) :
    ∀ᵐ q ∂μ, (∃ u₀ : d → ℝ, ∀ j, 0 < (u₀ ᵥ* l q) j) → ∀ f : (d → ℝ) → d → ℝ, RowMap f →
      ∀ (Z V E : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
        [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Finset ℤ) (𝒯 : ℤ → Matrix T d ℝ × Y × Z → V →L[ℝ] E),
        (∀ a ∈ S, AnalyticOnNhd ℝ (𝒯 a) Set.univ) →
        ∃ᶠ lam : ℚ in atTop,
          Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker (∑ a ∈ S, (lam : ℝ) ^ a •
              𝒯 a (p.1, num lam q (Matrix.of fun r => f (p.1 r)), p.2)).toLinearMap :
              Submodule ℝ V)
            ≤ Module.finrank ℝ (⨅ p : Matrix T d ℝ × {_w : Y // True} × Z,
              LinearMap.ker (∑ a ∈ S, 𝒯 a (p.1, (p.2.1 : Y), p.2.2)).toLinearMap :
              Submodule ℝ V) := by
  have h1 : ∀ᵐ q ∂μ, FreeNums_fv T A W (l q) :=
    ae_coord_fv (U := d → hid → ℝ) hB μ hμ volume l hl hfree
  filter_upwards [h1] with q hq hu f hf Z V E _ _ _ _ _ _ _ S 𝒯 h𝒯
  obtain ⟨u₀, hu₀⟩ := hu
  have h2 := exists_finrank_le_units_fv hd hf hu₀
    (wf := fun lam (v : Matrix T d ℝ) => A (lam • (v * l q)))
    (fun v => hA.comp (continuous_id.smul continuous_const)) hW hWne hq S 𝒯 h𝒯
  refine h2.mono fun lam h3 => le_trans (le_of_eq ?_) h3
  exact finrank_congr_fv S 𝒯 (fun a => (lam : ℝ) ^ a)
    (num := fun u => num lam q (Matrix.of fun r => f (u r)))
    (num' := fun u => A ((lam : ℝ) • ((Matrix.of fun r => f (u r) : Matrix T d ℝ) * l q)))
    fun u => (hnum lam q _).trans (congrArg A (Matrix.mul_smul _ _ _))

end Units

/-! ### The kinds of layers -/

section Kinds

variable {hid : Type} [Fintype hid]

/-- Helper: the numbers of `tanh` units that read `w`. -/
private noncomputable def tanhNums_fv (w : Matrix T hid ℝ) : Matrix T hid ℝ :=
  Matrix.of fun r j => Real.tanh (w r j)

/-- Helper: the sigmoids `σ(w + β)`, with a number `β_j` for every column. -/
private noncomputable def sigNums_fv (β : hid → ℝ) (w : Matrix T hid ℝ) : Matrix T hid ℝ :=
  Matrix.of fun r j => Real.sigmoid (w r j + β j)

/-- Helper: the numbers `(Φ(w), φ(w))` of GELU units that read `w`. -/
private noncomputable def gaussNums_fv (w : Matrix T hid ℝ) : Matrix T hid ℝ × Matrix T hid ℝ :=
  (Matrix.of fun r j => Skips.gaussCdf (w r j), Matrix.of fun r j => Skips.gaussPdf (w r j))

omit [Fintype T] [DecidableEq T] [Fintype hid] in
/-- Helper: a function of every entry of a matrix is continuous. -/
private theorem continuous_entries_fv {φ : hid → ℝ → ℝ} (hφ : ∀ j, Continuous (φ j)) :
    Continuous fun w : Matrix T hid ℝ => (Matrix.of fun r j => φ j (w r j) : Matrix T hid ℝ) :=
  continuous_pi fun r => continuous_pi fun j => (hφ j).comp
    ((continuous_apply j).comp (continuous_apply (A := fun _ : T => hid → ℝ) r))

omit [Fintype T] [DecidableEq T] [Fintype hid] in
/-- Helper: the numbers of `tanh` units are continuous in what the units read. -/
private theorem continuous_tanhNums_fv :
    Continuous (tanhNums_fv : Matrix T hid ℝ → Matrix T hid ℝ) :=
  continuous_entries_fv (φ := fun _ => Real.tanh) fun _ =>
    continuousOn_univ.1 Skips.analyticOnNhd_tanh.continuousOn

omit [Fintype T] [DecidableEq T] [Fintype hid] in
/-- Helper: the sigmoids are continuous in what they read. -/
private theorem continuous_sigNums_fv (β : hid → ℝ) :
    Continuous (sigNums_fv β : Matrix T hid ℝ → Matrix T hid ℝ) :=
  continuous_entries_fv (φ := fun j x => Real.sigmoid (x + β j)) fun _ =>
    continuous_sigmoid.comp (continuous_id.add continuous_const)

omit [Fintype T] [DecidableEq T] [Fintype hid] in
/-- Helper: the numbers of GELU units are continuous in what the units read. -/
private theorem continuous_gaussNums_fv :
    Continuous (gaussNums_fv : Matrix T hid ℝ → Matrix T hid ℝ × Matrix T hid ℝ) :=
  (continuous_entries_fv (φ := fun _ => Skips.gaussCdf) fun _ =>
    continuousOn_univ.1 Skips.analyticOnNhd_gaussCdf.continuousOn).prodMk
  (continuous_entries_fv (φ := fun _ => Skips.gaussPdf) fun _ =>
    continuousOn_univ.1 Skips.analyticOnNhd_gaussPdf.continuousOn)

omit [DecidableEq T] in
/-- Helper: the numbers `tanh(λ v g_j)` are free families for almost all reads. -/
private theorem ae_freeFamily_tanh_fv (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ G : d → hid → ℝ, FreeNums_fv T tanhNums_fv Set.univ G := by
  filter_upwards [Skips.ae_linearIndependent_columns (d := d) (by omega)]
    with (G : Matrix d hid ℝ) hG δ hδ B hB hB0 hBδ
  exact Skips.freeFamily_tanh false hd G hG B hB hB0 δ hδ hBδ Set.univ isOpen_univ
    isPreconnected_univ trivial

omit [DecidableEq T] in
/-- Helper: the numbers `σ(λ v g_j + β_j)` are free families for almost all reads, on the matrices
at which the denominators of the inverse Möbius map are positive. -/
private theorem ae_freeFamily_sigmoid_fv (hd : 2 ≤ Fintype.card d) (β : hid → ℝ) :
    ∀ᵐ G : d → hid → ℝ, FreeNums_fv T (sigNums_fv β)
      (moebDom_fv T fun j => Real.exp (β j)) G := by
  filter_upwards [Skips.ae_linearIndependent_columns (d := d) (by omega)]
    with (G : Matrix d hid ℝ) hG δ hδ B hB hB0 hBδ
  obtain ⟨h1, h2, h3⟩ := moebDom_props_fv (T := T) fun j => Real.exp (-β j)
  have h4 := Skips.freeFamily_sigmoid false hd G hG B hB hB0 δ hδ hBδ _ h1 h2 h3
  have hc : ∀ j, Real.exp (β j) * Real.exp (-β j) = 1 := fun j => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := freeFamily_change_fv h4 (analyticOnNhd_moeb_fv _)
    (fun w hw => (moeb_moeb_fv hc hw).1)
    fun w hw => moeb_moeb_fv (fun j => (mul_comm _ _).trans (hc j)) hw
  have h6 : (fun (lam : ℝ) (h : Matrix T d ℝ) => (Matrix.of fun r j => Real.sigmoid
      ((lam • (h * G : Matrix T hid ℝ)) r j + β j) : Matrix T hid ℝ)) = _ :=
    funext fun lam => funext fun h => funext fun r => funext fun j => sigmoid_add_fv _ _
  show Skips.FreeFamily B _ fun (lam : ℝ) (h : Matrix T d ℝ) => (Matrix.of fun r j => Real.sigmoid
      ((lam • (h * G : Matrix T hid ℝ)) r j + β j) : Matrix T hid ℝ)
  rw [h6]
  exact h5

omit [DecidableEq T] in
/-- Helper: the pairs `(Φ(λ v g_j), φ(λ v g_j))` are free families for almost all reads. -/
private theorem ae_freeFamily_gauss_fv (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ G : d → hid → ℝ, FreeNums_fv T gaussNums_fv Set.univ G := by
  filter_upwards [Skips.ae_no_combination_vecMulVec hd]
    with (G : Matrix d hid ℝ) hG δ hδ B hB hB0 hBδ
  exact Skips.freeFamily_gauss false hd G hG B hB hB0 δ hδ hBδ Set.univ isOpen_univ
    isPreconnected_univ trivial

/-- Helper: **no combination of the scores of attention with integer coefficients vanishes for all
inputs, at generic weights** (from `generic_indep_att` in `HyperLatent/Layers/Attention.lean`). Some
`κ_i(r, s) ≠ 0` with `r ≠ s`. With `W_Q,i = e_p ⊗ e_j`, `W_K,i = e_p' ⊗ e_k` where
`K(r, s)_jk ≠ 0`, `p ≠ p'`, zero for the other heads, and the rows `e_p` at `r` and `e_p'` at `s`,
only this term is left. -/
private theorem generically_indep_attention_fv {H dh : Type} [Fintype H] [Fintype dh]
    [DecidableEq dh] [Nonempty dh] {sees : T → T → Prop} [DecidableRel sees]
    {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} (hd : 2 ≤ Fintype.card d)
    (hK : ∀ r s, r ≠ s → K r s ≠ 0) (F : HeadForm (attentionLayer d sees H dh K b) sees H)
    (hsc : ∀ i r r' q x y, F.sc i r r' q x y
      = (Real.sqrt (Fintype.card dh))⁻¹ * ((x ᵥ* q.1.1 i) ⬝ᵥ (K r r' *ᵥ (y ᵥ* q.1.2.1 i))))
    (κ : H → T → T → ℤ) :
    Generically fun q : (attentionLayer d sees H dh K b).Wt => (∀ i r, ∑ s, κ i r s = 0) → κ ≠ 0 →
      ∃ v : Matrix T d ℝ, ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * F.sc i r s q (v r) (v s) ≠ 0 := by
  classical
  by_cases h0 : ∀ i r, ∑ s, κ i r s = 0
  swap
  · exact Generically.of_forall fun q h => absurd h h0
  by_cases hκ : κ = 0
  · exact Generically.of_forall fun q _ h => absurd hκ h
  -- some coefficient off the diagonal is not zero, since the rows add up to zero
  obtain ⟨i₀, r₀, s₀, hrs, hne⟩ : ∃ i r s, r ≠ s ∧ κ i r s ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hκ (funext fun i => funext fun r => funext fun s => ?_)
    by_cases hrs : r = s
    · subst hrs
      have e := h0 i r
      rwa [Finset.sum_eq_single r (fun s _ hs => hall i r s hs.symm)
        (fun h => absurd (Finset.mem_univ r) h)] at e
    · exact hall i r s hrs
  -- an entry of the kernel that is not zero, and two coordinates of the hidden states
  obtain ⟨j, k, hjk⟩ : ∃ j k, K r₀ s₀ j k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hK r₀ s₀ hrs (Matrix.ext hall)
  obtain ⟨p, p', hpp⟩ := Fintype.exists_pair_of_one_lt_card hd
  let q₀ : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
      × Matrix (H × dh) d ℝ :=
    ((fun i => if i = i₀ then Matrix.single p j 1 else 0,
      fun i => if i = i₀ then Matrix.single p' k 1 else 0, 0), 0)
  let v₀ : Matrix T d ℝ := Matrix.of fun r z =>
    if (r = r₀ ∧ z = p) ∨ (r = s₀ ∧ z = p') then 1 else 0
  have hv1 : ∀ r, v₀ r p = if r = r₀ then 1 else 0 := by
    intro r
    simp only [v₀, Matrix.of_apply, hpp, and_true, and_false, or_false]
  have hv2 : ∀ r, v₀ r p' = if r = s₀ then 1 else 0 := by
    intro r
    simp only [v₀, Matrix.of_apply, hpp.symm, and_true, and_false, false_or]
  -- a row times a matrix with one entry
  have hrow : ∀ (x : d → ℝ) (p : d) (j : dh),
      x ᵥ* Matrix.single p j (1 : ℝ) = (Pi.single j (x p) : dh → ℝ) := by
    intro x p j
    funext l
    simp only [Matrix.vecMul, dotProduct, Matrix.single_apply, Pi.single_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [Ne.symm hz])
      (fun h => absurd (Finset.mem_univ p) h)]
    simp [eq_comm]
  -- the scores at these weights
  have hs1 : ∀ r r', F.sc i₀ r r' q₀ (v₀ r) (v₀ r') = (Real.sqrt (Fintype.card dh))⁻¹
      * ((if r = r₀ then 1 else 0) * (K r r' j k * if r' = s₀ then 1 else 0)) := by
    intro r r'
    refine (hsc i₀ r r' q₀ (v₀ r) (v₀ r')).trans ?_
    simp only [q₀, ite_true, hrow, hv1, hv2, single_dotProduct, mulVec_single,
      MulOpposite.smul_eq_mul_unop, Pi.smul_apply, Matrix.col_apply, MulOpposite.unop_op]
  have hs2 : ∀ i r r', i ≠ i₀ → F.sc i r r' q₀ (v₀ r) (v₀ r') = 0 := by
    intro i r r' hi
    refine (hsc i r r' q₀ (v₀ r) (v₀ r')).trans ?_
    simp only [q₀, hi, ite_false, Matrix.vecMul_zero, zero_dotProduct, mul_zero]
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  refine ⟨fun q => ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * F.sc i r s q (v₀ r) (v₀ s), ?_, ⟨q₀, ?_⟩,
    fun q hq _ _ => ⟨v₀, hq⟩⟩
  · exact Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun r _ =>
      Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul ((F.analytic_sc i r s).comp
        (analyticOnNhd_id.prod (analyticOnNhd_const.prod analyticOnNhd_const))
        (Set.mapsTo_univ _ _))
  · -- only the term `(i₀, r₀, s₀)` is left
    show ∑ i, ∑ r, ∑ s, (κ i r s : ℝ) * F.sc i r s q₀ (v₀ r) (v₀ s) ≠ 0
    rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun s _ => by rw [hs2 i r s hi, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r₀ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
        rw [hs1, ite_eq_right hr, zero_mul, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single s₀ (fun s _ hs => by
        rw [hs1, ite_eq_right hs, mul_zero, mul_zero, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hs1, ite_eq_left rfl, ite_eq_left rfl, one_mul,
      mul_one]
    exact mul_ne_zero (Int.cast_ne_zero.2 hne) (mul_ne_zero hc hjk)

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- Helper: `Generically.ae` with the instances of the measure as arguments. -/
private theorem ae_of_generically_fv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] (hB : BorelSpace P) (μ : Measure P)
    (hμ : μ.IsAddHaarMeasure) {Q : P → Prop} (h : Generically Q) : ∀ᵐ x ∂μ, Q x :=
  h.ae μ

/-- Helper: **Lemma 6 for the attention weights of a layer of heads, for almost all weights,** if at
generic weights no combination of its scores with integer coefficients vanishes for all inputs. -/
private theorem ae_free_heads_fv [Nonempty T] [Nonempty d] {s : LayerSpec T d} {H : Type}
    [Fintype H] {sees : T → T → Prop} [DecidableRel sees] (F : HeadForm s sees H)
    {mP : MeasurableSpace s.Wt} (hB : BorelSpace s.Wt) (μ : Measure s.Wt) (hμ : μ.IsAddHaarMeasure)
    (hind : ∀ κ : H → T → T → ℤ, Generically fun q : s.Wt => (∀ i r, ∑ r', κ i r r' = 0) → κ ≠ 0 →
      ∃ v : Matrix T d ℝ, ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * F.sc i r r' q (v r) (v r') ≠ 0)
    (b : H → T → T → ℝ) {num : ℝ → s.Wt → Matrix T d ℝ → H → T → T → ℝ}
    (hnum : ∀ lam q v, num lam q v = fun i => Skips.attnWeights sees
      (Matrix.of fun r r' => lam * F.sc i r r' q (v r) (v r') + b i r r')) :
    ∀ᵐ q ∂μ, ∀ f : (d → ℝ) → d → ℝ, RowMap f →
      ∀ (Z V E : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
        [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Finset ℤ) (𝒯 : ℤ → Matrix T d ℝ × (H → T → T → ℝ) × Z → V →L[ℝ] E),
        (∀ a ∈ S, AnalyticOnNhd ℝ (𝒯 a) Set.univ) →
        ∃ᶠ lam : ℚ in atTop,
          Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker (∑ a ∈ S, (lam : ℝ) ^ a •
              𝒯 a (p.1, num lam q (Matrix.of fun r => f (p.1 r)), p.2)).toLinearMap :
              Submodule ℝ V)
            ≤ Module.finrank ℝ (⨅ p : Matrix T d ℝ × {w : H → T → T → ℝ // IsWeights sees w} × Z,
              LinearMap.ker (∑ a ∈ S, 𝒯 a (p.1, (p.2.1 : H → T → T → ℝ), p.2.2)).toLinearMap :
              Submodule ℝ V) := by
  -- the combinations are countably many
  have h1 := ae_all_iff.2 fun κ => ae_of_generically_fv hB μ hμ (hind κ)
  filter_upwards [h1] with q hq f hf Z V E _ _ _ _ _ _ _ S 𝒯 h𝒯
  have h2 := exists_finrank_le_heads_fv sees hf (sc := fun i r r' => F.sc i r r' q)
    (fun i r r' => (F.analytic_sc i r r').comp (analyticOnNhd_const.prod analyticOnNhd_id)
      (Set.mapsTo_univ _ _))
    (fun i r r' a b => F.sc_neg_right i r r' q a b) hq b S 𝒯 h𝒯
  exact h2.mono fun lam h3 => le_trans (le_of_eq (finrank_congr_fv S 𝒯 (fun a => (lam : ℝ) ^ a)
    (num := fun u => num lam q (Matrix.of fun r => f (u r))) fun u => hnum lam q _)) h3


end Kinds

end Helpers

/-! ### Lemma 6 for one layer and for the gates -/

/-- **Lemma 6 (Free variables) for the groups (a) and (b) of one layer:** for almost all weights `q`
of the layer, if there is a row `u°` with `u° g_j > 0` for all hidden units, the numbers of the
layer at arbitrarily large rational scales can be replaced by free ones, for all maps `v` and all
families `𝓣_λ = ∑_a λ^a 𝓣_a` with analytic coefficients. -/
theorem LayerKind.ae_free_variables (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T)
    (h : κ.Scope d t) [MeasurableSpace (κ.spec d).Wt] [BorelSpace (κ.spec d).Wt]
    (μ : Measure (κ.spec d).Wt) [μ.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ, (∃ u₀, κ.PositiveAt d q u₀) → ∀ f : (d → ℝ) → d → ℝ, RowMap f →
      ∀ (Z V E : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
        [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Finset ℤ) (𝒯 : ℤ → Matrix T d ℝ × κ.Num × Z → V →L[ℝ] E),
        (∀ a ∈ S, AnalyticOnNhd ℝ (𝒯 a) Set.univ) →
        ∃ᶠ lam : ℚ in Filter.atTop,
          Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker
              (∑ a ∈ S, (lam : ℝ) ^ a • 𝒯 a (p.1, κ.num d (κ.scaled d lam q)
                (Matrix.of fun r => f (p.1 r)), p.2)).toLinearMap : Submodule ℝ V)
            ≤ Module.finrank ℝ (⨅ p : Matrix T d ℝ × {w : κ.Num // κ.IsFree w} × Z, LinearMap.ker
              (∑ a ∈ S, 𝒯 a (p.1, (p.2.1 : κ.Num), p.2.2)).toLinearMap : Submodule ℝ V) := by
  classical
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- (a) for the heads and (b) for the hidden units, one kind of layer after the other
  cases κ with
  | attention sees H dh K b Rot =>
    obtain ⟨-, h2, -, -, -, hK⟩ := h
    have : Nonempty dh := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left
      (show 0 < Fintype.card H * Fintype.card dh by omega))
    obtain ⟨F, -, hsc⟩ := exists_headForm_attention (d := d) sees H dh K b
    refine (ae_free_heads_fv F ‹_› μ ‹_› (generically_indep_attention_fv hd hK F hsc) b
      (num := fun lam q v => (LayerKind.attention sees H dh K b Rot).num d
        ((LayerKind.attention sees H dh K b Rot).scaled d lam q) v) fun lam q v => ?_).mono
      fun q hq _ => hq
    -- the scale multiplies the scores
    refine funext fun i => congrArg (Skips.attnWeights sees) ?_
    ext r r'
    show (Real.sqrt (Fintype.card dh))⁻¹ * ((v * (lam • q.1.1 i)) r ⬝ᵥ (K r r' *ᵥ
      (v * q.1.2.1 i) r')) + b i r r' = lam * F.sc i r r' q (v r) (v r') + b i r r'
    refine congrArg (· + b i r r') (Eq.trans ?_
      (congrArg (lam * ·) (hsc i r r' q (v r) (v r'))).symm)
    show _ * ((v r ᵥ* (lam • q.1.1 i)) ⬝ᵥ _) = lam * (_ * _)
    rw [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, mul_left_comm]
    rfl
  | tanh hid =>
    have h1 := ae_free_units_fv (T := T) (P := ((LayerKind.tanh hid).spec d).Wt) hd ‹_› μ ‹_›
      (LinearMap.fst ℝ (Matrix d hid ℝ) (Matrix hid d ℝ)) (fun G => ⟨(G, 0), rfl⟩)
      continuous_tanhNums_fv isOpen_univ Set.univ_nonempty (ae_freeFamily_tanh_fv hd)
      (num := fun lam q v => (LayerKind.tanh hid).num d ((LayerKind.tanh hid).scaled d lam q) v)
      fun _ _ _ => rfl
    exact h1
  | gelu hid =>
    have h1 := ae_free_units_fv (T := T) (P := ((LayerKind.gelu hid).spec d).Wt) hd ‹_› μ ‹_›
      (LinearMap.fst ℝ (Matrix d hid ℝ) (Matrix hid d ℝ)) (fun G => ⟨(G, 0), rfl⟩)
      continuous_gaussNums_fv isOpen_univ Set.univ_nonempty (ae_freeFamily_gauss_fv hd)
      (num := fun lam q v => (LayerKind.gelu hid).num d ((LayerKind.gelu hid).scaled d lam q) v)
      fun _ _ _ => rfl
    exact h1
  | swiglu hid =>
    -- the numbers `σ(z)` are the sigmoids `σ(z + 0)`
    have h1 := ae_free_units_fv (T := T) (P := ((LayerKind.swiglu hid).spec d).Wt) hd ‹_› μ ‹_›
      (LinearMap.fst ℝ (Matrix d hid ℝ) (Matrix d hid ℝ) ∘ₗ
        LinearMap.fst ℝ (Matrix d hid ℝ × Matrix d hid ℝ) (Matrix hid d ℝ))
      (fun G => ⟨((G, 0), 0), rfl⟩) (continuous_sigNums_fv fun _ => 0)
      (moebDom_props_fv _).1 ⟨_, (moebDom_props_fv _).2.2⟩ (ae_freeFamily_sigmoid_fv hd fun _ => 0)
      (num := fun lam q v =>
        (LayerKind.swiglu hid).num d ((LayerKind.swiglu hid).scaled d lam q) v)
      fun _ _ _ => funext fun _ => funext fun _ => congrArg Real.sigmoid (add_zero _).symm
    exact h1
  | geglu hid =>
    have h1 := ae_free_units_fv (T := T) (P := ((LayerKind.geglu hid).spec d).Wt) hd ‹_› μ ‹_›
      (LinearMap.fst ℝ (Matrix d hid ℝ) (Matrix d hid ℝ) ∘ₗ
        LinearMap.fst ℝ (Matrix d hid ℝ × Matrix d hid ℝ) (Matrix hid d ℝ))
      (fun G => ⟨((G, 0), 0), rfl⟩) continuous_gaussNums_fv isOpen_univ Set.univ_nonempty
      (ae_freeFamily_gauss_fv hd)
      (num := fun lam q v => (LayerKind.geglu hid).num d ((LayerKind.geglu hid).scaled d lam q) v)
      fun _ _ _ => rfl
    exact h1
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h2, -, h4, h5, -, -, h8, hν, hν', -⟩ := h
    have hdh : 0 < Fintype.card dh := Nat.pos_of_mul_pos_left
      (show 0 < Fintype.card H * Fintype.card dh by omega)
    have : Nonempty dh := Fintype.card_pos_iff.1 hdh
    have : Nonempty dc := Fintype.card_pos_iff.1 (hdh.trans_le h2)
    have : Nonempty dq := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨F, -, hsc⟩ := exists_headForm_mla (d := d) (H := H) (dh := dh) (dc := dc) (dq := dq)
      sees K ν ν' hν hν'
    refine (ae_free_heads_fv F ‹_› μ ‹_› (fun κ => ?_) (fun _ _ _ => 0)
      (num := fun lam q v => (LayerKind.mla sees H dh dc dq dR K Rot ν ν').num d
        ((LayerKind.mla sees H dh dc dq dR K Rot ν ν').scaled d lam q) v) fun lam q v => ?_).mono
      fun q hq _ => hq
    · simp only [hsc]
      exact generically_indep_mla hν hν' hd K κ
    · -- the scale multiplies the scores
      refine funext fun i => congrArg (Skips.attnWeights sees) ?_
      ext r r'
      have h1 := (mlaScores_apply K ν ν' (mlaScale lam q) v i r r').trans
        (mlaScore_scale ν ν' (K r r') i q (v r) (v r') lam)
      exact h1.trans ((congrArg (lam * ·) (hsc i r r' q (v r) (v r'))).symm.trans
        (add_zero _).symm)
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h2, -, -, h8, hν, -⟩ := h
    have hdh : 0 < Fintype.card dh := Nat.pos_of_mul_pos_left
      (show 0 < Fintype.card H * Fintype.card dh by omega)
    have : Nonempty dh := Fintype.card_pos_iff.1 hdh
    have : Nonempty dc := Fintype.card_pos_iff.1 (hdh.trans_le h2)
    obtain ⟨F, -, hsc⟩ := exists_headForm_direct (d := d) (H := H) (dh := dh) (dc := dc) sees K ν
      hν
    refine (ae_free_heads_fv F ‹_› μ ‹_› (fun κ => ?_) (fun _ _ _ => 0)
      (num := fun lam q v => (LayerKind.mlaDirect sees H dh dc dR K Rot ν).num d
        ((LayerKind.mlaDirect sees H dh dc dR K Rot ν).scaled d lam q) v) fun lam q v => ?_).mono
      fun q hq _ => hq
    · simp only [hsc]
      exact generically_indep_direct hν hd K κ
    · -- the scale multiplies the scores
      refine funext fun i => congrArg (Skips.attnWeights sees) ?_
      ext r r'
      have h1 := (directScores_apply K ν (directScale lam q) v i r r').trans
        (directScore_scale ν (K r r') i q (v r) (v r') lam)
      exact h1.trans ((congrArg (lam * ·) (hsc i r r' q (v r) (v r'))).symm.trans
        (add_zero _).symm)

/-- **The numbers of the group (c):** the sigmoids `σ(v_t f_j + β_j)` for the columns `f_j` of
`F`. -/
noncomputable def sigmoidNums {J : Type} (F : Matrix d J ℝ) (β : J → ℝ) (v : Matrix T d ℝ) :
    Matrix T J ℝ :=
  Matrix.of fun r j => Real.sigmoid ((v * F) r j + β j)

omit [DecidableEq T] in
/-- **Lemma 6 (Free variables) for the group (c):** the sigmoids `σ(N(u_t) f + β)`, where the
columns `f` are multiplied by `λ`; `N` is RMSNorm with the constant `ε`. -/
theorem ae_free_sigmoids (hd : 2 ≤ Fintype.card d) {ε : ℝ} (hε : 0 < ε) {J : Type} [Fintype J]
    (β : J → ℝ) (μ : Measure (Matrix d J ℝ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ F ∂μ, (∃ u₀ : d → ℝ, ∀ j, 0 < (u₀ ᵥ* F) j) →
      ∀ (Z V E : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
        [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Finset ℤ) (𝒯 : ℤ → Matrix T d ℝ × Matrix T J ℝ × Z → V →L[ℝ] E),
        (∀ a ∈ S, AnalyticOnNhd ℝ (𝒯 a) Set.univ) →
        ∃ᶠ lam : ℚ in Filter.atTop,
          Module.finrank ℝ (⨅ p : Matrix T d ℝ × Z, LinearMap.ker
              (∑ a ∈ S, (lam : ℝ) ^ a • 𝒯 a (p.1, sigmoidNums ((lam : ℝ) • F) β
                (Skips.rmsNorm ε p.1), p.2)).toLinearMap : Submodule ℝ V)
            ≤ Module.finrank ℝ (⨅ p : Matrix T d ℝ × Matrix T J ℝ × Z, LinearMap.ker
              (∑ a ∈ S, 𝒯 a p).toLinearMap : Submodule ℝ V) := by
  have h1 := ae_free_units_fv (T := T) (P := Matrix d J ℝ) hd
    (inferInstanceAs (BorelSpace (d → J → ℝ))) μ ‹_› LinearMap.id (fun G => ⟨G, rfl⟩)
    (continuous_sigNums_fv β) (moebDom_props_fv _).1 ⟨_, (moebDom_props_fv _).2.2⟩
    (ae_freeFamily_sigmoid_fv hd β)
    (num := fun lam F v => sigmoidNums (lam • F) β v) fun _ _ _ => rfl
  filter_upwards [h1] with F hF hu Z V E _ _ _ _ _ _ _ S 𝒯 h𝒯
  refine (hF hu _ (rowMap_rmsRow hε) Z V E S 𝒯 h𝒯).mono fun lam hl => hl.trans ?_
  exact Submodule.finrank_mono (le_iInf fun p => iInf_le (fun p : Matrix T d ℝ ×
    {_w : Matrix T J ℝ // True} × Z => LinearMap.ker
      (∑ a ∈ S, 𝒯 a (p.1, (p.2.1 : Matrix T J ℝ), p.2.2)).toLinearMap)
    (p.1, ⟨p.2.1, trivial⟩, p.2.2))

end HyperLatent
