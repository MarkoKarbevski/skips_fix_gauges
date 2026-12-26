import HyperLatent.Networks.Residual

/-!
# Layers that can be isolated

Paper, Appendix B.5, proof of Theorem 3, "Free numbers": "By Lemma 6(b), used for all new layers
together, there are weights of the new layers at which (12) has at most as many solutions as with
free numbers in the new layers. […] When all numbers of the output gates of one new layer are zero,
its gates and their motions vanish, so its term in (12) is zero, and the other terms do not change.
Hence `𝓛̇_ℓ(v; ς) = 0` for every new layer."

Here one property of a single layer takes the place of this step, `Isolated s sym`: whatever other
terms `R(h) u` stand beside the motion of the layer, linear in the unknowns `u` and analytic in the
hidden state `h`, there are weights of the layer at which the solutions `(η, u)` of

  `D_q 𝓛(χ(h))[η] + R(h) u = 0`   for all `h`

form a space of dimension at most `sym + dim {u | R(h) u = 0 for all h}`. An induction over the
layers (`exists_finrank_sum_le`) then gives the bound of the paper for equation (12).

* `commonKer`: the common kernel of a family of linear maps.
* `isolated_of_freeForm`: the softmax attention and MLP layers of `HyperLatent` have the property.
* `ae_funDimOf_residualFam_of_isolated`: **Theorem 3 for abstract layers.**
-/

namespace LinearHybrid

open Matrix MeasureTheory Filter Topology HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **The common kernel** of a family of linear maps. -/
def commonKer {X U E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup E] [Module ℝ E]
    (R : X → U →ₗ[ℝ] E) : Submodule ℝ U := ⨅ x, LinearMap.ker (R x)

theorem mem_commonKer {X U E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup E] [Module ℝ E]
    {R : X → U →ₗ[ℝ] E} {u : U} : u ∈ commonKer R ↔ ∀ x, R x u = 0 := by
  simp only [commonKer, Submodule.mem_iInf, LinearMap.mem_ker]

variable {T d : Type} [Fintype T] [Fintype d]

/-- The motion of the output of a layer that reads `χ(h)`, along a direction of its weights. -/
noncomputable def motion (s : LayerSpec T d) (χ : Normalization) (q : s.Wt) (h : Matrix T d ℝ) :
    s.Wt →ₗ[ℝ] Matrix T d ℝ :=
  (fderiv ℝ (fun q' => s.out q' (χ.map h)) q).toLinearMap

/-- **A layer that can be isolated from any other terms** (see the header of this file). -/
def Isolated (s : LayerSpec T d) (sym : ℕ) : Prop :=
  ∀ χ : Normalization, χ.Pos → ∀ (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ),
    (∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ) →
    ∃ q : s.Wt, Module.finrank ℝ (commonKer fun h => (motion s χ q h).coprod (R h))
      ≤ sym + Module.finrank ℝ (commonKer R)

/-! ### Helpers for a layer behind a normalization -/

omit [Fintype T] in
/-- The normalization of a state whose rows are all equal to `e₀` has positive multiples of `e₀` as
its rows. -/
theorem exists_map_const {χ : Normalization} (hχ : χ.Pos) (e₀ : d → ℝ) :
    ∃ c : T → ℝ, (∀ t, 0 < c t) ∧
      χ.map (Matrix.of fun _ : T => e₀) = Matrix.of fun t => c t • e₀ := by
  cases χ with
  | none => exact ⟨fun _ => 1, fun _ => one_pos, funext fun _ => (one_smul ℝ e₀).symm⟩
  | rms ε =>
    have hε : 0 < ε := hχ
    have h1 : 0 ≤ (e₀ ⬝ᵥ e₀) / (Fintype.card d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (e₀ j)) (Nat.cast_nonneg _)
    exact ⟨fun _ => (Real.sqrt ((e₀ ⬝ᵥ e₀) / (Fintype.card d : ℝ) + ε))⁻¹,
      fun _ => inv_pos.2 (Real.sqrt_pos.2 (by linarith)), rfl⟩

/-- Numbers that are free at the inputs in `N` are free at the states `h` with `χ(h) ∈ N`. -/
private theorem freeOn_comp_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {χ : Normalization} (hχ : χ.Pos) {N : Set (Matrix T d ℝ)} {wf : ℝ → Matrix T d ℝ → Y}
    (h : FreeOn N wf) : FreeOn (χ.map ⁻¹' N) fun lam u => wf lam (χ.map u) := by
  intro m O hO hON S ψ hψ hz a ha ⟨x, y⟩ hxy
  -- the states `α u` of the pairs `(u, α)`, for `FreeOn.comp_normalization`
  let ρ : (Fin m → Matrix T d ℝ × (T → ℝ)) → Fin m → Matrix T d ℝ := fun p i =>
    scaleRows (p i).2 (p i).1
  have hρ : AnalyticOnNhd ℝ ρ Set.univ := by
    refine AnalyticOnNhd.pi fun i => AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun j => ?_
    let h0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Matrix T d ℝ × (T → ℝ)) i
    have h1 : AnalyticOnNhd ℝ (fun p : Fin m → Matrix T d ℝ × (T → ℝ) => (p i).2 t) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) t).comp
        ((ContinuousLinearMap.snd ℝ (Matrix T d ℝ) (T → ℝ)).comp h0)).analyticOnNhd _
    have h2 : AnalyticOnNhd ℝ (fun p : Fin m → Matrix T d ℝ × (T → ℝ) => (p i).1 t j) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t).comp
          ((ContinuousLinearMap.fst ℝ (Matrix T d ℝ) (T → ℝ)).comp h0))).analyticOnNhd _
    exact h1.mul h2
  have hρc : Continuous ρ := continuousOn_univ.1 hρ.continuousOn
  let O' : Set (Fin m → Matrix T d ℝ × (T → ℝ)) := {p | (∀ i t, 0 < (p i).2 t) ∧ ρ p ∈ O}
  have hO' : IsOpen O' := by
    have h1 : IsOpen {p : Fin m → Matrix T d ℝ × (T → ℝ) | ∀ i t, 0 < (p i).2 t} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun t =>
        isOpen_lt continuous_const
          ((continuous_apply t).comp (continuous_snd.comp (continuous_apply i)))
    exact h1.inter (hO.preimage hρc)
  have h3 := (h.comp_normalization hχ) m O' hO'
    (fun p hp i => ⟨hp.1 i, hON (ρ p) hp.2 i⟩) S (fun b q => ψ b (ρ q.1, q.2))
    (fun b hb q hq => ?_) (fun p hp => hz (ρ p) hp.2) a ha (fun i => (x i, 1), y)
  · have h4 : ρ (fun i => (x i, 1)) = x :=
      funext fun i => funext fun t => one_smul ℝ (x i t)
    simp only [h4] at h3
    exact h3 ⟨⟨fun _ _ => one_pos, h4.symm ▸ hxy.1⟩, trivial⟩
  · have h5 : AnalyticAt ℝ (fun q : (Fin m → Matrix T d ℝ × (T → ℝ)) × (Fin m → Y) => ρ q.1) q :=
      (hρ q.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl
    exact (hψ b hb (ρ q.1, q.2) ⟨hq.1.2, trivial⟩).comp_of_eq (h5.prod analyticAt_snd) rfl

/-- An analytic function of the input that vanishes at all inputs `χ(h)` vanishes everywhere. -/
theorem eq_zero_of_comp_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Normalization} (hχ : χ.Pos) {f : Matrix T d ℝ → E} (hf : AnalyticOnNhd ℝ f Set.univ)
    (h : ∀ u, f (χ.map u) = 0) (v : Matrix T d ℝ) : f v = 0 := by
  classical
  cases χ with
  | none => exact h v
  | rms ε =>
    have hopen : IsOpen (Set.range (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)) :=
      (Skips.isOpenMap_rmsNorm hχ).isOpen_range
    refine hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _)
      (Filter.eventually_of_mem (hopen.mem_nhds ⟨0, rfl⟩) ?_) (Set.mem_univ v)
    rintro _ ⟨u, rfl⟩
    exact h u

/-- **A layer with free numbers can be isolated,** if the token `t` of the scope exists: the layers
of `HyperLatent`. -/
theorem isolated_of_freeForm [DecidableEq T] {s : LayerSpec T d} {sym : ℕ} {q : s.Wt} {t : T}
    {e₀ : d → ℝ} (F : FreeForm s q t e₀ sym) : Isolated s sym := by
  intro χ hχ U _ _ _ R hR
  have hχa : AnalyticOnNhd ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) Set.univ :=
    Normalization.analyticOnNhd_map hχ
  -- the numbers of the layer are free at the states of an open set `B`
  obtain ⟨c, hc, hce⟩ := exists_map_const (T := T) hχ e₀
  obtain ⟨N, hN, hfree⟩ := F.free c hc
  have hfree' := freeOn_comp_map hχ hfree
  let B : Set (Matrix T d ℝ) := interior (χ.map ⁻¹' N)
  have hB : IsOpen B := isOpen_interior
  have hBne : B.Nonempty := ⟨Matrix.of fun _ => e₀, mem_interior_iff_mem_nhds.2
    ((hχa _ (Set.mem_univ _)).continuousAt.preimage_mem_nhds (by rw [hce]; exact hN))⟩
  -- the linear maps `P₀ η + R u + λ P₁ η`
  let Φ : ℤ → Matrix T d ℝ × (∀ t', F.Y t') → (s.Wt × U) →ₗ[ℝ] Matrix T d ℝ := fun a p =>
    if a = 0 then (F.P₀ (χ.map p.1, p.2)).coprod (R p.1) else (F.P₁ (χ.map p.1, p.2)).coprod 0
  have hΦ0 : ∀ p, Φ 0 p = (F.P₀ (χ.map p.1, p.2)).coprod (R p.1) := fun p => ite_eq_left rfl
  have hΦ1 : ∀ p, Φ 1 p = (F.P₁ (χ.map p.1, p.2)).coprod 0 := fun p => ite_eq_right one_ne_zero
  have hread : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (∀ t', F.Y t') => (χ.map p.1, p.2))
      Set.univ :=
    (hχa.comp analyticOnNhd_fst (Set.mapsTo_univ _ _)).prod analyticOnNhd_snd
  have hsum : ∀ p, ∑ a ∈ ({0, 1} : Finset ℤ), Φ a p
      = (F.P₀ (χ.map p.1, p.2) + F.P₁ (χ.map p.1, p.2)).coprod (R p.1) := by
    intro p
    rw [Finset.sum_pair zero_ne_one, hΦ0, hΦ1]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.coprod_apply, LinearMap.zero_apply]
    abel
  -- **with free numbers the solutions form a space of the dimension that is claimed**
  have hr : Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set (∀ t', F.Y t')) :
      Set (Matrix T d ℝ × (∀ t', F.Y t'))), LinearMap.ker (∑ a ∈ ({0, 1} : Finset ℤ), Φ a p) :
        Submodule ℝ (s.Wt × U)) ≤ sym + Module.finrank ℝ (commonKer R) := by
    set S : Submodule ℝ (s.Wt × U) := ⨅ p : (B ×ˢ (Set.univ : Set (∀ t', F.Y t')) :
      Set (Matrix T d ℝ × (∀ t', F.Y t'))), LinearMap.ker (∑ a ∈ ({0, 1} : Finset ℤ), Φ a p)
      with hS
    have hmem : ∀ x ∈ S, ∀ h ∈ B, ∀ y,
        (F.P₀ (χ.map h, y) + F.P₁ (χ.map h, y)) x.1 + R h x.2 = 0 := by
      intro x hx h hh y
      have h1 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h, y), hh, trivial⟩)
      rw [hsum] at h1
      exact h1
    -- it holds for all states, by analyticity
    have hall : ∀ x ∈ S, ∀ h y,
        (F.P₀ (χ.map h, y) + F.P₁ (χ.map h, y)) x.1 + R h x.2 = 0 := by
      intro x hx h y
      have han : AnalyticOnNhd ℝ (fun h => (F.P₀ (χ.map h, y) + F.P₁ (χ.map h, y)) x.1 + R h x.2)
          Set.univ := by
        refine AnalyticOnNhd.add (AnalyticOnNhd.add ?_ ?_) (hR x.2)
        · exact (F.analytic_P₀ x.1).comp (hχa.prod analyticOnNhd_const) (Set.mapsTo_univ _ _)
        · exact (F.analytic_P₁ x.1).comp (hχa.prod analyticOnNhd_const) (Set.mapsTo_univ _ _)
      obtain ⟨h₀, hh₀⟩ := hBne
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ h₀) (Filter.eventually_of_mem (hB.mem_nhds hh₀) fun h hh => hmem x hx h hh y)
        (Set.mem_univ h)
    -- the projection to the weights, and its kernel
    have h1 := (LinearMap.finrank_range_add_finrank_ker
      ((LinearMap.fst ℝ s.Wt U).domRestrict S)).symm
    have h2 : Module.finrank ℝ (LinearMap.range ((LinearMap.fst ℝ s.Wt U).domRestrict S))
        ≤ sym := by
      refine F.finrank_flat_le _ ?_
      rintro _ ⟨x, rfl⟩ v y y'
      -- the motion does not depend on the numbers at the inputs `v = χ(h)`, hence for all `v`
      have han : AnalyticOnNhd ℝ (fun v => (F.P₀ (v, y) + F.P₁ (v, y)) (x : s.Wt × U).1
          - (F.P₀ (v, y') + F.P₁ (v, y')) (x : s.Wt × U).1) Set.univ := by
        have h3 : ∀ y, AnalyticOnNhd ℝ (fun v => (F.P₀ (v, y) + F.P₁ (v, y)) (x : s.Wt × U).1)
            Set.univ := fun y => AnalyticOnNhd.add
          ((F.analytic_P₀ _).comp (analyticOnNhd_id.prod analyticOnNhd_const) (Set.mapsTo_univ _ _))
          ((F.analytic_P₁ _).comp (analyticOnNhd_id.prod analyticOnNhd_const) (Set.mapsTo_univ _ _))
        exact (h3 y).sub (h3 y')
      refine sub_eq_zero.1 (eq_zero_of_comp_map hχ han (fun h => ?_) v)
      have h4 := hall x x.2 h y
      have h5 := hall x x.2 h y'
      exact sub_eq_zero.2 (add_right_cancel (h4.trans h5.symm))
    have h3 : Module.finrank ℝ (LinearMap.ker ((LinearMap.fst ℝ s.Wt U).domRestrict S))
        ≤ Module.finrank ℝ (commonKer R) := by
      -- the elements of the kernel are the pairs `(0, u)` with `R(h) u = 0`
      let g : LinearMap.ker ((LinearMap.fst ℝ s.Wt U).domRestrict S) →ₗ[ℝ] commonKer R :=
        LinearMap.codRestrict _ ((LinearMap.snd ℝ s.Wt U).comp (S.subtype.comp
          (Submodule.subtype _))) fun x => mem_commonKer.2 fun h => by
          have h4 := hall (x : S) (x : S).2 h 0
          have h5 : ((x : S) : s.Wt × U).1 = 0 := LinearMap.mem_ker.1 x.2
          rw [h5, map_zero, zero_add] at h4
          exact h4
      refine LinearMap.finrank_le_finrank_of_injective (f := g) fun x x' h => ?_
      have h4 : ∀ x : LinearMap.ker ((LinearMap.fst ℝ s.Wt U).domRestrict S),
          ((x : S) : s.Wt × U).1 = 0 := fun x => LinearMap.mem_ker.1 x.2
      exact Subtype.ext (Subtype.ext (Prod.ext ((h4 x).trans (h4 x').symm)
        (congrArg Subtype.val h)))
    omega
  -- the coefficients are analytic
  have hΦa : ∀ a ∈ ({0, 1} : Finset ℤ), ∀ η, AnalyticOnNhd ℝ (fun p => Φ a p η)
      (B ×ˢ Set.univ) := by
    intro a ha η
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [hΦ0, LinearMap.coprod_apply]
      exact (((F.analytic_P₀ η.1).comp hread (Set.mapsTo_univ _ _)).add
        ((hR η.2).comp analyticOnNhd_fst (Set.mapsTo_univ _ _))).mono (Set.subset_univ _)
    · have ha1 : a = 1 := by simpa [ha0] using ha
      subst ha1
      simp only [hΦ1, LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
      exact ((F.analytic_P₁ η.1).comp hread (Set.mapsTo_univ _ _)).mono (Set.subset_univ _)
  -- so there is a scale at which the solutions do
  obtain ⟨lam, hle, hlam⟩ := ((FreeOn.exists_finrank_le_linearMap hB (hfree'.mono interior_subset)
    {0, 1} Φ hΦa _ hr).and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨F.scale lam q, le_trans ?_ hle⟩
  -- the solutions are images of solutions at the numbers of the layer
  let σ : (s.Wt × U) →ₗ[ℝ] (s.Wt × U) := (F.scale lam).prodMap LinearMap.id
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le σ _)
  rintro ⟨η, u⟩ hηu
  obtain ⟨η', rfl⟩ := LinearMap.injective_iff_surjective.1 (F.scale_injective lam hlam) η
  refine ⟨(η', u), (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_, rfl⟩
  have h1 := mem_commonKer.1 hηu h
  rw [Finset.sum_pair zero_ne_one, hΦ0, hΦ1, _root_.zpow_zero, one_smul, zpow_one]
  have h2 := F.fderiv_weights lam hlam (χ.map (h : Matrix T d ℝ)) η'
  have h3 : motion s χ (F.scale lam q) h (F.scale lam η') = _ := h2
  rw [LinearMap.coprod_apply, h3] at h1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coprod_apply,
    LinearMap.zero_apply, add_zero]
  rw [add_right_comm]
  exact h1

/-- The derivative of an analytic map along a fixed vector is analytic. -/
private theorem analyticOnNhd_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    (hf : AnalyticOnNhd ℝ f Set.univ) (p : E) :
    AnalyticOnNhd ℝ (fun u => fderiv ℝ f u p) Set.univ := fun u _ =>
  ((ContinuousLinearMap.apply ℝ F p).analyticAt _).comp_of_eq (hf.fderiv u (Set.mem_univ u)) rfl

/-- The motion of the output of an analytic layer is analytic in the hidden state. -/
theorem analyticOnNhd_motion {s : LayerSpec T d}
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    {χ : Normalization} (hχ : χ.Pos) (q η : s.Wt) :
    AnalyticOnNhd ℝ (fun h => motion s χ q h η) Set.univ := by
  -- it is the derivative of the layer in both arguments, along `(η, 0)`
  have h1 : ∀ h, motion s χ q h η
      = fderiv ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) (q, χ.map h) (η, 0) := by
    intro h
    have h2 : HasFDerivAt (fun q' => s.out q' (χ.map h)) _ q :=
      HasFDerivAt.comp (g := fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) q
        (hs (q, χ.map h) (Set.mem_univ _)).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (χ.map h))
    show fderiv ℝ (fun q' => s.out q' (χ.map h)) q η = _
    rw [h2.fderiv]
    rfl
  simp only [h1]
  have h2 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => ((q, χ.map h) : s.Wt × Matrix T d ℝ))
      Set.univ := analyticOnNhd_const.prod (Normalization.analyticOnNhd_map hχ)
  exact (analyticOnNhd_fderiv_apply hs (η, 0)).comp h2 (Set.mapsTo_univ _ _)

/-- **The layers of a network, one after the other:** if every layer can be isolated, there are
weights at which the solutions `((η_ℓ)_ℓ, u)` of `∑_ℓ D𝓛_ℓ(χ_ℓ(h))[η_ℓ] + R(h) u = 0` for all `h`
form a space of dimension at most `∑ sym ℓ + dim {u | R(h) u = 0 for all h}`. -/
theorem exists_finrank_sum_le {L : ℕ} (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ)) (χ : Fin L → Normalization) (hχ : ∀ ℓ, (χ ℓ).Pos)
    (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ)
    (hR : ∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ) :
    ∃ w : LayerWts κ, Module.finrank ℝ (commonKer fun h => LinearMap.coprod
        (∑ ℓ, (motion (κ ℓ) (χ ℓ) (w ℓ) h).comp
          (LinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ))
        (R h))
      ≤ ∑ ℓ, sym ℓ + Module.finrank ℝ (commonKer R) := by
  induction L generalizing U with
  | zero =>
    -- no layers: only the unknowns `u` are left
    refine ⟨fun ℓ => ℓ.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    let g : (LayerWts κ × U) →ₗ[ℝ] U := LinearMap.snd ℝ (LayerWts κ) U
    have hg : Function.Injective g := fun x y h => Prod.ext (funext fun ℓ => ℓ.elim0) h
    refine (Submodule.equivMapOfInjective g hg _).finrank_eq.trans_le (Submodule.finrank_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine mem_commonKer.2 fun h => ?_
    have h1 := mem_commonKer.1 hx h
    rw [LinearMap.coprod_apply, Finset.sum_empty, LinearMap.zero_apply, zero_add] at h1
    exact h1
  | succ L ih =>
    -- the layers after the first one, together with the other terms
    obtain ⟨w, hw⟩ := ih (fun ℓ => κ ℓ.succ) (fun ℓ => sym ℓ.succ) (fun ℓ => hκ ℓ.succ)
      (fun ℓ => hiso ℓ.succ) (fun ℓ => χ ℓ.succ) (fun ℓ => hχ ℓ.succ) U R hR
    let R' : Matrix T d ℝ → ((∀ ℓ : Fin L, (κ ℓ.succ).Wt) × U) →ₗ[ℝ] Matrix T d ℝ := fun h =>
      LinearMap.coprod (∑ ℓ, (motion (κ ℓ.succ) (χ ℓ.succ) (w ℓ) h).comp
        (LinearMap.proj (R := ℝ) (φ := fun ℓ : Fin L => (κ ℓ.succ).Wt) ℓ)) (R h)
    have hR' : ∀ u, AnalyticOnNhd ℝ (fun h => R' h u) Set.univ := by
      intro u
      simp only [R', LinearMap.coprod_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      exact (Finset.analyticOnNhd_fun_sum _ fun ℓ _ =>
        analyticOnNhd_motion (hκ ℓ.succ) (hχ ℓ.succ) (w ℓ) (u.1 ℓ)).add (hR u.2)
    -- the first layer can be isolated from them
    obtain ⟨q, hq⟩ := hiso 0 (χ 0) (hχ 0) _ R' hR'
    refine ⟨Fin.cons q w, ?_⟩
    rw [Fin.sum_univ_succ, add_assoc]
    refine le_trans ?_ (hq.trans (Nat.add_le_add_left hw _))
    -- the same space with the first layer apart from the others
    let g : (LayerWts κ × U) →ₗ[ℝ] ((κ 0).Wt × ((∀ ℓ : Fin L, (κ ℓ.succ).Wt) × U)) :=
      { toFun := fun x => (x.1 0, (fun ℓ => x.1 ℓ.succ, x.2))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : Function.Injective g := by
      intro x y h
      have h0 : x.1 0 = y.1 0 := congrArg (fun z => z.1) h
      have h1 : ∀ ℓ : Fin L, x.1 ℓ.succ = y.1 ℓ.succ := fun ℓ => congrArg (fun z => z.2.1 ℓ) h
      have h2 : x.2 = y.2 := congrArg (fun z => z.2.2) h
      exact Prod.ext (funext fun ℓ => Fin.cases h0 h1 ℓ) h2
    refine (Submodule.equivMapOfInjective g hg _).finrank_eq.trans_le (Submodule.finrank_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine mem_commonKer.2 fun h => ?_
    have h1 := mem_commonKer.1 hx h
    rw [LinearMap.coprod_apply, LinearMap.sum_apply, Fin.sum_univ_succ, add_assoc] at h1
    rw [LinearMap.coprod_apply, LinearMap.coprod_apply, LinearMap.sum_apply]
    exact h1

variable {dIn dOut : Type} [Fintype dIn] [Fintype dOut] {L : ℕ}

/-! ### Theorem 3 for abstract layers -/

/-- The parameters of a residual network with the writes multiplied by `τ`. -/
private def smallNet (κ : Fin L → LayerSpec T d) (E : Matrix dIn d ℝ) (w : LayerWts κ)
    (D : Matrix d dOut ℝ) (τ : ℝ) : NetParams d dIn dOut (LayerWts κ) :=
  (E, fun ℓ => ((w ℓ).1, τ • (w ℓ).2), D)

/-- The rescaled directions: the components at the inner weights of the layers are multiplied by
`τ⁻¹`. -/
private noncomputable def smallNetDir (κ : Fin L → LayerSpec T d) (τ : ℝ) :
    (Matrix dIn d ℝ × LayerWts κ × Matrix d dOut ℝ) →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ) where
  toFun η := (η.1, fun ℓ => (τ⁻¹ • (η.2.1 ℓ).1, (η.2.1 ℓ).2), η.2.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext (funext fun _ => Prod.ext (smul_add _ _ _) rfl) rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext (funext fun _ => Prod.ext (smul_comm _ _ _) rfl) rfl)

/-- A direction of the residual network as one of the dense network, with `Ċ = 0`. -/
private noncomputable def toDense (κ : Fin L → LayerSpec T d) :
    NetParams d dIn dOut (LayerWts κ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) where
  toFun η := (η.1, (η.2.1, 0), η.2.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext (Prod.ext rfl (add_zero (0 : ConnIdx L → ℝ)).symm) rfl)
  map_smul' c _ := Prod.ext rfl (Prod.ext (Prod.ext rfl (smul_zero c).symm) rfl)

/-- The derivative of the residual network is that of the dense network of `HyperLatent` with all
connections equal to `1`, along the directions that do not move the connections. -/
private theorem fderiv_residualFam_eq (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ₀ η : NetParams d dIn dOut (LayerWts κ))
    (x : Matrix T dIn ℝ) : fderiv ℝ (fun θ => residualFam κ χ θ x) θ₀ η
      = fderiv ℝ (fun θ => denseFam κ χ θ x) ((θ₀.1, (θ₀.2.1, 1), θ₀.2.2) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) (toDense κ η) := by
  have hline : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (p v : P),
      HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    intro P _ _ p v
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    rwa [one_smul] at h
  have h1 := ((analyticOnNhd_residualFam hκ hχ x) θ₀
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hline θ₀ η) (by rw [zero_smul, add_zero])
  have h2 : ∀ p : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)),
      HasDerivAt (fun s : ℝ => denseFam κ χ (p + s • toDense κ η) x)
        (fderiv ℝ (fun θ => denseFam κ χ θ x) p (toDense κ η)) 0 := fun p =>
    ((analyticOnNhd_denseFam hκ hχ x) p
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (hline p _) (by rw [zero_smul, add_zero])
  refine h1.unique ((h2 _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  refine (denseFam_one κ χ (θ₀ + s • η) x).symm.trans
    (congrArg (fun θ => denseFam κ χ θ x) (Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)))
  exact ((congrArg (1 + ·) (smul_zero s)).trans (add_zero (1 : ConnIdx L → ℝ))).symm

/-- The sum of the motions of all layers that read the same state `u`, equation (12). -/
private noncomputable def sumMotion (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (w : LayerWts κ) (u : Matrix T d ℝ) : LayerWts κ →ₗ[ℝ] Matrix T d ℝ :=
  (densePsi κ χ w u).comp (LinearMap.inl ℝ (LayerWts κ) (connDirs χ))

omit [Fintype T] in
private theorem sumMotion_apply (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (w : LayerWts κ)
    (u : Matrix T d ℝ) (η : LayerWts κ) : sumMotion κ χ w u η
      = ∑ ℓ, motion (κ ℓ) (χ ℓ.castSucc) (w ℓ) u (η ℓ) := by
  show ∑ k : Fin L, (fderiv ℝ (fun q => (κ k).out q ((χ k.castSucc).map u)) (w k) (η k)
    + fderiv ℝ ((κ k).out (w k)) ((χ k.castSucc).map u) (fderiv ℝ (χ k.castSucc).map u
        (connRead (connExtend (0 : ConnIdx L → ℝ)) (firstOuts κ χ w u) k.castSucc))) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : connRead (connExtend (0 : ConnIdx L → ℝ)) (firstOuts κ χ w u) k.castSucc = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : connExtend (0 : ConnIdx L → ℝ) k.castSucc j = 0 := by
      show (if h : j ≤ k.castSucc then (0 : ConnIdx L → ℝ) ⟨(k.castSucc, j), h⟩ else 0) = 0
      split_ifs <;> rfl
    rw [h1, zero_smul]
  rw [h0, map_zero, map_zero, add_zero]
  rfl

/-- **Equation (12):** if every layer can be isolated, there are weights at which the solutions of
`∑_ℓ 𝓛̇_ℓ = u Ξ` for all `u`, with `Ξ = 0` in the case (N), form a space of dimension at most the
layer symmetries. -/
private theorem exists_finrank_layerSolutions_le_of_isolated [Nonempty T]
    (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ) {χ : HiddenNorm L} (hχ : χ.Pos)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ)) : ∃ w : LayerWts κ,
      Module.finrank ℝ (layerSolutions (χ (Fin.last L)) (sumMotion κ χ w)) ≤ ∑ ℓ, sym ℓ := by
  classical
  -- the other terms: `-u Ξ` without normalization, none under pre-RMSNorm
  obtain ⟨U, _, _, _, R, hR, hker, hsol⟩ : ∃ (U : Type) (_ : NormedAddCommGroup U)
      (_ : NormedSpace ℝ U) (_ : FiniteDimensional ℝ U) (R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ),
      (∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ) ∧ Module.finrank ℝ (commonKer R) = 0 ∧
      ∀ Ξ : Matrix d d ℝ, (χ (Fin.last L) ≠ .none → Ξ = 0) → ∃ u, ∀ h, R h u = -(h * Ξ) := by
    by_cases hN : χ (Fin.last L) = .none
    · let R : Matrix T d ℝ → Matrix d d ℝ →ₗ[ℝ] Matrix T d ℝ := fun h =>
        { toFun := fun Ξ => -(h * Ξ)
          map_add' := fun Ξ Ξ' => by rw [Matrix.mul_add, neg_add]
          map_smul' := fun c Ξ => by rw [Matrix.mul_smul, RingHom.id_apply, smul_neg] }
      refine ⟨Matrix d d ℝ, inferInstance, inferInstance, inferInstance, R, fun Ξ => ?_, ?_,
        fun Ξ _ => ⟨Ξ, fun h => rfl⟩⟩
      · exact (Skips.analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const).neg
      · suffices h0 : commonKer R = ⊥ by rw [h0, finrank_bot]
        refine (Submodule.eq_bot_iff _).2 fun Ξ hΞ => ?_
        -- at the state whose rows are the unit row `i`, `u Ξ` has the row `i` of `Ξ`
        obtain ⟨t⟩ := ‹Nonempty T›
        ext i j
        have h1 : -((Matrix.of fun _ : T => (Pi.single i 1 : d → ℝ)) * Ξ) = 0 :=
          mem_commonKer.1 hΞ _
        have h2 := congrFun (congrFun (neg_eq_zero.1 h1) t) j
        rw [Matrix.mul_apply_eq_vecMul] at h2
        have h3 : ((Pi.single i 1 : d → ℝ) ᵥ* Ξ) j = 0 := h2
        rwa [Matrix.single_one_vecMul] at h3
    · refine ⟨Fin 0 → ℝ, inferInstance, inferInstance, inferInstance, fun _ => 0,
        fun u => analyticOnNhd_const, ?_, fun Ξ hΞ => ⟨0, fun h => ?_⟩⟩
      · exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp))
      · rw [hΞ hN, Matrix.mul_zero, neg_zero, LinearMap.zero_apply]
  obtain ⟨w, hw⟩ := exists_finrank_sum_le κ sym hκ hiso (fun ℓ => χ ℓ.castSucc)
    (fun ℓ => hχ ℓ.castSucc) U R hR
  rw [hker, add_zero] at hw
  refine ⟨w, le_trans ?_ hw⟩
  -- every solution is the first component of a pair `(η, u)`
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_map_le (LinearMap.fst ℝ (LayerWts κ) U) _)
  rintro η ⟨Ξ, hΞ0, hΞ⟩
  obtain ⟨u, hu⟩ := hsol Ξ hΞ0
  refine ⟨(η, u), mem_commonKer.2 fun h => ?_, rfl⟩
  rw [LinearMap.coprod_apply, hu, LinearMap.sum_apply, ← hΞ, sumMotion_apply]
  exact add_neg_cancel _

/-- **The limit of the rescaled derivatives** as the writes tend to zero. -/
private noncomputable def limitMap (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (E : Matrix dIn d ℝ) (w : LayerWts κ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    (Matrix dIn d ℝ × LayerWts κ × Matrix d dOut ℝ) →ₗ[ℝ] Matrix T dOut ℝ where
  toFun η := fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (x * E)
    (x * η.1 + sumMotion κ χ w (x * E) η.2.1) * D + (χ (Fin.last L)).map (x * E) * η.2.2
  map_add' η η' := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (x * E)
        (x * (η.1 + η'.1) + sumMotion κ χ w (x * E) (η.2.1 + η'.2.1)) * D
      + (χ (Fin.last L)).map (x * E) * (η.2.2 + η'.2.2) = _
    rw [Matrix.mul_add, map_add (sumMotion κ χ w (x * E)), add_add_add_comm, map_add,
      Matrix.add_mul, Matrix.mul_add, add_add_add_comm]
  map_smul' c η := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (x * E)
        (x * (c • η.1) + sumMotion κ χ w (x * E) (c • η.2.1)) * D
      + (χ (Fin.last L)).map (x * E) * (c • η.2.2) = _
    rw [Matrix.mul_smul, map_smul, ← smul_add, map_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, RingHom.id_apply]

/-- **Theorem 3 for abstract layers:** if every layer has at least `sym ℓ` symmetries and can be
isolated up to `sym ℓ` symmetries, then at almost all weights the functional dimension of the
residual network is the number of parameters minus `d²` (`d (d - 1)/2` under pre-RMSNorm) minus the
layer symmetries. -/
theorem ae_funDimOf_residualFam_of_isolated [Nonempty T] (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) (χ : HiddenNorm L) (hχ : χ.Pos) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam κ χ) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- weights of the layers for equation (12), and ends of rank `d`
  obtain ⟨w, hw⟩ := exists_finrank_layerSolutions_le_of_isolated κ sym hχ hκ hiso
  obtain ⟨E, hE⟩ := (generically_rank_eq_card hIn).exists_mem
  obtain ⟨D', hD'⟩ := (generically_rank_eq_card hOut).exists_mem
  obtain ⟨D, hD⟩ : ∃ D : Matrix d dOut ℝ, D.rank = Fintype.card d :=
    ⟨D'ᵀ, by rw [Matrix.rank_transpose, hD']⟩
  -- small writes: the derivative along the rescaled directions converges
  have hlimit : ∀ (x : Matrix T dIn ℝ) (η : Matrix dIn d ℝ × LayerWts κ × Matrix d dOut ℝ),
      Tendsto (fun τ => fderiv ℝ (fun θ => residualFam κ χ θ x) (smallNet κ E w D τ)
        (smallNetDir κ τ η)) (𝓝[≠] 0) (𝓝 (limitMap κ χ E w D x η)) := by
    intro x η
    have h1 := tendsto_fderiv_denseFam κ hκ hχ E w D x (η.1, (η.2.1, 0), η.2.2)
    refine h1.congr fun τ => ?_
    rw [fderiv_residualFam_eq κ hκ hχ]
    refine congrArg (fderiv ℝ (fun θ => denseFam κ χ θ x) (smallPoint κ E w D τ)) ?_
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl (funext fun q => ?_)) rfl)
    exact mul_zero _
  obtain ⟨τ, hτ, hτ0⟩ := ((eventually_finrank_comap_flatOf_le (residualFam κ χ)
    (smallNet κ E w D) (smallNetDir κ) (limitMap κ χ E w D) hlimit).and
      self_mem_nhdsWithin).exists
  -- the ends: the directions with limit `0` are given by `𝔤` and by solutions of (12)
  have hlim : Module.finrank ℝ (⨅ x, LinearMap.ker (limitMap κ χ E w D x) : Submodule ℝ _)
      ≤ χ.dim (Fintype.card d) + Module.finrank ℝ
        (layerSolutions (χ (Fin.last L)) (sumMotion κ χ w)) := by
    rw [← χ.dim_get (Fin.last L)]
    refine finrank_ends_le (hχ (Fin.last L)) hE hD one_pos (sumMotion κ χ w)
      (fun hN η => densePsi_bounded κ hκ hχ (mt (χ.get_eq_none_iff _).2 hN) w (η, 0)) _
      fun η hη x => ?_
    simp only [one_smul]
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
  -- so the flat directions at this `τ` have at most the claimed dimension
  have h0 : Module.finrank ℝ (flatOf (residualFam κ χ) (smallNet κ E w D τ))
      ≤ χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ := by
    have hle : flatOf (residualFam κ χ) (smallNet κ E w D τ)
        ≤ ((flatOf (residualFam κ χ) (smallNet κ E w D τ)).comap (smallNetDir κ τ)).map
            (smallNetDir κ τ) := by
      intro η hη
      have hτ' : τ ≠ 0 := hτ0
      have h1 : smallNetDir κ τ (η.1, fun ℓ => (τ • (η.2.1 ℓ).1, (η.2.1 ℓ).2), η.2.2) = η :=
        Prod.ext rfl (Prod.ext (funext fun ℓ => Prod.ext (inv_smul_smul₀ hτ' _) rfl) rfl)
      exact ⟨_, by rw [SetLike.mem_coe, Submodule.mem_comap, h1]; exact hη, h1⟩
    calc _ ≤ _ := Submodule.finrank_mono hle
      _ ≤ _ := Submodule.finrank_map_le _ _
      _ ≤ _ := hτ
      _ ≤ _ := hlim
      _ ≤ _ := Nat.add_le_add_left hw _
  have h1 := funDimOf_add_finrank_flatOf (residualFam κ χ) (smallNet κ E w D τ) fun x =>
    (analyticOnNhd_residualFam hκ hχ x _ (Set.mem_univ _)).differentiableAt
  -- the outputs are analytic in the weights, so the same bound holds for almost all weights
  filter_upwards [ae_funDimOf_residualFam_le κ sym χ hχ hIn hsym μ,
    ae_funDimOf_ge μ (residualFam κ χ) (analyticOnNhd_residualFam hκ hχ)
      (smallNet κ E w D τ)] with θ h2 h3
  omega

end LinearHybrid
