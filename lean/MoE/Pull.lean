import LinearHybrid.General.Chained
import LinearHybrid.General.Isolated

/-!
# Layers with the same map and more weights

A layer `s` may have weights that its map does not use, for instance the hidden units of an expert
that is never selected. Then its map is that of a layer `s'` at the weights `e q`, with a linear map
`e` from the weights of `s` onto those of `s'`: `s.out q v = s'.out (e q) v`. Every direction in the
kernel of `e` is flat. So the properties that the network theorems use pass from `s'` to `s`, with
`dim ker e` more symmetries.

* `hasSymmetries_of_surjective`, `isolated_of_surjective`, `chained_of_surjective`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d] {s s' : LayerSpec T d}

/-- A space that a linear map takes into `S` has at most the dimension of `S` plus that of the
kernel. -/
theorem finrank_le_add_ker {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (Λ : V →ₗ[ℝ] W) {S : Submodule ℝ V}
    {S' : Submodule ℝ W} (h : ∀ x ∈ S, Λ x ∈ S') {k : ℕ}
    (hk : Module.finrank ℝ (LinearMap.ker Λ) ≤ k) :
    Module.finrank ℝ S ≤ Module.finrank ℝ S' + k := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Λ.domRestrict S)
  have h2 : Module.finrank ℝ (LinearMap.range (Λ.domRestrict S)) ≤ Module.finrank ℝ S' :=
    Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact h x x.2)
  have h3 : Module.finrank ℝ (LinearMap.ker (Λ.domRestrict S))
      ≤ Module.finrank ℝ (LinearMap.ker Λ) := by
    let g : LinearMap.ker (Λ.domRestrict S) →ₗ[ℝ] LinearMap.ker Λ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun x y hxy => ?_
    have h4 : (g x : V) = g y := by rw [hxy]
    exact Subtype.ext (Subtype.ext h4)
  omega

/-- The motion of the output of `s` is that of `s'` along `e η`. -/
theorem fderiv_out_pull
    (hs : AnalyticOnNhd ℝ (fun p : s'.Wt × Matrix T d ℝ => s'.out p.1 p.2) Set.univ)
    (e : s.Wt →ₗ[ℝ] s'.Wt) (he : ∀ q v, s.out q v = s'.out (e q) v) (q η : s.Wt)
    (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' => s.out q' v) q η = fderiv ℝ (fun q' => s'.out q' v) (e q) (e η) := by
  have h1 : DifferentiableAt ℝ (fun q' => s'.out q' v) (e q) :=
    ((hs (e q, v) (Set.mem_univ _)).comp_of_eq (f := fun q' : s'.Wt => (q', v))
      (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
  have h2 : (fun q' => s.out q' v)
      = (fun q' => s'.out q' v) ∘ (LinearMap.toContinuousLinearMap e) :=
    funext fun q' => he q' v
  rw [h2]
  have h3 := (HasFDerivAt.comp q (g := fun q' => s'.out q' v) h1.hasFDerivAt
    (LinearMap.toContinuousLinearMap e).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h3 η

/-- **The symmetries of a layer with unused weights:** those of `s'` and the kernel of `e`. -/
theorem hasSymmetries_of_surjective {sym k : ℕ} (h : s'.HasSymmetries sym) (e : s.Wt →ₗ[ℝ] s'.Wt)
    (hsurj : Function.Surjective e) (he : ∀ q v, s.out q v = s'.out (e q) v)
    (hk : k ≤ Module.finrank ℝ (LinearMap.ker e)) : s.HasSymmetries (sym + k) := by
  refine ⟨?_, ?_, fun q => ?_⟩
  · have h1 : (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2)
        = (fun p : s'.Wt × Matrix T d ℝ => s'.out p.1 p.2) ∘
          ((LinearMap.toContinuousLinearMap e).prodMap (ContinuousLinearMap.id ℝ (Matrix T d ℝ))) :=
      funext fun p => he p.1 p.2
    rw [h1]
    exact h.analytic.comp (ContinuousLinearMap.analyticOnNhd _ _) (Set.mapsTo_univ _ _)
  · refine (h.generic_flat.comp_linearMap (LinearMap.toContinuousLinearMap e) hsurj).mono
      fun q hq => ?_
    obtain ⟨V, hV, hflat⟩ := hq
    refine ⟨V.comap e, ?_, fun η hη v => ?_⟩
    · -- `dim e⁻¹(V) = dim V + dim ker e`
      have h1 := LinearMap.finrank_range_add_finrank_ker (e.domRestrict (V.comap e))
      have h2 : Module.finrank ℝ V
          ≤ Module.finrank ℝ (LinearMap.range (e.domRestrict (V.comap e))) :=
        Submodule.finrank_mono fun y hy => by
          obtain ⟨x, rfl⟩ := hsurj y
          exact ⟨⟨x, hy⟩, rfl⟩
      have h3 : Module.finrank ℝ (LinearMap.ker e)
          ≤ Module.finrank ℝ (LinearMap.ker (e.domRestrict (V.comap e))) := by
        let g : LinearMap.ker e →ₗ[ℝ] LinearMap.ker (e.domRestrict (V.comap e)) :=
          { toFun := fun x => ⟨⟨x.1, by
                show e x.1 ∈ V
                rw [LinearMap.mem_ker.1 x.2]
                exact V.zero_mem⟩, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact LinearMap.finrank_le_finrank_of_injective (f := g) fun x y hxy =>
          Subtype.ext (congrArg (fun z => z.1.1) hxy)
      omega
    · rw [fderiv_out_pull h.analytic e he]
      exact hflat _ hη v
  · obtain ⟨ρ, hρ⟩ := h.changeOfBasis (e q)
    obtain ⟨r, hr⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
    refine ⟨r ∘ₗ ρ, fun Y v => ?_⟩
    have h1 : e ((r ∘ₗ ρ) Y) = ρ Y := DFunLike.congr_fun hr (ρ Y)
    have h2 : s.out q = s'.out (e q) := funext fun v => he q v
    rw [fderiv_out_pull h.analytic e he, h1, h2]
    exact hρ Y v

/-- **A layer with unused weights can be isolated,** if the layer without them can. -/
theorem isolated_of_surjective {sym k : ℕ} (h : Isolated s' sym)
    (hs : AnalyticOnNhd ℝ (fun p : s'.Wt × Matrix T d ℝ => s'.out p.1 p.2) Set.univ)
    (e : s.Wt →ₗ[ℝ] s'.Wt) (hsurj : Function.Surjective e)
    (he : ∀ q v, s.out q v = s'.out (e q) v) (hk : Module.finrank ℝ (LinearMap.ker e) ≤ k) :
    Isolated s (sym + k) := by
  intro χ hχ U _ _ _ R hR
  obtain ⟨q', hq'⟩ := h χ hχ U R hR
  obtain ⟨q, rfl⟩ := hsurj q'
  refine ⟨q, ?_⟩
  let Λ : (s.Wt × U) →ₗ[ℝ] (s'.Wt × U) := e.prodMap LinearMap.id
  have h1 : Module.finrank ℝ (LinearMap.ker Λ) ≤ k := by
    let g : LinearMap.ker Λ →ₗ[ℝ] LinearMap.ker e :=
      { toFun := fun x => ⟨x.1.1, congrArg Prod.fst (LinearMap.mem_ker.1 x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine (LinearMap.finrank_le_finrank_of_injective (f := g) fun x y hxy => ?_).trans hk
    have e1 : x.1.1 = y.1.1 := congrArg Subtype.val hxy
    have e2 : x.1.2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 x.2)
    have e3 : y.1.2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 y.2)
    exact Subtype.ext (Prod.ext e1 (e2.trans e3.symm))
  have h2 := finrank_le_add_ker Λ (S := commonKer fun h => (motion s χ q h).coprod (R h))
    (S' := commonKer fun h => (motion s' χ (e q) h).coprod (R h)) (fun x hx => by
      refine mem_commonKer.2 fun h => ?_
      have h3 := mem_commonKer.1 hx h
      rw [← h3]
      show fderiv ℝ (fun q' => s'.out q' (χ.map h)) (e q) (e x.1) + R h x.2
        = fderiv ℝ (fun q' => s.out q' (χ.map h)) q x.1 + R h x.2
      rw [fderiv_out_pull hs e he]) h1
  omega

/-- **The same for the step of the proof for networks without skips.** -/
theorem chained_of_surjective {sym k : ℕ} (h : Chained s' sym)
    (hs : AnalyticOnNhd ℝ (fun p : s'.Wt × Matrix T d ℝ => s'.out p.1 p.2) Set.univ)
    (e : s.Wt →ₗ[ℝ] s'.Wt) (hsurj : Function.Surjective e)
    (he : ∀ q v, s.out q v = s'.out (e q) v) (hk : Module.finrank ℝ (LinearMap.ker e) ≤ k) :
    Chained s (sym + k) := by
  intro χ hχ r hr hreg
  obtain ⟨q', hq'r, hq'p⟩ := h χ hχ r hr hreg
  obtain ⟨q, rfl⟩ := hsurj q'
  have hout : s.out q = s'.out (e q) := funext fun v => he q v
  have hB : (r.before s χ q).B = (r.before s' χ (e q)).B := by
    funext h
    show r.B (s.out q (χ.map h)) = r.B (s'.out (e q) (χ.map h))
    rw [hout]
  refine ⟨q, ?_, ?_⟩
  · obtain ⟨h₀, hh₀⟩ := hq'r
    refine ⟨h₀, ?_⟩
    have h1 : fderiv ℝ (r.before s χ q).B h₀ = fderiv ℝ (r.before s' χ (e q)).B h₀ :=
      congrArg (fun B : Matrix T d ℝ → r.Y => fderiv ℝ B h₀) hB
    intro x y hxy
    exact hh₀ ((DFunLike.congr_fun h1 x).symm.trans (hxy.trans (DFunLike.congr_fun h1 y)))
  · let Λ : (Matrix d d ℝ × (s.Wt × r.U)) →ₗ[ℝ] (Matrix d d ℝ × (s'.Wt × r.U)) :=
      LinearMap.id.prodMap (e.prodMap LinearMap.id)
    have h1 : Module.finrank ℝ (LinearMap.ker Λ) ≤ k := by
      let g : LinearMap.ker Λ →ₗ[ℝ] LinearMap.ker e :=
        { toFun := fun x => ⟨x.1.2.1, by
            have e1 : Λ x.1 = 0 := LinearMap.mem_ker.1 x.2
            have e2 : (Λ x.1).2.1 = 0 := by rw [e1]; rfl
            exact e2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine (LinearMap.finrank_le_finrank_of_injective (f := g) fun x y hxy => ?_).trans hk
      have e1 : x.1.2.1 = y.1.2.1 := congrArg Subtype.val hxy
      have e2 : x.1.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 x.2)
      have e3 : y.1.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 y.2)
      have e4 : x.1.2.2 = 0 := congrArg (fun z => z.2.2) (LinearMap.mem_ker.1 x.2)
      have e5 : y.1.2.2 = 0 := congrArg (fun z => z.2.2) (LinearMap.mem_ker.1 y.2)
      exact Subtype.ext (Prod.ext (e2.trans e3.symm) (Prod.ext e1 (e4.trans e5.symm)))
    have h2 : Module.finrank ℝ (r.before s χ q).pairs
        ≤ Module.finrank ℝ (r.before s' χ (e q)).pairs + k :=
      finrank_le_add_ker Λ (S := (r.before s χ q).pairs) (S' := (r.before s' χ (e q)).pairs)
        (fun x hx h => by
          have h3 : fderiv ℝ (fun h' => r.B (s.out q (χ.map h'))) h (h * x.1)
            + (fderiv ℝ r.B (s.out q (χ.map h)) (fderiv ℝ (fun q' => s.out q' (χ.map h)) q x.2.1)
              + r.R (s.out q (χ.map h)) x.2.2) = 0 := hx h
          rw [fderiv_out_pull hs e he, hout] at h3
          exact h3) h1
    omega

end MoE
