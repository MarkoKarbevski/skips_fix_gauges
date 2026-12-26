import HyperLatent.General.Families
import SkipsLean.Generic.LevelSetOrbit

/-!
# Local identifiability of a family of functions

Paper, Appendix E, "Local identifiability": "By Karbevski and Mijoski (2026, Appendix F), near
almost all weights `θ` the weights with the function of `θ` form a submanifold whose dimension is
`Params` minus the functional dimension. The maps of this paper near the identity […] already give a
submanifold of this dimension. So no other weights near `θ` have the same function."

* `exists_mem_orbit_of_fam_eq`: this conclusion for any analytic family `F` of functions, at a
  parameter `θ₀` through which a family `Φ` of parameters with the same function passes, if the
  number of parameters of `Φ` is that of `F` minus the functional dimension at `θ₀`.
* `exists_mem_orbit_of_finrank_le`: the same, with the inequality that the proof uses.
-/

namespace HyperLatent

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {T dIn dOut : Type*} [Fintype T] [Fintype dOut]

/-- **No other parameters near `θ₀` have the function of `θ₀`,** from an inequality: let the outputs
of `F` be analytic in the parameters, let `Φ` pass through `θ₀ = Φ 0` with an injective strict
derivative at `0`, and let `F (Φ m) = F θ₀` for the `m` near `0`. If the functional dimension of `F`
at `θ₀` is at least `dim P - dim M`, then every `θ'` near `θ₀` with `F θ' = F θ₀` is `Φ m` for some
`m` in the neighborhood `V` of `0`. -/
theorem exists_mem_orbit_of_finrank_le {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ}
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) {θ₀ : P} {Φ : M → P} {Φ' : M →L[ℝ] P}
    (hΦ : HasStrictFDerivAt Φ Φ' 0) (hΦ0 : Φ 0 = θ₀) (hinj : Function.Injective Φ')
    (hconst : ∀ᶠ m in 𝓝 (0 : M), F (Φ m) = F θ₀)
    (hdim : Module.finrank ℝ P ≤ Skips.funDimOf F θ₀ + Module.finrank ℝ M)
    {V : Set M} (hV : V ∈ 𝓝 (0 : M)) :
    ∀ᶠ θ' in 𝓝 θ₀, F θ' = F θ₀ → ∃ m ∈ V, Φ m = θ' := by
  -- the functional dimension is the rank on some batch `X`
  obtain ⟨n, X, hX⟩ : ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), Skips.funDimOf F θ₀
      = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ₀).toLinearMap) :=
    Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), r = Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ₀).toLinearMap)})
      ⟨_, 0, fun i => i.elim0, rfl⟩
      ⟨Module.finrank ℝ P, by rintro _ ⟨n, X, rfl⟩; exact LinearMap.finrank_range_le _⟩
  -- the outputs on the batch are strictly differentiable at `θ₀`
  have hG : HasStrictFDerivAt (fun q : P => fun i : Fin n => F q (X i))
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ₀) θ₀ :=
    (AnalyticAt.pi fun i => hF (X i) θ₀ (Set.mem_univ θ₀)).hasStrictFDerivAt
  have hconst' : ∀ᶠ m in 𝓝 (0 : M), (fun i : Fin n => F (Φ m) (X i)) = fun i => F θ₀ (X i) :=
    hconst.mono fun m hm => by simp only [hm]
  -- the kernel of the Jacobian contains the directions `Φ' m`, so it has the dimension of `M`
  have hker : LinearMap.range Φ'.toLinearMap ≤ LinearMap.ker
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ₀).toLinearMap := by
    rintro _ ⟨m, rfl⟩
    have h1 : HasFDerivAt (fun m => fun i : Fin n => F (Φ m) (X i))
        ((fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ₀).comp Φ') 0 :=
      HasFDerivAt.comp (g := fun q : P => fun i : Fin n => F q (X i)) (0 : M)
        (hΦ0.symm ▸ hG.hasFDerivAt) hΦ.hasFDerivAt
    have h2 : HasFDerivAt (fun m => fun i : Fin n => F (Φ m) (X i))
        (0 : M →L[ℝ] Fin n → Matrix T dOut ℝ) 0 :=
      (hasFDerivAt_const (fun i : Fin n => F θ₀ (X i)) (0 : M)).congr_of_eventuallyEq hconst'
    exact DFunLike.congr_fun (h1.unique h2) m
  have h1 := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj (f := Φ'.toLinearMap) hinj] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ₀).toLinearMap
  -- the family has the dimension of the level set on the batch, so it fills it near `θ₀`
  obtain ⟨U, hU, hUV⟩ := Skips.exists_mem_orbit_of_level_set hG hΦ hΦ0 hinj hconst'
    (by omega) V hV
  filter_upwards [hU] with θ' hθ' hFθ'
  exact hUV θ' hθ' (by simp only [hFθ'])

/-- **No other parameters near `θ₀` have the function of `θ₀`:** let the outputs of `F` be analytic
in the parameters, let `Φ` pass through `θ₀ = Φ 0` with an injective strict derivative at `0`, and
let `F (Φ m) = F θ₀` for the `m` near `0`. If the functional dimension of `F` at `θ₀` is
`dim P - dim M`, then every `θ'` near `θ₀` with `F θ' = F θ₀` is `Φ m` for some `m` in the
neighborhood `V` of `0`. -/
theorem exists_mem_orbit_of_fam_eq {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ}
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) {θ₀ : P} {Φ : M → P} {Φ' : M →L[ℝ] P}
    (hΦ : HasStrictFDerivAt Φ Φ' 0) (hΦ0 : Φ 0 = θ₀) (hinj : Function.Injective Φ')
    (hconst : ∀ᶠ m in 𝓝 (0 : M), F (Φ m) = F θ₀)
    (hdim : Skips.funDimOf F θ₀ + Module.finrank ℝ M = Module.finrank ℝ P)
    {V : Set M} (hV : V ∈ 𝓝 (0 : M)) :
    ∀ᶠ θ' in 𝓝 θ₀, F θ' = F θ₀ → ∃ m ∈ V, Φ m = θ' :=
  exists_mem_orbit_of_finrank_le hF hΦ hΦ0 hinj hconst hdim.ge hV

end HyperLatent
