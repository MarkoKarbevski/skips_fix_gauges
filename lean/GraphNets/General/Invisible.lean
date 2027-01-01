import GraphNets.General.FunDim

/-!
# Directions that the outputs do not see

The proofs of the paper remove redundant parameters with moves that keep all outputs, such as
another basis of a state. Every move gives curves in the space of the parameters along which the
outputs stay the same, and the velocity of such a curve lies in the kernel of every Jacobian. So it
is enough to count these velocities.

* `invisible F θ`: the directions in which the outputs do not change to first order, for all inputs.
* `funDim_add_finrank_invisible_le`: the functional dimension and the dimension of this space add up
  to at most the number of parameters.
* `mem_invisible_of_curve`, `mem_invisible_of_line`: velocities of curves that keep the outputs.
* `funDim_add_le_of_injective`: if a linear injective map from `V` takes its values in this space,
  at least `dim V` parameters are redundant.
* `le_redundant_of_injective`: the same bound for the number of redundant parameters.
-/

namespace GraphNets

open Filter Topology

variable {P X Y V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup V] [Module ℝ V]

/-- **The directions that the outputs do not see** at the parameters `θ`: the common kernel of the
Jacobians for all finite batches of inputs. -/
noncomputable def invisible (F : P → X → Y) (θ : P) : Submodule ℝ P :=
  ⨅ (n : ℕ) (x : Fin n → X),
    LinearMap.ker (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ).toLinearMap

theorem mem_invisible {F : P → X → Y} {θ η : P} : η ∈ invisible F θ ↔
    ∀ (n : ℕ) (x : Fin n → X), fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ η = 0 := by
  simp only [invisible, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- The functional dimension and the number of invisible directions add up to at most the number of
parameters. -/
theorem funDim_add_finrank_invisible_le [FiniteDimensional ℝ P] (F : P → X → Y) (θ : P) :
    funDim F θ + Module.finrank ℝ (invisible F θ) ≤ Module.finrank ℝ P := by
  have h0 := Submodule.finrank_le (invisible F θ)
  have h : funDim F θ ≤ Module.finrank ℝ P - Module.finrank ℝ (invisible F θ) := by
    refine funDim_le fun n x => ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ).toLinearMap
    have h2 : Module.finrank ℝ (invisible F θ) ≤ _ :=
      Submodule.finrank_mono (iInf₂_le (f := fun (n : ℕ) (x : Fin n → X) =>
        LinearMap.ker (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ).toLinearMap) n x)
    unfold jacobianRank
    omega
  omega

/-- **The velocity of a curve that keeps all outputs is invisible.** -/
theorem mem_invisible_of_curve {F : P → X → Y} {θ η : P} (γ : ℝ → P) (h0 : γ 0 = θ)
    (hγ : HasDerivAt γ η 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, F (γ t) x = F θ x) :
    η ∈ invisible F θ := by
  refine mem_invisible.2 fun n x => ?_
  by_cases hf : DifferentiableAt ℝ (fun q => fun i : Fin n => F q (x i)) θ
  swap
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl
  have h1 : HasDerivAt (fun t => fun i : Fin n => F (γ t) (x i))
      (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ η) 0 := by
    have h2 := (h0.symm ▸ hf.hasFDerivAt : HasFDerivAt (fun q => fun i : Fin n => F q (x i))
      (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ) (γ 0))
    exact h2.comp_hasDerivAt (0 : ℝ) hγ
  have h3 : (fun t => fun i : Fin n => F (γ t) (x i)) =ᶠ[𝓝 0] fun _ => fun i => F θ (x i) :=
    h.mono fun t ht => funext fun i => ht (x i)
  exact h1.unique ((hasDerivAt_const (0 : ℝ) fun i : Fin n => F θ (x i)).congr_of_eventuallyEq h3)

/-- A direction along which all outputs stay the same is invisible. -/
theorem mem_invisible_of_line {F : P → X → Y} {θ η : P}
    (h : ∀ (t : ℝ) (x : X), F (θ + t • η) x = F θ x) : η ∈ invisible F θ := by
  refine mem_invisible_of_curve (fun t : ℝ => θ + t • η) (by simp) ?_ (Eventually.of_forall h)
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ

/-- **Counting invisible directions.** -/
theorem funDim_add_le_of_injective [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] {F : P → X → Y}
    {θ : P} (T : V →ₗ[ℝ] P) (hT : Function.Injective T) (h : ∀ v, T v ∈ invisible F θ) :
    funDim F θ + Module.finrank ℝ V ≤ Module.finrank ℝ P := by
  have h1 : Module.finrank ℝ V ≤ Module.finrank ℝ (invisible F θ) := by
    rw [← LinearMap.finrank_range_of_inj hT]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    exact h v
  have h2 := funDim_add_finrank_invisible_le F θ
  omega

/-- The same bound for the number of redundant parameters. -/
theorem le_redundant_of_injective [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] {F : P → X → Y}
    {θ : P} (T : V →ₗ[ℝ] P) (hT : Function.Injective T) (h : ∀ v, T v ∈ invisible F θ) :
    Module.finrank ℝ V ≤ redundant F θ := by
  have := funDim_add_le_of_injective T hT h
  rw [redundant]
  omega

end GraphNets
