import GraphNets.General.FunDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Softmax at every node, and networks whose scores lie in a space

* `softmax`: the probabilities `exp z_k / ∑ exp z_j` of the classes at every node.
* `dof f θ`: the degrees of freedom of a network that is only used on one graph. Its output is then
  one table `f θ` with a row for every node, and `dof` is its functional dimension
  (`dof_eq_finrank`).
* `dof_le_of_scores`: if the scores before the softmax always lie in a space `V`, and the score of
  one class is `0`, the network has at most `dim V` degrees of freedom.
* `dof_eq_of_scores`: for differentiable scores it has as many as the scores.
-/

namespace GraphNets

open Filter Topology

variable {P ν κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype κ]

/-- The probabilities of the classes `κ` at every node `v`. -/
noncomputable def softmax (z : ν → κ → ℝ) : ν → κ → ℝ :=
  fun v k => Real.exp (z v k) / ∑ j, Real.exp (z v j)

theorem sum_exp_pos [Nonempty κ] (z : κ → ℝ) : 0 < ∑ j, Real.exp (z j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem softmax_pos [Nonempty κ] (z : ν → κ → ℝ) (v : ν) (k : κ) : 0 < softmax z v k :=
  div_pos (Real.exp_pos _) (sum_exp_pos _)

/-- The probabilities of a node add up to `1`. -/
theorem sum_softmax [Nonempty κ] (z : ν → κ → ℝ) (v : ν) : ∑ k, softmax z v k = 1 := by
  simp only [softmax]
  rw [← Finset.sum_div, div_self (sum_exp_pos _).ne']

/-- The softmax does not change if a number is added to all scores of a node. -/
theorem softmax_add_const (z : ν → κ → ℝ) (c : ν → ℝ) :
    softmax (fun v k => z v k + c v) = softmax z := by
  funext v k
  simp only [softmax, Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- The scores that belong to given probabilities, with the score `0` for the class `k₀`. -/
noncomputable def scores (k₀ : κ) (p : ν → κ → ℝ) : ν → κ → ℝ :=
  fun v k => Real.log (p v k) - Real.log (p v k₀)

theorem scores_softmax [Nonempty κ] (k₀ : κ) (z : ν → κ → ℝ) (v : ν) (k : κ) :
    scores k₀ (softmax z) v k = z v k - z v k₀ := by
  have h := (sum_exp_pos (z v)).ne'
  rw [scores, softmax, softmax, Real.log_div (Real.exp_pos _).ne' h,
    Real.log_div (Real.exp_pos _).ne' h, Real.log_exp, Real.log_exp]
  ring

theorem scores_softmax_of_zero [Nonempty κ] {k₀ : κ} {z : ν → κ → ℝ} (h : ∀ v, z v k₀ = 0) :
    scores k₀ (softmax z) = z := by
  funext v k
  rw [scores_softmax, h v, sub_zero]

variable [Fintype ν]

theorem differentiable_softmax [Nonempty κ] :
    Differentiable ℝ (softmax : (ν → κ → ℝ) → ν → κ → ℝ) := by
  refine differentiable_pi.2 fun v => differentiable_pi.2 fun k => ?_
  have h1 : ∀ j : κ, Differentiable ℝ fun z : ν → κ → ℝ => Real.exp (z v j) := fun j => by fun_prop
  have h2 : Differentiable ℝ fun z : ν → κ → ℝ => ∑ j, Real.exp (z v j) :=
    Differentiable.fun_sum fun j _ => h1 j
  have h3 : ∀ z : ν → κ → ℝ, (∑ j, Real.exp (z v j)) ≠ 0 := fun z => (sum_exp_pos (z v)).ne'
  intro z
  have h4 := (h1 k z).fun_mul ((h2 z).fun_inv (h3 z))
  simpa only [softmax, div_eq_mul_inv] using h4

theorem differentiableAt_scores (k₀ : κ) {p : ν → κ → ℝ} (h : ∀ v k, 0 < p v k) :
    DifferentiableAt ℝ (scores k₀) p := by
  refine differentiableAt_pi.2 fun v => differentiableAt_pi.2 fun k => ?_
  unfold scores
  refine DifferentiableAt.sub ?_ ?_
  · exact DifferentiableAt.log (by fun_prop) (h v k).ne'
  · exact DifferentiableAt.log (by fun_prop) (h v k₀).ne'

/-! ### Degrees of freedom on one graph -/

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The degrees of freedom of a network that is only used on one graph.** It gets a single input,
so its function is the table `f θ` of its outputs on this graph. -/
noncomputable def dof (f : P → Y) (θ : P) : ℕ := funDim (fun q (_ : Unit) => f q) θ

/-- On one graph, the degrees of freedom are the rank of the Jacobian of the outputs. -/
theorem dof_eq_finrank [FiniteDimensional ℝ P] (f : P → Y) (θ : P) :
    dof f θ = Module.finrank ℝ (LinearMap.range (fderiv ℝ f θ).toLinearMap) := by
  have key : ∀ (n : ℕ) (x : Fin n → Unit), jacobianRank (fun q (_ : Unit) => f q) x θ
      ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ f θ).toLinearMap) := by
    intro n x
    unfold jacobianRank
    by_cases hf : DifferentiableAt ℝ f θ
    · have h : (fderiv ℝ (fun q => fun _ : Fin n => f q) θ).toLinearMap
          = (LinearMap.pi fun _ : Fin n => LinearMap.id).comp (fderiv ℝ f θ).toLinearMap := by
        rw [fderiv_pi fun _ => hf]
        rfl
      rw [h, LinearMap.range_comp]
      exact Submodule.finrank_map_le _ _
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine le_trans (Submodule.finrank_le _) ?_
        rw [Module.finrank_zero_of_subsingleton]
        exact Nat.zero_le _
      · have h : ¬ DifferentiableAt ℝ (fun q => fun _ : Fin n => f q) θ := fun h =>
          hf (differentiableAt_pi.1 h ⟨0, hn⟩)
        rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hf]
        rw [show ((0 : P →L[ℝ] (Fin n → Y)).toLinearMap) = 0 from rfl, LinearMap.range_zero]
        simp
  refine le_antisymm (funDim_le key) ?_
  refine le_trans ?_ (jacobianRank_le_funDim _ (fun _ : Fin 1 => ()) θ)
  unfold jacobianRank
  by_cases hf : DifferentiableAt ℝ f θ
  · have h : (fderiv ℝ f θ).toLinearMap = (LinearMap.proj (0 : Fin 1)).comp
        (fderiv ℝ (fun q => fun _ : Fin 1 => f q) θ).toLinearMap := by
      rw [fderiv_pi fun _ => hf]
      rfl
    rw [h, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  · rw [fderiv_zero_of_not_differentiableAt hf,
      show ((0 : P →L[ℝ] Y).toLinearMap) = 0 from rfl, LinearMap.range_zero]
    simp
end

/-- If the derivative takes its values in `V`, there are at most `dim V` degrees of freedom. -/
theorem dof_le_of_mem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ Y] (f : P → Y) (θ : P) (V : Submodule ℝ Y)
    (h : ∀ η, fderiv ℝ f θ η ∈ V) : dof f θ ≤ Module.finrank ℝ V := by
  rw [dof_eq_finrank]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨η, rfl⟩
  exact h η

/-- The derivative of a function with values in a space `V` has values in `V`. -/
theorem fderiv_mem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {g : P → Y} {θ : P} (V : Submodule ℝ Y) (h : ∀ q, g q ∈ V) (η : P) : fderiv ℝ g θ η ∈ V := by
  by_cases hg : DifferentiableAt ℝ g θ
  swap
  · rw [fderiv_zero_of_not_differentiableAt hg]
    exact V.zero_mem
  have h0 : θ + (0 : ℝ) • η = θ := by simp
  have hline : HasDerivAt (fun t : ℝ => θ + t • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ
  have h1 : HasDerivAt (fun t : ℝ => g (θ + t • η)) (fderiv ℝ g θ η) 0 := by
    have := (h0.symm ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g θ) (θ + (0 : ℝ) • η))
    exact this.comp_hasDerivAt (0 : ℝ) hline
  have hV : IsClosed (V : Set Y) := V.isClosed_of_finiteDimensional
  refine hV.mem_of_tendsto h1.tendsto_slope_zero (Eventually.of_forall fun t => ?_)
  exact V.smul_mem _ (V.sub_mem (h _) (h _))

/-- **Scores in a space:** if the scores before the softmax lie in a space `V`, and the score of the
class `k₀` is `0`, then the network has at most `dim V` degrees of freedom. -/
theorem dof_le_of_scores [FiniteDimensional ℝ P] [Nonempty κ] {k₀ : κ} (g : P → ν → κ → ℝ) (θ : P)
    (V : Submodule ℝ (ν → κ → ℝ)) (hg : ∀ q, g q ∈ V) (h0 : ∀ q v, g q v k₀ = 0) :
    dof (fun q => softmax (g q)) θ ≤ Module.finrank ℝ V := by
  by_cases hf : DifferentiableAt ℝ (fun q => softmax (g q)) θ
  swap
  · rw [dof_eq_finrank, fderiv_zero_of_not_differentiableAt hf,
      show ((0 : P →L[ℝ] (ν → κ → ℝ)).toLinearMap) = 0 from rfl, LinearMap.range_zero]
    simp
  have e : g = fun q => scores k₀ (softmax (g q)) :=
    funext fun q => (scores_softmax_of_zero (h0 q)).symm
  have hd : DifferentiableAt ℝ g θ := by
    rw [e]
    exact (differentiableAt_scores k₀ fun v k => softmax_pos (g θ) v k).comp θ hf
  have hs := differentiable_softmax (ν := ν) (κ := κ) (g θ)
  have hc : fderiv ℝ (fun q => softmax (g q)) θ = (fderiv ℝ softmax (g θ)).comp (fderiv ℝ g θ) :=
    fderiv_comp θ hs hd
  have hle := dof_le_of_mem (fun q => softmax (g q)) θ
    (V.map (fderiv ℝ softmax (g θ)).toLinearMap) fun η => by
      rw [hc]
      exact ⟨_, fderiv_mem V hg η, rfl⟩
  exact hle.trans (Submodule.finrank_map_le _ _)

/-- **Differentiable scores:** with the score `0` for the class `k₀`, the network has as many
degrees of freedom as its scores. -/
theorem dof_eq_of_scores [FiniteDimensional ℝ P] [Nonempty κ] {k₀ : κ} (g : P → ν → κ → ℝ) (θ : P)
    (hd : DifferentiableAt ℝ g θ) (h0 : ∀ q v, g q v k₀ = 0) :
    dof (fun q => softmax (g q)) θ
      = Module.finrank ℝ (LinearMap.range (fderiv ℝ g θ).toLinearMap) := by
  have hs := differentiable_softmax (ν := ν) (κ := κ) (g θ)
  have hc : fderiv ℝ (fun q => softmax (g q)) θ = (fderiv ℝ softmax (g θ)).comp (fderiv ℝ g θ) :=
    fderiv_comp θ hs hd
  have e : g = fun q => scores k₀ (softmax (g q)) :=
    funext fun q => (scores_softmax_of_zero (h0 q)).symm
  have hc' : fderiv ℝ g θ = (fderiv ℝ (scores k₀) (softmax (g θ))).comp
      (fderiv ℝ (fun q => softmax (g q)) θ) := by
    conv_lhs => rw [e]
    exact fderiv_comp θ (differentiableAt_scores k₀ fun v k => softmax_pos (g θ) v k)
      (hs.comp θ hd)
  rw [dof_eq_finrank]
  apply le_antisymm
  · rw [hc, show ((fderiv ℝ softmax (g θ)).comp (fderiv ℝ g θ)).toLinearMap
      = (fderiv ℝ softmax (g θ)).toLinearMap.comp (fderiv ℝ g θ).toLinearMap from rfl,
      LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  · conv_lhs => rw [hc']
    rw [show ((fderiv ℝ (scores k₀) (softmax (g θ))).comp
      (fderiv ℝ (fun q => softmax (g q)) θ)).toLinearMap
      = (fderiv ℝ (scores k₀) (softmax (g θ))).toLinearMap.comp
        (fderiv ℝ (fun q => softmax (g q)) θ).toLinearMap from rfl, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _

end GraphNets
