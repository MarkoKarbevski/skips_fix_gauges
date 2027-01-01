import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# The functional dimension of a family of functions

Paper, Section 2: "The functional dimension of a network, or the number of its degrees of freedom,
is the rank of the Jacobian of the map from its parameters to its outputs, on a large enough set of
inputs. The number of redundant parameters is the number of parameters minus this rank."

A network is a family `F : P → X → Y`: the output `F θ x` for the parameters `θ` and the input `x`.
An input is a graph with its features, so nothing is assumed of the type `X`.

* `funDim F θ`: the largest rank of the Jacobian at `θ` over all finite batches of inputs. Where the
  outputs on a batch are not differentiable at `θ`, as for a ReLU at its kink, the derivative of
  Mathlib is `0`, so this batch does not count.
* `redundant F θ`: the number of redundant parameters.
* `funDim_le_finrank_of_factor`: if the outputs near `θ` are functions of fewer numbers `ψ θ`, the
  functional dimension is at most the number of these. The outputs only have to be Lipschitz in
  these numbers, so this applies to ReLU networks.
* `funDim_le_of_formula`, `le_redundant_of_formula`: **Lemma 4** of the paper (A formula is
  enough), which is Lemma 2 of the paper on force fields.
-/

namespace GraphNets

open Filter Topology

variable {P B X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The rank of the Jacobian of the outputs on a batch `x` of inputs. -/
noncomputable def jacobianRank (F : P → X → Y) {n : ℕ} (x : Fin n → X) (θ : P) : ℕ :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ).toLinearMap)

/-- **The functional dimension** at `θ`: the largest rank of the Jacobian of the outputs over all
finite batches of inputs. The paper also calls it the number of degrees of freedom. -/
noncomputable def funDim (F : P → X → Y) (θ : P) : ℕ :=
  sSup {r : ℕ | ∃ (n : ℕ) (x : Fin n → X), r = jacobianRank F x θ}

/-- **The number of redundant parameters** at `θ`. -/
noncomputable def redundant (F : P → X → Y) (θ : P) : ℕ := Module.finrank ℝ P - funDim F θ

/-- A bound for every batch is a bound for the functional dimension. -/
theorem funDim_le {F : P → X → Y} {θ : P} {r : ℕ}
    (h : ∀ (n : ℕ) (x : Fin n → X), jacobianRank F x θ ≤ r) : funDim F θ ≤ r := by
  refine csSup_le ⟨_, 0, fun i => i.elim0, rfl⟩ ?_
  rintro _ ⟨n, x, rfl⟩
  exact h n x

/-- The rank on a batch is at most the functional dimension. -/
theorem jacobianRank_le_funDim [FiniteDimensional ℝ P] (F : P → X → Y) {n : ℕ} (x : Fin n → X)
    (θ : P) : jacobianRank F x θ ≤ funDim F θ :=
  le_csSup ⟨Module.finrank ℝ P, by rintro _ ⟨n, x, rfl⟩; exact LinearMap.finrank_range_le _⟩
    ⟨n, x, rfl⟩

theorem funDim_le_finrank [FiniteDimensional ℝ P] (F : P → X → Y) (θ : P) :
    funDim F θ ≤ Module.finrank ℝ P :=
  funDim_le fun _ _ => LinearMap.finrank_range_le _

/-- A direction in which `ψ` does not change to first order is one in which `f = g ∘ ψ` does not
change to first order, if `g` is Lipschitz. -/
private theorem fderiv_apply_eq_zero {f : P → Y} {g : B → Y} {ψ : P → B} {θ : P}
    (hf : DifferentiableAt ℝ f θ) (hψ : DifferentiableAt ℝ ψ θ) {K : NNReal} {U : Set B}
    (hU : U ∈ 𝓝 (ψ θ)) (hg : LipschitzOnWith K g U) (h : ∀ᶠ q in 𝓝 θ, f q = g (ψ q)) {η : P}
    (hη : fderiv ℝ ψ θ η = 0) : fderiv ℝ f θ η = 0 := by
  -- both maps along the line `θ + t η`
  have hline : HasDerivAt (fun t : ℝ => θ + t • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ
  have h0 : θ + (0 : ℝ) • η = θ := by simp
  have h1 : HasDerivAt (fun t : ℝ => f (θ + t • η)) (fderiv ℝ f θ η) 0 := by
    have := (h0.symm ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • η))
    exact this.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => ψ (θ + t • η)) 0 0 := by
    have := (h0.symm ▸ hψ.hasFDerivAt : HasFDerivAt ψ (fderiv ℝ ψ θ) (θ + (0 : ℝ) • η))
    have h := this.comp_hasDerivAt (0 : ℝ) hline
    rw [hη] at h
    exact h
  -- the difference quotients of `f` are bounded by those of `ψ`
  have h3 : HasDerivAt (fun t : ℝ => f (θ + t • η)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO] at h2 ⊢
    simp only [smul_zero, sub_zero, h0] at h2 ⊢
    have hc : Tendsto (fun t : ℝ => θ + t • η) (𝓝 0) (𝓝 θ) := by
      simpa [h0] using hline.continuousAt.tendsto
    have hU' : ∀ᶠ t : ℝ in 𝓝 0, ψ (θ + t • η) ∈ U :=
      hc.eventually (hψ.continuousAt.eventually_mem hU)
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound K ?_) h2
    filter_upwards [hc.eventually h, hU'] with t ht ht'
    rw [ht, h.self_of_nhds]
    exact hg.norm_sub_le ht' (mem_of_mem_nhds hU)
  exact h1.unique h3

/-- **Fewer numbers are enough:** if near `θ` the outputs are functions `G` of the numbers `ψ θ`,
and Lipschitz in them, then the functional dimension at `θ` is at most the number of these. -/
theorem funDim_le_finrank_of_factor [FiniteDimensional ℝ P] [FiniteDimensional ℝ B]
    {F : P → X → Y} {θ : P} (ψ : P → B) (G : B → X → Y) (hψ : DifferentiableAt ℝ ψ θ)
    (hG : ∀ x, LocallyLipschitz fun β => G β x) (h : ∀ᶠ q in 𝓝 θ, ∀ x, F q x = G (ψ q) x) :
    funDim F θ ≤ Module.finrank ℝ B := by
  refine funDim_le fun n x => ?_
  by_cases hf : DifferentiableAt ℝ (fun q => fun i : Fin n => F q (x i)) θ
  swap
  · rw [jacobianRank, fderiv_zero_of_not_differentiableAt hf]
    have h0 : LinearMap.range ((0 : P →L[ℝ] (Fin n → Y)) : P →ₗ[ℝ] (Fin n → Y)) = ⊥ :=
      LinearMap.range_zero
    exact (Submodule.finrank_mono h0.le).trans (by simp)
  -- the outputs on the batch as a function of `ψ θ`
  obtain ⟨K, U, hU, hg⟩ : ∃ K : NNReal, ∃ U ∈ 𝓝 (ψ θ),
      LipschitzOnWith K (fun β => fun i : Fin n => G β (x i)) U := by
    choose K U hU hg using fun i : Fin n => hG (x i) (ψ θ)
    refine ⟨Finset.univ.sup K, ⋂ i, U i, Filter.iInter_mem.2 hU, ?_⟩
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    refine ((hg i).dist_le_mul a (Set.mem_iInter.1 ha i) b (Set.mem_iInter.1 hb i)).trans ?_
    gcongr
    exact Finset.le_sup (Finset.mem_univ i)
  have hker : LinearMap.ker (fderiv ℝ ψ θ).toLinearMap
      ≤ LinearMap.ker (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ).toLinearMap := fun η hη =>
    fderiv_apply_eq_zero hf hψ hU hg (h.mono fun q hq => funext fun i => hq (x i)) hη
  have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ψ θ).toLinearMap
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (fun q => fun i : Fin n => F q (x i)) θ).toLinearMap
  have h3 := Submodule.finrank_mono hker
  have h4 := Submodule.finrank_le (LinearMap.range (fderiv ℝ ψ θ).toLinearMap)
  unfold jacobianRank
  omega

/-! ### Lemma 4: a formula is enough -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weights with the given values at the entries of `s`, and free numbers elsewhere. -/
private def fill (s : Finset ι) (c : ι → ℝ) (β : {i // i ∉ s} → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ s then c i else β ⟨i, h⟩

private theorem lipschitz_fill (s : Finset ι) (c : ι → ℝ) : LipschitzWith 1 (fill s c) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases h : i ∈ s
  · simp [fill, h]
  · simpa [fill, h] using dist_le_pi_dist a b ⟨i, h⟩

/-- **Lemma 4 (A formula is enough),** as a bound on the functional dimension. Let `F θ` be the
outputs of a network with the parameters `θ : ι → ℝ`, and let `ρ` be a map between parameters that
is differentiable at `θ` and keeps the outputs near `θ`. If near `θ` the entries of `ρ` in `s` stay
constant, the functional dimension at `θ` is at most the number of the other entries. -/
theorem funDim_le_of_formula {F : (ι → ℝ) → X → Y} (hF : ∀ x, LocallyLipschitz fun q => F q x)
    {θ : ι → ℝ} (ρ : (ι → ℝ) → ι → ℝ) (hρ : DifferentiableAt ℝ ρ θ)
    (hkeep : ∀ᶠ q in 𝓝 θ, ∀ x, F (ρ q) x = F q x) (s : Finset ι) (c : ι → ℝ)
    (hs : ∀ᶠ q in 𝓝 θ, ∀ i ∈ s, ρ q i = c i) :
    funDim F θ ≤ Fintype.card ι - s.card := by
  have h := funDim_le_finrank_of_factor (F := F) (θ := θ)
    (fun q => fun i : {i // i ∉ s} => ρ q i) (fun β => F (fill s c β))
    (differentiableAt_pi.2 fun i => (differentiableAt_pi.1 hρ) i)
    (fun x => (hF x).comp (lipschitz_fill s c).locallyLipschitz) ?_
  · refine h.trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe]
  · filter_upwards [hkeep, hs] with q h1 h2 x
    rw [← h1 x]
    congr 1
    funext i
    by_cases h : i ∈ s
    · simp [fill, h, h2 i h]
    · simp [fill, h]

/-- **Lemma 4 (A formula is enough):** at least as many parameters are redundant as the formula
keeps constant. -/
theorem le_redundant_of_formula {F : (ι → ℝ) → X → Y} (hF : ∀ x, LocallyLipschitz fun q => F q x)
    {θ : ι → ℝ} (ρ : (ι → ℝ) → ι → ℝ) (hρ : DifferentiableAt ℝ ρ θ)
    (hkeep : ∀ᶠ q in 𝓝 θ, ∀ x, F (ρ q) x = F q x) (s : Finset ι) (c : ι → ℝ)
    (hs : ∀ᶠ q in 𝓝 θ, ∀ i ∈ s, ρ q i = c i) : s.card ≤ redundant F θ := by
  have h := funDim_le_of_formula hF ρ hρ hkeep s c hs
  have h1 : s.card ≤ Fintype.card ι := s.card_le_univ
  rw [redundant, Module.finrank_fintype_fun_eq_card]
  omega

end GraphNets
