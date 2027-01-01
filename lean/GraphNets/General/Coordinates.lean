import GraphNets.General.Invisible
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Numbers that determine all outputs

Suppose that the outputs of a network only depend on some numbers `ψ θ`, such as the entries of a
product of two matrices of weights. If these numbers can be changed freely near `θ`, then every
direction in which they do not change is the velocity of a curve along which they stay the same, by
the implicit function theorem. So these directions are invisible. Nothing is needed about how the
outputs depend on the numbers.

* `ker_le_invisible`: this statement.
* `funDim_le_of_determined`: the functional dimension is at most the number of these numbers.
* `funDim_add_le_of_moves`: if moves of the weights keep the outputs, but change these numbers, the
  bound is smaller by the number of these moves.
-/

namespace GraphNets

open Filter Topology

variable {P B X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If the numbers `ψ` determine the outputs near `θ`, and their derivative `ψ'` is surjective, then
the directions in which they do not change are invisible. -/
theorem ker_le_invisible {F : P → X → Y} {ψ : P → B} {ψ' : P →L[ℝ] B} {θ : P}
    (hψ : HasStrictFDerivAt ψ ψ' θ) (hs : ψ'.range = ⊤)
    (h : ∀ᶠ q in 𝓝 θ, ψ q = ψ θ → F q = F θ) : ψ'.ker ≤ invisible F θ := by
  have := FiniteDimensional.completeSpace ℝ P
  intro η hη
  -- the curve through `θ` with the velocity `η` on which `ψ` is constant
  have hline : HasDerivAt (fun t : ℝ => t • (⟨η, hη⟩ : ψ'.ker)) ⟨η, hη⟩ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨η, hη⟩ : ψ'.ker)
  have h0 : (0 : ℝ) • (⟨η, hη⟩ : ψ'.ker) = 0 := zero_smul _ _
  have hγ : HasDerivAt (fun t : ℝ => hψ.implicitFunction ψ ψ' hs (ψ θ) (t • (⟨η, hη⟩ : ψ'.ker)))
      η 0 := by
    have h1 := (hψ.to_implicitFunction hs).hasFDerivAt
    rw [← h0] at h1
    exact h1.comp_hasDerivAt (0 : ℝ) hline
  have hγ0 : hψ.implicitFunction ψ ψ' hs (ψ θ) ((0 : ℝ) • (⟨η, hη⟩ : ψ'.ker)) = θ := by
    rw [h0, hψ.implicitFunction_apply_image hs]
  refine mem_invisible_of_curve _ hγ0 hγ ?_
  have h1 : Tendsto (fun t : ℝ => (ψ θ, t • (⟨η, hη⟩ : ψ'.ker))) (𝓝 0) (𝓝 (ψ θ, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    simpa only [h0] using hline.continuousAt.tendsto
  have h2 := hγ.continuousAt.tendsto
  rw [hγ0] at h2
  filter_upwards [h1.eventually (hψ.map_implicitFunction_eq hs), h2.eventually h] with t ht h' x
  exact congrFun (h' ht) x

/-- **Numbers and moves:** let the outputs near `θ` depend only on the numbers `ψ θ`, which are
smooth in `θ`, and let there be a direction for every `β` in which `ψ` changes at the rate `β`.
Moreover, let `Φ v` be weights with the same outputs as `θ = Φ 0`, for every `v` in a space `V`. If
no `v` except `0` keeps the numbers `ψ` to first order, then the functional dimension is at most the
number of these numbers minus the dimension of `V`. -/
theorem funDim_add_le_of_moves {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : P → X → Y} {ψ : P → B} {θ : P} (hψ : ContDiffAt ℝ 1 ψ θ)
    (hs : ∀ β, ∃ η κ, ∀ t : ℝ, ψ (θ + t • η) = ψ θ + t • β + t ^ 2 • κ)
    (h : ∀ᶠ q in 𝓝 θ, ψ q = ψ θ → F q = F θ) {Φ : V → P} (hΦ0 : Φ 0 = θ)
    (hΦ : DifferentiableAt ℝ Φ 0) (hF : ∀ v, F (Φ v) = F θ)
    (hv : ∀ v, HasDerivAt (fun t : ℝ => ψ (Φ (t • v))) 0 0 → v = 0) :
    funDim F θ + Module.finrank ℝ V ≤ Module.finrank ℝ B := by
  have hd := hψ.hasStrictFDerivAt_fderiv one_ne_zero
  have hr : (fderiv ℝ ψ θ).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun β => ?_
    obtain ⟨η, κ, hη⟩ := hs β
    refine ⟨η, ?_⟩
    have h1 := HasFDerivAt.hasLineDerivAt hd.hasFDerivAt η
    have h2 : HasLineDerivAt ℝ ψ β θ η := by
      simp only [HasLineDerivAt, hη]
      have h3 := (hasDerivAt_id (0 : ℝ)).smul_const β
      simpa using (h3.const_add (ψ θ)).fun_add (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const κ)
    exact h1.unique h2
  -- the velocities of the moves
  have hγ : ∀ v, HasDerivAt (fun t : ℝ => Φ (t • v)) (fderiv ℝ Φ 0 v) 0 := fun v => by
    simpa only [HasLineDerivAt, zero_add] using HasFDerivAt.hasLineDerivAt hΦ.hasFDerivAt v
  have hT : ∀ v, fderiv ℝ Φ 0 v ∈ invisible F θ := fun v =>
    mem_invisible_of_curve _ (by rw [zero_smul, hΦ0]) (hγ v)
      (.of_forall fun t x => congrFun (hF (t • v)) x)
  have hT0 : ∀ v, fderiv ℝ ψ θ (fderiv ℝ Φ 0 v) = 0 → v = 0 := fun v h0 => hv v <| by
    have h1 := hd.hasFDerivAt
    rw [← hΦ0, ← zero_smul ℝ v] at h1
    have h2 := h1.comp_hasDerivAt (0 : ℝ) (hγ v)
    rwa [zero_smul, hΦ0, h0] at h2
  -- together with the directions in which `ψ` does not change
  have h1 := funDim_add_le_of_injective (F := F) (θ := θ)
    ((fderiv ℝ ψ θ).ker.subtype.coprod (fderiv ℝ Φ 0).toLinearMap) ?_ fun v =>
      add_mem (ker_le_invisible hd hr h v.1.2) (hT v.2)
  · have h2 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ψ θ).toLinearMap
    have h3 := Submodule.finrank_le (LinearMap.range (fderiv ℝ ψ θ).toLinearMap)
    have h4 : Module.finrank ℝ (fderiv ℝ ψ θ).ker
      = Module.finrank ℝ (LinearMap.ker (fderiv ℝ ψ θ).toLinearMap) := rfl
    rw [Module.finrank_prod] at h1
    omega
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨k, hk⟩, v⟩ h2
  have h3 : k + fderiv ℝ Φ 0 v = 0 := h2
  have h4 : v = 0 := hT0 v <| by
    have h5 := congrArg (fderiv ℝ ψ θ) h3
    rwa [map_add, show fderiv ℝ ψ θ k = 0 from hk, zero_add, map_zero] at h5
  subst h4
  rw [map_zero, add_zero] at h3
  subst h3
  rfl

/-- **Numbers that determine all outputs:** let the outputs depend on `θ` only through the numbers
`ψ θ`, which are smooth in `θ`. If for every `β` there is a direction in which `ψ` changes at the
constant rate `β`, then the functional dimension is at most the number of these numbers. -/
theorem funDim_le_of_determined {F : P → X → Y} {ψ : P → B} {θ : P} (hψ : ContDiffAt ℝ 1 ψ θ)
    (hs : ∀ β, ∃ η, ∀ t : ℝ, ψ (θ + t • η) = ψ θ + t • β) (h : ∀ q, ψ q = ψ θ → F q = F θ) :
    funDim F θ ≤ Module.finrank ℝ B := by
  refine (Nat.le_add_right _ _).trans (funDim_add_le_of_moves (V := PUnit.{1}) hψ (fun β => ?_)
    (.of_forall h) (Φ := fun _ => θ) rfl (differentiableAt_const θ) (fun _ => rfl) fun _ _ => rfl)
  obtain ⟨η, hη⟩ := hs β
  exact ⟨η, 0, fun t => by rw [hη, smul_zero, add_zero]⟩

end GraphNets
