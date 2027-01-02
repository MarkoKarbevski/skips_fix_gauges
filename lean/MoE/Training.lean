import MoE.Inference
import MoE.SkiplessNet

/-!
# Training and inference have the same functional dimension

A training step computes the outputs at the weights `θ₀`, which fixes the selections of all tokens,
and backpropagation then differentiates with these selections held fixed. At inference the network
selects again for all weights. `frozenFam b s χ θ₀` is the network whose selections are held fixed
at those of `θ₀`.

* `frozenFam_self`: at `θ₀` both networks have the same outputs.
* `hasFDerivAt_frozen`: **at an input without ties they have the same Jacobian,** because near `θ₀`
  the selections do not change.
* `funDimOn_frozen`: so they have the same functional dimension at every `θ₀`, over any set of
  inputs without ties, with skips and without; `funDimOn_frozen_moe`: for the layers of the library.

Randomness in the router, dropout and limits on the number of tokens per expert are left out.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-- **The network whose selections are held fixed** at those of the weights `θ₀`, for every input:
the one that backpropagation differentiates. -/
noncomputable def frozenFam (b : Bool) (s : Fin L → Routed T d) (χ : HiddenNorm L)
    (θ₀ θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  fixedFam b s χ (patternAt b s χ θ₀ x) θ x

variable {b : Bool} {s : Fin L → Routed T d} {χ : HiddenNorm L}

omit [Fintype T] [Fintype dOut] in
/-- **The forward pass is the same.** -/
theorem frozenFam_self (θ₀ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ) :
    frozenFam b s χ θ₀ θ₀ x = routedFam b s χ θ₀ x := by
  have h1 : routedFam b s χ θ₀ x
      = χ.map (Fin.last L) (routedHidden b s χ θ₀ x (Fin.last L)) * θ₀.2.2 := rfl
  rw [h1, routedHidden_eq_self]
  rfl

/-- **The backward pass is the same:** at an input without ties, the Jacobian with the selections
held fixed is the Jacobian of the network that selects again for all weights. -/
theorem hasFDerivAt_frozen (hs : ∀ ℓ, (s ℓ).Calm) (hχ : χ.Pos)
    {θ₀ : NetParams d dIn dOut (RoutedWts s)} {x : Matrix T dIn ℝ} (hx : Admissible b s χ θ₀ x) :
    HasFDerivAt (fun θ => routedFam b s χ θ x)
      (fderiv ℝ (fun θ => frozenFam b s χ θ₀ θ x) θ₀) θ₀ := by
  have h1 : DifferentiableAt ℝ (fun θ => frozenFam b s χ θ₀ θ x) θ₀ :=
    (analyticOnNhd_netFam (b := b) (κ := fun ℓ => (s ℓ).fixed (patternAt b s χ θ₀ x ℓ))
      (fun ℓ => (hs ℓ).analytic _) hχ x θ₀ (Set.mem_univ _)).differentiableAt
  refine h1.hasFDerivAt.congr_of_eventuallyEq ?_
  have h2 : Tendsto (fun θ : NetParams d dIn dOut (RoutedWts s) => (θ, x)) (𝓝 θ₀) (𝓝 (θ₀, x)) :=
    (Continuous.prodMk_left x).tendsto θ₀
  filter_upwards [h2.eventually (eventually_fixed (fun ℓ => (hs ℓ).analytic)
    (fun ℓ => (hs ℓ).calm_nhds) hχ hx)] with θ hθ
  exact hθ.2.2

/-- **Training and inference have the same functional dimension,** at every `θ₀` and over any set
`D` of inputs without ties. -/
theorem funDimOn_frozen (hs : ∀ ℓ, (s ℓ).Calm) (hχ : χ.Pos)
    (θ₀ : NetParams d dIn dOut (RoutedWts s)) {D : Set (Matrix T dIn ℝ)}
    (hD : ∀ x ∈ D, Admissible b s χ θ₀ x) :
    funDimOn (frozenFam b s χ θ₀) D θ₀ = funDimOn (routedFam b s χ) D θ₀ := by
  have h1 : ∀ x ∈ D, DifferentiableAt ℝ (fun θ => frozenFam b s χ θ₀ θ x) θ₀ := fun x _ =>
    (analyticOnNhd_netFam (b := b) (κ := fun ℓ => (s ℓ).fixed (patternAt b s χ θ₀ x ℓ))
      (fun ℓ => (hs ℓ).analytic _) hχ x θ₀ (Set.mem_univ _)).differentiableAt
  have h2 : ∀ x ∈ D, HasFDerivAt (fun θ => routedFam b s χ θ x)
      (fderiv ℝ (fun θ => frozenFam b s χ θ₀ θ x) θ₀) θ₀ := fun x hx =>
    hasFDerivAt_frozen hs hχ (hD x hx)
  have h3 := funDimOn_add_finrank (frozenFam b s χ θ₀) D θ₀ h1
  have h4 := funDimOn_add_finrank (routedFam b s χ) D θ₀ fun x hx => (h2 x hx).differentiableAt
  have h5 : flatOn (frozenFam b s χ θ₀) D θ₀ = flatOn (routedFam b s χ) D θ₀ := by
    ext η
    rw [mem_flatOn, mem_flatOn]
    exact forall₂_congr fun x hx => by rw [(h2 x hx).fderiv]
  rw [h5] at h3
  omega

/-- **For networks with top-`k` mixtures of experts** in any number and order, with skips
(`b = true`) or without (`b = false`): at every `θ₀`, the functional dimension at training, with the
selections held fixed, is the one at inference. -/
theorem funDimOn_frozen_moe [Nonempty T] (b : Bool) (κ : Fin L → MoEKind T) (χ : HiddenNorm L)
    (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (θ₀ : NetParams d dIn dOut (RoutedWts (moeLayers d κ))) :
    funDimOn (frozenFam b (moeLayers d κ) χ θ₀) {x | Admissible b (moeLayers d κ) χ θ₀ x} θ₀
      = funDimOn (routedFam b (moeLayers d κ) χ) {x | Admissible b (moeLayers d κ) χ θ₀ x} θ₀ :=
  funDimOn_frozen (fun ℓ => ((κ ℓ).good hd (hκ ℓ)).toCalm) hχ θ₀ fun _ hx => hx

end MoE
