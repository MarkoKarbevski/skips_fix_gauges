import LinearHybrid.Layers.OutputGates

/-!
# Gating rules of a mixture of experts

A router computes one number `z_x` for every expert `x ∈ X`, its *logit*. A set `S` of experts is
selected, and the output of a selected expert `x` is multiplied by its *gate* `p_S(z)_x`; experts
outside `S` are not used.

* `Gating X`: a gating rule, the functions `p_S`. They are analytic in the logits, vanish outside
  `S`, and do not vanish on `S` at the logits `z = 0`.
* `Gating.still 𝒮`: **the motions of the logits that no gate sees,** for the selections `S ∈ 𝒮`: the
  `n ∈ ℝ^X` with `D p_S(z)[n] = 0` at all logits `z`, for all `S ∈ 𝒮`.
* `Gating.Rigid 𝒮 d`: for some router `R₀ ∈ ℝ^{d × X}` nothing else is invisible: if the gates at
  the logits `y R₀` do not move when the logits move by `y Ṙ`, for all rows `y ∈ ℝ^d`, then every
  row of `Ṙ` lies in `still 𝒮`.

The rules in use are in `MoE/Rules.lean`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

/-- **A gating rule:** the gate `p S z x` of the expert `x` when the experts `S` are selected and
the router has the logits `z`. -/
structure Gating (X : Type) [Fintype X] where
  p : Finset X → (X → ℝ) → X → ℝ
  analytic : ∀ S x, AnalyticOnNhd ℝ (fun z => p S z x) Set.univ
  zero_off : ∀ S z x, x ∉ S → p S z x = 0
  ne_zero : ∀ S x, x ∈ S → p S 0 x ≠ 0

namespace Gating

variable {X : Type} [Fintype X] (g : Gating X)

/-- **The motions of the logits that no gate sees,** for the selections in `𝒮`. -/
noncomputable def still (𝒮 : Set (Finset X)) : Submodule ℝ (X → ℝ) where
  carrier := {n | ∀ S ∈ 𝒮, ∀ x ∈ S, ∀ z, fderiv ℝ (fun z => g.p S z x) z n = 0}
  zero_mem' := fun _ _ _ _ _ => map_zero _
  add_mem' := fun h h' S hS x hx z => by rw [map_add, h S hS x hx z, h' S hS x hx z, add_zero]
  smul_mem' := fun c _ h S hS x hx z => by rw [map_smul, h S hS x hx z, smul_zero]

theorem mem_still {𝒮 : Set (Finset X)} {n : X → ℝ} :
    n ∈ g.still 𝒮 ↔ ∀ S ∈ 𝒮, ∀ x ∈ S, ∀ z, fderiv ℝ (fun z => g.p S z x) z n = 0 := Iff.rfl

/-- More selections see more. -/
theorem still_anti {𝒮 𝒮' : Set (Finset X)} (h : 𝒮 ⊆ 𝒮') : g.still 𝒮' ≤ g.still 𝒮 :=
  fun _ hn S hS => hn S (h hS)

/-- **Nothing else is invisible** (see the header). -/
def Rigid (𝒮 : Set (Finset X)) (d : Type) [Fintype d] : Prop :=
  ∃ R₀ : Matrix d X ℝ, ∀ R : Matrix d X ℝ,
    (∀ S ∈ 𝒮, ∀ x ∈ S, ∀ y : d → ℝ,
      fderiv ℝ (fun z => g.p S z x) (y ᵥ* R₀) (y ᵥ* R) = 0) → ∀ i, R i ∈ g.still 𝒮

end Gating

end MoE
