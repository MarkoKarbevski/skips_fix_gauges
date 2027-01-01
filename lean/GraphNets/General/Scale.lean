import GraphNets.General.Graphs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Moves that multiply weights by factors and add numbers to them

Two moves of the paper, *Unit* and *Biases*, and a scale of a state or a table, multiply every
weight `θᵢ` by a factor and add a number to it. Products and functions of numbers can be multiplied
entry by entry, so one curve is enough for all these moves: `exp (t a) (θ + t c)`, with a rate `aᵢ`
and a shift `cᵢ` for every weight. Its velocity is `a θ + c`.

* `Entries P`: the weights `P` are numbers, or products or functions of such weights, and `expo` is
  the exponential function of every entry.
* `mem_invisible_of_scale`: if this curve keeps all outputs, its velocity is invisible.
* `leakyRelu_mul`: a positive factor passes through the leaky ReLU.
-/

namespace GraphNets

open Filter Topology

/-- Weights with the exponential function `expo` of all entries, and the velocity of the curve
`exp (t a) (θ + t c)`. -/
class Entries (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [Mul P] where
  expo : P → P
  expo_zero_mul : ∀ a θ : P, expo ((0 : ℝ) • a) * θ = θ
  hasDerivAt : ∀ a θ c : P,
    HasDerivAt (fun t : ℝ => expo (t • a) * (θ + t • c)) (a * θ + c) 0

open Entries

/-- Numbers. -/
noncomputable instance : Entries ℝ where
  expo := Real.exp
  expo_zero_mul a θ := by simp
  hasDerivAt a θ c := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t • a)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).exp
    have h2 : HasDerivAt (fun t : ℝ => θ + t • c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add θ
    simpa using h1.fun_mul h2

/-- Products of weights. -/
instance {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Mul P] [Entries P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [Mul Q] [Entries Q] : Entries (P × Q) where
  expo a := (expo a.1, expo a.2)
  expo_zero_mul a θ := Prod.ext (expo_zero_mul a.1 θ.1) (expo_zero_mul a.2 θ.2)
  hasDerivAt a θ c := (Entries.hasDerivAt a.1 θ.1 c.1).prodMk (Entries.hasDerivAt a.2 θ.2 c.2)

/-- Rows and matrices of weights. -/
instance {ι P : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P] [Mul P] [Entries P] :
    Entries (ι → P) where
  expo a i := expo (a i)
  expo_zero_mul a θ := funext fun i => expo_zero_mul (a i) (θ i)
  hasDerivAt a θ c := hasDerivAt_pi.2 fun i => Entries.hasDerivAt (a i) (θ i) (c i)

/-- **Factors and shifts:** if the weights `exp (t a) (θ + t c)` have the same outputs for all `t`,
the velocity `a θ + c` of this curve is invisible. -/
theorem mem_invisible_of_scale {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Mul P]
    [Entries P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : P → X → Y} {θ : P} (a c : P)
    (h : ∀ (t : ℝ) (x : X), F (expo (t • a) * (θ + t • c)) x = F θ x) :
    a * θ + c ∈ invisible F θ :=
  mem_invisible_of_curve (fun t : ℝ => expo (t • a) * (θ + t • c))
    (by simp only [zero_smul ℝ c, add_zero, expo_zero_mul]) (Entries.hasDerivAt a θ c)
    (Eventually.of_forall h)

/-- A positive factor passes through the leaky ReLU. -/
theorem leakyRelu_mul {c : ℝ} (hc : 0 < c) (a z : ℝ) :
    leakyRelu a (c * z) = c * leakyRelu a z := by
  simp only [leakyRelu, mul_nonneg_iff_of_pos_left hc, mul_ite, mul_left_comm a c z]

end GraphNets
