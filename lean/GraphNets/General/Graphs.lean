import GraphNets.General.Invisible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Data.Matrix.Mul

/-!
# Graphs and the parts of graph neural networks

States and features are rows, and matrices act from the right, as in the paper: `s ᵥ* W` is the row
`s W`.

* `Graph φ`: a graph with the features `φ` at its nodes.
* `NodeInput φ`: a graph with one of its nodes. The outputs of a network for the nodes of a graph
  are its outputs on these inputs.
* `average`: the mean of states over a set of nodes.
* `softmaxRow`, `reluRow`, `leakyRelu`, `elu`: softmax and activations.
-/

namespace GraphNets

open Matrix

/-- **A graph with features:** `n` nodes, the neighbors of every node, and a row of features for
every node. -/
structure Graph (φ : Type) where
  n : ℕ
  neighbors : Fin n → Finset (Fin n)
  x : Fin n → φ → ℝ

/-- **A graph with one of its nodes.** -/
structure NodeInput (φ : Type) extends Graph φ where
  node : Fin n

/-- The mean of the states `s w` over the nodes `w ∈ N`. -/
noncomputable def average {ι d : Type} (N : Finset ι) (s : ι → d → ℝ) : d → ℝ :=
  (N.card : ℝ)⁻¹ • ∑ w ∈ N, s w

/-- The softmax of a row. -/
noncomputable def softmaxRow {κ : Type} [Fintype κ] (z : κ → ℝ) : κ → ℝ :=
  fun k => Real.exp (z k) / ∑ j, Real.exp (z j)

/-- ReLU of a row, entry by entry. -/
noncomputable def reluRow {d : Type} (s : d → ℝ) : d → ℝ := fun i => max (s i) 0

/-- Leaky ReLU with the slope `a` for negative numbers. -/
noncomputable def leakyRelu (a z : ℝ) : ℝ := if 0 ≤ z then z else a * z

/-- The activation ELU. -/
noncomputable def elu (z : ℝ) : ℝ := if 0 ≤ z then z else Real.exp z - 1

end GraphNets
