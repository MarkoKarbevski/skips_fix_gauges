import GraphNets.General.Softmax
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The networks on one graph

Paper, Section 6. The graph has the nodes `ν` with the features `φ`, and there are the classes `κ`.
`X` holds the features, a row for every node, and `S` takes weighted sums over the neighbors.

* `gcn S X`: the graph convolutional network `softmax (S ReLU (S X W₀) W₁)` with the hidden units
  `η`, equation (1). Its parameters are the two matrices `W₀` and `W₁`.
* `linearModel S X`: the linear model `softmax (S² X W)`.
* `IsDirections M D Q`: the rows of `Q` are the directions of the rows of `M`, and `D` gives every
  node its direction and its factor. The paper writes `S X = P Q`; the letter `D` stands for its
  `P`.
-/

namespace GraphNets

open Matrix

variable {ν φ η κ μ : Type*} [Fintype ν] [Fintype φ] [Fintype η] [Fintype κ] [Fintype μ]

/-- ReLU, entry by entry. -/
noncomputable def relu {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ := fun i j => max (M i j) 0

/-- The scores of the graph convolutional network before the softmax. -/
noncomputable def gcnScores (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ) (W₀ : Matrix φ η ℝ)
    (W₁ : Matrix η κ ℝ) : Matrix ν κ ℝ := S * relu (S * X * W₀) * W₁

/-- **The graph convolutional network** of equation (1), with its two matrices as parameters. -/
noncomputable def gcn (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ)
    (θ : (φ → η → ℝ) × (η → κ → ℝ)) : ν → κ → ℝ :=
  softmax (gcnScores S X (of θ.1) (of θ.2))

/-- **The linear model** `softmax (S² X W)`, with the matrix `W` as parameters. -/
noncomputable def linearModel (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ) (W : φ → κ → ℝ) : ν → κ → ℝ :=
  softmax (S * S * X * (of W : Matrix φ κ ℝ))

/-- Two rows have the same direction if they are positive multiples of each other. -/
def SameDirection (a b : φ → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ a = c • b

/-- **The directions of the rows of `M`:** `M = D Q`, where the rows of `Q` are not zero and have
different directions, every one of them is the direction of some row of `M`, and every row of `D`
has at most one entry that is not zero, which is positive. -/
structure IsDirections (M : Matrix ν φ ℝ) (D : Matrix ν μ ℝ) (Q : Matrix μ φ ℝ) : Prop where
  mul_eq : M = D * Q
  nonneg : ∀ v i, 0 ≤ D v i
  single : ∀ v i j, D v i ≠ 0 → D v j ≠ 0 → i = j
  ne_zero : ∀ i, Q i ≠ 0
  different : ∀ i j, SameDirection (Q i) (Q j) → i = j
  used : ∀ i, ∃ v, SameDirection (M v) (Q i)

end GraphNets
