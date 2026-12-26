import HyperLatent.Networks.Families
import HyperLatent.Sinkhorn.Defs
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Manifold-constrained hyper-connections (mHC)

Paper, Section 4.2. "In mHC, a token computes its connections from its own hidden state. Let
`ĥ_ℓ ∈ ℝ^{1 × nd}` be the `n` rows of `h_ℓ`, written one after the other and normalized by RMSNorm.
With trainable matrices `φ^pre, φ^post ∈ ℝ^{nd × n}` and `φ^res ∈ ℝ^{nd × n²}`, biases `β` and
scales `α` for every layer,

  `a_ℓ = σ(α^pre ĥ_{ℓ-1} φ^pre + β^pre)`,  `b_ℓ^⊤ = 2 σ(α^post ĥ_{ℓ-1} φ^post + β^post)`,
  `A_ℓ = 𝒮(Ω_ℓ)`,  `Ω_ℓ = α^res mat(ĥ_{ℓ-1} φ^res) + β^res ∈ ℝ^{n × n}`,   (7)

where `σ` is the sigmoid and `mat` arranges `n²` numbers in a matrix."

The rows of the matrices `φ` are numbered by pairs `(i, c)` of a stream and a coordinate of `ℝ^d`,
so `φ` consists of `n` blocks of `d` rows, one per stream, and the columns of `φ^res` by pairs
`(r, m)`.

* `GateIn n d`: the parameters `(φ, β, α)` of the three gates of a layer.
* `stackRows`, `gateState`: the row `ĥ` of a token.
* `mhcConn`: the connections (7) of a layer at a hidden state.
* `mhcFam`: the network (5) with these connections as a family of functions of its parameters.
* `mhcRedundant n d L`: the number `R` of Theorem 5.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **The connection parameters of a layer of mHC:** for the read weights (pre), the write weights
(post) and the mixing matrix (res), a matrix `φ`, a bias `β` and a scale `α`. -/
abbrev GateIn (n : ℕ) (d : Type) : Type :=
  (Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ)
    × (Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ)
    × (Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ)

/-- The `n` streams of every token, written one after the other. -/
def stackRows (h : Fin n → Matrix T d ℝ) : Matrix T (Fin n × d) ℝ :=
  Matrix.of fun t p => h p.1 t p.2

/-- The row `ĥ` of every token: its streams one after the other, normalized by RMSNorm. -/
noncomputable def gateState (ε : ℝ) (h : Fin n → Matrix T d ℝ) : Matrix T (Fin n × d) ℝ :=
  Skips.rmsNorm ε (stackRows h)

/-- **The connections of a layer of mHC, equation (7),** at the hidden state `h`. -/
noncomputable def mhcConn (ε : ℝ) (g : GateIn n d) (h : Fin n → Matrix T d ℝ) :
    Connections T n where
  a t i := Real.sigmoid (g.1.2.2 * (gateState ε h * g.1.1) t i + g.1.2.1 i)
  A t := sinkhorn (Matrix.of fun r m =>
    g.2.2.2.2 * (gateState ε h * g.2.2.1) t (r, m) + g.2.2.2.1 r m)
  b t i := 2 * Real.sigmoid (g.2.1.2.2 * (gateState ε h * g.2.1.1) t i + g.2.1.2.1 i)

/-- **The network (5) with the connections (7) of mHC** as a family of functions of its parameters:
the middle part holds the weights of the layers and the connection parameters of every layer. The
hidden states are normalized by `χ`, and the inputs of the gates of the layer `ℓ` by RMSNorm with
the constant `εg ℓ`. -/
noncomputable def mhcFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (n : ℕ)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) (x : Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  streamEval (lyr κ θ.2.1.1) χ.map (fun ℓ h => mhcConn (εg ℓ) (θ.2.1.2 ℓ) h) θ.1 θ.2.2 x

/-- **The number `R` of redundant connection parameters in Theorem 5:**
`(L - 2) [(2n - 1)(nd + 1) + 3]` for the layers `2, …, L - 1`, `n² (nd + 1) + 2n (n - 1) d + 3` for
the first layer and `n² (nd + 1) + 3` for the last layer; for `L = 1` only the term of the first
layer. -/
def mhcRedundant (n d L : ℕ) : ℕ :=
  if L = 1 then n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3
  else (L - 2) * ((2 * n - 1) * (n * d + 1) + 3)
    + (n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3) + (n ^ 2 * (n * d + 1) + 3)

end HyperLatent
