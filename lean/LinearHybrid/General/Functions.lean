import SkipsLean.Activations.Analytic
import SkipsLean.Depth.SuffixRMS
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The functions of the layers

Paper, Appendix A, Functions: "The functions `σ(z) = 1/(1 + e^{-z})`, `SiLU(z) = z σ(z)` and
`softplus(z) = log(1 + e^z)` act on every entry. RMSNorm `N` maps a row `x` of width `m` to
`x/√(‖x‖²/m + ε)`, and `ν` maps it to `x/√(‖x‖² + ε)`. Every normalization has a fixed constant
`ε > 0` of its own."

* `Real.sigmoid` is `σ`, from Mathlib; `Skips.silu` is `SiLU`, from `SkipsLean`; `softplus`.
* `unitRow ε` is `ν`; `Skips.rmsRow ε` is `N` on one row; `rmsGroups` is `N` on groups of the entries
  of a row, such as the channels of one head, each with its own constant.
* `Act`: the function of an output gate, a sigmoid or a SiLU.
-/

namespace LinearHybrid

open Matrix

/-- `softplus(z) = log(1 + e^z)`. -/
noncomputable def softplus (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

/-- **The map `ν`** `x ↦ x / √(‖x‖² + ε)` on a row. -/
noncomputable def unitRow {ι : Type*} [Fintype ι] (ε : ℝ) (x : ι → ℝ) : ι → ℝ :=
  (Real.sqrt (x ⬝ᵥ x + ε))⁻¹ • x

/-- **RMSNorm on the groups of the entries of a row:** entry `j` is divided by
`√(∑_l x_l² / m + ε)`, where `l` runs over the `m` entries of the group of `j`, and `ε` belongs to
this group. -/
noncomputable def rmsGroups {J B : Type*} [Fintype J] [DecidableEq B] (grp : J → B) (ε : B → ℝ)
    (x : J → ℝ) : J → ℝ := fun j =>
  (Real.sqrt ((∑ l with grp l = grp j, x l ^ 2) /
    ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j)))⁻¹ * x j

/-- **The function of an output gate:** a sigmoid or a SiLU. -/
inductive Act
  | sigmoid
  | silu

/-- The function itself. -/
noncomputable def Act.fn : Act → ℝ → ℝ
  | .sigmoid => Real.sigmoid
  | .silu => Skips.silu

end LinearHybrid
