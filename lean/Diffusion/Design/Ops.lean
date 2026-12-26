import Diffusion.Design.Scores
import SkipsLean.Network.Attention

/-!
# The operations of the released designs

Paper, Appendix A. The networks Qwen-Image-2.1, Qwen-Image and Wan 2.2 are built from the operations
of this file. They act on the row of one token.

* `lnRow`: "LayerNorm is `N(h P)` with `P = I - 𝟏 𝟏^⊤/d` […]: it subtracts the mean of every row
  first."
* `softmaxRow`: the attention weights of a token from its scores for the tokens that it sees.
* `angles`: "rotary embeddings on three axes": every rotation plane of a head belongs to an axis and
  has a frequency, and it is turned by the frequency times the difference of the positions on this
  axis.
* `tanhGelu`: "GELU is its `tanh` approximation in all three designs".
-/

namespace Diffusion

open Matrix
open Skips (rmsRow)

/-- **LayerNorm of one row,** without a gain and a bias: the mean is subtracted, and then the row
passes through RMSNorm. -/
noncomputable def lnRow {d : Type*} [Fintype d] (ε : ℝ) (h : d → ℝ) : d → ℝ :=
  rmsRow ε fun j => h j - (∑ i, h i) / (Fintype.card d : ℝ)

/-- **The attention weights of one token:** the softmax of its scores `z` over the tokens that it
sees, and `0` for the other tokens. -/
noncomputable def softmaxRow {Q : Type*} [Fintype Q] (sees : Q → Prop) [DecidablePred sees]
    (z : Q → ℝ) : Q → ℝ :=
  fun q => if sees q then Real.exp (z q) / ∑ q', if sees q' then Real.exp (z q') else 0 else 0

/-- These are the attention weights of `SkipsLean`. -/
theorem attnWeights_eq_softmaxRow {T : Type*} [Fintype T] (sees : T → T → Prop)
    [DecidableRel sees] (Z : Matrix T T ℝ) (r : T) :
    Skips.attnWeights sees Z r = softmaxRow (sees r) (Z r) := rfl

/-- **The angles of the rotation planes of a head** for two tokens whose positions on the three axes
differ by `δ`: the plane `j` belongs to the axis `axis j` and has the frequency `freq j`. -/
def angles {p : Type*} (axis : p → Fin 3) (freq : p → ℝ) (δ : Fin 3 → ℤ) : p → ℝ :=
  fun j => freq j * (δ (axis j) : ℝ)

/-- **The `tanh` approximation of GELU:** `z/2 (1 + tanh(√(2/π) (z + 0.044715 z³)))`. -/
noncomputable def tanhGelu (z : ℝ) : ℝ :=
  z / 2 * (1 + Real.tanh (Real.sqrt (2 / Real.pi) * (z + 0.044715 * z ^ 3)))

end Diffusion
