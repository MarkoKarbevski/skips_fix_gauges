import SkipsLean.Imports

/-!
# The sizes and constants of the released designs

Paper, Appendix A. The networks Qwen-Image and Wan 2.2 (`QwenImage.lean`, `Wan.lean`) are defined at
any sizes. `Sizes` holds the sizes and the constants on which they depend.
-/

namespace Diffusion

/-- **The sizes and constants of a network.** The heads have the width `d_h = 2 p`, for `p` rotation
planes, and the hidden states the width `d = H d_h`. -/
structure Sizes where
  /-- the number of blocks -/
  B : ℕ
  /-- the number of heads -/
  H : ℕ
  /-- the number of rotation planes of a head -/
  p : ℕ
  /-- the number `d_hidden` of hidden units of an MLP layer -/
  hid : ℕ
  /-- the width `d_text` of the texts -/
  text : ℕ
  /-- the width `d_in` of the image or video tokens of the input -/
  dIn : ℕ
  /-- the width `d_out` of the image or video tokens of the output -/
  dOut : ℕ
  /-- the number of frequencies in `τ(t)` -/
  R : ℕ
  /-- the frequencies in `τ(t)` -/
  ω : Fin R → ℝ
  /-- the axis (frame, height or width) of every rotation plane -/
  axis : Fin p → Fin 3
  /-- the frequency of every rotation plane -/
  freq : Fin p → ℝ
  /-- the activation of the MLP layers, GELU or its `tanh` approximation -/
  act : ℝ → ℝ
  /-- the constant of the LayerNorms -/
  ε : ℝ
  /-- the constant of the normalization of queries and keys -/
  εq : ℝ
  /-- the constant of the normalization of the text -/
  εt : ℝ

/-- **The width of the hidden states,** `d = H d_h`. -/
def Sizes.d (N : Sizes) : ℕ := N.H * (2 * N.p)

end Diffusion
