import Diffusion.Design.Ops
import Diffusion.General.FunDim
import Diffusion.Pathway.Generic

/-!
# The design of Qwen-Image-2.1

Paper, Appendix A ("Qwen-Image-2.1"): "The transformer has `L/2 = 32` blocks of an attention and a
SwiGLU layer, `d = 4096`, `H = 32` heads of width `128` with query-key normalization and rotary
embeddings on three axes, and `d_hidden = 12288`. It has no biases, and LayerNorm without gains. The
input sequence holds text tokens, tokens of condition images and tokens of the target image. A text
token with the embedding `c ∈ ℝ^{1×d_text}`, `d_text = 4096`, enters as `GELU(ν(c)[γ] T_1) T_2`,
`T_1 ∈ ℝ^{d_text×d}`, `T_2 ∈ ℝ^{d×d}`, with RMSNorm `ν` and a gain `γ`. An image token `x ∈
ℝ^{1×d_in}` enters as `x E`, and the output at the target tokens is read through `D`, with `d_in =
d_out = 64`. […] The modulation is (4) without biases. As in the other two designs, `τ` has `128`
frequencies, `A` has the size `256 × d`, `B` has the size `d × d`, and `d_c = d`. All attention
layers share the scale `1 + φ(t) M_1` and the gate `tanh(φ(t) M_2)`, all MLP layers share another
such pair, and the readout has the scale `1 + φ(t) M_5`. Text and condition tokens use the
modulation at `t = 0`, target tokens the one at `t`."

* `Design`: the sizes and constants; `Design.Entry`: the entries of its weights, `θ : Entry → ℝ`.
* `Layout`: a sequence of tokens, with the kind and the position of every token and the mask.
* `Design.eval`: the output of the network at a target token.
* `Design.params`: the number of parameters; `Design.redundant`: the number of redundant ones in
  Theorem 5.
-/

namespace Diffusion.Qwen21

open Matrix
open Skips (rmsRow silu)
open scoped Matrix.Norms.Elementwise

/-- **The design of Qwen-Image-2.1 at any sizes.** The heads have the width `d_h = 2 p`, for `p`
rotation planes, and the hidden states the width `d = H d_h`. -/
structure Design where
  /-- the number `L/2` of blocks, each an attention layer and a SwiGLU layer -/
  B : ℕ
  /-- the number of heads -/
  H : ℕ
  /-- the number of rotation planes of a head -/
  p : ℕ
  /-- the number `d_hidden` of hidden units of a SwiGLU layer -/
  hid : ℕ
  /-- the width `d_text` of the texts -/
  text : ℕ
  /-- the width `d_in` of the image tokens of the input -/
  dIn : ℕ
  /-- the width `d_out` of the image tokens of the output -/
  dOut : ℕ
  /-- the number of frequencies in `τ(t)` -/
  R : ℕ
  /-- the frequencies in `τ(t)` -/
  ω : Fin R → ℝ
  /-- the axis (frame, height or width) of every rotation plane -/
  axis : Fin p → Fin 3
  /-- the frequency of every rotation plane -/
  freq : Fin p → ℝ
  /-- the activation of the text projection -/
  act : ℝ → ℝ
  /-- the constant of the LayerNorms -/
  ε : ℝ
  /-- the constant of the normalization of queries and keys -/
  εq : ℝ
  /-- the constant of the normalization of the text -/
  εt : ℝ

namespace Design

variable (N : Design)

/-- **The width of the hidden states,** `d = H d_h`. -/
def d : ℕ := N.H * (2 * N.p)

/-- The coordinates of a head: a rotation plane and one of its two coordinates. -/
abbrev Head : Type := Fin N.p × Fin 2

set_option synthInstance.maxSize 1000 in
/-- **The entries of the weights.** -/
inductive Entry (N : Design) : Type
  /-- the gain `γ` of the text -/
  | gain (a : Fin N.text)
  /-- the matrix `T_1` of the text projection -/
  | T₁ (a : Fin N.text) (j : Fin N.d)
  /-- the matrix `T_2` of the text projection -/
  | T₂ (i j : Fin N.d)
  /-- the embedding `E` -/
  | E (a : Fin N.dIn) (j : Fin N.d)
  /-- the matrix `W_Q` of the head `i` in the block `b` -/
  | WQ (b : Fin N.B) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the matrix `W_K` -/
  | WK (b : Fin N.B) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the matrix `W_V` -/
  | WV (b : Fin N.B) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the matrix `W_O` -/
  | WO (b : Fin N.B) (i : Fin N.H) (x : Fin N.p × Fin 2) (a : Fin N.d)
  /-- the gain `γ_Q`, which the heads of a layer share -/
  | gQ (b : Fin N.B) (x : Fin N.p × Fin 2)
  /-- the gain `γ_K`, which the heads of a layer share -/
  | gK (b : Fin N.B) (x : Fin N.p × Fin 2)
  /-- the gate column `c_j` of the hidden unit `j` -/
  | gate (b : Fin N.B) (a : Fin N.d) (j : Fin N.hid)
  /-- the value column `e_j` of the hidden unit `j` -/
  | value (b : Fin N.B) (a : Fin N.d) (j : Fin N.hid)
  /-- the output row `a_j` of the hidden unit `j` -/
  | output (b : Fin N.B) (j : Fin N.hid) (a : Fin N.d)
  /-- the matrix `A` of the timestep pathway, with one row for every cosine and every sine -/
  | A (r : Fin N.R ⊕ Fin N.R) (j : Fin N.d)
  /-- the matrix `B` of the timestep pathway -/
  | B (i j : Fin N.d)
  /-- the matrices `M_1, …, M_5` of the timestep pathway -/
  | M (k : Fin 5) (i j : Fin N.d)
  /-- the readout `D` -/
  | D (a : Fin N.d) (o : Fin N.dOut)
  deriving DecidableEq, Fintype

/-- **The weights,** one number for every entry. -/
abbrev Wts : Type := N.Entry → ℝ

end Design

/-! ### Sequences of tokens -/

/-- The kinds of tokens. -/
inductive Kind
  | text | condition | target
  deriving DecidableEq

/-- **A sequence of tokens,** with the kind of every token, its position on the three axes and the
mask: `sees r q` says that the token `r` attends to the token `q`. -/
structure Layout where
  n : ℕ
  kind : Fin n → Kind
  pos : Fin n → Fin 3 → ℤ
  sees : Fin n → Fin n → Prop
  [dec : DecidableRel sees]

instance (Λ : Layout) : DecidableRel Λ.sees := Λ.dec

/-- **An input:** a sequence of tokens, the embeddings `c` of its text tokens and the rows `x` of
its image tokens, a timestep `t`, and the target token `r` at which the output is read. (Every token
has a row in `c` and in `x`; the network uses the one that belongs to its kind.) -/
structure Input (N : Design) where
  Λ : Layout
  c : Fin Λ.n → Fin N.text → ℝ
  x : Fin Λ.n → Fin N.dIn → ℝ
  t : ℝ
  r : Fin Λ.n

/-! ### The network -/

namespace Design

variable {N : Design}

section Eval

variable (θ : N.Wts)

/-- The output `φ(t)` of the timestep pathway: (4) without biases. -/
noncomputable def φ (t : ℝ) : Fin N.d → ℝ :=
  pathway N.ω (noBias (Fin N.R) (Fin N.d) (Fin N.d)
    (Matrix.of fun r j => θ (.A r j), Matrix.of fun i j => θ (.B i j))) t

/-- The row `φ(t) M_k`. -/
noncomputable def mod (k : Fin 5) (t : ℝ) : Fin N.d → ℝ :=
  φ θ t ᵥ* Matrix.of fun i j => θ (.M k i j)

/-- **The scale** `1 + φ(t) M_k`, with `k = 0` for attention layers, `k = 2` for MLP layers and
`k = 4` for the readout. -/
noncomputable def scale (k : Fin 5) (t : ℝ) : Fin N.d → ℝ := fun j => 1 + mod θ k t j

/-- **The gate** `tanh(φ(t) M_k)`, with `k = 1` for attention layers and `k = 3` for MLP layers. -/
noncomputable def gates (k : Fin 5) (t : ℝ) : Fin N.d → ℝ := fun j => Real.tanh (mod θ k t j)

/-- **The embedded row of a text token** with the embedding `c`, equation (5): `GELU(ν(c)[γ] T_1)
T_2`. -/
noncomputable def textRow (c : Fin N.text → ℝ) : Fin N.d → ℝ :=
  (fun i => N.act (((rmsRow N.εt c * fun a => θ (.gain a)) ᵥ* Matrix.of fun a j => θ (.T₁ a j)) i))
    ᵥ* Matrix.of fun i j => θ (.T₂ i j)

/-- **The embedded row of an image token** `x`: `x E`. -/
noncomputable def imageRow (x : Fin N.dIn → ℝ) : Fin N.d → ℝ :=
  x ᵥ* Matrix.of fun a j => θ (.E a j)

/-- The weights in the score of the head `i` of the block `b`. -/
def scoreWts (b : Fin N.B) (i : Fin N.H) : ScoreWts (Fin N.d) N.Head :=
  ((Matrix.of fun a x => θ (.WQ b i a x), Matrix.of fun a x => θ (.WK b i a x)),
    (fun x => θ (.gQ b x), fun x => θ (.gK b x)))

/-- The product `W_{V,i} W_{O,i}` of the head `i` of the block `b`, applied to a row. -/
noncomputable def headOut (b : Fin N.B) (i : Fin N.H) (v : Fin N.d → ℝ) : Fin N.d → ℝ :=
  (v ᵥ* Matrix.of fun a x => θ (.WV b i a x)) ᵥ* Matrix.of fun x a => θ (.WO b i x a)

/-- **The score** that the token `r` gives to the token `q` in the head `i` of the block `b`, for
the rows `v` that the layer reads. In the published code the queries and the keys are rotated by the
positions of their tokens; in the score this is the rotation by the difference of the positions. -/
noncomputable def score (Λ : Layout) (b : Fin N.B) (i : Fin N.H) (v : Fin Λ.n → Fin N.d → ℝ)
    (r q : Fin Λ.n) : ℝ :=
  qkScore N.εq (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r))) (scoreWts θ b i) (v r) (v q)
    / Real.sqrt (2 * N.p : ℕ)

/-- **The attention layer** of the block `b`, at the token `r`. -/
noncomputable def attention (Λ : Layout) (b : Fin N.B) (v : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    Fin N.d → ℝ :=
  ∑ i, ∑ q, softmaxRow (Λ.sees r) (score θ Λ b i v r) q • headOut θ b i (v q)

/-- **The SwiGLU layer** of the block `b`, at the row `v` of a token. -/
noncomputable def swiglu (b : Fin N.B) (v : Fin N.d → ℝ) : Fin N.d → ℝ :=
  ∑ j, (silu (v ⬝ᵥ fun a => θ (.gate b a j)) * (v ⬝ᵥ fun a => θ (.value b a j)))
    • fun a => θ (.output b j a)

/-- "Text and condition tokens use the modulation at `t = 0`, target tokens the one at `t`." -/
def time (Λ : Layout) (t : ℝ) (r : Fin Λ.n) : ℝ := if Λ.kind r = .target then t else 0

/-- The hidden states before the first block. -/
noncomputable def embed (z : Input N) (r : Fin z.Λ.n) : Fin N.d → ℝ :=
  if z.Λ.kind r = .text then textRow θ (z.c r) else imageRow θ (z.x r)

/-- **The attention layer of a block with its skip connection:** `h + 𝓛(N(h) ⊙ s) ⊙ g`. -/
noncomputable def stepAttention (Λ : Layout) (t : ℝ) (b : Fin N.B) (h : Fin Λ.n → Fin N.d → ℝ) :
    Fin Λ.n → Fin N.d → ℝ :=
  fun r => h r + attention θ Λ b (fun q => lnRow N.ε (h q) * scale θ 0 (time Λ t q)) r
    * gates θ 1 (time Λ t r)

/-- **The SwiGLU layer of a block with its skip connection.** -/
noncomputable def stepSwiglu (Λ : Layout) (t : ℝ) (b : Fin N.B) (h : Fin Λ.n → Fin N.d → ℝ) :
    Fin Λ.n → Fin N.d → ℝ :=
  fun r => h r + swiglu θ b (lnRow N.ε (h r) * scale θ 2 (time Λ t r)) * gates θ 3 (time Λ t r)

/-- **The hidden states after `b` blocks.** -/
noncomputable def hidden (z : Input N) : (b : ℕ) → b ≤ N.B → Fin z.Λ.n → Fin N.d → ℝ
  | 0, _ => embed θ z
  | b + 1, hb => stepSwiglu θ z.Λ z.t ⟨b, hb⟩
      (stepAttention θ z.Λ z.t ⟨b, hb⟩ (hidden z b (Nat.le_of_succ_le hb)))

/-- **The output of the network** at the token `r` of the input: `(N(h_L) ⊙ (1 + φ(t) M_5)) D`. -/
noncomputable def eval (z : Input N) : Fin N.dOut → ℝ :=
  (lnRow N.ε (hidden θ z N.B le_rfl z.r) * scale θ 4 z.t) ᵥ* Matrix.of fun a o => θ (.D a o)

end Eval

/-! ### The number of parameters -/

variable (N)

/-- The number of parameters. -/
def params : ℕ :=
  (N.text + N.text * N.d + N.d * N.d) + N.dIn * N.d
    + N.B * (4 * (N.H * (N.d * (2 * N.p))) + 2 * (2 * N.p) + 3 * (N.d * N.hid))
    + (2 * N.R * N.d + N.d * N.d + 5 * (N.d * N.d)) + N.d * N.dOut

/-- **The number of redundant parameters in Theorem 5:**
`L/2 (H d_h² + d_h/2 + d_hidden) + (d_text + d + d_in)`. -/
def redundant : ℕ := N.B * (N.H * (2 * N.p) ^ 2 + N.p + N.hid) + (N.text + N.d + N.dIn)

end Design

end Diffusion.Qwen21
