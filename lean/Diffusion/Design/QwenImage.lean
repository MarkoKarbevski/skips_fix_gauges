import Diffusion.Design.Ops
import Diffusion.Design.Sizes
import Diffusion.Pathway.Defs

/-!
# The design of Qwen-Image

Paper, Appendix A ("Qwen-Image"): "The transformer has `60` blocks with `d = 3072` and `H = 24`
heads of width `128`. An image stream and a text stream each have query, key, value and output
matrices with biases, query-key gains, and GELU layers of `12288` hidden units. The attention runs
over the tokens of both streams together. Every block computes from `φ(t)`, with weights and biases,
a scale, a gate and a vector that is added after the scale, the *shift*, for each layer of each
stream. The readout has a scale and a shift. The text enters through an RMSNorm with a gain and a
linear map `T`. The output is that of the image stream."

* `Entry`: the entries of the weights, `θ : Entry N → ℝ`.
* `Layout`: the text tokens and image tokens of an input, with positions and mask.
* `eval`: the output of the network at an image token.
* `params`: the number of parameters.
-/

namespace Diffusion.QwenImage

open Matrix
open Skips (rmsRow)

/-- The two streams. -/
inductive Stream
  | image | text
  deriving DecidableEq

instance : Fintype Stream := ⟨{.image, .text}, fun z => by cases z <;> decide⟩

/-- The two layers of a block. -/
inductive Layer
  | attention | mlp
  deriving DecidableEq

instance : Fintype Layer := ⟨{.attention, .mlp}, fun z => by cases z <;> decide⟩

/-- The three rows by which a layer is modulated. -/
inductive Role
  | shift | scale | gate
  deriving DecidableEq

instance : Fintype Role := ⟨{.shift, .scale, .gate}, fun z => by cases z <;> decide⟩

set_option synthInstance.maxSize 1000 in
/-- **The entries of the weights.** `b` numbers the blocks, `z` the streams, and `i` the heads. -/
inductive Entry (N : Sizes) : Type
  /-- the embedding `E` of the image tokens -/
  | E (a : Fin N.dIn) (j : Fin N.d)
  /-- the bias of `E` -/
  | bE (j : Fin N.d)
  /-- the gain of the text -/
  | gain (a : Fin N.text)
  /-- the embedding `T` of the text tokens -/
  | T (a : Fin N.text) (j : Fin N.d)
  /-- the bias of `T` -/
  | bT (j : Fin N.d)
  /-- the matrix `W_Q` -/
  | WQ (b : Fin N.B) (z : Stream) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the bias of the queries -/
  | bQ (b : Fin N.B) (z : Stream) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the matrix `W_K` -/
  | WK (b : Fin N.B) (z : Stream) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the bias of the keys -/
  | bK (b : Fin N.B) (z : Stream) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the matrix `W_V` -/
  | WV (b : Fin N.B) (z : Stream) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the bias of the values -/
  | bV (b : Fin N.B) (z : Stream) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the matrix `W_O` -/
  | WO (b : Fin N.B) (z : Stream) (i : Fin N.H) (x : Fin N.p × Fin 2) (a : Fin N.d)
  /-- the bias of the output of the attention layer -/
  | bO (b : Fin N.B) (z : Stream) (a : Fin N.d)
  /-- the gain `γ_Q`, which the heads share -/
  | gQ (b : Fin N.B) (z : Stream) (x : Fin N.p × Fin 2)
  /-- the gain `γ_K`, which the heads share -/
  | gK (b : Fin N.B) (z : Stream) (x : Fin N.p × Fin 2)
  /-- the matrix that the GELU layer reads through -/
  | read (b : Fin N.B) (z : Stream) (a : Fin N.d) (j : Fin N.hid)
  /-- its bias -/
  | bRead (b : Fin N.B) (z : Stream) (j : Fin N.hid)
  /-- the matrix that the GELU layer writes through -/
  | write (b : Fin N.B) (z : Stream) (j : Fin N.hid) (a : Fin N.d)
  /-- its bias -/
  | bWrite (b : Fin N.B) (z : Stream) (a : Fin N.d)
  /-- the matrix `A` of the timestep pathway -/
  | A (r : Fin N.R ⊕ Fin N.R) (j : Fin N.d)
  /-- the bias `a` of the timestep pathway -/
  | bA (j : Fin N.d)
  /-- the matrix `B` of the timestep pathway -/
  | B (i j : Fin N.d)
  /-- the bias `b` of the timestep pathway -/
  | bB (j : Fin N.d)
  /-- the matrix that computes a shift, a scale or a gate of a layer from `φ(t)` -/
  | M (b : Fin N.B) (z : Stream) (l : Layer) (k : Role) (i j : Fin N.d)
  /-- its bias -/
  | m (b : Fin N.B) (z : Stream) (l : Layer) (k : Role) (j : Fin N.d)
  /-- the matrix that computes the shift of the readout -/
  | MShift (i j : Fin N.d)
  /-- its bias -/
  | mShift (j : Fin N.d)
  /-- the matrix that computes the scale of the readout -/
  | MScale (i j : Fin N.d)
  /-- its bias -/
  | mScale (j : Fin N.d)
  /-- the readout `D` -/
  | D (a : Fin N.d) (o : Fin N.dOut)
  /-- the bias of `D` -/
  | bD (o : Fin N.dOut)
  deriving DecidableEq, Fintype

/-- **The weights,** one number for every entry. -/
abbrev Wts (N : Sizes) : Type := Entry N → ℝ

/-- **The tokens of an input:** `nT` text tokens and `nI` image tokens, the position of every token
on the three axes, and the mask: `sees r q` says that the token `r` attends to the token `q`. Every
token attends to some token. -/
structure Layout where
  nT : ℕ
  nI : ℕ
  pos : Fin nT ⊕ Fin nI → Fin 3 → ℤ
  sees : Fin nT ⊕ Fin nI → Fin nT ⊕ Fin nI → Prop
  [dec : DecidableRel sees]
  exists_sees : ∀ r, ∃ q, sees r q

instance (Λ : Layout) : DecidableRel Λ.sees := Λ.dec

/-- The tokens of both streams. -/
abbrev Layout.Token (Λ : Layout) : Type := Fin Λ.nT ⊕ Fin Λ.nI

/-- The stream of a token. -/
def Layout.stream (Λ : Layout) : Λ.Token → Stream
  | .inl _ => .text
  | .inr _ => .image

/-- **An input:** the tokens, the embeddings `c` of the text tokens and the rows `x` of the image
tokens, a timestep `t`, and the image token `r` at which the output is read. -/
structure Input (N : Sizes) where
  Λ : Layout
  c : Fin Λ.nT → Fin N.text → ℝ
  x : Fin Λ.nI → Fin N.dIn → ℝ
  t : ℝ
  r : Fin Λ.nI

section Eval

variable {N : Sizes} (θ : Wts N)

/-- The output `φ(t)` of the timestep pathway, equation (12). -/
noncomputable def φ (t : ℝ) : Fin N.d → ℝ :=
  pathway N.ω ((Matrix.of fun r j => θ (.A r j), fun j => θ (.bA j)),
    (Matrix.of fun i j => θ (.B i j), fun j => θ (.bB j))) t

/-- **The shift, the scale without its `1`, or the gate** of the layer `l` in the stream `z` of the
block `b`: `φ(t) M + m`. -/
noncomputable def mod (b : Fin N.B) (z : Stream) (l : Layer) (k : Role) (t : ℝ) : Fin N.d → ℝ :=
  (φ θ t ᵥ* Matrix.of fun i j => θ (.M b z l k i j)) + fun j => θ (.m b z l k j)

/-- **What a layer reads** at a token with the hidden state `h`: `N(h) ⊙ (1 + scale) + shift`. -/
noncomputable def reads (b : Fin N.B) (z : Stream) (l : Layer) (t : ℝ) (h : Fin N.d → ℝ) :
    Fin N.d → ℝ :=
  lnRow N.ε h * (1 + mod θ b z l .scale t) + mod θ b z l .shift t

/-- The normalized query of a token in the stream `z` with the row `v`, times the gain. -/
noncomputable def query (b : Fin N.B) (z : Stream) (i : Fin N.H) (v : Fin N.d → ℝ) :
    Fin N.p × Fin 2 → ℝ :=
  rmsRow N.εq ((v ᵥ* Matrix.of fun a x => θ (.WQ b z i a x)) + fun x => θ (.bQ b z i x))
    * fun x => θ (.gQ b z x)

/-- The normalized key of a token in the stream `z` with the row `v`, times the gain. -/
noncomputable def key (b : Fin N.B) (z : Stream) (i : Fin N.H) (v : Fin N.d → ℝ) :
    Fin N.p × Fin 2 → ℝ :=
  rmsRow N.εq ((v ᵥ* Matrix.of fun a x => θ (.WK b z i a x)) + fun x => θ (.bK b z i x))
    * fun x => θ (.gK b z x)

/-- The value of a token in the stream `z` with the row `v`. -/
noncomputable def value (b : Fin N.B) (z : Stream) (i : Fin N.H) (v : Fin N.d → ℝ) :
    Fin N.p × Fin 2 → ℝ :=
  (v ᵥ* Matrix.of fun a x => θ (.WV b z i a x)) + fun x => θ (.bV b z i x)

/-- **The attention layer** of the block `b`, at the token `r`, for the rows `v` that the layer
reads. "The attention runs over the tokens of both streams together." -/
noncomputable def attention (Λ : Layout) (b : Fin N.B) (v : Λ.Token → Fin N.d → ℝ) (r : Λ.Token) :
    Fin N.d → ℝ :=
  (∑ i, (∑ q, softmaxRow (Λ.sees r) (fun q =>
      ((query θ b (Λ.stream r) i (v r) ᵥ* rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r)))
        ⬝ᵥ key θ b (Λ.stream q) i (v q)) / Real.sqrt (2 * N.p : ℕ)) q
      • value θ b (Λ.stream q) i (v q)) ᵥ* Matrix.of fun x a => θ (.WO b (Λ.stream r) i x a))
    + fun a => θ (.bO b (Λ.stream r) a)

/-- **The GELU layer** of the stream `z` in the block `b`, at the row `v` of a token. -/
noncomputable def mlp (b : Fin N.B) (z : Stream) (v : Fin N.d → ℝ) : Fin N.d → ℝ :=
  ((fun j => N.act ((v ⬝ᵥ fun a => θ (.read b z a j)) + θ (.bRead b z j)))
    ᵥ* Matrix.of fun j a => θ (.write b z j a)) + fun a => θ (.bWrite b z a)

/-- The hidden states before the first block. -/
noncomputable def embed (y : Input N) : y.Λ.Token → Fin N.d → ℝ
  | .inl q => ((rmsRow N.εt (y.c q) * fun a => θ (.gain a)) ᵥ* Matrix.of fun a j => θ (.T a j))
      + fun j => θ (.bT j)
  | .inr q => (y.x q ᵥ* Matrix.of fun a j => θ (.E a j)) + fun j => θ (.bE j)

/-- The attention layer of a block with its skip connection. -/
noncomputable def stepAttention (Λ : Layout) (t : ℝ) (b : Fin N.B) (h : Λ.Token → Fin N.d → ℝ) :
    Λ.Token → Fin N.d → ℝ :=
  fun r => h r + attention θ Λ b (fun q => reads θ b (Λ.stream q) .attention t (h q)) r
    * mod θ b (Λ.stream r) .attention .gate t

/-- The GELU layers of a block with their skip connections. -/
noncomputable def stepMlp (Λ : Layout) (t : ℝ) (b : Fin N.B) (h : Λ.Token → Fin N.d → ℝ) :
    Λ.Token → Fin N.d → ℝ :=
  fun r => h r + mlp θ b (Λ.stream r) (reads θ b (Λ.stream r) .mlp t (h r))
    * mod θ b (Λ.stream r) .mlp .gate t

/-- **The hidden states after `b` blocks.** -/
noncomputable def hidden (y : Input N) : (b : ℕ) → b ≤ N.B → y.Λ.Token → Fin N.d → ℝ
  | 0, _ => embed θ y
  | b + 1, hb => stepMlp θ y.Λ y.t ⟨b, hb⟩
      (stepAttention θ y.Λ y.t ⟨b, hb⟩ (hidden y b (Nat.le_of_succ_le hb)))

/-- **The output of the network** at the image token `r` of the input. "The readout has a scale and
a shift. […] The output is that of the image stream." -/
noncomputable def eval (y : Input N) : Fin N.dOut → ℝ :=
  ((lnRow N.ε (hidden θ y N.B le_rfl (.inr y.r))
      * (1 + ((φ θ y.t ᵥ* Matrix.of fun i j => θ (.MScale i j)) + fun j => θ (.mScale j)))
    + ((φ θ y.t ᵥ* Matrix.of fun i j => θ (.MShift i j)) + fun j => θ (.mShift j)))
    ᵥ* Matrix.of fun a o => θ (.D a o)) + fun o => θ (.bD o)

end Eval

/-- **The number of parameters.** -/
def params (N : Sizes) : ℕ :=
  (N.dIn * N.d + N.d) + (N.text + N.text * N.d + N.d)
    + N.B * (2 * (4 * (N.d * N.d) + 4 * N.d + 2 * (2 * N.p)
      + (2 * (N.d * N.hid) + N.hid + N.d) + 6 * (N.d * N.d + N.d)))
    + (2 * N.R * N.d + N.d + (N.d * N.d + N.d)) + 2 * (N.d * N.d + N.d) + (N.d * N.dOut + N.dOut)

end Diffusion.QwenImage
