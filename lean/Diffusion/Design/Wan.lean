import Diffusion.Design.Ops
import Diffusion.Design.Sizes
import Diffusion.Pathway.Defs

/-!
# The design of Wan 2.2

Paper, Appendix A ("Wan 2.2"): "T2V-A14B has two networks with `40` blocks, `d = 5120` and `d_hidden
= 13824`, and TI2V-5B has one with `30` blocks, `d = 3072` and `d_hidden = 14336`. The heads have
width `128`. A block has a self-attention layer with rotary embeddings, a cross-attention layer from
the video to the text, and a GELU layer. All matrices have biases, and the RMSNorms of queries and
keys run over all heads together, with gains of `d` entries. The first and the last layer of a block
have a scale, a shift and a gate, the six rows `m_ℓ + φ(t) M + m` with `1` added to the scales. Here
`M` and `m` are shared by the blocks, and `m_ℓ` belongs to the block. The cross-attention layer
reads a LayerNorm with a gain and a bias and has no modulation. The readout has the scale `1 + m' +
e(t)` and the shift `m'' + e(t)`, where `e(t)` is the argument of the outer `ψ` in (12). The text
enters as `c = GELU(· T_1 + b_1) T_2 + b_2`, and the keys and values of every cross-attention layer
read `c`. In TI2V-5B the timestep can differ between the tokens."

* `Entry`: the entries of the weights, `θ : Entry N → ℝ`.
* `Layout`: the video tokens and text tokens of an input, with positions and masks.
* `eval`: the output of the network at a video token.
* `params`: the number of parameters.
-/

namespace Diffusion.Wan

open Matrix
open Skips (rmsRow silu)

/-- The two attention layers of a block. -/
inductive Attn
  | self | cross
  deriving DecidableEq

instance : Fintype Attn := ⟨{.self, .cross}, fun z => by cases z <;> decide⟩

/-- The two layers of a block that are modulated: the self-attention layer and the GELU layer. -/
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
/-- **The entries of the weights.** `b` numbers the blocks, `z` the attention layers of a block, and
`i` the heads. -/
inductive Entry (N : Sizes) : Type
  /-- the embedding `E` of the video tokens -/
  | E (a : Fin N.dIn) (j : Fin N.d)
  /-- the bias of `E` -/
  | bE (j : Fin N.d)
  /-- the matrix `T_1` of the text projection -/
  | T₁ (a : Fin N.text) (j : Fin N.d)
  /-- its bias `b_1` -/
  | b₁ (j : Fin N.d)
  /-- the matrix `T_2` of the text projection -/
  | T₂ (i j : Fin N.d)
  /-- its bias `b_2` -/
  | b₂ (j : Fin N.d)
  /-- the matrix `A` of the timestep pathway -/
  | A (r : Fin N.R ⊕ Fin N.R) (j : Fin N.d)
  /-- the bias `a` of the timestep pathway -/
  | bA (j : Fin N.d)
  /-- the matrix `B` of the timestep pathway -/
  | B (i j : Fin N.d)
  /-- the bias `b` of the timestep pathway -/
  | bB (j : Fin N.d)
  /-- the matrix `M`, shared by the blocks, that computes the shifts, scales and gates from `φ(t)`
  -/
  | M (l : Layer) (k : Role) (i j : Fin N.d)
  /-- its bias `m` -/
  | m (l : Layer) (k : Role) (j : Fin N.d)
  /-- the constants `m_ℓ` of a block -/
  | const (b : Fin N.B) (l : Layer) (k : Role) (j : Fin N.d)
  /-- the matrix `W_Q` -/
  | WQ (b : Fin N.B) (z : Attn) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the bias of the queries -/
  | bQ (b : Fin N.B) (z : Attn) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the matrix `W_K` -/
  | WK (b : Fin N.B) (z : Attn) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the bias of the keys -/
  | bK (b : Fin N.B) (z : Attn) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the matrix `W_V` -/
  | WV (b : Fin N.B) (z : Attn) (i : Fin N.H) (a : Fin N.d) (x : Fin N.p × Fin 2)
  /-- the bias of the values -/
  | bV (b : Fin N.B) (z : Attn) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the matrix `W_O` -/
  | WO (b : Fin N.B) (z : Attn) (i : Fin N.H) (x : Fin N.p × Fin 2) (a : Fin N.d)
  /-- the bias of the output of the attention layer -/
  | bO (b : Fin N.B) (z : Attn) (a : Fin N.d)
  /-- the gain `γ_Q`, with an entry for every coordinate of every head -/
  | gQ (b : Fin N.B) (z : Attn) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the gain `γ_K`, with an entry for every coordinate of every head -/
  | gK (b : Fin N.B) (z : Attn) (i : Fin N.H) (x : Fin N.p × Fin 2)
  /-- the gain of the LayerNorm in front of the cross-attention layer -/
  | gain (b : Fin N.B) (j : Fin N.d)
  /-- its bias -/
  | bias (b : Fin N.B) (j : Fin N.d)
  /-- the matrix that the GELU layer reads through -/
  | read (b : Fin N.B) (a : Fin N.d) (j : Fin N.hid)
  /-- its bias -/
  | bRead (b : Fin N.B) (j : Fin N.hid)
  /-- the matrix that the GELU layer writes through -/
  | write (b : Fin N.B) (j : Fin N.hid) (a : Fin N.d)
  /-- its bias -/
  | bWrite (b : Fin N.B) (a : Fin N.d)
  /-- the constant `m'` in the scale of the readout -/
  | outScale (j : Fin N.d)
  /-- the constant `m''` in the shift of the readout -/
  | outShift (j : Fin N.d)
  /-- the readout `D` -/
  | D (a : Fin N.d) (o : Fin N.dOut)
  /-- the bias of `D` -/
  | bD (o : Fin N.dOut)
  deriving DecidableEq, Fintype

/-- **The weights,** one number for every entry. -/
abbrev Wts (N : Sizes) : Type := Entry N → ℝ

/-- **The tokens of an input:** `n` video tokens with their positions on the three axes, `nT` text
tokens, and the masks: `sees r q` says that the video token `r` attends to the video token `q`, and
`seesText r q` that it attends to the text token `q`. Every video token attends to some video token
and to some text token. -/
structure Layout where
  n : ℕ
  nT : ℕ
  pos : Fin n → Fin 3 → ℤ
  sees : Fin n → Fin n → Prop
  [dec : DecidableRel sees]
  exists_sees : ∀ r, ∃ q, sees r q
  seesText : Fin n → Fin nT → Prop
  [decText : ∀ r, DecidablePred (seesText r)]
  exists_seesText : ∀ r, ∃ q, seesText r q

instance (Λ : Layout) : DecidableRel Λ.sees := Λ.dec

instance (Λ : Layout) (r : Fin Λ.n) : DecidablePred (Λ.seesText r) := Λ.decText r

/-- **An input:** the tokens, the embeddings `c` of the text tokens and the rows `x` of the video
tokens, a timestep `t` for every video token, and the video token `r` at which the output is read.
-/
structure Input (N : Sizes) where
  Λ : Layout
  c : Fin Λ.nT → Fin N.text → ℝ
  x : Fin Λ.n → Fin N.dIn → ℝ
  t : Fin Λ.n → ℝ
  r : Fin Λ.n

section Eval

variable {N : Sizes} (θ : Wts N)

/-- The weights `((A, a), (B, b))` of the timestep pathway. -/
def pathWts : PathWts (Fin N.R) (Fin N.d) (Fin N.d) :=
  ((Matrix.of fun r j => θ (.A r j), fun j => θ (.bA j)),
    (Matrix.of fun i j => θ (.B i j), fun j => θ (.bB j)))

/-- **The shift, the scale without its `1`, or the gate** of the layer `l` in the block `b`:
`m_ℓ + φ(t) M + m`. -/
noncomputable def mod (b : Fin N.B) (l : Layer) (k : Role) (t : ℝ) : Fin N.d → ℝ :=
  (fun j => θ (.const b l k j)) + (pathway N.ω (pathWts θ) t ᵥ* Matrix.of fun i j => θ (.M l k i j))
    + fun j => θ (.m l k j)

/-- **What a modulated layer reads** at a token with the hidden state `h`:
`N(h) ⊙ (1 + scale) + shift`. -/
noncomputable def reads (b : Fin N.B) (l : Layer) (t : ℝ) (h : Fin N.d → ℝ) : Fin N.d → ℝ :=
  lnRow N.ε h * (1 + mod θ b l .scale t) + mod θ b l .shift t

/-- **What the cross-attention layer reads** at a token with the hidden state `h`: a LayerNorm with
a gain and a bias. -/
noncomputable def readsCross (b : Fin N.B) (h : Fin N.d → ℝ) : Fin N.d → ℝ :=
  lnRow N.ε h * (fun j => θ (.gain b j)) + fun j => θ (.bias b j)

/-- The queries of all heads for the row `v`: the RMSNorm runs over all heads together. -/
noncomputable def query (b : Fin N.B) (z : Attn) (v : Fin N.d → ℝ) :
    Fin N.H × (Fin N.p × Fin 2) → ℝ :=
  rmsRow N.εq (fun y => (v ⬝ᵥ fun a => θ (.WQ b z y.1 a y.2)) + θ (.bQ b z y.1 y.2))
    * fun y => θ (.gQ b z y.1 y.2)

/-- The keys of all heads for the row `v`. -/
noncomputable def key (b : Fin N.B) (z : Attn) (v : Fin N.d → ℝ) :
    Fin N.H × (Fin N.p × Fin 2) → ℝ :=
  rmsRow N.εq (fun y => (v ⬝ᵥ fun a => θ (.WK b z y.1 a y.2)) + θ (.bK b z y.1 y.2))
    * fun y => θ (.gK b z y.1 y.2)

/-- The value of the head `i` for the row `v`. -/
noncomputable def value (b : Fin N.B) (z : Attn) (i : Fin N.H) (v : Fin N.d → ℝ) :
    Fin N.p × Fin 2 → ℝ :=
  (v ᵥ* Matrix.of fun a x => θ (.WV b z i a x)) + fun x => θ (.bV b z i x)

/-- **An attention layer** of the block `b`, for one token that reads `v`: the other tokens `q` give
the rows `u q`, `sees` says which of them the token attends to, and `rot q` holds the angles by
which the planes are rotated in the score of `q`. -/
noncomputable def attention {Q : Type} [Fintype Q] (b : Fin N.B) (z : Attn) (sees : Q → Prop)
    [DecidablePred sees] (rot : Q → Fin N.p → ℝ) (v : Fin N.d → ℝ) (u : Q → Fin N.d → ℝ) :
    Fin N.d → ℝ :=
  (∑ i, (∑ q, softmaxRow sees (fun q =>
      (((fun x => query θ b z v (i, x)) ᵥ* rotPlanes (rot q)) ⬝ᵥ fun x => key θ b z (u q) (i, x))
        / Real.sqrt (2 * N.p : ℕ)) q • value θ b z i (u q))
      ᵥ* Matrix.of fun x a => θ (.WO b z i x a))
    + fun a => θ (.bO b z a)

/-- **The GELU layer** of the block `b`, at the row `v` of a token. -/
noncomputable def mlp (b : Fin N.B) (v : Fin N.d → ℝ) : Fin N.d → ℝ :=
  ((fun j => N.act ((v ⬝ᵥ fun a => θ (.read b a j)) + θ (.bRead b j)))
    ᵥ* Matrix.of fun j a => θ (.write b j a)) + fun a => θ (.bWrite b a)

/-- **The state of a text token** with the embedding `c`: `GELU(c T_1 + b_1) T_2 + b_2`. -/
noncomputable def textState (c : Fin N.text → ℝ) : Fin N.d → ℝ :=
  ((fun i => N.act (((c ᵥ* Matrix.of fun a j => θ (.T₁ a j)) + fun j => θ (.b₁ j)) i))
    ᵥ* Matrix.of fun i j => θ (.T₂ i j)) + fun j => θ (.b₂ j)

/-- The self-attention layer of a block with its skip connection. -/
noncomputable def stepSelf (y : Input N) (b : Fin N.B) (h : Fin y.Λ.n → Fin N.d → ℝ) :
    Fin y.Λ.n → Fin N.d → ℝ :=
  fun r => h r + attention θ b .self (y.Λ.sees r)
      (fun q => angles N.axis N.freq (y.Λ.pos q - y.Λ.pos r)) (reads θ b .attention (y.t r) (h r))
      (fun q => reads θ b .attention (y.t q) (h q)) * mod θ b .attention .gate (y.t r)

/-- The cross-attention layer of a block with its skip connection. It has no gate. -/
noncomputable def stepCross (y : Input N) (b : Fin N.B) (h : Fin y.Λ.n → Fin N.d → ℝ) :
    Fin y.Λ.n → Fin N.d → ℝ :=
  fun r => h r + attention θ b .cross (y.Λ.seesText r) (fun _ => 0) (readsCross θ b (h r))
      fun q => textState θ (y.c q)

/-- The GELU layer of a block with its skip connection. -/
noncomputable def stepMlp (y : Input N) (b : Fin N.B) (h : Fin y.Λ.n → Fin N.d → ℝ) :
    Fin y.Λ.n → Fin N.d → ℝ :=
  fun r => h r + mlp θ b (reads θ b .mlp (y.t r) (h r)) * mod θ b .mlp .gate (y.t r)

/-- **The hidden states after `b` blocks.** -/
noncomputable def hidden (y : Input N) : (b : ℕ) → b ≤ N.B → Fin y.Λ.n → Fin N.d → ℝ
  | 0, _ => fun r => (y.x r ᵥ* Matrix.of fun a j => θ (.E a j)) + fun j => θ (.bE j)
  | b + 1, hb => stepMlp θ y ⟨b, hb⟩ (stepCross θ y ⟨b, hb⟩ (stepSelf θ y ⟨b, hb⟩
      (hidden y b (Nat.le_of_succ_le hb))))

/-- **The output of the network** at the video token `r` of the input. "The readout has the scale `1
+ m' + e(t)` and the shift `m'' + e(t)`, where `e(t)` is the argument of the outer `ψ` in (12)." -/
noncomputable def eval (y : Input N) : Fin N.dOut → ℝ :=
  ((lnRow N.ε (hidden θ y N.B le_rfl y.r)
      * (1 + (fun j => θ (.outScale j)) + pathMid N.ω (pathWts θ) (y.t y.r))
    + ((fun j => θ (.outShift j)) + pathMid N.ω (pathWts θ) (y.t y.r)))
    ᵥ* Matrix.of fun a o => θ (.D a o)) + fun o => θ (.bD o)

end Eval

/-- **The number of parameters.** -/
def params (N : Sizes) : ℕ :=
  (N.dIn * N.d + N.d) + (N.text * N.d + N.d + (N.d * N.d + N.d))
    + (2 * N.R * N.d + N.d + (N.d * N.d + N.d)) + 6 * (N.d * N.d + N.d)
    + N.B * (6 * N.d + 2 * (4 * (N.d * N.d + N.d) + 2 * N.d) + 2 * N.d
      + (2 * (N.d * N.hid) + N.hid + N.d))
    + 2 * N.d + (N.d * N.dOut + N.dOut)

end Diffusion.Wan
