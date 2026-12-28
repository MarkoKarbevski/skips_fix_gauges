import LSTM.General.Blocks
import LSTM.General.Slots
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Recurrent layers

Paper, equation (1): "An LSTM layer with `n` cells reads one row `v_t ∈ ℝ^{1×d}` at every token `t`.
It keeps a row `c_t ∈ ℝ^{1×n}`, the content of its cells, and computes
`i_t = σ(v_t W_i + r_{t-1} R_i + b_i)`, `f_t = σ(v_t W_f + r_{t-1} R_f + b_f)`,
`o_t = σ(v_t W_o + r_{t-1} R_o + b_o)`, `z_t = tanh(v_t W_z + r_{t-1} R_z + b_z)`,
`c_t = f_t ⊙ c_{t-1} + i_t ⊙ z_t`, `m_t = o_t ⊙ tanh(c_t)`, […] and `c_0 = 0`, `r_0 = 0`."
Appendix A: "*Peephole weights* are rows `p_i, p_f, p_o ∈ ℝ^{1×n}`. They add `c_{t-1} ⊙ p_i` to
`e^i_t`, `c_{t-1} ⊙ p_f` to `e^f_t` and `c_t ⊙ p_o` to `e^o_t`." Equations (4) and (5) are the GRU
layer and the sLSTM layer.

* `Cells`: the cells of a recurrent layer. They read the inputs `v` and, from the previous token,
  `r_{t-1} = m_{t-1} K`, where `K` is the identity or the projection of the layer.
* `lstm`, `slstm`, `gru`: the three kinds of cells.
* `cellBlock`: **a layer with its normalization and its skip,** `h ↦ h A + m P`, where the cells
  read `v = χ(h)`. Here `P` is the identity in a plain layer and trained in a projected one, and `A`
  is zero, the identity or trained.

The columns of the matrices `W_g` for all gates `g` are the columns of one matrix `W`, with the
column `(g, j)` for the gate `g` of the cell `j`; the same for `R_g` and `b_g`.
-/

namespace LSTM

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d n ρ : Type}

/-- **The cells of a recurrent layer:** `n` cells that read inputs of width `d` and `ρ` numbers from
the previous token. `out T w K v` has the outputs `m_t` of the cells as its rows, for `T` tokens
with the inputs `v_t`, if the cells read back `r_t = m_t K`. -/
structure Cells (d n ρ : Type) where
  Wt : Type
  [normedWt : NormedAddCommGroup Wt]
  [spaceWt : NormedSpace ℝ Wt]
  [finiteWt : FiniteDimensional ℝ Wt]
  out : ∀ T : ℕ, Wt → Matrix n ρ ℝ → Matrix (Fin T) d ℝ → Matrix (Fin T) n ℝ

attribute [instance] Cells.normedWt Cells.spaceWt Cells.finiteWt

/-- The arguments `v_t W_g + r_{t-1} R_g + b_g` of all gates and cells, for one token. -/
def arg {J : Type} [Fintype d] [Fintype ρ] (W : Matrix d J ℝ) (R : Matrix ρ J ℝ) (b : J → ℝ)
    (v : d → ℝ) (r : ρ → ℝ) : J → ℝ :=
  v ᵥ* W + r ᵥ* R + b

/-! ### LSTM cells -/

/-- The input gate `i`, the forget gate `f` and the output gate `o` of a cell, and its new content
`z`. -/
inductive Gate
  | i | f | o | z
  deriving DecidableEq

instance : Fintype Gate := ⟨{.i, .f, .o, .z}, fun g => by cases g <;> decide⟩

/-- The gates with peephole weights. -/
inductive Peep
  | i | f | o
  deriving DecidableEq

instance : Fintype Peep := ⟨{.i, .f, .o}, fun g => by cases g <;> decide⟩

/-- **One token of LSTM cells:** from the arguments `e` of the gates, the peephole weights `π` and
the content `c` before the token, the content and the output after it. -/
noncomputable def lstmStep (e : Gate × n → ℝ) (π : Peep × n → ℝ) (c : n → ℝ) :
    (n → ℝ) × (n → ℝ) :=
  let c' : n → ℝ := fun j => Real.sigmoid (e (.f, j) + c j * π (.f, j)) * c j
    + Real.sigmoid (e (.i, j) + c j * π (.i, j)) * Real.tanh (e (.z, j))
  (c', fun j => Real.sigmoid (e (.o, j) + c' j * π (.o, j)) * Real.tanh (c' j))

section Finite

variable [Fintype d] [Fintype n] [Fintype ρ]

/-- The content and the output of LSTM cells before the first token and after every token. -/
noncomputable def lstmStates {T : ℕ} (W : Matrix d (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ)
    (b : Gate × n → ℝ) (π : Peep × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ) :
    Fin (T + 1) → (n → ℝ) × (n → ℝ) :=
  Fin.induction (0, 0) fun t s => lstmStep (arg W R b (v t) (s.2 ᵥ* K)) π s.1

/-- **LSTM cells,** equation (1), with the weights `(W, R, b, π)`. The peephole weights `π` are
trained or fixed to zero. -/
noncomputable def lstm (p : Slot (Peep × n → ℝ)) : Cells d n ρ where
  Wt := Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q
  out _ w K v := Matrix.of fun t =>
    (lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K v t.succ).2

/-! ### sLSTM cells -/

/-- **One token of sLSTM cells,** equation (5): the content `c`, the normalizer `ν` and the output
after a token, from the arguments `e` of the gates and the content and the normalizer before it. -/
noncomputable def slstmStep (e : Gate × n → ℝ) (c ν : n → ℝ) : (n → ℝ) × (n → ℝ) × (n → ℝ) :=
  let c' : n → ℝ := fun j =>
    Real.sigmoid (e (.f, j)) * c j + Real.exp (e (.i, j)) * Real.tanh (e (.z, j))
  let ν' : n → ℝ := fun j => Real.sigmoid (e (.f, j)) * ν j + Real.exp (e (.i, j))
  (c', ν', fun j => Real.sigmoid (e (.o, j)) * (c' j / ν' j))

/-- The content, the normalizer and the output of sLSTM cells before the first token and after every
token. -/
noncomputable def slstmStates {T : ℕ} (W : Matrix d (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ)
    (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ) :
    Fin (T + 1) → (n → ℝ) × (n → ℝ) × (n → ℝ) :=
  Fin.induction (0, 0, 0) fun t s => slstmStep (arg W R b (v t) (s.2.2 ᵥ* K)) s.1 s.2.1

/-- **sLSTM cells,** equation (5), with the weights `(W, R, b)`. -/
noncomputable def slstm : Cells d n ρ where
  Wt := Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)
  out _ w K v := Matrix.of fun t => (slstmStates w.1 w.2.1 w.2.2 K v t.succ).2.2

/-! ### GRU cells -/

/-- The gates `u` and `q` of a GRU cell and its new content `z`. -/
inductive GruGate
  | u | q | z
  deriving DecidableEq

instance : Fintype GruGate := ⟨{.u, .q, .z}, fun g => by cases g <;> decide⟩

/-- **One token of GRU cells,** equation (4): the output `m` after the token, from the input `v` and
the output before it. The new content reads the product of the gate `q` and the old output. -/
noncomputable def gruStep (W : Matrix d (GruGate × n) ℝ) (R : Matrix n (GruGate × n) ℝ)
    (b : GruGate × n → ℝ) (v : d → ℝ) (m : n → ℝ) : n → ℝ :=
  let e := arg W R b v m
  let q : n → ℝ := fun j => Real.sigmoid (e (.q, j))
  fun j => (1 - Real.sigmoid (e (.u, j))) * m j
    + Real.sigmoid (e (.u, j)) * Real.tanh (arg W R b v (fun k => q k * m k) (.z, j))

/-- The outputs of GRU cells before the first token and after every token. -/
noncomputable def gruStates {T : ℕ} (W : Matrix d (GruGate × n) ℝ) (R : Matrix n (GruGate × n) ℝ)
    (b : GruGate × n → ℝ) (v : Matrix (Fin T) d ℝ) : Fin (T + 1) → n → ℝ :=
  Fin.induction 0 fun t m => gruStep W R b (v t) m

/-- **GRU cells,** equation (4), with the weights `(W, R, b)`. They always read back their own
outputs. -/
noncomputable def gru : Cells d n n where
  Wt := Matrix d (GruGate × n) ℝ × Matrix n (GruGate × n) ℝ × (GruGate × n → ℝ)
  out _ w _ v := Matrix.of fun t => gruStates w.1 w.2.1 w.2.2 v t.succ

/-! ### A layer with its normalization and its skip -/

/-- **A recurrent layer with its normalization and its skip:** `h ↦ h A + m P`, where `m` are the
outputs of the cells `C` for the inputs `v = χ(h)`. The matrices `P` and `A` are trained or fixed,
and the cells read back `m_t K` with `K = read P`: the identity, if they read back their own
outputs, or `P`, if they read back what the layer writes. -/
noncomputable def cellBlock (C : Cells d n ρ) (read : Matrix n d ℝ → Matrix n ρ ℝ)
    (write : Slot (Matrix n d ℝ)) (skip : Slot (Matrix d d ℝ)) (χ : Normalization) : Block d where
  Wt := C.Wt × write.Q × skip.Q
  out T q h := h * skip.val q.2.2
    + C.out T q.1 (read (write.val q.2.1)) (χ.map h) * write.val q.2.1

end Finite

end LSTM
