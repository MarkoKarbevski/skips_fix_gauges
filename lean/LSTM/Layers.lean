import LSTM.Cells.Defs
import LSTM.General.Network

/-!
# The networks of the paper

Paper, Section 2, equation (2): "A network of `L` layers maps `x` to `y` by `h_0 = x E`,
`h_ℓ = h_{ℓ-1} A_ℓ + 𝓛_ℓ(χ(h_{ℓ-1}))`, `y = χ(h_L) D`, with a linear embedding `E`, a linear readout
`D`, and the map `𝓛_ℓ` of layer `ℓ`. The skip `A_ℓ` is zero (no skip), the identity (identity skip)
or a trained matrix (learned skip)." The layers are those of Theorem 1 and Proposition 3.

* `Layer`: **the layers:** LSTM layers with or without peephole weights, GRU layers and sLSTM
  layers. An LSTM or sLSTM layer is plain, "so `n = d`, and reads back `r_t = m_t`", or projected
  with `n` cells, and then it "reads back `r_t = m_t P`, which is the recurrent projection […], or
  `r_t = m_t`."
* `Skip`: **the three kinds of skips.**
* `network`: **the network of equation (2).** The normalization `χ` is the identity (`none`), or `N`
  (`rms ε`), "with a fixed constant `ε > 0` for every normalization".
* `numFree`: the number `F` of free segments.
* `numParams`: the number `Params` of parameters.
-/

namespace LSTM

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **A recurrent layer.** A projected layer is given by its number `n` of cells and by whether it
reads back its projection `m_t P` (`recurrent = true`) or the outputs `m_t` of its cells. -/
inductive Layer
  | lstm (peepholes : Bool)
  | projectedLstm (n : ℕ) (recurrent peepholes : Bool)
  | gru
  | slstm
  | projectedSlstm (n : ℕ) (recurrent : Bool)

/-- **A skip:** none, the identity, or a learned matrix. -/
inductive Skip
  | none
  | identity
  | learned

/-- The place of the skip in a layer. -/
noncomputable def Skip.slot (d : ℕ) : Skip → Slot (Matrix (Fin d) (Fin d) ℝ)
  | .none => .fixed 0
  | .identity => .fixed 1
  | .learned => .trained

/-- The place of the peephole weights: trained, or fixed to zero. -/
noncomputable def peepholeSlot (n : ℕ) : Bool → Slot (Peep × Fin n → ℝ)
  | true => .trained
  | false => .fixed 0

namespace Layer

/-- The layer writes its cells directly into the hidden state. -/
def IsPlain : Layer → Prop
  | .projectedLstm _ _ _ | .projectedSlstm _ _ => False
  | _ => True

/-- The scope of the paper: a projected layer has at least `d` cells. -/
def InScope (d : ℕ) : Layer → Prop
  | .projectedLstm n _ _ | .projectedSlstm n _ => d ≤ n
  | _ => True

/-- The number of the sLSTM cells of the layer. -/
def numSlstm (d : ℕ) : Layer → ℕ
  | .slstm => d
  | .projectedSlstm n _ => n
  | _ => 0

/-- The number of the parameters of the layer. An LSTM layer with `n` cells that reads back rows of
width `ρ` has `4 n (d + ρ + 1)` of them, `3 n` more with peephole weights and `n d` more with a
projection. -/
def numParams (d : ℕ) : Layer → ℕ
  | .lstm p => 4 * d * (d + d + 1) + if p then 3 * d else 0
  | .projectedLstm n r p =>
      4 * n * (d + (if r then d else n) + 1) + (if p then 3 * n else 0) + n * d
  | .gru => 3 * d * (d + d + 1)
  | .slstm => 4 * d * (d + d + 1)
  | .projectedSlstm n r => 4 * n * (d + (if r then d else n) + 1) + n * d

/-- **The map `h ↦ h A + 𝓛(χ(h))` of the layer** with its normalization and its skip. -/
noncomputable def block (d : ℕ) (χ : Normalization) (s : Skip) : Layer → Block (Fin d)
  | .lstm p => cellBlock (LSTM.lstm (n := Fin d) (ρ := Fin d) (peepholeSlot d p)) (fun _ => 1)
      (.fixed 1) (s.slot d) χ
  | .projectedLstm n true p => cellBlock (LSTM.lstm (n := Fin n) (ρ := Fin d) (peepholeSlot n p))
      id .trained (s.slot d) χ
  | .projectedLstm n false p => cellBlock (LSTM.lstm (n := Fin n) (ρ := Fin n) (peepholeSlot n p))
      (fun _ => 1) .trained (s.slot d) χ
  | .gru => cellBlock (LSTM.gru (n := Fin d)) (fun _ => 1) (.fixed 1) (s.slot d) χ
  | .slstm => cellBlock (LSTM.slstm (n := Fin d) (ρ := Fin d)) (fun _ => 1) (.fixed 1)
      (s.slot d) χ
  | .projectedSlstm n true => cellBlock (LSTM.slstm (n := Fin n) (ρ := Fin d)) id .trained
      (s.slot d) χ
  | .projectedSlstm n false => cellBlock (LSTM.slstm (n := Fin n) (ρ := Fin n)) (fun _ => 1)
      .trained (s.slot d) χ

end Layer

/-- The number of the parameters of a skip. -/
def Skip.numParams (d : ℕ) : Skip → ℕ
  | .learned => d * d
  | _ => 0

variable {L : ℕ}

/-- What the layers and their skips are for a change of basis. -/
def links (layers : Fin L → Layer) (skips : Fin L → Skip) (ℓ : Fin L) : Link where
  plain := (layers ℓ).IsPlain
  tied := skips ℓ = .identity

/-- **The number `F` of free segments** of a network. -/
noncomputable def numFree (layers : Fin L → Layer) (skips : Fin L → Skip) : ℕ :=
  freeSegments (links layers skips)

/-- **The weights of a network:** the embedding, those of the layers and their skips, and the
readout. -/
abbrev Weights (d dIn dOut : ℕ) (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) : Type :=
  NetParams (Fin d) (Fin dIn) (Fin dOut)
    (BlockWts fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ))

/-- **The network of equation (2)** as a family of functions of its weights, for sequences of `T`
tokens. The layer `ℓ` reads the hidden state `h_{ℓ-1}` through its own normalization, and the
readout reads the last one through its own. -/
noncomputable def network {d dIn dOut : ℕ} (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) (T : ℕ) (θ : Weights d dIn dOut χ layers skips)
    (x : Matrix (Fin T) (Fin dIn) ℝ) : Matrix (Fin T) (Fin dOut) ℝ :=
  chainFam (fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)) (χ (Fin.last L)) T θ x

/-- **The number `Params` of parameters** of a network. -/
def numParams (d dIn dOut : ℕ) (layers : Fin L → Layer) (skips : Fin L → Skip) : ℕ :=
  dIn * d + ∑ ℓ, ((layers ℓ).numParams d + (skips ℓ).numParams d) + d * dOut

end LSTM
