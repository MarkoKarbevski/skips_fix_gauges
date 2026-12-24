import SkipsLean.Lossless.Theorem
import SkipsLean.Network.Transformer

/-!
# The explicit reductions of a transformer

Paper (extended abstract): Appendix B, "Exact reduction inside the layers", parts (i) to (iii), with
Propositions 1 and 8 for the changes of basis.

(i) "[…] turns the first `d_h` rows of `W_{Q,i}` and of `W_{V,i}` into the identity. This fixes
`2 d_h²` entries per head. […]" (ii) "For hidden unit `i`, the rescaling […] with `λ` the
first entry of `e_i`, which is nonzero for almost all weights, turns this entry into `1`. This
fixes one entry per hidden unit." (iii) "The maps of (i) and (ii) and the changes of basis can
be applied together, without changing the function […]. In a residual network, apply [the change of
basis of all hidden states] with `W_1` the first `d_model` columns of the readout `D`, then (i) and
(ii) in every layer. In a skipless network, apply the change of basis `G_0` at `h_0` that turns the
first `d_model` rows of `E` into the identity, and then, for `ℓ = 1, …, L` in this order, (i) and
(ii) in layer `ℓ` followed by the change of basis `G_ℓ` at `h_ℓ` that turns the first `d_model`
rows of `W_write^ℓ` into the identity. Under pre-RMSNorm these changes of basis are orthogonal, and
a triangular matrix takes the place of the identity. The number of fixed entries is `d_model² +
layer symmetries` with identity skips, `(L+1) d_model² + layer symmetries` without skips, with
`d_model (d_model - 1)/2` in the place of `d_model²` under pre-RMSNorm."

Here "the first rows" are any rows chosen in advance, by injections (`ReductionRows`). The networks
are those of attention blocks and gated blocks, or of attention blocks and MLP blocks, in any order
(`Network/Transformer.lean`). A set of fixed entries is given by a predicate on the entries, and the
values by a function: zeros and ones.

* `insideGated`, `insideMlp`: the entries fixed inside the layers, with the values `insideValue…`.
* `basisSkipless`, `basisResidual`: the entries fixed by the changes of basis without normalization;
  `basisSkiplessRMS`, `basisResidualRMS`: under pre-RMSNorm, the entries on one side of the
  diagonal.
* `isLosslessReduction_…`: fixing these entries is lossless, for almost all weights.
* `card_…`: how many entries are fixed.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ}

/-- The rows and columns at which entries are fixed: `d` rows of the embedding, `d` columns of the
readout, `d_h` rows of the queries and of the values of the heads of block `ℓ`, `d` rows of the
write of block `ℓ` (which has a row for every coordinate of every head and for every hidden unit),
and one row of the value matrix of the gated blocks. -/
structure ReductionRows (dIn d dOut : Type*) {L : ℕ} (H dh hid : Fin L → Type) where
  /-- rows of the embedding -/
  rowE : d ↪ dIn
  /-- columns of the readout -/
  colD : d ↪ dOut
  /-- rows of `W_{Q,i}` and `W_{V,i}` for the heads `i` of block `ℓ` -/
  rowHead : ∀ ℓ, dh ℓ ↪ d
  /-- rows of the write of block `ℓ` -/
  rowWrite : ∀ ℓ, d ↪ (H ℓ × dh ℓ) ⊕ hid ℓ
  /-- the row of the value matrix of a gated block in which the entries become `1` -/
  rowValue : d

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]

section Entries

variable [Fintype T] (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ)
  (χ : Matrix T d ℝ → Matrix T d ℝ) (R : ReductionRows dIn d dOut H dh hid)

/-! ### Attention blocks and gated blocks -/

/-- The entries fixed inside the layers of a network of attention blocks and gated blocks: the rows
`rowHead` of the queries and of the values of every head, and the row `rowValue` of the value matrix
of the gated units. -/
def insideGated : Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inr (.inl ⟨ℓ, j, .inl (_, .inl _)⟩) => ∃ k, j = R.rowHead ℓ k
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr _))⟩) => ∃ k, j = R.rowHead ℓ k
  | .inr (.inl ⟨_, j, .inr (.inr _)⟩) => j = R.rowValue
  | _ => False

/-- The entries fixed by the changes of basis without skips: the rows `rowE` of the embedding and
the rows `rowWrite` of every write. -/
def basisSkiplessGated :
    Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, _) => ∃ i, x = R.rowE i
  | .inr (.inr (.inl ⟨ℓ, p, _⟩)) => ∃ i, p = R.rowWrite ℓ i
  | _ => False

/-- The entries fixed by the one change of basis of a residual network: the columns `colD` of the
readout. -/
def basisResidualGated :
    Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inr (.inr (.inr (_, y))) => ∃ j, y = R.colD j
  | _ => False

/-- The same under pre-RMSNorm, without skips: the entries above the diagonal of the square matrices
that the rows `rowE` and `rowWrite` form. -/
def basisSkiplessGatedRMS [LinearOrder d] :
    Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, j) => ∃ i, x = R.rowE i ∧ i < j
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => ∃ i, p = R.rowWrite ℓ i ∧ i < j
  | _ => False

/-- The same under pre-RMSNorm, with identity skips: the entries below the diagonal of the square
matrix that the columns `colD` of the readout form. -/
def basisResidualGatedRMS [LinearOrder d] :
    Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inr (.inr (.inr (i, y))) => ∃ j, y = R.colD j ∧ j < i
  | _ => False

open Classical in
/-- The fixed values without normalization: the rows `rowE`, `rowWrite`, `rowHead` form identity
matrices, and so do the columns `colD`; the row `rowValue` of the values of the gated units is `1`.
-/
noncomputable def fixedValueGated :
    Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → ℝ
  | .inl (x, j) => if x = R.rowE j then 1 else 0
  | .inr (.inl ⟨ℓ, j, .inl (_, .inl k)⟩) => if j = R.rowHead ℓ k then 1 else 0
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr k))⟩) => if j = R.rowHead ℓ k then 1 else 0
  | .inr (.inl ⟨_, _, .inr (.inr _)⟩) => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => if p = R.rowWrite ℓ j then 1 else 0
  | .inr (.inr (.inr (i, y))) => if y = R.colD i then 1 else 0

/-! ### Attention blocks and MLP blocks -/

/-- The entries fixed inside the layers of a network of attention blocks and MLP blocks: the rows
`rowHead` of the queries and of the values of every head. -/
def insideMlp : Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inr (.inl ⟨ℓ, j, .inl (_, .inl _)⟩) => ∃ k, j = R.rowHead ℓ k
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr _))⟩) => ∃ k, j = R.rowHead ℓ k
  | _ => False

/-- The entries fixed by the changes of basis without skips: the rows `rowE` of the embedding and
the rows `rowWrite` of every write. -/
def basisSkiplessMlp :
    Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, _) => ∃ i, x = R.rowE i
  | .inr (.inr (.inl ⟨ℓ, p, _⟩)) => ∃ i, p = R.rowWrite ℓ i
  | _ => False

/-- The entries fixed by the one change of basis of a residual network: the columns `colD` of the
readout. -/
def basisResidualMlp :
    Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inr (.inr (.inr (_, y))) => ∃ j, y = R.colD j
  | _ => False

/-- The same under pre-RMSNorm, without skips: the entries above the diagonal of the square matrices
that the rows `rowE` and `rowWrite` form. -/
def basisSkiplessMlpRMS [LinearOrder d] :
    Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, j) => ∃ i, x = R.rowE i ∧ i < j
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => ∃ i, p = R.rowWrite ℓ i ∧ i < j
  | _ => False

/-- The same under pre-RMSNorm, with identity skips: the entries below the diagonal of the square
matrix that the columns `colD` of the readout form. -/
def basisResidualMlpRMS [LinearOrder d] :
    Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inr (.inr (.inr (i, y))) => ∃ j, y = R.colD j ∧ j < i
  | _ => False

open Classical in
/-- The fixed values without normalization: the rows `rowE`, `rowWrite`, `rowHead` form identity
matrices, and so do the columns `colD`. -/
noncomputable def fixedValueMlp :
    Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → ℝ
  | .inl (x, j) => if x = R.rowE j then 1 else 0
  | .inr (.inl ⟨ℓ, j, .inl (_, .inl k)⟩) => if j = R.rowHead ℓ k then 1 else 0
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr k))⟩) => if j = R.rowHead ℓ k then 1 else 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => if p = R.rowWrite ℓ j then 1 else 0
  | .inr (.inr (.inr (i, y))) => if y = R.colD i then 1 else 0

end Entries

end Skips
