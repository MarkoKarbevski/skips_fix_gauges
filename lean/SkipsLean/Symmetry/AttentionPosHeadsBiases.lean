import SkipsLean.Symmetry.AttentionHeadsBiases
import SkipsLean.Symmetry.AttentionPosHeads

/-!
# Attention blocks with a position bias on the scores and bias vectors: the upper bounds

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 3: "Let every head have a fixed bias `b_i(t, s)` on its scores, as
in ALiBi. Then Theorem B.1 for attention blocks, Lemma A.27 and Theorem 4.7 hold as stated, with
`2 d_h²` layer symmetries per head, on sequences of at least two tokens." Theorem B.1 (i) of the
skips paper is stated "with or without biases": "with biases on the embedding, the block and the
readout, counted in `P`, both values are `2 d_model` lower, and `2 d_model + 2 H d_h` lower for
attention." The note's proof of Theorem 3: "With biases on the queries and keys, the key biases
still shift all scores of a token equally."

Here, for `Arch.attentionPos sees id H dh (fun _ _ _ => 1) b` (`Network/AttentionPos.lean`: no
kernel, a fixed bias `b ℓ i t s` on the scores) with bias vectors (`Network/Biases.lean`: `b_E`,
the read biases `[b_Q | b_K | b_V]`, the write biases `b_O`, and `b_D`), the twins of the two
bounds of `Symmetry/AttentionHeadsBiases.lean`: the symmetries inside the heads with biases (the
changes of basis of queries and keys and of values and outputs, the shift of the key biases, the
value biases moved into the output bias) give, for a mask in which every token sees at least one
token,

* `funDimB_add_le_residual_attentionBias`:
  `fd ≤ P − d² − (L + 1) d − 2 ∑_ℓ H_ℓ d_{h,ℓ}² − 2 ∑_ℓ H_ℓ d_{h,ℓ}` with identity skips;
* `funDimB_add_le_skipless_attentionBias`:
  `fd ≤ P − (L + 1)(d² + d) − 2 ∑_ℓ H_ℓ d_{h,ℓ}² − 2 ∑_ℓ H_ℓ d_{h,ℓ}` without skips,
with `P` counting the bias vectors. With a position kernel other than `1` the shift of the key
biases is not a symmetry; that case is not stated (the note: "Not covered. Biases together with
rotary embeddings").
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-- **The count with identity skips, as a bound, for attention blocks with a position bias and
bias vectors:** without normalization, for a mask in which every token sees at least one token,
if `E` has rank `d` and the query and value matrices of every head have rank `d_h`,
`fd ≤ P − d² − (L + 1) d − 2 ∑_ℓ H_ℓ d_{h,ℓ}² − 2 ∑_ℓ H_ℓ d_{h,ℓ}`, with `P` counting the bias
vectors. -/
theorem funDimB_add_le_residual_attentionBias (hsee : ∀ t, ∃ s, sees t s)
    (p : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
      dIn dOut)
    (hE : p.1.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((p.1.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((p.1.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 p
        + (Fintype.card d ^ 2 + (L + 1) * Fintype.card d
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ)))
      ≤ Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  sorry

/-- **The count without skips, as a bound, for attention blocks with a position bias and bias
vectors:** without normalization, for a mask in which every token sees at least one token, if
`E` and the writes have rank `d` and the query and value matrices of every head have rank `d_h`,
`fd ≤ P − (L + 1)(d² + d) − 2 ∑_ℓ H_ℓ d_{h,ℓ}² − 2 ∑_ℓ H_ℓ d_{h,ℓ}`, with `P` counting the bias
vectors. -/
theorem funDimB_add_le_skipless_attentionBias (hsee : ∀ t, ∃ s, sees t s)
    (p : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
      dIn dOut)
    (hE : p.1.E.rank = Fintype.card d) (hw : ∀ ℓ, (p.1.write ℓ).rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((p.1.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((p.1.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 p
        + ((L + 1) * (Fintype.card d ^ 2 + Fintype.card d)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ)))
      ≤ Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  sorry

end Skips
