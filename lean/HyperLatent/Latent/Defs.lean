import HyperLatent.Basic.Normalization
import SkipsLean.Symmetry.RotaryCommutant

/-!
# Multi-head latent attention

Paper, Section 3 ("The layer"). An MLA layer computes from its input `v ∈ ℝ^{T × d}` two latents,
`c = ν(v W_DKV) ∈ ℝ^{T × d_c}` for the keys and values and `c' = ν(v W_DQ) ∈ ℝ^{T × d_c'}` for the
queries, where `ν` is the identity or RMSNorm. "Head `i`, for `i = 1, …, H`, has the queries
`q_i = c' W_UQ,i`, the keys `k_i = c W_UK,i` and the values `c W_UV,i`, all of width `d_h`.
Positions enter through a separate part of width `d_R`, with the rotary queries `q^R_i = c' W_QR,i`
and the rotary keys `k^R = v W_KR`, which all heads share. Token `t` gives token `s` the score
`(q_{i,t} k_{i,s}^⊤ + q^R_{i,t} 𝓡^{t-s} (k^R_s)^⊤) / √(d_h + d_R)`, with a fixed rotation `𝓡` […],
and the head writes the values, weighted by the softmax of its scores, through
`W_O,i ∈ ℝ^{d_h × d}`."

The paper writes `ν` for both normalizations, and each RMSNorm may have its own constant `ε`. So the
two latents have the normalizations `ν` and `ν'` here.

As in `SkipsLean/Network/AttentionPos.lean`, the mask is a relation `sees t s`, and `𝓡^{t-s}` is a
fixed kernel `K t s`, a `d_R × d_R` matrix for every pair of tokens.

* `MlaIn`: the inner weights of the layer, the seven matrices or families of matrices above without
  the writes `W_O,i`; it is a product of spaces of matrices, so it is a normed space.
* `mlaScores`, `mlaMap`: the scores of a head, and the numbers that the layer writes.
* `mlaLayer`: the layer as a map of `v`; its write has the rows `(i, k)`, `i` a head and `k` a
  coordinate, and the rows `(i, ·)` form `W_O,i`.
-/

namespace HyperLatent

open Matrix

/-- **The inner weights of latent attention:** `W_DKV`, `W_DQ`, `W_KR` and, for every head,
`W_UQ,i`, `W_UK,i`, `W_UV,i`, `W_QR,i`. Here `dc` and `dq` are the coordinates of the latents `c`
and `c'`, `dh` those of a head and `dR` those of its rotary part. -/
abbrev MlaIn (d H dh dc dq dR : Type) : Type :=
  Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ × (H → Matrix dq dh ℝ) × (H → Matrix dc dh ℝ)
    × (H → Matrix dc dh ℝ) × (H → Matrix dq dR ℝ)

namespace MlaIn

variable {d H dh dc dq dR : Type}

/-- The matrix `W_DKV`, which writes the latent `c`. -/
abbrev DKV (R : MlaIn d H dh dc dq dR) : Matrix d dc ℝ := R.1
/-- The matrix `W_DQ`, which writes the latent `c'`. -/
abbrev DQ (R : MlaIn d H dh dc dq dR) : Matrix d dq ℝ := R.2.1
/-- The matrix `W_KR` of the rotary keys. -/
abbrev KR (R : MlaIn d H dh dc dq dR) : Matrix d dR ℝ := R.2.2.1
/-- The query matrices `W_UQ,i`. -/
abbrev UQ (R : MlaIn d H dh dc dq dR) : H → Matrix dq dh ℝ := R.2.2.2.1
/-- The key matrices `W_UK,i`. -/
abbrev UK (R : MlaIn d H dh dc dq dR) : H → Matrix dc dh ℝ := R.2.2.2.2.1
/-- The value matrices `W_UV,i`. -/
abbrev UV (R : MlaIn d H dh dc dq dR) : H → Matrix dc dh ℝ := R.2.2.2.2.2.1
/-- The matrices `W_QR,i` of the rotary queries. -/
abbrev QR (R : MlaIn d H dh dc dq dR) : H → Matrix dq dR ℝ := R.2.2.2.2.2.2

end MlaIn

variable {T d H dh dc dq dR : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype dh] [Fintype dc]
  [Fintype dq] [Fintype dR]

/-- **The scores of head `i`, equation (4):** `(q_{i,t} k_{i,s}^⊤ + q^R_{i,t} K(t, s) (k^R_s)^⊤) /
√(d_h + d_R)`, with the kernel `K(t, s) = 𝓡^{t-s}`, the latent `c = ν(v W_DKV)` of the keys and
values and the latent `c' = ν'(v W_DQ)` of the queries. -/
noncomputable def mlaScores (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization)
    (R : MlaIn d H dh dc dq dR) (v : Matrix T d ℝ) (i : H) : Matrix T T ℝ :=
  Matrix.of fun t s => (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
    ((ν'.map (v * R.DQ) * R.UQ i) t ⬝ᵥ (ν.map (v * R.DKV) * R.UK i) s
      + (ν'.map (v * R.DQ) * R.QR i) t ⬝ᵥ (K t s *ᵥ (v * R.KR) s))

/-- **The numbers that the layer writes:** at token `t`, coordinate `k` of the values of head `i`,
weighted by the softmax of its scores over the tokens that the mask allows. -/
noncomputable def mlaMap (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν ν' : Normalization) (R : MlaIn d H dh dc dq dR) (v : Matrix T d ℝ) : Matrix T (H × dh) ℝ :=
  Matrix.of fun t p => ∑ s, Skips.attnWeights sees (mlaScores K ν ν' R v p.1) t s
    * (ν.map (v * R.DKV) * R.UV p.1) s p.2

/-- **A layer of multi-head latent attention,** with the writes `W_O,i` in the rows `(i, ·)` of
`W`. The latent of the keys and values has the normalization `ν`, that of the queries `ν'`. -/
noncomputable def mlaLayer (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν ν' : Normalization) (R : MlaIn d H dh dc dq dR) (W : Matrix (H × dh) d ℝ)
    (v : Matrix T d ℝ) : Matrix T d ℝ :=
  mlaMap sees K ν ν' R v * W

/-- The write `W_O,i` of head `i`, the rows `(i, ·)` of the write of the layer. -/
def headWrite (W : Matrix (H × dh) d ℝ) (i : H) : Matrix dh d ℝ := W.submatrix (fun k => (i, k)) id

end HyperLatent
