import HyperLatent.Latent.Defs
import HyperLatent.Layers.Spec

/-!
# Latent attention without query compression: the layer

Paper, Appendix A: "DeepSeek-V2-Lite computes the queries from `v` itself (DeepSeek-AI, 2024a).
Xie et al. (2025) list a rank for the keys and values but none for the queries, so we assume the
same for their models. This is the case `d_c' = d` with the fixed matrix `W_DQ = I` and without
RMSNorm on the queries."

* `DirectIn`, `directScores`, `directMap`, `directLayer`, `directSpec`: the layer. It has one latent
  `c = ν(v W_DKV)`, the queries `v W_Q,i` and the rotary queries `v W_QR,i`.
* `directMap_eq`: it is latent attention with the fixed matrix `W_DQ = 1` and without a
  normalization of the latent of the queries.

Its symmetries and its free numbers are in `HyperLatent/Latent/Direct.lean`.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

/-- **The inner weights of latent attention without query compression:** `W_DKV`, `W_KR` and, for
every head, the query matrix `W_Q,i`, `W_UK,i`, `W_UV,i` and the matrix `W_QR,i` of the rotary
queries. -/
abbrev DirectIn (d H dh dc dR : Type) : Type :=
  Matrix d dc ℝ × Matrix d dR ℝ × (H → Matrix d dh ℝ) × (H → Matrix dc dh ℝ) × (H → Matrix dc dh ℝ)
    × (H → Matrix d dR ℝ)

namespace DirectIn

variable {d H dh dc dR : Type}

/-- The matrix `W_DKV`, which writes the latent `c`. -/
abbrev DKV (R : DirectIn d H dh dc dR) : Matrix d dc ℝ := R.1
/-- The matrix `W_KR` of the rotary keys. -/
abbrev KR (R : DirectIn d H dh dc dR) : Matrix d dR ℝ := R.2.1
/-- The query matrices `W_Q,i`. -/
abbrev Q (R : DirectIn d H dh dc dR) : H → Matrix d dh ℝ := R.2.2.1
/-- The key matrices `W_UK,i`. -/
abbrev UK (R : DirectIn d H dh dc dR) : H → Matrix dc dh ℝ := R.2.2.2.1
/-- The value matrices `W_UV,i`. -/
abbrev UV (R : DirectIn d H dh dc dR) : H → Matrix dc dh ℝ := R.2.2.2.2.1
/-- The matrices `W_QR,i` of the rotary queries. -/
abbrev QR (R : DirectIn d H dh dc dR) : H → Matrix d dR ℝ := R.2.2.2.2.2

end DirectIn

variable {T d H dh dc dR : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype dh] [Fintype dc]
  [Fintype dR]

/-- **The scores of head `i`:** those of latent attention with the queries `v W_Q,i` and
`v W_QR,i`. -/
noncomputable def directScores (K : T → T → Matrix dR dR ℝ) (ν : Normalization)
    (R : DirectIn d H dh dc dR) (v : Matrix T d ℝ) (i : H) : Matrix T T ℝ :=
  Matrix.of fun t s => (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
    ((v * R.Q i) t ⬝ᵥ (ν.map (v * R.DKV) * R.UK i) s + (v * R.QR i) t ⬝ᵥ (K t s *ᵥ (v * R.KR) s))

/-- **The numbers that the layer writes.** -/
noncomputable def directMap (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν : Normalization) (R : DirectIn d H dh dc dR) (v : Matrix T d ℝ) : Matrix T (H × dh) ℝ :=
  Matrix.of fun t p => ∑ s, Skips.attnWeights sees (directScores K ν R v p.1) t s
    * (ν.map (v * R.DKV) * R.UV p.1) s p.2

omit [Fintype H] in
/-- **It is the case `d_c' = d` of latent attention,** "with the fixed matrix `W_DQ = I` and without
RMSNorm on the queries". -/
theorem directMap_eq [DecidableEq d] (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization) (R : DirectIn d H dh dc dR)
    (v : Matrix T d ℝ) :
    directMap sees K ν R v = mlaMap sees K ν .none
      ((R.DKV, 1, R.KR, R.Q, R.UK, R.UV, R.QR) : MlaIn d H dh dc d dR) v := by
  have h : ∀ i, directScores K ν R v i = mlaScores K ν .none
      ((R.DKV, 1, R.KR, R.Q, R.UK, R.UV, R.QR) : MlaIn d H dh dc d dR) v i := by
    intro i
    ext t s
    have h1 : (Normalization.none).map (v * (1 : Matrix d d ℝ)) = v := Matrix.mul_one v
    simp only [directScores, mlaScores, Matrix.of_apply, h1]
  ext t p
  simp only [directMap, mlaMap, Matrix.of_apply, h]

/-- **The layer with its write,** whose rows `(i, ·)` form `W_O,i`. -/
noncomputable def directLayer (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization) (R : DirectIn d H dh dc dR)
    (W : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) : Matrix T d ℝ :=
  directMap sees K ν R v * W

/-- A layer of latent attention without query compression, as a `LayerSpec`. -/
noncomputable def directSpec (d : Type) [Fintype d] (sees : T → T → Prop) [DecidableRel sees]
    (H dh dc dR : Type) [Fintype H] [Fintype dh] [Fintype dc] [Fintype dR]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization) : LayerSpec T d where
  In := DirectIn d H dh dc dR
  w := H × dh
  f := directMap sees K ν

end HyperLatent
