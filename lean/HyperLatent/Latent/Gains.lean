import HyperLatent.Latent.DirectDefs

/-!
# Trainable gains of the latents

Paper, Appendix B.1: "If the RMSNorms of the latents have trainable gains, these `d_c + d_c'`
numbers can be moved into the matrices that read the latents. They are then redundant as well, and
we count them as layer symmetries."

* `mlaLayerGain`: latent attention with the latents `c = ν(v W_DKV) diag(g)` and
  `c' = ν'(v W_DQ) diag(g')`.
* `mlaLayerGain_eq`: it is the layer without gains with `diag(g) W_UK,i`, `diag(g) W_UV,i`,
  `diag(g') W_UQ,i` and `diag(g') W_QR,i` in the places of `W_UK,i`, `W_UV,i`, `W_UQ,i`, `W_QR,i`.
* `directLayerGain`, `directLayerGain_eq`: the same without query compression, with one latent.

`HyperLatent/GainNetworks.lean` proves that the gains are redundant in every network of the paper.
-/

namespace HyperLatent

open Matrix

variable {T d H dh dc dq dR : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype dh] [Fintype dc]
  [Fintype dq] [Fintype dR] [DecidableEq dc] [DecidableEq dq]

/-- **The numbers that latent attention writes with gains `g` and `g'` of its two latents:**
`mlaMap` with the latents `ν(v W_DKV) diag(g)` and `ν'(v W_DQ) diag(g')`. -/
noncomputable def mlaMapGain (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) (g : dc → ℝ) (g' : dq → ℝ)
    (R : MlaIn d H dh dc dq dR) (v : Matrix T d ℝ) : Matrix T (H × dh) ℝ :=
  Matrix.of fun t p => ∑ s, Skips.attnWeights sees
      (Matrix.of fun t s => (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
        ((ν'.map (v * R.DQ) * diagonal g' * R.UQ p.1) t
            ⬝ᵥ (ν.map (v * R.DKV) * diagonal g * R.UK p.1) s
          + (ν'.map (v * R.DQ) * diagonal g' * R.QR p.1) t ⬝ᵥ (K t s *ᵥ (v * R.KR) s))) t s
    * (ν.map (v * R.DKV) * diagonal g * R.UV p.1) s p.2

/-- **A layer of latent attention with gains** of its two latents. -/
noncomputable def mlaLayerGain (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) (g : dc → ℝ) (g' : dq → ℝ)
    (R : MlaIn d H dh dc dq dR) (W : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) : Matrix T d ℝ :=
  mlaMapGain sees K ν ν' g g' R v * W

/-- **The gains move into the matrices that read the latents.** -/
theorem mlaLayerGain_eq (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν ν' : Normalization) (g : dc → ℝ) (g' : dq → ℝ) (R : MlaIn d H dh dc dq dR)
    (W : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) :
    mlaLayerGain sees K ν ν' g g' R W v
      = mlaLayer sees K ν ν' (R.DKV, R.DQ, R.KR, fun i => diagonal g' * R.UQ i,
          fun i => diagonal g * R.UK i, fun i => diagonal g * R.UV i,
          fun i => diagonal g' * R.QR i) W v := by
  simp only [mlaLayerGain, mlaMapGain, Matrix.mul_assoc _ (diagonal _)]
  rfl

/-- **The numbers that latent attention without query compression writes with the gains `g` of its
latent.** -/
noncomputable def directMapGain (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization) (g : dc → ℝ) (R : DirectIn d H dh dc dR)
    (v : Matrix T d ℝ) : Matrix T (H × dh) ℝ :=
  Matrix.of fun t p => ∑ s, Skips.attnWeights sees
      (Matrix.of fun t s => (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
        ((v * R.Q p.1) t ⬝ᵥ (ν.map (v * R.DKV) * diagonal g * R.UK p.1) s
          + (v * R.QR p.1) t ⬝ᵥ (K t s *ᵥ (v * R.KR) s))) t s
    * (ν.map (v * R.DKV) * diagonal g * R.UV p.1) s p.2

/-- **A layer of latent attention without query compression with the gains `g` of its latent.** -/
noncomputable def directLayerGain (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization) (g : dc → ℝ) (R : DirectIn d H dh dc dR)
    (W : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) : Matrix T d ℝ :=
  directMapGain sees K ν g R v * W

/-- The gains move into the matrices that read the latent. -/
theorem directLayerGain_eq (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν : Normalization) (g : dc → ℝ) (R : DirectIn d H dh dc dR) (W : Matrix (H × dh) d ℝ)
    (v : Matrix T d ℝ) :
    directLayerGain sees K ν g R W v
      = directLayer sees K ν (R.DKV, R.KR, R.Q, fun i => diagonal g * R.UK i,
          fun i => diagonal g * R.UV i, R.QR) W v := by
  simp only [directLayerGain, directMapGain, Matrix.mul_assoc _ (diagonal _)]
  rfl

end HyperLatent
