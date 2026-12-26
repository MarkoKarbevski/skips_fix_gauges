import HyperLatent.Latent.Symmetries
import HyperLatent.Latent.DirectDefs

/-!
# The symmetries of latent attention without query compression

Paper, Appendix A: "This is the case `d_c' = d` with the fixed matrix `W_DQ = I` and without RMSNorm
on the queries. The map (ii) of Proposition 1 and the terms with `d_c'` in the counts are then
absent."

* (i) `W_DKV ↦ W_DKV G`, `W_UK,i ↦ G⁻¹ W_UK,i`, `W_UV,i ↦ G⁻¹ W_UV,i`;
* (iii) `W_KR ↦ W_KR Z`, `W_QR,i ↦ W_QR,i Z^{-⊤}`;
* (iv) `W_Q,i ↦ W_Q,i K_i`, `W_UK,i ↦ W_UK,i K_i^{-⊤}`;
* (v) `W_UV,i ↦ W_UV,i K'_i`, `W_O,i ↦ K'_i⁻¹ W_O,i`.

`DirectSym` holds the matrices, `DirectSym.Valid` the conditions on them, and `DirectSym.act`,
`DirectSym.actWrite` apply the four maps together; with the other matrices equal to `1` they are one
map of the list. `directLayer_act`: they leave the layer unchanged.
-/

namespace HyperLatent

open Matrix

variable {T d H dh dc dR : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype dh] [Fintype dc]
  [Fintype dR] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR]

/-- **The matrices of the maps (i), (iii), (iv) and (v):** `G`, `Z` and, for every head, `K_i` and
`K'_i`. -/
structure DirectSym (H dh dc dR : Type) where
  G : Matrix dc dc ℝ
  Z : Matrix dR dR ℝ
  P : H → Matrix dh dh ℝ
  P' : H → Matrix dh dh ℝ

namespace DirectSym

/-- **The conditions of Proposition 1** on these matrices. -/
structure Valid (σ : DirectSym H dh dc dR) (ν : Normalization) (Rot : Matrix dR dR ℝ) : Prop where
  passes_G : ν.Passes σ.G
  isUnit_Z : IsUnit σ.Z.det
  commute_Z : σ.Z * Rot = Rot * σ.Z
  isUnit_P : ∀ i, IsUnit (σ.P i).det
  isUnit_P' : ∀ i, IsUnit (σ.P' i).det

/-- **The maps (i), (iii), (iv) and (v) together, on the inner weights.** -/
noncomputable def act (σ : DirectSym H dh dc dR) (R : DirectIn d H dh dc dR) :
    DirectIn d H dh dc dR :=
  (R.DKV * σ.G, R.KR * σ.Z,
    fun i => R.Q i * σ.P i,
    fun i => σ.G⁻¹ * R.UK i * ((σ.P i)⁻¹)ᵀ,
    fun i => σ.G⁻¹ * R.UV i * σ.P' i,
    fun i => R.QR i * (σ.Z⁻¹)ᵀ)

/-- **The same maps on the write:** the rows `(i, ·)` become `K'_i⁻¹ W_O,i`. -/
noncomputable def actWrite (σ : DirectSym H dh dc dR) (W : Matrix (H × dh) d ℝ) :
    Matrix (H × dh) d ℝ :=
  Matrix.of fun p k => ((σ.P' p.1)⁻¹ * headWrite W p.1) p.2 k

end DirectSym

/-- **Proposition 1 without query compression:** the maps (i), (iii), (iv) and (v) leave the layer
unchanged. They are the maps of latent attention at `W_DQ = 1` with `G' = 1`. -/
theorem directLayer_act (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (Rot : Matrix dR dR ℝ) (hRot : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : CommutesWith sees K Rot) (ν : Normalization) (σ : DirectSym H dh dc dR)
    (hσ : σ.Valid ν Rot) (R : DirectIn d H dh dc dR) (W : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) :
    directLayer sees K ν (σ.act R) (σ.actWrite W) v = directLayer sees K ν R W v := by
  classical
  -- the layer as latent attention with `W_DQ = 1`
  let e : DirectIn d H dh dc dR → MlaIn d H dh dc d dR := fun R =>
    (R.DKV, 1, R.KR, R.Q, R.UK, R.UV, R.QR)
  let τ : MlaSym H dh dc d dR := ⟨σ.G, 1, σ.Z, σ.P, σ.P'⟩
  have hτ : τ.Valid ν .none Rot :=
    ⟨hσ.passes_G, by show IsUnit (1 : Matrix d d ℝ).det; rw [Matrix.det_one]; exact isUnit_one,
      hσ.isUnit_Z, hσ.commute_Z, hσ.isUnit_P, hσ.isUnit_P'⟩
  -- the maps with `G' = 1` keep `W_DQ = 1`
  have he : e (σ.act R) = τ.act (e R) := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext rfl
      (Prod.ext rfl (funext fun i => ?_))))))
    · exact (Matrix.one_mul 1).symm
    · show R.Q i * σ.P i = (1 : Matrix d d ℝ)⁻¹ * R.Q i * σ.P i
      rw [inv_one, Matrix.one_mul]
    · show R.QR i * (σ.Z⁻¹)ᵀ = (1 : Matrix d d ℝ)⁻¹ * R.QR i * (σ.Z⁻¹)ᵀ
      rw [inv_one, Matrix.one_mul]
  have h : ∀ (R : DirectIn d H dh dc dR) (W : Matrix (H × dh) d ℝ),
      directLayer sees K ν R W v = mlaLayer sees K ν .none (e R) W v := fun R W => by
    rw [directLayer, directMap_eq, mlaLayer]
  rw [h, h, he]
  exact mlaLayer_act sees K Rot hRot hK ν .none τ hτ (e R) W v

end HyperLatent
