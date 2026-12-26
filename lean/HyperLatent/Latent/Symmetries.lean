import HyperLatent.Latent.Defs

/-!
# The symmetries of latent attention (Proposition 1, the maps (i) to (v))

Paper, Proposition 1: "The following maps leave an MLA layer unchanged. The matrices `G`, `G'`,
`K_i`, `K'_i` and `Z` are invertible, `G` and `G'` are orthogonal if `ν` is RMSNorm, and
`Z 𝓡 = 𝓡 Z`. The maps (i) to (iii) act on all heads `i` together."

* (i) `W_DKV ↦ W_DKV G`, `W_UK,i ↦ G⁻¹ W_UK,i`, `W_UV,i ↦ G⁻¹ W_UV,i`;
* (ii) `W_DQ ↦ W_DQ G'`, `W_UQ,i ↦ G'⁻¹ W_UQ,i`, `W_QR,i ↦ G'⁻¹ W_QR,i`;
* (iii) `W_KR ↦ W_KR Z`, `W_QR,i ↦ W_QR,i Z^{-⊤}`;
* (iv) `W_UQ,i ↦ W_UQ,i K_i`, `W_UK,i ↦ W_UK,i K_i^{-⊤}`;
* (v) `W_UV,i ↦ W_UV,i K'_i`, `W_O,i ↦ K'_i⁻¹ W_O,i`.

`MlaSym` holds the five matrices or families of matrices, `MlaSym.Valid` the conditions on them, and
`MlaSym.act`, `MlaSym.actWrite` apply the five maps together. With the other matrices equal to `1`
they are one map of the list (`mlaLayer_symmetry_i` to `mlaLayer_symmetry_v`).

The kernel of the scores is `K(t, s) = 𝓡^{t-s}` in the paper. Here `K` is any kernel with which
every matrix commutes that commutes with the orthogonal matrix `𝓡`, at the pairs of tokens that the
mask allows (`CommutesWith`); `commutesWith_zpow` is the case `𝓡^{pos t - pos s}`.
-/

namespace HyperLatent

open Matrix

variable {T d H dh dc dq dR : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype dh] [Fintype dc]
  [Fintype dq] [Fintype dR] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR]

/-- Every matrix that commutes with `𝓡` commutes with the kernel at the pairs of tokens that the
mask allows. -/
def CommutesWith (sees : T → T → Prop) (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) : Prop :=
  ∀ Γ : Matrix dR dR ℝ, Γ * Rot = Rot * Γ → ∀ t s, sees t s → Γ * K t s = K t s * Γ

omit [Fintype T] in
/-- The kernel of the paper, `K(t, s) = 𝓡^{pos t - pos s}` with the positions `pos` of the
tokens. -/
theorem commutesWith_zpow (sees : T → T → Prop) (Rot : Matrix dR dR ℝ) (pos : T → ℤ) :
    CommutesWith sees (fun t s => Rot ^ (pos t - pos s)) Rot := by
  intro Γ hΓ t s _
  -- a matrix that commutes with `𝓡` commutes with its integer powers
  exact (Matrix.Commute.zpow_right (show Commute Γ Rot from hΓ) (pos t - pos s)).eq

/-- **The matrices of the maps (i) to (v):** `G`, `G'`, `Z` and, for every head, `K_i` and
`K'_i`. -/
structure MlaSym (H dh dc dq dR : Type) where
  G : Matrix dc dc ℝ
  G' : Matrix dq dq ℝ
  Z : Matrix dR dR ℝ
  P : H → Matrix dh dh ℝ
  P' : H → Matrix dh dh ℝ

namespace MlaSym

/-- **The conditions of Proposition 1:** all matrices are invertible, `G` and `G'` are orthogonal if
the normalizations `ν` and `ν'` of the latents are RMSNorm, and `Z` commutes with `𝓡`. -/
structure Valid (σ : MlaSym H dh dc dq dR) (ν ν' : Normalization)
    (Rot : Matrix dR dR ℝ) : Prop where
  passes_G : ν.Passes σ.G
  passes_G' : ν'.Passes σ.G'
  isUnit_Z : IsUnit σ.Z.det
  commute_Z : σ.Z * Rot = Rot * σ.Z
  isUnit_P : ∀ i, IsUnit (σ.P i).det
  isUnit_P' : ∀ i, IsUnit (σ.P' i).det

/-- **The maps (i) to (v) together, on the inner weights.** -/
noncomputable def act (σ : MlaSym H dh dc dq dR) (R : MlaIn d H dh dc dq dR) :
    MlaIn d H dh dc dq dR :=
  (R.DKV * σ.G, R.DQ * σ.G', R.KR * σ.Z,
    fun i => σ.G'⁻¹ * R.UQ i * σ.P i,
    fun i => σ.G⁻¹ * R.UK i * ((σ.P i)⁻¹)ᵀ,
    fun i => σ.G⁻¹ * R.UV i * σ.P' i,
    fun i => σ.G'⁻¹ * R.QR i * (σ.Z⁻¹)ᵀ)

/-- **The maps (i) to (v) together, on the write:** the rows `(i, ·)` become `K'_i⁻¹ W_O,i`. -/
noncomputable def actWrite (σ : MlaSym H dh dc dq dR) (W : Matrix (H × dh) d ℝ) :
    Matrix (H × dh) d ℝ :=
  Matrix.of fun p k => ((σ.P' p.1)⁻¹ * headWrite W p.1) p.2 k

end MlaSym

omit [Fintype T] [Fintype H] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- The scores as entries of two products of matrices: `c' W_UQ,i (c W_UK,i)ᵀ` and
`c' W_QR,i K(t, s) (v W_KR)ᵀ`. -/
private theorem mlaScores_apply_sym (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization)
    (R : MlaIn d H dh dc dq dR) (v : Matrix T d ℝ) (i : H) (t s : T) :
    mlaScores K ν ν' R v i t s = (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
      ((ν'.map (v * R.DQ) * R.UQ i * (ν.map (v * R.DKV) * R.UK i)ᵀ) t s
        + (ν'.map (v * R.DQ) * R.QR i * (K t s * (v * R.KR)ᵀ)) t s) := rfl

omit [Fintype T] [Fintype H] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- Two scores are equal if both products of `mlaScores_apply_sym` are. -/
private theorem mlaScores_congr_sym {K : T → T → Matrix dR dR ℝ} {ν ν' : Normalization}
    {R R' : MlaIn d H dh dc dq dR} {v : Matrix T d ℝ} {i : H} {t s : T}
    (h1 : ν'.map (v * R'.DQ) * R'.UQ i * (ν.map (v * R'.DKV) * R'.UK i)ᵀ
      = ν'.map (v * R.DQ) * R.UQ i * (ν.map (v * R.DKV) * R.UK i)ᵀ)
    (h2 : ν'.map (v * R'.DQ) * R'.QR i * (K t s * (v * R'.KR)ᵀ)
      = ν'.map (v * R.DQ) * R.QR i * (K t s * (v * R.KR)ᵀ)) :
    mlaScores K ν ν' R' v i t s = mlaScores K ν ν' R v i t s := by
  rw [mlaScores_apply_sym, mlaScores_apply_sym, h1, h2]

omit [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **Two layers are equal** if, for every head, their scores agree at the pairs of tokens that the
mask allows, and so do the products of the values with the write `W_O,i`. -/
private theorem mlaLayer_congr_sym (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) (R R' : MlaIn d H dh dc dq dR)
    (W W' : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ)
    (hS : ∀ i t s, sees t s → mlaScores K ν ν' R' v i t s = mlaScores K ν ν' R v i t s)
    (hV : ∀ i, ν.map (v * R'.DKV) * R'.UV i * headWrite W' i
      = ν.map (v * R.DKV) * R.UV i * headWrite W i) :
    mlaLayer sees K ν ν' R' W' v = mlaLayer sees K ν ν' R W v := by
  -- the softmax reads the scores only at the pairs that the mask allows
  have hA : ∀ i, Skips.attnWeights sees (mlaScores K ν ν' R' v i)
      = Skips.attnWeights sees (mlaScores K ν ν' R v i) := by
    intro i
    have hE : ∀ t s, (if sees t s then Real.exp (mlaScores K ν ν' R' v i t s) else 0)
        = if sees t s then Real.exp (mlaScores K ν ν' R v i t s) else 0 := by
      intro t s
      split_ifs with h
      · rw [hS i t s h]
      · rfl
    ext t s
    simp only [Skips.attnWeights, Matrix.of_apply, hE]
    split_ifs with h
    · rw [hS i t s h]
    · rfl
  -- the layer is the sum over the heads of the weights times the values times the write
  have hL : ∀ (R₀ : MlaIn d H dh dc dq dR) (W₀ : Matrix (H × dh) d ℝ),
      mlaLayer sees K ν ν' R₀ W₀ v = ∑ i, Skips.attnWeights sees (mlaScores K ν ν' R₀ v i)
        * (ν.map (v * R₀.DKV) * R₀.UV i * headWrite W₀ i) := by
    intro R₀ W₀
    ext t j
    rw [Matrix.sum_apply]
    simp only [← Matrix.mul_assoc _ _ (headWrite W₀ _)]
    exact Fintype.sum_prod_type _
  rw [hL, hL]
  exact Finset.sum_congr rfl fun i _ => by rw [hA i, hV i]

/-- Helper: `(A B) (B⁻¹ C) = A C` for an invertible `B`. -/
private theorem mul_mul_inv_mul_sym {l m n : Type*} [Fintype m] [DecidableEq m] {B : Matrix m m ℝ}
    (hB : IsUnit B.det) (A : Matrix l m ℝ) (C : Matrix m n ℝ) : A * B * (B⁻¹ * C) = A * C := by
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left B C hB]

/-- Helper: `(A B) (C B^{-⊤})ᵀ = A Cᵀ` for an invertible `B`. -/
private theorem mul_mul_inv_transpose_sym {l m n : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : IsUnit B.det) (A : Matrix l m ℝ) (C : Matrix n m ℝ) :
    A * B * (C * (B⁻¹)ᵀ)ᵀ = A * Cᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, mul_mul_inv_mul_sym hB]

omit [Fintype T] in
/-- **The rotary part of (iii):** `Zᵀ` commutes with `𝓡` as `Z` does, because `𝓡` is orthogonal, so
`A Z^{-⊤} K(t, s) (B Z)ᵀ = A K(t, s) Bᵀ`. -/
private theorem rotary_part_sym {l n : Type*} {sees : T → T → Prop} {K : T → T → Matrix dR dR ℝ}
    {Rot : Matrix dR dR ℝ} (hRot : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : CommutesWith sees K Rot) {Z : Matrix dR dR ℝ} (hZ : IsUnit Z.det)
    (hZR : Z * Rot = Rot * Z) {t s : T} (hts : sees t s) (A : Matrix l dR ℝ) (B : Matrix n dR ℝ) :
    A * (Z⁻¹)ᵀ * (K t s * (B * Z)ᵀ) = A * (K t s * Bᵀ) := by
  have h1 : Rot * Rotᵀ = 1 := (mem_orthogonalGroup_iff dR ℝ).1 hRot
  have h2 : Rotᵀ * Rot = 1 := (mem_orthogonalGroup_iff' dR ℝ).1 hRot
  -- the transpose of `Z 𝓡 = 𝓡 Z`
  have h3 : Rotᵀ * Zᵀ = Zᵀ * Rotᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hZR]
  have h4 : Zᵀ * Rot = Rot * Zᵀ := by
    calc Zᵀ * Rot = Rot * (Rotᵀ * Zᵀ) * Rot := by
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = Rot * Zᵀ := by
          rw [h3, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h5 : (Z⁻¹)ᵀ * Zᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv Z hZ, Matrix.transpose_one]
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc (K t s), ← hK _ h4 t s hts, Matrix.mul_assoc A,
    ← Matrix.mul_assoc (Z⁻¹)ᵀ, ← Matrix.mul_assoc (Z⁻¹)ᵀ, h5, Matrix.one_mul]

/-- **Proposition 1, the maps (i) to (v) leave the layer unchanged,** all five together. -/
theorem mlaLayer_act (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (Rot : Matrix dR dR ℝ) (hRot : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : CommutesWith sees K Rot) (ν ν' : Normalization) (σ : MlaSym H dh dc dq dR)
    (hσ : σ.Valid ν ν' Rot) (R : MlaIn d H dh dc dq dR) (W : Matrix (H × dh) d ℝ)
    (v : Matrix T d ℝ) :
    mlaLayer sees K ν ν' (σ.act R) (σ.actWrite W) v = mlaLayer sees K ν ν' R W v := by
  -- the latents become `c G` and `c' G'`
  have hc : ν.map (v * (σ.act R).DKV) = ν.map (v * R.DKV) * σ.G := by
    rw [← Normalization.map_mul hσ.passes_G, Matrix.mul_assoc]; rfl
  have hq : ν'.map (v * (σ.act R).DQ) = ν'.map (v * R.DQ) * σ.G' := by
    rw [← Normalization.map_mul hσ.passes_G', Matrix.mul_assoc]; rfl
  have hG := hσ.passes_G.isUnit_det
  have hG' := hσ.passes_G'.isUnit_det
  refine mlaLayer_congr_sym sees K ν ν' R (σ.act R) W (σ.actWrite W) v (fun i t s hts => ?_)
    fun i => ?_
  · -- the scores: `K_i` cancels in the first product, `Z` in the second
    have e1 : ν'.map (v * R.DQ) * σ.G' * (σ.act R).UQ i
        = ν'.map (v * R.DQ) * R.UQ i * σ.P i := by
      show _ * (σ.G'⁻¹ * R.UQ i * σ.P i) = _
      rw [Matrix.mul_assoc σ.G'⁻¹, mul_mul_inv_mul_sym hG', Matrix.mul_assoc]
    have e2 : ν.map (v * R.DKV) * σ.G * (σ.act R).UK i
        = ν.map (v * R.DKV) * R.UK i * ((σ.P i)⁻¹)ᵀ := by
      show _ * (σ.G⁻¹ * R.UK i * ((σ.P i)⁻¹)ᵀ) = _
      rw [Matrix.mul_assoc σ.G⁻¹, mul_mul_inv_mul_sym hG, Matrix.mul_assoc]
    have e3 : ν'.map (v * R.DQ) * σ.G' * (σ.act R).QR i
        = ν'.map (v * R.DQ) * R.QR i * (σ.Z⁻¹)ᵀ := by
      show _ * (σ.G'⁻¹ * R.QR i * (σ.Z⁻¹)ᵀ) = _
      rw [Matrix.mul_assoc σ.G'⁻¹, mul_mul_inv_mul_sym hG', Matrix.mul_assoc]
    have e4 : v * (σ.act R).KR = v * R.KR * σ.Z := (Matrix.mul_assoc _ _ _).symm
    rw [mlaScores_apply_sym, mlaScores_apply_sym, hc, hq, e1, e2, e3, e4,
      mul_mul_inv_transpose_sym (hσ.isUnit_P i),
      rotary_part_sym hRot hK hσ.isUnit_Z hσ.commute_Z hts]
  · -- the values times the write: `G` and `K'_i` cancel
    have e1 : ν.map (v * R.DKV) * σ.G * (σ.act R).UV i
        = ν.map (v * R.DKV) * R.UV i * σ.P' i := by
      show _ * (σ.G⁻¹ * R.UV i * σ.P' i) = _
      rw [Matrix.mul_assoc σ.G⁻¹, mul_mul_inv_mul_sym hG, Matrix.mul_assoc]
    have e2 : headWrite (σ.actWrite W) i = (σ.P' i)⁻¹ * headWrite W i := rfl
    rw [hc, e1, e2, mul_mul_inv_mul_sym (hσ.isUnit_P' i)]

variable (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
  (ν ν' : Normalization) (R : MlaIn d H dh dc dq dR) (W : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ)

omit [DecidableEq dh] [DecidableEq dq] [DecidableEq dR] in
/-- **Proposition 1, the map (i).** -/
theorem mlaLayer_symmetry_i (G : Matrix dc dc ℝ) (hG : ν.Passes G) :
    mlaLayer sees K ν ν' (R.DKV * G, R.DQ, R.KR, R.UQ, fun i => G⁻¹ * R.UK i, fun i => G⁻¹ * R.UV i,
      R.QR) W v = mlaLayer sees K ν ν' R W v := by
  have hc : ν.map (v * (R.DKV * G)) = ν.map (v * R.DKV) * G := by
    rw [← Normalization.map_mul hG, Matrix.mul_assoc]
  refine mlaLayer_congr_sym sees K ν ν' R _ W W v (fun i t s _ => ?_) fun i => ?_
  · -- the keys `c G G⁻¹ W_UK,i` stay the same
    refine mlaScores_congr_sym ?_ rfl
    show ν'.map (v * R.DQ) * R.UQ i * (ν.map (v * (R.DKV * G)) * (G⁻¹ * R.UK i))ᵀ = _
    rw [hc, mul_mul_inv_mul_sym hG.isUnit_det]
  · -- and so do the values
    show ν.map (v * (R.DKV * G)) * (G⁻¹ * R.UV i) * headWrite W i = _
    rw [hc, mul_mul_inv_mul_sym hG.isUnit_det]

omit [DecidableEq dh] [DecidableEq dc] [DecidableEq dR] in
/-- **Proposition 1, the map (ii).** -/
theorem mlaLayer_symmetry_ii (G' : Matrix dq dq ℝ) (hG' : ν'.Passes G') :
    mlaLayer sees K ν ν' (R.DKV, R.DQ * G', R.KR, fun i => G'⁻¹ * R.UQ i, R.UK, R.UV,
      fun i => G'⁻¹ * R.QR i) W v = mlaLayer sees K ν ν' R W v := by
  have hq : ν'.map (v * (R.DQ * G')) = ν'.map (v * R.DQ) * G' := by
    rw [← Normalization.map_mul hG', Matrix.mul_assoc]
  refine mlaLayer_congr_sym sees K ν ν' R _ W W v (fun i t s _ => ?_) fun i => rfl
  -- the queries `c' G' G'⁻¹ W_UQ,i` and `c' G' G'⁻¹ W_QR,i` stay the same
  refine mlaScores_congr_sym ?_ ?_
  · show ν'.map (v * (R.DQ * G')) * (G'⁻¹ * R.UQ i) * (ν.map (v * R.DKV) * R.UK i)ᵀ = _
    rw [hq, mul_mul_inv_mul_sym hG'.isUnit_det]
  · show ν'.map (v * (R.DQ * G')) * (G'⁻¹ * R.QR i) * (K t s * (v * R.KR)ᵀ) = _
    rw [hq, mul_mul_inv_mul_sym hG'.isUnit_det]

omit [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] in
/-- **Proposition 1, the map (iii),** for a matrix `Z` that commutes with the rotation. -/
theorem mlaLayer_symmetry_iii (Rot : Matrix dR dR ℝ) (hRot : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : CommutesWith sees K Rot) (Z : Matrix dR dR ℝ) (hZ : IsUnit Z.det)
    (hZR : Z * Rot = Rot * Z) :
    mlaLayer sees K ν ν' (R.DKV, R.DQ, R.KR * Z, R.UQ, R.UK, R.UV, fun i => R.QR i * (Z⁻¹)ᵀ) W v
      = mlaLayer sees K ν ν' R W v := by
  refine mlaLayer_congr_sym sees K ν ν' R _ W W v (fun i t s hts => ?_) fun i => rfl
  -- only the rotary part of the scores contains `Z`
  refine mlaScores_congr_sym rfl ?_
  show ν'.map (v * R.DQ) * (R.QR i * (Z⁻¹)ᵀ) * (K t s * (v * (R.KR * Z))ᵀ) = _
  rw [← Matrix.mul_assoc _ (R.QR i), ← Matrix.mul_assoc v,
    rotary_part_sym hRot hK hZ hZR hts]

omit [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **Proposition 1, the map (iv).** -/
theorem mlaLayer_symmetry_iv (P : H → Matrix dh dh ℝ) (hP : ∀ i, IsUnit (P i).det) :
    mlaLayer sees K ν ν' (R.DKV, R.DQ, R.KR, fun i => R.UQ i * P i, fun i => R.UK i * ((P i)⁻¹)ᵀ,
      R.UV, R.QR) W v = mlaLayer sees K ν ν' R W v := by
  refine mlaLayer_congr_sym sees K ν ν' R _ W W v (fun i t s _ => ?_) fun i => rfl
  -- the product of the queries and the keys keeps `W_UQ,i W_UK,iᵀ`
  refine mlaScores_congr_sym ?_ rfl
  show ν'.map (v * R.DQ) * (R.UQ i * P i) * (ν.map (v * R.DKV) * (R.UK i * ((P i)⁻¹)ᵀ))ᵀ = _
  rw [← Matrix.mul_assoc _ (R.UQ i), ← Matrix.mul_assoc _ (R.UK i),
    mul_mul_inv_transpose_sym (hP i)]

omit [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **Proposition 1, the map (v).** -/
theorem mlaLayer_symmetry_v (P' : H → Matrix dh dh ℝ) (hP' : ∀ i, IsUnit (P' i).det) :
    mlaLayer sees K ν ν' (R.DKV, R.DQ, R.KR, R.UQ, R.UK, fun i => R.UV i * P' i, R.QR)
      (Matrix.of fun p k => ((P' p.1)⁻¹ * headWrite W p.1) p.2 k) v
      = mlaLayer sees K ν ν' R W v := by
  refine mlaLayer_congr_sym sees K ν ν' R _ W _ v (fun i t s _ => rfl) fun i => ?_
  -- the values times the write keep `W_UV,i W_O,i`
  show ν.map (v * R.DKV) * (R.UV i * P' i) * ((P' i)⁻¹ * headWrite W i) = _
  rw [← Matrix.mul_assoc _ (R.UV i), mul_mul_inv_mul_sym (hP' i)]

end HyperLatent
