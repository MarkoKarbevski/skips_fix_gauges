import SkipsLean.OneBlock.AttentionPosFamily
import SkipsLean.Residual.DepthAttentionRMS
import SkipsLean.Dimension.UpperBoundAttentionPos

/-!
# Residual networks of attention blocks with a position kernel under pre-RMSNorm: small writes

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2 (any depth), residual networks under pre-RMSNorm with `ε > 0`, and
Theorem 1 (ii) (its case of one block). The proof (Sections 5 and 6 of the note): the proof of
Lemma A.27 of the skips paper under pre-RMSNorm, whose Steps 1 to 3
(`Residual/SmallWritesRMSSteps.lean`, for any continuously differentiable blocks) give an
antisymmetric `Y` with `η_E = E Y`, `η_D = −Y D` and `D_θ g(n) η = 0` at every `n = N_ε(x E)`;
this identity extends to all rows because its left side is real-analytic in `n`; then Step 2 of
the note for the heads of all blocks ("with `E` and `D` replaced by the identity"), and Step 1 of
the note head by head.

Here, for `Arch.attentionPos sees (rmsNorm ε) H dh K b` with `L` blocks, `ε > 0`, the parameters
of `Arch.attention` carried by `Params.toPos`, a matrix `R ℓ` for every block, and a token `t`
that sees itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and
`K ℓ t s₂ = R ℓ * R ℓ` in every block:

* `headScoreModelK θ ℓ i M`: the matrix `W_Q M W_K^⊤/√d_h` of head `i` of block `ℓ`, on the
  model space; `headScoreModelK_one`: for `M = 1` it is `headScoreModel θ ℓ i`.
* `SmallWritesGenericAttentionPosRMS θ R`: the conditions on `θ` that the proof uses.
* `smallWritesLimitNorm_eq_zero_attentionPos_rmsNorm`: a direction that is flat for `J_0` has
  `η_E = E Y`, `η_D = −Y D` with `Y` antisymmetric, and in every block the reads and writes of
  the directions of the changes of basis inside the heads, with query and key matrices `Γ` that
  commute with `R ℓ`.
* `eventually_funDim_smallWrites_attentionPos_rmsNorm`: if moreover every matrix that commutes
  with `R ℓ` commutes with every `K ℓ t' s'` in use, then
  `fd(θ_τ) = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)` for all small `τ ≠ 0`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] {ε : ℝ}

/-- **The matrix `W_Q M W_K^⊤ / √d_h`** of head `i` of block `ℓ`, on the model space, for a
`d_h × d_h` matrix `M` (the position kernel between two tokens). -/
noncomputable def headScoreModelK (θ : Params (Arch.attention sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) (M : Matrix (dh ℓ) (dh ℓ) ℝ) : Matrix d d ℝ :=
  (Real.sqrt (Fintype.card (dh ℓ)))⁻¹ •
    (((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)) * M
      * ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))ᵀ)

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- With no kernel (`M = 1`) it is the matrix `W_Q W_K^⊤/√d_h` of the head. -/
theorem headScoreModelK_one (θ : Params (Arch.attention sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) : headScoreModelK θ ℓ i 1 = headScoreModel θ ℓ i := by
  rw [headScoreModelK, headScoreModel, Matrix.mul_one]

/-- **The conditions on `θ` in the small-writes lemma under pre-RMSNorm, for attention blocks
with a position kernel:** `E` and `D` have rank `d`; the query, key, value and output matrices
of every head of every block have rank `d_h`; and, for the kernel `R ℓ` and for the kernel
`R ℓ * R ℓ`, some `v` has the columns `W_Q M W_K^⊤ v^⊤` of the heads of all blocks together
nonzero and pairwise non-collinear, and every row `v W_V W_O` nonzero. -/
structure SmallWritesGenericAttentionPosRMS
    (θ : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) : Prop where
  rank_E : θ.E.rank = Fintype.card d
  rank_D : θ.D.rank = Fintype.card d
  rank_Q : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
    = Fintype.card (dh ℓ)
  rank_K : ∀ ℓ (i : H ℓ),
    ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k))).rank
      = Fintype.card (dh ℓ)
  rank_V : ∀ ℓ (i : H ℓ),
    ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
      = Fintype.card (dh ℓ)
  rank_O : ∀ ℓ (i : H ℓ), ((θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id).rank
    = Fintype.card (dh ℓ)
  /-- for the kernel `R ℓ`: some `v` has the `W_Q R W_K^⊤ v^⊤` of all heads nonzero and pairwise
  non-collinear and every `v W_V W_O` nonzero -/
  exists_v₁ : ∃ v : d → ℝ, (∀ p : (Σ ℓ, H ℓ), headScoreModelK θ p.1 p.2 (R p.1) *ᵥ v ≠ 0)
    ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ, headScoreModelK θ p.1 p.2 (R p.1) *ᵥ v
        ≠ r • (headScoreModelK θ q.1 q.2 (R q.1) *ᵥ v))
    ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValueModel θ p.1 p.2 ≠ 0)
  /-- the same for the kernel `R ℓ * R ℓ` -/
  exists_v₂ : ∃ v : d → ℝ,
    (∀ p : (Σ ℓ, H ℓ), headScoreModelK θ p.1 p.2 (R p.1 * R p.1) *ᵥ v ≠ 0)
    ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ, headScoreModelK θ p.1 p.2 (R p.1 * R p.1) *ᵥ v
        ≠ r • (headScoreModelK θ q.1 q.2 (R q.1 * R q.1) *ᵥ v))
    ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValueModel θ p.1 p.2 ≠ 0)

variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: derivatives of matrix curves at `0` -/

/-- Helper (as `hasDerivAt_line_rma` of `Residual/DepthAttentionRMS.lean`): a line `τ ↦ M + τ N`
of matrices has the derivative `N`. -/
private theorem hasDerivAt_line_prm {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    HasDerivAt (fun τ : ℝ => M + τ • N) N 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  rw [one_smul] at h
  exact h

/-- Helper (as `hasDerivAt_mul_rma`): the product rule for two matrix curves, entry by entry. -/
private theorem hasDerivAt_mul_prm {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB b) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper (as `hasDerivAt_transpose_rma`): the transpose of a matrix curve has the transposed
derivative. -/
private theorem hasDerivAt_transpose_prm {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun τ => (A τ)ᵀ) A'ᵀ 0 :=
  hasDerivAt_pi.2 fun b => hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b

/-! ### Helpers: the curves of the heads along a direction of the reads and the writes -/

/-- Helper (as `moveRW_rma`): the parameters `θ` with the reads and the writes moved by `τ η`;
`E` and `D` stay. -/
private def moveRW_prm {A : Arch T d L} (θ η : Params A dIn dOut) (τ : ℝ) :
    Params A dIn dOut where
  E := θ.E
  read ℓ := θ.read ℓ + τ • η.read ℓ
  write ℓ := θ.write ℓ + τ • η.write ℓ
  D := θ.D

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: at `τ = 0` the moved parameters are `θ`. -/
private theorem moveRW_prm_zero {A : Arch T d L} (θ η : Params A dIn dOut) :
    moveRW_prm θ η 0 = θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · show θ.read ℓ + (0 : ℝ) • η.read ℓ = θ.read ℓ
    rw [zero_smul, add_zero]
  · show θ.write ℓ + (0 : ℝ) • η.write ℓ = θ.write ℓ
    rw [zero_smul, add_zero]

/-- Helper: the query matrix `W_{Q,i}` of head `i` of block `ℓ`. -/
private abbrev wQ_prm (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)

/-- Helper: the key matrix `W_{K,i}` of head `i` of block `ℓ`. -/
private abbrev wK_prm (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k))

/-- Helper: the value matrix `W_{V,i}` of head `i` of block `ℓ`. -/
private abbrev wV_prm (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))

/-- Helper: the output matrix `W_{O,i}` of head `i` of block `ℓ`. -/
private abbrev wO_prm (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix (dh ℓ) d ℝ :=
  (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: along the moved reads, the matrix `W_Q M W_K^⊤ / √d_h` of head `i` of block `ℓ` (a
fixed kernel `M`) has at `τ = 0` the derivative `(η_Q M W_K^⊤ + W_Q M η_K^⊤) / √d_h`. -/
private theorem hasDerivAt_headScoreModelK_prm
    (θ η : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) (M : Matrix (dh ℓ) (dh ℓ) ℝ) :
    HasDerivAt (fun τ => headScoreModelK (moveRW_prm θ η τ) ℓ i M)
      ((Real.sqrt (Fintype.card (dh ℓ)))⁻¹ • (wQ_prm η ℓ i * M * (wK_prm θ ℓ i)ᵀ
        + wQ_prm θ ℓ i * M * (wK_prm η ℓ i)ᵀ)) 0 := by
  -- `(W_Q + τ η_Q) M (W_K + τ η_K)^⊤ / √d_h`, with `M` constant
  have h := (hasDerivAt_mul_prm (hasDerivAt_mul_prm
    (hasDerivAt_line_prm (wQ_prm θ ℓ i) (wQ_prm η ℓ i)) (hasDerivAt_const (0 : ℝ) M))
    (hasDerivAt_transpose_prm (hasDerivAt_line_prm (wK_prm θ ℓ i) (wK_prm η ℓ i)))).const_smul
      (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
  exact h.congr_deriv (by simp only [zero_smul, add_zero, Matrix.mul_zero])

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: along the moved reads and writes, the matrix `W_V W_O` of head `i` of block `ℓ` has
at `τ = 0` the derivative `η_V W_O + W_V η_O`. -/
private theorem hasDerivAt_headValueModel_prm
    (θ η : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) :
    HasDerivAt (fun τ => headValueModel (moveRW_prm θ η τ) ℓ i)
      (wV_prm η ℓ i * wO_prm θ ℓ i + wV_prm θ ℓ i * wO_prm η ℓ i) 0 := by
  -- `(W_V + τ η_V) (W_O + τ η_O)`
  have h := hasDerivAt_mul_prm (hasDerivAt_line_prm (wV_prm θ ℓ i) (wV_prm η ℓ i))
    (hasDerivAt_line_prm (wO_prm θ ℓ i) (wO_prm η ℓ i))
  exact h.congr_deriv (by simp only [zero_smul, add_zero])

/-- Helper (as `score_entry_obp` of `OneBlock/AttentionPos.lean`, with `E` the identity): an
entry of the scores with a kernel `M`: `c (x Q)_t M ((x K)_s)^⊤ = x_t (c Q M K^⊤) x_s^⊤`. -/
private theorem score_entry_prm {m n q : Type*} [Fintype n] [Fintype q] (c : ℝ)
    (x : Matrix m n ℝ) (Q Kk : Matrix n q ℝ) (M : Matrix q q ℝ) (t s : m) :
    c * ((x * Q) t ⬝ᵥ (M *ᵥ (x * Kk) s)) = x t ⬝ᵥ ((c • (Q * M * Kkᵀ)) *ᵥ x s) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hl : (x * Q) t = x t ᵥ* Q := Matrix.mul_apply_eq_vecMul x Q t
  have hr : (x * Kk) s = Kkᵀ *ᵥ x s := by
    rw [Matrix.mulVec_transpose, Matrix.mul_apply_eq_vecMul]
  rw [hl, hr]
  simp only [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_assoc]

/-! ### Helpers: linear algebra -/

/-- Helper (as `head_QK_obq` of `OneBlock/AttentionPosStepOne.lean`, with `E` the identity and
`X = 0`): if `(η_Q M W_K^⊤ + W_Q M η_K^⊤) / √d_h = 0` for `M = R` and for `M = R²`, with `R`
invertible, then `η_Q = W_Q Γ` and `η_K = −W_K Γ^⊤` for a square matrix `Γ` with `Γ R = R Γ`. -/
private theorem head_QK_prm {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Q K ηQ ηK : Matrix n k ℝ) (hQ : Q.rank = Fintype.card k) (hK : K.rank = Fintype.card k)
    (R : Matrix k k ℝ) (hR : IsUnit R.det)
    (hB1 : (Real.sqrt (Fintype.card k))⁻¹ • (ηQ * R * Kᵀ + Q * R * ηKᵀ) = 0)
    (hB2 : (Real.sqrt (Fintype.card k))⁻¹ • (ηQ * (R * R) * Kᵀ + Q * (R * R) * ηKᵀ) = 0) :
    ∃ Γ : Matrix k k ℝ, Γ * R = R * Γ ∧ ηQ = Q * Γ ∧ ηK = -(K * Γᵀ) := by
  -- `d_h = 0`: the matrices of the head are empty
  by_cases h0 : Fintype.card k = 0
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp h0
    exact ⟨0, Matrix.ext fun a _ => isEmptyElim a, Matrix.ext fun _ c => isEmptyElim c,
      Matrix.ext fun _ c => isEmptyElim c⟩
  -- otherwise `1 / √d_h ≠ 0`, so `η_Q M W_K^⊤ + W_Q M η_K^⊤ = 0` for `M = R`, `R²`
  have hc : (Real.sqrt (Fintype.card k))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)))
  have hM1 := (smul_eq_zero.mp hB1).resolve_left hc
  have hM2 := (smul_eq_zero.mp hB2).resolve_left hc
  -- one-sided inverses from the ranks, and the inverse of `R`
  obtain ⟨Q', hQ'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hQ)
  obtain ⟨K', hK'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hK)
  have hKt : Kᵀ * K'ᵀ = 1 := by rw [← Matrix.transpose_mul, hK', Matrix.transpose_one]
  have hRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR
  have hRi' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR
  -- `R W_K^⊤` has the right inverse `(W_K^+)^⊤ R^{-1}`: `η_Q = W_Q Γ`
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = -(R * ηKᵀ * K'ᵀ * R⁻¹) := ⟨_, rfl⟩
  have hZ1 : ηQ = Q * Γ := by
    calc ηQ = ηQ * (R * (Kᵀ * K'ᵀ) * R⁻¹) := by rw [hKt, Matrix.mul_one, hRi, Matrix.mul_one]
      _ = (ηQ * R * Kᵀ + Q * R * ηKᵀ) * K'ᵀ * R⁻¹ - Q * (R * ηKᵀ * K'ᵀ * R⁻¹) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc, add_sub_cancel_right]
      _ = Q * Γ := by rw [hM1, Matrix.zero_mul, Matrix.zero_mul, zero_sub, hΓ, Matrix.mul_neg]
  -- then `W_Q (Γ R W_K^⊤ + R η_K^⊤) = 0`, and cancelling `W_Q`: `R η_K^⊤ = −Γ R W_K^⊤`
  have h3 : R * ηKᵀ = -(Γ * R * Kᵀ) := by
    refine eq_neg_of_add_eq_zero_right ?_
    calc Γ * R * Kᵀ + R * ηKᵀ = Q' * Q * (Γ * R * Kᵀ + R * ηKᵀ) := by rw [hQ', Matrix.one_mul]
      _ = Q' * (Q * Γ * R * Kᵀ + Q * R * ηKᵀ) := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [← hZ1, hM1, Matrix.mul_zero]
  -- substituting in the equation for `R²`: `W_Q (Γ R² − R Γ R) W_K^⊤ = 0`
  have h4 : Q * (Γ * (R * R) - R * Γ * R) * Kᵀ = 0 := by
    calc Q * (Γ * (R * R) - R * Γ * R) * Kᵀ
        = Q * Γ * (R * R) * Kᵀ + Q * R * (-(Γ * R * Kᵀ)) := by
          simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
            Matrix.mul_neg, Matrix.mul_assoc]
      _ = ηQ * (R * R) * Kᵀ + Q * (R * R) * ηKᵀ := by
          rw [← h3, ← hZ1]
          simp only [Matrix.mul_assoc]
      _ = 0 := hM2
  -- cancelling `W_Q` and `W_K^⊤`: `Γ R² = R Γ R`
  have h5 : Γ * (R * R) - R * Γ * R = 0 := by
    calc Γ * (R * R) - R * Γ * R = Q' * Q * (Γ * (R * R) - R * Γ * R) * (Kᵀ * K'ᵀ) := by
          rw [hQ', hKt, Matrix.one_mul, Matrix.mul_one]
      _ = Q' * (Q * (Γ * (R * R) - R * Γ * R) * Kᵀ) * K'ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h4, Matrix.mul_zero, Matrix.zero_mul]
  -- multiplying by `R^{-1}` on the right: `Γ R = R Γ`
  have hcomm : Γ * R = R * Γ := by
    calc Γ * R = Γ * (R * R) * R⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hRi, Matrix.mul_one]
      _ = R * Γ * R * R⁻¹ := by rw [sub_eq_zero.mp h5]
      _ = R * Γ := by rw [Matrix.mul_assoc, hRi, Matrix.mul_one]
  -- then `η_K^⊤ = R^{-1} R η_K^⊤ = −R^{-1} R Γ W_K^⊤ = −Γ W_K^⊤`
  have hZ2t : ηKᵀ = -(Γ * Kᵀ) := by
    calc ηKᵀ = R⁻¹ * (R * ηKᵀ) := by rw [← Matrix.mul_assoc, hRi', Matrix.one_mul]
      _ = -(Γ * Kᵀ) := by
          rw [h3, hcomm, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRi',
            Matrix.one_mul]
  refine ⟨Γ, hcomm, hZ1, ?_⟩
  rw [← Matrix.transpose_transpose ηK, hZ2t, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Helper (as `head_VO_rma` of `Residual/DepthAttentionRMS.lean`): if `η_V W_O + W_V η_O = 0`,
then `η_V = W_V Γ'` and `η_O = −Γ' W_O` for a square matrix `Γ'`. -/
private theorem head_VO_prm {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (V ηV : Matrix n k ℝ) (O ηO : Matrix k n ℝ) (hV : V.rank = Fintype.card k)
    (hO : O.rank = Fintype.card k) (hM : ηV * O + V * ηO = 0) :
    ∃ Γ : Matrix k k ℝ, ηV = V * Γ ∧ ηO = -(Γ * O) := by
  -- one-sided inverses from the ranks
  obtain ⟨V', hV'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hV)
  obtain ⟨O', hO'⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hO)
  -- multiplying on the right by `W_O^+`: `η_V = W_V Γ'`
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix k k ℝ, Γ = -(ηO * O') := ⟨_, rfl⟩
  have hZ1 : ηV = V * Γ := by
    calc ηV = ηV * (O * O') := by rw [hO', Matrix.mul_one]
      _ = (ηV * O + V * ηO) * O' - V * (ηO * O') := by
          simp only [Matrix.add_mul, Matrix.mul_assoc, add_sub_cancel_right]
      _ = V * Γ := by rw [hM, Matrix.zero_mul, zero_sub, hΓ, Matrix.mul_neg]
  -- then `W_V (Γ' W_O + η_O) = 0`, and cancelling `W_V`: `η_O = −Γ' W_O`
  have h3 : Γ * O + ηO = 0 := by
    calc Γ * O + ηO = V' * V * (Γ * O + ηO) := by rw [hV', Matrix.one_mul]
      _ = V' * (V * Γ * O + V * ηO) := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [← hZ1, hM, Matrix.mul_zero]
  exact ⟨Γ, hZ1, eq_neg_of_add_eq_zero_right h3⟩

/-- Helper (as `analyticOnNhd_clm_apply_rma`): an analytic family of continuous linear maps,
applied to an analytic family of vectors, is analytic. -/
private theorem analyticOnNhd_clm_apply_prm {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : X → E →L[ℝ] F} {v : X → E} {s : Set X} (hJ : AnalyticOnNhd ℝ J s)
    (hv : AnalyticOnNhd ℝ v s) : AnalyticOnNhd ℝ (fun x => J x (v x)) s :=
  fun x hx => ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (J x, v x)).comp₂
    (hJ x hx) (hv x hx)

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `N_ε(0) = 0`. -/
private theorem rmsNorm_zero_prm : rmsNorm ε (0 : Matrix T d ℝ) = 0 := by
  ext t k
  simp [rmsNorm, rmsRow]

/-! ### Helpers: the heads of all blocks as one family, the derivative of the wide block -/

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper ("let the heads of all attention blocks form one attention block", with `E` and `D`
replaced by the identity): the heads `(ℓ, i)` of all blocks, with the scores
`n_t (W_Q K(ℓ, t, s) W_K^⊤ / √d_h) n_s^⊤ + b(ℓ, i, t, s)` and the matrices `W_V W_O`, give
`∑_ℓ f_ℓ(n W_read^ℓ) W_write^ℓ` for `Arch.attentionPos`. -/
private theorem sum_heads_eq_prm
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (n : Matrix T d ℝ) :
    attnFamilyPos sees (fun (p : Σ ℓ, H ℓ) t' s' => headScoreModelK θ p.1 p.2 (K p.1 t' s'))
        (fun p t' s' => b p.1 p.2 t' s') (fun p => headValueModel θ p.1 p.2) n
      = ∑ ℓ, (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ (n * θ.read ℓ)
          * θ.write ℓ := by
  unfold attnFamilyPos
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  -- block `ℓ` is the block with the kernel `K ℓ` and the bias `b ℓ` on the input `n`
  rw [f_attentionPos_mul]
  unfold attentionPosBlock
  refine Finset.sum_congr rfl fun i _ => ?_
  -- head `i`: the scores are `n_t (W_Q K(ℓ, t, s) W_K^⊤ / √d_h) n_s^⊤ + b(ℓ, i, t, s)`
  have hP : posScores (Real.sqrt (Fintype.card (dh ℓ)))⁻¹ (K ℓ) (b ℓ i)
      (n * wQ_prm θ ℓ i) (n * wK_prm θ ℓ i)
        = Matrix.of fun t s => n t ⬝ᵥ (headScoreModelK θ ℓ i (K ℓ t s) *ᵥ n s) + b ℓ i t s := by
    ext t s
    simp only [posScores, Matrix.of_apply, headScoreModelK]
    rw [score_entry_prm]
  rw [hP]
  rfl

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `hasDerivAt_block_rma`): the term of block `ℓ` along the moved reads and writes,
`τ ↦ f_ℓ(n (W_read + τ η_read)) (W_write + τ η_write)`, has at `τ = 0` the derivative
`D f_ℓ(n W_read)(n η_read) W_write + f_ℓ(n W_read) η_write` (chain rule). -/
private theorem hasDerivAt_block_prm
    (θ η : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (n : Matrix T d ℝ) (ℓ : Fin L) :
    HasDerivAt (fun τ => (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
        (n * (moveRW_prm θ η τ).read ℓ) * (moveRW_prm θ η τ).write ℓ)
      (fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ) (n * θ.read ℓ)
          (n * η.read ℓ) * θ.write ℓ
        + (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ (n * θ.read ℓ)
          * η.write ℓ) 0 := by
  -- the line `τ ↦ n (W_read + τ η_read)` has the derivative `n η_read`
  have hl : HasDerivAt (fun τ : ℝ => n * (θ.read ℓ + τ • η.read ℓ)) (n * η.read ℓ) 0 :=
    (hasDerivAt_mul_prm (hasDerivAt_const (0 : ℝ) n)
      (hasDerivAt_line_prm (θ.read ℓ) (η.read ℓ))).congr_deriv
      (by simp only [Matrix.zero_mul, zero_add])
  -- the chain rule through `f_ℓ` (stated with its type: the point has the read type of
  -- `Arch.attention`)
  have hf0 := differentiable_f_attentionPos (d := d) sees χ H dh K b ℓ
  have hf1 : DifferentiableAt ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ)
      (n * θ.read ℓ) := hf0 _
  have hf := hf1.hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul, add_zero])
  have hc' : HasDerivAt (fun τ : ℝ => (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
      (n * (θ.read ℓ + τ • η.read ℓ)))
      (fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ) (n * θ.read ℓ)
        (n * η.read ℓ)) 0 := hc
  -- the product rule with the write
  have h := hasDerivAt_mul_prm hc' (hasDerivAt_line_prm (θ.write ℓ) (η.write ℓ))
  exact h.congr_deriv (by simp only [zero_smul, add_zero])

/-- Helper: the derivative of the wide block `n ↦ ∑_ℓ f_ℓ(n W_read^ℓ) W_write^ℓ` of
`Arch.attentionPos` along the reads and the writes of `η`, at the input `n`: `D_θ g(n) η`. -/
private noncomputable def blockDir_prm
    (θ η : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (n : Matrix T d ℝ) :
    Matrix T d ℝ :=
  ∑ ℓ, (fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ) (n * θ.read ℓ)
      (n * η.read ℓ) * θ.write ℓ
    + (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ (n * θ.read ℓ) * η.write ℓ)

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: `n ↦ D_θ g(n) η` is real-analytic (the blocks are analytic, so is their
derivative). -/
private theorem analyticOnNhd_blockDir_prm
    (θ η : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    AnalyticOnNhd ℝ (blockDir_prm K b θ η) Set.univ := by
  unfold blockDir_prm
  refine Finset.analyticOnNhd_fun_sum _ fun ℓ _ => ?_
  have hfa := analyticOnNhd_f_attentionPos (d := d) sees χ H dh K b ℓ
  have hr : AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => n * θ.read ℓ) Set.univ :=
    analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const
  have he : AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => n * η.read ℓ) Set.univ :=
    analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const
  -- `n ↦ D f_ℓ(n W_read)(n η_read)`
  have h1 := analyticOnNhd_clm_apply_prm (hfa.fderiv.comp hr (Set.mapsTo_univ _ _)) he
  -- `n ↦ f_ℓ(n W_read)`
  have h2 := hfa.comp hr (Set.mapsTo_univ _ _)
  exact (analyticOnNhd_matrix_mul h1 analyticOnNhd_const).add
    (analyticOnNhd_matrix_mul h2 analyticOnNhd_const)

/-- **The flat directions of the limit `J_0` under pre-RMSNorm, attention blocks with a position
kernel:** let `ε > 0`, and let token `t` see itself and two other tokens `s₁`, `s₂` with
`K ℓ t s₁ = R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ` in every block, `R ℓ` invertible. Under the
conditions above, a direction `η` with `J_0 η = 0` at every input has `η_E = E Y`, `η_D = −Y D`
with `Y` antisymmetric, and in every block the reads and the writes of
`headDirQK θ Γ + headDirVO θ Γ'`, where every `Γ ℓ i` commutes with `R ℓ`. -/
theorem smallWritesLimitNorm_eq_zero_attentionPos_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (θ : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut)
    (hθ : SmallWritesGenericAttentionPosRMS θ R)
    (η : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut)
    (hη : ∀ x, smallWritesLimitNorm (Arch.attentionPos sees (rmsNorm ε) H dh K b)
      (θ.toPos K b) (η.toPos K b) x = 0) :
    ∃ (Y : Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      Yᵀ = -Y ∧ (∀ ℓ i, Γ ℓ i * R ℓ = R ℓ * Γ ℓ i) ∧ η.E = θ.E * Y ∧ η.D = -(Y * θ.D)
        ∧ (∀ ℓ, η.read ℓ = (headDirQK θ Γ + headDirVO θ Γ').read ℓ)
        ∧ (∀ ℓ, η.write ℓ = (headDirQK θ Γ + headDirVO θ Γ').write ℓ) := by
  classical
  have : Nonempty T := ⟨t⟩
  -- the blocks are analytic, hence `C¹`
  have hf : ∀ ℓ, ContDiff ℝ 1
      ((Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b).f ℓ) :=
    fun ℓ => (analyticOnNhd_f_attentionPos (d := d) sees (rmsNorm ε) H dh K b ℓ).contDiff
  have hE : (θ.toPos K b).E.rank = Fintype.card d := by
    rw [Params.toPos_E]
    exact hθ.rank_E
  have hD : (θ.toPos K b).D.rank = Fintype.card d := by
    rw [Params.toPos_D]
    exact hθ.rank_D
  -- Steps 1 to 3: `Y` antisymmetric, `η_E = E Y`, `η_D = −Y D`, and `D_θ g(n) η = 0` at every
  -- `n = N_ε(x E)`
  obtain ⟨Y, hYa, hEY, hDY, hF⟩ :=
    exists_antisymm_of_smallWritesLimitNorm_rmsNorm hε rfl hf (θ.toPos K b) hE hD
      (η.toPos K b) hη
  rw [Params.toPos_E, Params.toPos_E] at hEY
  rw [Params.toPos_D, Params.toPos_D] at hDY
  -- the continuation: `x ↦ x E` is onto (a left inverse `B` of `E`), so `D_θ g(n) η = 0` on the
  -- range of `N_ε`, an open set around `N_ε(0) = 0`; `n ↦ D_θ g(n) η` is analytic, so it
  -- vanishes everywhere
  obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hθ.rank_E)
  have hev : blockDir_prm K b θ η =ᶠ[𝓝 0] 0 :=
    Filter.eventually_of_mem ((isOpenMap_rmsNorm (T := T) (d := d) hε).isOpen_range.mem_nhds
      ⟨0, rmsNorm_zero_prm⟩) fun n hn => by
        obtain ⟨h, hh⟩ := hn
        have e := hF (h * B)
        simp only [Params.toPos_E, Params.toPos_read, Params.toPos_write] at e
        rw [Matrix.mul_assoc h B θ.E, hB, Matrix.mul_one, hh] at e
        exact e
  have hall : ∀ n, blockDir_prm K b θ η n = 0 := fun n =>
    (analyticOnNhd_blockDir_prm K b θ η).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) hev (Set.mem_univ n)
  -- the family of all heads, with `E` and `D` replaced by the identity: along `τ η` the curves
  -- `B_p(t', s')(τ) = W_Q(τ) K(ℓ, t', s') W_K(τ)^⊤ / √d_h` and `C_p(τ) = W_V(τ) W_O(τ)` of the
  -- heads `p = (ℓ, i)`, with the biases `b(ℓ, i, t', s')`; the output is
  -- `∑_ℓ f_ℓ(n W_read^ℓ(τ)) W_write^ℓ(τ)`, with the derivative `D_θ g(n) η = 0` at `τ = 0`
  have hM : DifferentiableAt ℝ (fun _ : ℝ => (0 : Matrix d d ℝ)) 0 := differentiableAt_const _
  have hBd : ∀ (p : Σ ℓ, H ℓ) (t' s' : T),
      HasDerivAt (fun τ => headScoreModelK (moveRW_prm θ η τ) p.1 p.2 (K p.1 t' s'))
        ((Real.sqrt (Fintype.card (dh p.1)))⁻¹
          • (wQ_prm η p.1 p.2 * K p.1 t' s' * (wK_prm θ p.1 p.2)ᵀ
            + wQ_prm θ p.1 p.2 * K p.1 t' s' * (wK_prm η p.1 p.2)ᵀ)) 0 :=
    fun p t' s' => hasDerivAt_headScoreModelK_prm θ η p.1 p.2 (K p.1 t' s')
  have hCd : ∀ p : (Σ ℓ, H ℓ), HasDerivAt (fun τ => headValueModel (moveRW_prm θ η τ) p.1 p.2)
      (wV_prm η p.1 p.2 * wO_prm θ p.1 p.2 + wV_prm θ p.1 p.2 * wO_prm η p.1 p.2) 0 :=
    fun p => hasDerivAt_headValueModel_prm θ η p.1 p.2
  have hflat : ∀ x : Matrix T d ℝ, HasDerivAt (fun τ : ℝ => x * (fun _ : ℝ => (0 : Matrix d d ℝ)) τ
      + attnFamilyPos sees
        (fun (p : Σ ℓ, H ℓ) t' s' => headScoreModelK (moveRW_prm θ η τ) p.1 p.2 (K p.1 t' s'))
        (fun p t' s' => b p.1 p.2 t' s') (fun p => headValueModel (moveRW_prm θ η τ) p.1 p.2) x)
      0 0 := by
    intro x
    simp only [Matrix.mul_zero, zero_add, sum_heads_eq_prm]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ =>
      hasDerivAt_block_prm K b θ η x ℓ).congr_deriv (hall x)
  -- the conditions on `v` at the pairs `(t, s₁)` (kernel `R`) and `(t, s₂)` (kernel `R²`)
  have hv₁ : ∃ v : d → ℝ,
      (∀ p : (Σ ℓ, H ℓ), headScoreModelK (moveRW_prm θ η 0) p.1 p.2 (K p.1 t s₁) *ᵥ v ≠ 0)
      ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ,
          headScoreModelK (moveRW_prm θ η 0) p.1 p.2 (K p.1 t s₁) *ᵥ v
            ≠ r • (headScoreModelK (moveRW_prm θ η 0) q.1 q.2 (K q.1 t s₁) *ᵥ v))
      ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValueModel (moveRW_prm θ η 0) p.1 p.2 ≠ 0) := by
    simp only [moveRW_prm_zero, hK1]
    exact hθ.exists_v₁
  have hv₂ : ∃ v : d → ℝ,
      (∀ p : (Σ ℓ, H ℓ), headScoreModelK (moveRW_prm θ η 0) p.1 p.2 (K p.1 t s₂) *ᵥ v ≠ 0)
      ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ,
          headScoreModelK (moveRW_prm θ η 0) p.1 p.2 (K p.1 t s₂) *ᵥ v
            ≠ r • (headScoreModelK (moveRW_prm θ η 0) q.1 q.2 (K q.1 t s₂) *ᵥ v))
      ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValueModel (moveRW_prm θ η 0) p.1 p.2 ≠ 0) := by
    simp only [moveRW_prm_zero, hK2]
    exact hθ.exists_v₂
  -- Step 2 for the family of all heads, at `(t, s₁)` and at `(t, s₂)`: the derivatives of
  -- every `W_Q R W_K^⊤`, every `W_Q R² W_K^⊤` and every `W_V W_O` vanish
  have hBC₁ := attnFamilyPos_rigid_score (J := Σ ℓ, H ℓ) t s₁ h1 htt ht1 _ _
    (fun p t' s' => b p.1 p.2 t' s') _ _ _ hM (fun p => hBd p t s₁)
    (fun p => (hBd p t t).differentiableAt) hCd hv₁ hflat
  have hBC₂ := attnFamilyPos_rigid_score (J := Σ ℓ, H ℓ) t s₂ h2 htt ht2 _ _
    (fun p t' s' => b p.1 p.2 t' s') _ _ _ hM (fun p => hBd p t s₂)
    (fun p => (hBd p t t).differentiableAt) hCd hv₂ hflat
  -- every head: `η_Q = W_Q Γ`, `η_K = −W_K Γ^⊤` with `Γ R = R Γ`, `η_V = W_V Γ'`,
  -- `η_O = −Γ' W_O`
  choose Γ hΓR hΓQ hΓK using fun ℓ (i : H ℓ) => head_QK_prm (wQ_prm θ ℓ i) (wK_prm θ ℓ i)
    (wQ_prm η ℓ i) (wK_prm η ℓ i) (hθ.rank_Q ℓ i) (hθ.rank_K ℓ i) (R ℓ) (hR ℓ)
    (by rw [← hK1 ℓ]; exact (hBC₁ ⟨ℓ, i⟩).1) (by rw [← hK2 ℓ]; exact (hBC₂ ⟨ℓ, i⟩).1)
  choose Γ' hΓV hΓO using fun ℓ (i : H ℓ) => head_VO_prm (wV_prm θ ℓ i) (wV_prm η ℓ i)
    (wO_prm θ ℓ i) (wO_prm η ℓ i) (hθ.rank_V ℓ i) (hθ.rank_O ℓ i) (hBC₁ ⟨ℓ, i⟩).2
  refine ⟨Y, Γ, Γ', hYa, hΓR, hEY, hDY, fun ℓ => ?_, fun ℓ => ?_⟩
  -- assemble the reads entry by entry: query, key and value columns of head `i`
  · ext a ⟨i, k | k | k⟩
    · change η.read ℓ a (i, Sum.inl k) = (wQ_prm θ ℓ i * Γ ℓ i) a k + 0
      rw [add_zero]
      exact congrFun (congrFun (hΓQ ℓ i) a) k
    · change η.read ℓ a (i, Sum.inr (Sum.inl k)) = -((wK_prm θ ℓ i * (Γ ℓ i)ᵀ) a k) + 0
      rw [add_zero]
      exact congrFun (congrFun (hΓK ℓ i) a) k
    · change η.read ℓ a (i, Sum.inr (Sum.inr k)) = 0 + (wV_prm θ ℓ i * Γ' ℓ i) a k
      rw [zero_add]
      exact congrFun (congrFun (hΓV ℓ i) a) k
  -- the writes: the output rows of head `i`
  · ext ⟨i, k⟩ c
    change η.write ℓ (i, k) c = 0 + -((Γ' ℓ i * wO_prm θ ℓ i) k c)
    rw [zero_add]
    exact congrFun (congrFun (hΓO ℓ i) k) c

/-! ### Helpers: the space of the flat directions of `J_0` -/

omit [Fintype T] [DecidableEq d] [Fintype dIn] in
/-- Helper (as `flatEDLin_rma` of `Residual/DepthAttentionRMS.lean`): the directions
`Y ↦ (E Y, 0, 0, −Y D)` of one change of basis at all hidden states, as a linear map. -/
private def flatEDLin_prm {A : Arch T d L} (θ : Params A dIn dOut) :
    Matrix d d ℝ →ₗ[ℝ] Params A dIn dOut where
  toFun X := ⟨θ.E * X, 0, 0, -(X * θ.D)⟩
  map_add' X Y := by
    apply Params.ext'
    · exact Matrix.mul_add _ _ _
    · intro ℓ
      exact (add_zero 0).symm
    · intro ℓ
      exact (add_zero 0).symm
    · show -((X + Y) * θ.D) = -(X * θ.D) + -(Y * θ.D)
      rw [Matrix.add_mul, neg_add]
  map_smul' c X := by
    apply Params.ext'
    · exact Matrix.mul_smul _ _ _
    · intro ℓ
      exact (smul_zero c).symm
    · intro ℓ
      exact (smul_zero c).symm
    · show -((c • X) * θ.D) = c • -(X * θ.D)
      rw [Matrix.smul_mul, smul_neg]

/-- Helper (as `headDirQKLin_rma`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_prm
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  toFun := headDirQK θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib, neg_add]
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]

/-- Helper (as `headDirVOLin_rma`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_prm
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  toFun := headDirVO θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.add_write, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, neg_add]
    · simp [headDirVO]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

/-- Helper (as `commIncl_ubp` of `Dimension/UpperBoundAttentionPos.lean`): the inclusion of the
families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into all families of `d_h × d_h`
matrices. -/
private def commIncl_prm (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `finrank_heads_ubp`): the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form
a space of dimension `∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_prm (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the small writes `θ ↦ θ_τ` commute with `toPos` (`θ_τ` keeps `E`, the reads and `D`,
and scales the writes by `τ`). -/
private theorem smallWrites_toPos_prm
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (τ : ℝ) :
    (θ.toPos K b).smallWrites τ = (θ.smallWrites τ).toPos K b := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.smallWrites, Params.toPos_E, Params.toPos_read, Params.toPos_write,
      Params.toPos_D]

/-- **Small writes under pre-RMSNorm, attention blocks with a position kernel, under the
conditions of the proof:** if moreover every matrix that commutes with `R ℓ` commutes with
`K ℓ t' s'` whenever `t'` sees `s'`, then for all small `τ ≠ 0` the residual network has
`fd(θ_τ) = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem eventually_funDim_smallWrites_attentionPos_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut)
    (hθ : SmallWritesGenericAttentionPosRMS θ R) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 ((θ.toPos K b).smallWrites τ)
          + (Fintype.card d * (Fintype.card d - 1) / 2
            + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ
            (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
              dIn dOut) := by
  classical
  -- the flat directions of `J_0` lie in the range `V` of the linear map
  -- `(Y, Γ, Γ') ↦ posEquiv ((E Y, 0, 0, −Y D) + headDirQK θ Γ + headDirVO θ Γ')` on antisymmetric
  -- `Y`, `Γ ℓ i` in the commutant of `R ℓ` and any `Γ' ℓ i` (the first theorem)
  let Ψ := ((flatEDLin_prm θ).comp (antisymmetric d).subtype).coprod
    (((headDirQKLin_prm θ).coprod (headDirVOLin_prm θ)) ∘ₗ
      (commIncl_prm R).prodMap LinearMap.id)
  let Φ := (Params.posEquiv K b).toLinearMap ∘ₗ Ψ
  have hV : ∀ ηP : Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
      dIn dOut, (∀ x, smallWritesLimitNorm (Arch.attentionPos sees (rmsNorm ε) H dh K b)
        (θ.toPos K b) ηP x = 0) → ηP ∈ LinearMap.range Φ := by
    intro ηP hη
    -- `ηP` is `η.toPos K b` for `η := ηP.ofPos`
    obtain ⟨η, rfl⟩ : ∃ η : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh)
        dIn dOut, η.toPos K b = ηP := ⟨Params.ofPos ηP, Params.toPos_ofPos ηP⟩
    obtain ⟨Y, Γ, Γ', hYa, hΓR, hE, hD, hr, hw⟩ :=
      smallWritesLimitNorm_eq_zero_attentionPos_rmsNorm K b hε t s₁ s₂ h1 h2 htt ht1 ht2 R hR
        hK1 hK2 θ hθ η hη
    refine ⟨(⟨Y, hYa⟩, fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ'), ?_⟩
    -- the preimage, in the parameters of `Arch.attention`
    have heq : Ψ (⟨Y, hYa⟩, fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ') = η := by
      rw [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.prodMap_apply, LinearMap.coprod_apply]
      apply Params.ext'
      · show θ.E * Y + ((0 : Matrix dIn d ℝ) + 0) = η.E
        rw [add_zero, add_zero, hE]
      · intro ℓ
        show 0 + (headDirQK θ Γ + headDirVO θ Γ').read ℓ = η.read ℓ
        rw [zero_add, hr ℓ]
      · intro ℓ
        show 0 + (headDirQK θ Γ + headDirVO θ Γ').write ℓ = η.write ℓ
        rw [zero_add, hw ℓ]
      · show -(Y * θ.D) + ((0 : Matrix d dOut ℝ) + 0) = η.D
        rw [add_zero, add_zero, hD]
    show Params.posEquiv K b (Ψ (⟨Y, hYa⟩, fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ')) = η.toPos K b
    rw [heq]
    rfl
  -- `dim V ≤ d(d−1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, the dimension of the domain of the map
  have hdim : Module.finrank ℝ (LinearMap.range Φ)
      ≤ Fintype.card d * (Fintype.card d - 1) / 2
        + ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
    have h := LinearMap.finrank_range_le Φ
    rwa [Module.finrank_prod, finrank_antisymmetric, finrank_heads_prm] at h
  -- `≥`: "The rank" of the proof of Lemma A.27 (`N_ε` and the blocks are analytic); `≤`: the
  -- upper bound for residual networks under pre-RMSNorm, as `θ ↦ θ_τ` changes neither `E` nor
  -- the reads
  filter_upwards [eventually_funDim_smallWrites_ge_norm
    (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) (θ.toPos K b)
    (analyticOnNhd_rmsNorm hε)
    (fun ℓ => analyticOnNhd_f_attentionPos (d := d) sees (rmsNorm ε) H dh K b ℓ) _ hV]
    with τ hτ
  have hle := funDim_add_le_residual_attentionPos_rmsNorm K b R ε hcomm (θ.smallWrites τ)
    hθ.rank_E hθ.rank_Q hθ.rank_V
  rw [← smallWrites_toPos_prm K b θ τ] at hle
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hle hdim ⊢
  omega

end Skips
