import SkipsLean.OneBlock.AttentionPosFamily
import SkipsLean.Residual.DepthAttention
import SkipsLean.Dimension.UpperBoundAttentionPos

/-!
# Residual networks of attention blocks with a position kernel at any depth: small writes

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2 (any depth), residual networks without normalization, and its
proof (Section 6): the proof of Lemma A.27 of the skips paper ("let the heads of all attention
blocks form one attention block") with Step 2 of the note in place of the two-token argument
("In place of the inputs of equation (16), take the inputs `x^ε` of Step 2(b)"), for the heads
of all blocks together, and Step 1 of the note head by head.

Here, for `Arch.attentionPos sees id H dh K b` with `L` blocks, without normalization, with the
parameters of `Arch.attention` carried by `Params.toPos`, a matrix `R ℓ` for every block, and a
token `t` that sees itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and
`K ℓ t s₂ = R ℓ * R ℓ` in every block (rotary embeddings: positions at distances `1` and `2`;
no kernel: `R ℓ = 1` and `s₁ = s₂`):

* `headScoreK θ ℓ i M`: the matrix `E W_Q M W_K^⊤ E^⊤/√d_h` of head `i` of block `ℓ`, for a
  `d_h × d_h` matrix `M`; `headScoreK_one`: for `M = 1` it is `headScore θ ℓ i`.
* `SmallWritesGenericAttentionPos θ R`: the conditions on `θ` that the proof uses.
* `smallWritesLimit_eq_zero_attentionPos`: a direction that is flat for `J_0`
  (`smallWritesLimit`, `Residual/SmallWrites.lean`) has `η_E = E X`, `η_D = −X D`, and in every
  block the reads and the writes of the directions of the changes of basis inside the heads,
  with query and key matrices `Γ` that commute with `R ℓ`.
* `eventually_funDim_smallWrites_attentionPos`: if moreover every matrix that commutes with
  `R ℓ` commutes with every `K ℓ t' s'` in use, then
  `fd(θ_τ) = P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)` for all small `τ ≠ 0`, `c_ℓ` the dimension of
  the commutant of `R ℓ`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]

/-- **The matrix `E W_Q M W_K^⊤ E^⊤ / √d_h`** of head `i` of block `ℓ`, for a `d_h × d_h`
matrix `M` (the position kernel between two tokens). -/
noncomputable def headScoreK (θ : Params (Arch.attention sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) (M : Matrix (dh ℓ) (dh ℓ) ℝ) : Matrix dIn dIn ℝ :=
  (Real.sqrt (Fintype.card (dh ℓ)))⁻¹ •
    (θ.E * ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)) * M
      * ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))ᵀ * θ.Eᵀ)

omit [DecidableEq d] [Fintype dOut] [Fintype dIn] in
/-- With no kernel (`M = 1`) it is the matrix `B` of the head. -/
theorem headScoreK_one (θ : Params (Arch.attention sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) : headScoreK θ ℓ i 1 = headScore θ ℓ i := by
  rw [headScoreK, headScore, Matrix.mul_one]

/-- **The conditions on `θ` in the small-writes lemma, for attention blocks with a position
kernel, without normalization:** `E` and `D` have rank `d`; the query, key, value and output
matrices of every head of every block have rank `d_h`; and, for the kernel `R ℓ` and for the
kernel `R ℓ * R ℓ`, some `v` has the columns `B_j v^⊤` of the heads of all blocks together
nonzero and pairwise non-collinear, and every row `v C_j` nonzero. -/
structure SmallWritesGenericAttentionPos
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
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
  /-- for the kernel `R ℓ`: some `v` has the `B_j v^⊤` of all heads nonzero and pairwise
  non-collinear and every `v C_j` nonzero -/
  exists_v₁ : ∃ v : dIn → ℝ, (∀ p : (Σ ℓ, H ℓ), headScoreK θ p.1 p.2 (R p.1) *ᵥ v ≠ 0)
    ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ,
        headScoreK θ p.1 p.2 (R p.1) *ᵥ v ≠ r • (headScoreK θ q.1 q.2 (R q.1) *ᵥ v))
    ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValue θ p.1 p.2 ≠ 0)
  /-- the same for the kernel `R ℓ * R ℓ` -/
  exists_v₂ : ∃ v : dIn → ℝ,
    (∀ p : (Σ ℓ, H ℓ), headScoreK θ p.1 p.2 (R p.1 * R p.1) *ᵥ v ≠ 0)
    ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ, headScoreK θ p.1 p.2 (R p.1 * R p.1) *ᵥ v
        ≠ r • (headScoreK θ q.1 q.2 (R q.1 * R q.1) *ᵥ v))
    ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValue θ p.1 p.2 ≠ 0)

variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: derivatives of matrix curves at `0` -/

/-- Helper (as `hasDerivAt_line_dpa` of `Residual/DepthAttention.lean`): a line `τ ↦ M + τ N` of
matrices has the derivative `N`. -/
private theorem hasDerivAt_line_dpp {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    HasDerivAt (fun τ : ℝ => M + τ • N) N 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  rw [one_smul] at h
  exact h

/-- Helper (as `hasDerivAt_mul_dpa`): the product rule for two matrix curves, entry by entry. -/
private theorem hasDerivAt_mul_dpp {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB b) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper (as `hasDerivAt_transpose_dpa`): the transpose of a matrix curve has the transposed
derivative. -/
private theorem hasDerivAt_transpose_dpp {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun τ => (A τ)ᵀ) A'ᵀ 0 :=
  hasDerivAt_pi.2 fun b => hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b

/-! ### Helpers: the curves of the heads along a direction of the reads and the writes -/

/-- Helper: the parameters `θ` with the reads and the writes moved by `τ η`; `E` and `D` stay. -/
private def moveRW_dpp {A : Arch T d L} (θ η : Params A dIn dOut) (τ : ℝ) :
    Params A dIn dOut where
  E := θ.E
  read ℓ := θ.read ℓ + τ • η.read ℓ
  write ℓ := θ.write ℓ + τ • η.write ℓ
  D := θ.D

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: at `τ = 0` the moved parameters are `θ`. -/
private theorem moveRW_dpp_zero {A : Arch T d L} (θ η : Params A dIn dOut) :
    moveRW_dpp θ η 0 = θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · show θ.read ℓ + (0 : ℝ) • η.read ℓ = θ.read ℓ
    rw [zero_smul, add_zero]
  · show θ.write ℓ + (0 : ℝ) • η.write ℓ = θ.write ℓ
    rw [zero_smul, add_zero]

/-- Helper: the query matrix `W_{Q,i}` of head `i` of block `ℓ`. -/
private abbrev wQ_dpp (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)

/-- Helper: the key matrix `W_{K,i}` of head `i` of block `ℓ`. -/
private abbrev wK_dpp (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k))

/-- Helper: the value matrix `W_{V,i}` of head `i` of block `ℓ`. -/
private abbrev wV_dpp (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))

/-- Helper: the output matrix `W_{O,i}` of head `i` of block `ℓ`. -/
private abbrev wO_dpp (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix (dh ℓ) d ℝ :=
  (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id

omit [DecidableEq d] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: along the moved reads, the matrix `E W_Q M W_K^⊤ E^⊤ / √d_h` of head `i` of block
`ℓ` (a fixed kernel `M`) has at `τ = 0` the derivative
`(E η_Q M W_K^⊤ E^⊤ + E W_Q M η_K^⊤ E^⊤) / √d_h` (`E` does not move). -/
private theorem hasDerivAt_headScoreK_dpp
    (θ η : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) (M : Matrix (dh ℓ) (dh ℓ) ℝ) :
    HasDerivAt (fun τ => headScoreK (moveRW_dpp θ η τ) ℓ i M)
      ((Real.sqrt (Fintype.card (dh ℓ)))⁻¹ • (θ.E * wQ_dpp η ℓ i * M * (wK_dpp θ ℓ i)ᵀ * θ.Eᵀ
        + θ.E * wQ_dpp θ ℓ i * M * (wK_dpp η ℓ i)ᵀ * θ.Eᵀ)) 0 := by
  -- `B(τ) = E (W_Q + τ η_Q) M (W_K + τ η_K)^⊤ E^⊤ / √d_h`, with `M` constant
  have h := (hasDerivAt_mul_dpp (hasDerivAt_mul_dpp (hasDerivAt_mul_dpp (hasDerivAt_mul_dpp
    (hasDerivAt_const (0 : ℝ) θ.E) (hasDerivAt_line_dpp (wQ_dpp θ ℓ i) (wQ_dpp η ℓ i)))
    (hasDerivAt_const (0 : ℝ) M))
    (hasDerivAt_transpose_dpp (hasDerivAt_line_dpp (wK_dpp θ ℓ i) (wK_dpp η ℓ i))))
    (hasDerivAt_const (0 : ℝ) θ.Eᵀ)).const_smul (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
  exact h.congr_deriv (by simp only [zero_smul, add_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, Matrix.add_mul])

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `hasDerivAt_headValue_dpa`): along the moved reads and writes, the matrix `C` of
head `i` of block `ℓ` has at `τ = 0` the derivative `E η_V W_O D + E W_V η_O D`. -/
private theorem hasDerivAt_headValue_dpp
    (θ η : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) :
    HasDerivAt (fun τ => headValue (moveRW_dpp θ η τ) ℓ i)
      (θ.E * wV_dpp η ℓ i * wO_dpp θ ℓ i * θ.D + θ.E * wV_dpp θ ℓ i * wO_dpp η ℓ i * θ.D) 0 := by
  -- `C(τ) = E (W_V + τ η_V) (W_O + τ η_O) D`
  have h := hasDerivAt_mul_dpp (hasDerivAt_mul_dpp (hasDerivAt_mul_dpp
    (hasDerivAt_const (0 : ℝ) θ.E) (hasDerivAt_line_dpp (wV_dpp θ ℓ i) (wV_dpp η ℓ i)))
    (hasDerivAt_line_dpp (wO_dpp θ ℓ i) (wO_dpp η ℓ i))) (hasDerivAt_const (0 : ℝ) θ.D)
  exact h.congr_deriv (by simp only [zero_smul, add_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, Matrix.add_mul])

/-- Helper (as `score_entry_obp` of `OneBlock/AttentionPos.lean`): an entry of the scores with a
kernel `M`: `c (x E Q)_t M ((x E K)_s)^⊤ = x_t (c E Q M K^⊤ E^⊤) x_s^⊤`. -/
private theorem score_entry_dpp {m n p q : Type*} [Fintype n] [Fintype p] [Fintype q] (c : ℝ)
    (x : Matrix m n ℝ) (E : Matrix n p ℝ) (Q Kk : Matrix p q ℝ) (M : Matrix q q ℝ) (t s : m) :
    c * ((x * E * Q) t ⬝ᵥ (M *ᵥ (x * E * Kk) s))
      = x t ⬝ᵥ ((c • (E * Q * M * Kkᵀ * Eᵀ)) *ᵥ x s) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have e1 : E * Q * M * Kkᵀ * Eᵀ = (E * Q * M) * (E * Kk)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc (E * Q * M)]
  have hl : (x * E * Q) t = x t ᵥ* (E * Q) := by
    rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_vecMul]
  have hr : (x * E * Kk) s = (E * Kk)ᵀ *ᵥ x s := by
    rw [Matrix.mulVec_transpose, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul,
      Matrix.vecMul_vecMul]
  rw [hl, hr, e1]
  simp only [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_assoc]

omit [DecidableEq d] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper ("let the heads of all attention blocks form one attention block"): the heads of all
blocks, with the scores `x_t B_{ℓ,i}(K ℓ t s) x_s^⊤ + b ℓ i t s`, give the sum of the blocks,
`∑_ℓ f_ℓ(x E W_read^ℓ) W_write^ℓ D`, for `Arch.attentionPos` at `θ.toPos K b`. -/
private theorem sum_heads_eq_dpp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (x : Matrix T dIn ℝ) :
    attnFamilyPos sees (fun (p : Σ ℓ, H ℓ) t' s' => headScoreK θ p.1 p.2 (K p.1 t' s'))
        (fun p t' s' => b p.1 p.2 t' s') (fun p => headValue θ p.1 p.2) x
      = ∑ ℓ, (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ (x * θ.E * θ.read ℓ)
          * θ.write ℓ * θ.D := by
  unfold attnFamilyPos
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  -- block `ℓ` is the block with the kernel `K ℓ` and the bias `b ℓ` on the hidden state `x E`
  rw [f_attentionPos_mul]
  unfold attentionPosBlock
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- head `i`: the scores are `x_t B_i(K ℓ t s) x_s^⊤ + b ℓ i t s`
  have hP : posScores (Real.sqrt (Fintype.card (dh ℓ)))⁻¹ (K ℓ) (b ℓ i)
      (x * θ.E * wQ_dpp θ ℓ i) (x * θ.E * wK_dpp θ ℓ i)
        = Matrix.of fun t s => x t ⬝ᵥ (headScoreK θ ℓ i (K ℓ t s) *ᵥ x s) + b ℓ i t s := by
    ext t s
    simp only [posScores, Matrix.of_apply, headScoreK]
    rw [score_entry_dpp]
  rw [hP]
  simp only [headValue, Matrix.mul_assoc]

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `hasDerivAt_block_dpa`): the term of block `ℓ` along the moved reads and writes,
`τ ↦ f_ℓ(x E (W_read + τ η_read)) (W_write + τ η_write) D`, has at `τ = 0` the derivative
`(D f_ℓ(x E W_read)(x E η_read) W_write + f_ℓ(x E W_read) η_write) D` (chain rule). -/
private theorem hasDerivAt_block_dpp
    (θ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (x : Matrix T dIn ℝ) (ℓ : Fin L) :
    HasDerivAt (fun τ => (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ
        (x * θ.E * (moveRW_dpp θ η τ).read ℓ) * (moveRW_dpp θ η τ).write ℓ * θ.D)
      ((fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ)
          (x * θ.E * θ.read ℓ) (x * θ.E * η.read ℓ) * θ.write ℓ
        + (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ (x * θ.E * θ.read ℓ)
          * η.write ℓ) * θ.D) 0 := by
  -- the line `τ ↦ x E (W_read + τ η_read)` has the derivative `x E η_read`
  have hl : HasDerivAt (fun τ : ℝ => x * θ.E * (θ.read ℓ + τ • η.read ℓ))
      (x * θ.E * η.read ℓ) 0 :=
    (hasDerivAt_mul_dpp (hasDerivAt_const (0 : ℝ) (x * θ.E))
      (hasDerivAt_line_dpp (θ.read ℓ) (η.read ℓ))).congr_deriv
      (by simp only [Matrix.zero_mul, zero_add])
  -- the chain rule through `f_ℓ`
  -- (stated with its type: the point has the read type of `Arch.attention`)
  have hf0 := differentiable_f_attentionPos (d := d) sees id H dh K b ℓ
  have hf1 : DifferentiableAt ℝ ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ)
      (x * θ.E * θ.read ℓ) := hf0 _
  have hf := hf1.hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul, add_zero])
  have hc' : HasDerivAt (fun τ : ℝ => (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ
      (x * θ.E * (θ.read ℓ + τ • η.read ℓ)))
      (fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ)
        (x * θ.E * θ.read ℓ) (x * θ.E * η.read ℓ)) 0 := hc
  -- the product rule with the write and with `D`
  have h := hasDerivAt_mul_dpp (hasDerivAt_mul_dpp hc'
    (hasDerivAt_line_dpp (θ.write ℓ) (η.write ℓ))) (hasDerivAt_const (0 : ℝ) θ.D)
  exact h.congr_deriv (by simp only [zero_smul, add_zero, Matrix.mul_zero])

/-! ### Helpers: linear algebra -/

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `cancel_left_of_rank_dpa`): a matrix whose rank is its number of columns cancels
on the left, via a left inverse. -/
private theorem cancel_left_of_rank_dpp {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ}
    (h : M * X = M * Y) : X = Y := by
  obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hM)
  have := congrArg (B * ·) h
  simpa only [← Matrix.mul_assoc, hB, Matrix.one_mul] using this

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `cancel_score_obq` of `OneBlock/AttentionPosStepOne.lean`, with `X = 0`): if
`E η_Q M W_K^⊤ E^⊤ + E W_Q M η_K^⊤ E^⊤ = 0` and `E` has a left inverse, then
`η_Q M W_K^⊤ + W_Q M η_K^⊤ = 0`. -/
private theorem cancel_score_dpp {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (E : Matrix m n ℝ) (E' : Matrix n m ℝ) (hE : E' * E = 1)
    (Q K ηQ ηK : Matrix n k ℝ) (M : Matrix k k ℝ)
    (hB : E * ηQ * M * Kᵀ * Eᵀ + E * Q * M * ηKᵀ * Eᵀ = 0) :
    ηQ * M * Kᵀ + Q * M * ηKᵀ = 0 := by
  have hEt : Eᵀ * E'ᵀ = 1 := by rw [← Matrix.transpose_mul, hE, Matrix.transpose_one]
  calc ηQ * M * Kᵀ + Q * M * ηKᵀ
      = E' * E * (ηQ * M * Kᵀ + Q * M * ηKᵀ) * (Eᵀ * E'ᵀ) := by
        rw [hE, hEt, Matrix.one_mul, Matrix.mul_one]
    _ = E' * (E * ηQ * M * Kᵀ * Eᵀ + E * Q * M * ηKᵀ * Eᵀ) * E'ᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hB, Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `head_QK_obq` of `OneBlock/AttentionPosStepOne.lean`, with `X = 0`): if the
derivatives `(E η_Q M W_K^⊤ E^⊤ + E W_Q M η_K^⊤ E^⊤) / √d_h` vanish for `M = R` and for
`M = R²`, `R` invertible, then `η_Q = W_Q Γ` and `η_K = −W_K Γ^⊤` for a square matrix `Γ` with
`Γ R = R Γ`. -/
private theorem head_QK_dpp {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (E : Matrix m n ℝ) (hE : E.rank = Fintype.card n) (Q K ηQ ηK : Matrix n k ℝ)
    (hQ : Q.rank = Fintype.card k) (hK : K.rank = Fintype.card k) (R : Matrix k k ℝ)
    (hR : IsUnit R.det)
    (hB1 : (Real.sqrt (Fintype.card k))⁻¹ • (E * ηQ * R * Kᵀ * Eᵀ + E * Q * R * ηKᵀ * Eᵀ) = 0)
    (hB2 : (Real.sqrt (Fintype.card k))⁻¹
      • (E * ηQ * (R * R) * Kᵀ * Eᵀ + E * Q * (R * R) * ηKᵀ * Eᵀ) = 0) :
    ∃ Γ : Matrix k k ℝ, Γ * R = R * Γ ∧ ηQ = Q * Γ ∧ ηK = -(K * Γᵀ) := by
  -- `d_h = 0`: the matrices of the head are empty
  by_cases h0 : Fintype.card k = 0
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp h0
    exact ⟨0, Matrix.ext fun a _ => isEmptyElim a, Matrix.ext fun _ c => isEmptyElim c,
      Matrix.ext fun _ c => isEmptyElim c⟩
  -- otherwise `1 / √d_h ≠ 0`
  have hc : (Real.sqrt (Fintype.card k))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)))
  -- one-sided inverses from the ranks, and the inverse of `R`
  obtain ⟨E', hE'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hE)
  obtain ⟨Q', hQ'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hQ)
  obtain ⟨K', hK'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hK)
  have hRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR
  have hRi' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR
  -- cancelling `E` and `E^⊤`: `η_Q R^m W_K^⊤ + W_Q R^m η_K^⊤ = 0` for `m = 1, 2`
  have hM1 := cancel_score_dpp E E' hE' Q K ηQ ηK R ((smul_eq_zero.mp hB1).resolve_left hc)
  have hM2 := cancel_score_dpp E E' hE' Q K ηQ ηK (R * R)
    ((smul_eq_zero.mp hB2).resolve_left hc)
  have hKt : Kᵀ * K'ᵀ = 1 := by rw [← Matrix.transpose_mul, hK', Matrix.transpose_one]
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
  have hc' : Γ * R = R * Γ := by
    calc Γ * R = Γ * (R * R) * R⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hRi,
          Matrix.mul_one]
      _ = R * Γ * R * R⁻¹ := by rw [sub_eq_zero.mp h5]
      _ = R * Γ := by rw [Matrix.mul_assoc, hRi, Matrix.mul_one]
  -- then `η_K^⊤ = R^{-1} R η_K^⊤ = −R^{-1} R Γ W_K^⊤ = −Γ W_K^⊤`
  have hZ2t : ηKᵀ = -(Γ * Kᵀ) := by
    calc ηKᵀ = R⁻¹ * (R * ηKᵀ) := by rw [← Matrix.mul_assoc, hRi', Matrix.one_mul]
      _ = -(Γ * Kᵀ) := by
          rw [h3, hc', Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRi',
            Matrix.one_mul]
  refine ⟨Γ, hc', hZ1, ?_⟩
  rw [← Matrix.transpose_transpose ηK, hZ2t, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose]

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `head_VO_dpa`): if `E η_V W_O D + E W_V η_O D = 0`, then `η_V = W_V Γ'` and
`η_O = −Γ' W_O` for a square matrix `Γ'`. -/
private theorem head_VO_dpp {m n k p : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype p]
    [DecidableEq n] [DecidableEq k] (E : Matrix m n ℝ) (hE : E.rank = Fintype.card n)
    (D : Matrix n p ℝ) (hD : D.rank = Fintype.card n) (V ηV : Matrix n k ℝ)
    (O ηO : Matrix k n ℝ) (hV : V.rank = Fintype.card k) (hO : O.rank = Fintype.card k)
    (hC : E * ηV * O * D + E * V * ηO * D = 0) :
    ∃ Γ : Matrix k k ℝ, ηV = V * Γ ∧ ηO = -(Γ * O) := by
  -- one-sided inverses from the ranks
  obtain ⟨E', hE'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hE)
  obtain ⟨D', hD'⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hD)
  obtain ⟨V', hV'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hV)
  obtain ⟨O', hO'⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hO)
  -- cancelling `E` on the left and `D` on the right: `η_V W_O + W_V η_O = 0`
  have hM : ηV * O + V * ηO = 0 := by
    calc ηV * O + V * ηO = E' * E * (ηV * O + V * ηO) * (D * D') := by
          rw [hE', hD', Matrix.one_mul, Matrix.mul_one]
      _ = E' * (E * ηV * O * D + E * V * ηO * D) * D' := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hC, Matrix.mul_zero, Matrix.zero_mul]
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

/-- **The flat directions of the limit `J_0`, attention blocks with a position kernel:** let
token `t` see itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and
`K ℓ t s₂ = R ℓ * R ℓ` in every block, `R ℓ` invertible. Under the conditions above, a direction
`η` with `J_0 η = 0` at every input has `η_E = E X`, `η_D = −X D`, and in every block the reads
and the writes of `headDirQK θ Γ + headDirVO θ Γ'`, where every `Γ ℓ i` commutes with `R ℓ`. -/
theorem smallWritesLimit_eq_zero_attentionPos [DecidableEq T] (t s₁ s₂ : T) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : SmallWritesGenericAttentionPos θ R)
    (η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : ∀ x, smallWritesLimit (Arch.attentionPos sees id H dh K b) (θ.toPos K b)
      (η.toPos K b) x = 0) :
    ∃ (X : Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      (∀ ℓ i, Γ ℓ i * R ℓ = R ℓ * Γ ℓ i) ∧ η.E = θ.E * X ∧ η.D = -(X * θ.D)
        ∧ (∀ ℓ, η.read ℓ = (headDirQK θ Γ + headDirVO θ Γ').read ℓ)
        ∧ (∀ ℓ, η.write ℓ = (headDirQK θ Γ + headDirVO θ Γ').write ℓ) := by
  -- the heads `p = (ℓ, i)` of all blocks form one family; along `τ η` the curves are
  -- `M(τ) = E D + τ ψ_M` with `ψ_M = η_E D + E η_D`, the matrices `B_p(t', s')(τ)` of the heads
  -- with the kernel `K ℓ t' s'` and the bias `b ℓ i t' s'`, and the `C_p(τ)`, with the reads and
  -- the writes moved by `τ η` (`E` and `D` do not move inside the blocks). The output
  -- `x M(τ) + ∑_p P_p(x) x C_p(τ)` is `x M(τ) + ∑_ℓ f_ℓ(x E W_read^ℓ(τ)) W_write^ℓ(τ) D`, whose
  -- derivative at `τ = 0` is `(J_0 η)(x) = 0`
  have hflat : ∀ x : Matrix T dIn ℝ, HasDerivAt (fun τ : ℝ =>
      x * (θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
        + attnFamilyPos sees
          (fun (p : Σ ℓ, H ℓ) t' s' => headScoreK (moveRW_dpp θ η τ) p.1 p.2 (K p.1 t' s'))
          (fun p t' s' => b p.1 p.2 t' s') (fun p => headValue (moveRW_dpp θ η τ) p.1 p.2) x)
      0 0 := by
    intro x
    simp only [sum_heads_eq_dpp]
    have hd := (hasDerivAt_mul_dpp (hasDerivAt_const (0 : ℝ) x)
      (hasDerivAt_line_dpp (θ.E * θ.D) (η.E * θ.D + θ.E * η.D))).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ => hasDerivAt_block_dpp K b θ η x ℓ)
    refine hd.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add]
    exact hη x
  -- the derivatives of the curves at `0`
  have hM := hasDerivAt_line_dpp (θ.E * θ.D) (η.E * θ.D + θ.E * η.D)
  have hC : ∀ p : (Σ ℓ, H ℓ), HasDerivAt (fun τ => headValue (moveRW_dpp θ η τ) p.1 p.2)
      (θ.E * wV_dpp η p.1 p.2 * wO_dpp θ p.1 p.2 * θ.D
        + θ.E * wV_dpp θ p.1 p.2 * wO_dpp η p.1 p.2 * θ.D) 0 :=
    fun p => hasDerivAt_headValue_dpp θ η p.1 p.2
  have hB1 : ∀ p : (Σ ℓ, H ℓ), HasDerivAt
      (fun τ => headScoreK (moveRW_dpp θ η τ) p.1 p.2 (K p.1 t s₁))
      ((Real.sqrt (Fintype.card (dh p.1)))⁻¹
        • (θ.E * wQ_dpp η p.1 p.2 * R p.1 * (wK_dpp θ p.1 p.2)ᵀ * θ.Eᵀ
          + θ.E * wQ_dpp θ p.1 p.2 * R p.1 * (wK_dpp η p.1 p.2)ᵀ * θ.Eᵀ)) 0 := fun p => by
    rw [hK1]
    exact hasDerivAt_headScoreK_dpp θ η p.1 p.2 _
  have hB2 : ∀ p : (Σ ℓ, H ℓ), HasDerivAt
      (fun τ => headScoreK (moveRW_dpp θ η τ) p.1 p.2 (K p.1 t s₂))
      ((Real.sqrt (Fintype.card (dh p.1)))⁻¹
        • (θ.E * wQ_dpp η p.1 p.2 * (R p.1 * R p.1) * (wK_dpp θ p.1 p.2)ᵀ * θ.Eᵀ
          + θ.E * wQ_dpp θ p.1 p.2 * (R p.1 * R p.1) * (wK_dpp η p.1 p.2)ᵀ * θ.Eᵀ)) 0 :=
    fun p => by
      rw [hK2]
      exact hasDerivAt_headScoreK_dpp θ η p.1 p.2 _
  have hBtt : ∀ p : (Σ ℓ, H ℓ), DifferentiableAt ℝ
      (fun τ => headScoreK (moveRW_dpp θ η τ) p.1 p.2 (K p.1 t t)) 0 :=
    fun p => (hasDerivAt_headScoreK_dpp θ η p.1 p.2 _).differentiableAt
  -- at `τ = 0` the curves pass through the matrices of `θ`, with the kernels `R` and `R²`
  have hv1 : ∃ v : dIn → ℝ,
      (∀ p : (Σ ℓ, H ℓ), headScoreK (moveRW_dpp θ η 0) p.1 p.2 (K p.1 t s₁) *ᵥ v ≠ 0)
      ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ,
          headScoreK (moveRW_dpp θ η 0) p.1 p.2 (K p.1 t s₁) *ᵥ v
            ≠ r • (headScoreK (moveRW_dpp θ η 0) q.1 q.2 (K q.1 t s₁) *ᵥ v))
      ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValue (moveRW_dpp θ η 0) p.1 p.2 ≠ 0) := by
    rw [moveRW_dpp_zero]
    simp only [hK1]
    exact hθ.exists_v₁
  have hv2 : ∃ v : dIn → ℝ,
      (∀ p : (Σ ℓ, H ℓ), headScoreK (moveRW_dpp θ η 0) p.1 p.2 (K p.1 t s₂) *ᵥ v ≠ 0)
      ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ,
          headScoreK (moveRW_dpp θ η 0) p.1 p.2 (K p.1 t s₂) *ᵥ v
            ≠ r • (headScoreK (moveRW_dpp θ η 0) q.1 q.2 (K q.1 t s₂) *ᵥ v))
      ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValue (moveRW_dpp θ η 0) p.1 p.2 ≠ 0) := by
    rw [moveRW_dpp_zero]
    simp only [hK2]
    exact hθ.exists_v₂
  -- Step 2 (b) at the pairs `(t, s₁)` and `(t, s₂)`: `D B_p(R) = D B_p(R²) = 0`, `D C_p = 0`
  have hs1 := attnFamilyPos_rigid_score t s₁ h1 htt ht1
    (fun τ : ℝ => θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
    (fun (p : Σ ℓ, H ℓ) t' s' τ => headScoreK (moveRW_dpp θ η τ) p.1 p.2 (K p.1 t' s'))
    (fun p t' s' => b p.1 p.2 t' s') (fun p τ => headValue (moveRW_dpp θ η τ) p.1 p.2) _ _
    hM.differentiableAt hB1 hBtt hC hv1 hflat
  have hs2 := attnFamilyPos_rigid_score t s₂ h2 htt ht2
    (fun τ : ℝ => θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
    (fun (p : Σ ℓ, H ℓ) t' s' τ => headScoreK (moveRW_dpp θ η τ) p.1 p.2 (K p.1 t' s'))
    (fun p t' s' => b p.1 p.2 t' s') (fun p τ => headValue (moveRW_dpp θ η τ) p.1 p.2) _ _
    hM.differentiableAt hB2 hBtt hC hv2 hflat
  -- Step 2 (a), token `t` sees itself: `ψ_M + ∑_p D C_p = 0`, so `ψ_M = η_E D + E η_D = 0`
  have hsum := attnFamilyPos_rigid_sum t ⟨t, htt⟩
    (fun τ : ℝ => θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
    (fun (p : Σ ℓ, H ℓ) t' s' τ => headScoreK (moveRW_dpp θ η τ) p.1 p.2 (K p.1 t' s'))
    (fun p t' s' => b p.1 p.2 t' s') (fun p τ => headValue (moveRW_dpp θ η τ) p.1 p.2) _ _
    hM hC hflat
  have hM0 : η.E * θ.D + θ.E * η.D = 0 := by
    rw [Finset.sum_eq_zero (fun p _ => (hs1 p).2), add_zero] at hsum
    exact hsum
  -- `η_E D + E η_D = 0`: with a right inverse `D'` of `D`, `X = -(η_D D')`
  obtain ⟨D', hD'⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hθ.rank_D)
  have hE1 : η.E + θ.E * (η.D * D') = 0 := by
    have h := congrArg (· * D') hM0
    simpa only [Matrix.add_mul, Matrix.mul_assoc, hD', Matrix.mul_one, Matrix.zero_mul] using h
  have hE : η.E = θ.E * -(η.D * D') := by
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left hE1
  -- then `E η_D = -η_E D = E (-(X D))`
  have hD : θ.E * η.D = θ.E * -(-(η.D * D') * θ.D) := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← hE]
    exact eq_neg_of_add_eq_zero_right hM0
  -- every head: `η_Q = W_Q Γ`, `η_K = −W_K Γ^⊤` with `Γ R = R Γ`, `η_V = W_V Γ'`,
  -- `η_O = −Γ' W_O`
  choose Γ hΓR hΓQ hΓK using fun ℓ (i : H ℓ) => head_QK_dpp θ.E hθ.rank_E (wQ_dpp θ ℓ i)
    (wK_dpp θ ℓ i) (wQ_dpp η ℓ i) (wK_dpp η ℓ i) (hθ.rank_Q ℓ i) (hθ.rank_K ℓ i) (R ℓ) (hR ℓ)
    (hs1 ⟨ℓ, i⟩).1 (hs2 ⟨ℓ, i⟩).1
  choose Γ' hΓV hΓO using fun ℓ (i : H ℓ) => head_VO_dpp θ.E hθ.rank_E θ.D hθ.rank_D
    (wV_dpp θ ℓ i) (wV_dpp η ℓ i) (wO_dpp θ ℓ i) (wO_dpp η ℓ i) (hθ.rank_V ℓ i)
    (hθ.rank_O ℓ i) (hs1 ⟨ℓ, i⟩).2
  refine ⟨-(η.D * D'), Γ, Γ', hΓR, hE, cancel_left_of_rank_dpp θ.E hθ.rank_E hD, fun ℓ => ?_,
    fun ℓ => ?_⟩
  -- assemble the reads entry by entry: query, key and value columns of head `i`
  · ext a ⟨i, k | k | k⟩
    · change η.read ℓ a (i, Sum.inl k) = (wQ_dpp θ ℓ i * Γ ℓ i) a k + 0
      rw [add_zero]
      exact congrFun (congrFun (hΓQ ℓ i) a) k
    · change η.read ℓ a (i, Sum.inr (Sum.inl k)) = -((wK_dpp θ ℓ i * (Γ ℓ i)ᵀ) a k) + 0
      rw [add_zero]
      exact congrFun (congrFun (hΓK ℓ i) a) k
    · change η.read ℓ a (i, Sum.inr (Sum.inr k)) = 0 + (wV_dpp θ ℓ i * Γ' ℓ i) a k
      rw [zero_add]
      exact congrFun (congrFun (hΓV ℓ i) a) k
  -- the writes: the output rows of head `i`
  · ext ⟨i, k⟩ b'
    change η.write ℓ (i, k) b' = 0 + -((Γ' ℓ i * wO_dpp θ ℓ i) k b')
    rw [zero_add]
    exact congrFun (congrFun (hΓO ℓ i) k) b'

/-! ### Helpers: the space of the flat directions of `J_0` -/

omit [Fintype T] [DecidableEq d] [Fintype dIn] in
/-- Helper (as `flatEDLin_dpa` of `Residual/DepthAttention.lean`): the directions
`X ↦ (E X, 0, 0, −X D)` of one change of basis at all hidden states, as a linear map. -/
private def flatEDLin_dpp {A : Arch T d L} (θ : Params A dIn dOut) :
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

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `headDirQKLin_dpa`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_dpp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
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

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `headDirVOLin_dpa`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_dpp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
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
      ext p b'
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
      ext p b'
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `commIncl_ubp` of `Dimension/UpperBoundAttentionPos.lean`): the inclusion of the
families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into all families of `d_h × d_h`
matrices. -/
private def commIncl_dpp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `finrank_heads_ubp`): the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form a
space of dimension `∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_dpp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the flat directions of `J_0` with a position kernel,
`(X, Γ, Γ') ↦ (E X, 0, 0, −X D) + headDirQK θ Γ + headDirVO θ Γ'` read as parameters of
`Arch.attentionPos`, for `Γ ℓ i ∈ C(R ℓ)`. -/
private noncomputable def flatLin_dpp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (Matrix d d ℝ × ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)))
      →ₗ[ℝ] Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut :=
  (Params.posEquiv K b).toLinearMap ∘ₗ
    ((flatEDLin_dpp θ).coprod
      (((headDirQKLin_dpp θ) ∘ₗ commIncl_dpp R).coprod (headDirVOLin_dpp θ)))

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the value of `flatLin_dpp`. -/
private theorem flatLin_apply_dpp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (X : Matrix d d ℝ) (Γ : ∀ ℓ, H ℓ → commutant (R ℓ))
    (Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    flatLin_dpp K b θ R (X, Γ, Γ')
      = (flatEDLin_dpp θ X + (headDirQK θ (fun ℓ i => (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
          + headDirVO θ Γ')).toPos K b :=
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: small writes commute with reading the parameters with the kernel:
`(θ.toPos K b)_τ = (θ_τ).toPos K b`. -/
private theorem smallWrites_toPos_dpp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (τ : ℝ) :
    (θ.toPos K b).smallWrites τ = (θ.smallWrites τ).toPos K b := by
  -- both sides have the embedding, the reads and the readout of `θ` and the writes `τ W_write`
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.smallWrites, Params.toPos_E, Params.toPos_read, Params.toPos_write,
      Params.toPos_D]

/-- **Small writes, attention blocks with a position kernel, under the conditions of the
proof:** if moreover every matrix that commutes with `R ℓ` commutes with `K ℓ t' s'` whenever
`t'` sees `s'`, then for all small `τ ≠ 0` the residual network has
`fd(θ_τ) = P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem eventually_funDim_smallWrites_attentionPos [DecidableEq T] (t s₁ s₂ : T) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : SmallWritesGenericAttentionPos θ R) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPos sees id H dh K b) 1 ((θ.toPos K b).smallWrites τ)
          + (Fintype.card d ^ 2
            + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ
            (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- the flat directions of `J_0` lie in the range `V` of the linear map
  -- `(X, Γ, Γ') ↦ (E X, 0, 0, −X D) + headDirQK θ Γ + headDirVO θ Γ'`, `Γ ℓ i ∈ C(R ℓ)`, read
  -- with the kernel (the first theorem, for `η := η'.ofPos`, whose `toPos` is `η'`)
  have hV : ∀ η' : Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut,
      (∀ x, smallWritesLimit (Arch.attentionPos sees id H dh K b) (θ.toPos K b) η' x = 0) →
      η' ∈ LinearMap.range (flatLin_dpp K b θ R) := by
    intro η' hη'
    have hη : ∀ x, smallWritesLimit (Arch.attentionPos sees id H dh K b) (θ.toPos K b)
        ((Params.ofPos (K := K) (b := b) η').toPos K b) x = 0 := by
      rw [Params.toPos_ofPos]
      exact hη'
    obtain ⟨X, Γ, Γ', hΓR, hE, hD, hr, hw⟩ := smallWritesLimit_eq_zero_attentionPos K b t s₁ s₂
      h1 h2 htt ht1 ht2 R hR hK1 hK2 θ hθ _ hη
    refine ⟨(X, fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ'), ?_⟩
    -- the direction is `η'.ofPos` on the parameters of `Arch.attention`
    have heq : flatEDLin_dpp θ X + (headDirQK θ Γ + headDirVO θ Γ')
        = Params.ofPos (K := K) (b := b) η' := by
      apply Params.ext'
      · show θ.E * X + ((0 : Matrix dIn d ℝ) + 0) = (Params.ofPos (K := K) (b := b) η').E
        rw [add_zero, add_zero, hE]
      · intro ℓ
        show 0 + (headDirQK θ Γ + headDirVO θ Γ').read ℓ
          = (Params.ofPos (K := K) (b := b) η').read ℓ
        rw [zero_add, hr ℓ]
      · intro ℓ
        show 0 + (headDirQK θ Γ + headDirVO θ Γ').write ℓ
          = (Params.ofPos (K := K) (b := b) η').write ℓ
        rw [zero_add, hw ℓ]
      · show -(X * θ.D) + ((0 : Matrix d dOut ℝ) + 0) = (Params.ofPos (K := K) (b := b) η').D
        rw [add_zero, add_zero, hD]
    rw [flatLin_apply_dpp]
    exact (congrArg (Params.toPos K b) heq).trans (Params.toPos_ofPos η')
  -- `dim V ≤ d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, the dimension of the domain of the map
  have hdim : Module.finrank ℝ (LinearMap.range (flatLin_dpp K b θ R))
      ≤ Fintype.card d ^ 2 + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
    have h := LinearMap.finrank_range_le (flatLin_dpp K b θ R)
    rwa [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, ← sq,
      finrank_heads_dpp] at h
  -- `≥`: "The rank" of the proof of Lemma A.27 at `θ.toPos K b`; `≤`: the upper bound for
  -- residual networks at `θ_τ`, as `θ ↦ θ_τ` changes neither `E` nor the reads
  filter_upwards [eventually_funDim_smallWrites_ge
    (Arch.attentionPos (T := T) (d := d) sees id H dh K b) (θ.toPos K b) rfl
    (fun ℓ => analyticOnNhd_f_attentionPos (T := T) (d := d) sees id H dh K b ℓ) _ hV]
    with τ hτ
  have hle := funDim_add_le_residual_attentionPos K b R hcomm (θ.smallWrites τ) hθ.rank_E
    hθ.rank_Q hθ.rank_V
  rw [← smallWrites_toPos_dpp] at hle
  omega

end Skips
