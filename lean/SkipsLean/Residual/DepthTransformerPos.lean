import SkipsLean.Residual.DepthAttentionPosDim
import SkipsLean.Residual.DepthTransformer
import SkipsLean.Dimension.UpperBoundTransformerPos
import SkipsLean.Symmetry.RotaryCommutant

/-!
# Residual networks of attention blocks with a position kernel and MLP blocks, any depth

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2: "In Lemma A.27 and in Theorem 4.7, let the attention blocks have
rotary embeddings, on sequences of at least three tokens, without biases, in any order with the
MLP blocks allowed there. Then both statements hold with `s` counting `d_h² + c_R` for every
head". Its proof (Section 6 of the note): the proof of Lemma A.27 of the skips paper, where the
inputs with equal tokens give every token the output `x C_i` of head `i` "whatever its scores
are", so that Lemma B.3 applies to the hidden units as there; the terms of the units then vanish
at every input, and Step 2 of the note applies to the heads of all blocks.

Here, without normalization, for `Arch.attentionPosMlp sees σ id H dh hid K b`
(`Network/TransformerPos.lean`): `L` blocks, block `ℓ` with the heads `H ℓ` of width `dh ℓ` and
the hidden units `hid ℓ` (an attention block if `hid ℓ` is empty, an MLP block if `H ℓ` is
empty; for a block without heads `dh ℓ` is any nonempty type), a matrix `R ℓ` for every block,
and a token `t` that sees itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and
`K ℓ t s₂ = R ℓ * R ℓ`. Stated for every activation that satisfies the conclusion of Lemma B.3
with `s = 0` (`UnitsRigid`) for the hidden units of all blocks together. The conditions on `θ`
are those of the two kinds of block, on the two parts of the parameters:
`SmallWritesGenericAttentionPos θ.sumFst.ofPos R` and `SmallWritesGeneric θ.sumSnd`.

* `smallWritesLimit_eq_zero_attentionPosMlp`: the flat directions of `J_0`;
* `eventually_funDim_smallWrites_attentionPosMlp`:
  `fd(θ_τ) = P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)` for all small `τ ≠ 0`;
* `ae_smallWritesGeneric_attentionPosMlp`: the conditions at generic parameters;
* `ae_funDim_attentionPosMlp_residual`: the value at almost every parameter, and
  `…_ge_add`: the gain of at least `L d²` for blocks of total width `H d_h + d_hidden ≥ d`;
* the named kinds: with tanh blocks, with GELU blocks, and rotary embeddings with the standard
  angles together with GELU blocks.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ σ' : ℝ → ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: derivatives of matrix curves at `0` -/

/-- Helper (as `hasDerivAt_line_dtm` of `Residual/DepthTransformer.lean`): a line `τ ↦ M + τ N`
of matrices has the derivative `N`. -/
private theorem hasDerivAt_line_dtp {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    HasDerivAt (fun τ : ℝ => M + τ • N) N 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  rw [one_smul] at h
  exact h

/-- Helper (as `hasDerivAt_mul_dtm`): the product rule for two matrix curves, entry by entry. -/
private theorem hasDerivAt_mul_dtp {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) j).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper (as `hasDerivAt_vecMul_fpos` of `OneBlock/AttentionPosFamily.lean`): `τ ↦ v N(τ)` has
the derivative `v N'`. -/
private theorem hasDerivAt_vecMul_dtp {m n : Type*} [Fintype m] [Fintype n] (v : m → ℝ)
    {N : ℝ → Matrix m n ℝ} {N' : Matrix m n ℝ} (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun τ => v ᵥ* N τ) (v ᵥ* N') 0 :=
  hasDerivAt_pi.2 fun c => HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hN a) c).const_mul (v a)

/-! ### Helpers: `J_0` as the derivative of a curve, for any blocks -/

omit [DecidableEq d] in
/-- Helper (as `hasDerivAt_block_dtm`, for any differentiable block): the term of block `ℓ`
along the moved reads and writes, `τ ↦ f_ℓ(x E (W_read + τ η_read)) (W_write + τ η_write) D`, has
at `τ = 0` the derivative `(D f_ℓ(x E W_read)(x E η_read) W_write + f_ℓ(x E W_read) η_write) D`
(chain rule). -/
private theorem hasDerivAt_block_dtp {A : Arch T d L} {ℓ : Fin L}
    (hf : Differentiable ℝ (A.f ℓ)) (θ η : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    HasDerivAt (fun τ : ℝ => A.f ℓ (x * θ.E * (θ.read ℓ + τ • η.read ℓ))
        * (θ.write ℓ + τ • η.write ℓ) * θ.D)
      ((fderiv ℝ (A.f ℓ) (x * θ.E * θ.read ℓ) (x * θ.E * η.read ℓ) * θ.write ℓ
        + A.f ℓ (x * θ.E * θ.read ℓ) * η.write ℓ) * θ.D) 0 := by
  -- the line `τ ↦ x E (W_read + τ η_read)` has the derivative `x E η_read`
  have hl : HasDerivAt (fun τ : ℝ => x * θ.E * (θ.read ℓ + τ • η.read ℓ))
      (x * θ.E * η.read ℓ) 0 :=
    (hasDerivAt_mul_dtp (hasDerivAt_const (0 : ℝ) (x * θ.E))
      (hasDerivAt_line_dtp (θ.read ℓ) (η.read ℓ))).congr_deriv
      (by simp only [Matrix.zero_mul, zero_add])
  -- the chain rule through `f_ℓ`
  have hc := (hf (x * θ.E * θ.read ℓ)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by rw [zero_smul, add_zero])
  have hc' : HasDerivAt (fun τ : ℝ => A.f ℓ (x * θ.E * (θ.read ℓ + τ • η.read ℓ)))
      (fderiv ℝ (A.f ℓ) (x * θ.E * θ.read ℓ) (x * θ.E * η.read ℓ)) 0 := hc
  -- the product rule with the write and with `D`
  have h := hasDerivAt_mul_dtp (hasDerivAt_mul_dtp hc'
    (hasDerivAt_line_dtp (θ.write ℓ) (η.write ℓ))) (hasDerivAt_const (0 : ℝ) θ.D)
  exact h.congr_deriv (by simp only [zero_smul, add_zero, Matrix.mul_zero])

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the curve whose derivative at `τ = 0` is `(J_0 η)(x)`: `x (E D + τ ψ_M)` with
`ψ_M = η_E D + E η_D`, plus the blocks with the reads and the writes moved by `τ η` (`E` and `D`
do not move inside the blocks). -/
private noncomputable def curve_dtp (A : Arch T d L) (θ η : Params A dIn dOut)
    (x : Matrix T dIn ℝ) (τ : ℝ) : Matrix T dOut ℝ :=
  x * (θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
    + ∑ ℓ, A.f ℓ (x * θ.E * (θ.read ℓ + τ • η.read ℓ)) * (θ.write ℓ + τ • η.write ℓ) * θ.D

omit [DecidableEq d] in
/-- Helper: `(J_0 η)(x)` is the derivative of `curve_dtp` at `τ = 0`, for differentiable
blocks. -/
private theorem hasDerivAt_curve_dtp {A : Arch T d L} (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (θ η : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    HasDerivAt (curve_dtp A θ η x) (smallWritesLimit A θ η x) 0 := by
  have hd := (hasDerivAt_mul_dtp (hasDerivAt_const (0 : ℝ) x)
    (hasDerivAt_line_dtp (θ.E * θ.D) (η.E * θ.D + θ.E * η.D))).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ => hasDerivAt_block_dtp (hf ℓ) θ η x)
  refine hd.congr_deriv ?_
  rw [Matrix.zero_mul, zero_add]
  rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- Helper ("the output of a block of the sum is the output of the attention block plus the
output of the MLP block", `f_sum_mul`): the curve of a network of `A.sum B`, plus
`x (E D + τ ψ_M)`, is the sum of the curves of its two parts. -/
private theorem curve_sum_dtp {A B : Arch T d L} (θ η : Params (A.sum B) dIn dOut)
    (x : Matrix T dIn ℝ) (τ : ℝ) :
    curve_dtp (A.sum B) θ η x τ + x * (θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
      = curve_dtp A θ.sumFst η.sumFst x τ + curve_dtp B θ.sumSnd η.sumSnd x τ := by
  -- block `ℓ`: `f_ℓ(x E R) W D = f_ℓ^A(x E R_A) W_A D + f_ℓ^B(x E R_B) W_B D`
  have hl : ∀ ℓ, (A.sum B).f ℓ (x * θ.E * (θ.read ℓ + τ • η.read ℓ))
        * (θ.write ℓ + τ • η.write ℓ) * θ.D
      = A.f ℓ (x * θ.sumFst.E * (θ.sumFst.read ℓ + τ • η.sumFst.read ℓ))
          * (θ.sumFst.write ℓ + τ • η.sumFst.write ℓ) * θ.sumFst.D
        + B.f ℓ (x * θ.sumSnd.E * (θ.sumSnd.read ℓ + τ • η.sumSnd.read ℓ))
          * (θ.sumSnd.write ℓ + τ • η.sumSnd.write ℓ) * θ.sumSnd.D := by
    intro ℓ
    rw [f_sum_mul, Matrix.add_mul]
    rfl
  -- the linear terms: the two parts have the `E` and the `D` of `θ`
  have eA : x * (θ.sumFst.E * θ.sumFst.D
      + τ • (η.sumFst.E * θ.sumFst.D + θ.sumFst.E * η.sumFst.D))
      = x * (θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D)) := rfl
  have eB : x * (θ.sumSnd.E * θ.sumSnd.D
      + τ • (η.sumSnd.E * θ.sumSnd.D + θ.sumSnd.E * η.sumSnd.D))
      = x * (θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D)) := rfl
  rw [curve_dtp, curve_dtp, curve_dtp, eA, eB]
  simp only [hl, Finset.sum_add_distrib]
  abel

omit [DecidableEq d] in
/-- Helper: `(J_0 η)(x)` of a network of `A.sum B`, plus `x ψ_M`, is the sum of the
`(J_0 η)(x)` of its two parts, at `θ.sumFst`, `η.sumFst` and at `θ.sumSnd`, `η.sumSnd`. -/
private theorem smallWritesLimit_sum_dtp {A B : Arch T d L}
    (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ))
    (θ η : Params (A.sum B) dIn dOut) (x : Matrix T dIn ℝ) :
    smallWritesLimit (A.sum B) θ η x + x * (η.E * θ.D + θ.E * η.D)
      = smallWritesLimit A θ.sumFst η.sumFst x + smallWritesLimit B θ.sumSnd η.sumSnd x := by
  -- the derivatives at `τ = 0` of the two sides of `curve_sum_dtp`
  have h1 := (hasDerivAt_curve_dtp (fun ℓ => differentiable_f_sum (hA ℓ) (hB ℓ)) θ η x).add
    (hasDerivAt_mul_dtp (hasDerivAt_const (0 : ℝ) x)
      (hasDerivAt_line_dtp (θ.E * θ.D) (η.E * θ.D + θ.E * η.D)))
  have h2 := ((hasDerivAt_curve_dtp hA θ.sumFst η.sumFst x).add
    (hasDerivAt_curve_dtp hB θ.sumSnd η.sumSnd x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ => curve_sum_dtp θ η x τ)
  have h := h1.unique h2
  rw [Matrix.zero_mul, zero_add] at h
  exact h

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- Helper: if the reads and the writes of `η` vanish, `(J_0 η)(x) = x ψ_M`. -/
private theorem smallWritesLimit_of_zero_dtp {A : Arch T d L} (θ η : Params A dIn dOut)
    (hr : ∀ ℓ, η.read ℓ = 0) (hw : ∀ ℓ, η.write ℓ = 0) (x : Matrix T dIn ℝ) :
    smallWritesLimit A θ η x = x * (η.E * θ.D + θ.E * η.D) := by
  simp only [smallWritesLimit, hr, hw, Matrix.mul_zero, map_zero, Matrix.zero_mul, add_zero,
    Finset.sum_const_zero]

/-! ### Helpers: the heads with the kernel, at an input whose tokens are all equal -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `moveRW_dtm`): the parameters `θ` with the reads and the writes moved by `τ η`;
`E` and `D` stay. -/
private def moveRW_dtp {A : Arch T d L} (θ η : Params A dIn dOut) (τ : ℝ) :
    Params A dIn dOut where
  E := θ.E
  read ℓ := θ.read ℓ + τ • η.read ℓ
  write ℓ := θ.write ℓ + τ • η.write ℓ
  D := θ.D

/-- Helper: the query matrix `W_{Q,i}` of head `i` of block `ℓ`. -/
private abbrev wQ_dtp (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)

/-- Helper: the key matrix `W_{K,i}` of head `i` of block `ℓ`. -/
private abbrev wK_dtp (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k))

/-- Helper: the value matrix `W_{V,i}` of head `i` of block `ℓ`. -/
private abbrev wV_dtp (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix d (dh ℓ) ℝ :=
  (θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))

/-- Helper: the output matrix `W_{O,i}` of head `i` of block `ℓ`. -/
private abbrev wO_dtp (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (ℓ : Fin L) (i : H ℓ) : Matrix (dh ℓ) d ℝ :=
  (θ.write ℓ).submatrix (fun k : dh ℓ => (i, k)) id

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `hasDerivAt_headValue_dtm`): along the moved reads and writes, the matrix `C` of
head `i` of block `ℓ` has at `τ = 0` the derivative `E η_V W_O D + E W_V η_O D`. -/
private theorem hasDerivAt_headValue_dtp
    (θ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) :
    HasDerivAt (fun τ => headValue (moveRW_dtp θ η τ) ℓ i)
      (θ.E * wV_dtp η ℓ i * wO_dtp θ ℓ i * θ.D + θ.E * wV_dtp θ ℓ i * wO_dtp η ℓ i * θ.D) 0 := by
  -- `C(τ) = E (W_V + τ η_V) (W_O + τ η_O) D`
  have h := hasDerivAt_mul_dtp (hasDerivAt_mul_dtp (hasDerivAt_mul_dtp
    (hasDerivAt_const (0 : ℝ) θ.E) (hasDerivAt_line_dtp (wV_dtp θ ℓ i) (wV_dtp η ℓ i)))
    (hasDerivAt_line_dtp (wO_dtp θ ℓ i) (wO_dtp η ℓ i))) (hasDerivAt_const (0 : ℝ) θ.D)
  exact h.congr_deriv (by simp only [zero_smul, add_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, Matrix.add_mul])

/-- Helper (as `score_entry_dpp` of `Residual/DepthAttentionPos.lean`): an entry of the scores
with a kernel `M`: `c (x E Q)_t M ((x E K)_s)^⊤ = x_t (c E Q M K^⊤ E^⊤) x_s^⊤`. -/
private theorem score_entry_dtp {m n p q : Type*} [Fintype n] [Fintype p] [Fintype q] (c : ℝ)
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
/-- Helper (as `sum_heads_eq_dpp`, "let the heads of all attention blocks form one attention
block"): the heads of all blocks, with the scores `x_t B_{ℓ,i}(K ℓ t s) x_s^⊤ + b ℓ i t s`, give
the sum of the blocks, `∑_ℓ f_ℓ(x E W_read^ℓ) W_write^ℓ D`, for `Arch.attentionPos`. -/
private theorem sum_heads_eq_dtp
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
      (x * θ.E * wQ_dtp θ ℓ i) (x * θ.E * wK_dtp θ ℓ i)
        = Matrix.of fun t s => x t ⬝ᵥ (headScoreK θ ℓ i (K ℓ t s) *ᵥ x s) + b ℓ i t s := by
    ext t s
    simp only [posScores, Matrix.of_apply, headScoreK]
    rw [score_entry_dtp]
  rw [hP]
  simp only [headValue, Matrix.mul_assoc]

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `hasDerivAt_block_dpp`): the term of block `ℓ` of `Arch.attentionPos` along the
moved reads and writes has at `τ = 0` the derivative
`(D f_ℓ(x E W_read)(x E η_read) W_write + f_ℓ(x E W_read) η_write) D` (chain rule). -/
private theorem hasDerivAt_blockPos_dtp
    (θ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (x : Matrix T dIn ℝ) (ℓ : Fin L) :
    HasDerivAt (fun τ => (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ
        (x * θ.E * (moveRW_dtp θ η τ).read ℓ) * (moveRW_dtp θ η τ).write ℓ * θ.D)
      ((fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ)
          (x * θ.E * θ.read ℓ) (x * θ.E * η.read ℓ) * θ.write ℓ
        + (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ (x * θ.E * θ.read ℓ)
          * η.write ℓ) * θ.D) 0 := by
  -- the line `τ ↦ x E (W_read + τ η_read)` has the derivative `x E η_read`
  have hl : HasDerivAt (fun τ : ℝ => x * θ.E * (θ.read ℓ + τ • η.read ℓ))
      (x * θ.E * η.read ℓ) 0 :=
    (hasDerivAt_mul_dtp (hasDerivAt_const (0 : ℝ) (x * θ.E))
      (hasDerivAt_line_dtp (θ.read ℓ) (η.read ℓ))).congr_deriv
      (by simp only [Matrix.zero_mul, zero_add])
  -- the chain rule through `f_ℓ` (stated with its type: the point has the read type of
  -- `Arch.attention`)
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
  have h := hasDerivAt_mul_dtp (hasDerivAt_mul_dtp hc'
    (hasDerivAt_line_dtp (θ.write ℓ) (η.write ℓ))) (hasDerivAt_const (0 : ℝ) θ.D)
  exact h.congr_deriv (by simp only [zero_smul, add_zero, Matrix.mul_zero])

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper ("let the heads of all attention blocks form one attention block"): `(J_0 η)(x)` of
the network with the kernel, at `θ.toPos K b` and `η.toPos K b`, is the derivative at `τ = 0` of
`x M(τ) + ∑_p P_p(x) x C_p(τ)`, `M(τ) = E D + τ ψ_M`, along the moved reads and writes. -/
private theorem hasDerivAt_family_dtp
    (θ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (x : Matrix T dIn ℝ) :
    HasDerivAt (fun τ : ℝ => x * (θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
        + attnFamilyPos sees
          (fun (p : Σ ℓ, H ℓ) t' s' => headScoreK (moveRW_dtp θ η τ) p.1 p.2 (K p.1 t' s'))
          (fun p t' s' => b p.1 p.2 t' s') (fun p => headValue (moveRW_dtp θ η τ) p.1 p.2) x)
      (smallWritesLimit (Arch.attentionPos sees id H dh K b) (θ.toPos K b) (η.toPos K b) x)
      0 := by
  simp only [sum_heads_eq_dtp]
  have hd := (hasDerivAt_mul_dtp (hasDerivAt_const (0 : ℝ) x)
    (hasDerivAt_line_dtp (θ.E * θ.D) (η.E * θ.D + θ.E * η.D))).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ => hasDerivAt_blockPos_dtp K b θ η x ℓ)
  refine hd.congr_deriv ?_
  rw [Matrix.zero_mul, zero_add]
  simp only [smallWritesLimit, Params.toPos_E, Params.toPos_read, Params.toPos_write,
    Params.toPos_D]

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper ("First take an input whose tokens all equal `x`. Head `i` then gives every token the
output `x C_i`, whatever its scores are", with the kernel: `attnFamilyPos_equal_tokens`): at an
input whose rows all equal `v`, row `t` of `(J_0 η)(x)` of the network with the kernel is `v K`
for one matrix `K` (`K = ψ_M + ∑_p ψ_{C_p}`), when token `t` sees itself. -/
private theorem smallWritesLimit_const_dtp (t : T) (htt : sees t t)
    (θ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    ∃ Kc : Matrix dIn dOut ℝ, ∀ v : dIn → ℝ,
      smallWritesLimit (Arch.attentionPos sees id H dh K b) (θ.toPos K b) (η.toPos K b)
        (Matrix.of fun _ : T => v) t = v ᵥ* Kc := by
  refine ⟨η.E * θ.D + θ.E * η.D + ∑ p : (Σ ℓ, H ℓ), (θ.E * wV_dtp η p.1 p.2 * wO_dtp θ p.1 p.2
    * θ.D + θ.E * wV_dtp θ p.1 p.2 * wO_dtp η p.1 p.2 * θ.D), fun v => ?_⟩
  -- the curve `M(τ) + ∑_p C_p(τ)` and its derivative `ψ_M + ∑_p ψ_{C_p}`
  have hN : HasDerivAt (fun τ : ℝ => (θ.E * θ.D + τ • (η.E * θ.D + θ.E * η.D))
      + ∑ p : (Σ ℓ, H ℓ), headValue (moveRW_dtp θ η τ) p.1 p.2)
      (η.E * θ.D + θ.E * η.D + ∑ p : (Σ ℓ, H ℓ), (θ.E * wV_dtp η p.1 p.2 * wO_dtp θ p.1 p.2
        * θ.D + θ.E * wV_dtp θ p.1 p.2 * wO_dtp η p.1 p.2 * θ.D)) 0 :=
    (hasDerivAt_line_dtp _ _).add (HasDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      hasDerivAt_headValue_dtp θ η p.1 p.2)
  have h1 := hasDerivAt_vecMul_dtp v hN
  have h2 := hasDerivAt_pi.1 (hasDerivAt_family_dtp K b θ η (Matrix.of fun _ : T => v)) t
  refine h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_))
  -- row `t` at equal tokens is `v M(τ) + v ∑_p C_p(τ)`, whatever the scores
  dsimp only
  have hrow : ∀ (A B : Matrix T dOut ℝ), (A + B) t = A t + B t := fun _ _ => rfl
  rw [hrow, Matrix.mul_apply_eq_vecMul, attnFamilyPos_equal_tokens t ⟨t, htt⟩]
  exact (Matrix.vecMul_add _ _ _).symm

/-! ### Helpers: the terms of the hidden units (as in `Residual/DepthTransformer.lean`) -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `fderiv_map_apply_dtm`): the derivative of `M ↦ σ(M)` (entrywise) at `P` along
`Q` has the entries `σ'(P_{t i}) Q_{t i}`. -/
private theorem fderiv_map_apply_dtp (hσ : ∀ z, HasDerivAt σ (σ' z) z) {m n : Type*}
    [Fintype m] [Fintype n] (P Q : Matrix m n ℝ) (t : m) (i : n) :
    fderiv ℝ (fun M : Matrix m n ℝ => M.map σ) P Q t i = σ' (P t i) * Q t i := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z).differentiableAt
  have hd : Differentiable ℝ (fun M : Matrix m n ℝ => M.map σ) :=
    differentiable_pi.2 fun t => differentiable_pi.2 fun i =>
      hσd.comp (differentiable_pi.1 (differentiable_pi.1 differentiable_id t) i)
  -- the chain rule along the line `τ ↦ P + τ Q`
  have hline : HasDerivAt (fun τ : ℝ => P + τ • Q) Q 0 := hasDerivAt_line_dtp P Q
  have h0 : P = P + (0 : ℝ) • Q := by rw [zero_smul, add_zero]
  have h1 := (hd P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) i
  -- the same derivative, entrywise: `τ ↦ σ(P_{t i} + τ Q_{t i})`
  have h3 : HasDerivAt (fun τ : ℝ => σ (P t i + τ * Q t i)) (σ' (P t i) * Q t i) 0 := by
    have hu : HasDerivAt (fun τ : ℝ => P t i + τ * Q t i) (Q t i) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (Q t i)).const_add (P t i)
      rw [one_mul] at h
      exact h
    have h := (hσ (P t i)).comp_of_eq (0 : ℝ) hu (by rw [zero_mul, add_zero])
    exact h
  exact h2.unique h3

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the same for the map of block `ℓ` of an MLP network. -/
private theorem fderiv_f_mlp_apply_dtp (hσ : ∀ z, HasDerivAt σ (σ' z) z) (ℓ : Fin L)
    (P Q : Matrix T (hid ℓ) ℝ) (t : T) (i : hid ℓ) :
    fderiv ℝ ((Arch.mlp (T := T) (d := d) σ id hid).f ℓ) P Q t i = σ' (P t i) * Q t i :=
  fderiv_map_apply_dtp hσ P Q t i

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: an entry of `M N + M' N'`. -/
private theorem mul_add_mul_apply_dtp {m n k : Type*} [Fintype n] (M M' : Matrix m n ℝ)
    (N N' : Matrix n k ℝ) (t : m) (o : k) :
    (M * N + M' * N') t o = ∑ i, (M t i * N i o + M' t i * N' i o) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

omit [DecidableEq d] [Fintype dOut] in
/-- Helper (as `smallWritesLimit_mlp_apply_dtm`): the entries of `(J_0 η)(x)` for MLP blocks,
`(x ψ_M)_{t o} + ∑_ℓ ∑_i [σ(z_{ℓ i}) (ψ_A^ℓ)_{i o} + σ'(z_{ℓ i}) (x ψ_C^ℓ)_{t i} (A^ℓ)_{i o}]`
with `z_{ℓ i} = (x C^ℓ)_{t i}`. -/
private theorem smallWritesLimit_mlp_apply_dtp (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (θ η : Params (Arch.mlp (T := T) (d := d) σ id hid) dIn dOut) (x : Matrix T dIn ℝ) (t : T)
    (o : dOut) :
    smallWritesLimit (Arch.mlp σ id hid) θ η x t o
      = (x * (η.E * θ.D + θ.E * η.D)) t o + ∑ ℓ, ∑ i : hid ℓ,
        (σ ((x * (θ.E * θ.read ℓ)) t i) * (η.write ℓ * θ.D) i o
          + σ' ((x * (θ.E * θ.read ℓ)) t i) * (x * (θ.E * η.read ℓ)) t i
            * (θ.write ℓ * θ.D) i o) := by
  rw [smallWritesLimit, Matrix.add_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have e : ∀ F' F : Matrix T (hid ℓ) ℝ, ((F' * θ.write ℓ + F * η.write ℓ) * θ.D) t o
      = ∑ i, (F' t i * (θ.write ℓ * θ.D) i o + F t i * (η.write ℓ * θ.D) i o) := by
    intro F' F
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    exact mul_add_mul_apply_dtp _ _ _ _ t o
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_f_mlp_apply_dtp hσ, Matrix.mul_assoc x θ.E (θ.read ℓ),
    Matrix.mul_assoc x θ.E (η.read ℓ)]
  show σ' _ * _ * _ + σ _ * _ = _
  ring

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `cancel_left_of_rank_dtm`): a matrix whose rank is its number of columns cancels
on the left, via a left inverse. -/
private theorem cancel_left_of_rank_dtp {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ}
    (h : M * X = M * Y) : X = Y := by
  obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hM)
  have := congrArg (B * ·) h
  simpa only [← Matrix.mul_assoc, hB, Matrix.one_mul] using this

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `cancel_right_of_rank_dtm`): a matrix whose rank is its number of rows cancels on
the right, via a right inverse. -/
private theorem cancel_right_of_rank_dtp {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (hM : M.rank = Fintype.card m) {X Y : Matrix k m ℝ}
    (h : X * M = Y * M) : X = Y := by
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM)
  have := congrArg (· * R) h
  simpa only [Matrix.mul_assoc, hR, Matrix.mul_one] using this

/-- **The flat directions of the limit `J_0`, attention blocks with a position kernel
and MLP blocks:** let token `t` see itself and two other tokens `s₁`, `s₂` with
`K ℓ t s₁ = R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ` in every block, `R ℓ` invertible. Under the
conditions of the two kinds of block, a direction `η` with `J_0 η = 0` at every input has
`η_E = E X` and `η_D = −X D`; in every block the reads and the writes of its heads are those
of the directions of the changes of basis inside the heads, with query and key matrices `Γ` that
commute with `R ℓ`, and the reads and the writes of its hidden units vanish. -/
theorem smallWritesLimit_eq_zero_attentionPosMlp [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut)
    (hθa : SmallWritesGenericAttentionPos θ.sumFst.ofPos R) (hθm : SmallWritesGeneric θ.sumSnd)
    (η : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut)
    (hη : ∀ x, smallWritesLimit (Arch.attentionPosMlp sees σ id H dh hid K b) θ η x = 0) :
    ∃ (X : Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      (∀ ℓ i, Γ ℓ i * R ℓ = R ℓ * Γ ℓ i) ∧ η.E = θ.E * X ∧ η.D = -(X * θ.D)
        ∧ (∀ ℓ, η.sumFst.ofPos.read ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').read ℓ)
        ∧ (∀ ℓ, η.sumFst.ofPos.write ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').write ℓ)
        ∧ (∀ ℓ, η.sumSnd.read ℓ = 0) ∧ (∀ ℓ, η.sumSnd.write ℓ = 0) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z).differentiableAt
  -- `(J_0 η)(x) = x ψ_M + [the terms of the heads] + [the terms of the hidden units]`
  -- (`f_sum_mul`), the heads at `θ.sumFst`, `η.sumFst`, the hidden units at `θ.sumSnd`, `η.sumSnd`
  have hsum : ∀ x, smallWritesLimit (Arch.attentionPosMlp sees σ id H dh hid K b) θ η x
      + x * (η.E * θ.D + θ.E * η.D)
      = smallWritesLimit (Arch.attentionPos sees id H dh K b) θ.sumFst η.sumFst x
        + smallWritesLimit (Arch.mlp σ id hid) θ.sumSnd η.sumSnd x := fun x =>
    smallWritesLimit_sum_dtp
      (fun ℓ => differentiable_f_attentionPos (T := T) (d := d) sees id H dh K b ℓ)
      (fun ℓ => differentiable_f_mlp (T := T) (d := d) (χ := id) hσd ℓ) θ η x
  -- Step 1 (equal tokens): at an input whose rows all equal `v`, row `t` of the terms of the
  -- heads is `v K` with `K = ψ_M + ∑_p ψ_{C_p}`, whatever the scores are
  obtain ⟨Kc, hKc⟩ := smallWritesLimit_const_dtp K b t htt θ.sumFst.ofPos η.sumFst.ofPos
  simp only [Params.toPos_ofPos] at hKc
  have key : ∀ (v : dIn → ℝ) (o : dOut), (v ᵥ* Kc) o + ∑ ℓ, ∑ i : hid ℓ,
      (σ ((Matrix.of (fun _ : T => v) * (θ.sumSnd.E * θ.sumSnd.read ℓ)) t i)
          * (η.sumSnd.write ℓ * θ.sumSnd.D) i o
        + σ' ((Matrix.of (fun _ : T => v) * (θ.sumSnd.E * θ.sumSnd.read ℓ)) t i)
          * (Matrix.of (fun _ : T => v) * (θ.sumSnd.E * η.sumSnd.read ℓ)) t i
            * (θ.sumSnd.write ℓ * θ.sumSnd.D) i o) = 0 := by
    intro v o
    have h := congrFun (congrFun (hsum (Matrix.of fun _ : T => v)) t) o
    rw [Matrix.add_apply, Matrix.add_apply, hη, Matrix.zero_apply, zero_add, hKc v,
      smallWritesLimit_mlp_apply_dtp hσ] at h
    have e : (Matrix.of (fun _ : T => v)
        * (η.sumSnd.E * θ.sumSnd.D + θ.sumSnd.E * η.sumSnd.D)) t o
        = (Matrix.of (fun _ : T => v) * (η.E * θ.D + θ.E * η.D)) t o := rfl
    rw [e] at h
    linarith
  -- Lemma B.3 for the units of all blocks together, with `M + ∑ C` in the place of `M`:
  -- `E η_read = 0` and `η_write D = 0` at every hidden unit
  obtain ⟨-, -, hc, -, ha⟩ := hU (fun p => (θ.sumSnd.E * θ.sumSnd.read p.1)ᵀ p.2) 0
    (fun p => (θ.sumSnd.write p.1 * θ.sumSnd.D) p.2) Kc 0
    (fun p => (θ.sumSnd.E * η.sumSnd.read p.1)ᵀ p.2) 0
    (fun p => (η.sumSnd.write p.1 * θ.sumSnd.D) p.2)
    (fun p => hθm.row_ne_zero p.1 p.2) (fun p => hθm.col_ne_zero p.1 p.2)
    (fun p q hpq => hθm.col_not_collinear p q hpq) (by
      intro v
      funext o
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        add_zero]
      rw [Fintype.sum_sigma]
      exact key v o)
  -- `E` cancels on the left and `D` on the right: the reads and writes of the units vanish
  have hr2 : ∀ ℓ, η.sumSnd.read ℓ = 0 := fun ℓ => by
    refine cancel_left_of_rank_dtp θ.sumSnd.E hθm.rank_E ?_
    rw [Matrix.mul_zero]
    ext a i
    exact congrFun (congrFun hc ⟨ℓ, i⟩) a
  have hw2 : ∀ ℓ, η.sumSnd.write ℓ = 0 := fun ℓ => by
    refine cancel_right_of_rank_dtp θ.sumSnd.D hθm.rank_D ?_
    rw [Matrix.zero_mul]
    ext i o
    exact congrFun (congrFun ha ⟨ℓ, i⟩) o
  -- Step 2: "The terms of the units then vanish at every input", so `(J_0 η)(x) = 0` is the
  -- condition of the network with the kernel at `θ.sumFst` and the direction `η.sumFst`
  have hA0 : ∀ x, smallWritesLimit (Arch.attentionPos sees id H dh K b) θ.sumFst η.sumFst x
      = 0 := by
    intro x
    have h := hsum x
    rw [hη, zero_add, smallWritesLimit_of_zero_dtp θ.sumSnd η.sumSnd hr2 hw2] at h
    have e : x * (η.sumSnd.E * θ.sumSnd.D + θ.sumSnd.E * η.sumSnd.D)
        = x * (η.E * θ.D + θ.E * η.D) := rfl
    rw [e] at h
    exact right_eq_add.mp h
  have hA0' : ∀ x, smallWritesLimit (Arch.attentionPos sees id H dh K b)
      ((Params.ofPos θ.sumFst).toPos K b) ((Params.ofPos η.sumFst).toPos K b) x = 0 := by
    simp only [Params.toPos_ofPos]
    exact hA0
  -- the case of attention blocks with the kernel (`Residual/DepthAttentionPos.lean`):
  -- `X`, `Γ` commuting with `R ℓ`, `Γ'`
  obtain ⟨X, Γ, Γ', hΓR, hE, hD, hr, hw⟩ := smallWritesLimit_eq_zero_attentionPos K b t s₁ s₂
    h1 h2 htt ht1 ht2 R hR hK1 hK2 θ.sumFst.ofPos hθa η.sumFst.ofPos hA0'
  simp only [Params.ofPos_E, Params.ofPos_D] at hE hD
  exact ⟨X, Γ, Γ', hΓR, hE, hD, hr, hw, hr2, hw2⟩

/-! ### Helpers: the space of the flat directions of `J_0` -/

omit [Fintype T] [DecidableEq d] [Fintype dIn] in
/-- Helper (as `flatEDLin_dtm` of `Residual/DepthTransformer.lean`): the directions
`X ↦ (E X, 0, 0, −X D)` of one change of basis at all hidden states, as a linear map. -/
private def flatEDLin_dtp {A : Arch T d L} (θ : Params A dIn dOut) :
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

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `sumInlLin_dtm`): a direction of `A` as a direction of `A.sum B`
(`Params.sumInl`, `0` at the reads and the writes of `B`) depends linearly on it. -/
private def sumInlLin_dtp {A B : Arch T d L} :
    Params A dIn dOut →ₗ[ℝ] Params (A.sum B) dIn dOut where
  toFun := Params.sumInl
  map_add' η ζ := by
    apply Params.ext'
    · rfl
    · intro ℓ
      ext a p
      cases p <;> simp [Params.sumInl]
    · intro ℓ
      ext p a
      cases p <;> simp [Params.sumInl]
    · rfl
  map_smul' c η := by
    apply Params.ext'
    · simp [Params.sumInl]
    · intro ℓ
      ext a p
      cases p <;> simp [Params.sumInl]
    · intro ℓ
      ext p a
      cases p <;> simp [Params.sumInl]
    · simp [Params.sumInl]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `headDirQKLin_dtm`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_dtp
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
/-- Helper (as `headDirVOLin_dtm`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_dtp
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
      ext p c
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
      ext p c'
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `commIncl_dpp` of `Residual/DepthAttentionPos.lean`): the inclusion of the
families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into all families of `d_h × d_h`
matrices. -/
private def commIncl_dtp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `finrank_heads_dpp`): the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form
a space of dimension `∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_dtp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

/-- **Small writes, attention blocks with a position kernel and MLP blocks, under the
conditions of the proof:** if moreover every matrix that commutes with `R ℓ` commutes with
`K ℓ t' s'` whenever `t'` sees `s'`, then for all small `τ ≠ 0` the residual network has
`fd(θ_τ) = P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem eventually_funDim_smallWrites_attentionPosMlp [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut)
    (hθa : SmallWritesGenericAttentionPos θ.sumFst.ofPos R) (hθm : SmallWritesGeneric θ.sumSnd) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 1 (θ.smallWrites τ)
          + (Fintype.card d ^ 2
            + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ
            (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
              dIn dOut) := by
  classical
  -- the flat directions of `J_0` lie in the range `V` of the linear map
  -- `(X, Γ, Γ') ↦ (E X, 0, 0, −X D) + [headDirQK θ_A Γ + headDirVO θ_A Γ' on the heads, read with
  -- the kernel, 0 on the hidden units]`, `Γ ℓ i ∈ C(R ℓ)` (the first theorem)
  let Φ := (flatEDLin_dtp θ).coprod
    ((sumInlLin_dtp (B := Arch.mlp (T := T) (d := d) σ id hid)).comp
      ((Params.posEquiv K b).toLinearMap ∘ₗ
        ((headDirQKLin_dtp θ.sumFst.ofPos ∘ₗ commIncl_dtp R).coprod
          (headDirVOLin_dtp θ.sumFst.ofPos))))
  have hV : ∀ η, (∀ x, smallWritesLimit (Arch.attentionPosMlp sees σ id H dh hid K b) θ η x = 0) →
      η ∈ LinearMap.range Φ := by
    intro η hη
    obtain ⟨X, Γ, Γ', hΓR, hE, hD, hr, hw, hr2, hw2⟩ :=
      smallWritesLimit_eq_zero_attentionPosMlp K b hσ hU t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2
        θ hθa hθm η hη
    refine ⟨(X, fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ'), ?_⟩
    -- the value of the map: the heads read with the kernel, inside the sum
    have hΦ : Φ (X, fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ') = flatEDLin_dtp θ X
        + Params.sumInl ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos K b) :=
      rfl
    rw [hΦ]
    apply Params.ext'
    · show θ.E * X + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos K b).E
        = η.E
      rw [Params.toPos_E, hE]
      show θ.E * X + ((0 : Matrix dIn d ℝ) + 0) = θ.E * X
      rw [add_zero, add_zero]
    · -- the heads: those of `headDirQK θ_A Γ + headDirVO θ_A Γ'`; the hidden units: `0`
      intro ℓ
      ext a p
      cases p with
      | inl j =>
        show (0 : Matrix d ((H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ⊕ hid ℓ) ℝ) a (Sum.inl j)
          + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos K b).read ℓ a j
          = η.read ℓ a (Sum.inl j)
        rw [Params.toPos_read, ← hr ℓ, Params.ofPos_read, Matrix.zero_apply, zero_add]
        rfl
      | inr j => exact (zero_add _).trans (congrFun (congrFun (hr2 ℓ) a) j).symm
    · intro ℓ
      ext p c
      cases p with
      | inl j =>
        show (0 : Matrix ((H ℓ × dh ℓ) ⊕ hid ℓ) d ℝ) (Sum.inl j) c
          + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos K b).write ℓ j c
          = η.write ℓ (Sum.inl j) c
        rw [Params.toPos_write, ← hw ℓ, Params.ofPos_write, Matrix.zero_apply, zero_add]
        rfl
      | inr j => exact (zero_add _).trans (congrFun (congrFun (hw2 ℓ) j) c).symm
    · show -(X * θ.D) + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos K b).D
        = η.D
      rw [Params.toPos_D, hD]
      show -(X * θ.D) + ((0 : Matrix d dOut ℝ) + 0) = -(X * θ.D)
      rw [add_zero, add_zero]
  -- `dim V ≤ d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, the dimension of the domain of the map
  have hdim : Module.finrank ℝ (LinearMap.range Φ)
      ≤ Fintype.card d ^ 2 + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
    have h := LinearMap.finrank_range_le Φ
    rwa [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, ← sq,
      finrank_heads_dtp] at h
  -- the blocks of the sum are analytic
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b).f ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees id H dh K b ℓ)
      (analyticOnNhd_f_mlp hσa ℓ)
  -- `≥`: "The rank" of the proof of Lemma A.27; `≤`: the upper bound for residual networks, as
  -- `θ ↦ θ_τ` changes neither `E` nor the reads
  filter_upwards [eventually_funDim_smallWrites_ge
    (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) θ rfl hf _ hV] with τ hτ
  have hle := funDim_add_le_residual_attentionPosMlp K b R hcomm (θ.smallWrites τ) hθa.rank_E
    hθa.rank_Q hθa.rank_V
  omega

/-! ### Helpers: the conditions at generic parameters -/

omit [Fintype T] in
/-- Helper (as `rank_eq_of_isUnit_det_rows_dtm` of `Residual/DepthTransformer.lean`): a matrix
with `d` columns has rank `d` if some `d` of its rows form an invertible matrix. -/
private theorem rank_eq_of_isUnit_det_rows_dtp {m : Type*} [Fintype m] (M : Matrix m d ℝ)
    (ρ : d ↪ m) (h : IsUnit (M.submatrix ρ id).det) : M.rank = Fintype.card d :=
  le_antisymm (Matrix.rank_le_card_width M)
    ((Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h)).symm.le.trans
      (Matrix.rank_submatrix_le M ρ id))

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `exists_minor_ne_zero_dtm`): for two distinct hidden units `p ≠ q`, some
parameters have a nonzero minor of the columns `c_p`, `c_q` of `E W_read` at the input
coordinates `a₁`, `a₂`. -/
private theorem exists_minor_ne_zero_dtp {a₁ a₂ : dIn} {k₁ k₂ : d} (ha : a₁ ≠ a₂)
    (hk : k₁ ≠ k₂) {p q : Σ ℓ, hid ℓ} (hpq : p ≠ q) :
    ∃ θ₀ : Params (Arch.mlp (T := T) (d := d) σ id hid) dIn dOut,
      (θ₀.E * θ₀.read p.1) a₁ p.2 * (θ₀.E * θ₀.read q.1) a₂ q.2
        - (θ₀.E * θ₀.read q.1) a₁ q.2 * (θ₀.E * θ₀.read p.1) a₂ p.2 ≠ 0 := by
  classical
  let E₀ : Matrix dIn d ℝ :=
    Matrix.of fun a k => if k = (if a = a₁ then k₁ else k₂) then 1 else 0
  let R₀ : ∀ ℓ, Matrix d (hid ℓ) ℝ := fun ℓ =>
    Matrix.of fun k j => if k = (if (⟨ℓ, j⟩ : Σ ℓ, hid ℓ) = p then k₁ else k₂) then 1 else 0
  -- the column of the unit `s` of `E₀ W₀` is the column `k₁` (for `s = p`) or `k₂` of `E₀`
  have hcol : ∀ (s : Σ ℓ, hid ℓ) (a : dIn),
      (E₀ * R₀ s.1) a s.2 = E₀ a (if s = p then k₁ else k₂) := by
    intro s a
    simp only [R₀, Matrix.mul_apply, Matrix.of_apply, Sigma.eta, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨⟨E₀, R₀, 0, 0⟩, ?_⟩
  show (E₀ * R₀ p.1) a₁ p.2 * (E₀ * R₀ q.1) a₂ q.2
    - (E₀ * R₀ q.1) a₁ q.2 * (E₀ * R₀ p.1) a₂ p.2 ≠ 0
  simp only [hcol]
  simp [E₀, Ne.symm hpq, Ne.symm ha, hk, Ne.symm hk]

/-- Helper (as `ae_smallWritesGeneric_dtm`; `ae_smallWritesGeneric` of `Residual/DepthMlp.lean`
asks for a token, `[Nonempty T]`, its proof does not use one): the conditions for MLP blocks
hold at generic parameters, for `d_in, d_out ≥ d ≥ 2` and blocks of any widths. -/
private theorem ae_smallWritesGeneric_dtp
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ id hid) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, SmallWritesGeneric θ := by
  classical
  -- two distinct coordinates of `h`, two distinct input coordinates, one output coordinate
  obtain ⟨k₁, k₂, hk⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card d by omega)
  obtain ⟨a₁, a₂, ha⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card dIn by omega)
  obtain ⟨o₀⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨cD⟩ := Function.Embedding.nonempty_of_card_le hdOut
  obtain ⟨ρE⟩ := Function.Embedding.nonempty_of_card_le hdIn
  -- the parameters with all entries `1`
  let θ₁ : Params (Arch.mlp (T := T) (d := d) σ id hid) dIn dOut :=
    ⟨Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1,
      Matrix.of fun _ _ => 1⟩
  -- the ranks of `E` and `D`: invertible minors (`Generic/Params.lean`)
  have h2 := ae_isUnit_det_submatrix μ
  -- the rows of `W_write^ℓ D` are nonzero: their entries at `o₀` are
  have h3 : ∀ᵐ θ ∂μ, ∀ ℓ (i : hid ℓ), (θ.write ℓ * θ.D) i o₀ ≠ 0 := by
    refine ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_
    exact ae_ne_zero_of_analytic μ (analyticOnNhd_write_mul_D (A := Arch.mlp σ id hid)
      (dIn := dIn) ℓ i o₀) ⟨θ₁, sum_one_mul_one_ne_zero hd⟩
  -- the columns of `E W_read^ℓ` are nonzero: their entries at `a₁` are
  have h4 : ∀ᵐ θ ∂μ, ∀ ℓ (i : hid ℓ), (θ.E * θ.read ℓ) a₁ i ≠ 0 := by
    refine ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_
    exact ae_ne_zero_of_analytic μ (analyticOnNhd_E_mul_read (A := Arch.mlp σ id hid)
      (dOut := dOut) ℓ a₁ i) ⟨θ₁, sum_one_mul_one_ne_zero hd⟩
  -- two columns of distinct units, of one block or of two blocks, are not collinear: a `2 × 2`
  -- minor does not vanish
  have h5 : ∀ᵐ θ ∂μ, ∀ p q : (Σ ℓ, hid ℓ), p ≠ q →
      (θ.E * θ.read p.1) a₁ p.2 * (θ.E * θ.read q.1) a₂ q.2
        - (θ.E * θ.read q.1) a₁ q.2 * (θ.E * θ.read p.1) a₂ p.2 ≠ 0 := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ h => absurd hpq h
    · obtain ⟨θ₀, h₀⟩ := exists_minor_ne_zero_dtp (T := T) (σ := σ) (dOut := dOut) ha hk hpq
      have hC : ∀ (s : Σ ℓ, hid ℓ) (a : dIn), AnalyticOnNhd ℝ
          (fun θ : Params (Arch.mlp (T := T) (d := d) σ id hid) dIn dOut =>
            (θ.E * θ.read s.1) a s.2) Set.univ :=
        fun s a => analyticOnNhd_E_mul_read (A := Arch.mlp σ id hid) (dOut := dOut) s.1 a s.2
      have hg : AnalyticOnNhd ℝ
          (fun θ : Params (Arch.mlp (T := T) (d := d) σ id hid) dIn dOut =>
            (θ.E * θ.read p.1) a₁ p.2 * (θ.E * θ.read q.1) a₂ q.2
              - (θ.E * θ.read q.1) a₁ q.2 * (θ.E * θ.read p.1) a₂ p.2) Set.univ :=
        ((hC p a₁).mul (hC q a₂)).sub ((hC q a₁).mul (hC p a₂))
      exact (ae_ne_zero_of_analytic μ hg ⟨θ₀, h₀⟩).mono fun _ h _ => h
  filter_upwards [h2, h3, h4, h5] with θ h2 h3 h4 h5
  refine ⟨rank_eq_of_isUnit_det_rows_dtp θ.E ρE (h2.2.2.1 ρE),
    rank_eq_card_of_isUnit_det θ.D cD (h2.2.1 cD),
    fun ℓ i hi => h3 ℓ i (congrFun hi o₀), fun ℓ i hi => h4 ℓ i (congrFun hi a₁), ?_⟩
  -- if `c_p = r c_q`, the minor of the columns `p`, `q` vanishes
  intro p q hpq r hr
  have e1 : (θ.E * θ.read p.1) a₁ p.2 = r * (θ.E * θ.read q.1) a₁ q.2 := congrFun hr a₁
  have e2 : (θ.E * θ.read p.1) a₂ p.2 = r * (θ.E * θ.read q.1) a₂ q.2 := congrFun hr a₂
  apply h5 p q hpq
  rw [e1, e2]
  ring

/-- Helper (as in `ae_eventually_funDim_smallWrites_attentionPos` of
`Residual/DepthAttentionPosDim.lean`): the conditions with the kernel hold at `θ.ofPos` for
almost every parameter `θ` of the network with the kernel, as the continuous linear equivalence
`ofPos` maps an additive Haar measure to an additive Haar measure. -/
private theorem ae_smallWritesGenericPos_dtp
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det) :
    ∀ᵐ θ ∂μ, SmallWritesGenericAttentionPos (Params.ofPos (K := K) (b := b) θ) R := by
  let e : Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
    (Params.posEquiv K b).symm.toContinuousLinearEquiv
  filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable
    (ae_smallWritesGenericAttentionPos (μ.map e) hd hdIn hdOut hdh hdh0 R hR)] with θ hθ
  exact hθ

/-- **The conditions of the proof hold at generic parameters,** for `d_in, d_out ≥ d ≥ 2`,
heads of width `1 ≤ d_h ≤ d`, invertible matrices `R ℓ` and blocks of any widths. -/
theorem ae_smallWritesGeneric_attentionPosMlp
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det) :
    ∀ᵐ θ ∂μ, SmallWritesGenericAttentionPos θ.sumFst.ofPos R ∧ SmallWritesGeneric θ.sumSnd := by
  -- the conditions of the two kinds of block, on the two parts of the parameters
  filter_upwards [ae_sumFst μ (ae_smallWritesGenericPos_dtp K b Measure.addHaar hd hdIn hdOut
      hdh hdh0 R hR), ae_sumSnd μ (ae_smallWritesGeneric_dtp Measure.addHaar hd hdIn hdOut)]
    with θ hθa hθm
  exact ⟨hθa, hθm⟩

/-- **Theorem 2 of the note, attention blocks with a position kernel and MLP blocks,
without normalization:** at almost every parameter the residual network has the functional dimension
`P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPosMlp_residual [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
            dIn dOut) := by
  classical
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b).f ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees id H dh K b ℓ)
      (analyticOnNhd_f_mlp hσa ℓ)
  -- one parameter `θ₀` with the conditions of the proof, and one small `τ ≠ 0`:
  -- `fd(θ₀_τ) = P - d² - s_R`
  obtain ⟨θ₀, hθa, hθm⟩ :=
    (ae_smallWritesGeneric_attentionPosMlp K b μ hd hdIn hdOut hdh hdh0 R hR).exists
  obtain ⟨τ, hτ⟩ := (eventually_funDim_smallWrites_attentionPosMlp K b hσ hσa hU t s₁ s₂ h1 h2
    htt ht1 ht2 R hR hK1 hK2 hcomm θ₀ hθa hθm).exists
  -- at almost every `θ`, `fd(θ) ≥ fd(θ₀_τ)` (analytic outputs) and `fd(θ) ≤ P - d² - s_R`
  filter_upwards [ae_funDim_ge (Arch.attentionPosMlp sees σ id H dh hid K b) 1 hf
      analyticOnNhd_id μ (θ₀.smallWrites τ),
    ae_funDim_add_le_residual_attentionPosMlp K b R hcomm μ hdIn hdh] with θ hge hle
  omega

/-- **Theorem 2 of the note, the gain, without normalization:** if moreover every block has total
width `H d_h + d_hidden ≥ d`, at almost every parameter the skips raise the functional dimension
by at least `L d²`. -/
theorem ae_funDim_attentionPosMlp_residual_ge_add [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
        + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ := by
  -- `fd₁ = P - d² - s_R` and `fd₀ ≤ P - (L + 1) d² - s_R`
  filter_upwards [ae_funDim_attentionPosMlp_residual K b hσ hσa hU μ hd hdIn hdOut hdh hdh0 t s₁
      s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm,
    ae_funDim_add_le_skipless_attentionPosMlp K b R hcomm μ hdIn hdh hW] with θ hθ1 hθ0
  rw [add_one_mul] at hθ0
  omega

/-- **Theorem 2 of the note for attention blocks with a position kernel and tanh blocks,
without normalization:** at almost every parameter the residual network has the functional
dimension `P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPos_tanh_residual [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees Real.tanh id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees Real.tanh id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPosMlp (T := T) (d := d) sees Real.tanh id H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosMlp_residual K b hasDerivAt_tanh analyticOnNhd_tanh
    (tanh_unitsRigid _ _ _) μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

/-- **Theorem 2 of the note for attention blocks with a position kernel and GELU blocks,
without normalization:** at almost every parameter the residual network has the functional
dimension `P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPos_gelu_residual [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees gelu id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees gelu id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPosMlp (T := T) (d := d) sees gelu id H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosMlp_residual K b hasDerivAt_gelu analyticOnNhd_gelu
    (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm

end Skips

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Rotary embeddings with the standard angles, and GELU blocks -/

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : Fin (n + 3) → Fin (n + 3) → Prop} [DecidableRel sees]
variable {H hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)]

/-- **Theorem 2 of the note for a transformer with rotary embeddings and GELU blocks,
without normalization:** `L` blocks in any order, the attention blocks with heads of width
`d_h = 2 m_ℓ ≥ 2` and rotary embeddings with the angles `10000^{−2j/d_h}`, the MLP blocks with
GELU, on the tokens at the positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and
itself. At almost every parameter `fd + (d² + ∑_ℓ H_ℓ (d_{h,ℓ} + d_{h,ℓ}²)) = P`. -/
theorem ae_funDim_attentionRotaryStandard_gelu_residual (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 3)) (d := d) sees gelu id H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees gelu id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := Fin (n + 3)) (d := d) sees gelu
          id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut) := by
  -- the rotary matrices are orthogonal, hence invertible
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1` and `0` differ from `2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := fun h => by rw [h] at hp1; omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := fun h => by rw [h] at hp2; omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  -- the commutant of the rotary matrix with the standard angles has dimension `2 m ℓ`
  have hc : ∀ ℓ, Module.finrank ℝ (commutant (rotaryPow (standardAngle (m ℓ)) 1)) = 2 * m ℓ :=
    fun ℓ => finrank_commutant_rotaryPow_standard (m ℓ)
  have h := ae_funDim_attentionPos_gelu_residual (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b μ hd hdIn hdOut hdh' hdh0
    2 1 0 h1 h2 h22 h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm
  filter_upwards [h] with θ hθ
  simp only [hc, hcard] at hθ
  exact hθ

/-- **The gain for a transformer with rotary embeddings and GELU blocks, without normalization:**
if moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every parameter the
skips raise the functional dimension by at least `L d²`. -/
theorem ae_funDim_attentionRotaryStandard_gelu_residual_ge_add (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := Fin (n + 3)) (d := d) sees gelu id H
      (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * (2 * m ℓ) + Fintype.card (hid ℓ))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees gelu id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 0 θ
        + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPosMlp sees gelu id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ := by
  -- the rotary matrices are orthogonal, hence invertible
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1` and `0` differ from `2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := fun h => by rw [h] at hp1; omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := fun h => by rw [h] at hp2; omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  -- the block of `ℓ` has total width `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d`
  have hW' : ∀ ℓ, Fintype.card d
      ≤ Fintype.card (H ℓ) * Fintype.card (Fin (m ℓ) × Fin 2) + Fintype.card (hid ℓ) :=
    fun ℓ => (hcard ℓ).symm ▸ hW ℓ
  exact ae_funDim_attentionPosMlp_residual_ge_add (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hasDerivAt_gelu
    analyticOnNhd_gelu (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hdh' hdh0 hW' 2 1 0 h1 h2 h22
    h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm

end Skips
