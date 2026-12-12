import SkipsLean.OneBlock.Attention
import SkipsLean.Network.AttentionPos
import SkipsLean.OneBlock.AttentionPosFamily

/-!
# One attention block with a position kernel: the reduction and Step 2

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 4, proof of Theorem 1 (i).

"Reduction. For an integer `m` let `M = E D`, `B_i^{(m)} = E W_{Q,i} R^m W_{K,i}^⊤ E^⊤ / √d_h`,
`C_i = E W_{V,i} W_{O,i} D`, `S = ∑_i C_i`, with `M` only in the residual network. Head `i` gives
token `t` the scores `x_t B_i^{(t−s)} x_s^⊤`, and the output at token `t` is
`x_t M + ∑_i ∑_s a_ts^{(i)} x_s C_i`. So the parameters enter only through `M`, the `C_i` and the
`B_i^{(m)}`."

"Step 2: a flat direction keeps these matrices. Let `η` be flat.
(a) Equal tokens. If all tokens equal `x`, every head gives every token `x C_i`, whatever the
scores, since the weights of a token sum to one. The output is `x K` with `K = M + S`, so
`D_θ K η = 0`.
(b) One score. Let `s ∈ {1, 2}` and `m = 3 − s`. Token 3 sees the tokens 1, 2 and 3 under both
masks. Let `k + 1` be the number of tokens that it sees […]. For rows `w, z ∈ ℝ^{d_in}` and
`ε ≠ 0`, take the input `x^ε` with `x_3 = ε w`, `x_s = z/ε`, all other tokens `0`. At token 3,
head `i` has the score `ε² w B_i^{(0)} w^⊤` for token 3 itself, `w B_i^{(m)} z^⊤` for token `s`,
and `0` for the other tokens. With `a_i^ε` its weight on token `s` and `ã_i^ε` its weight on
token 3, `ε y_3(x^ε) = ε² w M + ∑_i (a_i^ε z C_i + ε² ã_i^ε w C_i) =: Φ(ε, θ)`. The right side is
real-analytic in `(ε, θ)` on `ℝ × ℝ^P`, also at `ε = 0`, where
`Φ(0, θ) = G(w) := ∑_i z C_i / (1 + k e^{−w B_i^{(m)} z^⊤})`. For `ε ≠ 0`,
`D_θ Φ(ε, θ) η = ε D_θ y_3(x^ε) η = 0`. As `D_θ Φ` is continuous in `ε`, the derivative of `G`
along `η` vanishes, for all `w` and `z`. With `1/(1 + k e^{−q}) = ½ + ½ tanh(½ (q − log k))`,
`G(w) = ½ z S + ½ ∑_i tanh(½ (w B_i^{(m)} z^⊤ − log k)) z C_i`. For fixed `z` this is, as a
function of `w`, a network with one hidden layer of tanh units, one per head, with input weights
`½ B_i^{(m)} z^⊤`, biases `−½ log k`, output weights `½ z C_i`, no linear part and the constant
`½ z S`. […] Lemma B.3 for tanh then gives `(D_θ B_i^{(m)} η) z^⊤ = 0` and `z (D_θ C_i η) = 0`.
This holds for all `z` in an open set […]."

Here, for one block of `Arch.attentionPos sees id H dh K b` (`Network/AttentionPos.lean`): any
position kernel `K` and any position bias `b`. The matrix `B_i` is taken with any `d_h × d_h`
matrix `M` in the place of `R^m` (`attnScoreK θ i M`), and the reduction has `M = K 0 t s` at the
pair of tokens `t`, `s`. With a bias, the scores of the tokens other than `s` in (b) tend to
`b 0 i t s'`, so the paper's `k` becomes `κ_i = ∑_{s' ≠ s} e^{b(t, s') − b(t, s)}`, the sum over
the tokens `s' ≠ s` that `t` sees; these constants are again biases of the tanh units. The
parameters are those of `Arch.attention`, carried by `Params.toPos`.

* `attnScoreK θ i M`, `dAttnScoreK θ η i M`: the matrix `E W_{Q,i} M W_{K,i}^⊤ E^⊤ / √d_h` and
  its derivative along `η`; for `M = 1` they are `attnScore`, `dAttnScore`.
* `eval_attentionPos_oneBlock`: the reduction, for any stream matrix.
* `flat_attentionPos_oneBlock_keeps_sum`: Step 2 (a).
* `flat_attentionPos_oneBlock_keeps_score`: Step 2 (b), for one pair of tokens `t ≠ s` such that
  `t` sees itself and `s`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]

/-- **The matrix `E W_{Q,i} M W_{K,i}^⊤ E^⊤ / √d_h`** of head `i` of the one block, for a
`d_h × d_h` matrix `M`: the paper's `B_i^{(m)}` for `M = R^m`. -/
noncomputable def attnScoreK (θ : Params (Arch.attention sees χ H dh) dIn dOut) (i : H 0)
    (M : Matrix (dh 0) (dh 0) ℝ) : Matrix dIn dIn ℝ :=
  (Real.sqrt (Fintype.card (dh 0)))⁻¹ • (θ.E * attnQ θ i * M * (attnK θ i)ᵀ * θ.Eᵀ)

/-- **The derivative of `E W_{Q,i} M W_{K,i}^⊤ E^⊤ / √d_h`** at `θ` along the direction `η`. -/
noncomputable def dAttnScoreK (θ η : Params (Arch.attention sees χ H dh) dIn dOut) (i : H 0)
    (M : Matrix (dh 0) (dh 0) ℝ) : Matrix dIn dIn ℝ :=
  (Real.sqrt (Fintype.card (dh 0)))⁻¹ •
    (η.E * attnQ θ i * M * (attnK θ i)ᵀ * θ.Eᵀ + θ.E * attnQ η i * M * (attnK θ i)ᵀ * θ.Eᵀ
      + θ.E * attnQ θ i * M * (attnK η i)ᵀ * θ.Eᵀ + θ.E * attnQ θ i * M * (attnK θ i)ᵀ * η.Eᵀ)


/-! ### Helpers: derivatives of matrix curves at `0` (copied from `OneBlock/Attention.lean`) -/

/-- Helper: a line `τ ↦ M + τ N` of matrices has the derivative `N`. -/
private theorem hasDerivAt_line_obp {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    HasDerivAt (fun τ : ℝ => M + τ • N) N 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  rw [one_smul] at h
  exact h

/-- Helper: the product rule for two matrix curves, entry by entry. -/
private theorem hasDerivAt_mul_obp {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB b) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper: the transpose of a matrix curve has the transposed derivative. -/
private theorem hasDerivAt_transpose_obp {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun τ => (A τ)ᵀ) A'ᵀ 0 :=
  hasDerivAt_pi.2 fun b => hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- For `M = 1` the matrix is `B_i` of `OneBlock/Attention.lean`. -/
theorem attnScoreK_one [DecidableEq (dh 0)]
    (θ : Params (Arch.attention sees χ H dh) dIn dOut) (i : H 0) :
    attnScoreK θ i 1 = attnScore θ i := by
  rw [attnScoreK, attnScore, Matrix.mul_one]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- For `M = 1` the derivative is that of `B_i`. -/
theorem dAttnScoreK_one [DecidableEq (dh 0)]
    (θ η : Params (Arch.attention sees χ H dh) dIn dOut) (i : H 0) :
    dAttnScoreK θ η i 1 = dAttnScore θ η i := by
  simp only [dAttnScoreK, dAttnScore, Matrix.mul_one]

omit [DecidableEq d] [Fintype dOut] in
/-- `dAttnScoreK θ η i M` is the derivative of `attnScoreK · i M` along the line `θ + τ η`. -/
theorem hasDerivAt_attnScoreK (θ η : Params (Arch.attention sees χ H dh) dIn dOut) (i : H 0)
    (M : Matrix (dh 0) (dh 0) ℝ) :
    HasDerivAt (fun τ : ℝ => attnScoreK (θ + τ • η) i M) (dAttnScoreK θ η i M) 0 := by
  -- `B_i(τ)` is a product of five curves: `E(τ) Q_i(τ) M K_i(τ)ᵀ E(τ)ᵀ / √d_h`, `M` constant
  have hE := hasDerivAt_line_obp θ.E η.E
  have hQ := hasDerivAt_line_obp (attnQ θ i) (attnQ η i)
  have hM := hasDerivAt_const (0 : ℝ) M
  have hK := hasDerivAt_transpose_obp (hasDerivAt_line_obp (attnK θ i) (attnK η i))
  have h := (hasDerivAt_mul_obp (hasDerivAt_mul_obp (hasDerivAt_mul_obp
    (hasDerivAt_mul_obp hE hQ) hM) hK) (hasDerivAt_transpose_obp hE)).const_smul
      (Real.sqrt (Fintype.card (dh 0)))⁻¹
  exact h.congr_deriv (by
    simp only [zero_smul, add_zero, Matrix.add_mul, Matrix.mul_zero, dAttnScoreK])

/-- Helper: an entry of the scores with a kernel `M`: `c (x E Q)_t M ((x E K)_s)^⊤`
`= x_t (c E Q M K^⊤ E^⊤) x_s^⊤`. -/
private theorem score_entry_obp {m n p q : Type*} [Fintype n] [Fintype p] [Fintype q] (c : ℝ)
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

variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

omit [DecidableEq d] [Fintype dOut] in
/-- **The reduction:** without normalization, the network of one attention block with the
position kernel `K` and the position bias `b`, with the stream matrix `S 0`, gives the output
`x E S_0 D + ∑_i P_i(x) x C_i`, where `P_i(x)` holds the weights of the scores
`x_t (E W_{Q,i} (K 0 t s) W_{K,i}^⊤ E^⊤ / √d_h) x_s^⊤ + b 0 i t s`. -/
theorem eval_attentionPos_oneBlock (S : Fin 1 → Matrix d d ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (x : Matrix T dIn ℝ) :
    eval (Arch.attentionPos sees id H dh K b) S (θ.toPos K b) x
      = x * (θ.E * S 0 * θ.D)
        + ∑ i, attnWeights sees
            (Matrix.of fun t s => x t ⬝ᵥ (attnScoreK θ i (K 0 t s) *ᵥ x s) + b 0 i t s)
          * x * attnValue θ i := by
  have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hχ : (Arch.attentionPos (T := T) (d := d) sees id H dh K b).χ = id := rfl
  rw [eval, h1, hidden_succ, Fin.castSucc_zero, hidden_zero, hχ, id_eq, id_eq,
    f_attentionPos_mul]
  simp only [Params.toPos_E, Params.toPos_read, Params.toPos_write, Params.toPos_D,
    attentionPosBlock, Matrix.add_mul, Matrix.sum_mul]
  -- the skip part, and head by head: the scores are `x_t B_i(K 0 t s) x_s^⊤ + b 0 i t s`
  congr 1
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hP : posScores (Real.sqrt (Fintype.card (dh 0)))⁻¹ (K 0) (b 0 i)
        (x * θ.E * attnQ θ i) (x * θ.E * attnK θ i)
          = Matrix.of fun t s => x t ⬝ᵥ (attnScoreK θ i (K 0 t s) *ᵥ x s) + b 0 i t s := by
      ext t s
      simp only [posScores, Matrix.of_apply, attnScoreK]
      rw [score_entry_obp]
    rw [hP]
    simp only [attnValue, attnV, attnO, Matrix.mul_assoc]

/-! ### Helpers: Step 2 through the family of heads (`OneBlock/AttentionPosFamily.lean`) -/

omit [DecidableEq d] in
/-- Helper: `E(τ) S_0 D(τ)` along the line `θ + τ η` has the derivative `η.E S_0 D + E S_0 η.D`. -/
private theorem hasDerivAt_skip_obp (S : Fin 1 → Matrix d d ℝ)
    (θ η : Params (Arch.attention sees χ H dh) dIn dOut) :
    HasDerivAt (fun τ : ℝ => (θ + τ • η).E * S 0 * (θ + τ • η).D)
      (η.E * S 0 * θ.D + θ.E * S 0 * η.D) 0 :=
  (hasDerivAt_mul_obp (hasDerivAt_mul_obp (hasDerivAt_line_obp θ.E η.E)
    (hasDerivAt_const (0 : ℝ) (S 0))) (hasDerivAt_line_obp θ.D η.D)).congr_deriv
    (by simp only [zero_smul, add_zero, Matrix.mul_zero])

omit [DecidableEq d] in
/-- Helper: along a flat direction, the output `x M(τ) + ∑_i P_i(x) x C_i(τ)` of the reduction
has the derivative `0` at `τ = 0` at every input, with `M(τ) = E(τ) S_0 D(τ)`,
`B_i(t, s)(τ) = attnScoreK (θ + τ η) i (K 0 t s)` and `C_i(τ) = attnValue (θ + τ η) i`. -/
private theorem hasDerivAt_flat_obp (S : Fin 1 → Matrix d d ℝ)
    (θ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : η.toPos K b ∈ flat (Arch.attentionPos sees id H dh K b) S (θ.toPos K b))
    (x : Matrix T dIn ℝ) :
    HasDerivAt (fun τ : ℝ => x * ((θ + τ • η).E * S 0 * (θ + τ • η).D)
      + attnFamilyPos sees (fun i t' s' => attnScoreK (θ + τ • η) i (K 0 t' s')) (b 0)
          (fun i => attnValue (θ + τ • η) i) x) 0 0 := by
  -- the line `θ + τ η`, carried to the parameters of `Arch.attentionPos`
  have hline : ∀ τ : ℝ, (θ + τ • η).toPos K b = θ.toPos K b + τ • η.toPos K b := fun τ =>
    Params.ext' (by simp only [Params.toPos_E, Params.add_E, Params.smul_E])
      (fun ℓ => by simp only [Params.toPos_read, Params.add_read, Params.smul_read])
      (fun ℓ => by simp only [Params.toPos_write, Params.add_write, Params.smul_write])
      (by simp only [Params.toPos_D, Params.add_D, Params.smul_D])
  -- flatness: the derivative of the output along `η.toPos K b` is `0`
  have hdiff := differentiable_eval (A := Arch.attentionPos (T := T) (d := d) sees id H dh K b)
    (S := S) (dIn := dIn) (dOut := dOut)
    (fun ℓ => differentiable_f_attentionPos sees id H dh K b ℓ) differentiable_id x
  have h0 : fderiv ℝ (fun θ' => eval (Arch.attentionPos sees id H dh K b) S θ' x)
      (θ.toPos K b) (η.toPos K b) = 0 :=
    LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
  have h := (hasDerivAt_eval_line S (θ.toPos K b) (η.toPos K b) x (hdiff _)).congr_deriv h0
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)
  -- the reduction at `θ + τ η`
  dsimp only
  rw [← hline, eval_attentionPos_oneBlock]
  rfl

omit [DecidableEq d] in
/-- **Step 2 (a), equal tokens:** let some token `t` see some token. A flat direction `η` of the
network with the stream matrix `S 0` keeps `K = E S_0 D + ∑_i C_i` to first order. -/
theorem flat_attentionPos_oneBlock_keeps_sum (S : Fin 1 → Matrix d d ℝ) (t : T)
    (ht : ∃ s, sees t s)
    (θ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : η.toPos K b ∈ flat (Arch.attentionPos sees id H dh K b) S (θ.toPos K b)) :
    η.E * S 0 * θ.D + θ.E * S 0 * η.D + ∑ i, dAttnValue θ η i = 0 := by
  -- (a) for the family of the heads, with `M(τ) = E(τ) S_0 D(τ)` and `C_i(τ)`
  have hC : ∀ i, HasDerivAt (fun τ : ℝ => attnValue (θ + τ • η) i) (dAttnValue θ η i) 0 :=
    fun i => hasDerivAt_attnValue θ η i
  exact attnFamilyPos_rigid_sum t ht _ _ (b 0) _ _ _ (hasDerivAt_skip_obp S θ η) hC
    (hasDerivAt_flat_obp K b S θ η hη)

omit [DecidableEq d] in
/-- **Step 2 (b), one score:** let token `t` see itself and another token `s`, and let some `v`
have the columns `B_i v^⊤` nonzero and pairwise non-collinear and every row `v C_i` nonzero,
where `B_i = E W_{Q,i} (K 0 t s) W_{K,i}^⊤ E^⊤ / √d_h`. Then a flat direction `η` of the network
with the stream matrix `S 0` keeps every `B_i` and every `C_i` to first order. -/
theorem flat_attentionPos_oneBlock_keeps_score [DecidableEq T] (S : Fin 1 → Matrix d d ℝ)
    (t s : T) (hst : s ≠ t) (htt : sees t t) (hts : sees t s)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hv : ∃ v : dIn → ℝ, (∀ i, attnScoreK θ i (K 0 t s) *ᵥ v ≠ 0)
      ∧ (∀ i j, i ≠ j → ∀ r : ℝ,
          attnScoreK θ i (K 0 t s) *ᵥ v ≠ r • (attnScoreK θ j (K 0 t s) *ᵥ v))
      ∧ (∀ i, v ᵥ* attnValue θ i ≠ 0))
    (η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : η.toPos K b ∈ flat (Arch.attentionPos sees id H dh K b) S (θ.toPos K b)) :
    ∀ i, dAttnScoreK θ η i (K 0 t s) = 0 ∧ dAttnValue θ η i = 0 := by
  -- (b) for the family of the heads, with the curves `B_i(t', s')(τ)`, `C_i(τ)`, `M(τ)`
  have hB : ∀ i, HasDerivAt (fun τ : ℝ => attnScoreK (θ + τ • η) i (K 0 t s))
      (dAttnScoreK θ η i (K 0 t s)) 0 := fun i => hasDerivAt_attnScoreK θ η i _
  have hBtt : ∀ i, DifferentiableAt ℝ (fun τ : ℝ => attnScoreK (θ + τ • η) i (K 0 t t)) 0 :=
    fun i => (hasDerivAt_attnScoreK θ η i _).differentiableAt
  have hC : ∀ i, HasDerivAt (fun τ : ℝ => attnValue (θ + τ • η) i) (dAttnValue θ η i) 0 :=
    fun i => hasDerivAt_attnValue θ η i
  -- at `τ = 0` the curves pass through the matrices of `θ`
  have h0 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  have hv' : ∃ v : dIn → ℝ, (∀ i, attnScoreK (θ + (0 : ℝ) • η) i (K 0 t s) *ᵥ v ≠ 0)
      ∧ (∀ i j, i ≠ j → ∀ r : ℝ, attnScoreK (θ + (0 : ℝ) • η) i (K 0 t s) *ᵥ v
          ≠ r • (attnScoreK (θ + (0 : ℝ) • η) j (K 0 t s) *ᵥ v))
      ∧ (∀ i, v ᵥ* attnValue (θ + (0 : ℝ) • η) i ≠ 0) := by
    rw [h0]
    exact hv
  exact attnFamilyPos_rigid_score t s hst htt hts _ _ (b 0) _ _ _
    (hasDerivAt_skip_obp S θ η).differentiableAt hB hBtt hC hv'
    (hasDerivAt_flat_obp K b S θ η hη)

end Skips
