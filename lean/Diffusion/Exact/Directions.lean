import Diffusion.Design.QwenImage21
import Diffusion.Exact.OneTimestep
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import SkipsLean.Network.Analytic
import SkipsLean.OneBlock.Tanh

/-!
# Theorem 5: the network and its derivative along a direction

Paper, Appendix B.5: "A dot marks the component of a direction at a parameter […], and the
derivative of a quantity along the direction." Here `θ` are weights of the network Qwen-Image-2.1
(`Design/QwenImage21.lean`), `η` is a direction, and the derivative of `f` has the name `fDir`.

* `mE`, `mWQ`, …: the weights as matrices.
* `Tokens`, `rows`: the inputs of all tokens of a layout, and the embedded rows.
* `attRead`, `mlpRead`: what an attention layer and an MLP layer read at given hidden states.
* `heads`, `units`: the output of an attention layer for given attention weights `π`, and of a
  SwiGLU layer for given numbers `y_j` in the place of `1/(1 + e^{-v c_j})`. "We treat the attention
  weights of all layers, and the numbers `y_j` […], as independent variables."
* `analyticOnNhd_eval`: the output is analytic in the weights.
* `hiddenDir`, `hasDerivAt_eval`: the derivative of the network.
* `outDir_eq_zero_iff`: it vanishes if and only if `NormFlat` holds.
-/

namespace Diffusion.Qwen21.Design

open Matrix
open Skips (rmsRow)
open scoped Matrix.Norms.Elementwise

variable {N : Design}

/-! ### The weights as matrices -/

section Matrices

variable (θ : N.Wts)

/-- The matrix `T_1`. -/
def mT₁ : Matrix (Fin N.text) (Fin N.d) ℝ := Matrix.of fun a j => θ (.T₁ a j)

/-- The matrix `T_2`. -/
def mT₂ : Matrix (Fin N.d) (Fin N.d) ℝ := Matrix.of fun i j => θ (.T₂ i j)

/-- The embedding `E`. -/
def mE : Matrix (Fin N.dIn) (Fin N.d) ℝ := Matrix.of fun a j => θ (.E a j)

/-- The matrix `W_Q` of the head `i` of the block `b`. -/
def mWQ (b : Fin N.B) (i : Fin N.H) : Matrix (Fin N.d) N.Head ℝ :=
  Matrix.of fun a x => θ (.WQ b i a x)

/-- The matrix `W_K`. -/
def mWK (b : Fin N.B) (i : Fin N.H) : Matrix (Fin N.d) N.Head ℝ :=
  Matrix.of fun a x => θ (.WK b i a x)

/-- The matrix `W_V`. -/
def mWV (b : Fin N.B) (i : Fin N.H) : Matrix (Fin N.d) N.Head ℝ :=
  Matrix.of fun a x => θ (.WV b i a x)

/-- The matrix `W_O`. -/
def mWO (b : Fin N.B) (i : Fin N.H) : Matrix N.Head (Fin N.d) ℝ :=
  Matrix.of fun x a => θ (.WO b i x a)

/-- The gate columns `c_j` of the block `b`. -/
def mGate (b : Fin N.B) : Matrix (Fin N.d) (Fin N.hid) ℝ := Matrix.of fun a j => θ (.gate b a j)

/-- The value columns `e_j`. -/
def mValue (b : Fin N.B) : Matrix (Fin N.d) (Fin N.hid) ℝ := Matrix.of fun a j => θ (.value b a j)

/-- The output rows `a_j`. -/
def mOutput (b : Fin N.B) : Matrix (Fin N.hid) (Fin N.d) ℝ := Matrix.of fun j a => θ (.output b j a)

/-- The matrix `A` of the timestep pathway. -/
def mA : Matrix (Fin N.R ⊕ Fin N.R) (Fin N.d) ℝ := Matrix.of fun r j => θ (.A r j)

/-- The matrix `B` of the timestep pathway. -/
def mB : Matrix (Fin N.d) (Fin N.d) ℝ := Matrix.of fun i j => θ (.B i j)

/-- The matrices `M_1, …, M_5` of the timestep pathway, with the index `k = 0, …, 4`. -/
def mM (k : Fin 5) : Matrix (Fin N.d) (Fin N.d) ℝ := Matrix.of fun i j => θ (.M k i j)

/-- The readout `D`. -/
def mD : Matrix (Fin N.d) (Fin N.dOut) ℝ := Matrix.of fun a o => θ (.D a o)

end Matrices

/-! ### The tokens -/

/-- **The inputs of `n` tokens:** for every token an embedding of a text and a row of an image. -/
abbrev Tokens (N : Design) (n : ℕ) : Type := Fin n → (Fin N.text → ℝ) × (Fin N.dIn → ℝ)

/-- The input of the network with the layout `Λ`, the tokens `u`, the timestep `t` and the output at
the token `r`. -/
def input (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ) (r : Fin Λ.n) : Input N :=
  ⟨Λ, fun q => (u q).1, fun q => (u q).2, t, r⟩

/-- The embedded rows of all tokens, `embed` for the tokens `u`. -/
noncomputable def rows (θ : N.Wts) (Λ : Layout) (u : Tokens N Λ.n) (r : Fin Λ.n) : Fin N.d → ℝ :=
  if Λ.kind r = .text then textRow θ (u r).1 else imageRow θ (u r).2

/-! ### The derivative of a softmax and of LayerNorm -/

/-- **Attention weights** `w` of one token: they are zero for the tokens that it does not see, and
add up to `1` if there is one that it sees. -/
def IsWeights {Q : Type*} [Fintype Q] (sees : Q → Prop) (w : Q → ℝ) : Prop :=
  (∀ q, ¬ sees q → w q = 0) ∧ ((∃ q, sees q) → ∑ q, w q = 1)

/-- **The derivative of attention weights** `w` whose scores move by `z'`: `w_q (z'_q - ∑_p w_p
z'_p)`. -/
def softmaxDir {Q : Type*} [Fintype Q] (w z' : Q → ℝ) : Q → ℝ :=
  fun q => w q * (z' q - ∑ p, w p * z' p)

/-- **The derivative of LayerNorm** at the row `h` along `h'`. -/
noncomputable def lnDir {d : Type*} [Fintype d] (ε : ℝ) (h h' : d → ℝ) : d → ℝ :=
  fderiv ℝ (lnRow ε) h h'

/-! ### The operations are smooth -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
  {d h Q m k o : Type*} [Fintype d] [Fintype h] [Fintype Q] [Fintype m] [Fintype k] [Fintype o]

/-- The number under the root of an RMSNorm is positive. -/
private theorem rms_pos {ε : ℝ} (hε : 0 < ε) (v : d → ℝ) :
    0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε :=
  add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Nat.cast_nonneg _)) hε

/-- **A row times a matrix** is smooth, if both depend smoothly on a point. -/
theorem contDiff_vecMul_of {v : E → m → ℝ} {M : E → Matrix m k ℝ} (hv : ContDiff ℝ n v)
    (hM : ∀ i j, ContDiff ℝ n fun x => M x i j) : ContDiff ℝ n fun x => v x ᵥ* M x :=
  contDiff_pi.2 fun j => ContDiff.sum fun i _ => (contDiff_pi.1 hv i).mul (hM i j)

/-- **A scalar product** is smooth, if both vectors depend smoothly on a point. -/
theorem contDiff_dotProduct_of {v w : E → m → ℝ} (hv : ContDiff ℝ n v) (hw : ContDiff ℝ n w) :
    ContDiff ℝ n fun x => v x ⬝ᵥ w x :=
  ContDiff.sum fun i _ => (contDiff_pi.1 hv i).mul (contDiff_pi.1 hw i)

/-- **RMSNorm** of a row that depends smoothly on a point is smooth, for `ε > 0`. -/
theorem contDiff_rmsRow_of {ε : ℝ} (hε : 0 < ε) {v : E → d → ℝ} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n fun x => rmsRow ε (v x) := by
  have h1 : ContDiff ℝ n fun x => (v x ⬝ᵥ v x) / (Fintype.card d : ℝ) + ε :=
    ((ContDiff.sum fun i _ => (contDiff_pi.1 hv i).mul (contDiff_pi.1 hv i)).div_const _).add
      contDiff_const
  exact ((h1.sqrt fun x => (rms_pos hε _).ne').inv fun x =>
    (Real.sqrt_pos.2 (rms_pos hε _)).ne').smul hv

/-- **LayerNorm** of a row that depends smoothly on a point is smooth, for `ε > 0`. -/
theorem contDiff_lnRow_of {ε : ℝ} (hε : 0 < ε) {v : E → d → ℝ} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n fun x => lnRow ε (v x) :=
  contDiff_rmsRow_of hε (contDiff_pi.2 fun j => (contDiff_pi.1 hv j).sub
    ((ContDiff.sum fun i _ => contDiff_pi.1 hv i).div_const _))

/-- **The score** is smooth in the weights and both rows, for `ε > 0`. -/
theorem contDiff_qkScore {ε : ℝ} (hε : 0 < ε) (R : Matrix h h ℝ) :
    ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => qkScore ε R p.1 p.2.1 p.2.2 := by
  -- the entries of the weights and the two rows
  have hW : ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.1 := contDiff_fst
  have hQ : ∀ i j, ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.1.1.1 i j :=
    fun i j => contDiff_pi.1 (contDiff_pi.1 hW.fst.fst i) j
  have hK : ∀ i j, ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.1.1.2 i j :=
    fun i j => contDiff_pi.1 (contDiff_pi.1 hW.fst.snd i) j
  have ha : ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.2.1 := contDiff_snd.fst
  have hb : ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.2.2 := contDiff_snd.snd
  have h1 : ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) =>
      (rmsRow ε (p.2.1 ᵥ* p.1.1.1) * p.1.2.1) ᵥ* R :=
    contDiff_vecMul_of ((contDiff_rmsRow_of hε (contDiff_vecMul_of ha hQ)).mul hW.snd.fst)
      fun _ _ => contDiff_const
  have h2 : ContDiff ℝ n fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) =>
      rmsRow ε (p.2.2 ᵥ* p.1.1.2) * p.1.2.2 :=
    (contDiff_rmsRow_of hε (contDiff_vecMul_of hb hK)).mul hW.snd.snd
  exact ContDiff.sum fun x _ => (contDiff_pi.1 h1 x).mul (contDiff_pi.1 h2 x)

/-- The denominator of a softmax is positive, if there is a token that is seen. -/
private theorem softmax_den_pos {sees : Q → Prop} [DecidablePred sees] {q : Q} (hq : sees q)
    (z : Q → ℝ) : 0 < ∑ q', if sees q' then Real.exp (z q') else 0 := by
  refine Finset.sum_pos' (fun q' _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
  · split_ifs <;> positivity
  · rw [ite_eq_left hq]
    exact Real.exp_pos _

/-- **The attention weights** are smooth in the scores. -/
theorem contDiff_softmaxRow_of (sees : Q → Prop) [DecidablePred sees] {z : E → Q → ℝ}
    (hz : ContDiff ℝ n z) : ContDiff ℝ n fun x => softmaxRow sees (z x) := by
  refine contDiff_pi.2 fun q => ?_
  by_cases hq : sees q
  · simp only [softmaxRow, hq, ite_true]
    refine (contDiff_pi.1 hz q).exp.div (ContDiff.sum fun q' _ => ?_) fun x =>
      (softmax_den_pos hq _).ne'
    by_cases hq' : sees q'
    · simp only [hq', ite_true]
      exact (contDiff_pi.1 hz q').exp
    · simp only [hq', ite_false]
      exact contDiff_const
  · simp only [softmaxRow, hq, ite_false]
    exact contDiff_const

end Smooth

/-! ### The derivatives of the operations along a curve -/

section Curves

variable {d h Q m k : Type*} [Fintype d] [Fintype h] [Fintype Q] [Fintype m] [Fintype k] {s : ℝ}

/-- The derivative of a linear map along a curve. -/
private theorem hasDerivAt_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →ₗ[ℝ] F) {f : ℝ → E}
    {f' : E} (hf : HasDerivAt f f' s) : HasDerivAt (fun s => l (f s)) (l f') s :=
  (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt s hf

omit [Fintype k] in
/-- **The derivative of a row times a matrix** along a curve. -/
theorem hasDerivAt_vecMul {v : ℝ → m → ℝ} {v' : m → ℝ} {M : ℝ → Matrix m k ℝ} {M' : Matrix m k ℝ}
    (hv : HasDerivAt v v' s) (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) s) :
    HasDerivAt (fun s => v s ᵥ* M s) (v' ᵥ* M s + v s ᵥ* M') s := by
  refine hasDerivAt_pi.2 fun j => ?_
  refine (HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hv i).fun_mul (hM i j)).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  rfl

/-- **The derivative of a scalar product** along a curve. -/
theorem hasDerivAt_dotProduct {v w : ℝ → m → ℝ} {v' w' : m → ℝ} (hv : HasDerivAt v v' s)
    (hw : HasDerivAt w w' s) : HasDerivAt (fun s => v s ⬝ᵥ w s) (v' ⬝ᵥ w s + v s ⬝ᵥ w') s := by
  refine (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_pi.1 hv i).fun_mul (hasDerivAt_pi.1 hw i)).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  rfl

/-- **The derivative of LayerNorm** along a curve is `lnDir`. -/
theorem hasDerivAt_lnRow {ε : ℝ} (hε : 0 < ε) {f : ℝ → d → ℝ} {f' : d → ℝ}
    (hf : HasDerivAt f f' s) : HasDerivAt (fun s => lnRow ε (f s)) (lnDir ε (f s) f') s :=
  (((contDiff_lnRow_of (n := 1) hε contDiff_id).differentiable one_ne_zero
    (f s)).hasFDerivAt).comp_hasDerivAt s hf

/-- **The derivative of attention weights** along a curve of the scores is `softmaxDir`. -/
theorem hasDerivAt_softmaxRow (sees : Q → Prop) [DecidablePred sees] {z : ℝ → Q → ℝ} {z' : Q → ℝ}
    (hz : HasDerivAt z z' s) : HasDerivAt (fun s => softmaxRow sees (z s))
      (softmaxDir (softmaxRow sees (z s)) z') s := by
  refine hasDerivAt_pi.2 fun q => ?_
  by_cases hq : sees q
  · have hD := softmax_den_pos hq (z s)
    -- the derivative of the denominator
    have h1 : HasDerivAt (fun s => ∑ q', if sees q' then Real.exp (z s q') else 0)
        (∑ q', if sees q' then Real.exp (z s q') * z' q' else 0) s := by
      refine HasDerivAt.fun_sum fun q' _ => ?_
      by_cases hq' : sees q'
      · simp only [hq', ite_true]
        exact (hasDerivAt_pi.1 hz q').exp
      · simp only [hq', ite_false]
        exact hasDerivAt_const _ _
    -- the mean of the derivatives of the scores
    have h2 : ∑ p, softmaxRow sees (z s) p * z' p
        = (∑ q', if sees q' then Real.exp (z s q') * z' q' else 0)
          / ∑ q', if sees q' then Real.exp (z s q') else 0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : sees p
      · simp only [softmaxRow, hp, ite_true]
        ring
      · simp only [softmaxRow, hp, ite_false, zero_mul, zero_div]
    have h3 := ((hasDerivAt_pi.1 hz q).exp).fun_div h1 hD.ne'
    have h4 : (fun s => softmaxRow sees (z s) q)
        = fun s => Real.exp (z s q) / ∑ q', if sees q' then Real.exp (z s q') else 0 := by
      funext s
      simp only [softmaxRow, hq, ite_true]
    rw [h4]
    refine h3.congr_deriv ?_
    rw [softmaxDir, h2]
    simp only [softmaxRow, hq, ite_true]
    field_simp
  · simp only [softmaxDir, softmaxRow, hq, ite_false, zero_mul]
    exact hasDerivAt_const _ _

end Curves

/-! ### Layers at given numbers -/

section Layers

variable (θ η : N.Wts)

/-- What an attention layer reads at the hidden states `h`: `N(h P) ⊙ s`. -/
noncomputable def attRead (Λ : Layout) (t : ℝ) (h : Fin Λ.n → Fin N.d → ℝ) (q : Fin Λ.n) :
    Fin N.d → ℝ := lnRow N.ε (h q) * scale θ 0 (time Λ t q)

/-- What a SwiGLU layer reads at the hidden state `h` of a token with the timestep `t`:
`N(h P) ⊙ s'`. -/
noncomputable def mlpRead (t : ℝ) (h : Fin N.d → ℝ) : Fin N.d → ℝ := lnRow N.ε h * scale θ 2 t

/-- **The output of the attention layer** of the block `b` at one token, for the attention weights
`π i q` that it gives to the tokens `q` in the head `i`, and the rows `v` that the layer reads. -/
noncomputable def heads (b : Fin N.B) {Q : Type*} [Fintype Q] (π : Fin N.H → Q → ℝ)
    (v : Q → Fin N.d → ℝ) : Fin N.d → ℝ :=
  ∑ i, ∑ q, π i q • headOut θ b i (v q)

/-- **The output of the SwiGLU layer** of the block `b` at the row `v`, with the numbers `y_j` in
the place of `1/(1 + e^{-v c_j})`: `∑_j y_j (v c_j) (v e_j) a_j`. -/
noncomputable def units (b : Fin N.B) (y : Fin N.hid → ℝ) (v : Fin N.d → ℝ) : Fin N.d → ℝ :=
  ∑ j, (y j * (v ⬝ᵥ (mGate θ b)ᵀ j) * (v ⬝ᵥ (mValue θ b)ᵀ j)) • mOutput θ b j

/-- The readout: `(N(h P) ⊙ s'') D`. -/
noncomputable def out (t : ℝ) (h : Fin N.d → ℝ) : Fin N.dOut → ℝ :=
  (lnRow N.ε h * scale θ 4 t) ᵥ* mD θ

/-! ### Their derivatives -/

/-- The derivative of the pathway `φ(t)`. -/
noncomputable def φDir (t : ℝ) : Fin N.d → ℝ :=
  pathwayDir N.ω (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ))
    (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA η, mB η)) t

/-- The derivative of `φ(t) M_k`, and of the scale `1 + φ(t) M_k`. -/
noncomputable def modDir (k : Fin 5) (t : ℝ) : Fin N.d → ℝ := φDir θ η t ᵥ* mM θ k + φ θ t ᵥ* mM η k

/-- The derivative of the gate `tanh(φ(t) M_k)`. -/
noncomputable def gatesDir (k : Fin 5) (t : ℝ) : Fin N.d → ℝ :=
  fun j => (1 - Real.tanh (mod θ k t j) ^ 2) * modDir θ η k t j

/-- The argument of the activation in the text projection. -/
noncomputable def textArg (c : Fin N.text → ℝ) : Fin N.d → ℝ :=
  (rmsRow N.εt c * fun a => θ (.gain a)) ᵥ* mT₁ θ

/-- Its derivative. -/
noncomputable def textArgDir (c : Fin N.text → ℝ) : Fin N.d → ℝ :=
  (rmsRow N.εt c * fun a => η (.gain a)) ᵥ* mT₁ θ
    + (rmsRow N.εt c * fun a => θ (.gain a)) ᵥ* mT₁ η

/-- The derivative of the embedded row of a text token. -/
noncomputable def textRowDir (c : Fin N.text → ℝ) : Fin N.d → ℝ :=
  (fun i => deriv N.act (textArg θ c i) * textArgDir θ η c i) ᵥ* mT₂ θ
    + (fun i => N.act (textArg θ c i)) ᵥ* mT₂ η

/-- The derivative of the embedded rows. -/
noncomputable def rowsDir (Λ : Layout) (u : Tokens N Λ.n) (r : Fin Λ.n) : Fin N.d → ℝ :=
  if Λ.kind r = .text then textRowDir θ η (u r).1 else imageRow η (u r).2

/-- The derivative of what an attention layer reads, for hidden states that move along `h'`. -/
noncomputable def attReadDir (Λ : Layout) (t : ℝ) (h h' : Fin Λ.n → Fin N.d → ℝ) (q : Fin Λ.n) :
    Fin N.d → ℝ :=
  lnDir N.ε (h q) (h' q) * scale θ 0 (time Λ t q) + lnRow N.ε (h q) * modDir θ η 0 (time Λ t q)

/-- The derivative of what a SwiGLU layer reads. -/
noncomputable def mlpReadDir (t : ℝ) (h h' : Fin N.d → ℝ) : Fin N.d → ℝ :=
  lnDir N.ε h h' * scale θ 2 t + lnRow N.ε h * modDir θ η 2 t

/-- The derivative of `v W_{V,i} W_{O,i}`, for a row that moves along `v'`. -/
noncomputable def headDir (b : Fin N.B) (i : Fin N.H) (v v' : Fin N.d → ℝ) : Fin N.d → ℝ :=
  (v' ᵥ* mWV θ b i + v ᵥ* mWV η b i) ᵥ* mWO θ b i + (v ᵥ* mWV θ b i) ᵥ* mWO η b i

/-- The derivative of the score that the token `r` gives to the token `q`, for rows that move along
`v'`. -/
noncomputable def scoreDir (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    (v v' : Fin Λ.n → Fin N.d → ℝ) (r q : Fin Λ.n) : ℝ :=
  fderiv ℝ (fun p : ScoreWts (Fin N.d) N.Head × (Fin N.d → ℝ) × (Fin N.d → ℝ) =>
      qkScore N.εq (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r))) p.1 p.2.1 p.2.2)
    (scoreWts θ b i, v r, v q) (scoreWts η b i, v' r, v' q) / Real.sqrt (2 * N.p : ℕ)

/-- **The derivative of `heads`,** for attention weights that move along `π'` and rows that move
along `v'`. -/
noncomputable def headsDir (b : Fin N.B) {Q : Type*} [Fintype Q] (π π' : Fin N.H → Q → ℝ)
    (v v' : Q → Fin N.d → ℝ) : Fin N.d → ℝ :=
  ∑ i, ∑ q, (π i q • headDir θ η b i (v q) (v' q) + π' i q • headOut θ b i (v q))

/-- **The derivative of `units`,** for numbers `y_j` that move along `y'_j` and a row that moves
along `v'`. -/
noncomputable def unitsDir (b : Fin N.B) (y y' : Fin N.hid → ℝ) (v v' : Fin N.d → ℝ) :
    Fin N.d → ℝ :=
  ∑ j, ((y' j * (v ⬝ᵥ (mGate θ b)ᵀ j) * (v ⬝ᵥ (mValue θ b)ᵀ j)
        + y j * (v' ⬝ᵥ (mGate θ b)ᵀ j + v ⬝ᵥ (mGate η b)ᵀ j) * (v ⬝ᵥ (mValue θ b)ᵀ j)
        + y j * (v ⬝ᵥ (mGate θ b)ᵀ j) * (v' ⬝ᵥ (mValue θ b)ᵀ j + v ⬝ᵥ (mValue η b)ᵀ j))
          • mOutput θ b j
      + (y j * (v ⬝ᵥ (mGate θ b)ᵀ j) * (v ⬝ᵥ (mValue θ b)ᵀ j)) • mOutput η b j)

/-- The derivative of the argument `v c_j` of the gate. -/
noncomputable def gateArgDir (b : Fin N.B) (v v' : Fin N.d → ℝ) (j : Fin N.hid) : ℝ :=
  v' ⬝ᵥ (mGate θ b)ᵀ j + v ⬝ᵥ (mGate η b)ᵀ j

/-- **The derivative of the readout,** for a hidden state that moves along `h'`. -/
noncomputable def outDir (t : ℝ) (h h' : Fin N.d → ℝ) : Fin N.dOut → ℝ :=
  (lnDir N.ε h h' * scale θ 4 t + lnRow N.ε h * modDir θ η 4 t) ᵥ* mD θ
    + (lnRow N.ε h * scale θ 4 t) ᵥ* mD η

end Layers

/-! ### The derivative of the network -/

section Network

variable (θ η : N.Wts) (Λ : Layout) (t : ℝ)

/-- The attention weights of the block `b` at the hidden states `h`. -/
noncomputable def attWeights (b : Fin N.B) (h : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) (i : Fin N.H) :
    Fin Λ.n → ℝ :=
  softmaxRow (Λ.sees r) (score θ Λ b i (attRead θ Λ t h) r)

/-- The numbers `1/(1 + e^{-v c_j})` of the SwiGLU layer of the block `b` at the row `v`. -/
noncomputable def gateNums (b : Fin N.B) (v : Fin N.d → ℝ) (j : Fin N.hid) : ℝ :=
  Real.sigmoid (v ⬝ᵥ (mGate θ b)ᵀ j)

/-- The derivative of an attention layer with its skip connection. -/
noncomputable def stepAttentionDir (b : Fin N.B) (h h' : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    Fin N.d → ℝ :=
  h' r + headsDir θ η b (attWeights θ Λ t b h r)
      (fun i => softmaxDir (attWeights θ Λ t b h r i)
        (scoreDir θ η Λ b i (attRead θ Λ t h) (attReadDir θ η Λ t h h') r))
      (attRead θ Λ t h) (attReadDir θ η Λ t h h') * gates θ 1 (time Λ t r)
    + heads θ b (attWeights θ Λ t b h r) (attRead θ Λ t h) * gatesDir θ η 1 (time Λ t r)

/-- The derivative of a SwiGLU layer with its skip connection. -/
noncomputable def stepSwigluDir (b : Fin N.B) (h h' : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    Fin N.d → ℝ :=
  h' r + unitsDir θ η b (gateNums θ b (mlpRead θ (time Λ t r) (h r)))
      (fun j => gateNums θ b (mlpRead θ (time Λ t r) (h r)) j
        * (1 - gateNums θ b (mlpRead θ (time Λ t r) (h r)) j)
        * gateArgDir θ η b (mlpRead θ (time Λ t r) (h r))
          (mlpReadDir θ η (time Λ t r) (h r) (h' r)) j)
      (mlpRead θ (time Λ t r) (h r)) (mlpReadDir θ η (time Λ t r) (h r) (h' r))
        * gates θ 3 (time Λ t r)
    + units θ b (gateNums θ b (mlpRead θ (time Λ t r) (h r))) (mlpRead θ (time Λ t r) (h r))
        * gatesDir θ η 3 (time Λ t r)

/-- **The derivative of the hidden states** after `b` blocks. -/
noncomputable def hiddenDir (u : Tokens N Λ.n) (r₀ : Fin Λ.n) :
    (b : ℕ) → b ≤ N.B → Fin Λ.n → Fin N.d → ℝ
  | 0, _ => rowsDir θ η Λ u
  | b + 1, hb => stepSwigluDir θ η Λ t ⟨b, hb⟩
      (stepAttention θ Λ t ⟨b, hb⟩ (hidden θ (input Λ u t r₀) b (Nat.le_of_succ_le hb)))
      (stepAttentionDir θ η Λ t ⟨b, hb⟩ (hidden θ (input Λ u t r₀) b (Nat.le_of_succ_le hb))
        (hiddenDir u r₀ b (Nat.le_of_succ_le hb)))

/-- An attention layer is `heads` at its attention weights. -/
theorem stepAttention_eq (b : Fin N.B) (h : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    stepAttention θ Λ t b h r = h r
      + heads θ b (attWeights θ Λ t b h r) (attRead θ Λ t h) * gates θ 1 (time Λ t r) := rfl

/-- A SwiGLU layer is `units` at the numbers of its gates. -/
theorem stepSwiglu_eq (b : Fin N.B) (h : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    stepSwiglu θ Λ t b h r = h r
      + units θ b (gateNums θ b (mlpRead θ (time Λ t r) (h r))) (mlpRead θ (time Λ t r) (h r))
        * gates θ 3 (time Λ t r) := by
  have h1 : ∀ z : ℝ, Skips.silu z = Real.sigmoid z * z := fun z => by
    rw [Skips.silu, Real.sigmoid_def, div_eq_mul_inv, mul_comm]
  show h r + swiglu θ b (mlpRead θ (time Λ t r) (h r)) * gates θ 3 (time Λ t r) = _
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1]
  rfl

end Network

/-! ### The network is smooth in the weights and the hidden states -/

section NetworkSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {Θ : E → N.Wts}

/-- The weights `A` and `B`, as weights of a pathway without biases, are linear in all weights. -/
private def pathLin (N : Design) : N.Wts →ₗ[ℝ] PathWts (Fin N.R) (Fin N.d) (Fin N.d) :=
  noBias (Fin N.R) (Fin N.d) (Fin N.d) ∘ₗ
    { toFun := fun θ : N.Wts => (mA θ, mB θ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The weights in a score are linear in all weights. -/
private def scoreLin (b : Fin N.B) (i : Fin N.H) : N.Wts →ₗ[ℝ] ScoreWts (Fin N.d) N.Head where
  toFun θ := scoreWts θ b i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The output `φ(t)` of the pathway is smooth in the weights. -/
theorem contDiff_φ_of (hΘ : ContDiff ℝ n Θ) (t : ℝ) : ContDiff ℝ n fun x => φ (Θ x) t :=
  ((contDiff_pathway N.ω t).of_le le_top).comp ((contDiff_linear (pathLin N)).comp hΘ)

/-- The rows `φ(t) M_k` are smooth in the weights. -/
theorem contDiff_mod_of (hΘ : ContDiff ℝ n Θ) (k : Fin 5) (t : ℝ) :
    ContDiff ℝ n fun x => mod (Θ x) k t :=
  contDiff_vecMul_of (contDiff_φ_of hΘ t) fun i j => contDiff_pi.1 hΘ (.M k i j)

/-- The scales are smooth in the weights. -/
theorem contDiff_scale_of (hΘ : ContDiff ℝ n Θ) (k : Fin 5) (t : ℝ) :
    ContDiff ℝ n fun x => scale (Θ x) k t :=
  contDiff_pi.2 fun j => contDiff_const.add (contDiff_pi.1 (contDiff_mod_of hΘ k t) j)

/-- The gates are smooth in the weights. -/
theorem contDiff_gates_of (hΘ : ContDiff ℝ n Θ) (k : Fin 5) (t : ℝ) :
    ContDiff ℝ n fun x => gates (Θ x) k t :=
  contDiff_pi.2 fun j => (Skips.analyticOnNhd_tanh.contDiff (n := n)).comp
    (contDiff_pi.1 (contDiff_mod_of hΘ k t) j)

/-- The embedded rows are smooth in the weights. -/
theorem contDiff_embed_of (hact : ContDiff ℝ n N.act) (hΘ : ContDiff ℝ n Θ) (z : Input N) :
    ContDiff ℝ n fun x => embed (Θ x) z := by
  refine contDiff_pi.2 fun r => ?_
  by_cases hr : z.Λ.kind r = .text
  · simp only [embed, hr, ite_true]
    refine contDiff_vecMul_of (contDiff_pi.2 fun i => hact.comp ?_) fun i j =>
      contDiff_pi.1 hΘ (.T₂ i j)
    exact contDiff_pi.1 (contDiff_vecMul_of (M := fun x => mT₁ (Θ x))
      (contDiff_const.mul (contDiff_pi.2 fun a => contDiff_pi.1 hΘ (.gain a)))
      fun a j => contDiff_pi.1 hΘ (.T₁ a j)) i
  · simp only [embed, hr, ite_false]
    exact contDiff_vecMul_of contDiff_const fun a j => contDiff_pi.1 hΘ (.E a j)

/-- The output of a head at a row is smooth in the weights and the row. -/
theorem contDiff_headOut_of (hΘ : ContDiff ℝ n Θ) (b : Fin N.B) (i : Fin N.H)
    {v : E → Fin N.d → ℝ} (hv : ContDiff ℝ n v) : ContDiff ℝ n fun x => headOut (Θ x) b i (v x) :=
  contDiff_vecMul_of (contDiff_vecMul_of hv fun a y => contDiff_pi.1 hΘ (.WV b i a y))
    fun y a => contDiff_pi.1 hΘ (.WO b i y a)

/-- The scores are smooth in the weights and the rows. -/
theorem contDiff_score_of (hεq : 0 < N.εq) (hΘ : ContDiff ℝ n Θ) (Λ : Layout) (b : Fin N.B)
    (i : Fin N.H) {v : E → Fin Λ.n → Fin N.d → ℝ} (hv : ContDiff ℝ n v) (r q : Fin Λ.n) :
    ContDiff ℝ n fun x => score (Θ x) Λ b i (v x) r q :=
  ((contDiff_qkScore hεq _).comp (((contDiff_linear (scoreLin b i)).comp hΘ).prodMk
    ((contDiff_pi.1 hv r).prodMk (contDiff_pi.1 hv q)))).div_const _

/-- **An attention layer** with its skip connection is smooth in the weights and the states. -/
theorem contDiff_stepAttention_of (hε : 0 < N.ε) (hεq : 0 < N.εq) (hΘ : ContDiff ℝ n Θ)
    (Λ : Layout) (t : ℝ) (b : Fin N.B) {h : E → Fin Λ.n → Fin N.d → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun x => stepAttention (Θ x) Λ t b (h x) := by
  have hv : ContDiff ℝ n fun x => attRead (Θ x) Λ t (h x) := contDiff_pi.2 fun q =>
    (contDiff_lnRow_of hε (contDiff_pi.1 hh q)).mul (contDiff_scale_of hΘ 0 _)
  refine contDiff_pi.2 fun r => (contDiff_pi.1 hh r).add
    (ContDiff.mul (ContDiff.sum fun i _ => ContDiff.sum fun q _ => ?_) (contDiff_gates_of hΘ 1 _))
  exact (contDiff_pi.1 (contDiff_softmaxRow_of _ (contDiff_pi.2 fun q =>
    contDiff_score_of hεq hΘ Λ b i hv r q)) q).smul
      (contDiff_headOut_of hΘ b i (contDiff_pi.1 hv q))

/-- **A SwiGLU layer** with its skip connection is smooth in the weights and the states. -/
theorem contDiff_stepSwiglu_of (hε : 0 < N.ε) (hΘ : ContDiff ℝ n Θ)
    (Λ : Layout) (t : ℝ) (b : Fin N.B) {h : E → Fin Λ.n → Fin N.d → ℝ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun x => stepSwiglu (Θ x) Λ t b (h x) := by
  refine contDiff_pi.2 fun r => (contDiff_pi.1 hh r).add
    (ContDiff.mul (ContDiff.sum fun j _ => ?_) (contDiff_gates_of hΘ 3 _))
  have hv : ContDiff ℝ n fun x => mlpRead (Θ x) (time Λ t r) (h x r) :=
    (contDiff_lnRow_of hε (contDiff_pi.1 hh r)).mul (contDiff_scale_of hΘ 2 _)
  refine ContDiff.smul (ContDiff.mul ((Skips.analyticOnNhd_silu.contDiff (n := n)).comp ?_) ?_)
    (contDiff_pi.2 fun a => contDiff_pi.1 hΘ (.output b j a))
  · exact contDiff_dotProduct_of hv (contDiff_pi.2 fun a => contDiff_pi.1 hΘ (.gate b a j))
  · exact contDiff_dotProduct_of hv (contDiff_pi.2 fun a => contDiff_pi.1 hΘ (.value b a j))

/-- **The hidden states** are smooth in the weights. -/
theorem contDiff_hidden_of (hε : 0 < N.ε) (hεq : 0 < N.εq) (hact : ContDiff ℝ n N.act)
    (hΘ : ContDiff ℝ n Θ) (z : Input N) (b : ℕ) (hb : b ≤ N.B) :
    ContDiff ℝ n fun x => hidden (Θ x) z b hb := by
  induction b with
  | zero => exact contDiff_embed_of hact hΘ z
  | succ b ih =>
    exact contDiff_stepSwiglu_of hε hΘ z.Λ z.t ⟨b, hb⟩
      (contDiff_stepAttention_of hε hεq hΘ z.Λ z.t ⟨b, hb⟩ (ih (Nat.le_of_succ_le hb)))

/-- **The output** is smooth in the weights. -/
theorem contDiff_eval_of (hε : 0 < N.ε) (hεq : 0 < N.εq) (hact : ContDiff ℝ n N.act)
    (hΘ : ContDiff ℝ n Θ) (z : Input N) : ContDiff ℝ n fun x => eval (Θ x) z :=
  contDiff_vecMul_of ((contDiff_lnRow_of hε
    (contDiff_pi.1 (contDiff_hidden_of hε hεq hact hΘ z N.B le_rfl) z.r)).mul
      (contDiff_scale_of hΘ 4 z.t)) fun a o => contDiff_pi.1 hΘ (.D a o)

end NetworkSmooth

/-! ### The derivatives of the layers along a curve of weights and hidden states -/

section NetworkCurves

variable {Θ : ℝ → N.Wts} {η : N.Wts} {s : ℝ}

/-- The derivative of `φ(t)` along a curve of weights. -/
theorem hasDerivAt_φ (hΘ : HasDerivAt Θ η s) (t : ℝ) :
    HasDerivAt (fun s => φ (Θ s) t) (φDir (Θ s) η t) s := by
  have h1 := ((contDiff_pathway N.ω t).differentiable (by simp)
    (pathLin N (Θ s))).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_linear (pathLin N) hΘ)
  exact h1.congr_deriv (fderiv_pathway N.ω t _ _)

/-- The derivative of `φ(t) M_k` along a curve of weights. -/
theorem hasDerivAt_mod (hΘ : HasDerivAt Θ η s) (k : Fin 5) (t : ℝ) :
    HasDerivAt (fun s => mod (Θ s) k t) (modDir (Θ s) η k t) s :=
  hasDerivAt_vecMul (M := fun s => mM (Θ s) k) (M' := mM η k) (hasDerivAt_φ hΘ t) fun i j =>
    hasDerivAt_pi.1 hΘ (.M k i j)

/-- The derivative of a scale along a curve of weights. -/
theorem hasDerivAt_scale (hΘ : HasDerivAt Θ η s) (k : Fin 5) (t : ℝ) :
    HasDerivAt (fun s => scale (Θ s) k t) (modDir (Θ s) η k t) s :=
  hasDerivAt_pi.2 fun j => (hasDerivAt_pi.1 (hasDerivAt_mod hΘ k t) j).const_add 1

/-- The derivative of a gate along a curve of weights. -/
theorem hasDerivAt_gates (hΘ : HasDerivAt Θ η s) (k : Fin 5) (t : ℝ) :
    HasDerivAt (fun s => gates (Θ s) k t) (gatesDir (Θ s) η k t) s :=
  hasDerivAt_pi.2 fun j => (Skips.hasDerivAt_tanh _).comp s
    (hasDerivAt_pi.1 (hasDerivAt_mod hΘ k t) j)

/-- The derivative of the embedded rows along a curve of weights. -/
theorem hasDerivAt_rows (hact : Differentiable ℝ N.act) (hΘ : HasDerivAt Θ η s) (Λ : Layout)
    (u : Tokens N Λ.n) : HasDerivAt (fun s => rows (Θ s) Λ u) (rowsDir (Θ s) η Λ u) s := by
  refine hasDerivAt_pi.2 fun r => ?_
  by_cases hr : Λ.kind r = .text
  · simp only [rows, rowsDir, hr, ite_true]
    -- the argument of the activation
    have h0 : HasDerivAt (fun s => rmsRow N.εt (u r).1 * fun a => Θ s (.gain a))
        (rmsRow N.εt (u r).1 * fun a => η (.gain a)) s :=
      hasDerivAt_pi.2 fun a => (hasDerivAt_pi.1 hΘ (.gain a)).const_mul _
    have h1 : HasDerivAt (fun s => textArg (Θ s) (u r).1) (textArgDir (Θ s) η (u r).1) s :=
      hasDerivAt_vecMul (M := fun s => mT₁ (Θ s)) (M' := mT₁ η) h0 fun a j =>
        hasDerivAt_pi.1 hΘ (.T₁ a j)
    have h2 : HasDerivAt (fun s i => N.act (textArg (Θ s) (u r).1 i))
        (fun i => deriv N.act (textArg (Θ s) (u r).1 i) * textArgDir (Θ s) η (u r).1 i) s :=
      hasDerivAt_pi.2 fun i => (hact _).hasDerivAt.comp s (hasDerivAt_pi.1 h1 i)
    exact hasDerivAt_vecMul (M := fun s => mT₂ (Θ s)) (M' := mT₂ η) h2 fun i j =>
      hasDerivAt_pi.1 hΘ (.T₂ i j)
  · simp only [rows, rowsDir, hr, ite_false]
    refine (hasDerivAt_vecMul (M := fun s => mE (Θ s)) (M' := mE η)
      (hasDerivAt_const s (u r).2) fun a j => hasDerivAt_pi.1 hΘ (.E a j)).congr_deriv ?_
    rw [zero_vecMul, zero_add]
    rfl

/-- The derivative of the output of a head along a curve of weights and rows. -/
theorem hasDerivAt_headOut (hΘ : HasDerivAt Θ η s) (b : Fin N.B) (i : Fin N.H)
    {v : ℝ → Fin N.d → ℝ} {v' : Fin N.d → ℝ} (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => headOut (Θ s) b i (v s)) (headDir (Θ s) η b i (v s) v') s :=
  hasDerivAt_vecMul (M := fun s => mWO (Θ s) b i) (M' := mWO η b i)
    (hasDerivAt_vecMul (M := fun s => mWV (Θ s) b i) (M' := mWV η b i) hv fun a y =>
      hasDerivAt_pi.1 hΘ (.WV b i a y)) fun y a => hasDerivAt_pi.1 hΘ (.WO b i y a)

/-- The derivative of the scores along a curve of weights and rows. -/
theorem hasDerivAt_score (hεq : 0 < N.εq) (hΘ : HasDerivAt Θ η s) (Λ : Layout) (b : Fin N.B)
    (i : Fin N.H) {v : ℝ → Fin Λ.n → Fin N.d → ℝ} {v' : Fin Λ.n → Fin N.d → ℝ}
    (hv : HasDerivAt v v' s) (r : Fin Λ.n) :
    HasDerivAt (fun s => score (Θ s) Λ b i (v s) r) (scoreDir (Θ s) η Λ b i (v s) v' r) s := by
  refine hasDerivAt_pi.2 fun q => HasDerivAt.div_const ?_ _
  -- the weights and the two rows move along a curve
  have h1 : HasDerivAt (fun s => (scoreWts (Θ s) b i, v s r, v s q))
      (scoreWts η b i, v' r, v' q) s :=
    (hasDerivAt_linear (scoreLin b i) hΘ).prodMk
      ((hasDerivAt_pi.1 hv r).prodMk (hasDerivAt_pi.1 hv q))
  have h2 := (contDiff_qkScore (d := Fin N.d) (n := 1) hεq
    (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r)))).differentiable one_ne_zero
      (scoreWts (Θ s) b i, v s r, v s q)
  exact h2.hasFDerivAt.comp_hasDerivAt s h1

/-- **The derivative of the sum of the heads** along a curve of weights, attention weights and rows.
-/
theorem hasDerivAt_heads (hΘ : HasDerivAt Θ η s) (b : Fin N.B) {Q : Type*} [Fintype Q]
    {π : ℝ → Fin N.H → Q → ℝ} {π' : Fin N.H → Q → ℝ}
    (hπ : ∀ i, HasDerivAt (fun s => π s i) (π' i) s)
    {v : ℝ → Q → Fin N.d → ℝ} {v' : Q → Fin N.d → ℝ} (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => heads (Θ s) b (π s) (v s))
      (headsDir (Θ s) η b (π s) π' (v s) v') s :=
  HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun q _ =>
    (hasDerivAt_pi.1 (hπ i) q).fun_smul (hasDerivAt_headOut hΘ b i (hasDerivAt_pi.1 hv q))

/-- The derivative of the argument of a gate along a curve of weights and rows. -/
theorem hasDerivAt_gateArg (hΘ : HasDerivAt Θ η s) (b : Fin N.B) {v : ℝ → Fin N.d → ℝ}
    {v' : Fin N.d → ℝ} (hv : HasDerivAt v v' s) (j : Fin N.hid) :
    HasDerivAt (fun s => v s ⬝ᵥ (mGate (Θ s) b)ᵀ j) (gateArgDir (Θ s) η b (v s) v' j) s :=
  hasDerivAt_dotProduct (w := fun s => (mGate (Θ s) b)ᵀ j) (w' := (mGate η b)ᵀ j) hv
    (hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 hΘ (.gate b a j))

/-- **The derivative of the sum of the hidden units** along a curve of weights, numbers `y_j` and
rows. -/
theorem hasDerivAt_units (hΘ : HasDerivAt Θ η s) (b : Fin N.B) {y : ℝ → Fin N.hid → ℝ}
    {y' : Fin N.hid → ℝ} (hy : HasDerivAt y y' s) {v : ℝ → Fin N.d → ℝ} {v' : Fin N.d → ℝ}
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => units (Θ s) b (y s) (v s)) (unitsDir (Θ s) η b (y s) y' (v s) v') s := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 : HasDerivAt (fun s => v s ⬝ᵥ (mValue (Θ s) b)ᵀ j)
      (v' ⬝ᵥ (mValue (Θ s) b)ᵀ j + v s ⬝ᵥ (mValue η b)ᵀ j) s :=
    hasDerivAt_dotProduct (w := fun s => (mValue (Θ s) b)ᵀ j) (w' := (mValue η b)ᵀ j) hv
      (hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 hΘ (.value b a j))
  have h2 : HasDerivAt (fun s => mOutput (Θ s) b j) (mOutput η b j) s :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 hΘ (.output b j a)
  refine ((((hasDerivAt_pi.1 hy j).fun_mul (hasDerivAt_gateArg hΘ b hv j)).fun_mul
    h1).fun_smul h2).congr_deriv ?_
  rw [add_comm]
  congr 2
  simp only [gateArgDir]
  ring

/-- **The derivative of an attention layer** with its skip connection. -/
theorem hasDerivAt_stepAttention (hε : 0 < N.ε) (hεq : 0 < N.εq) (hΘ : HasDerivAt Θ η s)
    (Λ : Layout) (t : ℝ) (b : Fin N.B) {h : ℝ → Fin Λ.n → Fin N.d → ℝ} {h' : Fin Λ.n → Fin N.d → ℝ}
    (hh : HasDerivAt h h' s) : HasDerivAt (fun s => stepAttention (Θ s) Λ t b (h s))
      (stepAttentionDir (Θ s) η Λ t b (h s) h') s := by
  have hv : HasDerivAt (fun s => attRead (Θ s) Λ t (h s)) (attReadDir (Θ s) η Λ t (h s) h') s :=
    hasDerivAt_pi.2 fun q => (hasDerivAt_lnRow hε (hasDerivAt_pi.1 hh q)).fun_mul
      (hasDerivAt_scale hΘ 0 _)
  refine hasDerivAt_pi.2 fun r => ?_
  refine ((hasDerivAt_pi.1 hh r).fun_add ((hasDerivAt_heads hΘ b (fun i =>
    hasDerivAt_softmaxRow (Λ.sees r) (hasDerivAt_score hεq hΘ Λ b i hv r)) hv).fun_mul
      (hasDerivAt_gates hΘ 1 (time Λ t r)))).congr_deriv ?_
  rw [← add_assoc]
  rfl

/-- **The derivative of a SwiGLU layer** with its skip connection. -/
theorem hasDerivAt_stepSwiglu (hε : 0 < N.ε) (hΘ : HasDerivAt Θ η s)
    (Λ : Layout) (t : ℝ) (b : Fin N.B) {h : ℝ → Fin Λ.n → Fin N.d → ℝ} {h' : Fin Λ.n → Fin N.d → ℝ}
    (hh : HasDerivAt h h' s) : HasDerivAt (fun s => stepSwiglu (Θ s) Λ t b (h s))
      (stepSwigluDir (Θ s) η Λ t b (h s) h') s := by
  refine hasDerivAt_pi.2 fun r => ?_
  have hv : HasDerivAt (fun s => mlpRead (Θ s) (time Λ t r) (h s r))
      (mlpReadDir (Θ s) η (time Λ t r) (h s r) (h' r)) s :=
    (hasDerivAt_lnRow hε (hasDerivAt_pi.1 hh r)).fun_mul (hasDerivAt_scale hΘ 2 _)
  have hy : HasDerivAt (fun s => gateNums (Θ s) b (mlpRead (Θ s) (time Λ t r) (h s r))) _ s :=
    hasDerivAt_pi.2 fun j => (Real.hasDerivAt_sigmoid _).comp s (hasDerivAt_gateArg hΘ b hv j)
  simp only [stepSwiglu_eq]
  refine ((hasDerivAt_pi.1 hh r).fun_add ((hasDerivAt_units hΘ b hy hv).fun_mul
      (hasDerivAt_gates hΘ 3 (time Λ t r)))).congr_deriv ?_
  rw [← add_assoc]
  rfl

/-- **The derivative of the hidden states** along a curve of weights. -/
theorem hasDerivAt_hidden (hε : 0 < N.ε) (hεq : 0 < N.εq) (hact : Differentiable ℝ N.act)
    (hΘ : HasDerivAt Θ η s) (Λ : Layout) (t : ℝ) (u : Tokens N Λ.n) (r₀ : Fin Λ.n) (b : ℕ)
    (hb : b ≤ N.B) : HasDerivAt (fun s => hidden (Θ s) (input Λ u t r₀) b hb)
      (hiddenDir (Θ s) η Λ t u r₀ b hb) s := by
  induction b with
  | zero => exact hasDerivAt_rows hact hΘ Λ u
  | succ b ih =>
    exact hasDerivAt_stepSwiglu hε hΘ Λ t ⟨b, hb⟩
      (hasDerivAt_stepAttention hε hεq hΘ Λ t ⟨b, hb⟩ (ih (Nat.le_of_succ_le hb)))

/-- **The derivative of the readout** along a curve of weights and hidden states. -/
theorem hasDerivAt_out (hε : 0 < N.ε) (hΘ : HasDerivAt Θ η s) (t : ℝ) {h : ℝ → Fin N.d → ℝ}
    {h' : Fin N.d → ℝ} (hh : HasDerivAt h h' s) :
    HasDerivAt (fun s => out (Θ s) t (h s)) (outDir (Θ s) η t (h s) h') s :=
  hasDerivAt_vecMul (M := fun s => mD (Θ s)) (M' := mD η)
    ((hasDerivAt_lnRow hε hh).fun_mul (hasDerivAt_scale hΘ 4 t)) fun a o =>
      hasDerivAt_pi.1 hΘ (.D a o)

end NetworkCurves

/-! ### The condition for a flat readout -/

section Readout

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `P P = P` for the matrix `P` that subtracts the mean. -/
private theorem centering_mul_self : centering d * centering d = centering d := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact Subsingleton.elim _ _
  · have hd0 : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    -- the square of the all-ones matrix is `d` times this matrix
    have h1 : (Matrix.of fun _ _ => 1 : Matrix d d ℝ) * (Matrix.of fun _ _ => 1)
        = (Fintype.card d : ℝ) • Matrix.of fun _ _ => 1 := by
      ext i j
      simp [Matrix.mul_apply]
    rw [centering, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hd0, mul_one, sub_self, sub_zero]

/-- LayerNorm is RMSNorm of the centered row. -/
theorem lnRow_eq_centering (ε : ℝ) (h : d → ℝ) : lnRow ε h = rmsRow ε (h ᵥ* centering d) := by
  refine congrArg (rmsRow ε) (funext fun j => ?_)
  rw [centering, vecMul_sub, vecMul_one, vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_inv_mul]
  simp [vecMul, dotProduct]

/-- **The derivative of LayerNorm in closed form:** with the centered rows `y = h P`, `y' = h' P`
and `q = ‖y‖²/d + ε`, it is `(y' - (⟨y, y'⟩ / (d q)) y) / √q`. -/
theorem lnDir_eq {ε : ℝ} (hε : 0 < ε) (h h' : d → ℝ) :
    lnDir ε h h' = (Real.sqrt ((h ᵥ* centering d) ⬝ᵥ (h ᵥ* centering d)
        / (Fintype.card d : ℝ) + ε))⁻¹ • (h' ᵥ* centering d
      - ((h ᵥ* centering d) ⬝ᵥ (h' ᵥ* centering d) / (Fintype.card d : ℝ)
        / ((h ᵥ* centering d) ⬝ᵥ (h ᵥ* centering d) / (Fintype.card d : ℝ) + ε))
          • (h ᵥ* centering d)) := by
  set y := h ᵥ* centering d with hy
  set y' := h' ᵥ* centering d with hy'
  have hq := rms_pos hε y
  have hs := Real.sqrt_pos.2 hq
  -- the row and the centered row move along lines
  have h0 : h + (0 : ℝ) • h' = h := by rw [zero_smul, add_zero]
  have h0' : y + (0 : ℝ) • y' = y := by rw [zero_smul, add_zero]
  have hline : ∀ v v' : d → ℝ, HasDerivAt (fun s : ℝ => v + s • v') v' 0 := fun v v' =>
    (((hasDerivAt_id (0 : ℝ)).smul_const v').const_add v).congr_deriv (one_smul ℝ v')
  have h1 := hasDerivAt_lnRow hε (hline h h')
  simp only [h0] at h1
  -- the number under the root
  have h2 : HasDerivAt (fun s : ℝ => (y + s • y') ⬝ᵥ (y + s • y') / (Fintype.card d : ℝ) + ε)
      (2 * (y ⬝ᵥ y') / (Fintype.card d : ℝ)) 0 := by
    refine (((hasDerivAt_dotProduct (hline y y') (hline y y')).div_const _).add_const
      ε).congr_deriv ?_
    rw [h0', dotProduct_comm y' y, two_mul]
  have h3 := ((h2.sqrt (by rw [h0']; exact hq.ne')).fun_inv (by rw [h0']; exact hs.ne')).fun_smul
    (hline y y')
  have h4 : (fun s : ℝ => lnRow ε (h + s • h')) = fun s : ℝ =>
      (Real.sqrt ((y + s • y') ⬝ᵥ (y + s • y') / (Fintype.card d : ℝ) + ε))⁻¹ • (y + s • y') := by
    funext s
    rw [lnRow_eq_centering, add_vecMul, smul_vecMul]
    rfl
  rw [h4] at h1
  rw [h1.unique h3, h0', Real.sq_sqrt hq.le, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

end Readout

section Network

variable (θ η : N.Wts) (Λ : Layout) (t : ℝ)

/-- **The output is analytic in the weights.** -/
theorem analyticOnNhd_eval (hε : 0 < N.ε) (hεq : 0 < N.εq) (hact : AnalyticOnNhd ℝ N.act Set.univ)
    (z : Input N) : AnalyticOnNhd ℝ (fun θ : N.Wts => eval θ z) Set.univ := by
  exact (contDiff_eval_of (Θ := fun θ => θ) hε hεq hact.contDiff contDiff_id z).analyticOnNhd

/-- **The derivative of the network** along the direction `η`. -/
theorem hasDerivAt_eval (hε : 0 < N.ε) (hεq : 0 < N.εq) (hact : Differentiable ℝ N.act)
    (u : Tokens N Λ.n) (r : Fin Λ.n) :
    HasDerivAt (fun s : ℝ => eval (θ + s • η) (input Λ u t r))
      (outDir θ η t (hidden θ (input Λ u t r) N.B le_rfl r) (hiddenDir θ η Λ t u r N.B le_rfl r))
      0 := by
  have h0 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  have hline : HasDerivAt (fun s : ℝ => θ + s • η) η 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ).congr_deriv (one_smul ℝ η)
  have h1 := hasDerivAt_out hε hline t
    (hasDerivAt_pi.1 (hasDerivAt_hidden hε hεq hact hline Λ t u r N.B le_rfl) r)
  simp only [h0] at h1
  exact h1

/-- **The derivative of the readout vanishes** if and only if `NormFlat` holds for the centered
rows, the matrix `P [s''] D` and its derivative. -/
theorem outDir_eq_zero_iff (hε : 0 < N.ε) (hd : 0 < N.d) (h h' : Fin N.d → ℝ) :
    outDir θ η t h h' = 0 ↔ NormFlat (N.d * N.ε)
      (centering (Fin N.d) * diagonal (scale θ 4 t) * mD θ)
      (centering (Fin N.d) * (diagonal (modDir θ η 4 t) * mD θ + diagonal (scale θ 4 t) * mD η))
      (h ᵥ* centering (Fin N.d)) (h' ᵥ* centering (Fin N.d)) := by
  have hdR : (0 : ℝ) < N.d := Nat.cast_pos.2 hd
  rw [outDir, lnDir_eq hε, lnRow_eq_centering, rmsRow, Fintype.card_fin, NormFlat]
  -- the products with `P` and the diagonal matrices
  have hP : ∀ x : Fin N.d → ℝ, (x ᵥ* centering (Fin N.d)) ᵥ* centering (Fin N.d)
      = x ᵥ* centering (Fin N.d) := fun x => by rw [vecMul_vecMul, centering_mul_self]
  have hS : ∀ x c : Fin N.d → ℝ, x ᵥ* diagonal c = x * c := fun x c =>
    funext fun j => vecMul_diagonal _ _ _
  simp only [vecMul_add, ← vecMul_vecMul, Matrix.mul_add, ← Matrix.mul_assoc, hP, hS]
  set y := h ᵥ* centering (Fin N.d)
  set y' := h' ᵥ* centering (Fin N.d)
  have hq := rms_pos hε y
  rw [Fintype.card_fin] at hq
  have hs := Real.sqrt_pos.2 hq
  set q := y ⬝ᵥ y / (N.d : ℝ) + N.ε with hqdef
  have hdq : y ⬝ᵥ y + N.d * N.ε = N.d * q := by
    rw [hqdef]
    field_simp
  rw [hdq]
  simp only [smul_mul_assoc, sub_mul, smul_vecMul, sub_vecMul, add_vecMul, ← smul_add]
  rw [smul_eq_zero, or_iff_right (inv_ne_zero hs.ne'), ← sub_eq_zero (a := _ • (_ + _))]
  have h1 : (N.d * q) • ((y' * scale θ 4 t) ᵥ* mD θ + ((y * modDir θ η 4 t) ᵥ* mD θ
        + (y * scale θ 4 t) ᵥ* mD η)) - (y ⬝ᵥ y') • ((y * scale θ 4 t) ᵥ* mD θ)
      = (N.d * q) • ((y' * scale θ 4 t) ᵥ* mD θ
        - (y ⬝ᵥ y' / N.d / q) • ((y * scale θ 4 t) ᵥ* mD θ) + (y * modDir θ η 4 t) ᵥ* mD θ
        + (y * scale θ 4 t) ᵥ* mD η) := by
    have h2 : (N.d * q) * (y ⬝ᵥ y' / N.d / q) = y ⬝ᵥ y' := by field_simp
    simp only [smul_add, smul_sub, smul_smul, h2]
    abel
  rw [h1, smul_eq_zero, or_iff_right (mul_pos hdR hq).ne']

end Network

end Diffusion.Qwen21.Design
