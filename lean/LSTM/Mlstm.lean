import HyperLatent.General.Families
import HyperLatent.General.Generic
import HyperLatent.Networks.Dense
import LinearHybrid.General.Analytic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The mLSTM layer of xLSTM 7B: Proposition 4

Paper, equation (6): "Every head computes a query `q_t` and a key `k_t` in `ℝ^{1 × d_k}` and a value
`u_t ∈ ℝ^{1 × d_v}` from `v_t`, with matrices `W_Q`, `W_K` and `W_V`. It keeps a matrix in the
place of the cells, with `C_0 = 0` and `ν_0 = 0`: `C_t = f_t C_{t-1} + i_t k_tᵀ u_t`,
`ν_t = f_t ν_{t-1} + i_t k_t`, `m_t = o_t ⊙ γ ⊙ N̄(q_t C_t / max(|q_t ν_tᵀ|, 1))`, with one forget
gate `f_t` and one input gate `i_t` per head, output gates `o_t` and trained gains `γ` for every
channel, and a normalization `N̄` that first subtracts the mean. A matrix `W_O` writes the outputs
of all heads." Appendix A: "In the mLSTM layer of xLSTM 7B the input gates are exponential
functions, and the forget and output gates are sigmoids. We take biases only for the input and
forget gates, which gives the published number of parameters (Appendix F). The query is divided by
`√d_k`, and the arguments `e` of the input and forget gates pass through the soft cap
`15 tanh(e/15)`."

**Proposition 4** (Symmetries of an mLSTM layer): "The following maps leave an mLSTM layer of xLSTM
7B unchanged, for each head, every invertible matrix `K`, every column `w ∈ ℝ^{d × 1}` and every
number `λ ≠ 0`: (i) `W_Q ↦ W_Q K` and `W_K ↦ W_K K^{-T}`; (ii) `W_V ↦ W_V + w 1`, with the row `1`
of ones; (iii) `γ_j ↦ λ γ_j` and `ω ↦ ω/λ` for the row `ω` of `W_O` that it multiplies. With `H`
heads and `d_k ≤ d` they make `H (d_k² + d + d_v)` parameters redundant."

* `mlstm`: the layer.
* `mlstm_changeKeys`, `mlstm_shiftValues`, `mlstm_scaleGains`: the maps (i), (ii) and (iii), for all
  heads and channels at once.
* `generically_mlstm_symmetries`: at generic weights the velocities of the curves of weights that
  these maps give form a space of dimension `H (d_k² + d + d_v)`.
* `ae_funDimOf_mlstm_le`: so the functional dimension of the layer is at most `Params` minus this
  number, at almost all weights.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable (d H K V : Type) [Fintype d] [Fintype H] [Fintype K] [Fintype V]

/-- **The weights of an mLSTM layer** with the heads `H`, keys of width `K` and values of width `V`:
`W_Q`, `W_K` and `W_V`; the matrix and the bias of the input gates and of the forget gates; the
matrix of the output gates, which have no bias; the gains; and `W_O`. -/
def MlstmWts : Type :=
  (Matrix d (H × K) ℝ × Matrix d (H × K) ℝ × Matrix d (H × V) ℝ)
    × (Matrix d H ℝ × (H → ℝ)) × (Matrix d H ℝ × (H → ℝ)) × Matrix d (H × V) ℝ
      × (H × V → ℝ) × Matrix (H × V) d ℝ

section Instances

noncomputable instance : NormedAddCommGroup (MlstmWts d H K V) :=
  inferInstanceAs (NormedAddCommGroup
    ((Matrix d (H × K) ℝ × Matrix d (H × K) ℝ × Matrix d (H × V) ℝ)
    × (Matrix d H ℝ × (H → ℝ)) × (Matrix d H ℝ × (H → ℝ)) × Matrix d (H × V) ℝ
      × (H × V → ℝ) × Matrix (H × V) d ℝ))

noncomputable instance : NormedSpace ℝ (MlstmWts d H K V) :=
  inferInstanceAs (NormedSpace ℝ ((Matrix d (H × K) ℝ × Matrix d (H × K) ℝ × Matrix d (H × V) ℝ)
    × (Matrix d H ℝ × (H → ℝ)) × (Matrix d H ℝ × (H → ℝ)) × Matrix d (H × V) ℝ
      × (H × V → ℝ) × Matrix (H × V) d ℝ))

instance : FiniteDimensional ℝ (MlstmWts d H K V) :=
  inferInstanceAs (FiniteDimensional ℝ
    ((Matrix d (H × K) ℝ × Matrix d (H × K) ℝ × Matrix d (H × V) ℝ)
    × (Matrix d H ℝ × (H → ℝ)) × (Matrix d H ℝ × (H → ℝ)) × Matrix d (H × V) ℝ
      × (H × V → ℝ) × Matrix (H × V) d ℝ))

noncomputable instance : MeasurableSpace (MlstmWts d H K V) := borel _

instance : BorelSpace (MlstmWts d H K V) := ⟨rfl⟩

end Instances

variable {d H K V}

/-- The soft cap of the arguments of the input and forget gates. -/
noncomputable def softCap (e : ℝ) : ℝ := 15 * Real.tanh (e / 15)

/-- **The memory of a head** before the first token and after every token: the matrix `C_t` and the
row `ν_t`, from the keys `k`, the values `u`, the input gates `i` and the forget gates `f`. -/
noncomputable def mlstmMemory {T : ℕ} (k : Fin T → K → ℝ) (u : Fin T → V → ℝ) (i f : Fin T → ℝ) :
    Fin (T + 1) → Matrix K V ℝ × (K → ℝ) :=
  Fin.induction (0, 0) fun t s => (f t • s.1 + i t • vecMulVec (k t) (u t), f t • s.2 + i t • k t)

/-- The mean of a row. -/
noncomputable def mean (y : V → ℝ) : ℝ := (∑ l, y l) / Fintype.card V

/-- **The normalization `N̄`** of the outputs of a head: it subtracts the mean and divides by the
standard deviation, with a constant `ε`. -/
noncomputable def centredNorm (ε : ℝ) (y : V → ℝ) : V → ℝ :=
  fun j => (y j - mean y) / Real.sqrt ((∑ l, (y l - mean y) ^ 2) / Fintype.card V + ε)

/-- **The outputs of a head** `N̄(q_t C_t / max(|q_t ν_tᵀ|, 1))`, from its queries `q`, keys `k`,
values `u`, input gates `i` and forget gates `f`. -/
noncomputable def headOut (ε : ℝ) {T : ℕ} (q k : Fin T → K → ℝ) (u : Fin T → V → ℝ)
    (i f : Fin T → ℝ) (t : Fin T) : V → ℝ :=
  let S := mlstmMemory k u i f t.succ
  centredNorm ε fun j => (q t ᵥ* S.1) j / max |q t ⬝ᵥ S.2| 1

/-- **The mLSTM layer** of equation (6). Its rows are the outputs `m_t W_O`, for `T` tokens with the
inputs `v_t`. -/
noncomputable def mlstm (ε : ℝ) {T : ℕ} (w : MlstmWts d H K V) (v : Matrix (Fin T) d ℝ) :
    Matrix (Fin T) d ℝ :=
  let q : H → Fin T → K → ℝ := fun h t l => (v * w.1.1) t (h, l) / Real.sqrt (Fintype.card K)
  let k : H → Fin T → K → ℝ := fun h t l => (v * w.1.2.1) t (h, l)
  let u : H → Fin T → V → ℝ := fun h t j => (v * w.1.2.2) t (h, j)
  let i : H → Fin T → ℝ := fun h t => Real.exp (softCap ((v * w.2.1.1) t h + w.2.1.2 h))
  let f : H → Fin T → ℝ := fun h t => Real.sigmoid (softCap ((v * w.2.2.1.1) t h + w.2.2.1.2 h))
  let o : Fin T → H × V → ℝ := fun t c => Real.sigmoid ((v * w.2.2.2.1) t c)
  (Matrix.of fun t c => o t c * w.2.2.2.2.1 c
    * headOut ε (q c.1) (k c.1) (u c.1) (i c.1) (f c.1) t c.2) * w.2.2.2.2.2

/-- The map (i): `W_Q ↦ W_Q G_h` and `W_K ↦ W_K G_h^{-T}` for every head `h`. -/
noncomputable def changeKeys [DecidableEq K] (G : H → Matrix K K ℝ) (w : MlstmWts d H K V) :
    MlstmWts d H K V :=
  ((Matrix.of fun a c => ∑ l, w.1.1 a (c.1, l) * G c.1 l c.2,
    Matrix.of fun a c => ∑ l, w.1.2.1 a (c.1, l) * ((G c.1)⁻¹)ᵀ l c.2, w.1.2.2), w.2)

/-- The map (ii): `W_V ↦ W_V + a_h 1` for every head `h`, with a column `a_h`. -/
def shiftValues (a : Matrix d H ℝ) (w : MlstmWts d H K V) : MlstmWts d H K V :=
  ((w.1.1, w.1.2.1, w.1.2.2 + Matrix.of fun l c => a l c.1), w.2)

/-- The map (iii): `γ_c ↦ λ_c γ_c` and `ω ↦ ω/λ_c` for the row `ω` of `W_O` that it multiplies. -/
noncomputable def scaleGains (s : H × V → ℝ) (w : MlstmWts d H K V) : MlstmWts d H K V :=
  (w.1, w.2.1, w.2.2.1, w.2.2.2.1, fun c => s c * w.2.2.2.2.1 c,
    Matrix.of fun c l => w.2.2.2.2.2 c l / s c)

/-! ### The three maps -/

omit [Fintype V] in
/-- Helper: the memory after a change of basis of the keys. -/
private theorem mlstmMemory_changeKeys (A : Matrix K K ℝ) {T : ℕ} (k : Fin T → K → ℝ)
    (u : Fin T → V → ℝ) (i f : Fin T → ℝ) (t : Fin (T + 1)) :
    mlstmMemory (fun t => k t ᵥ* A) u i f t
      = (Aᵀ * (mlstmMemory k u i f t).1, (mlstmMemory k u i f t).2 ᵥ* A) := by
  induction t using Fin.induction with
  | zero => exact Prod.ext (Matrix.mul_zero _).symm (Matrix.zero_vecMul _).symm
  | succ t ih =>
    show (f t • (mlstmMemory (fun t => k t ᵥ* A) u i f t.castSucc).1
        + i t • vecMulVec (k t ᵥ* A) (u t),
      f t • (mlstmMemory (fun t => k t ᵥ* A) u i f t.castSucc).2 + i t • (k t ᵥ* A)) = _
    rw [ih]
    refine Prod.ext ?_ ?_
    · show f t • (Aᵀ * (mlstmMemory k u i f t.castSucc).1) + i t • vecMulVec (k t ᵥ* A) (u t)
        = Aᵀ * (f t • (mlstmMemory k u i f t.castSucc).1 + i t • vecMulVec (k t) (u t))
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      congr 2
      refine Matrix.ext fun a b => ?_
      simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, vecMul, dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    · show f t • ((mlstmMemory k u i f t.castSucc).2 ᵥ* A) + i t • (k t ᵥ* A)
        = (f t • (mlstmMemory k u i f t.castSucc).2 + i t • k t) ᵥ* A
      rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul]

omit [Fintype K] [Fintype V] in
/-- Helper: the memory after a number `a_t` is added to all entries of the value `u_t`: a multiple
of the row of ones is added to every row of `C_t`. -/
private theorem mlstmMemory_shiftValues {T : ℕ} (k : Fin T → K → ℝ) (u : Fin T → V → ℝ)
    (i f a : Fin T → ℝ) (t : Fin (T + 1)) : ∃ b : K → ℝ,
      mlstmMemory k (fun t j => u t j + a t) i f t
        = ((mlstmMemory k u i f t).1 + Matrix.of fun l _ => b l, (mlstmMemory k u i f t).2) := by
  induction t using Fin.induction with
  | zero => exact ⟨0, Prod.ext (Matrix.ext fun _ _ => (add_zero _).symm) rfl⟩
  | succ t ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨fun l => f t * b l + i t * (k t l * a t), ?_⟩
    show (f t • (mlstmMemory k (fun t j => u t j + a t) i f t.castSucc).1
        + i t • vecMulVec (k t) (fun j => u t j + a t),
      f t • (mlstmMemory k (fun t j => u t j + a t) i f t.castSucc).2 + i t • k t) = _
    rw [hb]
    refine Prod.ext (Matrix.ext fun l j => ?_) rfl
    show f t * ((mlstmMemory k u i f t.castSucc).1 l j + b l) + i t * (k t l * (u t j + a t))
      = f t * (mlstmMemory k u i f t.castSucc).1 l j + i t * (k t l * u t j)
        + (f t * b l + i t * (k t l * a t))
    ring

/-- Helper: the normalization does not see a number that is added to all entries. -/
private theorem centredNorm_add (ε : ℝ) (y : V → ℝ) (b : ℝ) :
    centredNorm ε (fun j => y j + b) = centredNorm ε y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact funext fun j => isEmptyElim j
  have h1 : mean (fun j => y j + b) = mean y + b := by
    have h2 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [mean, mean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ h2]
  refine funext fun j => ?_
  simp only [centredNorm, h1, add_sub_add_right_eq_sub]

/-- Helper: a change of basis of the queries and keys keeps the outputs of a head. -/
private theorem headOut_changeKeys [DecidableEq K] (ε : ℝ) {T : ℕ} {G : Matrix K K ℝ}
    (hG : IsUnit G.det) (q k : Fin T → K → ℝ) (u : Fin T → V → ℝ) (i f : Fin T → ℝ) :
    headOut ε (fun t => q t ᵥ* G) (fun t => k t ᵥ* (G⁻¹)ᵀ) u i f = headOut ε q k u i f := by
  refine funext fun t => ?_
  have h2 : ∀ (q : K → ℝ) (C : Matrix K V ℝ), (q ᵥ* G) ᵥ* (G⁻¹ * C) = q ᵥ* C := by
    intro q C
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
  have h3 : ∀ q ν : K → ℝ, (q ᵥ* G) ⬝ᵥ (ν ᵥ* (G⁻¹)ᵀ) = q ⬝ᵥ ν := by
    intro q ν
    rw [Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one]
  simp only [headOut, mlstmMemory_changeKeys, Matrix.transpose_transpose, h2, h3]

/-- Helper: numbers that are added to all entries of the values keep the outputs of a head. -/
private theorem headOut_shiftValues (ε : ℝ) {T : ℕ} (q k : Fin T → K → ℝ) (u : Fin T → V → ℝ)
    (i f a : Fin T → ℝ) : headOut ε q k (fun t j => u t j + a t) i f = headOut ε q k u i f := by
  refine funext fun t => ?_
  obtain ⟨b, hb⟩ := mlstmMemory_shiftValues k u i f a t.succ
  simp only [headOut, hb]
  rw [← centredNorm_add ε (fun j => (q t ᵥ* (mlstmMemory k u i f t.succ).1) j
    / max |q t ⬝ᵥ (mlstmMemory k u i f t.succ).2| 1)
      ((q t ⬝ᵥ b) / max |q t ⬝ᵥ (mlstmMemory k u i f t.succ).2| 1)]
  refine congrArg (centredNorm ε) (funext fun j => ?_)
  rw [Matrix.vecMul_add, Pi.add_apply, add_div]
  rfl

/-- **Proposition 4 (i).** -/
theorem mlstm_changeKeys [DecidableEq K] (ε : ℝ) {T : ℕ} {G : H → Matrix K K ℝ}
    (hG : ∀ h, IsUnit (G h).det) (w : MlstmWts d H K V) (v : Matrix (Fin T) d ℝ) :
    mlstm ε (changeKeys G w) v = mlstm ε w v := by
  -- the products of an input with a matrix that is multiplied by `B_h` for every head `h`
  have key : ∀ (W : Matrix d (H × K) ℝ) (B : H → Matrix K K ℝ) (h : H) (t : Fin T) (l : K),
      (v * Matrix.of fun a (c : H × K) => ∑ l, W a (c.1, l) * B c.1 l c.2) t (h, l)
        = ((fun l => (v * W) t (h, l)) ᵥ* B h) l := by
    intro W B h t l
    simp only [Matrix.mul_apply, Matrix.of_apply, vecMul, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- the queries and the keys of the head `h`
  have hk : ∀ h, (fun (t : Fin T) (l : K) => (v * (changeKeys G w).1.2.1) t (h, l))
      = fun t => (fun l => (v * w.1.2.1) t (h, l)) ᵥ* ((G h)⁻¹)ᵀ := fun h =>
    funext fun t => funext fun l => key w.1.2.1 (fun h => ((G h)⁻¹)ᵀ) h t l
  have hq : ∀ h, (fun (t : Fin T) (l : K) => (v * (changeKeys G w).1.1) t (h, l)
      / Real.sqrt (Fintype.card K))
        = fun t => (fun l => (v * w.1.1) t (h, l) / Real.sqrt (Fintype.card K)) ᵥ* G h := by
    refine fun h => funext fun t => funext fun l => ?_
    refine (congrArg (· / Real.sqrt (Fintype.card K)) (key w.1.1 G h t l)).trans ?_
    simp only [vecMul, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine congrArg (· * w.2.2.2.2.2) (Matrix.ext fun t c => ?_)
  refine congrArg (Real.sigmoid ((v * w.2.2.2.1) t c) * w.2.2.2.2.1 c * ·) ?_
  have h1 := headOut_changeKeys ε (hG c.1)
    (fun t l => (v * w.1.1) t (c.1, l) / Real.sqrt (Fintype.card K))
    (fun t l => (v * w.1.2.1) t (c.1, l)) (fun t j => (v * w.1.2.2) t (c.1, j))
    (fun t => Real.exp (softCap ((v * w.2.1.1) t c.1 + w.2.1.2 c.1)))
    (fun t => Real.sigmoid (softCap ((v * w.2.2.1.1) t c.1 + w.2.2.1.2 c.1)))
  rw [← hk, ← hq] at h1
  exact congrFun (congrFun h1 t) c.2

/-- **Proposition 4 (ii).** -/
theorem mlstm_shiftValues (ε : ℝ) {T : ℕ} (a : Matrix d H ℝ) (w : MlstmWts d H K V)
    (v : Matrix (Fin T) d ℝ) : mlstm ε (shiftValues a w) v = mlstm ε w v := by
  -- the values of the head `h` with the numbers that are added
  have hu : ∀ h, (fun (t : Fin T) (j : V) => (v * (shiftValues a w).1.2.2) t (h, j))
      = fun t j => (v * w.1.2.2) t (h, j) + (v * a) t h := by
    refine fun h => funext fun t => funext fun j => ?_
    show (v * (w.1.2.2 + Matrix.of fun l (c : H × V) => a l c.1)) t (h, j) = _
    rw [Matrix.mul_add]
    rfl
  refine congrArg (· * w.2.2.2.2.2) (Matrix.ext fun t c => ?_)
  refine congrArg (Real.sigmoid ((v * w.2.2.2.1) t c) * w.2.2.2.2.1 c * ·) ?_
  have h1 := headOut_shiftValues ε
    (fun t l => (v * w.1.1) t (c.1, l) / Real.sqrt (Fintype.card K))
    (fun t l => (v * w.1.2.1) t (c.1, l)) (fun t j => (v * w.1.2.2) t (c.1, j))
    (fun t => Real.exp (softCap ((v * w.2.1.1) t c.1 + w.2.1.2 c.1)))
    (fun t => Real.sigmoid (softCap ((v * w.2.2.1.1) t c.1 + w.2.2.1.2 c.1)))
    (fun t => (v * a) t c.1)
  rw [← hu] at h1
  exact congrFun (congrFun h1 t) c.2

/-- **Proposition 4 (iii).** -/
theorem mlstm_scaleGains (ε : ℝ) {T : ℕ} {s : H × V → ℝ} (hs : ∀ c, s c ≠ 0)
    (w : MlstmWts d H K V) (v : Matrix (Fin T) d ℝ) :
    mlstm ε (scaleGains s w) v = mlstm ε w v := by
  refine Matrix.ext fun t l => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ∀ x y : ℝ, x * (s c * w.2.2.2.2.1 c) * y * (w.2.2.2.2.2 c l / s c)
      = x * w.2.2.2.2.1 c * y * w.2.2.2.2.2 c l := fun x y => by
    have h2 := hs c
    field_simp
  exact h1 _ _

/-! ### The count -/

/-- Helper: the change of basis `exp (s E)`, with the inverse `exp (-s E)`. -/
private theorem isUnit_det_exp [DecidableEq K] (E : Matrix K K ℝ) (s : ℝ) :
    IsUnit (NormedSpace.exp (s • E)).det ∧
      (NormedSpace.exp (s • E))⁻¹ = NormedSpace.exp (s • -E) := by
  have h1 : NormedSpace.exp (s • E) * NormedSpace.exp (s • -E) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _
      (((Commute.refl E).neg_right.smul_left s).smul_right s), smul_neg, add_neg_cancel,
      NormedSpace.exp_zero]
  exact ⟨Matrix.isUnit_det_of_right_inverse h1, Matrix.inv_eq_right_inv h1⟩

/-- Helper: the derivative at `0` of an entry of `exp (s E)`. It only sees the topology, so it can
be computed with the operator norm, under which matrices form a Banach algebra. -/
private theorem hasDerivAt_exp_entry [DecidableEq K] (E : Matrix K K ℝ) (a b : K) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • E) a b) (E a b) 0 := by
  have h := open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const (𝕂 := ℝ) E (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h' : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • E)) E 0 := h
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h' a) b

variable (d H K V) in
/-- **The directions of the three maps:** a matrix `E_h` for every head, for the map (i) with
`exp (s E_h)`; a column `a_h` for every head, for the map (ii) with `s a_h`; and a number `λ_c` for
every channel, for the map (iii) with `exp (s λ_c)`. -/
abbrev MlstmDirs : Type := (H → Matrix K K ℝ) × Matrix d H ℝ × (H × V → ℝ)

/-- **The curve of weights** that belongs to a direction of the three maps. -/
noncomputable def mlstmCurve [DecidableEq K] (w : MlstmWts d H K V) (x : MlstmDirs d H K V)
    (s : ℝ) : MlstmWts d H K V :=
  scaleGains (fun c => Real.exp (s * x.2.2 c))
    (shiftValues (s • x.2.1) (changeKeys (fun h => NormedSpace.exp (s • x.1 h)) w))

/-- **The velocity of the curve** at `s = 0`, a linear function of the direction. -/
noncomputable def mlstmVelocity (w : MlstmWts d H K V) :
    MlstmDirs d H K V →ₗ[ℝ] MlstmWts d H K V where
  toFun x := ((Matrix.of fun a c => ∑ l, w.1.1 a (c.1, l) * x.1 c.1 l c.2,
      Matrix.of fun a c => -∑ l, w.1.2.1 a (c.1, l) * x.1 c.1 c.2 l,
      Matrix.of fun l c => x.2.1 l c.1),
    0, 0, 0, fun c => x.2.2 c * w.2.2.2.2.1 c, Matrix.of fun c l => -(w.2.2.2.2.2 c l * x.2.2 c))
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext (add_zero _).symm (Prod.ext
      (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext ?_ ?_))))
    · refine Matrix.ext fun a c => ?_
      show ∑ l, w.1.1 a (c.1, l) * (x.1 c.1 l c.2 + y.1 c.1 l c.2) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    · refine Matrix.ext fun a c => ?_
      show -∑ l, w.1.2.1 a (c.1, l) * (x.1 c.1 c.2 l + y.1 c.1 c.2 l) = _
      simp only [mul_add, Finset.sum_add_distrib, neg_add]
      rfl
    · rfl
    · exact funext fun c => add_mul _ _ _
    · refine Matrix.ext fun c l => ?_
      show -(w.2.2.2.2.2 c l * (x.2.2 c + y.2.2 c)) = _
      rw [mul_add, neg_add]
      rfl
  map_smul' r x := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext (smul_zero _).symm (Prod.ext
      (smul_zero _).symm (Prod.ext (smul_zero _).symm (Prod.ext ?_ ?_))))
    · refine Matrix.ext fun a c => ?_
      show ∑ l, w.1.1 a (c.1, l) * (r * x.1 c.1 l c.2) = r * ∑ l, w.1.1 a (c.1, l) * x.1 c.1 l c.2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · refine Matrix.ext fun a c => ?_
      show -∑ l, w.1.2.1 a (c.1, l) * (r * x.1 c.1 c.2 l)
        = r * -∑ l, w.1.2.1 a (c.1, l) * x.1 c.1 c.2 l
      rw [mul_neg, Finset.mul_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · rfl
    · exact funext fun c => mul_assoc _ _ _
    · refine Matrix.ext fun c l => ?_
      show -(w.2.2.2.2.2 c l * (r * x.2.2 c)) = r * -(w.2.2.2.2.2 c l * x.2.2 c)
      ring

/-- Along its curves the layer computes the same outputs, for every input. -/
theorem mlstm_mlstmCurve [DecidableEq K] (ε : ℝ) {T : ℕ} (w : MlstmWts d H K V)
    (x : MlstmDirs d H K V) (s : ℝ) (v : Matrix (Fin T) d ℝ) :
    mlstm ε (mlstmCurve w x s) v = mlstm ε w v := by
  rw [mlstmCurve, mlstm_scaleGains ε fun c => (Real.exp_pos _).ne', mlstm_shiftValues,
    mlstm_changeKeys ε fun h => (isUnit_det_exp _ s).1]

omit [Fintype d] [Fintype H] [Fintype V] in
/-- The curve starts at the weights `w`. -/
theorem mlstmCurve_zero [DecidableEq K] (w : MlstmWts d H K V) (x : MlstmDirs d H K V) :
    mlstmCurve w x 0 = w := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (Prod.ext ?_ ?_))))
  · refine Matrix.ext fun a c => ?_
    show ∑ l, w.1.1 a (c.1, l) * NormedSpace.exp ((0 : ℝ) • x.1 c.1) l c.2 = w.1.1 a c
    simp [Matrix.one_apply]
  · refine Matrix.ext fun a c => ?_
    show ∑ l, w.1.2.1 a (c.1, l) * ((NormedSpace.exp ((0 : ℝ) • x.1 c.1))⁻¹)ᵀ l c.2 = w.1.2.1 a c
    simp [Matrix.one_apply]
  · refine Matrix.ext fun l c => ?_
    show w.1.2.2 l c + (0 : ℝ) * x.2.1 l c.1 = _
    rw [zero_mul, add_zero]
  · refine funext fun c => ?_
    show Real.exp (0 * x.2.2 c) * w.2.2.2.2.1 c = _
    rw [zero_mul, Real.exp_zero, one_mul]
  · refine Matrix.ext fun c l => ?_
    show w.2.2.2.2.2 c l / Real.exp (0 * x.2.2 c) = _
    rw [zero_mul, Real.exp_zero, div_one]

/-- The derivative of the curve at its start is the velocity. -/
theorem hasDerivAt_mlstmCurve [DecidableEq K] (w : MlstmWts d H K V) (x : MlstmDirs d H K V) :
    HasDerivAt (mlstmCurve w x) (mlstmVelocity w x) 0 := by
  -- the derivatives of the numbers `exp (s λ)`
  have hexp : ∀ r : ℝ, HasDerivAt (fun s : ℝ => Real.exp (s * r)) r 0 := fun r => by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const r).exp
    simpa using h
  refine HasDerivAt.prodMk (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
    ((hasDerivAt_const (0 : ℝ) w.2.1).prodMk ((hasDerivAt_const (0 : ℝ) w.2.2.1).prodMk
      ((hasDerivAt_const (0 : ℝ) w.2.2.2.1).prodMk (HasDerivAt.prodMk ?_ ?_))))
  · refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
    exact HasDerivAt.fun_sum fun l _ => (hasDerivAt_exp_entry (x.1 c.1) l c.2).const_mul _
  · refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
    have h1 : (fun s : ℝ => ∑ l, w.1.2.1 a (c.1, l) * ((NormedSpace.exp (s • x.1 c.1))⁻¹)ᵀ l c.2)
        = fun s => ∑ l, w.1.2.1 a (c.1, l) * NormedSpace.exp (s • -x.1 c.1) c.2 l := by
      refine funext fun s => ?_
      rw [(isUnit_det_exp (x.1 c.1) s).2]
      rfl
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (hasDerivAt_exp_entry (-x.1 c.1) c.2 l).const_mul (w.1.2.1 a (c.1, l))
    show HasDerivAt (fun s : ℝ => ∑ l, w.1.2.1 a (c.1, l)
      * ((NormedSpace.exp (s • x.1 c.1))⁻¹)ᵀ l c.2) _ 0
    rw [h1]
    refine h2.congr_deriv ?_
    show ∑ l, w.1.2.1 a (c.1, l) * -(x.1 c.1 c.2 l) = -∑ l, w.1.2.1 a (c.1, l) * x.1 c.1 c.2 l
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_neg _ _
  · refine hasDerivAt_pi.2 fun l => hasDerivAt_pi.2 fun c => ?_
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (x.2.1 l c.1)).const_add (w.1.2.2 l c)
    rw [one_mul] at h
    exact h
  · exact hasDerivAt_pi.2 fun c => (hexp (x.2.2 c)).mul_const (w.2.2.2.2.1 c)
  · refine hasDerivAt_pi.2 fun c => hasDerivAt_pi.2 fun l => ?_
    have h := (hexp (-x.2.2 c)).const_mul (w.2.2.2.2.2 c l)
    have h1 : (fun s : ℝ => w.2.2.2.2.2 c l / Real.exp (s * x.2.2 c))
        = fun s => w.2.2.2.2.2 c l * Real.exp (s * -x.2.2 c) := by
      refine funext fun s => ?_
      rw [mul_neg, Real.exp_neg, div_eq_mul_inv]
    show HasDerivAt (fun s : ℝ => w.2.2.2.2.2 c l / Real.exp (s * x.2.2 c)) _ 0
    rw [h1]
    exact h.congr_deriv (mul_neg _ _)

/-- At generic weights different directions have different velocities. -/
theorem generically_mlstmVelocity_injective [Nonempty V]
    (hK : Fintype.card K ≤ Fintype.card d) :
    Generically fun w : MlstmWts d H K V => Function.Injective (mlstmVelocity w) := by
  classical
  -- the matrix `W_Q` of every head has independent columns
  have h1 : ∀ h : H, Generically fun w : MlstmWts d H K V =>
      (Matrix.of fun a l => w.1.1 a (h, l) : Matrix d K ℝ).rank = Fintype.card K := by
    intro h
    let L : MlstmWts d H K V →ₗ[ℝ] Matrix d K ℝ :=
      { toFun := fun w => Matrix.of fun a l => w.1.1 a (h, l)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine (generically_rank_eq_card hK).comp_linearMap (LinearMap.toContinuousLinearMap L)
      fun M => ⟨((Matrix.of fun a c => M a c.2, 0, 0), 0), rfl⟩
  -- the gains are not zero
  have h2 : ∀ c : H × V, Generically fun w : MlstmWts d H K V => w.2.2.2.2.1 c ≠ 0 := by
    intro c
    let L : MlstmWts d H K V →ₗ[ℝ] ℝ :=
      { toFun := fun w => w.2.2.2.2.1 c
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨fun w => w.2.2.2.2.1 c, (LinearMap.toContinuousLinearMap L).analyticOnNhd Set.univ,
      ⟨(0, 0, 0, 0, fun _ => 1, 0), one_ne_zero⟩, fun w hw => hw⟩
  refine ((Generically.all h1).and (Generically.all h2)).mono fun w hw => ?_
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine Prod.ext (funext fun h => Matrix.ext fun l l' => ?_) (Prod.ext (Matrix.ext fun a h => ?_)
    (funext fun c => ?_))
  · -- the columns of `W_Q E_h` vanish
    have h3 : (Matrix.of fun a l => w.1.1 a (h, l) : Matrix d K ℝ) *ᵥ (fun l => x.1 h l l') = 0 :=
      funext fun a => congrFun (congrFun (congrArg (fun q => q.1.1) hx) a) (h, l')
    have h4 : Function.Injective (Matrix.of fun a l => w.1.1 a (h, l) : Matrix d K ℝ).mulVec :=
      Matrix.mulVec_injective_iff.2 (linearIndependent_iff_card_eq_finrank_span.2
        ((hw.1 h).symm.trans (Matrix.rank_eq_finrank_span_cols _)))
    exact congrFun (h4 (h3.trans (Matrix.mulVec_zero _).symm)) l
  · obtain ⟨j⟩ := ‹Nonempty V›
    exact congrFun (congrFun (congrArg (fun q => q.1.2.2) hx) a) (h, j)
  · have h3 : x.2.2 c * w.2.2.2.2.1 c = 0 := congrFun (congrArg (fun q => q.2.2.2.2.1) hx) c
    exact (mul_eq_zero.1 h3).resolve_right (hw.2 c)

/-- **Proposition 4, the count:** "With `H` heads and `d_k ≤ d` they make `H (d_k² + d + d_v)`
parameters redundant": at generic weights the velocities of the curves of weights that the three
maps give form a space of this dimension, and along these curves the outputs stay the same for every
input. -/
theorem generically_mlstm_symmetries [Nonempty V] (hK : Fintype.card K ≤ Fintype.card d) :
    Generically fun w : MlstmWts d H K V => ∃ U : Submodule ℝ (MlstmWts d H K V),
      Module.finrank ℝ U = Fintype.card H * (Fintype.card K ^ 2 + Fintype.card d + Fintype.card V)
        ∧ ∀ η ∈ U, ∃ c : ℝ → MlstmWts d H K V, c 0 = w ∧ HasDerivAt c η 0
          ∧ ∀ (s ε : ℝ) (T : ℕ) (v : Matrix (Fin T) d ℝ), mlstm ε (c s) v = mlstm ε w v := by
  classical
  refine (generically_mlstmVelocity_injective hK).mono fun w hw => ?_
  refine ⟨LinearMap.range (mlstmVelocity w), ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hw, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod]
    simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    ring
  · rintro _ ⟨x, rfl⟩
    exact ⟨mlstmCurve w x, mlstmCurve_zero w x, hasDerivAt_mlstmCurve w x,
      fun s ε T v => mlstm_mlstmCurve ε w x s v⟩

/-- **Redundant parameters from curves:** if every vector of a space `U` is the velocity at `p` of a
curve of parameters along which the family `F` stays the same, the functional dimension of `F` at
`p` is at most the number of parameters minus the dimension of `U`. The family need not be
differentiable. -/
theorem funDimOf_add_finrank_le_of_curves {P T dIn dOut : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype T] [Fintype dOut]
    (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P) (U : Submodule ℝ P)
    (hU : ∀ η ∈ U, ∃ c : ℝ → P, c 0 = p ∧ HasDerivAt c η 0 ∧ ∀ s x, F (c s) x = F p x) :
    Skips.funDimOf F p + Module.finrank ℝ U ≤ Module.finrank ℝ P := by
  have hle : Skips.funDimOf F p ≤ Module.finrank ℝ P - Module.finrank ℝ U := by
    refine csSup_le ⟨_, 0, fun i => i.elim0, rfl⟩ ?_
    rintro _ ⟨n, X, rfl⟩
    -- the outputs on the batch `X`, and their derivative
    let Φ : P → Fin n → Matrix T dOut ℝ := fun q i => F q (X i)
    have h1 : U ≤ LinearMap.ker (fderiv ℝ Φ p).toLinearMap := by
      intro η hη
      obtain ⟨c, hc0, hc, hF⟩ := hU η hη
      refine LinearMap.mem_ker.2 ?_
      show fderiv ℝ Φ p η = 0
      by_cases hd : DifferentiableAt ℝ Φ p
      · -- the outputs are constant along the curve
        have h2 : HasDerivAt (fun s => Φ (c s)) (fderiv ℝ Φ p η) 0 :=
          hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc hc0.symm
        have h3 : (fun s => Φ (c s)) = fun _ => Φ p :=
          funext fun s => funext fun i => hF s (X i)
        rw [h3] at h2
        exact h2.unique (hasDerivAt_const _ _)
      · rw [fderiv_zero_of_not_differentiableAt hd]
        rfl
    have h2 := Submodule.finrank_mono h1
    have h3 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ Φ p).toLinearMap
    show Module.finrank ℝ (LinearMap.range (fderiv ℝ Φ p).toLinearMap) ≤ _
    omega
  have h1 := Submodule.finrank_le U
  omega

/-- The number of parameters of the layer. -/
theorem finrank_mlstmWts : Module.finrank ℝ (MlstmWts d H K V) =
    Fintype.card d * (Fintype.card H * Fintype.card K) * 2
      + Fintype.card d * (Fintype.card H * Fintype.card V)
      + (Fintype.card d + 1) * Fintype.card H * 2
      + Fintype.card d * (Fintype.card H * Fintype.card V)
      + Fintype.card H * Fintype.card V * (1 + Fintype.card d) := by
  refine (Module.finrank_prod (R := ℝ) (M := Matrix d (H × K) ℝ × Matrix d (H × K) ℝ
    × Matrix d (H × V) ℝ) (M' := (Matrix d H ℝ × (H → ℝ)) × (Matrix d H ℝ × (H → ℝ))
      × Matrix d (H × V) ℝ × (H × V → ℝ) × Matrix (H × V) d ℝ)).trans ?_
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, mul_one]
  ring

/-- **Proposition 4:** the maps "make `H (d_k² + d + d_v)` parameters redundant": at almost all
weights of the layer its functional dimension is at most `Params` minus this number. -/
theorem ae_funDimOf_mlstm_le [Nonempty V] (ε : ℝ) (hK : Fintype.card K ≤ Fintype.card d) (T : ℕ)
    (μ : Measure (MlstmWts d H K V)) [μ.IsAddHaarMeasure] :
    ∀ᵐ w ∂μ, Skips.funDimOf (fun w (v : Matrix (Fin T) d ℝ) => mlstm ε w v) w
        + Fintype.card H * (Fintype.card K ^ 2 + Fintype.card d + Fintype.card V)
      ≤ Module.finrank ℝ (MlstmWts d H K V) := by
  filter_upwards [(generically_mlstm_symmetries hK).ae μ] with w hw
  obtain ⟨U, hU, h⟩ := hw
  rw [← hU]
  refine funDimOf_add_finrank_le_of_curves _ w U fun η hη => ?_
  obtain ⟨c, hc0, hc, hF⟩ := h η hη
  exact ⟨c, hc0, hc, fun s v => hF s ε T v⟩

end LSTM
