import LSTM.Cells.Lstm
import LSTM.Cells.Slstm
import LSTM.Cells.Gru
import LSTM.Words.Defs

/-!
# Layers whose derivative in the hidden state is injective everywhere

Paper, Appendix C.1, "The weights after the first layer": "For example, […] let the matrices `W_g`
and `R_g` and the peephole weights of all layers with a skip vanish, so that `ẏ = ḣ A` there. In a
layer without a skip let `W_o`, or `W_u` in a GRU layer, and `P` consist of a `d × d` identity block
and zeros, let its other matrices and the peephole weights vanish, and let the entries of `b_i`,
`b_f` and `b_z` be `1`. Then `ẏ_t` is `v̇_t` with its entries multiplied by positive numbers, plus a
term with `v̇_1` for `t = 2` in a GRU layer."

* `Cells.CanIgnore`: the cells have weights at which their outputs do not depend on the inputs.
* `Cells.CanPass`: they have weights at which, behind the projection `P` onto the cells `ι`, the
  derivative in the inputs is injective at all inputs.
* `cellBlock_everywhereRegular`: a layer with its skip then has weights at which the derivative in
  the hidden state is injective at every hidden state.
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-- The projection of `n` cells that writes the cells `ι` into the hidden state. -/
def pick [DecidableEq n] (ι : d → n) : Matrix n d ℝ := Matrix.of fun j k => if j = ι k then 1 else 0

/-- There are weights at which the outputs of the cells do not depend on their inputs. -/
def Cells.CanIgnore (C : Cells d n ρ) : Prop :=
  ∃ w : C.Wt, ∀ (K : Matrix n ρ ℝ) (v v' : Matrix (Fin 2) d ℝ), C.out 2 w K v = C.out 2 w K v'

/-- There are weights at which every motion of the inputs moves the outputs of the cells `ι`, at all
inputs. -/
def Cells.CanPass [DecidableEq n] (C : Cells d n ρ) (ι : d → n) : Prop :=
  ∃ w : C.Wt, ∀ (K : Matrix n ρ ℝ) (v : Matrix (Fin 2) d ℝ),
    Function.Injective fun v' => fderiv ℝ (C.out 2 w K) v v' * pick ι

/-! ### Helpers -/

omit [Fintype d] in
/-- The entries of a matrix behind the projection onto the cells `ι`. -/
private theorem mul_pick_apply [DecidableEq n] {T : Type} (M : Matrix T n ℝ) (ι : d → n)
    (t : T) (k : d) : (M * (pick ι : Matrix n d ℝ)) t k = M t (ι k) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ι k)]
  · show M t (ι k) * (if ι k = ι k then 1 else 0) = _
    rw [ite_eq_left rfl, mul_one]
  · intro j _ hj
    show M t j * (if j = ι k then 1 else 0) = _
    rw [ite_eq_right hj, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The derivative of one entry of a differentiable map along a line. -/
private theorem hasDerivAt_entry {F : Matrix (Fin 2) d ℝ → Matrix (Fin 2) n ℝ}
    {v : Matrix (Fin 2) d ℝ} (hF : DifferentiableAt ℝ F v) (v' : Matrix (Fin 2) d ℝ) (t : Fin 2)
    (j : n) :
    HasDerivAt (fun s : ℝ => F (v + s • v') t j) (fderiv ℝ F v v' t j) 0 :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_comp_line hF v') t) j

/-- The derivative of the sigmoid of an entry along a line. -/
private theorem hasDerivAt_sigmoid_line (x x' : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sigmoid (x + s * x'))
      (Real.sigmoid x * (1 - Real.sigmoid x) * x') 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + s * x') x' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
  exact HasDerivAt.comp_of_eq (h₂ := Real.sigmoid) (0 : ℝ) (Real.hasDerivAt_sigmoid x) h1
    (by rw [zero_mul, add_zero])

/-- The derivative of the sigmoid is positive. -/
private theorem sigmoid_slope_pos (x : ℝ) : 0 < Real.sigmoid x * (1 - Real.sigmoid x) :=
  mul_pos (Real.sigmoid_pos x) (sub_pos.2 (Real.sigmoid_lt_one x))

/-- If the outputs of the cells `ι` are the sigmoids of the inputs times positive numbers, then
every motion of the inputs moves them. -/
private theorem injective_of_outputs [DecidableEq n] {F : Matrix (Fin 2) d ℝ → Matrix (Fin 2) n ℝ}
    (hF : Differentiable ℝ F) {ι : d → n} {c : Fin 2 → ℝ} (hc : ∀ t, 0 < c t)
    (h : ∀ v t k, F v t (ι k) = Real.sigmoid (v t k) * c t) (v : Matrix (Fin 2) d ℝ) :
    Function.Injective fun v' => fderiv ℝ F v v' * (pick ι : Matrix n d ℝ) := by
  intro x y hxy
  -- the motion of an output is that of its input times a positive number
  have e : ∀ v' t k, fderiv ℝ F v v' t (ι k)
      = Real.sigmoid (v t k) * (1 - Real.sigmoid (v t k)) * v' t k * c t := by
    intro v' t k
    have h1 := (hasDerivAt_sigmoid_line (v t k) (v' t k)).mul_const (c t)
    exact (hasDerivAt_entry (hF v) v' t (ι k)).unique
      (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => h (v + s • v') t k))
  refine Matrix.ext fun t k => ?_
  have h1 := congrFun (congrFun hxy t) k
  simp only [mul_pick_apply, e] at h1
  exact mul_left_cancel₀ (sigmoid_slope_pos _).ne' (mul_right_cancel₀ (hc t).ne' h1)

/-- The weights that pass the input `k` to the gate `g` of the cell `ι k`. -/
private def passW {G : Type} [DecidableEq G] [DecidableEq n] (g : G) (ι : d → n) :
    Matrix d (G × n) ℝ :=
  Matrix.of fun k a => if a = (g, ι k) then 1 else 0

omit [Fintype n] in
/-- The argument of the gate `g` of the cell `ι k` is the input `k`. -/
private theorem vecMul_passW {G : Type} [DecidableEq G] [DecidableEq n] [DecidableEq d] {g : G}
    {ι : d → n} (hι : Function.Injective ι) (x : d → ℝ) (k : d) :
    (x ᵥ* (passW g ι)) (g, ι k) = x k := by
  show ∑ l, x l * (if (g, ι k) = (g, ι l) then 1 else 0) = _
  rw [Finset.sum_eq_single k]
  · rw [ite_eq_left rfl, mul_one]
  · intro l _ hl
    rw [ite_eq_right fun h => hl (hι (Prod.ext_iff.1 h).2.symm), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype n] in
/-- The arguments of the other gates do not depend on the inputs. -/
private theorem vecMul_passW_ne {G : Type} [DecidableEq G] [DecidableEq n] {g g' : G}
    {ι : d → n} (hg : g' ≠ g) (x : d → ℝ) (j : n) : (x ᵥ* (passW g ι)) (g', j) = 0 := by
  show ∑ l, x l * (if (g', j) = (g, ι l) then 1 else 0) = _
  exact Finset.sum_eq_zero fun l _ => by
    rw [ite_eq_right fun h => hg (Prod.ext_iff.1 h).1, mul_zero]

/-- The arguments of the gates without recurrent weights. -/
private theorem arg_noR {J : Type} (W : Matrix d J ℝ) (b : J → ℝ) (v : d → ℝ) (r : ρ → ℝ) (i : J) :
    arg W 0 b v r i = (v ᵥ* W) i + b i := by
  rw [arg, vecMul_zero, add_zero]
  rfl

/-- Without peephole weights trained numbers `0` give the value `0`. -/
private theorem val_zero_of_base {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Slot E}
    (hp : p.base = 0) : p.val 0 = 0 := by
  rw [Slot.val, hp, map_zero, add_zero]

/-- The states of two tokens agree if the steps of the tokens agree. -/
private theorem states_congr {S : Type} (z : S) {f f' : Fin 2 → S → S} (h : ∀ t s, f t s = f' t s) :
    (Fin.induction (motive := fun _ => S) z f : Fin 3 → S)
      = Fin.induction (motive := fun _ => S) z f' := by
  have e : f = f' := funext fun t => funext fun s => h t s
  rw [e]

/-- Multiplication with a fixed matrix from the right, as a continuous linear map. -/
private noncomputable def rightMul {m : Type} [Fintype m] (N : Matrix m d ℝ) :
    Matrix (Fin 2) m ℝ →L[ℝ] Matrix (Fin 2) d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M * N
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }

/-! ### LSTM cells -/

theorem lstm_canIgnore {p : Slot (Peep × n → ℝ)} (hp : p.base = 0) :
    (lstm p : Cells d n ρ).CanIgnore := by
  refine ⟨(0, 0, 0, 0), fun K v v' => ?_⟩
  -- one token does not depend on its input
  have h1 : lstmStates 0 0 0 (p.val 0) K v = lstmStates 0 0 0 (p.val 0) K v' :=
    states_congr _ fun t s => by
      rw [arg_zero, arg_zero, vecMul_zero, vecMul_zero, val_zero_of_base hp]
  exact congrArg (fun F : Fin 3 → (n → ℝ) × (n → ℝ) =>
    (Matrix.of fun t : Fin 2 => (F t.succ).2 : Matrix (Fin 2) n ℝ)) h1

theorem lstm_canPass [DecidableEq d] [DecidableEq n] {p : Slot (Peep × n → ℝ)} (hp : p.base = 0)
    {ι : d → n} (hι : Function.Injective ι) : (lstm p : Cells d n ρ).CanPass ι := by
  let b : Gate × n → ℝ := fun a => if a.1 = .o then 0 else 1
  refine ⟨(passW .o ι, 0, b, 0), fun K v => ?_⟩
  have hF : Differentiable ℝ ((lstm p : Cells d n ρ).out 2 (passW .o ι, 0, b, 0) K) := fun v =>
    ((analyticOnNhd_lstm p 2 ((passW .o ι, 0, b, 0), K, v) (Set.mem_univ _)).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
  -- one token: the gates `i`, `f` and the new content are constants
  have hstep : ∀ (v : Matrix (Fin 2) d ℝ) (t : Fin 2) (r : ρ → ℝ) (c : n → ℝ) (x : ℝ) (k : d),
      c (ι k) = x →
      (lstmStep (arg (passW .o ι) 0 b (v t) r) (p.val 0) c).1 (ι k)
          = Real.sigmoid 1 * x + Real.sigmoid 1 * Real.tanh 1 ∧
        (lstmStep (arg (passW .o ι) 0 b (v t) r) (p.val 0) c).2 (ι k)
          = Real.sigmoid (v t k)
            * Real.tanh (Real.sigmoid 1 * x + Real.sigmoid 1 * Real.tanh 1) := by
    intro v t r c x k hx
    have hz : ∀ g, g ≠ Gate.o → arg (passW .o ι) 0 b (v t) r (g, ι k) = 1 := fun g hg => by
      rw [arg_noR, vecMul_passW_ne hg, zero_add]
      exact ite_eq_right hg
    have ho : arg (passW .o ι) 0 b (v t) r (.o, ι k) = v t k := by
      rw [arg_noR, vecMul_passW hι, show b (.o, ι k) = 0 from ite_eq_left rfl, add_zero]
    simp only [lstmStep, val_zero_of_base hp, Pi.zero_apply, mul_zero, add_zero, hx, ho,
      hz .i (by decide), hz .f (by decide), hz .z (by decide), and_self]
  have hs := Real.sigmoid_pos 1
  have ht := tanh_pos_lstm one_pos
  -- the contents after the two tokens
  let c : Fin 2 → ℝ := ![Real.sigmoid 1 * 0 + Real.sigmoid 1 * Real.tanh 1,
    Real.sigmoid 1 * (Real.sigmoid 1 * 0 + Real.sigmoid 1 * Real.tanh 1)
      + Real.sigmoid 1 * Real.tanh 1]
  refine injective_of_outputs hF (c := fun t => Real.tanh (c t)) (fun t => tanh_pos_lstm ?_) ?_ v
  · fin_cases t
    · show 0 < Real.sigmoid 1 * 0 + Real.sigmoid 1 * Real.tanh 1
      positivity
    · show 0 < Real.sigmoid 1 * (Real.sigmoid 1 * 0 + Real.sigmoid 1 * Real.tanh 1)
        + Real.sigmoid 1 * Real.tanh 1
      positivity
  · intro v t k
    fin_cases t
    · exact (hstep v 0 _ 0 0 k rfl).2
    · exact (hstep v 1 _ _ _ k (hstep v 0 _ 0 0 k rfl).1).2

theorem slstm_canIgnore : (slstm : Cells d n ρ).CanIgnore := by
  refine ⟨(0, 0, 0), fun K v v' => ?_⟩
  -- one token does not depend on its input
  have h1 : slstmStates 0 0 0 K v = slstmStates 0 0 0 K v' :=
    states_congr _ fun t s => by rw [arg_zero, arg_zero, vecMul_zero, vecMul_zero]
  exact congrArg (fun F : Fin 3 → (n → ℝ) × (n → ℝ) × (n → ℝ) =>
    (Matrix.of fun t : Fin 2 => (F t.succ).2.2 : Matrix (Fin 2) n ℝ)) h1

theorem slstm_canPass [DecidableEq d] [DecidableEq n] {ι : d → n} (hι : Function.Injective ι) :
    (slstm : Cells d n ρ).CanPass ι := by
  let b : Gate × n → ℝ := fun a => if a.1 = .o then 0 else 1
  refine ⟨(passW .o ι, 0, b), fun K v => ?_⟩
  have hF : Differentiable ℝ ((slstm : Cells d n ρ).out 2 (passW .o ι, 0, b) K) := fun v =>
    ((slstm_symmetric.analytic 2 ((passW .o ι, 0, b), K, v) (Set.mem_univ _)).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
  -- one token: the gates `i`, `f` and the new content are constants
  have hstep : ∀ (v : Matrix (Fin 2) d ℝ) (t : Fin 2) (r : ρ → ℝ) (c ν : n → ℝ) (x y : ℝ) (k : d),
      c (ι k) = x → ν (ι k) = y →
      (slstmStep (arg (passW .o ι) 0 b (v t) r) c ν).1 (ι k)
          = Real.sigmoid 1 * x + Real.exp 1 * Real.tanh 1 ∧
      (slstmStep (arg (passW .o ι) 0 b (v t) r) c ν).2.1 (ι k)
          = Real.sigmoid 1 * y + Real.exp 1 ∧
        (slstmStep (arg (passW .o ι) 0 b (v t) r) c ν).2.2 (ι k)
          = Real.sigmoid (v t k) * ((Real.sigmoid 1 * x + Real.exp 1 * Real.tanh 1)
            / (Real.sigmoid 1 * y + Real.exp 1)) := by
    intro v t r c ν x y k hx hy
    have hz : ∀ g, g ≠ Gate.o → arg (passW .o ι) 0 b (v t) r (g, ι k) = 1 := fun g hg => by
      rw [arg_noR, vecMul_passW_ne hg, zero_add]
      exact ite_eq_right hg
    have ho : arg (passW .o ι) 0 b (v t) r (.o, ι k) = v t k := by
      rw [arg_noR, vecMul_passW hι, show b (.o, ι k) = 0 from ite_eq_left rfl, add_zero]
    simp only [slstmStep, hx, hy, ho, hz .i (by decide), hz .f (by decide), hz .z (by decide),
      and_self]
  have hs := Real.sigmoid_pos 1
  have ht := tanh_pos_lstm one_pos
  -- the contents and the normalizers after the two tokens
  let c : Fin 2 → ℝ := ![(Real.sigmoid 1 * 0 + Real.exp 1 * Real.tanh 1)
      / (Real.sigmoid 1 * 0 + Real.exp 1),
    (Real.sigmoid 1 * (Real.sigmoid 1 * 0 + Real.exp 1 * Real.tanh 1) + Real.exp 1 * Real.tanh 1)
      / (Real.sigmoid 1 * (Real.sigmoid 1 * 0 + Real.exp 1) + Real.exp 1)]
  refine injective_of_outputs hF (c := c) (fun t => ?_) ?_ v
  · fin_cases t
    · show 0 < (Real.sigmoid 1 * 0 + Real.exp 1 * Real.tanh 1) / (Real.sigmoid 1 * 0 + Real.exp 1)
      positivity
    · show 0 < (Real.sigmoid 1 * (Real.sigmoid 1 * 0 + Real.exp 1 * Real.tanh 1)
          + Real.exp 1 * Real.tanh 1)
        / (Real.sigmoid 1 * (Real.sigmoid 1 * 0 + Real.exp 1) + Real.exp 1)
      positivity
  · intro v t k
    fin_cases t
    · exact (hstep v 0 _ 0 0 0 0 k rfl rfl).2.2
    · have h0 := hstep v 0 ((0 : n → ℝ) ᵥ* K) 0 0 0 0 k rfl rfl
      exact (hstep v 1 _ _ _ _ _ k h0.1 h0.2.1).2.2

theorem gru_canIgnore : (gru : Cells d n n).CanIgnore := by
  refine ⟨(0, 0, 0), fun _ v v' => ?_⟩
  -- one token does not depend on its input
  have h1 : gruStates 0 0 0 v = gruStates (n := n) 0 0 0 v' :=
    states_congr _ fun t s => by
      unfold gruStep
      simp only [arg_zero, vecMul_zero]
  exact congrArg (fun F : Fin 3 → n → ℝ =>
    (Matrix.of fun t : Fin 2 => F t.succ : Matrix (Fin 2) n ℝ)) h1

theorem gru_canPass [DecidableEq d] : (gru : Cells d d d).CanPass id := by
  let b : GruGate × d → ℝ := fun a => if a.1 = .z then 1 else 0
  refine ⟨(passW .u id, 0, b), fun K v => ?_⟩
  have hF : Differentiable ℝ ((gru : Cells d d d).out 2 (passW .u id, 0, b) K) := fun v =>
    ((gru_symmetric.analytic 2 ((passW .u id, 0, b), K, v) (Set.mem_univ _)).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
  -- one token
  have hstep : ∀ (x m : d → ℝ) (k : d), gruStep (passW .u id) 0 b x m k
      = (1 - Real.sigmoid (x k)) * m k + Real.sigmoid (x k) * Real.tanh 1 := by
    intro x m k
    have hz : ∀ r : d → ℝ, arg (passW .u id) 0 b x r (.z, k) = 1 := fun r => by
      rw [arg_noR, vecMul_passW_ne (by decide), zero_add]
      exact ite_eq_left rfl
    have hb : b (.u, id k) = 0 := ite_eq_right fun h => nomatch h
    have hu : arg (passW .u id) 0 b x m (.u, k) = x k := by
      rw [arg_noR, show ((GruGate.u, k) : GruGate × d) = (.u, id k) from rfl,
        vecMul_passW Function.injective_id, hb, add_zero]
    show (1 - Real.sigmoid (arg (passW .u id) 0 b x m (.u, k))) * m k
      + Real.sigmoid (arg (passW .u id) 0 b x m (.u, k)) * Real.tanh _ = _
    rw [hz, hu]
  have h0 : ∀ v k, (gru : Cells d d d).out 2 (passW .u id, 0, b) K v 0 k
      = Real.sigmoid (v 0 k) * Real.tanh 1 := fun v k => by
    have h := hstep (v 0) 0 k
    rw [Pi.zero_apply, mul_zero, zero_add] at h
    exact h
  have h1 : ∀ v k, (gru : Cells d d d).out 2 (passW .u id, 0, b) K v 1 k
      = (1 - Real.sigmoid (v 1 k)) * (Real.sigmoid (v 0 k) * Real.tanh 1)
        + Real.sigmoid (v 1 k) * Real.tanh 1 := fun v k => by
    rw [← h0 v k]
    exact hstep (v 1) _ k
  have ht := tanh_pos_lstm one_pos
  -- the motions of the outputs of the two tokens
  have e0 : ∀ v' k, fderiv ℝ ((gru : Cells d d d).out 2 (passW .u id, 0, b) K) v v' 0 k
      = Real.sigmoid (v 0 k) * (1 - Real.sigmoid (v 0 k)) * v' 0 k * Real.tanh 1 := fun v' k =>
    (hasDerivAt_entry (hF v) v' 0 k).unique
      (((hasDerivAt_sigmoid_line (v 0 k) (v' 0 k)).mul_const (Real.tanh 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => h0 (v + s • v') k))
  have e1 : ∀ v' k, v' 0 k = 0 →
      fderiv ℝ ((gru : Cells d d d).out 2 (passW .u id, 0, b) K) v v' 1 k
        = Real.sigmoid (v 1 k) * (1 - Real.sigmoid (v 1 k)) * v' 1 k
          * ((1 - Real.sigmoid (v 0 k)) * Real.tanh 1) := fun v' k hk => by
    refine (hasDerivAt_entry (hF v) v' 1 k).unique
      (((((hasDerivAt_sigmoid_line (v 1 k) (v' 1 k)).mul_const
        ((1 - Real.sigmoid (v 0 k)) * Real.tanh 1)).add_const
          (Real.sigmoid (v 0 k) * Real.tanh 1))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (h1 (v + s • v') k).trans ?_))
    have e : (v + s • v') 0 k = v 0 k := by
      show v 0 k + s * v' 0 k = _
      rw [hk, mul_zero, add_zero]
    have e' : (v + s • v') 1 k = v 1 k + s * v' 1 k := rfl
    rw [e, e']
    ring
  -- a motion without effect is zero, first at the first token
  refine (injective_iff_map_eq_zero ((rightMul (pick id)).comp
    (fderiv ℝ ((gru : Cells d d d).out 2 (passW .u id, 0, b) K) v))).2 fun x hx => ?_
  have hx' : ∀ t k, fderiv ℝ ((gru : Cells d d d).out 2 (passW .u id, 0, b) K) v x t k = 0 :=
    fun t k => (mul_pick_apply _ id t k).symm.trans (congrFun (congrFun hx t) k)
  have z0 : ∀ k, x 0 k = 0 := fun k => by
    have h := hx' 0 k
    rw [e0] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right ht.ne')).resolve_left
      (sigmoid_slope_pos _).ne'
  have z1 : ∀ k, x 1 k = 0 := fun k => by
    have h := hx' 1 k
    rw [e1 x k (z0 k)] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
      (mul_pos (sub_pos.2 (Real.sigmoid_lt_one _)) ht).ne')).resolve_left (sigmoid_slope_pos _).ne'
  refine Matrix.ext fun t k => ?_
  fin_cases t
  · exact z0 k
  · exact z1 k

/-- **A layer with its skip is regular everywhere at some weights:** without a skip, if its
projection can pick the cells `ι`; with an invertible skip in any case. -/
theorem cellBlock_everywhereRegular [DecidableEq d] [DecidableEq n] {C : Cells d n ρ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ =>
      C.out 2 p.1 p.2.1 p.2.2) Set.univ) (h0 : C.CanIgnore) {ι : d → n} (h1 : C.CanPass ι)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} {write : Slot (Matrix n d ℝ)}
    (hw : ∃ p₀, write.val p₀ = pick ι) {skip : Slot (Matrix d d ℝ)}
    (hs : ∃ a₀, skip.val a₀ = 0 ∨ IsUnit (skip.val a₀).det) {χ : Normalization} (hχ : χ.Pos) :
    (cellBlock C read write skip χ).EverywhereRegular := by
  obtain ⟨p₀, hp₀⟩ := hw
  obtain ⟨a₀, ha₀⟩ := hs
  have hχd : ∀ h : Matrix (Fin 2) d ℝ, DifferentiableAt ℝ
      (χ.map : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ) h := fun h =>
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).differentiableAt
  rcases ha₀ with ha | ha
  · -- without a skip: the cells `ι` pass every motion of the inputs
    obtain ⟨w, hinj⟩ := h1
    refine ⟨(w, p₀, a₀), fun h => ?_⟩
    let K : Matrix n ρ ℝ := read (write.val p₀)
    have hCd : DifferentiableAt ℝ (C.out 2 w K) (χ.map h) :=
      ((hC (w, K, χ.map h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl).differentiableAt
    have e : ∀ h', fderiv ℝ ((cellBlock C read write skip χ).out 2 (w, p₀, a₀)) h h'
        = fderiv ℝ (C.out 2 w K) (χ.map h) (fderiv ℝ χ.map h h') * pick ι := by
      intro h'
      have hD : HasFDerivAt (fun h => C.out 2 w K (χ.map h)) _ h :=
        HasFDerivAt.comp h hCd.hasFDerivAt (hχd h).hasFDerivAt
      let M : Matrix (Fin 2) n ℝ →L[ℝ] Matrix (Fin 2) d ℝ :=
        rightMul (pick ι)
      have hM : HasFDerivAt ((cellBlock C read write skip χ).out 2 (w, p₀, a₀)) _ h :=
        (HasFDerivAt.comp h M.hasFDerivAt hD).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by
            show x * skip.val a₀ + C.out 2 w K (χ.map x) * write.val p₀
              = C.out 2 w K (χ.map x) * pick ι
            rw [ha, hp₀, Matrix.mul_zero, zero_add])
      rw [hM.fderiv]
      rfl
    intro x y hxy
    rw [e, e] at hxy
    exact injective_fderiv_map hχ h (hinj K _ hxy)
  · -- with an invertible skip: the outputs of the cells are constant
    obtain ⟨w, hconst⟩ := h0
    refine ⟨(w, p₀, a₀), fun h => ?_⟩
    let M : Matrix (Fin 2) d ℝ →L[ℝ] Matrix (Fin 2) d ℝ :=
      rightMul (skip.val a₀)
    have hM : HasFDerivAt ((cellBlock C read write skip χ).out 2 (w, p₀, a₀)) M h :=
      (M.hasFDerivAt.add_const
        (C.out 2 w (read (write.val p₀)) 0 * write.val p₀)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x =>
            congrArg (fun m => x * skip.val a₀ + m * write.val p₀) (hconst _ _ _))
    rw [hM.fderiv]
    intro x y hxy
    have h2 := congrArg (· * (skip.val a₀)⁻¹) (show x * skip.val a₀ = y * skip.val a₀ from hxy)
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha, Matrix.mul_one] using h2

end LSTM
