import LSTM.Cells.Form
import LinearHybrid.Layers.GoodWeights

/-!
# sLSTM cells

Paper, Appendices B.1 to B.3, for the cells of equation (5). "A common factor of all input gates of
a cell cancels in `c_t / ν_t`, so the bias `b_i` has no effect."

* `slstm_symmetric`: the changes of basis before the layer and in what it reads back, and the biases
  `b_i`, one for every cell.
* `exists_slstm_form`: with the weights of Appendix B.2, `R_g = 0` and `W_i = 0`, the numbers `f_t,
  o_t, z_t` become independent, "with `f_{2j} > -1` for the cells `j` of an sLSTM layer", and Lemma
  7 holds, "except that the bias `b_i` of an sLSTM layer can move in any way".
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### Derivatives of the hyperbolic tangent and of products -/

/-- The derivative of `tanh` is `1 - tanh²`. -/
private theorem hasDerivAt_tanh_slstm (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h1 := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have h2 : (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [h2] at h1
  refine h1.congr_deriv ?_
  have h3 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- `tanh (x / 2) = 2 σ(x) - 1`. -/
private theorem tanh_half_slstm (x : ℝ) : Real.tanh (x / 2) = 2 * Real.sigmoid x - 1 := by
  have h1 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (x / 2)
  have h4 := Real.exp_pos (-(x / 2))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sigmoid_def, h1]
  generalize Real.exp (x / 2) = a at *
  generalize Real.exp (-(x / 2)) = b at *
  have h5 : a + b ≠ 0 := by positivity
  have h6 : 1 + b * b ≠ 0 := by positivity
  field_simp
  linear_combination (2 * b) * h2

/-- `tanh` of an analytic function is analytic. -/
private theorem analyticAt_tanh_slstm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => Real.tanh (f x)) x₀ := by
  have h1 : (fun x => Real.tanh (f x)) = fun x => 2 * Real.sigmoid (2 * f x) - 1 :=
    funext fun x => by rw [← tanh_half_slstm, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h1]
  exact (analyticAt_const.fun_mul (analyticAt_sigmoid' (analyticAt_const.fun_mul hf))).fun_sub
    analyticAt_const

/-- The derivative of the product of a row and a matrix that move along curves. -/
private theorem hasDerivAt_vecMul_slstm {k J : Type} [Fintype k] {r : ℝ → k → ℝ}
    {R : ℝ → Matrix k J ℝ} {r' : k → ℝ} {R' : Matrix k J ℝ} {s : ℝ} {j : J}
    (hr : ∀ l, HasDerivAt (fun x => r x l) (r' l) s)
    (hR : ∀ l, HasDerivAt (fun x => R x l j) (R' l j) s) :
    HasDerivAt (fun x => (r x ᵥ* R x) j) ((r' ᵥ* R s) j + (r s ᵥ* R') j) s := by
  simp only [vecMul, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hr l).mul (hR l)

/-! ### The symmetries -/

omit [Fintype n] in
/-- The derivatives of the content, the normalizer and the output of one token of sLSTM cells, when
the arguments of the gates, the content and the normalizer before the token move along curves. -/
private theorem hasDerivAt_slstmStep {e : ℝ → Gate × n → ℝ} {e' : Gate × n → ℝ}
    {c ν : ℝ → n → ℝ} {c' ν' : n → ℝ} {s : ℝ} (j : n)
    (he : ∀ i, HasDerivAt (fun x => e x i) (e' i) s)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (c' j) s)
    (hν : ∀ j, HasDerivAt (fun x => ν x j) (ν' j) s)
    (h0 : (slstmStep (e s) (c s) (ν s)).2.1 j ≠ 0) {C' N' : ℝ}
    (hC' : C' = Real.sigmoid (e s (.f, j)) * (1 - Real.sigmoid (e s (.f, j))) * e' (.f, j) * c s j
        + Real.sigmoid (e s (.f, j)) * c' j
        + (Real.exp (e s (.i, j)) * e' (.i, j) * Real.tanh (e s (.z, j))
          + Real.exp (e s (.i, j)) * ((1 - Real.tanh (e s (.z, j)) ^ 2) * e' (.z, j))))
    (hN' : N' = Real.sigmoid (e s (.f, j)) * (1 - Real.sigmoid (e s (.f, j))) * e' (.f, j) * ν s j
        + Real.sigmoid (e s (.f, j)) * ν' j + Real.exp (e s (.i, j)) * e' (.i, j)) :
    HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).1 j) C' s ∧
      HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).2.1 j) N' s ∧
      HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).2.2 j)
        (Real.sigmoid (e s (.o, j)) * (1 - Real.sigmoid (e s (.o, j))) * e' (.o, j)
          * ((slstmStep (e s) (c s) (ν s)).1 j / (slstmStep (e s) (c s) (ν s)).2.1 j)
        + Real.sigmoid (e s (.o, j)) * ((C' * (slstmStep (e s) (c s) (ν s)).2.1 j
          - (slstmStep (e s) (c s) (ν s)).1 j * N')
            / (slstmStep (e s) (c s) (ν s)).2.1 j ^ 2)) s := by
  have h1 : HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).1 j) C' s := by
    rw [hC']
    exact (((Real.hasDerivAt_sigmoid _).comp s (he _)).mul (hc j)).add
      ((he _).exp.mul ((hasDerivAt_tanh_slstm _).comp s (he _)))
  have h2 : HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).2.1 j) N' s := by
    rw [hN']
    exact (((Real.hasDerivAt_sigmoid _).comp s (he _)).mul (hν j)).add (he _).exp
  exact ⟨h1, h2, ((Real.hasDerivAt_sigmoid _).comp s (he _)).mul (h1.div h2 h0)⟩

/-- The normalizer of sLSTM cells is never negative, and it is positive after every token. -/
private theorem slstm_normalizer {T : ℕ} (W : Matrix d (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ)
    (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ) (j : n) :
    (∀ t, 0 ≤ (slstmStates W R b K v t).2.1 j) ∧
      ∀ t : Fin T, 0 < (slstmStates W R b K v t.succ).2.1 j := by
  have h1 : ∀ t : Fin T, 0 ≤ (slstmStates W R b K v t.castSucc).2.1 j →
      0 < (slstmStates W R b K v t.succ).2.1 j := fun t ht =>
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.sigmoid_nonneg _) ht) (Real.exp_pos _)
  have h2 : ∀ t, 0 ≤ (slstmStates W R b K v t).2.1 j := by
    intro t
    induction t using Fin.induction with
    | zero => exact le_refl (0 : ℝ)
    | succ t ih => exact (h1 t ih).le
  exact ⟨h2, fun t => h1 t (h2 _)⟩

/-- The contents, the normalizers and the outputs of sLSTM cells are analytic in the weights and
the inputs. -/
private theorem analyticAt_slstmStates {T : ℕ}
    (x : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)) ×
      Matrix n ρ ℝ × Matrix (Fin T) d ℝ) (t : Fin (T + 1)) :
    (∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ)) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (slstmStates q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 t).1 j) x) ∧
      (∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ)) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (slstmStates q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 t).2.1 j) x) ∧
      ∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ)) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (slstmStates q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 t).2.2 j) x := by
  induction t using Fin.induction with
  | zero => exact ⟨fun j => analyticAt_const, fun j => analyticAt_const, fun j => analyticAt_const⟩
  | succ t ih =>
    obtain ⟨hc, hν, hm⟩ := ih
    -- the weights and the inputs
    have hW := (analyticAt_fst (𝕜 := ℝ) (p := x.1)).comp_of_eq analyticAt_fst rfl
    have h2 := (analyticAt_snd (𝕜 := ℝ) (p := x.1)).comp_of_eq analyticAt_fst rfl
    have hR := (analyticAt_fst (𝕜 := ℝ) (p := x.1.2)).comp_of_eq h2 rfl
    have hb := (analyticAt_snd (𝕜 := ℝ) (p := x.1.2)).comp_of_eq h2 rfl
    have hK := (analyticAt_fst (𝕜 := ℝ) (p := x.2)).comp_of_eq analyticAt_snd rfl
    have hv := (analyticAt_snd (𝕜 := ℝ) (p := x.2)).comp_of_eq analyticAt_snd rfl
    -- the arguments of the gates
    have he : ∀ i, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ)) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        arg q.1.1 q.1.2.1 q.1.2.2 (q.2.2 t)
          ((slstmStates q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 t.castSucc).2.2 ᵥ* q.2.1) i) x := by
      intro i
      refine AnalyticAt.fun_add (AnalyticAt.fun_add ?_ ?_) (analyticAt_pi_iff.1 hb i)
      · exact Finset.analyticAt_fun_sum _ fun l _ =>
          (analyticAt_entry hv t l).fun_mul (analyticAt_entry hW l i)
      · refine Finset.analyticAt_fun_sum _ fun l _ => ?_
        exact (Finset.analyticAt_fun_sum _ fun k _ =>
          (hm k).fun_mul (analyticAt_entry hK k l)).fun_mul (analyticAt_entry hR l i)
    have h1 : ∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ)) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (slstmStates q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 t.succ).1 j) x := fun j =>
      ((analyticAt_sigmoid' (he (.f, j))).fun_mul (hc j)).fun_add
        ((he (.i, j)).rexp'.fun_mul (analyticAt_tanh_slstm (he (.z, j))))
    have h3 : ∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ)) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (slstmStates q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 t.succ).2.1 j) x := fun j =>
      ((analyticAt_sigmoid' (he (.f, j))).fun_mul (hν j)).fun_add (he (.i, j)).rexp'
    exact ⟨h1, h3, fun j => (analyticAt_sigmoid' (he (.o, j))).fun_mul
      ((h1 j).div (h3 j) ((slstm_normalizer _ _ _ _ _ j).2 t).ne')⟩

/-- sLSTM cells are analytic in the weights and the inputs. -/
private theorem analyticOnNhd_slstm (T : ℕ) :
    AnalyticOnNhd ℝ (fun q : (slstm : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      (slstm : Cells d n ρ).out T q.1 q.2.1 q.2.2) Set.univ := fun x _ =>
  analyticAt_matrix fun t j => (analyticAt_slstmStates x t.succ).2.2 j

/-- The derivative of the output of sLSTM cells along a direction, from the derivatives of its
entries along a line. -/
private theorem fderiv_slstm_eq {T : ℕ}
    (x x' : (slstm : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ)
    {M : Matrix (Fin T) n ℝ}
    (h : ∀ t j, HasDerivAt (fun s : ℝ => (slstm : Cells d n ρ).out T (x.1 + s • x'.1)
      (x.2.1 + s • x'.2.1) (x.2.2 + s • x'.2.2) t j) (M t j) 0) :
    fderiv ℝ (fun q : (slstm : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      (slstm : Cells d n ρ).out T q.1 q.2.1 q.2.2) x x' = M := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • x') x' 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x
    rw [one_smul] at h0
    exact h0
  have h2 := (analyticOnNhd_slstm T x (Set.mem_univ x)).differentiableAt.hasFDerivAt
  have h3 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h4 : HasDerivAt (fun s : ℝ => (slstm : Cells d n ρ).out T (x.1 + s • x'.1)
      (x.2.1 + s • x'.2.1) (x.2.2 + s • x'.2.2)) M 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => h t j
  exact h3.unique h4

/-- The directions of the weights that move only the biases of the input gates. -/
private def inputBias : (n → ℝ) →ₗ[ℝ]
    (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)) where
  toFun β := (0, 0, fun i => if i.1 = .i then β i.2 else 0)
  map_add' x y := by
    refine Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (funext fun i => ?_))
    show (if i.1 = .i then x i.2 + y i.2 else 0)
      = (if i.1 = .i then x i.2 else 0) + if i.1 = .i then y i.2 else 0
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' a x := by
    refine Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm (funext fun i => ?_))
    show (if i.1 = .i then a * x i.2 else 0) = a * if i.1 = .i then x i.2 else 0
    split_ifs
    · rfl
    · exact (mul_zero _).symm

omit [Fintype d] [Fintype n] [Fintype ρ] in
/-- Different biases give different directions. -/
private theorem inputBias_injective :
    Function.Injective (inputBias : (n → ℝ) →ₗ[ℝ]
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ))) := fun _ _ h =>
  funext fun j => congrFun (congrArg (fun w => w.2.2) h) (.i, j)

/-- A bias of the input gate of a cell multiplies its content and its normalizer by the same factor
and does not change its output. -/
private theorem slstmStates_inputBias (β : n → ℝ) {T : ℕ} (W : Matrix d (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ)
    (t : Fin (T + 1)) :
    (∀ j, (slstmStates W R (b + fun i => if i.1 = .i then β i.2 else 0) K v t).1 j
        = Real.exp (β j) * (slstmStates W R b K v t).1 j) ∧
      (∀ j, (slstmStates W R (b + fun i => if i.1 = .i then β i.2 else 0) K v t).2.1 j
        = Real.exp (β j) * (slstmStates W R b K v t).2.1 j) ∧
      (slstmStates W R (b + fun i => if i.1 = .i then β i.2 else 0) K v t).2.2
        = (slstmStates W R b K v t).2.2 := by
  induction t using Fin.induction with
  | zero => exact ⟨fun j => (mul_zero _).symm, fun j => (mul_zero _).symm, rfl⟩
  | succ t ih =>
    obtain ⟨hc, hν, hm⟩ := ih
    set b' : Gate × n → ℝ := b + fun i => if i.1 = .i then β i.2 else 0 with hb'
    set s' := slstmStates W R b' K v t.castSucc with hs'
    set s := slstmStates W R b K v t.castSucc with hs
    have e1 : slstmStates W R b' K v t.succ
      = slstmStep (arg W R b' (v t) (s'.2.2 ᵥ* K)) s'.1 s'.2.1 := rfl
    have e2 : slstmStates W R b K v t.succ
      = slstmStep (arg W R b (v t) (s.2.2 ᵥ* K)) s.1 s.2.1 := rfl
    have e3 : ∀ i, arg W R b' (v t) (s'.2.2 ᵥ* K) i
        = arg W R b (v t) (s.2.2 ᵥ* K) i + if i.1 = .i then β i.2 else 0 := by
      intro i
      rw [hm]
      exact (add_assoc _ _ _).symm
    have e4 : ∀ (g : Gate) (j : n), g ≠ .i → arg W R b' (v t) (s'.2.2 ᵥ* K) (g, j)
        = arg W R b (v t) (s.2.2 ᵥ* K) (g, j) := by
      intro g j hg
      rw [e3, ite_eq_right hg, add_zero]
    have e5 : ∀ j, arg W R b' (v t) (s'.2.2 ᵥ* K) (.i, j)
        = arg W R b (v t) (s.2.2 ᵥ* K) (.i, j) + β j := fun j => e3 (.i, j)
    have h1 : ∀ j, (slstmStates W R b' K v t.succ).1 j
        = Real.exp (β j) * (slstmStates W R b K v t.succ).1 j := by
      intro j
      rw [e1, e2]
      simp only [slstmStep]
      rw [e4 .f j (by decide), e4 .z j (by decide), e5, hc, Real.exp_add]
      ring
    have h2 : ∀ j, (slstmStates W R b' K v t.succ).2.1 j
        = Real.exp (β j) * (slstmStates W R b K v t.succ).2.1 j := by
      intro j
      rw [e1, e2]
      simp only [slstmStep]
      rw [e4 .f j (by decide), e5, hν, Real.exp_add]
      ring
    refine ⟨h1, h2, funext fun j => ?_⟩
    have h3 : (slstmStates W R b' K v t.succ).2.2 j
        = Real.sigmoid (arg W R b' (v t) (s'.2.2 ᵥ* K) (.o, j))
          * ((slstmStates W R b' K v t.succ).1 j / (slstmStates W R b' K v t.succ).2.1 j) := rfl
    rw [h3, h1, h2, e4 .o j (by decide), mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rfl

/-- **The symmetries of sLSTM cells,** Appendix B.1, with one redundant bias for every cell. -/
theorem slstm_symmetric : (slstm : Cells d n ρ).Symmetric (Fintype.card n) := by
  refine ⟨analyticOnNhd_slstm, fun T T' hT w K v => ?_,
    ⟨LinearMap.range inputBias, ?_, ?_⟩, fun w => ?_⟩
  · -- the states after `t` tokens depend only on these tokens
    have h1 : ∀ t : Fin (T' + 1), slstmStates w.1 w.2.1 w.2.2 K v
          (Fin.castLE (Nat.succ_le_succ hT) t)
        = slstmStates w.1 w.2.1 w.2.2 K (v.submatrix (Fin.castLE hT) id) t := by
      intro t
      induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        have h2 : slstmStates w.1 w.2.1 w.2.2 K v (Fin.castLE hT t).succ
            = slstmStep (arg w.1 w.2.1 w.2.2 (v (Fin.castLE hT t))
              ((slstmStates w.1 w.2.1 w.2.2 K v (Fin.castLE hT t).castSucc).2.2 ᵥ* K))
              (slstmStates w.1 w.2.1 w.2.2 K v (Fin.castLE hT t).castSucc).1
              (slstmStates w.1 w.2.1 w.2.2 K v (Fin.castLE hT t).castSucc).2.1 :=
          rfl
        have h3 : (Fin.castLE hT t).castSucc = Fin.castLE (Nat.succ_le_succ hT) t.castSucc := rfl
        rw [h3, ih] at h2
        exact h2
    exact Matrix.ext fun t j => congrArg (fun s => s.2.2 j) (h1 t.succ)
  · exact ((LinearMap.finrank_range_of_inj inputBias_injective).trans
      (Module.finrank_fintype_fun_eq_card ℝ)).ge
  · rintro η ⟨β, rfl⟩ ⟨W, R, b⟩ T K v
    refine Matrix.ext fun t j => ?_
    have h1 := congrFun (slstmStates_inputBias β W R b K v t.succ).2.2 j
    have h2 : ((W, R, b) + inputBias β :
        Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ))
          = (W, R, b + fun i => if i.1 = .i then β i.2 else 0) :=
      Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)
    exact (congrArg (fun w : Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) =>
      (slstmStates w.1 w.2.1 w.2.2 K v t.succ).2.2 j) h2).trans h1
  · obtain ⟨W, R, b⟩ := w
    let τ : (Matrix d d ℝ × Matrix ρ ρ ℝ) →ₗ[ℝ]
        (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)) :=
      { toFun := fun x => (-(x.1 * W), -(x.2 * R), 0)
        map_add' := fun x y => by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, neg_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun a x => by
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Prod.smul_mk, smul_neg,
            smul_zero, RingHom.id_apply] }
    refine ⟨τ, fun Z Y T K v => ?_⟩
    refine fderiv_slstm_eq ((W, R, b), K, v) (τ (Z, Y), K * Y, v * Z) fun t j => ?_
    -- the contents, the normalizers and the outputs stand still after every token
    have key : ∀ t : Fin (T + 1), (∀ j, HasDerivAt (fun s : ℝ => (slstmStates (W + s • -(Z * W))
          (R + s • -(Y * R)) (b + s • (0 : Gate × n → ℝ))
          (K + s • (K * Y)) (v + s • (v * Z)) t).1 j) 0 0) ∧
        (∀ j, HasDerivAt (fun s : ℝ => (slstmStates (W + s • -(Z * W))
          (R + s • -(Y * R)) (b + s • (0 : Gate × n → ℝ))
          (K + s • (K * Y)) (v + s • (v * Z)) t).2.1 j) 0 0) ∧
        ∀ j, HasDerivAt (fun s : ℝ => (slstmStates (W + s • -(Z * W))
          (R + s • -(Y * R)) (b + s • (0 : Gate × n → ℝ))
          (K + s • (K * Y)) (v + s • (v * Z)) t).2.2 j) 0 0 := by
      intro t
      induction t using Fin.induction with
      | zero => exact ⟨fun j => hasDerivAt_const _ _, fun j => hasDerivAt_const _ _,
          fun j => hasDerivAt_const _ _⟩
      | succ t ih =>
        obtain ⟨hc, hν, hm⟩ := ih
        have hline : ∀ x x' : ℝ, HasDerivAt (fun s : ℝ => x + s * x') x' 0 := fun x x' => by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
        -- the arguments of the gates stand still
        have he : ∀ i, HasDerivAt (fun s : ℝ => arg (W + s • -(Z * W)) (R + s • -(Y * R))
            (b + s • (0 : Gate × n → ℝ)) ((v + s • (v * Z)) t)
            ((slstmStates (W + s • -(Z * W)) (R + s • -(Y * R)) (b + s • (0 : Gate × n → ℝ))
              (K + s • (K * Y)) (v + s • (v * Z)) t.castSucc).2.2
                ᵥ* (K + s • (K * Y))) i) 0 0 := by
          intro i
          have e1 := hasDerivAt_vecMul_slstm (j := i) (s := 0)
            (r := fun s => (v + s • (v * Z)) t) (r' := (v * Z) t)
            (R := fun s => W + s • -(Z * W)) (R' := -(Z * W))
            (fun l => hline _ _) (fun l => hline _ _)
          have e2 := fun l => hasDerivAt_vecMul_slstm (j := l) (s := 0) (r' := 0)
            (R := fun s => K + s • (K * Y)) (R' := K * Y) hm (fun l => hline _ _)
          have e3 := hasDerivAt_vecMul_slstm (j := i) (s := 0)
            (R := fun s => R + s • -(Y * R)) (R' := -(Y * R)) e2 (fun l => hline _ _)
          refine ((e1.add e3).add (hline (b i) 0)).congr_deriv ?_
          have e4 : (v * Z) t = v t ᵥ* Z := rfl
          simp only [zero_smul, add_zero, zero_vecMul, Pi.zero_apply, zero_add, vecMul_neg,
            Pi.neg_apply, e4, vecMul_vecMul, Matrix.mul_assoc]
          ring
        have h1 := fun j => hasDerivAt_slstmStep (e' := 0) (c' := 0) (ν' := 0) (C' := 0) (N' := 0)
          j he hc hν ((slstm_normalizer _ _ _ _ _ j).2 t).ne' (by simp) (by simp)
        exact ⟨fun j => (h1 j).1, fun j => (h1 j).2.1, fun j => (h1 j).2.2.congr_deriv (by simp)⟩
    exact (key t.succ).2.2 j

/-! ### From arguments that stand still to the change of basis -/

/-- The determinant of a matrix with analytic entries is analytic. -/
private theorem analyticAt_det_slstm {X m : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ} {x : X}
    (hg : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x) :
    AnalyticAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

/-- **Generic columns for the gates of a layer:** the arguments of all gates are positive and
linearly independent over the rational numbers at some input `y`, and the columns of one gate `g`
have an invertible product with `P`. -/
private theorem exists_gate_columns_slstm {G : Type} [Fintype G] [DecidableEq G] [DecidableEq d]
    (g : G) {P : Matrix n d ℝ} (hP : ∃ P' : Matrix d n ℝ, P' * P = 1) (hrow : ∀ j, P j ≠ 0) :
    ∃ (c : Matrix d (G × n) ℝ) (y : d → ℝ), (∀ i, 0 < (y ᵥ* c) i) ∧
      LinearIndependent ℚ (y ᵥ* c) ∧ ((Matrix.of fun l j => c l (g, j)) * P).det ≠ 0 := by
  -- the determinant is not zero for generic columns
  have hQ : Generically fun p : Matrix d (G × n) ℝ × (d → ℝ) =>
      ((Matrix.of fun l j => p.1 l (g, j)) * P).det ≠ 0 := by
    refine ⟨_, fun p _ => analyticAt_det_slstm fun a b => ?_, ?_, fun p hp => hp⟩
    · exact analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_fst a (g, l))
        fun _ => analyticAt_const
    · obtain ⟨P', hP'⟩ := hP
      refine ⟨(Matrix.of fun l i => P' l i.2, 0), ?_⟩
      have h1 : (Matrix.of fun l j => (Matrix.of fun l (i : G × n) => P' l i.2) l (g, j)) = P' :=
        rfl
      show ((Matrix.of fun l j => (Matrix.of fun l (i : G × n) => P' l i.2) l (g, j)) * P).det ≠ 0
      rw [h1, hP', Matrix.det_one]
      exact one_ne_zero
  have hc : ∀ i, AnalyticOnNhd ℝ (fun p : Matrix d (G × n) ℝ × (d → ℝ) => (p.2 ᵥ* p.1) i)
      Set.univ := fun i p _ => Finset.analyticAt_fun_sum _ fun l _ =>
    (analyticAt_pi_iff.1 analyticAt_snd l).fun_mul (analyticAt_entry analyticAt_fst l i)
  -- some columns with positive and independent arguments
  obtain ⟨p₀, hpos, hind⟩ : ∃ p₀ : Matrix d (G × n) ℝ × (d → ℝ), (∀ i, 0 < (p₀.2 ᵥ* p₀.1) i) ∧
      LinearIndependent ℚ (p₀.2 ᵥ* p₀.1) := by
    rcases isEmpty_or_nonempty d with hd | ⟨⟨l₀⟩⟩
    · have hn : IsEmpty n := ⟨fun j => hrow j (Subsingleton.elim _ _)⟩
      exact ⟨0, fun i => isEmptyElim i.2, linearIndependent_empty_type⟩
    · obtain ⟨r, hr, hri⟩ := exists_pos_independent (G × n)
      have h1 : (fun l => if l = l₀ then (1 : ℝ) else 0) ᵥ* (Matrix.of fun _ : d => r) = r := by
        funext i
        simp only [vecMul, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact ⟨(Matrix.of fun _ => r, fun l => if l = l₀ then 1 else 0),
        fun i => by simpa only [h1] using hr i, by simpa only [h1] using hri⟩
  obtain ⟨p, hp, hpos', hind'⟩ := exists_rates_and hc hpos hind hQ
  exact ⟨p.1, p.2, hpos', hind', hp⟩

/-- The input stands still where it is zero. -/
private theorem tangent_zero_slstm {T : Type} (χ : Normalization) (Z : Matrix d d ℝ) :
    tangent χ Z (0 : Matrix T d ℝ) = 0 := by
  cases χ with
  | none => exact Matrix.zero_mul Z
  | rms ε =>
    refine funext fun t => ?_
    have h1 : tangent (.rms ε) Z (0 : Matrix T d ℝ) t
      = (0 : d → ℝ) ᵥ* Z - ((((0 : d → ℝ) ᵥ* Z) ⬝ᵥ (0 : d → ℝ)) / (Fintype.card d : ℝ))
          • (0 : d → ℝ) := rfl
    rw [h1, zero_vecMul, smul_zero, sub_zero]
    rfl

omit [Fintype d] in
/-- If the outputs of the first token enter an identity on an open set only through their product
with a matrix `A`, then `A` is zero. -/
private theorem eq_zero_of_outputs_slstm {J : Type}
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    {A : Matrix n J ℝ} {F : Matrix (Fin 2) d ℝ → J → ℝ}
    (h : ∀ x ∈ O, ∀ j, F x.1 j + (x.2 0 ᵥ* A) j = 0) : A = 0 := by
  classical
  obtain ⟨⟨h₀, M₀⟩, hx₀⟩ := hne
  refine Matrix.ext fun k j => ?_
  let E : Matrix (Fin 2) n ℝ := Matrix.of fun _ l => if l = k then 1 else 0
  have hcont : Continuous fun s : ℝ => (h₀, M₀ + s • E) := by fun_prop
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, (h₀, M₀ + s • E) ∈ O :=
    hcont.continuousAt.preimage_mem_nhds (by
      simp only [zero_smul, add_zero]
      exact hO.mem_nhds hx₀)
  obtain ⟨s, hs, hs0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] 0)).exists
  have h3 := h _ hs j
  have h4 := h _ hx₀ j
  have h5 : ((M₀ + s • E) 0 ᵥ* A) j = (M₀ 0 ᵥ* A) j + s * A k j := by
    have h6 : (M₀ + s • E) 0 = M₀ 0 + s • E 0 := rfl
    have h7 : (E 0 ᵥ* A) j = A k j := by
      simp only [E, vecMul, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h6, add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, h7, smul_eq_mul]
  simp only at h3 h4
  rw [h5] at h3
  exact (mul_eq_zero.1 (show s * A k j = 0 by linarith)).resolve_left hs0

/-- **The change of basis:** if the hidden state moves by `h Z`, and the arguments of the gates at
the second token stand still for all hidden states and all outputs `M` near some point, then
`Z ∈ 𝔤`, the matrix `W` moves by `-Z W`, and the matrix `R` and the row `b` stand still. -/
private theorem lie_of_still_slstm {J : Type} [Fintype J] (hJ : IsEmpty J → IsEmpty d)
    {χ : Normalization} (hχ : χ.Pos) {Z : Matrix d d ℝ} {W W' : Matrix d J ℝ} {R' : Matrix ρ J ℝ}
    {b' : J → ℝ} {y : d → ℝ} (hy : ∀ j, (y ᵥ* W) j ≠ 0) [DecidableEq ρ] {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1)
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ x ∈ O, ∀ j, (tangent χ Z (χ.map x.1) * W + χ.map x.1 * W') 1 j + b' j
      + (x.2 0 ᵥ* (K * R')) j = 0) :
    Z ∈ χ.lie d ∧ W' = -(Z * W) ∧ R' = 0 ∧ b' = 0 := by
  classical
  obtain ⟨⟨h₀, M₀⟩, hx₀⟩ := hne
  -- the arguments do not depend on the output of the first token
  have h1 : K * R' = 0 := eq_zero_of_outputs_slstm hO ⟨_, hx₀⟩ (F := fun h j =>
    (tangent χ Z (χ.map h) * W + χ.map h * W') 1 j + b' j) h
  have hR : R' = 0 := by
    obtain ⟨K', hK'⟩ := hK
    rw [← Matrix.one_mul R', ← hK', Matrix.mul_assoc, h1, Matrix.mul_zero]
  -- the equation holds at all inputs
  have h2 : ∀ (v : Matrix (Fin 2) d ℝ) j, (tangent χ Z v * W + v * W') 1 j + b' j = 0 := by
    intro v j
    have ha : AnalyticOnNhd ℝ (fun v : Matrix (Fin 2) d ℝ =>
        (tangent χ Z v * W + v * W') 1 j + b' j) Set.univ := fun v _ =>
      (AnalyticAt.fun_add
        (analyticAt_mul_apply
          (fun l => analyticAt_entry (analyticAt_tangent χ Z analyticAt_id) 1 l)
          fun _ => analyticAt_const)
        (analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id 1 l)
          fun _ => analyticAt_const)).fun_add analyticAt_const
    refine eq_zero_of_comp_map hχ ha (fun u => ?_) v
    refine (ha.comp (Normalization.analyticOnNhd_map hχ)
      (Set.mapsTo_univ _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ h₀) ?_ (Set.mem_univ u)
    have hcont : Continuous fun u : Matrix (Fin 2) d ℝ => (u, M₀) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hx₀)] with u hu
    have h3 := h _ hu j
    rw [h1, vecMul_zero, Pi.zero_apply, add_zero] at h3
    exact h3
  have hb : b' = 0 := funext fun j => by
    have h3 := h2 0 j
    rwa [tangent_zero_slstm, Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.zero_apply,
      zero_add] at h3
  rcases isEmpty_or_nonempty J with hJe | hJn
  · have hd := hJ hJe
    have hZ : Z = 0 := Subsingleton.elim _ _
    exact ⟨hZ ▸ zero_mem _, Subsingleton.elim _ _, hR, hb⟩
  · obtain ⟨hZ, hW⟩ := mem_lie_of_tangent (T := Fin 2) hy fun j => ⟨1, fun v => by
      have h3 := h2 v j
      rwa [hb, Pi.zero_apply, add_zero] at h3⟩
    exact ⟨hZ, hW, hR, hb⟩

/-- If two matrices have the same product with `P`, differ in a row only in the column `j`, and the
row `j` of `P` is not zero, then they agree in this column too. -/
private theorem eq_of_mul_eq_slstm {T : Type} {A B : Matrix T n ℝ} {P : Matrix n d ℝ} {j : n}
    (hj : P j ≠ 0) (h : A * P = B * P) {t : T} (hk : ∀ k, k ≠ j → A t k = B t k) :
    A t j = B t j := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, P j l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hj (funext hall)
  have h4 := congrFun (congrFun h t) l
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j] at h4
  · rw [← sub_mul] at h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hl)
  · intro k _ hkj
    rw [hk k hkj, sub_self]
  · exact fun hj => absurd (Finset.mem_univ j) hj

/-- The arguments of the gates without recurrent weights and biases. -/
private theorem arg_zero_slstm {J : Type} (W : Matrix d J ℝ) (v : d → ℝ) (r : ρ → ℝ) :
    arg W 0 0 v r = v ᵥ* W := by
  rw [arg, vecMul_zero, add_zero, add_zero]

/-- **The input gates:** if their arguments at the two tokens move by the same amount for all hidden
states and all outputs near some point, then the matrices `W_i` and `R_i` stand still. -/
private theorem input_of_still [DecidableEq ρ] {χ : Normalization} (hχ : χ.Pos)
    {W' : Matrix d n ℝ} {R' : Matrix ρ n ℝ} {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1)
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ x ∈ O, ∀ j, ((χ.map x.1 * W') 1 j - (χ.map x.1 * W') 0 j)
      + (x.2 0 ᵥ* (K * R')) j = 0) : W' = 0 ∧ R' = 0 := by
  classical
  have h1 : K * R' = 0 := eq_zero_of_outputs_slstm hO hne
    (F := fun h j => (χ.map h * W') 1 j - (χ.map h * W') 0 j) h
  obtain ⟨⟨h₀, M₀⟩, hx₀⟩ := hne
  refine ⟨Matrix.ext fun l j => ?_, ?_⟩
  · -- the equation holds at all inputs
    have ha : AnalyticOnNhd ℝ (fun v : Matrix (Fin 2) d ℝ => (v * W') 1 j - (v * W') 0 j)
        Set.univ := fun v _ =>
      (analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id 1 l)
        fun _ => analyticAt_const).fun_sub
      (analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id 0 l)
        fun _ => analyticAt_const)
    have h2 := eq_zero_of_comp_map hχ ha (fun u => by
      refine (ha.comp (Normalization.analyticOnNhd_map hχ)
        (Set.mapsTo_univ _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ h₀) ?_ (Set.mem_univ u)
      have hcont : Continuous fun u : Matrix (Fin 2) d ℝ => (u, M₀) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hx₀)] with u hu
      have h3 := h _ hu j
      rw [h1, vecMul_zero, Pi.zero_apply, add_zero] at h3
      exact h3) (Matrix.of fun t k => if t = 1 then (if k = l then 1 else 0) else 0)
    show W' l j = 0
    simpa only [Matrix.mul_apply, Matrix.of_apply, ite_true, zero_ne_one, ite_false, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, sub_zero]
      using h2
  · obtain ⟨K', hK'⟩ := hK
    rw [← Matrix.one_mul R', ← hK', Matrix.mul_assoc, h1, Matrix.mul_zero]

/-! ### One token of one cell, as a function of its numbers -/

/-- The gates whose numbers become independent. The input gate is `exp 0 = 1`. -/
private inductive Num
  | f | o | z
  deriving DecidableEq

private instance : Fintype Num := ⟨{.f, .o, .z}, fun g => by cases g <;> decide⟩

/-- The gate that belongs to a number. -/
private def Num.gate : Num → Gate
  | .f => .f
  | .o => .o
  | .z => .z

/-- The content of a cell after a token, from its numbers `s` and the content `c` before it. The
number of the new content `z` stands for `z = 2 ς - 1`. -/
private noncomputable def newC (s : Num → ℝ) (c : ℝ) : ℝ :=
  s .f * c + (2 * s .z - 1)

/-- The normalizer of a cell after a token. -/
private noncomputable def newV (s : Num → ℝ) (ν : ℝ) : ℝ :=
  s .f * ν + 1

/-- The output of a cell after a token. -/
private noncomputable def newM (s : Num → ℝ) (c ν : ℝ) : ℝ :=
  s .o * (newC s c / newV s ν)

/-- The motion of the content after a token, when the arguments of the gates move by `a` and the
content before the token by `γ`. -/
private noncomputable def moveC (s : Num → ℝ) (c : ℝ) (a : Gate → ℝ) (γ : ℝ) : ℝ :=
  s .f * (1 - s .f) * a .f * c + s .f * γ
    + (a .i * (2 * s .z - 1) + (1 - (2 * s .z - 1) ^ 2) * a .z)

/-- The motion of the normalizer after a token. -/
private noncomputable def moveV (s : Num → ℝ) (ν : ℝ) (a : Gate → ℝ) (η : ℝ) : ℝ :=
  s .f * (1 - s .f) * a .f * ν + s .f * η + a .i

/-- The motion of the output after a token. -/
private noncomputable def moveM (s : Num → ℝ) (c ν : ℝ) (a : Gate → ℝ) (γ η : ℝ) : ℝ :=
  s .o * (1 - s .o) * a .o * (newC s c / newV s ν)
    + s .o * ((moveC s c a γ * newV s ν - newC s c * moveV s ν a η) / newV s ν ^ 2)

/-- The motion of the output of one cell after the token `t` of two tokens. -/
private noncomputable def cellMove (s₀ s₁ : Num → ℝ) (a : Fin 2 → Gate → ℝ) (t : Fin 2) : ℝ :=
  if t = 0 then moveM s₀ 0 0 (a 0) 0 0
    else moveM s₁ (newC s₀ 0) (newV s₀ 0) (a 1) (moveC s₀ 0 (a 0) 0) (moveV s₀ 0 (a 0) 0)

/-- The motion of one cell is additive in the motion of the arguments. -/
private theorem cellMove_add (s₀ s₁ : Num → ℝ) (a b : Fin 2 → Gate → ℝ) (t : Fin 2) :
    cellMove s₀ s₁ (fun t g => a t g + b t g) t = cellMove s₀ s₁ a t + cellMove s₀ s₁ b t := by
  unfold cellMove moveM moveC moveV
  split_ifs <;> ring

/-- The motion of one cell is homogeneous in the motion of the arguments. -/
private theorem cellMove_smul (s₀ s₁ : Num → ℝ) (x : ℝ) (a : Fin 2 → Gate → ℝ) (t : Fin 2) :
    cellMove s₀ s₁ (fun t g => x * a t g) t = x * cellMove s₀ s₁ a t := by
  unfold cellMove moveM moveC moveV
  split_ifs <;> ring

/-- **The redundant bias:** a cell stands still if only the argument of its input gate moves, by the
same amount at both tokens. -/
private theorem cellMove_bias (s₀ s₁ : Num → ℝ) (β : ℝ) (t : Fin 2) :
    cellMove s₀ s₁ (fun _ g => if g = .i then β else 0) t = 0 := by
  have h1 : ∀ s c, moveC s c (fun g => if g = .i then β else 0) (β * c) = β * newC s c := by
    intro s c
    simp only [moveC, newC, reduceCtorEq, ite_true, ite_false]
    ring
  have h2 : ∀ s ν, moveV s ν (fun g => if g = .i then β else 0) (β * ν) = β * newV s ν := by
    intro s ν
    simp only [moveV, newV, reduceCtorEq, ite_true, ite_false]
    ring
  have h3 : ∀ s c ν, moveM s c ν (fun g => if g = .i then β else 0) (β * c) (β * ν) = 0 := by
    intro s c ν
    rw [moveM, h1, h2]
    simp only [reduceCtorEq, ite_false]
    ring
  have h4 := h1 s₀ 0
  have h5 := h2 s₀ 0
  have h6 := h3 s₀ 0 0
  rw [mul_zero] at h4 h5 h6
  unfold cellMove
  split_ifs
  · exact h6
  · rw [h4, h5]
    exact h3 _ _ _

/-- The three numbers of a cell at one token, with the new content `z` in place of its number. -/
private noncomputable def nums (f o z : ℝ) : Num → ℝ
  | .f => f
  | .o => o
  | .z => (z + 1) / 2

/-- The content of a cell with the numbers `f, o, z`. -/
private theorem newC_nums (f o z c : ℝ) : newC (nums f o z) c = f * c + z := by
  unfold newC nums
  ring

/-- The normalizer of a cell with the numbers `f, o, z`. -/
private theorem newV_nums (f o z ν : ℝ) : newV (nums f o z) ν = f * ν + 1 := rfl

/-- The output of a cell with the numbers `f, o, z`. -/
private theorem newM_nums (f o z c ν : ℝ) :
    newM (nums f o z) c ν = o * ((f * c + z) / (f * ν + 1)) := by
  rw [newM, newC_nums, newV_nums]
  rfl

/-- The motion of the output of a cell with the numbers `f, o, z`. -/
private theorem moveM_nums (f o z c ν : ℝ) (a : Gate → ℝ) (γ η : ℝ) :
    moveM (nums f o z) c ν a γ η
      = o * (1 - o) * a .o * ((f * c + z) / (f * ν + 1))
        + o * (((f * (1 - f) * a .f * c + f * γ + (a .i * z + (1 - z ^ 2) * a .z)) * (f * ν + 1)
          - (f * c + z) * (f * (1 - f) * a .f * ν + f * η + a .i)) / (f * ν + 1) ^ 2) := by
  rw [moveM, newC_nums, newV_nums]
  unfold moveC moveV nums
  ring

/-- The motion of the output of a cell whose forget gate is `0`. -/
private theorem moveM_nums_zero (o z c ν : ℝ) (a : Gate → ℝ) (γ η : ℝ) :
    moveM (nums 0 o z) c ν a γ η = o * (1 - o) * a .o * z + o * ((1 - z ^ 2) * a .z) := by
  rw [moveM_nums]
  simp only [zero_mul, zero_add, div_one, one_pow, mul_one]
  ring

/-- The output of a cell whose forget gate is `0`. -/
private theorem newM_nums_zero (o z c ν : ℝ) : newM (nums 0 o z) c ν = o * z := by
  rw [newM_nums, zero_mul, zero_mul, zero_add, zero_add, div_one]

/-- **One token of one cell:** if the motion of the output is the same for all numbers with `f = 0`
that give the same output `M ≠ 0`, the arguments of the output gate and of the new content stand
still. -/
private theorem token_rigid {M D c ν γ η : ℝ} (hM : M ≠ 0) {a : Gate → ℝ}
    (h : ∀ x : ℝ, x ≠ 0 → moveM (nums 0 (M / x) x) c ν a γ η = D) : a .o = 0 ∧ a .z = 0 := by
  have e1 := h 1 one_ne_zero
  have e2 := h (-1) (neg_ne_zero.2 one_ne_zero)
  have e3 := h 2 two_ne_zero
  rw [moveM_nums_zero] at e1 e2 e3
  have ho : a .o = 0 := (mul_eq_zero.1 (show M ^ 2 * a .o = 0 by
    linear_combination (1 / 2) * e2 - (1 / 2) * e1)).resolve_left (pow_ne_zero 2 hM)
  rw [ho] at e1 e3
  exact ⟨ho, (mul_eq_zero.1 (show M * a .z = 0 by
    linear_combination (2 / 3) * e1 - (2 / 3) * e3)).resolve_left hM⟩

/-- **Two tokens of one cell:** if the motion of the outputs is the same for all numbers that give
the same outputs `M₀, M₁ ≠ 0`, then at the second token the arguments of the gates `f`, `o` and of
`z` stand still, and that of the input gate moves as at the first token. -/
private theorem cell_rigid {M₀ M₁ : ℝ} (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) {a : Fin 2 → Gate → ℝ}
    (h : ∀ s₀ s₁ s₀' s₁' : Num → ℝ, -1 < s₁ .f → -1 < s₁' .f → newM s₀ 0 0 = M₀ →
      newM s₁ (newC s₀ 0) (newV s₀ 0) = M₁ → newM s₀' 0 0 = M₀ →
      newM s₁' (newC s₀' 0) (newV s₀' 0) = M₁ →
      ∀ t, cellMove s₀ s₁ a t = cellMove s₀' s₁' a t) :
    (∀ g : Num, a 1 g.gate = 0) ∧ a 1 .i = a 0 .i := by
  have hs : ∀ {M : ℝ} (x c ν : ℝ), x ≠ 0 → newM (nums 0 (M / x) x) c ν = M := by
    intro M x c ν hx
    rw [newM_nums_zero, div_mul_cancel₀ _ hx]
  have hf : ∀ o z : ℝ, -1 < nums 0 o z .f := fun o z => neg_one_lt_zero
  -- the first token
  obtain ⟨-, hz₀⟩ := token_rigid (c := 0) (ν := 0) (γ := 0) (η := 0) (a := a 0)
    (D := moveM (nums 0 (M₀ / 1) 1) 0 0 (a 0) 0 0) hM₀ fun x hx =>
      h _ _ _ _ (hf (M₁ / 1) 1) (hf (M₁ / 1) 1) (hs x _ _ hx) (hs 1 _ _ one_ne_zero)
        (hs 1 _ _ one_ne_zero) (hs 1 _ _ one_ne_zero) 0
  -- the content and the normalizer after the first token are `1`
  have hC : newC (nums 0 (M₀ / 1) 1) 0 = 1 := by rw [newC_nums]; ring
  have hV : newV (nums 0 (M₀ / 1) 1) 0 = 1 := by rw [newV_nums]; ring
  have hC' : moveC (nums 0 (M₀ / 1) 1) 0 (a 0) 0 = a 0 .i := by
    unfold moveC nums
    ring
  have hV' : moveV (nums 0 (M₀ / 1) 1) 0 (a 0) 0 = a 0 .i := by
    unfold moveV nums
    ring
  have h1 : ∀ s, -1 < s .f → newM s 1 1 = M₁ → moveM s 1 1 (a 1) (a 0 .i) (a 0 .i)
      = moveM (nums 0 (M₁ / 1) 1) 1 1 (a 1) (a 0 .i) (a 0 .i) := by
    intro s hs1 hs2
    have h2 := h (nums 0 (M₀ / 1) 1) s (nums 0 (M₀ / 1) 1) (nums 0 (M₁ / 1) 1) hs1 (hf _ _)
      (hs 1 _ _ one_ne_zero) (by rw [hC, hV]; exact hs2) (hs 1 _ _ one_ne_zero)
      (hs 1 _ _ one_ne_zero) 1
    simp only [cellMove, one_ne_zero, ite_false, hC, hV, hC', hV'] at h2
    exact h2
  -- the second token with the forget gate `0`
  obtain ⟨ho, hz⟩ := token_rigid hM₁ fun x hx => h1 _ (hf _ _) (hs x _ _ hx)
  -- the forget gates `1` and `2` with the new content `0`
  have e1 := h1 (nums 1 (2 * M₁) 0) (show (-1 : ℝ) < 1 by norm_num) (by rw [newM_nums]; ring)
  have e2 := h1 (nums 2 (3 / 2 * M₁) 0) (show (-1 : ℝ) < 2 by norm_num) (by rw [newM_nums]; ring)
  rw [moveM_nums, moveM_nums_zero, ho, hz] at e1 e2
  have hi : a 1 .i = a 0 .i := sub_eq_zero.1 ((mul_eq_zero.1 (show
    M₁ * (a 1 .i - a 0 .i) = 0 by linear_combination (-2) * e1)).resolve_left hM₁)
  rw [hi] at e2
  have hf₁ : a 1 .f = 0 := (mul_eq_zero.1 (show M₁ * a 1 .f = 0 by
    linear_combination (-3) * e2)).resolve_left hM₁
  refine ⟨fun g => ?_, hi⟩
  cases g
  · exact hf₁
  · exact ho
  · exact hz

/-! ### The numbers of sLSTM cells for two tokens -/

/-- The numbers of the cell `j` at the token `t`. -/
private def slNum (ς : Fin 2 × (Num × n) → ℝ) (t : Fin 2) (j : n) : Num → ℝ :=
  fun g => ς (t, (g, j))

/-- The outputs of the cells as functions of the numbers. -/
private noncomputable def slM (ς : Fin 2 × (Num × n) → ℝ) : Matrix (Fin 2) n ℝ :=
  Matrix.of fun t j => if t = 0 then newM (slNum ς 0 j) 0 0
    else newM (slNum ς 1 j) (newC (slNum ς 0 j) 0) (newV (slNum ς 0 j) 0)

/-- The set of the independent numbers: the forget gates of the second token are above `-1`. -/
private def slDom : Set (Fin 2 × (Num × n) → ℝ) :=
  {ς | ∀ j, -1 < slNum ς 1 j .f}

omit [Fintype n] in
/-- The set of the independent numbers is connected. -/
private theorem isPreconnected_slDom : IsPreconnected (slDom : Set (Fin 2 × (Num × n) → ℝ)) := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab j => ?_
  have h1 : -1 < x (1, (.f, j)) := hx j
  have h2 : -1 < y (1, (.f, j)) := hy j
  show -1 < a * x (1, (.f, j)) + b * y (1, (.f, j))
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    linarith
  · nlinarith [mul_pos ha' (neg_lt_iff_pos_add.1 h1), mul_nonneg hb (neg_lt_iff_pos_add.1 h2).le]

/-- The normalizer after the first token is `1`. -/
private theorem newV_first (s : Num → ℝ) : newV s 0 = 1 := by
  rw [newV, mul_zero, zero_add]

/-- The normalizer after the first token is not zero. -/
private theorem newV_first_ne (s : Num → ℝ) : newV s 0 ≠ 0 :=
  (newV_first s).trans_ne one_ne_zero

omit [Fintype n] in
/-- The normalizers after the second token are positive. -/
private theorem newV_pos {ς : Fin 2 × (Num × n) → ℝ} (hς : ς ∈ slDom) (j : n) :
    0 < newV (slNum ς 1 j) (newV (slNum ς 0 j) 0) := by
  have h1 : -1 < slNum ς 1 j .f := hς j
  rw [newV_first, newV]
  linarith

/-- The motion of the arguments of the gates, when the inputs `v` move by `x.1` and the weights
along `x.2`, and the first token has the outputs `M₀`. -/
private noncomputable def slArg (C : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ)
    (v : Matrix (Fin 2) d ℝ) (M₀ : n → ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)))
    (j : n) (t : Fin 2) (g : Gate) : ℝ :=
  (x.1 * C + v * x.2.1) t (g, j) + x.2.2.2 (g, j)
    + if t = 0 then 0 else (M₀ ᵥ* (K * x.2.2.1)) (g, j)

/-- The motion of the outputs of the cells as a function of the numbers. -/
private noncomputable def slMove (C : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (v : Matrix (Fin 2) d ℝ) (ς : Fin 2 × (Num × n) → ℝ) :
    (Matrix (Fin 2) d ℝ × (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)))
      →ₗ[ℝ] Matrix (Fin 2) n ℝ where
  toFun x := Matrix.of fun t j => cellMove (slNum ς 0 j) (slNum ς 1 j)
    (slArg C K v (slM ς 0) x j) t
  map_add' x y := by
    refine Matrix.ext fun t j => ?_
    refine Eq.trans ?_ (cellMove_add _ _ _ _ t)
    show cellMove _ _ _ t = _
    congr 1
    funext t g
    simp only [slArg, Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, vecMul_add,
      Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    refine Matrix.ext fun t j => ?_
    refine Eq.trans ?_ (cellMove_smul _ _ _ _ t)
    show cellMove _ _ _ t = _
    congr 1
    funext t g
    simp only [slArg, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul,
      vecMul_smul, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

/-- The entries of the motion. -/
private theorem slMove_apply (C : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (v : Matrix (Fin 2) d ℝ) (ς : Fin 2 × (Num × n) → ℝ)
    (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ))) (t : Fin 2) (j : n) :
    slMove C K v ς x t j = cellMove (slNum ς 0 j) (slNum ς 1 j)
      (slArg C K v (slM ς 0) x j) t := rfl

/-- Numbers with given values for every cell and token. -/
private def mkNum (s₀ s₁ : n → Num → ℝ) : Fin 2 × (Num × n) → ℝ :=
  fun i => if i.1 = 0 then s₀ i.2.2 i.2.1 else s₁ i.2.2 i.2.1

omit [Fintype n] in
/-- The numbers of the first token. -/
private theorem slNum_mkNum_zero (s₀ s₁ : n → Num → ℝ) (j : n) :
    slNum (mkNum s₀ s₁) 0 j = s₀ j := rfl

omit [Fintype n] in
/-- The numbers of the second token. -/
private theorem slNum_mkNum_one (s₀ s₁ : n → Num → ℝ) (j : n) :
    slNum (mkNum s₀ s₁) 1 j = s₁ j := rfl

omit [Fintype n] in
/-- Numbers with given outputs. -/
private theorem slM_mkNum {s₀ s₁ : n → Num → ℝ} {M : Matrix (Fin 2) n ℝ}
    (h₀ : ∀ j, newM (s₀ j) 0 0 = M 0 j)
    (h₁ : ∀ j, newM (s₁ j) (newC (s₀ j) 0) (newV (s₀ j) 0) = M 1 j) :
    slM (mkNum s₀ s₁) = M := by
  refine Matrix.ext fun t j => ?_
  fin_cases t
  · exact h₀ j
  · exact h₁ j

/-- Numbers of all cells and tokens with the outputs `M`: `f = 0`, `z = 1` and `o = M`. -/
private noncomputable def outNum (M : Matrix (Fin 2) n ℝ) (t : Fin 2) (j : n) : Num → ℝ :=
  nums 0 (M t j) 1

omit [Fintype n] in
/-- The outputs at these numbers. -/
private theorem newM_outNum (M : Matrix (Fin 2) n ℝ) (t : Fin 2) (j : n) (c ν : ℝ) :
    newM (outNum M t j) c ν = M t j := by
  rw [outNum, newM_nums_zero, mul_one]

omit [Fintype n] in
/-- The outputs at these numbers, for all cells. -/
private theorem slM_outNum (M : Matrix (Fin 2) n ℝ) :
    slM (mkNum (outNum M 0) (outNum M 1)) = M :=
  slM_mkNum (fun _ => newM_outNum _ _ _ _ _) fun _ => newM_outNum _ _ _ _ _

omit [Fintype n] in
/-- These numbers lie in the set of the independent numbers. -/
private theorem outNum_mem (M : Matrix (Fin 2) n ℝ) :
    mkNum (outNum M 0) (outNum M 1) ∈ slDom := fun _ => neg_one_lt_zero

section Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}

/-- The content after a token is analytic in the numbers and the content before it. -/
private theorem analyticAt_newC {s : X → Num → ℝ} {c : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀) :
    AnalyticAt ℝ (fun x => newC (s x) (c x)) x₀ :=
  ((hs .f).fun_mul hc).fun_add ((analyticAt_const.fun_mul (hs .z)).fun_sub analyticAt_const)

/-- The normalizer after a token is analytic in the numbers and the normalizer before it. -/
private theorem analyticAt_newV {s : X → Num → ℝ} {ν : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hν : AnalyticAt ℝ ν x₀) :
    AnalyticAt ℝ (fun x => newV (s x) (ν x)) x₀ :=
  ((hs .f).fun_mul hν).fun_add analyticAt_const

/-- The output after a token is analytic where the normalizer is not zero. -/
private theorem analyticAt_newM {s : X → Num → ℝ} {c ν : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀)
    (hν : AnalyticAt ℝ ν x₀) (h0 : newV (s x₀) (ν x₀) ≠ 0) :
    AnalyticAt ℝ (fun x => newM (s x) (c x) (ν x)) x₀ :=
  (hs .o).fun_mul ((analyticAt_newC hs hc).div (analyticAt_newV hs hν) h0)

/-- The motion of the content is analytic. -/
private theorem analyticAt_moveC {s : X → Num → ℝ} {a : X → Gate → ℝ} {c γ : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀)
    (ha : ∀ g, AnalyticAt ℝ (fun x => a x g) x₀) (hγ : AnalyticAt ℝ γ x₀) :
    AnalyticAt ℝ (fun x => moveC (s x) (c x) (a x) (γ x)) x₀ := by
  have hz := (analyticAt_const (v := (2 : ℝ)).fun_mul (hs .z)).fun_sub (analyticAt_const (v := 1))
  exact (((((hs .f).fun_mul (analyticAt_const.fun_sub (hs .f))).fun_mul (ha .f)).fun_mul
    hc).fun_add ((hs .f).fun_mul hγ)).fun_add (((ha .i).fun_mul hz).fun_add
      ((analyticAt_const.fun_sub (hz.fun_pow 2)).fun_mul (ha .z)))

/-- The motion of the normalizer is analytic. -/
private theorem analyticAt_moveV {s : X → Num → ℝ} {a : X → Gate → ℝ} {ν η : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hν : AnalyticAt ℝ ν x₀)
    (ha : ∀ g, AnalyticAt ℝ (fun x => a x g) x₀) (hη : AnalyticAt ℝ η x₀) :
    AnalyticAt ℝ (fun x => moveV (s x) (ν x) (a x) (η x)) x₀ :=
  (((((hs .f).fun_mul (analyticAt_const.fun_sub (hs .f))).fun_mul (ha .f)).fun_mul
    hν).fun_add ((hs .f).fun_mul hη)).fun_add (ha .i)

/-- The motion of the output is analytic where the normalizer is not zero. -/
private theorem analyticAt_moveM {s : X → Num → ℝ} {a : X → Gate → ℝ} {c ν γ η : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀)
    (hν : AnalyticAt ℝ ν x₀) (h0 : newV (s x₀) (ν x₀) ≠ 0)
    (ha : ∀ g, AnalyticAt ℝ (fun x => a x g) x₀) (hγ : AnalyticAt ℝ γ x₀)
    (hη : AnalyticAt ℝ η x₀) :
    AnalyticAt ℝ (fun x => moveM (s x) (c x) (ν x) (a x) (γ x) (η x)) x₀ := by
  have h1 := analyticAt_newC hs hc
  have h2 := analyticAt_newV hs hν
  exact ((((hs .o).fun_mul (analyticAt_const.fun_sub (hs .o))).fun_mul (ha .o)).fun_mul
    (h1.div h2 h0)).fun_add ((hs .o).fun_mul ((((analyticAt_moveC hs hc ha hγ).fun_mul
      h2).fun_sub (h1.fun_mul (analyticAt_moveV hs hν ha hη))).div (h2.fun_pow 2)
        (pow_ne_zero 2 h0)))

/-- The outputs are analytic in the numbers. -/
private theorem analyticAt_slM {ς : X → Fin 2 × (Num × n) → ℝ} (hς : AnalyticAt ℝ ς x₀)
    (h0 : ς x₀ ∈ slDom) : AnalyticAt ℝ (fun x => slM (ς x)) x₀ := by
  have hs : ∀ t j g, AnalyticAt ℝ (fun x => slNum (ς x) t j g) x₀ := fun t j g =>
    analyticAt_pi_iff.1 hς (t, (g, j))
  refine analyticAt_matrix fun t j => ?_
  fin_cases t
  · exact analyticAt_newM (hs 0 j) analyticAt_const analyticAt_const
      (newV_first_ne _)
  · exact analyticAt_newM (hs 1 j) (analyticAt_newC (hs 0 j) analyticAt_const)
      (analyticAt_newV (hs 0 j) analyticAt_const) (newV_pos h0 j).ne'

/-- The motion of the outputs is analytic in the inputs and the numbers. -/
private theorem analyticAt_slMove (C : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (x' : Matrix (Fin 2) d ℝ ×
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)))
    {v : X → Matrix (Fin 2) d ℝ} {ς : X → Fin 2 × (Num × n) → ℝ} (hv : AnalyticAt ℝ v x₀)
    (hς : AnalyticAt ℝ ς x₀) (h0 : ς x₀ ∈ slDom) :
    AnalyticAt ℝ (fun x => slMove C K (v x) (ς x) x') x₀ := by
  have hs : ∀ t j g, AnalyticAt ℝ (fun x => slNum (ς x) t j g) x₀ := fun t j g =>
    analyticAt_pi_iff.1 hς (t, (g, j))
  have ha : ∀ j t g, AnalyticAt ℝ (fun x => slArg C K (v x) (slM (ς x) 0) x' j t g) x₀ := by
    intro j t g
    have h1 : AnalyticAt ℝ (fun x => (x'.1 * C + v x * x'.2.1) t (g, j) + x'.2.2.2 (g, j)) x₀ :=
      (analyticAt_const.fun_add (analyticAt_mul_apply (fun l => analyticAt_entry hv t l)
        fun _ => analyticAt_const)).fun_add analyticAt_const
    refine h1.fun_add ?_
    fin_cases t
    · exact analyticAt_const
    · exact Finset.analyticAt_fun_sum _ fun l _ =>
        (analyticAt_entry (analyticAt_slM hς h0) 0 l).fun_mul analyticAt_const
  have hc : AnalyticAt ℝ (fun _ : X => (0 : ℝ)) x₀ := analyticAt_const
  refine analyticAt_matrix fun t j => ?_
  simp only [slMove_apply]
  by_cases ht : t = 0
  · simp only [cellMove, ite_eq_left ht]
    exact analyticAt_moveM (hs 0 j) hc hc (newV_first_ne _) (ha j 0) hc hc
  · simp only [cellMove, ite_eq_right ht]
    exact analyticAt_moveM (hs 1 j) (analyticAt_newC (hs 0 j) hc) (analyticAt_newV (hs 0 j) hc)
      (newV_pos h0 j).ne' (ha j 1) (analyticAt_moveC (hs 0 j) hc (ha j 0) hc)
      (analyticAt_moveV (hs 0 j) hc (ha j 0) hc)

end Analytic

/-! ### The outputs of the cells at the weights of the paper -/

/-- The columns of the weights: zero for the input gates, and halved for the new content `z`,
because `tanh (x / 2) = 2 σ(x) - 1`. -/
private noncomputable def allCols (c : Matrix d (Num × n) ℝ) : Matrix d (Gate × n) ℝ :=
  Matrix.of fun l i => match i.1 with
    | .i => 0
    | .f => c l (.f, i.2)
    | .o => c l (.o, i.2)
    | .z => c l (.z, i.2) / 2

omit [Fintype n] in
/-- The arguments of the gates with a number, except `z`. -/
private theorem vecMul_allCols {c : Matrix d (Num × n) ℝ} (v : d → ℝ) {g : Num} (hg : g ≠ .z)
    (j : n) : (v ᵥ* allCols c) (g.gate, j) = (v ᵥ* c) (g, j) := by
  cases g with
  | f => rfl
  | o => rfl
  | z => exact absurd rfl hg

omit [Fintype n] in
/-- The argument of `z` at the halved columns. -/
private theorem vecMul_allCols_z {c : Matrix d (Num × n) ℝ} (v : d → ℝ) (j : n) :
    (v ᵥ* allCols c) (.z, j) = (v ᵥ* c) (.z, j) / 2 := by
  simp only [vecMul, dotProduct, allCols, Matrix.of_apply, Finset.sum_div, mul_div_assoc]

omit [Fintype n] in
/-- The argument of the input gate is zero. -/
private theorem vecMul_allCols_i {c : Matrix d (Num × n) ℝ} (v : d → ℝ) (j : n) :
    (v ᵥ* allCols c) (.i, j) = 0 := by
  simp only [vecMul, dotProduct, allCols, Matrix.of_apply, mul_zero, Finset.sum_const_zero]

omit [Fintype n] in
/-- One token whose input gates are `exp 0 = 1`, in terms of the numbers of the cells. -/
private theorem slstmStep_eq {e : Gate × n → ℝ} {c ν : n → ℝ} {s : Num → ℝ} {j : n}
    (hs : ∀ g : Num, g ≠ .z → Real.sigmoid (e (g.gate, j)) = s g) (hi : e (.i, j) = 0)
    (hz : Real.tanh (e (.z, j)) = 2 * s .z - 1) :
    (slstmStep e c ν).1 j = newC s (c j) ∧ (slstmStep e c ν).2.1 j = newV s (ν j) ∧
      (slstmStep e c ν).2.2 j = newM s (c j) (ν j) := by
  have hf : Real.sigmoid (e (.f, j)) = s .f := hs .f (by decide)
  have ho : Real.sigmoid (e (.o, j)) = s .o := hs .o (by decide)
  have h1 : (slstmStep e c ν).1 j = newC s (c j) := by
    show Real.sigmoid (e (.f, j)) * c j + Real.exp (e (.i, j)) * Real.tanh (e (.z, j)) = _
    rw [hf, hi, hz, Real.exp_zero, one_mul]
    rfl
  have h2 : (slstmStep e c ν).2.1 j = newV s (ν j) := by
    show Real.sigmoid (e (.f, j)) * ν j + Real.exp (e (.i, j)) = _
    rw [hf, hi, Real.exp_zero]
    rfl
  refine ⟨h1, h2, ?_⟩
  show Real.sigmoid (e (.o, j)) * ((slstmStep e c ν).1 j / (slstmStep e c ν).2.1 j) = _
  rw [ho, h1, h2]
  rfl

omit [Fintype n] in
/-- The motion of one token whose input gates are `exp 0 = 1`, in terms of the numbers of the
cells. -/
private theorem hasDerivAt_slstmStep_eq {e : ℝ → Gate × n → ℝ} {e' : Gate × n → ℝ}
    {c ν : ℝ → n → ℝ} {c' ν' : n → ℝ} {j : n}
    (he : ∀ i, HasDerivAt (fun x => e x i) (e' i) 0)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (c' j) 0)
    (hν : ∀ j, HasDerivAt (fun x => ν x j) (ν' j) 0) {s : Num → ℝ}
    (hs : ∀ g : Num, g ≠ .z → Real.sigmoid (e 0 (g.gate, j)) = s g) (hi : e 0 (.i, j) = 0)
    (hz : Real.tanh (e 0 (.z, j)) = 2 * s .z - 1) (h0 : newV s (ν 0 j) ≠ 0) {lam γ η : ℝ}
    {a : Gate → ℝ} (ha : ∀ g, e' (g, j) = lam * a g) (hγ : c' j = lam * γ)
    (hη : ν' j = lam * η) :
    HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).1 j) (lam * moveC s (c 0 j) a γ) 0 ∧
      HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).2.1 j) (lam * moveV s (ν 0 j) a η) 0 ∧
      HasDerivAt (fun x => (slstmStep (e x) (c x) (ν x)).2.2 j)
        (lam * moveM s (c 0 j) (ν 0 j) a γ η) 0 := by
  have hf : Real.sigmoid (e 0 (.f, j)) = s .f := hs .f (by decide)
  have ho : Real.sigmoid (e 0 (.o, j)) = s .o := hs .o (by decide)
  obtain ⟨e1, e2, -⟩ := slstmStep_eq (c := c 0) (ν := ν 0) hs hi hz
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_slstmStep (C' := lam * moveC s (c 0 j) a γ)
    (N' := lam * moveV s (ν 0 j) a η) j he hc hν (by rw [e2]; exact h0)
    (by
      rw [hf, hi, hz, ha, ha, ha, hγ, Real.exp_zero, moveC]
      ring)
    (by
      rw [hf, hi, ha, ha, hη, Real.exp_zero, moveV]
      ring)
  refine ⟨h1, h2, h3.congr_deriv ?_⟩
  rw [e1, e2, ho, ha, moveM]
  ring

/-- The numbers that belong to the inputs `v` and the factor `lam`. -/
private noncomputable def gateSig (c : Matrix d (Num × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ) :
    Fin 2 × (Num × n) → ℝ :=
  fun i => (1 + Real.exp (-(lam * (v * c) i.1 i.2)))⁻¹

omit [Fintype n] in
/-- The sigmoids of the arguments are the numbers. -/
private theorem sigmoid_gate (c : Matrix d (Num × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    (t : Fin 2) (j : n) {g : Num} (hg : g ≠ .z) :
    Real.sigmoid ((v t ᵥ* (lam • allCols c)) (g.gate, j)) = slNum (gateSig c lam v) t j g := by
  rw [vecMul_smul, Pi.smul_apply, vecMul_allCols _ hg, Real.sigmoid_def]
  rfl

omit [Fintype n] in
/-- The hyperbolic tangent of the argument of `z` in terms of its number. -/
private theorem tanh_gate (c : Matrix d (Num × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    (t : Fin 2) (j : n) :
    Real.tanh ((v t ᵥ* (lam • allCols c)) (.z, j)) = 2 * slNum (gateSig c lam v) t j .z - 1 := by
  rw [vecMul_smul, Pi.smul_apply, vecMul_allCols_z, smul_eq_mul, ← mul_div_assoc, tanh_half_slstm,
    Real.sigmoid_def]
  rfl

omit [Fintype n] in
/-- The argument of the input gate vanishes for every factor. -/
private theorem input_gate (c : Matrix d (Num × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    (t : Fin 2) (j : n) : (v t ᵥ* (lam • allCols c)) (.i, j) = 0 := by
  rw [vecMul_smul, Pi.smul_apply, vecMul_allCols_i, smul_zero]

omit [Fintype n] in
/-- The numbers that belong to inputs lie in the set of the independent numbers. -/
private theorem gateSig_mem (c : Matrix d (Num × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ) :
    gateSig c lam v ∈ slDom := fun j => by
  have h1 : 0 < slNum (gateSig c lam v) 1 j .f :=
    inv_pos.2 (add_pos one_pos (Real.exp_pos _))
  linarith

/-- The states of the cells after the two tokens, in terms of the numbers. -/
private theorem slstmStates_eq (c : Matrix d (Num × n) ℝ) (lam : ℝ) (K : Matrix n ρ ℝ)
    (v : Matrix (Fin 2) d ℝ) (j : n) :
    ((slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).1 j
        = newC (slNum (gateSig c lam v) 0 j) 0 ∧
      (slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).2.1 j
        = newV (slNum (gateSig c lam v) 0 j) 0 ∧
      (slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).2.2 j = slM (gateSig c lam v) 0 j) ∧
    (slstmStates (lam • allCols c) 0 0 K v (Fin.succ 1)).2.2 j = slM (gateSig c lam v) 1 j := by
  have h0 := slstmStep_eq (c := 0) (ν := 0) (e := v 0 ᵥ* (lam • allCols c)) (j := j)
    (fun g hg => sigmoid_gate c lam v 0 j hg) (input_gate c lam v 0 j) (tanh_gate c lam v 0 j)
  have e0 : slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)
      = slstmStep (v 0 ᵥ* (lam • allCols c)) 0 0 := by
    rw [← arg_zero_slstm (lam • allCols c) (v 0) ((0 : n → ℝ) ᵥ* K)]
    rfl
  have h1 := slstmStep_eq (c := (slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).1)
    (ν := (slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).2.1)
    (e := v 1 ᵥ* (lam • allCols c)) (j := j)
    (fun g hg => sigmoid_gate c lam v 1 j hg) (input_gate c lam v 1 j) (tanh_gate c lam v 1 j)
  have e1 : slstmStates (lam • allCols c) 0 0 K v (Fin.succ 1)
      = slstmStep (v 1 ᵥ* (lam • allCols c))
        (slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).1
        (slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).2.1 := by
    rw [← arg_zero_slstm (lam • allCols c) (v 1)
      ((slstmStates (lam • allCols c) 0 0 K v (Fin.succ 0)).2.2 ᵥ* K)]
    rfl
  rw [← e0] at h0
  rw [← e1, h0.1, h0.2.1] at h1
  exact ⟨h0, h1.2.2⟩

/-- The derivatives of the outputs of the cells along a line, at the weights of the paper. -/
private theorem hasDerivAt_slstm_out (c : Matrix d (Num × n) ℝ) (lam : ℝ) (K K' : Matrix n ρ ℝ)
    (v v' : Matrix (Fin 2) d ℝ)
    (w' : Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ))
    (t : Fin 2) (j : n) :
    HasDerivAt (fun s : ℝ => (slstmStates (lam • allCols c + s • lam • w'.1)
        (0 + s • lam • w'.2.1) (0 + s • lam • w'.2.2) (K + s • K') (v + s • v') t.succ).2.2 j)
      (lam * slMove (allCols c) K v (gateSig c lam v) (v', w') t j) 0 := by
  have hline : ∀ x x' : ℝ, HasDerivAt (fun s : ℝ => x + s * x') x' 0 := fun x x' => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
  -- the arguments of the gates, if the outputs before the token move along a curve
  have he : ∀ (t : Fin 2) (m : ℝ → n → ℝ) (m' : n → ℝ),
      (∀ j, HasDerivAt (fun s => m s j) (m' j) 0) → ∀ i,
      HasDerivAt (fun s : ℝ => arg (lam • allCols c + s • lam • w'.1) (0 + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2) ((v + s • v') t) (m s ᵥ* (K + s • K')) i)
        (lam * ((v' * allCols c + v * w'.1) t i + w'.2.2 i + (m 0 ᵥ* (K * w'.2.1)) i)) 0 := by
    intro t m m' hm i
    have e1 := hasDerivAt_vecMul_slstm (j := i) (s := 0) (r := fun s => (v + s • v') t)
      (r' := v' t) (R := fun s => lam • allCols c + s • lam • w'.1) (R' := lam • w'.1)
      (fun l => hline _ _) (fun l => hline _ _)
    have e2 := fun l => hasDerivAt_vecMul_slstm (j := l) (s := 0)
      (R := fun s => K + s • K') (R' := K') hm (fun l => hline _ _)
    have e3 := hasDerivAt_vecMul_slstm (j := i) (s := 0)
      (R := fun s => 0 + s • lam • w'.2.1) (R' := lam • w'.2.1) e2 (fun l => hline _ _)
    refine ((e1.add e3).add (hline 0 (lam * w'.2.2 i))).congr_deriv ?_
    have e4 : ∀ (a : Matrix (Fin 2) d ℝ) (b : Matrix d (Gate × n) ℝ), (a * b) t i = (a t ᵥ* b) i :=
      fun _ _ => rfl
    simp only [zero_smul, add_zero, vecMul_zero, Pi.zero_apply, zero_add, vecMul_smul,
      Pi.smul_apply, smul_eq_mul, vecMul_vecMul, Matrix.add_apply, e4]
    ring
  have he0 : ∀ (t : Fin 2) (r : ρ → ℝ), arg (lam • allCols c + (0 : ℝ) • lam • w'.1)
      (0 + (0 : ℝ) • lam • w'.2.1) (0 + (0 : ℝ) • lam • w'.2.2) ((v + (0 : ℝ) • v') t) r
        = v t ᵥ* (lam • allCols c) := by
    intro t r
    rw [zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero, add_zero,
      arg_zero_slstm]
  have hst : slstmStates (lam • allCols c + (0 : ℝ) • lam • w'.1) (0 + (0 : ℝ) • lam • w'.2.1)
        (0 + (0 : ℝ) • lam • w'.2.2) (K + (0 : ℝ) • K') (v + (0 : ℝ) • v')
          = slstmStates (lam • allCols c) 0 0 K v := by
    simp only [zero_smul, add_zero]
  -- the first token
  have h0 : ∀ j, _ := fun j => hasDerivAt_slstmStep_eq (j := j) (c := fun _ => 0) (c' := 0)
    (ν := fun _ => 0) (ν' := 0) (γ := 0) (η := 0)
    (a := slArg (allCols c) K v (slM (gateSig c lam v) 0) (v', w') j 0) (lam := lam)
    (s := slNum (gateSig c lam v) 0 j)
    (he 0 (fun _ => 0) 0 fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
    (fun _ => hasDerivAt_const _ _)
    (fun g hg => by rw [he0]; exact sigmoid_gate c lam v 0 j hg)
    (by rw [he0]; exact input_gate c lam v 0 j)
    (by rw [he0]; exact tanh_gate c lam v 0 j) (newV_first_ne _)
    (fun g => by
      rw [zero_vecMul]
      rfl) (mul_zero _).symm (mul_zero _).symm
  fin_cases t
  · exact (h0 j).2.2
  · -- the content, the normalizer and the output after the first token
    have hst0 := fun j => (slstmStates_eq c lam K v j).1
    rw [← hst] at hst0
    let S : ℝ → (n → ℝ) × (n → ℝ) × (n → ℝ) := fun s =>
      slstmStates (lam • allCols c + s • lam • w'.1) (0 + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2) (K + s • K') (v + s • v') (Fin.succ 0)
    have hSc : (S 0).1 j = newC (slNum (gateSig c lam v) 0 j) 0 := (hst0 j).1
    have hSν : (S 0).2.1 j = newV (slNum (gateSig c lam v) 0 j) 0 := (hst0 j).2.1
    have hSm : (S 0).2.2 = slM (gateSig c lam v) 0 := funext fun j => (hst0 j).2.2
    -- the second token
    have h1 := hasDerivAt_slstmStep_eq (j := j)
      (c := fun s => (S s).1) (ν := fun s => (S s).2.1)
      (γ := moveC (slNum (gateSig c lam v) 0 j) 0
        (slArg (allCols c) K v (slM (gateSig c lam v) 0) (v', w') j 0) 0)
      (η := moveV (slNum (gateSig c lam v) 0 j) 0
        (slArg (allCols c) K v (slM (gateSig c lam v) 0) (v', w') j 0) 0)
      (a := slArg (allCols c) K v (slM (gateSig c lam v) 0) (v', w') j 1) (lam := lam)
      (s := slNum (gateSig c lam v) 1 j)
      (he 1 (fun s : ℝ => (S s).2.2) _ fun j => (h0 j).2.2) (fun j => (h0 j).1)
      (fun j => (h0 j).2.1)
      (fun g hg => by rw [he0]; exact sigmoid_gate c lam v 1 j hg)
      (by rw [he0]; exact input_gate c lam v 1 j)
      (by rw [he0]; exact tanh_gate c lam v 1 j)
      (by
        simp only [hSν]
        exact (newV_pos (gateSig_mem c lam v) j).ne')
      (fun g => by
        simp only [hSm]
        rfl) rfl rfl
    have h2 := h1.2.2
    simp only [hSc, hSν] at h2
    exact h2

/-! ### The properties of the numbers -/

omit [Fintype n] in
/-- The motion of a cell with the numbers `f = 0`, `z = 1` and `o = M`: only the argument of the
output gate matters. -/
private theorem cellMove_outNum (M : Matrix (Fin 2) n ℝ) (a : Fin 2 → Gate → ℝ) (t : Fin 2)
    (j : n) : cellMove (outNum M 0 j) (outNum M 1 j) a t = a t .o * (M t j * (1 - M t j)) := by
  unfold cellMove outNum
  by_cases ht : t = 0
  · subst ht
    rw [ite_eq_left rfl, moveM_nums_zero]
    ring
  · obtain rfl : t = 1 := by omega
    rw [ite_eq_right ht, moveM_nums_zero]
    ring

/-- At generic values of the outputs there are numbers with these outputs that let every motion of
the inputs through. -/
private theorem slstm_push [DecidableEq d] {C : Matrix d (Gate × n) ℝ}
    (K : Matrix n ρ ℝ) {P : Matrix n d ℝ}
    (hC : ((Matrix.of fun l j => C l (Gate.o, j)) * P).det ≠ 0) :
    Generically fun M : Matrix (Fin 2) n ℝ => ∃ ς ∈ (slDom : Set (Fin 2 × (Num × n) → ℝ)),
      slM ς = M ∧ ∀ v, Function.Injective fun v' => slMove C K v ς (v', 0) * P := by
  -- the matrix that the inputs of one token pass
  let B : (n → ℝ) → Matrix d d ℝ := fun m =>
    (Matrix.of fun l j => C l (Gate.o, j) * (m j * (1 - m j))) * P
  have hG : ∀ t : Fin 2, Generically fun M : Matrix (Fin 2) n ℝ => (B (M t)).det ≠ 0 := by
    intro t
    refine ⟨_, fun M _ => analyticAt_det_slstm fun a b => ?_, ⟨Matrix.of fun _ _ => 1 / 2, ?_⟩,
      fun M hM => hM⟩
    · refine analyticAt_mul_apply (fun l => ?_) fun _ => analyticAt_const
      have h1 : AnalyticAt ℝ (fun M : Matrix (Fin 2) n ℝ => M t l) M :=
        analyticAt_entry analyticAt_id t l
      exact analyticAt_const.fun_mul (h1.fun_mul (analyticAt_const.fun_sub h1))
    · have h1 : B ((Matrix.of fun _ _ => 1 / 2 : Matrix (Fin 2) n ℝ) t)
          = (1 / 4 : ℝ) • ((Matrix.of fun l j => C l (Gate.o, j)) * P) := by
        rw [← Matrix.smul_mul]
        refine congrArg (fun A => A * P) (Matrix.ext fun l j => ?_)
        show C l (Gate.o, j) * (1 / 2 * (1 - 1 / 2)) = 1 / 4 * C l (Gate.o, j)
        ring
      rw [h1, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hC
  refine (Generically.all hG).mono fun M hM => ?_
  refine ⟨_, outNum_mem M, slM_outNum M, fun v v₁ v₂ h => ?_⟩
  -- the motion of the inputs passes through an invertible matrix
  have h1 : ∀ (v' : Matrix (Fin 2) d ℝ) t j, slMove C K v (mkNum (outNum M 0) (outNum M 1))
      (v', 0) t j = (v' t ᵥ* C) (.o, j) * (M t j * (1 - M t j)) := by
    intro v' t j
    rw [slMove_apply, slNum_mkNum_zero, slNum_mkNum_one, cellMove_outNum]
    refine congrArg (fun x => x * (M t j * (1 - M t j))) ?_
    have h2 : (v' t ᵥ* C) (.o, j) = (v' * C) t (.o, j) := rfl
    rw [h2]
    simp only [slArg, Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, add_zero, vecMul_zero,
      Pi.zero_apply, ite_self]
  have h2 : ∀ (u : d → ℝ) (m : n → ℝ),
      (fun j => (u ᵥ* C) (.o, j) * (m j * (1 - m j))) ᵥ* P = u ᵥ* B m := by
    intro u m
    rw [← vecMul_vecMul]
    refine congrArg (fun r => r ᵥ* P) (funext fun j => ?_)
    simp only [vecMul, dotProduct, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  have h3 : ∀ t, (fun j => slMove C K v _ (v₁, 0) t j) ᵥ* P
      = (fun j => slMove C K v _ (v₂, 0) t j) ᵥ* P := fun t => congrFun h t
  simp only [h1] at h3
  refine funext fun t => ?_
  have h4 := h3 t
  rw [h2, h2] at h4
  exact Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hM t))) h4

/-- The outputs vanish and stand still at the numbers `0`, when only the inputs move. -/
private theorem slstm_closed (C : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) : slM (0 : Fin 2 × (Num × n) → ℝ) = 0 ∧
      ∀ v v', slMove C K v 0 (v', 0) = 0 := by
  refine ⟨Matrix.ext fun t j => ?_, fun v v' => Matrix.ext fun t j => ?_⟩
  · fin_cases t <;> exact zero_mul _
  · have h1 : ∀ t g, slNum (0 : Fin 2 × (Num × n) → ℝ) t j g = 0 := fun _ _ => rfl
    rw [slMove_apply]
    unfold cellMove moveM
    simp only [h1, zero_mul, add_zero, ite_self]
    rfl

omit [Fintype n] in
/-- The numbers of one cell can be replaced by others with the same outputs. -/
private theorem slM_update [DecidableEq n] {M : Matrix (Fin 2) n ℝ} {j : n}
    {s₀ s₁ : Num → ℝ} (h₀ : newM s₀ 0 0 = M 0 j)
    (h₁ : newM s₁ (newC s₀ 0) (newV s₀ 0) = M 1 j) :
    slM (mkNum (Function.update (outNum M 0) j s₀) (Function.update (outNum M 1) j s₁)) = M := by
  refine slM_mkNum (fun k => ?_) fun k => ?_
  · rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      exact h₀
    · rw [Function.update_of_ne hk]
      exact newM_outNum _ _ _ _ _
  · rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self, Function.update_self]
      exact h₁
    · rw [Function.update_of_ne hk]
      exact newM_outNum _ _ _ _ _

omit [Fintype n] in
/-- The new numbers lie in the set of the independent numbers if the forget gate of the second token
is above `-1`. -/
private theorem update_mem [DecidableEq n] {M : Matrix (Fin 2) n ℝ} {j : n}
    {s₀ s₁ : Num → ℝ} (h₁ : -1 < s₁ .f) :
    mkNum (Function.update (outNum M 0) j s₀) (Function.update (outNum M 1) j s₁) ∈ slDom := by
  intro k
  rw [slNum_mkNum_one]
  rcases eq_or_ne k j with rfl | hk
  · rw [Function.update_self]
    exact h₁
  · rw [Function.update_of_ne hk]
    exact neg_one_lt_zero

/-- **Lemma 7 for sLSTM cells,** for the numbers: the weights undo the change of basis, up to the
biases of the input gates. -/
private theorem slstm_rigid [DecidableEq d] [DecidableEq n] [DecidableEq ρ]
    {C : Matrix d (Gate × n) ℝ} (hCi : ∀ l j, C l (.i, j) = 0) {y : d → ℝ}
    (hy : ∀ (g : Num) j, (y ᵥ* C) (g.gate, j) ≠ 0)
    {P : Matrix n d ℝ} (hP : ∃ P' : Matrix d n ℝ, P' * P = 1) (hrow : ∀ j, P j ≠ 0)
    {K : Matrix n ρ ℝ} (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {χ : Normalization} (hχ : χ.Pos)
    (Z : Matrix d d ℝ)
    (w' : Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ))
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ h, ∀ ς ∈ (slDom : Set (Fin 2 × (Num × n) → ℝ)), ∀ ς' ∈ slDom, slM ς = slM ς' →
      (h, slM ς) ∈ O → slMove C K (χ.map h) ς (tangent χ Z (χ.map h), w') * P
        = slMove C K (χ.map h) ς' (tangent χ Z (χ.map h), w') * P) :
    Z ∈ χ.lie d ∧ ∃ β : n → ℝ, w' = (-(Z * C), 0, fun i => if i.1 = .i then β i.2 else 0) := by
  have hJ : IsEmpty (Num × n) → IsEmpty d := by
    intro hJ
    have hn : IsEmpty n := ⟨fun j => hJ.false (Num.f, j)⟩
    obtain ⟨P', hP'⟩ := hP
    refine ⟨fun l => ?_⟩
    have h1 := congrFun (congrFun hP' l) l
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  -- the part of the open set where no output is zero
  let O' : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ) := O ∩ {x | ∀ t j, x.2 t j ≠ 0}
  have hO' : IsOpen O' := by
    refine hO.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun j =>
      isOpen_ne_fun (by fun_prop) continuous_const
  have hne' : O'.Nonempty := by
    obtain ⟨⟨h₀, M₀⟩, hx₀⟩ := hne
    have h1 : Generically fun M : Matrix (Fin 2) n ℝ => ∀ i : Fin 2 × n, M i.1 i.2 ≠ 0 :=
      Generically.all fun i => ⟨fun M => M i.1 i.2, fun M _ => analyticAt_entry analyticAt_id _ _,
        ⟨Matrix.of fun _ _ => 1, one_ne_zero⟩, fun M hM => hM⟩
    have hcont : Continuous fun M : Matrix (Fin 2) n ℝ => (h₀, M) := by fun_prop
    obtain ⟨M, hM, hM'⟩ := exists_mem_open_of_generically h1 (hO.preimage hcont) ⟨M₀, hx₀⟩
    exact ⟨(h₀, M), hM, fun t j => hM' (t, j)⟩
  -- one cell at a time
  have key : ∀ x ∈ O', ∀ j,
      (∀ g : Num, slArg C K (χ.map x.1) (x.2 0) (tangent χ Z (χ.map x.1), w') j 1 g.gate = 0) ∧
        slArg C K (χ.map x.1) (x.2 0) (tangent χ Z (χ.map x.1), w') j 1 .i
          = slArg C K (χ.map x.1) (x.2 0) (tangent χ Z (χ.map x.1), w') j 0 .i := by
    intro x hx j
    refine cell_rigid (hx.2 0 j) (hx.2 1 j) fun s₀ s₁ s₀' s₁' hf hf' e₀ e₁ e₀' e₁' t => ?_
    have h1 := slM_update e₀ e₁
    have h2 := slM_update e₀' e₁'
    have h3 := h x.1 _ (update_mem hf) _ (update_mem hf') (h1.trans h2.symm)
      (by rw [h1]; exact hx.1)
    -- the two motions differ only in the column `j`
    have h4 : ∀ k s₀ s₁, slM (mkNum (Function.update (outNum x.2 0) j s₀)
          (Function.update (outNum x.2 1) j s₁)) = x.2 →
        slMove C K (χ.map x.1)
          (mkNum (Function.update (outNum x.2 0) j s₀) (Function.update (outNum x.2 1) j s₁))
          (tangent χ Z (χ.map x.1), w') t k
        = cellMove (Function.update (outNum x.2 0) j s₀ k) (Function.update (outNum x.2 1) j s₁ k)
          (slArg C K (χ.map x.1) (x.2 0) (tangent χ Z (χ.map x.1), w') k) t := by
      intro k s₀ s₁ e
      rw [slMove_apply, e]
      rfl
    have h5 := eq_of_mul_eq_slstm (hrow j) h3 (t := t) fun k hk => by
      rw [h4 k _ _ h1, h4 k _ _ h2, Function.update_of_ne hk, Function.update_of_ne hk,
        Function.update_of_ne hk, Function.update_of_ne hk]
    rw [h4 j _ _ h1, h4 j _ _ h2, Function.update_self, Function.update_self,
      Function.update_self, Function.update_self] at h5
    exact h5
  -- the gates with a number
  obtain ⟨hZ, hW, hR, hb⟩ := lie_of_still_slstm (J := Num × n) hJ hχ
    (W := Matrix.of fun l i => C l (i.1.gate, i.2)) (fun i => hy i.1 i.2) hK hO' hne'
    (W' := Matrix.of fun l i => w'.1 l (i.1.gate, i.2))
    (R' := Matrix.of fun l i => w'.2.1 l (i.1.gate, i.2))
    (b' := fun i => w'.2.2 (i.1.gate, i.2)) (Z := Z) fun x hx i => (key x hx i.2).1 i.1
  -- the input gates
  obtain ⟨hWi, hRi⟩ := input_of_still hχ (W' := Matrix.of fun l j => w'.1 l (.i, j))
    (R' := Matrix.of fun l j => w'.2.1 l (.i, j)) hK hO' hne' fun x hx j => by
      have h1 := (key x hx j).2
      have h2 : ∀ (T : Matrix (Fin 2) d ℝ) t, (T * C) t (.i, j) = 0 := by
        intro T t
        simp only [Matrix.mul_apply, hCi, mul_zero, Finset.sum_const_zero]
      simp only [slArg, Matrix.add_apply, h2, one_ne_zero, ite_false, ite_true, zero_add,
        add_zero] at h1
      have h3 : (x.2 0 ᵥ* (K * w'.2.1)) (.i, j)
        = (x.2 0 ᵥ* (K * Matrix.of fun l j => w'.2.1 l (.i, j))) j := rfl
      have h4 : ∀ t, (χ.map x.1 * w'.1) t (.i, j)
        = (χ.map x.1 * Matrix.of fun l j => w'.1 l (.i, j)) t j := fun _ => rfl
      rw [h3, h4, h4] at h1
      linarith
  refine ⟨hZ, fun j => w'.2.2 (.i, j), Prod.ext (Matrix.ext fun l i => ?_)
    (Prod.ext (Matrix.ext fun l i => ?_) (funext fun i => ?_))⟩
  · obtain ⟨g, j⟩ := i
    have h1 : ∀ g : Num, w'.1 l (g.gate, j) = -(Z * C) l (g.gate, j) := fun g =>
      congrFun (congrFun hW l) (g, j)
    have h2 : w'.1 l (.i, j) = 0 := congrFun (congrFun hWi l) j
    cases g with
    | i =>
      have h3 : (Z * C) l (.i, j) = 0 := by
        simp only [Matrix.mul_apply, hCi, mul_zero, Finset.sum_const_zero]
      show w'.1 l (.i, j) = -(Z * C) l (.i, j)
      rw [h2, h3, neg_zero]
    | f => exact h1 .f
    | o => exact h1 .o
    | z => exact h1 .z
  · obtain ⟨g, j⟩ := i
    have h1 : ∀ g : Num, w'.2.1 l (g.gate, j) = 0 := fun g => congrFun (congrFun hR l) (g, j)
    cases g with
    | i => exact congrFun (congrFun hRi l) j
    | f => exact h1 .f
    | o => exact h1 .o
    | z => exact h1 .z
  · obtain ⟨g, j⟩ := i
    have h1 : ∀ g : Num, w'.2.2 (g.gate, j) = 0 := fun g => congrFun hb (g, j)
    cases g with
    | i => rfl
    | f => exact h1 .f
    | o => exact h1 .o
    | z => exact h1 .z

/-- The outputs stand still along a direction that follows a change of basis and moves the biases of
the input gates. -/
private theorem slMove_undo (C : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ) (Z : Matrix d d ℝ)
    (β : n → ℝ) (v : Matrix (Fin 2) d ℝ) (ς : Fin 2 × (Num × n) → ℝ) :
    slMove C K v ς (v * Z, (-(Z * C), 0, fun i => if i.1 = .i then β i.2 else 0)) = 0 := by
  refine Matrix.ext fun t j => ?_
  have h1 : slArg C K v (slM ς 0)
      (v * Z, (-(Z * C), 0, fun i => if i.1 = .i then β i.2 else 0)) j
        = fun _ g => if g = .i then β j else 0 := by
    funext t g
    simp only [slArg, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel, Matrix.zero_apply,
      Matrix.mul_zero, vecMul_zero, Pi.zero_apply, ite_self, add_zero, zero_add]
  rw [slMove_apply, h1]
  exact cellMove_bias _ _ _ t

/-- **Lemma 7 for sLSTM cells,** together with the choice of the weights in Appendix B.2. -/
theorem exists_slstm_form [DecidableEq d] [DecidableEq n] [DecidableEq ρ]
    {P : Matrix n d ℝ} (hP : ∃ P' : Matrix d n ℝ, P' * P = 1) (hrow : ∀ j, P j ≠ 0)
    {K : Matrix n ρ ℝ} (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) :
    Nonempty (CellForm (slstm : Cells d n ρ) K P (Fintype.card n)) := by
  obtain ⟨c, y, hpos, hind, hdet⟩ := exists_gate_columns_slstm Num.o hP hrow
  -- the columns of the output gate are not halved
  have hdet' : ((Matrix.of fun l j => allCols c l (Gate.o, j)) * P).det ≠ 0 := hdet
  have hy : ∀ (g : Num) j, (y ᵥ* allCols c) (g.gate, j) ≠ 0 := by
    intro g j
    by_cases hg : g = .z
    · subst hg
      have h1 : (y ᵥ* allCols c) (Num.z.gate, j) = (y ᵥ* c) (.z, j) / 2 := vecMul_allCols_z y j
      rw [h1]
      exact (half_pos (hpos _)).ne'
    · rw [vecMul_allCols _ hg]
      exact (hpos _).ne'
  let undo : Matrix d d ℝ →ₗ[ℝ]
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)) :=
    { toFun := fun Z => (Z * allCols c, 0, 0)
      map_add' := fun x y => by simp only [Matrix.add_mul, Prod.mk_add_mk, add_zero]
      map_smul' := fun a x => by
        simp only [Matrix.smul_mul, Prod.smul_mk, smul_zero, RingHom.id_apply] }
  have hcancel : ∀ (Z : Matrix d d ℝ) (β : n → ℝ),
      ((-(Z * allCols c), 0, fun i => if i.1 = .i then β i.2 else 0) + (Z * allCols c, 0, 0) :
        Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ)) = inputBias β := by
    intro Z β
    simp only [Prod.mk_add_mk, neg_add_cancel, add_zero]
    rfl
  exact ⟨{
    J := Num × n
    c := c
    y := y
    pos := hpos
    independent := hind
    N := Fin 2 × (Num × n) → ℝ
    chart := fun ζ i => (1 + ζ i)⁻¹
    isChart := localChart_gates
    dom := slDom
    isPreconnected_dom := isPreconnected_slDom
    chart_mem := fun j => by
      show (-1 : ℝ) < (1 + 0)⁻¹
      norm_num
    wt := fun lam => (lam • allCols c, 0, 0)
    m := slM
    move := slMove (allCols c) K
    analytic_m := fun ς hς => analyticAt_slM analyticAt_id hς
    analytic_move := fun x q hq => analyticAt_slMove (allCols c) K x analyticAt_fst analyticAt_snd
      hq.2
    out_eq := fun lam _ v => by
      refine Matrix.ext fun t j => ?_
      show (slstmStates (lam • allCols c) 0 0 K v t.succ).2.2 j = slM (gateSig c lam v) t j
      have h1 := slstmStates_eq c lam K v j
      fin_cases t
      · exact h1.1.2.2
      · exact h1.2
    fderiv_eq := fun lam _ v v' K' w' =>
      fderiv_slstm_eq ((lam • allCols c, 0, 0), K, v) (lam • w', K', v')
        fun t j => hasDerivAt_slstm_out c lam K K' v v' w' t j
    onto := fun M => ⟨_, outNum_mem M, slM_outNum M⟩
    closed := ⟨0, fun _ => neg_one_lt_zero, slstm_closed (allCols c) K⟩
    push := slstm_push K hdet'
    undo := undo
    still := LinearMap.range inputBias
    finrank_still := (LinearMap.finrank_range_le inputBias).trans
      (Module.finrank_fintype_fun_eq_card ℝ).le
    rigid := fun χ hχ Z w' O hO hne h => by
      obtain ⟨hZ, β, hw⟩ := slstm_rigid (fun _ _ => rfl) hy hP hrow hK hχ Z w' hO hne h
      refine ⟨hZ, ⟨β, ?_⟩, fun v ς _ => ?_⟩
      · rw [hw]
        exact (hcancel Z β).symm
      · rw [hw]
        exact slMove_undo (allCols c) K Z β v ς }⟩

end LSTM
