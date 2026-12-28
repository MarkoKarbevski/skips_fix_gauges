import LSTM.Cells.Form
import LinearHybrid.Layers.GoodWeights

/-!
# LSTM cells

Paper, Appendices B.1 to B.3, for the cells of equation (1), with or without peephole weights.

* `lstm_symmetric`: the changes of basis before the layer and in what it reads back.
* `exists_lstm_form`: with the weights of Appendix B.2, "We choose weights with `R_g = 0` and
  without peephole weights", the numbers `i_t, f_t, o_t, z_t` become independent, and Lemma 7 holds:
  "Then `Z ∈ 𝔤`, no peephole weight moves, and `Ẇ_g = -Z W_g`, `ḃ_g = -a W_g`, `Ṙ_g = 0`". Here `a =
  0`. The matrix `P` behind the cells has rank `d` and no zero row, and the rows `m K` fill their
  space.
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### Derivatives of the hyperbolic tangent and of products -/

/-- The derivative of `tanh` is `1 - tanh²`. -/
theorem hasDerivAt_tanh_lstm (x : ℝ) :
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
theorem tanh_half_lstm (x : ℝ) : Real.tanh (x / 2) = 2 * Real.sigmoid x - 1 := by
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
theorem analyticAt_tanh_lstm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => Real.tanh (f x)) x₀ := by
  have h1 : (fun x => Real.tanh (f x)) = fun x => 2 * Real.sigmoid (2 * f x) - 1 :=
    funext fun x => by rw [← tanh_half_lstm, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h1]
  exact (analyticAt_const.fun_mul (analyticAt_sigmoid' (analyticAt_const.fun_mul hf))).fun_sub
    analyticAt_const

/-- The derivative of the product of a row and a matrix that move along curves. -/
theorem hasDerivAt_vecMul_lstm {k J : Type} [Fintype k] {r : ℝ → k → ℝ}
    {R : ℝ → Matrix k J ℝ} {r' : k → ℝ} {R' : Matrix k J ℝ} {s : ℝ} {j : J}
    (hr : ∀ l, HasDerivAt (fun x => r x l) (r' l) s)
    (hR : ∀ l, HasDerivAt (fun x => R x l j) (R' l j) s) :
    HasDerivAt (fun x => (r x ᵥ* R x) j) ((r' ᵥ* R s) j + (r s ᵥ* R') j) s := by
  simp only [vecMul, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hr l).mul (hR l)

/-! ### The symmetries -/

omit [Fintype n] in
/-- The derivatives of the content and of the output of one token of LSTM cells, when the arguments
of the gates, the peephole weights and the content before the token move along curves. -/
theorem hasDerivAt_lstmStep {e : ℝ → Gate × n → ℝ} {e' : Gate × n → ℝ}
    {π : ℝ → Peep × n → ℝ} {π' : Peep × n → ℝ} {c : ℝ → n → ℝ} {c' : n → ℝ} {s : ℝ} (j : n)
    (he : ∀ i, HasDerivAt (fun x => e x i) (e' i) s)
    (hπ : ∀ i, HasDerivAt (fun x => π x i) (π' i) s)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (c' j) s) {A B D C' : ℝ}
    (hA : A = e s (.f, j) + c s j * π s (.f, j)) (hB : B = e s (.i, j) + c s j * π s (.i, j))
    (hD : D = e s (.o, j) + (lstmStep (e s) (π s) (c s)).1 j * π s (.o, j))
    (hC' : C' = Real.sigmoid A * (1 - Real.sigmoid A)
          * (e' (.f, j) + (c' j * π s (.f, j) + c s j * π' (.f, j))) * c s j
        + Real.sigmoid A * c' j
        + (Real.sigmoid B * (1 - Real.sigmoid B)
          * (e' (.i, j) + (c' j * π s (.i, j) + c s j * π' (.i, j))) * Real.tanh (e s (.z, j))
        + Real.sigmoid B * ((1 - Real.tanh (e s (.z, j)) ^ 2) * e' (.z, j)))) :
    HasDerivAt (fun x => (lstmStep (e x) (π x) (c x)).1 j) C' s ∧
      HasDerivAt (fun x => (lstmStep (e x) (π x) (c x)).2 j)
        (Real.sigmoid D * (1 - Real.sigmoid D)
          * (e' (.o, j) + (C' * π s (.o, j)
            + (lstmStep (e s) (π s) (c s)).1 j * π' (.o, j)))
          * Real.tanh ((lstmStep (e s) (π s) (c s)).1 j)
        + Real.sigmoid D * ((1 - Real.tanh ((lstmStep (e s) (π s) (c s)).1 j) ^ 2) * C')) s := by
  have h1 : HasDerivAt (fun x => (lstmStep (e x) (π x) (c x)).1 j) C' s := by
    rw [hC', hA, hB]
    exact (((Real.hasDerivAt_sigmoid _).comp s ((he _).add ((hc j).mul (hπ _)))).mul (hc j)).add
      (((Real.hasDerivAt_sigmoid _).comp s ((he _).add ((hc j).mul (hπ _)))).mul
        ((hasDerivAt_tanh_lstm _).comp s (he _)))
  refine ⟨h1, ?_⟩
  rw [hD]
  exact ((Real.hasDerivAt_sigmoid _).comp s ((he _).add (h1.mul (hπ _)))).mul
    ((hasDerivAt_tanh_lstm _).comp s h1)

/-- The contents and the outputs of LSTM cells are analytic in the weights and the inputs. -/
theorem analyticAt_lstmStates (p : Slot (Peep × n → ℝ)) {T : ℕ}
    (x : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q) ×
      Matrix n ρ ℝ × Matrix (Fin T) d ℝ) (t : Fin (T + 1)) :
    (∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ) × p.Q) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (lstmStates q.1.1 q.1.2.1 q.1.2.2.1 (p.val q.1.2.2.2) q.2.1 q.2.2 t).1 j) x) ∧
      ∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ) × p.Q) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (lstmStates q.1.1 q.1.2.1 q.1.2.2.1 (p.val q.1.2.2.2) q.2.1 q.2.2 t).2 j) x := by
  induction t using Fin.induction with
  | zero => exact ⟨fun j => analyticAt_const, fun j => analyticAt_const⟩
  | succ t ih =>
    obtain ⟨hc, hm⟩ := ih
    -- the weights and the inputs
    have hW := (analyticAt_fst (𝕜 := ℝ) (p := x.1)).comp_of_eq analyticAt_fst rfl
    have h2 := (analyticAt_snd (𝕜 := ℝ) (p := x.1)).comp_of_eq analyticAt_fst rfl
    have hR := (analyticAt_fst (𝕜 := ℝ) (p := x.1.2)).comp_of_eq h2 rfl
    have h3 := (analyticAt_snd (𝕜 := ℝ) (p := x.1.2)).comp_of_eq h2 rfl
    have hb := (analyticAt_fst (𝕜 := ℝ) (p := x.1.2.2)).comp_of_eq h3 rfl
    have hq := (analyticAt_snd (𝕜 := ℝ) (p := x.1.2.2)).comp_of_eq h3 rfl
    have hπ := (p.analyticOnNhd_val _ (Set.mem_univ x.1.2.2.2)).comp_of_eq hq rfl
    have hK := (analyticAt_fst (𝕜 := ℝ) (p := x.2)).comp_of_eq analyticAt_snd rfl
    have hv := (analyticAt_snd (𝕜 := ℝ) (p := x.2)).comp_of_eq analyticAt_snd rfl
    -- the arguments of the gates
    have he : ∀ i, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ) × p.Q) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        arg q.1.1 q.1.2.1 q.1.2.2.1 (q.2.2 t)
          ((lstmStates q.1.1 q.1.2.1 q.1.2.2.1 (p.val q.1.2.2.2) q.2.1 q.2.2 t.castSucc).2 ᵥ*
            q.2.1) i) x := by
      intro i
      refine AnalyticAt.fun_add (AnalyticAt.fun_add ?_ ?_) (analyticAt_pi_iff.1 hb i)
      · exact Finset.analyticAt_fun_sum _ fun l _ =>
          (analyticAt_entry hv t l).fun_mul (analyticAt_entry hW l i)
      · refine Finset.analyticAt_fun_sum _ fun l _ => ?_
        exact (Finset.analyticAt_fun_sum _ fun k _ =>
          (hm k).fun_mul (analyticAt_entry hK k l)).fun_mul (analyticAt_entry hR l i)
    have hπ' := fun i => analyticAt_pi_iff.1 hπ i
    have h1 : ∀ j, AnalyticAt ℝ (fun q : (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ ×
        (Gate × n → ℝ) × p.Q) × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
        (lstmStates q.1.1 q.1.2.1 q.1.2.2.1 (p.val q.1.2.2.2) q.2.1 q.2.2 t.succ).1 j) x := by
      intro j
      exact ((analyticAt_sigmoid' ((he (.f, j)).fun_add ((hc j).fun_mul (hπ' (.f, j))))).fun_mul
        (hc j)).fun_add ((analyticAt_sigmoid' ((he (.i, j)).fun_add ((hc j).fun_mul
          (hπ' (.i, j))))).fun_mul (analyticAt_tanh_lstm (he (.z, j))))
    refine ⟨h1, fun j => ?_⟩
    exact (analyticAt_sigmoid' ((he (.o, j)).fun_add ((h1 j).fun_mul (hπ' (.o, j))))).fun_mul
      (analyticAt_tanh_lstm (h1 j))

/-- LSTM cells are analytic in the weights and the inputs. -/
theorem analyticOnNhd_lstm (p : Slot (Peep × n → ℝ)) (T : ℕ) :
    AnalyticOnNhd ℝ (fun q : (lstm p : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      (lstm p : Cells d n ρ).out T q.1 q.2.1 q.2.2) Set.univ := fun x _ =>
  analyticAt_matrix fun t j => (analyticAt_lstmStates p x t.succ).2 j

/-- The derivative of the output of LSTM cells along a direction, from the derivatives of its
entries along a line. -/
theorem fderiv_lstm_eq (p : Slot (Peep × n → ℝ)) {T : ℕ}
    (x x' : (lstm p : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ)
    {M : Matrix (Fin T) n ℝ}
    (h : ∀ t j, HasDerivAt (fun s : ℝ => (lstm p : Cells d n ρ).out T (x.1 + s • x'.1)
      (x.2.1 + s • x'.2.1) (x.2.2 + s • x'.2.2) t j) (M t j) 0) :
    fderiv ℝ (fun q : (lstm p : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      (lstm p : Cells d n ρ).out T q.1 q.2.1 q.2.2) x x' = M := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • x') x' 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x
    rw [one_smul] at h0
    exact h0
  have h2 := (analyticOnNhd_lstm p T x (Set.mem_univ x)).differentiableAt.hasFDerivAt
  have h3 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h4 : HasDerivAt (fun s : ℝ => (lstm p : Cells d n ρ).out T (x.1 + s • x'.1)
      (x.2.1 + s • x'.2.1) (x.2.2 + s • x'.2.2)) M 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => h t j
  exact h3.unique h4

/-- **The symmetries of LSTM cells,** Appendix B.1: with `Ẇ_g = -Z W_g` and `Ṙ_g = -Y R_g` the
arguments of the gates do not move. -/
theorem lstm_symmetric (p : Slot (Peep × n → ℝ)) :
    (lstm p : Cells d n ρ).Symmetric 0 := by
  refine ⟨analyticOnNhd_lstm p, fun T T' hT w K v => ?_, ⟨⊥, Nat.zero_le _, ?_⟩, fun w => ?_⟩
  · -- the states after `t` tokens depend only on these tokens
    have h1 : ∀ t : Fin (T' + 1), lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K v
          (Fin.castLE (Nat.succ_le_succ hT) t)
        = lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K (v.submatrix (Fin.castLE hT) id) t := by
      intro t
      induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        have h2 : lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K v (Fin.castLE hT t).succ
            = lstmStep (arg w.1 w.2.1 w.2.2.1 (v (Fin.castLE hT t))
              ((lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K v
                (Fin.castLE hT t).castSucc).2 ᵥ* K)) (p.val w.2.2.2)
              (lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K v (Fin.castLE hT t).castSucc).1 :=
          rfl
        have h3 : (Fin.castLE hT t).castSucc = Fin.castLE (Nat.succ_le_succ hT) t.castSucc := rfl
        rw [h3, ih] at h2
        exact h2
    exact Matrix.ext fun t j => congrArg (fun s => s.2 j) (h1 t.succ)
  · intro η hη w T K v
    rw [(Submodule.mem_bot ℝ).1 hη, add_zero]
  · obtain ⟨W, R, b, q⟩ := w
    let τ : (Matrix d d ℝ × Matrix ρ ρ ℝ) →ₗ[ℝ]
        (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q) :=
      { toFun := fun x => (-(x.1 * W), -(x.2 * R), 0, 0)
        map_add' := fun x y => by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, neg_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun a x => by
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Prod.smul_mk, smul_neg,
            smul_zero, RingHom.id_apply] }
    refine ⟨τ, fun Z Y T K v => ?_⟩
    refine fderiv_lstm_eq p ((W, R, b, q), K, v) (τ (Z, Y), K * Y, v * Z) fun t j => ?_
    -- the contents and the outputs stand still after every token
    have key : ∀ t : Fin (T + 1), (∀ j, HasDerivAt (fun s : ℝ => (lstmStates (W + s • -(Z * W))
          (R + s • -(Y * R)) (b + s • (0 : Gate × n → ℝ)) (p.val (q + s • (0 : p.Q)))
          (K + s • (K * Y)) (v + s • (v * Z)) t).1 j) 0 0) ∧
        ∀ j, HasDerivAt (fun s : ℝ => (lstmStates (W + s • -(Z * W))
          (R + s • -(Y * R)) (b + s • (0 : Gate × n → ℝ)) (p.val (q + s • (0 : p.Q)))
          (K + s • (K * Y)) (v + s • (v * Z)) t).2 j) 0 0 := by
      intro t
      induction t using Fin.induction with
      | zero => exact ⟨fun j => hasDerivAt_const _ _, fun j => hasDerivAt_const _ _⟩
      | succ t ih =>
        obtain ⟨hc, hm⟩ := ih
        have hline : ∀ x x' : ℝ, HasDerivAt (fun s : ℝ => x + s * x') x' 0 := fun x x' => by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
        -- the arguments of the gates stand still
        have he : ∀ i, HasDerivAt (fun s : ℝ => arg (W + s • -(Z * W)) (R + s • -(Y * R))
            (b + s • (0 : Gate × n → ℝ)) ((v + s • (v * Z)) t)
            ((lstmStates (W + s • -(Z * W)) (R + s • -(Y * R)) (b + s • (0 : Gate × n → ℝ))
              (p.val (q + s • (0 : p.Q))) (K + s • (K * Y)) (v + s • (v * Z)) t.castSucc).2
                ᵥ* (K + s • (K * Y))) i) 0 0 := by
          intro i
          have e1 := hasDerivAt_vecMul_lstm (j := i) (s := 0)
            (r := fun s => (v + s • (v * Z)) t) (r' := (v * Z) t)
            (R := fun s => W + s • -(Z * W)) (R' := -(Z * W))
            (fun l => hline _ _) (fun l => hline _ _)
          have e2 := fun l => hasDerivAt_vecMul_lstm (j := l) (s := 0) (r' := 0)
            (R := fun s => K + s • (K * Y)) (R' := K * Y) hm (fun l => hline _ _)
          have e3 := hasDerivAt_vecMul_lstm (j := i) (s := 0)
            (R := fun s => R + s • -(Y * R)) (R' := -(Y * R)) e2 (fun l => hline _ _)
          refine ((e1.add e3).add (hline (b i) 0)).congr_deriv ?_
          have e4 : (v * Z) t = v t ᵥ* Z := rfl
          simp only [zero_smul, add_zero, zero_vecMul, Pi.zero_apply, zero_add, vecMul_neg,
            Pi.neg_apply, e4, vecMul_vecMul, Matrix.mul_assoc]
          ring
        have hπ : ∀ i, HasDerivAt (fun s : ℝ => p.val (q + s • (0 : p.Q)) i) 0 0 := by
          intro i
          simp only [smul_zero, add_zero]
          exact hasDerivAt_const _ _
        have h1 := fun j => hasDerivAt_lstmStep (e' := 0) (π' := 0) (c' := 0) (C' := 0) j he hπ hc
          rfl rfl rfl (by simp)
        exact ⟨fun j => (h1 j).1, fun j => (h1 j).2.congr_deriv (by simp)⟩
    exact (key t.succ).2 j

/-! ### One token of one cell, as a function of its numbers -/

/-- The content of a cell after a token, from its numbers `s` and the content `c` before it. The
number of the new content `z` stands for `z = 2 ς - 1`. -/
noncomputable def newC (s : Gate → ℝ) (c : ℝ) : ℝ :=
  s .f * c + s .i * (2 * s .z - 1)

/-- The output of a cell after a token. -/
noncomputable def newM (s : Gate → ℝ) (c : ℝ) : ℝ :=
  s .o * Real.tanh (newC s c)

/-- The motion of the content after a token, when the arguments of the gates move by `a`, the
peephole weights by `q` and the content before the token by `γ`. -/
noncomputable def moveC (s : Gate → ℝ) (c : ℝ) (a : Gate → ℝ) (q : Peep → ℝ) (γ : ℝ) : ℝ :=
  s .f * (1 - s .f) * (a .f + c * q .f) * c + s .f * γ
    + (s .i * (1 - s .i) * (a .i + c * q .i) * (2 * s .z - 1)
      + s .i * ((1 - (2 * s .z - 1) ^ 2) * a .z))

/-- The motion of the output after a token. -/
noncomputable def moveM (s : Gate → ℝ) (c : ℝ) (a : Gate → ℝ) (q : Peep → ℝ) (γ : ℝ) : ℝ :=
  s .o * (1 - s .o) * (a .o + newC s c * q .o) * Real.tanh (newC s c)
    + s .o * ((1 - Real.tanh (newC s c) ^ 2) * moveC s c a q γ)

/-- The motion of the output of one cell after the token `t` of two tokens. -/
noncomputable def cellMove (s₀ s₁ : Gate → ℝ) (a : Fin 2 → Gate → ℝ) (q : Peep → ℝ)
    (t : Fin 2) : ℝ :=
  if t = 0 then moveM s₀ 0 (a 0) q 0 else moveM s₁ (newC s₀ 0) (a 1) q (moveC s₀ 0 (a 0) q 0)

/-- The motion of one cell is additive in the motion of the arguments and of the peepholes. -/
theorem cellMove_add (s₀ s₁ : Gate → ℝ) (a b : Fin 2 → Gate → ℝ) (q r : Peep → ℝ)
    (t : Fin 2) : cellMove s₀ s₁ (fun t g => a t g + b t g) (fun g => q g + r g) t
      = cellMove s₀ s₁ a q t + cellMove s₀ s₁ b r t := by
  unfold cellMove moveM moveC
  split_ifs <;> ring

/-- The motion of one cell is homogeneous in the motion of the arguments and of the peepholes. -/
theorem cellMove_smul (s₀ s₁ : Gate → ℝ) (x : ℝ) (a : Fin 2 → Gate → ℝ) (q : Peep → ℝ)
    (t : Fin 2) : cellMove s₀ s₁ (fun t g => x * a t g) (fun g => x * q g) t
      = x * cellMove s₀ s₁ a q t := by
  unfold cellMove moveM moveC
  split_ifs <;> ring

/-- The four numbers of a cell at one token, with the new content `z` in place of its number. -/
noncomputable def gateNum (i f o z : ℝ) : Gate → ℝ
  | .i => i
  | .f => f
  | .o => o
  | .z => (z + 1) / 2

/-- The content of a cell with the numbers `i, f, o, z`. -/
theorem newC_gateNum (i f o z c : ℝ) : newC (gateNum i f o z) c = f * c + i * z := by
  unfold newC gateNum
  ring

/-- The output of a cell with the numbers `i, f, o, z`. -/
theorem newM_gateNum (i f o z c : ℝ) :
    newM (gateNum i f o z) c = o * Real.tanh (f * c + i * z) := by
  rw [newM, newC_gateNum]
  rfl

/-- The motion of the output of a cell with the numbers `i, f, o, z`. -/
theorem moveM_gateNum (i f o z c : ℝ) (a : Gate → ℝ) (q : Peep → ℝ) (γ : ℝ) :
    moveM (gateNum i f o z) c a q γ
      = o * (1 - o) * (a .o + (f * c + i * z) * q .o) * Real.tanh (f * c + i * z)
        + o * ((1 - Real.tanh (f * c + i * z) ^ 2) * (f * (1 - f) * (a .f + c * q .f) * c + f * γ
          + (i * (1 - i) * (a .i + c * q .i) * z + i * ((1 - z ^ 2) * a .z)))) := by
  rw [moveM, newC_gateNum]
  unfold moveC gateNum
  ring

/-- `tanh` is positive at positive numbers. -/
theorem tanh_pos_lstm {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

/-- The derivative of `tanh` is positive. -/
theorem one_sub_tanh_sq_pos_lstm (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.cosh_pos x
  have h2 := Real.cosh_sq_sub_sinh_sq x
  have h3 : 1 - Real.tanh x ^ 2 = (Real.cosh x ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    exact h2
  rw [h3]
  positivity

/-- `tanh 1 < 2 tanh 2`. -/
private theorem tanh_one_lt_lstm : Real.tanh 1 < 2 * Real.tanh 2 := by
  have h1 : Real.tanh 1 < Real.tanh 2 := by
    have e1 := tanh_half_lstm 2
    have e2 := tanh_half_lstm 4
    norm_num at e1 e2
    rw [e1, e2]
    have h2 := Real.sigmoid_lt (show (2 : ℝ) < 4 by norm_num)
    linarith
  have h2 := tanh_pos_lstm (x := 2) (by norm_num)
  linarith

/-- **One token of one cell:** if the motion of the output is the same for all numbers that give the
same output `M ≠ 0`, while the content `x` before the token stands still, then the arguments of the
gates stand still, and so does the peephole weight of the output gate. -/
private theorem token_rigid {M x D : ℝ} (hM : M ≠ 0) {a : Gate → ℝ} {q : Peep → ℝ}
    (h : ∀ s, newM s x = M → moveM s x a q 0 = D) :
    a .i + x * q .i = 0 ∧ a .z = 0 ∧ a .o = 0 ∧ q .o = 0 ∧ (x ≠ 0 → a .f + x * q .f = 0) := by
  -- the numbers `i, f, z` with the content `c ≠ 0`
  have h1 : ∀ i f z c : ℝ, f * x + i * z = c → c ≠ 0 →
      M / Real.tanh c * (1 - M / Real.tanh c) * (a .o + c * q .o) * Real.tanh c
        + M / Real.tanh c * ((1 - Real.tanh c ^ 2) * (f * (1 - f) * (a .f + x * q .f) * x
          + (i * (1 - i) * (a .i + x * q .i) * z + i * ((1 - z ^ 2) * a .z)))) = D := by
    intro i f z c hc hc0
    have ht : Real.tanh c ≠ 0 := by
      rcases lt_or_gt_of_ne hc0 with h2 | h2
      · have h3 := tanh_pos_lstm (neg_pos.2 h2)
        rw [Real.tanh_neg] at h3
        linarith
      · exact (tanh_pos_lstm h2).ne'
    have h2 := h (gateNum i f (M / Real.tanh c) z) (by
      rw [newM_gateNum, hc, div_mul_cancel₀ _ ht])
    rw [moveM_gateNum, hc, mul_zero, add_zero] at h2
    exact h2
  have ht1 := (tanh_pos_lstm one_pos).ne'
  have ht2 := (tanh_pos_lstm two_pos).ne'
  have hw : M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero hM ht1) (one_sub_tanh_sq_pos_lstm 1).ne'
  have e1 := h1 1 0 1 1 (by ring) one_ne_zero
  have e2 := h1 (-1) 0 (-1) 1 (by ring) one_ne_zero
  have e3 := h1 2 0 (1 / 2) 1 (by ring) one_ne_zero
  -- the arguments of `i` and `z`
  have hi : a .i + x * q .i = 0 := (mul_eq_zero.1 (show
    M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) * (a .i + x * q .i) = 0 by
      linear_combination (1 / 2) * e2 - (1 / 2) * e1)).resolve_left hw
  have hz : a .z = 0 := by
    rw [hi] at e1 e3
    exact (mul_eq_zero.1 (show M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) * a .z = 0 by
      linear_combination (2 / 3) * e3 - (2 / 3) * e1)).resolve_left hw
  -- the output gate: the contents `c` and `-c`
  have h2 : ∀ c : ℝ, Real.tanh c ≠ 0 → c ≠ 0 → a .o * M = q .o * c * Real.tanh c := by
    intro c ht hc
    have e4 := h1 1 0 c c (by ring) hc
    have e5 := h1 1 0 (-c) (-c) (by ring) (neg_ne_zero.2 hc)
    rw [hz, hi, Real.tanh_neg] at e5
    rw [hz, hi] at e4
    have e6 : 2 * M / Real.tanh c * (a .o * M - q .o * c * Real.tanh c) = 0 := by
      have e7 := e5.trans e4.symm
      field_simp at e7 ⊢
      linear_combination M * e7
    exact sub_eq_zero.1 ((mul_eq_zero.1 e6).resolve_left
      (div_ne_zero (mul_ne_zero two_ne_zero hM) ht))
  have e4 := h2 1 ht1 one_ne_zero
  have e5 := h2 2 ht2 two_ne_zero
  have hq : q .o = 0 := (mul_eq_zero.1 (show q .o * (2 * Real.tanh 2 - Real.tanh 1) = 0 by
    linear_combination e4 - e5)).resolve_right (sub_pos.2 tanh_one_lt_lstm).ne'
  have ho : a .o = 0 := by
    rw [hq] at e4
    exact (mul_eq_zero.1 (show a .o * M = 0 by linear_combination e4)).resolve_right hM
  refine ⟨hi, hz, ho, hq, fun hx => ?_⟩
  -- the forget gate: the numbers `f = 0` and `f = 2`
  have e6 := h1 1 2 (1 - 2 * x) 1 (by ring) one_ne_zero
  have e7 : M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) * x * (a .f + x * q .f) = 0 := by
    rw [hz, hi] at e6 e1
    linear_combination (1 / 2) * e1 - (1 / 2) * e6
  exact (mul_eq_zero.1 e7).resolve_left (mul_ne_zero hw hx)

/-- A cell stands still if its arguments and peephole weights do. -/
private theorem cellMove_zero (s₀ s₁ : Gate → ℝ) (t : Fin 2) :
    cellMove s₀ s₁ (fun _ _ => 0) (fun _ => 0) t = 0 := by
  unfold cellMove moveM moveC
  split_ifs <;> ring

/-- **Two tokens of one cell:** if the motion of the outputs is the same for all numbers that give
the same outputs `M₀, M₁ ≠ 0`, then the arguments of the second token and the peephole weights stand
still. -/
private theorem cell_rigid {M₀ M₁ : ℝ} (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) {a : Fin 2 → Gate → ℝ}
    {q : Peep → ℝ} (h : ∀ s₀ s₁ s₀' s₁' : Gate → ℝ, newM s₀ 0 = M₀ → newM s₁ (newC s₀ 0) = M₁ →
      newM s₀' 0 = M₀ → newM s₁' (newC s₀' 0) = M₁ →
      ∀ t, cellMove s₀ s₁ a q t = cellMove s₀' s₁' a q t) :
    (∀ g, a 1 g = 0) ∧ ∀ g, q g = 0 := by
  have ht1 := (tanh_pos_lstm one_pos).ne'
  -- numbers with a given content after the first token, and numbers for the second token
  have hs₀ : ∀ x : ℝ, Real.tanh x ≠ 0 →
      newM (gateNum 1 0 (M₀ / Real.tanh x) x) 0 = M₀ := by
    intro x hx
    rw [newM_gateNum, zero_mul, zero_add, one_mul, div_mul_cancel₀ _ hx]
  have hs₁ : ∀ c, newM (gateNum 1 0 (M₁ / Real.tanh 1) 1) c = M₁ := by
    intro c
    rw [newM_gateNum, zero_mul, zero_add, one_mul, div_mul_cancel₀ _ ht1]
  -- the first token
  obtain ⟨hi, hz, ho, hqo, -⟩ := token_rigid hM₀ (x := 0) (a := a 0) (q := q)
    (D := moveM (gateNum 1 0 (M₀ / Real.tanh 1) 1) 0 (a 0) q 0) fun s hs =>
      h s _ _ _ hs (hs₁ _) (hs₀ 1 ht1) (hs₁ _) 0
  have hc : ∀ s, moveC s 0 (a 0) q 0 = 0 := by
    intro s
    unfold moveC
    rw [hi, hz]
    ring
  -- the second token, with the content `x` after the first token
  have h1 : ∀ x : ℝ, Real.tanh x ≠ 0 → x ≠ 0 → a 1 .i + x * q .i = 0 ∧ a 1 .z = 0 ∧ a 1 .o = 0 ∧
      q .o = 0 ∧ (x ≠ 0 → a 1 .f + x * q .f = 0) := by
    intro x hx _
    refine token_rigid hM₁ (D := moveM (gateNum 1 0 (M₁ / Real.tanh 1) 1) x (a 1) q 0)
      fun s hs => ?_
    have hx' : newC (gateNum 1 0 (M₀ / Real.tanh x) x) 0 = x := by
      rw [newC_gateNum]
      ring
    have h2 := h _ s _ _ (hs₀ x hx) (by rw [hx']; exact hs) (hs₀ x hx) (hs₁ _) 1
    have h3 : ∀ s₁, cellMove (gateNum 1 0 (M₀ / Real.tanh x) x) s₁ a q 1
        = moveM s₁ (newC (gateNum 1 0 (M₀ / Real.tanh x) x) 0) (a 1) q
          (moveC (gateNum 1 0 (M₀ / Real.tanh x) x) 0 (a 0) q 0) := fun _ => rfl
    rw [h3, h3, hc, hx'] at h2
    exact h2
  obtain ⟨i1, z1, o1, q1, f1⟩ := h1 1 ht1 one_ne_zero
  obtain ⟨i2, -, -, -, f2⟩ := h1 2 (tanh_pos_lstm two_pos).ne' two_ne_zero
  have f1' := f1 one_ne_zero
  have f2' := f2 two_ne_zero
  refine ⟨fun g => ?_, fun g => ?_⟩
  · cases g
    · linarith
    · linarith
    · exact o1
    · exact z1
  · cases g
    · linarith
    · linarith
    · exact q1

/-! ### From arguments that stand still to the change of basis -/

/-- The determinant of a matrix with analytic entries is analytic. -/
theorem analyticAt_det_lstm {X m : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ} {x : X}
    (hg : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x) :
    AnalyticAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

/-- **Generic columns for the gates of a layer:** the arguments of all gates are positive and
linearly independent over the rational numbers at some input `y`, and the columns of one gate `g`
have an invertible product with `P`. -/
theorem exists_gate_columns {G : Type} [Fintype G] [DecidableEq G] [DecidableEq d]
    (g : G) {P : Matrix n d ℝ} (hP : ∃ P' : Matrix d n ℝ, P' * P = 1) (hrow : ∀ j, P j ≠ 0) :
    ∃ (c : Matrix d (G × n) ℝ) (y : d → ℝ), (∀ i, 0 < (y ᵥ* c) i) ∧
      LinearIndependent ℚ (y ᵥ* c) ∧ ((Matrix.of fun l j => c l (g, j)) * P).det ≠ 0 := by
  -- the determinant is not zero for generic columns
  have hQ : Generically fun p : Matrix d (G × n) ℝ × (d → ℝ) =>
      ((Matrix.of fun l j => p.1 l (g, j)) * P).det ≠ 0 := by
    refine ⟨_, fun p _ => analyticAt_det_lstm fun a b => ?_, ?_, fun p hp => hp⟩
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
private theorem tangent_zero_lstm {T : Type} (χ : Normalization) (Z : Matrix d d ℝ) :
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

/-- **The change of basis:** if the hidden state moves by `h Z`, and the arguments of the gates at
the second token stand still for all hidden states and all outputs `M` near some point, then `Z ∈
𝔤`, the matrix `W` moves by `-Z W`, and the matrix `R` and the row `b` stand still. -/
private theorem lie_of_still {J : Type} [Fintype J] (hJ : IsEmpty J → IsEmpty d)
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
  have h1 : K * R' = 0 := by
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
    have h5 : ((M₀ + s • E) 0 ᵥ* (K * R')) j = (M₀ 0 ᵥ* (K * R')) j + s * (K * R') k j := by
      have h6 : (M₀ + s • E) 0 = M₀ 0 + s • E 0 := rfl
      have h7 : (E 0 ᵥ* (K * R')) j = (K * R') k j := by
        simp only [E, vecMul, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h6, add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, h7, smul_eq_mul]
    simp only at h3 h4
    rw [h5] at h3
    exact (mul_eq_zero.1 (show s * (K * R') k j = 0 by linarith)).resolve_left hs0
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
    rwa [tangent_zero_lstm, Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.zero_apply,
      zero_add] at h3
  rcases isEmpty_or_nonempty J with hJe | hJn
  · have hd := hJ hJe
    have hZ : Z = 0 := Subsingleton.elim _ _
    exact ⟨hZ ▸ zero_mem _, Subsingleton.elim _ _, hR, hb⟩
  · obtain ⟨hZ, hW⟩ := mem_lie_of_tangent (T := Fin 2) hy fun j => ⟨1, fun v => by
      have h3 := h2 v j
      rwa [hb, Pi.zero_apply, add_zero] at h3⟩
    exact ⟨hZ, hW, hR, hb⟩

/-! ### The numbers of LSTM cells for two tokens -/

/-- The numbers of the cell `j` at the token `t`. -/
def lstmNum (ς : Fin 2 × (Gate × n) → ℝ) (t : Fin 2) (j : n) : Gate → ℝ :=
  fun g => ς (t, (g, j))

/-- The outputs of the cells as functions of the numbers. -/
noncomputable def lstmM (ς : Fin 2 × (Gate × n) → ℝ) : Matrix (Fin 2) n ℝ :=
  Matrix.of fun t j => if t = 0 then newM (lstmNum ς 0 j) 0
    else newM (lstmNum ς 1 j) (newC (lstmNum ς 0 j) 0)

/-- The motion of the arguments of the gates, without the peephole weights, when the inputs `v` move
by `x.1` and the weights along `x.2`, and the first token has the outputs `M₀`. -/
noncomputable def lstmArg {Q : Type} (c : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ)
    (v : Matrix (Fin 2) d ℝ) (M₀ : n → ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × Q))
    (j : n) (t : Fin 2) (g : Gate) : ℝ :=
  (x.1 * c + v * x.2.1) t (g, j) + x.2.2.2.1 (g, j)
    + if t = 0 then 0 else (M₀ ᵥ* (K * x.2.2.1)) (g, j)

/-- The motion of the outputs of the cells as a function of the numbers. -/
noncomputable def lstmMove (p : Slot (Peep × n → ℝ)) (c : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (v : Matrix (Fin 2) d ℝ) (ς : Fin 2 × (Gate × n) → ℝ) :
    (Matrix (Fin 2) d ℝ × (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q))
      →ₗ[ℝ] Matrix (Fin 2) n ℝ where
  toFun x := Matrix.of fun t j => cellMove (lstmNum ς 0 j) (lstmNum ς 1 j)
    (lstmArg c K v (lstmM ς 0) x j) (fun g => p.lin x.2.2.2.2 (g, j)) t
  map_add' x y := by
    refine Matrix.ext fun t j => ?_
    refine Eq.trans ?_ (cellMove_add _ _ _ _ _ _ t)
    show cellMove _ _ _ _ t = _
    congr 1
    · funext t g
      simp only [lstmArg, Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, vecMul_add,
        Matrix.add_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext g
      simp only [Prod.snd_add, map_add, Pi.add_apply]
  map_smul' a x := by
    refine Matrix.ext fun t j => ?_
    refine Eq.trans ?_ (cellMove_smul _ _ _ _ _ t)
    show cellMove _ _ _ _ t = _
    congr 1
    · funext t g
      simp only [lstmArg, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul,
        vecMul_smul, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      split_ifs <;> ring
    · funext g
      simp only [Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- The entries of the motion. -/
theorem lstmMove_apply (p : Slot (Peep × n → ℝ)) (c : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (v : Matrix (Fin 2) d ℝ) (ς : Fin 2 × (Gate × n) → ℝ)
    (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q)) (t : Fin 2) (j : n) :
    lstmMove p c K v ς x t j = cellMove (lstmNum ς 0 j) (lstmNum ς 1 j)
      (lstmArg c K v (lstmM ς 0) x j) (fun g => p.lin x.2.2.2.2 (g, j)) t := rfl

/-- Numbers with given values for every cell and token. -/
def mkNum (s₀ s₁ : n → Gate → ℝ) : Fin 2 × (Gate × n) → ℝ :=
  fun i => if i.1 = 0 then s₀ i.2.2 i.2.1 else s₁ i.2.2 i.2.1

omit [Fintype n] in
/-- The numbers of the first token. -/
theorem lstmNum_mkNum_zero (s₀ s₁ : n → Gate → ℝ) (j : n) :
    lstmNum (mkNum s₀ s₁) 0 j = s₀ j := rfl

omit [Fintype n] in
/-- The numbers of the second token. -/
theorem lstmNum_mkNum_one (s₀ s₁ : n → Gate → ℝ) (j : n) :
    lstmNum (mkNum s₀ s₁) 1 j = s₁ j := rfl

omit [Fintype n] in
/-- Numbers with given outputs. -/
theorem lstmM_mkNum {s₀ s₁ : n → Gate → ℝ} {M : Matrix (Fin 2) n ℝ}
    (h₀ : ∀ j, newM (s₀ j) 0 = M 0 j) (h₁ : ∀ j, newM (s₁ j) (newC (s₀ j) 0) = M 1 j) :
    lstmM (mkNum s₀ s₁) = M := by
  refine Matrix.ext fun t j => ?_
  fin_cases t
  · exact h₀ j
  · exact h₁ j

omit [Fintype n] in
/-- The outputs take all values. -/
private theorem exists_lstmNum (M : Matrix (Fin 2) n ℝ) :
    ∃ s₀ s₁ : n → Gate → ℝ, (∀ j, newM (s₀ j) 0 = M 0 j) ∧
      ∀ (j : n) (x : ℝ), newM (s₁ j) x = M 1 j := by
  have ht := (tanh_pos_lstm one_pos).ne'
  refine ⟨fun j => gateNum 1 0 (M 0 j / Real.tanh 1) 1,
    fun j => gateNum 1 0 (M 1 j / Real.tanh 1) 1, fun j => ?_, fun j x => ?_⟩ <;>
  · rw [newM_gateNum, zero_mul, zero_add, one_mul, div_mul_cancel₀ _ ht]

section Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}

/-- The content after a token is analytic in the numbers and the content before it. -/
theorem analyticAt_newC {s : X → Gate → ℝ} {c : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀) :
    AnalyticAt ℝ (fun x => newC (s x) (c x)) x₀ :=
  ((hs .f).fun_mul hc).fun_add
    ((hs .i).fun_mul ((analyticAt_const.fun_mul (hs .z)).fun_sub analyticAt_const))

/-- The output after a token is analytic in the numbers and the content before it. -/
theorem analyticAt_newM {s : X → Gate → ℝ} {c : X → ℝ}
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀) :
    AnalyticAt ℝ (fun x => newM (s x) (c x)) x₀ :=
  (hs .o).fun_mul (analyticAt_tanh_lstm (analyticAt_newC hs hc))

/-- The motion of the content is analytic. -/
theorem analyticAt_moveC {s a : X → Gate → ℝ} {c γ : X → ℝ} (q : Peep → ℝ)
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀)
    (ha : ∀ g, AnalyticAt ℝ (fun x => a x g) x₀) (hγ : AnalyticAt ℝ γ x₀) :
    AnalyticAt ℝ (fun x => moveC (s x) (c x) (a x) q (γ x)) x₀ := by
  have hz := (analyticAt_const (v := (2 : ℝ)).fun_mul (hs .z)).fun_sub (analyticAt_const (v := 1))
  have h1 : ∀ g, AnalyticAt ℝ (fun x => s x g * (1 - s x g)) x₀ := fun g =>
    (hs g).fun_mul (analyticAt_const.fun_sub (hs g))
  exact ((((h1 .f).fun_mul ((ha .f).fun_add (hc.fun_mul analyticAt_const))).fun_mul hc).fun_add
    ((hs .f).fun_mul hγ)).fun_add ((((h1 .i).fun_mul ((ha .i).fun_add
      (hc.fun_mul analyticAt_const))).fun_mul hz).fun_add ((hs .i).fun_mul
        ((analyticAt_const.fun_sub (hz.fun_pow 2)).fun_mul (ha .z))))

/-- The motion of the output is analytic. -/
theorem analyticAt_moveM {s a : X → Gate → ℝ} {c γ : X → ℝ} (q : Peep → ℝ)
    (hs : ∀ g, AnalyticAt ℝ (fun x => s x g) x₀) (hc : AnalyticAt ℝ c x₀)
    (ha : ∀ g, AnalyticAt ℝ (fun x => a x g) x₀) (hγ : AnalyticAt ℝ γ x₀) :
    AnalyticAt ℝ (fun x => moveM (s x) (c x) (a x) q (γ x)) x₀ := by
  have h1 := analyticAt_newC hs hc
  have h2 := analyticAt_tanh_lstm h1
  exact ((((hs .o).fun_mul (analyticAt_const.fun_sub (hs .o))).fun_mul ((ha .o).fun_add
    (h1.fun_mul analyticAt_const))).fun_mul h2).fun_add ((hs .o).fun_mul
      ((analyticAt_const.fun_sub (h2.fun_pow 2)).fun_mul (analyticAt_moveC q hs hc ha hγ)))

/-- The outputs are analytic in the numbers. -/
theorem analyticAt_lstmM {ς : X → Fin 2 × (Gate × n) → ℝ} (hς : AnalyticAt ℝ ς x₀) :
    AnalyticAt ℝ (fun x => lstmM (ς x)) x₀ := by
  have hs : ∀ t j g, AnalyticAt ℝ (fun x => lstmNum (ς x) t j g) x₀ := fun t j g =>
    analyticAt_pi_iff.1 hς (t, (g, j))
  refine analyticAt_matrix fun t j => ?_
  fin_cases t
  · exact analyticAt_newM (hs 0 j) analyticAt_const
  · exact analyticAt_newM (hs 1 j) (analyticAt_newC (hs 0 j) analyticAt_const)

/-- The motion of the outputs is analytic in the inputs and the numbers. -/
theorem analyticAt_lstmMove (p : Slot (Peep × n → ℝ)) (c : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (x' : Matrix (Fin 2) d ℝ ×
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q))
    {v : X → Matrix (Fin 2) d ℝ} {ς : X → Fin 2 × (Gate × n) → ℝ} (hv : AnalyticAt ℝ v x₀)
    (hς : AnalyticAt ℝ ς x₀) :
    AnalyticAt ℝ (fun x => lstmMove p c K (v x) (ς x) x') x₀ := by
  have hs : ∀ t j g, AnalyticAt ℝ (fun x => lstmNum (ς x) t j g) x₀ := fun t j g =>
    analyticAt_pi_iff.1 hς (t, (g, j))
  have ha : ∀ j t g, AnalyticAt ℝ (fun x => lstmArg c K (v x) (lstmM (ς x) 0) x' j t g) x₀ := by
    intro j t g
    have h1 : AnalyticAt ℝ (fun x => (x'.1 * c + v x * x'.2.1) t (g, j) + x'.2.2.2.1 (g, j)) x₀ :=
      (analyticAt_const.fun_add (analyticAt_mul_apply (fun l => analyticAt_entry hv t l)
        fun _ => analyticAt_const)).fun_add analyticAt_const
    refine h1.fun_add ?_
    fin_cases t
    · exact analyticAt_const
    · exact Finset.analyticAt_fun_sum _ fun l _ =>
        (analyticAt_entry (analyticAt_lstmM hς) 0 l).fun_mul analyticAt_const
  refine analyticAt_matrix fun t j => ?_
  simp only [lstmMove_apply]
  have h0 := analyticAt_moveC (fun g => p.lin x'.2.2.2.2 (g, j)) (hs 0 j)
    (analyticAt_const (v := (0 : ℝ))) (ha j 0) (analyticAt_const (v := (0 : ℝ)))
  have h1 := analyticAt_moveM (fun g => p.lin x'.2.2.2.2 (g, j)) (hs 0 j)
    (analyticAt_const (v := (0 : ℝ))) (ha j 0) (analyticAt_const (v := (0 : ℝ)))
  have h2 := analyticAt_moveM (fun g => p.lin x'.2.2.2.2 (g, j)) (hs 1 j)
    (analyticAt_newC (hs 0 j) (analyticAt_const (v := (0 : ℝ)))) (ha j 1) h0
  by_cases ht : t = 0
  · simp only [cellMove, ite_eq_left ht]
    exact h1
  · simp only [cellMove, ite_eq_right ht]
    exact h2

end Analytic

/-! ### The outputs of the cells at the weights of the paper -/

/-- The columns of the weights: those of the new content `z` are halved, because
`tanh (x / 2) = 2 σ(x) - 1`. -/
noncomputable def halfZ (c : Matrix d (Gate × n) ℝ) : Matrix d (Gate × n) ℝ :=
  Matrix.of fun l i => if i.1 = .z then c l i / 2 else c l i

omit [Fintype n] in
/-- The arguments of all gates but `z` at the halved columns. -/
theorem vecMul_halfZ {c : Matrix d (Gate × n) ℝ} (v : d → ℝ) {g : Gate} (hg : g ≠ .z)
    (j : n) : (v ᵥ* halfZ c) (g, j) = (v ᵥ* c) (g, j) := by
  simp only [vecMul, dotProduct, halfZ, Matrix.of_apply, ite_eq_right hg]

omit [Fintype n] in
/-- The argument of `z` at the halved columns. -/
theorem vecMul_halfZ_z {c : Matrix d (Gate × n) ℝ} (v : d → ℝ) (j : n) :
    (v ᵥ* halfZ c) (.z, j) = (v ᵥ* c) (.z, j) / 2 := by
  simp only [vecMul, dotProduct, halfZ, Matrix.of_apply, ite_true, Finset.sum_div, mul_div_assoc]

omit [Fintype n] in
/-- One token without peephole weights, in terms of the numbers of the cells. -/
theorem lstmStep_eq {e : Gate × n → ℝ} {c : n → ℝ} {s : Gate → ℝ} {j : n}
    (hs : ∀ g, g ≠ .z → Real.sigmoid (e (g, j)) = s g)
    (hz : Real.tanh (e (.z, j)) = 2 * s .z - 1) :
    (lstmStep e 0 c).1 j = newC s (c j) ∧ (lstmStep e 0 c).2 j = newM s (c j) := by
  have h1 : (lstmStep e 0 c).1 j = newC s (c j) := by
    show Real.sigmoid (e (.f, j) + c j * 0) * c j
      + Real.sigmoid (e (.i, j) + c j * 0) * Real.tanh (e (.z, j)) = _
    rw [mul_zero, add_zero, add_zero, hs _ (by decide), hs _ (by decide), hz]
    rfl
  refine ⟨h1, ?_⟩
  show Real.sigmoid (e (.o, j) + (lstmStep e 0 c).1 j * 0) * Real.tanh ((lstmStep e 0 c).1 j) = _
  rw [mul_zero, add_zero, hs _ (by decide), h1]
  rfl

omit [Fintype n] in
/-- The motion of one token without peephole weights, in terms of the numbers of the cells. -/
theorem hasDerivAt_lstmStep_eq {e : ℝ → Gate × n → ℝ} {e' : Gate × n → ℝ}
    {π : ℝ → Peep × n → ℝ} {π' : Peep × n → ℝ} {c : ℝ → n → ℝ} {c' : n → ℝ} {j : n}
    (he : ∀ i, HasDerivAt (fun x => e x i) (e' i) 0)
    (hπ : ∀ i, HasDerivAt (fun x => π x i) (π' i) 0)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (c' j) 0) (hπ₀ : π 0 = 0) {s : Gate → ℝ}
    (hs : ∀ g, g ≠ .z → Real.sigmoid (e 0 (g, j)) = s g)
    (hz : Real.tanh (e 0 (.z, j)) = 2 * s .z - 1) {lam γ : ℝ} {a : Gate → ℝ} {q : Peep → ℝ}
    (ha : ∀ g, e' (g, j) = lam * a g) (hq : ∀ g, π' (g, j) = lam * q g) (hγ : c' j = lam * γ) :
    HasDerivAt (fun x => (lstmStep (e x) (π x) (c x)).1 j) (lam * moveC s (c 0 j) a q γ) 0 ∧
      HasDerivAt (fun x => (lstmStep (e x) (π x) (c x)).2 j) (lam * moveM s (c 0 j) a q γ) 0 := by
  have hπ₁ : ∀ i, π 0 i = 0 := fun i => by rw [hπ₀]; rfl
  obtain ⟨h1, h2⟩ := hasDerivAt_lstmStep j he hπ hc rfl rfl rfl rfl
  have h3 := (lstmStep_eq (c := c 0) hs hz).1
  constructor
  · refine h1.congr_deriv ?_
    rw [hπ₁, hπ₁, mul_zero, mul_zero, add_zero, add_zero, hs _ (by decide), hs _ (by decide), hz,
      ha, ha, ha, hq, hq, hγ, moveC]
    ring
  · refine h2.congr_deriv ?_
    rw [hπ₀, h3]
    simp only [Pi.zero_apply, mul_zero, add_zero, zero_add]
    rw [hs _ (by decide), hs _ (by decide), hs _ (by decide), hz, ha, ha, ha, ha, hq, hq, hq, hγ,
      moveM, moveC]
    ring

/-- The numbers that belong to the inputs `v` and the factor `lam`. -/
noncomputable def gateSig (c : Matrix d (Gate × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ) :
    Fin 2 × (Gate × n) → ℝ :=
  fun i => (1 + Real.exp (-(lam * (v * c) i.1 i.2)))⁻¹

omit [Fintype n] in
/-- The sigmoids of the arguments are the numbers. -/
theorem sigmoid_gate (c : Matrix d (Gate × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    (t : Fin 2) (j : n) {g : Gate} (hg : g ≠ .z) :
    Real.sigmoid ((v t ᵥ* (lam • halfZ c)) (g, j)) = lstmNum (gateSig c lam v) t j g := by
  rw [vecMul_smul, Pi.smul_apply, vecMul_halfZ _ hg, Real.sigmoid_def]
  rfl

omit [Fintype n] in
/-- The hyperbolic tangent of the argument of `z` in terms of its number. -/
theorem tanh_gate (c : Matrix d (Gate × n) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    (t : Fin 2) (j : n) :
    Real.tanh ((v t ᵥ* (lam • halfZ c)) (.z, j)) = 2 * lstmNum (gateSig c lam v) t j .z - 1 := by
  rw [vecMul_smul, Pi.smul_apply, vecMul_halfZ_z, smul_eq_mul, ← mul_div_assoc, tanh_half_lstm,
    Real.sigmoid_def]
  rfl

/-- The arguments of the gates without recurrent weights and biases. -/
theorem arg_zero {J : Type} (W : Matrix d J ℝ) (v : d → ℝ) (r : ρ → ℝ) :
    arg W 0 0 v r = v ᵥ* W := by
  rw [arg, vecMul_zero, add_zero, add_zero]

/-- The states of the cells after the two tokens, in terms of the numbers. -/
theorem lstmStates_eq (c : Matrix d (Gate × n) ℝ) (lam : ℝ) (K : Matrix n ρ ℝ)
    (v : Matrix (Fin 2) d ℝ) (j : n) :
    ((lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 0)).1 j
        = newC (lstmNum (gateSig c lam v) 0 j) 0 ∧
      (lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 0)).2 j = lstmM (gateSig c lam v) 0 j) ∧
    (lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 1)).2 j = lstmM (gateSig c lam v) 1 j := by
  have h0 := lstmStep_eq (c := 0) (e := v 0 ᵥ* (lam • halfZ c)) (j := j)
    (fun g hg => sigmoid_gate c lam v 0 j hg) (tanh_gate c lam v 0 j)
  have e0 : lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 0)
      = lstmStep (v 0 ᵥ* (lam • halfZ c)) 0 0 := by
    rw [← arg_zero (lam • halfZ c) (v 0) ((0 : n → ℝ) ᵥ* K)]
    rfl
  have h1 := lstmStep_eq (c := (lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 0)).1)
    (e := v 1 ᵥ* (lam • halfZ c)) (j := j)
    (fun g hg => sigmoid_gate c lam v 1 j hg) (tanh_gate c lam v 1 j)
  have e1 : lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 1)
      = lstmStep (v 1 ᵥ* (lam • halfZ c)) 0
        (lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 0)).1 := by
    rw [← arg_zero (lam • halfZ c) (v 1)
      ((lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 0)).2 ᵥ* K)]
    rfl
  rw [← e0] at h0
  rw [← e1, h0.1] at h1
  exact ⟨h0, h1.2⟩

/-- The derivatives of the outputs of the cells along a line, at the weights of the paper. -/
theorem hasDerivAt_lstm_out {p : Slot (Peep × n → ℝ)} (hp : p.base = 0)
    (c : Matrix d (Gate × n) ℝ) (lam : ℝ) (K K' : Matrix n ρ ℝ) (v v' : Matrix (Fin 2) d ℝ)
    (w' : Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q)
    (t : Fin 2) (j : n) :
    HasDerivAt (fun s : ℝ => (lstmStates (lam • halfZ c + s • lam • w'.1) (0 + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2.1) (p.val (0 + s • lam • w'.2.2.2)) (K + s • K') (v + s • v')
        t.succ).2 j)
      (lam * lstmMove p (halfZ c) K v (gateSig c lam v) (v', w') t j) 0 := by
  have hline : ∀ x x' : ℝ, HasDerivAt (fun s : ℝ => x + s * x') x' 0 := fun x x' => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
  -- the peephole weights
  have hp0 : p.val 0 = 0 := by rw [Slot.val, hp, map_zero, add_zero]
  have hπ : ∀ i, HasDerivAt (fun s : ℝ => p.val (0 + s • lam • w'.2.2.2) i)
      (lam * p.lin w'.2.2.2 i) 0 := by
    intro i
    have h1 : ∀ s : ℝ, p.val (0 + s • lam • w'.2.2.2) i = 0 + s * (lam * p.lin w'.2.2.2 i) := by
      intro s
      rw [Slot.val_add_smul, hp0, map_smul]
      rfl
    simp only [h1]
    exact hline _ _
  have hπ0 : p.val (0 + (0 : ℝ) • lam • w'.2.2.2) = 0 := by rw [zero_smul, add_zero, hp0]
  -- the arguments of the gates, if the outputs before the token move along a curve
  have he : ∀ (t : Fin 2) (m : ℝ → n → ℝ) (m' : n → ℝ),
      (∀ j, HasDerivAt (fun s => m s j) (m' j) 0) → ∀ i,
      HasDerivAt (fun s : ℝ => arg (lam • halfZ c + s • lam • w'.1) (0 + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2.1) ((v + s • v') t) (m s ᵥ* (K + s • K')) i)
        (lam * ((v' * halfZ c + v * w'.1) t i + w'.2.2.1 i + (m 0 ᵥ* (K * w'.2.1)) i)) 0 := by
    intro t m m' hm i
    have e1 := hasDerivAt_vecMul_lstm (j := i) (s := 0) (r := fun s => (v + s • v') t) (r' := v' t)
      (R := fun s => lam • halfZ c + s • lam • w'.1) (R' := lam • w'.1)
      (fun l => hline _ _) (fun l => hline _ _)
    have e2 := fun l => hasDerivAt_vecMul_lstm (j := l) (s := 0)
      (R := fun s => K + s • K') (R' := K') hm (fun l => hline _ _)
    have e3 := hasDerivAt_vecMul_lstm (j := i) (s := 0)
      (R := fun s => 0 + s • lam • w'.2.1) (R' := lam • w'.2.1) e2 (fun l => hline _ _)
    refine ((e1.add e3).add (hline 0 (lam * w'.2.2.1 i))).congr_deriv ?_
    have e4 : ∀ (a : Matrix (Fin 2) d ℝ) (b : Matrix d (Gate × n) ℝ), (a * b) t i = (a t ᵥ* b) i :=
      fun _ _ => rfl
    simp only [zero_smul, add_zero, vecMul_zero, Pi.zero_apply, zero_add, vecMul_smul,
      Pi.smul_apply, smul_eq_mul, vecMul_vecMul, Matrix.add_apply, e4]
    ring
  have he0 : ∀ (t : Fin 2) (r : ρ → ℝ), arg (lam • halfZ c + (0 : ℝ) • lam • w'.1)
      (0 + (0 : ℝ) • lam • w'.2.1) (0 + (0 : ℝ) • lam • w'.2.2.1) ((v + (0 : ℝ) • v') t) r
        = v t ᵥ* (lam • halfZ c) := by
    intro t r
    rw [zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero, add_zero,
      arg_zero]
  have hst : lstmStates (lam • halfZ c + (0 : ℝ) • lam • w'.1) (0 + (0 : ℝ) • lam • w'.2.1)
        (0 + (0 : ℝ) • lam • w'.2.2.1) (p.val (0 + (0 : ℝ) • lam • w'.2.2.2)) (K + (0 : ℝ) • K')
        (v + (0 : ℝ) • v') = lstmStates (lam • halfZ c) 0 0 0 K v := by
    rw [hπ0]
    simp only [zero_smul, add_zero]
  -- the first token
  have h0 : ∀ j, _ := fun j => hasDerivAt_lstmStep_eq (j := j) (c := fun _ => 0) (c' := 0) (γ := 0)
    (q := fun g => p.lin w'.2.2.2 (g, j))
    (a := lstmArg (halfZ c) K v (lstmM (gateSig c lam v) 0) (v', w') j 0) (lam := lam)
    (s := lstmNum (gateSig c lam v) 0 j)
    (he 0 (fun _ => 0) 0 fun _ => hasDerivAt_const _ _) hπ (fun _ => hasDerivAt_const _ _) hπ0
    (fun g hg => by rw [he0]; exact sigmoid_gate c lam v 0 j hg)
    (by rw [he0]; exact tanh_gate c lam v 0 j)
    (fun g => by
      rw [zero_vecMul]
      rfl) (fun g => rfl) (mul_zero _).symm
  fin_cases t
  · exact (h0 j).2
  · -- the second token
    have h1 := hasDerivAt_lstmStep_eq (j := j) (γ := moveC (lstmNum (gateSig c lam v) 0 j) 0
        (lstmArg (halfZ c) K v (lstmM (gateSig c lam v) 0) (v', w') j 0)
        (fun g => p.lin w'.2.2.2 (g, j)) 0)
      (q := fun g => p.lin w'.2.2.2 (g, j))
      (a := lstmArg (halfZ c) K v (lstmM (gateSig c lam v) 0) (v', w') j 1) (lam := lam)
      (s := lstmNum (gateSig c lam v) 1 j)
      (he 1 (fun s : ℝ => (lstmStates (lam • halfZ c + s • lam • w'.1) (0 + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2.1) (p.val (0 + s • lam • w'.2.2.2)) (K + s • K') (v + s • v')
        (Fin.succ 0)).2) _ fun j => (h0 j).2) hπ (fun j => (h0 j).1) hπ0
      (fun g hg => by rw [he0]; exact sigmoid_gate c lam v 1 j hg)
      (by rw [he0]; exact tanh_gate c lam v 1 j)
      (fun g => by
        have h2 : (lstmStates (lam • halfZ c) 0 0 0 K v (Fin.succ 0)).2
          = lstmM (gateSig c lam v) 0 := funext fun j => (lstmStates_eq c lam K v j).1.2
        simp only [hst]
        rw [h2]
        rfl) (fun g => rfl) rfl
    have h2 := h1.2
    have h3 : (lstmStep (arg (lam • halfZ c + (0 : ℝ) • lam • w'.1) (0 + (0 : ℝ) • lam • w'.2.1)
        (0 + (0 : ℝ) • lam • w'.2.2.1) ((v + (0 : ℝ) • v') 0) ((0 : n → ℝ) ᵥ* (K + (0 : ℝ) • K')))
        (p.val (0 + (0 : ℝ) • lam • w'.2.2.2)) 0).1 j
          = newC (lstmNum (gateSig c lam v) 0 j) 0 := by
      have h4 := (lstmStates_eq c lam K v j).1.1
      rw [← hst] at h4
      exact h4
    exact h2.congr_deriv (by
      refine congrArg (fun x => lam * x) ?_
      exact congrArg (fun x => moveM (lstmNum (gateSig c lam v) 1 j) x
        (lstmArg (halfZ c) K v (lstmM (gateSig c lam v) 0) (v', w') j 1)
        (fun g => p.lin w'.2.2.2 (g, j)) (moveC (lstmNum (gateSig c lam v) 0 j) 0
        (lstmArg (halfZ c) K v (lstmM (gateSig c lam v) 0) (v', w') j 0)
        (fun g => p.lin w'.2.2.2 (g, j)) 0)) h3)

/-! ### The properties of the numbers -/

/-- The motion of a cell with the numbers `i = f = z = 1`, when only the arguments of the gates
move: the contents are `1` and `2` and stand still. -/
private theorem cellMove_push (M₀ M₁ : ℝ) (a : Fin 2 → Gate → ℝ) (t : Fin 2) :
    cellMove (gateNum 1 1 (M₀ / Real.tanh 1) 1) (gateNum 1 1 (M₁ / Real.tanh 2) 1) a (fun _ => 0) t
      = a t .o * (if t = 0 then M₀ * (1 - M₀ / Real.tanh 1)
        else M₁ * (1 - M₁ / Real.tanh 2)) := by
  have ht1 := (tanh_pos_lstm one_pos).ne'
  have ht2 := (tanh_pos_lstm two_pos).ne'
  by_cases ht : t = 0
  · subst ht
    simp only [cellMove, ite_true, moveM_gateNum]
    norm_num
    field_simp
  · obtain rfl : t = 1 := by omega
    have h1 : moveC (gateNum 1 1 (M₀ / Real.tanh 1) 1) 0 (a 0) (fun _ => 0) 0 = 0 := by
      unfold moveC gateNum
      ring
    simp only [cellMove, one_ne_zero, ite_false, moveM_gateNum, newC_gateNum, h1]
    norm_num
    field_simp

/-- The motion of the outputs when only the inputs move. -/
private theorem lstmArg_inputs {Q : Type} [Zero Q] (c : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ)
    (v v' : Matrix (Fin 2) d ℝ) (M₀ : n → ℝ) (j : n) (t : Fin 2) (g : Gate) :
    lstmArg (Q := Q) c K v M₀ (v', 0) j t g = (v' t ᵥ* c) (g, j) := by
  have h1 : (v' t ᵥ* c) (g, j) = (v' * c) t (g, j) := rfl
  rw [h1]
  simp only [lstmArg, Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, add_zero, vecMul_zero,
    Pi.zero_apply, ite_self]

/-- At generic values of the outputs there are numbers with these outputs that let every motion of
the inputs through. -/
private theorem lstm_push [DecidableEq d] (p : Slot (Peep × n → ℝ)) {c : Matrix d (Gate × n) ℝ}
    (K : Matrix n ρ ℝ) {P : Matrix n d ℝ}
    (hc : ((Matrix.of fun l j => c l (Gate.o, j)) * P).det ≠ 0) :
    Generically fun M : Matrix (Fin 2) n ℝ => ∃ ς : Fin 2 × (Gate × n) → ℝ, lstmM ς = M ∧
      ∀ v, Function.Injective fun v' => lstmMove p c K v ς (v', 0) * P := by
  have ht1 := (tanh_pos_lstm one_pos).ne'
  have ht2 := (tanh_pos_lstm two_pos).ne'
  -- the factor of the motion for one of the tokens, and the matrix that the inputs pass
  let B : ℝ → (n → ℝ) → Matrix d d ℝ := fun τ m =>
    (Matrix.of fun l j => c l (Gate.o, j) * (m j * (1 - m j / τ))) * P
  have hG : ∀ (t : Fin 2) (τ : ℝ), τ ≠ 0 →
      Generically fun M : Matrix (Fin 2) n ℝ => (B τ (M t)).det ≠ 0 := by
    intro t τ hτ
    refine ⟨_, fun M _ => analyticAt_det_lstm fun a b => ?_, ⟨Matrix.of fun _ _ => τ / 2, ?_⟩,
      fun M hM => hM⟩
    · refine analyticAt_mul_apply (fun l => ?_) fun _ => analyticAt_const
      have h1 : AnalyticAt ℝ (fun M : Matrix (Fin 2) n ℝ => M t l) M :=
        analyticAt_entry analyticAt_id t l
      exact analyticAt_const.fun_mul (h1.fun_mul (analyticAt_const.fun_sub h1.div_const))
    · have h1 : B τ ((Matrix.of fun _ _ => τ / 2 : Matrix (Fin 2) n ℝ) t)
          = (τ / 4) • ((Matrix.of fun l j => c l (Gate.o, j)) * P) := by
        rw [← Matrix.smul_mul]
        refine congrArg (fun A => A * P) (Matrix.ext fun l j => ?_)
        show c l (Gate.o, j) * (τ / 2 * (1 - τ / 2 / τ)) = τ / 4 * c l (Gate.o, j)
        field_simp
        ring
      rw [h1, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hτ four_ne_zero)) hc
  refine ((hG 0 _ ht1).and (hG 1 _ ht2)).mono fun M hM => ?_
  refine ⟨mkNum (fun j => gateNum 1 1 (M 0 j / Real.tanh 1) 1)
    (fun j => gateNum 1 1 (M 1 j / Real.tanh 2) 1), lstmM_mkNum (fun j => ?_) (fun j => ?_),
    fun v v₁ v₂ h => ?_⟩
  · rw [newM_gateNum, mul_zero, zero_add, one_mul, div_mul_cancel₀ _ ht1]
  · rw [newC_gateNum, newM_gateNum, mul_zero, zero_add, one_mul, one_mul, one_add_one_eq_two,
      div_mul_cancel₀ _ ht2]
  · -- the motion of the inputs passes through an invertible matrix
    have h1 : ∀ (v' : Matrix (Fin 2) d ℝ) t j, lstmMove p c K v (mkNum
        (fun j => gateNum 1 1 (M 0 j / Real.tanh 1) 1)
        (fun j => gateNum 1 1 (M 1 j / Real.tanh 2) 1)) (v', 0) t j
          = (v' t ᵥ* c) (.o, j) * (if t = 0 then M 0 j * (1 - M 0 j / Real.tanh 1)
            else M 1 j * (1 - M 1 j / Real.tanh 2)) := by
      intro v' t j
      rw [lstmMove_apply, lstmNum_mkNum_zero, lstmNum_mkNum_one, ← lstmArg_inputs (Q := p.Q) c K v
        v' (lstmM (mkNum (fun j => gateNum 1 1 (M 0 j / Real.tanh 1) 1)
          (fun j => gateNum 1 1 (M 1 j / Real.tanh 2) 1)) 0) j t .o, ← cellMove_push]
      simp only [Prod.snd_zero, map_zero, Pi.zero_apply]
    have h2 : ∀ (u : d → ℝ) (m : n → ℝ) (τ : ℝ),
        (fun j => (u ᵥ* c) (.o, j) * (m j * (1 - m j / τ))) ᵥ* P = u ᵥ* B τ m := by
      intro u m τ
      rw [← vecMul_vecMul]
      refine congrArg (fun r => r ᵥ* P) (funext fun j => ?_)
      simp only [vecMul, dotProduct, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    have h3 : ∀ t, (fun j => lstmMove p c K v _ (v₁, 0) t j) ᵥ* P
        = (fun j => lstmMove p c K v _ (v₂, 0) t j) ᵥ* P := fun t => congrFun h t
    simp only [h1] at h3
    have h4 := h3 0
    have h5 := h3 1
    simp only [ite_true] at h4
    simp only [one_ne_zero, ite_false] at h5
    rw [h2, h2] at h4 h5
    have h6 : ∀ {A : Matrix d d ℝ}, A.det ≠ 0 → Function.Injective A.vecMul := fun hA =>
      Matrix.vecMul_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA))
    refine funext fun t => ?_
    fin_cases t
    · exact h6 hM.1 h4
    · exact h6 hM.2 h5

/-- If two matrices have the same product with `P`, differ in a row only in the column `j`, and the
row `j` of `P` is not zero, then they agree in this column too. -/
private theorem eq_of_mul_eq_lstm {T : Type} {A B : Matrix T n ℝ} {P : Matrix n d ℝ} {j : n}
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

omit [Fintype n] in
/-- The numbers of one cell can be replaced by others with the same outputs. -/
private theorem lstmM_update [DecidableEq n] {S₀ S₁ : n → Gate → ℝ} {M : Matrix (Fin 2) n ℝ}
    (hS₀ : ∀ j, newM (S₀ j) 0 = M 0 j) (hS₁ : ∀ (j : n) (x : ℝ), newM (S₁ j) x = M 1 j) {j : n}
    {s₀ s₁ : Gate → ℝ} (h₀ : newM s₀ 0 = M 0 j) (h₁ : newM s₁ (newC s₀ 0) = M 1 j) :
    lstmM (mkNum (Function.update S₀ j s₀) (Function.update S₁ j s₁)) = M := by
  refine lstmM_mkNum (fun k => ?_) fun k => ?_
  · rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self]
      exact h₀
    · rw [Function.update_of_ne hk]
      exact hS₀ k
  · rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self, Function.update_self]
      exact h₁
    · rw [Function.update_of_ne hk]
      exact hS₁ k _

/-- The outputs vanish and stand still at the numbers `0`, when only the inputs move. -/
private theorem lstm_closed (p : Slot (Peep × n → ℝ)) (c : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) : lstmM (0 : Fin 2 × (Gate × n) → ℝ) = 0 ∧
      ∀ v v', lstmMove p c K v 0 (v', 0) = 0 := by
  refine ⟨Matrix.ext fun t j => ?_, fun v v' => Matrix.ext fun t j => ?_⟩
  · fin_cases t <;> exact zero_mul _
  · have h1 : ∀ t g, lstmNum (0 : Fin 2 × (Gate × n) → ℝ) t j g = 0 := fun _ _ => rfl
    rw [lstmMove_apply]
    unfold cellMove moveM
    simp only [h1, zero_mul, add_zero, ite_self]
    rfl

/-- **Lemma 7 for LSTM cells,** for the numbers. -/
private theorem lstm_rigid [DecidableEq d] [DecidableEq n] [DecidableEq ρ]
    (p : Slot (Peep × n → ℝ)) {c : Matrix d (Gate × n) ℝ} {y : d → ℝ} (hy : ∀ i, (y ᵥ* c) i ≠ 0)
    {P : Matrix n d ℝ} (hP : ∃ P' : Matrix d n ℝ, P' * P = 1) (hrow : ∀ j, P j ≠ 0)
    {K : Matrix n ρ ℝ} (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {χ : Normalization} (hχ : χ.Pos)
    (Z : Matrix d d ℝ)
    (w' : Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q)
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ h, ∀ ς ς' : Fin 2 × (Gate × n) → ℝ, lstmM ς = lstmM ς' → (h, lstmM ς) ∈ O →
      lstmMove p c K (χ.map h) ς (tangent χ Z (χ.map h), w') * P
        = lstmMove p c K (χ.map h) ς' (tangent χ Z (χ.map h), w') * P) :
    Z ∈ χ.lie d ∧ w' = (-(Z * c), 0, 0, 0) := by
  have hJ : IsEmpty (Gate × n) → IsEmpty d := by
    intro hJ
    have hn : IsEmpty n := ⟨fun j => hJ.false (Gate.i, j)⟩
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
      (∀ g, lstmArg c K (χ.map x.1) (x.2 0) (tangent χ Z (χ.map x.1), w') j 1 g = 0) ∧
        ∀ g, p.lin w'.2.2.2 (g, j) = 0 := by
    intro x hx j
    obtain ⟨S₀, S₁, hS₀, hS₁⟩ := exists_lstmNum x.2
    refine cell_rigid (hx.2 0 j) (hx.2 1 j) fun s₀ s₁ s₀' s₁' e₀ e₁ e₀' e₁' t => ?_
    have h1 := lstmM_update hS₀ hS₁ e₀ e₁
    have h2 := lstmM_update hS₀ hS₁ e₀' e₁'
    have h3 := h x.1 _ _ (h1.trans h2.symm) (by rw [h1]; exact hx.1)
    -- the two motions differ only in the column `j`
    have h4 : ∀ k s₀ s₁, lstmM (mkNum (Function.update S₀ j s₀) (Function.update S₁ j s₁)) = x.2 →
        lstmMove p c K (χ.map x.1)
          (mkNum (Function.update S₀ j s₀) (Function.update S₁ j s₁))
          (tangent χ Z (χ.map x.1), w') t k
        = cellMove (Function.update S₀ j s₀ k) (Function.update S₁ j s₁ k)
          (lstmArg c K (χ.map x.1) (x.2 0) (tangent χ Z (χ.map x.1), w') k)
          (fun g => p.lin w'.2.2.2 (g, k)) t := by
      intro k s₀ s₁ e
      rw [lstmMove_apply, e]
      rfl
    have h5 := eq_of_mul_eq_lstm (hrow j) h3 (t := t) fun k hk => by
      rw [h4 k _ _ h1, h4 k _ _ h2, Function.update_of_ne hk, Function.update_of_ne hk,
        Function.update_of_ne hk, Function.update_of_ne hk]
    rw [h4 j _ _ h1, h4 j _ _ h2, Function.update_self, Function.update_self,
      Function.update_self, Function.update_self] at h5
    exact h5
  obtain ⟨hZ, hW, hR, hb⟩ := lie_of_still hJ hχ hy hK hO' hne' (W' := w'.1) (R' := w'.2.1)
    (b' := w'.2.2.1) (Z := Z) fun x hx i => (key x hx i.2).1 i.1
  have hq : w'.2.2.2 = 0 := by
    obtain ⟨x, hx⟩ := hne'
    refine p.lin_injective ?_
    rw [map_zero]
    exact funext fun i => (key x hx i.2).2 i.1
  exact ⟨hZ, Prod.ext hW (Prod.ext hR (Prod.ext hb hq))⟩

/-- **Lemma 7 for LSTM cells,** together with the choice of the weights in Appendix B.2. -/
theorem exists_lstm_form [DecidableEq d] [DecidableEq n] [DecidableEq ρ]
    {p : Slot (Peep × n → ℝ)} (hp : p.base = 0)
    {P : Matrix n d ℝ} (hP : ∃ P' : Matrix d n ℝ, P' * P = 1) (hrow : ∀ j, P j ≠ 0)
    {K : Matrix n ρ ℝ} (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) :
    Nonempty (CellForm (lstm p : Cells d n ρ) K P 0) := by
  obtain ⟨c, y, hpos, hind, hdet⟩ := exists_gate_columns Gate.o hP hrow
  -- the columns of the output gate are not halved
  have hdet' : ((Matrix.of fun l j => halfZ c l (Gate.o, j)) * P).det ≠ 0 := hdet
  have hy : ∀ i, (y ᵥ* halfZ c) i ≠ 0 := by
    rintro ⟨g, j⟩
    by_cases hg : g = .z
    · subst hg
      rw [vecMul_halfZ_z]
      exact (half_pos (hpos _)).ne'
    · rw [vecMul_halfZ _ hg]
      exact (hpos _).ne'
  -- the arguments of a direction that follows a change of basis
  have hstill : ∀ (Z : Matrix d d ℝ) (v : Matrix (Fin 2) d ℝ) (ς : Fin 2 × (Gate × n) → ℝ),
      lstmMove p (halfZ c) K v ς (v * Z, (-(Z * halfZ c), 0, 0, 0)) = 0 := by
    intro Z v ς
    refine Matrix.ext fun t j => ?_
    have h1 : lstmArg (Q := p.Q) (halfZ c) K v (lstmM ς 0) (v * Z, (-(Z * halfZ c), 0, 0, 0)) j
        = fun _ _ => 0 := by
      funext t g
      simp only [lstmArg, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel, Matrix.zero_apply,
        Matrix.mul_zero, vecMul_zero, Pi.zero_apply, ite_self, add_zero]
    rw [lstmMove_apply, h1]
    simp only [map_zero, Pi.zero_apply]
    exact cellMove_zero _ _ t
  let undo : Matrix d d ℝ →ₗ[ℝ]
      (Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q) :=
    { toFun := fun Z => (Z * halfZ c, 0, 0, 0)
      map_add' := fun x y => by simp only [Matrix.add_mul, Prod.mk_add_mk, add_zero]
      map_smul' := fun a x => by
        simp only [Matrix.smul_mul, Prod.smul_mk, smul_zero, RingHom.id_apply] }
  have hcancel : ∀ Z : Matrix d d ℝ, ((-(Z * halfZ c), 0, 0, 0) + (Z * halfZ c, 0, 0, 0) :
      Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q) = 0 := by
    intro Z
    simp only [Prod.mk_add_mk, neg_add_cancel, add_zero]
    rfl
  have hp0 : p.val 0 = 0 := by rw [Slot.val, hp, map_zero, add_zero]
  exact ⟨{
    J := Gate × n
    c := c
    y := y
    pos := hpos
    independent := hind
    N := Fin 2 × (Gate × n) → ℝ
    chart := fun ζ i => (1 + ζ i)⁻¹
    isChart := localChart_gates
    dom := Set.univ
    isPreconnected_dom := isPreconnected_univ
    chart_mem := Set.mem_univ _
    wt := fun lam => (lam • halfZ c, 0, 0, 0)
    m := lstmM
    move := lstmMove p (halfZ c) K
    analytic_m := fun ς _ => analyticAt_lstmM analyticAt_id
    analytic_move := fun x q _ => analyticAt_lstmMove p (halfZ c) K x analyticAt_fst analyticAt_snd
    out_eq := fun lam _ v => by
      refine Matrix.ext fun t j => ?_
      show (lstmStates (lam • halfZ c) 0 0 (p.val 0) K v t.succ).2 j
        = lstmM (gateSig c lam v) t j
      rw [hp0]
      have h1 := lstmStates_eq c lam K v j
      fin_cases t
      · exact h1.1.2
      · exact h1.2
    fderiv_eq := fun lam _ v v' K' w' =>
      fderiv_lstm_eq p ((lam • halfZ c, 0, 0, 0), K, v) (lam • w', K', v')
        fun t j => hasDerivAt_lstm_out hp c lam K K' v v' w' t j
    onto := fun M => by
      obtain ⟨s₀, s₁, h₀, h₁⟩ := exists_lstmNum M
      exact ⟨mkNum s₀ s₁, Set.mem_univ _, lstmM_mkNum h₀ fun j => h₁ j _⟩
    closed := ⟨0, Set.mem_univ _, lstm_closed p (halfZ c) K⟩
    push := (lstm_push p K hdet').mono fun M hM => by
      obtain ⟨ς, h1, h2⟩ := hM
      exact ⟨ς, Set.mem_univ _, h1, h2⟩
    undo := undo
    still := ⊥
    finrank_still := (finrank_bot ℝ _).le
    rigid := fun χ hχ Z w' O hO hne h => by
      obtain ⟨hZ, hw⟩ := lstm_rigid p hy hP hrow hK hχ Z w' hO hne fun h' ς ς' e he =>
        h h' ς (Set.mem_univ _) ς' (Set.mem_univ _) e he
      refine ⟨hZ, (Submodule.mem_bot ℝ).2 ?_, fun v ς _ => ?_⟩
      · rw [hw]
        exact hcancel Z
      · rw [hw]
        exact hstill Z v ς }⟩

end LSTM
