import LSTM.Cells.Form
import LinearHybrid.Layers.GatedStep
import LinearHybrid.Layers.GoodWeights

/-!
# GRU cells

Paper, Appendices B.1 to B.3, for the cells of equation (4). A GRU layer writes its outputs `m_t`
directly and reads them back, so its number of cells is `d` and the matrix `P` behind the cells is
the identity.

* `gru_symmetric`: the changes of basis before the layer.
* `exists_gru_form`: with the weights of Appendix B.2, "in a GRU layer `R_u = R_q = 0` and a matrix
  `R_z` without zero rows", the numbers `u_t, q_t, z_t` become independent, and Lemma 7 holds. "In a
  GRU layer `z_2` is such a function with coefficients that are analytic in `q_2` and `m_1`."
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {d n : Type} [Fintype d] [Fintype n]

/-! ### Derivatives of the hyperbolic tangent and of products -/

/-- The derivative of `tanh` is `1 - tanh²`. -/
private theorem hasDerivAt_tanh_gru (x : ℝ) :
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
private theorem tanh_half_gru (x : ℝ) : Real.tanh (x / 2) = 2 * Real.sigmoid x - 1 := by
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
private theorem analyticAt_tanh_gru {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => Real.tanh (f x)) x₀ := by
  have h1 : (fun x => Real.tanh (f x)) = fun x => 2 * Real.sigmoid (2 * f x) - 1 :=
    funext fun x => by rw [← tanh_half_gru, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h1]
  exact (analyticAt_const.fun_mul (analyticAt_sigmoid' (analyticAt_const.fun_mul hf))).fun_sub
    analyticAt_const

/-- The derivative of the product of a row and a matrix that move along curves. -/
private theorem hasDerivAt_vecMul_gru {k J : Type} [Fintype k] {r : ℝ → k → ℝ}
    {R : ℝ → Matrix k J ℝ} {r' : k → ℝ} {R' : Matrix k J ℝ} {s : ℝ} {j : J}
    (hr : ∀ l, HasDerivAt (fun x => r x l) (r' l) s)
    (hR : ∀ l, HasDerivAt (fun x => R x l j) (R' l j) s) :
    HasDerivAt (fun x => (r x ᵥ* R x) j) ((r' ᵥ* R s) j + (r s ᵥ* R') j) s := by
  simp only [vecMul, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hr l).mul (hR l)

/-! ### The symmetries -/

/-- The output of a GRU cell after a token, from its gate `u`, its new content `z` and the output
`m` before the token. -/
private def nextM (u z m : ℝ) : ℝ := (1 - u) * m + u * z

/-- The motion of the output of a GRU cell after a token, when the arguments of `u` and `z` move by
`a` and `b`, and the output before the token by `m'`. -/
private def moveN (u z m a b m' : ℝ) : ℝ :=
  u * (1 - u) * a * (z - m) + (1 - u) * m' + u * ((1 - z ^ 2) * b)

/-- The derivative of the arguments of the gates, when the weights, the input and the row that is
read back move along curves. -/
private theorem hasDerivAt_arg_gru {J : Type} {W : ℝ → Matrix d J ℝ} {W' : Matrix d J ℝ}
    {R : ℝ → Matrix n J ℝ} {R' : Matrix n J ℝ} {b : ℝ → J → ℝ} {b' : J → ℝ} {v : ℝ → d → ℝ}
    {v' : d → ℝ} {r : ℝ → n → ℝ} {r' : n → ℝ} {s : ℝ}
    (hW : ∀ l i, HasDerivAt (fun x => W x l i) (W' l i) s)
    (hR : ∀ l i, HasDerivAt (fun x => R x l i) (R' l i) s)
    (hb : ∀ i, HasDerivAt (fun x => b x i) (b' i) s)
    (hv : ∀ l, HasDerivAt (fun x => v x l) (v' l) s)
    (hr : ∀ l, HasDerivAt (fun x => r x l) (r' l) s) (i : J) :
    HasDerivAt (fun x => arg (W x) (R x) (b x) (v x) (r x) i)
      ((v' ᵥ* W s) i + (v s ᵥ* W') i + ((r' ᵥ* R s) i + (r s ᵥ* R') i) + b' i) s :=
  ((hasDerivAt_vecMul_gru hv fun l => hW l i).add
    (hasDerivAt_vecMul_gru hr fun l => hR l i)).add (hb i)

/-- The derivative of one token of a GRU cell, from the derivatives of the arguments of `u` and `z`
and of the output before the token. -/
private theorem hasDerivAt_nextM {e f m : ℝ → ℝ} {a b m' s : ℝ} (he : HasDerivAt e a s)
    (hf : HasDerivAt f b s) (hm : HasDerivAt m m' s) :
    HasDerivAt (fun x => (1 - Real.sigmoid (e x)) * m x + Real.sigmoid (e x) * Real.tanh (f x))
      (moveN (Real.sigmoid (e s)) (Real.tanh (f s)) (m s) a b m') s := by
  have h1 := (Real.hasDerivAt_sigmoid _).comp s he
  have h2 := (hasDerivAt_tanh_gru _).comp s hf
  refine (((h1.const_sub 1).mul hm).add (h1.mul h2)).congr_deriv ?_
  simp only [moveN, Function.comp_apply]
  ring

/-- The outputs of GRU cells are analytic in the weights and the inputs. -/
private theorem analyticAt_gruStates {T : ℕ}
    (x : (Matrix d (GruGate × n) ℝ × Matrix n (GruGate × n) ℝ × (GruGate × n → ℝ)) ×
      Matrix n n ℝ × Matrix (Fin T) d ℝ) (t : Fin (T + 1)) :
    ∀ j, AnalyticAt ℝ (fun q : (Matrix d (GruGate × n) ℝ × Matrix n (GruGate × n) ℝ ×
        (GruGate × n → ℝ)) × Matrix n n ℝ × Matrix (Fin T) d ℝ =>
        gruStates q.1.1 q.1.2.1 q.1.2.2 q.2.2 t j) x := by
  induction t using Fin.induction with
  | zero => exact fun j => analyticAt_const
  | succ t hm =>
    -- the weights and the inputs
    have hW := (analyticAt_fst (𝕜 := ℝ) (p := x.1)).comp_of_eq analyticAt_fst rfl
    have h2 := (analyticAt_snd (𝕜 := ℝ) (p := x.1)).comp_of_eq analyticAt_fst rfl
    have hR := (analyticAt_fst (𝕜 := ℝ) (p := x.1.2)).comp_of_eq h2 rfl
    have hb := (analyticAt_snd (𝕜 := ℝ) (p := x.1.2)).comp_of_eq h2 rfl
    have hv := (analyticAt_snd (𝕜 := ℝ) (p := x.2)).comp_of_eq analyticAt_snd rfl
    -- the arguments of the gates for any analytic row that is read back
    have he : ∀ r : (Matrix d (GruGate × n) ℝ × Matrix n (GruGate × n) ℝ × (GruGate × n → ℝ)) ×
        Matrix n n ℝ × Matrix (Fin T) d ℝ → n → ℝ, (∀ l, AnalyticAt ℝ (fun q => r q l) x) →
        ∀ i, AnalyticAt ℝ (fun q => arg q.1.1 q.1.2.1 q.1.2.2 (q.2.2 t) (r q) i) x := by
      intro r hr i
      refine AnalyticAt.fun_add (AnalyticAt.fun_add ?_ ?_) (analyticAt_pi_iff.1 hb i)
      · exact Finset.analyticAt_fun_sum _ fun l _ =>
          (analyticAt_entry hv t l).fun_mul (analyticAt_entry hW l i)
      · exact Finset.analyticAt_fun_sum _ fun l _ => (hr l).fun_mul (analyticAt_entry hR l i)
    have h3 := fun g j => analyticAt_sigmoid' (he _ hm (g, j))
    have h4 := he _ fun l => (h3 .q l).fun_mul (hm l)
    intro j
    exact ((analyticAt_const.fun_sub (h3 .u j)).fun_mul (hm j)).fun_add
      ((h3 .u j).fun_mul (analyticAt_tanh_gru (h4 (.z, j))))

/-- GRU cells are analytic in the weights and the inputs. -/
private theorem analyticOnNhd_gru (T : ℕ) :
    AnalyticOnNhd ℝ (fun q : (gru : Cells d n n).Wt × Matrix n n ℝ × Matrix (Fin T) d ℝ =>
      (gru : Cells d n n).out T q.1 q.2.1 q.2.2) Set.univ := fun x _ =>
  analyticAt_matrix fun t j => analyticAt_gruStates x t.succ j

/-- The derivative of the output of GRU cells along a direction, from the derivatives of its entries
along a line. -/
private theorem fderiv_gru_eq {T : ℕ}
    (x x' : (gru : Cells d n n).Wt × Matrix n n ℝ × Matrix (Fin T) d ℝ)
    {M : Matrix (Fin T) n ℝ}
    (h : ∀ t j, HasDerivAt (fun s : ℝ => (gru : Cells d n n).out T (x.1 + s • x'.1)
      (x.2.1 + s • x'.2.1) (x.2.2 + s • x'.2.2) t j) (M t j) 0) :
    fderiv ℝ (fun q : (gru : Cells d n n).Wt × Matrix n n ℝ × Matrix (Fin T) d ℝ =>
      (gru : Cells d n n).out T q.1 q.2.1 q.2.2) x x' = M := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • x') x' 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x
    rw [one_smul] at h0
    exact h0
  have h2 := (analyticOnNhd_gru T x (Set.mem_univ x)).differentiableAt.hasFDerivAt
  have h3 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h4 : HasDerivAt (fun s : ℝ => (gru : Cells d n n).out T (x.1 + s • x'.1)
      (x.2.1 + s • x'.2.1) (x.2.2 + s • x'.2.2)) M 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => h t j
  exact h3.unique h4

/-- The derivative of a coordinate along a line. -/
private theorem hasDerivAt_line_gru (x x' : ℝ) : HasDerivAt (fun s : ℝ => x + s * x') x' 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x

/-- **The symmetries of GRU cells,** Appendix B.1: with `Ẇ_g = -Z W_g` the arguments of the gates do
not move. -/
theorem gru_symmetric : (gru : Cells d n n).Symmetric 0 := by
  refine ⟨analyticOnNhd_gru, fun T T' hT w K v => ?_, ⟨⊥, Nat.zero_le _, ?_⟩, fun w => ?_⟩
  · -- the outputs after `t` tokens depend only on these tokens
    have h1 : ∀ t : Fin (T' + 1), gruStates w.1 w.2.1 w.2.2 v (Fin.castLE (Nat.succ_le_succ hT) t)
        = gruStates w.1 w.2.1 w.2.2 (v.submatrix (Fin.castLE hT) id) t := by
      intro t
      induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        have h2 : gruStates w.1 w.2.1 w.2.2 v (Fin.castLE hT t).succ
            = gruStep w.1 w.2.1 w.2.2 (v (Fin.castLE hT t))
              (gruStates w.1 w.2.1 w.2.2 v (Fin.castLE hT t).castSucc) := rfl
        have h3 : (Fin.castLE hT t).castSucc = Fin.castLE (Nat.succ_le_succ hT) t.castSucc := rfl
        rw [h3, ih] at h2
        exact h2
    exact Matrix.ext fun t j => congrFun (h1 t.succ) j
  · intro η hη w T K v
    rw [(Submodule.mem_bot ℝ).1 hη, add_zero]
  · obtain ⟨W, R, b⟩ := w
    let τ : (Matrix d d ℝ × Matrix n n ℝ) →ₗ[ℝ]
        (Matrix d (GruGate × n) ℝ × Matrix n (GruGate × n) ℝ × (GruGate × n → ℝ)) :=
      { toFun := fun x => (-(x.1 * W), 0, 0)
        map_add' := fun x y => by
          simp only [Prod.fst_add, Matrix.add_mul, neg_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun a x => by
          simp only [Prod.smul_fst, Matrix.smul_mul, Prod.smul_mk, smul_neg, smul_zero,
            RingHom.id_apply] }
    refine ⟨τ, fun Z Y T K v => ?_⟩
    refine fderiv_gru_eq ((W, R, b), K, v) (τ (Z, Y), K * Y, v * Z) fun t j => ?_
    -- the outputs stand still after every token
    have key : ∀ t : Fin (T + 1), ∀ j, HasDerivAt (fun s : ℝ => gruStates (W + s • -(Z * W))
        (R + s • (0 : Matrix n (GruGate × n) ℝ)) (b + s • (0 : GruGate × n → ℝ))
        (v + s • (v * Z)) t j) 0 0 := by
      intro t
      induction t using Fin.induction with
      | zero => exact fun j => hasDerivAt_const _ _
      | succ t hm =>
        -- the arguments of the gates stand still, if the row that is read back does
        have he : ∀ r : ℝ → n → ℝ, (∀ l, HasDerivAt (fun s => r s l) 0 0) → ∀ i,
            HasDerivAt (fun s : ℝ => arg (W + s • -(Z * W))
              (R + s • (0 : Matrix n (GruGate × n) ℝ)) (b + s • (0 : GruGate × n → ℝ))
              ((v + s • (v * Z)) t) (r s) i) 0 0 := by
          intro r hr i
          have e1 := hasDerivAt_arg_gru (s := 0) (r' := 0) (v' := (v * Z) t)
            (W := fun s => W + s • -(Z * W)) (W' := -(Z * W))
            (R := fun s => R + s • (0 : Matrix n (GruGate × n) ℝ)) (R' := 0)
            (b := fun s => b + s • (0 : GruGate × n → ℝ)) (b' := 0)
            (v := fun s => (v + s • (v * Z)) t)
            (fun l i => hasDerivAt_line_gru _ _) (fun l i => hasDerivAt_line_gru _ _)
            (fun i => hasDerivAt_line_gru _ _) (fun l => hasDerivAt_line_gru _ _) hr i
          refine e1.congr_deriv ?_
          have e4 : (v * Z) t = v t ᵥ* Z := rfl
          simp only [zero_smul, add_zero, zero_vecMul, Pi.zero_apply, vecMul_neg, Pi.neg_apply, e4,
            vecMul_vecMul, vecMul_zero]
          ring
        intro j
        have h1 := he _ hm
        have h2 := he _ fun l => (((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (h1 (.q, l))).mul
          (hm l)).congr_deriv (by ring)
        refine (hasDerivAt_nextM (h1 (.u, j)) (h2 (.z, j)) (hm j)).congr_deriv ?_
        rw [moveN]
        ring
    exact key t.succ j


/-! ### The numbers of GRU cells for two tokens -/

/-- `tanh` of a sum. -/
private theorem tanh_add_gru (x y : ℝ) :
    Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  have hx := (Real.cosh_pos x).ne'
  have hy := (Real.cosh_pos y).ne'
  have h1 := (Real.cosh_pos (x + y)).ne'
  rw [Real.cosh_add] at h1
  have h2 : 1 + Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y) ≠ 0 := by
    have h3 : 1 + Real.sinh x / Real.cosh x * (Real.sinh y / Real.cosh y)
        = (Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y)
          / (Real.cosh x * Real.cosh y) := by
      field_simp
    rw [h3]
    exact div_ne_zero h1 (mul_ne_zero hx hy)
  simp only [Real.tanh_eq_sinh_div_cosh]
  rw [Real.sinh_add, Real.cosh_add, div_eq_div_iff h1 h2]
  field_simp

/-- The part of the new content of the second token that comes from the first token, as a function
of the numbers `q_2`, `u_1` and `z_1`. -/
private noncomputable def recR (ς : Fin 2 × (GruGate × d) → ℝ) : ℝ :=
  Real.tanh (∑ l, ς (1, (.q, l)) * (ς (0, (.u, l)) * ς (0, (.z, l))))

/-- The new contents `z_1` of the first token in the place of their numbers. -/
private def firstZ (ς : Fin 2 × (GruGate × d) → ℝ) : Fin 2 × (GruGate × d) → ℝ :=
  fun i => if i.2.1 = .z then 2 * ς i - 1 else ς i

/-- **The numbers of the cells** from the sigmoids of the arguments: the gates `u` and `q`, and the
new contents `z_1` and `z_2`. The content `z_2` is `(s + r) / (1 + s r)`. -/
private noncomputable def gruMix (ς : Fin 2 × (GruGate × d) → ℝ) : Fin 2 × (GruGate × d) → ℝ :=
  fun i => if i.2.1 = .z ∧ i.1 = 1 then
    (firstZ ς i + recR (firstZ ς)) / (1 + firstZ ς i * recR (firstZ ς)) else firstZ ς i

/-- The inverse of `gruMix`. -/
private noncomputable def gruUnmix (η : Fin 2 × (GruGate × d) → ℝ) :
    Fin 2 × (GruGate × d) → ℝ :=
  fun i => if i.2.1 = .z then
    ((if i.1 = 1 then (η i - recR η) / (1 - η i * recR η) else η i) + 1) / 2 else η i

/-- The part from the first token does not see the content `z_2`. -/
private theorem recR_gruMix (ς : Fin 2 × (GruGate × d) → ℝ) :
    recR (gruMix ς) = recR (firstZ ς) := by
  have h1 : ∀ l : d, gruMix ς (1, (.q, l)) = firstZ ς (1, (.q, l)) := fun l =>
    ite_eq_right (by simp)
  have h2 : ∀ (g : GruGate) (l : d), gruMix ς (0, (g, l)) = firstZ ς (0, (g, l)) := fun g l =>
    ite_eq_right (by simp)
  simp only [recR, h1, h2]

/-- The part from the first token at the numbers that `gruUnmix` gives. -/
private theorem recR_firstZ_gruUnmix (η : Fin 2 × (GruGate × d) → ℝ) :
    recR (firstZ (gruUnmix η)) = recR η := by
  have h1 : ∀ l : d, firstZ (gruUnmix η) (1, (.q, l)) = η (1, (.q, l)) := fun l => by
    simp [firstZ, gruUnmix]
  have h2 : ∀ l : d, firstZ (gruUnmix η) (0, (.u, l)) = η (0, (.u, l)) := fun l => by
    simp [firstZ, gruUnmix]
  have h3 : ∀ l : d, firstZ (gruUnmix η) (0, (.z, l)) = η (0, (.z, l)) := fun l => by
    simp only [firstZ, gruUnmix, ite_true, Fin.isValue, zero_ne_one, ite_false]
    ring
  simp only [recR, h1, h2, h3]

/-- `tanh` lies between `-1` and `1`. -/
private theorem recR_bounds (ς : Fin 2 × (GruGate × d) → ℝ) : -1 < recR ς ∧ recR ς < 1 :=
  ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- `gruUnmix` undoes `gruMix` where no denominator vanishes. -/
private theorem gruUnmix_gruMix {ς : Fin 2 × (GruGate × d) → ℝ}
    (h : ∀ i, 1 + firstZ ς i * recR (firstZ ς) ≠ 0) : gruUnmix (gruMix ς) = ς := by
  funext i
  have h0 := h i
  have hr := recR_bounds (firstZ ς)
  have hr2 : 1 - recR (firstZ ς) ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.2 hr.1) (sub_pos.2 hr.2)]
  simp only [gruUnmix, recR_gruMix]
  by_cases hz : i.2.1 = .z
  · have h1 : firstZ ς i = 2 * ς i - 1 := ite_eq_left hz
    by_cases ht : i.1 = 1
    · have h2 : gruMix ς i = (firstZ ς i + recR (firstZ ς)) / (1 + firstZ ς i * recR (firstZ ς)) :=
        ite_eq_left ⟨hz, ht⟩
      rw [ite_eq_left hz, ite_eq_left ht, h2]
      generalize recR (firstZ ς) = r at *
      generalize firstZ ς i = s at *
      have h3 : 1 - (s + r) / (1 + s * r) * r = (1 - r ^ 2) / (1 + s * r) := by
        field_simp
        ring
      have h4 : (s + r) / (1 + s * r) - r = s * (1 - r ^ 2) / (1 + s * r) := by
        field_simp
        ring
      rw [h3, h4, div_div_div_cancel_right₀ h0, mul_div_cancel_right₀ _ hr2, h1]
      ring
    · have h2 : gruMix ς i = firstZ ς i := ite_eq_right fun h => ht h.2
      rw [ite_eq_left hz, ite_eq_right ht, h2, h1]
      ring
  · have h2 : gruMix ς i = firstZ ς i := ite_eq_right fun h => hz h.1
    rw [ite_eq_right hz, h2]
    exact ite_eq_right hz

/-- `gruMix` undoes `gruUnmix` where no denominator vanishes. -/
private theorem gruMix_gruUnmix {η : Fin 2 × (GruGate × d) → ℝ}
    (h : ∀ i, 1 - η i * recR η ≠ 0) : gruMix (gruUnmix η) = η := by
  funext i
  have h0 := h i
  have hr := recR_bounds η
  have hr2 : 1 - recR η ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.2 hr.1) (sub_pos.2 hr.2)]
  simp only [gruMix, recR_firstZ_gruUnmix]
  by_cases hz : i.2.1 = .z
  · have h1 : firstZ (gruUnmix η) i
        = if i.1 = 1 then (η i - recR η) / (1 - η i * recR η) else η i := by
      rw [firstZ, ite_eq_left hz, gruUnmix, ite_eq_left hz]
      ring
    by_cases ht : i.1 = 1
    · rw [ite_eq_left ⟨hz, ht⟩, h1, ite_eq_left ht]
      generalize recR η = r at *
      generalize η i = z at *
      have h3 : 1 + (z - r) / (1 - z * r) * r = (1 - r ^ 2) / (1 - z * r) := by
        field_simp
        ring
      have h4 : (z - r) / (1 - z * r) + r = z * (1 - r ^ 2) / (1 - z * r) := by
        field_simp
        ring
      rw [h3, h4, div_div_div_cancel_right₀ h0, mul_div_cancel_right₀ _ hr2]
    · rw [ite_eq_right fun h => ht h.2, h1, ite_eq_right ht]
  · rw [ite_eq_right fun h => hz h.1, firstZ, ite_eq_right hz, gruUnmix, ite_eq_right hz]

section Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}

/-- The part from the first token is analytic in the numbers. -/
private theorem analyticAt_recR {ς : X → Fin 2 × (GruGate × d) → ℝ}
    (hς : ∀ i, AnalyticAt ℝ (fun x => ς x i) x₀) : AnalyticAt ℝ (fun x => recR (ς x)) x₀ :=
  analyticAt_tanh_gru (Finset.analyticAt_fun_sum _ fun _ _ =>
    (hς _).fun_mul ((hς _).fun_mul (hς _)))

end Analytic

/-- A local chart followed by a map with an analytic inverse is a local chart. -/
private theorem localChart_comp_gru {ι Y Y' : Type*} [Fintype ι] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {S : (ι → ℝ) → Y}
    (hS : LocalChart S) {B : Y → Y'} {B' : Y' → Y} (hB : AnalyticAt ℝ B (S 0))
    (hB' : AnalyticAt ℝ B' (B (S 0))) (h1 : ∀ᶠ y in 𝓝 (S 0), B' (B y) = y)
    (h2 : ∀ᶠ y in 𝓝 (B (S 0)), B (B' y) = y) : LocalChart fun ζ => B (S ζ) := by
  obtain ⟨S', hS', h3, h4⟩ := hS.exists_inverse
  have h0 : B' (B (S 0)) = S 0 := h1.self_of_nhds
  refine ⟨hB.comp hS.analyticAt, fun y => S' (B' y), hS'.comp_of_eq hB' h0, ?_, ?_⟩
  · filter_upwards [hS.analyticAt.continuousAt.eventually h1, h3] with ζ h5 h6
    rw [h5, h6]
  · have h5 : Tendsto B' (𝓝 (B (S 0))) (𝓝 (S 0)) := by
      have h6 := hB'.continuousAt.tendsto
      rwa [h0] at h6
    filter_upwards [h5.eventually h4, h2] with y h6 h7
    rw [h6, h7]

/-- The numbers of the cells as functions of `e^{-λ v_t c_j}`. -/
private noncomputable def gruChart (ζ : Fin 2 × (GruGate × d) → ℝ) :
    Fin 2 × (GruGate × d) → ℝ :=
  gruMix fun i => (1 + ζ i)⁻¹

/-- The numbers of the cells form a local chart. -/
private theorem localChart_gruChart : LocalChart (gruChart (d := d)) := by
  have hS := localChart_gates (ι := Fin 2 × (GruGate × d))
  have h0 : (fun i : Fin 2 × (GruGate × d) => (1 + (0 : Fin 2 × (GruGate × d) → ℝ) i)⁻¹)
      = fun _ => 1 := by
    funext i
    simp
  -- at `ζ = 0` all numbers are `1`
  have h1 : firstZ (fun _ : Fin 2 × (GruGate × d) => (1 : ℝ)) = fun _ => 1 := by
    funext i
    rw [firstZ]
    split_ifs <;> norm_num
  have hr := recR_bounds (fun _ : Fin 2 × (GruGate × d) => (1 : ℝ))
  have h2 : gruMix (fun _ : Fin 2 × (GruGate × d) => (1 : ℝ)) = fun _ => 1 := by
    funext i
    rw [gruMix, h1]
    split_ifs
    · rw [one_mul]
      exact div_self (by linarith)
    · rfl
  have hp : ∀ (y : Fin 2 × (GruGate × d) → ℝ) (i : Fin 2 × (GruGate × d)),
      AnalyticAt ℝ (fun x : Fin 2 × (GruGate × d) → ℝ => x i) y := fun y i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × (GruGate × d) => ℝ) i).analyticAt _
  have hf : ∀ (y : Fin 2 × (GruGate × d) → ℝ) (i : Fin 2 × (GruGate × d)),
      AnalyticAt ℝ (fun x : Fin 2 × (GruGate × d) → ℝ => firstZ x i) y := fun y i => by
    by_cases hz : i.2.1 = .z
    · simp only [firstZ, ite_eq_left hz]
      exact (analyticAt_const.fun_mul (hp y i)).fun_sub analyticAt_const
    · simp only [firstZ, ite_eq_right hz]
      exact hp y i
  have hd1 : ∀ i : Fin 2 × (GruGate × d), AnalyticAt ℝ (fun x : Fin 2 × (GruGate × d) → ℝ =>
      1 + firstZ x i * recR (firstZ x)) fun _ => 1 := fun i =>
    analyticAt_const.fun_add ((hf _ i).fun_mul (analyticAt_recR (hf _)))
  have hd2 : ∀ i : Fin 2 × (GruGate × d), AnalyticAt ℝ (fun x : Fin 2 × (GruGate × d) → ℝ =>
      1 - x i * recR x) fun _ => 1 := fun i =>
    analyticAt_const.fun_sub ((hp _ i).fun_mul (analyticAt_recR (hp _)))
  have hn1 : ∀ i : Fin 2 × (GruGate × d), 1 + firstZ (fun _ => (1 : ℝ)) i
      * recR (firstZ fun _ : Fin 2 × (GruGate × d) => (1 : ℝ)) ≠ 0 := fun i => by
    rw [h1, one_mul]
    linarith
  have hn2 : 1 - 1 * recR (fun _ : Fin 2 × (GruGate × d) => (1 : ℝ)) ≠ 0 := by
    rw [one_mul]
    linarith
  refine localChart_comp_gru (B := gruMix) (B' := gruUnmix) hS ?_ ?_ ?_ ?_
  · rw [h0]
    refine analyticAt_pi_iff.2 fun i => ?_
    by_cases hz : i.2.1 = .z ∧ i.1 = 1
    · simp only [gruMix, ite_eq_left hz]
      exact ((hf _ i).fun_add (analyticAt_recR (hf _))).fun_div (hd1 i) (hn1 i)
    · simp only [gruMix, ite_eq_right hz]
      exact hf _ i
  · rw [h0, h2]
    refine analyticAt_pi_iff.2 fun i => ?_
    by_cases hz : i.2.1 = .z
    · by_cases ht : i.1 = 1
      · simp only [gruUnmix, ite_eq_left hz, ite_eq_left ht]
        exact ((((hp _ i).fun_sub (analyticAt_recR (hp _))).fun_div (hd2 i) hn2).fun_add
          analyticAt_const).div_const
      · simp only [gruUnmix, ite_eq_left hz, ite_eq_right ht]
        exact ((hp _ i).fun_add analyticAt_const).div_const
    · simp only [gruUnmix, ite_eq_right hz]
      exact hp _ i
  · rw [h0]
    exact (eventually_all.2 fun i => (hd1 i).continuousAt.eventually_ne (hn1 i)).mono
      fun y hy => gruUnmix_gruMix hy
  · rw [h0, h2]
    exact (eventually_all.2 fun i => (hd2 i).continuousAt.eventually_ne hn2).mono
      fun y hy => gruMix_gruUnmix hy

/-! ### The outputs of the cells and their motion as functions of the numbers -/

/-- The outputs of the first token. -/
private def gruM₁ (ς : Fin 2 × (GruGate × d) → ℝ) : d → ℝ :=
  fun j => nextM (ς (0, (.u, j))) (ς (0, (.z, j))) 0

/-- The outputs of the cells as functions of the numbers. -/
private def gruM (ς : Fin 2 × (GruGate × d) → ℝ) : Matrix (Fin 2) d ℝ :=
  Matrix.of fun t j => if t = 0 then gruM₁ ς j
    else nextM (ς (1, (.u, j))) (ς (1, (.z, j))) (gruM₁ ς j)

/-- The motion of the arguments of the gates without what is read back, when the inputs `v` move by
`x.1` and the weights along `x.2`. -/
private def gruA (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)))
    (t : Fin 2) (i : GruGate × d) : ℝ :=
  (x.1 * c + v * x.2.1) t i + x.2.2.2 i

/-- The motion of the outputs of the first token. -/
private def gruV₁ (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (ς : Fin 2 × (GruGate × d) → ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ))) (j : d) : ℝ :=
  moveN (ς (0, (.u, j))) (ς (0, (.z, j))) 0 (gruA c v x 0 (.u, j)) (gruA c v x 0 (.z, j)) 0

/-- The motion of the arguments of the gates `u` and `q` at the second token. -/
private def gruB (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (ς : Fin 2 × (GruGate × d) → ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)))
    (i : GruGate × d) : ℝ :=
  gruA c v x 1 i + (gruM₁ ς ᵥ* x.2.2.1) i

/-- The motion of the products `q_2 ⊙ m_1`. -/
private def gruQ (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (ς : Fin 2 × (GruGate × d) → ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ))) (l : d) : ℝ :=
  ς (1, (.q, l)) * (1 - ς (1, (.q, l))) * gruB c v ς x (.q, l) * gruM₁ ς l
    + ς (1, (.q, l)) * gruV₁ c v ς x l

/-- The motion of the argument of the new content at the second token. -/
private def gruC (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (ς : Fin 2 × (GruGate × d) → ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ))) (j : d) : ℝ :=
  gruA c v x 1 (.z, j) + ((fun l => ς (1, (.q, l)) * gruM₁ ς l) ᵥ* x.2.2.1) (.z, j)
    + ∑ l, gruQ c v ς x l

/-- The motion of the outputs of the second token. -/
private def gruV₂ (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (ς : Fin 2 × (GruGate × d) → ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ))) (j : d) : ℝ :=
  moveN (ς (1, (.u, j))) (ς (1, (.z, j))) (gruM₁ ς j) (gruB c v ς x (.u, j)) (gruC c v ς x j)
    (gruV₁ c v ς x j)

/-- The motion of a cell is additive. -/
private theorem moveN_add (u z m a b m' a₂ b₂ m₂ : ℝ) :
    moveN u z m (a + a₂) (b + b₂) (m' + m₂) = moveN u z m a b m' + moveN u z m a₂ b₂ m₂ := by
  unfold moveN
  ring

/-- The motion of a cell is homogeneous. -/
private theorem moveN_smul (u z m a b m' x : ℝ) :
    moveN u z m (x * a) (x * b) (x * m') = x * moveN u z m a b m' := by
  unfold moveN
  ring

/-- **The motion of the outputs of the cells** as a function of the numbers. -/
private def gruMove (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (ς : Fin 2 × (GruGate × d) → ℝ) : (Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)))
      →ₗ[ℝ] Matrix (Fin 2) d ℝ where
  toFun x := Matrix.of fun t j => if t = 0 then gruV₁ c v ς x j else gruV₂ c v ς x j
  map_add' x y := by
    have hA : ∀ t i, gruA c v (x + y) t i = gruA c v x t i + gruA c v y t i := fun t i => by
      simp only [gruA, Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.add_apply, Pi.add_apply]
      ring
    have h1 : ∀ j, gruV₁ c v ς (x + y) j = gruV₁ c v ς x j + gruV₁ c v ς y j := fun j => by
      rw [gruV₁, hA, hA, ← add_zero (0 : ℝ), moveN_add, add_zero]
      rfl
    have hB : ∀ i, gruB c v ς (x + y) i = gruB c v ς x i + gruB c v ς y i := fun i => by
      simp only [gruB, hA, Prod.snd_add, Prod.fst_add, vecMul_add, Pi.add_apply]
      ring
    have hQ : ∀ l, gruQ c v ς (x + y) l = gruQ c v ς x l + gruQ c v ς y l := fun l => by
      simp only [gruQ, hB, h1]
      ring
    have hC : ∀ j, gruC c v ς (x + y) j = gruC c v ς x j + gruC c v ς y j := fun j => by
      simp only [gruC, hA, hQ, Prod.snd_add, Prod.fst_add, vecMul_add, Pi.add_apply,
        Finset.sum_add_distrib]
      ring
    refine Matrix.ext fun t j => ?_
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs
    · exact h1 j
    · rw [gruV₂, hB, hC, h1, moveN_add]
      rfl
  map_smul' a x := by
    have hA : ∀ t i, gruA c v (a • x) t i = a * gruA c v x t i := fun t i => by
      simp only [gruA, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h1 : ∀ j, gruV₁ c v ς (a • x) j = a * gruV₁ c v ς x j := fun j => by
      rw [gruV₁, hA, hA, ← mul_zero a, moveN_smul, mul_zero]
      rfl
    have hB : ∀ i, gruB c v ς (a • x) i = a * gruB c v ς x i := fun i => by
      simp only [gruB, hA, Prod.smul_snd, Prod.smul_fst, vecMul_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hQ : ∀ l, gruQ c v ς (a • x) l = a * gruQ c v ς x l := fun l => by
      simp only [gruQ, hB, h1]
      ring
    have hC : ∀ j, gruC c v ς (a • x) j = a * gruC c v ς x j := fun j => by
      simp only [gruC, hA, hQ, Prod.smul_snd, Prod.smul_fst, vecMul_smul, Pi.smul_apply,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    refine Matrix.ext fun t j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · exact h1 j
    · rw [gruV₂, hB, hC, h1, moveN_smul]
      rfl

/-- Every number except `z_2` is the value of `firstZ`. -/
private theorem gruMix_first (ς : Fin 2 × (GruGate × d) → ℝ) {i : Fin 2 × (GruGate × d)}
    (h : ¬(i.2.1 = .z ∧ i.1 = 1)) : gruMix ς i = firstZ ς i := ite_eq_right h

/-- The new content `z_2`. -/
private theorem gruMix_second (ς : Fin 2 × (GruGate × d) → ℝ) {i : Fin 2 × (GruGate × d)}
    (h : i.2.1 = .z ∧ i.1 = 1) : gruMix ς i
      = (firstZ ς i + recR (firstZ ς)) / (1 + firstZ ς i * recR (firstZ ς)) := ite_eq_left h

/-! ### The outputs of the cells at the weights of the paper -/

/-- The columns of the weights: those of the new content `z` are halved, because
`tanh (x / 2) = 2 σ(x) - 1`. -/
private noncomputable def halfZ_gru (c : Matrix d (GruGate × d) ℝ) : Matrix d (GruGate × d) ℝ :=
  Matrix.of fun l i => if i.1 = .z then c l i / 2 else c l i

/-- The recurrent weights: `R_u = R_q = 0`, and all entries of `R_z` are `1`. -/
private def recZ : Matrix d (GruGate × d) ℝ :=
  Matrix.of fun _ i => if i.1 = .z then 1 else 0

/-- The arguments of all gates but `z` at the halved columns. -/
private theorem vecMul_halfZ_gru {c : Matrix d (GruGate × d) ℝ} (v : d → ℝ) {g : GruGate}
    (hg : g ≠ .z) (j : d) : (v ᵥ* halfZ_gru c) (g, j) = (v ᵥ* c) (g, j) := by
  simp only [vecMul, dotProduct, halfZ_gru, Matrix.of_apply, ite_eq_right hg]

/-- The argument of `z` at the halved columns. -/
private theorem vecMul_halfZ_z_gru {c : Matrix d (GruGate × d) ℝ} (v : d → ℝ) (j : d) :
    (v ᵥ* halfZ_gru c) (.z, j) = (v ᵥ* c) (.z, j) / 2 := by
  simp only [vecMul, dotProduct, halfZ_gru, Matrix.of_apply, ite_true, Finset.sum_div,
    mul_div_assoc]

/-- The recurrent weights add nothing to the arguments of `u` and `q`. -/
private theorem vecMul_recZ (r : d → ℝ) {g : GruGate} (hg : g ≠ .z) (j : d) :
    (r ᵥ* recZ) (g, j) = 0 := by
  simp only [vecMul, dotProduct, recZ, Matrix.of_apply, ite_eq_right hg, mul_zero,
    Finset.sum_const_zero]

/-- The recurrent weights add the sum of the row to the argument of `z`. -/
private theorem vecMul_recZ_z (r : d → ℝ) (j : d) : (r ᵥ* recZ) (.z, j) = ∑ l, r l := by
  simp only [vecMul, dotProduct, recZ, Matrix.of_apply, ite_true, mul_one]

/-- The numbers that belong to the inputs `v` and the factor `lam`. -/
private noncomputable def gruSig (c : Matrix d (GruGate × d) ℝ) (lam : ℝ)
    (v : Matrix (Fin 2) d ℝ) : Fin 2 × (GruGate × d) → ℝ :=
  gruChart fun i => Real.exp (-(lam * (v * c) i.1 i.2))

/-- The numbers of the gates `u` and `q` are the sigmoids of their arguments. -/
private theorem sigmoid_gru (c : Matrix d (GruGate × d) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    (r : d → ℝ) (t : Fin 2) (j : d) {g : GruGate} (hg : g ≠ .z) :
    Real.sigmoid (arg (lam • halfZ_gru c) recZ 0 (v t) r (g, j)) = gruSig c lam v (t, (g, j)) := by
  have h1 : arg (lam • halfZ_gru c) recZ 0 (v t) r (g, j)
      = (v t ᵥ* (lam • halfZ_gru c)) (g, j) + (r ᵥ* recZ) (g, j) + 0 := rfl
  have h2 : gruSig c lam v (t, (g, j)) = (1 + Real.exp (-(lam * (v t ᵥ* c) (g, j))))⁻¹ := by
    refine Eq.trans (ite_eq_right fun h => hg h.1) ?_
    exact ite_eq_right hg
  rw [h1, h2, vecMul_recZ r hg, add_zero, add_zero, vecMul_smul, Pi.smul_apply,
    vecMul_halfZ_gru _ hg, Real.sigmoid_def]
  rfl

/-- The new content of the first token. -/
private theorem tanh_first_gru (c : Matrix d (GruGate × d) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    {r : d → ℝ} (hr : ∑ l, r l = 0) (j : d) :
    Real.tanh (arg (lam • halfZ_gru c) recZ 0 (v 0) r (.z, j)) = gruSig c lam v (0, (.z, j)) := by
  have h1 : arg (lam • halfZ_gru c) recZ 0 (v 0) r (.z, j)
      = (v 0 ᵥ* (lam • halfZ_gru c)) (.z, j) + (r ᵥ* recZ) (.z, j) + 0 := rfl
  have h2 : gruSig c lam v (0, (.z, j))
      = 2 * (1 + Real.exp (-(lam * (v 0 ᵥ* c) (.z, j))))⁻¹ - 1 := by
    have h3 : gruSig c lam v (0, (.z, j)) = firstZ (fun i =>
        (1 + Real.exp (-(lam * (v * c) i.1 i.2)))⁻¹) (0, (.z, j)) :=
      gruMix_first (fun i => (1 + Real.exp (-(lam * (v * c) i.1 i.2)))⁻¹) (i := (0, (.z, j)))
        (by simp)
    rw [h3]
    exact ite_eq_left rfl
  rw [h1, h2, vecMul_recZ_z, hr, add_zero, add_zero, vecMul_smul, Pi.smul_apply,
    vecMul_halfZ_z_gru, smul_eq_mul, ← mul_div_assoc, tanh_half_gru, Real.sigmoid_def]

/-- The new content of the second token. -/
private theorem tanh_second_gru (c : Matrix d (GruGate × d) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ)
    {r : d → ℝ} (hr : ∀ l, r l = gruSig c lam v (1, (.q, l)) * gruM₁ (gruSig c lam v) l) (j : d) :
    Real.tanh (arg (lam • halfZ_gru c) recZ 0 (v 1) r (.z, j)) = gruSig c lam v (1, (.z, j)) := by
  have h1 : arg (lam • halfZ_gru c) recZ 0 (v 1) r (.z, j)
      = (v 1 ᵥ* (lam • halfZ_gru c)) (.z, j) + (r ᵥ* recZ) (.z, j) + 0 := rfl
  have h2 : gruSig c lam v (1, (.z, j))
      = (2 * (1 + Real.exp (-(lam * (v 1 ᵥ* c) (.z, j))))⁻¹ - 1 + recR (gruSig c lam v))
        / (1 + (2 * (1 + Real.exp (-(lam * (v 1 ᵥ* c) (.z, j))))⁻¹ - 1)
          * recR (gruSig c lam v)) := by
    have h3 : recR (gruSig c lam v)
        = recR (firstZ fun i => (1 + Real.exp (-(lam * (v * c) i.1 i.2)))⁻¹) := recR_gruMix _
    rw [h3]
    exact gruMix_second _ (i := (1, (.z, j))) ⟨rfl, rfl⟩
  have h4 : recR (gruSig c lam v) = Real.tanh (∑ l, r l) := by
    refine congrArg Real.tanh (Finset.sum_congr rfl fun l _ => ?_)
    rw [hr, gruM₁, nextM, mul_zero, zero_add]
  rw [h1, h2, h4, vecMul_recZ_z, add_zero, vecMul_smul, Pi.smul_apply, vecMul_halfZ_z_gru,
    smul_eq_mul, ← mul_div_assoc, tanh_add_gru, tanh_half_gru, Real.sigmoid_def]

/-- The outputs of the cells after the first token, in terms of the numbers. -/
private theorem gruStates_first (c : Matrix d (GruGate × d) ℝ) (lam : ℝ) (v : Matrix (Fin 2) d ℝ) :
    gruStates (lam • halfZ_gru c) recZ 0 v (Fin.succ 0) = gruM₁ (gruSig c lam v) := by
  funext j
  show (1 - Real.sigmoid (arg (lam • halfZ_gru c) recZ 0 (v 0) 0 (.u, j))) * 0
    + Real.sigmoid (arg (lam • halfZ_gru c) recZ 0 (v 0) 0 (.u, j)) * Real.tanh
      (arg (lam • halfZ_gru c) recZ 0 (v 0) (fun k =>
        Real.sigmoid (arg (lam • halfZ_gru c) recZ 0 (v 0) 0 (.q, k)) * 0) (.z, j)) = _
  rw [sigmoid_gru c lam v 0 0 j (by decide), tanh_first_gru c lam v (by simp) j]
  rfl

/-- The outputs of the cells after the second token, in terms of the numbers. -/
private theorem gruStates_second (c : Matrix d (GruGate × d) ℝ) (lam : ℝ)
    (v : Matrix (Fin 2) d ℝ) (j : d) :
    gruStates (lam • halfZ_gru c) recZ 0 v (Fin.succ 1) j = gruM (gruSig c lam v) 1 j := by
  have h1 : gruStates (lam • halfZ_gru c) recZ 0 v (Fin.succ 1)
      = gruStep (lam • halfZ_gru c) recZ 0 (v 1)
        (gruStates (lam • halfZ_gru c) recZ 0 v (Fin.succ 0)) := rfl
  rw [h1, gruStates_first, gruStep]
  simp only
  rw [sigmoid_gru c lam v _ 1 j (by decide), tanh_second_gru c lam v (fun l => by
    rw [sigmoid_gru c lam v _ 1 l (by decide)]) j]
  rfl

/-- The derivatives of the outputs of the cells along a line, at the weights of the paper. -/
private theorem hasDerivAt_gru_out (c : Matrix d (GruGate × d) ℝ) (lam : ℝ)
    (v v' : Matrix (Fin 2) d ℝ)
    (w' : Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ))
    (t : Fin 2) (j : d) :
    HasDerivAt (fun s : ℝ => gruStates (lam • halfZ_gru c + s • lam • w'.1)
        (recZ + s • lam • w'.2.1) (0 + s • lam • w'.2.2) (v + s • v') t.succ j)
      (lam * gruMove (halfZ_gru c) v (gruSig c lam v) (v', w') t j) 0 := by
  -- the arguments of the gates, if the row that is read back moves along a curve
  have he : ∀ (t : Fin 2) (r : ℝ → d → ℝ) (r' : d → ℝ),
      (∀ l, HasDerivAt (fun s => r s l) (r' l) 0) → ∀ i,
      HasDerivAt (fun s : ℝ => arg (lam • halfZ_gru c + s • lam • w'.1) (recZ + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2) ((v + s • v') t) (r s) i)
        (lam * (gruA (halfZ_gru c) v (v', w') t i + (r 0 ᵥ* w'.2.1) i) + (r' ᵥ* recZ) i) 0 := by
    intro t r r' hr i
    have e1 := hasDerivAt_arg_gru (s := 0) (v' := v' t)
      (W := fun s => lam • halfZ_gru c + s • lam • w'.1) (W' := lam • w'.1)
      (R := fun s => recZ + s • lam • w'.2.1) (R' := lam • w'.2.1)
      (b := fun s => 0 + s • lam • w'.2.2) (b' := lam • w'.2.2)
      (v := fun s => (v + s • v') t)
      (fun l i => hasDerivAt_line_gru _ _) (fun l i => hasDerivAt_line_gru _ _)
      (fun i => hasDerivAt_line_gru _ _) (fun l => hasDerivAt_line_gru _ _) hr i
    refine e1.congr_deriv ?_
    have e4 : ∀ (a : Matrix (Fin 2) d ℝ) (b : Matrix d (GruGate × d) ℝ),
      (a * b) t i = (a t ᵥ* b) i := fun _ _ => rfl
    simp only [zero_smul, add_zero, vecMul_smul, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      e4, gruA]
    ring
  -- the arguments at the point itself
  have h0 : ∀ (t : Fin 2) (r : d → ℝ), arg (lam • halfZ_gru c + (0 : ℝ) • lam • w'.1)
      (recZ + (0 : ℝ) • lam • w'.2.1) (0 + (0 : ℝ) • lam • w'.2.2) ((v + (0 : ℝ) • v') t) r
        = arg (lam • halfZ_gru c) recZ 0 (v t) r := by
    intro t r
    simp only [zero_smul, add_zero]
  -- the first token
  have h1 : ∀ j, HasDerivAt (fun s : ℝ => gruStates (lam • halfZ_gru c + s • lam • w'.1)
      (recZ + s • lam • w'.2.1) (0 + s • lam • w'.2.2) (v + s • v') (Fin.succ 0) j)
      (lam * gruV₁ (halfZ_gru c) v (gruSig c lam v) (v', w') j) 0 := by
    intro j
    have e1 := he 0 (fun _ => 0) 0 fun _ => hasDerivAt_const _ _
    have e2 := he 0 (fun s k => Real.sigmoid (arg (lam • halfZ_gru c + s • lam • w'.1)
        (recZ + s • lam • w'.2.1) (0 + s • lam • w'.2.2) ((v + s • v') 0) 0 (.q, k))
          * (0 : d → ℝ) k) 0 fun k => by
      simp only [Pi.zero_apply, mul_zero]
      exact hasDerivAt_const _ _
    refine (hasDerivAt_nextM (e1 (.u, j)) (e2 (.z, j)) (hasDerivAt_const (0 : ℝ)
      (0 : ℝ))).congr_deriv ?_
    have e3 : (fun k => Real.sigmoid (arg (lam • halfZ_gru c) recZ 0 (v 0) 0 (.q, k))
        * (0 : d → ℝ) k) = 0 := funext fun k => mul_zero _
    simp only [h0]
    rw [e3]
    rw [sigmoid_gru c lam v 0 0 j (by decide), tanh_first_gru c lam v (by simp) j]
    simp only [zero_vecMul, Pi.zero_apply, add_zero]
    rw [gruV₁, ← moveN_smul, mul_zero]
  fin_cases t
  · exact h1 j
  · -- the second token
    have e0 : gruStates (lam • halfZ_gru c + (0 : ℝ) • lam • w'.1)
        (recZ + (0 : ℝ) • lam • w'.2.1) (0 + (0 : ℝ) • lam • w'.2.2) (v + (0 : ℝ) • v')
        (Fin.succ 0) = gruM₁ (gruSig c lam v) := by
      rw [← gruStates_first]
      simp only [zero_smul, add_zero]
    have e1 : ∀ g, g ≠ .z → ∀ k, HasDerivAt (fun s : ℝ =>
        arg (lam • halfZ_gru c + s • lam • w'.1) (recZ + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2) ((v + s • v') 1) (gruStates (lam • halfZ_gru c + s • lam • w'.1)
          (recZ + s • lam • w'.2.1) (0 + s • lam • w'.2.2) (v + s • v') (Fin.succ 0)) (g, k))
        (lam * gruB (halfZ_gru c) v (gruSig c lam v) (v', w') (g, k)) 0 := by
      intro g hg k
      refine (he 1 _ _ h1 (g, k)).congr_deriv ?_
      rw [vecMul_recZ _ hg, add_zero, e0]
      rfl
    -- the products of `q_2` and the first output
    have e2 : ∀ k, HasDerivAt (fun s : ℝ => Real.sigmoid
        (arg (lam • halfZ_gru c + s • lam • w'.1) (recZ + s • lam • w'.2.1)
        (0 + s • lam • w'.2.2) ((v + s • v') 1) (gruStates (lam • halfZ_gru c + s • lam • w'.1)
          (recZ + s • lam • w'.2.1) (0 + s • lam • w'.2.2) (v + s • v') (Fin.succ 0)) (.q, k))
        * gruStates (lam • halfZ_gru c + s • lam • w'.1) (recZ + s • lam • w'.2.1)
          (0 + s • lam • w'.2.2) (v + s • v') (Fin.succ 0) k)
        (lam * gruQ (halfZ_gru c) v (gruSig c lam v) (v', w') k) 0 := by
      intro k
      refine (((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (e1 .q (by decide) k)).mul
        (h1 k)).congr_deriv ?_
      simp only [Function.comp_apply]
      rw [e0, h0, sigmoid_gru c lam v _ 1 k (by decide), gruQ]
      ring
    have e3 := he 1 _ _ e2 (.z, j)
    refine (hasDerivAt_nextM (e1 .u (by decide) j) e3 (h1 j)).congr_deriv ?_
    simp only [e0, h0]
    rw [sigmoid_gru c lam v _ 1 j (by decide), tanh_second_gru c lam v (fun l => by
      rw [sigmoid_gru c lam v _ 1 l (by decide)]) j, vecMul_recZ_z, ← Finset.mul_sum, ← mul_add,
      moveN_smul]
    refine congrArg (fun x => lam * x) ?_
    simp only [sigmoid_gru c lam v _ 1 _ (show GruGate.q ≠ .z by decide)]
    rfl

/-- The determinant of a matrix with analytic entries is analytic. -/
private theorem analyticAt_det_gru {X m : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ} {x : X}
    (hg : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x) :
    AnalyticAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

/-- **Generic columns for the gates of a layer:** the arguments of all gates are positive and
linearly independent over the rational numbers at some input `y`, and the columns of one gate `g`
have an invertible product with `P`. -/
private theorem exists_gate_columns_gru {G : Type} [Fintype G] [DecidableEq G] [DecidableEq d]
    (g : G) {P : Matrix n d ℝ} (hP : ∃ P' : Matrix d n ℝ, P' * P = 1) (hrow : ∀ j, P j ≠ 0) :
    ∃ (c : Matrix d (G × n) ℝ) (y : d → ℝ), (∀ i, 0 < (y ᵥ* c) i) ∧
      LinearIndependent ℚ (y ᵥ* c) ∧ ((Matrix.of fun l j => c l (g, j)) * P).det ≠ 0 := by
  -- the determinant is not zero for generic columns
  have hQ : Generically fun p : Matrix d (G × n) ℝ × (d → ℝ) =>
      ((Matrix.of fun l j => p.1 l (g, j)) * P).det ≠ 0 := by
    refine ⟨_, fun p _ => analyticAt_det_gru fun a b => ?_, ?_, fun p hp => hp⟩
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
private theorem tangent_zero_gru {T : Type} (χ : Normalization) (Z : Matrix d d ℝ) :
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
the token `t₀` stand still for all hidden states and all outputs near some point, then `Z ∈ 𝔤`, the
matrix `W` moves by `-Z W`, and the matrix `R` and the row `b` stand still. -/
private theorem lie_of_still_gru {J : Type} [Fintype J] (hJ : IsEmpty J → IsEmpty d) (t₀ : Fin 2)
    {χ : Normalization} (hχ : χ.Pos) {Z : Matrix d d ℝ} {W W' : Matrix d J ℝ} {R' : Matrix n J ℝ}
    {b' : J → ℝ} {y : d → ℝ} (hy : ∀ j, (y ᵥ* W) j ≠ 0)
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ x ∈ O, ∀ j, (tangent χ Z (χ.map x.1) * W + χ.map x.1 * W') t₀ j + b' j
      + (x.2 0 ᵥ* R') j = 0) :
    Z ∈ χ.lie d ∧ W' = -(Z * W) ∧ R' = 0 ∧ b' = 0 := by
  classical
  obtain ⟨⟨h₀, M₀⟩, hx₀⟩ := hne
  -- the arguments do not depend on the output of the first token
  have hR : R' = 0 := by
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
    have h5 : ((M₀ + s • E) 0 ᵥ* R') j = (M₀ 0 ᵥ* R') j + s * R' k j := by
      have h6 : (M₀ + s • E) 0 = M₀ 0 + s • E 0 := rfl
      have h7 : (E 0 ᵥ* R') j = R' k j := by
        simp only [E, vecMul, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [h6, add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, h7, smul_eq_mul]
    simp only at h3 h4
    rw [h5] at h3
    exact (mul_eq_zero.1 (show s * R' k j = 0 by linarith)).resolve_left hs0
  -- the equation holds at all inputs
  have h2 : ∀ (v : Matrix (Fin 2) d ℝ) j, (tangent χ Z v * W + v * W') t₀ j + b' j = 0 := by
    intro v j
    have ha : AnalyticOnNhd ℝ (fun v : Matrix (Fin 2) d ℝ =>
        (tangent χ Z v * W + v * W') t₀ j + b' j) Set.univ := fun v _ =>
      (AnalyticAt.fun_add
        (analyticAt_mul_apply
          (fun l => analyticAt_entry (analyticAt_tangent χ Z analyticAt_id) t₀ l)
          fun _ => analyticAt_const)
        (analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id t₀ l)
          fun _ => analyticAt_const)).fun_add analyticAt_const
    refine eq_zero_of_comp_map hχ ha (fun u => ?_) v
    refine (ha.comp (Normalization.analyticOnNhd_map hχ)
      (Set.mapsTo_univ _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ h₀) ?_ (Set.mem_univ u)
    have hcont : Continuous fun u : Matrix (Fin 2) d ℝ => (u, M₀) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hx₀)] with u hu
    have h3 := h _ hu j
    rw [hR, vecMul_zero, Pi.zero_apply, add_zero] at h3
    exact h3
  have hb : b' = 0 := funext fun j => by
    have h3 := h2 0 j
    rwa [tangent_zero_gru, Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.zero_apply,
      zero_add] at h3
  rcases isEmpty_or_nonempty J with hJe | hJn
  · have hd := hJ hJe
    have hZ : Z = 0 := Subsingleton.elim _ _
    exact ⟨hZ ▸ zero_mem _, Subsingleton.elim _ _, hR, hb⟩
  · obtain ⟨hZ, hW⟩ := mem_lie_of_tangent (T := Fin 2) hy fun j => ⟨t₀, fun v => by
      have h3 := h2 v j
      rwa [hb, Pi.zero_apply, add_zero] at h3⟩
    exact ⟨hZ, hW, hR, hb⟩

/-! ### The fields of the form -/

/-- **One token of one cell:** if the motion of the output is the same for all numbers `u, z` that
give the same output `M`, different from the output `x` before the token, while `x` stands still,
then the arguments of `u` and `z` stand still. -/
private theorem token_rigid_gru {M x a b D : ℝ} (hM : M - x ≠ 0)
    (h : ∀ u z, nextM u z x = M → moveN u z x a b 0 = D) : a = 0 ∧ b = 0 := by
  -- the numbers `z = x + (M - x) / u`
  have h1 : ∀ u : ℝ, u ≠ 0 → moveN u (x + (M - x) / u) x a b 0 = D := by
    intro u hu
    refine h _ _ ?_
    rw [nextM]
    field_simp
    ring
  have e1 := h1 1 one_ne_zero
  have e2 := h1 (-1) (by norm_num)
  have e3 := h1 2 two_ne_zero
  unfold moveN at e1 e2 e3
  have hb : b = 0 := (mul_eq_zero.1 (show (M - x) ^ 2 * b = 0 by
    linear_combination (1 / 3) * e2 - e1 + (2 / 3) * e3)).resolve_left (pow_ne_zero 2 hM)
  rw [hb] at e1 e2
  exact ⟨(mul_eq_zero.1 (show (M - x) * a = 0 by
    linear_combination (1 / 2) * e2 - (1 / 2) * e1)).resolve_left hM, hb⟩

section Analytic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}

/-- The output after a token is analytic in the numbers and the output before it. -/
private theorem analyticAt_nextM {u z m : X → ℝ} (hu : AnalyticAt ℝ u x₀)
    (hz : AnalyticAt ℝ z x₀) (hm : AnalyticAt ℝ m x₀) :
    AnalyticAt ℝ (fun x => nextM (u x) (z x) (m x)) x₀ :=
  ((analyticAt_const.fun_sub hu).fun_mul hm).fun_add (hu.fun_mul hz)

/-- The motion of the output of a cell is analytic. -/
private theorem analyticAt_moveN {u z m a b m' : X → ℝ} (hu : AnalyticAt ℝ u x₀)
    (hz : AnalyticAt ℝ z x₀) (hm : AnalyticAt ℝ m x₀) (ha : AnalyticAt ℝ a x₀)
    (hb : AnalyticAt ℝ b x₀) (hm' : AnalyticAt ℝ m' x₀) :
    AnalyticAt ℝ (fun x => moveN (u x) (z x) (m x) (a x) (b x) (m' x)) x₀ :=
  ((((hu.fun_mul (analyticAt_const.fun_sub hu)).fun_mul ha).fun_mul (hz.fun_sub hm)).fun_add
    ((analyticAt_const.fun_sub hu).fun_mul hm')).fun_add
      (hu.fun_mul ((analyticAt_const.fun_sub (hz.fun_pow 2)).fun_mul hb))

/-- The outputs are analytic in the numbers. -/
private theorem analyticAt_gruM {ς : X → Fin 2 × (GruGate × d) → ℝ}
    (hς : ∀ i, AnalyticAt ℝ (fun x => ς x i) x₀) : AnalyticAt ℝ (fun x => gruM (ς x)) x₀ := by
  have h1 : ∀ j, AnalyticAt ℝ (fun x => gruM₁ (ς x) j) x₀ := fun j =>
    analyticAt_nextM (hς _) (hς _) analyticAt_const
  refine analyticAt_matrix fun t j => ?_
  fin_cases t
  · exact h1 j
  · exact analyticAt_nextM (hς _) (hς _) (h1 j)

/-- The motion of the outputs is analytic in the inputs and the numbers. -/
private theorem analyticAt_gruMove (c : Matrix d (GruGate × d) ℝ) (x' : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)))
    {v : X → Matrix (Fin 2) d ℝ} {ς : X → Fin 2 × (GruGate × d) → ℝ} (hv : AnalyticAt ℝ v x₀)
    (hς : ∀ i, AnalyticAt ℝ (fun x => ς x i) x₀) :
    AnalyticAt ℝ (fun x => gruMove c (v x) (ς x) x') x₀ := by
  have hm : ∀ j, AnalyticAt ℝ (fun x => gruM₁ (ς x) j) x₀ := fun j =>
    analyticAt_nextM (hς _) (hς _) analyticAt_const
  have hA : ∀ t i, AnalyticAt ℝ (fun x => gruA c (v x) x' t i) x₀ := fun t i =>
    (analyticAt_const.fun_add (analyticAt_mul_apply (fun l => analyticAt_entry hv t l)
      fun _ => analyticAt_const)).fun_add analyticAt_const
  have h1 : ∀ j, AnalyticAt ℝ (fun x => gruV₁ c (v x) (ς x) x' j) x₀ := fun j =>
    analyticAt_moveN (hς _) (hς _) analyticAt_const (hA _ _) (hA _ _) analyticAt_const
  have hB : ∀ i, AnalyticAt ℝ (fun x => gruB c (v x) (ς x) x' i) x₀ := fun i =>
    (hA _ _).fun_add (Finset.analyticAt_fun_sum _ fun l _ => (hm l).fun_mul analyticAt_const)
  have hQ : ∀ l, AnalyticAt ℝ (fun x => gruQ c (v x) (ς x) x' l) x₀ := fun l =>
    ((((hς _).fun_mul (analyticAt_const.fun_sub (hς _))).fun_mul (hB _)).fun_mul (hm l)).fun_add
      ((hς _).fun_mul (h1 l))
  have hC : ∀ j, AnalyticAt ℝ (fun x => gruC c (v x) (ς x) x' j) x₀ := fun j =>
    ((hA _ _).fun_add (Finset.analyticAt_fun_sum _ fun l _ =>
      ((hς _).fun_mul (hm l)).fun_mul analyticAt_const)).fun_add
        (Finset.analyticAt_fun_sum _ fun l _ => hQ l)
  refine analyticAt_matrix fun t j => ?_
  fin_cases t
  · exact h1 j
  · exact analyticAt_moveN (hς _) (hς _) (hm j) (hB _) (hC j) (h1 j)

end Analytic

/-- Numbers with given gates `u`, contents `z` and gates `q` of the second token. -/
private def mkNum_gru (u z : Fin 2 → d → ℝ) (q : d → ℝ) : Fin 2 × (GruGate × d) → ℝ
  | (t, (.u, j)) => u t j
  | (t, (.z, j)) => z t j
  | (_, (.q, j)) => q j

omit [Fintype d] in
/-- The outputs take all values. -/
private theorem gruM_onto (M : Matrix (Fin 2) d ℝ) : ∃ ς, gruM ς = M := by
  refine ⟨mkNum_gru (fun _ _ => 1) M fun _ => 1, Matrix.ext fun t j => ?_⟩
  fin_cases t
  · show (1 - 1) * 0 + 1 * M 0 j = M 0 j
    ring
  · show (1 - 1) * _ + 1 * M 1 j = M 1 j
    ring

/-- With `u = 0` the outputs vanish and stand still. -/
private theorem gru_closed (c : Matrix d (GruGate × d) ℝ) : ∃ ς, gruM ς = 0 ∧
    ∀ v v', gruMove c v ς (v', 0) = 0 := by
  let ς : Fin 2 × (GruGate × d) → ℝ := mkNum_gru (fun _ _ => 0) (fun _ _ => 0) fun _ => 0
  have h1 : ∀ j, gruM₁ ς j = 0 := by
    intro j
    show (1 - 0) * 0 + 0 * 0 = (0 : ℝ)
    ring
  have h2 : ∀ (z m a b : ℝ), moveN 0 z m a b 0 = 0 := by
    intro z m a b
    unfold moveN
    ring
  have h3 : ∀ v v' j, gruV₁ c v ς (v', 0) j = 0 := fun v v' j => h2 _ _ _ _
  have h4 : ∀ j, gruM ς 1 j = nextM 0 0 (gruM₁ ς j) := fun _ => rfl
  have h5 : ∀ v v' j, gruV₂ c v ς (v', 0) j = moveN 0 0 (gruM₁ ς j) (gruB c v ς (v', 0) (.u, j))
    (gruC c v ς (v', 0) j) (gruV₁ c v ς (v', 0) j) := fun _ _ _ => rfl
  refine ⟨ς, Matrix.ext fun t j => ?_, fun v v' => Matrix.ext fun t j => ?_⟩
  · fin_cases t
    · exact h1 j
    · refine (h4 j).trans ?_
      rw [h1, nextM]
      simp
  · fin_cases t
    · exact h3 v v' j
    · refine (h5 v v' j).trans ?_
      rw [h3]
      exact h2 _ _ _ _

/-- The outputs at which some numbers let every motion of the inputs through. -/
private theorem generically_gru (d : Type) [Fintype d] :
    Generically fun M : Matrix (Fin 2) d ℝ =>
      ∀ j, M 0 j ≠ 0 ∧ 1 - M 0 j ≠ 0 ∧ M 1 j - M 0 j ≠ 0 ∧ 1 - M 1 j ≠ 0 := by
  refine Generically.all fun j => ⟨fun M => M 0 j * (1 - M 0 j) * (M 1 j - M 0 j) * (1 - M 1 j),
    fun M _ => ?_, ⟨Matrix.of fun t _ => if t = 0 then 2 else 3, ?_⟩, fun M hM => ?_⟩
  · have h1 : ∀ t, AnalyticAt ℝ (fun M : Matrix (Fin 2) d ℝ => M t j) M := fun t =>
      analyticAt_entry analyticAt_id t j
    exact (((h1 0).fun_mul (analyticAt_const.fun_sub (h1 0))).fun_mul
      ((h1 1).fun_sub (h1 0))).fun_mul (analyticAt_const.fun_sub (h1 1))
  · simp only [Matrix.of_apply, ite_true, one_ne_zero, ite_false]
    norm_num
  · exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hM)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hM)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hM), right_ne_zero_of_mul hM⟩

/-- **The step (G1) for the cells:** with `z = 1` the motion of the inputs is let through. -/
private theorem gru_push [DecidableEq d] {c : Matrix d (GruGate × d) ℝ}
    (hc : (Matrix.of fun l j => c l (GruGate.u, j)).det ≠ 0) {M : Matrix (Fin 2) d ℝ}
    (hM : ∀ j, M 0 j ≠ 0 ∧ 1 - M 0 j ≠ 0 ∧ M 1 j - M 0 j ≠ 0 ∧ 1 - M 1 j ≠ 0) :
    ∃ ς, gruM ς = M ∧ ∀ v (v' : Matrix (Fin 2) d ℝ), gruMove c v ς (v', 0) = 0 → v' = 0 := by
  let u : Fin 2 → d → ℝ := fun t j => if t = 0 then M 0 j else (M 1 j - M 0 j) / (1 - M 0 j)
  let ς : Fin 2 × (GruGate × d) → ℝ := mkNum_gru u (fun _ _ => 1) fun _ => 1
  have h1 : ∀ j, gruM₁ ς j = M 0 j := by
    intro j
    show (1 - M 0 j) * 0 + M 0 j * 1 = M 0 j
    ring
  refine ⟨ς, Matrix.ext fun t j => ?_, fun v v' h => ?_⟩
  · fin_cases t
    · exact h1 j
    · show (1 - (M 1 j - M 0 j) / (1 - M 0 j)) * gruM₁ ς j + (M 1 j - M 0 j) / (1 - M 0 j) * 1
        = M 1 j
      rw [h1]
      have h2 := (hM j).2.1
      field_simp
      ring
  · -- the motion of the arguments of `u`
    have hA : ∀ t j, gruA c v (v', 0) t (.u, j)
        = (v' t ᵥ* (Matrix.of fun l j => c l (.u, j))) j := by
      intro t j
      show (v' * c + v * (0 : Matrix d (GruGate × d) ℝ)) t (.u, j) + 0 = _
      rw [Matrix.mul_zero, add_zero, add_zero]
      rfl
    have hrow : ∀ t, (∀ j, gruA c v (v', 0) t (.u, j) = 0) → v' t = 0 := by
      intro t ht
      refine Matrix.eq_zero_of_vecMul_eq_zero hc (funext fun j => ?_)
      rw [← hA, ht]
      rfl
    -- the first token
    have h2 : ∀ j, gruV₁ c v ς (v', 0) j = 0 := fun j => congrFun (congrFun h 0) j
    have h3 : v' 0 = 0 := hrow 0 fun j => by
      have h4 : moveN (M 0 j) 1 0 (gruA c v (v', 0) 0 (.u, j)) (gruA c v (v', 0) 0 (.z, j)) 0 = 0 :=
        h2 j
      have h5 : M 0 j * (1 - M 0 j) * gruA c v (v', 0) 0 (.u, j) = 0 := by
        unfold moveN at h4
        linear_combination h4
      exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero (hM j).1 (hM j).2.1)
    -- the second token
    have h4 : v' 1 = 0 := hrow 1 fun j => by
      have h5 : gruV₂ c v ς (v', 0) j = 0 := congrFun (congrFun h 1) j
      have h6 : moveN ((M 1 j - M 0 j) / (1 - M 0 j)) 1 (gruM₁ ς j)
        (gruA c v (v', 0) 1 (.u, j) + (gruM₁ ς ᵥ* (0 : Matrix d (GruGate × d) ℝ)) (.u, j))
        (gruC c v ς (v', 0) j) (gruV₁ c v ς (v', 0) j) = 0 := h5
      rw [h1, h2, vecMul_zero, Pi.zero_apply, add_zero] at h6
      obtain ⟨-, e2, e3, e4⟩ := hM j
      have h7 : (M 1 j - M 0 j) * (1 - M 1 j) * gruA c v (v', 0) 1 (.u, j) = 0 := by
        unfold moveN at h6
        field_simp at h6
        linear_combination h6
      exact (mul_eq_zero.1 h7).resolve_left (mul_ne_zero e3 e4)
    funext t
    fin_cases t
    · exact h3
    · exact h4

omit [Fintype d] in
/-- Numbers with given outputs. -/
private theorem gruM_mkNum {u z : Fin 2 → d → ℝ} {q : d → ℝ} {M : Matrix (Fin 2) d ℝ}
    (h₀ : ∀ l, nextM (u 0 l) (z 0 l) 0 = M 0 l)
    (h₁ : ∀ l, nextM (u 1 l) (z 1 l) (M 0 l) = M 1 l) : gruM (mkNum_gru u z q) = M := by
  have h2 : ∀ l, gruM₁ (mkNum_gru u z q) l = M 0 l := h₀
  refine Matrix.ext fun t l => ?_
  fin_cases t
  · exact h₀ l
  · have h3 : gruM (mkNum_gru u z q) 1 l
      = nextM (u 1 l) (z 1 l) (gruM₁ (mkNum_gru u z q) l) := rfl
    refine h3.trans ?_
    rw [h2]
    exact h₁ l

/-- The motion of the argument of the new content at the second token, if the first token has the
outputs `m` and stands still. -/
private def restC (c : Matrix d (GruGate × d) ℝ) (v : Matrix (Fin 2) d ℝ)
    (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)))
    (m q : d → ℝ) (j : d) : ℝ :=
  gruA c v x 1 (.z, j) + ((fun l => q l * m l) ᵥ* x.2.2.1) (.z, j)
    + ∑ l, q l * (1 - q l) * (gruA c v x 1 (.q, l) + (m ᵥ* x.2.2.1) (.q, l)) * m l

/-- The motion of the outputs of the second token, if the first token stands still. -/
private theorem gruV₂_mkNum {c : Matrix d (GruGate × d) ℝ} {v : Matrix (Fin 2) d ℝ}
    {x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ))}
    {u z : Fin 2 → d → ℝ} {q m : d → ℝ} (h₀ : ∀ l, nextM (u 0 l) (z 0 l) 0 = m l)
    (h₁ : ∀ l, gruV₁ c v (mkNum_gru u z q) x l = 0) (j : d) :
    gruV₂ c v (mkNum_gru u z q) x j = moveN (u 1 j) (z 1 j) (m j)
      (gruA c v x 1 (.u, j) + (m ᵥ* x.2.2.1) (.u, j)) (restC c v x m q j) 0 := by
  have h2 : gruM₁ (mkNum_gru u z q) = m := funext h₀
  have h3 : gruV₂ c v (mkNum_gru u z q) x j = moveN (u 1 j) (z 1 j) (gruM₁ (mkNum_gru u z q) j)
    (gruB c v (mkNum_gru u z q) x (.u, j)) (gruC c v (mkNum_gru u z q) x j)
      (gruV₁ c v (mkNum_gru u z q) x j) := rfl
  have h4 : gruC c v (mkNum_gru u z q) x j = restC c v x m q j := by
    have h5 : ∀ l, gruQ c v (mkNum_gru u z q) x l
        = q l * (1 - q l) * (gruA c v x 1 (.q, l) + (m ᵥ* x.2.2.1) (.q, l)) * m l := by
      intro l
      have h6 : gruQ c v (mkNum_gru u z q) x l = q l * (1 - q l)
        * (gruA c v x 1 (.q, l) + (gruM₁ (mkNum_gru u z q) ᵥ* x.2.2.1) (.q, l))
          * gruM₁ (mkNum_gru u z q) l + q l * gruV₁ c v (mkNum_gru u z q) x l := rfl
      rw [h6, h₁, h2, mul_zero, add_zero]
    have h7 : gruC c v (mkNum_gru u z q) x j = gruA c v x 1 (.z, j)
      + ((fun l => q l * gruM₁ (mkNum_gru u z q) l) ᵥ* x.2.2.1) (.z, j)
        + ∑ l, gruQ c v (mkNum_gru u z q) x l := rfl
    rw [h7, h2]
    simp only [h5]
    rfl
  rw [h3, h4, h₁, gruB, h2]

/-- `restC` for a row `q` with one entry that is not zero. -/
private theorem restC_single [DecidableEq d] (c : Matrix d (GruGate × d) ℝ)
    (v : Matrix (Fin 2) d ℝ) (x : Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)))
    (m : d → ℝ) (s : ℝ) (k j : d) :
    restC c v x m (fun l => if l = k then s else 0) j
      = gruA c v x 1 (.z, j) + s * m k * x.2.2.1 k (.z, j)
        + s * (1 - s) * (gruA c v x 1 (.q, k) + (m ᵥ* x.2.2.1) (.q, k)) * m k := by
  unfold restC
  congr 1
  · congr 1
    simp only [vecMul, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [Finset.sum_eq_single k (fun l _ hl => by simp only [ite_eq_right hl, zero_mul])
      fun hk => absurd (Finset.mem_univ k) hk]
    simp only [ite_true]

/-- **Lemma 7 for the cells of a GRU layer.** -/
private theorem gru_rigid {c : Matrix d (GruGate × d) ℝ} {y : d → ℝ}
    (hy : ∀ i, (y ᵥ* c) i ≠ 0) {χ : Normalization} (hχ : χ.Pos) {Z : Matrix d d ℝ}
    {w' : Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)}
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) d ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ h ς ς', gruM ς = gruM ς' → (h, gruM ς) ∈ O →
      gruMove c (χ.map h) ς (tangent χ Z (χ.map h), w')
        = gruMove c (χ.map h) ς' (tangent χ Z (χ.map h), w')) :
    Z ∈ χ.lie d ∧ w' = (-(Z * c), 0, 0) := by
  classical
  obtain ⟨W', R', b'⟩ := w'
  -- the points where no output is zero and no two outputs of a cell agree
  let U : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) d ℝ) :=
    O ∩ {x | ∀ j, x.2 0 j ≠ 0 ∧ x.2 1 j - x.2 0 j ≠ 0}
  have hent : ∀ t j, Continuous fun x : Matrix (Fin 2) d ℝ × Matrix (Fin 2) d ℝ => x.2 t j :=
    fun t j => by fun_prop
  have hU : IsOpen U := by
    refine hO.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_ne_fun (hent 0 j) continuous_const).inter
      (isOpen_ne_fun ((hent 1 j).sub (hent 0 j)) continuous_const)
  have hUne : U.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := exists_mem_open_of_generically (P := Matrix (Fin 2) d ℝ ×
      Matrix (Fin 2) d ℝ) ((generically_gru d).comp_linearMap (ContinuousLinearMap.snd ℝ _ _)
        fun M => ⟨(0, M), rfl⟩) hO hne
    exact ⟨x, hx, fun j => ⟨(hx' j).1, (hx' j).2.2.1⟩⟩
  let X : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ ×
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)) :=
    fun h => (tangent χ Z (χ.map h), (W', R', b'))
  -- the first token: numbers that differ only in the cell `j`
  have h1 : ∀ x ∈ U, ∀ j, gruA c (χ.map x.1) (X x.1) 0 (.u, j) = 0 ∧
      gruA c (χ.map x.1) (X x.1) 0 (.z, j) = 0 := by
    intro x hx j
    have hM : ∀ u z, nextM u z 0 = x.2 0 j → gruM (mkNum_gru
        (fun t l => if t = 0 ∧ l = j then u else 1)
        (fun t l => if t = 0 ∧ l = j then z else x.2 t l) fun _ => 1) = x.2 := by
      intro u z huz
      refine gruM_mkNum (fun l => ?_) fun l => ?_
      · by_cases hl : l = j
        · rw [ite_eq_left ⟨rfl, hl⟩, ite_eq_left ⟨rfl, hl⟩, huz, hl]
        · rw [ite_eq_right fun h => hl h.2, ite_eq_right fun h => hl h.2, nextM]
          ring
      · rw [ite_eq_right (by simp), ite_eq_right (by simp), nextM]
        ring
    refine token_rigid_gru (M := x.2 0 j) (x := 0) (by rw [sub_zero]; exact (hx.2 j).1)
      (D := moveN 1 (x.2 0 j) 0 (gruA c (χ.map x.1) (X x.1) 0 (.u, j))
        (gruA c (χ.map x.1) (X x.1) 0 (.z, j)) 0) fun u z huz => ?_
    have h2 := hM u z huz
    have h3 := hM 1 (x.2 0 j) (by rw [nextM]; ring)
    have h4 := congrFun (congrFun (h x.1 _ _ (h2.trans h3.symm) (by rw [h2]; exact hx.1)) 0) j
    have h5 : ∀ u z, gruMove c (χ.map x.1) (mkNum_gru
        (fun t l => if t = 0 ∧ l = j then u else 1)
        (fun t l => if t = 0 ∧ l = j then z else x.2 t l) fun _ => 1) (X x.1) 0 j
          = moveN u z 0 (gruA c (χ.map x.1) (X x.1) 0 (.u, j))
        (gruA c (χ.map x.1) (X x.1) 0 (.z, j)) 0 := by
      intro u z
      have h6 : gruMove c (χ.map x.1) (mkNum_gru
        (fun t l => if t = 0 ∧ l = j then u else 1)
        (fun t l => if t = 0 ∧ l = j then z else x.2 t l) fun _ => 1) (X x.1) 0 j
        = moveN (if (0 : Fin 2) = 0 ∧ j = j then u else 1)
          (if (0 : Fin 2) = 0 ∧ j = j then z else x.2 0 j) 0
          (gruA c (χ.map x.1) (X x.1) 0 (.u, j)) (gruA c (χ.map x.1) (X x.1) 0 (.z, j)) 0 := rfl
      rw [h6, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
    rw [← h5, ← h5]
    exact h4
  -- the second token, for any numbers `q`
  have h2 : ∀ x ∈ U, ∀ (q : d → ℝ) (j : d),
      gruA c (χ.map x.1) (X x.1) 1 (.u, j) + (x.2 0 ᵥ* R') (.u, j) = 0 ∧
        restC c (χ.map x.1) (X x.1) (x.2 0) q j = 0 := by
    intro x hx q j
    have h0 : ∀ u z l, nextM ((fun (t : Fin 2) (l : d) => if t = 1 ∧ l = j then u else (1 : ℝ)) 0 l)
        ((fun (t : Fin 2) (l : d) => if t = 1 ∧ l = j then z else x.2 t l) 0 l) 0 = x.2 0 l := by
      intro u z l
      simp only [zero_ne_one, false_and, ite_false, nextM]
      ring
    have hM : ∀ u z, nextM u z (x.2 0 j) = x.2 1 j → gruM (mkNum_gru
        (fun t l => if t = 1 ∧ l = j then u else 1)
        (fun t l => if t = 1 ∧ l = j then z else x.2 t l) q) = x.2 := by
      intro u z huz
      refine gruM_mkNum (h0 u z) fun l => ?_
      by_cases hl : l = j
      · rw [ite_eq_left ⟨rfl, hl⟩, ite_eq_left ⟨rfl, hl⟩, hl, huz]
      · rw [ite_eq_right fun h => hl h.2, ite_eq_right fun h => hl h.2, nextM]
        ring
    refine token_rigid_gru (M := x.2 1 j) (x := x.2 0 j) (hx.2 j).2
      (D := moveN 1 (x.2 1 j) (x.2 0 j)
        (gruA c (χ.map x.1) (X x.1) 1 (.u, j) + (x.2 0 ᵥ* R') (.u, j))
        (restC c (χ.map x.1) (X x.1) (x.2 0) q j) 0) fun u z huz => ?_
    have h3 := hM u z huz
    have h4 := hM 1 (x.2 1 j) (by rw [nextM]; ring)
    have h5 := congrFun (congrFun (h x.1 _ _ (h3.trans h4.symm) (by rw [h3]; exact hx.1)) 1) j
    have h6 : ∀ u z, gruV₂ c (χ.map x.1) (mkNum_gru
        (fun t l => if t = 1 ∧ l = j then u else 1)
        (fun t l => if t = 1 ∧ l = j then z else x.2 t l) q) (X x.1) j = moveN u z (x.2 0 j)
        (gruA c (χ.map x.1) (X x.1) 1 (.u, j) + (x.2 0 ᵥ* R') (.u, j))
        (restC c (χ.map x.1) (X x.1) (x.2 0) q j) 0 := by
      intro u z
      refine (gruV₂_mkNum (h0 u z) (fun l => ?_) j).trans ?_
      · rw [gruV₁, (h1 x hx l).1, (h1 x hx l).2, moveN]
        ring
      · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
    rw [← h6, ← h6]
    exact h5
  -- the change of basis for the gate `u` and the new content `z`
  have hvec : ∀ (g : GruGate) j, (y ᵥ* (Matrix.of fun l j => c l (g, j))) j ≠ 0 := fun g j =>
    hy (g, j)
  obtain ⟨hZ, hWu, hRu, hbu⟩ := lie_of_still_gru (fun h => h) 1 hχ (Z := Z)
    (W' := Matrix.of fun l j => W' l (.u, j)) (R' := Matrix.of fun l j => R' l (.u, j))
    (b' := fun j => b' (.u, j)) (hvec .u) hU hUne fun x hx j => (h2 x hx 0 j).1
  obtain ⟨-, hWz, -, hbz⟩ := lie_of_still_gru (fun h => h) 0 hχ (Z := Z)
    (W' := Matrix.of fun l j => W' l (.z, j)) (R' := (0 : Matrix d d ℝ))
    (b' := fun j => b' (.z, j)) (hvec .z) hU hUne fun x hx j => by
      rw [vecMul_zero, Pi.zero_apply, add_zero]
      exact (h1 x hx j).2
  -- the recurrent weights of `z`
  have hz0 : ∀ x ∈ U, ∀ k j : d, gruA c (χ.map x.1) (X x.1) 1 (.z, j) = 0 := by
    intro x hx k j
    have h3 := (h2 x hx (fun l => if l = k then 0 else 0) j).2
    rw [restC_single] at h3
    linear_combination h3
  have hRz : ∀ k j, R' k (.z, j) = 0 := by
    intro k j
    obtain ⟨x, hx⟩ := hUne
    have h3 := (h2 x hx (fun l => if l = k then 1 else 0) j).2
    rw [restC_single, hz0 x hx k j] at h3
    exact (mul_eq_zero.1 (show x.2 0 k * R' k (.z, j) = 0 by linear_combination h3)).resolve_left
      (hx.2 k).1
  -- the gate `q`
  have hq : ∀ x ∈ U, ∀ k, gruA c (χ.map x.1) (X x.1) 1 (.q, k) + (x.2 0 ᵥ* R') (.q, k) = 0 := by
    intro x hx k
    have h3 := (h2 x hx (fun l => if l = k then 2 else 0) k).2
    rw [restC_single, hz0 x hx k k] at h3
    have h4 : (X x.1).2.2.1 = R' := rfl
    rw [h4, hRz] at h3
    exact (mul_eq_zero.1 (show x.2 0 k * (gruA c (χ.map x.1) (X x.1) 1 (.q, k)
      + (x.2 0 ᵥ* R') (.q, k)) = 0 by linear_combination (-1 / 2) * h3)).resolve_left (hx.2 k).1
  obtain ⟨-, hWq, hRq, hbq⟩ := lie_of_still_gru (fun h => h) 1 hχ (Z := Z)
    (W' := Matrix.of fun l j => W' l (.q, j)) (R' := Matrix.of fun l j => R' l (.q, j))
    (b' := fun j => b' (.q, j)) (hvec .q) hU hUne fun x hx j => hq x hx j
  -- all gates together
  have hW : W' = -(Z * c) := Matrix.ext fun l i => by
    obtain ⟨g, j⟩ := i
    cases g
    · exact congrFun (congrFun hWu l) j
    · exact congrFun (congrFun hWq l) j
    · exact congrFun (congrFun hWz l) j
  have hR : R' = 0 := Matrix.ext fun l i => by
    obtain ⟨g, j⟩ := i
    cases g
    · exact congrFun (congrFun hRu l) j
    · exact congrFun (congrFun hRq l) j
    · exact hRz l j
  have hb : b' = 0 := funext fun i => by
    obtain ⟨g, j⟩ := i
    cases g
    · exact congrFun hbu j
    · exact congrFun hbq j
    · exact congrFun hbz j
  exact ⟨hZ, by rw [hW, hR, hb]⟩

/-- Along the change of basis the outputs stand still. -/
private theorem gruMove_changeOfBasis (c : Matrix d (GruGate × d) ℝ) (Z : Matrix d d ℝ)
    (v : Matrix (Fin 2) d ℝ) (ς : Fin 2 × (GruGate × d) → ℝ) :
    gruMove c v ς (v * Z, (-(Z * c), 0, 0)) = 0 := by
  have hA : ∀ t i, gruA c v (v * Z, (-(Z * c), 0, 0)) t i = 0 := by
    intro t i
    simp only [gruA, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel, Matrix.zero_apply,
      Pi.zero_apply, add_zero]
  have h0 : ∀ u z m, moveN u z m 0 0 0 = 0 := by
    intro u z m
    unfold moveN
    ring
  have h1 : ∀ j, gruV₁ c v ς (v * Z, (-(Z * c), 0, 0)) j = 0 := by
    intro j
    rw [gruV₁, hA, hA, h0]
  have hB : ∀ i, gruB c v ς (v * Z, (-(Z * c), 0, 0)) i = 0 := by
    intro i
    simp only [gruB, hA, vecMul_zero, Pi.zero_apply, add_zero]
  have hC : ∀ j, gruC c v ς (v * Z, (-(Z * c), 0, 0)) j = 0 := by
    intro j
    simp only [gruC, gruQ, hA, hB, h1, vecMul_zero, Pi.zero_apply, add_zero, mul_zero, zero_mul,
      Finset.sum_const_zero]
  refine Matrix.ext fun t j => ?_
  fin_cases t
  · exact h1 j
  · refine Eq.trans (b := gruV₂ c v ς (v * Z, (-(Z * c), 0, 0)) j) rfl ?_
    rw [gruV₂, hB, hC, h1, h0]
    rfl

/-- **Lemma 7 for GRU cells,** together with the choice of the weights in Appendix B.2. -/
theorem exists_gru_form [DecidableEq d] (K : Matrix d d ℝ) :
    Nonempty (CellForm (gru : Cells d d d) K 1 0) := by
  -- columns whose arguments are positive and independent at an input `y`
  have hrow : ∀ j, (1 : Matrix d d ℝ) j ≠ 0 := fun j hj => by
    have h1 := congrFun hj j
    rw [Matrix.one_apply_eq] at h1
    exact one_ne_zero h1
  obtain ⟨c, y, hpos, hind, hdet⟩ := exists_gate_columns_gru GruGate.u
    ⟨(1 : Matrix d d ℝ), Matrix.one_mul 1⟩ hrow
  rw [Matrix.mul_one] at hdet
  have hhalf : ∀ i, (y ᵥ* halfZ_gru c) i ≠ 0 := by
    rintro ⟨g, j⟩
    by_cases hg : g = .z
    · rw [hg, vecMul_halfZ_z_gru]
      exact (half_pos (hpos _)).ne'
    · rw [vecMul_halfZ_gru y hg]
      exact (hpos _).ne'
  have hcu : (Matrix.of fun l j => halfZ_gru c l (.u, j)) = Matrix.of fun l j => c l (.u, j) := rfl
  have hproj : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}
      {ς : X → Fin 2 × (GruGate × d) → ℝ}, AnalyticAt ℝ ς x₀ →
      ∀ i, AnalyticAt ℝ (fun x => ς x i) x₀ := fun h i => analyticAt_pi_iff.1 h i
  let undo : Matrix d d ℝ →ₗ[ℝ]
      (Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)) :=
    { toFun := fun Z => (Z * halfZ_gru c, 0, 0)
      map_add' := fun x y => by simp only [Matrix.add_mul, Prod.mk_add_mk, add_zero]
      map_smul' := fun a x => by
        simp only [Matrix.smul_mul, Prod.smul_mk, smul_zero, RingHom.id_apply] }
  exact ⟨{
    J := GruGate × d
    c := c
    y := y
    pos := hpos
    independent := hind
    N := Fin 2 × (GruGate × d) → ℝ
    chart := gruChart
    isChart := localChart_gruChart
    dom := Set.univ
    isPreconnected_dom := isPreconnected_univ
    chart_mem := Set.mem_univ _
    wt := fun lam => (lam • halfZ_gru c, recZ, 0)
    m := gruM
    move := gruMove (halfZ_gru c)
    analytic_m := fun ς _ => analyticAt_gruM (hproj analyticAt_id)
    analytic_move := fun x p _ => analyticAt_gruMove (halfZ_gru c) x analyticAt_fst
      (hproj analyticAt_snd)
    out_eq := fun lam _ v => Matrix.ext fun t j => by
      fin_cases t
      · exact congrFun (gruStates_first c lam v) j
      · exact gruStates_second c lam v j
    fderiv_eq := fun lam _ v v' K' w' =>
      fderiv_gru_eq ((lam • halfZ_gru c, recZ, 0), K, v) (lam • w', K', v') fun t j =>
        hasDerivAt_gru_out c lam v v' w' t j
    onto := fun M => by
      obtain ⟨ς, hς⟩ := gruM_onto M
      exact ⟨ς, Set.mem_univ _, hς⟩
    closed := by
      obtain ⟨ς, hς, h⟩ := gru_closed (halfZ_gru c)
      exact ⟨ς, Set.mem_univ _, hς, h⟩
    push := (generically_gru d).mono fun M hM => by
      obtain ⟨ς, hς, h⟩ := gru_push (c := halfZ_gru c) (by rw [hcu]; exact hdet) hM
      refine ⟨ς, Set.mem_univ _, hς, fun v a b hab => ?_⟩
      simp only [Matrix.mul_one] at hab
      have h1 : gruMove (halfZ_gru c) v ς ((a, 0) - (b, 0)) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 hab
      rw [Prod.mk_sub_mk, sub_zero] at h1
      exact sub_eq_zero.1 (h v _ h1)
    undo := undo
    still := ⊥
    finrank_still := (finrank_bot ℝ _).le
    rigid := fun χ hχ Z w' O hO hne h => by
      obtain ⟨hZ, hw⟩ := gru_rigid hhalf hχ hO hne (Z := Z) (w' := w') fun h₀ ς ς' h1 h2 => by
        have h3 := h h₀ ς (Set.mem_univ _) ς' (Set.mem_univ _) h1 h2
        rw [Matrix.mul_one, Matrix.mul_one] at h3
        exact h3
      refine ⟨hZ, ?_, fun v ς _ => ?_⟩
      · rw [Submodule.mem_bot, hw]
        show ((-(Z * halfZ_gru c) + Z * halfZ_gru c, 0 + 0, 0 + 0) :
          Matrix d (GruGate × d) ℝ × Matrix d (GruGate × d) ℝ × (GruGate × d → ℝ)) = 0
        rw [neg_add_cancel, add_zero, add_zero]
        rfl
      · rw [hw]
        exact gruMove_changeOfBasis _ Z v ς }⟩

end LSTM
