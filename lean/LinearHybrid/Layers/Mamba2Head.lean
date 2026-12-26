import LinearHybrid.Layers.Mamba2OneToken
import LinearHybrid.Memory.Defs

/-!
# One head of the memory of Mamba-2

`headOut a δ z` are the outputs `o_t` of one head of Mamba-2, as functions of its numbers `a` and
`δ` and of the arguments `z_t` of the functions SiLU and softplus (`OneHead.Slot`, where `Slot.b`
stands for the argument of `Δ`).

* `analyticAt_headOut`: they are analytic.
* `hasDerivAt_headOut_zero`: they do not move if no argument and neither `a` nor `δ` moves.
* `hasDerivAt_headOut_first`: if no token before `t` has written, to first order, they move as the
  outputs of one token.
* `hasDerivAt_headOut_second`: their motion at the second token if only `a` moves.
-/

namespace LinearHybrid.Mamba2Head

open Matrix OneHead

variable {n : ℕ} {K V : Type} [Fintype K] [DecidableEq K]

/-- **The outputs of one head,** for the numbers `a` and `δ` and the arguments `z` of the
functions. -/
noncomputable def headOut (a δ : ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n) (j : V) : ℝ :=
  let q : Fin n → K → ℝ := fun s l => Skips.silu (z s (.q l))
  let k : Fin n → K → ℝ := fun s l => Skips.silu (z s (.k l))
  let u : Fin n → V → ℝ := fun s j => Skips.silu (z s (.v j))
  let Δ : Fin n → ℝ := fun s => softplus (z s .b)
  let α : Fin n → ℝ := fun s => Real.exp (-(a * Δ s))
  readout (fun s => α s • (1 : Matrix K K ℝ)) Δ q k u t j + δ * u t j

/-- The forget gate of a token. -/
private noncomputable def gate (a : ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n) : ℝ :=
  Real.exp (-(a * softplus (z t .b)))

/-- The memory of one head after `m` tokens. -/
private noncomputable def mem (a : ℝ) (z : Fin n → Slot K V → ℝ) (m : ℕ) : Matrix K V ℝ :=
  memory (fun s => gate a z s • (1 : Matrix K K ℝ)) (writes (fun s => softplus (z s .b))
    (fun s l => Skips.silu (z s (.k l))) fun s j => Skips.silu (z s (.v j))) m

/-- The entries of what a token writes. -/
private noncomputable def write (z : Slot K V → ℝ) (l : K) (j : V) : ℝ :=
  softplus (z .b) * (Skips.silu (z (.k l)) * Skips.silu (z (.v j)))

/-- The recursion of the memory, for its entries. -/
private theorem mem_succ (a : ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n) (l : K) (j : V) :
    mem a z (t + 1) l j = gate a z t * mem a z t l j + write (z t) l j := by
  rw [mem, memory_succ, Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- The outputs as finite sums, split into what the last token reads from the memory before it and
what it writes. -/
private theorem headOut_eq (a δ : ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n) (j : V) :
    headOut a δ z t j = ∑ l, Skips.silu (z t (.q l)) * (gate a z t * mem a z t l j)
      + tokenOut δ (z t) j := by
  have h1 : headOut a δ z t j = ∑ l, Skips.silu (z t (.q l)) * mem a z (t + 1) l j
      + δ * Skips.silu (z t (.v j)) := rfl
  have h2 : ∑ l, Skips.silu (z t (.q l)) * write (z t) l j = softplus (z t .b)
      * (∑ l, Skips.silu (z t (.q l)) * Skips.silu (z t (.k l))) * Skips.silu (z t (.v j)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [write]; ring
  simp only [h1, mem_succ, mul_add, Finset.sum_add_distrib]
  rw [h2, tokenOut]
  ring

/-! ### The outputs are analytic -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}

/-- SiLU of an analytic function. -/
private theorem analyticAt_silu {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => Skips.silu (f x)) x₀ :=
  (Skips.analyticOnNhd_silu _ (Set.mem_univ _)).comp (f := f) hf

/-- Softplus of an analytic function. -/
private theorem analyticAt_softplus {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => softplus (f x)) x₀ :=
  (analyticAt_log (by positivity : 0 < 1 + Real.exp (f x₀))).comp (f := fun x => 1 + Real.exp (f x))
    (analyticAt_const.fun_add hf.rexp')

/-- **The outputs of a head are analytic** in the numbers `a` and `δ` and in the arguments. -/
theorem analyticAt_headOut {a δ : P → ℝ} {z : P → Fin n → Slot K V → ℝ} (ha : AnalyticAt ℝ a x₀)
    (hδ : AnalyticAt ℝ δ x₀) (hz : ∀ t i, AnalyticAt ℝ (fun x => z x t i) x₀) (t : Fin n) (j : V) :
    AnalyticAt ℝ (fun x => headOut (a x) (δ x) (z x) t j) x₀ := by
  have hs := fun t i => analyticAt_silu (hz t i)
  have hΔ := fun t => analyticAt_softplus (hz t .b)
  have hα : ∀ t, AnalyticAt ℝ (fun x => gate (a x) (z x) t) x₀ := fun t =>
    (ha.fun_mul (hΔ t)).fun_neg.rexp'
  have hw : ∀ t l j, AnalyticAt ℝ (fun x => write (z x t) l j) x₀ := fun t l j =>
    (hΔ t).fun_mul ((hs t (.k l)).fun_mul (hs t (.v j)))
  -- the memory, by induction over the tokens
  have hm : ∀ m l j, AnalyticAt ℝ (fun x => mem (a x) (z x) m l j) x₀ := by
    intro m
    induction m with
    | zero => exact fun l j => analyticAt_const
    | succ m ih =>
      intro l j
      by_cases h : m < n
      · have h1 := fun x => mem_succ (a x) (z x) ⟨m, h⟩ l j
        simp only at h1
        simp only [h1]
        exact ((hα _).fun_mul (ih l j)).fun_add (hw _ l j)
      · simp only [mem, memory, h, dite_false]
        exact ih l j
  simp only [headOut_eq]
  refine (Finset.analyticAt_fun_sum _ fun l _ => (hs t (.q l)).fun_mul
    ((hα t).fun_mul (hm t l j))).fun_add ?_
  exact (((hΔ t).fun_mul (Finset.analyticAt_fun_sum _ fun l _ => (hs t (.q l)).fun_mul
    (hs t (.k l)))).fun_add hδ).fun_mul (hs t (.v j))

end Analytic

/-! ### The motion of the outputs -/

/-- A differentiable function of a number that does not move does not move. -/
private theorem still_comp {g f : ℝ → ℝ} (hg : DifferentiableAt ℝ g (f 0))
    (hf : HasDerivAt f 0 0) : HasDerivAt (fun s => g (f s)) 0 0 :=
  (hg.hasDerivAt.comp (0 : ℝ) hf).congr_deriv (mul_zero _)

/-- A product of numbers that do not move does not move. -/
private theorem still_mul {f g : ℝ → ℝ} (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 0 0) :
    HasDerivAt (fun s => f s * g s) 0 0 :=
  (hf.fun_mul hg).congr_deriv (by ring)

/-- A sum of numbers that do not move does not move. -/
private theorem still_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ i, HasDerivAt (f i) 0 0) :
    HasDerivAt (fun s => ∑ i, f i s) 0 0 :=
  (HasDerivAt.fun_sum fun i _ => hf i).congr_deriv Finset.sum_const_zero

/-- A product does not move if one factor is zero and does not move. -/
private theorem still_mul_of_zero {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : HasDerivAt g 0 0) (h0 : g 0 = 0) : HasDerivAt (fun s => f s * g s) 0 0 :=
  (hf.hasDerivAt.fun_mul hg).congr_deriv (by rw [h0]; ring)

/-- SiLU is differentiable. -/
private theorem differentiableAt_silu (x : ℝ) : DifferentiableAt ℝ Skips.silu x :=
  (Skips.hasDerivAt_silu x).differentiableAt

omit [DecidableEq K] in
/-- The output of one token does not move if no argument and not `δ` moves. -/
private theorem still_tokenOut {δ : ℝ → ℝ} {z : ℝ → Slot K V → ℝ} (hδ : HasDerivAt δ 0 0)
    (hz : ∀ i, HasDerivAt (fun s => z s i) 0 0) (j : V) :
    HasDerivAt (fun s => tokenOut (δ s) (z s) j) 0 0 := by
  have hs := fun i => still_comp (differentiableAt_silu _) (hz i)
  have hΔ := still_comp (hasDerivAt_softplus _).differentiableAt (hz .b)
  exact still_mul (((still_mul hΔ (still_sum fun l => still_mul (hs (.q l)) (hs (.k l)))).fun_add
    hδ).congr_deriv (add_zero 0)) (hs (.v j))

/-- The memory does not move if no argument and not `a` moves. -/
private theorem still_mem {a : ℝ → ℝ} {z : ℝ → Fin n → Slot K V → ℝ} (ha : HasDerivAt a 0 0)
    (hz : ∀ t i, HasDerivAt (fun s => z s t i) 0 0) (m : ℕ) :
    ∀ l j, HasDerivAt (fun s => mem (a s) (z s) m l j) 0 0 := by
  have hs := fun t i => still_comp (differentiableAt_silu _) (hz t i)
  have hΔ := fun t => still_comp (hasDerivAt_softplus _).differentiableAt (hz t .b)
  induction m with
  | zero => exact fun l j => hasDerivAt_const _ _
  | succ m ih =>
    intro l j
    by_cases h : m < n
    · have h1 := fun s => mem_succ (a s) (z s) ⟨m, h⟩ l j
      simp only at h1
      simp only [h1]
      have h2 : HasDerivAt (fun s => gate (a s) (z s) ⟨m, h⟩) 0 0 :=
        still_comp (g := fun x => Real.exp (-x)) (by fun_prop) (still_mul ha (hΔ ⟨m, h⟩))
      exact ((still_mul h2 (ih l j)).fun_add (still_mul (hΔ ⟨m, h⟩) (still_mul (hs _ (.k l))
        (hs _ (.v j))))).congr_deriv (add_zero 0)
    · simp only [mem, memory, h, dite_false]
      exact ih l j

/-- **The outputs do not move** if no argument and neither `a` nor `δ` moves. -/
theorem hasDerivAt_headOut_zero {a δ : ℝ → ℝ} {z : ℝ → Fin n → Slot K V → ℝ}
    (ha : HasDerivAt a 0 0) (hδ : HasDerivAt δ 0 0)
    (hz : ∀ t i, HasDerivAt (fun s => z s t i) 0 0) (t : Fin n) (j : V) :
    HasDerivAt (fun s => headOut (a s) (δ s) (z s) t j) 0 0 := by
  have hs := fun t i => still_comp (differentiableAt_silu _) (hz t i)
  have hΔ := fun t => still_comp (hasDerivAt_softplus _).differentiableAt (hz t .b)
  have h2 : HasDerivAt (fun s => gate (a s) (z s) t) 0 0 :=
    still_comp (g := fun x => Real.exp (-x)) (by fun_prop) (still_mul ha (hΔ t))
  simp only [headOut_eq]
  exact ((still_sum fun l => still_mul (hs t (.q l)) (still_mul h2 (still_mem ha hz t l j))).fun_add
    (still_tokenOut hδ (hz t) j)).congr_deriv (add_zero 0)

/-- **The first token that writes:** for every token before `t`, let the products of the arguments
of a key and of a value be zero and not move, to first order. Then the output at `t` and its motion
are those of one token. -/
theorem hasDerivAt_headOut_first {a δ : ℝ → ℝ} {z : ℝ → Fin n → Slot K V → ℝ}
    {z' : Fin n → Slot K V → ℝ} (ha : DifferentiableAt ℝ a 0)
    (hz : ∀ t i, HasDerivAt (fun s => z s t i) (z' t i) 0) (t : Fin n)
    (h0 : ∀ r < t, ∀ l j, z 0 r (.k l) * z 0 r (.v j) = 0 ∧
      z' r (.k l) * z 0 r (.v j) + z 0 r (.k l) * z' r (.v j) = 0) (j : V) :
    headOut (a 0) (δ 0) (z 0) t j = tokenOut (δ 0) (z 0 t) j ∧
      ∀ D, HasDerivAt (fun s => headOut (a s) (δ s) (z s) t j) D 0 →
        HasDerivAt (fun s => tokenOut (δ s) (z s t) j) D 0 := by
  have hs : ∀ t i, DifferentiableAt ℝ (fun s => Skips.silu (z s t i)) 0 := fun t i =>
    ((Skips.hasDerivAt_silu _).comp (0 : ℝ) (hz t i)).differentiableAt
  have hσ : ∀ t i, DifferentiableAt ℝ (fun s => Real.sigmoid (z s t i)) 0 := fun t i =>
    ((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (hz t i)).differentiableAt
  have hΔ : ∀ t, DifferentiableAt ℝ (fun s => softplus (z s t .b)) 0 := fun t =>
    ((hasDerivAt_softplus _).comp (0 : ℝ) (hz t .b)).differentiableAt
  have hα : ∀ t, DifferentiableAt ℝ (fun s => gate (a s) (z s) t) 0 := fun t =>
    (ha.fun_mul (hΔ t)).fun_neg.exp
  -- the writes before `t` are zero and do not move
  have hw : ∀ r < t, ∀ l, write (z 0 r) l j = 0 ∧ HasDerivAt (fun s => write (z s r) l j) 0 0 := by
    intro r hr l
    obtain ⟨h1, h2⟩ := h0 r hr l j
    have h3 : ∀ s, write (z s r) l j = softplus (z s r .b) * (Real.sigmoid (z s r (.k l))
        * Real.sigmoid (z s r (.v j))) * (z s r (.k l) * z s r (.v j)) := fun s => by
      rw [write, silu_eq, silu_eq]
      ring
    simp only [h3]
    exact ⟨by rw [h1, mul_zero], still_mul_of_zero ((hΔ r).fun_mul ((hσ r _).fun_mul (hσ r _)))
      (((hz r (.k l)).fun_mul (hz r (.v j))).congr_deriv h2) h1⟩
  -- and so is the memory before `t`
  have hm : ∀ m : ℕ, m ≤ t → ∀ l, mem (a 0) (z 0) m l j = 0 ∧
      HasDerivAt (fun s => mem (a s) (z s) m l j) 0 0 := by
    intro m
    induction m with
    | zero => exact fun _ l => ⟨rfl, hasDerivAt_const _ _⟩
    | succ m ih =>
      intro hmt l
      have hmn : m < n := (Nat.lt_of_succ_le hmt).trans t.2
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hmt) l
      obtain ⟨h3, h4⟩ := hw ⟨m, hmn⟩ (Fin.lt_def.2 hmt) l
      have h5 := fun s => mem_succ (a s) (z s) ⟨m, hmn⟩ l j
      simp only at h5
      simp only [h5]
      exact ⟨by rw [h1, h3, mul_zero, add_zero],
        ((still_mul_of_zero (hα _) h2 h1).fun_add h4).congr_deriv (add_zero 0)⟩
  have h1 := still_sum fun l => still_mul_of_zero (hs t (.q l))
    (still_mul_of_zero (hα t) (hm t le_rfl l).2 (hm t le_rfl l).1)
    (by rw [(hm t le_rfl l).1, mul_zero])
  refine ⟨?_, fun D hD => ?_⟩
  · rw [headOut_eq, Finset.sum_eq_zero fun l _ => ?_, zero_add]
    rw [(hm t le_rfl l).1, mul_zero, mul_zero]
  · refine ((hD.fun_sub h1).congr_deriv (sub_zero D)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    dsimp only
    rw [headOut_eq, add_sub_cancel_left]

/-- **The motion at the second token** if only the number `a` moves, by `a'`: it is `a'` times a
number that is negative if the arguments of the channels are positive. -/
theorem hasDerivAt_headOut_second [Nonempty K] {a δ : ℝ → ℝ} {z : ℝ → Fin n → Slot K V → ℝ} {a' : ℝ}
    {t₀ t₁ : Fin n} (h₀ : (t₀ : ℕ) = 0) (h₁ : (t₁ : ℕ) = 1) (ha : HasDerivAt a a' 0)
    (hδ : HasDerivAt δ 0 0) (hz : ∀ t i, HasDerivAt (fun s => z s t i) 0 0)
    (hpos : ∀ t, t = t₀ ∨ t = t₁ → ∀ i, i ≠ .b → 0 < z 0 t i) (j : V) :
    ∃ m : ℝ, m < 0 ∧ HasDerivAt (fun s => headOut (a s) (δ s) (z s) t₁ j) (a' * m) 0 := by
  have hs := fun t i => still_comp (differentiableAt_silu _) (hz t i)
  have hΔ := fun t => still_comp (hasDerivAt_softplus _).differentiableAt (hz t .b)
  -- the memory before the second token is what the first one has written
  have h2 : ∀ s l, mem (a s) (z s) t₁ l j = write (z s t₀) l j := by
    intro s l
    rw [show (t₁ : ℕ) = t₀ + 1 by omega, mem_succ, h₀]
    exact (congrArg (· + _) (mul_zero _)).trans (zero_add _)
  have h3 : HasDerivAt (fun s => ∑ l, Skips.silu (z s t₁ (.q l)) * write (z s t₀) l j) 0 0 :=
    still_sum fun l => still_mul (hs t₁ (.q l)) (still_mul (hΔ t₀)
      (still_mul (hs t₀ (.k l)) (hs t₀ (.v j))))
  -- the gate of the second token
  have h4 : HasDerivAt (fun s => gate (a s) (z s) t₁)
      (gate (a 0) (z 0) t₁ * -(a' * softplus (z 0 t₁ .b))) 0 := by
    refine ((ha.fun_mul (hΔ t₁)).fun_neg.exp).congr_deriv ?_
    rw [mul_zero, add_zero]
    rfl
  have h5 : ∀ s, headOut (a s) (δ s) (z s) t₁ j = gate (a s) (z s) t₁
      * (∑ l, Skips.silu (z s t₁ (.q l)) * write (z s t₀) l j) + tokenOut (δ s) (z s t₁) j := by
    intro s
    rw [headOut_eq, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun l _ => by rw [h2]; ring)
  simp only [h5]
  have h6 : 0 < ∑ l, Skips.silu (z 0 t₁ (.q l)) * write (z 0 t₀) l j :=
    Finset.sum_pos (fun l _ => mul_pos (silu_pos (hpos _ (.inr rfl) _ (by simp)))
      (mul_pos (softplus_pos _) (mul_pos (silu_pos (hpos _ (.inl rfl) _ (by simp)))
        (silu_pos (hpos _ (.inl rfl) _ (by simp)))))) Finset.univ_nonempty
  refine ⟨-(gate (a 0) (z 0) t₁ * softplus (z 0 t₁ .b)
    * ∑ l, Skips.silu (z 0 t₁ (.q l)) * write (z 0 t₀) l j),
    neg_neg_of_pos (mul_pos (mul_pos (Real.exp_pos _) (softplus_pos _)) h6), ?_⟩
  refine ((h4.fun_mul h3).fun_add (still_tokenOut hδ (hz t₁) j)).congr_deriv ?_
  ring

end LinearHybrid.Mamba2Head
