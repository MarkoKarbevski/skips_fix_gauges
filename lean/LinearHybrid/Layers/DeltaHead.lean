import LinearHybrid.Layers.DeltaOneToken
import LinearHybrid.Memory.ChangeOfBasis

/-!
# One head of the memory of the delta rule

`headOut εq εk α z` are the outputs `o_t` of one head of Gated DeltaNet or Kimi Delta Attention, as
functions of the forget gates `α_t` and of the arguments `z_t` of the other functions (`Slot`).

* `analyticAt_headOut`: they are analytic.
* `hasDerivAt_headOut_zero`: they do not move if no argument and no forget gate moves.
* `hasDerivAt_headOut_first`: if no token before `t` has written, to first order, they move as the
  outputs of one token.
* `hasDerivAt_headOut_second`: their motion at the second token if only a forget gate moves.
-/

namespace LinearHybrid.OneHead

open Matrix

variable {n : ℕ} {K V : Type} [Fintype K] [DecidableEq K]

/-- **The outputs of one head,** for the forget gates `α` and the arguments `z` of the other
functions. -/
noncomputable def headOut (εq εk : ℝ) (α : Fin n → K → ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n)
    (j : V) : ℝ :=
  let q : Fin n → K → ℝ := fun s => unitRow εq fun l => Skips.silu (z s (.q l))
  let k : Fin n → K → ℝ := fun s => unitRow εk fun l => Skips.silu (z s (.k l))
  let u : Fin n → V → ℝ := fun s j => Skips.silu (z s (.v j))
  let β : Fin n → ℝ := fun s => Real.sigmoid (z s .b)
  readout (fun s => deltaRule (β s) (k s) * diagonal (α s)) β q k u t j

/-- The transition of one head. -/
private noncomputable def step (εk : ℝ) (α : Fin n → K → ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n) :
    Matrix K K ℝ :=
  deltaRule (Real.sigmoid (z t .b)) (unitRow εk fun l => Skips.silu (z t (.k l))) * diagonal (α t)

/-- What a token of one head writes. -/
private noncomputable def write (εk : ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n) : Matrix K V ℝ :=
  Real.sigmoid (z t .b) • vecMulVec (unitRow εk fun l => Skips.silu (z t (.k l)))
    fun j => Skips.silu (z t (.v j))

/-- The entries of a transition. -/
private theorem step_apply (εk : ℝ) (α : Fin n → K → ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n)
    (i l : K) : step εk α z t i l = ((1 : Matrix K K ℝ) i l - Real.sigmoid (z t .b)
      * (unitRow εk (fun l => Skips.silu (z t (.k l))) i
        * unitRow εk (fun l => Skips.silu (z t (.k l))) l)) * α t l := by
  rw [step, mul_diagonal]
  rfl

omit [DecidableEq K] in
/-- The entries of what a token writes. -/
private theorem write_apply (εk : ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n) (l : K) (j : V) :
    write εk z t l j = Real.sigmoid (z t .b)
      * (unitRow εk (fun l => Skips.silu (z t (.k l))) l * Skips.silu (z t (.v j))) := rfl

/-- The outputs as finite sums. -/
private theorem headOut_eq (εq εk : ℝ) (α : Fin n → K → ℝ) (z : Fin n → Slot K V → ℝ) (t : Fin n)
    (j : V) : headOut εq εk α z t j
      = ∑ l, unitRow εq (fun l => Skips.silu (z t (.q l))) l
        * memory (step εk α z) (write εk z) (t + 1) l j := rfl

/-- The outputs, split into what the last token reads from the memory before it and what it
writes. -/
private theorem headOut_split (εq εk : ℝ) (α : Fin n → K → ℝ) (z : Fin n → Slot K V → ℝ)
    (t : Fin n) (j : V) : headOut εq εk α z t j
      = ∑ l, unitRow εq (fun l => Skips.silu (z t (.q l))) l
          * ∑ i, step εk α z t l i * memory (step εk α z) (write εk z) t i j
        + tokenOut εq εk (z t) j := by
  have h1 : tokenOut εq εk (z t) j = ∑ l, unitRow εq (fun l => Skips.silu (z t (.q l))) l
      * write εk z t l j := by
    simp only [tokenOut, write_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [headOut_eq, memory_succ, h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [← mul_add]; rfl

/-- What the last token keeps of a row that it reads through its transition without the forget
gates, `q (I - β kᵀ k)`. -/
noncomputable def keptRow (εq εk : ℝ) (z : Slot K V → ℝ) (l : K) : ℝ :=
  unitRow εq (fun l => Skips.silu (z (.q l))) l - Real.sigmoid (z .b)
    * ((unitRow εq fun l => Skips.silu (z (.q l))) ⬝ᵥ (unitRow εk fun l => Skips.silu (z (.k l))))
    * unitRow εk (fun l => Skips.silu (z (.k l))) l

/-! ### The outputs are analytic -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}

/-- `√` is analytic at a positive number. -/
private theorem analyticAt_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

omit [DecidableEq K] in
/-- `‖x‖² + ε` is positive. -/
private theorem dot_add_pos {ε : ℝ} (hε : 0 < ε) (x : K → ℝ) : 0 < x ⬝ᵥ x + ε :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hε

omit [DecidableEq K] in
/-- The map `ν` is analytic. -/
theorem analyticAt_unitRow {ε : ℝ} (hε : 0 < ε) {f : P → K → ℝ}
    (hf : ∀ l, AnalyticAt ℝ (fun x => f x l) x₀) (l : K) :
    AnalyticAt ℝ (fun x => unitRow ε (f x) l) x₀ := by
  have h1 : AnalyticAt ℝ (fun x => f x ⬝ᵥ f x + ε) x₀ :=
    (Finset.analyticAt_fun_sum _ fun i _ => (hf i).fun_mul (hf i)).fun_add analyticAt_const
  have h2 := (analyticAt_sqrt (dot_add_pos hε (f x₀))).comp (f := fun x => f x ⬝ᵥ f x + ε) h1
  exact (h2.inv (Real.sqrt_pos.2 (dot_add_pos hε (f x₀))).ne').fun_mul (hf l)

/-- SiLU of an analytic function. -/
private theorem analyticAt_silu {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => Skips.silu (f x)) x₀ :=
  (Skips.analyticOnNhd_silu _ (Set.mem_univ _)).comp (f := f) hf

omit [DecidableEq K] in
/-- The memory is analytic if the transitions and the writes are. -/
private theorem analyticAt_memory {A : P → Fin n → Matrix K K ℝ} {B : P → Fin n → Matrix K V ℝ}
    (hA : ∀ t i l, AnalyticAt ℝ (fun x => A x t i l) x₀)
    (hB : ∀ t i j, AnalyticAt ℝ (fun x => B x t i j) x₀) (m : ℕ) :
    ∀ i j, AnalyticAt ℝ (fun x => memory (A x) (B x) m i j) x₀ := by
  induction m with
  | zero => exact fun i j => analyticAt_const
  | succ m ih =>
    intro i j
    simp only [memory]
    split_ifs with hm
    · exact (Finset.analyticAt_fun_sum _ fun l _ => (hA ⟨m, hm⟩ i l).fun_mul (ih l j)).fun_add
        (hB ⟨m, hm⟩ i j)
    · exact ih i j

/-- **The outputs of a head are analytic** in the forget gates and in the arguments. -/
theorem analyticAt_headOut {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) {α : P → Fin n → K → ℝ}
    {z : P → Fin n → Slot K V → ℝ} (hα : ∀ t l, AnalyticAt ℝ (fun x => α x t l) x₀)
    (hz : ∀ t i, AnalyticAt ℝ (fun x => z x t i) x₀) (t : Fin n) (j : V) :
    AnalyticAt ℝ (fun x => headOut εq εk (α x) (z x) t j) x₀ := by
  have hq := fun l => analyticAt_unitRow hεq (fun l => analyticAt_silu (hz t (.q l))) l
  have hk := fun t l => analyticAt_unitRow hεk (fun l => analyticAt_silu (hz t (.k l))) l
  have hβ := fun t => (hz t .b).sigmoid'
  simp only [headOut_eq]
  refine Finset.analyticAt_fun_sum _ fun l _ => (hq l).fun_mul
    (analyticAt_memory (fun t i l => ?_) (fun t i j => ?_) _ l j)
  · simp only [step_apply]
    exact (analyticAt_const.fun_sub ((hβ t).fun_mul ((hk t i).fun_mul (hk t l)))).fun_mul (hα t l)
  · exact (hβ t).fun_mul ((hk t i).fun_mul (analyticAt_silu (hz t (.v j))))

omit [DecidableEq K] in
/-- `keptRow` is analytic in the arguments. -/
theorem analyticAt_keptRow {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) {z : P → Slot K V → ℝ}
    (hz : ∀ i, AnalyticAt ℝ (fun x => z x i) x₀) (l : K) :
    AnalyticAt ℝ (fun x => keptRow εq εk (z x) l) x₀ := by
  have hq := fun l => analyticAt_unitRow hεq (fun l => analyticAt_silu (hz (.q l))) l
  have hk := fun l => analyticAt_unitRow hεk (fun l => analyticAt_silu (hz (.k l))) l
  exact (hq l).fun_sub (((hz .b).sigmoid'.fun_mul (Finset.analyticAt_fun_sum _ fun i _ =>
    (hq i).fun_mul (hk i))).fun_mul (hk l))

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
/-- The map `ν` is differentiable along a line. -/
private theorem differentiableAt_unitRow {ε : ℝ} (hε : 0 < ε) {f : ℝ → K → ℝ}
    (hf : ∀ l, DifferentiableAt ℝ (fun s => f s l) 0) (l : K) :
    DifferentiableAt ℝ (fun s => unitRow ε (f s) l) 0 := by
  have h1 : DifferentiableAt ℝ (fun s => f s ⬝ᵥ f s + ε) 0 :=
    (DifferentiableAt.fun_sum fun i _ => (hf i).fun_mul (hf i)).add_const ε
  exact ((h1.sqrt (dot_add_pos hε (f 0)).ne').inv
    (Real.sqrt_pos.2 (dot_add_pos hε (f 0))).ne').fun_mul (hf l)

omit [DecidableEq K] in
/-- The row `ν(x)` does not move if `x` does not move. -/
private theorem still_unitRow {ε : ℝ} (hε : 0 < ε) {f : ℝ → K → ℝ}
    (hf : ∀ l, HasDerivAt (fun s => f s l) 0 0) (l : K) :
    HasDerivAt (fun s => unitRow ε (f s) l) 0 0 := by
  have h1 : HasDerivAt (fun s => f s ⬝ᵥ f s + ε) 0 0 :=
    (still_sum fun i => still_mul (hf i) (hf i)).add_const ε
  have h2 : DifferentiableAt ℝ (fun r => (Real.sqrt r)⁻¹) (f 0 ⬝ᵥ f 0 + ε) :=
    (differentiableAt_id.sqrt (dot_add_pos hε (f 0)).ne').inv
      (Real.sqrt_pos.2 (dot_add_pos hε (f 0))).ne'
  exact still_mul (still_comp (g := fun r => (Real.sqrt r)⁻¹) h2 h1) (hf l)

omit [DecidableEq K] in
/-- The memory does not move if no transition and no write moves. -/
private theorem still_memory {A : ℝ → Fin n → Matrix K K ℝ} {B : ℝ → Fin n → Matrix K V ℝ}
    (hA : ∀ t i l, HasDerivAt (fun s => A s t i l) 0 0)
    (hB : ∀ t i j, HasDerivAt (fun s => B s t i j) 0 0) (m : ℕ) :
    ∀ i j, HasDerivAt (fun s => memory (A s) (B s) m i j) 0 0 := by
  induction m with
  | zero => exact fun i j => hasDerivAt_const _ _
  | succ m ih =>
    intro i j
    simp only [memory]
    split_ifs with hm
    · exact ((still_sum fun l => still_mul (hA ⟨m, hm⟩ i l) (ih l j)).add
        (hB ⟨m, hm⟩ i j)).congr_deriv (add_zero 0)
    · exact ih i j

omit [DecidableEq K] in
/-- If the writes before the token `t` are zero and do not move, the memory before `t` is zero and
does not move. -/
private theorem still_memory_first {A : ℝ → Fin n → Matrix K K ℝ} {B : ℝ → Fin n → Matrix K V ℝ}
    (hA : ∀ t i l, DifferentiableAt ℝ (fun s => A s t i l) 0) {m : ℕ}
    (hB : ∀ t : Fin n, (t : ℕ) < m → ∀ i j, B 0 t i j = 0 ∧ HasDerivAt (fun s => B s t i j) 0 0) :
    memory (A 0) (B 0) m = 0 ∧ ∀ i j, HasDerivAt (fun s => memory (A s) (B s) m i j) 0 0 := by
  have h0 : ∀ r, r ≤ m → memory (A 0) (B 0) r = 0 := fun r hr => memory_eq_zero _ _ fun s hs =>
    Matrix.ext fun i j => (hB s (hs.trans_le hr) i j).1
  refine ⟨h0 m le_rfl, ?_⟩
  induction m with
  | zero => exact fun i j => hasDerivAt_const _ _
  | succ m ih =>
    intro i j
    have h1 := ih (fun t ht => hB t (ht.trans m.lt_succ_self)) fun r hr => h0 r (hr.trans m.le_succ)
    simp only [memory]
    split_ifs with hm
    · refine ((still_sum fun l => still_mul_of_zero (hA ⟨m, hm⟩ i l) (h1 l j) ?_).add
        (hB ⟨m, hm⟩ m.lt_succ_self i j).2).congr_deriv (add_zero 0)
      rw [h0 m m.le_succ, Matrix.zero_apply]
    · exact h1 i j

/-- **The outputs do not move** if no argument and no forget gate moves. -/
theorem hasDerivAt_headOut_zero {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) {α : ℝ → Fin n → K → ℝ}
    {z : ℝ → Fin n → Slot K V → ℝ} (hα : ∀ t l, HasDerivAt (fun s => α s t l) 0 0)
    (hz : ∀ t i, HasDerivAt (fun s => z s t i) 0 0) (t : Fin n) (j : V) :
    HasDerivAt (fun s => headOut εq εk (α s) (z s) t j) 0 0 := by
  have hs := fun t i => still_comp (differentiableAt_silu _) (hz t i)
  have hq := fun l => still_unitRow hεq (fun l => hs t (.q l)) l
  have hk := fun t l => still_unitRow hεk (fun l => hs t (.k l)) l
  have hβ := fun t => still_comp (Real.hasDerivAt_sigmoid _).differentiableAt (hz t .b)
  simp only [headOut_eq]
  refine still_sum fun l => still_mul (hq l)
    (still_memory (fun t i l => ?_) (fun t i j => ?_) _ l j)
  · simp only [step_apply]
    exact still_mul (((still_mul (hβ t) (still_mul (hk t i) (hk t l))).const_sub _).congr_deriv
      neg_zero) (hα t l)
  · exact still_mul (hβ t) (still_mul (hk t i) (hs t (.v j)))

/-- **The first token that writes:** let the keys or the values of every token before `t` be zero
and not move, to first order. Then the output at `t` and its motion are those of one token. -/
theorem hasDerivAt_headOut_first {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk)
    {α : ℝ → Fin n → K → ℝ} {z : ℝ → Fin n → Slot K V → ℝ} {z' : Fin n → Slot K V → ℝ}
    (hα : ∀ t l, DifferentiableAt ℝ (fun s => α s t l) 0)
    (hz : ∀ t i, HasDerivAt (fun s => z s t i) (z' t i) 0) (t : Fin n)
    (h0 : ∀ r < t, (∀ l, z 0 r (.k l) = 0 ∧ z' r (.k l) = 0) ∨
      ∀ j, z 0 r (.v j) = 0 ∧ z' r (.v j) = 0) (j : V) :
    headOut εq εk (α 0) (z 0) t j = tokenOut εq εk (z 0 t) j ∧
      ∀ D, HasDerivAt (fun s => headOut εq εk (α s) (z s) t j) D 0 →
        HasDerivAt (fun s => tokenOut εq εk (z s t) j) D 0 := by
  have hs : ∀ t i, DifferentiableAt ℝ (fun s => Skips.silu (z s t i)) 0 := fun t i =>
    ((Skips.hasDerivAt_silu _).comp (0 : ℝ) (hz t i)).differentiableAt
  have hs0 : ∀ t i, z' t i = 0 → HasDerivAt (fun s => Skips.silu (z s t i)) 0 0 := fun t i hi =>
    still_comp (differentiableAt_silu _) (hi ▸ hz t i)
  have hsilu : Skips.silu 0 = 0 := by rw [silu_eq, zero_mul]
  have hq := fun l => differentiableAt_unitRow hεq (fun l => hs t (.q l)) l
  have hk := fun t l => differentiableAt_unitRow hεk (fun l => hs t (.k l)) l
  have hβ : ∀ t, DifferentiableAt ℝ (fun s => Real.sigmoid (z s t .b)) 0 := fun t =>
    ((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (hz t .b)).differentiableAt
  have hA : ∀ t i l, DifferentiableAt ℝ (fun s => step εk (α s) (z s) t i l) 0 := fun t i l => by
    simp only [step_apply]
    exact ((differentiableAt_const _).fun_sub ((hβ t).fun_mul
      ((hk t i).fun_mul (hk t l)))).fun_mul (hα t l)
  -- the writes before `t` are zero and do not move
  have hB : ∀ r : Fin n, (r : ℕ) < t → ∀ i j,
      write εk (z 0) r i j = 0 ∧ HasDerivAt (fun s => write εk (z s) r i j) 0 0 := by
    intro r hr i j
    simp only [write_apply]
    rcases h0 r hr with h1 | h1
    · have h2 : unitRow εk (fun l => Skips.silu (z 0 r (.k l))) i = 0 := by
        simp only [unitRow, Pi.smul_apply, (h1 i).1, hsilu, smul_zero]
      have h3 := still_unitRow hεk (fun l => hs0 r (.k l) (h1 l).2) i
      refine ⟨by rw [h2, zero_mul, mul_zero], still_mul_of_zero (hβ r) ?_ (by rw [h2, zero_mul])⟩
      simpa only [mul_comm] using still_mul_of_zero (hs r (.v j)) h3 h2
    · have h2 : Skips.silu (z 0 r (.v j)) = 0 := by rw [(h1 j).1, hsilu]
      exact ⟨by rw [h2, mul_zero, mul_zero], still_mul_of_zero (hβ r)
        (still_mul_of_zero (hk r i) (hs0 r (.v j) (h1 j).2) h2) (by rw [h2, mul_zero])⟩
  obtain ⟨hM, hM'⟩ := still_memory_first (A := fun s => step εk (α s) (z s))
    (B := fun s => write εk (z s)) hA hB
  -- the part of the output that reads the memory before `t`
  have h1 : ∀ l, HasDerivAt (fun s => ∑ i, step εk (α s) (z s) t l i
      * memory (step εk (α s) (z s)) (write εk (z s)) t i j) 0 0 := fun l =>
    still_sum fun i => still_mul_of_zero (hA t l i) (hM' i j) (by rw [hM, Matrix.zero_apply])
  have h2 := still_sum fun l => still_mul_of_zero (hq l) (h1 l)
    (Finset.sum_eq_zero fun i _ => by rw [hM, Matrix.zero_apply, mul_zero])
  refine ⟨?_, fun D hD => ?_⟩
  · rw [headOut_split, hM]
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  · refine ((hD.fun_sub h2).congr_deriv (sub_zero D)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    dsimp only
    rw [headOut_split, add_sub_cancel_left]

/-- The output of the second token. -/
private theorem headOut_second (εq εk : ℝ) (α : Fin n → K → ℝ) (z : Fin n → Slot K V → ℝ)
    {t₀ t₁ : Fin n} (h₀ : (t₀ : ℕ) = 0) (h₁ : (t₁ : ℕ) = 1) (j : V) :
    headOut εq εk α z t₁ j = ∑ l, keptRow εq εk (z t₁) l * α t₁ l * write εk z t₀ l j
      + tokenOut εq εk (z t₁) j := by
  have h2 : memory (step εk α z) (write εk z) t₁ = write εk z t₀ := by
    rw [show (t₁ : ℕ) = t₀ + 1 by omega]
    exact memory_succ_of_first _ _ _ fun s hs => absurd (Fin.lt_def.1 hs) (by omega)
  rw [headOut_split, h2]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [step_apply, keptRow, dotProduct]
  have h3 : ∀ l, (1 : Matrix K K ℝ) l i = if l = i then 1 else 0 := fun l => Matrix.one_apply
  simp only [h3, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, ite_mul,
    mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_assoc]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

/-- **The motion at the second token** if no argument moves, and the forget gates of the second
token move by `α'`. -/
theorem hasDerivAt_headOut_second {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk)
    {α : ℝ → Fin n → K → ℝ} {z : ℝ → Fin n → Slot K V → ℝ} {α' : K → ℝ} {t₀ t₁ : Fin n}
    (h₀ : (t₀ : ℕ) = 0) (h₁ : (t₁ : ℕ) = 1) (hα : ∀ l, HasDerivAt (fun s => α s t₁ l) (α' l) 0)
    (hz : ∀ t i, HasDerivAt (fun s => z s t i) 0 0) (j : V) :
    HasDerivAt (fun s => headOut εq εk (α s) (z s) t₁ j)
      (∑ l, keptRow εq εk (z 0 t₁) l * α' l * (Real.sigmoid (z 0 t₀ .b)
        * (unitRow εk (fun l => Skips.silu (z 0 t₀ (.k l))) l
          * Skips.silu (z 0 t₀ (.v j))))) 0 := by
  have hs := fun t i => still_comp (differentiableAt_silu _) (hz t i)
  have hq := fun t l => still_unitRow hεq (fun l => hs t (.q l)) l
  have hk := fun t l => still_unitRow hεk (fun l => hs t (.k l)) l
  have hβ := fun t => still_comp (Real.hasDerivAt_sigmoid _).differentiableAt (hz t .b)
  have hqk := fun t => still_sum fun l => still_mul (hq t l) (hk t l)
  have hc : ∀ l, HasDerivAt (fun s => keptRow εq εk (z s t₁) l) 0 0 := fun l =>
    ((hq t₁ l).fun_sub (still_mul (still_mul (hβ t₁) (hqk t₁)) (hk t₁ l))).congr_deriv (sub_zero 0)
  have hw : ∀ l, HasDerivAt (fun s => write εk (z s) t₀ l j) 0 0 := fun l =>
    still_mul (hβ t₀) (still_mul (hk t₀ l) (hs t₀ (.v j)))
  have ho : HasDerivAt (fun s => tokenOut εq εk (z s t₁) j) 0 0 :=
    still_mul (still_mul (hβ t₁) (hqk t₁)) (hs t₁ (.v j))
  simp only [headOut_second εq εk _ _ h₀ h₁]
  refine ((HasDerivAt.fun_sum fun l _ => ((hc l).fun_mul (hα l)).fun_mul (hw l)).add ho).congr_deriv
    ?_
  rw [add_zero]
  exact Finset.sum_congr rfl fun l _ => by rw [write_apply]; ring

end LinearHybrid.OneHead
