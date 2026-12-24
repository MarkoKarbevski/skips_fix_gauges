import SkipsLean.PositionDepth.FreeWeights
import SkipsLean.PositionDepth.GenericWeights
import SkipsLean.EqualRows.FreeFamily

/-!
# The derivative of an attention block with a position kernel is invertible at some hidden state

The statement of `DepthMixed/AttentionInvertible.lean` with a kernel and a bias. The proof there
uses that the score matrix is symmetric, which a kernel breaks. Here the queries are multiplied by
`λ`: the determinant of the derivative of the block in its input is a polynomial in `λ` whose
coefficients are polynomials in the hidden state and the attention weights. If it vanished for all
large `λ` and all hidden states, it would vanish with free attention weights
(`freeFamily_pairWeights`), also when every token gives all its weight to itself. There the block is
`n ↦ n ∑_i W_{V,i} W_{O,i}`, which is invertible when `∑_i W_{V,i} W_{O,i}` is.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d : Type*} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### Laurent polynomials in `λ` with analytic coefficients -/

/-- Helper: `f(λ, p) = ∑_a λ^a ψ_a(p)` for `λ > 0` and `p ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_ai {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Set Z)
    (f : ℝ → Z → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → ℝ), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ p ∈ D, f lam p = ∑ a ∈ S, lam ^ a * ψ a p

section Laurent

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}

private theorem isLaurent_const_ai (c : ℝ) : IsLaurent_ai D fun _ _ => c :=
  ⟨{0}, fun _ _ => c, fun _ _ => analyticOnNhd_const, fun lam _ p _ => by simp⟩

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_ai.add {f g : ℝ → Z → ℝ} (hf : IsLaurent_ai D f)
    (hg : IsLaurent_ai D g) : IsLaurent_ai D fun lam p => f lam p + g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a p => (if a ∈ S then ψ a p else 0) + (if a ∈ S' then ψ' a p else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl p hp => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: products of two Laurent polynomials. -/
private theorem IsLaurent_ai.mul {f g : ℝ → Z → ℝ} (hf : IsLaurent_ai D f)
    (hg : IsLaurent_ai D g) : IsLaurent_ai D fun lam p => f lam p * g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c p => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, ψ q.1 p * ψ' q.2 p,
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl p hp => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact (hψ _ h1.1).mul (hψ' _ h1.2)
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← (Finset.mem_filter.1 hq).2, zpow_add₀ hl.ne']
    ring

private theorem isLaurent_sum_ai {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_ai D (f i)) : IsLaurent_ai D fun lam p => ∑ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_ai (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem isLaurent_prod_ai {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_ai D (f i)) : IsLaurent_ai D fun lam p => ∏ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_ai (D := D) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: the determinant of a matrix of Laurent polynomials. -/
private theorem isLaurent_det_ai {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Z → Matrix n n ℝ} (hM : ∀ i j, IsLaurent_ai D fun lam p => M lam p i j) :
    IsLaurent_ai D fun lam p => (M lam p).det := by
  simp only [Matrix.det_apply']
  exact isLaurent_sum_ai _ fun σ _ => (isLaurent_const_ai _).mul
    (isLaurent_prod_ai _ fun i _ => hM (σ i) i)

end Laurent

/-! ### Weights given by their entries off the diagonal -/

section Weights

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type}

/-- Helper: the rows of `offWeights` sum to `1`. -/
private theorem offWeights_row_sum_ai (y : H → OffDiag sees → ℝ) (i : H) (t : T) :
    ∑ s, offWeights sees y i t s = 1 := by
  -- the entries off the diagonal in row `t`, as a sum over all pairs
  have h1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0)
      = ∑ s, if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0 := by
    let G : T × T → ℝ := fun q =>
      if h : q.1 ≠ q.2 ∧ sees q.1 q.2 then (if q.1 = t then y i ⟨q, h⟩ else 0) else 0
    have e1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) = ∑ p : OffDiag sees, G p.1 :=
      Finset.sum_congr rfl fun p _ => by
        show _ = dite _ _ _
        rw [dite_eq_left p.2]
    have e2 : ∑ p : OffDiag sees, G p.1
        = ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q :=
      (Finset.sum_subtype _ (fun q => by simp) G).symm
    have e3 : ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q
        = ∑ q, G q := by
      refine Finset.sum_filter_of_ne fun q _ hq => ?_
      by_contra h
      exact hq (dite_eq_right h)
    rw [e1, e2, e3, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [G, ite_true]
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [G, hr, ite_false, dite_eq_ite, ite_self]
    · exact fun h => absurd (Finset.mem_univ t) h
  have h2 : ∀ s, offWeights sees y i t s
      = (if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0)
        + if s = t then 1 - ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) else 0 := by
    intro s
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h : t = s
    · subst h
      simp
    · by_cases h' : sees t s
      · simp [h, h', Ne.symm h]
      · simp [h, h', Ne.symm h]
  simp only [h2]
  rw [Finset.sum_add_distrib, ← h1, Finset.sum_ite_eq' Finset.univ t]
  simp

/-- Helper: a matrix with row sums `1` that is `0` at the pairs that the mask excludes is
`offWeights` of its entries off the diagonal. -/
private theorem offWeights_eq_ai (P : H → Matrix T T ℝ) (h1 : ∀ i t, ∑ s, P i t s = 1)
    (h0 : ∀ i t s, ¬ sees t s → P i t s = 0) (i : H) :
    offWeights sees (fun i p => P i p.1.1 p.1.2) i = P i := by
  have hoff : ∀ t s, t ≠ s → offWeights sees (fun i p => P i p.1.1 p.1.2) i t s = P i t s := by
    intro t s h
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h' : sees t s
    · simp [h, h']
    · simp [h, h', h0 i t s h']
  ext t s
  by_cases h : t = s
  · subst h
    -- both rows sum to `1`, and they agree off the diagonal
    have e1 := offWeights_row_sum_ai (sees := sees) (fun i p => P i p.1.1 p.1.2) i t
    have e2 := h1 i t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at e1 e2
    rw [Finset.sum_congr rfl fun s hs => hoff t s (Finset.ne_of_mem_erase hs).symm] at e1
    linarith
  · exact hoff t s h

/-- Helper: at `y = 0` every token puts all its weight on itself. -/
private theorem offWeights_zero_ai (i : H) :
    offWeights sees (0 : H → OffDiag sees → ℝ) i = 1 := by
  ext t s
  unfold offWeights
  rw [Matrix.of_apply]
  by_cases h : t = s
  · subst h
    simp
  · by_cases h' : sees t s
    · simp [h, h', Matrix.one_apply_ne h]
    · simp [h, h', Matrix.one_apply_ne h]

/-- Helper: the attention weights of the scores `Z_i` are `offWeights` of their entries off the
diagonal. -/
private theorem attnWeights_eq_ai (hrefl : ∀ t, sees t t) (Z : H → Matrix T T ℝ) :
    offWeights sees (fun i p => attnWeights sees (Z i) p.1.1 p.1.2)
      = fun i => attnWeights sees (Z i) := by
  funext i
  refine offWeights_eq_ai (fun i => attnWeights sees (Z i)) (fun i t => ?_) (fun i t s h => ?_) i
  · have hpos : 0 < ∑ r, if sees t r then Real.exp (Z i t r) else 0 :=
      Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
        ⟨t, Finset.mem_univ t, by rw [ite_eq_left (hrefl t)]; positivity⟩
    refine Eq.trans ?_ (div_self hpos.ne')
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [attnWeights, Matrix.of_apply]
    split_ifs <;> simp
  · simp [attnWeights, h]

end Weights

/-! ### Analytic functions with values in matrices -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- An entry of an analytic matrix-valued function is analytic. -/
private theorem anEntry_ai {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : AnalyticAt ℝ M p) (i : m) (j : n) : AnalyticAt ℝ (fun q => M q i j) p :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

/-- A matrix-valued function with analytic entries is analytic. -/
private theorem anMk_ai {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun q => M q i j) p) : AnalyticAt ℝ M p :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j

private theorem anConst_ai {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    AnalyticAt ℝ (fun _ : P => M) p := analyticAt_const

private theorem anMul_ai {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {M : P → Matrix m n ℝ} {N : P → Matrix n o ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q * N q) p :=
  anMk_ai fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (anEntry_ai hM i k).fun_mul (anEntry_ai hN k j)

private theorem anAdd_ai {m n : Type*} [Fintype m] [Fintype n] {M N : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q + N q) p :=
  anMk_ai fun i j => (anEntry_ai hM i j).fun_add (anEntry_ai hN i j)

private theorem anSum_ai {H m n : Type*} [Fintype H] [Fintype m] [Fintype n]
    {M : H → P → Matrix m n ℝ} (hM : ∀ i, AnalyticAt ℝ (M i) p) :
    AnalyticAt ℝ (fun q => ∑ i, M i q) p :=
  anMk_ai fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => anEntry_ai (hM k) i j

private theorem anWeightDot_ai {M N : P → Matrix T T ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => weightDot (M q) (N q)) p :=
  anMk_ai fun t s => (anEntry_ai hM t s).fun_mul ((anEntry_ai hN t s).fun_sub
    (Finset.analyticAt_fun_sum _ fun r _ => (anEntry_ai hM t r).fun_mul (anEntry_ai hN t r)))

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

/-- Helper: `offWeights` is analytic (affine) in `y`. -/
private theorem anOffWeights_ai {y : P → H → OffDiag sees → ℝ} (hy : AnalyticAt ℝ y p) (i : H) :
    AnalyticAt ℝ (fun q => offWeights sees (y q) i) p := by
  have h1 : ∀ r, AnalyticAt ℝ (fun q => y q i r) p := fun r =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hy i) r
  refine anMk_ai fun t s => ?_
  simp only [offWeights, Matrix.of_apply]
  by_cases h : t ≠ s ∧ sees t s
  · simp only [dite_eq_left h]
    exact h1 _
  · simp only [dite_eq_right h]
    by_cases h' : t = s
    · simp only [ite_eq_left h']
      refine analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun r _ => ?_)
      by_cases h2 : r.1.1 = t
      · simp only [ite_eq_left h2]
        exact h1 r
      · simp only [ite_eq_right h2]
        exact analyticAt_const
    · simp only [ite_eq_right h']
      exact analyticAt_const

end Analytic

/-! ### The derivative of the block -/

section Derivative

variable {sees : T → T → Prop} [DecidableRel sees]

omit [Fintype T] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_ai {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_ai {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights_ai {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
    (hZ : HasDerivAt Z Z' τ) :
    HasDerivAt (fun s => attnWeights sees (Z s)) (weightDot (attnWeights sees (Z τ)) Z') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  by_cases hts : sees t s
  swap
  · have h0 : ∀ y : Matrix T T ℝ, attnWeights sees y t s = 0 := fun y => by
      simp [attnWeights, hts]
    show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
      (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
    simp only [h0, zero_mul]
    exact hasDerivAt_const _ _
  -- numerator and denominator
  have hentry : ∀ r, HasDerivAt (fun σ => Z σ t r) (Z' t r) τ := fun r =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hZ t) r
  have hterm : ∀ r, HasDerivAt (fun σ => if sees t r then Real.exp (Z σ t r) else 0)
      (if sees t r then Real.exp (Z τ t r) * Z' t r else 0) τ := by
    intro r
    by_cases hr : sees t r
    · simp only [hr, ite_true]
      exact (hentry r).exp
    · simp only [hr, ite_false]
      exact hasDerivAt_const _ _
  have hS := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => hterm r
  have hpos : 0 < ∑ r, if sees t r then Real.exp (Z τ t r) else 0 :=
    Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
      ⟨s, Finset.mem_univ s, by rw [ite_eq_left hts]; positivity⟩
  have hq := (hentry s).exp.div hS hpos.ne'
  have hfun : (fun σ => attnWeights sees (Z σ) t s)
      = fun σ => Real.exp (Z σ t s) / ∑ r, if sees t r then Real.exp (Z σ t r) else 0 := by
    funext σ
    simp [attnWeights, hts]
  show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
    (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
  rw [hfun]
  refine hq.congr_deriv ?_
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ r, if sees t r then Real.exp (Z τ t r) else 0 := ⟨_, rfl⟩
  have hsum : ∑ r, attnWeights sees (Z τ) t r * Z' t r
      = (∑ r, if sees t r then Real.exp (Z τ t r) * Z' t r else 0) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : sees t r
    · simp only [attnWeights, Matrix.of_apply, hr, ite_true, ← hD]
      ring
    · simp [attnWeights, hr]
  have hP : attnWeights sees (Z τ) t s = Real.exp (Z τ t s) / D := by
    simp only [attnWeights, Matrix.of_apply, hts, ite_true, ← hD]
  rw [hsum, hP, ← hD]
  have hD0 : D ≠ 0 := by rw [hD]; exact hpos.ne'
  field_simp

omit [DecidableEq d] in
/-- Helper: a score is bilinear in the two rows, so its derivative along `n + τ u` is
`pairScoreDot`; the bias is constant. -/
private theorem hasDerivAt_pairScores_ai {H : Type} (Γ : H → T → T → Matrix d d ℝ)
    (b : H → T → T → ℝ) (n u : Matrix T d ℝ) (i : H) :
    HasDerivAt (fun τ : ℝ => pairScores (Γ i) (b i) (n + τ • u))
      (pairScoreDot Γ (fun _ _ _ => 0) u n i) 0 := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  -- a polynomial of degree 2 in `τ`
  have h1 : ∀ τ : ℝ, pairScores (Γ i) (b i) (n + τ • u) t s
      = (n t ᵥ* Γ i t s) ⬝ᵥ n s + b i t s
        + τ * ((u t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ u s)
        + τ ^ 2 * ((u t ᵥ* Γ i t s) ⬝ᵥ u s) := by
    intro τ
    show ((n t + τ • u t) ᵥ* Γ i t s) ⬝ᵥ (n s + τ • u s) + b i t s = _
    simp only [Matrix.add_vecMul, Matrix.smul_vecMul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const
    ((u t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ u s)).const_add
      ((n t ᵥ* Γ i t s) ⬝ᵥ n s + b i t s)).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((u t ᵥ* Γ i t s) ⬝ᵥ u s)))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall h1)
  show _ = (u t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ u s
    + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s
  rw [Matrix.vecMul_zero, zero_dotProduct]
  norm_num

omit [DecidableEq d] in
/-- Helper: the derivative of the output of the heads along `n + τ u` is `pairHeadsDot`. -/
private theorem hasDerivAt_headsOut_ai {H : Type} [Fintype H] (Γ : H → T → T → Matrix d d ℝ)
    (b : H → T → T → ℝ) (C : H → Matrix d d ℝ) (n u : Matrix T d ℝ) :
    HasDerivAt (fun τ : ℝ => headsOut C (pairWeights sees Γ b (n + τ • u)) (n + τ • u))
      (pairHeadsDot Γ C (fun _ _ _ => 0) (fun _ => 0) (pairWeights sees Γ b n) u n) 0 := by
  unfold headsOut pairHeadsDot
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hP := hasDerivAt_attnWeights_ai (sees := sees) (hasDerivAt_pairScores_ai Γ b n u i)
  have h := hasDerivAt_matMul_ai (hasDerivAt_matMul_ai hP (hasDerivAt_line_ai n u))
    (hasDerivAt_const (0 : ℝ) (C i))
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  rw [Matrix.add_mul]
  rfl

end Derivative

/-! ### The derivative with free weights -/

section Free

/-- Helper: `weightDot` is linear in the derivative of the scores. -/
private theorem weightDot_add_ai (P Q Q' : Matrix T T ℝ) :
    weightDot P (Q + Q') = weightDot P Q + weightDot P Q' := by
  ext t s
  show P t s * (Q t s + Q' t s - ∑ r, P t r * (Q t r + Q' t r))
    = P t s * (Q t s - ∑ r, P t r * Q t r) + P t s * (Q' t s - ∑ r, P t r * Q' t r)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private theorem weightDot_smul_ai (c : ℝ) (P Q : Matrix T T ℝ) :
    weightDot P (c • Q) = c • weightDot P Q := by
  ext t s
  show P t s * (c * Q t s - ∑ r, P t r * (c * Q t r)) = c * (P t s * (Q t s - ∑ r, P t r * Q t r))
  have h : ∑ r, P t r * (c * Q t r) = c * ∑ r, P t r * Q t r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h]
  ring

/-- Helper: the derivative of the heads with the weights `π`, without the part that comes from the
scores. -/
private def dotA_ai {H : Type} [Fintype H] (C : H → Matrix d d ℝ) (π : H → Matrix T T ℝ)
    (u : Matrix T d ℝ) : Matrix T d ℝ :=
  ∑ i, π i * u * C i

/-- Helper: the part of the derivative that comes from the scores. -/
private def dotB_ai {H : Type} [Fintype H] (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (π : H → Matrix T T ℝ) (u n : Matrix T d ℝ) : Matrix T d ℝ :=
  ∑ i, weightDot (π i) (pairScoreDot Γ (fun _ _ _ => 0) u n i) * n * C i

omit [DecidableEq d] in
/-- Helper: with the scores multiplied by `λ` the derivative is affine in `λ`. -/
private theorem pairHeadsDot_eq_ai {H : Type} [Fintype H] (lam : ℝ)
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ) (π : H → Matrix T T ℝ)
    (u n : Matrix T d ℝ) :
    pairHeadsDot (fun i t s => lam • Γ i t s) C (fun _ _ _ => 0) (fun _ => 0) π u n
      = dotA_ai C π u + lam • dotB_ai Γ C π u n := by
  have h1 : ∀ i, pairScoreDot (fun i t s => lam • Γ i t s) (fun _ _ _ => 0) u n i
      = lam • pairScoreDot Γ (fun _ _ _ => 0) u n i := by
    intro i
    ext t s
    show (u t ᵥ* (lam • Γ i t s)) ⬝ᵥ n s + (n t ᵥ* (lam • Γ i t s)) ⬝ᵥ u s
        + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s
      = lam * ((u t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ u s
        + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s)
    simp only [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, Matrix.vecMul_zero,
      zero_dotProduct]
    ring
  unfold pairHeadsDot dotA_ai dotB_ai
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, weightDot_smul_ai, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_zero, add_zero, add_comm]

/-- Helper: the derivative of the heads with the weights `π` as a linear map of the direction. -/
private noncomputable def dotLin_ai {H : Type} [Fintype H] (Γ : H → T → T → Matrix d d ℝ)
    (C : H → Matrix d d ℝ) (π : H → Matrix T T ℝ) (n : Matrix T d ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ where
  toFun u := pairHeadsDot Γ C (fun _ _ _ => 0) (fun _ => 0) π u n
  map_add' u v := by
    have h1 : ∀ i, pairScoreDot Γ (fun _ _ _ => 0) (u + v) n i
        = pairScoreDot Γ (fun _ _ _ => 0) u n i + pairScoreDot Γ (fun _ _ _ => 0) v n i := by
      intro i
      ext t s
      show ((u t + v t) ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ (u s + v s)
          + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s
        = ((u t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ u s
            + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s)
          + ((v t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ v s
            + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s)
      simp only [Matrix.add_vecMul, add_dotProduct, dotProduct_add, Matrix.vecMul_zero,
        zero_dotProduct]
      ring
    unfold pairHeadsDot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, weightDot_add_ai]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, add_zero]
    abel
  map_smul' c u := by
    have h1 : ∀ i, pairScoreDot Γ (fun _ _ _ => 0) (c • u) n i
        = c • pairScoreDot Γ (fun _ _ _ => 0) u n i := by
      intro i
      ext t s
      show ((c • u t) ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ (c • u s)
          + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s
        = c * ((u t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ u s
          + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s)
      simp only [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Matrix.vecMul_zero, zero_dotProduct]
      ring
    show pairHeadsDot Γ C (fun _ _ _ => 0) (fun _ => 0) π (c • u) n
      = c • pairHeadsDot Γ C (fun _ _ _ => 0) (fun _ => 0) π u n
    unfold pairHeadsDot
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, weightDot_smul_ai]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, add_zero, smul_add]

omit [DecidableEq d] in
/-- Helper: the determinant of the derivative with free weights `y` is a Laurent polynomial in `λ`
whose coefficients are analytic in the hidden state and in `y`. -/
private theorem isLaurent_det_dotLin_ai [DecidableEq T] (sees : T → T → Prop) [DecidableRel sees]
    {H : Type} [Fintype H] (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ) :
    IsLaurent_ai (Set.univ : Set (Matrix T d ℝ × (H → OffDiag sees → ℝ))) fun lam p =>
      LinearMap.det (dotLin_ai (fun i t s => lam • Γ i t s) C (offWeights sees p.2) p.1) := by
  classical
  let β := Module.finBasis ℝ (Matrix T d ℝ)
  simp only [← LinearMap.det_toMatrix β]
  refine isLaurent_det_ai fun i j => ?_
  -- an entry is `A + λ B`
  let l : Matrix T d ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (β.coord i)
  have hπ : ∀ (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) k, AnalyticAt ℝ
      (fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) => offWeights sees p.2 k) p := fun p k =>
    anOffWeights_ai (y := fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) => p.2) analyticAt_snd k
  have hn : ∀ p : Matrix T d ℝ × (H → OffDiag sees → ℝ), AnalyticAt ℝ
      (fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) => p.1) p := fun p => analyticAt_fst
  have hA : ∀ p : Matrix T d ℝ × (H → OffDiag sees → ℝ), AnalyticAt ℝ
      (fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        dotA_ai C (offWeights sees p.2) (β j)) p := fun p =>
    anSum_ai fun k => anMul_ai (anMul_ai (hπ p k) (anConst_ai _)) (anConst_ai _)
  have hS : ∀ (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) k, AnalyticAt ℝ
      (fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        pairScoreDot Γ (fun _ _ _ => 0) (β j) p.1 k) p := fun p k => by
    have hc : ∀ t (G : Matrix d d ℝ) (a : d), AnalyticAt ℝ
        (fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) => (p.1 t ᵥ* G) a) p := fun t G a =>
      Finset.analyticAt_fun_sum _ fun r _ => (anEntry_ai (hn p) t r).fun_mul analyticAt_const
    exact anMk_ai fun t s => ((Finset.analyticAt_fun_sum _ fun a _ =>
      analyticAt_const.fun_mul (anEntry_ai (hn p) s a)).fun_add
        (Finset.analyticAt_fun_sum _ fun a _ => (hc t _ a).fun_mul analyticAt_const)).fun_add
          (Finset.analyticAt_fun_sum _ fun a _ => (hc t _ a).fun_mul (anEntry_ai (hn p) s a))
  have hB : ∀ p : Matrix T d ℝ × (H → OffDiag sees → ℝ), AnalyticAt ℝ
      (fun p : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        dotB_ai Γ C (offWeights sees p.2) (β j) p.1) p := fun p =>
    anSum_ai fun k => anMul_ai (anMul_ai (anWeightDot_ai (hπ p k) (hS p k)) (hn p)) (anConst_ai _)
  refine ⟨{0, 1}, fun a p => if a = 0 then l (dotA_ai C (offWeights sees p.2) (β j))
    else l (dotB_ai Γ C (offWeights sees p.2) (β j) p.1), fun a _ => ?_, fun lam _ p _ => ?_⟩
  · by_cases ha : a = 0
    · simp only [ha, ite_true]
      exact fun p _ => (l.analyticAt _).comp (hA p)
    · simp only [ha, ite_false]
      exact fun p _ => (l.analyticAt _).comp (hB p)
  · beta_reduce
    rw [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1), LinearMap.toMatrix_apply]
    show l (pairHeadsDot (fun i t s => lam • Γ i t s) C (fun _ _ _ => 0) (fun _ => 0)
      (offWeights sees p.2) (β j) p.1) = _
    rw [pairHeadsDot_eq_ai, map_add, map_smul]
    simp

/-- Helper: when every token gives all its weight to itself and the `C_i` add up to `1`, the
derivative is the identity. -/
private theorem dotLin_zero_ai [DecidableEq T] (sees : T → T → Prop) [DecidableRel sees]
    {H : Type} [Fintype H] (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (hC : ∑ i, C i = 1) (n : Matrix T d ℝ) :
    dotLin_ai Γ C (offWeights sees (0 : H → OffDiag sees → ℝ)) n = LinearMap.id := by
  refine LinearMap.ext fun u => ?_
  have hw : ∀ Q : Matrix T T ℝ, weightDot (1 : Matrix T T ℝ) Q = 0 := by
    intro Q
    ext t s
    show (1 : Matrix T T ℝ) t s * (Q t s - ∑ r, (1 : Matrix T T ℝ) t r * Q t r) = 0
    by_cases h : t = s
    · subst h
      simp [Matrix.one_apply]
    · rw [Matrix.one_apply_ne h, zero_mul]
  show pairHeadsDot Γ C (fun _ _ _ => 0) (fun _ => 0) _ u n = u
  simp only [pairHeadsDot, offWeights_zero_ai, hw, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_zero,
    zero_add, add_zero]
  rw [← Matrix.mul_sum, hC, Matrix.mul_one]

end Free

/-- Helper: values and outputs of the heads with `∑_i W_{V,i} W_{O,i} = 1`. -/
private theorem exists_values_ai (H dh : Type) [Fintype H] [Fintype dh]
    (hW : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∃ (WV : H → Matrix d dh ℝ) (WO : H → Matrix dh d ℝ), ∑ i, WV i * WO i = 1 := by
  classical
  -- `d` embeds in the pairs (head, column)
  obtain ⟨f⟩ : Nonempty (d ↪ H × dh) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod]; exact hW)
  let WV : H → Matrix d dh ℝ := fun i => Matrix.of fun a k => if f a = (i, k) then 1 else 0
  refine ⟨WV, fun i => (WV i)ᵀ, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  have h1 : ∀ i, (WV i * (WV i)ᵀ) a b
      = ∑ k, if f a = (i, k) then (if f b = (i, k) then (1 : ℝ) else 0) else 0 := by
    intro i
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (if f a = (i, k) then (1 : ℝ) else 0) * (if f b = (i, k) then (1 : ℝ) else 0) = _
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    ← Fintype.sum_prod_type (f := fun p : H × dh =>
      if f a = p then (if f b = p then (1 : ℝ) else 0) else 0),
    Finset.sum_ite_eq, Matrix.one_apply]
  simp only [Finset.mem_univ, ite_true, f.injective.eq_iff, eq_comm]

omit [DecidableEq d] in
/-- Helper: the block is differentiable. -/
private theorem differentiable_block_ai (sees : T → T → Prop) [DecidableRel sees] {H : Type}
    [Fintype H] (Γ : H → T → T → Matrix d d ℝ) (b : H → T → T → ℝ) (C : H → Matrix d d ℝ) :
    Differentiable ℝ (fun n : Matrix T d ℝ => headsOut C (pairWeights sees Γ b n) n) := by
  intro n
  have hn : AnalyticAt ℝ (fun n : Matrix T d ℝ => n) n := analyticAt_id
  have hZ : ∀ i, AnalyticAt ℝ (fun n : Matrix T d ℝ => pairScores (Γ i) (b i) n) n := fun i =>
    anMk_ai fun t s => (Finset.analyticAt_fun_sum _ fun a _ =>
      (Finset.analyticAt_fun_sum _ fun r _ =>
        (anEntry_ai hn t r).fun_mul analyticAt_const).fun_mul (anEntry_ai hn s a)).fun_add
          analyticAt_const
  have hP : ∀ i, AnalyticAt ℝ (fun n : Matrix T d ℝ => pairWeights sees Γ b n i) n := fun i =>
    (analyticOnNhd_attnWeights (T := T) sees _ (Set.mem_univ _)).comp (hZ i)
  have h : AnalyticAt ℝ (fun n : Matrix T d ℝ => headsOut C (pairWeights sees Γ b n) n) n :=
    anSum_ai fun i => anMul_ai (anMul_ai (hP i) hn) (anConst_ai _)
  exact h.differentiableAt

/-- **An attention block with a kernel, a bias and an invertible derivative.** Let `d ≥ 2`, let the
heads have total width at least `d`, let every token see itself, and let the kernel not vanish at
any two different tokens. Then there are weights and a hidden state at which the derivative of the
block is injective. -/
theorem exists_injective_fderiv_attentionPosBlock (sees : T → T → Prop) [DecidableRel sees]
    (hrefl : ∀ t, sees t t) (H dh : Type) [Fintype H] [Fintype dh]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (hK : ∀ t s, t ≠ s → K t s ≠ 0)
    (hd : 2 ≤ Fintype.card d) (hW : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∃ (WQ WK WV : H → Matrix d dh ℝ) (WO : H → Matrix dh d ℝ) (n : Matrix T d ℝ),
      Function.Injective (fderiv ℝ (attentionPosBlock sees K b WQ WK WV WO) n) := by
  classical
  have hdh : 0 < Fintype.card dh := Nat.pos_of_ne_zero fun h => by rw [h] at hW; omega
  have : Nonempty dh := Fintype.card_pos_iff.1 hdh
  -- generic queries and keys, and values and outputs with the sum `1`
  obtain ⟨x, hx⟩ := (ae_linearIndependent_kernelProd (H := H) hd K hK).exists
  obtain ⟨Q, hQ⟩ : ∃ Q : H → Matrix d dh ℝ, Q = fun i => Matrix.of fun a k => x (0, i, k, a) :=
    ⟨_, rfl⟩
  obtain ⟨Km, hKm⟩ : ∃ Km : H → Matrix d dh ℝ, Km = fun i => Matrix.of fun a k => x (1, i, k, a) :=
    ⟨_, rfl⟩
  obtain ⟨WV, WO, hC⟩ := exists_values_ai (d := d) H dh hW
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : H → T → T → Matrix d d ℝ, Γ = fun i => kernelProd K (Q i) (Km i) :=
    ⟨_, rfl⟩
  have hΓ : ∀ t s, t ≠ s → LinearIndependent ℚ
      (Sum.elim (fun i => Γ i t s) fun i => (Γ i s t)ᵀ) := by
    rw [hΓdef, hQ, hKm]
    exact hx
  -- the attention weights of the scores `λ n_t Γ_i n_s^⊤ + b_i` are free
  let B : Set (Matrix T d ℝ) := {h | ∀ t, h t ≠ 0}
  have hBo : IsOpen B := by
    have h1 : B = ⋂ t, {h : Matrix T d ℝ | h t ≠ 0} := by ext h; simp [B]
    rw [h1]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_ne_fun (continuous_apply (A := fun _ : T => d → ℝ) t) continuous_const
  have hfree := freeFamily_pairWeights false hd sees hrefl Γ b hΓ B hBo fun h hh => hh
  -- the determinant `∑_a λ^a ψ_a` of the derivative, with free weights
  obtain ⟨S, ψ, hψ, eψ⟩ := isLaurent_det_dotLin_ai (T := T) sees Γ fun i => WV i * WO i
  -- at some `λ` and some hidden state it is not zero
  obtain ⟨lam, n, hdet⟩ : ∃ (lam : ℝ) (n : Matrix T d ℝ),
      LinearMap.det (dotLin_ai (fun i t s => lam • Γ i t s) (fun i => WV i * WO i)
        (pairWeights sees (fun i t s => lam • Γ i t s) b n) n) ≠ 0 := by
    by_contra! hcon
    let pr : (Fin 1 → Matrix T d ℝ × (H → OffDiag sees → ℝ)) →L[ℝ]
        Matrix T d ℝ × (H → OffDiag sees → ℝ) := ContinuousLinearMap.proj 0
    have hzero := hfree.free 1 S (fun a p => ψ a (pr p))
      (fun a ha p _ => (hψ a ha _ (Set.mem_univ _)).comp (pr.analyticAt p)) (fun h _ => by
        filter_upwards [Filter.eventually_gt_atTop 0] with lam hl
        have h1 := hcon lam (h 0)
        have h2 := eψ lam hl (h 0, fun i p => pairWeights sees (fun i t s => lam • Γ i t s) b
          (h 0) i p.1.1 p.1.2) (Set.mem_univ _)
        have h3 : offWeights sees (fun i p => pairWeights sees (fun i t s => lam • Γ i t s) b
            (h 0) i p.1.1 p.1.2) = pairWeights sees (fun i t s => lam • Γ i t s) b (h 0) :=
          attnWeights_eq_ai hrefl _
        beta_reduce at h2
        rw [h3, h1] at h2
        exact h2.symm)
    -- so it vanishes when every token gives all its weight to itself, where it is `1`
    obtain ⟨a₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
    let h₀ : Matrix T d ℝ := fun _ _ => 1
    have hh₀ : h₀ ∈ B := fun t h => one_ne_zero (congrFun h a₀)
    have h1 := eψ 1 one_pos (h₀, 0) (Set.mem_univ _)
    beta_reduce at h1
    rw [dotLin_zero_ai sees _ _ hC, LinearMap.det_id,
      Finset.sum_eq_zero fun a ha => by
        have h2 := hzero a ha (fun _ => (h₀, 0)) fun _ =>
          ⟨hh₀, Metric.mem_ball_self two_pos⟩
        have h3 : ψ a (h₀, 0) = 0 := h2
        rw [h3, mul_zero]] at h1
    exact one_ne_zero h1
  -- the block with the queries `λ Q_i`
  refine ⟨fun i => lam • Q i, Km, WV, WO, n, ?_⟩
  have hblock : attentionPosBlock sees K b (fun i => lam • Q i) Km WV WO
      = fun h : Matrix T d ℝ => headsOut (fun i => WV i * WO i)
          (pairWeights sees (fun i t s => lam • Γ i t s) b h) h := by
    funext h
    have h1 : (fun i => kernelProd K (lam • Q i) (Km i)) = fun i t s => lam • Γ i t s := by
      funext i t s
      rw [hΓdef]
      simp only [kernelProd, Matrix.smul_mul]
      exact smul_comm _ _ _
    rw [attentionPosBlock_eq_headsOut, h1]
  rw [hblock]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  -- its derivative along `u` is the linear map with the nonzero determinant
  have h0 : n = n + (0 : ℝ) • u := by rw [zero_smul, add_zero]
  have h1 := (differentiable_block_ai sees (fun i t s => lam • Γ i t s) b
    (fun i => WV i * WO i) n).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_ai n u) h0
  have h2 := h1.unique (hasDerivAt_headsOut_ai (sees := sees) (fun i t s => lam • Γ i t s) b
    (fun i => WV i * WO i) n u)
  have h3 : dotLin_ai (fun i t s => lam • Γ i t s) (fun i => WV i * WO i)
      (pairWeights sees (fun i t s => lam • Γ i t s) b n) n u = 0 := h2.symm.trans hu
  have hinj := ((Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
  exact hinj (h3.trans (map_zero _).symm)

end Skips
