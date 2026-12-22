import SkipsLean.DepthMixed.AttentionStep
import SkipsLean.DepthMixed.AttentionInvertible
import SkipsLean.OneBlock.Common

/-!
# An attention block has a step

The parts together: at almost all weights of an attention block its derivative is invertible at some
hidden state, the products of its heads satisfy the conditions of the step, and the factorizations
`Γ_i = d_h^{-1/2} W_{Q,i} W_{K,i}^⊤`, `C_i = W_{V,i} W_{O,i}` have only the changes of basis inside the
heads, of dimension `2 d_h²` per head.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

section Generic

/-- Helper: the weights of the heads as one vector: `x (0, i, k, a)`, …, `x (3, i, k, a)` are the
entries of the query, key, value and output matrices of head `i`. -/
private abbrev HeadVec (H dh d : Type*) := (Fin 4 × H × dh × d) → ℝ

private def vecIn {H dh : Type} (j : Fin 4) (x : HeadVec H dh d) (i : H) : Matrix d dh ℝ :=
  Matrix.of fun a k => x (j, i, k, a)

private def vecOut {H dh : Type} (x : HeadVec H dh d) (i : H) : Matrix dh d ℝ :=
  Matrix.of fun k a => x (3, i, k, a)

omit [DecidableEq d] in
private theorem analytic_entry {H dh : Type} [Fintype H] [Fintype dh] (p : Fin 4 × H × dh × d) :
    AnalyticOnNhd ℝ (fun x : HeadVec H dh d => x p) Set.univ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × H × dh × d => ℝ) p).analyticOnNhd _

omit [DecidableEq d] in
/-- Helper: for almost all weights the `dh × dh` minor of the matrix `j` of head `i` on the rows `ρ`
is not zero. -/
private theorem ae_minor {H dh : Type} [Fintype H] [Fintype dh] [DecidableEq dh] (ρ : dh ↪ d)
    (j : Fin 4) (i : H) :
    ∀ᵐ x : HeadVec H dh d, (Matrix.of fun k k' : dh => x (j, i, k, ρ k')).det ≠ 0 := by
  classical
  refine ae_ne_zero_of_analytic volume ?_ ⟨fun p => if p.2.2.2 = ρ p.2.2.1 then 1 else 0, ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun k _ => analytic_entry _)
  · have h1 : (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0) = 1 := by
      ext k k'
      simp [Matrix.one_apply, ρ.injective.eq_iff, eq_comm]
    show (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0).det ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero

/-- Helper: for almost all weights the matrices `Γ_i = c W_{Q,i} W_{K,i}^⊤` and their transposes are
linearly independent over `ℚ`. -/
private theorem ae_linearIndependent {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hd : 2 ≤ Fintype.card d) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ x : HeadVec H dh d, LinearIndependent ℚ
      (Sum.elim (fun i => c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))
        fun i => (c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))ᵀ) := by
  classical
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  obtain ⟨k₀⟩ := ‹Nonempty dh›
  -- one rational relation at a time
  have hrel : ∀ g : H ⊕ H → ℚ, g ≠ 0 → ∀ᵐ x : HeadVec H dh d,
      ∑ s, g s • (Sum.elim (fun i => c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))
        (fun i => (c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))ᵀ) s) ≠ 0 := by
    intro g hg
    -- entry `(a, b)` of the relation
    have hentry : ∀ (x : HeadVec H dh d) (a b : d),
        (∑ s, g s • (Sum.elim (fun i => c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))
          (fun i => (c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))ᵀ) s)) a b
        = ∑ i, ((g (Sum.inl i) : ℝ) * (c * ∑ k, x (0, i, k, a) * x (1, i, k, b))
            + (g (Sum.inr i) : ℝ) * (c * ∑ k, x (0, i, k, b) * x (1, i, k, a))) := by
      intro x a b
      rw [Matrix.sum_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.mul_apply, vecIn, Matrix.of_apply, Rat.smul_def, smul_eq_mul]
    have hana : ∀ a b : d, AnalyticOnNhd ℝ (fun x : HeadVec H dh d =>
        ∑ i, ((g (Sum.inl i) : ℝ) * (c * ∑ k, x (0, i, k, a) * x (1, i, k, b))
            + (g (Sum.inr i) : ℝ) * (c * ∑ k, x (0, i, k, b) * x (1, i, k, a)))) Set.univ := by
      intro a b
      refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
      exact (analyticOnNhd_const.mul (analyticOnNhd_const.mul
          (Finset.analyticOnNhd_fun_sum _ fun k _ => (analytic_entry _).mul (analytic_entry _)))).add
        (analyticOnNhd_const.mul (analyticOnNhd_const.mul
          (Finset.analyticOnNhd_fun_sum _ fun k _ => (analytic_entry _).mul (analytic_entry _))))
    -- a head with a nonzero coefficient, and the entry that sees it at the witness
    obtain ⟨i₀, hi₀⟩ : ∃ i, g (Sum.inl i) ≠ 0 ∨ g (Sum.inr i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hg (funext fun s => by rcases s with i | i; exacts [(hcon i).1, (hcon i).2])
    let wit : HeadVec H dh d := fun r => if r = (0, i₀, k₀, p) ∨ r = (1, i₀, k₀, q) then 1 else 0
    have w0 : ∀ i k a, wit (0, i, k, a) = if i = i₀ ∧ k = k₀ ∧ a = p then 1 else 0 := by
      intro i k a
      simp [wit, Prod.ext_iff]
    have w1 : ∀ i k a, wit (1, i, k, a) = if i = i₀ ∧ k = k₀ ∧ a = q then 1 else 0 := by
      intro i k a
      simp [wit, Prod.ext_iff]
    have hs : ∀ i a b, ∑ k, wit (0, i, k, a) * wit (1, i, k, b)
        = if i = i₀ ∧ a = p ∧ b = q then 1 else 0 := by
      intro i a b
      simp only [w0, w1]
      rw [Finset.sum_eq_single k₀]
      · by_cases h1 : i = i₀ <;> by_cases h2 : a = p <;> by_cases h3 : b = q <;> simp [h1, h2, h3]
      · intro k _ hk
        simp [hk]
      · simp
    rcases hi₀ with h | h
    · have := ae_ne_zero_of_analytic volume (hana p q) ⟨wit, by
        simp only [hs, hpq, hpq.symm, and_false, ite_false, mul_zero, add_zero, and_self,
          and_true, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact mul_ne_zero (Rat.cast_ne_zero.2 h) hc⟩
      filter_upwards [this] with x hx h0
      exact hx (by rw [← hentry x p q, h0]; rfl)
    · have := ae_ne_zero_of_analytic volume (hana q p) ⟨wit, by
        simp only [hs, hpq, hpq.symm, and_false, ite_false, mul_zero, zero_add, and_self,
          and_true, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact mul_ne_zero (Rat.cast_ne_zero.2 h) hc⟩
      filter_upwards [this] with x hx h0
      exact hx (by rw [← hentry x q p, h0]; rfl)
  have hall : ∀ᵐ x : HeadVec H dh d, ∀ g : H ⊕ H → ℚ, g ≠ 0 →
      ∑ s, g s • (Sum.elim (fun i => c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))
        (fun i => (c • (vecIn 0 x i * (vecIn 1 x i)ᵀ))ᵀ) s) ≠ 0 := by
    rw [ae_all_iff]
    intro g
    by_cases hg : g = 0
    · exact Filter.Eventually.of_forall fun x h => absurd hg h
    · filter_upwards [hrel g hg] with x hx _
      exact hx
  filter_upwards [hall] with x hx
  rw [Fintype.linearIndependent_iff]
  intro g h0
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs⟩ := hcon
  exact hx g (fun e => hs (congrFun e s)) h0

omit [DecidableEq d] in
/-- Helper: for almost all weights no sum of the products `C_i = W_{V,i} W_{O,i}` over a nonempty set
of heads vanishes. -/
private theorem ae_sum_values {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh] [Nonempty d] :
    ∀ᵐ x : HeadVec H dh d, ∀ S : Finset H, S.Nonempty →
      ∑ i ∈ S, vecIn 2 x i * vecOut x i ≠ 0 := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty dh›
  obtain ⟨a₀⟩ := ‹Nonempty d›
  rw [ae_all_iff]
  intro S
  by_cases hS : S.Nonempty
  swap
  · exact Filter.Eventually.of_forall fun x h => absurd h hS
  have hentry : ∀ x : HeadVec H dh d, (∑ i ∈ S, vecIn 2 x i * vecOut x i) a₀ a₀
      = ∑ i ∈ S, ∑ k, x (2, i, k, a₀) * x (3, i, k, a₀) := by
    intro x
    rw [Matrix.sum_apply]
    rfl
  have := ae_ne_zero_of_analytic (volume : Measure (HeadVec H dh d))
    (g := fun x => ∑ i ∈ S, ∑ k, x (2, i, k, a₀) * x (3, i, k, a₀))
    (Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun k _ =>
      (analytic_entry _).mul (analytic_entry _))
    ⟨fun p => if p.2.2.1 = k₀ then 1 else 0, by
      have h1 : ∀ i ∈ S, ∑ k : dh, (if k = k₀ then (1 : ℝ) else 0) * (if k = k₀ then 1 else 0)
          = 1 := fun i _ => by simp
      show ∑ i ∈ S, ∑ k : dh, (if k = k₀ then (1 : ℝ) else 0) * (if k = k₀ then 1 else 0) ≠ 0
      rw [Finset.sum_congr rfl h1]
      simp [hS.ne_empty]⟩
  filter_upwards [this] with x hx _ h0
  exact hx (by rw [← hentry x, h0]; rfl)

/-- Helper: for almost all weights `∑_i W_{V,i} W_{O,i}` is invertible, if `d ≤ H d_h`. -/
private theorem ae_det_values {H dh : Type} [Fintype H] [Fintype dh]
    (hW : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∀ᵐ x : HeadVec H dh d, (∑ i, vecIn 2 x i * vecOut x i).det ≠ 0 := by
  classical
  obtain ⟨g⟩ : Nonempty (d ↪ H × dh) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod]; exact hW)
  have hentry : ∀ (x : HeadVec H dh d) a b, (∑ i, vecIn 2 x i * vecOut x i) a b
      = ∑ i, ∑ k, x (2, i, k, a) * x (3, i, k, b) := by
    intro x a b
    rw [Matrix.sum_apply]
    rfl
  refine ae_ne_zero_of_analytic volume ?_
    ⟨fun p => if g p.2.2.2 = (p.2.1, p.2.2.1) then 1 else 0, ?_⟩
  · simp only [Matrix.det_apply', hentry]
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun a _ => Finset.analyticOnNhd_fun_sum _ fun i _ =>
        Finset.analyticOnNhd_fun_sum _ fun k _ => (analytic_entry _).mul (analytic_entry _))
  · have h1 : (∑ i, vecIn 2 (fun p : Fin 4 × H × dh × d =>
          if g p.2.2.2 = (p.2.1, p.2.2.1) then (1 : ℝ) else 0) i * vecOut (fun p =>
          if g p.2.2.2 = (p.2.1, p.2.2.1) then (1 : ℝ) else 0) i) = 1 := by
      ext a b
      rw [hentry, ← Fintype.sum_prod_type' (f := fun i k =>
        (if g a = (i, k) then (1 : ℝ) else 0) * (if g b = (i, k) then (1 : ℝ) else 0))]
      simp only [Prod.mk.eta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, g.injective.eq_iff, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [h1, Matrix.det_one]
    exact one_ne_zero

end Generic

section Translate

variable {L : ℕ} {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh]

/-- The query, key, value and output matrices of head `i` in the read `R` and the write `W`. -/
private def attQ (hb : IsAttentionBlock A k sees H dh) (R : Matrix d (A.r k) ℝ) (i : H) :
    Matrix d dh ℝ := R.submatrix id fun j => hb.er.symm (i, Sum.inl j)
private def attK (hb : IsAttentionBlock A k sees H dh) (R : Matrix d (A.r k) ℝ) (i : H) :
    Matrix d dh ℝ := R.submatrix id fun j => hb.er.symm (i, Sum.inr (Sum.inl j))
private def attV (hb : IsAttentionBlock A k sees H dh) (R : Matrix d (A.r k) ℝ) (i : H) :
    Matrix d dh ℝ := R.submatrix id fun j => hb.er.symm (i, Sum.inr (Sum.inr j))
private def attO (hb : IsAttentionBlock A k sees H dh) (W : Matrix (A.w k) d ℝ) (i : H) :
    Matrix dh d ℝ := W.submatrix (fun j => hb.ew.symm (i, j)) id

omit [DecidableEq d] in
/-- Helper: the block of `A` is the attention block of its heads. -/
private theorem block_eq_attentionBlock (hb : IsAttentionBlock A k sees H dh)
    (R : Matrix d (A.r k) ℝ) (W : Matrix (A.w k) d ℝ) (h : Matrix T d ℝ) :
    A.f k (h * R) * W = attentionBlock sees (attQ hb R) (attK hb R) (attV hb R) (attO hb W) h := by
  have h1 := f_attention_mul (L := 1) sees (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H)
    (fun _ => dh) 0 h (R.submatrix id hb.er.symm) (W.submatrix hb.ew.symm id)
  refine Eq.trans ?_ h1
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp hb.ew]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hb.f_eq]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq d] in
/-- Helper: an attention block as the output of the heads with the attention weights. -/
private theorem attentionBlock_eq_headsOut (WQ WK WV : H → Matrix d dh ℝ) (WO : H → Matrix dh d ℝ)
    (h : Matrix T d ℝ) :
    attentionBlock sees WQ WK WV WO h
      = headsOut (fun i => WV i * WO i)
          (headWeights sees (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (WQ i * (WK i)ᵀ)) h) h :=
  rfl

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_abs {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the transpose of a curve of matrices. -/
private theorem hasDerivAt_transpose_abs {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {τ : ℝ} (hA : HasDerivAt A A' τ) :
    HasDerivAt (fun s => (A s)ᵀ) A'ᵀ τ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA j) i

omit [Fintype d] [DecidableEq d] in
/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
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
/-- Helper: **the derivative of the output of the heads** along curves of `n`, `Γ_i` and `C_i` is
`headsDot`. -/
private theorem hasDerivAt_headsOut {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ C : ℝ → H → Matrix d d ℝ} {Γd Cd : H → Matrix d d ℝ} {τ : ℝ} (hn : HasDerivAt n nd τ)
    (hΓ : ∀ i, HasDerivAt (fun s => Γ s i) (Γd i) τ)
    (hC : ∀ i, HasDerivAt (fun s => C s i) (Cd i) τ) :
    HasDerivAt (fun s => headsOut (C s) (headWeights sees (Γ s) (n s)) (n s))
      (headsDot (Γ τ) (C τ) Γd Cd (headWeights sees (Γ τ) (n τ)) nd (n τ)) τ := by
  unfold headsOut headsDot
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hZ := hasDerivAt_matMul_abs (hasDerivAt_matMul_abs hn (hΓ i)) (hasDerivAt_transpose_abs hn)
  have hP := hasDerivAt_attnWeights (sees := sees) hZ
  have h := hasDerivAt_matMul_abs (hasDerivAt_matMul_abs hP hn) (hC i)
  refine h.congr_deriv ?_
  have hscore : (nd * Γ τ i + n τ * Γd i) * (n τ)ᵀ + n τ * Γ τ i * ndᵀ
      = scoreDot (Γ τ) Γd nd (n τ) i := by
    rw [scoreDot, Matrix.add_mul]
    abel
  rw [hscore, Matrix.add_mul]
  rfl

/-- Helper: **the identity (16) before an attention block is the identity for its heads**, with the
attention weights of `n`. -/
private theorem headsLHS_of_suffixFlat {dIn dOut : Type*} [Fintype dIn] [Fintype dOut] {ε : ℝ}
    (hε : 0 < ε) (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hb : IsAttentionBlock A k sees H dh) (θ : Params A dIn dOut) (Z : Matrix d d ℝ)
    (η : Params A dIn dOut) (h : SuffixFlat A θ k.castSucc Z η) (n : Matrix T d ℝ) :
    headsLHS A θ k.succ η
      (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (attQ hb (θ.read k) i * (attK hb (θ.read k) i)ᵀ))
      (fun i => attV hb (θ.read k) i * attO hb (θ.write k) i)
      (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (attQ hb (η.read k) i * (attK hb (θ.read k) i)ᵀ
        + attQ hb (θ.read k) i * (attK hb (η.read k) i)ᵀ))
      (fun i => attV hb (η.read k) i * attO hb (θ.write k) i
        + attV hb (θ.read k) i * attO hb (η.write k) i) Z
      (headWeights sees (fun i => (Real.sqrt (Fintype.card dh))⁻¹
        • (attQ hb (θ.read k) i * (attK hb (θ.read k) i)ᵀ)) n) n = 0 := by
  have e := (suffixFlat_castSucc_iff_block_rmsNorm hε hχ hf θ k Z η).1 h n
  -- the output of the block, and its derivative along the line, in the two forms
  have hv : A.f k (n * θ.read k) * θ.write k = _ :=
    (block_eq_attentionBlock hb (θ.read k) (θ.write k) n).trans (attentionBlock_eq_headsOut _ _ _ _ n)
  have h1 : HasDerivAt (fun τ : ℝ => A.f k ((n + τ • tangentRMS Z n) * (θ.read k + τ • η.read k))
        * (θ.write k + τ • η.write k))
      (fderiv ℝ (A.f k) (n * θ.read k) (tangentRMS Z n * θ.read k + n * η.read k) * θ.write k
        + A.f k (n * θ.read k) * η.write k) 0 := by
    have hin := hasDerivAt_matMul_abs (hasDerivAt_line_abs n (tangentRMS Z n))
      (hasDerivAt_line_abs (θ.read k) (η.read k))
    have hin' := (hf k (n * θ.read k) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hin (by simp only [zero_smul, add_zero])
    have hg := hasDerivAt_matMul_abs hin' (hasDerivAt_line_abs (θ.write k) (η.write k))
    simp only [Function.comp_apply, zero_smul, add_zero] at hg
    exact hg
  have h2 := hasDerivAt_headsOut (sees := sees) (τ := 0)
    (n := fun τ : ℝ => n + τ • tangentRMS Z n) (hasDerivAt_line_abs n (tangentRMS Z n))
    (Γ := fun τ i => (Real.sqrt (Fintype.card dh))⁻¹
      • ((attQ hb (θ.read k) i + τ • attQ hb (η.read k) i)
          * (attK hb (θ.read k) i + τ • attK hb (η.read k) i)ᵀ))
    (C := fun τ i => (attV hb (θ.read k) i + τ • attV hb (η.read k) i)
          * (attO hb (θ.write k) i + τ • attO hb (η.write k) i))
    (Γd := fun i => (Real.sqrt (Fintype.card dh))⁻¹
      • (attQ hb (η.read k) i * (attK hb (θ.read k) i)ᵀ
        + attQ hb (θ.read k) i * (attK hb (η.read k) i)ᵀ))
    (Cd := fun i => attV hb (η.read k) i * attO hb (θ.write k) i
        + attV hb (θ.read k) i * attO hb (η.write k) i)
    (fun i => by
      have := (hasDerivAt_matMul_abs (hasDerivAt_line_abs (attQ hb (θ.read k) i)
        (attQ hb (η.read k) i)) (hasDerivAt_transpose_abs (hasDerivAt_line_abs
        (attK hb (θ.read k) i) (attK hb (η.read k) i)))).const_smul
          ((Real.sqrt (Fintype.card dh))⁻¹)
      simp only [zero_smul, add_zero] at this
      exact this)
    (fun i => by
      have := hasDerivAt_matMul_abs (hasDerivAt_line_abs (attV hb (θ.read k) i)
        (attV hb (η.read k) i)) (hasDerivAt_line_abs (attO hb (θ.write k) i)
        (attO hb (η.write k) i))
      simp only [zero_smul, add_zero] at this
      exact this)
  simp only [zero_smul, add_zero] at h2
  have hfun : (fun τ : ℝ => A.f k ((n + τ • tangentRMS Z n) * (θ.read k + τ • η.read k))
        * (θ.write k + τ • η.write k))
      = fun τ : ℝ => headsOut (fun i => (attV hb (θ.read k) i + τ • attV hb (η.read k) i)
          * (attO hb (θ.write k) i + τ • attO hb (η.write k) i))
        (headWeights sees (fun i => (Real.sqrt (Fintype.card dh))⁻¹
          • ((attQ hb (θ.read k) i + τ • attQ hb (η.read k) i)
            * (attK hb (θ.read k) i + τ • attK hb (η.read k) i)ᵀ)) (n + τ • tangentRMS Z n))
        (n + τ • tangentRMS Z n) := by
    funext τ
    rw [block_eq_attentionBlock hb]
    rfl
  rw [hfun] at h1
  have hdot := h1.unique h2
  unfold writeLHS at e
  rw [hdot, hv] at e
  exact e

omit [Fintype T] [DecidableEq d] in
/-- Helper: **the factorization of a product of two matrices of full rank.** If `P` has a left
inverse and `Q` a right inverse, then `p Q + P q = 0` only for `p = P G`, `q = -G Q`. -/
private theorem factor_of_mul_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq dh]
    {P p : Matrix m dh ℝ} {Q q : Matrix dh n ℝ} {P' : Matrix dh m ℝ} {Q' : Matrix n dh ℝ}
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (h : p * Q + P * q = 0) :
    ∃ G : Matrix dh dh ℝ, p = P * G ∧ q = -(G * Q) := by
  refine ⟨-(q * Q'), ?_, ?_⟩
  · have h1 := congrArg (· * Q') h
    simp only [Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.zero_mul] at h1
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left h1
  · have h1 := congrArg (· * Q') h
    simp only [Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.zero_mul] at h1
    have h2 : p = -(P * (q * Q')) := eq_neg_of_add_eq_zero_left h1
    rw [h2] at h
    have h3 := congrArg (P' * ·) h
    simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_zero] at h3
    rw [← Matrix.mul_assoc P', ← Matrix.mul_assoc P', ← Matrix.mul_assoc P', hP, Matrix.one_mul,
      Matrix.one_mul] at h3
    rw [Matrix.neg_mul, neg_neg]
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h3))

/-- Helper: the directions of the changes of basis inside the heads, as a linear map from the
families `(G_i, G'_i)`: `(W_{Q,i} G_i, -W_{K,i} G_i^⊤, W_{V,i} G'_i)` and `-G'_i W_{O,i}`. -/
private def headSpace (hb : IsAttentionBlock A k sees H dh) (R : Matrix d (A.r k) ℝ)
    (W : Matrix (A.w k) d ℝ) :
    ((H → Matrix dh dh ℝ) × (H → Matrix dh dh ℝ)) →ₗ[ℝ]
      (Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) where
  toFun G := (Matrix.of fun a j => Sum.elim (fun m => (attQ hb R (hb.er j).1 * G.1 (hb.er j).1) a m)
        (Sum.elim (fun m => -(attK hb R (hb.er j).1 * (G.1 (hb.er j).1)ᵀ) a m)
          (fun m => (attV hb R (hb.er j).1 * G.2 (hb.er j).1) a m)) (hb.er j).2,
      Matrix.of fun p b => -(G.2 (hb.ew p).1 * attO hb W (hb.ew p).1) (hb.ew p).2 b)
  map_add' G G' := by
    refine Prod.ext ?_ ?_
    · ext a j
      simp only [Matrix.of_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply,
        Matrix.mul_add, Matrix.transpose_add]
      rcases (hb.er j).2 with m | m | m <;>
        simp only [Sum.elim_inl, Sum.elim_inr, neg_add]
    · ext p b
      simp only [Matrix.of_apply, Prod.snd_add, Pi.add_apply, Matrix.add_apply, Matrix.add_mul,
        neg_add]
  map_smul' c G := by
    refine Prod.ext ?_ ?_
    · ext a j
      simp only [Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply,
        Matrix.mul_smul, Matrix.transpose_smul, RingHom.id_apply]
      rcases (hb.er j).2 with m | m | m <;>
        simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_neg]
    · ext p b
      simp only [Matrix.of_apply, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, Matrix.smul_mul,
        RingHom.id_apply, smul_eq_mul, mul_neg]

omit [DecidableEq d] in
/-- Helper: at most `2 H d_h²` dimensions. -/
private theorem finrank_headSpace_le (hb : IsAttentionBlock A k sees H dh)
    (R : Matrix d (A.r k) ℝ) (W : Matrix (A.w k) d ℝ) :
    Module.finrank ℝ (LinearMap.range (headSpace hb R W))
      ≤ 2 * (Fintype.card H * Fintype.card dh ^ 2) := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

end Translate

omit [Fintype T] [DecidableEq d] in
/-- Helper: a matrix with an invertible minor on the rows `ρ` has a left inverse. -/
private theorem exists_left_inv_of_minor {dh : Type} [Fintype dh] [DecidableEq dh] (ρ : dh ↪ d)
    (M : Matrix d dh ℝ) (h : (M.submatrix ρ id).det ≠ 0) : ∃ M' : Matrix dh d ℝ, M' * M = 1 := by
  classical
  refine ⟨(M.submatrix ρ id)⁻¹ * (1 : Matrix d d ℝ).submatrix ρ id, ?_⟩
  have h1 : (1 : Matrix d d ℝ).submatrix ρ id * M = M.submatrix ρ id := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [Matrix.mul_assoc, h1, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)]

/-- **An attention block has a step** under pre-RMSNorm, whatever the other blocks are, with
`2 H d_h²` dimensions of symmetries inside it: for `d ≥ 2`, heads of width at most `d` and of total
width at least `d`, if every token sees itself and some token sees another. -/
theorem hasBlockStep_attention [Nonempty T] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L}
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin L)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) (H dh : Type) [Fintype H] [Fintype dh] (hb : IsAttentionBlock A k sees H dh)
    (hd : 2 ≤ Fintype.card d) (hdh : Fintype.card dh ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    HasBlockStep A dIn dOut k (2 * (Fintype.card H * Fintype.card dh ^ 2)) := by
  classical
  have hH : Nonempty H := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Fintype.card_eq_zero (α := H), zero_mul] at hW
    omega
  have hdhne : Nonempty dh := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Fintype.card_eq_zero (α := dh), mul_zero] at hW
    omega
  have hdne : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  obtain ⟨ρ⟩ : Nonempty (dh ↪ d) := Function.Embedding.nonempty_of_card_le hdh
  -- the read and the write of block `k` from the vector of the weights of the heads
  let Rd : HeadVec H dh d → Matrix d (A.r k) ℝ := fun x => Matrix.of fun a j =>
    Sum.elim (fun m => x (0, (hb.er j).1, m, a))
      (Sum.elim (fun m => x (1, (hb.er j).1, m, a)) fun m => x (2, (hb.er j).1, m, a)) (hb.er j).2
  let Wr : HeadVec H dh d → Matrix (A.w k) d ℝ := fun x => Matrix.of fun p b =>
    x (3, (hb.ew p).1, (hb.ew p).2, b)
  have hQ : ∀ x i, attQ hb (Rd x) i = vecIn 0 x i := fun x i => by
    ext a m; simp [Rd, attQ, vecIn]
  have hK : ∀ x i, attK hb (Rd x) i = vecIn 1 x i := fun x i => by
    ext a m; simp [Rd, attK, vecIn]
  have hV : ∀ x i, attV hb (Rd x) i = vecIn 2 x i := fun x i => by
    ext a m; simp [Rd, attV, vecIn]
  have hO : ∀ x i, attO hb (Wr x) i = vecOut x i := fun x i => by
    ext a m; simp [Wr, attO, vecOut]
  -- **an open condition:** the derivative of the block at `n₁` is injective
  obtain ⟨WQ, WK, WV, WO, n₁, hn₁⟩ := exists_injective_fderiv_attentionBlock (d := d) sees hrefl H dh
    hd hW
  let D : HeadVec H dh d → (Matrix T d ℝ →L[ℝ] Matrix T d ℝ) := fun x =>
    fderiv ℝ (fun n' : Matrix T d ℝ => A.f k (n' * Rd x) * Wr x) n₁
  let x₁ : HeadVec H dh d := fun p =>
    if p.1 = 0 then WQ p.2.1 p.2.2.2 p.2.2.1 else if p.1 = 1 then WK p.2.1 p.2.2.2 p.2.2.1
      else if p.1 = 2 then WV p.2.1 p.2.2.2 p.2.2.1 else WO p.2.1 p.2.2.1 p.2.2.2
  have hx₁ : Function.Injective (D x₁) := by
    have h1 : (fun n' : Matrix T d ℝ => A.f k (n' * Rd x₁) * Wr x₁)
        = attentionBlock sees WQ WK WV WO := by
      funext n'
      rw [block_eq_attentionBlock hb, funext (hQ x₁), funext (hK x₁), funext (hV x₁),
        funext (hO x₁)]
      congr 1
    show Function.Injective (fderiv ℝ (fun n' : Matrix T d ℝ => A.f k (n' * Rd x₁) * Wr x₁) n₁)
    rw [h1]
    exact hn₁
  have hDcont : Continuous D := by
    have hj : ContDiff ℝ 1 (fun p : HeadVec H dh d × Matrix T d ℝ =>
        A.f k (p.2 * Rd p.1) * Wr p.1) := by
      have hRd : ContDiff ℝ 1 (fun p : HeadVec H dh d × Matrix T d ℝ => p.2 * Rd p.1) := by
        refine contDiff_pi.2 fun t => contDiff_pi.2 fun j => ?_
        simp only [Matrix.mul_apply]
        refine ContDiff.sum fun a _ => ?_
        have h1 : ContDiff ℝ 1 fun p : HeadVec H dh d × Matrix T d ℝ => p.2 t a :=
          contDiff_pi.1 (contDiff_pi.1 contDiff_snd t) a
        refine h1.mul ?_
        show ContDiff ℝ 1 fun p : HeadVec H dh d × Matrix T d ℝ =>
          Sum.elim (fun m => p.1 (0, (hb.er j).1, m, a))
            (Sum.elim (fun m => p.1 (1, (hb.er j).1, m, a)) fun m => p.1 (2, (hb.er j).1, m, a))
            (hb.er j).2
        rcases (hb.er j).2 with m | m | m <;>
          exact contDiff_pi.1 contDiff_fst _
      have hfk : ContDiff ℝ 1 (A.f k) := (hf k).contDiff
      have hcomp := hfk.comp hRd
      refine contDiff_pi.2 fun t => contDiff_pi.2 fun b => ?_
      simp only [Matrix.mul_apply]
      refine ContDiff.sum fun p _ => ?_
      exact (contDiff_pi.1 (contDiff_pi.1 hcomp t) p).mul (contDiff_pi.1 contDiff_fst _)
    exact (ContDiff.fderiv (m := 1) (n := 0)
      (f := fun (x : HeadVec H dh d) (n' : Matrix T d ℝ) => A.f k (n' * Rd x) * Wr x)
      (g := fun _ => n₁) hj contDiff_const (by norm_num)).continuous
  have hopen : IsOpen {x | Function.Injective (D x)} :=
    ContinuousLinearMap.isOpen_injective.preimage hDcont
  -- **conditions that hold for almost all weights,** hence somewhere in this open set
  have hae : ∀ᵐ x : HeadVec H dh d,
      LinearIndependent ℚ (Sum.elim
        (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (vecIn 0 x i * (vecIn 1 x i)ᵀ))
        fun i => ((Real.sqrt (Fintype.card dh))⁻¹ • (vecIn 0 x i * (vecIn 1 x i)ᵀ))ᵀ)
      ∧ (∀ S : Finset H, S.Nonempty → ∑ i ∈ S, vecIn 2 x i * vecOut x i ≠ 0)
      ∧ (∑ i, vecIn 2 x i * vecOut x i).det ≠ 0
      ∧ ∀ (j : Fin 4) (i : H), (Matrix.of fun m m' : dh => x (j, i, m, ρ m')).det ≠ 0 := by
    filter_upwards [ae_linearIndependent hd hc, ae_sum_values, ae_det_values hW,
      ae_all_iff.2 fun j => ae_all_iff.2 fun i => ae_minor ρ j i] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨x, hxD, hxΓ, hxS, hxdet, hxm⟩ := (Measure.dense_of_ae hae).inter_open_nonempty _ hopen ⟨x₁, hx₁⟩
  -- left and right inverses
  have hleft : ∀ (j : Fin 4) i, ∃ M' : Matrix dh d ℝ, M' * vecIn j x i = 1 := fun j i =>
    exists_left_inv_of_minor ρ _ (by
      have h1 : (vecIn j x i).submatrix ρ id = (Matrix.of fun m m' : dh => x (j, i, m, ρ m'))ᵀ := by
        ext m m'; rfl
      rw [h1, Matrix.det_transpose]
      exact hxm j i)
  have hright : ∀ i, ∃ M' : Matrix d dh ℝ, vecOut x i * M' = 1 := fun i => by
    obtain ⟨M', hM'⟩ := hleft 3 i
    refine ⟨M'ᵀ, ?_⟩
    have h1 : vecOut x i = (vecIn 3 x i)ᵀ := by ext m a; rfl
    rw [h1, ← Matrix.transpose_mul, hM', Matrix.transpose_one]
  refine ⟨Rd x, Wr x, ?_, ⟨n₁, hxD⟩, ?_⟩
  · -- the write has rank `d`, as `(∑ W_V W_O)` is invertible
    have h1 : (∑ i, vecIn 2 x i * vecOut x i)
        = (Matrix.of fun a p => vecIn 2 x (hb.ew p).1 a (hb.ew p).2 : Matrix d (A.w k) ℝ)
          * Wr x := by
      ext a b
      rw [Matrix.mul_apply, Matrix.sum_apply, ← Equiv.sum_comp hb.ew.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Wr, vecOut]
    have h2 : (∑ i, vecIn 2 x i * vecOut x i).rank = Fintype.card d :=
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hxdet))
    have h3 := Matrix.rank_mul_le_right
      (Matrix.of fun a p => vecIn 2 x (hb.ew p).1 a (hb.ew p).2 : Matrix d (A.w k) ℝ) (Wr x)
    rw [← h1, h2] at h3
    exact le_antisymm (Matrix.rank_le_card_width _) h3
  -- **the step**
  intro θ hR hWk hθ
  refine ⟨LinearMap.range (headSpace hb (θ.read k) (θ.write k)), finrank_headSpace_le hb _ _, ?_⟩
  intro Z η hflat
  have hfree := headsLHS_eq_zero_of_headWeights hε hχ hf θ k.succ η sees (fun t => ⟨t, hrefl t⟩)
    _ _ _ _ Z (by simpa only [hR, hQ, hK] using hxΓ) (by simpa only [hR, hWk, hV, hO] using hxS)
    (headsLHS_of_suffixFlat hε hχ hf hb θ Z η hflat)
  have hΓ0 : ∀ i, (Real.sqrt (Fintype.card dh))⁻¹
      • (attQ hb (θ.read k) i * (attK hb (θ.read k) i)ᵀ) ≠ 0 := fun i => by
    have : (Real.sqrt (Fintype.card dh))⁻¹ • (vecIn 0 x i * (vecIn 1 x i)ᵀ) ≠ 0 :=
      hxΓ.ne_zero (Sum.inl i)
    simpa only [hR, hQ, hK] using this
  have hC0 : ∀ i, attV hb (θ.read k) i * attO hb (θ.write k) i ≠ 0 := fun i => by
    have := hxS {i} (Finset.singleton_nonempty i)
    rw [Finset.sum_singleton] at this
    simpa only [hR, hWk, hV, hO] using this
  obtain ⟨hZ, Z', hΓd, hCd, hflat'⟩ := headsStep_of_free hε hχ hf θ hθ k.succ η sees hrefl t₁ t₂ h12
    hs _ _ _ _ Z hΓ0 hC0
    (by simpa only [hR, hWk, hV, hO] using isUnit_iff_ne_zero.2 hxdet) hfree
  refine ⟨hZ, Z', ?_, hflat'⟩
  -- the factorizations: `W_Q W_K^⊤` and `W_V W_O`
  have hG : ∀ i, ∃ G : Matrix dh dh ℝ,
      attQ hb (η.read k) i + Z * attQ hb (θ.read k) i = attQ hb (θ.read k) i * G ∧
      (attK hb (η.read k) i + Z * attK hb (θ.read k) i)ᵀ = -(G * (attK hb (θ.read k) i)ᵀ) := by
    intro i
    obtain ⟨P', hP'⟩ := hleft 0 i
    obtain ⟨Q', hQ'⟩ := hleft 1 i
    refine factor_of_mul_add (P' := P') (Q' := Q'ᵀ) (by rw [hR, hQ]; exact hP')
      (by rw [hR, hK, ← Matrix.transpose_mul, hQ', Matrix.transpose_one]) ?_
    have e := hΓd i
    have e' : (Real.sqrt (Fintype.card dh))⁻¹ • ((attQ hb (η.read k) i + Z * attQ hb (θ.read k) i)
        * (attK hb (θ.read k) i)ᵀ + attQ hb (θ.read k) i
          * (attK hb (η.read k) i + Z * attK hb (θ.read k) i)ᵀ) = 0 := by
      rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.transpose_mul]
      have : ∀ a b c e : Matrix d d ℝ, a + b + (c + e) = (a + c) + b + e := fun a b c e => by abel
      rw [this, smul_add, smul_add, e, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
      abel
    exact (smul_eq_zero.1 e').resolve_left hc
  have hG' : ∀ i, ∃ G : Matrix dh dh ℝ,
      attV hb (η.read k) i + Z * attV hb (θ.read k) i = attV hb (θ.read k) i * G ∧
      attO hb (η.write k) i - attO hb (θ.write k) i * Z' = -(G * attO hb (θ.write k) i) := by
    intro i
    obtain ⟨P', hP'⟩ := hleft 2 i
    obtain ⟨Q', hQ'⟩ := hright i
    refine factor_of_mul_add (P' := P') (Q' := Q') (by rw [hR, hV]; exact hP')
      (by rw [hWk, hO]; exact hQ') ?_
    have e := hCd i
    rw [Matrix.add_mul, Matrix.mul_sub, ← Matrix.mul_assoc (attV hb (θ.read k) i),
      Matrix.mul_assoc Z]
    have : ∀ a b c e : Matrix d d ℝ, a + b + (c - e) = (a + c) + b - e := fun a b c e => by abel
    rw [this, e]
    abel
  choose G hGQ hGK using hG
  choose G' hGV hGO using hG'
  refine ⟨(G, G'), Prod.ext ?_ ?_⟩
  · ext a j
    obtain ⟨⟨i, m⟩, rfl⟩ := hb.er.symm.surjective j
    simp only [headSpace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Equiv.apply_symm_apply]
    rcases m with m | m | m
    · exact (congrFun (congrFun (hGQ i) a) m).symm
    · have h1 := congrFun (congrFun (hGK i) m) a
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply] at h1
      simp only [Sum.elim_inr, Sum.elim_inl, Matrix.mul_apply, Matrix.transpose_apply]
      refine Eq.trans ?_ h1.symm
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    · exact (congrFun (congrFun (hGV i) a) m).symm
  · ext p b
    obtain ⟨⟨i, m⟩, rfl⟩ := hb.ew.symm.surjective p
    simp only [headSpace, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Equiv.apply_symm_apply]
    exact (congrFun (congrFun (hGO i) m) b).symm

end Skips
