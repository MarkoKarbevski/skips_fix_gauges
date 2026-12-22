import SkipsLean.EqualRows.CountAttention
import SkipsLean.EqualRows.FreeWeights
import SkipsLean.OneBlock.Common
import SkipsLean.Network.AttentionAnalytic

/-!
# The data of the step for an attention block

The note's "Proof of the step", "Attention": generic queries and keys, and the values and outputs
`coordValues J_i`, `τ 3^{e_i} (coordValues J_i)^⊤`.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### Generic queries and keys, and coordinates that cover `d` -/

section Generic

open MeasureTheory

/-- Helper: the queries and keys of the heads as one vector: `x (0, i, k, a)` and `x (1, i, k, a)`
are the entries of the query and key matrices of head `i`. -/
private abbrev QKVec_da (H dh d : Type*) := (Fin 2 × H × dh × d) → ℝ

private def vecIn_da {H dh : Type} (j : Fin 2) (x : QKVec_da H dh d) (i : H) : Matrix d dh ℝ :=
  Matrix.of fun a k => x (j, i, k, a)

omit [DecidableEq d] in
private theorem analytic_entry_da {H dh : Type} [Fintype H] [Fintype dh]
    (p : Fin 2 × H × dh × d) : AnalyticOnNhd ℝ (fun x : QKVec_da H dh d => x p) Set.univ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × H × dh × d => ℝ) p).analyticOnNhd _

omit [DecidableEq d] in
/-- Helper: for almost all weights the `dh × dh` minor of the matrix `j` of head `i` on the rows `ρ`
is not zero. -/
private theorem ae_minor_da {H dh : Type} [Fintype H] [Fintype dh] [DecidableEq dh] (ρ : dh ↪ d)
    (j : Fin 2) (i : H) :
    ∀ᵐ x : QKVec_da H dh d, (Matrix.of fun k k' : dh => x (j, i, k, ρ k')).det ≠ 0 := by
  classical
  refine ae_ne_zero_of_analytic volume ?_ ⟨fun p => if p.2.2.2 = ρ p.2.2.1 then 1 else 0, ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun k _ => analytic_entry_da _)
  · have h1 : (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0) = 1 := by
      ext k k'
      simp [Matrix.one_apply, ρ.injective.eq_iff, eq_comm]
    show (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0).det ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero

/-- Helper: for almost all weights the matrices `Γ_i = c W_{Q,i} W_{K,i}^⊤` and their transposes are
linearly independent over `ℚ`. -/
private theorem ae_linearIndependent_da {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hd : 2 ≤ Fintype.card d) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ x : QKVec_da H dh d, LinearIndependent ℚ
      (Sum.elim (fun i => c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))
        fun i => (c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))ᵀ) := by
  classical
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  obtain ⟨k₀⟩ := ‹Nonempty dh›
  -- one rational relation at a time
  have hrel : ∀ g : H ⊕ H → ℚ, g ≠ 0 → ∀ᵐ x : QKVec_da H dh d,
      ∑ s, g s • (Sum.elim (fun i => c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))
        (fun i => (c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))ᵀ) s) ≠ 0 := by
    intro g hg
    -- entry `(a, b)` of the relation
    have hentry : ∀ (x : QKVec_da H dh d) (a b : d),
        (∑ s, g s • (Sum.elim (fun i => c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))
          (fun i => (c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))ᵀ) s)) a b
        = ∑ i, ((g (Sum.inl i) : ℝ) * (c * ∑ k, x (0, i, k, a) * x (1, i, k, b))
            + (g (Sum.inr i) : ℝ) * (c * ∑ k, x (0, i, k, b) * x (1, i, k, a))) := by
      intro x a b
      rw [Matrix.sum_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.mul_apply, vecIn_da, Matrix.of_apply, Rat.smul_def, smul_eq_mul]
    have hana : ∀ a b : d, AnalyticOnNhd ℝ (fun x : QKVec_da H dh d =>
        ∑ i, ((g (Sum.inl i) : ℝ) * (c * ∑ k, x (0, i, k, a) * x (1, i, k, b))
            + (g (Sum.inr i) : ℝ) * (c * ∑ k, x (0, i, k, b) * x (1, i, k, a)))) Set.univ := by
      intro a b
      refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
      exact (analyticOnNhd_const.mul (analyticOnNhd_const.mul
          (Finset.analyticOnNhd_fun_sum _ fun k _ =>
            (analytic_entry_da _).mul (analytic_entry_da _)))).add
        (analyticOnNhd_const.mul (analyticOnNhd_const.mul
          (Finset.analyticOnNhd_fun_sum _ fun k _ =>
            (analytic_entry_da _).mul (analytic_entry_da _))))
    -- a head with a nonzero coefficient, and the entry that sees it at the witness
    obtain ⟨i₀, hi₀⟩ : ∃ i, g (Sum.inl i) ≠ 0 ∨ g (Sum.inr i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hg (funext fun s => by rcases s with i | i; exacts [(hcon i).1, (hcon i).2])
    let wit : QKVec_da H dh d := fun r => if r = (0, i₀, k₀, p) ∨ r = (1, i₀, k₀, q) then 1 else 0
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
  have hall : ∀ᵐ x : QKVec_da H dh d, ∀ g : H ⊕ H → ℚ, g ≠ 0 →
      ∑ s, g s • (Sum.elim (fun i => c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))
        (fun i => (c • (vecIn_da 0 x i * (vecIn_da 1 x i)ᵀ))ᵀ) s) ≠ 0 := by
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

/-- Helper: **generic queries and keys:** all of rank `d_h`, and the matrices `Γ_i = c Q_i K_i^⊤`
and their transposes are linearly independent over `ℚ`. -/
private theorem exists_queries_keys_da {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hd : 2 ≤ Fintype.card d) (hdh : Fintype.card dh ≤ Fintype.card d) {c : ℝ} (hc : c ≠ 0) :
    ∃ Q K : H → Matrix d dh ℝ, (∀ i, (Q i).rank = Fintype.card dh) ∧
      (∀ i, (K i).rank = Fintype.card dh) ∧ LinearIndependent ℚ
        (Sum.elim (fun i => c • (Q i * (K i)ᵀ)) fun i => (c • (Q i * (K i)ᵀ))ᵀ) := by
  classical
  obtain ⟨ρ⟩ : Nonempty (dh ↪ d) := Function.Embedding.nonempty_of_card_le hdh
  have h1 : ∀ᵐ x : QKVec_da H dh d, ∀ (j : Fin 2) (i : H),
      (Matrix.of fun k k' : dh => x (j, i, k, ρ k')).det ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => ae_minor_da ρ j i
  obtain ⟨x, hx1, hx2⟩ := (h1.and (ae_linearIndependent_da hd hc)).exists
  -- an invertible minor gives the rank `d_h`
  have hr : ∀ j i, (vecIn_da j x i).rank = Fintype.card dh := fun j i => by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    have h2 := Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hx1 j i)))
    have h3 : (Matrix.of fun k k' : dh => x (j, i, k, ρ k'))
        = ((1 : Matrix d d ℝ).submatrix ρ id * vecIn_da j x i)ᵀ := by
      ext k k'
      simp [Matrix.mul_apply, Matrix.one_apply, vecIn_da]
    rw [← h2, h3, Matrix.rank_transpose]
    exact Matrix.rank_mul_le_right _ _
  exact ⟨vecIn_da 0 x, vecIn_da 1 x, hr 0, hr 1, hx2⟩

end Generic

omit [DecidableEq d] in
/-- Helper: **coordinates that cover `d`:** head `i` takes the coordinates
`(i d_h + j) mod d`, `j < d_h`. -/
private theorem exists_cover_da {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hdh : Fintype.card dh ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∃ J : H → dh ↪ d, ∀ a : d, ∃ i j, J i j = a := by
  classical
  have hm : 0 < Fintype.card dh := Fintype.card_pos
  have hn : 0 < Fintype.card d := hm.trans_le hdh
  let eH := Fintype.equivFin H
  let em := Fintype.equivFin dh
  let ed := Fintype.equivFin d
  refine ⟨fun i => ⟨fun j => ed.symm ⟨((eH i : ℕ) * Fintype.card dh + em j) % Fintype.card d,
    Nat.mod_lt _ hn⟩, fun j j' h => ?_⟩, fun a => ?_⟩
  · have h1 := congrArg Fin.val (ed.symm.injective h)
    have h2 : (em j : ℕ) ≡ em j' [MOD Fintype.card d] := Nat.ModEq.add_left_cancel' _ h1
    exact em.injective (Fin.ext (h2.eq_of_lt_of_lt ((em j).2.trans_le hdh)
      ((em j').2.trans_le hdh)))
  · have ha : (ed a : ℕ) / Fintype.card dh < Fintype.card H :=
      (Nat.div_lt_iff_lt_mul hm).2 ((ed a).2.trans_le hH)
    refine ⟨eH.symm ⟨_, ha⟩, em.symm ⟨_, Nat.mod_lt (ed a : ℕ) hm⟩, ?_⟩
    show ed.symm _ = a
    rw [Equiv.symm_apply_eq]
    refine Fin.ext ?_
    show ((eH (eH.symm _) : ℕ) * Fintype.card dh + em (em.symm _)) % Fintype.card d = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    show ((ed a : ℕ) / Fintype.card dh * Fintype.card dh + (ed a : ℕ) % Fintype.card dh)
      % Fintype.card d = _
    rw [Nat.div_add_mod', Nat.mod_eq_of_lt (ed a).2]

omit [Fintype d] in
/-- Helper: `C = coordValues J (c coordValues J^⊤)` is `c` times the projection on the coordinates
`J`. -/
private theorem coordValues_mul_da {dh : Type} [Fintype dh] (J : dh ↪ d) (c : ℝ) :
    coordValues J * (c • (coordValues J)ᵀ)
      = Matrix.diagonal fun a => c * ∑ j, if a = J j then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.smul_apply, Matrix.transpose_apply, coordValues, Matrix.of_apply, smul_eq_mul]
  by_cases h : a = b
  · subst h
    rw [Matrix.diagonal_apply_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · rw [Matrix.diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : a = J j
    · have h2 : b ≠ J j := fun h2 => h (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

omit [Fintype d] in
/-- Helper: `∑_i C_i = τ diag(s)` with `s > 0`, when the coordinates of the heads cover `d`. -/
private theorem exists_sum_values_da {H dh : Type} [Fintype H] [Fintype dh] (J : H → dh ↪ d)
    (hJ : ∀ a : d, ∃ i j, J i j = a) (e : H → ℕ) :
    ∃ s : d → ℝ, (∀ a, 0 < s a) ∧ ∀ τ : ℝ,
      ∑ i, coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)
        = Matrix.diagonal fun a => τ * s a := by
  refine ⟨fun a => ∑ i, (3 : ℝ) ^ e i * ∑ j, if a = J i j then 1 else 0, fun a => ?_, fun τ => ?_⟩
  · obtain ⟨i, j, hij⟩ := hJ a
    have h0 : ∀ i j, (0 : ℝ) ≤ if a = J i j then 1 else 0 := fun i j => by split_ifs <;> norm_num
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => h0 i j)) ⟨i, Finset.mem_univ i, mul_pos (by positivity) ?_⟩
    exact Finset.sum_pos' (fun j _ => h0 i j) ⟨j, Finset.mem_univ j, by simp [hij]⟩
  · simp only [coordValues_mul_da]
    ext a b
    rw [Matrix.sum_apply]
    by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq, Finset.mul_sum, mul_assoc]
    · simp only [Matrix.diagonal_apply_ne _ h, Finset.sum_const_zero]

/-! ### The attention weights, written with their entries off the diagonal -/

section Weights

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type}

/-- Helper: the rows of `offWeights` sum to `1`. -/
private theorem offWeights_row_sum_da (y : H → OffDiag sees → ℝ) (i : H) (t : T) :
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
private theorem offWeights_eq_da (P : H → Matrix T T ℝ) (h1 : ∀ i t, ∑ s, P i t s = 1)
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
    have e1 := offWeights_row_sum_da (sees := sees) (fun i p => P i p.1.1 p.1.2) i t
    have e2 := h1 i t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at e1 e2
    rw [Finset.sum_congr rfl fun s hs => hoff t s (Finset.ne_of_mem_erase hs).symm] at e1
    linarith
  · exact hoff t s h

/-- Helper: at `y = 0` every token puts all its weight on itself. -/
private theorem offWeights_zero_da (i : H) :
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
private theorem attnWeights_eq_da (hrefl : ∀ t, sees t t) (Z : H → Matrix T T ℝ) :
    offWeights sees (fun i p => attnWeights sees (Z i) p.1.1 p.1.2)
      = fun i => attnWeights sees (Z i) := by
  funext i
  refine offWeights_eq_da (fun i => attnWeights sees (Z i)) (fun i t => ?_) (fun i t s h => ?_) i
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

/-! ### The derivative of the output: linear in the direction, of degree `1` in `λ` -/

section Dot

omit [DecidableEq d] in
private theorem weightDot_add_da (P Q Q' : Matrix T T ℝ) :
    weightDot P (Q + Q') = weightDot P Q + weightDot P Q' := by
  ext t s
  show P t s * (Q t s + Q' t s - ∑ r, P t r * (Q t r + Q' t r))
    = P t s * (Q t s - ∑ r, P t r * Q t r) + P t s * (Q' t s - ∑ r, P t r * Q' t r)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private theorem weightDot_smul_da (c : ℝ) (P Q : Matrix T T ℝ) :
    weightDot P (c • Q) = c • weightDot P Q := by
  ext t s
  show P t s * (c * Q t s - ∑ r, P t r * (c * Q t r)) = c * (P t s * (Q t s - ∑ r, P t r * Q t r))
  have h : ∑ r, P t r * (c * Q t r) = c * ∑ r, P t r * Q t r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h]
  ring

variable {H : Type} [Fintype H]

omit [DecidableEq d] in
/-- Helper: `ẇ` is additive in the direction. -/
private theorem headsDot_add_da (Γ C Γd Cd Γd' Cd' : H → Matrix d d ℝ) (π : H → Matrix T T ℝ)
    (nd nd' n : Matrix T d ℝ) :
    headsDot Γ C (fun i => Γd i + Γd' i) (fun i => Cd i + Cd' i) π (nd + nd') n
      = headsDot Γ C Γd Cd π nd n + headsDot Γ C Γd' Cd' π nd' n := by
  unfold headsDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : scoreDot Γ (fun i => Γd i + Γd' i) (nd + nd') n i
      = scoreDot Γ Γd nd n i + scoreDot Γ Γd' nd' n i := by
    simp only [scoreDot, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
    abel
  rw [h, weightDot_add_da]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

omit [DecidableEq d] in
/-- Helper: `ẇ` is homogeneous in the direction. -/
private theorem headsDot_smul_da (c : ℝ) (Γ C Γd Cd : H → Matrix d d ℝ) (π : H → Matrix T T ℝ)
    (nd n : Matrix T d ℝ) :
    headsDot Γ C (fun i => c • Γd i) (fun i => c • Cd i) π (c • nd) n
      = c • headsDot Γ C Γd Cd π nd n := by
  unfold headsDot
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : scoreDot Γ (fun i => c • Γd i) (c • nd) n i = c • scoreDot Γ Γd nd n i := by
    simp only [scoreDot, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_add]
  rw [h, weightDot_smul_da]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add]

omit [DecidableEq d] in
/-- Helper: `ẇ` has degree `1` in `λ`, when `Γ = λ Γ₁` and `Γ̇ = Γ̇₀ + λ Γ̇₁`. -/
private theorem headsDot_affine_da (lam : ℝ) (Γ₁ C D₀ D₁ Cd : H → Matrix d d ℝ)
    (π : H → Matrix T T ℝ) (nd n : Matrix T d ℝ) :
    headsDot (fun i => lam • Γ₁ i) C (fun i => D₀ i + lam • D₁ i) Cd π nd n
      = headsDot (fun _ => 0) C D₀ Cd π nd n
        + lam • ∑ i, weightDot (π i) (scoreDot Γ₁ D₁ nd n i) * n * C i := by
  unfold headsDot
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : scoreDot (fun i => lam • Γ₁ i) (fun i => D₀ i + lam • D₁ i) nd n i
      = scoreDot (fun _ => 0) D₀ nd n i + lam • scoreDot Γ₁ D₁ nd n i := by
    simp only [scoreDot, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_zero, Matrix.zero_mul, smul_add, zero_add]
    abel
  rw [h, weightDot_add_da, weightDot_smul_da]
  simp only [Matrix.add_mul, Matrix.smul_mul]
  abel

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {dh : Type} [Fintype dh]

/-- Helper: the directions of `(n, R, V)`, with the columns of the read and the rows of the write
named by heads and coordinates. -/
private abbrev Dir_da (T d : Type*) (H dh : Type) :=
  Matrix T d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ

omit [DecidableEq d] in
/-- Helper: `dotAttention` with `Γ = λ Γ₁` and `Γ̇ = Γ̇₀ + λ Γ̇₁`. -/
private theorem dotAttention_eq_da (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ)
    (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) (q : Dir_da T d H dh) :
    dotAttention sees Q K VV OO lam p q
      = headsDot (fun i => lam • ((Real.sqrt (Fintype.card dh))⁻¹ • (Q i * (K i)ᵀ)))
        (fun i => VV i * OO i)
        (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (headPart Sum.inl q.2.1 i * (K i)ᵀ)
          + lam • ((Real.sqrt (Fintype.card dh))⁻¹
            • (Q i * (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)ᵀ)))
        (fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
        (offWeights sees p.2) q.1 p.1 := by
  unfold dotAttention
  congr 1
  · funext i
    rw [Matrix.smul_mul, smul_comm]
  · funext i
    rw [Matrix.smul_mul, smul_add, smul_comm lam]

/-- Helper: `dotAttention` as a linear map of the direction. -/
private noncomputable def dotLin_da (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ)
    (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    Dir_da T d H dh →ₗ[ℝ] Matrix T d ℝ where
  toFun q := dotAttention sees Q K VV OO lam p q
  map_add' q q' := by
    unfold dotAttention
    refine Eq.trans ?_ (headsDot_add_da _ _ _ _ _ _ _ _ _ _)
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i, headPart f (q + q').2.1 i
        = headPart f q.2.1 i + headPart f q'.2.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (q + q').2.2 i = headOutPart q.2.2 i + headOutPart q'.2.2 i :=
      fun _ => rfl
    simp only [h1, h2, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, ← smul_add]
    congr 1
    · funext i
      congr 1
      abel
    · funext i
      abel
  map_smul' c q := by
    unfold dotAttention
    refine Eq.trans ?_ (headsDot_smul_da c _ _ _ _ _ _ _)
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i, headPart f (c • q).2.1 i
        = c • headPart f q.2.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (c • q).2.2 i = c • headOutPart q.2.2 i := fun _ => rfl
    simp only [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, ← smul_add]
    congr 1
    funext i
    rw [smul_comm]

omit [DecidableEq d] in
/-- Helper: `dotAttention` is a polynomial of degree at most `1` in `λ`. -/
private theorem dotAttention_affine_da (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ)
    (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) (q : Dir_da T d H dh) :
    dotAttention sees Q K VV OO 0 p q + lam • (dotAttention sees Q K VV OO 1 p q
      - dotAttention sees Q K VV OO 0 p q) = dotAttention sees Q K VV OO lam p q := by
  simp only [dotAttention_eq_da, headsDot_affine_da]
  simp only [zero_smul, one_smul, add_zero, add_sub_cancel_left]

omit [DecidableEq d] in
/-- Helper: at `y = 0` and for a direction of the input alone, `ẇ = u S`. -/
private theorem dotAttention_zero_da (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ)
    (lam : ℝ) (n u : Matrix T d ℝ) :
    dotAttention sees Q K VV OO lam (n, 0) (u, 0, 0) = u * ∑ i, VV i * OO i := by
  have hw : ∀ X : Matrix T T ℝ, weightDot (1 : Matrix T T ℝ) X = 0 := by
    intro X
    ext t s
    show (1 : Matrix T T ℝ) t s * (X t s - ∑ r, (1 : Matrix T T ℝ) t r * X t r) = 0
    by_cases h : t = s
    · subst h
      have e : ∑ r, (1 : Matrix T T ℝ) t r * X t r = X t t := by
        rw [Finset.sum_eq_single t, Matrix.one_apply_eq, one_mul]
        · intro r _ hr
          rw [Matrix.one_apply_ne (Ne.symm hr), zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [e, sub_self, mul_zero]
    · rw [Matrix.one_apply_ne h, zero_mul]
  have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) (i : H),
      headPart f (0 : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) i = 0 := fun _ _ => rfl
  have h2 : ∀ i : H, headOutPart (0 : Matrix (H × dh) d ℝ) i = 0 := fun _ => rfl
  unfold dotAttention headsDot
  simp only [offWeights_zero_da, hw, h1, h2, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
    zero_add, add_zero, Matrix.mul_sum]

end Dot

/-! ### Analytic functions with values in matrices -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- An entry of an analytic matrix-valued function is analytic. -/
private theorem anEntry_da {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : AnalyticAt ℝ M p) (i : m) (j : n) : AnalyticAt ℝ (fun q => M q i j) p :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

/-- A matrix-valued function with analytic entries is analytic. -/
private theorem anMk_da {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun q => M q i j) p) : AnalyticAt ℝ M p :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j

private theorem anConst_da {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    AnalyticAt ℝ (fun _ : P => M) p := analyticAt_const

private theorem anMul_da {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {M : P → Matrix m n ℝ} {N : P → Matrix n o ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q * N q) p :=
  anMk_da fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (anEntry_da hM i k).fun_mul (anEntry_da hN k j)

private theorem anTranspose_da {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => (M q)ᵀ) p :=
  anMk_da fun i j => anEntry_da hM j i

private theorem anAdd_da {m n : Type*} [Fintype m] [Fintype n] {M N : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q + N q) p :=
  anMk_da fun i j => (anEntry_da hM i j).fun_add (anEntry_da hN i j)

private theorem anSmul_da {m n : Type*} [Fintype m] [Fintype n] {c : P → ℝ} {M : P → Matrix m n ℝ}
    (hc : AnalyticAt ℝ c p) (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => c q • M q) p :=
  anMk_da fun i j => hc.fun_mul (anEntry_da hM i j)

private theorem anSum_da {H m n : Type*} [Fintype H] [Fintype m] [Fintype n]
    {M : H → P → Matrix m n ℝ} (hM : ∀ i, AnalyticAt ℝ (M i) p) :
    AnalyticAt ℝ (fun q => ∑ i, M i q) p :=
  anMk_da fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => anEntry_da (hM k) i j

private theorem anWeightDot_da {M N : P → Matrix T T ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => weightDot (M q) (N q)) p :=
  anMk_da fun t s => (anEntry_da hM t s).fun_mul ((anEntry_da hN t s).fun_sub
    (Finset.analyticAt_fun_sum _ fun r _ => (anEntry_da hM t r).fun_mul (anEntry_da hN t r)))

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

/-- Helper: `offWeights` is analytic (affine) in `y`. -/
private theorem anOffWeights_da {y : P → H → OffDiag sees → ℝ} (hy : AnalyticAt ℝ y p) (i : H) :
    AnalyticAt ℝ (fun q => offWeights sees (y q) i) p := by
  have h1 : ∀ r, AnalyticAt ℝ (fun q => y q i r) p := fun r =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hy i) r
  refine anMk_da fun t s => ?_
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

omit [DecidableEq d] in
/-- Helper: the output with free weights is analytic. -/
private theorem analyticOnNhd_out_da (C : H → Matrix d d ℝ) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      headsOut C (offWeights sees x.2) x.1) Set.univ := fun _ _ =>
  anSum_da fun i => anMul_da (anMul_da (anOffWeights_da analyticAt_snd i) analyticAt_fst)
    (anConst_da _)

omit [DecidableEq d] in
/-- Helper: `ẇ` with free weights is analytic in the hidden state and the weights. -/
private theorem analyticOnNhd_dotAttention_da {dh : Type} [Fintype dh] (Q K VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (q : Dir_da T d H dh) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      dotAttention sees Q K VV OO lam x q) Set.univ := fun x _ => by
  have hn : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.1) x :=
    analyticAt_fst
  have hw := fun i => anOffWeights_da (sees := sees) (H := H)
    (y := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.2) (p := x) analyticAt_snd i
  exact anSum_da fun i => anAdd_da (anAdd_da
    (anMul_da (anMul_da (anWeightDot_da (hw i) (anAdd_da (anAdd_da
      (anMul_da (anConst_da _) (anTranspose_da hn))
      (anMul_da (anMul_da hn (anConst_da _)) (anConst_da _)))
      (anMul_da (anMul_da hn (anConst_da _)) (anTranspose_da hn)))) hn) (anConst_da _))
    (anMul_da (anMul_da (hw i) (anConst_da _)) (anConst_da _)))
    (anMul_da (anMul_da (hw i) hn) (anConst_da _))

end Analytic

/-! ### The block and its derivative -/

section Block

variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh]

/-- Helper: the read and the write of the block, with their columns and rows named by heads and
coordinates; the first factor is left as it is. -/
private noncomputable def dirEquiv_da (M : Type*) [AddCommGroup M] [Module ℝ M]
    (hb : IsAttentionBlock A k sees H dh) :
    (M × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) ≃ₗ[ℝ]
      (M × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) :=
  (LinearEquiv.refl ℝ M).prodCongr ((Matrix.reindexLinearEquiv ℝ ℝ (Equiv.refl d) hb.er).prodCongr
    (Matrix.reindexLinearEquiv ℝ ℝ hb.ew (Equiv.refl d)))

/-- Helper: an attention block as a function of the hidden state, the read and the write. -/
private noncomputable def attnMap_da (sees : T → T → Prop) [DecidableRel sees]
    (q : Dir_da T d H dh) : Matrix T d ℝ :=
  attentionBlock sees (headPart Sum.inl q.2.1) (headPart (Sum.inr ∘ Sum.inl) q.2.1)
    (headPart (Sum.inr ∘ Sum.inr) q.2.1) (headOutPart q.2.2) q.1

omit [DecidableEq d] in
/-- Helper: the block of `A` is the attention block of its heads. -/
private theorem block_eq_da (hb : IsAttentionBlock A k sees H dh)
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    A.f k (q.1 * q.2.1) * q.2.2 = attnMap_da sees (dirEquiv_da (Matrix T d ℝ) hb q) := by
  have h1 := f_attention_mul (L := 1) sees (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H)
    (fun _ => dh) 0 q.1 (q.2.1.submatrix id hb.er.symm) (q.2.2.submatrix hb.ew.symm id)
  refine Eq.trans ?_ h1
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp hb.ew]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hb.f_eq]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq d] in
/-- Helper: an attention block is analytic in the hidden state, the read and the write. -/
private theorem analyticAt_attnMap_da (q : Dir_da T d H dh) :
    AnalyticAt ℝ (attnMap_da sees : Dir_da T d H dh → Matrix T d ℝ) q := by
  have hn : AnalyticAt ℝ (fun q : Dir_da T d H dh => q.1) q := analyticAt_fst
  have hR : AnalyticAt ℝ (fun q : Dir_da T d H dh => q.2.1) q := analyticAt_fst.comp analyticAt_snd
  have hW : AnalyticAt ℝ (fun q : Dir_da T d H dh => q.2.2) q := analyticAt_snd.comp analyticAt_snd
  have hp : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i,
      AnalyticAt ℝ (fun q : Dir_da T d H dh => headPart f q.2.1 i) q := fun f i =>
    anMk_da fun a m => anEntry_da hR a (i, f m)
  have ho : ∀ i, AnalyticAt ℝ (fun q : Dir_da T d H dh => headOutPart q.2.2 i) q := fun i =>
    anMk_da fun m a => anEntry_da hW (i, m) a
  have hs : ∀ i, AnalyticAt ℝ (fun q : Dir_da T d H dh =>
      q.1 * ((Real.sqrt (Fintype.card dh))⁻¹ • (headPart Sum.inl q.2.1 i
        * (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)ᵀ)) * q.1ᵀ) q := fun i =>
    anMul_da (anMul_da hn (anSmul_da analyticAt_const (anMul_da (hp _ i)
      (anTranspose_da (hp _ i))))) (anTranspose_da hn)
  have hw : ∀ i, AnalyticAt ℝ (fun q : Dir_da T d H dh => attnWeights sees
      (q.1 * ((Real.sqrt (Fintype.card dh))⁻¹ • (headPart Sum.inl q.2.1 i
        * (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)ᵀ)) * q.1ᵀ)) q := fun i => by
    have h := (analyticOnNhd_attnWeights (T := T) sees _ (Set.mem_univ _)).comp (hs i)
    exact h
  exact anSum_da fun i => anMul_da (anMul_da (hw i) hn) (anMul_da (hp _ i) (ho i))

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_da {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_da {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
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
private theorem hasDerivAt_transpose_da {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {τ : ℝ} (hA : HasDerivAt A A' τ) :
    HasDerivAt (fun s => (A s)ᵀ) A'ᵀ τ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA j) i

omit [Fintype d] [DecidableEq d] in
/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights_da {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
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
private theorem hasDerivAt_headsOut_da {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ C : ℝ → H → Matrix d d ℝ} {Γd Cd : H → Matrix d d ℝ} {τ : ℝ} (hn : HasDerivAt n nd τ)
    (hΓ : ∀ i, HasDerivAt (fun s => Γ s i) (Γd i) τ)
    (hC : ∀ i, HasDerivAt (fun s => C s i) (Cd i) τ) :
    HasDerivAt (fun s => headsOut (C s) (headWeights sees (Γ s) (n s)) (n s))
      (headsDot (Γ τ) (C τ) Γd Cd (headWeights sees (Γ τ) (n τ)) nd (n τ)) τ := by
  unfold headsOut headsDot
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hZ := hasDerivAt_matMul_da (hasDerivAt_matMul_da hn (hΓ i)) (hasDerivAt_transpose_da hn)
  have hP := hasDerivAt_attnWeights_da (sees := sees) hZ
  have h := hasDerivAt_matMul_da (hasDerivAt_matMul_da hP hn) (hC i)
  refine h.congr_deriv ?_
  have hscore : (nd * Γ τ i + n τ * Γd i) * (n τ)ᵀ + n τ * Γ τ i * ndᵀ
      = scoreDot (Γ τ) Γd nd (n τ) i := by
    rw [scoreDot, Matrix.add_mul]
    abel
  rw [hscore, Matrix.add_mul]
  rfl

omit [DecidableEq d] in
/-- Helper: **the derivative of an attention block** in the hidden state, the read and the write,
for the queries `λ Q_i`, the keys `K_i`, the values `VV_i` and the outputs `OO_i`, written with its
attention weights. -/
private theorem fderiv_attnMap_da [DecidableEq T] (Q K VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (q₀ q : Dir_da T d H dh)
    (hQ : headPart Sum.inl q₀.2.1 = fun i => lam • Q i)
    (hK : headPart (Sum.inr ∘ Sum.inl) q₀.2.1 = K) (hV : headPart (Sum.inr ∘ Sum.inr) q₀.2.1 = VV)
    (hO : headOutPart q₀.2.2 = OO) (y : H → OffDiag sees → ℝ)
    (hy : offWeights sees y = headWeights sees
      (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (lam • Q i * (K i)ᵀ)) q₀.1) :
    fderiv ℝ (attnMap_da sees : Dir_da T d H dh → Matrix T d ℝ) q₀ q
      = dotAttention sees Q K VV OO lam (q₀.1, y) q := by
  have h1 : HasDerivAt (fun τ : ℝ => attnMap_da sees (q₀ + τ • q))
      (fderiv ℝ (attnMap_da sees : Dir_da T d H dh → Matrix T d ℝ) q₀ q) 0 :=
    (analyticAt_attnMap_da q₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line_da q₀ q) (by simp only [zero_smul, add_zero])
  have h2 := hasDerivAt_headsOut_da (sees := sees) (τ := 0)
    (n := fun τ : ℝ => q₀.1 + τ • q.1) (hasDerivAt_line_da q₀.1 q.1)
    (Γ := fun τ i => (Real.sqrt (Fintype.card dh))⁻¹
      • ((lam • Q i + τ • headPart Sum.inl q.2.1 i)
          * (K i + τ • headPart (Sum.inr ∘ Sum.inl) q.2.1 i)ᵀ))
    (C := fun τ i => (VV i + τ • headPart (Sum.inr ∘ Sum.inr) q.2.1 i)
          * (OO i + τ • headOutPart q.2.2 i))
    (Γd := fun i => (Real.sqrt (Fintype.card dh))⁻¹
      • (headPart Sum.inl q.2.1 i * (K i)ᵀ
        + lam • Q i * (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)ᵀ))
    (Cd := fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
    (fun i => by
      have := (hasDerivAt_matMul_da (hasDerivAt_line_da (lam • Q i)
        (headPart Sum.inl q.2.1 i)) (hasDerivAt_transpose_da (hasDerivAt_line_da
        (K i) (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)))).const_smul
          ((Real.sqrt (Fintype.card dh))⁻¹)
      simp only [zero_smul, add_zero] at this
      exact this)
    (fun i => by
      have := hasDerivAt_matMul_da (hasDerivAt_line_da (VV i)
        (headPart (Sum.inr ∘ Sum.inr) q.2.1 i)) (hasDerivAt_line_da (OO i)
        (headOutPart q.2.2 i))
      simp only [zero_smul, add_zero] at this
      exact this)
  simp only [zero_smul, add_zero] at h2
  rw [← hy] at h2
  -- the two curves agree
  have hfun : (fun τ : ℝ => attnMap_da sees (q₀ + τ • q))
      = fun τ : ℝ => headsOut (fun i => (VV i + τ • headPart (Sum.inr ∘ Sum.inr) q.2.1 i)
          * (OO i + τ • headOutPart q.2.2 i))
        (headWeights sees (fun i => (Real.sqrt (Fintype.card dh))⁻¹
          • ((lam • Q i + τ • headPart Sum.inl q.2.1 i)
            * (K i + τ • headPart (Sum.inr ∘ Sum.inl) q.2.1 i)ᵀ)) (q₀.1 + τ • q.1))
        (q₀.1 + τ • q.1) := by
    funext τ
    have e : ∀ i, lam • Q i = headPart Sum.inl q₀.2.1 i := fun i => (congrFun hQ i).symm
    simp only [e]
    rw [← hK, ← hV, ← hO]
    rfl
  rw [hfun] at h1
  exact h1.unique h2

end Block

/-! ### The map before the read, and the output near equal rows -/

section Rows

omit [Fintype T] [DecidableEq d] in
/-- Helper: `‖v‖² / d > 0` for a row `v ≠ 0`. -/
private theorem dotProduct_self_div_pos_da {v : d → ℝ} (hv : v ≠ 0) :
    0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) := by
  have h1 : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
      (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  obtain ⟨j, -⟩ := Function.ne_iff.1 hv
  exact div_pos h1 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩))

omit [DecidableEq d] in
/-- Helper: `chi0 z` is analytic at every matrix without a zero row. -/
private theorem analyticAt_chi0_da (z : Bool) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    AnalyticAt ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h := by
  cases z
  · exact analyticAt_id
  · exact analyticAt_rmsNorm_zero h hh

omit [DecidableEq d] in
/-- Helper: the kernel of `𝐃χ(h)` is contained in `Rad(h)`. -/
private theorem rad0_of_fderiv_chi0_da (z : Bool) (h u : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0)
    (hu : fderiv ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h u = 0) : Rad0 z h u := by
  cases z
  · -- `χ` is the identity
    have e : fderiv ℝ (chi0 false : Matrix T d ℝ → Matrix T d ℝ) h = ContinuousLinearMap.id ℝ _ :=
      fderiv_id
    rw [e] at hu
    intro t
    exact ⟨0, by rw [zero_smul]; exact congrFun hu t, fun _ => rfl⟩
  · -- row `t` is `ρ⁻¹ u_t - c h_t`
    intro t
    have e := congrFun ((fderiv_rmsNorm_zero_apply h u hh).symm.trans hu) t
    have hs := Real.sqrt_pos.2 (dotProduct_self_div_pos_da (hh t))
    have e' : (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ • u t
        - ((h t ⬝ᵥ u t) / (Fintype.card d : ℝ)
          * (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ ^ 3) • h t = 0 := e
    refine ⟨Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)) * ((h t ⬝ᵥ u t) / (Fintype.card d : ℝ)
          * (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ ^ 3), ?_, fun h0 => by
            cases h0⟩
    rw [mul_smul, ← sub_eq_zero.1 e', smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

omit [Fintype T] [DecidableEq d] in
/-- Helper: `h` is `chi0 z h` up to positive factors of the rows. -/
private theorem exists_factor_da (z : Bool) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    ∃ c : T → ℝ, (∀ t, 0 < c t) ∧ (z = false → c = 1) ∧ ∀ t, c t • chi0 z h t = h t := by
  cases z
  · exact ⟨1, fun _ => one_pos, fun _ => rfl, fun t => one_smul _ _⟩
  · have hs := fun t => Real.sqrt_pos.2 (dotProduct_self_div_pos_da (hh t))
    refine ⟨fun t => Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)), hs,
      fun h0 => absurd h0 (by decide), fun t => ?_⟩
    show _ • ((Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ) + 0))⁻¹ • h t) = h t
    rw [add_zero, smul_smul, mul_inv_cancel₀ (hs t).ne', one_smul]

omit [DecidableEq d] in
/-- Helper: the derivative of `chi0 z` maps `u` to a multiple of the rows of `chi0 z h` only for
`u ∈ Rad(h)`: for RMSNorm it is orthogonal to the rows. -/
private theorem rad0_of_rad0_fderiv_da (z : Bool) (h u : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0)
    (hu : Rad0 z (chi0 z h) (fderiv ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h u)) :
    Rad0 z h u := by
  refine rad0_of_fderiv_chi0_da z h u hh ?_
  cases z
  · funext t
    obtain ⟨a, ha, ha0⟩ := hu t
    rw [ha, ha0 rfl, zero_smul]
    rfl
  · funext t
    obtain ⟨a, ha, -⟩ := hu t
    obtain ⟨c, hc, -, hch⟩ := exists_factor_da true h hh
    have hq := dotProduct_self_div_pos_da (hh t)
    have hs := Real.sqrt_pos.2 hq
    have hsq := Real.sq_sqrt hq.le
    have hd0 : (Fintype.card d : ℝ) ≠ 0 := fun h0 => by rw [h0, div_zero] at hq; exact hq.false
    -- the derivative is orthogonal to `h_t`
    have horth : fderiv ℝ (chi0 true : Matrix T d ℝ → Matrix T d ℝ) h u t ⬝ᵥ h t = 0 := by
      have e : fderiv ℝ (chi0 true : Matrix T d ℝ → Matrix T d ℝ) h u t
          = (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ • u t
            - ((h t ⬝ᵥ u t) / (Fintype.card d : ℝ)
              * (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ ^ 3) • h t :=
        congrFun (fderiv_rmsNorm_zero_apply h u hh) t
      rw [e, sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm (u t)]
      obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)) := ⟨_, rfl⟩
      rw [← hr] at hs hsq ⊢
      have h1 : h t ⬝ᵥ h t = r ^ 2 * (Fintype.card d : ℝ) := by
        rw [hsq, div_mul_cancel₀ _ hd0]
      rw [h1]
      simp only [smul_eq_mul]
      field_simp
      ring
    -- a multiple of `h_t` that is orthogonal to `h_t` is `0`
    have hhh : h t ⬝ᵥ h t ≠ 0 := fun h0 => hh t (dotProduct_self_eq_zero.1 h0)
    have h2 : chi0 true h t ⬝ᵥ h t ≠ 0 := fun h0 => hhh (by
      conv_lhs => rw [← hch t]
      rw [smul_dotProduct, hch t, h0, smul_zero])
    rw [ha, smul_dotProduct, smul_eq_mul] at horth
    rw [ha, (mul_eq_zero.1 horth).resolve_right h2, zero_smul]
    rfl

omit [Fintype T] [DecidableEq d] in
/-- Helper: the output `u S` of the direction `u`, with `S` invertible. -/
private theorem rad0_of_rad0_mul_da [DecidableEq d] (z : Bool) (n u : Matrix T d ℝ)
    {S S' : Matrix d d ℝ} (hS : S * S' = 1) (hu : Rad0 z (n * S) (u * S)) : Rad0 z n u := by
  intro t
  obtain ⟨a, ha, ha0⟩ := hu t
  refine ⟨a, ?_, ha0⟩
  have h1 := congrArg (· ᵥ* S') ha
  simp only [Matrix.mul_apply_eq_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul, hS,
    Matrix.vecMul_one] at h1
  exact h1

omit [Fintype T] in
/-- Helper: **the row `v` before the block:** `v S = v'` for `S = τ diag(s)`, where `τ` is chosen
such that `chi0 z` does not change `1 v`. -/
private theorem exists_row_da (z : Bool) {s : d → ℝ} (hs : ∀ a, 0 < s a) {v' : d → ℝ}
    (hv' : v' ≠ 0) : ∃ τ : ℝ, 0 < τ ∧ ∃ v : d → ℝ, v ≠ 0 ∧
      v ᵥ* Matrix.diagonal (fun a => τ * s a) = v' ∧ chi0 z (rowsEq T v) = rowsEq T v := by
  obtain ⟨w, hw⟩ : ∃ w : d → ℝ, ∀ a, w a = v' a / s a := ⟨fun a => v' a / s a, fun _ => rfl⟩
  have hw0 : w ≠ 0 := fun h0 => hv' (funext fun a => by
    have h1 := hw a
    rw [h0, Pi.zero_apply, eq_comm, div_eq_zero_iff] at h1
    exact h1.resolve_right (hs a).ne')
  have hmul : ∀ τ : ℝ, 0 < τ → (τ⁻¹ • w) ᵥ* Matrix.diagonal (fun a => τ * s a) = v' := by
    intro τ hτ
    funext a
    rw [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul, hw]
    have := (hs a).ne'
    field_simp
  have hq := dotProduct_self_div_pos_da hw0
  cases z
  · exact ⟨1, one_pos, (1 : ℝ)⁻¹ • w, by rwa [inv_one, one_smul], hmul 1 one_pos, rfl⟩
  · obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ)) := ⟨_, rfl⟩
    have hτ0 : 0 < τ := by rw [hτ]; exact Real.sqrt_pos.2 hq
    have hsq : τ ^ 2 = (w ⬝ᵥ w) / (Fintype.card d : ℝ) := by rw [hτ]; exact Real.sq_sqrt hq.le
    refine ⟨τ, hτ0, τ⁻¹ • w, smul_ne_zero (inv_ne_zero hτ0.ne') hw0, hmul τ hτ0, ?_⟩
    funext t
    show (Real.sqrt (((τ⁻¹ • w) ⬝ᵥ (τ⁻¹ • w)) / (Fintype.card d : ℝ) + 0))⁻¹ • (τ⁻¹ • w) = τ⁻¹ • w
    have h1 : ((τ⁻¹ • w) ⬝ᵥ (τ⁻¹ • w)) / (Fintype.card d : ℝ) + 0 = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, add_zero, mul_div_assoc,
        mul_div_assoc, ← hsq]
      field_simp
    rw [h1, Real.sqrt_one, inv_one, one_smul]

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

omit [DecidableEq d] in
/-- Helper: with all weights on the token itself, the output is `n S`. -/
private theorem headsOut_zero_da (C : H → Matrix d d ℝ) (n : Matrix T d ℝ) :
    headsOut C (offWeights sees (0 : H → OffDiag sees → ℝ)) n = n * ∑ i, C i := by
  unfold headsOut
  simp only [offWeights_zero_da, Matrix.one_mul, Matrix.mul_sum]

omit [DecidableEq d] in
/-- Helper: **equal rows stay equal**, for all weights with row sums `1`. -/
private theorem headsOut_rowsEq_da (C : H → Matrix d d ℝ) (y : H → OffDiag sees → ℝ)
    (v : d → ℝ) : headsOut C (offWeights sees y) (rowsEq T v) = rowsEq T (v ᵥ* ∑ i, C i) := by
  have h1 : ∀ i, offWeights sees y i * rowsEq T v = rowsEq T v := fun i => by
    ext t a
    rw [Matrix.mul_apply]
    show ∑ s, offWeights sees y i t s * v a = v a
    rw [← Finset.sum_mul, offWeights_row_sum_da, one_mul]
  unfold headsOut
  simp only [h1]
  rw [← Matrix.mul_sum]
  rfl

omit [DecidableEq d] in
/-- Helper: **the ball of hidden states:** near `1 v` no row vanishes, and the outputs with all free
weights in the ball of radius `2` lie in the neighbourhood `O` of `1 v'`, as the closed ball is
compact and the output at `1 v` is `1 v'` for all weights. -/
private theorem exists_ball_da (z : Bool) (C : H → Matrix d d ℝ) {v v' : d → ℝ} (hv : v ≠ 0)
    (hvS : v ᵥ* ∑ i, C i = v') (hχ : chi0 z (rowsEq T v) = rowsEq T v) {O : Set (Matrix T d ℝ)}
    (hO : O ∈ 𝓝 (rowsEq T v')) :
    ∃ r : ℝ, 0 < r ∧ ∀ h ∈ Metric.ball (rowsEq T v) r, (∀ t, h t ≠ 0) ∧
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        headsOut C (offWeights sees y) (chi0 z h) ∈ O := by
  have hne : ∀ t, rowsEq T v t ≠ 0 := fun _ => hv
  have h1 : ∀ᶠ h : Matrix T d ℝ in 𝓝 (rowsEq T v), ∀ t, h t ≠ 0 :=
    eventually_all.2 fun t => (continuous_apply t).continuousAt.eventually_ne (hne t)
  have h2 : ∀ᶠ h : Matrix T d ℝ in 𝓝 (rowsEq T v),
      ∀ y ∈ Metric.closedBall (0 : H → OffDiag sees → ℝ) 2,
        headsOut C (offWeights sees y) (chi0 z h) ∈ O := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : ContinuousAt (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        (chi0 z x.1, x.2)) (rowsEq T v, y) :=
      (ContinuousAt.comp (g := chi0 z) (f := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.1)
        (x := (rowsEq T v, y)) (analyticAt_chi0_da z _ hne).continuousAt continuousAt_fst).prodMk
        continuousAt_snd
    have ho := (analyticOnNhd_out_da (sees := sees) C (chi0 z (rowsEq T v), y)
      (Set.mem_univ _)).continuousAt
    have hco := ContinuousAt.comp (f := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        (chi0 z x.1, x.2)) (x := (rowsEq T v, y)) ho hc
    refine hco.eventually_mem ?_
    show O ∈ 𝓝 (headsOut C (offWeights sees y) (chi0 z (rowsEq T v)))
    rw [hχ, headsOut_rowsEq_da, hvS]
    exact hO
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  exact ⟨r, hr, fun h hh => ⟨(h3 h hh).1,
    fun y hy => (h3 h hh).2 y (Metric.ball_subset_closedBall hy)⟩⟩

/-- Helper: **the outputs contain an open set**, up to positive factors of the rows: at `y = 0` they
are the `h S`. -/
private theorem out_open_da (z : Bool) (C : H → Matrix d d ℝ) {S' : Matrix d d ℝ}
    (hS : (∑ i, C i) * S' = 1) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) :
    (interior {h' : Matrix T d ℝ | ∃ c : T → ℝ, (∀ t, 0 < c t) ∧ (z = false → c = 1) ∧
      ∃ h ∈ B, ∃ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2, h' = Matrix.of fun t =>
        c t • headsOut C (offWeights sees y) (chi0 z h) t}).Nonempty := by
  have hS2 : S' * ∑ i, C i = 1 := mul_eq_one_comm.1 hS
  obtain ⟨h₀, hh₀⟩ := hBn
  have hcont : Continuous fun h' : Matrix T d ℝ => h' * S' :=
    Continuous.matrix_mul continuous_id continuous_const
  refine ⟨h₀ * ∑ i, C i, interior_maximal (s := _) (t := (fun h' => h' * S') ⁻¹' B) ?_
    (hB.preimage hcont) ?_⟩
  · intro h' hh'
    obtain ⟨c, hc, hc1, hch⟩ := exists_factor_da z (h' * S') (hB0 _ hh')
    refine ⟨c, hc, hc1, h' * S', hh', 0, Metric.mem_ball_self two_pos, ?_⟩
    funext t
    rw [headsOut_zero_da]
    show h' t = c t • (chi0 z (h' * S') * ∑ i, C i) t
    rw [Matrix.mul_apply_eq_vecMul, ← Matrix.smul_vecMul, hch, ← Matrix.mul_apply_eq_vecMul,
      Matrix.mul_assoc, hS2, Matrix.mul_one]
  · show h₀ * (∑ i, C i) * S' ∈ B
    rw [Matrix.mul_assoc, hS, Matrix.mul_one]
    exact hh₀

end Rows

/-! ### The data -/

section Data

variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh]

/-- Helper: the read with the queries `λ Q_i`, the keys `K_i` and the values `VV_i`. -/
private def readOf_da (Q K VV : H → Matrix d dh ℝ) (lam : ℝ) :
    Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ := Matrix.of fun a j =>
  Sum.elim (fun m => (lam • Q j.1) a m) (Sum.elim (fun m => K j.1 a m) fun m => VV j.1 a m) j.2

/-- Helper: the write with the outputs `OO_i`. -/
private def writeOf_da (OO : H → Matrix dh d ℝ) : Matrix (H × dh) d ℝ :=
  Matrix.of fun p b => OO p.1 p.2 b

omit [Fintype d] [DecidableEq d] in
/-- Helper: the read and the write with their own names of the columns and rows. -/
private theorem dirEquiv_readOf_da (hb : IsAttentionBlock A k sees H dh) (n : Matrix T d ℝ)
    (X : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (Y : Matrix (H × dh) d ℝ) :
    dirEquiv_da (Matrix T d ℝ) hb (n, X.submatrix id hb.er, Y.submatrix hb.ew id) = (n, X, Y) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext a j
    show X a (hb.er (hb.er.symm j)) = X a j
    rw [Equiv.apply_symm_apply]
  · ext p b
    show Y (hb.ew (hb.ew.symm p)) b = Y p b
    rw [Equiv.apply_symm_apply]

omit [DecidableEq d] in
/-- Helper: the derivative of the block of `A` is that of the attention block of its heads. -/
private theorem fderiv_block_da (hb : IsAttentionBlock A k sees H dh)
    (q₀ q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) q₀ q
      = fderiv ℝ (attnMap_da sees : Dir_da T d H dh → Matrix T d ℝ)
          (dirEquiv_da (Matrix T d ℝ) hb q₀) (dirEquiv_da (Matrix T d ℝ) hb q) := by
  have hf : (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
      A.f k (q.1 * q.2.1) * q.2.2)
      = fun q => attnMap_da sees (dirEquiv_da (Matrix T d ℝ) hb q) :=
    funext fun q => block_eq_da hb q
  rw [hf]
  have hE := (LinearMap.toContinuousLinearMap
    (dirEquiv_da (Matrix T d ℝ) hb).toLinearMap).hasFDerivAt (x := q₀)
  have hc := HasFDerivAt.comp q₀ (analyticAt_attnMap_da (sees := sees)
    (dirEquiv_da (Matrix T d ℝ) hb q₀)).differentiableAt.hasFDerivAt hE
  exact DFunLike.congr_fun hc.fderiv q

omit [DecidableEq d] in
/-- Helper: **`FreeCount` does not depend on the names** of the columns of the read and of the rows
of the write. -/
private theorem freeCount_transport_da (hb : IsAttentionBlock A k sees H dh) {z : Bool} {Y : Type*}
    {B : Set (Matrix T d ℝ)} {W : Set Y} {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Dir_da T d H dh → Matrix T d ℝ}
    {dotl' : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ →
      Matrix T d ℝ} {O : Set (Matrix T d ℝ)} {N : ℕ}
    (hdot : ∀ p q, dotl' p q = dotl p (dirEquiv_da (Matrix T d ℝ) hb q))
    (h : FreeCount z B W out dotl O N) : FreeCount z B W out dotl' O N := by
  obtain ⟨Zp, K, hK, h1⟩ := h
  let E := dirEquiv_da (Matrix d d ℝ) hb
  refine ⟨Zp ∘ₗ E.toLinearMap, K.comap E.toLinearMap, le_trans ?_ hK,
    fun p U F hU hOU hhom hF => ?_⟩
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := E.toLinearMap.restrict (p := K.comap E.toLinearMap) (q := K) fun _ hx => hx) ?_
    intro x y hxy
    exact Subtype.ext (E.injective (congrArg Subtype.val hxy))
  · have h2 := h1 (E p) U F hU hOU hhom fun h hh y hy ho => by
      have h3 := hF h hh y hy ho
      rw [hdot] at h3
      exact h3
    refine ⟨fun h hh y hy => ?_, h2.2⟩
    rw [hdot]
    exact h2.1 h hh y hy

variable [DecidableEq T]

/-- Helper: the coefficients of `λ^0` and `λ^1` in the derivative of the output. -/
private noncomputable def dotCoeff_da (hb : IsAttentionBlock A k sees H dh)
    (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (a : ℤ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap
    ((if a = 0 then dotLin_da Q K VV OO 0 p else dotLin_da Q K VV OO 1 p - dotLin_da Q K VV OO 0 p)
      ∘ₗ (dirEquiv_da (Matrix T d ℝ) hb).toLinearMap)

omit [DecidableEq d] in
/-- Helper: the derivative of the output for `λ` is the sum of its two coefficients. -/
private theorem sum_dotCoeff_da (hb : IsAttentionBlock A k sees H dh)
    (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • dotCoeff_da hb Q K VV OO a p) q
      = dotAttention sees Q K VV OO lam p (dirEquiv_da (Matrix T d ℝ) hb q) := by
  rw [Finset.sum_pair (by decide), zpow_zero, zpow_one, one_smul]
  exact dotAttention_affine_da Q K VV OO lam p _

omit [DecidableEq d] in
/-- Helper: the coefficients are analytic in the hidden state and the free weights. -/
private theorem analyticOnNhd_dotCoeff_da (hb : IsAttentionBlock A k sees H dh)
    (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (a : ℤ)
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    AnalyticOnNhd ℝ (fun p => dotCoeff_da hb Q K VV OO a p q) Set.univ := by
  have h := fun lam => analyticOnNhd_dotAttention_da (sees := sees) Q K VV OO lam
    (dirEquiv_da (Matrix T d ℝ) hb q)
  by_cases ha : a = 0
  · subst ha
    exact h 0
  · have e : (fun p => dotCoeff_da hb Q K VV OO a p q)
        = fun p => dotAttention sees Q K VV OO 1 p (dirEquiv_da (Matrix T d ℝ) hb q)
          - dotAttention sees Q K VV OO 0 p (dirEquiv_da (Matrix T d ℝ) hb q) := by
      funext p
      unfold dotCoeff_da
      rw [ite_eq_right ha]
      rfl
    rw [e]
    exact (h 1).sub (h 0)

omit [DecidableEq d] [Fintype H] in
/-- Helper: the attention weights of the block with the queries `λ Q_i` at `n` are `offWeights` of
the free family. -/
private theorem offWeights_family_da (hrefl : ∀ t, sees t t) (Q K : H → Matrix d dh ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) :
    offWeights sees (fun i p => attnWeights sees
        (n * (lam • ((Real.sqrt (Fintype.card dh))⁻¹ • (Q i * (K i)ᵀ))) * nᵀ) p.1.1 p.1.2)
      = headWeights sees
        (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (lam • Q i * (K i)ᵀ)) n := by
  rw [attnWeights_eq_da hrefl fun i =>
    n * (lam • ((Real.sqrt (Fintype.card dh))⁻¹ • (Q i * (K i)ᵀ))) * nᵀ]
  funext i
  have h : lam • ((Real.sqrt (Fintype.card dh))⁻¹ • (Q i * (K i)ᵀ))
      = (Real.sqrt (Fintype.card dh))⁻¹ • (lam • Q i * (K i)ᵀ) := by
    rw [Matrix.smul_mul, smul_comm]
  show attnWeights sees _ = attnWeights sees _
  rw [h]

omit [DecidableEq d] in
/-- Helper: the output of the block, written with the free family. -/
private theorem block_family_da (hb : IsAttentionBlock A k sees H dh) (hrefl : ∀ t, sees t t)
    (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ) (n : Matrix T d ℝ) :
    A.f k (n * (readOf_da Q K VV lam).submatrix id hb.er) * (writeOf_da OO).submatrix hb.ew id
      = headsOut (fun i => VV i * OO i) (offWeights sees fun i p => attnWeights sees
        (n * (lam • ((Real.sqrt (Fintype.card dh))⁻¹ • (Q i * (K i)ᵀ))) * nᵀ) p.1.1 p.1.2) n := by
  refine (block_eq_da hb (n, (readOf_da Q K VV lam).submatrix id hb.er,
    (writeOf_da OO).submatrix hb.ew id)).trans ?_
  rw [dirEquiv_readOf_da, offWeights_family_da hrefl]
  rfl

omit [DecidableEq d] in
/-- Helper: the derivative of the block, written with the free family. -/
private theorem fderiv_family_da (hb : IsAttentionBlock A k sees H dh) (hrefl : ∀ t, sees t t)
    (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ) (n : Matrix T d ℝ) :
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) (n, (readOf_da Q K VV lam).submatrix id hb.er,
          (writeOf_da OO).submatrix hb.ew id)
      = ∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • dotCoeff_da hb Q K VV OO a
        (n, fun i p => attnWeights sees
          (n * (lam • ((Real.sqrt (Fintype.card dh))⁻¹ • (Q i * (K i)ᵀ))) * nᵀ) p.1.1 p.1.2) := by
  refine ContinuousLinearMap.ext fun q => ?_
  refine (fderiv_block_da hb _ q).trans (Eq.trans ?_ (sum_dotCoeff_da hb Q K VV OO lam _ q).symm)
  rw [dirEquiv_readOf_da]
  exact fderiv_attnMap_da Q K VV OO lam (n, readOf_da Q K VV lam, writeOf_da OO) _ rfl rfl rfl rfl _
    (offWeights_family_da hrefl Q K lam n)

end Data

/-- **An attention block has the data of the step** around every hidden state with equal rows
`v' ≠ 0`, with `N = g + 2 H d_h²`: heads of width `d_h ≤ d` and total width `H d_h ≥ d ≥ 2`, every
token sees itself, and some token sees another one. -/
theorem nonempty_blockData_attention [Nonempty T] {A : Arch T d L} {k : Fin L} (z : Bool)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) (H dh : Type) [Fintype H] [Fintype dh] (hb : IsAttentionBlock A k sees H dh)
    (hd : 2 ≤ Fintype.card d) (hdh : Fintype.card dh ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (v' : d → ℝ) (hv' : v' ≠ 0)
    (O : Set (Matrix T d ℝ)) (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockData A k z (symDim z d + 2 * (Fintype.card H * Fintype.card dh ^ 2)) O) := by
  classical
  have hdhne : Nonempty dh := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Fintype.card_eq_zero (α := dh), mul_zero] at hH
    omega
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  -- the weights: generic queries and keys, coordinates `J_i` that cover `d`, and `τ` and `v`
  obtain ⟨Q, K, hQ, hK, hΓ⟩ := exists_queries_keys_da (H := H) (dh := dh) hd hdh hc
  obtain ⟨J, hJ⟩ := exists_cover_da (H := H) (dh := dh) hdh hH
  obtain ⟨e, he⟩ : ∃ e : H → ℕ, Function.Injective e :=
    ⟨fun i => Fintype.equivFin H i, fun i j h => (Fintype.equivFin H).injective (Fin.ext h)⟩
  obtain ⟨s, hs0, hsum⟩ := exists_sum_values_da J hJ e
  obtain ⟨τ, hτ, v, hv, hvS, hχ⟩ := exists_row_da (T := T) z hs0 hv'
  rw [← hsum τ] at hvS
  have hS : (∑ i, coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
      * Matrix.diagonal (fun a => (τ * s a)⁻¹) = 1 := by
    rw [hsum τ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun a => mul_inv_cancel₀ (mul_pos hτ (hs0 a)).ne')
  -- the ball `B`
  obtain ⟨r, hr, hB⟩ := exists_ball_da (sees := sees) z
    (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)) hv hvS hχ hO
  have hvB : rowsEq T v ∈ Metric.ball (rowsEq T v) r := Metric.mem_ball_self hr
  have hBc : IsPreconnected (Metric.ball (rowsEq T v) r) :=
    (convex_ball (rowsEq T v) r).isPreconnected
  have hcount := freeCount_attention z hd sees hrefl t₁ t₂ h12 hs Q K hQ hK J hJ e he τ hτ 1 one_pos
    v hv (Metric.ball (rowsEq T v) r) Metric.isOpen_ball hBc hvB (fun h hh => (hB h hh).1) O
    fun h hh => (hB h hh).2
  exact ⟨{
    Y := H → OffDiag sees → ℝ
    v := v
    B := Metric.ball (rowsEq T v) r
    isOpen_B := Metric.isOpen_ball
    isPreconnected_B := hBc
    mem_B := hvB
    ne_zero_B := fun h hh => (hB h hh).1
    W := Metric.ball 0 2
    isOpen_W := Metric.isOpen_ball
    isPreconnected_W := (convex_ball _ _).isPreconnected
    nonempty_W := ⟨0, Metric.mem_ball_self two_pos⟩
    R := fun lam => (readOf_da Q K (fun i => coordValues (J i)) lam).submatrix id hb.er
    V := fun _ => (writeOf_da fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ).submatrix hb.ew id
    wf := _
    isFree := freeFamily_attnWeights z hd sees hrefl _ hΓ _ Metric.isOpen_ball
      fun h hh => (hB h hh).1
    out := fun p => headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
      (offWeights sees p.2) p.1
    analytic_out := analyticOnNhd_out_da _
    S := {0, 1}
    dot := dotCoeff_da hb Q K (fun i => coordValues (J i))
      fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ
    analytic_dot := fun a _ q => analyticOnNhd_dotCoeff_da hb _ _ _ _ a q
    out_eq := Eventually.of_forall fun lam h _ => block_family_da hb hrefl Q K _ _ lam (chi0 z h)
    dot_eq := Eventually.of_forall fun lam h _ => fderiv_family_da hb hrefl Q K _ _ lam (chi0 z h)
    out_mem := fun h hh => (hB h hh).2
    out_open := out_open_da z _ hS Metric.isOpen_ball ⟨_, hvB⟩ fun h hh => (hB h hh).1
    injective := by
      -- at `y = 0` every token puts all its weight on itself
      refine ⟨1, one_pos, rowsEq T v, hvB, 0, Metric.mem_ball_self two_pos, fun u hu => ?_⟩
      rw [sum_dotCoeff_da] at hu
      have h1 := dotAttention_zero_da (sees := sees) Q K (fun i => coordValues (J i))
        (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) 1 (chi0 z (rowsEq T v))
        (fderiv ℝ (chi0 z) (rowsEq T v) u)
      have hu' : Rad0 z (headsOut _ (offWeights sees 0) (chi0 z (rowsEq T v)))
        (dotAttention sees Q K _ _ 1 (chi0 z (rowsEq T v), 0)
          (fderiv ℝ (chi0 z) (rowsEq T v) u, 0, 0)) := hu
      rw [h1, headsOut_zero_da] at hu'
      exact rad0_of_rad0_fderiv_da z _ u (fun _ => hv) (rad0_of_rad0_mul_da z _ _ hS hu')
    count := ⟨1, one_pos, freeCount_transport_da hb
      (fun p q => sum_dotCoeff_da hb Q K _ _ 1 p q) hcount⟩ }⟩

end Skips
