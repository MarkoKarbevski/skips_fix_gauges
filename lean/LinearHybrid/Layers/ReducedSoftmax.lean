import LinearHybrid.General.Reducible
import LinearHybrid.Layers.Attention

/-!
# The exact reduction of softmax attention without an output gate

Paper, Appendix C: "For the other layers see" Appendix B of the companion paper. In a softmax head
the queries and keys have the change of basis `W_Q ↦ W_Q P`, `W_K ↦ W_K P^{-⊤}`, where `P` commutes
with the rotation, and the values have `W_V ↦ W_V P'`, `W_O ↦ P'⁻¹ W_O` with any invertible matrix
`P'`. The first one gives `W_Q` the entries `(1, 0)` in the first row at every rotated pair, and an
identity matrix in the first rows of the other channels. The second one gives `W_V` an identity
matrix in the first `d_h` rows. These are `(d_h - d_R)² + d_R` and `d_h²` entries.

* `chanNum`, `headRows`: the channels of a head and the rows of the write, in their order.
* `queryEntries`, `softmaxEntries`: the entries with fixed values.
* `softmaxLayer_f_changeBasis`: the two maps leave the layer unchanged.
* `reducibleBy_queries`: the first map gives `W_Q` its entries. `firstRows`: the rows of `W_V` whose
  inverse is the matrix `P'` of the second one.

The reduction of the whole layer is in `LinearHybrid/Layers/Reduced.lean`.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {n d H p u : ℕ}

/-! ### The order of the channels and of the rows -/

/-- **The channels of a head in their order:** first the two channels of every rotated pair, then
the others. -/
def chanNum (p u : ℕ) : RotChan (Fin p) (Fin u) ≃ Fin (p * 2 + u) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- **The rows of the write in their order,** head by head. -/
def headRows (H p u : ℕ) : Fin H × RotChan (Fin p) (Fin u) ≃ Fin (H * (p * 2 + u)) :=
  (Equiv.prodCongr (Equiv.refl _) (chanNum p u)).trans finProdFinEquiv

/-- In the same head the order of the rows is that of the channels. -/
theorem headRows_lt {i : Fin H} {l l' : RotChan (Fin p) (Fin u)}
    (h : headRows H p u (i, l) < headRows H p u (i, l')) : chanNum p u l < chanNum p u l' := by
  have h1 : ((chanNum p u l : ℕ) + (p * 2 + u) * i) < (chanNum p u l' : ℕ) + (p * 2 + u) * i :=
    Fin.lt_def.1 h
  exact Fin.lt_def.2 (by omega)

/-! ### Matrices with one block for every head -/

/-- The matrix with the blocks `P i`, one for every head. -/
def headBlocks {I K : Type} [DecidableEq I] (P : I → Matrix K K ℝ) : Matrix (I × K) (I × K) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then P x.1 x.2 y.2 else 0

/-- The product with such a matrix. -/
theorem mul_headBlocks {I K ι : Type} [Fintype I] [Fintype K] [DecidableEq I]
    (X : Matrix ι (I × K) ℝ) (P : I → Matrix K K ℝ) (a : ι) (x : I × K) :
    (X * headBlocks P) a x = ∑ k, X a (x.1, k) * P x.1 k x.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · refine Finset.sum_congr rfl fun k _ => ?_
    show X a (x.1, k) * (if x.1 = x.1 then P x.1 k x.2 else 0) = _
    rw [ite_eq_left rfl]
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ => ?_
    show X a (i, k) * (if i = x.1 then P i k x.2 else 0) = 0
    rw [ite_eq_right hi, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The product of two such matrices. -/
theorem headBlocks_mul {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    (P P' : I → Matrix K K ℝ) :
    headBlocks P * headBlocks P' = headBlocks fun i => P i * P' i := by
  ext x y
  rw [mul_headBlocks]
  show ∑ k, (if x.1 = y.1 then P x.1 x.2 k else 0) * P' y.1 k y.2
    = if x.1 = y.1 then ∑ k, P x.1 x.2 k * P' x.1 k y.2 else 0
  by_cases h : x.1 = y.1
  · simp only [h, ite_true]
  · simp only [h, ite_false, zero_mul, Finset.sum_const_zero]

/-- The blocks of the identity matrix. -/
theorem headBlocks_one {I K : Type} [DecidableEq I] [DecidableEq K] :
    headBlocks (fun _ : I => (1 : Matrix K K ℝ)) = 1 := by
  ext x y
  show (if x.1 = y.1 then (1 : Matrix K K ℝ) x.2 y.2 else 0) = _
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : x.1 = y.1
  · by_cases h' : x.2 = y.2
    · rw [ite_eq_left h, ite_eq_left h', ite_eq_left (Prod.ext h h')]
    · rw [ite_eq_left h, ite_eq_right h', ite_eq_right fun e => h' (congrArg Prod.snd e)]
  · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg Prod.fst e)]

/-! ### The two maps -/

/-- The weights of the softmax depend on the scores of the tokens `s ≤ t` only. -/
private theorem attnWeights_congr {Z Z' : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ t s : Fin n, s ≤ t → Z' t s = Z t s) :
    Skips.attnWeights (fun t s : Fin n => s ≤ t) Z' = Skips.attnWeights (fun t s => s ≤ t) Z := by
  have hE : ∀ t s, (if s ≤ t then Real.exp (Z' t s) else 0)
      = if s ≤ t then Real.exp (Z t s) else 0 := by
    intro t s
    split_ifs with hts
    · rw [h t s hts]
    · rfl
  ext t s
  simp only [Skips.attnWeights, Matrix.of_apply, hE]
  split_ifs with hts
  · rw [h t s hts]
  · rfl

/-- **The changes of basis inside the heads leave the layer unchanged.** The numbers that head `i`
writes are multiplied by the matrix `P' i`, whose inverse goes into the write. -/
theorem softmaxLayer_f_changeBasis {I R U : Type} [Fintype I] [DecidableEq I] [Fintype R]
    [Fintype U] [DecidableEq R] [DecidableEq U] (ϑ : R → ℝ)
    (WQ WK WV : I → Matrix (Fin d) (RotChan R U) ℝ)
    {P : I → Matrix (RotChan R U) (RotChan R U) ℝ}
    (hP : ∀ i, IsUnit (P i).det ∧ P i * rot ϑ = rot ϑ * P i)
    (P' : I → Matrix (RotChan R U) (RotChan R U) ℝ) (v : Matrix (Fin n) (Fin d) ℝ) (t : Fin n)
    (i : I) (k : RotChan R U) :
    (softmaxLayer n (Fin d) I R U ϑ).f
        (fun i => WQ i * P i, fun i => WK i * ((P i)⁻¹)ᵀ, fun i => WV i * P' i) v t (i, k)
      = ∑ k', (softmaxLayer n (Fin d) I R U ϑ).f (WQ, WK, WV) v t (i, k') * P' i k' k := by
  -- the weights of the softmax before and after the change of basis
  let A (WQ WK : Matrix (Fin d) (RotChan R U) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Skips.attnWeights (fun t s : Fin n => s ≤ t)
      (Skips.posScores (Real.sqrt (Fintype.card (RotChan R U)))⁻¹
        (fun t s => rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m) (fun _ _ => 0) (v * WQ) (v * WK))
  -- the scores do not change
  have h1 : A (WQ i * P i) (WK i * ((P i)⁻¹)ᵀ) = A (WQ i) (WK i) := by
    -- the scores as entries of `(v W_Q) K (v W_K)ᵀ`
    have h2 : ∀ (K : Fin n → Fin n → Matrix (RotChan R U) (RotChan R U) ℝ)
        (A B : Matrix (Fin n) (RotChan R U) ℝ) (t s : Fin n),
        Skips.posScores (Real.sqrt (Fintype.card (RotChan R U)))⁻¹ K (fun _ _ => 0) A B t s
          = (Real.sqrt (Fintype.card (RotChan R U)))⁻¹ * (A * (K t s * Bᵀ)) t s + 0 :=
      fun _ _ _ _ _ => rfl
    refine attnWeights_congr fun t s hts => ?_
    rw [h2, h2]
    have h3 := commutesWith_kernel ϑ (P i) (hP i).2 t s hts
    dsimp only at h3 ⊢
    generalize (rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m : Matrix (RotChan R U) (RotChan R U) ℝ)
      = K at h3 ⊢
    have h4 : v * (WQ i * P i) * (K * (v * (WK i * ((P i)⁻¹)ᵀ))ᵀ)
        = v * WQ i * (K * (v * WK i)ᵀ) := by
      rw [← Matrix.mul_assoc v, ← Matrix.mul_assoc v, Matrix.transpose_mul (v * WK i),
        Matrix.transpose_transpose, Matrix.mul_assoc _ (P i), ← Matrix.mul_assoc (P i), h3,
        Matrix.mul_assoc K, Matrix.mul_nonsing_inv_cancel_left _ _ (hP i).1]
    rw [h4]
  -- the outputs are sums over the tokens
  show ∑ s, A (WQ i * P i) (WK i * ((P i)⁻¹)ᵀ) t s * (v * (WV i * P' i)) s k
    = ∑ k', (∑ s, A (WQ i) (WK i) t s * (v * WV i) s k') * P' i k' k
  rw [h1]
  simp only [← Matrix.mul_assoc v, Matrix.mul_apply (M := v * WV i), Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-! ### The queries of one head -/

/-- **The entries of `W_Q` that become fixed in one head:** at every rotated pair the first row is
`(1, 0)`, and the first `u` rows of the `u` other channels are those of the identity. -/
def queryEntries (d p u : ℕ) : Entries (Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) :=
  .mat (I := ({k : Fin d // (k : ℕ) = 0} × (Fin p × Fin 2)) ⊕ ({k : Fin d // (k : ℕ) < u} × Fin u))
    (Sum.elim (fun x => (x.1.1, .inl x.2)) fun x => (x.1.1, .inr x.2))
    (Sum.elim (fun x => if x.2.2 = 0 then 1 else 0) fun x => if (x.1.1 : ℕ) = x.2 then 1 else 0)

/-- Their number is `d_R + (d_h - d_R)²`. -/
theorem count_queryEntries (hd : 0 < d) (hu : u ≤ d) :
    (queryEntries d p u).count = 2 * p + u ^ 2 := by
  show Fintype.card (({k : Fin d // (k : ℕ) = 0} × (Fin p × Fin 2))
    ⊕ ({k : Fin d // (k : ℕ) < u} × Fin u)) = _
  have h1 : Fintype.card {k : Fin d // (k : ℕ) = 0} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨⟨0, hd⟩, rfl⟩, fun x => Subtype.ext (Fin.ext x.2)⟩
  have h2 : Fintype.card {k : Fin d // (k : ℕ) < u} = u := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hu]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, h1, h2]
  simp only [Fintype.card_fin]
  ring

theorem distinct_queryEntries : (queryEntries d p u).Distinct := by
  refine Entries.distinct_mat (fun x y h => ?_) _
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact congrArg Sum.inl (Prod.ext (Subtype.ext h1) (Sum.inl_injective h2))
  · exact absurd (Prod.ext_iff.1 h).2 Sum.inl_ne_inr
  · exact absurd (Prod.ext_iff.1 h).2 Sum.inr_ne_inl
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact congrArg Sum.inr (Prod.ext (Subtype.ext h1) (Sum.inr_injective h2))

section Queries

variable {R U ι : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

omit [DecidableEq U] in
/-- The product with a matrix that turns and scales the pairs, at a pair. -/
private theorem mul_scaledTurn_inl (X : Matrix ι (RotChan R U) ℝ)
    (q : (R → ℝ) × (R → ℝ) × Matrix U U ℝ) (k : ι) (m : R) (a : Fin 2) :
    (X * scaledTurn q) k (.inl (m, a)) = X k (.inl (m, 0)) * !![q.1 m, -q.2.1 m; q.2.1 m, q.1 m] 0 a
      + X k (.inl (m, 1)) * !![q.1 m, -q.2.1 m; q.2.1 m, q.1 m] 1 a := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ u : U, scaledTurn q (.inr u) (.inl (m, a)) = 0 := fun _ => rfl
  have h2 : ∀ m' b, scaledTurn q (.inl (m', b)) (.inl (m, a))
      = if m' = m then !![q.1 m', -q.2.1 m'; q.2.1 m', q.1 m'] b a else 0 := fun _ _ => rfl
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single m]
  · simp only [ite_true, Fin.sum_univ_two]
  · intro m' _ hm
    simp only [hm, ite_false, mul_zero, Finset.sum_const_zero]
  · exact fun h => absurd (Finset.mem_univ m) h

omit [DecidableEq U] in
/-- The same product at the other channels. -/
private theorem mul_scaledTurn_inr (X : Matrix ι (RotChan R U) ℝ)
    (q : (R → ℝ) × (R → ℝ) × Matrix U U ℝ) (k : ι) (j : U) :
    (X * scaledTurn q) k (.inr j) = ∑ j', X k (.inr j') * q.2.2 j' j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : ∀ x : R × Fin 2, scaledTurn q (.inl x) (.inr j) = 0 := fun _ => rfl
  simp only [h1, mul_zero, Finset.sum_const_zero, zero_add]
  rfl

end Queries

/-- An entry of the product `A W` of the two parts of a point is analytic. -/
private theorem analytic_mul_entry {m : Type} [Fintype m] (i : Fin d) (j : m) :
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) m ℝ => (x.1 * x.2) i j)
      Set.univ := by
  have h1 : ∀ k, AnalyticOnNhd ℝ
      (fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) m ℝ => x.1 i k) Set.univ := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Matrix (Fin d) (Fin d) ℝ)
          (Matrix (Fin d) m ℝ)))).analyticOnNhd _
  have h2 : ∀ k, AnalyticOnNhd ℝ
      (fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) m ℝ => x.2 k j) Set.univ := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => m → ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Matrix (Fin d) (Fin d) ℝ)
          (Matrix (Fin d) m ℝ)))).analyticOnNhd _
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ => (h1 k).mul (h2 k)

/-- **The queries of one head:** a matrix `P` that commutes with all rotations of the pairs gives
`W_Q` the entries of `queryEntries`. -/
theorem reducibleBy_queries (hd : 0 < d) (hu : u ≤ d) : ReducibleBy (queryEntries d p u)
    fun B W W' => ∃ P : Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ,
      IsUnit P.det ∧ (∀ φ, P * rot φ = rot φ * P) ∧ W' = B * W * P := by
  let o : Fin d := ⟨0, hd⟩
  refine ⟨fun A W => ((A * W).submatrix (Fin.castLE hu) .inr).det
      * ∏ m, ((A * W) o (.inl (m, 0)) ^ 2 + (A * W) o (.inl (m, 1)) ^ 2), ?_,
    ⟨Matrix.of fun k => Sum.elim (fun x => if x.2 = 0 then 1 else 0)
      fun j => if (k : ℕ) = j then 1 else 0, ?_⟩, fun A W hW S hS => ?_⟩
  · refine AnalyticOnNhd.mul ?_ (Finset.analyticOnNhd_fun_prod _ fun m _ =>
      ((analytic_mul_entry _ _).pow 2).add ((analytic_mul_entry _ _).pow 2))
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => analytic_mul_entry _ _)
  · dsimp only
    rw [Matrix.one_mul]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun m _ => ?_)
    · have h1 : (Matrix.of fun (k : Fin d) => Sum.elim (fun x : Fin p × Fin 2 =>
          if x.2 = 0 then (1 : ℝ) else 0) fun j : Fin u => if (k : ℕ) = j then 1 else 0).submatrix
            (Fin.castLE hu) .inr = (1 : Matrix (Fin u) (Fin u) ℝ) := by
        ext i j
        rw [Matrix.one_apply]
        exact ite_congr (propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩) (fun _ => rfl)
          fun _ => rfl
      rw [h1, Matrix.det_one]
      exact one_ne_zero
    · show ((if (0 : Fin 2) = 0 then (1 : ℝ) else 0) ^ 2
        + (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) ^ 2) ≠ 0
      norm_num
  · -- the reads after the change of basis
    set X : Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ := S * A * W with hX
    have hX' : X = S * (A * W) := Matrix.mul_assoc S A W
    -- the first rows of the other channels are invertible
    have h1 : IsUnit (X.submatrix (Fin.castLE hu) .inr : Matrix (Fin u) (Fin u) ℝ).det := by
      have h2 := hS.isUnit_first hu (X := (A * W).submatrix id .inr) (left_ne_zero_of_mul hW)
      rw [hX']
      exact isUnit_iff_ne_zero.2 h2
    set M : Matrix (Fin u) (Fin u) ℝ := X.submatrix (Fin.castLE hu) .inr with hM
    -- the first row is not zero at any pair
    let x (m : Fin p) : ℝ := X o (.inl (m, 0))
    let y (m : Fin p) : ℝ := X o (.inl (m, 1))
    have h3 : ∀ m, x m ^ 2 + y m ^ 2 ≠ 0 := fun m => by
      have e1 : ∀ j, X o j = S o o * (A * W) o j := fun j => by
        rw [hX']
        exact hS.mul_first _ rfl j
      show X o (.inl (m, 0)) ^ 2 + X o (.inl (m, 1)) ^ 2 ≠ 0
      rw [e1, e1, mul_pow, mul_pow, ← mul_add]
      exact mul_ne_zero (pow_ne_zero 2 (hS.2 o)) (Finset.prod_ne_zero_iff.1
        (right_ne_zero_of_mul hW) m (Finset.mem_univ m))
    -- the change of basis
    let q : (Fin p → ℝ) × (Fin p → ℝ) × Matrix (Fin u) (Fin u) ℝ :=
      (fun m => x m / (x m ^ 2 + y m ^ 2), fun m => y m / (x m ^ 2 + y m ^ 2), M⁻¹)
    refine ⟨X * scaledTurn q, ?_, scaledTurn q, ?_, fun φ => ?_, rfl⟩
    · -- the entries
      rintro (⟨⟨k, hk⟩, m, a⟩ | ⟨⟨k, hk⟩, j⟩)
      · obtain rfl : k = o := Fin.ext hk
        show (X * scaledTurn q) o (.inl (m, a)) = if a = 0 then 1 else 0
        rw [mul_scaledTurn_inl]
        have h4 := h3 m
        fin_cases a
        · show x m * (x m / (x m ^ 2 + y m ^ 2)) + y m * (y m / (x m ^ 2 + y m ^ 2)) = 1
          field_simp
        · show x m * -(y m / (x m ^ 2 + y m ^ 2)) + y m * (x m / (x m ^ 2 + y m ^ 2)) = 0
          ring
      · show (X * scaledTurn q) k (.inr j) = if (k : ℕ) = j then 1 else 0
        rw [mul_scaledTurn_inr]
        have h4 := congrFun (congrFun (Matrix.mul_nonsing_inv M h1) ⟨k, hk⟩) j
        rw [Matrix.one_apply] at h4
        exact h4.trans (ite_congr (propext Fin.ext_iff) (fun _ => rfl) fun _ => rfl)
    · -- it is invertible
      have h4 : scaledTurn q * scaledTurn (x, fun m => -y m, M) = 1 := by
        rw [scaledTurn_mul, one_eq_scaledTurn]
        refine congrArg _ (Prod.ext (funext fun m => ?_) (Prod.ext (funext fun m => ?_)
          (Matrix.nonsing_inv_mul M h1)))
        · have h5 := h3 m
          show x m / (x m ^ 2 + y m ^ 2) * x m - y m / (x m ^ 2 + y m ^ 2) * -y m = 1
          field_simp
          ring
        · show x m / (x m ^ 2 + y m ^ 2) * -y m + y m / (x m ^ 2 + y m ^ 2) * x m = 0
          ring
      exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h4)
    · -- it commutes with the rotations
      rw [rot_eq_scaledTurn, scaledTurn_mul, scaledTurn_mul]
      refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp only [mul_comm]
      · simp only [mul_comm, add_comm]
      · simp only [Matrix.mul_one, Matrix.one_mul]

/-! ### The layer -/

/-- **The entries that become fixed in softmax attention without an output gate:** in every head
those of `queryEntries`, and the first `d_h` rows of `W_V` are the identity. The weights are the
families `(W_Q, (W_K, W_V))`. -/
def softmaxEntries (d H p u : ℕ) : Entries ((Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
    (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
      (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ)) :=
  .prod (.pi fun _ => queryEntries d p u) (.prod .none (.pi fun _ => .idRows (chanNum p u).symm))

/-- Their number is `(d_h - d_R)² + d_R + d_h²` for every head. -/
theorem count_softmaxEntries (hd : 0 < d) (h : p * 2 + u ≤ d) :
    (softmaxEntries d H p u).count = H * (u ^ 2 + 2 * p + (2 * p + u) ^ 2) := by
  rw [softmaxEntries, Entries.count_prod, Entries.count_prod, Entries.count_pi, Entries.count_pi,
    Entries.count_none]
  simp only [count_queryEntries hd (by omega : u ≤ d), Entries.count_idRows h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem distinct_softmaxEntries : (softmaxEntries d H p u).Distinct :=
  Entries.distinct_prod (Entries.distinct_pi fun _ => distinct_queryEntries)
    (Entries.distinct_prod Entries.distinct_none
      (Entries.distinct_pi fun _ => Entries.distinct_idRows (chanNum p u).symm.injective))

/-- The first `d_h` rows of a matrix with `d` rows, numbered by the channels of a head. -/
def firstRows (h : p * 2 + u ≤ d) {m : Type} (X : Matrix (Fin d) m ℝ) :
    Matrix (RotChan (Fin p) (Fin u)) m ℝ :=
  X.submatrix (fun l => Fin.castLE h (chanNum p u l)) id

/-- The first rows of `S X` for a lower triangular matrix `S`. -/
theorem firstRows_mul (h : p * 2 + u ≤ d) {m : Type} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : Lower id S) (X : Matrix (Fin d) m ℝ) : firstRows h (S * X)
      = S.submatrix (fun l => Fin.castLE h (chanNum p u l))
          (fun l => Fin.castLE h (chanNum p u l)) * firstRows h X := by
  ext l j
  show ∑ k, S (Fin.castLE h (chanNum p u l)) k * X k j
    = ∑ l', S (Fin.castLE h (chanNum p u l)) (Fin.castLE h (chanNum p u l'))
        * X (Fin.castLE h (chanNum p u l')) j
  refine (Finset.sum_of_injOn (fun l' => Fin.castLE h (chanNum p u l'))
    (((Fin.castLE_injective h).comp (chanNum p u).injective).injOn) (fun _ _ => Finset.mem_univ _)
      (fun k _ hk => ?_) fun _ _ => rfl).symm
  have h2 : id (Fin.castLE h (chanNum p u l)) < id k := by
    by_contra h3
    refine hk ⟨(chanNum p u).symm ⟨k, lt_of_le_of_lt (Fin.le_def.1 (not_lt.1 h3))
      (chanNum p u l).2⟩, Finset.mem_univ _, ?_⟩
    refine Fin.ext ?_
    show ((chanNum p u ((chanNum p u).symm _) : Fin _) : ℕ) = k
    rw [Equiv.apply_symm_apply]
  rw [hS.1 _ _ h2, zero_mul]

/-- The entries of `A W_V` are analytic in `A` and the weights. -/
theorem analytic_values {K : Type} [Fintype K] (i : Fin H) (k : Fin d) (l : K) :
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × ((Fin H → Matrix (Fin d) K ℝ) ×
      (Fin H → Matrix (Fin d) K ℝ) × (Fin H → Matrix (Fin d) K ℝ)) => (x.1 * x.2.2.2 i) k l)
        Set.univ := by
  have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × ((Fin H → Matrix (Fin d) K ℝ) ×
      (Fin H → Matrix (Fin d) K ℝ) × (Fin H → Matrix (Fin d) K ℝ)) => (x.1, x.2.2.2 i))
        Set.univ :=
    analyticOnNhd_fst.prod (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin H => Matrix (Fin d) K ℝ) i).analyticOnNhd _).comp
        (analyticOnNhd_snd.comp (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))
          (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _))
  exact (analytic_mul_entry k l).comp e1 (Set.mapsTo_univ _ _)

end LinearHybrid
