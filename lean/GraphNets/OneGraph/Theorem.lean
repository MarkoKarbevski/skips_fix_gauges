import GraphNets.OneGraph.Definitions

/-!
# Theorem 3 of the paper: networks for one graph

* `dof_le_of_probabilities`: part 1, at most `n (C - 1)` degrees of freedom.
* `gcn_eq_table`, `dof_gcn_le`: part 2, a graph convolutional network is a table with a row for
  every direction, and has at most `(C - 1) rank (S P)` degrees of freedom.
* `exists_gcn_eq_linearModel`, `dof_linearModel`, `exists_linearModel_eq_gcn`: part 3, linear
  models.
* `exists_directions`: the matrices `P` and `Q` of the paper exist for every graph.
-/

namespace GraphNets

open Matrix

/-! ### Helper lemmas -/

section Helpers

variable {ν φ η κ μ : Type*}

/-- The tables with the column `k₀` equal to `0` and all columns in the column space of `A`. -/
private def tables [Fintype μ] (A : Matrix ν μ ℝ) (k₀ : κ) : Submodule ℝ (ν → κ → ℝ) where
  carrier := {Z | (∀ v, Z v k₀ = 0) ∧ ∀ k, (fun v => Z v k) ∈ LinearMap.range A.mulVecLin}
  zero_mem' := ⟨fun _ => rfl, fun _ => Submodule.zero_mem _⟩
  add_mem' := fun {Y Z} hY hZ =>
    ⟨fun v => by simp [hY.1 v, hZ.1 v], fun k => Submodule.add_mem _ (hY.2 k) (hZ.2 k)⟩
  smul_mem' := fun c Z hZ =>
    ⟨fun v => by simp [hZ.1 v], fun k => Submodule.smul_mem _ c (hZ.2 k)⟩

/-- This space of tables has the dimension `(C - 1) rank A`. -/
private theorem finrank_tables [Fintype κ] [Fintype μ] (A : Matrix ν μ ℝ) (k₀ : κ) :
    Module.finrank ℝ (tables A k₀) = (Fintype.card κ - 1) * A.rank := by
  classical
  let e : tables A k₀ ≃ₗ[ℝ] ({k : κ // k ≠ k₀} → LinearMap.range A.mulVecLin) :=
    { toFun := fun Z k => ⟨fun v => Z.1 v k, Z.2.2 k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun v k => if h : k ≠ k₀ then (y ⟨k, h⟩).1 v else 0, fun v => by simp,
        fun k => by
          by_cases h : k ≠ k₀
          · simpa only [dite_eq_left h] using (y ⟨k, h⟩).2
          · simp only [dite_eq_right h]
            exact Submodule.zero_mem (LinearMap.range A.mulVecLin)⟩
      left_inv := fun Z => by
        ext v k
        by_cases h : k = k₀
        · subst h
          simpa using (Z.2.1 v).symm
        · simp [h]
      right_inv := fun y => by
        ext k v
        simp [k.2] }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, smul_eq_mul, Matrix.rank]

/-- The scores `A Y` with the column `k₀` subtracted from all columns lie in this space. -/
private theorem sub_mem_tables [Fintype μ] (A : Matrix ν μ ℝ) (Y : Matrix μ κ ℝ) (k₀ : κ) :
    (fun v k => (A * Y) v k - (A * Y) v k₀) ∈ tables A k₀ := by
  refine ⟨fun v => sub_self _, fun k => ⟨fun i => Y i k - Y i k₀, ?_⟩⟩
  funext v
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_sub]

/-- Subtracting the column `k₀` of the scores from all columns does not change the softmax. -/
private theorem softmax_sub [Fintype κ] (z : ν → κ → ℝ) (k₀ : κ) :
    softmax (fun v k => z v k - z v k₀) = softmax z := by
  simpa only [sub_eq_add_neg] using softmax_add_const z fun v => -z v k₀

/-- ReLU can be taken before a matrix whose rows have at most one entry that is not zero. -/
private theorem relu_mul [Fintype μ] {D : Matrix ν μ ℝ} (h0 : ∀ v i, 0 ≤ D v i)
    (h1 : ∀ v i j, D v i ≠ 0 → D v j ≠ 0 → i = j) (B : Matrix μ η ℝ) :
    relu (D * B) = D * relu B := by
  ext v u
  simp only [relu, Matrix.mul_apply]
  by_cases h : ∃ i, D v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hj : ∀ j, j ≠ i → D v j = 0 := fun j hj => by
      by_contra h
      exact hj (h1 v j i h hi)
    rw [Fintype.sum_eq_single i fun j h => by rw [hj j h, zero_mul],
      Fintype.sum_eq_single i fun j h => by rw [hj j h, zero_mul],
      mul_max_of_nonneg _ _ (h0 v i), mul_zero]
  · push Not at h
    simp [h]

/-- ReLU does not change a matrix without negative entries. -/
private theorem relu_of_nonneg {m n : Type*} {M : Matrix m n ℝ} (h : ∀ i j, 0 ≤ M i j) :
    relu M = M := by
  ext i j
  exact max_eq_left (h i j)

/-- A product of matrices without negative entries has no negative entries. -/
private theorem mul_nonneg_entries [Fintype μ] {m n : Type*} {A : Matrix m μ ℝ}
    {B : Matrix μ n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i : m) (j : n) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (hB l j)

/-- Every row has its own direction. -/
private theorem SameDirection.refl (a : φ → ℝ) : SameDirection a a :=
  ⟨1, one_pos, (one_smul ℝ a).symm⟩

/-- Having the same direction does not depend on the order of the two rows. -/
private theorem SameDirection.symm {a b : φ → ℝ} (h : SameDirection a b) : SameDirection b a := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_pos.2 hc, by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

/-- Two rows with the direction of a third row have the same direction. -/
private theorem SameDirection.trans {a b d : φ → ℝ} (h : SameDirection a b)
    (h' : SameDirection b d) : SameDirection a d := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c * c', mul_pos hc hc', smul_smul _ _ _⟩

end Helpers

/-! ### The theorem -/

variable {ν φ η κ μ : Type*} [Fintype ν] [Fintype φ] [Fintype η] [Fintype κ] [Fintype μ]

/-- Every matrix has directions: as many as there are classes of its rows that are not zero. -/
theorem exists_directions (M : Matrix ν φ ℝ) :
    ∃ (m : ℕ) (D : Matrix ν (Fin m) ℝ) (Q : Matrix (Fin m) φ ℝ), IsDirections M D Q := by
  classical
  -- the classes of the rows that are not zero, and one row of every class
  let s : Setoid {v // M v ≠ 0} :=
    { r := fun v w => SameDirection (M v) (M w)
      iseqv := ⟨fun v => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩ }
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  let r : Fin m → {v // M v ≠ 0} := fun i => (e.symm i).out
  have hr : ∀ i j, SameDirection (M (r i)) (M (r j)) → i = j := fun i j h => by
    have h1 : (⟦r i⟧ : Quotient s) = ⟦r j⟧ := Quotient.sound h
    rw [Quotient.out_eq, Quotient.out_eq] at h1
    exact e.symm.injective h1
  let D : Matrix ν (Fin m) ℝ := fun v i =>
    if h : SameDirection (M v) (M (r i)) then h.choose else 0
  have hD : ∀ v i, D v i ≠ 0 → SameDirection (M v) (M (r i)) := fun v i h => by
    by_contra h'
    exact h (dite_eq_right h')
  have hD' : ∀ v i, SameDirection (M v) (M (r i)) → M v = D v i • M (r i) := fun v i h => by
    simp only [D, dite_eq_left h]
    exact h.choose_spec.2
  have hs : ∀ v i j, D v i ≠ 0 → D v j ≠ 0 → i = j := fun v i j hi hj =>
    hr i j ((hD v i hi).symm.trans (hD v j hj))
  refine ⟨m, D, of fun i => M (r i), ?_, fun v i => ?_, hs, fun i => (r i).2, hr,
    fun i => ⟨r i, .refl _⟩⟩
  · ext v a
    rw [Matrix.mul_apply]
    by_cases hv : M v = 0
    · rw [hv]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have : D v i = 0 := by
        by_contra h
        obtain ⟨c, hc, h1⟩ := (hD v i h).symm
        exact (r i).2 (by rw [h1, hv, smul_zero])
      rw [this, zero_mul]
    · have h : SameDirection (M v) (M (r (e ⟦⟨v, hv⟩⟧))) := by
        have h1 : (⟦⟨v, hv⟩⟧ : Quotient s) = ⟦r (e ⟦⟨v, hv⟩⟧)⟧ := by
          rw [Quotient.out_eq, Equiv.symm_apply_apply]
        exact Quotient.exact h1
      have h2 := hD' v _ h
      have h3 : D v (e ⟦⟨v, hv⟩⟧) ≠ 0 := fun h0 => hv (by rw [h2, h0, zero_smul])
      rw [Fintype.sum_eq_single (e ⟦⟨v, hv⟩⟧) fun j hj => ?_]
      · exact congrFun h2 a
      · have : D v j = 0 := by
          by_contra h4
          exact hj (hs v _ _ h4 h3)
        rw [this, zero_mul]
  · by_cases h : SameDirection (M v) (M (r i))
    · simp only [D, dite_eq_left h]
      exact h.choose_spec.1.le
    · simp only [D, dite_eq_right h, le_refl]

/-- **Theorem 3, part 1:** a network that computes the probabilities of the classes `κ` for the
nodes of one graph has at most `n (C - 1)` degrees of freedom. -/
theorem dof_le_of_probabilities {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [Nonempty κ] (f : P → ν → κ → ℝ) (hf : ∀ q v, ∑ k, f q v k = 1)
    (θ : P) :
    dof f θ ≤ Fintype.card ν * (Fintype.card κ - 1) := by
  classical
  -- the sums of the rows of a table
  let L : (ν → κ → ℝ) →ₗ[ℝ] (ν → ℝ) :=
    { toFun := fun Z v => ∑ k, Z v k
      map_add' := fun Y Z => funext fun v => Finset.sum_add_distrib
      map_smul' := fun c Z => funext fun v => (Finset.mul_sum _ _ _).symm }
  have hL : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 fun y =>
    ⟨fun v => Pi.single (Classical.arbitrary κ) (y v), funext fun v => by simp [L]⟩
  have h1 : ∀ η, fderiv ℝ f θ η ∈ LinearMap.ker L := fun η => by
    rw [← fderiv_sub_const (f θ)]
    refine fderiv_mem _ (fun q => ?_) η
    exact funext fun v => by simp [L, hf]
  refine (dof_le_of_mem f θ _ h1).trans (le_of_eq ?_)
  have h2 := L.finrank_range_add_finrank_ker
  have h3 : Module.finrank ℝ (ν → κ → ℝ) = Fintype.card ν * Fintype.card κ := by
    simp [Module.finrank_pi_fintype]
  rw [hL, finrank_top, h3, Module.finrank_fintype_fun_eq_card] at h2
  rw [Nat.mul_sub, mul_one]
  omega

/-- **Theorem 3, part 1,** as a number of redundant parameters: with `N` parameters, at least
`N - n (C - 1)` are redundant. -/
theorem le_redundant_of_probabilities {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [Nonempty κ] (f : P → ν → κ → ℝ) (hf : ∀ q v, ∑ k, f q v k = 1)
    (θ : P) : Module.finrank ℝ P - Fintype.card ν * (Fintype.card κ - 1)
      ≤ redundant (fun q (_ : Unit) => f q) θ :=
  Nat.sub_le_sub_left (dof_le_of_probabilities f hf θ) _

/-- **Theorem 3, part 2, the table:** the outputs of the graph convolutional network are
`softmax (S D Y)` with the table `Y = ReLU (Q W₀) W₁`, which has a row for every direction. -/
theorem gcn_eq_table (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ) {D : Matrix ν μ ℝ} {Q : Matrix μ φ ℝ}
    (h : IsDirections (S * X) D Q) (θ : (φ → η → ℝ) × (η → κ → ℝ)) :
    gcn S X θ = softmax (S * D * (relu (Q * of θ.1) * of θ.2)) := by
  rw [gcn, gcnScores, h.mul_eq, Matrix.mul_assoc D Q, relu_mul h.nonneg h.single]
  simp only [Matrix.mul_assoc]

/-- **Theorem 3, part 2, the bound,** for every number of hidden units. -/
theorem dof_gcn_le [Nonempty κ] (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ) {D : Matrix ν μ ℝ}
    {Q : Matrix μ φ ℝ} (h : IsDirections (S * X) D Q) (θ : (φ → η → ℝ) × (η → κ → ℝ)) :
    dof (gcn S X) θ ≤ (Fintype.card κ - 1) * (S * D).rank := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have : Nonempty κ := ⟨k₀⟩
  have e : gcn S X = fun θ : (φ → η → ℝ) × (η → κ → ℝ) => softmax fun v k =>
      (S * D * (relu (Q * of θ.1) * of θ.2)) v k - (S * D * (relu (Q * of θ.1) * of θ.2)) v k₀ :=
    funext fun θ =>
      (gcn_eq_table S X h θ).trans (softmax_sub _ k₀).symm
  rw [e, ← finrank_tables (S * D) k₀]
  exact dof_le_of_scores _ θ _ (fun q => sub_mem_tables _ _ _) fun q v => sub_self _

/-- **Theorem 3, part 3, linear models are networks:** if `S` and `X` have no negative entries and
there are at least as many hidden units as classes, every linear model has the outputs of a graph
convolutional network. -/
theorem exists_gcn_eq_linearModel (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ) (hS : ∀ u v, 0 ≤ S u v)
    (hX : ∀ v i, 0 ≤ X v i) (hh : Fintype.card κ ≤ Fintype.card η) (W : φ → κ → ℝ) :
    ∃ θ : (φ → η → ℝ) × (η → κ → ℝ), gcn S X θ = linearModel S X W := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  -- with a number `c` added to all its entries, `W` has no negative entries
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i k, 0 ≤ W i k + c := by
    refine ⟨∑ i, ∑ k, |W i k|, fun i k => ?_⟩
    have h1 : |W i k| ≤ ∑ k, |W i k| :=
      Finset.single_le_sum (f := fun k => |W i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k, |W i k| ≤ ∑ i, ∑ k, |W i k| :=
      Finset.single_le_sum (f := fun i => ∑ k, |W i k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [neg_abs_le (W i k)]
  -- the class `k` has the hidden unit `e k`
  let E : Matrix κ η ℝ := of fun k u => if e k = u then 1 else 0
  let B : Matrix φ κ ℝ := of fun i k => W i k + c
  have hE : E * Eᵀ = 1 := by
    ext k l
    simp [E, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hB : ∀ i u, 0 ≤ (B * E) i u := mul_nonneg_entries hc fun k u => by
    simp only [E, of_apply]
    split_ifs <;> norm_num
  refine ⟨(B * E, Eᵀ), ?_⟩
  have h1 : gcnScores S X (of (B * E)) (of Eᵀ)
      = fun v k => (S * S * X * (of W : Matrix φ κ ℝ)) v k + ∑ i, (S * S * X) v i * c := by
    have h2 : gcnScores S X (of (B * E)) (of Eᵀ) = S * S * X * B := by
      change S * relu (S * X * (B * E)) * Eᵀ = _
      rw [relu_of_nonneg (mul_nonneg_entries (mul_nonneg_entries hS hX) hB)]
      calc S * (S * X * (B * E)) * Eᵀ = S * S * X * B * (E * Eᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = S * S * X * B := by rw [hE, Matrix.mul_one]
    rw [h2]
    funext v k
    simp only [B, Matrix.mul_apply, of_apply, mul_add, Finset.sum_add_distrib]
  change softmax (gcnScores S X (of (B * E)) (of Eᵀ)) = _
  rw [h1]
  exact softmax_add_const (S * S * X * (of W : Matrix φ κ ℝ)) fun v => ∑ i, (S * S * X) v i * c

/-- **Theorem 3, part 3, the linear model** has `(C - 1) rank (S² X)` degrees of freedom. -/
theorem dof_linearModel [Nonempty κ] (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ) (W : φ → κ → ℝ) :
    dof (linearModel S X) W = (Fintype.card κ - 1) * (S * S * X).rank := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have : Nonempty κ := ⟨k₀⟩
  -- the scores with the column `k₀` subtracted, as a linear map of `W`
  let L : (φ → κ → ℝ) →ₗ[ℝ] (ν → κ → ℝ) :=
    { toFun := fun W v k => (S * S * X * (of W : Matrix φ κ ℝ)) v k
        - (S * S * X * (of W : Matrix φ κ ℝ)) v k₀
      map_add' := fun W W' => by
        funext v k
        simp only [Matrix.mul_apply, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c W => by
        funext v k
        simp only [Matrix.mul_apply, of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_sub, Finset.mul_sum, mul_left_comm] }
  have e : linearModel S X = fun W : φ → κ → ℝ => softmax (L.toContinuousLinearMap W) :=
    funext fun W => (softmax_sub _ k₀).symm
  have hL : LinearMap.range L = tables (S * S * X) k₀ := by
    refine le_antisymm ?_ fun Z hZ => ?_
    · rintro _ ⟨W, rfl⟩
      exact sub_mem_tables _ _ _
    · choose w hw using hZ.2
      have h1 : ∀ v k, (S * S * X * (of fun i k => w k i : Matrix φ κ ℝ)) v k = Z v k :=
        fun v k => congrFun (hw k) v
      refine ⟨fun i k => w k i, funext fun v => funext fun k => ?_⟩
      change (S * S * X * (of fun i k => w k i : Matrix φ κ ℝ)) v k
        - (S * S * X * (of fun i k => w k i : Matrix φ κ ℝ)) v k₀ = Z v k
      rw [h1, h1, hZ.1 v, sub_zero]
  rw [e, dof_eq_of_scores (k₀ := k₀) _ W L.toContinuousLinearMap.differentiableAt
    fun q v => sub_self _, ContinuousLinearMap.fderiv, ← finrank_tables (S * S * X) k₀, ← hL]
  rfl

/-- **Theorem 3, part 3, equal ranks:** then every graph convolutional network has the outputs of a
linear model. -/
theorem exists_linearModel_eq_gcn (S : Matrix ν ν ℝ) (X : Matrix ν φ ℝ) {D : Matrix ν μ ℝ}
    {Q : Matrix μ φ ℝ} (h : IsDirections (S * X) D Q) (hr : (S * S * X).rank = (S * D).rank)
    (θ : (φ → η → ℝ) × (η → κ → ℝ)) : ∃ W : φ → κ → ℝ, gcn S X θ = linearModel S X W := by
  have e : S * S * X = S * D * Q := by rw [Matrix.mul_assoc, h.mul_eq, ← Matrix.mul_assoc]
  have hle : LinearMap.range (S * S * X).mulVecLin ≤ LinearMap.range (S * D).mulVecLin := by
    rw [e, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have heq := Submodule.eq_of_le_of_finrank_eq hle hr
  rw [gcn_eq_table S X h θ]
  generalize relu (Q * of θ.1) * of θ.2 = Y
  have h1 : ∀ k, ∃ w, (S * S * X).mulVecLin w = (S * D).mulVecLin fun i => Y i k := fun k =>
    heq.ge ⟨_, rfl⟩
  choose w hw using h1
  refine ⟨fun i k => w k i, congrArg softmax ?_⟩
  exact funext fun v => funext fun k => (congrFun (hw k) v).symm

end GraphNets
