import LSTM.Maps
import LinearHybrid.Networks.Reduced

/-!
# The exact reductions

Paper, Appendix D: "In every free segment take the matrix that writes its first hidden state. This
is `E` or a projection `P_ℓ`. Let `B` be its first `d` rows, an invertible matrix for almost all
weights. In the case (id) use (3) with `G = B⁻¹` for this segment. The first `d` rows become the
identity. In the case (N) let `Bᵀ = Q U` with an orthogonal matrix `Q` and an upper triangular
matrix `U`, and use `G = Q`. The first `d` rows become `Uᵀ`, which is lower triangular. […] Finally
set the biases `b_i` of the sLSTM layers to zero. Together the steps fix `F dim 𝔤 + n_s` entries, as
many as Theorem 1 and Proposition 3 call redundant."

* `reducedEntries`: these entries with their fixed values: the first `d` rows of the matrix that
  writes the first hidden state of a free segment are those of the identity, or have zeros above the
  diagonal under pre-RMSNorm, and the biases `b_i` are zero.
* `count_reducedEntries`: **their number is `F dim 𝔤 + n_s`;** `distinct_reducedEntries`: they are
  linearly independent, so no entry is counted twice.
* `ae_exists_reduced`: **for almost all weights the maps (3) and changes of the biases `b_i` lead to
  weights with the same function and with these values.**
* `funDim_add_count_reduced`: at almost all weights the functional dimension and the number of these
  entries add up to the number of parameters.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d dIn dOut L T : ℕ}

/-- The entries for the biases `b_i` of sLSTM cells, with the value zero. -/
noncomputable def biasEntries (d n ρ : ℕ) :
    Entries ((slstm : Cells (Fin d) (Fin n) (Fin ρ)).Wt) :=
  .prod (E := Matrix (Fin d) (Gate × Fin n) ℝ) .none
    (.prod (E := Matrix (Fin ρ) (Gate × Fin n) ℝ) .none
      (.row (fun j : Fin n => ((.i, j) : Gate × Fin n)) fun _ => 0))

/-- The entries in the first `d` rows of the projection `P` of a layer that writes the first hidden
state of a free segment, and no entries in other projections. -/
def projectionEntries (χ : HiddenNorm L) (first : Prop) [Decidable first] {n : ℕ} (h : d ≤ n) :
    Entries (Matrix (Fin n) (Fin d) ℝ) :=
  if first then topEntries χ (Fin.castLE h) else .none

/-- **The fixed entries of one layer.** Here `first` says that the hidden state behind the layer is
the first one of a free segment. -/
noncomputable def Layer.entries (χ : HiddenNorm L) (ν : Normalization) (s : Skip) (first : Prop)
    [Decidable first] : ∀ l : Layer, l.InScope d → Entries (l.block d ν s).Wt
  | .lstm _, _ => .none
  | .projectedLstm n true p, h =>
      .prod (E := (LSTM.lstm (d := Fin d) (n := Fin n) (ρ := Fin d) (peepholeSlot n p)).Wt) .none
        (.prod (projectionEntries χ first h) (.none : Entries (s.slot d).Q))
  | .projectedLstm n false p, h =>
      .prod (E := (LSTM.lstm (d := Fin d) (n := Fin n) (ρ := Fin n) (peepholeSlot n p)).Wt) .none
        (.prod (projectionEntries χ first h) (.none : Entries (s.slot d).Q))
  | .gru, _ => .none
  | .slstm, _ => .prod (biasEntries d d d) .none
  | .projectedSlstm n true, h =>
      .prod (biasEntries d n d) (.prod (projectionEntries χ first h) (.none : Entries (s.slot d).Q))
  | .projectedSlstm n false, h =>
      .prod (biasEntries d n n) (.prod (projectionEntries χ first h) (.none : Entries (s.slot d).Q))

open Classical in
/-- **The entries that the reduction fixes in a network,** with their values (see the header). -/
noncomputable def reducedEntries (χ : HiddenNorm L) (layers : Fin L → Layer) (skips : Fin L → Skip)
    (hIn : d ≤ dIn) (hl : ∀ ℓ, (layers ℓ).InScope d) :
    Entries (Weights d dIn dOut χ layers skips) :=
  .net (if FreeFrom (links layers skips) 0 then topEntries χ (Fin.castLE hIn) else .none)
    (.pi fun ℓ => (layers ℓ).entries χ (χ ℓ.castSucc) (skips ℓ)
      (StartsSegment (links layers skips) ℓ.succ ∧ FreeFrom (links layers skips) ℓ.succ) (hl ℓ))
    .none

/-! ### Helpers: the fixed entries of one layer -/

/-- The number of the fixed entries of a projection. -/
private theorem count_projectionEntries (χ : HiddenNorm L) (first : Prop) [Decidable first] {n : ℕ}
    (h : d ≤ n) : (projectionEntries χ first h).count = if first then χ.dim d else 0 := by
  rw [projectionEntries]
  split_ifs
  · exact count_topEntries χ _
  · exact Entries.count_none

/-- The fixed entries of a projection are linearly independent. -/
private theorem distinct_projectionEntries (χ : HiddenNorm L) (first : Prop) [Decidable first]
    {n : ℕ} (h : d ≤ n) : (projectionEntries χ first h).Distinct := by
  rw [projectionEntries]
  split_ifs
  · exact distinct_topEntries χ (Fin.castLE_injective h)
  · exact Entries.distinct_none

/-- There is one fixed bias for every sLSTM cell. -/
private theorem count_biasEntries (d n ρ : ℕ) : (biasEntries d n ρ).count = n := by
  refine (Entries.count_prod _ _).trans ?_
  rw [Entries.count_none, zero_add]
  refine (Entries.count_prod _ _).trans ?_
  rw [Entries.count_none, zero_add]
  exact (Entries.count_row _ _).trans (Fintype.card_fin n)

/-- The biases `b_i` are linearly independent entries. -/
private theorem distinct_biasEntries (d n ρ : ℕ) : (biasEntries d n ρ).Distinct :=
  Entries.distinct_prod Entries.distinct_none (Entries.distinct_prod Entries.distinct_none
    (Entries.distinct_row (fun _ _ h => (Prod.ext_iff.1 h).2) _))

/-- The number of the fixed entries of a layer: `dim 𝔤` if the layer writes the first hidden state
of a free segment, and one for every sLSTM cell. -/
private theorem count_layerEntries (χ : HiddenNorm L) (ν : Normalization) (s : Skip) (first : Prop)
    [Decidable first] (l : Layer) (h : l.InScope d) (hf : first → ¬ l.IsPlain) :
    (l.entries χ ν s first h).count = (if first then χ.dim d else 0) + l.numSlstm d := by
  -- the entries of a projected layer
  have key : ∀ {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
      (F : Entries A) {n : ℕ} (h : d ≤ n),
      (F.prod ((projectionEntries χ first h).prod (.none : Entries B))).count
        = (if first then χ.dim d else 0) + F.count := by
    intro A B _ _ _ _ F n h
    rw [Entries.count_prod, Entries.count_prod, Entries.count_none, count_projectionEntries,
      add_zero, add_comm]
  cases l with
  | lstm p => rw [ite_eq_right fun h1 => hf h1 trivial]; exact Entries.count_none
  | projectedLstm n r p =>
    cases r <;> exact (key _ h).trans (congrArg _ Entries.count_none)
  | gru => rw [ite_eq_right fun h1 => hf h1 trivial]; exact Entries.count_none
  | slstm =>
    rw [ite_eq_right fun h1 => hf h1 trivial, zero_add]
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_none, add_zero]
    exact count_biasEntries d d d
  | projectedSlstm n r =>
    cases r <;> exact (key _ h).trans (congrArg _ (count_biasEntries d n _))

/-- The fixed entries of a layer are linearly independent. -/
private theorem distinct_layerEntries (χ : HiddenNorm L) (ν : Normalization) (s : Skip)
    (first : Prop) [Decidable first] (l : Layer) (h : l.InScope d) :
    (l.entries χ ν s first h).Distinct := by
  cases l with
  | lstm p => exact Entries.distinct_none
  | projectedLstm n r p =>
    cases r <;> exact Entries.distinct_prod Entries.distinct_none
      (Entries.distinct_prod (distinct_projectionEntries χ first h) Entries.distinct_none)
  | gru => exact Entries.distinct_none
  | slstm => exact Entries.distinct_prod (distinct_biasEntries d d d) Entries.distinct_none
  | projectedSlstm n r =>
    cases r <;> exact Entries.distinct_prod (distinct_biasEntries d n _)
      (Entries.distinct_prod (distinct_projectionEntries χ first h) Entries.distinct_none)

/-! ### Helpers: one matrix for every free segment -/

/-- The first hidden state starts its segment. -/
private theorem startsSegment_zero_red (κ : Fin L → Link) : StartsSegment κ 0 :=
  fun ℓ h => absurd h (Fin.succ_ne_zero ℓ)

/-- A hidden state is in its own segment. -/
private theorem sameSegment_self_red (κ : Fin L → Link) (k : Fin (L + 1)) : SameSegment κ k k :=
  ⟨le_rfl, fun _ h1 h2 => absurd (h2.trans h1) (Fin.castSucc_lt_succ).not_ge⟩

/-- A plain layer does not write a hidden state whose segment is free. -/
private theorem not_plain_of_freeFrom {κ : Fin L → Link} {ℓ : Fin L} (h : FreeFrom κ ℓ.succ) :
    ¬ (κ ℓ).plain := h ℓ (sameSegment_self_red κ _)

/-- A hidden state belongs to one segment only: two hidden states that start segments and from which
identity skips lead to `m` are equal. -/
private theorem eq_of_sameSegment {κ : Fin L → Link} {k k' m : Fin (L + 1)}
    (hk : StartsSegment κ k) (hk' : StartsSegment κ k') (h : SameSegment κ k m)
    (h' : SameSegment κ k' m) : k = k' := by
  -- the later one of two different ones does not start a segment
  have key : ∀ {k k' : Fin (L + 1)}, StartsSegment κ k' → SameSegment κ k m → SameSegment κ k' m →
      ¬ k < k' := by
    intro k k' hk' h h' hlt
    obtain ⟨ℓ, hℓ⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hlt)
    refine hk' ℓ hℓ (h.2 ℓ ?_ (hℓ.le.trans h'.1))
    rw [← hℓ] at hlt
    exact Fin.le_castSucc_iff.2 hlt
  exact le_antisymm (not_lt.1 (key hk h' h)) (not_lt.1 (key hk' h h'))

/-- **One element for every free segment:** elements `g k`, put at all hidden states of the free
segments that start at `k`, with a fixed element `e` at the other hidden states. Behind a plain
layer there is `e`, and an identity skip keeps the element. -/
private theorem exists_segment_choice (κ : Fin L → Link) {M : Type} (e : M)
    (g : Fin (L + 1) → M) :
    ∃ G : Fin (L + 1) → M, (∀ k, StartsSegment κ k → FreeFrom κ k → G k = g k)
      ∧ (∀ ℓ, (κ ℓ).plain → G ℓ.succ = e) ∧ (∀ ℓ, (κ ℓ).tied → G ℓ.succ = G ℓ.castSucc)
      ∧ ∀ m, G m = e ∨ ∃ k, G m = g k := by
  classical
  let P : Fin (L + 1) → Fin (L + 1) → Prop := fun m k =>
    (StartsSegment κ k ∧ FreeFrom κ k) ∧ SameSegment κ k m
  let G : Fin (L + 1) → M := fun m => if h : ∃ k, P m k then g h.choose else e
  -- the start of the segment is unique
  have hG : ∀ m k, P m k → G m = g k := fun m k hk => by
    have h : ∃ k, P m k := ⟨k, hk⟩
    have h1 : G m = g h.choose := dite_eq_left h
    rw [h1, eq_of_sameSegment h.choose_spec.1.1 hk.1.1 h.choose_spec.2 hk.2]
  have hG0 : ∀ m, (¬ ∃ k, P m k) → G m = e := fun m h => dite_eq_right h
  refine ⟨G, fun k h1 h2 => hG k k ⟨⟨h1, h2⟩, sameSegment_self_red κ k⟩, fun ℓ hp => ?_,
    fun ℓ ht => ?_, fun m => ?_⟩
  · -- no free segment contains the hidden state behind a plain layer
    exact hG0 _ fun ⟨k, hk⟩ => hk.1.2 ℓ hk.2 hp
  · -- the hidden states before and behind an identity skip belong to the same segments
    have h : ∀ k, P ℓ.succ k ↔ P ℓ.castSucc k := fun k => by
      refine and_congr_right fun hk => ⟨fun h => ?_, fun h => ?_⟩
      · have hne : k ≠ ℓ.succ := fun e => hk.1 ℓ e.symm ht
        exact ⟨Fin.le_castSucc_iff.2 (lt_of_le_of_ne h.1 hne), fun m h2 h3 =>
          h.2 m h2 (h3.trans Fin.castSucc_lt_succ.le)⟩
      · refine ⟨h.1.trans Fin.castSucc_lt_succ.le, fun m h2 h3 => ?_⟩
        rcases (Fin.succ_le_succ_iff.1 h3).eq_or_lt with e | hlt
        · exact e ▸ ht
        · exact h.2 m h2 (Fin.succ_le_castSucc_iff.2 hlt)
    by_cases h1 : ∃ k, P ℓ.castSucc k
    · obtain ⟨k, hk⟩ := h1
      rw [hG _ k ((h k).2 hk), hG _ k hk]
    · rw [hG0 _ h1, hG0 _ fun ⟨k, hk⟩ => h1 ⟨k, (h k).1 hk⟩]
  · by_cases h1 : ∃ k, P m k
    · exact .inr ⟨h1.choose, hG _ _ h1.choose_spec⟩
    · exact .inl (hG0 _ h1)

/-! ### Helpers: the choice of the change of basis -/

/-- The identity passes the normalizations. -/
private theorem passes_one_red (χ : HiddenNorm L) : χ.Passes (1 : Matrix (Fin d) (Fin d) ℝ) := by
  cases χ with
  | none =>
    show IsUnit (1 : Matrix (Fin d) (Fin d) ℝ).det
    rw [Matrix.det_one]
    exact isUnit_one
  | rms ε => exact one_mem (Matrix.orthogonalGroup (Fin d) ℝ)

/-- **A change of basis from the right** turns an invertible matrix `M` into the identity or into a
lower triangular matrix. -/
private theorem exists_passes_right_red (χ : HiddenNorm L) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) :
    ∃ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G ∧ (topEntries χ id).Fixed (M * G) := by
  cases χ with
  | none =>
    -- `G = M⁻¹`
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
    refine ⟨M⁻¹, (Matrix.isUnit_nonsing_inv_det_iff).2 hu, ?_⟩
    rw [Matrix.mul_nonsing_inv M hu]
    exact Entries.fixed_mat.2 fun x => Matrix.one_apply
  | rms ε =>
    -- the QR factorization of `Mᵀ`
    obtain ⟨Q, hQ, h⟩ := Skips.exists_orthogonal_transpose_mul_upperTriangular Mᵀ
    refine ⟨Q, hQ, Entries.fixed_mat.2 fun x => ?_⟩
    have h2 : (Qᵀ * Mᵀ) x.1.2 x.1.1 = 0 := h x.2
    rwa [← Matrix.transpose_mul, Matrix.transpose_apply] at h2

/-- The fixed entries of a matrix with `d` columns are those of its rows `r`. -/
private theorem fixed_topEntries_red (χ : HiddenNorm L) {w : Type} {r : Fin d → w}
    {W : Matrix w (Fin d) ℝ} (h : (topEntries χ id).Fixed (W.submatrix r id)) :
    (topEntries χ r).Fixed W := by
  cases χ <;> exact h

/-- **The first `d` rows of a generic matrix with `d` columns are invertible.** -/
private theorem generically_det_top {n : ℕ} (h : d ≤ n) :
    Generically fun M : Matrix (Fin n) (Fin d) ℝ =>
      (M.submatrix (Fin.castLE h) id).det ≠ 0 := by
  refine ⟨fun M => (M.submatrix (Fin.castLE h) id).det, ?_,
    ⟨Matrix.of fun i j => if (i : ℕ) = j then 1 else 0, ?_⟩, fun _ h => h⟩
  · -- the determinant is a polynomial in the entries
    simp only [Matrix.det_apply', Matrix.submatrix_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => ((LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℝ (Fin.castLE h (s i)) (id i))).analyticOnNhd _))
  · -- it is `1` at a matrix with the identity in these rows
    have h0 : (Matrix.of fun (i : Fin n) (j : Fin d) =>
        if (i : ℕ) = j then (1 : ℝ) else 0).submatrix (Fin.castLE h) id = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact ite_congr (propext (Fin.ext_iff (a := i) (b := j)).symm) (fun _ => rfl) fun _ => rfl
    show Matrix.det _ ≠ 0
    rw [h0, Matrix.det_one]
    exact one_ne_zero

/-! ### Helpers: the reduction of one layer -/

/-- The skip in the new bases. -/
private theorem exists_skip_change {s : Skip} {G G' : Matrix (Fin d) (Fin d) ℝ}
    (hG : IsUnit G.det) (hs : s = .identity → G' = G) (a : (s.slot d).Q) :
    ∃ a' : (s.slot d).Q, (s.slot d).val a' = G⁻¹ * (s.slot d).val a * G' := by
  cases s with
  | none =>
    refine ⟨a, ?_⟩
    have h2 : (Skip.none.slot d).val a = 0 := Slot.val_fixed _ a
    rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  | identity =>
    refine ⟨a, ?_⟩
    have h2 : (Skip.identity.slot d).val a = 1 := Slot.val_fixed _ a
    rw [h2, hs rfl, Matrix.mul_one, Matrix.nonsing_inv_mul G hG]
  | learned => exact ⟨G⁻¹ * (Skip.learned.slot d).val a * G', Slot.val_trained _⟩

/-- sLSTM cells in the new bases, with the biases `b_i = 0`. -/
private theorem exists_changeSlstm {n ρ : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (Y : Matrix (Fin ρ) (Fin ρ) ℝ) (w : (slstm : Cells (Fin d) (Fin n) (Fin ρ)).Wt) :
    ∃ w' : (slstm : Cells (Fin d) (Fin n) (Fin ρ)).Wt, changeSlstm B Y w w'
      ∧ (biasEntries d n ρ).Fixed w' := by
  refine ⟨(B * w.1, Y * w.2.1, fun x => if x.1 = .i then 0 else w.2.2 x),
    ⟨rfl, rfl, fun g j hg => ite_eq_right hg⟩, ?_⟩
  exact Entries.fixed_prod.2 ⟨Entries.fixed_none _, Entries.fixed_prod.2
    ⟨Entries.fixed_none _, Entries.fixed_row.2 fun j =>
      show (if Gate.i = Gate.i then (0 : ℝ) else w.2.2 (.i, j)) = 0 from ite_eq_left rfl⟩⟩

/-- **What the reduction uses of the weights `q` of a layer:** there is a matrix `B`, invertible if
the layer is not plain (the first `d` rows of the projection), such that the maps (3) with any
matrices `G` and `G'` that fit the layer lead to weights with the fixed values, if `B G'` has them
or the layer does not write the first hidden state of a free segment. -/
private def Layer.Reduces (χ : HiddenNorm L) (ν : Normalization) (s : Skip) (l : Layer)
    (h : l.InScope d) (q : (l.block d ν s).Wt) : Prop :=
  ∃ B : Matrix (Fin d) (Fin d) ℝ, (¬ l.IsPlain → B.det ≠ 0) ∧
    ∀ (first : Prop) [Decidable first] (G G' : Matrix (Fin d) (Fin d) ℝ), IsUnit G.det →
      (l.IsPlain → G' = 1) → (s = .identity → G' = G) →
      (first → (topEntries χ id).Fixed (B * G')) →
      ∃ q', l.Change ν s G G' q q' ∧ (l.entries χ ν s first h).Fixed q'

/-- The new projection `P G'` has the fixed values. -/
private theorem fixed_projectionEntries (χ : HiddenNorm L) (first : Prop) [Decidable first] {n : ℕ}
    (h : d ≤ n) (P : Matrix (Fin n) (Fin d) ℝ) (G' : Matrix (Fin d) (Fin d) ℝ)
    (hf : first → (topEntries χ id).Fixed (P.submatrix (Fin.castLE h) id * G')) :
    (projectionEntries χ first h).Fixed (P * G') := by
  rw [projectionEntries]
  split_ifs with h1
  · exact fixed_topEntries_red χ (hf h1)
  · exact Entries.fixed_none _

/-- **Generic weights of a layer can be reduced.** -/
private theorem generically_reduces (χ : HiddenNorm L) (ν : Normalization) (s : Skip) (l : Layer)
    (h : l.InScope d) : Generically (l.Reduces χ ν s h) := by
  -- the maps of a projected layer, if those of its cells are known
  have key : ∀ {n ρ : ℕ} (C : Cells (Fin d) (Fin n) (Fin ρ)) (F : Entries C.Wt) (h : d ≤ n)
      (cells : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → C.Wt → C.Wt → Prop),
      (∀ G G' w, ∃ w', cells G G' w w' ∧ F.Fixed w') →
      Generically fun q : C.Wt × (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).Q
          × (s.slot d).Q =>
        ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧
        ∀ (first : Prop) [Decidable first] (G G' : Matrix (Fin d) (Fin d) ℝ), IsUnit G.det →
          (s = .identity → G' = G) → (first → (topEntries χ id).Fixed (B * G')) →
          ∃ q', ChangeBlock C .trained (s.slot d) (cells G G') G G' q q' ∧
            (F.prod ((projectionEntries χ first h).prod
              (.none : Entries (s.slot d).Q))).Fixed q' := by
    intro n ρ C F h cells hc
    let l : (C.Wt × (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).Q × (s.slot d).Q) →L[ℝ]
        Matrix (Fin n) (Fin d) ℝ :=
      (ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin d) ℝ) (s.slot d).Q).comp
        (ContinuousLinearMap.snd ℝ C.Wt (Matrix (Fin n) (Fin d) ℝ × (s.slot d).Q))
    refine ((generically_det_top h).comp_linearMap l fun P => ⟨(0, P, 0), rfl⟩).mono fun q hq => ?_
    refine ⟨_, hq, fun first _ G G' hG hs hf => ?_⟩
    obtain ⟨w', h1, h2⟩ := hc G G' q.1
    obtain ⟨a', h3⟩ := exists_skip_change hG hs q.2.2
    -- the projection of the layer
    let P : Matrix (Fin n) (Fin d) ℝ := q.2.1
    refine ⟨(w', P * G', a'), ⟨h1, ?_, h3⟩, Entries.fixed_prod.2 ⟨h2, Entries.fixed_prod.2
      ⟨fixed_projectionEntries χ first h P G' hf, Entries.fixed_none _⟩⟩⟩
    exact (Slot.val_trained _).trans (congrArg (· * G') (Slot.val_trained P).symm)
  -- the maps of a plain layer
  have plain : ∀ (C : Cells (Fin d) (Fin d) (Fin d))
      (cells : Matrix (Fin d) (Fin d) ℝ → C.Wt → C.Wt → Prop) (F : Entries C.Wt),
      (∀ G w, ∃ w', cells G w w' ∧ F.Fixed w') →
      ∀ (q : C.Wt × (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q × (s.slot d).Q)
        (G G' : Matrix (Fin d) (Fin d) ℝ), IsUnit G.det → G' = 1 → (s = .identity → G' = G) →
        ∃ q', ChangeBlock C (.fixed 1) (s.slot d) (cells G) G G' q q' ∧ F.Fixed q'.1 := by
    intro C cells F hc q G G' hG h1 hs
    obtain ⟨w', h2, h3⟩ := hc G q.1
    obtain ⟨a', h4⟩ := exists_skip_change hG hs q.2.2
    refine ⟨(w', q.2.1, a'), ⟨h2, ?_, h4⟩, h3⟩
    rw [h1, Matrix.mul_one]
  cases l with
  | lstm p =>
    refine Generically.of_forall fun q => ⟨1, fun h => absurd trivial h,
      fun first _ G G' hG h1 hs _ => ?_⟩
    obtain ⟨q', h2, -⟩ := plain (LSTM.lstm (peepholeSlot d p))
      (fun G => changeLstm (peepholeSlot d p) G⁻¹ 1) .none
      (fun G w => ⟨_, rfl, Entries.fixed_none _⟩) q G G' hG (h1 trivial) hs
    exact ⟨q', h2, Entries.fixed_none _⟩
  | projectedLstm n r p =>
    cases r with
    | true =>
      refine (key (LSTM.lstm (ρ := Fin d) (peepholeSlot n p)) .none h
        (fun G G' => changeLstm (peepholeSlot n p) G⁻¹ G'⁻¹)
        (fun G G' w => ⟨_, rfl, Entries.fixed_none _⟩)).mono fun q hq => ?_
      obtain ⟨B, hB, h1⟩ := hq
      exact ⟨B, fun _ => hB, fun first _ G G' hG _ hs hf => h1 first G G' hG hs hf⟩
    | false =>
      refine (key (LSTM.lstm (ρ := Fin n) (peepholeSlot n p)) .none h
        (fun G _ => changeLstm (peepholeSlot n p) G⁻¹ 1)
        (fun G G' w => ⟨_, rfl, Entries.fixed_none _⟩)).mono fun q hq => ?_
      obtain ⟨B, hB, h1⟩ := hq
      exact ⟨B, fun _ => hB, fun first _ G G' hG _ hs hf => h1 first G G' hG hs hf⟩
  | gru =>
    refine Generically.of_forall fun q => ⟨1, fun h => absurd trivial h,
      fun first _ G G' hG h1 hs _ => ?_⟩
    obtain ⟨q', h2, -⟩ := plain LSTM.gru (fun G => changeGru G⁻¹) .none
      (fun G w => ⟨_, rfl, Entries.fixed_none _⟩) q G G' hG (h1 trivial) hs
    exact ⟨q', h2, Entries.fixed_none _⟩
  | slstm =>
    refine Generically.of_forall fun q => ⟨1, fun h => absurd trivial h,
      fun first _ G G' hG h1 hs _ => ?_⟩
    obtain ⟨q', h2, h3⟩ := plain LSTM.slstm (fun G => changeSlstm G⁻¹ 1) (biasEntries d d d)
      (fun G w => exists_changeSlstm _ _ w) q G G' hG (h1 trivial) hs
    exact ⟨q', h2, Entries.fixed_prod.2 ⟨h3, Entries.fixed_none _⟩⟩
  | projectedSlstm n r =>
    cases r with
    | true =>
      refine (key (LSTM.slstm (ρ := Fin d)) (biasEntries d n d) h
        (fun G G' => changeSlstm G⁻¹ G'⁻¹)
        (fun G G' w => exists_changeSlstm _ _ w)).mono fun q hq => ?_
      obtain ⟨B, hB, h1⟩ := hq
      exact ⟨B, fun _ => hB, fun first _ G G' hG _ hs hf => h1 first G G' hG hs hf⟩
    | false =>
      refine (key (LSTM.slstm (ρ := Fin n)) (biasEntries d n n) h
        (fun G _ => changeSlstm G⁻¹ 1)
        (fun G G' w => exists_changeSlstm _ _ w)).mono fun q hq => ?_
      obtain ⟨B, hB, h1⟩ := hq
      exact ⟨B, fun _ => hB, fun first _ G G' hG _ hs hf => h1 first G G' hG hs hf⟩

/-! ### The theorems -/

/-- **"Together the steps fix `F dim 𝔤 + n_s` entries".** -/
theorem count_reducedEntries (χ : HiddenNorm L) (layers : Fin L → Layer) (skips : Fin L → Skip)
    (hIn : d ≤ dIn) (hl : ∀ ℓ, (layers ℓ).InScope d) :
    (reducedEntries (dOut := dOut) χ layers skips hIn hl).count
      = numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d := by
  classical
  -- the number of the free segments, counted from the layers that write their first hidden states
  have hF : numFree layers skips = (if FreeFrom (links layers skips) 0 then 1 else 0)
      + ∑ ℓ : Fin L, if StartsSegment (links layers skips) ℓ.succ
        ∧ FreeFrom (links layers skips) ℓ.succ then 1 else 0 := by
    rw [numFree, freeSegments, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fin.card_filter_univ_succ, Finset.card_filter]
    have h0 : (StartsSegment (links layers skips) 0 ∧ FreeFrom (links layers skips) 0)
        ↔ FreeFrom (links layers skips) 0 := and_iff_right (startsSegment_zero_red _)
    simp only [h0]
    split_ifs
    · exact add_comm _ _
    · exact (zero_add _).symm
  -- the entries of the embedding
  have h1 : (if FreeFrom (links layers skips) 0 then topEntries χ (Fin.castLE hIn)
      else (.none : Entries (Matrix (Fin dIn) (Fin d) ℝ))).count
        = (if FreeFrom (links layers skips) 0 then 1 else 0) * χ.dim d := by
    split_ifs
    · rw [count_topEntries, one_mul]
    · rw [Entries.count_none, zero_mul]
  -- the entries of the layers
  have h2 : ∀ ℓ, ((layers ℓ).entries χ (χ ℓ.castSucc) (skips ℓ)
      (StartsSegment (links layers skips) ℓ.succ ∧ FreeFrom (links layers skips) ℓ.succ)
      (hl ℓ)).count = (if StartsSegment (links layers skips) ℓ.succ
        ∧ FreeFrom (links layers skips) ℓ.succ then 1 else 0) * χ.dim d
          + (layers ℓ).numSlstm d := fun ℓ => by
    rw [count_layerEntries χ _ _ _ _ _ fun h => not_plain_of_freeFrom h.2, ite_mul, one_mul,
      zero_mul]
  rw [reducedEntries, Entries.count_net, Entries.count_none, add_zero, h1, hF, add_mul,
    Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg _ ((Entries.count_pi _).trans (Finset.sum_congr rfl fun ℓ _ => h2 ℓ))

/-- The fixed entries are linearly independent. -/
theorem distinct_reducedEntries (χ : HiddenNorm L) (layers : Fin L → Layer) (skips : Fin L → Skip)
    (hIn : d ≤ dIn) (hl : ∀ ℓ, (layers ℓ).InScope d) :
    (reducedEntries (dOut := dOut) χ layers skips hIn hl).Distinct := by
  classical
  refine Entries.distinct_net ?_ (Entries.distinct_pi fun ℓ => distinct_layerEntries χ _ _ _ _ _)
    Entries.distinct_none
  split_ifs
  · exact distinct_topEntries χ (Fin.castLE_injective hIn)
  · exact Entries.distinct_none

/-- **The reduction:** for almost all weights `θ` there are weights `θ'` with the same function that
arise from `θ` by the maps (3) and changes of the biases `b_i`, and that have the fixed values at
all entries of `reducedEntries`. -/
theorem ae_exists_reduced (χ : HiddenNorm L) (layers : Fin L → Layer) (skips : Fin L → Skip)
    (hIn : d ≤ dIn) (hl : ∀ ℓ, (layers ℓ).InScope d)
    (μ : Measure (Weights d dIn dOut χ layers skips)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', Named χ layers skips θ θ'
      ∧ (∀ T, network χ layers skips T θ' = network χ layers skips T θ)
      ∧ (reducedEntries χ layers skips hIn hl).Fixed θ' := by
  classical
  -- generic weights: the first `d` rows of `E` are invertible, and every layer can be reduced
  have hgen : Generically fun θ : Weights d dIn dOut χ layers skips =>
      (θ.1.submatrix (Fin.castLE hIn) id).det ≠ 0
        ∧ ∀ ℓ, (layers ℓ).Reduces χ (χ ℓ.castSucc) (skips ℓ) (hl ℓ) (θ.2.1 ℓ) := by
    let W : Type := BlockWts fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)
    let lE : Weights d dIn dOut χ layers skips →L[ℝ] Matrix (Fin dIn) (Fin d) ℝ :=
      ContinuousLinearMap.fst ℝ _ _
    let lw : ∀ ℓ, Weights d dIn dOut χ layers skips →L[ℝ]
        ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt := fun ℓ =>
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun ℓ => ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt) ℓ).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    refine Generically.and ((generically_det_top hIn).comp_linearMap lE fun E => ⟨(E, 0, 0), rfl⟩)
      (Generically.all fun ℓ => (generically_reduces χ _ (skips ℓ) (layers ℓ)
        (hl ℓ)).comp_linearMap (lw ℓ) fun q => ⟨(0, Pi.single ℓ q, 0), ?_⟩)
    exact Pi.single_eq_same (M := fun ℓ => ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt) ℓ q
  filter_upwards [hgen.ae μ] with θ hθ
  obtain ⟨hE, hlay⟩ := hθ
  choose B hB hred using hlay
  -- the matrix that is reduced at every hidden state
  let M : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ :=
    Fin.cons (θ.1.submatrix (Fin.castLE hIn) id) B
  -- the change of basis that reduces it
  have hg : ∀ k, ∃ g : Matrix (Fin d) (Fin d) ℝ, χ.Passes g
      ∧ ((M k).det ≠ 0 → (topEntries χ id).Fixed (M k * g)) := fun k => by
    by_cases h : (M k).det ≠ 0
    · obtain ⟨g, h1, h2⟩ := exists_passes_right_red χ h
      exact ⟨g, h1, fun _ => h2⟩
    · exact ⟨1, passes_one_red χ, fun h1 => absurd h1 h⟩
  choose g hgp hgf using hg
  -- one change of basis for every free segment
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := exists_segment_choice (links layers skips)
    (1 : Matrix (Fin d) (Fin d) ℝ) g
  have hGp : ∀ k, χ.Passes (G k) := fun k => by
    rcases hG4 k with h | ⟨k', h⟩
    · rw [h]
      exact passes_one_red χ
    · rw [h]
      exact hgp k'
  -- the new weights of every layer
  have hstep := fun ℓ : Fin L => hred ℓ (StartsSegment (links layers skips) ℓ.succ
      ∧ FreeFrom (links layers skips) ℓ.succ) (G ℓ.castSucc) (G ℓ.succ)
    ((hGp ℓ.castSucc).get 0).isUnit_det (hG2 ℓ) (hG3 ℓ) fun h => by
      rw [hG1 _ h.1 h.2]
      exact hgf ℓ.succ (hB ℓ (not_plain_of_freeFrom h.2))
  choose w' hw' hfix using hstep
  let θ' : Weights d dIn dOut χ layers skips := (θ.1 * G 0, w', (G (Fin.last L))⁻¹ * θ.2.2)
  have hnamed : Named χ layers skips θ θ' := ⟨G, hGp, rfl, hw', rfl⟩
  refine ⟨θ', hnamed, hnamed.network_eq, Entries.fixed_net.2
    ⟨?_, Entries.fixed_pi.2 hfix, Entries.fixed_none _⟩⟩
  -- the embedding
  split_ifs with h
  · refine fixed_topEntries_red χ ?_
    show (topEntries χ id).Fixed (M 0 * G 0)
    rw [hG1 0 (startsSegment_zero_red _) h]
    exact hgf 0 hE
  · exact Entries.fixed_none _

/-- **"[…] as many as Theorem 1 and Proposition 3 call redundant":** at almost all weights the
functional dimension and the number of the fixed entries add up to the number of parameters. -/
theorem funDim_add_count_reduced (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (skips : Fin L → Skip)
    {χ : HiddenNorm L} (hχ : χ.Pos) (μ : Measure (Weights d dIn dOut χ layers skips))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (network χ layers skips T) θ
        + (reducedEntries (dOut := dOut) χ layers skips hIn hl).count
      = numParams d dIn dOut layers skips := by
  rw [count_reducedEntries]
  exact funDim_recurrent hd hIn hOut hT hl skips hχ μ

end LSTM
