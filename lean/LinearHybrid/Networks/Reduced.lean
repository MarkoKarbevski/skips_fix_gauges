import LinearHybrid.General.Reducible
import LinearHybrid.Networks.Maps
import SkipsLean.Symmetry.Reduction

/-!
# Reductions of a whole network

Paper, Appendix C (Reductions that reach the bound): "The maps of this paper can be applied
together, and they fix as many entries as the theorems call redundant.

*Residual networks.* First turn `d` columns of `D` into the identity by (2), or into a triangular
matrix under pre-RMSNorm. Then apply the maps inside the layers. They do not move `D`. […]

*Skipless networks.* […] Turn the first `d` rows of `E` into the identity, or into a triangular
matrix. Then, for `ℓ = 1, …, L` in this order, apply the steps above in layer `ℓ` and turn the first
`d` rows of its write into the identity, or into a triangular matrix. No step moves an entry that an
earlier one has set to a fixed value."

This file has the part for layers of any kind that come with their maps (`LayerMaps`).

* `LayerMaps.Reducible`: what the reduction of a network uses of one layer: its maps can give some
  entries of the inner weights fixed values, also after a change of basis of the hidden states.
  `LayerMaps.Reducible.of_diagonal`: the case of the layers whose maps multiply the rows of the
  write by numbers. `LayerMaps.Reducible.generically`: the reduction of one layer by itself.
* `leftEntries`, `topEntries`: the entries that a change of basis fixes in a matrix with `d` rows,
  and in one with `d` columns. There are `χ.dim d` of them.
* `residualEntries`, `skiplessEntries`: the entries that are fixed in the whole network, with their
  numbers `count_residualEntries` and `count_skiplessEntries`.
* `ae_exists_reduced_residual`, `ae_exists_reduced_skipless`: for almost all weights `θ` the maps
  inside the layers and the changes of basis of the hidden states together lead to weights that have
  the fixed values at all these entries.
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T : Type} [Fintype T] {d dIn dOut L : ℕ}

/-! ### One layer -/

/-- **What a reduction uses of a layer** with its maps `m`, for the entries `F` of its inner weights
and a numbering `num` of the rows of its write. The reads of the layer are first multiplied from the
left by `S A`, where `A` is a matrix that is known up to a lower triangular factor `S`. If a
function `test` does not vanish at `A` and the inner weights `R`, the maps inside the layer then
lead to inner weights `R'` with the fixed values, and they multiply the write from the left by a
matrix `S' (next A R)`. Here `S'` is again lower triangular, and `test` and `next` are analytic. At
`A = 1` there are weights with `test 1 R ≠ 0` and `next 1 R = 1`. -/
def LayerMaps.Reducible {s : LayerSpec T (Fin d)} {sym : ℕ} (m : LayerMaps s sym)
    (F : Entries s.In) {N : ℕ} (num : s.w → Fin N) : Prop :=
  ∃ (test : Matrix (Fin d) (Fin d) ℝ → s.In → ℝ)
    (next : Matrix (Fin d) (Fin d) ℝ → s.In → Matrix s.w s.w ℝ),
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × s.In => test x.1 x.2) Set.univ ∧
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × s.In => next x.1 x.2) Set.univ ∧
    (∃ R, test 1 R ≠ 0 ∧ ∀ W : Matrix s.w (Fin d) ℝ, next 1 R * W = W) ∧
    ∀ A R, test A R ≠ 0 → ∀ S : Matrix (Fin d) (Fin d) ℝ, Lower id S →
      ∃ (R' : s.In) (S' : Matrix s.w s.w ℝ), F.Fixed R' ∧ Lower num S' ∧
        ∀ W : Matrix s.w (Fin d) ℝ,
          m.inside (m.changeReads (S * A) R, W) (R', S' * next A R * W)

namespace LayerMaps

variable {s : LayerSpec T (Fin d)} {sym : ℕ} {m : LayerMaps s sym} {F : Entries s.In}

omit [Fintype T] in
/-- **From the parts to the layer:** if the maps inside the layer divide the rows of the write by
nonzero numbers `g j`, then `next = 1`. -/
theorem Reducible.of_diagonal (h : ReducibleBy F fun (B : Matrix (Fin d) (Fin d) ℝ) R R' =>
      ∃ g : s.w → ℝ, (∀ j, g j ≠ 0) ∧ ∀ W : Matrix s.w (Fin d) ℝ,
        m.inside (m.changeReads B R, W) (R', Matrix.of fun j k => W j k / g j)) {N : ℕ}
    (num : s.w → Fin N) : m.Reducible F num := by
  classical
  obtain ⟨test, h1, ⟨R, h2⟩, h3⟩ := h
  refine ⟨test, fun _ _ => 1, h1, analyticOnNhd_const, ⟨R, h2, fun W => Matrix.one_mul W⟩,
    fun A R hR S hS => ?_⟩
  obtain ⟨R', h4, g, h5, h6⟩ := h3 A R hR S hS
  refine ⟨R', diagonal fun j => (g j)⁻¹, h4,
    ⟨fun i j hij => diagonal_apply_ne _ ?_, fun i => ?_⟩, fun W => ?_⟩
  · rintro rfl
    exact lt_irrefl _ hij
  · rw [diagonal_apply_eq]
    exact inv_ne_zero (h5 i)
  · have h7 : (diagonal fun j => (g j)⁻¹) * (1 : Matrix s.w s.w ℝ) * W
        = Matrix.of fun j k => W j k / g j := by
      ext j k
      rw [Matrix.mul_one, Matrix.diagonal_mul, Matrix.of_apply, div_eq_inv_mul]
    rw [h7]
    exact h6 W

omit [Fintype T] in
/-- The same entries, or fewer of them, in another form. -/
theorem Reducible.of_fixed {F' : Entries s.In} {N : ℕ} {num : s.w → Fin N} (h : m.Reducible F num)
    (hF : ∀ R, F.Fixed R → F'.Fixed R) : m.Reducible F' num := by
  obtain ⟨test, next, h1, h2, h3, h4⟩ := h
  refine ⟨test, next, h1, h2, h3, fun A R hR S hS => ?_⟩
  obtain ⟨R', S', h5, h6⟩ := h4 A R hR S hS
  exact ⟨R', S', hF _ h5, h6⟩

omit [Fintype T] in
/-- **The reduction of one layer by itself:** at generic weights the maps inside the layer lead to
weights with the fixed values. -/
theorem Reducible.generically {N : ℕ} {num : s.w → Fin N} (h : m.Reducible F num) :
    Generically fun q : s.Wt => ∃ q' : s.Wt, m.inside q q' ∧ F.Fixed q'.1 := by
  obtain ⟨test, next, h1, -, ⟨R, h2, -⟩, h3⟩ := h
  refine ⟨fun q => test 1 q.1, ?_, ⟨(R, 0), h2⟩, fun q hq => ?_⟩
  · have e1 : AnalyticOnNhd ℝ (fun q : s.Wt => ((1 : Matrix (Fin d) (Fin d) ℝ), q.1)) Set.univ :=
      analyticOnNhd_const.prod analyticOnNhd_fst
    exact h1.comp e1 (Set.mapsTo_univ _ _)
  · obtain ⟨R', S', h4, -, h5⟩ := h3 1 q.1 hq 1 lower_one
    have h6 := h5 q.2
    rw [Matrix.mul_one, m.changeReads_one] at h6
    exact ⟨_, h6, h4⟩

omit [Fintype T] in
/-- **The maps inside the layer before a change of basis:** if they lead from the weights in the new
basis `G` to `(R', W')`, then they lead from the old weights to `R'` in the old basis and `W'`. -/
theorem inside_of_changeReads {G : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G.det) {R R' : s.In}
    {W W' : Matrix s.w (Fin d) ℝ} (h : m.inside (m.changeReads G⁻¹ R, W) (R', W')) :
    m.inside (R, W) (m.changeReads G R', W') := by
  have h1 := m.inside_changeReads h G
  rwa [m.changeReads_mul, Matrix.mul_nonsing_inv G hG, m.changeReads_one] at h1

omit [Fintype T] in
/-- The new basis undoes the old one. -/
theorem changeReads_inv {G : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G.det) (R : s.In) :
    m.changeReads G⁻¹ (m.changeReads G R) = R := by
  rw [m.changeReads_mul, Matrix.nonsing_inv_mul G hG, m.changeReads_one]

end LayerMaps

/-! ### The fixed entries -/

/-- **The entries that a change of basis fixes in a matrix with `d` rows,** such as the readout `D`:
the columns `c 0, …, c (d - 1)` are those of the identity without normalization, and under
pre-RMSNorm they form a lower triangular matrix. -/
def leftEntries (χ : HiddenNorm L) {w : Type} (c : Fin d → w) : Entries (Matrix (Fin d) w ℝ) :=
  match χ with
  | .none => .mat (I := Fin d × Fin d) (fun x => (x.1, c x.2)) fun x => if x.1 = x.2 then 1 else 0
  | .rms _ => .mat (I := {x : Fin d × Fin d // x.1 < x.2}) (fun x => (x.1.1, c x.1.2)) fun _ => 0

/-- **The entries that a change of basis fixes in a matrix with `d` columns,** such as the embedding
`E` or a write: the rows `r 0, …, r (d - 1)` are those of the identity without normalization, and
under pre-RMSNorm they form a lower triangular matrix. -/
def topEntries (χ : HiddenNorm L) {w : Type} (r : Fin d → w) : Entries (Matrix w (Fin d) ℝ) :=
  match χ with
  | .none => .mat (I := Fin d × Fin d) (fun x => (r x.1, x.2)) fun x => if x.1 = x.2 then 1 else 0
  | .rms _ => .mat (I := {x : Fin d × Fin d // x.1 < x.2}) (fun x => (r x.1.1, x.1.2)) fun _ => 0

/-- The number of the pairs `i < j` of numbers below `d` is `d (d - 1)/2`. -/
private theorem card_lt_rdc (d : ℕ) :
    Fintype.card {x : Fin d × Fin d // x.1 < x.2} = d * (d - 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  -- for every `j` there are `j` numbers `i < j`
  have h : ∀ j : Fin d, (∑ i : Fin d, if i < j then 1 else 0) = (j : ℕ) := fun j => by
    rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => j) d, Finset.sum_range_id]

/-- Their number is `d²` without normalization and `d (d - 1)/2` under pre-RMSNorm. -/
theorem count_leftEntries (χ : HiddenNorm L) {w : Type} (c : Fin d → w) :
    (leftEntries χ c).count = χ.dim d := by
  cases χ with
  | none =>
    refine (Entries.count_mat _ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (pow_two d).symm
  | rms ε => exact (Entries.count_mat _ _).trans (card_lt_rdc d)

/-- Their number is `d²` without normalization and `d (d - 1)/2` under pre-RMSNorm. -/
theorem count_topEntries (χ : HiddenNorm L) {w : Type} (r : Fin d → w) :
    (topEntries χ r).count = χ.dim d := by
  cases χ with
  | none =>
    refine (Entries.count_mat _ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (pow_two d).symm
  | rms ε => exact (Entries.count_mat _ _).trans (card_lt_rdc d)

theorem distinct_leftEntries (χ : HiddenNorm L) {w : Type} {c : Fin d → w}
    (hc : Function.Injective c) : (leftEntries χ c).Distinct := by
  have h : Function.Injective fun x : Fin d × Fin d => (x.1, c x.2) := fun x y h =>
    Prod.ext (Prod.ext_iff.1 h).1 (hc (Prod.ext_iff.1 h).2)
  cases χ with
  | none => exact Entries.distinct_mat h _
  | rms ε => exact Entries.distinct_mat (h.comp Subtype.val_injective) _

theorem distinct_topEntries (χ : HiddenNorm L) {w : Type} {r : Fin d → w}
    (hr : Function.Injective r) : (topEntries χ r).Distinct := by
  have h : Function.Injective fun x : Fin d × Fin d => (r x.1, x.2) := fun x y h =>
    Prod.ext (hr (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  cases χ with
  | none => exact Entries.distinct_mat h _
  | rms ε => exact Entries.distinct_mat (h.comp Subtype.val_injective) _

/-- **The fixed entries of a residual network:** those of the readout `D`, and the entries `F ℓ` of
the inner weights of every layer. -/
noncomputable def residualEntries (κ : Fin L → LayerSpec T (Fin d)) (F : ∀ ℓ, Entries (κ ℓ).In)
    (χ : HiddenNorm L) (hOut : d ≤ dOut) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ)) :=
  .net .none (.pi fun ℓ => (F ℓ).prod .none) (leftEntries χ (Fin.castLE hOut))

/-- **The fixed entries of a skipless network:** those of the first `d` rows of the embedding `E`,
and for every layer the entries `F ℓ` of its inner weights and those of the first `d` rows of its
write, `r ℓ 0, …, r ℓ (d - 1)`. -/
noncomputable def skiplessEntries (κ : Fin L → LayerSpec T (Fin d)) (F : ∀ ℓ, Entries (κ ℓ).In)
    (χ : HiddenNorm L) (hIn : d ≤ dIn) (r : ∀ ℓ, Fin d → (κ ℓ).w) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ)) :=
  .net (topEntries χ (Fin.castLE hIn)) (.pi fun ℓ => (F ℓ).prod (topEntries χ (r ℓ))) .none

variable {κ : Fin L → LayerSpec T (Fin d)} {F : ∀ ℓ, Entries (κ ℓ).In} {N : Fin L → ℕ}
  {num : ∀ ℓ, (κ ℓ).w → Fin (N ℓ)}

omit [Fintype T] in
/-- **The number of the fixed entries of a residual network.** -/
theorem count_residualEntries (F : ∀ ℓ, Entries (κ ℓ).In) (χ : HiddenNorm L) (hOut : d ≤ dOut) :
    (residualEntries (dIn := dIn) κ F χ hOut).count = χ.dim d + ∑ ℓ, (F ℓ).count := by
  rw [residualEntries, Entries.count_net, Entries.count_none, Entries.count_pi, count_leftEntries,
    zero_add, add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => by
    rw [Entries.count_prod, Entries.count_none, add_zero])

omit [Fintype T] in
theorem distinct_residualEntries (hF : ∀ ℓ, (F ℓ).Distinct) (χ : HiddenNorm L) (hOut : d ≤ dOut) :
    (residualEntries (dIn := dIn) κ F χ hOut).Distinct := by
  exact Entries.distinct_net Entries.distinct_none
    (Entries.distinct_pi fun ℓ => Entries.distinct_prod (hF ℓ) Entries.distinct_none)
    (distinct_leftEntries χ (Fin.castLE_injective hOut))

omit [Fintype T] in
/-- **The number of the fixed entries of a skipless network.** -/
theorem count_skiplessEntries (F : ∀ ℓ, Entries (κ ℓ).In) (χ : HiddenNorm L) (hIn : d ≤ dIn)
    (r : ∀ ℓ, Fin d → (κ ℓ).w) :
    (skiplessEntries (dOut := dOut) κ F χ hIn r).count
      = (L + 1) * χ.dim d + ∑ ℓ, (F ℓ).count := by
  have h : ∀ ℓ, ((F ℓ).prod (topEntries χ (r ℓ))).count = (F ℓ).count + χ.dim d := fun ℓ => by
    rw [Entries.count_prod, count_topEntries]
  rw [skiplessEntries, Entries.count_net, Entries.count_none, Entries.count_pi, count_topEntries,
    Finset.sum_congr rfl fun ℓ _ => h ℓ, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

omit [Fintype T] in
theorem distinct_skiplessEntries (hF : ∀ ℓ, (F ℓ).Distinct) (χ : HiddenNorm L) (hIn : d ≤ dIn)
    {r : ∀ ℓ, Fin d → (κ ℓ).w} (hr : ∀ ℓ, Function.Injective (r ℓ)) :
    (skiplessEntries (dOut := dOut) κ F χ hIn r).Distinct := by
  exact Entries.distinct_net (distinct_topEntries χ (Fin.castLE_injective hIn))
    (Entries.distinct_pi fun ℓ => Entries.distinct_prod (hF ℓ) (distinct_topEntries χ (hr ℓ)))
    Entries.distinct_none

/-! ### Helpers: lower triangular matrices -/

section Triangular

/-- Lower triangular matrices for the usual order, in the form of Mathlib. -/
private theorem Lower.blockTriangular_rdc {S : Matrix (Fin d) (Fin d) ℝ} (h : Lower id S) :
    S.BlockTriangular OrderDual.toDual := fun i j hij => h.1 i j hij

/-- The determinant of a lower triangular matrix with nonzero diagonal entries is not zero. -/
private theorem Lower.det_ne_zero_rdc {S : Matrix (Fin d) (Fin d) ℝ} (h : Lower id S) :
    S.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular S h.blockTriangular_rdc]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h.2 i

/-- An invertible matrix with zeros above the diagonal has nonzero diagonal entries. -/
private theorem lower_of_det_ne_zero_rdc {S : Matrix (Fin d) (Fin d) ℝ}
    (h : S.BlockTriangular OrderDual.toDual) (hdet : S.det ≠ 0) : Lower id S := by
  rw [Matrix.det_of_isLowerTriangular S h] at hdet
  exact ⟨fun i j hij => h hij, fun i => Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i)⟩

/-- Products of such matrices are again of this form. -/
private theorem Lower.mul_rdc {S S' : Matrix (Fin d) (Fin d) ℝ} (h : Lower id S)
    (h' : Lower id S') : Lower id (S * S') := by
  refine lower_of_det_ne_zero_rdc (h.blockTriangular_rdc.mul h'.blockTriangular_rdc) ?_
  rw [Matrix.det_mul]
  exact mul_ne_zero h.det_ne_zero_rdc h'.det_ne_zero_rdc

/-- Inverses of such matrices are again of this form. -/
private theorem Lower.inv_rdc {S : Matrix (Fin d) (Fin d) ℝ} (h : Lower id S) :
    Lower id S⁻¹ := by
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 h.det_ne_zero_rdc
  let _ := Matrix.invertibleOfIsUnitDet S hu
  refine lower_of_det_ne_zero_rdc
    (Matrix.blockTriangular_inv_of_blockTriangular h.blockTriangular_rdc) ?_
  exact ((Matrix.isUnit_nonsing_inv_det_iff).2 hu).ne_zero

/-- The multiples `c I` with `c ≠ 0` are of this form. -/
private theorem lower_smul_one_rdc {c : ℝ} (hc : c ≠ 0) :
    Lower id (c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have h : (1 : Matrix (Fin d) (Fin d) ℝ) i j = 0 := Matrix.one_apply_ne (ne_of_lt hij)
    rw [Matrix.smul_apply, h, smul_zero]
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact hc

/-- The identity is of this form. -/
private theorem lower_one_rdc : Lower id (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨fun _ _ hij => Matrix.one_apply_ne (ne_of_lt hij), fun i => by
    rw [Matrix.one_apply_eq]
    exact one_ne_zero⟩

/-- **The first `d` rows of `S X`,** for a matrix `S` that is lower triangular in the numbering
`num`: they are a lower triangular matrix times the first `d` rows of `X`. -/
private theorem submatrix_lower_mul_rdc {w : Type} [Fintype w] {N : ℕ} {num : w → Fin N}
    (hnum : Function.Injective num) {r : Fin d → w} (hr : ∀ i, (num (r i) : ℕ) = i)
    {S : Matrix w w ℝ} (hS : Lower num S) (X : Matrix w (Fin d) ℝ) :
    (S * X).submatrix r id = S.submatrix r r * X.submatrix r id := by
  have hinj : Function.Injective r := fun i j hij =>
    Fin.ext ((hr i).symm.trans ((congrArg (fun x => (num x : ℕ)) hij).trans (hr j)))
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  -- in the row `r i` the matrix `S` has zeros at all places `x` that are not one of the `r k`
  refine (Fintype.sum_of_injective r hinj _ _ (fun x hx => ?_) fun k => rfl).symm
  have hx' : num (r i) < num x := by
    rw [Fin.lt_def, hr i]
    by_contra h
    have hlt : (num x : ℕ) < d := lt_of_le_of_lt (not_lt.1 h) i.isLt
    exact hx ⟨⟨num x, hlt⟩, hnum (Fin.ext (hr ⟨num x, hlt⟩))⟩
  rw [hS.1 _ _ hx', zero_mul]

/-- These rows of `S` form a lower triangular matrix with nonzero diagonal entries. -/
private theorem lower_submatrix_rdc {w : Type} {N : ℕ} {num : w → Fin N} {r : Fin d → w}
    (hr : ∀ i, (num (r i) : ℕ) = i) {S : Matrix w w ℝ} (hS : Lower num S) :
    Lower id (S.submatrix r r) :=
  ⟨fun i j hij => hS.1 _ _ (by rw [Fin.lt_def, hr i, hr j]; exact hij), fun i => hS.2 (r i)⟩

end Triangular

/-! ### Helpers: the choice of the change of basis -/

section Choice

/-- **A change of basis from the left** turns an invertible matrix `M` into the identity or into a
lower triangular matrix. -/
private theorem exists_passes_left_rdc (χ : HiddenNorm L) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) :
    ∃ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G ∧ Lower id (G⁻¹ * M)
      ∧ (leftEntries χ id).Fixed (G⁻¹ * M) := by
  cases χ with
  | none =>
    -- `G = M`
    have h : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
    refine ⟨M, isUnit_iff_ne_zero.2 hM, ?_, ?_⟩
    · rw [h]
      exact lower_one_rdc
    · rw [h]
      exact Entries.fixed_mat.2 fun x => Matrix.one_apply
  | rms ε =>
    -- the QR factorization in the reversed order
    obtain ⟨Q, hQ, h⟩ := @Skips.exists_orthogonal_transpose_mul_upperTriangular (Fin d) _
      (instDecidableEqFin d) (inferInstanceAs (LinearOrder (Fin d)ᵒᵈ)) M
    have hQ' := (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hQ
    have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQ'
    have h1 : ∀ i j : Fin d, i < j → (Qᵀ * M) i j = 0 := fun i j hij => @h i j hij
    have hdet : (Qᵀ * M).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero (Matrix.isUnit_det_of_right_inverse hQ').ne_zero hM
    refine ⟨Q, hQ, ?_, ?_⟩
    · rw [hinv]
      exact lower_of_det_ne_zero_rdc (fun i j hij => h1 i j hij) hdet
    · rw [hinv]
      exact Entries.fixed_mat.2 fun x => h1 _ _ x.2

/-- **A change of basis from the right** turns an invertible matrix `M` into the identity or into a
lower triangular matrix. -/
private theorem exists_passes_right_rdc (χ : HiddenNorm L) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) :
    ∃ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G ∧ Lower id (M * G)
      ∧ (topEntries χ id).Fixed (M * G) := by
  cases χ with
  | none =>
    -- `G = M⁻¹`
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
    have h : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
    refine ⟨M⁻¹, (Matrix.isUnit_nonsing_inv_det_iff).2 hu, ?_, ?_⟩
    · rw [h]
      exact lower_one_rdc
    · rw [h]
      exact Entries.fixed_mat.2 fun x => Matrix.one_apply
  | rms ε =>
    -- the QR factorization of `Mᵀ`
    obtain ⟨Q, hQ, h⟩ := Skips.exists_orthogonal_transpose_mul_upperTriangular Mᵀ
    have h1 : ∀ i j : Fin d, i < j → (M * Q) i j = 0 := fun i j hij => by
      have h2 : (Qᵀ * Mᵀ) j i = 0 := h hij
      rwa [← Matrix.transpose_mul, Matrix.transpose_apply] at h2
    have hdet : (M * Q).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hM (Matrix.isUnit_det_of_left_inverse
        ((Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hQ)).ne_zero
    exact ⟨Q, hQ, lower_of_det_ne_zero_rdc (fun i j hij => h1 i j hij) hdet,
      Entries.fixed_mat.2 fun x => h1 _ _ x.2⟩

/-- The fixed entries of a matrix with `d` rows are those of its columns `c`. -/
private theorem fixed_leftEntries_rdc (χ : HiddenNorm L) {w : Type} {c : Fin d → w}
    {D : Matrix (Fin d) w ℝ} (h : (leftEntries χ id).Fixed (D.submatrix id c)) :
    (leftEntries χ c).Fixed D := by
  cases χ <;> exact h

/-- The fixed entries of a matrix with `d` columns are those of its rows `r`. -/
private theorem fixed_topEntries_rdc (χ : HiddenNorm L) {w : Type} {r : Fin d → w}
    {W : Matrix w (Fin d) ℝ} (h : (topEntries χ id).Fixed (W.submatrix r id)) :
    (topEntries χ r).Fixed W := by
  cases χ <;> exact h

/-- A change of basis of a network is invertible. -/
private theorem isUnit_det_rdc {χ : HiddenNorm L} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : χ.Passes G) : IsUnit G.det :=
  (hG.get 0).isUnit_det

end Choice

/-! ### Helpers: analytic functions of the weights -/

section Weights

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A matrix with analytic entries is an analytic function. -/
private theorem analytic_of_entries_rdc {m n : Type} [Fintype m] [Fintype n]
    {M : P → Matrix m n ℝ} (h : ∀ i j, AnalyticOnNhd ℝ (fun x => M x i j) Set.univ) :
    AnalyticOnNhd ℝ M Set.univ :=
  AnalyticOnNhd.pi fun i => AnalyticOnNhd.pi fun j => h i j

/-- The entries of an analytic function with values in matrices are analytic. -/
private theorem entries_of_analytic_rdc {m n : Type} [Fintype m] [Fintype n]
    {M : P → Matrix m n ℝ} (h : AnalyticOnNhd ℝ M Set.univ) (i : m) (j : n) :
    AnalyticOnNhd ℝ (fun x => M x i j) Set.univ :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).analyticOnNhd _).comp h
    (Set.mapsTo_univ _ _)

/-- The determinant is analytic. -/
private theorem analytic_det_rdc {n : Type} [Fintype n] [DecidableEq n] {M : P → Matrix n n ℝ}
    (h : AnalyticOnNhd ℝ M Set.univ) : AnalyticOnNhd ℝ (fun x => (M x).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ => entries_of_analytic_rdc h (s i) i)

/-- The adjugate is analytic. -/
private theorem analytic_adjugate_rdc {n : Type} [Fintype n] [DecidableEq n]
    {M : P → Matrix n n ℝ} (h : AnalyticOnNhd ℝ M Set.univ) :
    AnalyticOnNhd ℝ (fun x => (M x).adjugate) Set.univ := by
  refine analytic_of_entries_rdc fun i j => ?_
  simp only [Matrix.adjugate_apply]
  -- the entries are determinants of matrices with analytic entries
  refine analytic_det_rdc (analytic_of_entries_rdc fun a b => ?_)
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact analyticOnNhd_const
  · simp only [Matrix.updateRow_ne ha]
    exact entries_of_analytic_rdc h a b

/-- A choice of rows and columns of an analytic matrix is analytic. -/
private theorem analytic_submatrix_rdc {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] {M : P → Matrix m n ℝ} (h : AnalyticOnNhd ℝ M Set.univ) (a : m' → m)
    (b : n' → n) : AnalyticOnNhd ℝ (fun x => (M x).submatrix a b) Set.univ :=
  analytic_of_entries_rdc fun i j => entries_of_analytic_rdc h (a i) (b j)

omit [Fintype T] in
/-- The weights of the layer `ℓ` are an analytic function of the weights of the network. -/
private theorem analytic_layer_rdc (κ : Fin L → LayerSpec T (Fin d)) (ℓ : Fin L) :
    AnalyticOnNhd ℝ (fun θ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) => θ.2.1 ℓ)
      Set.univ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
    analyticOnNhd_netMid (Set.mapsTo_univ _ _)

end Weights

/-! ### The reductions -/

omit [Fintype T] in
/-- **The reduction of a residual network,** for almost all weights `θ`: the maps inside the layers
and the change of basis (2) lead to weights `θ'` that have the fixed values at all entries of
`residualEntries`. -/
theorem ae_exists_reduced_residual {sym : Fin L → ℕ} (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ))
    (hκ : ∀ ℓ, (m ℓ).Reducible (F ℓ) (num ℓ)) (χ : HiddenNorm L) (hOut : d ≤ dOut)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', ResidualNamed m χ θ θ' ∧ (residualEntries κ F χ hOut).Fixed θ' := by
  choose test next ht _ h1 hred using hκ
  -- the first `d` columns `D₁` of the readout and their adjugate are analytic
  have hD : AnalyticOnNhd ℝ (fun θ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) =>
      θ.2.2.submatrix id (Fin.castLE hOut)) Set.univ :=
    analytic_submatrix_rdc analyticOnNhd_netD _ _
  -- for generic weights `D₁` is invertible and no test function vanishes
  have hgen : Generically fun θ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) =>
      (θ.2.2.submatrix id (Fin.castLE hOut)).det ≠ 0
        ∧ ∀ ℓ, test ℓ (θ.2.2.submatrix id (Fin.castLE hOut)).adjugate (θ.2.1 ℓ).1 ≠ 0 := by
    choose R hR _ using h1
    -- weights with `D₁ = 1`
    let D₀ : Matrix (Fin d) (Fin dOut) ℝ := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0
    let θ₀ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) := (0, fun ℓ => (R ℓ, 0), D₀)
    have h0 : D₀.submatrix id (Fin.castLE hOut) = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact ite_congr (propext Fin.ext_iff.symm) (fun _ => rfl) fun _ => rfl
    refine Generically.and ⟨_, analytic_det_rdc hD, ⟨θ₀, ?_⟩, fun _ h => h⟩
      (Generically.all fun ℓ => ⟨_, (ht ℓ).comp ((analytic_adjugate_rdc hD).prod
        (analyticOnNhd_fst.comp (analytic_layer_rdc κ ℓ) (Set.mapsTo_univ _ _)))
        (Set.mapsTo_univ _ _), ⟨θ₀, ?_⟩, fun _ h => h⟩)
    · show (D₀.submatrix id (Fin.castLE hOut)).det ≠ 0
      rw [h0, Matrix.det_one]
      exact one_ne_zero
    · show test ℓ (D₀.submatrix id (Fin.castLE hOut)).adjugate (R ℓ) ≠ 0
      rw [h0, Matrix.adjugate_one]
      exact hR ℓ
  filter_upwards [hgen.ae μ] with θ hθ
  obtain ⟨E, w, D⟩ := θ
  obtain ⟨hdet, htest⟩ := hθ
  change (D.submatrix id (Fin.castLE hOut)).det ≠ 0 at hdet
  set D₁ := D.submatrix id (Fin.castLE hOut) with hD₁
  -- the change of basis `G` reduces `D₁`, and `G⁻¹ = S A` with the adjugate `A` of `D₁`
  obtain ⟨G, hG, hS₀, hfix⟩ := exists_passes_left_rdc χ hdet
  have hinv : G⁻¹ = G⁻¹ * D₁ * (D₁.det⁻¹ • 1) * D₁.adjugate := by
    rw [Matrix.mul_assoc (G⁻¹ * D₁), Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul,
      Matrix.mul_one]
  have hS : Lower id (G⁻¹ * D₁ * (D₁.det⁻¹ • 1)) :=
    hS₀.mul_rdc (lower_smul_one_rdc (inv_ne_zero hdet))
  -- the new inner weights of every layer
  have hstep := fun ℓ => hred ℓ D₁.adjugate (w ℓ).1 (htest ℓ) _ hS
  choose R' S' hR' _ hf using hstep
  refine ⟨((E * G, fun ℓ => (R' ℓ, S' ℓ * next ℓ D₁.adjugate (w ℓ).1 * (w ℓ).2 * G), G⁻¹ * D) :
    NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ)), ?_, ?_⟩
  · have hdetG := isUnit_det_rdc hG
    refine ⟨G, fun ℓ => ((m ℓ).changeReads G (R' ℓ), S' ℓ * next ℓ D₁.adjugate (w ℓ).1 * (w ℓ).2),
      hG, fun ℓ => LayerMaps.inside_of_changeReads hdetG ?_, ?_⟩
    · rw [hinv]
      exact hf ℓ (w ℓ).2
    · exact Prod.ext rfl (Prod.ext (funext fun ℓ =>
        Prod.ext (LayerMaps.changeReads_inv hdetG (R' ℓ)).symm rfl) rfl)
  · exact Entries.fixed_net.2 ⟨Entries.fixed_none _, Entries.fixed_pi.2 fun ℓ =>
      Entries.fixed_prod.2 ⟨hR' ℓ, Entries.fixed_none _⟩, fixed_leftEntries_rdc χ hfix⟩

/-! ### Helpers: one hidden state after the other -/

section Chain

/-- If `M` is invertible, then `G⁻¹ = (M G)⁻¹ M`. -/
private theorem inv_eq_rdc {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    (G : Matrix (Fin d) (Fin d) ℝ) : G⁻¹ = (M * G)⁻¹ * M := by
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM),
    Matrix.mul_one]

/-- **The known matrices** `A_ℓ` of a skipless network: `A_0` is `E₁`, and `A_ℓ` has the rows
`r ℓ i` of the matrix `next A_{ℓ-1} R_ℓ` times the write of the layer. -/
private def known_rdc {κ : Fin L → LayerSpec T (Fin d)}
    (next : ∀ ℓ, Matrix (Fin d) (Fin d) ℝ → (κ ℓ).In → Matrix (κ ℓ).w (κ ℓ).w ℝ)
    (r : ∀ ℓ, Fin d → (κ ℓ).w) (E₁ : Matrix (Fin d) (Fin d) ℝ) (w : LayerWts κ) :
    Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ :=
  Fin.induction E₁ fun ℓ A => (next ℓ A (w ℓ).1 * (w ℓ).2).submatrix (r ℓ) id

omit [Fintype T] in
/-- They are analytic, if `E₁` and the weights of the layers are. -/
private theorem analytic_known_rdc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ : Fin L → LayerSpec T (Fin d)}
    {next : ∀ ℓ, Matrix (Fin d) (Fin d) ℝ → (κ ℓ).In → Matrix (κ ℓ).w (κ ℓ).w ℝ}
    (hn : ∀ ℓ, AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × (κ ℓ).In => next ℓ x.1 x.2)
      Set.univ) (r : ∀ ℓ, Fin d → (κ ℓ).w) {E₁ : V → Matrix (Fin d) (Fin d) ℝ}
    (hE : AnalyticOnNhd ℝ E₁ Set.univ) {w : V → LayerWts κ}
    (hw : ∀ ℓ, AnalyticOnNhd ℝ (fun x => w x ℓ) Set.univ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ (fun x => known_rdc next r (E₁ x) (w x) ℓ) Set.univ := by
  induction ℓ using Fin.induction with
  | zero => exact hE
  | succ ℓ ih =>
    have h1 : AnalyticOnNhd ℝ (fun x => (w x ℓ).1) Set.univ :=
      analyticOnNhd_fst.comp (hw ℓ) (Set.mapsTo_univ _ _)
    have h2 : AnalyticOnNhd ℝ (fun x => (w x ℓ).2) Set.univ :=
      analyticOnNhd_snd.comp (hw ℓ) (Set.mapsTo_univ _ _)
    have h3 := (hn ℓ).comp (ih.prod h1) (Set.mapsTo_univ _ _)
    exact analytic_submatrix_rdc (Skips.analyticOnNhd_matrix_mul h3 h2) (r ℓ) id

omit [Fintype T] in
/-- They are the identity at weights with the identity in `E₁` and in the rows `r ℓ i` of the
writes, where `next 1 R_ℓ` does not change the write. -/
private theorem known_one_rdc {κ : Fin L → LayerSpec T (Fin d)}
    {next : ∀ ℓ, Matrix (Fin d) (Fin d) ℝ → (κ ℓ).In → Matrix (κ ℓ).w (κ ℓ).w ℝ}
    {r : ∀ ℓ, Fin d → (κ ℓ).w} {w : LayerWts κ}
    (hn : ∀ ℓ, next ℓ 1 (w ℓ).1 * (w ℓ).2 = (w ℓ).2)
    (hw : ∀ ℓ, (w ℓ).2.submatrix (r ℓ) id = 1) (ℓ : Fin (L + 1)) :
    known_rdc next r 1 w ℓ = 1 := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    show (next ℓ (known_rdc next r 1 w ℓ.castSucc) (w ℓ).1 * (w ℓ).2).submatrix (r ℓ) id = 1
    rw [ih, hn, hw]

omit [Fintype T] in
/-- **One layer of a skipless network:** if `G⁻¹ = S A` for the change of basis `G` of its input,
there are new inner weights with the fixed values, and a change of basis `G'` of its output that
reduces the write and whose inverse has the same form. Here `X` is the matrix `next A R` of
`Reducible`. -/
private theorem exists_step_rdc {s : LayerSpec T (Fin d)} {sym : ℕ} (m : LayerMaps s sym)
    {F : Entries s.In} {N : ℕ}
    {num : s.w → Fin N} (hnum : Function.Injective num) {r : Fin d → s.w}
    (hr : ∀ i, (num (r i) : ℕ) = i) (χ : HiddenNorm L) {R : s.In}
    {A : Matrix (Fin d) (Fin d) ℝ} {X : Matrix s.w s.w ℝ}
    (hred : ∀ S : Matrix (Fin d) (Fin d) ℝ, Lower id S →
      ∃ (R' : s.In) (S' : Matrix s.w s.w ℝ), F.Fixed R' ∧ Lower num S' ∧
        ∀ W : Matrix s.w (Fin d) ℝ, m.inside (m.changeReads (S * A) R, W) (R', S' * X * W))
    (W : Matrix s.w (Fin d) ℝ) (hdet : ((X * W).submatrix r id).det ≠ 0)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : ∃ S, Lower id S ∧ G⁻¹ = S * A) :
    ∃ (R' : s.In) (P : Matrix s.w s.w ℝ) (G' : Matrix (Fin d) (Fin d) ℝ), F.Fixed R'
      ∧ m.inside (m.changeReads G⁻¹ R, W) (R', P * W) ∧ (topEntries χ r).Fixed (P * W * G')
      ∧ χ.Passes G' ∧ ∃ S, Lower id S ∧ G'⁻¹ = S * (X * W).submatrix r id := by
  obtain ⟨S, hS, hGS⟩ := hG
  obtain ⟨R', S', hR', hS', hf⟩ := hred S hS
  -- the rows `r i` of `S' X W` are `M`, a lower triangular matrix times those of `X W`
  have hS'' := lower_submatrix_rdc hr hS'
  have hrow := submatrix_lower_mul_rdc hnum hr hS' (X * W)
  have hM : (S'.submatrix r r * (X * W).submatrix r id).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hS''.det_ne_zero_rdc hdet
  -- `G'` reduces `M`
  obtain ⟨G', hG', hS₀, hfix⟩ := exists_passes_right_rdc χ hM
  refine ⟨R', S' * X, G', hR', ?_, fixed_topEntries_rdc χ ?_, hG', _,
    hS₀.inv_rdc.mul_rdc hS'', ?_⟩
  · rw [hGS]
    exact hf W
  · have h : (S' * X * W * G').submatrix r id = (S' * (X * W)).submatrix r id * G' := by
      rw [Matrix.mul_assoc S' X W]
      rfl
    rw [h, hrow]
    exact hfix
  · rw [Matrix.mul_assoc]
    exact inv_eq_rdc hM G'

end Chain

omit [Fintype T] in
/-- **The reduction of a skipless network,** for almost all weights `θ`: the maps inside the layers
and a change of basis of every hidden state lead to weights `θ'` that have the fixed values at all
entries of `skiplessEntries`. The rows `r ℓ i` of the write of layer `ℓ` are the first `d` in the
numbering `num ℓ`. -/
theorem ae_exists_reduced_skipless {sym : Fin L → ℕ} (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ))
    (hκ : ∀ ℓ, (m ℓ).Reducible (F ℓ) (num ℓ)) (hnum : ∀ ℓ, Function.Injective (num ℓ))
    (χ : HiddenNorm L) (hIn : d ≤ dIn)
    {r : ∀ ℓ, Fin d → (κ ℓ).w} (hr : ∀ ℓ i, (num ℓ (r ℓ i) : ℕ) = i)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', SkiplessNamed m χ θ θ' ∧ (skiplessEntries κ F χ hIn r).Fixed θ' := by
  choose test next ht hn h1 hred using hκ
  have hE : AnalyticOnNhd ℝ (fun θ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) =>
      θ.1.submatrix (Fin.castLE hIn) id) Set.univ :=
    analytic_submatrix_rdc analyticOnNhd_netE _ _
  -- the known matrices are analytic in the weights
  have hA : ∀ ℓ, AnalyticOnNhd ℝ
      (fun θ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) =>
        known_rdc next r (θ.1.submatrix (Fin.castLE hIn) id) θ.2.1 ℓ) Set.univ :=
    analytic_known_rdc hn r hE (analytic_layer_rdc κ)
  -- for generic weights they are invertible and no test function vanishes
  have hgen : Generically fun θ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) =>
      (∀ ℓ, (known_rdc next r (θ.1.submatrix (Fin.castLE hIn) id) θ.2.1 ℓ).det ≠ 0)
        ∧ ∀ ℓ, test ℓ (known_rdc next r (θ.1.submatrix (Fin.castLE hIn) id) θ.2.1 ℓ.castSucc)
          (θ.2.1 ℓ).1 ≠ 0 := by
    classical
    choose R hR hRn using h1
    -- weights with the identity in the first `d` rows of `E` and of every write
    let E₀ : Matrix (Fin dIn) (Fin d) ℝ := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0
    let w₀ : LayerWts κ := fun ℓ => (R ℓ, Matrix.of fun x j => if x = r ℓ j then 1 else 0)
    let θ₀ : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) := (E₀, w₀, 0)
    have h0 : E₀.submatrix (Fin.castLE hIn) id = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact ite_congr (propext (Fin.ext_iff (a := i) (b := j)).symm) (fun _ => rfl) fun _ => rfl
    have hw : ∀ ℓ, (w₀ ℓ).2.submatrix (r ℓ) id = 1 := fun ℓ => by
      have hinj : Function.Injective (r ℓ) := fun i j hij => Fin.ext
        ((hr ℓ i).symm.trans ((congrArg (fun x => (num ℓ x : ℕ)) hij).trans (hr ℓ j)))
      ext i j
      rw [Matrix.one_apply]
      exact ite_congr (propext hinj.eq_iff) (fun _ => rfl) fun _ => rfl
    have h2 : ∀ ℓ, known_rdc next r (E₀.submatrix (Fin.castLE hIn) id) w₀ ℓ = 1 := fun ℓ => by
      rw [h0]
      exact known_one_rdc (fun ℓ => hRn ℓ _) hw ℓ
    refine Generically.and
      (Generically.all fun ℓ => ⟨_, analytic_det_rdc (hA ℓ), ⟨θ₀, ?_⟩, fun _ h => h⟩)
      (Generically.all fun ℓ => ⟨_, (ht ℓ).comp ((hA ℓ.castSucc).prod
        (analyticOnNhd_fst.comp (analytic_layer_rdc κ ℓ) (Set.mapsTo_univ _ _)))
        (Set.mapsTo_univ _ _), ⟨θ₀, ?_⟩, fun _ h => h⟩)
    · show (known_rdc next r (E₀.submatrix (Fin.castLE hIn) id) w₀ ℓ).det ≠ 0
      rw [h2, Matrix.det_one]
      exact one_ne_zero
    · show test ℓ (known_rdc next r (E₀.submatrix (Fin.castLE hIn) id) w₀ ℓ.castSucc) (R ℓ) ≠ 0
      rw [h2]
      exact hR ℓ
  filter_upwards [hgen.ae μ] with θ hθ
  obtain ⟨E, w, D⟩ := θ
  obtain ⟨hdet, htest⟩ := hθ
  set A : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ :=
    known_rdc next r (E.submatrix (Fin.castLE hIn) id) w with hAdef
  change ∀ ℓ, (A ℓ).det ≠ 0 at hdet
  change ∀ ℓ, test ℓ (A ℓ.castSucc) (w ℓ).1 ≠ 0 at htest
  -- the change of basis of the first hidden state reduces the embedding
  obtain ⟨G₀, hG₀, hS₀, hfix₀⟩ := exists_passes_right_rdc χ (hdet 0)
  -- the possible changes of basis `G` of the hidden state `ℓ`: `G⁻¹` is known up to a factor `S`
  let State : Fin (L + 1) → Type := fun ℓ => {G : Matrix (Fin d) (Fin d) ℝ //
    χ.Passes G ∧ ∃ S : Matrix (Fin d) (Fin d) ℝ, Lower id S ∧ G⁻¹ = S * A ℓ}
  -- one layer after the other
  have hstep : ∀ ℓ (G : State ℓ.castSucc), ∃ (R' : (κ ℓ).In) (P : Matrix (κ ℓ).w (κ ℓ).w ℝ)
      (G' : State ℓ.succ), (F ℓ).Fixed R'
        ∧ (m ℓ).inside ((m ℓ).changeReads G.1⁻¹ (w ℓ).1, (w ℓ).2) (R', P * (w ℓ).2)
        ∧ (topEntries χ (r ℓ)).Fixed (P * (w ℓ).2 * G'.1) := fun ℓ G => by
    obtain ⟨R', P, G', h2, h3, h4, h5, h6⟩ := exists_step_rdc (m ℓ) (hnum ℓ) (hr ℓ) χ
      (hred ℓ (A ℓ.castSucc) (w ℓ).1 (htest ℓ)) (w ℓ).2 (hdet ℓ.succ) G.2.2
    exact ⟨R', P, ⟨G', h5, h6⟩, h2, h3, h4⟩
  choose R' P G' hR' hf hfix using hstep
  let G : ∀ ℓ, State ℓ := Fin.induction
    (⟨G₀, hG₀, _, hS₀.inv_rdc, inv_eq_rdc (hdet 0) G₀⟩ : State 0) G'
  refine ⟨((E * (G 0).1, fun ℓ => (R' ℓ (G ℓ.castSucc),
      P ℓ (G ℓ.castSucc) * (w ℓ).2 * (G ℓ.succ).1), (G (Fin.last L)).1⁻¹ * D) :
    NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ)), ?_, ?_⟩
  · have hdetG := fun ℓ => isUnit_det_rdc (G ℓ).2.1
    exact ⟨fun ℓ => (G ℓ).1, fun ℓ => ((m ℓ).changeReads (G ℓ.castSucc).1 (R' ℓ (G ℓ.castSucc)),
      P ℓ (G ℓ.castSucc) * (w ℓ).2), fun ℓ => (G ℓ).2.1, fun ℓ =>
        LayerMaps.inside_of_changeReads (hdetG _) (hf ℓ (G ℓ.castSucc)),
      Prod.ext rfl (Prod.ext (funext fun ℓ =>
        Prod.ext (LayerMaps.changeReads_inv (hdetG _) _).symm rfl) rfl)⟩
  · exact Entries.fixed_net.2 ⟨fixed_topEntries_rdc χ hfix₀, Entries.fixed_pi.2 fun ℓ =>
      Entries.fixed_prod.2 ⟨hR' ℓ _, hfix ℓ (G ℓ.castSucc)⟩, Entries.fixed_none _⟩

end LinearHybrid
