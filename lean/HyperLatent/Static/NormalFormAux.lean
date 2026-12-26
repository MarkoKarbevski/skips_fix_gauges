import HyperLatent.Networks.StaticRank
import HyperLatent.General.Generic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The normal form of a connection family

Helpers for `HyperLatent/Static/NormalForm.lean`; paper, Appendix E, "Static hyper-connections".

The function of the network depends on the connections only through the numbers `C_kj`, `j ≤ k`
(equation (13)). So the rows and columns of the normal form are read off the numbers `C_kj` here,
and the changes of basis of the paper do not occur. The family is a function `C : ℕ → ℕ → ℝ`, row
`L` is the readout, column `0` the embedding, and `m` is the number of the active streams.

* `rowNf`: the rows. The first `m` columns are `𝟏` and unit vectors (steps 1 and 2), so the entries
  of a row are quotients `C_kj / C_Lj`, and its sum is `n C_k0 / C_L0`.
* `colNf`: the columns `j ≥ m` (step 3), solved from the last rows by Cramer's rule.
* `GoodNf`: the conditions on `C`; `exists_normalForm_of_good`: under them `C_kj = lam_j a_k b_j`.
* `IsRatAt x₀ f`: `f` is a quotient of analytic functions, with a denominator that does not vanish
  at `x₀`. If `f x₀ ≠ 0`, then `f` does not vanish at generic points (`IsRatAt.generically`).
* `exampleNf`: connections that satisfy the conditions; their square matrices are transposed
  Vandermonde matrices.
* `exists_span_of_det`: the columns `j ≥ n` of `C` are combinations of the first `n` columns, on the
  rows `k ≥ j`.
* `generically_goodNf`: the family `C` of generic connections satisfies the conditions.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {n m L : ℕ} {C : ℕ → ℕ → ℝ}

/-! ### The rows and the columns of the normal form -/

/-- **The row `k` of the normal form,** read off the family `C`: with `p = min k (m - 1)`, the
entries before `p` are `C_kj / C_Lj` for the columns `j = 1, …, p`, the entry `p` makes the sum of
the row equal to `n C_k0 / C_L0`, and the others are `0`. -/
noncomputable def rowNf (n m L : ℕ) (C : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  if i < min k (m - 1) then C k (i + 1) / C L (i + 1)
  else if i = min k (m - 1) then
    n * C k 0 / C L 0 - ∑ t ∈ Finset.range (min k (m - 1)), C k (t + 1) / C L (t + 1)
  else 0

/-- The rows of the normal form, with the row `𝟏^⊤` of the readout in the place `L`. -/
noncomputable def readNf (n m L : ℕ) (C : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  if k = L then 1 else rowNf n m L C k i

/-- The first `s` entries of the last `s` rows, from the row of the readout upwards. -/
noncomputable def tailNf (n m L : ℕ) (C : ℕ → ℕ → ℝ) (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun r t => readNf n m L C (L - r) t

/-- The number of the entries of the column `j ≥ m` that need not be zero. -/
def widthNf (m L j : ℕ) : ℕ := min m (L + 1 - j)

/-- **The column `j ≥ m` of the normal form,** before the rescaling: it has the products `C_kj` with
the last rows, by Cramer's rule. -/
noncomputable def solNf (n m L : ℕ) (C : ℕ → ℕ → ℝ) (j : ℕ) : Fin (widthNf m L j) → ℝ :=
  (tailNf n m L C (widthNf m L j)).det⁻¹ •
    Matrix.cramer (tailNf n m L C (widthNf m L j)) fun r => C (L - r) j

/-- The same column with zeros after its last entry. -/
noncomputable def colNf (n m L : ℕ) (C : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  if h : i < widthNf m L j then solNf n m L C j ⟨i, h⟩ else 0

/-- **The conditions on the family `C`** under which it has a normal form: some numbers do not
vanish, and every column `j ≥ n` is below the diagonal a combination of the first `n` columns. -/
structure GoodNf (n m L : ℕ) (C : ℕ → ℕ → ℝ) : Prop where
  /-- the last row does not vanish in the first `m` columns -/
  last : ∀ j < m, C L j ≠ 0
  /-- the square matrices of the last rows are invertible -/
  det : ∀ s, 0 < s → s ≤ m → (tailNf n m L C s).det ≠ 0
  /-- the first entries of the columns `j ≥ m` do not vanish -/
  first : ∀ j, m ≤ j → j ≤ L → ∀ h : 0 < widthNf m L j,
    ((tailNf n m L C (widthNf m L j)).updateCol ⟨0, h⟩ fun r => C (L - r) j).det ≠ 0
  /-- the first entries of the rows do not vanish -/
  row : ∀ k < L, rowNf n m L C k 0 ≠ 0
  /-- the columns `j ≥ n` -/
  span : ∀ j, n ≤ j → j ≤ L → ∃ x : ℕ → ℝ, ∀ k, j ≤ k → k ≤ L →
    C k j = ∑ i ∈ Finset.range n, x i * C k i

/-- The zeros of the rows. -/
theorem rowNf_eq_zero (hm : 0 < m) {k i : ℕ} (h : k < i ∨ m ≤ i) : rowNf n m L C k i = 0 := by
  unfold rowNf
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The sum of a row is `n C_k0 / C_L0`. -/
theorem sum_rowNf (hm : 0 < m) (hmn : m ≤ n) (k : ℕ) :
    ∑ i ∈ Finset.range n, rowNf n m L C k i = n * C k 0 / C L 0 := by
  have hsub : Finset.range (min k (m - 1) + 1) ⊆ Finset.range n :=
    Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub fun i _ hi => by
    rw [Finset.mem_range] at hi
    unfold rowNf
    rw [ite_eq_right (by omega), ite_eq_right (by omega)], Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range (min k (m - 1)), rowNf n m L C k i
      = ∑ i ∈ Finset.range (min k (m - 1)), C k (i + 1) / C L (i + 1) :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)
  have h2 : rowNf n m L C k (min k (m - 1)) = n * C k 0 / C L 0
      - ∑ t ∈ Finset.range (min k (m - 1)), C k (t + 1) / C L (t + 1) := by
    unfold rowNf
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  rw [h1, h2]
  ring

/-- The first `m` columns of the normal form: `𝟏`, and the unit vector at `j - 1` for `j ≥ 1`. -/
def unitNf (j i : ℕ) : ℝ := if j = 0 then 1 else if i + 1 = j then 1 else 0

/-- The numbers that multiply the first `m` columns. -/
noncomputable def lamNf (n L : ℕ) (C : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then C L 0 / n else C L j

/-- **The first `m` columns of `C`** are products of the rows with `𝟏` and with unit vectors. -/
theorem eq_unitNf (hm : 0 < m) (hmn : m ≤ n) (hC : GoodNf n m L C) {j k : ℕ} (hj : j < m)
    (hjk : j ≤ k) :
    C k j = lamNf n L C j * ∑ i ∈ Finset.range n, readNf n m L C k i * unitNf j i := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL := hC.last j hj
  unfold lamNf unitNf readNf
  by_cases h0 : j = 0
  · -- the column of the embedding: the sum of the row
    subst h0
    simp only [ite_true, mul_one]
    split_ifs with hk
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hk, div_mul_cancel₀ _ hn]
    · rw [sum_rowNf hm hmn]
      field_simp
  · -- a unit vector: one entry of the row
    simp only [ite_eq_right h0]
    rw [Finset.sum_eq_single (j - 1)]
    · rw [ite_eq_left (by omega : j - 1 + 1 = j), mul_one]
      split_ifs with hk
      · rw [hk, mul_one]
      · unfold rowNf
        rw [ite_eq_left (by omega), Nat.sub_add_cancel (by omega), mul_div_cancel₀ _ hL]
    · intro i _ hi
      rw [ite_eq_right (by omega : ¬ i + 1 = j), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h

/-- Cramer's rule: the column has the products `C_kj` with the last rows. -/
theorem tailNf_mulVec_solNf (j : ℕ) (hdet : (tailNf n m L C (widthNf m L j)).det ≠ 0) :
    tailNf n m L C (widthNf m L j) *ᵥ solNf n m L C j
      = fun r : Fin (widthNf m L j) => C (L - r) j := by
  unfold solNf
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- A sum over the streams, for a column with zeros after its first entries. -/
theorem sum_mul_colNf (hmn : m ≤ n) (f : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range n, f i * colNf n m L C j i
      = ∑ t : Fin (widthNf m L j), f t * solNf n m L C j t := by
  have hw : widthNf m L j ≤ n := (min_le_left _ _).trans hmn
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hw) fun i _ hi => by
    rw [Finset.mem_range] at hi
    rw [colNf, dite_eq_right hi, mul_zero], ← Fin.sum_univ_eq_sum_range
      (fun i => f i * colNf n m L C j i)]
  exact Finset.sum_congr rfl fun t _ => by rw [colNf, dite_eq_left t.isLt]

/-- The same for the last rows, in the numbering from above. -/
theorem sum_readNf_colNf_of_last (hmn : m ≤ n) {j k : ℕ}
    (hdet : (tailNf n m L C (widthNf m L j)).det ≠ 0) (hk : L < k + widthNf m L j) (hkL : k ≤ L) :
    ∑ i ∈ Finset.range n, readNf n m L C k i * colNf n m L C j i = C k j := by
  rw [sum_mul_colNf hmn]
  have h := congrFun (tailNf_mulVec_solNf j hdet) ⟨L - k, by omega⟩
  have hk' : L - (L - k) = k := by omega
  simp only [Matrix.mulVec, dotProduct, tailNf, Matrix.of_apply, hk'] at h
  exact h

/-- **The columns `j ≥ m` of `C`.** If there are more rows below the diagonal than unknowns, then
`m = n`, and the column is a combination of the first `n` columns. So some vector has all the
products `C_kj` with the rows, and this vector is the column, as the last `n` rows determine it. -/
theorem sum_readNf_colNf (hm : 0 < m) (hmn : m ≤ n) (hnm : m < n → L + 1 ≤ 2 * m)
    (hC : GoodNf n m L C) {j k : ℕ} (hj : m ≤ j) (hjk : j ≤ k) (hkL : k ≤ L) :
    ∑ i ∈ Finset.range n, readNf n m L C k i * colNf n m L C j i = C k j := by
  have hdet := hC.det (widthNf m L j) (by unfold widthNf; omega) (min_le_left _ _)
  by_cases hk : L < k + widthNf m L j
  · exact sum_readNf_colNf_of_last hmn hdet hk hkL
  have hw : widthNf m L j = m := by unfold widthNf at hk ⊢; omega
  obtain rfl : m = n := by unfold widthNf at hk; omega
  obtain ⟨x, hx⟩ := hC.span j hj (hjk.trans hkL)
  -- a vector with all the products
  let y : ℕ → ℝ := fun i => ∑ l ∈ Finset.range m, x l * lamNf m L C l * unitNf l i
  have hy : ∀ k', j ≤ k' → k' ≤ L →
      ∑ i ∈ Finset.range m, readNf m m L C k' i * y i = C k' j := by
    intro k' h1 h2
    rw [hx k' h1 h2]
    simp only [y, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [eq_unitNf hm le_rfl hC hl (by omega : l ≤ k'), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- it is the column
  have hsol : (fun t : Fin (widthNf m L j) => y t) = solNf m m L C j := by
    refine Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)) ?_
    rw [tailNf_mulVec_solNf j hdet]
    funext r
    have hr := r.isLt
    simp only [Matrix.mulVec, dotProduct, tailNf, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => readNf m m L C (L - r) i * y i)]
    exact (congrArg (fun w => ∑ i ∈ Finset.range w, readNf m m L C (L - r) i * y i) hw).trans
      (hy (L - r) (by omega) (by omega))
  rw [sum_mul_colNf le_rfl, ← hsol,
    Fin.sum_univ_eq_sum_range (fun i => readNf m m L C k i * y i), hw]
  exact hy k hjk hkL

/-- **The normal form of a family `C`** that satisfies the conditions: rows `a` and columns `b` with
the zeros and the ones of the normal form, and nonzero numbers `lam`, such that
`C_kj = lam_j a_k b_j` below the diagonal, where `a_L = 𝟏^⊤` and `b_0 = 𝟏`. -/
theorem exists_normalForm_of_good (hm : 0 < m) (hmn : m ≤ n) (hnm : m < n → L + 1 ≤ 2 * m)
    (hC : GoodNf n m L C) :
    ∃ (a b : ℕ → ℕ → ℝ) (lam : ℕ → ℝ), (∀ j ≤ L, lam j ≠ 0)
      ∧ (∀ k i, k < i ∨ m ≤ i → a k i = 0) ∧ (∀ k < L, a k 0 ≠ 0)
      ∧ (∀ j i, 0 < j → j < m → b j i = if i + 1 = j then 1 else 0)
      ∧ (∀ j i, m ≤ j → L + 1 ≤ j + i ∨ m ≤ i → b j i = 0) ∧ (∀ j ≤ L, m ≤ j → b j 0 = 1)
      ∧ ∀ k j, j ≤ k → k ≤ L → C k j = lam j * ∑ i ∈ Finset.range n,
          (if k = L then 1 else a k i) * (if j = 0 then 1 else b j i) := by
  -- the first entry of the column `j ≥ m` is a quotient of two determinants
  have hfirst : ∀ j, m ≤ j → j ≤ L → colNf n m L C j 0 ≠ 0 := by
    intro j hj hjL
    have hw : 0 < widthNf m L j := by unfold widthNf; omega
    rw [colNf, dite_eq_left hw]
    exact mul_ne_zero (inv_ne_zero (hC.det _ hw (min_le_left _ _))) (hC.first j hj hjL hw)
  refine ⟨rowNf n m L C, fun j i => if j < m then unitNf j i
      else colNf n m L C j i / colNf n m L C j 0,
    fun j => if j < m then lamNf n L C j else colNf n m L C j 0, ?_,
    fun k i h => rowNf_eq_zero hm h, hC.row, ?_, ?_, ?_, ?_⟩
  · intro j hj
    dsimp only
    split_ifs with h
    · unfold lamNf
      split_ifs with h0
      · exact div_ne_zero (hC.last 0 hm) (Nat.cast_ne_zero.2 (by omega))
      · exact hC.last j h
    · exact hfirst j (not_lt.1 h) hj
  · intro j i h0 h
    dsimp only
    rw [ite_eq_left h, unitNf, ite_eq_right h0.ne']
  · intro j i h hi
    dsimp only
    rw [ite_eq_right (not_lt.2 h), colNf, dite_eq_right (by unfold widthNf; omega), zero_div]
  · intro j hj h
    dsimp only
    rw [ite_eq_right (not_lt.2 h), div_self (hfirst j h hj)]
  · intro k j hjk hkL
    dsimp only
    by_cases h : j < m
    · -- the first columns
      rw [ite_eq_left h]
      refine (eq_unitNf hm hmn hC h hjk).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
      congr 1
      by_cases h0 : j = 0
      · rw [ite_eq_left h0, h0, unitNf, ite_eq_left rfl]
      · rw [ite_eq_right h0, ite_eq_left h]
    · -- the other columns
      rw [ite_eq_right h]
      have h1 := sum_readNf_colNf hm hmn hnm hC (not_lt.1 h) hjk hkL
      have h2 := hfirst j (not_lt.1 h) (hjk.trans hkL)
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_right (by omega : ¬ j = 0), ite_eq_right h, readNf]
      field_simp

/-! ### Quotients of analytic functions -/

section Quotients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E} {f g : E → ℝ}

/-- **The function `f` is a quotient of analytic functions** whose denominator does not vanish at
`x₀`. -/
def IsRatAt (x₀ : E) (f : E → ℝ) : Prop :=
  ∃ q : E → ℝ, AnalyticOnNhd ℝ q Set.univ ∧ q x₀ ≠ 0 ∧ AnalyticOnNhd ℝ (fun x => q x * f x) Set.univ

namespace IsRatAt

/-- An analytic function is a quotient with the denominator `1`. -/
theorem of_analytic (hf : AnalyticOnNhd ℝ f Set.univ) : IsRatAt x₀ f :=
  ⟨fun _ => 1, analyticOnNhd_const, one_ne_zero, by simpa only [one_mul] using hf⟩

/-- Constants are such quotients. -/
theorem const (c : ℝ) : IsRatAt x₀ fun _ : E => c := of_analytic analyticOnNhd_const

/-- Products of such quotients. -/
theorem mul (hf : IsRatAt x₀ f) (hg : IsRatAt x₀ g) : IsRatAt x₀ fun x => f x * g x := by
  obtain ⟨p, hp, hp0, hpf⟩ := hf
  obtain ⟨q, hq, hq0, hqg⟩ := hg
  refine ⟨fun x => p x * q x, hp.mul hq, mul_ne_zero hp0 hq0, ?_⟩
  have h : (fun x => p x * q x * (f x * g x)) = fun x => p x * f x * (q x * g x) :=
    funext fun x => by ring
  rw [h]
  exact hpf.mul hqg

/-- Sums of such quotients. -/
theorem add (hf : IsRatAt x₀ f) (hg : IsRatAt x₀ g) : IsRatAt x₀ fun x => f x + g x := by
  obtain ⟨p, hp, hp0, hpf⟩ := hf
  obtain ⟨q, hq, hq0, hqg⟩ := hg
  refine ⟨fun x => p x * q x, hp.mul hq, mul_ne_zero hp0 hq0, ?_⟩
  have h : (fun x => p x * q x * (f x + g x)) = fun x => q x * (p x * f x) + p x * (q x * g x) :=
    funext fun x => by ring
  rw [h]
  exact (hq.mul hpf).add (hp.mul hqg)

/-- Differences of such quotients. -/
theorem sub (hf : IsRatAt x₀ f) (hg : IsRatAt x₀ g) : IsRatAt x₀ fun x => f x - g x := by
  have h : (fun x => f x - g x) = fun x => f x + -1 * g x := funext fun x => by ring
  rw [h]
  exact hf.add ((const (-1)).mul hg)

/-- The quotient by an analytic function that does not vanish at `x₀`; where it vanishes elsewhere,
the quotient is `0`. -/
theorem div (hf : IsRatAt x₀ f) (hg : AnalyticOnNhd ℝ g Set.univ) (h0 : g x₀ ≠ 0) :
    IsRatAt x₀ fun x => f x / g x := by
  have h1 : IsRatAt x₀ fun x => (g x)⁻¹ := by
    refine ⟨fun x => g x * g x, hg.mul hg, mul_ne_zero h0 h0, ?_⟩
    have h : (fun x => g x * g x * (g x)⁻¹) = g := funext fun x => mul_self_mul_inv (g x)
    rw [h]
    exact hg
  simpa only [div_eq_mul_inv] using hf.mul h1

/-- Finite sums of such quotients. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (h : ∀ i ∈ s, IsRatAt x₀ (f i)) :
    IsRatAt x₀ fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Finite products of such quotients. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (h : ∀ i ∈ s, IsRatAt x₀ (f i)) :
    IsRatAt x₀ fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The determinant of a matrix of such quotients. -/
theorem det {s : ℕ} {M : E → Fin s → Fin s → ℝ} (h : ∀ r t, IsRatAt x₀ fun x => M x r t) :
    IsRatAt x₀ fun x => (Matrix.of (M x)).det := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact sum _ fun σ _ => (const _).mul (prod _ fun i _ => h (σ i) i)

/-- **A quotient that does not vanish at `x₀` does not vanish at generic points.** -/
theorem generically (hf : IsRatAt x₀ f) (h0 : f x₀ ≠ 0) : Generically fun x => f x ≠ 0 := by
  obtain ⟨q, _, hq0, hqf⟩ := hf
  exact ⟨fun x => q x * f x, hqf, ⟨x₀, mul_ne_zero hq0 h0⟩, fun x hx => right_ne_zero_of_mul hx⟩

end IsRatAt

/-- Generic properties for finitely many numbers. -/
theorem generically_forall_lt {P : ℕ → E → Prop} (N : ℕ) (h : ∀ i < N, Generically (P i)) :
    Generically fun x => ∀ i < N, P i x :=
  (Generically.all fun i : Fin N => h i i.isLt).mono fun _ hx i hi => hx ⟨i, hi⟩

variable {F : E → ℕ → ℕ → ℝ}

/-- The entries of the rows are quotients of analytic functions of the parameters. -/
theorem isRatAt_rowNf (hm : 0 < m) (hF : ∀ k j, AnalyticOnNhd ℝ (fun x => F x k j) Set.univ)
    (h0 : ∀ j < m, F x₀ L j ≠ 0) (k i : ℕ) : IsRatAt x₀ fun x => rowNf n m L (F x) k i := by
  unfold rowNf
  have hq : ∀ t ∈ Finset.range (min k (m - 1)),
      IsRatAt x₀ fun x => F x k (t + 1) / F x L (t + 1) := fun t ht =>
    (IsRatAt.of_analytic (hF _ _)).div (hF _ _)
      (h0 _ (by have := Finset.mem_range.1 ht; omega))
  by_cases h1 : i < min k (m - 1)
  · simp only [ite_eq_left h1]
    exact hq i (Finset.mem_range.2 h1)
  · simp only [ite_eq_right h1]
    by_cases h2 : i = min k (m - 1)
    · simp only [ite_eq_left h2]
      exact (((IsRatAt.const _).mul (IsRatAt.of_analytic (hF _ _))).div (hF _ _) (h0 0 hm)).sub
        (IsRatAt.sum _ hq)
    · simp only [ite_eq_right h2]
      exact IsRatAt.const 0

/-- **The conditions for a normal form are generic,** if one point `x₀` satisfies those that say
that some number does not vanish, and the condition on the columns `j ≥ n` is generic. -/
theorem generically_good (hm : 0 < m) (hF : ∀ k j, AnalyticOnNhd ℝ (fun x => F x k j) Set.univ)
    (hlast : ∀ j < m, F x₀ L j ≠ 0) (hdet : ∀ s, 0 < s → s ≤ m → (tailNf n m L (F x₀) s).det ≠ 0)
    (hfirst : ∀ j, m ≤ j → j ≤ L → ∀ h : 0 < widthNf m L j,
      ((tailNf n m L (F x₀) (widthNf m L j)).updateCol ⟨0, h⟩ fun r => F x₀ (L - r) j).det ≠ 0)
    (hrow : ∀ k < L, rowNf n m L (F x₀) k 0 ≠ 0)
    (hspan : Generically fun x => ∀ j, n ≤ j → j ≤ L → ∃ y : ℕ → ℝ, ∀ k, j ≤ k → k ≤ L →
      F x k j = ∑ i ∈ Finset.range n, y i * F x k i) :
    Generically fun x => GoodNf n m L (F x) := by
  -- the entries of the square matrices are quotients
  have htail : ∀ k i, IsRatAt x₀ fun x => readNf n m L (F x) k i := by
    intro k i
    unfold readNf
    by_cases h : k = L
    · simp only [ite_eq_left h]
      exact IsRatAt.const 1
    · simp only [ite_eq_right h]
      exact isRatAt_rowNf hm hF hlast k i
  have h1 : Generically fun x => ∀ j < m, F x L j ≠ 0 :=
    generically_forall_lt m fun j hj => (IsRatAt.of_analytic (hF L j)).generically (hlast j hj)
  have h2 : Generically fun x => ∀ s < m + 1, 0 < s → (tailNf n m L (F x) s).det ≠ 0 := by
    refine generically_forall_lt (m + 1) fun s hs => ?_
    by_cases h : 0 < s
    · exact ((IsRatAt.det fun r t => htail (L - r) t).generically
        (hdet s h (Nat.lt_succ_iff.1 hs))).mono fun x hx _ => hx
    · exact Generically.of_forall fun x h' => absurd h' h
  have h3 : Generically fun x => ∀ j < L + 1, m ≤ j → ∀ h : 0 < widthNf m L j,
      ((tailNf n m L (F x) (widthNf m L j)).updateCol ⟨0, h⟩ fun r => F x (L - r) j).det ≠ 0 := by
    refine generically_forall_lt (L + 1) fun j hj => ?_
    by_cases h : m ≤ j ∧ 0 < widthNf m L j
    · refine (IsRatAt.generically (x₀ := x₀) (f := fun x => ((tailNf n m L (F x)
        (widthNf m L j)).updateCol ⟨0, h.2⟩ fun r => F x (L - r) j).det) ?_
        (hfirst j h.1 (Nat.lt_succ_iff.1 hj) h.2)).mono fun x hx _ _ => hx
      refine IsRatAt.det (M := fun x => (tailNf n m L (F x) (widthNf m L j)).updateCol ⟨0, h.2⟩
        fun r => F x (L - r) j) fun r t => ?_
      by_cases ht : t = ⟨0, h.2⟩
      · subst ht
        simp only [Matrix.updateCol_self]
        exact IsRatAt.of_analytic (hF _ _)
      · simp only [Matrix.updateCol_ne ht]
        exact htail (L - r) t
    · exact Generically.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ h
  have h4 : Generically fun x => ∀ k < L, rowNf n m L (F x) k 0 ≠ 0 :=
    generically_forall_lt L fun k hk => (isRatAt_rowNf hm hF hlast k 0).generically (hrow k hk)
  exact ((h1.and h2).and (h3.and (h4.and hspan))).mono fun x hx =>
    { last := hx.1.1
      det := fun s h0 hs => hx.1.2 s (Nat.lt_succ_iff.2 hs) h0
      first := fun j hj hjL => hx.2.1 j (Nat.lt_succ_iff.2 hjL) hj
      row := hx.2.2.1
      span := hx.2.2.2 }

end Quotients

/-! ### A family that satisfies the conditions -/

section Witness

variable (hm : 0 < m) (hmL : 2 * m ≤ L + 2) (hn : 0 < n) (h0 : C L 0 = n)
  (h1 : ∀ k < L, C k 0 = ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ (L - k))
  (h2 : ∀ k i, i + 1 < m → i + 1 ≤ k → k ≤ L → C k (i + 1) = ((i : ℝ) + 1) ^ (L - k))
include hm hmL hn h0 h1 h2

/-- **The rows of the example:** if the first `m` columns of `C` are those of the rows
`a_k = (1, 2^(L-k), …, m^(L-k))` and of the columns `𝟏` and unit vectors, the last rows of the
normal form are these rows. -/
theorem rowNf_example {k i : ℕ} (hk : k < L) (hmk : m ≤ k + 1) (hi : i < m) :
    rowNf n m L C k i = ((i : ℝ) + 1) ^ (L - k) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hp : min k (m - 1) = m - 1 := by omega
  have hq : ∀ t < m - 1, C k (t + 1) / C L (t + 1) = ((t : ℝ) + 1) ^ (L - k) := by
    intro t ht
    rw [h2 k t (by omega) (by omega) hk.le, h2 L t (by omega) (by omega) le_rfl, Nat.sub_self,
      pow_zero, div_one]
  unfold rowNf
  rw [hp]
  by_cases h : i < m - 1
  · rw [ite_eq_left h, hq i h]
  · obtain rfl : i = m - 1 := by omega
    rw [ite_eq_right h, ite_eq_left rfl, h0, h1 k hk, mul_div_cancel_left₀ _ hn',
      Finset.sum_congr rfl fun t ht => hq t (Finset.mem_range.1 ht)]
    have hsum := Finset.sum_range_succ (fun i : ℕ => ((i : ℝ) + 1) ^ (L - k)) (m - 1)
    rw [Nat.sub_add_cancel hm] at hsum
    rw [hsum, add_sub_cancel_left]

/-- **The square matrices of the example** are transposed Vandermonde matrices for `1, 2, …, s`. -/
theorem tailNf_example {s : ℕ} (hs : s ≤ m) :
    tailNf n m L C s = (Matrix.vandermonde fun t : Fin s => (t : ℝ) + 1)ᵀ := by
  ext r t
  have hr := r.isLt
  have ht := t.isLt
  rw [Matrix.transpose_apply, Matrix.vandermonde_apply, tailNf, Matrix.of_apply, readNf]
  by_cases h : (r : ℕ) = 0
  · rw [h, Nat.sub_zero, ite_eq_left rfl, pow_zero]
  · rw [ite_eq_right (by omega), rowNf_example hm hmL hn h0 h1 h2 (by omega) (by omega) (by omega)]
    congr 1
    omega

/-- They are invertible. -/
theorem det_tailNf_example {s : ℕ} (hs : s ≤ m) : (tailNf n m L C s).det ≠ 0 := by
  rw [tailNf_example hm hmL hn h0 h1 h2 hs, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]
  intro t t' h
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))

/-- If the entries of the columns `j ≥ m` are `1`, they are the first columns of these matrices. -/
theorem updateCol_example {j : ℕ} (h : 0 < widthNf m L j)
    (h3 : ∀ k, j ≤ k → k ≤ L → C k j = 1) :
    (tailNf n m L C (widthNf m L j)).updateCol ⟨0, h⟩ (fun r => C (L - r) j)
      = tailNf n m L C (widthNf m L j) := by
  have hc : (fun r : Fin (widthNf m L j) => C (L - r) j)
      = fun r => tailNf n m L C (widthNf m L j) r ⟨0, h⟩ := by
    funext r
    have hr := r.isLt
    have hw : widthNf m L j ≤ m := min_le_left _ _
    rw [tailNf_example hm hmL hn h0 h1 h2 hw, Matrix.transpose_apply,
      Matrix.vandermonde_apply, h3 (L - r) (by unfold widthNf at hr; omega) (by omega)]
    simp only [Nat.cast_zero, zero_add, one_pow]
  rw [hc, Matrix.updateCol_eq_self]

omit hmL in
/-- The first entries of the rows of the example do not vanish. -/
theorem rowNf_zero_example {k : ℕ} (hk : k < L) : rowNf n m L C k 0 ≠ 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  unfold rowNf
  by_cases h : 0 < min k (m - 1)
  · rw [ite_eq_left h, h2 k 0 (by omega) (by omega) hk.le, h2 L 0 (by omega) (by omega) le_rfl]
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, ne_eq, one_ne_zero, not_false_eq_true]
  · -- the entry is the sum of the row
    have hp : min k (m - 1) = 0 := by omega
    rw [ite_eq_right h, hp, ite_eq_left rfl, Finset.sum_range_zero, sub_zero, h0, h1 k hk,
      mul_div_cancel_left₀ _ hn']
    refine (Finset.sum_pos (fun i _ => by positivity) ⟨0, Finset.mem_range.2 hm⟩).ne'

end Witness

/-! ### The connections of the network -/

section Connections

/-- The family `C` with natural numbers as indices, `0` outside the places `j ≤ k ≤ L`. -/
def connNat (C : ConnIdx L → ℝ) (k j : ℕ) : ℝ :=
  if h : j ≤ k ∧ k ≤ L then C ⟨(⟨k, by omega⟩, ⟨j, by omega⟩), h.1⟩ else 0

/-- An entry of the family. -/
theorem connNat_apply (C : ConnIdx L → ℝ) {k j : Fin (L + 1)} (h : j ≤ k) :
    connNat C k j = C ⟨(k, j), h⟩ := by
  unfold connNat
  rw [dite_eq_left ⟨h, Nat.lt_succ_iff.1 k.isLt⟩]

/-- The products of the mixing matrices, one factor at a time. -/
private theorem mixing_succ_nfa (A : Fin L → Matrix (Fin n) (Fin n) ℝ) {j : Fin (L + 1)}
    {ℓ : Fin L} (h : j ≤ ℓ.castSucc) : mixing A j ℓ.succ = A ℓ * mixing A j ℓ.castSucc := by
  simp only [mixing, Fin.induction_succ, ite_eq_left h]

/-- The empty products are `1`. -/
private theorem mixing_of_le_nfa (A : Fin L → Matrix (Fin n) (Fin n) ℝ) {j k : Fin (L + 1)}
    (h : k ≤ j) : mixing A j k = 1 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    simp only [mixing, Fin.induction_succ,
      ite_eq_right (not_le.2 (lt_of_lt_of_le ℓ.castSucc_lt_succ h))]

/-- Two products in a row: `(A_k ⋯ A_{j+1}) (A_j ⋯ A_{i+1}) = A_k ⋯ A_{i+1}`. -/
theorem mixing_mul_mixing (A : Fin L → Matrix (Fin n) (Fin n) ℝ) {i j k : Fin (L + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) : mixing A j k * mixing A i j = mixing A i k := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl : j = 0 := Fin.le_zero_iff.1 hjk
    exact Matrix.one_mul _
  | succ ℓ ih =>
    rcases hjk.eq_or_lt with rfl | h
    · rw [mixing_of_le_nfa A le_rfl, Matrix.one_mul]
    · have h' : j ≤ ℓ.castSucc := Fin.le_castSucc_iff.2 h
      rw [mixing_succ_nfa A h', mixing_succ_nfa A (hij.trans h'), Matrix.mul_assoc, ih h']

/-- With `A_ℓ = 1` all products are `1`. -/
private theorem mixing_one_nfa (j k : Fin (L + 1)) :
    mixing (fun _ : Fin L => (1 : Matrix (Fin n) (Fin n) ℝ)) j k = 1 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    by_cases h : j ≤ ℓ.castSucc
    · rw [mixing_succ_nfa _ h, ih, Matrix.one_mul]
    · exact mixing_of_le_nfa _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))

/-- The entries of the products are polynomials in the connections. -/
private theorem contDiff_mixing_nfa (j k : Fin (L + 1)) (r s : Fin n) :
    ContDiff ℝ ⊤ fun c : StaticConn n L => mixing c.2.1 j k r s := by
  have h : ContDiff ℝ ⊤ fun A : Fin L → Fin n → Fin n → ℝ =>
      mixing (fun ℓ => Matrix.of (A ℓ)) j k r s := by
    induction k using Fin.induction generalizing r with
    | zero => exact contDiff_const
    | succ ℓ ih =>
      by_cases h : j ≤ ℓ.castSucc
      · simp only [mixing_succ_nfa _ h, Matrix.mul_apply, Matrix.of_apply]
        fun_prop
      · simp only [mixing_of_le_nfa _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))]
        exact contDiff_const
  exact h.comp (contDiff_fst.comp contDiff_snd)

/-- The columns `b_0, …, b_{n-1}`, carried to the hidden state `j`: the matrix with the columns
`A_j ⋯ A_{i+1} b_i`. -/
def headNf (hnL : n ≤ L + 1) (c : StaticConn n L) (j : Fin (L + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun t i => (mixing c.2.1 (Fin.castLE hnL i) j *ᵥ writeCols c.2.2 (Fin.castLE hnL i)) t

/-- **For generic connections these matrices are invertible:** for `A_ℓ = 1` and the columns
`b_j = (1, 2^j, …, n^j)`, they are the Vandermonde matrix for `1, …, n`. -/
theorem generically_det_headNf (hnL : n ≤ L + 1) (j : Fin (L + 1)) :
    Generically fun c : StaticConn n L => (headNf hnL c j).det ≠ 0 := by
  let c₀ : StaticConn n L := (0, fun _ => 1, fun ℓ t => ((t : ℝ) + 1) ^ ((ℓ : ℕ) + 1))
  refine IsRatAt.generically (x₀ := c₀) (IsRatAt.det fun t i => IsRatAt.of_analytic ?_) ?_
  · -- the entries are polynomials
    refine ContDiff.analyticOnNhd ?_
    have hb : ∀ s, ContDiff ℝ ⊤ fun c : StaticConn n L => writeCols c.2.2 (Fin.castLE hnL i) s := by
      intro s
      refine Fin.cases ?_ (fun ℓ => ?_) (Fin.castLE hnL i)
      · simp only [writeCols, Fin.cons_zero]
        exact contDiff_const
      · simp only [writeCols, Fin.cons_succ]
        fun_prop
    have h : ContDiff ℝ ⊤ fun c : StaticConn n L => ∑ s,
        mixing c.2.1 (Fin.castLE hnL i) j t s * writeCols c.2.2 (Fin.castLE hnL i) s :=
      ContDiff.sum fun s _ => (contDiff_mixing_nfa _ j t s).mul (hb s)
    exact h
  · have h : headNf hnL c₀ j = Matrix.vandermonde fun t : Fin n => (t : ℝ) + 1 := by
      ext t i
      rw [headNf, Matrix.of_apply, mixing_one_nfa, Matrix.one_mulVec, Matrix.vandermonde_apply]
      have hw : ∀ k : Fin (L + 1), writeCols c₀.2.2 k t = ((t : ℝ) + 1) ^ (k : ℕ) := by
        intro k
        refine Fin.cases ?_ (fun ℓ => ?_) k
        · rw [Fin.val_zero, pow_zero]
          rfl
        · rfl
      exact hw _
    show (headNf hnL c₀ j).det ≠ 0
    rw [h, Matrix.det_vandermonde_ne_zero_iff]
    intro t t' h
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))

/-- **If this matrix is invertible, the column `j` of `C` is on the rows `k ≥ j` a combination of
the first `n` columns:** the rows act on the hidden state `j`, where `b_j` is a combination of the
`A_j ⋯ A_{i+1} b_i`, `i < n`. -/
theorem exists_span_of_det (hnL : n ≤ L + 1) (c : StaticConn n L) {j : Fin (L + 1)} (hj : n ≤ j)
    (hdet : (headNf hnL c j).det ≠ 0) :
    ∃ y : ℕ → ℝ, ∀ k : ℕ, (j : ℕ) ≤ k → k ≤ L → connNat (staticConnFamily c) k j
      = ∑ i ∈ Finset.range n, y i * connNat (staticConnFamily c) k i := by
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)) (writeCols c.2.2 j)
  refine ⟨fun i => if h : i < n then x ⟨i, h⟩ else 0, fun k hjk hkL => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k' : Fin (L + 1), (k' : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
  have hjk' : j ≤ k := hjk
  -- the row `k`, carried back to the hidden state `j`
  set u := readRows c.1 k ᵥ* mixing c.2.1 j k with hu
  have h1 : connNat (staticConnFamily c) k j = u ⬝ᵥ writeCols c.2.2 j := by
    rw [connNat_apply _ hjk', hu, ← Matrix.dotProduct_mulVec]
    rfl
  have h2 : ∀ i : Fin n, connNat (staticConnFamily c) k i = u ⬝ᵥ fun t => headNf hnL c j t i := by
    intro i
    have hij : Fin.castLE hnL i ≤ j := by
      rw [Fin.le_def, Fin.val_castLE]
      omega
    have h := connNat_apply (staticConnFamily c) (hij.trans hjk')
    rw [Fin.val_castLE] at h
    rw [h, hu, ← Matrix.dotProduct_mulVec]
    show readRows c.1 k ⬝ᵥ (mixing c.2.1 _ k *ᵥ writeCols c.2.2 _) = _
    rw [← mixing_mul_mixing c.2.1 hij hjk', ← Matrix.mulVec_mulVec]
    rfl
  rw [h1, ← hx, ← Fin.sum_univ_eq_sum_range
    (fun i => (if h : i < n then x ⟨i, h⟩ else 0) * connNat (staticConnFamily c) k i)]
  simp only [Fin.is_lt, dite_true, Fin.eta, h2]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

/-- The family of connections with `A_ℓ = 1`: `C_kj = ∑_i (a_k)_i (b_j)_i`. -/
theorem connNat_one (a b : Fin L → Fin n → ℝ) {k j : Fin (L + 1)} (h : j ≤ k) :
    connNat (staticConnFamily ((a, fun _ => 1, b) : StaticConn n L)) k j
      = ∑ i, readRows a k i * writeCols b j i := by
  rw [connNat_apply _ h, staticConnFamily_one (a, b)]
  rfl

/-- **The connections of the example:** `a_k = (1, 2^(L-k), …, m^(L-k), 0, …, 0)`, `A_ℓ = 1`, and
the unit vectors `b_j` at `j - 1` for `1 ≤ j < m` and at `0` for `j ≥ m`. -/
noncomputable def exampleNf (n m L : ℕ) : StaticConn n L :=
  (fun ℓ i => if (i : ℕ) < m then ((i : ℝ) + 1) ^ (L - ℓ) else 0, fun _ => 1,
    fun ℓ i => if (i : ℕ) = (if (ℓ : ℕ) + 1 < m then (ℓ : ℕ) else 0) then 1 else 0)

/-- The corner of the example. -/
private theorem example_corner_nfa : connNat (staticConnFamily (exampleNf n m L)) L 0 = n := by
  have h := connNat_one (exampleNf n m L).1 (exampleNf n m L).2.2 (Fin.zero_le (Fin.last L))
  refine h.trans ?_
  simp only [readRows, Fin.snoc_last, writeCols, Fin.cons_zero, Pi.one_apply, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The first column of the example: the sums of the rows. -/
private theorem example_zero_nfa (hmn : m ≤ n) {k : ℕ} (hk : k < L) :
    connNat (staticConnFamily (exampleNf n m L)) k 0
      = ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ (L - k) := by
  have h := connNat_one (exampleNf n m L).1 (exampleNf n m L).2.2
    (Fin.zero_le (⟨k, hk⟩ : Fin L).castSucc)
  refine h.trans ?_
  simp only [readRows, Fin.snoc_castSucc, writeCols, Fin.cons_zero, Pi.one_apply, mul_one,
    exampleNf]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then ((i : ℝ) + 1) ^ (L - k) else 0),
    ← Finset.sum_subset (Finset.range_subset_range.2 hmn) fun i _ hi =>
      ite_eq_right fun h => hi (Finset.mem_range.2 h)]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)

/-- The other columns of the example: one entry of the rows. -/
private theorem example_succ_nfa (hm : 0 < m) (hmn : m ≤ n) {k j : ℕ} (hj : j + 1 ≤ k)
    (hk : k ≤ L) : connNat (staticConnFamily (exampleNf n m L)) k (j + 1)
      = (((if j + 1 < m then j else 0 : ℕ) : ℝ) + 1) ^ (L - k) := by
  obtain ⟨k, rfl⟩ : ∃ k' : Fin (L + 1), (k' : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
  have h := connNat_one (exampleNf n m L).1 (exampleNf n m L).2.2
    (k := k) (j := (⟨j, by omega⟩ : Fin L).succ) hj
  refine h.trans ?_
  set t : ℕ := if j + 1 < m then j else 0 with ht
  have htm : t < m := by rw [ht]; split_ifs <;> omega
  rw [Finset.sum_eq_single ⟨t, by omega⟩]
  · have hb : writeCols (exampleNf n m L).2.2 (⟨j, by omega⟩ : Fin L).succ ⟨t, by omega⟩ = 1 := by
      simp only [writeCols, Fin.cons_succ, exampleNf]
      exact ite_eq_left ht
    rw [hb, mul_one]
    clear h hb
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · simp only [readRows, Fin.snoc_last, Pi.one_apply, Fin.val_last, Nat.sub_self, pow_zero]
    · simp only [readRows, Fin.snoc_castSucc, exampleNf, Fin.val_castSucc]
      exact ite_eq_left htm
  · intro i _ hi
    have hb : writeCols (exampleNf n m L).2.2 (⟨j, by omega⟩ : Fin L).succ i = 0 := by
      simp only [writeCols, Fin.cons_succ, exampleNf]
      exact ite_eq_right fun h' => hi (Fin.ext (h'.trans ht.symm))
    rw [hb, mul_zero]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- **For generic connections the family `C` has a normal form.** -/
theorem generically_goodNf (hm : 0 < m) (hmn : m ≤ n) (hmL : 2 * m ≤ L + 2) :
    Generically fun c : StaticConn n L => GoodNf n m L (connNat (staticConnFamily c)) := by
  have h0 := example_corner_nfa (n := n) (m := m) (L := L)
  have h1 := fun k (hk : k < L) => example_zero_nfa (n := n) hmn hk
  have h2 : ∀ k i, i + 1 < m → i + 1 ≤ k → k ≤ L →
      connNat (staticConnFamily (exampleNf n m L)) k (i + 1) = ((i : ℝ) + 1) ^ (L - k) := by
    intro k i hi hik hk
    rw [example_succ_nfa hm hmn hik hk, ite_eq_left hi]
  have h3 : ∀ j, m ≤ j → ∀ k, j ≤ k → k ≤ L →
      connNat (staticConnFamily (exampleNf n m L)) k j = 1 := by
    intro j hj k hjk hk
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [example_succ_nfa hm hmn hjk hk, ite_eq_right (by omega), Nat.cast_zero, zero_add, one_pow]
  have hn : 0 < n := by omega
  refine generically_good (x₀ := exampleNf n m L) hm ?_ ?_ ?_ ?_ ?_ ?_
  · -- the entries are analytic
    intro k j
    unfold connNat
    by_cases h : j ≤ k ∧ k ≤ L
    · simp only [dite_eq_left h]
      exact fun c hc => (analyticAt_pi_iff.1 (analyticOnNhd_staticConnFamily c hc)) _
    · simp only [dite_eq_right h]
      exact analyticOnNhd_const
  · -- the last row is `n, 1, …, 1`
    intro j hj
    rcases j with _ | j
    · rw [h0]
      exact Nat.cast_ne_zero.2 hn.ne'
    · rw [h2 L j hj (by omega) le_rfl, Nat.sub_self, pow_zero]
      exact one_ne_zero
  · exact fun s _ hs => det_tailNf_example hm hmL hn h0 h1 h2 hs
  · intro j hj _ h
    rw [updateCol_example hm hmL hn h0 h1 h2 h (h3 j hj)]
    exact det_tailNf_example hm hmL hn h0 h1 h2 (min_le_left _ _)
  · exact fun k hk => rowNf_zero_example hm hn h0 h1 h2 hk
  · -- the columns `j ≥ n`
    by_cases hnL : n ≤ L + 1
    · refine (Generically.all fun j => generically_det_headNf hnL j).mono fun c hc j hj hjL => ?_
      exact exists_span_of_det hnL c (j := ⟨j, by omega⟩) hj (hc _)
    · exact Generically.of_forall fun c j hj hjL => absurd hjL (by omega)

end Connections

end HyperLatent
