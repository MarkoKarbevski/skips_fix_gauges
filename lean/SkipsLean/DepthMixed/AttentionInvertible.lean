import SkipsLean.Network.AttentionAnalytic
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# The derivative of an attention block is invertible at some hidden state

The condition (R3) of the dimension paper for an attention block. With more than two tokens and
heads of width `1`, no real queries and keys make every token give almost all its weight to itself.
The proof takes the same score matrix `e eᵀ` in every head, for one basis vector `e`, and a hidden
state whose column `e` has positive entries that are far apart and whose other columns vanish. The
derivative then acts on each column by its own matrix, and each of these is diagonally dominant up
to diagonal factors.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d : Type*} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### The proof, with real weights

All heads get the scores `h_{te} h_{se}` for one column `e`, and the products `W_V W_O` add up to
`1`, so the block is `h ↦ P(h) h`. At a hidden state whose only nonzero column is `x` in place `e`,
the derivative acts on every column `j ≠ e` as `P`, and on the column `e` as a `T × T` matrix with
the entries `P_{ts} (1 + x_t (x_s - m_t))`, plus the variance of the `x_s` under the weights of
token `t` on the diagonal. As `exp (x_t x_s) = exp (x_t²/2) exp (-(x_t - x_s)²/2) exp (x_s²/2)`,
both matrices are diagonally dominant, up to diagonal factors, when the `x_t` are positive, each at
least twice every smaller one, and far apart. -/

/-- Helper: the diagonal entry. With weights `W_r ≥ 0`, `W_t = 1`, the mean `m` of the `x_r` and
numbers `x_r` that are at most `x_t` or at least `2 x_t`,
`x_t (x_t - m) + ∑_r W_r x_r (x_r - m) ≥ 0`: with `g_r = x_r - x_t` it is at least
`(∑_r W_r)⁻¹ ∑_r W_r g_r (g_r - x_t)`, by the inequality of Cauchy and Schwarz. -/
private theorem one_le_diag_inv [DecidableEq T] (W x : T → ℝ) (t : T) (m : ℝ)
    (hW : ∀ r, 0 ≤ W r) (hWt : W t = 1) (hm : (∑ r, W r) * m = ∑ r, W r * x r)
    (hx : ∀ r, x r ≤ x t ∨ 2 * x t ≤ x r) (hxt : 0 ≤ x t) :
    1 ≤ 1 + x t * (x t - m) + ∑ r, W r * (x r * (x r - m)) := by
  -- the sums of `W`, `W g` and `W g²`
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ r, W r := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ r, W r * (x r - x t) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ r, W r * (x r - x t) ^ 2 := ⟨_, rfl⟩
  have hA' : A = 1 + ∑ r ∈ Finset.univ.erase t, W r := by
    rw [hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), hWt]
  have hB' : B = ∑ r ∈ Finset.univ.erase t, W r * (x r - x t) := by
    rw [hB, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), sub_self, mul_zero, zero_add]
  have hD' : D = ∑ r ∈ Finset.univ.erase t, W r * (x r - x t) ^ 2 := by
    rw [hD, ← Finset.add_sum_erase _ _ (Finset.mem_univ t), sub_self]
    simp
  -- Cauchy and Schwarz over the `r ≠ t`
  have hCS : B ^ 2 ≤ (A - 1) * D := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ.erase t)
      (r := fun r => W r * (x r - x t)) (f := W) (g := fun r => W r * (x r - x t) ^ 2)
      (fun r _ => hW r) (fun r _ => mul_nonneg (hW r) (sq_nonneg _)) (fun r _ => le_of_eq (by ring))
    rw [← hB', ← hD'] at h
    rw [hA', add_sub_cancel_left]
    exact h
  have hA1 : 1 ≤ A := by
    rw [hA']
    linarith [Finset.sum_nonneg (s := Finset.univ.erase t) fun r _ => hW r]
  -- `∑_r W_r g_r (g_r - x_t) ≥ 0`, term by term
  have hpos : 0 ≤ D - x t * B := by
    rw [hD, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun r _ => ?_
    have e : W r * (x r - x t) ^ 2 - x t * (W r * (x r - x t))
        = W r * ((x r - x t) * (x r - 2 * x t)) := by ring
    rw [e]
    refine mul_nonneg (hW r) ?_
    rcases hx r with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have e1 : ∑ r, W r * x r = B + A * x t := by
    rw [hB, hA, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have e2 : ∑ r, W r * (x r * (x r - m)) = D + (2 * x t - m) * B + (x t ^ 2 - m * x t) * A := by
    rw [hD, hB, hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [← hA, e1] at hm
  rw [e2]
  -- the product with `A` is `(A - 1) D - B² + (D - x_t B)`
  have key : A * (x t * (x t - m) + (D + (2 * x t - m) * B + (x t ^ 2 - m * x t) * A))
      = ((A - 1) * D - B ^ 2) + (D - x t * B) := by
    linear_combination (-(x t) - B - A * x t) * hm
  have h0 : 0 ≤ x t * (x t - m) + (D + (2 * x t - m) * B + (x t ^ 2 - m * x t) * A) := by
    refine nonneg_of_mul_nonneg_right (a := A) ?_ (by linarith)
    rw [key]
    linarith
  linarith

/-- Helper: positive numbers `x_t`, each at least twice every smaller one, whose gaps are so large
that the number of tokens times `(1 + X²) exp(-M²/2)` is less than `1`, with a bound `X` of the
`x_t` and a bound `M` of the gaps. -/
private theorem exists_spread_inv (T : Type*) [Fintype T] :
    ∃ (x : T → ℝ) (X M : ℝ), (∀ t, 0 < x t) ∧ (∀ t, x t ≤ X) ∧
      (∀ t r, x r ≤ x t ∨ 2 * x t ≤ x r) ∧ (∀ t s, s ≠ t → M ≤ |x t - x s|) ∧ 0 ≤ M ∧
      (Fintype.card T : ℝ) * ((1 + X ^ 2) * Real.exp (-(M ^ 2) / 2)) < 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card T := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 ^ N := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  -- `M = 8 (N (1 + C²) + 1)`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 8 * (N * (1 + C ^ 2) + 1) := ⟨_, rfl⟩
  have hNC : 0 ≤ (N : ℝ) * (1 + C ^ 2) := by positivity
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by linarith
  let e := Fintype.equivFin T
  have hpow : ∀ {a b : ℕ}, a < b → 2 * (M * (2 : ℝ) ^ a) ≤ M * 2 ^ b := by
    intro a b hab
    have h : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ one_le_two hab
    have h' := mul_le_mul_of_nonneg_left h hM0.le
    rw [pow_succ] at h'
    linarith
  have hge : ∀ a : ℕ, M ≤ M * (2 : ℝ) ^ a := fun a =>
    le_mul_of_one_le_right hM0.le (one_le_pow₀ one_le_two)
  refine ⟨fun t => M * 2 ^ (e t : ℕ), M * C, M, fun t => by positivity, fun t => ?_,
    fun t r => ?_, fun t s hst => ?_, hM0.le, ?_⟩
  · rw [hC]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two ?_) hM0.le
    rw [hN]
    exact (e t).2.le
  · rcases lt_or_ge (e t : ℕ) (e r : ℕ) with h | h
    · exact Or.inr (hpow h)
    · exact Or.inl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) hM0.le)
  · have hne : (e s : ℕ) ≠ (e t : ℕ) := fun h => hst (e.injective (Fin.ext h))
    show M ≤ |M * 2 ^ (e t : ℕ) - M * 2 ^ (e s : ℕ)|
    rcases lt_or_gt_of_ne hne with h | h
    · refine le_trans ?_ (le_abs_self _)
      linarith [hpow h, hge (e s)]
    · refine le_trans ?_ (neg_le_abs _)
      linarith [hpow h, hge (e t)]
  · -- `exp(M²/2) ≥ M⁴/8`
    have hexp : M ^ 4 / 8 ≤ Real.exp (M ^ 2 / 2) := by
      have h := Real.quadratic_le_exp_of_nonneg (x := M ^ 2 / 2) (by positivity)
      have h2 : 0 ≤ M ^ 2 / 2 := by positivity
      have e4 : (M ^ 2 / 2) ^ 2 / 2 = M ^ 4 / 8 := by ring
      rw [e4] at h
      linarith
    have hlt : (N : ℝ) * (1 + (M * C) ^ 2) < Real.exp (M ^ 2 / 2) := by
      refine lt_of_lt_of_le ?_ hexp
      have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      have h1 : (N : ℝ) * (1 + (M * C) ^ 2) ≤ M ^ 2 * (N * (1 + C ^ 2)) := by
        have : (N : ℝ) * 1 ≤ N * M ^ 2 := mul_le_mul_of_nonneg_left hM2 (Nat.cast_nonneg _)
        nlinarith
      have h2 : (N : ℝ) * (1 + C ^ 2) < M / 8 := by rw [hM]; linarith
      have h3 : M ^ 2 * (N * (1 + C ^ 2)) < M ^ 2 * (M / 8) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have h4 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      nlinarith
    rw [← hN, neg_div, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hlt

/-- Helper: a square matrix with diagonal entries at least `1` whose other entries are at most `δ`,
with `card T · δ < 1`, is injective (it is diagonally dominant). -/
private theorem eq_zero_of_dominant_inv [DecidableEq T] {A : Matrix T T ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : (Fintype.card T : ℝ) * δ < 1) (hdiag : ∀ t, 1 ≤ A t t)
    (hoff : ∀ t s, s ≠ t → |A t s| ≤ δ) {u : T → ℝ} (hu : A *ᵥ u = 0) : u = 0 := by
  have hdet : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun t => ?_
    refine lt_of_lt_of_le (lt_of_le_of_lt ?_ hc) ((hdiag t).trans (le_abs_self _))
    calc ∑ s ∈ Finset.univ.erase t, ‖A t s‖ ≤ ∑ _s ∈ Finset.univ.erase t, δ :=
          Finset.sum_le_sum fun s hs => hoff t s (Finset.ne_of_mem_erase hs)
      _ ≤ ∑ _s : T, δ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hδ
      _ = Fintype.card T * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hu

/-- The numerator `exp (x_t x_s)` of the weight of token `s` at token `t`, `0` where `t` does not
see `s`. -/
private noncomputable def expSee (sees : T → T → Prop) [DecidableRel sees] (x : T → ℝ) (t s : T) :
    ℝ :=
  if sees t s then Real.exp (x t * x s) else 0

omit [Fintype T] in
private theorem expSee_nonneg_inv (sees : T → T → Prop) [DecidableRel sees] (x : T → ℝ) (t s : T) :
    0 ≤ expSee sees x t s := by
  unfold expSee
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Helper: the matrix of the numbers `exp (x_t x_s)` is `exp (x_t²/2) exp (-(x_t - x_s)²/2)
exp (x_s²/2)`, and the middle factor is close to the identity: only `a = 0` is in the kernel. -/
private theorem eq_zero_of_expSee_inv [DecidableEq T] (sees : T → T → Prop) [DecidableRel sees]
    (hrefl : ∀ t, sees t t) {x : T → ℝ} {X M : ℝ}
    (hM : ∀ t s, s ≠ t → M ≤ |x t - x s|) (hM0 : 0 ≤ M)
    (hc : (Fintype.card T : ℝ) * ((1 + X ^ 2) * Real.exp (-(M ^ 2) / 2)) < 1) {a : T → ℝ}
    (h : ∀ t, ∑ s, expSee sees x t s * a s = 0) : a = 0 := by
  have hu := eq_zero_of_dominant_inv
    (A := Matrix.of fun t s => if sees t s then Real.exp (-(x t - x s) ^ 2 / 2) else 0)
    (δ := (1 + X ^ 2) * Real.exp (-(M ^ 2) / 2)) (by positivity) hc (fun t => ?_)
    (fun t s hst => ?_) (u := fun s => Real.exp (x s ^ 2 / 2) * a s) ?_
  · funext s
    exact (mul_eq_zero.1 (congrFun hu s)).resolve_left (Real.exp_pos _).ne'
  · simp [hrefl t]
  · -- off the diagonal: `exp (-(x_t - x_s)²/2) ≤ exp (-M²/2)`
    have h1 : Real.exp (-(x t - x s) ^ 2 / 2) ≤ Real.exp (-(M ^ 2) / 2) := by
      refine Real.exp_le_exp.2 ?_
      have h2 := pow_le_pow_left₀ hM0 (hM t s hst) 2
      rw [sq_abs] at h2
      linarith
    have h3 : Real.exp (-(M ^ 2) / 2) ≤ (1 + X ^ 2) * Real.exp (-(M ^ 2) / 2) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [sq_nonneg X])
    rw [Matrix.of_apply]
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      exact h1.trans h3
    · rw [abs_zero]
      positivity
  · funext t
    have e : ∀ s, (Matrix.of fun t s => if sees t s then Real.exp (-(x t - x s) ^ 2 / 2) else 0 :
        Matrix T T ℝ) t s * (Real.exp (x s ^ 2 / 2) * a s)
        = Real.exp (-(x t ^ 2 / 2)) * (expSee sees x t s * a s) := by
      intro s
      rw [Matrix.of_apply, expSee]
      split_ifs
      · rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      · ring
    show ∑ s, _ * _ = 0
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, h t, mul_zero]

/-- Helper: the derivative of the first coordinate. With the means `m_t` of the `x_s` under the
weights of token `t`, only `a = 0` satisfies
`∑_s exp (x_t x_s) (a_s + (x_t a_s + a_t x_s) (x_s - m_t)) = 0` for every `t`. -/
private theorem eq_zero_of_first_inv [DecidableEq T] (sees : T → T → Prop) [DecidableRel sees]
    (hrefl : ∀ t, sees t t) {x : T → ℝ} {X M : ℝ} (hx0 : ∀ t, 0 < x t) (hX : ∀ t, x t ≤ X)
    (hx2 : ∀ t r, x r ≤ x t ∨ 2 * x t ≤ x r)
    (hM : ∀ t s, s ≠ t → M ≤ |x t - x s|) (hM0 : 0 ≤ M)
    (hc : (Fintype.card T : ℝ) * ((1 + X ^ 2) * Real.exp (-(M ^ 2) / 2)) < 1) {m : T → ℝ}
    (hm : ∀ t, (∑ s, expSee sees x t s) * m t = ∑ s, expSee sees x t s * x s) {a : T → ℝ}
    (h : ∀ t, ∑ s, expSee sees x t s * (a s + (x t * a s + a t * x s) * (x s - m t)) = 0) :
    a = 0 := by
  have hD : ∀ t, 0 < ∑ s, expSee sees x t s := fun t =>
    Finset.sum_pos' (fun s _ => expSee_nonneg_inv sees x t s)
      ⟨t, Finset.mem_univ _, by rw [expSee]; simp only [hrefl t, ite_true]; exact Real.exp_pos _⟩
  -- the means lie in `[0, X]`
  have hm0 : ∀ t, 0 ≤ m t := fun t => by
    refine nonneg_of_mul_nonneg_right (a := ∑ s, expSee sees x t s) ?_ (hD t)
    rw [hm t]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (expSee_nonneg_inv sees x t s) (hx0 s).le
  have hmX : ∀ t, m t ≤ X := fun t => by
    refine le_of_mul_le_mul_left ?_ (hD t)
    rw [hm t, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hX s) (expSee_nonneg_inv sees x t s)
  -- the weights divided by the weight of token `t` itself
  let W : T → T → ℝ := fun t r => Real.exp (-(x t ^ 2)) * expSee sees x t r
  have hu := eq_zero_of_dominant_inv
    (A := Matrix.of fun t s =>
      (if sees t s then Real.exp (-(x t - x s) ^ 2 / 2) else 0) * (1 + x t * (x s - m t))
        + if s = t then ∑ r, W t r * (x r * (x r - m t)) else 0)
    (δ := (1 + X ^ 2) * Real.exp (-(M ^ 2) / 2)) (by positivity) hc (fun t => ?_)
    (fun t s hst => ?_) (u := fun s => Real.exp (x s ^ 2 / 2) * a s) ?_
  · funext s
    exact (mul_eq_zero.1 (congrFun hu s)).resolve_left (Real.exp_pos _).ne'
  · -- the diagonal
    have h1 := one_le_diag_inv (W t) x t (m t)
      (fun r => mul_nonneg (Real.exp_pos _).le (expSee_nonneg_inv sees x t r)) (by
        show Real.exp (-(x t ^ 2)) * expSee sees x t t = 1
        rw [expSee]
        simp only [hrefl t, ite_true]
        rw [← Real.exp_add, ← Real.exp_zero]
        congr 1
        ring) (by
        show (∑ r, Real.exp (-(x t ^ 2)) * expSee sees x t r) * m t
          = ∑ r, Real.exp (-(x t ^ 2)) * expSee sees x t r * x r
        rw [← Finset.mul_sum, mul_assoc, hm t, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring) (hx2 t) (hx0 t).le
    simp only [Matrix.of_apply, hrefl t, ite_true, sub_self]
    norm_num
    linarith
  · -- off the diagonal: `exp (-(x_t - x_s)²/2) ≤ exp (-M²/2)`, times a factor at most `1 + X²`
    have h1 : Real.exp (-(x t - x s) ^ 2 / 2) ≤ Real.exp (-(M ^ 2) / 2) := by
      refine Real.exp_le_exp.2 ?_
      have h2 := pow_le_pow_left₀ hM0 (hM t s hst) 2
      rw [sq_abs] at h2
      linarith
    have hX0 : 0 ≤ X := (hx0 t).le.trans (hX t)
    have h2 : |1 + x t * (x s - m t)| ≤ 1 + X ^ 2 := by
      have h3 : |x s - m t| ≤ X := abs_le.2 ⟨by linarith [hx0 s, hmX t], by linarith [hX s, hm0 t]⟩
      calc |1 + x t * (x s - m t)| ≤ |1| + |x t * (x s - m t)| := abs_add_le _ _
        _ = 1 + x t * |x s - m t| := by rw [abs_one, abs_mul, abs_of_pos (hx0 t)]
        _ ≤ 1 + X * X := by
            have := mul_le_mul (hX t) h3 (abs_nonneg _) hX0
            linarith
        _ = 1 + X ^ 2 := by ring
    rw [Matrix.of_apply]
    simp only [hst, ite_false, add_zero]
    split_ifs
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    · rw [zero_mul, abs_zero]
      positivity
  · funext t
    have e : ∀ s, (if sees t s then Real.exp (-(x t - x s) ^ 2 / 2) else 0)
          * (1 + x t * (x s - m t)) * (Real.exp (x s ^ 2 / 2) * a s)
        = Real.exp (-(x t ^ 2 / 2)) * (expSee sees x t s * (a s * (1 + x t * (x s - m t)))) := by
      intro s
      rw [expSee]
      split_ifs
      · have e1 : Real.exp (-(x t - x s) ^ 2 / 2) * Real.exp (x s ^ 2 / 2)
            = Real.exp (-(x t ^ 2 / 2)) * Real.exp (x t * x s) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination (1 + x t * (x s - m t)) * a s * e1
      · ring
    have e2 : Real.exp (-(x t ^ 2)) * Real.exp (x t ^ 2 / 2) = Real.exp (-(x t ^ 2 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    show ∑ s, (Matrix.of _ : Matrix T T ℝ) t s * _ = 0
    simp only [Matrix.of_apply, add_mul (_ * _)]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e3 : (∑ r, W t r * (x r * (x r - m t))) * (Real.exp (x t ^ 2 / 2) * a t)
        = Real.exp (-(x t ^ 2 / 2)) * ∑ r, expSee sees x t r * (a t * (x r * (x r - m t))) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      show Real.exp (-(x t ^ 2)) * expSee sees x t r * _ * _ = _
      linear_combination (expSee sees x t r * (x r * (x r - m t)) * a t) * e2
    rw [e3, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_eq_zero_of_right _ ((Finset.sum_congr rfl fun s _ => ?_).trans (h t))
    ring


/-- Helper: the attention map of one head with the scores `h_{te} h_{se}`. -/
private noncomputable def oneHead (sees : T → T → Prop) [DecidableRel sees] (e : d)
    (h : Matrix T d ℝ) : Matrix T d ℝ :=
  attnWeights sees (Matrix.of fun t s => h t e * h s e) * h

omit [DecidableEq d] in
private theorem differentiable_oneHead (sees : T → T → Prop) [DecidableRel sees] (e : d) :
    Differentiable ℝ (oneHead (T := T) (d := d) sees e) := by
  have hZ : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => (Matrix.of fun t s => h t e * h s e :
      Matrix T T ℝ)) Set.univ :=
    AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun s =>
      (analyticOnNhd_matrix_entry t e).mul (analyticOnNhd_matrix_entry s e)
  have hW := (analyticOnNhd_attnWeights (T := T) sees).comp hZ (Set.mapsTo_univ _ _)
  have h : AnalyticOnNhd ℝ (oneHead (T := T) (d := d) sees e) Set.univ := by
    show AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => fun t => fun j =>
      ∑ s, attnWeights sees (Matrix.of fun t s => h t e * h s e) t s * h s j) Set.univ
    refine AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun j =>
      Finset.analyticOnNhd_fun_sum _ fun s _ => ?_
    have h1 := (analyticOnNhd_matrix_entry (m := T) (n := T) t s).comp hW (Set.mapsTo_univ _ _)
    exact h1.mul (analyticOnNhd_matrix_entry s j)
  exact fun h' => (h h' (Set.mem_univ _)).differentiableAt

omit [Fintype d] [DecidableEq d] in
/-- Helper: an entry of the output times the denominator of the softmax. -/
private theorem oneHead_mul_den (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t)
    (e : d) (h : Matrix T d ℝ) (t : T) (j : d) :
    oneHead sees e h t j * ∑ s, expSee sees (fun t => h t e) t s
      = ∑ s, expSee sees (fun t => h t e) t s * h s j := by
  have hD : 0 < ∑ s, expSee sees (fun t => h t e) t s :=
    Finset.sum_pos' (fun s _ => expSee_nonneg_inv sees _ t s)
      ⟨t, Finset.mem_univ _, by rw [expSee]; simp only [hrefl t, ite_true]; exact Real.exp_pos _⟩
  show (∑ s, attnWeights sees (Matrix.of fun t s => h t e * h s e) t s * h s j) * _ = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : attnWeights sees (Matrix.of fun t s => h t e * h s e) t s
      = expSee sees (fun t => h t e) t s / ∑ s, expSee sees (fun t => h t e) t s := by
    simp only [attnWeights, Matrix.of_apply, expSee]
    split_ifs
    · rfl
    · rw [zero_div]
  rw [h1, mul_right_comm, div_mul_cancel₀ _ hD.ne']

omit [DecidableEq d] in
/-- Helper: if the derivative of the head along `v` vanishes, then for every token `t` and every
column `j` the derivatives of the numerator and of the denominator satisfy `N' = F_{tj} D'`. -/
private theorem deriv_num_inv (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t)
    (e : d) (n v : Matrix T d ℝ) (hv : fderiv ℝ (oneHead sees e) n v = 0) (t : T) (j : d) :
    ∑ s, expSee sees (fun t => n t e) t s
        * ((n t e * v s e + v t e * n s e) * n s j + v s j)
      = oneHead sees e n t j
        * ∑ s, expSee sees (fun t => n t e) t s * (n t e * v s e + v t e * n s e) := by
  -- the line `τ ↦ n + τ v`
  have hline : HasDerivAt (fun τ : ℝ => n + τ • v) v 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add n
    rw [one_smul] at h1
    exact h1
  have h0 : n = n + (0 : ℝ) • v := by rw [zero_smul, add_zero]
  have hF := ((differentiable_oneHead sees e) n).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0
  have hF1 : HasDerivAt (fun τ : ℝ => oneHead sees e (n + τ • v) t j) 0 0 := by
    have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hF t) j
    exact h1.congr_deriv (congrFun (congrFun hv t) j)
  have hent : ∀ s i, HasDerivAt (fun τ : ℝ => (n + τ • v) s i) (v s i) 0 := by
    intro s i
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (v s i)).const_add (n s i)
    rw [one_mul] at h1
    exact h1
  have hval : ∀ s i, (n + (0 : ℝ) • v) s i = n s i := fun s i => by rw [← h0]
  -- the numerators of the weights
  have hE : ∀ s, HasDerivAt (fun τ : ℝ => expSee sees (fun t => (n + τ • v) t e) t s)
      (expSee sees (fun t => n t e) t s * (n t e * v s e + v t e * n s e)) 0 := by
    intro s
    unfold expSee
    by_cases hs : sees t s
    · simp only [hs, ite_true]
      have h1 := ((hent t e).fun_mul (hent s e)).exp
      refine h1.congr_deriv ?_
      rw [hval, hval]
      ring
    · simp only [hs, ite_false, zero_mul]
      exact hasDerivAt_const _ _
  have hD : HasDerivAt (fun τ : ℝ => ∑ s, expSee sees (fun t => (n + τ • v) t e) t s)
      (∑ s, expSee sees (fun t => n t e) t s * (n t e * v s e + v t e * n s e)) 0 :=
    HasDerivAt.fun_sum fun s _ => hE s
  have hN : HasDerivAt
      (fun τ : ℝ => ∑ s, expSee sees (fun t => (n + τ • v) t e) t s * (n + τ • v) s j)
      (∑ s, expSee sees (fun t => n t e) t s
        * ((n t e * v s e + v t e * n s e) * n s j + v s j)) 0 := by
    refine HasDerivAt.fun_sum fun s _ => ((hE s).fun_mul (hent s j)).congr_deriv ?_
    simp only [hval]
    ring
  have hP := hF1.fun_mul hD
  have hfun : (fun τ : ℝ => oneHead sees e (n + τ • v) t j
      * ∑ s, expSee sees (fun t => (n + τ • v) t e) t s)
      = fun τ : ℝ => ∑ s, expSee sees (fun t => (n + τ • v) t e) t s * (n + τ • v) s j :=
    funext fun τ => oneHead_mul_den sees hrefl e _ t j
  rw [hfun] at hP
  have h2 := hN.unique hP
  rw [h2, zero_mul, zero_add, ← h0]

/-- Helper: at the hidden state whose column `e` is `x` and whose other columns vanish, with
positive, far apart `x_t`, the derivative of the head is injective. -/
private theorem injective_fderiv_oneHead (sees : T → T → Prop) [DecidableRel sees]
    (hrefl : ∀ t, sees t t) (e : d) :
    ∃ n : Matrix T d ℝ, Function.Injective (fderiv ℝ (oneHead sees e) n) := by
  classical
  obtain ⟨x, X, M, hx0, hX, hx2, hM, hM0, hc⟩ := exists_spread_inv T
  obtain ⟨n, hn⟩ : ∃ n : Matrix T d ℝ, n = Matrix.of fun t j => if j = e then x t else 0 :=
    ⟨_, rfl⟩
  have hne : ∀ t, n t e = x t := fun t => by rw [hn, Matrix.of_apply]; simp only [ite_true]
  have hnj : ∀ t j, j ≠ e → n t j = 0 := fun t j hj => by
    rw [hn, Matrix.of_apply]; simp only [hj, ite_false]
  refine ⟨n, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have hx : (fun t => n t e) = x := funext hne
  -- the columns `j ≠ e`
  have hj : ∀ j, j ≠ e → (fun s => v s j) = 0 := fun j hj => by
    refine eq_zero_of_expSee_inv sees hrefl hM hM0 hc fun t => ?_
    have h1 := deriv_num_inv sees hrefl e n v hv t j
    have h2 := oneHead_mul_den sees hrefl e n t j
    simp only [hx, hnj _ j hj, mul_zero, Finset.sum_const_zero, zero_add] at h1 h2
    have hD : 0 < ∑ s, expSee sees x t s :=
      Finset.sum_pos' (fun s _ => expSee_nonneg_inv sees _ t s)
        ⟨t, Finset.mem_univ _, by rw [expSee]; simp only [hrefl t, ite_true]; exact Real.exp_pos _⟩
    rw [(mul_eq_zero.1 h2).resolve_right hD.ne', zero_mul] at h1
    exact h1
  -- the column `e`
  have he : (fun s => v s e) = 0 := by
    refine eq_zero_of_first_inv sees hrefl hx0 hX hx2 hM hM0 hc
      (m := fun t => oneHead sees e n t e) (fun t => ?_) fun t => ?_
    · have h2 := oneHead_mul_den sees hrefl e n t e
      simp only [hne] at h2
      rw [mul_comm]
      exact h2
    · have h1 := deriv_num_inv sees hrefl e n v hv t e
      simp only [hne] at h1
      rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib] at h1
      refine (Finset.sum_congr rfl fun s _ => ?_).trans h1
      ring
  ext t j
  by_cases h : j = e
  · rw [h]
    exact congrFun he t
  · exact congrFun (hj j h) t

/-- **An attention block with an invertible derivative.** Let `d ≥ 2`, let the heads have total
width at least `d`, and let every token see itself. Then there are weights and a hidden state at
which the derivative of the attention block is injective. -/
theorem exists_injective_fderiv_attentionBlock (sees : T → T → Prop) [DecidableRel sees]
    (hrefl : ∀ t, sees t t) (H dh : Type) [Fintype H] [Fintype dh] (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∃ (WQ WK WV : H → Matrix d dh ℝ) (WO : H → Matrix dh d ℝ) (n : Matrix T d ℝ),
      Function.Injective (fderiv ℝ (attentionBlock sees WQ WK WV WO) n) := by
  classical
  -- a column `e` of the hidden state and a column `k₀` of the heads
  obtain ⟨e⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hdh : 0 < Fintype.card dh := Nat.pos_of_ne_zero fun h => by rw [h] at hW; omega
  obtain ⟨k₀⟩ : Nonempty dh := Fintype.card_pos_iff.1 hdh
  -- `d` embeds in the pairs (head, column)
  obtain ⟨f⟩ : Nonempty (d ↪ H × dh) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod]; exact hW)
  obtain ⟨n, hn⟩ := injective_fderiv_oneHead (T := T) (d := d) sees hrefl e
  let WV : H → Matrix d dh ℝ := fun i => Matrix.of fun a k => if f a = (i, k) then 1 else 0
  refine ⟨fun _ => Matrix.single e k₀ (Real.sqrt (Fintype.card dh)),
    fun _ => Matrix.single e k₀ 1, WV, fun i => (WV i)ᵀ, n, ?_⟩
  -- the products `W_V W_O` add up to `1`
  have hsum : ∑ i, WV i * (WV i)ᵀ = 1 := by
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
  -- the scores of every head are `h_{te} h_{se}`
  have hs : Real.sqrt (Fintype.card dh) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hdh)).ne'
  have hblock : attentionBlock sees (fun _ : H => Matrix.single e k₀ (Real.sqrt (Fintype.card dh)))
      (fun _ => Matrix.single e k₀ 1) WV (fun i => (WV i)ᵀ) = oneHead (T := T) sees e := by
    funext h
    have hscore : h * ((Real.sqrt (Fintype.card dh))⁻¹ • (Matrix.single e k₀
        (Real.sqrt (Fintype.card dh)) * (Matrix.single e k₀ (1 : ℝ))ᵀ)) * hᵀ
        = Matrix.of fun t s => h t e * h s e := by
      rw [Matrix.transpose_single, Matrix.single_mul_single_same, Matrix.smul_single, mul_one,
        smul_eq_mul, inv_mul_cancel₀ hs]
      ext t s
      rw [Matrix.mul_apply, Finset.sum_eq_single e]
      · rw [Matrix.mul_single_apply_same, mul_one]
        rfl
      · intro j _ hj
        rw [Matrix.mul_single_apply_of_ne (hbj := hj), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    unfold attentionBlock attnHeads
    simp only [hscore]
    rw [← Matrix.mul_sum, hsum, Matrix.mul_one]
    rfl
  rw [hblock]
  exact hn

end Skips
