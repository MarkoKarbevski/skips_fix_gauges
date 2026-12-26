import SkipsLean.Imports

/-!
# A projection on the value

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"A projection on the value".

"Let `n ≥ 1` and let `τ ≠ 0` be a number. For rows `x ≠ 0` and `y` in `ℝⁿ` let
`Π_x(y) = y − τ (y xᵀ / ‖x‖²) x`. A matrix `K ∈ GL(n)` satisfies `Π_{xK}(yK) = Π_x(y) K` for all
`y` and all `x ≠ 0` if and only if `K Kᵀ = c I` for a number `c > 0`."

* `projOut`: the map `Π_x`. For `x = 0` it is the identity in Lean (a division by zero is zero);
  the lemma has `x ≠ 0`, and so has the theorem.
* `projOut_equivariant_iff`: the lemma.
-/

namespace NanoRecord

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Π_x(y) = y − τ (y xᵀ / ‖x‖²) x`: the row `y` minus `τ` times its projection on the row `x`. -/
noncomputable def projOut (τ : ℝ) (x y : n → ℝ) : n → ℝ :=
  y - (τ * ((y ⬝ᵥ x) / (x ⬝ᵥ x))) • x

omit [DecidableEq n] in
/-- The inner product of `yK` and `xK` is `y (K Kᵀ) xᵀ`. -/
private lemma vecMul_dotProduct_vecMul_self (K : Matrix n n ℝ) (x y : n → ℝ) :
    (y ᵥ* K) ⬝ᵥ (x ᵥ* K) = (y ᵥ* (K * Kᵀ)) ⬝ᵥ x := by
  rw [← vecMul_vecMul, ← mulVec_transpose K x, dotProduct_mulVec]

omit [DecidableEq n] in
/-- The identity of the lemma at `x` and `y` is an equality of two ratios. -/
private lemma projOut_eq_iff {τ : ℝ} (hτ : τ ≠ 0) (K : Matrix n n ℝ) {x : n → ℝ}
    (hx : x ᵥ* K ≠ 0) (y : n → ℝ) :
    projOut τ (x ᵥ* K) (y ᵥ* K) = projOut τ x y ᵥ* K ↔
      ((y ᵥ* (K * Kᵀ)) ⬝ᵥ x) / ((x ᵥ* (K * Kᵀ)) ⬝ᵥ x) = (y ⬝ᵥ x) / (x ⬝ᵥ x) := by
  unfold projOut
  rw [sub_vecMul, smul_vecMul, sub_right_inj, vecMul_dotProduct_vecMul_self,
    vecMul_dotProduct_vecMul_self]
  constructor
  · intro h
    exact mul_left_cancel₀ hτ (smul_left_injective ℝ hx h)
  · intro h
    rw [h]

/-- **A projection on the value.** An invertible matrix `K` satisfies
`Π_{xK}(yK) = Π_x(y) K` for all rows `y` and all rows `x ≠ 0` if and only if `K Kᵀ = c I` for a
number `c > 0`. -/
theorem projOut_equivariant_iff {τ : ℝ} (hτ : τ ≠ 0) (K : Matrix n n ℝ) (hK : IsUnit K.det) :
    (∀ x y : n → ℝ, x ≠ 0 → projOut τ (x ᵥ* K) (y ᵥ* K) = projOut τ x y ᵥ* K) ↔
      ∃ c : ℝ, 0 < c ∧ K * Kᵀ = c • (1 : Matrix n n ℝ) := by
  have hinj : ∀ x : n → ℝ, x ≠ 0 → x ᵥ* K ≠ 0 := fun x hx h =>
    hx (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det K).mpr hK) (by simpa using h))
  have hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < (x ᵥ* (K * Kᵀ)) ⬝ᵥ x := by
    intro x hx
    rw [← vecMul_dotProduct_vecMul_self]
    have h0 : (x ᵥ* K) ⬝ᵥ (x ᵥ* K) ≠ 0 := fun h => hinj x hx (dotProduct_self_eq_zero.mp h)
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) h0.symm
  constructor
  · intro h
    replace h := fun x y hx => (projOut_eq_iff hτ K (hinj x hx) y).mp (h x y hx)
    generalize K * Kᵀ = S at h hpos
    have hne : ∀ i : n, (Pi.single i 1 : n → ℝ) ≠ 0 := fun i => by simp
    have hd : ∀ i, 0 < S i i := fun i => by simpa using hpos _ (hne i)
    have hoff : ∀ i j, i ≠ j → S i j = 0 := by
      intro i j hij
      have h1 := h (Pi.single j 1) (Pi.single i 1) (hne j)
      simpa [hij, hij.symm, (hd j).ne'] using h1
    have heq : ∀ i j, S i i = S j j := by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · rfl
      have hx : (Pi.single i 1 + Pi.single j 1 : n → ℝ) ≠ 0 := by
        intro h0
        simpa [hij] using congrFun h0 i
      have h1 := h _ (Pi.single i 1) hx
      simp only [add_vecMul, single_one_vecMul, dotProduct_add, dotProduct_single_one, row_apply,
        Pi.add_apply, hoff i j hij, hoff j i hij.symm, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm] at h1
      have h2 := hd i
      have h3 := hd j
      rw [div_eq_div_iff (by linarith) (by norm_num)] at h1
      linarith
    rcases isEmpty_or_nonempty n with hn | ⟨⟨k⟩⟩
    · exact ⟨1, one_pos, Subsingleton.elim _ _⟩
    · refine ⟨S k k, hd k, ?_⟩
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [heq i k]
      · simp [hoff i j hij, hij]
  · rintro ⟨c, hc, hS⟩ x y hx
    rw [projOut_eq_iff hτ K (hinj x hx), hS, vecMul_smul, vecMul_smul, vecMul_one, vecMul_one,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hc.ne']

end NanoRecord
