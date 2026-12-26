import SkipsLean.Basic.RMSNorm

/-!
# Normalized and rotated scores

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"Normalized and rotated scores".

"Let `q ≥ 2`, let `u` be even with `0 ≤ u ≤ q`, let `ϑ_1, …, ϑ_{u/2} ∈ (0, π)` be pairwise
distinct, and let `𝓡 = blockdiag(rot ϑ_1, …, rot ϑ_{u/2}, I_{q−u})`. Let `ε ≥ 0` and
`N(y) = y / √(‖y‖²/q + ε)` for rows `y ∈ ℝ^q`, with `y ≠ 0` if `ε = 0`. For an integer `δ` let
`s_δ(a, b) = N(a) 𝓡^δ N(b)ᵀ`.
(i) Let `A, B ∈ GL(q)` with `s_δ(aA, bB) = s_δ(a, b)` for all rows `a, b` and for `δ ∈ {0, 1}`. If
`ε > 0`, then `A = B`, the matrix `A` is orthogonal, and `A 𝓡 = 𝓡 A`. If `ε = 0`, then `A = α O`
and `B = β O` with numbers `α, β > 0` and an orthogonal matrix `O` with `O 𝓡 = 𝓡 O`.
(ii) Conversely, the matrices `A, B` of the two cases of (i) satisfy `s_δ(aA, bB) = s_δ(a, b)` for
all rows `a, b` and all integers `δ`.
(iii) The orthogonal `q × q` matrices that commute with `𝓡` are the matrices
`blockdiag(rot φ_1, …, rot φ_{u/2}, O')` with `φ_j ∈ ℝ` and `O' ∈ O(q−u)`. They form a group of
dimension `u/2 + (q−u)(q−u−1)/2`.
(iv) Write `y = (yʳ, yˢ)` with the first `u` entries `yʳ` and the last `q−u` entries `yˢ` of a row
`y`, let `𝓡_u` be the first `u × u` block of `𝓡`, and let
`s'_δ(a, b, b') = N(a)ʳ 𝓡_u^δ (N(b)ʳ)ᵀ + N(a)ˢ (N(b')ˢ)ᵀ`. Then (i) holds with the hypothesis
`s'_δ(aA, bB, b'B) = s'_δ(a, b, b')` for all rows `a, b, b'` and `δ ∈ {0, 1}`, and the matrices of
(i) satisfy this identity for all integers `δ`.
(v) The hypothesis of (i) for `δ = 0` alone gives its conclusion if and only if `u = 0`. The
hypothesis for `δ ∈ {1, 2}` gives it for every `u`."

Here `rot φ` is the matrix with the rows `(cos φ, sin φ)` and `(−sin φ, cos φ)` (Appendix A).

The entries of a row are `(pl × Fin 2) ⊕ st`: the planes `c : pl` that `𝓡` turns, with two entries
each, and the stationary entries `st`. So `u = 2 |pl|` and `q − u = |st|`. The normalization `N`
is `Skips.rmsRow ε` of `SkipsLean/Basic/RMSNorm.lean`; for `ε = 0` it sends the zero row to zero,
and the hypotheses for `ε = 0` are stated for nonzero rows, as in the paper. The lemma is stated
without the hypothesis `q ≥ 2`. Part (i), the first half of part (iv) and the statement of part
(v) for `δ ∈ {1, 2}` hold for all real angles and are stated so; the angles of the lemma enter
parts (iii), the second half of (iv) and the counterexample of (v).

* `rotPlanes φ k`: `blockdiag(rot (k φ_1), …)`; `rotary ϑ δ`: the matrix `𝓡^δ`, and
  `rotary_eq_zpow`: it is the power `δ` of `𝓡 = rotary ϑ 1`. The matrix `Skips.rotaryPow ϑ k` of
  `SkipsLean` has the other sign of the angles: it is the transpose of `rotPlanes ϑ k`.
* `Angles`: pairwise distinct angles in `(0, π)`.
* `score`: `s_δ`. `scores_eps_pos`, `scores_eps_zero`: part (i).
* `score_mul_orthogonal`, `score_zero_smul_orthogonal`: part (ii).
* `orthogonal_commute_rotary_iff`: part (iii), the matrices; `exists_subgroup_commute_rotary`:
  they form a group; `skewCommute`, `finrank_skewCommute`: the dimension, as the dimension of the
  space of the antisymmetric matrices that commute with `𝓡`. That this space is the tangent
  space of the group at the identity is not proved here.
* `scoreOffset`: `s'_δ`. `scoresOffset_eps_pos`, `scoresOffset_eps_zero`,
  `scoreOffset_mul_orthogonal`, `scoreOffset_zero_smul_orthogonal`: part (iv).
* `exists_scores_zero_not_commute`, `scores_zero_of_isEmpty_pos`, `scores_zero_of_isEmpty_zero`,
  `scores_one_two_eps_pos`, `scores_one_two_eps_zero`: part (v).
-/

namespace NanoRecord

open Matrix Skips

variable {pl st : Type*} [Fintype pl] [DecidableEq pl] [Fintype st] [DecidableEq st]

/-- `blockdiag(rot (k φ_1), rot (k φ_2), …)` on the entries `pl × Fin 2`: the plane `c` is turned
by the angle `k φ_c`, with `rot φ` the matrix with the rows `(cos φ, sin φ)` and
`(−sin φ, cos φ)`. -/
noncomputable def rotPlanes (φ : pl → ℝ) (k : ℤ) : Matrix (pl × Fin 2) (pl × Fin 2) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then
      (if x.2 = y.2 then Real.cos (k * φ x.1)
        else if x.2 = 0 then Real.sin (k * φ x.1) else -Real.sin (k * φ x.1))
    else 0

/-- `𝓡^δ = blockdiag(rot (δ ϑ_1), …, I)`: the planes are turned and the stationary entries are
kept. -/
noncomputable def rotary (ϑ : pl → ℝ) (δ : ℤ) :
    Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ :=
  Matrix.fromBlocks (rotPlanes ϑ δ) 0 0 1

private theorem rotPlanes_mul (φ : pl → ℝ) (a b : ℤ) :
    rotPlanes φ a * rotPlanes φ b = rotPlanes φ (a + b) := by
  ext ⟨c, i⟩ ⟨d, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [rotPlanes, Matrix.of_apply, Fin.sum_univ_two, Int.cast_add, add_mul, Real.cos_add,
    Real.sin_add]
  rw [Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp)]
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [hcd]

omit [Fintype pl] in
private theorem rotPlanes_zero (φ : pl → ℝ) : rotPlanes φ 0 = 1 := by
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp [rotPlanes]
  · simp [rotPlanes, hcd]

omit [Fintype pl] in
private theorem rotPlanes_transpose (φ : pl → ℝ) (k : ℤ) :
    (rotPlanes φ k)ᵀ = rotPlanes φ (-k) := by
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp [rotPlanes]
  · simp [rotPlanes, hcd, Ne.symm hcd]

/-- `blockdiag(rot (k φ_1), …)` is orthogonal. -/
private theorem rotPlanes_mul_transpose (φ : pl → ℝ) (k : ℤ) :
    rotPlanes φ k * (rotPlanes φ k)ᵀ = 1 := by
  rw [rotPlanes_transpose, rotPlanes_mul, add_neg_cancel, rotPlanes_zero]

private theorem rotary_mul (ϑ : pl → ℝ) (a b : ℤ) :
    (rotary ϑ a * rotary ϑ b : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ)
      = rotary ϑ (a + b) := by
  simp [rotary, Matrix.fromBlocks_multiply, rotPlanes_mul]

omit [Fintype pl] [Fintype st] in
private theorem rotary_zero (ϑ : pl → ℝ) :
    (rotary ϑ 0 : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) = 1 := by
  simp [rotary, rotPlanes_zero]

private theorem rotary_isUnit_det (ϑ : pl → ℝ) (k : ℤ) :
    IsUnit (rotary ϑ k : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨⟨rotary ϑ k, rotary ϑ (-k), by rw [rotary_mul, add_neg_cancel, rotary_zero],
    by rw [rotary_mul, neg_add_cancel, rotary_zero]⟩, rfl⟩

/-- `rotary ϑ δ` is the power `δ` of the matrix `𝓡 = rotary ϑ 1`. -/
theorem rotary_eq_zpow (ϑ : pl → ℝ) (δ : ℤ) :
    (rotary ϑ δ : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) = rotary ϑ 1 ^ δ := by
  induction δ using Int.induction_on with
  | zero => rw [rotary_zero, zpow_zero]
  | succ n ih => rw [Matrix.zpow_add_one (rotary_isUnit_det ϑ 1), ← ih, rotary_mul]
  | pred n ih =>
    have h1 := rotary_isUnit_det (st := st) ϑ 1
    rw [Matrix.zpow_sub_one h1, ← ih]
    calc rotary ϑ (-(n : ℤ) - 1)
        = rotary ϑ (-(n : ℤ) - 1) * (rotary ϑ 1 * (rotary ϑ 1)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]
      _ = rotary ϑ (-(n : ℤ)) * (rotary ϑ 1)⁻¹ := by
          rw [← Matrix.mul_assoc, rotary_mul, sub_add_cancel]

/-- A matrix that commutes with `𝓡` commutes with every power of `𝓡`. -/
private theorem commute_rotary {X : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    {ϑ : pl → ℝ} (h : X * rotary ϑ 1 = rotary ϑ 1 * X) (δ : ℤ) :
    X * rotary ϑ δ = rotary ϑ δ * X := by
  rw [rotary_eq_zpow]
  exact Matrix.Commute.zpow_right h δ

/-- The angles of the lemma: pairwise distinct, in `(0, π)`. -/
def Angles (ϑ : pl → ℝ) : Prop :=
  Function.Injective ϑ ∧ ∀ c, ϑ c ∈ Set.Ioo 0 Real.pi

/-- `s_δ(a, b) = N(a) 𝓡^δ N(b)ᵀ`. -/
noncomputable def score (ϑ : pl → ℝ) (ε : ℝ) (δ : ℤ) (a b : (pl × Fin 2) ⊕ st → ℝ) : ℝ :=
  rmsRow ε a ⬝ᵥ (rotary ϑ δ *ᵥ rmsRow ε b)

/-! ### Steps 1 to 6 of the proof: one bilinear form -/

section Form

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `N_0` forgets a positive scale on a row. -/
private theorem rmsRow_zero_smul' {c : ℝ} (hc : 0 < c) (w : n → ℝ) :
    rmsRow 0 (c • w) = rmsRow 0 w := by
  unfold rmsRow
  have hs : Real.sqrt ((c • w ⬝ᵥ c • w) / (Fintype.card n : ℝ) + 0)
      = c * Real.sqrt ((w ⬝ᵥ w) / (Fintype.card n : ℝ) + 0) := by
    have : (c • w ⬝ᵥ c • w) / (Fintype.card n : ℝ) + 0
        = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card n : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- `N_0(α a O) = N_0(a) O` for orthogonal `O` and `α > 0`. -/
private theorem rmsRow_zero_vecMul_smul {O : Matrix n n ℝ} (hO : O ∈ Matrix.orthogonalGroup n ℝ)
    {α : ℝ} (hα : 0 < α) (a : n → ℝ) : rmsRow 0 (a ᵥ* (α • O)) = rmsRow 0 a ᵥ* O := by
  rw [Matrix.vecMul_smul, rmsRow_zero_smul' hα, rmsRow_vecMul_orthogonal 0 hO]

omit [DecidableEq n] in
/-- `(x O₁) M (y O₂)ᵀ = x (O₁ M O₂ᵀ) yᵀ`. -/
private theorem form_vecMul (O₁ O₂ M : Matrix n n ℝ) (x y : n → ℝ) :
    (x ᵥ* O₁) ⬝ᵥ (M *ᵥ (y ᵥ* O₂)) = x ⬝ᵥ ((O₁ * M * O₂ᵀ) *ᵥ y) := by
  rw [← Matrix.mulVec_transpose O₂ y, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- `‖a‖² > 0` for `a ≠ 0`. -/
private theorem dot_self_pos {a : n → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    fun h => ha (dotProduct_self_eq_zero.mp h.symm)

omit [DecidableEq n] in
/-- Step 1: the number under the root in `N(a)` is positive for `a ≠ 0`. -/
private theorem radicand_pos {ε : ℝ} (hε : 0 ≤ ε) {a : n → ℝ} (ha : a ≠ 0) :
    0 < (a ⬝ᵥ a) / (Fintype.card n : ℝ) + ε := by
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ha (Subsingleton.elim _ _)
  have hc : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have := div_pos (dot_self_pos ha) hc
  linarith

/-- Step 1: `N(e_i) = κ e_i`. -/
private theorem rmsRow_single (ε : ℝ) (i : n) :
    rmsRow ε (Pi.single i (1 : ℝ)) = (√(1 / (Fintype.card n : ℝ) + ε))⁻¹ • Pi.single i (1 : ℝ) := by
  unfold rmsRow
  rw [single_one_dotProduct, Pi.single_eq_same]

omit [DecidableEq n] in
/-- Step 1: the number `κ` of `N(e_i) = κ e_i` is positive. -/
private theorem kappa_pos {ε : ℝ} (hε : 0 ≤ ε) (i : n) :
    0 < (√(1 / (Fintype.card n : ℝ) + ε))⁻¹ := by
  have : Nonempty n := ⟨i⟩
  have hc : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  positivity

omit [Fintype n] in
private theorem single_ne (i : n) : (Pi.single i (1 : ℝ) : n → ℝ) ≠ 0 := by
  simp

/-- `aA ≠ 0` for `a ≠ 0` and invertible `A`. -/
private theorem vecMul_ne {A : Matrix n n ℝ} (hA : IsUnit A.det) {a : n → ℝ} (ha : a ≠ 0) :
    a ᵥ* A ≠ 0 := by
  intro h
  apply ha
  have := congrArg (· ᵥ* A⁻¹) h
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hA] using this

/-- Step 3: there is an invertible `C` with `N(aA) = N(a) C`. -/
private theorem step3 {ε : ℝ} (hε : 0 ≤ ε) {M A B : Matrix n n ℝ} (hM : IsUnit M.det)
    (h : ∀ a b, a ≠ 0 → b ≠ 0 →
      rmsRow ε (a ᵥ* A) ⬝ᵥ (M *ᵥ rmsRow ε (b ᵥ* B)) = rmsRow ε a ⬝ᵥ (M *ᵥ rmsRow ε b)) :
    ∃ C : Matrix n n ℝ, IsUnit C.det ∧ ∀ a, a ≠ 0 → rmsRow ε (a ᵥ* A) = rmsRow ε a ᵥ* C := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact ⟨1, by simp, fun a ha => absurd (Subsingleton.elim a 0) ha⟩
  obtain ⟨κ, hκ, hκe⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ i : n,
      rmsRow ε (Pi.single i (1 : ℝ)) = κ • Pi.single i (1 : ℝ) :=
    ⟨_, kappa_pos hε i₀, rmsRow_single ε⟩
  -- the matrices of the rows `N(e_i A)` and `N(e_i B)`
  let FA : Matrix n n ℝ := Matrix.of fun i => rmsRow ε (Pi.single i (1 : ℝ) ᵥ* A)
  let FB : Matrix n n ℝ := Matrix.of fun i => rmsRow ε (Pi.single i (1 : ℝ) ᵥ* B)
  have hrow : ∀ a, a ≠ 0 → rmsRow ε (a ᵥ* A) ᵥ* (M * FBᵀ) = κ • (rmsRow ε a ᵥ* M) := by
    intro a ha
    ext i
    have h1 := h a (Pi.single i 1) ha (single_ne i)
    rw [hκe, Matrix.mulVec_smul, dotProduct_smul, Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec _ _ (Pi.single i 1), dotProduct_single_one] at h1
    rw [← Matrix.vecMul_vecMul]
    exact h1
  have hFA : FA * (M * FBᵀ) = (κ * κ) • M := by
    ext i j
    change (rmsRow ε (Pi.single i (1 : ℝ) ᵥ* A) ᵥ* (M * FBᵀ)) j = _
    rw [hrow _ (single_ne i), hκe, Matrix.smul_vecMul, smul_smul, Matrix.single_one_vecMul]
    rfl
  have hdet : IsUnit (M * FBᵀ).det := by
    have h1 : IsUnit ((κ * κ) • M).det := by
      rw [Matrix.det_smul]
      exact (IsUnit.mk0 _ (pow_ne_zero _ (mul_pos hκ hκ).ne')).mul hM
    rw [← hFA, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  refine ⟨κ • (M * (M * FBᵀ)⁻¹), ?_, fun a ha => ?_⟩
  · rw [Matrix.det_smul, Matrix.det_mul]
    exact (IsUnit.mk0 _ (pow_ne_zero _ hκ.ne')).mul (hM.mul (Matrix.isUnit_nonsing_inv_det _ hdet))
  · have h1 := congrArg (· ᵥ* (M * FBᵀ)⁻¹) (hrow a ha)
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
      Matrix.smul_vecMul] at h1
    rw [h1, Matrix.vecMul_smul]

/-- Step 4: `A = λ C` with `λ > 0`. -/
private theorem step4 [Nonempty n] {A C : Matrix n n ℝ} (hC : IsUnit C.det)
    (h : ∀ a : n → ℝ, a ≠ 0 → ∃ l : ℝ, 0 < l ∧ a ᵥ* A = l • (a ᵥ* C)) :
    ∃ l : ℝ, 0 < l ∧ A = l • C := by
  have hL : ∀ a : n → ℝ, a ≠ 0 → ∃ l : ℝ, 0 < l ∧ a ᵥ* (A * C⁻¹) = l • a := by
    intro a ha
    obtain ⟨l, hl, h1⟩ := h a ha
    refine ⟨l, hl, ?_⟩
    rw [← Matrix.vecMul_vecMul, h1, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ hC, Matrix.vecMul_one]
  set L := A * C⁻¹ with hLdef
  choose! l hl hlL using hL
  have hent : ∀ i j, L i j = if i = j then l (Pi.single i 1) else 0 := by
    intro i j
    have h1 := congrFun (hlL (Pi.single i 1) (single_ne i)) j
    rw [Matrix.single_one_vecMul] at h1
    rw [show L i j = L.row i j from rfl, h1, Pi.smul_apply, Pi.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have heq : ∀ i j, l (Pi.single i 1) = l (Pi.single j 1) := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have hne : (Pi.single i (1 : ℝ) + Pi.single j 1 : n → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [hij] at this
    have h1 := hlL _ hne
    rw [Matrix.add_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h1
    have hi := congrFun h1 i
    have hj := congrFun h1 j
    simp [hent, hij, Ne.symm hij] at hi hj
    rw [hi, hj]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine ⟨l (Pi.single i₀ 1), hl _ (single_ne i₀), ?_⟩
  have hL1 : L = l (Pi.single i₀ 1) • (1 : Matrix n n ℝ) := by
    ext i j
    rw [hent, Matrix.smul_apply, Matrix.one_apply, heq i i₀]
    by_cases hij : i = j <;> simp [hij]
  calc A = A * C⁻¹ * C := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hC, Matrix.mul_one]
    _ = _ := by rw [← hLdef, hL1, Matrix.smul_mul, Matrix.one_mul]

/-- Step 5: if `‖aA‖² = λ² ‖a‖²` for all rows `a`, then `A Aᵀ = λ² I`. -/
private theorem mul_transpose_of_norm {A : Matrix n n ℝ} {m : ℝ}
    (h : ∀ a : n → ℝ, a ≠ 0 → (a ᵥ* A) ⬝ᵥ (a ᵥ* A) = m * (a ⬝ᵥ a)) : A * Aᵀ = m • 1 := by
  have hd : ∀ i, A i ⬝ᵥ A i = m := by
    intro i
    have := h (Pi.single i 1) (single_ne i)
    rw [Matrix.single_one_vecMul, single_one_dotProduct, Pi.single_eq_same, mul_one] at this
    exact this
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply]
  change A i ⬝ᵥ A j = _
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · have hne : (Pi.single i (1 : ℝ) + Pi.single j 1 : n → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [hij] at this
    have h1 := h _ hne
    rw [Matrix.add_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h1
    simp only [add_dotProduct, dotProduct_add, single_one_dotProduct, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)] at h1
    have e1 : A.row i ⬝ᵥ A.row i = m := hd i
    have e2 : A.row j ⬝ᵥ A.row j = m := hd j
    have e3 : A.row j ⬝ᵥ A.row i = A.row i ⬝ᵥ A.row j := dotProduct_comm _ _
    rw [e1, e2, e3] at h1
    have e4 : A i ⬝ᵥ A j = A.row i ⬝ᵥ A.row j := rfl
    rw [e4, ite_eq_right hij, smul_zero]
    linarith

/-- Steps 3 to 5: `A = α O` with orthogonal `O` and `α > 0`, and `α = 1` if `ε > 0`. -/
private theorem step5 {ε : ℝ} (hε : 0 ≤ ε) {M A B : Matrix n n ℝ} (hM : IsUnit M.det)
    (hA : IsUnit A.det)
    (h : ∀ a b, a ≠ 0 → b ≠ 0 →
      rmsRow ε (a ᵥ* A) ⬝ᵥ (M *ᵥ rmsRow ε (b ᵥ* B)) = rmsRow ε a ⬝ᵥ (M *ᵥ rmsRow ε b)) :
    ∃ α : ℝ, 0 < α ∧ (0 < ε → α = 1) ∧ ∃ O ∈ Matrix.orthogonalGroup n ℝ, A = α • O := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, one_pos, fun _ => rfl, 1, one_mem _, Subsingleton.elim _ _⟩
  obtain ⟨C, hC, hN⟩ := step3 hε hM h
  -- `ν(aA) aA = ν(a) aC`
  have hs : ∀ a : n → ℝ, a ≠ 0 →
      0 < √((a ⬝ᵥ a) / (Fintype.card n : ℝ) + ε) := fun a ha =>
    Real.sqrt_pos.mpr (radicand_pos hε ha)
  have hAC : ∀ a : n → ℝ, a ≠ 0 →
      a ᵥ* A = (√(((a ᵥ* A) ⬝ᵥ (a ᵥ* A)) / (Fintype.card n : ℝ) + ε)
        * (√((a ⬝ᵥ a) / (Fintype.card n : ℝ) + ε))⁻¹) • (a ᵥ* C) := by
    intro a ha
    have h1 := hN a ha
    unfold rmsRow at h1
    rw [Matrix.smul_vecMul] at h1
    have h2 := (hs _ (vecMul_ne hA ha)).ne'
    rw [mul_smul, ← h1, smul_smul, mul_inv_cancel₀ h2, one_smul]
  obtain ⟨l, hl, hlC⟩ := step4 hC fun a ha =>
    ⟨_, mul_pos (hs _ (vecMul_ne hA ha)) (inv_pos.mpr (hs a ha)), hAC a ha⟩
  -- the equation of the norms in Step 5
  have hnorm : ∀ a : n → ℝ, a ≠ 0 → ((a ᵥ* A) ⬝ᵥ (a ᵥ* A)) / (Fintype.card n : ℝ) + ε
      = l ^ 2 * ((a ⬝ᵥ a) / (Fintype.card n : ℝ) + ε) := by
    intro a ha
    have hCa := vecMul_ne hC ha
    have h1 := hAC a ha
    set s := √(((a ᵥ* A) ⬝ᵥ (a ᵥ* A)) / (Fintype.card n : ℝ) + ε) with hsdef
    set t := √((a ⬝ᵥ a) / (Fintype.card n : ℝ) + ε) with htdef
    have h2 : a ᵥ* A = l • (a ᵥ* C) := by rw [hlC, Matrix.vecMul_smul]
    rw [h2] at h1
    have h3 : l = s * t⁻¹ := smul_left_injective ℝ hCa h1
    have ht : t ≠ 0 := (hs a ha).ne'
    have h4 : s = l * t := by rw [h3, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    have h5 : s ^ 2 = ((a ᵥ* A) ⬝ᵥ (a ᵥ* A)) / (Fintype.card n : ℝ) + ε :=
      Real.sq_sqrt (radicand_pos hε (vecMul_ne hA ha)).le
    have h6 : t ^ 2 = (a ⬝ᵥ a) / (Fintype.card n : ℝ) + ε :=
      Real.sq_sqrt (radicand_pos hε ha).le
    rw [← h5, ← h6, h4, mul_pow]
  have hc : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hl1 : 0 < ε → l = 1 := by
    intro hε'
    obtain ⟨i₀⟩ := hn
    have h1 := hnorm (Pi.single i₀ 1) (single_ne i₀)
    have h2 := hnorm ((2 : ℝ) • Pi.single i₀ 1) (smul_ne_zero two_ne_zero (single_ne i₀))
    rw [Matrix.smul_vecMul] at h2
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h2
    have h3 : 3 * ε * (l ^ 2 - 1) = 0 := by
      have e1 : ∀ x : ℝ, 2 * (2 * x) / (Fintype.card n : ℝ) = 4 * (x / Fintype.card n) := by
        intro x; ring
      rw [e1, e1] at h2
      linear_combination h2 - 4 * h1
    have h4 : l ^ 2 = 1 := by
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · linarith
    exact (pow_eq_one_iff_of_nonneg hl.le two_ne_zero).mp h4
  have hnorm' : ∀ a : n → ℝ, a ≠ 0 → (a ᵥ* A) ⬝ᵥ (a ᵥ* A) = l ^ 2 * (a ⬝ᵥ a) := by
    intro a ha
    have h1 := hnorm a ha
    have h2 : ((a ᵥ* A) ⬝ᵥ (a ᵥ* A)) / (Fintype.card n : ℝ)
        = (l ^ 2 * (a ⬝ᵥ a)) / (Fintype.card n : ℝ) := by
      rcases hε.eq_or_lt with h0 | h0
      · rw [← h0] at h1
        rw [mul_div_assoc]; linarith
      · rw [hl1 h0] at h1 ⊢
        rw [mul_div_assoc]; linarith
    exact (div_left_inj₀ hc.ne').mp h2
  refine ⟨l, hl, hl1, l⁻¹ • A, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    change (l⁻¹ • A) * (l⁻¹ • A)ᵀ = 1
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, mul_transpose_of_norm hnorm',
      smul_smul, smul_smul]
    rw [show l⁻¹ * l⁻¹ * l ^ 2 = 1 by field_simp, one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

/-- `N(α a O) = N(a) O` for orthogonal `O` and `α > 0`, with `α = 1` if `ε > 0`. -/
private theorem rmsRow_vecMul_smul {ε : ℝ} (hε : 0 ≤ ε) {O : Matrix n n ℝ}
    (hO : O ∈ Matrix.orthogonalGroup n ℝ) {α : ℝ} (hα : 0 < α) (hα1 : 0 < ε → α = 1)
    (a : n → ℝ) : rmsRow ε (a ᵥ* (α • O)) = rmsRow ε a ᵥ* O := by
  rcases hε.eq_or_lt with h0 | h0
  · subst h0
    exact rmsRow_zero_vecMul_smul hO hα a
  · rw [hα1 h0, one_smul, rmsRow_vecMul_orthogonal ε hO]

/-- Step 6, the equation for `M`: if `A = α O₁` and `B = β O₂`, then the form with the matrix `M`
is kept only if `O₁ M O₂ᵀ = M`. The matrix `M` need not be invertible here. -/
private theorem step6 {ε : ℝ} (hε : 0 ≤ ε) (M : Matrix n n ℝ) {O₁ O₂ : Matrix n n ℝ}
    (hO₁ : O₁ ∈ Matrix.orthogonalGroup n ℝ) (hO₂ : O₂ ∈ Matrix.orthogonalGroup n ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hα1 : 0 < ε → α = 1) (hβ1 : 0 < ε → β = 1)
    (h : ∀ a b, a ≠ 0 → b ≠ 0 →
      rmsRow ε (a ᵥ* (α • O₁)) ⬝ᵥ (M *ᵥ rmsRow ε (b ᵥ* (β • O₂)))
        = rmsRow ε a ⬝ᵥ (M *ᵥ rmsRow ε b)) :
    O₁ * M * O₂ᵀ = M := by
  ext i j
  have h1 := h (Pi.single i 1) (Pi.single j 1) (single_ne i) (single_ne j)
  rw [rmsRow_vecMul_smul hε hO₁ hα hα1, rmsRow_vecMul_smul hε hO₂ hβ hβ1, form_vecMul,
    rmsRow_single, rmsRow_single] at h1
  have hκ := kappa_pos hε i
  set κ := (√(1 / (Fintype.card n : ℝ) + ε))⁻¹
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply] at h1
  exact mul_left_cancel₀ hκ.ne' (mul_left_cancel₀ hκ.ne' h1)

/-- **Step 2**, the hard direction, with the scales of `A` and `B`. -/
private theorem form_scales {ε : ℝ} (hε : 0 ≤ ε) {M A B : Matrix n n ℝ} (hM : IsUnit M.det)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (h : ∀ a b, a ≠ 0 → b ≠ 0 →
      rmsRow ε (a ᵥ* A) ⬝ᵥ (M *ᵥ rmsRow ε (b ᵥ* B)) = rmsRow ε a ⬝ᵥ (M *ᵥ rmsRow ε b)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (0 < ε → α = 1) ∧ (0 < ε → β = 1) ∧
      ∃ O₁ ∈ Matrix.orthogonalGroup n ℝ, ∃ O₂ ∈ Matrix.orthogonalGroup n ℝ,
        A = α • O₁ ∧ B = β • O₂ := by
  obtain ⟨α, hα, hα1, O₁, hO₁, hAO⟩ := step5 hε hM hA h
  -- the transposed identity has the same form, with `B, A, Mᵀ` in the place of `A, B, M`
  have ht : ∀ x y : n → ℝ, x ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  obtain ⟨β, hβ, hβ1, O₂, hO₂, hBO⟩ := step5 (M := Mᵀ) (A := B) (B := A) hε
    (by rwa [Matrix.det_transpose]) hB fun a b ha hb => by
      rw [ht, ht]; exact h b a hb ha
  exact ⟨α, β, hα, hβ, hα1, hβ1, O₁, hO₁, O₂, hO₂, hAO, hBO⟩

end Form

/-! ### Part (i) -/

/-- Parts (i) and (v): the scores for `δ ∈ {d, d + 1}` determine `A` and `B` up to the stated
matrices. This is stated for nonzero rows and for every `ε ≥ 0`. -/
private theorem scores_core (ϑ : pl → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ} (hA : IsUnit A.det)
    (hB : IsUnit B.det) (d : ℤ)
    (h : ∀ δ : ℤ, δ = d ∨ δ = d + 1 → ∀ a b, a ≠ 0 → b ≠ 0 →
      score ϑ ε δ (a ᵥ* A) (b ᵥ* B) = score ϑ ε δ a b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ (0 < ε → α = 1) ∧ (0 < ε → β = 1) ∧
      ∃ O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
        O * rotary ϑ 1 = rotary ϑ 1 * O ∧ A = α • O ∧ B = β • O := by
  obtain ⟨α, β, hα, hβ, hα1, hβ1, O₁, hO₁, O₂, hO₂, rfl, rfl⟩ :=
    form_scales hε (rotary_isUnit_det ϑ d) hA hB (h d (Or.inl rfl))
  have h2 : O₂ᵀ * O₂ = 1 := (mem_orthogonalGroup_iff' _ ℝ).mp hO₂
  -- `O₁ 𝓡^δ = 𝓡^δ O₂` for `δ = d` and `δ = d + 1`
  have hmove : ∀ δ : ℤ, δ = d ∨ δ = d + 1 → O₁ * rotary ϑ δ = rotary ϑ δ * O₂ := by
    intro δ hδ
    have h3 := step6 hε (rotary ϑ δ) hO₁ hO₂ hα hβ hα1 hβ1 (h δ hδ)
    calc O₁ * rotary ϑ δ = O₁ * rotary ϑ δ * (O₂ᵀ * O₂) := by rw [h2, Matrix.mul_one]
      _ = O₁ * rotary ϑ δ * O₂ᵀ * O₂ := by rw [Matrix.mul_assoc _ O₂ᵀ]
      _ = rotary ϑ δ * O₂ := by rw [h3]
  have e1 := hmove d (Or.inl rfl)
  have e2 := hmove (d + 1) (Or.inr rfl)
  have hinv : (rotary ϑ (-d) * rotary ϑ d :
      Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) = 1 := by
    rw [rotary_mul, neg_add_cancel, rotary_zero]
  have hinv' : (rotary ϑ d * rotary ϑ (-d) :
      Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) = 1 := by
    rw [rotary_mul, add_neg_cancel, rotary_zero]
  -- `O₂` commutes with `𝓡`
  have hcomm : O₂ * rotary ϑ 1 = rotary ϑ 1 * O₂ := by
    have e3 : rotary ϑ d * (O₂ * rotary ϑ 1) = rotary ϑ d * (rotary ϑ 1 * O₂) := by
      rw [← Matrix.mul_assoc, ← e1, Matrix.mul_assoc, rotary_mul, e2, ← rotary_mul,
        Matrix.mul_assoc]
    have e4 := congrArg (rotary ϑ (-d) * ·) e3
    simpa only [← Matrix.mul_assoc, hinv, Matrix.one_mul] using e4
  -- and then `O₁ = O₂`
  have hO : O₁ = O₂ := by
    calc O₁ = O₁ * rotary ϑ d * rotary ϑ (-d) := by
          rw [Matrix.mul_assoc, hinv', Matrix.mul_one]
      _ = O₂ := by rw [e1, ← commute_rotary hcomm, Matrix.mul_assoc, hinv', Matrix.mul_one]
  exact ⟨α, β, hα, hβ, hα1, hβ1, O₂, hO₂, hcomm, by rw [hO], rfl⟩

/-- The conclusion of `scores_core` for `ε > 0`. -/
private theorem scores_core_pos (ϑ : pl → ℝ) {ε : ℝ} (hε : 0 < ε)
    {A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ} (hA : IsUnit A.det)
    (hB : IsUnit B.det) (d : ℤ)
    (h : ∀ δ : ℤ, δ = d ∨ δ = d + 1 → ∀ a b,
      score ϑ ε δ (a ᵥ* A) (b ᵥ* B) = score ϑ ε δ a b) :
    A = B ∧ A ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ ∧
      A * rotary ϑ 1 = rotary ϑ 1 * A := by
  obtain ⟨α, β, -, -, hα1, hβ1, O, hO, hcomm, rfl, rfl⟩ :=
    scores_core ϑ hε.le hA hB d fun δ hδ a b _ _ => h δ hδ a b
  rw [hα1 hε, hβ1 hε, one_smul]
  exact ⟨rfl, hO, hcomm⟩

/-- The conclusion of `scores_core` for `ε = 0`. -/
private theorem scores_core_zero (ϑ : pl → ℝ)
    {A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ} (hA : IsUnit A.det)
    (hB : IsUnit B.det) (d : ℤ)
    (h : ∀ δ : ℤ, δ = d ∨ δ = d + 1 → ∀ a b, a ≠ 0 → b ≠ 0 →
      score ϑ 0 δ (a ᵥ* A) (b ᵥ* B) = score ϑ 0 δ a b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
      O * rotary ϑ 1 = rotary ϑ 1 * O ∧ A = α • O ∧ B = β • O := by
  obtain ⟨α, β, hα, hβ, -, -, hO⟩ := scores_core ϑ le_rfl hA hB d h
  exact ⟨α, β, hα, hβ, hO⟩

/-- **Part (i), `ε > 0`.** -/
theorem scores_eps_pos {ϑ : pl → ℝ} {ε : ℝ} (hε : 0 < ε)
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ δ : ℤ, δ = 0 ∨ δ = 1 → ∀ a b, score ϑ ε δ (a ᵥ* A) (b ᵥ* B) = score ϑ ε δ a b) :
    A = B ∧ A ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ ∧
      A * rotary ϑ 1 = rotary ϑ 1 * A := by
  exact scores_core_pos ϑ hε hA hB 0 h

/-- **Part (i), `ε = 0`.** -/
theorem scores_eps_zero {ϑ : pl → ℝ}
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ δ : ℤ, δ = 0 ∨ δ = 1 → ∀ a b, a ≠ 0 → b ≠ 0 →
      score ϑ 0 δ (a ᵥ* A) (b ᵥ* B) = score ϑ 0 δ a b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
      O * rotary ϑ 1 = rotary ϑ 1 * O ∧ A = α • O ∧ B = β • O := by
  exact scores_core_zero ϑ hA hB 0 h

/-! ### Part (ii) -/

/-- `O 𝓡^δ Oᵀ = 𝓡^δ` for an orthogonal `O` that commutes with `𝓡`. -/
private theorem conj_rotary {ϑ : pl → ℝ} {O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ)
    (hcomm : O * rotary ϑ 1 = rotary ϑ 1 * O) (δ : ℤ) :
    O * rotary ϑ δ * Oᵀ = rotary ϑ δ := by
  rw [commute_rotary hcomm, Matrix.mul_assoc, (mem_orthogonalGroup_iff _ ℝ).mp hO, Matrix.mul_one]

/-- **Part (ii), any `ε`.** An orthogonal matrix that commutes with `𝓡` keeps all scores. -/
theorem score_mul_orthogonal (ϑ : pl → ℝ) (ε : ℝ)
    {O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ)
    (hcomm : O * rotary ϑ 1 = rotary ϑ 1 * O) (δ : ℤ) (a b : (pl × Fin 2) ⊕ st → ℝ) :
    score ϑ ε δ (a ᵥ* O) (b ᵥ* O) = score ϑ ε δ a b := by
  unfold score
  rw [rmsRow_vecMul_orthogonal ε hO, rmsRow_vecMul_orthogonal ε hO, form_vecMul,
    conj_rotary hO hcomm]

/-- **Part (ii), `ε = 0`.** Positive multiples of such a matrix keep all scores. -/
theorem score_zero_smul_orthogonal (ϑ : pl → ℝ)
    {O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ)
    (hcomm : O * rotary ϑ 1 = rotary ϑ 1 * O) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ : ℤ)
    (a b : (pl × Fin 2) ⊕ st → ℝ) :
    score ϑ 0 δ (a ᵥ* (α • O)) (b ᵥ* (β • O)) = score ϑ 0 δ a b := by
  unfold score
  rw [rmsRow_zero_vecMul_smul hO hα, rmsRow_zero_vecMul_smul hO hβ, form_vecMul,
    conj_rotary hO hcomm]

/-! ### Part (iii) -/

/-- The row `x` of `X 𝓡`, at an entry of the plane `c`. -/
private theorem mul_rotary_inl (ϑ : pl → ℝ) (X : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ)
    (x : (pl × Fin 2) ⊕ st) (c : pl) :
    (X * rotary (st := st) ϑ 1) x (Sum.inl (c, 0))
        = X x (Sum.inl (c, 0)) * Real.cos (ϑ c) - X x (Sum.inl (c, 1)) * Real.sin (ϑ c) ∧
      (X * rotary (st := st) ϑ 1) x (Sum.inl (c, 1))
        = X x (Sum.inl (c, 0)) * Real.sin (ϑ c) + X x (Sum.inl (c, 1)) * Real.cos (ϑ c) := by
  constructor <;>
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.sum_eq_single c (fun e _ he => by simp [rotary, rotPlanes, he]) (by simp)]
    simp [rotary, rotPlanes, Fin.sum_univ_two, sub_eq_add_neg]

/-- The column `y` of `𝓡 X`, at an entry of the plane `c`. -/
private theorem rotary_mul_inl (ϑ : pl → ℝ) (X : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ)
    (y : (pl × Fin 2) ⊕ st) (c : pl) :
    (rotary (st := st) ϑ 1 * X) (Sum.inl (c, 0)) y
        = Real.cos (ϑ c) * X (Sum.inl (c, 0)) y + Real.sin (ϑ c) * X (Sum.inl (c, 1)) y ∧
      (rotary (st := st) ϑ 1 * X) (Sum.inl (c, 1)) y
        = -(Real.sin (ϑ c) * X (Sum.inl (c, 0)) y) + Real.cos (ϑ c) * X (Sum.inl (c, 1)) y := by
  constructor <;>
  · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.sum_eq_single c (fun e _ he => by simp [rotary, rotPlanes, Ne.symm he]) (by simp)]
    simp [rotary, rotPlanes, Fin.sum_univ_two]

omit [Fintype pl] [Fintype st] in
/-- `𝓡 + 𝓡⁻¹ = 𝓡 + 𝓡ᵀ` is diagonal, with the entries `2 cos ϑ_c` and `2`. -/
private theorem rotary_add_neg (ϑ : pl → ℝ) :
    (rotary ϑ 1 + rotary ϑ (-1) : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ)
      = Matrix.diagonal (Sum.elim (fun x => 2 * Real.cos (ϑ x.1)) fun _ => 2) := by
  ext x y
  rcases x with ⟨c, i⟩ | i <;> rcases y with ⟨d, j⟩ | j
  · by_cases hcd : c = d
    · subst hcd
      fin_cases i <;> fin_cases j <;> simp [rotary, rotPlanes, two_mul]
    · simp [rotary, rotPlanes, hcd]
  · simp [rotary]
  · simp [rotary]
  · by_cases hij : i = j
    · subst hij; simp [rotary]; norm_num
    · simp [rotary, hij]

/-- The structure of a matrix that commutes with `𝓡`: it is block diagonal, and the block of the
plane `c` is `ξ₁ I + ξ₂ J`. -/
private theorem commute_structure {ϑ : pl → ℝ} (hϑ : Angles ϑ)
    {X : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    (h : X * rotary ϑ 1 = rotary ϑ 1 * X) :
    (∀ x j, X (Sum.inl x) (Sum.inr j) = 0) ∧ (∀ x j, X (Sum.inr j) (Sum.inl x) = 0) ∧
      (∀ c d i j, c ≠ d → X (Sum.inl (c, i)) (Sum.inl (d, j)) = 0) ∧
      ∀ c, X (Sum.inl (c, 1)) (Sum.inl (c, 0)) = -X (Sum.inl (c, 0)) (Sum.inl (c, 1)) ∧
        X (Sum.inl (c, 1)) (Sum.inl (c, 1)) = X (Sum.inl (c, 0)) (Sum.inl (c, 0)) := by
  -- `X` commutes with the diagonal matrix `𝓡 + 𝓡⁻¹`
  have hγ : ∀ x y, X x y * (Sum.elim (fun x => 2 * Real.cos (ϑ x.1)) (fun _ => 2) y)
      = (Sum.elim (fun x => 2 * Real.cos (ϑ x.1)) (fun _ => 2) x) * X x y := by
    intro x y
    have h1 : X * (rotary ϑ 1 + rotary ϑ (-1)) = (rotary ϑ 1 + rotary ϑ (-1)) * X := by
      rw [Matrix.mul_add, Matrix.add_mul, h, commute_rotary h (-1)]
    rw [rotary_add_neg] at h1
    have h2 := congrFun (congrFun h1 x) y
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
  -- the diagonal entries of different blocks are different
  have hcos : ∀ c, Real.cos (ϑ c) ≠ 1 := by
    intro c hc
    have hmem := hϑ.2 c
    have := Real.injOn_cos ⟨hmem.1.le, hmem.2.le⟩ ⟨le_rfl, Real.pi_pos.le⟩
      (hc.trans Real.cos_zero.symm)
    exact hmem.1.ne' this
  have hcos' : ∀ c d, c ≠ d → Real.cos (ϑ c) ≠ Real.cos (ϑ d) := by
    intro c d hcd hc
    have h1 := hϑ.2 c
    have h2 := hϑ.2 d
    exact hcd (hϑ.1 (Real.injOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ hc))
  refine ⟨fun x j => ?_, fun x j => ?_, fun c d i j hcd => ?_, fun c => ?_⟩
  · have h1 := hγ (Sum.inl x) (Sum.inr j)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 : X (Sum.inl x) (Sum.inr j) * (Real.cos (ϑ x.1) - 1) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr (hcos _))
  · have h1 := hγ (Sum.inr j) (Sum.inl x)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    have h2 : X (Sum.inr j) (Sum.inl x) * (Real.cos (ϑ x.1) - 1) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr (hcos _))
  · have h1 := hγ (Sum.inl (c, i)) (Sum.inl (d, j))
    simp only [Sum.elim_inl] at h1
    have h2 : X (Sum.inl (c, i)) (Sum.inl (d, j)) * (Real.cos (ϑ c) - Real.cos (ϑ d)) = 0 := by
      linarith
    exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr (hcos' c d hcd))
  · have hs := (Real.sin_pos_of_mem_Ioo (hϑ.2 c)).ne'
    have h1 := congrFun (congrFun h (Sum.inl (c, 0))) (Sum.inl (c, 0))
    have h2 := congrFun (congrFun h (Sum.inl (c, 0))) (Sum.inl (c, 1))
    rw [(mul_rotary_inl ϑ X _ c).1, (rotary_mul_inl ϑ X _ c).1] at h1
    rw [(mul_rotary_inl ϑ X _ c).2, (rotary_mul_inl ϑ X _ c).1] at h2
    constructor
    · exact mul_left_cancel₀ hs (by linarith)
    · exact mul_left_cancel₀ hs (by linarith)

/-- Matrices that turn the planes commute with each other. -/
private theorem rotPlanes_comm (φ ψ : pl → ℝ) (a b : ℤ) :
    rotPlanes φ a * rotPlanes ψ b = rotPlanes ψ b * rotPlanes φ a := by
  ext ⟨c, i⟩ ⟨d, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [rotPlanes, Matrix.of_apply, Fin.sum_univ_two]
  rw [Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp),
    Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp)]
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [hcd]

/-- A point of the unit circle is `(cos φ, sin φ)`. -/
private theorem exists_angle {x y : ℝ} (h : x * x + y * y = 1) :
    ∃ φ : ℝ, x = Real.cos φ ∧ y = Real.sin φ := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, h, Real.sqrt_one]
  have hne : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact ⟨Complex.arg ⟨x, y⟩, by rw [Complex.cos_arg hne, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

/-- **Part (iii), the matrices.** The orthogonal matrices that commute with `𝓡` are the matrices
`blockdiag(rot φ_1, …, rot φ_{u/2}, O')` with orthogonal `O'`. -/
theorem orthogonal_commute_rotary_iff {ϑ : pl → ℝ} (hϑ : Angles ϑ)
    (O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) :
    (O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ ∧ O * rotary ϑ 1 = rotary ϑ 1 * O) ↔
      ∃ φ : pl → ℝ, ∃ O' ∈ Matrix.orthogonalGroup st ℝ,
        O = Matrix.fromBlocks (rotPlanes φ 1) 0 0 O' := by
  constructor
  · rintro ⟨hO, hcomm⟩
    obtain ⟨h1, h2, h3, h4⟩ := commute_structure hϑ hcomm
    have hOO : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hO
    -- the blocks of the planes: `ξ₁² + ξ₂² = 1`
    have hang : ∀ c, ∃ φ : ℝ, O (Sum.inl (c, 0)) (Sum.inl (c, 0)) = Real.cos φ ∧
        O (Sum.inl (c, 0)) (Sum.inl (c, 1)) = Real.sin φ := by
      intro c
      apply exists_angle
      have h5 := congrFun (congrFun hOO (Sum.inl (c, 0))) (Sum.inl (c, 0))
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Finset.sum_eq_single c (fun e _ he => by simp [h3 c e 0 _ (Ne.symm he)]) (by simp)] at h5
      simpa [Fin.sum_univ_two, h1] using h5
    choose φ hφ using hang
    have hblock : O = Matrix.fromBlocks (rotPlanes φ 1) 0 0 O.toBlocks₂₂ := by
      ext x y
      rcases x with ⟨c, i⟩ | i <;> rcases y with ⟨d, j⟩ | j
      · by_cases hcd : c = d
        · subst hcd
          fin_cases i <;> fin_cases j <;> simp [rotPlanes, hφ, h4]
        · simp [rotPlanes, hcd, h3 c d i j hcd]
      · simp [h1]
      · simp [h2]
      · rfl
    refine ⟨φ, O.toBlocks₂₂, ?_, hblock⟩
    rw [mem_orthogonalGroup_iff]
    change O.toBlocks₂₂ * O.toBlocks₂₂ᵀ = 1
    rw [hblock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_inj] at hOO
    simpa using hOO.2.2.2
  · rintro ⟨φ, O', hO', rfl⟩
    have h1 : O' * O'ᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hO'
    constructor
    · rw [mem_orthogonalGroup_iff]
      change Matrix.fromBlocks (rotPlanes φ 1) 0 0 O' * (Matrix.fromBlocks (rotPlanes φ 1) 0 0 O')ᵀ
        = 1
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp [rotPlanes_mul_transpose, h1]
    · simp [rotary, Matrix.fromBlocks_multiply, rotPlanes_comm φ ϑ]

/-- The antisymmetric matrices that commute with `𝓡 = rotary ϑ 1`. -/
noncomputable def skewCommute (ϑ : pl → ℝ) :
    Submodule ℝ (Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) where
  carrier := {X | Xᵀ = -X ∧ X * rotary ϑ 1 = rotary ϑ 1 * X}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    exact ⟨by rw [Matrix.transpose_add, hX, hY, neg_add], by rw [add_mul, mul_add, hX', hY']⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    rintro a X ⟨hX, hX'⟩
    exact ⟨by rw [Matrix.transpose_smul, hX, smul_neg], by rw [smul_mul_assoc, mul_smul_comm, hX']⟩

/-- `blockdiag(f_1 J, f_2 J, …)` with `J = (0 1; −1 0)`. -/
private def skewPlanes (f : pl → ℝ) : Matrix (pl × Fin 2) (pl × Fin 2) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (if x.2 = y.2 then 0 else if x.2 = 0 then f x.1 else -f x.1) else 0

omit [Fintype pl] in
private theorem skewPlanes_transpose (f : pl → ℝ) : (skewPlanes f)ᵀ = -skewPlanes f := by
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp [skewPlanes]
  · simp [skewPlanes, hcd, Ne.symm hcd]

private theorem skewPlanes_comm (f φ : pl → ℝ) (k : ℤ) :
    skewPlanes f * rotPlanes φ k = rotPlanes φ k * skewPlanes f := by
  ext ⟨c, i⟩ ⟨d, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [rotPlanes, skewPlanes, Matrix.of_apply, Fin.sum_univ_two]
  rw [Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp),
    Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp)]
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [hcd]

/-- The antisymmetric matrix with the entries `g` above the diagonal. -/
private def skewOf [LinearOrder st] (g : {p : st × st // p.1 < p.2} → ℝ) : Matrix st st ℝ :=
  Matrix.of fun i j =>
    if h : i < j then g ⟨(i, j), h⟩ else if h' : j < i then -g ⟨(j, i), h'⟩ else 0

omit [Fintype st] [DecidableEq st] in
private theorem skewOf_transpose [LinearOrder st] (g : {p : st × st // p.1 < p.2} → ℝ) :
    (skewOf g)ᵀ = -skewOf g := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skewOf, h, not_lt.2 h.le]
  · simp [skewOf]
  · simp [skewOf, h, not_lt.2 h.le]

/-- An antisymmetric matrix that commutes with `𝓡` is a free choice of one number for every plane
and of the entries above the diagonal of the stationary block. -/
private noncomputable def skewCommuteEquiv [LinearOrder st] {ϑ : pl → ℝ} (hϑ : Angles ϑ) :
    skewCommute (st := st) ϑ ≃ₗ[ℝ] (pl → ℝ) × ({p : st × st // p.1 < p.2} → ℝ) where
  toFun X := (fun c => X.1 (Sum.inl (c, 0)) (Sum.inl (c, 1)),
    fun p => X.1 (Sum.inr p.1.1) (Sum.inr p.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.fromBlocks (skewPlanes f.1) 0 0 (skewOf f.2), by
    constructor
    · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, skewPlanes_transpose,
        skewOf_transpose]
      simp
    · simp [rotary, Matrix.fromBlocks_multiply, skewPlanes_comm]⟩
  left_inv X := by
    obtain ⟨X, hX, hcomm⟩ := X
    obtain ⟨h1, h2, h3, h4⟩ := commute_structure hϑ hcomm
    have hX' : ∀ x y, X y x = -X x y := fun x y => congrFun (congrFun hX x) y
    have hd : ∀ x, X x x = 0 := fun x => by linarith [hX' x x]
    apply Subtype.ext
    ext x y
    rcases x with ⟨c, i⟩ | i <;> rcases y with ⟨d, j⟩ | j
    · by_cases hcd : c = d
      · subst hcd
        fin_cases i <;> fin_cases j <;> simp [skewPlanes, h4, hd]
      · simp [skewPlanes, hcd, h3 c d i j hcd]
    · simp [h1]
    · simp [h2]
    · rcases lt_trichotomy i j with h | rfl | h
      · simp [skewOf, h]
      · simp [skewOf, hd]
      · simp [skewOf, h, not_lt.2 h.le, hX' (Sum.inr j) (Sum.inr i)]
  right_inv f := by
    ext x
    · simp [skewPlanes]
    · simp [skewOf, x.2]

omit [DecidableEq st] in
/-- There are `N (N − 1) / 2` pairs `i < j`. -/
private theorem card_lt_pairs [LinearOrder st] :
    Fintype.card {p : st × st // p.1 < p.2} = Fintype.card st * (Fintype.card st - 1) / 2 := by
  rw [Fintype.card_subtype]
  have hswap : (Finset.univ.filter fun p : st × st => p.2 < p.1).card
      = (Finset.univ.filter fun p : st × st => p.1 < p.2).card :=
    Finset.card_equiv (Equiv.prodComm st st) (by simp)
  have hdisj : Disjoint (Finset.univ.filter fun p : st × st => p.1 < p.2)
      (Finset.univ.filter fun p : st × st => p.2 < p.1) := by
    rw [Finset.disjoint_filter]
    exact fun p _ h => not_lt.2 h.le
  have hunion : (Finset.univ.filter fun p : st × st => p.1 < p.2)
      ∪ (Finset.univ.filter fun p : st × st => p.2 < p.1) = (Finset.univ : Finset st).offDiag := by
    ext p
    simp [lt_or_lt_iff_ne]
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.offDiag_card, hswap, Finset.card_univ] at h1
  rw [Nat.mul_sub_one, h1]
  omega

/-- **Part (iii), the dimension** `u/2 + (q−u)(q−u−1)/2`. -/
theorem finrank_skewCommute {ϑ : pl → ℝ} (hϑ : Angles ϑ) :
    Module.finrank ℝ (skewCommute (st := st) ϑ)
      = Fintype.card pl + Fintype.card st * (Fintype.card st - 1) / 2 := by
  let e := Fintype.equivFin st
  let _ : LinearOrder st := LinearOrder.lift' e e.injective
  rw [(skewCommuteEquiv (st := st) hϑ).finrank_eq, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi, card_lt_pairs]

/-! ### Part (iv) -/

/-- `s'_δ(a, b, b') = N(a)ʳ 𝓡_u^δ (N(b)ʳ)ᵀ + N(a)ˢ (N(b')ˢ)ᵀ`: the turned entries of the key come
from `b` and its stationary entries from `b'`. -/
noncomputable def scoreOffset (ϑ : pl → ℝ) (ε : ℝ) (δ : ℤ) (a b b' : (pl × Fin 2) ⊕ st → ℝ) : ℝ :=
  (fun x => rmsRow ε a (Sum.inl x)) ⬝ᵥ (rotPlanes ϑ δ *ᵥ fun x => rmsRow ε b (Sum.inl x))
    + (fun j => rmsRow ε a (Sum.inr j)) ⬝ᵥ fun j => rmsRow ε b' (Sum.inr j)

/-- `s'_δ(a, b, b) = s_δ(a, b)`. -/
private theorem scoreOffset_self (ϑ : pl → ℝ) (ε : ℝ) (δ : ℤ) (a b : (pl × Fin 2) ⊕ st → ℝ) :
    scoreOffset ϑ ε δ a b b = score ϑ ε δ a b := by
  unfold scoreOffset score rotary
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **Part (iv), `ε > 0`.** -/
theorem scoresOffset_eps_pos {ϑ : pl → ℝ} {ε : ℝ} (hε : 0 < ε)
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ δ : ℤ, δ = 0 ∨ δ = 1 → ∀ a b b',
      scoreOffset ϑ ε δ (a ᵥ* A) (b ᵥ* B) (b' ᵥ* B) = scoreOffset ϑ ε δ a b b') :
    A = B ∧ A ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ ∧
      A * rotary ϑ 1 = rotary ϑ 1 * A := by
  refine scores_eps_pos hε A B hA hB fun δ hδ a b => ?_
  rw [← scoreOffset_self, ← scoreOffset_self]
  exact h δ hδ a b b

/-- **Part (iv), `ε = 0`.** -/
theorem scoresOffset_eps_zero {ϑ : pl → ℝ}
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ δ : ℤ, δ = 0 ∨ δ = 1 → ∀ a b b', a ≠ 0 → b ≠ 0 → b' ≠ 0 →
      scoreOffset ϑ 0 δ (a ᵥ* A) (b ᵥ* B) (b' ᵥ* B) = scoreOffset ϑ 0 δ a b b') :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
      O * rotary ϑ 1 = rotary ϑ 1 * O ∧ A = α • O ∧ B = β • O := by
  refine scores_eps_zero A B hA hB fun δ hδ a b ha hb => ?_
  rw [← scoreOffset_self, ← scoreOffset_self]
  exact h δ hδ a b b ha hb hb

/-- The two terms of `s'_δ` are kept by an orthogonal matrix that commutes with `𝓡`. -/
private theorem offset_form {ϑ : pl → ℝ} (hϑ : Angles ϑ)
    {O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ)
    (hcomm : O * rotary ϑ 1 = rotary ϑ 1 * O) (δ : ℤ) (x y y' : (pl × Fin 2) ⊕ st → ℝ) :
    (fun i => (x ᵥ* O) (Sum.inl i)) ⬝ᵥ (rotPlanes ϑ δ *ᵥ fun i => (y ᵥ* O) (Sum.inl i))
        + (fun j => (x ᵥ* O) (Sum.inr j)) ⬝ᵥ (fun j => (y' ᵥ* O) (Sum.inr j))
      = (fun i => x (Sum.inl i)) ⬝ᵥ (rotPlanes ϑ δ *ᵥ fun i => y (Sum.inl i))
        + (fun j => x (Sum.inr j)) ⬝ᵥ fun j => y' (Sum.inr j) := by
  obtain ⟨φ, O', hO', rfl⟩ := (orthogonal_commute_rotary_iff hϑ O).mp ⟨hO, hcomm⟩
  have hl : ∀ z : (pl × Fin 2) ⊕ st → ℝ,
      (fun i => (z ᵥ* Matrix.fromBlocks (rotPlanes φ 1) 0 0 O') (Sum.inl i))
        = (fun i => z (Sum.inl i)) ᵥ* rotPlanes φ 1 := by
    intro z
    funext i
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  have hr : ∀ z : (pl × Fin 2) ⊕ st → ℝ,
      (fun i => (z ᵥ* Matrix.fromBlocks (rotPlanes φ 1) 0 0 O') (Sum.inr i))
        = (fun i => z (Sum.inr i)) ᵥ* O' := by
    intro z
    funext i
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  have h1 : O' * O'ᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hO'
  have h2 := form_vecMul O' O' 1 (fun i => x (Sum.inr i)) (fun i => y' (Sum.inr i))
  rw [Matrix.mul_one, h1, Matrix.one_mulVec, Matrix.one_mulVec] at h2
  rw [hl, hl, hr, hr, form_vecMul, h2, rotPlanes_comm φ ϑ, Matrix.mul_assoc,
    rotPlanes_mul_transpose, Matrix.mul_one]

/-- **Part (iv), the converse, any `ε`.** -/
theorem scoreOffset_mul_orthogonal (ϑ : pl → ℝ) (ε : ℝ)
    {O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ)
    (hcomm : O * rotary ϑ 1 = rotary ϑ 1 * O) (hϑ : Angles ϑ) (δ : ℤ)
    (a b b' : (pl × Fin 2) ⊕ st → ℝ) :
    scoreOffset ϑ ε δ (a ᵥ* O) (b ᵥ* O) (b' ᵥ* O) = scoreOffset ϑ ε δ a b b' := by
  unfold scoreOffset
  rw [rmsRow_vecMul_orthogonal ε hO, rmsRow_vecMul_orthogonal ε hO, rmsRow_vecMul_orthogonal ε hO]
  exact offset_form hϑ hO hcomm δ _ _ _

/-- **Part (iv), the converse, `ε = 0`.** -/
theorem scoreOffset_zero_smul_orthogonal (ϑ : pl → ℝ)
    {O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ)
    (hcomm : O * rotary ϑ 1 = rotary ϑ 1 * O) (hϑ : Angles ϑ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (δ : ℤ) (a b b' : (pl × Fin 2) ⊕ st → ℝ) :
    scoreOffset ϑ 0 δ (a ᵥ* (α • O)) (b ᵥ* (β • O)) (b' ᵥ* (β • O)) = scoreOffset ϑ 0 δ a b b' := by
  unfold scoreOffset
  rw [rmsRow_zero_vecMul_smul hO hα, rmsRow_zero_vecMul_smul hO hβ, rmsRow_zero_vecMul_smul hO hβ]
  exact offset_form hϑ hO hcomm δ _ _ _

/-! ### Part (v) -/

/-- **Part (v), `δ = 0` alone does not suffice when a plane is turned.** There is an orthogonal
matrix `S` that keeps all scores for `δ = 0`, for every `ε`, and for which the conclusion of
part (i) fails with `A = B = S`: it does not commute with `𝓡`, and it is no positive multiple of
an orthogonal matrix that commutes with `𝓡`. -/
theorem exists_scores_zero_not_commute [Nonempty pl] {ϑ : pl → ℝ} (hϑ : Angles ϑ) :
    ∃ S ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
      (∀ ε : ℝ, ∀ a b, score ϑ ε 0 (a ᵥ* S) (b ᵥ* S) = score ϑ ε 0 a b) ∧
        S * rotary (st := st) ϑ 1 ≠ rotary ϑ 1 * S ∧
        ∀ α : ℝ, 0 < α → ∀ O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ, S = α • O →
          O * rotary (st := st) ϑ 1 ≠ rotary ϑ 1 * O := by
  obtain ⟨c⟩ := ‹Nonempty pl›
  -- `S = diag(1, -1, 1, …, 1)`, with the sign at the second entry of the plane `c`
  let s : (pl × Fin 2) ⊕ st → ℝ := fun x => if x = Sum.inl (c, 1) then -1 else 1
  have hS : Matrix.diagonal s ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ := by
    rw [mem_orthogonalGroup_iff]
    change Matrix.diagonal s * (Matrix.diagonal s)ᵀ = 1
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    by_cases hx : x = Sum.inl (c, 1) <;> simp [s, hx]
  have hne : Matrix.diagonal s * rotary (st := st) ϑ 1 ≠ rotary ϑ 1 * Matrix.diagonal s := by
    intro h
    have h1 := congrFun (congrFun h (Sum.inl (c, 0))) (Sum.inl (c, 1))
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    have h2 := Real.sin_pos_of_mem_Ioo (hϑ.2 c)
    simp [s, rotary, rotPlanes] at h1
    linarith
  refine ⟨Matrix.diagonal s, hS, fun ε a b => ?_, hne, fun α hα O _ hSO hcomm => hne ?_⟩
  · unfold score
    rw [rmsRow_vecMul_orthogonal ε hS, rmsRow_vecMul_orthogonal ε hS, form_vecMul, rotary_zero,
      Matrix.mul_one]
    have h1 : Matrix.diagonal s * (Matrix.diagonal s)ᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hS
    rw [h1]
  · rw [hSO, Matrix.smul_mul, Matrix.mul_smul, hcomm]

omit [Fintype pl] [Fintype st] in
/-- Without a turned plane, `𝓡^δ` does not depend on `δ`. -/
private theorem rotary_of_isEmpty [IsEmpty pl] (ϑ : pl → ℝ) (δ δ' : ℤ) :
    (rotary ϑ δ : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) = rotary ϑ δ' := by
  unfold rotary
  rw [Subsingleton.elim (rotPlanes ϑ δ) (rotPlanes ϑ δ')]

/-- **Part (v), `u = 0`, `ε > 0`.** Without a turned plane, the hypothesis for `δ = 0` alone gives
the conclusion of part (i). -/
theorem scores_zero_of_isEmpty_pos [IsEmpty pl] (ϑ : pl → ℝ) {ε : ℝ} (hε : 0 < ε)
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ a b, score ϑ ε 0 (a ᵥ* A) (b ᵥ* B) = score ϑ ε 0 a b) :
    A = B ∧ A ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ ∧
      A * rotary ϑ 1 = rotary ϑ 1 * A := by
  refine scores_core_pos ϑ hε hA hB 0 fun δ _ a b => ?_
  unfold score at h ⊢
  rw [rotary_of_isEmpty ϑ δ 0]
  exact h a b

/-- **Part (v), `u = 0`, `ε = 0`.** -/
theorem scores_zero_of_isEmpty_zero [IsEmpty pl] (ϑ : pl → ℝ)
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ a b, a ≠ 0 → b ≠ 0 → score ϑ 0 0 (a ᵥ* A) (b ᵥ* B) = score ϑ 0 0 a b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
      O * rotary ϑ 1 = rotary ϑ 1 * O ∧ A = α • O ∧ B = β • O := by
  refine scores_core_zero ϑ hA hB 0 fun δ _ a b ha hb => ?_
  unfold score at h ⊢
  rw [rotary_of_isEmpty ϑ δ 0]
  exact h a b ha hb

/-- **Part (v), `δ ∈ {1, 2}`, `ε > 0`.** -/
theorem scores_one_two_eps_pos {ϑ : pl → ℝ} {ε : ℝ} (hε : 0 < ε)
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ δ : ℤ, δ = 1 ∨ δ = 2 → ∀ a b, score ϑ ε δ (a ᵥ* A) (b ᵥ* B) = score ϑ ε δ a b) :
    A = B ∧ A ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ ∧
      A * rotary ϑ 1 = rotary ϑ 1 * A := by
  exact scores_core_pos ϑ hε hA hB 1 h

/-- **Part (v), `δ ∈ {1, 2}`, `ε = 0`.** -/
theorem scores_one_two_eps_zero {ϑ : pl → ℝ}
    (A B : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det)
    (h : ∀ δ : ℤ, δ = 1 ∨ δ = 2 → ∀ a b, a ≠ 0 → b ≠ 0 →
      score ϑ 0 δ (a ᵥ* A) (b ᵥ* B) = score ϑ 0 δ a b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ O ∈ Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
      O * rotary ϑ 1 = rotary ϑ 1 * O ∧ A = α • O ∧ B = β • O := by
  exact scores_core_zero ϑ hA hB 1 h


/-- **Part (iii), the group.** The orthogonal matrices that commute with `𝓡` form a group. -/
theorem exists_subgroup_commute_rotary (ϑ : pl → ℝ) :
    ∃ S : Subgroup (Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ),
      ∀ O : Matrix.orthogonalGroup ((pl × Fin 2) ⊕ st) ℝ,
        O ∈ S ↔ (O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) * rotary ϑ 1
          = rotary ϑ 1 * (O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) := by
  refine ⟨{ carrier := {O | (O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) * rotary ϑ 1
              = rotary ϑ 1 * (O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ)}
            one_mem' := ?_
            mul_mem' := ?_
            inv_mem' := ?_ }, fun O => Iff.rfl⟩
  · intro O P hO hP
    exact Commute.mul_left (show Commute _ _ from hO) (show Commute _ _ from hP)
  · exact Commute.one_left _
  · intro O hO
    change star (O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ) * rotary ϑ 1
      = rotary ϑ 1 * star (O : Matrix ((pl × Fin 2) ⊕ st) ((pl × Fin 2) ⊕ st) ℝ)
    have h1 := Matrix.mem_unitaryGroup_iff.1 O.2
    have h2 := Matrix.mem_unitaryGroup_iff'.1 O.2
    calc _ = star O.1 * rotary ϑ 1 * (O.1 * star O.1) := by rw [h1, mul_one]
      _ = star O.1 * (rotary ϑ 1 * O.1) * star O.1 := by simp only [mul_assoc]
      _ = star O.1 * (O.1 * rotary ϑ 1) * star O.1 := by rw [show _ = _ from hO]
      _ = (star O.1 * O.1) * rotary ϑ 1 * star O.1 := by simp only [mul_assoc]
      _ = _ := by rw [h2, one_mul]

end NanoRecord
