import SkipsLean.OneHot.Quadrics

/-!
# On one-hot inputs only orthogonal changes of basis pass after the first attention block

Paper (extended abstract): the appendix on language models, the analogue for one-hot inputs of the
lemma on RMSNorm and changes of basis. A change of basis at a hidden state multiplies the writes
into it by `G` on the right and its reads by `M⁻¹` on the left. It preserves the function if
`N_ε (r G) = N_ε (r) M` for every row `r` that the hidden state takes.

* `OffQuadrics`: the rows of the hidden state `h_j` on one-hot inputs are not zero and lie on no
  common quadric: a polynomial of degree at most two that is constant on them is constant.
* `OffQuadrics.eq_of_vecMul_eq`: without normalization, `r G = r M` for these rows gives `G = M`.
* `OffQuadrics.orthogonal_of_rmsRow`: for `ε > 0`, `G` is orthogonal and `M = G`.
* `QuadricFree.orthogonal_of_rmsRow_zero`: for `ε = 0`, `M` is orthogonal and `G = c M` with a
  number `c > 0`. Here `QuadricFree` is enough, the condition on quadrics `r Q rᵀ = 0`.
* `exists_offQuadrics_attentionPosMlp`, `exists_offQuadrics_attentionPosGated`: weights at which a
  hidden state after the first block has the property, for `V ≥ d + 1`, without normalization and
  for `ε > 0`, without skips and with identity skips. The word vectors are close to each other,
  `v + η y` with a small `η` and `d + 1` affinely independent rows `y`. To first order in `η` every
  block is linear, and the row at the token `t` of the sequence with the word `p` at `t` and the
  word `q` elsewhere is `y_p A + y_q B` with invertible matrices `A` and `B`.

With `V = d` the statement for `ε > 0` is false: with one head and without skips the rows of `h_1`
are averages of `d` rows, so they lie on a hyperplane `r uᵀ = 1`, and a matrix `G = c M` with
`M Mᵀ = 1 - τ uᵀ u` passes for a suitable `c`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

section General

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

omit [DecidableEq d] [Fintype dOut] in
/-- **The rows of the hidden state `h_j` on one-hot inputs are not zero and lie on no common
quadric:** if `r Q rᵀ + r lᵀ = κ` for all these rows `r`, with a symmetric matrix `Q`, a row `l` and
a number `κ`, then `Q = 0` and `l = 0`. The matrices `S` are the skips. -/
def OffQuadrics (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut)
    (j : Fin (L + 1)) : Prop :=
  (∀ (c : T → V) (t : T), hidden A S θ (oneHot c) j t ≠ 0) ∧
    ∀ (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ), Qᵀ = Q →
      (∀ (c : T → V) (t : T), (hidden A S θ (oneHot c) j t ᵥ* Q) ⬝ᵥ hidden A S θ (oneHot c) j t
        + hidden A S θ (oneHot c) j t ⬝ᵥ l = κ) → Q = 0 ∧ l = 0

/-! ### Helpers: families of rows on no common quadric -/

section Rows

variable {ι : Type*} {r : ι → d → ℝ}

omit [DecidableEq d] in
/-- Helper: a squared norm is nonnegative. -/
private theorem dot_self_nonneg_oqx (v : d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

omit [DecidableEq d] in
/-- Helper: `r G Gᵀ rᵀ = |r G|²`. -/
private theorem quad_mul_transpose_oqx (G : Matrix d d ℝ) (v : d → ℝ) :
    (v ᵥ* (G * Gᵀ)) ⬝ᵥ v = (v ᵥ* G) ⬝ᵥ (v ᵥ* G) := by
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

/-- Helper: **if the rows `r i` lie on no common quadric `r Q rᵀ = 0` and all of them are
eigenvectors of `B`, then `B` is a multiple of `1`.** For an antisymmetric matrix `S` the form
`r B S rᵀ = λ r S rᵀ` vanishes on the rows, so `B S` is antisymmetric. -/
private theorem scalar_of_eigen_oqx [Nonempty d]
    (hq : ∀ Q : Matrix d d ℝ, Qᵀ = Q → (∀ i, (r i ᵥ* Q) ⬝ᵥ r i = 0) → Q = 0)
    {B : Matrix d d ℝ} (hB : ∀ i, ∃ q : ℝ, r i ᵥ* B = q • r i) :
    ∃ β : ℝ, B = β • (1 : Matrix d d ℝ) := by
  -- the entries of `B S + (B S)ᵀ = 0` for `S = E_ab - E_ba`
  have key : ∀ a b x y : d, B x a * (if b = y then 1 else 0) - B x b * (if a = y then 1 else 0)
      + (B y a * (if b = x then 1 else 0) - B y b * (if a = x then 1 else 0)) = 0 := by
    intro a b x y
    let N : Matrix d d ℝ := B * Matrix.single a b (1 : ℝ) - B * Matrix.single b a (1 : ℝ)
    have hN : ∀ x y, N x y
        = B x a * (if b = y then 1 else 0) - B x b * (if a = y then 1 else 0) := by
      intro x y
      simp [N, Matrix.mul_apply, Matrix.single_apply, ite_and]
    have h0 : N + Nᵀ = 0 := by
      refine hq _ (by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]) fun i => ?_
      obtain ⟨q, e⟩ := hB i
      -- `r B S rᵀ = q r S rᵀ = 0`
      have h1 : (r i ᵥ* N) ⬝ᵥ r i = 0 := by
        have hs : ∀ a b : d, (r i ᵥ* Matrix.single a b (1 : ℝ)) ⬝ᵥ r i = r i a * r i b := by
          intro a b
          simp [Matrix.vecMul, dotProduct, Matrix.single_apply, ite_and]
        simp only [N, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, e, Matrix.smul_vecMul,
          sub_dotProduct, smul_dotProduct, hs, smul_eq_mul]
        ring
      rw [Matrix.vecMul_add, add_dotProduct, h1, zero_add, Matrix.vecMul_transpose,
        dotProduct_comm, Matrix.dotProduct_mulVec, h1]
    have h1 := congrFun (congrFun h0 x) y
    rw [Matrix.add_apply, Matrix.transpose_apply, hN, hN, Matrix.zero_apply] at h1
    exact h1
  -- off the diagonal `B` vanishes, and its diagonal is constant
  have h1 : ∀ a b, a ≠ b → B b a = 0 := by
    intro a b hab
    have h := key a b b b
    simp only [ite_true, hab, ite_false] at h
    linarith
  have h2 : ∀ a b, B a a = B b b := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    have h := key a b a b
    simp only [ite_true, hab, Ne.symm hab, ite_false] at h
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty d›
  refine ⟨B i₀ i₀, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · rw [ite_eq_left hij, mul_one, ← hij, h2 i i₀]
  · rw [ite_eq_right hij, mul_zero, h1 j i (Ne.symm hij)]

omit [DecidableEq d] in
/-- Helper: the root in `N_ε` is positive on nonzero rows, for `ε ≥ 0`. -/
private theorem rms_sqrt_pos_oqx {ε : ℝ} (hε : 0 ≤ ε) {v : d → ℝ} (hv : v ≠ 0) :
    0 < Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 hv
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have h1 : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (dot_self_nonneg_oqx v) (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))
  exact Real.sqrt_pos.2 (by positivity)

/-- Helper: an invertible matrix keeps nonzero rows nonzero. -/
private theorem vecMul_ne_zero_oqx {G : Matrix d d ℝ} (hG : IsUnit G.det) {v : d → ℝ}
    (hv : v ≠ 0) : v ᵥ* G ≠ 0 :=
  fun h => hv (Matrix.eq_zero_of_vecMul_eq_zero hG.ne_zero h)

/-- Helper: the case `ε > 0` for a family of nonzero rows on no common quadric. -/
private theorem orthogonal_of_rows_oqx [Nonempty d] (h0 : ∀ i, r i ≠ 0)
    (hq : ∀ (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ), Qᵀ = Q →
      (∀ i, (r i ᵥ* Q) ⬝ᵥ r i + r i ⬝ᵥ l = κ) → Q = 0 ∧ l = 0) {ε : ℝ} (hε : 0 < ε)
    {G M : Matrix d d ℝ} (hG : IsUnit G.det)
    (hN : ∀ i, rmsRow ε (r i ᵥ* G) = rmsRow ε (r i) ᵥ* M) : G * Gᵀ = 1 ∧ M = G := by
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  -- there is a row, because `Q = 1` is not `0`
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact one_ne_zero (hq 1 0 0 Matrix.transpose_one fun i => isEmptyElim i).1
  -- `N_ε (r G) = N_ε (r) M` reads `r M = q r G` with the quotient `q > 0` of the two factors
  have h1 : ∀ i, r i ᵥ* M = (Real.sqrt ((r i ⬝ᵥ r i) / (Fintype.card d : ℝ) + ε)
      * (Real.sqrt (((r i ᵥ* G) ⬝ᵥ (r i ᵥ* G)) / (Fintype.card d : ℝ) + ε))⁻¹)
        • (r i ᵥ* G) := by
    intro i
    have h := hN i
    unfold rmsRow at h
    rw [Matrix.smul_vecMul] at h
    rw [mul_smul, h, smul_smul, mul_inv_cancel₀ (rms_sqrt_pos_oqx hε.le (h0 i)).ne', one_smul]
  -- so all rows are eigenvectors of `M G⁻¹`, and `M = β G`
  obtain ⟨β, hβ⟩ := scalar_of_eigen_oqx (r := r) (B := M * G⁻¹)
    (fun Q hQ h => (hq Q 0 0 hQ fun i => by rw [h i, dotProduct_zero, add_zero]).1) fun i =>
      ⟨_, by rw [← Matrix.vecMul_vecMul, h1 i, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one]⟩
  have hM : M = β • G := by
    rw [← Matrix.mul_one M, ← Matrix.nonsing_inv_mul _ hG, ← Matrix.mul_assoc, hβ,
      Matrix.smul_mul, Matrix.one_mul]
  -- the factor of every row is `β`
  have h2 : ∀ i, Real.sqrt ((r i ⬝ᵥ r i) / (Fintype.card d : ℝ) + ε)
      = β * Real.sqrt (((r i ᵥ* G) ⬝ᵥ (r i ᵥ* G)) / (Fintype.card d : ℝ) + ε) := by
    intro i
    have hx := vecMul_ne_zero_oqx hG (h0 i)
    have h := h1 i
    rw [hM, Matrix.vecMul_smul] at h
    have h' : β = _ := smul_left_injective ℝ hx h
    rw [h', inv_mul_cancel_right₀ (rms_sqrt_pos_oqx hε.le hx).ne']
  have hβ0 : 0 < β := by
    have h := h2 i₀
    have h3 := rms_sqrt_pos_oqx hε.le (h0 i₀)
    rw [h] at h3
    exact (pos_iff_pos_of_mul_pos h3).2 (rms_sqrt_pos_oqx hε.le (vecMul_ne_zero_oqx hG (h0 i₀)))
  -- squared: `r (β² G Gᵀ - 1) rᵀ = d ε (1 - β²)`
  have h3 : ∀ i, (r i ᵥ* (β ^ 2 • (G * Gᵀ) - 1)) ⬝ᵥ r i + r i ⬝ᵥ 0
      = Fintype.card d * ε * (1 - β ^ 2) := by
    intro i
    have h := congrArg (· ^ 2) (h2 i)
    simp only [mul_pow] at h
    rw [Real.sq_sqrt (by have := dot_self_nonneg_oqx (r i); positivity),
      Real.sq_sqrt (by have := dot_self_nonneg_oqx (r i ᵥ* G); positivity)] at h
    rw [dotProduct_zero, add_zero, Matrix.vecMul_sub, Matrix.vecMul_one, sub_dotProduct,
      Matrix.vecMul_smul, smul_dotProduct, quad_mul_transpose_oqx, smul_eq_mul]
    field_simp at h
    linarith
  have h4 := (hq _ 0 _ (by simp [Matrix.transpose_sub, Matrix.transpose_mul]) h3).1
  have h5 := h3 i₀
  rw [h4, Matrix.vecMul_zero, zero_dotProduct, dotProduct_zero, add_zero] at h5
  have h6 : 1 - β ^ 2 = 0 := (mul_eq_zero.1 h5.symm).resolve_left (by positivity)
  have h7 : β = 1 := by nlinarith
  rw [h7, one_pow, one_smul] at h4
  exact ⟨sub_eq_zero.1 h4, by rw [hM, h7, one_smul]⟩

/-- Helper: the case `ε = 0` for a family of rows. -/
private theorem orthogonal_of_rows_zero_oqx [Nonempty d]
    (hq : ∀ Q : Matrix d d ℝ, Qᵀ = Q → (∀ i, (r i ᵥ* Q) ⬝ᵥ r i = 0) → Q = 0)
    {G M : Matrix d d ℝ} (hG : IsUnit G.det)
    (hN : ∀ i, rmsRow 0 (r i ᵥ* G) = rmsRow 0 (r i) ᵥ* M) :
    M * Mᵀ = 1 ∧ ∃ c : ℝ, 0 < c ∧ G = c • M := by
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  -- there is a nonzero row, because `Q = 1` is not `0`
  obtain ⟨i₀, hi₀⟩ : ∃ i, r i ≠ 0 := by
    by_contra hne
    push Not at hne
    exact one_ne_zero (hq 1 Matrix.transpose_one fun i => by rw [hne i, dotProduct_zero])
  -- `r G = q r M` with the quotient `q > 0` of the two roots
  have h1 : ∀ i, r i ≠ 0 → r i ᵥ* G
      = (Real.sqrt (((r i ᵥ* G) ⬝ᵥ (r i ᵥ* G)) / (Fintype.card d : ℝ) + 0)
        * (Real.sqrt ((r i ⬝ᵥ r i) / (Fintype.card d : ℝ) + 0))⁻¹) • (r i ᵥ* M) := by
    intro i hi
    have h := hN i
    unfold rmsRow at h
    rw [Matrix.smul_vecMul] at h
    rw [mul_smul, ← h, smul_smul,
      mul_inv_cancel₀ (rms_sqrt_pos_oqx le_rfl (vecMul_ne_zero_oqx hG hi)).ne', one_smul]
  -- so `|r M| = |r|` for every row, and `M` is orthogonal
  have h2 : ∀ i, (r i ᵥ* M) ⬝ᵥ (r i ᵥ* M) = r i ⬝ᵥ r i := by
    intro i
    by_cases hi : r i = 0
    · rw [hi, Matrix.zero_vecMul]
    have hx := vecMul_ne_zero_oqx hG hi
    have s1 := rms_sqrt_pos_oqx le_rfl hx
    have s2 := rms_sqrt_pos_oqx le_rfl hi
    have q1 := Real.sq_sqrt (Real.sqrt_pos.1 s1).le
    have q2 := Real.sq_sqrt (Real.sqrt_pos.1 s2).le
    have h := congrArg (fun v => v ⬝ᵥ v) (h1 i hi)
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    generalize Real.sqrt (((r i ᵥ* G) ⬝ᵥ (r i ᵥ* G)) / (Fintype.card d : ℝ) + 0) = u at *
    generalize Real.sqrt ((r i ⬝ᵥ r i) / (Fintype.card d : ℝ) + 0) = u' at *
    rw [add_zero, eq_div_iff hd.ne'] at q1 q2
    rw [← q1] at h
    rw [← q2]
    field_simp at h
    linarith
  have h3 : M * Mᵀ = 1 := by
    refine sub_eq_zero.1 (hq _ (by simp [Matrix.transpose_sub, Matrix.transpose_mul]) fun i => ?_)
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_dotProduct, quad_mul_transpose_oqx, h2, sub_self]
  -- all rows are eigenvectors of `G Mᵀ`, so `G = c M`
  have h4 : ∀ i, r i ≠ 0 → r i ᵥ* (G * Mᵀ)
      = (Real.sqrt (((r i ᵥ* G) ⬝ᵥ (r i ᵥ* G)) / (Fintype.card d : ℝ) + 0)
        * (Real.sqrt ((r i ⬝ᵥ r i) / (Fintype.card d : ℝ) + 0))⁻¹) • r i := by
    intro i hi
    rw [← Matrix.vecMul_vecMul]
    nth_rewrite 1 [h1 i hi]
    rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, h3, Matrix.vecMul_one]
  obtain ⟨c, hc⟩ := scalar_of_eigen_oqx (r := r) (B := G * Mᵀ) hq fun i => by
    by_cases hi : r i = 0
    · exact ⟨0, by rw [hi, Matrix.zero_vecMul, smul_zero]⟩
    · exact ⟨_, h4 i hi⟩
  refine ⟨h3, c, ?_, ?_⟩
  · have h := h4 i₀ hi₀
    rw [hc, Matrix.vecMul_smul, Matrix.vecMul_one] at h
    have h' : c = _ := smul_left_injective ℝ hi₀ h
    rw [h']
    exact mul_pos (rms_sqrt_pos_oqx le_rfl (vecMul_ne_zero_oqx hG hi₀))
      (inv_pos.2 (rms_sqrt_pos_oqx le_rfl hi₀))
  · rw [← Matrix.mul_one G, ← mul_eq_one_comm.1 h3, ← Matrix.mul_assoc, hc, Matrix.smul_mul,
      Matrix.one_mul]

end Rows

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- **Without normalization:** two matrices that agree on all rows of `h_j` on one-hot inputs are
equal. -/
theorem OffQuadrics.eq_of_vecMul_eq {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {θ : Params A V dOut} {j : Fin (L + 1)} (h : OffQuadrics A S θ j) {G M : Matrix d d ℝ}
    (hN : ∀ (c : T → V) (t : T),
      hidden A S θ (oneHot c) j t ᵥ* G = hidden A S θ (oneHot c) j t ᵥ* M) :
    G = M := by
  ext i k
  have h1 := (h.2 0 (fun i => G i k - M i k) 0 Matrix.transpose_zero fun c t => by
    have h2 := congrFun (hN c t) k
    rw [Matrix.vecMul_zero, zero_dotProduct, zero_add]
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h2).2
  exact sub_eq_zero.1 (congrFun h1 i)

omit [Fintype T] [Fintype dOut] in
/-- **`ε > 0`:** an invertible matrix `G` with `N_ε (r G) = N_ε (r) M` for all rows `r` of `h_j` on
one-hot inputs is orthogonal, and `M = G`. -/
theorem OffQuadrics.orthogonal_of_rmsRow {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {θ : Params A V dOut} {j : Fin (L + 1)} (h : OffQuadrics A S θ j) {ε : ℝ} (hε : 0 < ε)
    {G M : Matrix d d ℝ} (hG : IsUnit G.det)
    (hN : ∀ (c : T → V) (t : T), rmsRow ε (hidden A S θ (oneHot c) j t ᵥ* G)
      = rmsRow ε (hidden A S θ (oneHot c) j t) ᵥ* M) :
    G * Gᵀ = 1 ∧ M = G := by
  rcases isEmpty_or_nonempty d with hd | hd
  · -- no coordinates: all matrices are equal
    exact ⟨Matrix.ext fun i => isEmptyElim i, Matrix.ext fun i => isEmptyElim i⟩
  exact orthogonal_of_rows_oqx (r := fun p : (T → V) × T => hidden A S θ (oneHot p.1) j p.2)
    (fun p => h.1 p.1 p.2) (fun Q l κ hQ e => h.2 Q l κ hQ fun c t => e (c, t)) hε hG
    fun p => hN p.1 p.2

omit [Fintype T] [Fintype dOut] in
/-- **`ε = 0`:** if `N_0 (r G) = N_0 (r) M` for all rows `r` of `h_j` on one-hot inputs, with an
invertible matrix `G`, then `M` is orthogonal and `G = c M` with a number `c > 0`. -/
theorem QuadricFree.orthogonal_of_rmsRow_zero {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {θ : Params A V dOut} {j : Fin (L + 1)} (h : QuadricFree A S θ j)
    {G M : Matrix d d ℝ} (hG : IsUnit G.det)
    (hN : ∀ (c : T → V) (t : T), rmsRow 0 (hidden A S θ (oneHot c) j t ᵥ* G)
      = rmsRow 0 (hidden A S θ (oneHot c) j t) ᵥ* M) :
    M * Mᵀ = 1 ∧ ∃ c : ℝ, 0 < c ∧ G = c • M := by
  rcases isEmpty_or_nonempty d with hd | hd
  · -- no coordinates: all matrices are equal
    exact ⟨Matrix.ext fun i => isEmptyElim i, 1, one_pos, Matrix.ext fun i => isEmptyElim i⟩
  exact orthogonal_of_rows_zero_oqx
    (r := fun p : (T → V) × T => hidden A S θ (oneHot p.1) j p.2)
    (fun Q hQ e => h Q hQ fun c t => e (c, t)) hG fun p => hN p.1 p.2

end General

/-! ### Helpers: points on no common quadric -/

section Points

variable {d : Type*} [Fintype d]

/-- Helper: a polynomial of degree at most two that is constant on the points `x i` is constant. -/
private def OffRows_oqx {ι : Type*} (x : ι → d → ℝ) : Prop :=
  ∀ (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ), Qᵀ = Q →
    (∀ i, (x i ᵥ* Q) ⬝ᵥ x i + x i ⬝ᵥ l = κ) → Q = 0 ∧ l = 0

/-- Helper: `(Q, l, κ) ↦ (Qᵀ - Q, the values of r Q rᵀ + r lᵀ - κ at the points x i)`. -/
private def valuesLin_oqx {ι : Type*} (x : ι → d → ℝ) :
    ((d → d → ℝ) × (d → ℝ) × ℝ) →ₗ[ℝ] ((d → d → ℝ) × (ι → ℝ)) where
  toFun p := (fun a c => p.1 c a - p.1 a c,
    fun i => ∑ a, (∑ c, x i c * p.1 c a) * x i a + ∑ a, x i a * p.2.1 a - p.2.2)
  map_add' p q := by
    refine Prod.ext (funext fun a => funext fun c => ?_) (funext fun i => ?_)
    · simp only [Prod.fst_add, Pi.add_apply]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib]
      ring
  map_smul' c p := by
    refine Prod.ext (funext fun a => funext fun e => ?_) (funext fun i => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_sub, mul_add, Finset.mul_sum, Finset.sum_mul]
      congr 2
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring

/-- Helper: the points are on no common quadric if and only if this linear map is injective. -/
private theorem offRows_iff_oqx {ι : Type*} [Nonempty ι] (x : ι → d → ℝ) :
    OffRows_oqx x ↔ Function.Injective (valuesLin_oqx x) := by
  have e : ∀ (Q : d → d → ℝ) (l : d → ℝ) (κ : ℝ), valuesLin_oqx x (Q, l, κ) = 0 ↔
      (∀ a c, Q c a = Q a c) ∧
        ∀ i, (x i ᵥ* (Matrix.of Q)) ⬝ᵥ x i + x i ⬝ᵥ l = κ := by
    intro Q l κ
    constructor
    · intro h
      refine ⟨fun a c => sub_eq_zero.1 (congrFun (congrFun (congrArg Prod.fst h) a) c),
        fun i => sub_eq_zero.1 (congrFun (congrArg Prod.snd h) i)⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (funext fun a => funext fun c => sub_eq_zero.2 (h1 a c))
        (funext fun i => sub_eq_zero.2 (h2 i))
  constructor
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨Q, l, κ⟩ := p
    obtain ⟨h1, h2⟩ := (e Q l κ).1 hp
    obtain ⟨h3, h4⟩ := h (Matrix.of Q) l κ (Matrix.ext fun a c => h1 a c) h2
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h5 := h2 i
    rw [h3, h4, Matrix.vecMul_zero, zero_dotProduct, dotProduct_zero, add_zero] at h5
    have h6 : Q = 0 := h3
    rw [h6, h4, ← h5]
    rfl
  · intro h Q l κ hQ hx
    have h1 := (injective_iff_map_eq_zero _).1 h (Q, l, κ)
      ((e Q l κ).2 ⟨fun a c => congrFun (congrFun hQ a) c, hx⟩)
    exact ⟨congrArg Prod.fst h1, congrArg (fun p => p.2.1) h1⟩

/-- Helper: it is an open condition on finitely many points. -/
private theorem isOpen_offRows_oqx {ι : Type*} [Finite ι] [Nonempty ι] :
    IsOpen {x : ι → d → ℝ | OffRows_oqx x} := by
  have := Fintype.ofFinite ι
  have hc : Continuous fun x : ι → d → ℝ => LinearMap.toContinuousLinearMap (valuesLin_oqx x) := by
    refine continuous_clm_apply.2 fun p => ?_
    show Continuous fun x : ι → d → ℝ => ((fun a c => p.1 c a - p.1 a c,
      fun i => ∑ a, (∑ c, x i c * p.1 c a) * x i a + ∑ a, x i a * p.2.1 a - p.2.2) :
        (d → d → ℝ) × (ι → ℝ))
    fun_prop
  have h := ContinuousLinearMap.isOpen_injective.preimage hc
  have e : {x : ι → d → ℝ | OffRows_oqx x}
      = (fun x : ι → d → ℝ => LinearMap.toContinuousLinearMap (valuesLin_oqx x)) ⁻¹'
        {f | Function.Injective f} := by
    ext x
    exact offRows_iff_oqx x
  rw [e]
  exact h

/-- Helper: it does not change under `x ↦ o + η x` with `η ≠ 0`. -/
private theorem OffRows_oqx.affine {ι : Type*} {x : ι → d → ℝ} (h : OffRows_oqx x) (o : d → ℝ)
    {η : ℝ} (hη : η ≠ 0) : OffRows_oqx fun i => o + η • x i := by
  intro Q l κ hQ hx
  -- `r = o + η x`: the polynomial in `x` has the coefficients `η² Q` and `2 η o Q + η l`
  have h1 := h (η ^ 2 • Q) ((2 * η) • (o ᵥ* Q) + η • l) (κ - (o ᵥ* Q) ⬝ᵥ o - o ⬝ᵥ l)
    (by rw [Matrix.transpose_smul, hQ]) fun i => by
      have h2 := hx i
      have h3 : (x i ᵥ* Q) ⬝ᵥ o = x i ⬝ᵥ (o ᵥ* Q) := by
        rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ]
      have h4 : (o ᵥ* Q) ⬝ᵥ x i = x i ⬝ᵥ (o ᵥ* Q) := dotProduct_comm _ _
      simp only [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.vecMul_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h3, h4] at h2 ⊢
      linarith
  have h5 : Q = 0 := (smul_eq_zero.1 h1.1).resolve_left (pow_ne_zero 2 hη)
  refine ⟨h5, ?_⟩
  have h6 := h1.2
  rw [h5, Matrix.vecMul_zero, smul_zero, zero_add] at h6
  exact (smul_eq_zero.1 h6).resolve_left hη

variable [DecidableEq d]

/-- Helper: the `d + 1` affinely independent rows `0` and `e_i`. -/
private def basePoint_oqx : Option d → d → ℝ
  | none => 0
  | some i => Pi.single i 1

/-- Helper: the points `y_p A + y_q B`, with diagonal matrices `A` and `B` with positive entries,
are on no common quadric. -/
private theorem offRows_pairs_oqx {α β : d → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) :
    OffRows_oqx fun (p : Option d × Option d) k =>
      α k * basePoint_oqx p.1 k + β k * basePoint_oqx p.2 k := by
  intro Q l κ hQ hx
  have hs : ∀ i j, Q j i = Q i j := fun i j => congrFun (congrFun hQ i) j
  -- the polynomial at `a e_i + a' e_j`
  have key : ∀ (a a' : ℝ) (i j : d) (p : Option d × Option d),
      (∀ k, α k * basePoint_oqx p.1 k + β k * basePoint_oqx p.2 k
        = a * (Pi.single i (1 : ℝ) : d → ℝ) k + a' * (Pi.single j (1 : ℝ) : d → ℝ) k) →
      a ^ 2 * Q i i + 2 * (a * a') * Q i j + a' ^ 2 * Q j j + a * l i + a' * l j = κ := by
    intro a a' i j p hp
    have h := hx p
    have e : (fun k => α k * basePoint_oqx p.1 k + β k * basePoint_oqx p.2 k)
        = a • (Pi.single i (1 : ℝ) : d → ℝ) + a' • (Pi.single j (1 : ℝ) : d → ℝ) := funext hp
    dsimp only at h
    rw [e] at h
    simp only [Matrix.add_vecMul, Matrix.smul_vecMul, single_one_vecMul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_single, single_dotProduct,
      Matrix.row_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, one_mul, hs i j] at h
    linarith
  have hs1 : ∀ (γ : d → ℝ) i k, γ k * (Pi.single i (1 : ℝ) : d → ℝ) k
      = γ i * (Pi.single i (1 : ℝ) : d → ℝ) k := by
    intro γ i k
    by_cases h : k = i
    · rw [h]
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  have hQ0 : ∀ i j, Q i j = 0 := by
    intro i j
    have h0 := key 0 0 i j (none, none) fun k => by simp [basePoint_oqx]
    have h1 := key (α i) 0 i j (some i, none) fun k => by simp [basePoint_oqx, hs1 α i k]
    have h2 := key 0 (β j) i j (none, some j) fun k => by simp [basePoint_oqx, hs1 β j k]
    have h3 := key (α i) (β j) i j (some i, some j) fun k => by
      simp only [basePoint_oqx, hs1 α i k, hs1 β j k]
    have h4 : (2 * (α i * β j)) * Q i j = 0 := by linarith
    have := hα i
    have := hβ j
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  refine ⟨Matrix.ext hQ0, funext fun i => ?_⟩
  have h0 := key 0 0 i i (none, none) fun k => by simp [basePoint_oqx]
  have h1 := key (α i) 0 i i (some i, none) fun k => by simp [basePoint_oqx, hs1 α i k]
  rw [hQ0] at h0 h1
  have h4 : α i * l i = 0 := by linarith
  exact (mul_eq_zero.1 h4).resolve_left (hα i).ne'

end Points

/-! ### Helpers: hidden states near a hidden state with equal rows, to first order -/

section Curves

variable {T d dOut V : Type*} {L : ℕ}

/-- Helper: at `η = 0` all entries of the hidden state `h η` are `r`, and its derivative is `Y`. -/
private structure FirstOrder_oqx (h : ℝ → Matrix T d ℝ) (r : ℝ) (Y : T → d → ℝ) : Prop where
  base : ∀ t k, h 0 t k = r
  deriv : ∀ t k, HasDerivAt (fun η => h η t k) (Y t k) 0

variable [Fintype d] [DecidableEq d]

/-- Helper: **a matrix behind the normalization that undoes its derivative.** At the hidden state
with all entries `r` the derivative of `N_ε` is `J = (r² + ε)^(-1/2) (1 - r² / (r² + ε) E)`, where
all entries of `E` are `1 / d`, and `J⁻¹ = (r² + ε)^(1/2) (1 + r² / ε E)`. -/
private theorem exists_undo_oqx [Nonempty d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) {r : ℝ} (hr : 0 < r) :
    ∃ (N : Matrix d d ℝ) (r' : ℝ), 0 < r' ∧ ∀ h Y, FirstOrder_oqx h r Y →
      FirstOrder_oqx (fun η => χ (h η) * N) r' Y := by
  rcases hχ with rfl | ⟨ε, hε, rfl⟩
  · exact ⟨1, r, hr, fun h Y hh => by simpa only [id, Matrix.mul_one] using hh⟩
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card d := ⟨_, rfl⟩
  rw [← hn] at hd
  obtain ⟨q, hq, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = r ^ 2 + ε :=
    ⟨Real.sqrt (r ^ 2 + ε), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  let N : Matrix d d ℝ := Matrix.of fun i j => q * ((if i = j then 1 else 0) + r ^ 2 / (ε * n))
  -- the entries of `N_ε(H) J⁻¹`
  have e : ∀ (H : Matrix T d ℝ) t k, (rmsNorm ε H * N) t k
      = (Real.sqrt ((∑ i, H t i * H t i) / n + ε))⁻¹
        * (q * (H t k + r ^ 2 / (ε * n) * ∑ i, H t i)) := by
    intro H t k
    have h1 : (rmsNorm ε H * N) t k = ∑ i, ((Real.sqrt ((∑ i, H t i * H t i) / n + ε))⁻¹ * H t i)
        * (q * ((if i = k then 1 else 0) + r ^ 2 / (ε * n))) := by
      have hrow : ∀ i, rmsNorm ε H t i
          = (Real.sqrt ((∑ i, H t i * H t i) / n + ε))⁻¹ * H t i := fun i => by
        rw [hn]
        rfl
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [hrow]; rfl
    have h2 : ∀ i, ((Real.sqrt ((∑ i, H t i * H t i) / n + ε))⁻¹ * H t i)
        * (q * ((if i = k then 1 else 0) + r ^ 2 / (ε * n)))
        = (Real.sqrt ((∑ i, H t i * H t i) / n + ε))⁻¹ * (q * (H t i * (if i = k then 1 else 0)
          + r ^ 2 / (ε * n) * H t i)) := fun i => by ring
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hsum : ∑ _i : d, r = n * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  have hu : (∑ _i : d, r * r) / n + ε = q ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn, hq2]
    field_simp
  have h3 : r + r ^ 2 / (ε * n) * (n * r) = r * q ^ 2 / ε := by
    rw [hq2]
    field_simp
    ring
  refine ⟨N, r * q ^ 2 / ε, by positivity, fun h Y hh => ⟨fun t k => ?_, fun t k => ?_⟩⟩
  · rw [e]
    simp only [hh.base]
    rw [hu, hsum, h3, Real.sqrt_sq hq.le, inv_mul_cancel_left₀ hq.ne']
  · simp only [e]
    -- the derivatives of `|h_t|² / d + ε`, of its root and of the linear factor
    have d1 : HasDerivAt (fun η => (∑ i, h η t i * h η t i) / n + ε)
        ((∑ i, (Y t i * h 0 t i + h 0 t i * Y t i)) / n) 0 :=
      ((HasDerivAt.fun_sum fun i _ =>
        (hh.deriv t i).fun_mul (hh.deriv t i)).div_const n).add_const ε
    have hu0 : (∑ i, h 0 t i * h 0 t i) / n + ε = q ^ 2 := by
      simp only [hh.base]
      exact hu
    have d2 := (d1.sqrt (by rw [hu0]; positivity)).fun_inv
      (by rw [hu0, Real.sqrt_sq hq.le]; exact hq.ne')
    have d3 : HasDerivAt (fun η => q * (h η t k + r ^ 2 / (ε * n) * ∑ i, h η t i))
        (q * (Y t k + r ^ 2 / (ε * n) * ∑ i, Y t i)) 0 :=
      ((hh.deriv t k).fun_add
        ((HasDerivAt.fun_sum fun i _ => hh.deriv t i).const_mul _)).const_mul q
    refine (d2.fun_mul d3).congr_deriv ?_
    rw [hu0, Real.sqrt_sq hq.le]
    simp only [hh.base]
    rw [hsum, h3, Finset.sum_congr rfl fun i _ => (by ring : Y t i * r + r * Y t i = 2 * r * Y t i),
      ← Finset.mul_sum]
    field_simp
    ring

/-- Helper: a block that averages every coordinate with fixed positive weights over the tokens
that a token sees, or applies one function to all entries, increasing at positive numbers. The
second case is excluded for the blocks with `att`. -/
private def BlockAct_oqx [Fintype T] (sees : T → T → Prop) (att : Prop)
    (Φ : Matrix T d ℝ → Matrix T d ℝ) : Prop :=
  (∃ p : d → T → T → ℝ, (∀ k t s, 0 ≤ p k t s) ∧ (∀ k t s, sees t s → 0 < p k t s) ∧
      (∀ k t, ∑ s, p k t s = 1) ∧ ∀ n t k, Φ n t k = ∑ s, p k t s * n s k) ∨
    (¬ att ∧ ∃ g g' : ℝ → ℝ, (∀ x, 0 < x → 0 < g x ∧ 0 < g' x ∧ HasDerivAt g (g' x) x) ∧
      ∀ n t k, Φ n t k = g (n t k))

/-- Helper: **one block to first order.** Behind the matrix that undoes the normalization a block
maps a family near equal rows to such a family, and multiplies the derivative by matrices with
entries `≥ 0` between the tokens. -/
private theorem exists_step_oqx [Fintype T] [Nonempty d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) {sees : T → T → Prop}
    (hrefl : ∀ t, sees t t) {att : Prop} {Φ : Matrix T d ℝ → Matrix T d ℝ}
    (hΦ : BlockAct_oqx sees att Φ) {M : Matrix d d ℝ} (hM : M = 0 ∨ M = 1) {r : ℝ} (hr : 0 < r) :
    ∃ (N : Matrix d d ℝ) (r' : ℝ) (P : d → T → T → ℝ), 0 < r' ∧ (∀ k t s, 0 ≤ P k t s) ∧
      (∀ k t, 0 < P k t t) ∧ (att → ∀ k t s, sees t s → 0 < P k t s) ∧
      ∀ h Y, FirstOrder_oqx h r Y → FirstOrder_oqx (fun η => h η * M + Φ (χ (h η) * N)) r'
        fun t k => ∑ s, P k t s * Y s k := by
  classical
  obtain ⟨N, r₁, hr₁, hN⟩ := exists_undo_oqx (T := T) hχ hr
  -- the block without the skip
  obtain ⟨r', P, h1, h2, h3, h4, h5⟩ : ∃ (r' : ℝ) (P : d → T → T → ℝ), 0 < r' ∧
      (∀ k t s, 0 ≤ P k t s) ∧ (∀ k t, 0 < P k t t) ∧
      (att → ∀ k t s, sees t s → 0 < P k t s) ∧
      ∀ h Y, FirstOrder_oqx h r₁ Y → FirstOrder_oqx (fun η => Φ (h η)) r'
        fun t k => ∑ s, P k t s * Y s k := by
    rcases hΦ with ⟨p, p0, p1, p2, e⟩ | ⟨hatt, g, g', hg, e⟩
    · refine ⟨r₁, p, hr₁, p0, fun k t => p1 k t t (hrefl t), fun _ => p1,
        fun h Y hh => ⟨fun t k => ?_, fun t k => ?_⟩⟩
      · simp only [e, hh.base]
        rw [← Finset.sum_mul, p2, one_mul]
      · simp only [e]
        exact HasDerivAt.fun_sum fun s _ => (hh.deriv s k).const_mul (p k t s)
    · obtain ⟨g1, g2, g3⟩ := hg r₁ hr₁
      refine ⟨g r₁, fun _ t s => if s = t then g' r₁ else 0, g1, fun k t s => ?_, fun k t => ?_,
        fun h => absurd h hatt, fun h Y hh => ⟨fun t k => ?_, fun t k => ?_⟩⟩
      · dsimp only
        split_ifs
        · exact g2.le
        · exact le_rfl
      · simpa using g2
      · rw [e, hh.base]
      · simp only [e]
        have h6 : HasDerivAt g (g' r₁) (h 0 t k) := by rw [hh.base]; exact g3
        refine (h6.comp (0 : ℝ) (hh.deriv t k)).congr_deriv ?_
        simp
  -- the skip
  rcases hM with rfl | rfl
  · refine ⟨N, r', P, h1, h2, h3, h4, fun h Y hh => ?_⟩
    simpa only [Matrix.mul_zero, zero_add] using h5 _ _ (hN h Y hh)
  · refine ⟨N, r + r', fun k t s => (if s = t then 1 else 0) + P k t s, by positivity,
      fun k t s => ?_, fun k t => ?_, fun ha k t s hs => ?_, fun h Y hh => ?_⟩
    · have := h2 k t s
      dsimp only
      split_ifs <;> positivity
    · have := h3 k t
      dsimp only
      split_ifs <;> positivity
    · have := h4 ha k t s hs
      dsimp only
      split_ifs <;> positivity
    · have h6 := h5 _ _ (hN h Y hh)
      simp only [Matrix.mul_one]
      refine ⟨fun t k => ?_, fun t k => ?_⟩
      · rw [Matrix.add_apply, hh.base, h6.base]
      · refine ((hh.deriv t k).fun_add (h6.deriv t k)).congr_deriv ?_
        simp [add_mul, Finset.sum_add_distrib]

variable [Fintype T] [Fintype V] [DecidableEq V]

/-- Helper: **the abstract statement.** The words are `1 + η y` with `d + 1` affinely independent
rows `y` and a small `η`. -/
private theorem exists_offQuadrics_oqx [Nonempty d] {A : Arch T d (L + 1)}
    (hχ : A.χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ A.χ = rmsNorm ε) {S : Fin (L + 1) → Matrix d d ℝ}
    (hS : S = 0 ∨ S = 1) (hdV : Fintype.card d + 1 ≤ Fintype.card V) {sees : T → T → Prop}
    (hrefl : ∀ t, sees t t) (att : Fin (L + 1) → Prop) (h0 : att 0)
    (hb : ∀ ℓ, ∃ (R : Matrix d (A.r ℓ) ℝ) (W : Matrix (A.w ℓ) d ℝ),
      BlockAct_oqx sees (att ℓ) fun n => A.f ℓ (n * R) * W)
    {t s : T} (hst : s ≠ t) (hts : sees t s) (ℓ : Fin (L + 1)) :
    ∃ θ : Params A V dOut, OffQuadrics A S θ ℓ.succ := by
  classical
  -- the weights of a block, for the entry `r` of the equal rows before it
  have hS' : ∀ ℓ, S ℓ = 0 ∨ S ℓ = 1 := fun ℓ => by
    rcases hS with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hstep : ∀ (ℓ : Fin (L + 1)) (r : {r : ℝ // 0 < r}), ∃ (R : Matrix d (A.r ℓ) ℝ)
      (W : Matrix (A.w ℓ) d ℝ) (r' : {r : ℝ // 0 < r}) (P : d → T → T → ℝ),
      (∀ k t s, 0 ≤ P k t s) ∧ (∀ k t, 0 < P k t t) ∧
      (att ℓ → ∀ k t s, sees t s → 0 < P k t s) ∧
      ∀ h Y, FirstOrder_oqx h r.1 Y →
        FirstOrder_oqx (fun η => h η * S ℓ + A.f ℓ (A.χ (h η) * R) * W) r'.1
          fun t k => ∑ s, P k t s * Y s k := by
    intro ℓ r
    obtain ⟨R, W, hRW⟩ := hb ℓ
    obtain ⟨N, r', P, h1, h2, h3, h4, h5⟩ := exists_step_oqx hχ hrefl hRW (hS' ℓ) r.2
    refine ⟨N * R, W, ⟨r', h1⟩, P, h2, h3, h4, fun h Y hh => ?_⟩
    simpa only [Matrix.mul_assoc] using h5 h Y hh
  choose R W r' P p0 p1 p2 p3 using hstep
  let ρ : Fin (L + 2) → {r : ℝ // 0 < r} :=
    Fin.induction (motive := fun _ => {r : ℝ // 0 < r}) ⟨1, one_pos⟩ fun ℓ x => r' ℓ x
  have hρ : ∀ ℓ, ρ ℓ.succ = r' ℓ (ρ ℓ.castSucc) := fun ℓ => Fin.induction_succ _ _ ℓ
  -- the words
  obtain ⟨f⟩ : Nonempty (Option d ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option]; exact hdV)
  let w : V → Option d := Function.invFun f
  have hw : ∀ p, w (f p) = p := Function.leftInverse_invFun f.injective
  let θ : ℝ → Params A V dOut := fun η =>
    ⟨Matrix.of fun v k => 1 + η * basePoint_oqx (w v) k, fun ℓ => R ℓ (ρ ℓ.castSucc),
      fun ℓ => W ℓ (ρ ℓ.castSucc), 0⟩
  -- the hidden states to first order in `η`
  have key : ∀ j : Fin (L + 2), ∃ Q : d → T → T → ℝ, (∀ k t s, 0 ≤ Q k t s) ∧
      (∀ k t, 0 < Q k t t) ∧ (∀ i : Fin (L + 1), j = i.succ → ∀ k, 0 < Q k t s) ∧
      ∀ c : T → V, FirstOrder_oqx (fun η => hidden A S (θ η) (oneHot c) j) (ρ j).1
        fun t k => ∑ s, Q k t s * basePoint_oqx (w (c s)) k := by
    intro j
    induction j using Fin.induction with
    | zero =>
      refine ⟨fun _ t s => if s = t then 1 else 0, fun k t s => ?_, fun k t => ?_,
        fun i hi => absurd hi.symm (Fin.succ_ne_zero i), fun c => ?_⟩
      · dsimp only
        split_ifs <;> norm_num
      · simp
      · have e : ∀ η t k, hidden A S (θ η) (oneHot c) 0 t k
            = 1 + η * basePoint_oqx (w (c t)) k := by
          intro η t k
          rw [hidden_zero]
          simp [Matrix.mul_apply, oneHot, θ]
        refine ⟨fun t k => ?_, fun t k => ?_⟩
        · rw [e, zero_mul, add_zero]
          rfl
        · simp only [e]
          refine (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add 1).congr_deriv ?_
          simp
    | succ i ih =>
      obtain ⟨Q, q0, q1, q2, q3⟩ := ih
      have pp := p0 i (ρ i.castSucc)
      have pd := p1 i (ρ i.castSucc)
      refine ⟨fun k t s => ∑ u, P i (ρ i.castSucc) k t u * Q k u s, fun k t s => ?_,
        fun k t => ?_, fun i' hi' k => ?_, fun c => ?_⟩
      · exact Finset.sum_nonneg fun u _ => mul_nonneg (pp k t u) (q0 k u s)
      · exact Finset.sum_pos' (fun u _ => mul_nonneg (pp k t u) (q0 k u t))
          ⟨t, Finset.mem_univ _, mul_pos (pd k t) (q1 k t)⟩
      · -- the first block mixes `t` and `s`, and the later ones keep it
        have hpos := fun u => mul_nonneg (pp k t u) (q0 k u s)
        induction i using Fin.cases with
        | zero =>
          exact Finset.sum_pos' (fun u _ => hpos u)
            ⟨s, Finset.mem_univ _, mul_pos (p2 0 _ h0 k t s hts) (q1 k s)⟩
        | succ i₀ =>
          exact Finset.sum_pos' (fun u _ => hpos u)
            ⟨t, Finset.mem_univ _, mul_pos (pd k t) (q2 i₀.castSucc rfl k)⟩
      · have h1 := p3 i (ρ i.castSucc) _ _ (q3 c)
        rw [hρ]
        refine ⟨fun t k => ?_, fun t k => ?_⟩
        · rw [hidden_succ]
          exact h1.base t k
        · simp only [hidden_succ]
          refine (h1.deriv t k).congr_deriv ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
  obtain ⟨Q, q0, q1, q2, q3⟩ := key ℓ.succ
  -- the sequence with the word `p.1` at `t` and the word `p.2` elsewhere
  let c : Option d × Option d → T → V := fun p t' => if t' = t then f p.1 else f p.2
  have hc : ∀ p k, ∑ s, Q k t s * basePoint_oqx (w (c p s)) k
      = Q k t t * basePoint_oqx p.1 k
        + (∑ s ∈ Finset.univ.erase t, Q k t s) * basePoint_oqx p.2 k := by
    intro p k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Finset.sum_mul]
    congr 1
    · simp only [c, ite_true, hw]
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp only [c, Finset.ne_of_mem_erase hu, ite_false, hw]
  have hβ : ∀ k, 0 < ∑ s ∈ Finset.univ.erase t, Q k t s := fun k =>
    Finset.sum_pos' (fun u _ => q0 k t u)
      ⟨s, Finset.mem_erase.2 ⟨hst, Finset.mem_univ _⟩, q2 ℓ rfl k⟩
  -- the rows at `t`, blown up at the base row, tend to points on no common quadric
  let x : ℝ → Option d × Option d → d → ℝ := fun η p k =>
    η⁻¹ * (hidden A S (θ η) (oneHot (c p)) ℓ.succ t k - (ρ ℓ.succ).1)
  have hx : Filter.Tendsto x (nhdsWithin 0 {0}ᶜ) (nhds fun p k =>
      Q k t t * basePoint_oqx p.1 k
        + (∑ s ∈ Finset.univ.erase t, Q k t s) * basePoint_oqx p.2 k) := by
    refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun k => ?_
    have h1 := hasDerivAt_iff_tendsto_slope.1 ((q3 (c p)).deriv t k)
    rw [hc] at h1
    refine h1.congr fun η => ?_
    rw [slope_def_field, (q3 (c p)).base, sub_zero, div_eq_inv_mul]
  have e1 := hx.eventually (isOpen_offRows_oqx.mem_nhds
    (offRows_pairs_oqx (fun k => q1 k t) hβ))
  -- the entries are positive for small `η`
  obtain ⟨k₀⟩ := ‹Nonempty d›
  have e2 : ∀ᶠ η in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ (c : T → V) (t : T),
      0 < hidden A S (θ η) (oneHot c) ℓ.succ t k₀ := by
    refine Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun t => ?_
    have h1 := ((q3 c).deriv t k₀).continuousAt.tendsto
    rw [(q3 c).base] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (ρ ℓ.succ).2)
  obtain ⟨η, h1, h2, h3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  have hη : η ≠ 0 := h3
  refine ⟨θ η, fun c t h => ?_, fun M l κ hM h => ?_⟩
  · have h4 := h2 c t
    rw [h] at h4
    exact lt_irrefl _ h4
  · -- back from the blown-up points to the rows
    refine OffRows_oqx.affine h1 (fun _ => (ρ ℓ.succ).1) hη M l κ hM fun p => ?_
    have h4 : (fun _ => (ρ ℓ.succ).1) + η • x η p
        = hidden A S (θ η) (oneHot (c p)) ℓ.succ t := by
      funext k
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hη, add_sub_cancel]
    dsimp only
    rw [h4]
    exact h (c p) t

end Curves

/-! ### Helpers: the blocks whose matrices are parts of the identity matrix -/

section Blocks

variable {T d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

omit [Fintype d] in
/-- Helper: the softmax weights are nonnegative, positive at the tokens that `t` sees, and their
sum is `1`. -/
private theorem attnWeights_facts_oqx (hrefl : ∀ t, sees t t) (Z : Matrix T T ℝ) :
    (∀ t s, 0 ≤ attnWeights sees Z t s) ∧ (∀ t s, sees t s → 0 < attnWeights sees Z t s) ∧
      ∀ t, ∑ s, attnWeights sees Z t s = 1 := by
  have hD : ∀ t, 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := fun t =>
    Finset.sum_pos' (fun s' _ => by split_ifs <;> positivity)
      ⟨t, Finset.mem_univ _, by simp only [hrefl t, ite_true]; exact Real.exp_pos _⟩
  have h1 : ∀ t s, sees t s → 0 < attnWeights sees Z t s := by
    intro t s hs
    simp only [attnWeights, Matrix.of_apply, hs, ite_true]
    exact div_pos (Real.exp_pos _) (hD t)
  refine ⟨fun t s => ?_, h1, fun t => ?_⟩
  · by_cases hs : sees t s
    · exact (h1 t s hs).le
    · simp only [attnWeights, Matrix.of_apply, hs, ite_false]
      exact le_rfl
  · have h2 : ∀ s, attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
        / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
      intro s
      simp only [attnWeights, Matrix.of_apply]
      split_ifs
      · rfl
      · rw [zero_div]
    rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.sum_div, div_self (hD t).ne']

/-- Helper: the write that sends the hidden unit (or the head coordinate) `φ k` to `k`. -/
private noncomputable def pickWrite_oqx {W : Type*} (φ : d → W) : Matrix W d ℝ :=
  open Classical in Matrix.of fun q k => if q = φ k then 1 else 0

/-- Helper: the read of an attention part next to units with the columns `U`: queries and keys `0`,
and the coordinate `k` is a value of the head coordinate `φ k`. -/
private noncomputable def pickRead_oqx {H dh hid U : Type*} (φ : d → H × dh ⊕ hid)
    (u : U → hid) : Matrix d (H × (dh ⊕ (dh ⊕ dh)) ⊕ U) ℝ :=
  open Classical in Matrix.of fun k c => match c with
    | Sum.inl (_, Sum.inl _) => 0
    | Sum.inl (_, Sum.inr (Sum.inl _)) => 0
    | Sum.inl (i, Sum.inr (Sum.inr q)) => if φ k = Sum.inl (i, q) then 1 else 0
    | Sum.inr r => if φ k = Sum.inr (u r) then 1 else 0

omit [Fintype T] in
/-- Helper: a column of the read with the only entry `1` at `k` reads the coordinate `k`. -/
private theorem mul_pick_oqx {n : Type*} (h : Matrix T d ℝ) (R : Matrix d n ℝ) (p : n) (k : d)
    (hR : ∀ i, R i p = if i = k then 1 else 0) (t : T) : (h * R) t p = h t k := by
  simp [Matrix.mul_apply, hR]

omit [Fintype T] [DecidableEq d] in
/-- Helper: the queries are `0`. -/
private theorem pickRead_mul_query_oqx {H dh hid U : Type*} (φ : d → H × dh ⊕ hid) (u : U → hid)
    (n : Matrix T d ℝ) (i : H) (q : dh) (t : T) :
    (n * pickRead_oqx φ u) t (Sum.inl (i, Sum.inl q)) = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => mul_zero (n t k)

omit [Fintype T] in
/-- Helper: the value coordinate `φ k` of a head reads the coordinate `k`. -/
private theorem pickRead_mul_inl_oqx {H dh hid U : Type*} {φ : d → H × dh ⊕ hid}
    (hφ : Function.Injective φ) (u : U → hid) (n : Matrix T d ℝ) {k : d} {i : H} {q : dh}
    (h : φ k = Sum.inl (i, q)) (t : T) :
    (n * pickRead_oqx φ u) t (Sum.inl (i, Sum.inr (Sum.inr q))) = n t k := by
  classical
  refine mul_pick_oqx n _ _ k (fun k' => ?_) t
  show (if φ k' = Sum.inl (i, q) then (1 : ℝ) else 0) = _
  simp only [← h, hφ.eq_iff]

omit [Fintype T] in
/-- Helper: the hidden unit `φ k` reads the coordinate `k`. -/
private theorem pickRead_mul_inr_oqx {H dh hid U : Type*} {φ : d → H × dh ⊕ hid}
    (hφ : Function.Injective φ) (u : U → hid) (n : Matrix T d ℝ) {k : d} {r : U}
    (h : φ k = Sum.inr (u r)) (t : T) :
    (n * pickRead_oqx φ u) t (Sum.inr r) = n t k := by
  classical
  refine mul_pick_oqx n _ _ k (fun k' => ?_) t
  show (if φ k' = Sum.inr (u r) then (1 : ℝ) else 0) = _
  simp only [← h, hφ.eq_iff]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the coordinate `k` of the output is the output of `φ k`. -/
private theorem mul_pickWrite_oqx {W : Type*} [Fintype W] (φ : d → W) (M : Matrix T W ℝ) (t : T)
    (k : d) : (M * pickWrite_oqx φ) t k = M t (φ k) := by
  classical
  simp [pickWrite_oqx, Matrix.mul_apply]

omit [Fintype T] [DecidableEq d] in
/-- Helper: the scores of a head with the queries `0` are its bias. -/
private theorem scores_oqx {H dh hid U : Type} [Fintype dh] (φ : d → H × dh ⊕ hid)
    (u : U → hid) (n : Matrix T d ℝ) (K : T → T → Matrix dh dh ℝ) (b : T → T → ℝ) (i : H) :
    (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
      * (∑ k, ∑ k', (n * pickRead_oqx φ u) t' (Sum.inl (i, Sum.inl k)) * K t' s' k k'
        * (n * pickRead_oqx φ u) s' (Sum.inl (i, Sum.inr (Sum.inl k')))) + b t' s')
      = Matrix.of b := by
  ext t' s'
  simp only [Matrix.of_apply, pickRead_mul_query_oqx, zero_mul, Finset.sum_const_zero, mul_zero,
    zero_add]

omit [DecidableEq d] in
/-- Helper: the slots of the coordinates, in the heads of an attention block or in the hidden units
of an MLP block. -/
private theorem exists_slots_oqx (hk : AttentionOrMlp d H dh hid) (ℓ : Fin L) :
    (∃ φ : d → H ℓ × dh ℓ, Function.Injective φ) ∨
      (IsEmpty (H ℓ) ∧ ∃ φ : d → hid ℓ, Function.Injective φ) := by
  rcases hk.kind ℓ with ⟨-, h⟩ | ⟨h1, h⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := d) (β := H ℓ × dh ℓ)
      (by rw [Fintype.card_prod]; exact h)
    exact Or.inl ⟨f, f.injective⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    exact Or.inr ⟨h1, f, f.injective⟩

/-- Helper: an attention block or a `tanh` or GELU block. -/
private theorem blockAct_mlp_oqx [Nonempty d] (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {σ' : ℝ → ℝ}
    (hσ : ∀ x, 0 < x → 0 < σ x ∧ 0 < σ' x ∧ HasDerivAt σ (σ' x) x)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    ∃ (R : Matrix d (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)) ⊕ hid ℓ) ℝ)
      (W : Matrix (H ℓ × dh ℓ ⊕ hid ℓ) d ℝ), BlockAct_oqx sees (IsEmpty (hid ℓ)) fun n =>
        (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ (n * R) * W := by
  rcases exists_slots_oqx hk ℓ with ⟨φ, hφ⟩ | ⟨-, φ, hφ⟩
  · have hφ' : Function.Injective fun k => (Sum.inl (φ k) : H ℓ × dh ℓ ⊕ hid ℓ) :=
      Sum.inl_injective.comp hφ
    refine ⟨pickRead_oqx (fun k => Sum.inl (φ k)) id, pickWrite_oqx fun k => Sum.inl (φ k),
      Or.inl ⟨fun k => attnWeights sees (Matrix.of (b ℓ (φ k).1)),
        fun k => (attnWeights_facts_oqx hrefl _).1, fun k => (attnWeights_facts_oqx hrefl _).2.1,
        fun k => (attnWeights_facts_oqx hrefl _).2.2, fun n t k => ?_⟩⟩
    refine (mul_pickWrite_oqx (W := H ℓ × dh ℓ ⊕ hid ℓ) _ _ t k).trans ?_
    refine (Finset.sum_congr rfl fun s _ =>
      congrArg (_ * ·) (pickRead_mul_inl_oqx hφ' id n (q := (φ k).2) rfl s)).trans ?_
    exact congrArg (fun Z => ∑ s, attnWeights sees Z t s * n s k)
      (scores_oqx (fun k => (Sum.inl (φ k) : H ℓ × dh ℓ ⊕ hid ℓ)) id n (K ℓ) (b ℓ (φ k).1) _)
  · have hφ' : Function.Injective fun k => (Sum.inr (φ k) : H ℓ × dh ℓ ⊕ hid ℓ) :=
      Sum.inr_injective.comp hφ
    obtain ⟨k₀⟩ := ‹Nonempty d›
    refine ⟨pickRead_oqx (fun k => Sum.inr (φ k)) id, pickWrite_oqx fun k => Sum.inr (φ k),
      Or.inr ⟨fun h => h.elim (φ k₀), σ, σ', hσ, fun n t k => ?_⟩⟩
    refine (mul_pickWrite_oqx (W := H ℓ × dh ℓ ⊕ hid ℓ) _ _ t k).trans ?_
    exact congrArg σ (pickRead_mul_inr_oqx hφ' id n (r := φ k) rfl t)

/-- Helper: an attention block or a gated block, whose gate and value read the same. -/
private theorem blockAct_gated_oqx [Nonempty d] (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {σ' : ℝ → ℝ}
    (hσ : ∀ x, 0 < x → 0 < σ x ∧ 0 < σ' x ∧ HasDerivAt σ (σ' x) x)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    ∃ (R : Matrix d (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)) ⊕ (hid ℓ ⊕ hid ℓ)) ℝ)
      (W : Matrix (H ℓ × dh ℓ ⊕ hid ℓ) d ℝ), BlockAct_oqx sees (IsEmpty (hid ℓ)) fun n =>
        (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ (n * R) * W := by
  rcases exists_slots_oqx hk ℓ with ⟨φ, hφ⟩ | ⟨-, φ, hφ⟩
  · have hφ' : Function.Injective fun k => (Sum.inl (φ k) : H ℓ × dh ℓ ⊕ hid ℓ) :=
      Sum.inl_injective.comp hφ
    refine ⟨pickRead_oqx (fun k => Sum.inl (φ k)) (Sum.elim id id),
      pickWrite_oqx fun k => Sum.inl (φ k),
      Or.inl ⟨fun k => attnWeights sees (Matrix.of (b ℓ (φ k).1)),
        fun k => (attnWeights_facts_oqx hrefl _).1, fun k => (attnWeights_facts_oqx hrefl _).2.1,
        fun k => (attnWeights_facts_oqx hrefl _).2.2, fun n t k => ?_⟩⟩
    refine (mul_pickWrite_oqx (W := H ℓ × dh ℓ ⊕ hid ℓ) _ _ t k).trans ?_
    refine (Finset.sum_congr rfl fun s _ => congrArg (_ * ·)
      (pickRead_mul_inl_oqx hφ' (Sum.elim id id) n (q := (φ k).2) rfl s)).trans ?_
    exact congrArg (fun Z => ∑ s, attnWeights sees Z t s * n s k)
      (scores_oqx (fun k => (Sum.inl (φ k) : H ℓ × dh ℓ ⊕ hid ℓ)) (Sum.elim id id) n (K ℓ)
        (b ℓ (φ k).1) _)
  · have hφ' : Function.Injective fun k => (Sum.inr (φ k) : H ℓ × dh ℓ ⊕ hid ℓ) :=
      Sum.inr_injective.comp hφ
    obtain ⟨k₀⟩ := ‹Nonempty d›
    refine ⟨pickRead_oqx (fun k => Sum.inr (φ k)) (Sum.elim id id),
      pickWrite_oqx fun k => Sum.inr (φ k),
      Or.inr ⟨fun h => h.elim (φ k₀), fun x => σ x * x, fun x => σ' x * x + σ x * 1,
        fun x hx => ?_, fun n t k => ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := hσ x hx
      exact ⟨mul_pos h1 hx, by positivity, h3.fun_mul (hasDerivAt_id' x)⟩
    · refine (mul_pickWrite_oqx (W := H ℓ × dh ℓ ⊕ hid ℓ) _ _ t k).trans ?_
      exact congrArg₂ (fun x y => σ x * y)
        (pickRead_mul_inr_oqx hφ' (Sum.elim id id) n (r := Sum.inl (φ k)) rfl t)
        (pickRead_mul_inr_oqx hφ' (Sum.elim id id) n (r := Sum.inr (φ k)) rfl t)

/-- Helper: GELU and its derivative are positive at positive numbers. -/
private theorem gelu_facts_oqx (x : ℝ) (hx : 0 < x) :
    0 < gelu x ∧ 0 < geluDeriv x ∧ HasDerivAt gelu (geluDeriv x) x :=
  ⟨mul_pos hx (gaussCdf_pos x), add_pos (gaussCdf_pos x) (mul_pos hx (gaussPdf_pos x)),
    hasDerivAt_gelu x⟩

/-- Helper: the same for SiLU. -/
private theorem silu_facts_oqx (x : ℝ) (hx : 0 < x) :
    0 < silu x ∧ 0 < siluDeriv x ∧ HasDerivAt silu (siluDeriv x) x :=
  ⟨div_pos hx (by positivity), by unfold siluDeriv; positivity, hasDerivAt_silu x⟩

/-- Helper: the same for `tanh`. -/
private theorem tanh_facts_oqx (x : ℝ) (hx : 0 < x) :
    0 < Real.tanh x ∧ 0 < 1 - Real.tanh x ^ 2 ∧
      HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := Real.cosh_pos x
  refine ⟨?_, ?_, hasDerivAt_tanh x⟩
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hx) hc
  · have h : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (by positivity), sub_mul,
        div_mul_cancel₀ _ (by positivity), one_mul, Real.cosh_sq]
      ring
    rw [h]
    positivity

end Blocks

variable {T : Type u} {d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dOut] [Fintype V] [DecidableEq V]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

omit [Fintype dOut] in
/-- **One choice of weights** for every hidden state after the first block: attention blocks and
`tanh` or GELU blocks, the first one an attention block, `V ≥ d + 1`. -/
theorem exists_offQuadrics_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1)
    [Nonempty d] (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (ℓ : Fin (L + 1)) :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) V dOut,
      OffQuadrics _ S θ ℓ.succ := by
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ → ℝ,
      ∀ x, 0 < x → 0 < σ x ∧ 0 < σ' x ∧ HasDerivAt σ (σ' x) x := by
    rcases hσ with rfl | rfl
    · exact ⟨_, tanh_facts_oqx⟩
    · exact ⟨_, gelu_facts_oqx⟩
  exact exists_offQuadrics_oqx
    (A := Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) hχ hS hdV hrefl
    (fun ℓ => IsEmpty (hid ℓ)) h0 (fun ℓ => blockAct_mlp_oqx hk hrefl hσ' χ ℓ) hst hts ℓ

omit [Fintype dOut] in
/-- **One choice of weights** for every hidden state after the first block: attention blocks and
SwiGLU or GeGLU blocks, the first one an attention block, `V ≥ d + 1`. -/
theorem exists_offQuadrics_attentionPosGated (hσ : σ = silu ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1)
    [Nonempty d] (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (ℓ : Fin (L + 1)) :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) V dOut,
      OffQuadrics _ S θ ℓ.succ := by
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ → ℝ,
      ∀ x, 0 < x → 0 < σ x ∧ 0 < σ' x ∧ HasDerivAt σ (σ' x) x := by
    rcases hσ with rfl | rfl
    · exact ⟨_, silu_facts_oqx⟩
    · exact ⟨_, gelu_facts_oqx⟩
  exact exists_offQuadrics_oqx
    (A := Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) hχ hS hdV hrefl
    (fun ℓ => IsEmpty (hid ℓ)) h0 (fun ℓ => blockAct_gated_oqx hk hrefl hσ' χ ℓ) hst hts ℓ

end Skips
