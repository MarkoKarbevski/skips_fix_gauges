import LinearHybrid.General.Analytic
import LinearHybrid.Layers.Gains
import LinearHybrid.Memory.Rotation

/-!
# The scores of one head of softmax attention

Facts for `LinearHybrid/Layers/Softmax.lean` about the queries `q(x) = γ^Q ⊙ N(x W_Q)` and the keys
`k(x) = γ^K ⊙ N(x W_K)` of one head and about the fixed rotation `𝓡`.

* `rot_mul_rot`, `rot_zero`, `rot_eq_one`, `diagonal_mul_rot_iff`: the rotations.
* `gainDot`: the motion of a row `γ ⊙ N(x W)` along a line of weights; `scoreDot`: that of a score.
* `scores_rigid`: if no score `q(x) 𝓡^i k(x')ᵀ` moves, for `i = 1` and, if some channels are
  rotated, `i = 2`, then only the gains move, `γ^K` against `γ^Q`, by one number for every rotated
  pair and every other channel.
-/

namespace LinearHybrid.SoftmaxHead

open Matrix
open scoped Matrix.Norms.Elementwise

variable {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

/-! ### Rotations -/

/-- The angles of two rotations add up. -/
theorem rot_mul_rot (φ ψ : R → ℝ) :
    (rot φ * rot ψ : Matrix (RotChan R U) (RotChan R U) ℝ) = rot (φ + ψ) := by
  rw [rot, rot, rot, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  congr 1
  ext ⟨m, a⟩ ⟨m', b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · by_cases h : m = m'
    · subst h
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
    · simp [h]
  · intro m₁ _ h
    exact Finset.sum_eq_zero fun b _ => by simp [h.symm]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype R] [Fintype U] in
/-- The rotation by the angles `0` is the identity. -/
theorem rot_zero : (rot (0 : R → ℝ) : Matrix (RotChan R U) (RotChan R U) ℝ) = 1 := by
  rw [rot, ← fromBlocks_one]
  congr 1
  ext ⟨m, a⟩ ⟨m', b⟩
  by_cases h : m = m'
  · subst h
    fin_cases a <;> fin_cases b <;> simp
  · simp [h]

omit [Fintype R] [Fintype U] in
/-- Without rotated pairs every rotation is the identity. -/
theorem rot_eq_one [IsEmpty R] (φ : R → ℝ) :
    (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ) = 1 := by
  rw [Subsingleton.elim φ 0, rot_zero]

omit [Fintype R] [Fintype U] in
/-- An entry of a rotation between channels with different numbers is zero, if the two channels of a
pair have the same number. -/
theorem rot_apply_eq_zero {μ : RotChan R U → ℝ} (hμ : ∀ m, μ (.inl (m, 0)) = μ (.inl (m, 1)))
    (φ : R → ℝ) {l l' : RotChan R U} (h : μ l ≠ μ l') : rot φ l l' = 0 := by
  rcases l with ⟨m, a⟩ | u <;> rcases l' with ⟨m', b⟩ | u'
  · refine ite_eq_right fun hm => h ?_
    obtain rfl : m = m' := hm
    fin_cases a <;> fin_cases b <;> simp [hμ]
  · rfl
  · rfl
  · exact Matrix.one_apply_ne fun hu => h (by rw [hu])

/-- A diagonal matrix that commutes with a rotation by angles in `(0, π)` has the same number on the
two channels of a pair. -/
theorem eq_of_commute_rot {ϑ : R → ℝ} (hϑ : HyperLatent.Angles ϑ) {μ : RotChan R U → ℝ}
    (h : diagonal μ * rot ϑ = rot ϑ * diagonal μ) (m : R) :
    μ (.inl (m, 0)) = μ (.inl (m, 1)) := by
  have h1 := congrFun (congrFun h (.inl (m, 0))) (.inl (m, 1))
  rw [diagonal_mul, mul_diagonal] at h1
  have h2 : (rot ϑ : Matrix (RotChan R U) (RotChan R U) ℝ) (.inl (m, 0)) (.inl (m, 1))
      = -Real.sin (ϑ m) := by simp [rot]
  rw [h2, mul_comm] at h1
  exact mul_left_cancel₀ (neg_ne_zero.2 (Real.sin_pos_of_mem_Ioo (hϑ.2 m)).ne') h1

/-! ### The motion of the queries and keys -/

variable {d K : Type} [Fintype d] [Fintype K]

/-- **The motion of a row** `γ ⊙ N(x W)` along the line of weights `(γ + s γ', W + s W')`. -/
noncomputable def gainDot (ε : ℝ) (γ γ' : K → ℝ) (W W' : Matrix d K ℝ) (x : d → ℝ) : K → ℝ :=
  fun l => deriv (fun s : ℝ => gainRow ε (γ + s • γ') (W + s • W') x l) 0

/-- `gainDot` is the derivative. -/
theorem hasDerivAt_gainRow {ε : ℝ} (hε : 0 < ε) (γ γ' : K → ℝ) (W W' : Matrix d K ℝ) (x : d → ℝ)
    (l : K) : HasDerivAt (fun s : ℝ => gainRow ε (γ + s • γ') (W + s • W') x l)
      (gainDot ε γ γ' W W' x l) 0 := by
  refine DifferentiableAt.hasDerivAt (AnalyticAt.differentiableAt ?_)
  refine AnalyticAt.fun_mul (analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)) ?_
  refine analyticAt_rmsRow hε (fun l => ?_) l
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul ?_
  exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)

/-- If the gains move by `γ μ` and `W` does not move, every entry of the row moves by `μ` times
itself. -/
theorem gainDot_gain (ε : ℝ) (γ μ : K → ℝ) (W : Matrix d K ℝ) (x : d → ℝ) (l : K) :
    gainDot ε γ (fun l => γ l * μ l) W 0 x l = gainRow ε γ W x l * μ l := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const (γ l * μ l)).const_add (γ l)).mul_const
    (Skips.rmsRow ε (x ᵥ* W) l)
  have h2 : HasDerivAt (fun s : ℝ => gainRow ε (γ + s • fun l => γ l * μ l) (W + s • 0) x l)
      (1 * (γ l * μ l) * Skips.rmsRow ε (x ᵥ* W) l) 0 := by
    simp only [smul_zero, add_zero]
    exact h1
  rw [gainDot, h2.deriv, gainRow]
  ring

/-- A row `γ ⊙ N(x W)` is odd in `x`. -/
theorem gainRow_neg (ε : ℝ) (γ : K → ℝ) (W : Matrix d K ℝ) (x : d → ℝ) :
    gainRow ε γ W (-x) = -gainRow ε γ W x := by
  funext l
  simp only [gainRow, Skips.rmsRow, neg_vecMul, neg_dotProduct, dotProduct_neg, neg_neg,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]

/-- The motion of a row `γ ⊙ N(x W)` is odd in `x`. -/
theorem gainDot_neg (ε : ℝ) (γ γ' : K → ℝ) (W W' : Matrix d K ℝ) (x : d → ℝ) :
    gainDot ε γ γ' W W' (-x) = -gainDot ε γ γ' W W' x := by
  funext l
  simp only [gainDot, gainRow_neg, Pi.neg_apply]
  exact deriv.fun_neg

/-! ### Scores that do not move -/

/-- The matrix whose column `l` is the unit row at `ι l`. -/
def unitCols [DecidableEq d] (ι : K → d) : Matrix d K ℝ :=
  Matrix.of fun i l => if i = ι l then 1 else 0

omit [Fintype K] in
/-- A product with `unitCols` picks out coordinates. -/
theorem vecMul_unitCols [DecidableEq d] (ι : K → d) (x : d → ℝ) : x ᵥ* unitCols ι = x ∘ ι := by
  funext l
  simp [vecMul, dotProduct, unitCols]

omit [Fintype K] in
/-- If `ι` is injective, the products with `unitCols` take all values. -/
theorem unitCols_surjective [DecidableEq d] {ι : K → d} (hι : Function.Injective ι) :
    Function.Surjective fun x : d → ℝ => x ᵥ* unitCols ι := fun y => by
  classical
  obtain ⟨x, hx⟩ := hι.surjective_comp_right (γ := ℝ) y
  exact ⟨x, (vecMul_unitCols ι x).trans hx⟩

/-- At the unit row `ι l` the row `γ ⊙ N(x W)` is a multiple of a unit row. -/
theorem gainRow_unit [DecidableEq d] [DecidableEq K] {ε : ℝ} (hε : 0 < ε) {γ : K → ℝ}
    (hγ : ∀ l, γ l ≠ 0) {ι : K → d} (hι : Function.Injective ι) (l : K) : ∃ a : ℝ, a ≠ 0 ∧
      gainRow ε γ (unitCols ι) (Pi.single (ι l) 1) = Pi.single l a := by
  have h1 : (Pi.single (ι l) 1 : d → ℝ) ᵥ* unitCols ι = Pi.single l 1 := by
    rw [vecMul_unitCols]
    funext l'
    simp only [Function.comp_apply, Pi.single_apply, hι.eq_iff]
  have h2 : 0 < Real.sqrt (((Pi.single l 1 : K → ℝ) ⬝ᵥ Pi.single l 1) / (Fintype.card K : ℝ) + ε) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
      (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)) hε)
  refine ⟨γ l * (Real.sqrt (((Pi.single l 1 : K → ℝ) ⬝ᵥ Pi.single l 1)
    / (Fintype.card K : ℝ) + ε))⁻¹, mul_ne_zero (hγ l) (inv_ne_zero h2.ne'), funext fun l' => ?_⟩
  rw [gainRow, h1, Skips.rmsRow, Pi.smul_apply, smul_eq_mul]
  by_cases h : l' = l
  · subst h
    simp only [Pi.single_eq_same, mul_one]
  · simp only [Pi.single_eq_of_ne h, mul_zero]

/-- **The motion of a score** `q(x) 𝓡 k(x')ᵀ`, for rows `q`, `k` with the motions `q'`, `k'`. -/
def scoreDot (S : Matrix K K ℝ) (q q' k k' : K → ℝ) : ℝ := (q' ᵥ* S) ⬝ᵥ k + (q ᵥ* S) ⬝ᵥ k'

/-- A score moves by `scoreDot`. -/
theorem hasDerivAt_score (S : Matrix K K ℝ) {q k : ℝ → K → ℝ} {q' k' : K → ℝ}
    (hq : ∀ l, HasDerivAt (fun s => q s l) (q' l) 0)
    (hk : ∀ l, HasDerivAt (fun s => k s l) (k' l) 0) :
    HasDerivAt (fun s => (q s ᵥ* S) ⬝ᵥ k s) (scoreDot S (q 0) q' (k 0) k') 0 := by
  rw [scoreDot]
  simp only [vecMul, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ =>
    (HasDerivAt.fun_sum fun i _ => (hq i).mul_const (S i l)).fun_mul (hk l)

/-- If the queries move by `-μ` times themselves and the keys by `μ` times themselves, and the
matrix only mixes channels with the same `μ`, then the score does not move. -/
theorem scoreDot_eq_zero {S : Matrix K K ℝ} {q q' k k' μ : K → ℝ} (hq : ∀ l, q' l = q l * -μ l)
    (hk : ∀ l, k' l = k l * μ l) (hS : ∀ l l', μ l ≠ μ l' → S l l' = 0) :
    scoreDot S q q' k k' = 0 := by
  simp only [scoreDot, vecMul, dotProduct, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun l _ => ?_
  rw [hq, hk]
  by_cases h : μ l = μ l'
  · rw [h]
    ring
  · rw [hS l l' h]
    ring

/-- **Step 3:** let the queries `q` and the keys `k` be multiples of the unit row `l` at some `e l`.
If no score moves for the matrices `S` and `S²` (or for `S = 1`), except perhaps where `x` and `x'`
are both in the set `N`, which contains no `e l`, then `k'(x) = k(x) M` and `q'(x) = -q(x) Mᵀ` with
a matrix `M`, and `Mᵀ` commutes with `S`. -/
theorem exists_matrix [DecidableEq K] {X : Type} {N : X → Prop} {q q' k k' : X → K → ℝ}
    {S S' : Matrix K K ℝ} (hS : S * S' = 1) {e : K → X} (he : ∀ l, ¬ N (e l)) {a b : K → ℝ}
    (ha : ∀ l, a l ≠ 0) (hb : ∀ l, b l ≠ 0) (hqe : ∀ l, q (e l) = Pi.single l (a l))
    (hke : ∀ l, k (e l) = Pi.single l (b l))
    (h1 : ∀ x x', ¬ (N x ∧ N x') → scoreDot S (q x) (q' x) (k x') (k' x') = 0)
    (h2 : S = 1 ∨ ∀ x x', ¬ (N x ∧ N x') → scoreDot (S * S) (q x) (q' x) (k x') (k' x') = 0) :
    ∃ M : Matrix K K ℝ, (∀ x, k' x = k x ᵥ* M) ∧ (∀ x, q' x = q x ᵥ* -Mᵀ) ∧ Mᵀ * S = S * Mᵀ := by
  have hS' : S' * S = 1 := mul_eq_one_comm.1 hS
  -- the matrix `B` with `q'(x) = q(x) B`
  let B : Matrix K K ℝ := Matrix.of fun l => (a l)⁻¹ • q' (e l)
  have hB : ∀ l, q' (e l) = q (e l) ᵥ* B := fun l => by
    rw [hqe]
    funext l'
    simp [vecMul, dotProduct, Pi.single_apply, B, ha l]
  -- the keys move by the same matrix, conjugated by the rotation
  have key : ∀ T : Matrix K K ℝ,
      (∀ x x', ¬ (N x ∧ N x') → scoreDot T (q x) (q' x) (k x') (k' x') = 0) →
      ∀ x, T *ᵥ k' x = -((B * T) *ᵥ k x) := by
    intro T hT x
    funext l
    have h3 := hT (e l) x fun h => he l h.1
    rw [scoreDot, hB, hqe, ← dotProduct_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
      single_dotProduct, single_dotProduct, ← mul_add, mulVec_mulVec] at h3
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h3).resolve_left (ha l))
  have hk1 : ∀ x, k' x = -((S' * (B * S)) *ᵥ k x) := fun x => by
    have h3 := congrArg (S' *ᵥ ·) (key S h1 x)
    simpa only [mulVec_mulVec, hS', one_mulVec, mulVec_neg] using h3
  -- all queries move by `B`
  have hq1 : ∀ x, q' x = q x ᵥ* B := fun x => by
    have h3 : q' x ᵥ* S = (q x ᵥ* B) ᵥ* S := by
      funext l
      have h4 := h1 x (e l) fun h => he l h.2
      have h5 : (q x ᵥ* S) ⬝ᵥ k' (e l) = -(((q x ᵥ* B) ᵥ* S) ⬝ᵥ k (e l)) := by
        rw [← dotProduct_mulVec, key S h1, dotProduct_neg, dotProduct_mulVec, vecMul_vecMul]
      rw [scoreDot, h5, hke, dotProduct_single, dotProduct_single, ← sub_eq_add_neg,
        ← sub_mul] at h4
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (hb l))
    have h4 := congrArg (· ᵥ* S') h3
    simpa only [vecMul_vecMul, Matrix.mul_assoc, hS, Matrix.mul_one, vecMul_one] using h4
  -- `B` commutes with the rotation
  have hBS : B * S = S * B := by
    rcases h2 with rfl | h2
    · rw [Matrix.mul_one, Matrix.one_mul]
    have h3 : S * (B * S) = B * (S * S) := by
      refine Matrix.ext_of_mulVec_single fun l => ?_
      have h4 := key (S * S) h2 (e l)
      rw [← mulVec_mulVec, key S h1, mulVec_neg, neg_inj, mulVec_mulVec, hke] at h4
      have h5 : (Pi.single l (b l) : K → ℝ) = b l • Pi.single l 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h5, mulVec_smul, mulVec_smul] at h4
      exact smul_right_injective _ (hb l) h4
    have h4 := congrArg (· * S') h3
    simp only [Matrix.mul_assoc, hS, Matrix.mul_one] at h4
    exact h4.symm
  refine ⟨-Bᵀ, fun x => ?_, fun x => ?_, ?_⟩
  · rw [hk1, hBS, ← Matrix.mul_assoc, hS', Matrix.one_mul, vecMul_neg, vecMul_transpose]
  · rw [hq1, transpose_neg, transpose_transpose, neg_neg]
  · rw [transpose_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, hBS]

/-- **Steps 3 and 4:** at the weights `W_Q = W_K = unitCols ι`, if no score `q(x) 𝓡^i k(x')ᵀ` moves
for `i = 1` and, if some channels are rotated, `i = 2`, except perhaps where the entries of `x` and
those of `x'` add up to zero, then only the gains move, and `γ^K` moves against `γ^Q`. -/
theorem scores_rigid [DecidableEq d] {ϑ : R → ℝ} (hϑ : HyperLatent.Angles ϑ) {εq εk : ℝ}
    (hεq : 0 < εq) (hεk : 0 < εk) {ι : RotChan R U → d} (hι : Function.Injective ι)
    {γQ γK γQ' γK' : RotChan R U → ℝ} (hγQ : ∀ l, γQ l ≠ 0) (hγK : ∀ l, γK l ≠ 0)
    (hγ : ∀ l j, l ≠ j → (γK l * γQ l) ^ 2 ≠ (γK j * γQ j) ^ 2) {WQ' WK' : Matrix d (RotChan R U) ℝ}
    (h : ∀ i : ℕ, (i = 1 ∨ i = 2 ∧ Nonempty R) → ∀ x x' : d → ℝ,
      ¬ (∑ j, x j = 0 ∧ ∑ j, x' j = 0) → scoreDot (rot fun m => (i : ℝ) * ϑ m)
        (gainRow εq γQ (unitCols ι) x) (gainDot εq γQ γQ' (unitCols ι) WQ' x)
        (gainRow εk γK (unitCols ι) x') (gainDot εk γK γK' (unitCols ι) WK' x') = 0) :
    WQ' = 0 ∧ WK' = 0 ∧ ∃ μ : RotChan R U → ℝ, (∀ m, μ (.inl (m, 0)) = μ (.inl (m, 1))) ∧
      (∀ l, γK' l = γK l * μ l) ∧ ∀ l, γQ' l = -(γQ l * μ l) := by
  choose a ha hqe using gainRow_unit hεq hγQ hι
  choose b hb hke using gainRow_unit hεk hγK hι
  have hS : (rot ϑ * rot (-ϑ) : Matrix (RotChan R U) (RotChan R U) ℝ) = 1 := by
    rw [rot_mul_rot, add_neg_cancel, rot_zero]
  have e1 : (fun m => ((1 : ℕ) : ℝ) * ϑ m) = ϑ := funext fun m => by rw [Nat.cast_one, one_mul]
  have e2 : (rot fun m => ((2 : ℕ) : ℝ) * ϑ m) = (rot ϑ * rot ϑ : Matrix (RotChan R U) _ ℝ) := by
    rw [rot_mul_rot]
    exact congrArg rot (funext fun m => by rw [Nat.cast_two, two_mul]; rfl)
  obtain ⟨M, hk, hq, hM⟩ := exists_matrix (N := fun x : d → ℝ => ∑ j, x j = 0) hS
    (e := fun l => Pi.single (ι l) 1) (fun l => by simp) ha hb hqe hke
    (fun x x' hx => by simpa only [e1] using h 1 (.inl rfl) x x' hx) (by
      rcases isEmpty_or_nonempty R with hR | hR
      · exact .inl (rot_eq_one ϑ)
      · exact .inr fun x x' hx => by simpa only [e2] using h 2 (.inr ⟨rfl, hR⟩) x x' hx)
  obtain ⟨h1, h2, μ, rfl, h3, h4⟩ := gains hεq hεk (unitCols_surjective hι) (unitCols_surjective hι)
    hγQ hγK hγ (M := M) (τ := 0) (fun x => hasDerivAt_pi.2 fun l => by
      rw [← hk]
      exact hasDerivAt_gainRow hεk _ _ _ _ x l) (fun x => hasDerivAt_pi.2 fun l => by
      rw [zero_smul, zero_sub, ← hq]
      exact hasDerivAt_gainRow hεq _ _ _ _ x l)
  rw [diagonal_transpose] at hM
  exact ⟨h1, h2, μ, eq_of_commute_rot hϑ hM, h3, fun l => by rw [h4, zero_sub, mul_neg]⟩

end LinearHybrid.SoftmaxHead
