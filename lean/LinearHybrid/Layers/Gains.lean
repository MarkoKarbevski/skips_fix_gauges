import LinearHybrid.General.Analytic
import HyperLatent.General.Generic

/-!
# Gains behind a normalization (Lemma 8)

Paper, Appendix B.4, **Lemma 8** (Gains). "Let `q(x) = γ^Q ⊙ N(x W_Q)` and `k(x) = γ^K ⊙ N(x W_K)`
for rows `x ∈ ℝ^{1×d}`, where `W_Q` and `W_K` have independent columns. For almost all gains the
following holds. If a direction moves `k(x)` by `k(x) M` and `q(x)` by `q(x)(τ I - Mᵀ)` for all `x`,
with a matrix `M` and a number `τ`, then `Ẇ_Q = 0`, `Ẇ_K = 0`, `M` is diagonal, `γ̇^K = γ^K M` and
`γ̇^Q = γ^Q (τ I - M)`."

It holds for all gains without zeros for which the squares of the products `γ^K_j γ^Q_j` are
different (`gains`), and almost all gains are of this form (`ae_gains`).
-/

namespace LinearHybrid

open Matrix

variable {d K : Type*} [Fintype d] [Fintype K] [DecidableEq K]

/-- A row of queries or keys with an RMSNorm and gains: `γ ⊙ N(x W)`. -/
noncomputable def gainRow (ε : ℝ) (γ : K → ℝ) (W : Matrix d K ℝ) (x : d → ℝ) : K → ℝ :=
  fun l => γ l * Skips.rmsRow ε (x ᵥ* W) l

/-- One half of the proof of Lemma 8: if a direction moves the row `γ ⊙ N(x W)` by itself times a
matrix `N`, for all `x`, then `Ẇ = W B` with an antisymmetric matrix `B`, and `N` is given by `B`
and `γ̇`. -/
private theorem exists_antisymmetric {ε : ℝ} (hε : 0 < ε) {W W' : Matrix d K ℝ}
    (hW : Function.Surjective fun x : d → ℝ => x ᵥ* W) {γ γ' : K → ℝ} (hγ : ∀ l, γ l ≠ 0)
    {N : Matrix K K ℝ}
    (h : ∀ x, HasDerivAt (fun s : ℝ => gainRow ε (γ + s • γ') (W + s • W') x)
      (gainRow ε γ W x ᵥ* N) 0) :
    ∃ B : Matrix K K ℝ, W' = W * B ∧ (∀ j l, B j l = -B l j) ∧
      ∀ j l, γ j * N j l = (if j = l then γ' l else 0) + γ l * B j l := by
  have : DecidableEq d := Classical.decEq d
  -- the equation without denominators, `e = x W` and `ė = x Ẇ`
  have h1 : ∀ x l, ((x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε)
      * (γ' l * (x ᵥ* W) l + γ l * (x ᵥ* W') l - ∑ j, γ j * (x ᵥ* W) j * N j l)
        = γ l * (x ᵥ* W) l * ((x ᵥ* W ⬝ᵥ x ᵥ* W') / (Fintype.card K : ℝ)) := by
    intro x l
    have hn : 0 < (x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε := add_pos_of_nonneg_of_pos
      (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)) hε
    have h2 : ∀ l, HasDerivAt (fun s : ℝ => (x ᵥ* (W + s • W')) l) ((x ᵥ* W') l) 0 := by
      intro l
      have h3 : ∀ s : ℝ, (x ᵥ* (W + s • W')) l = (x ᵥ* W) l + s * (x ᵥ* W') l := by
        intro s
        rw [Matrix.vecMul_add, Matrix.vecMul_smul]
        rfl
      simp only [h3]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((x ᵥ* W') l)).const_add ((x ᵥ* W) l)
    have h4 : HasDerivAt (fun s : ℝ => γ l + s * γ' l) (γ' l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (γ' l)).const_add (γ l)
    have h5 := (h4.fun_mul (hasDerivAt_rmsRow hε h2 l)).unique (hasDerivAt_pi.1 (h x) l)
    simp only [zero_smul, add_zero, zero_mul] at h5
    have h6 : (gainRow ε γ W x ᵥ* N) l
        = (Real.sqrt ((x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε))⁻¹
          * ∑ j, γ j * (x ᵥ* W) j * N j l := by
      rw [vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      show γ j * (_⁻¹ * (x ᵥ* W) j) * N j l = _
      ring
    have h7 : Skips.rmsRow ε (x ᵥ* W) l
        = (Real.sqrt ((x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε))⁻¹ * (x ᵥ* W) l := rfl
    rw [h6, h7] at h5
    have h8 : Real.sqrt ((x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε) ≠ 0 :=
      (Real.sqrt_pos.2 hn).ne'
    have h9 := hn.ne'
    field_simp at h5 ⊢
    linear_combination h5
  -- a right inverse `P` of `x ↦ x W`
  choose P₀ hP₀ using hW
  let P : Matrix K d ℝ := Matrix.of fun i => P₀ (Pi.single i 1)
  have hPW : P * W = 1 := by
    ext i l
    have h2 : (P * W) i l = (Pi.single i 1 : K → ℝ) l := congrFun (hP₀ (Pi.single i 1)) l
    rw [h2, Pi.single_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  let B : Matrix K K ℝ := P * W'
  -- `Ẇ = W B`, as `Ẇ` vanishes where `W` does
  have hB : W' = W * B := by
    have h2 : ∀ x : d → ℝ, x ᵥ* W' = x ᵥ* (W * B) := by
      intro x
      have h3 : (x - x ᵥ* W ᵥ* P) ᵥ* W = 0 := by
        rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hPW, Matrix.mul_one,
          sub_self]
      have h4 : (x - x ᵥ* W ᵥ* P) ᵥ* W' = 0 := by
        funext l
        have h5 := h1 (x - x ᵥ* W ᵥ* P) l
        rw [h3] at h5
        simp only [Pi.zero_apply, mul_zero, zero_mul, zero_dotProduct, zero_div, zero_add,
          Finset.sum_const_zero, sub_zero] at h5
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hε.ne')).resolve_left (hγ l)
      rw [Matrix.sub_vecMul, sub_eq_zero] at h4
      rw [h4, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    ext i l
    have h3 := congrFun (h2 (Pi.single i 1)) l
    rwa [Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h3
  -- the equation in terms of `e`
  have h2 : ∀ (e : K → ℝ) l, ((e ⬝ᵥ e) / (Fintype.card K : ℝ) + ε)
      * (γ' l * e l + γ l * (e ᵥ* B) l - ∑ j, γ j * e j * N j l)
        = γ l * e l * ((e ⬝ᵥ e ᵥ* B) / (Fintype.card K : ℝ)) := by
    intro e l
    have h3 := h1 (e ᵥ* P) l
    rwa [Matrix.vecMul_vecMul, hPW, Matrix.vecMul_one, Matrix.vecMul_vecMul] at h3
  -- both sides vanish, as they have different degrees
  have h3 : ∀ (e : K → ℝ) l, γ' l * e l + γ l * (e ᵥ* B) l - ∑ j, γ j * e j * N j l = 0 := by
    intro e l
    have h4 := h2 e l
    have h5 := h2 ((2 : ℝ) • e) l
    have h6 : ∑ j, γ j * ((2 : ℝ) • e) j * N j l = 2 * ∑ j, γ j * e j * N j l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h6, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
      at h5
    simp only [Pi.smul_apply, smul_eq_mul] at h5
    have h7 : ε * (γ' l * e l + γ l * (e ᵥ* B) l - ∑ j, γ j * e j * N j l) = 0 := by
      linear_combination (4 / 3) * h4 - (1 / 6) * h5
    exact (mul_eq_zero.1 h7).resolve_left hε.ne'
  have h4 : ∀ (e : K → ℝ) l, e l ≠ 0 → e ⬝ᵥ e ᵥ* B = 0 := by
    intro e l he
    have h5 := h2 e l
    rw [h3, mul_zero] at h5
    have h6 := (mul_eq_zero.1 h5.symm).resolve_left (mul_ne_zero (hγ l) he)
    have : Nonempty K := ⟨l⟩
    exact (div_eq_zero_iff.1 h6).resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine ⟨B, hB, fun j l => ?_, fun j l => ?_⟩
  · have h5 : ∀ j, B j j = 0 := by
      intro j
      have h6 := h4 (Pi.single j 1) j (by rw [Pi.single_eq_same]; exact one_ne_zero)
      rwa [Matrix.single_one_vecMul, single_one_dotProduct] at h6
    by_cases hjl : j = l
    · rw [hjl, h5, neg_zero]
    · have h6 := h4 (Pi.single j 1 + Pi.single l 1) j (by
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjl, add_zero]
        exact one_ne_zero)
      rw [Matrix.add_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul, add_dotProduct,
        single_one_dotProduct, single_one_dotProduct] at h6
      simp only [Pi.add_apply, Matrix.row_apply] at h6
      have h7 := h5 j
      have h8 := h5 l
      linarith
  · have h5 := h3 (Pi.single j 1) l
    rw [Matrix.single_one_vecMul, Finset.sum_eq_single j (fun i _ hi => by
      rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ j) h),
      Pi.single_eq_same, mul_one] at h5
    have h6 : γ' l * (Pi.single j 1 : K → ℝ) l = if j = l then γ' l else 0 := by
      rw [Pi.single_apply]
      split_ifs with h7 h8 h8
      · exact mul_one _
      · exact absurd h7.symm h8
      · exact absurd h8.symm h7
      · exact mul_zero _
    rw [h6, Matrix.row_apply] at h5
    linarith

/-- **Lemma 8 (Gains).** The rows `x W` take all values because the columns of `W` are independent.
A direction `(Ẇ_Q, Ẇ_K, γ̇^Q, γ̇^K)` moves the queries and keys by the derivatives at `s = 0` along
the line of weights through the given ones. -/
theorem gains {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk) {WQ WK : Matrix d K ℝ}
    (hWQ : Function.Surjective fun x : d → ℝ => x ᵥ* WQ)
    (hWK : Function.Surjective fun x : d → ℝ => x ᵥ* WK) {γQ γK : K → ℝ} (hγQ : ∀ l, γQ l ≠ 0)
    (hγK : ∀ l, γK l ≠ 0) (hγ : ∀ l j, l ≠ j → (γK l * γQ l) ^ 2 ≠ (γK j * γQ j) ^ 2)
    {WQ' WK' : Matrix d K ℝ} {γQ' γK' : K → ℝ} {M : Matrix K K ℝ} {τ : ℝ}
    (hk : ∀ x, HasDerivAt (fun s : ℝ => gainRow εk (γK + s • γK') (WK + s • WK') x)
      (gainRow εk γK WK x ᵥ* M) 0)
    (hq : ∀ x, HasDerivAt (fun s : ℝ => gainRow εq (γQ + s • γQ') (WQ + s • WQ') x)
      (gainRow εq γQ WQ x ᵥ* (τ • (1 : Matrix K K ℝ) - Mᵀ)) 0) :
    WQ' = 0 ∧ WK' = 0 ∧ ∃ μ : K → ℝ, M = diagonal μ ∧ (∀ l, γK' l = γK l * μ l) ∧
      ∀ l, γQ' l = γQ l * (τ - μ l) := by
  obtain ⟨B, hB, hBa, hBM⟩ := exists_antisymmetric hεk hWK hγK hk
  obtain ⟨B', hB', hBa', hBM'⟩ := exists_antisymmetric hεq hWQ hγQ hq
  -- the entries of `B` and `B'` off the diagonal
  have h1 : ∀ j l, j ≠ l → γK j * γQ j * B j l = γK l * γQ l * B' j l := by
    intro j l hjl
    have e1 := hBM l j
    have e2 := hBM' j l
    rw [ite_eq_right hjl.symm, zero_add, hBa] at e1
    rw [ite_eq_right hjl, zero_add] at e2
    have e3 : (τ • (1 : Matrix K K ℝ) - Mᵀ) j l = -M l j := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hjl, smul_zero, zero_sub,
        Matrix.transpose_apply]
    rw [e3] at e2
    linear_combination γQ j * e1 + γK l * e2
  have h2 : ∀ j l, B j l = 0 := by
    intro j l
    by_cases hjl : j = l
    · have := hBa j l
      rw [hjl] at this ⊢
      linarith
    · have e1 := h1 j l hjl
      have e2 := h1 l j (Ne.symm hjl)
      rw [hBa l j, hBa' l j] at e2
      have e3 : ((γK j * γQ j) ^ 2 - (γK l * γQ l) ^ 2) * B j l = 0 := by
        linear_combination (γK j * γQ j) * e1 + (γK l * γQ l) * e2
      exact (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 (hγ j l hjl))
  have h3 : ∀ j l, B' j l = 0 := by
    intro j l
    by_cases hjl : j = l
    · have := hBa' j l
      rw [hjl] at this ⊢
      linarith
    · have e1 := h1 j l hjl
      rw [h2, mul_zero] at e1
      exact (mul_eq_zero.1 e1.symm).resolve_left (mul_ne_zero (hγK l) (hγQ l))
  have h4 : B = 0 := Matrix.ext h2
  have h5 : B' = 0 := Matrix.ext h3
  refine ⟨by rw [hB', h5, Matrix.mul_zero], by rw [hB, h4, Matrix.mul_zero], fun l => M l l, ?_,
    fun l => ?_, fun l => ?_⟩
  · ext j l
    by_cases hjl : j = l
    · rw [hjl, diagonal_apply_eq]
    · have e1 := hBM j l
      rw [ite_eq_right hjl, h2, mul_zero, add_zero] at e1
      rw [diagonal_apply_ne _ hjl]
      exact (mul_eq_zero.1 e1).resolve_left (hγK j)
  · have e1 := hBM l l
    rw [ite_eq_left rfl, h2, mul_zero, add_zero] at e1
    exact e1.symm
  · have e1 := hBM' l l
    rw [ite_eq_left rfl, h3, mul_zero, add_zero, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.transpose_apply] at e1
    exact e1.symm

/-- **Almost all gains satisfy the hypotheses of `gains`:** no gain is zero, and the squares of the
products `γ^K_j γ^Q_j` are different. A point `γ` is the pair `(γ^Q, γ^K)`. -/
theorem ae_gains (μ : MeasureTheory.Measure ((K → ℝ) × (K → ℝ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ γ ∂μ, (∀ l, γ.1 l ≠ 0) ∧ (∀ l, γ.2 l ≠ 0) ∧
      ∀ l j, l ≠ j → (γ.2 l * γ.1 l) ^ 2 ≠ (γ.2 j * γ.1 j) ^ 2 := by
  -- the gains are analytic functions of the point
  have hQ : ∀ l, AnalyticOnNhd ℝ (fun γ : (K → ℝ) × (K → ℝ) => γ.1 l) Set.univ := fun l =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) l).comp
      (ContinuousLinearMap.fst ℝ (K → ℝ) (K → ℝ))).analyticOnNhd _
  have hK : ∀ l, AnalyticOnNhd ℝ (fun γ : (K → ℝ) × (K → ℝ) => γ.2 l) Set.univ := fun l =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) l).comp
      (ContinuousLinearMap.snd ℝ (K → ℝ) (K → ℝ))).analyticOnNhd _
  refine HyperLatent.Generically.ae (.and (.all fun l => ⟨_, hQ l, ⟨1, one_ne_zero⟩, fun _ h => h⟩)
    (.and (.all fun l => ⟨_, hK l, ⟨1, one_ne_zero⟩, fun _ h => h⟩)
      (.all fun l => .all fun j => ?_))) μ
  by_cases h : l = j
  · exact .of_forall fun _ h' => absurd h h'
  · -- the difference of the two squares is not zero at a point with one gain `2`
    refine ⟨fun γ => (γ.2 l * γ.1 l) ^ 2 - (γ.2 j * γ.1 j) ^ 2,
      (((hK l).mul (hQ l)).pow 2).sub (((hK j).mul (hQ j)).pow 2),
        ⟨(1, Function.update 1 l 2), ?_⟩, fun γ h' _ => sub_ne_zero.1 h'⟩
    simp [Function.update_of_ne (Ne.symm h)]
    norm_num

end LinearHybrid
