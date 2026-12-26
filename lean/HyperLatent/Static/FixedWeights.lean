import HyperLatent.Static.Dense
import SkipsLean.Dimension.GenericRankOn

/-!
# Trained mixing with fixed weights (Corollary 9)

Paper, Appendix C.2, **Corollary 9** (Trained mixing with fixed weights): "For almost all weights,
static hyper-connections also compute the same function as a network (5) with the fixed weights
`a_ℓ = 𝟏^⊤/n` and `b_ℓ = 𝟏` in every layer, with other mixing matrices `A_ℓ`, with the same reads
and readout, and with `E` and every write multiplied by a number."

A write multiplied by the number `ω ℓ` multiplies the output of layer `ℓ` by `ω ℓ`. The new mixing
matrices and the numbers do not depend on the layers, on `χ`, `E`, `D` or on the input.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- The space of the connections `(a, A, b)`. -/
private abbrev ConnSpace_fw (n L : ℕ) : Type :=
  (Fin L → Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin n) ℝ) × (Fin L → Fin n → ℝ)

/-- A linear functional on the space of the connections is analytic. -/
private theorem analyticOnNhd_linear_fw {n L : ℕ} (l : ConnSpace_fw n L →ₗ[ℝ] ℝ) :
    AnalyticOnNhd ℝ (fun p => l p) Set.univ :=
  (LinearMap.toContinuousLinearMap l).analyticOnNhd _

/-- The entries of the read weights, with the row `𝟏^⊤` of the readout, are analytic. -/
private theorem analyticOnNhd_readRows_fw {n L : ℕ} (k : Fin (L + 1)) (i : Fin n) :
    AnalyticOnNhd ℝ (fun p : ConnSpace_fw n L => readRows p.1 k i) Set.univ := by
  induction k using Fin.lastCases with
  | last =>
    simp only [readRows, Fin.snoc_last]
    exact analyticOnNhd_const
  | cast ℓ =>
    simp only [readRows, Fin.snoc_castSucc]
    exact analyticOnNhd_linear_fw
      (LinearMap.proj i ∘ₗ LinearMap.proj (φ := fun _ : Fin L => Fin n → ℝ) ℓ ∘ₗ
        LinearMap.fst ℝ _ _)

/-- The entries of the write weights, with the column `𝟏` of the embedding, are analytic. -/
private theorem analyticOnNhd_writeCols_fw {n L : ℕ} (k : Fin (L + 1)) (i : Fin n) :
    AnalyticOnNhd ℝ (fun p : ConnSpace_fw n L => writeCols p.2.2 k i) Set.univ := by
  induction k using Fin.cases with
  | zero =>
    simp only [writeCols, Fin.cons_zero]
    exact analyticOnNhd_const
  | succ ℓ =>
    simp only [writeCols, Fin.cons_succ]
    exact analyticOnNhd_linear_fw
      (LinearMap.proj i ∘ₗ LinearMap.proj (φ := fun _ : Fin L => Fin n → ℝ) ℓ ∘ₗ
        LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)

/-- The zero set of an analytic function, with the instances of the space as explicit arguments: the
topology of a space of matrices comes by two paths, which agree only by unfolding. -/
private theorem measure_zeroSet_fw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (hB : BorelSpace E) (μ : Measure E)
    (hμ : μ.IsAddHaarMeasure) {f : E → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ x, f x ≠ 0) : μ {x : E | f x = 0} = 0 :=
  Skips.measure_zeroSet_of_analytic μ hf hne

/-- The space of the connections carries the Borel σ-algebra: as a space of families of numbers, a
matrix space is `Fin n → Fin n → ℝ`. -/
private theorem borelSpace_conn_fw (n L : ℕ) : BorelSpace (ConnSpace_fw n L) :=
  inferInstanceAs (BorelSpace
    ((Fin L → Fin n → ℝ) × (Fin L → Fin n → Fin n → ℝ) × (Fin L → Fin n → ℝ)))

/-- **For almost all connections, no `C_{ℓ+1,ℓ}` vanishes:** it is a polynomial in the weights,
with the value `n` where all of them are `1`. -/
private theorem ae_diag_ne_zero_fw (n L : ℕ) (hn : 0 < n) (μ : Measure (ConnSpace_fw n L))
    [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ k, readRows p.1 k ⬝ᵥ writeCols p.2.2 k ≠ 0 := by
  rw [ae_all_iff]
  intro k
  have han : AnalyticOnNhd ℝ
      (fun p : ConnSpace_fw n L => readRows p.1 k ⬝ᵥ writeCols p.2.2 k) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ =>
      (analyticOnNhd_readRows_fw k i).mul (analyticOnNhd_writeCols_fw k i)
  have hne : ∃ p : ConnSpace_fw n L, readRows p.1 k ⬝ᵥ writeCols p.2.2 k ≠ 0 := by
    refine ⟨(fun _ => 1, 0, fun _ => 1), ?_⟩
    have hr : readRows (fun _ : Fin L => (1 : Fin n → ℝ)) k = 1 := by
      induction k using Fin.lastCases with
      | last => exact Fin.snoc_last (α := fun _ => Fin n → ℝ) _ _
      | cast ℓ => exact Fin.snoc_castSucc (α := fun _ => Fin n → ℝ) _ _ _
    have hw : writeCols (fun _ : Fin L => (1 : Fin n → ℝ)) k = 1 := by
      induction k using Fin.cases with
      | zero => rfl
      | succ ℓ => rfl
    rw [hr, hw, one_dotProduct_one, Fintype.card_fin]
    exact Nat.cast_ne_zero.2 hn.ne'
  rw [ae_iff]
  simpa only [not_not] using
    measure_zeroSet_fw (borelSpace_conn_fw n L) μ hμ han hne

/-- An invertible matrix `N` with `t N = s`, for nonzero rows `t` and `s`. -/
private theorem exists_isUnit_vecMul_eq_fw {n : ℕ} {s t : Fin n → ℝ} (ht : t ≠ 0) (hs : s ≠ 0) :
    ∃ N : Matrix (Fin n) (Fin n) ℝ, IsUnit N.det ∧ t ᵥ* N = s := by
  obtain ⟨e, he⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) ht hs
  refine ⟨(LinearMap.toMatrix' (e.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ))ᵀ, ?_, ?_⟩
  · rw [Matrix.det_transpose, LinearMap.det_toMatrix']
    exact e.toLinearEquiv.isUnit_det'
  · rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    exact he

/-- **Corollary 9 (Trained mixing with fixed weights).** For almost all connections `(a, A, b)`
there are mixing matrices `A'` and nonzero numbers `κ` and `ω ℓ` such that the network with the
connections `(a, A, b)` computes the same as the network with `a_ℓ = 𝟏^⊤/n`, `A'_ℓ`, `b_ℓ = 𝟏`, the
embedding `κ E` and the writes multiplied by `ω ℓ`. -/
theorem ae_exists_fixed_weights (n L : ℕ) (hn : 0 < n)
    (μ : Measure ((Fin L → Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin n) ℝ) × (Fin L → Fin n → ℝ)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∃ (A' : Fin L → Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) (ω : Fin L → ℝ),
      κ ≠ 0 ∧ (∀ ℓ, ω ℓ ≠ 0) ∧ ∀ (T d dIn dOut : Type) [Fintype d] [Fintype dIn]
        (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
        (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ),
        staticEval Lyr χ p.1 p.2.1 p.2.2 E D x
          = staticEval (fun ℓ v => ω ℓ • Lyr ℓ v) χ (fun _ _ => (n : ℝ)⁻¹) A' (fun _ _ => 1)
              (κ • E) D x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  filter_upwards [ae_diag_ne_zero_fw n L hn μ] with p hp
  obtain ⟨a, A, b⟩ := p
  dsimp only at hp ⊢
  -- the rows `𝟏^⊤ M_ℓ` that we need: `n a_{ℓ+1}` for `ℓ < L`, and `𝟏^⊤` for `ℓ = L`
  let s : Fin (L + 1) → Fin n → ℝ := Fin.snoc (fun ℓ => (n : ℝ) • a ℓ) 1
  have hslast : s (Fin.last L) = 1 := Fin.snoc_last (α := fun _ => Fin n → ℝ) _ _
  have hscast : ∀ ℓ : Fin L, s ℓ.castSucc = (n : ℝ) • a ℓ :=
    fun ℓ => Fin.snoc_castSucc (α := fun _ => Fin n → ℝ) _ _ ℓ
  have hsc : ∀ k, s k ⬝ᵥ writeCols b k ≠ 0 := by
    intro k
    have hk := hp k
    induction k using Fin.lastCases with
    | last =>
      rw [readRows, Fin.snoc_last] at hk
      rwa [hslast]
    | cast ℓ =>
      rw [readRows, Fin.snoc_castSucc] at hk
      rw [hscast, smul_dotProduct]
      exact smul_ne_zero hn' hk
  -- `M_ℓ` is invertible, with that row and with `M_ℓ b_ℓ = ω_ℓ 𝟏`, where `n ω_ℓ = 𝟏^⊤ M_ℓ b_ℓ`
  let w : Fin (L + 1) → ℝ := fun k => (s k ⬝ᵥ writeCols b k) / n
  have hw : ∀ k, w k ≠ 0 := fun k => div_ne_zero (hsc k) hn'
  have hM : ∀ k, ∃ M : Matrix (Fin n) (Fin n) ℝ,
      IsUnit M.det ∧ 1 ᵥ* M = s k ∧ M *ᵥ writeCols b k = w k • 1 := by
    intro k
    have h1 : (1 : Fin n → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)
    have hs : s k ≠ 0 := fun h => hsc k (by rw [h, zero_dotProduct])
    obtain ⟨N, hN, hNs⟩ := exists_isUnit_vecMul_eq_fw h1 hs
    refine exists_isUnit_mulVec_eq_tel hN hNs (hsc k) ?_
    rw [dotProduct_smul, one_dotProduct_one, Fintype.card_fin, smul_eq_mul]
    exact div_mul_cancel₀ _ hn'
  choose M hdet hrow hcol using hM
  -- these changes of basis turn the weights into `𝟏^⊤/n` and `ω_ℓ 𝟏`
  refine ⟨fun ℓ => M ℓ.succ * A ℓ * (M ℓ.castSucc)⁻¹, w 0, fun ℓ => w ℓ.succ, hw 0,
    fun ℓ => hw _, ?_⟩
  intro T d dIn dOut _ _ Lyr χ E D x
  refine (staticEval_intertwine_tel Lyr χ (M := M) (hcol 0) (fun ℓ => ?_) (fun ℓ => ?_)
    (fun ℓ => hcol ℓ.succ) ((hrow _).trans hslast) E D x).symm
  · have h : (fun _ : Fin n => (n : ℝ)⁻¹) = (n : ℝ)⁻¹ • (1 : Fin n → ℝ) := by
      funext i
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [h, Matrix.smul_vecMul, hrow, hscast, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet _), Matrix.mul_one]

end HyperLatent
