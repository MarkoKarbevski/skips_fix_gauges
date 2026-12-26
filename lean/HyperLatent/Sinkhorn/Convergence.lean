import HyperLatent.Sinkhorn.Iterate

/-!
# The Sinkhorn iteration converges

Paper, Section 4.2: "The iteration of Sinkhorn and Knopp (1967) converges to" the doubly stochastic
matrix `𝒮(Ω)`. The paper cites this theorem; here it is proved for the positive matrices `e^Ω`.

The proof: let `P = 𝒮(Ω)`. After the first step the rows of the matrices `M` of the iteration add up
to one, and after a normalization of the columns its columns do, so the sum of all entries is `n`.
The number `-∑_ij P_ij log M_ij` therefore decreases in every normalization, by
`-∑_j log γ_j ≥ 0`, where `γ` are the sums of the columns or rows, and it is bounded from below. So
the sums `γ_j` converge to one. The matrices stay in a compact set of matrices with positive
entries, and every limit point is a doubly stochastic rescaling of `e^Ω`, hence it is `P`.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

/-! ### One step of the iteration -/

/-- The matrix after `K + 1` steps, entry by entry: `M_ij / γ_j / ρ_i` with the sums `γ` of the
columns of the matrix `M` after `K` steps and the sums `ρ` of the rows of `(M_ij / γ_j)`. -/
private theorem sinkhornIter_succ_cvg (K : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    sinkhornIter (K + 1) Ω i j = sinkhornIter K Ω i j / (∑ k, sinkhornIter K Ω k j)
      / ∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l := by
  unfold sinkhornIter
  rw [Function.iterate_succ_apply']
  rfl

/-- The sums of the columns are positive. -/
private theorem sum_col_pos_cvg (K : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    0 < ∑ k, sinkhornIter K Ω k j :=
  Finset.sum_pos (fun k _ => sinkhornIter_pos K Ω k j) ⟨j, Finset.mem_univ j⟩

/-- The sums of the rows are positive after the normalization of the columns. -/
private theorem sum_row_pos_cvg (K : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 < ∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l :=
  Finset.sum_pos (fun l _ => div_pos (sinkhornIter_pos K Ω i l) (sum_col_pos_cvg K Ω l))
    ⟨i, Finset.mem_univ i⟩

/-- One step subtracts `log γ_j + log ρ_i` from the logarithms of the entries. -/
private theorem log_sinkhornIter_succ_cvg (K : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Real.log (sinkhornIter (K + 1) Ω i j) = Real.log (sinkhornIter K Ω i j)
      - Real.log (∑ k, sinkhornIter K Ω k j)
      - Real.log (∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l) := by
  rw [sinkhornIter_succ_cvg, Real.log_div
    (div_pos (sinkhornIter_pos K Ω i j) (sum_col_pos_cvg K Ω j)).ne' (sum_row_pos_cvg K Ω i).ne',
    Real.log_div (sinkhornIter_pos K Ω i j).ne' (sum_col_pos_cvg K Ω j).ne']

/-- The logarithm of every matrix of the iteration differs from `Ω` by a matrix of `𝒦`. -/
private theorem log_sub_mem_cvg (K : ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ) :
    (sinkhornIter K Ω).map Real.log - Ω ∈ trivialLogits n := by
  induction K with
  | zero =>
    refine ⟨0, 0, fun i j => ?_⟩
    show Real.log (Real.exp (Ω i j)) - Ω i j = 0 + 0
    rw [Real.log_exp, sub_self, add_zero]
  | succ K ih =>
    obtain ⟨μ, μ', h⟩ := ih
    refine ⟨fun i => μ i - Real.log (∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l),
      fun j => μ' j - Real.log (∑ k, sinkhornIter K Ω k j), fun i j => ?_⟩
    have h1 : Real.log (sinkhornIter K Ω i j) - Ω i j = μ i + μ' j := h i j
    show Real.log (sinkhornIter (K + 1) Ω i j) - Ω i j = _
    rw [log_sinkhornIter_succ_cvg]
    linarith

/-- After the first step the entries are at most one. -/
private theorem sinkhornIter_le_one_cvg {K : ℕ} (hK : 1 ≤ K) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : sinkhornIter K Ω i j ≤ 1 := by
  rw [← sum_row_sinkhornIter hK Ω i]
  exact Finset.single_le_sum (f := fun j => sinkhornIter K Ω i j)
    (fun l _ => (sinkhornIter_pos K Ω i l).le) (Finset.mem_univ j)

/-! ### The number that increases -/

/-- The number `∑_ij P_ij log M_ij` for `P = 𝒮(Ω)` and the matrix `M` after `K` steps. -/
private noncomputable def potential_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) : ℝ :=
  ∑ i, ∑ j, sinkhorn Ω i j * Real.log (sinkhornIter K Ω i j)

/-- One step subtracts `∑_j log γ_j + ∑_i log ρ_i` from this number, as the rows and columns of `P`
add up to one. -/
private theorem potential_succ_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) :
    potential_cvg Ω (K + 1) = potential_cvg Ω K
      - ∑ j, Real.log (∑ k, sinkhornIter K Ω k j)
      - ∑ i, Real.log (∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l) := by
  have hP := (isScaling_sinkhorn Ω).mem
  unfold potential_cvg
  simp only [log_sinkhornIter_succ_cvg, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hP, one_mul]
  · simp only [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hP, one_mul]

/-- **From the second step on, the number increases by at least `∑_j (γ_j - 1 - log γ_j)`.** -/
private theorem sum_le_potential_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ j, (∑ k, sinkhornIter K Ω k j - 1 - Real.log (∑ k, sinkhornIter K Ω k j))
      ≤ potential_cvg Ω (K + 1) - potential_cvg Ω K := by
  -- the sums of the columns add up to `n`, as the rows add up to one
  have h1 : ∑ j : Fin n, ∑ k, sinkhornIter K Ω k j = ∑ _j : Fin n, (1 : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_row_sinkhornIter hK Ω i
  -- and so do the sums of the rows after the normalization of the columns
  have h2 : ∑ i, ∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l
      = ∑ _i : Fin n, (1 : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_div, div_self (sum_col_pos_cvg K Ω l).ne']
  -- `log ρ_i ≤ ρ_i - 1`
  have h3 : ∑ i, Real.log (∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l)
      ≤ ∑ i, (∑ l, sinkhornIter K Ω i l / ∑ k, sinkhornIter K Ω k l - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (sum_row_pos_cvg K Ω i)
  rw [Finset.sum_sub_distrib, h2, sub_self] at h3
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, potential_succ_cvg]
  linarith

/-- The terms `γ_j - 1 - log γ_j` are nonnegative. -/
private theorem term_nonneg_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (j : Fin n) :
    0 ≤ ∑ k, sinkhornIter K Ω k j - 1 - Real.log (∑ k, sinkhornIter K Ω k j) :=
  sub_nonneg.2 (Real.log_le_sub_one_of_pos (sum_col_pos_cvg K Ω j))

/-- The number `∑_ij P_ij log M_ij` is monotone in the number of steps, from the first step on. -/
private theorem monotone_potential_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) :
    Monotone fun K => potential_cvg Ω (K + 1) :=
  monotone_nat_of_le_succ fun K => sub_nonneg.1
    ((Finset.sum_nonneg fun j _ => term_nonneg_cvg Ω (K + 1) j).trans
      (sum_le_potential_cvg Ω (Nat.le_add_left 1 K)))

/-- After the first step the terms `P_ij log M_ij` are at most zero. -/
private theorem mul_log_nonpos_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (i j : Fin n) :
    sinkhorn Ω i j * Real.log (sinkhornIter (K + 1) Ω i j) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ((isScaling_sinkhorn Ω).pos i j).le
    (Real.log_nonpos (sinkhornIter_pos _ Ω i j).le
      (sinkhornIter_le_one_cvg (Nat.le_add_left 1 K) Ω i j))

/-- The number is at most every one of its terms. -/
private theorem potential_le_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (i j : Fin n) :
    potential_cvg Ω (K + 1) ≤ sinkhorn Ω i j * Real.log (sinkhornIter (K + 1) Ω i j) := by
  have h1 := Finset.single_le_sum
    (f := fun i => ∑ j, -(sinkhorn Ω i j * Real.log (sinkhornIter (K + 1) Ω i j)))
    (fun i _ => Finset.sum_nonneg fun j _ => neg_nonneg.2 (mul_log_nonpos_cvg Ω K i j))
    (Finset.mem_univ i)
  have h2 := Finset.single_le_sum
    (f := fun j => -(sinkhorn Ω i j * Real.log (sinkhornIter (K + 1) Ω i j)))
    (fun j _ => neg_nonneg.2 (mul_log_nonpos_cvg Ω K i j)) (Finset.mem_univ j)
  have h3 := h2.trans h1
  simp only [Finset.sum_neg_distrib] at h3
  exact neg_le_neg_iff.1 h3

/-! ### The sums of the columns converge to one -/

/-- If `x - 1 - log x` converges to zero, `x` converges to one: by `log √x ≤ √x - 1` the number
`x - 1 - log x` is at least `(√x - 1)²`. -/
private theorem tendsto_one_cvg {x : ℕ → ℝ} (hx : ∀ K, 0 < x K)
    (h : Tendsto (fun K => x K - 1 - Real.log (x K)) atTop (𝓝 0)) : Tendsto x atTop (𝓝 1) := by
  have h1 : Tendsto (fun K => (√(x K) - 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun K => sq_nonneg _) (fun K => ?_) h
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (hx K))
    rw [Real.log_sqrt (hx K).le] at h2
    nlinarith [Real.sq_sqrt (hx K).le]
  have h3 : Tendsto (fun K => |√(x K) - 1|) atTop (𝓝 0) := by
    have h4 := h1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
    exact h4
  have h5 : Tendsto (fun K => √(x K)) atTop (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 h3)
  have h6 := h5.pow 2
  rw [one_pow] at h6
  exact h6.congr fun K => Real.sq_sqrt (hx K).le

/-- The sums of the columns after `K + 1` steps converge to one. -/
private theorem tendsto_sum_col_succ_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    Tendsto (fun K => ∑ i, sinkhornIter (K + 1) Ω i j) atTop (𝓝 1) := by
  refine tendsto_one_cvg (fun K => sum_col_pos_cvg (K + 1) Ω j) ?_
  -- the number `∑_ij P_ij log M_ij` increases and is at most zero, so it converges
  have hb : BddAbove (Set.range fun K => potential_cvg Ω (K + 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K, rfl⟩
    exact Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => mul_log_nonpos_cvg Ω K i j
  have h1 := tendsto_atTop_ciSup (monotone_potential_cvg Ω) hb
  -- so its increments converge to zero, and they bound the term of the column `j`
  have h2 := ((tendsto_add_atTop_iff_nat 1).2 h1).sub h1
  rw [sub_self] at h2
  exact squeeze_zero (fun K => term_nonneg_cvg Ω (K + 1) j)
    (fun K => (Finset.single_le_sum (fun j _ => term_nonneg_cvg Ω (K + 1) j)
      (Finset.mem_univ j)).trans (sum_le_potential_cvg Ω (Nat.le_add_left 1 K))) h2

/-! ### The limit points -/

/-- After the first step every entry stays above a positive number that does not depend on the
number of steps. -/
private theorem exists_lower_cvg (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K, δ ≤ sinkhornIter (K + 1) Ω i j := by
  have hP := (isScaling_sinkhorn Ω).pos i j
  refine ⟨Real.exp (potential_cvg Ω 1 / sinkhorn Ω i j), Real.exp_pos _, fun K => ?_⟩
  rw [← Real.le_log_iff_exp_le (sinkhornIter_pos _ Ω i j), div_le_iff₀' hP]
  exact (monotone_potential_cvg Ω (Nat.zero_le K)).trans (potential_le_cvg Ω K i j)

/-- **Every limit point is `𝒮(Ω)`:** a matrix with positive entries to which the iteration converges
along an ultrafilter is a doubly stochastic rescaling of `e^Ω`. -/
private theorem eq_sinkhorn_of_tendsto_cvg {Ω Q : Matrix (Fin n) (Fin n) ℝ} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hQ : ∀ i j, 0 < Q i j)
    (h : ∀ i j, Tendsto (fun K => sinkhornIter (K + 1) Ω i j) U (𝓝 (Q i j))) :
    Q = sinkhorn Ω := by
  -- the logarithm of `Q` differs from `Ω` by a matrix of the closed space `𝒦`
  have hlog : Q.map Real.log - Ω ∈ trivialLogits n := by
    have hc : IsClosed (trivialLogits n : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      (trivialLogits n).isClosed_of_finiteDimensional
    refine hc.mem_of_tendsto (b := (U : Filter ℕ))
      (f := fun K => (sinkhornIter (K + 1) Ω).map Real.log - Ω) ?_
      (Eventually.of_forall fun K => log_sub_mem_cvg (K + 1) Ω)
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((h i j).log (hQ i j).ne').sub_const (Ω i j)
  obtain ⟨μ, μ', hμ⟩ := hlog
  refine IsScaling.eq_sinkhorn ⟨mem_doublyStochastic_iff_sum.2 ⟨fun i j => (hQ i j).le,
    fun i => ?_, fun j => ?_⟩, fun i => Real.exp (μ i), fun j => Real.exp (μ' j),
    fun i => Real.exp_pos _, fun j => Real.exp_pos _, fun i j => ?_⟩
  · -- the rows add up to one after every step
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => h i j) ?_
    simp only [sum_row_sinkhornIter (Nat.le_add_left 1 _) Ω i]
    exact tendsto_const_nhds
  · -- the sums of the columns converge to one
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => h i j)
      ((tendsto_sum_col_succ_cvg Ω j).mono_left hU)
  · have h1 : Real.log (Q i j) - Ω i j = μ i + μ' j := hμ i j
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_log (hQ i j)]
    congr 1
    linarith

/-! ### The theorems -/

/-- **The theorem of Sinkhorn and Knopp for the matrices `e^Ω`:** the iteration converges to the
doubly stochastic matrix `𝒮(Ω)`. -/
theorem tendsto_sinkhornIter (Ω : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun K => sinkhornIter K Ω) atTop (𝓝 (sinkhorn Ω)) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  choose δ hδ hlow using exists_lower_cvg Ω
  -- the matrices stay in the compact set of the matrices with `δ_ij ≤ M_ij ≤ 1`
  have hS : IsCompact (Set.univ.pi fun i => Set.univ.pi fun j => Set.Icc (δ i j) 1 :
      Set (Fin n → Fin n → ℝ)) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  refine hS.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun K i _ j _ =>
    ⟨hlow i j K, sinkhornIter_le_one_cvg (Nat.le_add_left 1 K) Ω i j⟩) fun Q hQ hcl => ?_
  -- and there every limit point is `𝒮(Ω)`
  obtain ⟨U, hU, hUQ⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  exact eq_sinkhorn_of_tendsto_cvg hU
    (fun i j => (hδ i j).trans_le (hQ i (Set.mem_univ i) j (Set.mem_univ j)).1)
    fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hUQ i) j

/-- Appendix D.2: "`𝟏^⊤ 𝒮_K(Ω)` differs from `𝟏^⊤` […] by the error of the iteration". This error
goes to zero: the sums of the columns of `𝒮_K(Ω)` converge to one. -/
theorem tendsto_sum_col_sinkhornIter (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    Tendsto (fun K => ∑ i, sinkhornIter K Ω i j) atTop (𝓝 1) := by
  exact (tendsto_add_atTop_iff_nat 1).1 (tendsto_sum_col_succ_cvg Ω j)

end HyperLatent
