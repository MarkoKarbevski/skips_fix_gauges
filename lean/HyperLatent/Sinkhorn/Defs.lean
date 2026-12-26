import SkipsLean.Imports
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# The doubly stochastic matrix of a matrix of logits

Paper, Section 4.2: "The map `𝒮` rescales the rows and columns of the entrywise exponential `e^Ω` to
a doubly stochastic matrix `Λ e^Ω Λ'`, with positive diagonal `Λ` and `Λ'`. The iteration
of Sinkhorn and Knopp (1967) converges to it […]." And: "adding `μ 𝟏^⊤ + 𝟏 μ'^⊤` to the logits `Ω`,
for any columns `μ, μ' ∈ ℝ^{n × 1}`, only changes `Λ` and `Λ'`, so `2n - 1` of the `n²` logits are
redundant". Appendix D: "Let `𝒦` be the space of the `n × n` matrices `μ 𝟏^⊤ + 𝟏 μ'^⊤` […]. Its
dimension is `2n - 1`, and it is the kernel of the derivative `D𝒮(Ω)` at every `Ω` (Li et al., 2026,
Section 4). By the implicit function theorem `𝒮` is analytic."

The paper cites these facts; here they are proved, the convergence of the iteration in
`HyperLatent/Sinkhorn/Convergence.lean`.

* `IsScaling Ω P`: `P` is doubly stochastic and `P = Λ e^Ω Λ'` with positive diagonal `Λ`, `Λ'`.
* `existsUnique_isScaling`: there is exactly one such matrix (Sinkhorn's theorem for matrices with
  positive entries).
* `sinkhorn`: the map `𝒮`; `isScaling_sinkhorn`: its defining property.
* `trivialLogits n`: the space `𝒦`.
-/

namespace HyperLatent

open Matrix

variable {n : ℕ}

/-- **`P` is the doubly stochastic rescaling of `e^Ω`:** `P` is doubly stochastic, and
`P_ij = r_i e^{Ω_ij} c_j` with positive numbers `r_i`, `c_j`. -/
structure IsScaling (Ω P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  mem : P ∈ doublyStochastic ℝ (Fin n)
  exists_scale : ∃ r c : Fin n → ℝ, (∀ i, 0 < r i) ∧ (∀ j, 0 < c j)
    ∧ ∀ i j, P i j = r i * Real.exp (Ω i j) * c j

/-! ### Existence: the minimum of the sum of the entries -/

/-- Among the columns `x`, `y` with entries that add up to zero there are two for which the sum of
the entries of `(e^{Ω_ij + x_i + y_j})` is smallest. -/
private theorem exists_min_sink [NeZero n] (Ω : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x y : Fin n → ℝ, ∑ i, x i = 0 ∧ ∑ j, y j = 0 ∧ ∀ x' y' : Fin n → ℝ, ∑ i, x' i = 0 →
      ∑ j, y' j = 0 → ∑ i, ∑ j, Real.exp (Ω i j + x i + y j)
        ≤ ∑ i, ∑ j, Real.exp (Ω i j + x' i + y' j) := by
  set F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p => ∑ i, ∑ j, Real.exp (Ω i j + p.1 i + p.2 j) with hF
  have hFc : Continuous F := by fun_prop
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  -- a bound for the sums `x_i + y_j` at the points with `F ≤ F 0`
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ p, F p ≤ F 0 → ∀ i j, p.1 i + p.2 j ≤ B := by
    refine ⟨∑ i, ∑ j, |Real.log (F 0) - Ω i j|, by positivity, fun p hp i j => ?_⟩
    have h1 : Real.exp (Ω i j + p.1 i + p.2 j) ≤ F p :=
      (Finset.single_le_sum (f := fun j => Real.exp (Ω i j + p.1 i + p.2 j))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, Real.exp (Ω i j + p.1 i + p.2 j))
          (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))
    have h2 : Ω i j + p.1 i + p.2 j ≤ Real.log (F 0) :=
      (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (h1.trans hp))).2 (h1.trans hp)
    have h3 : |Real.log (F 0) - Ω i j| ≤ ∑ i, ∑ j, |Real.log (F 0) - Ω i j| :=
      (Finset.single_le_sum (f := fun j => |Real.log (F 0) - Ω i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |Real.log (F 0) - Ω i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    linarith [le_abs_self (Real.log (F 0) - Ω i j)]
  -- a column with entries at most `B` that add up to zero has entries at least `-nB`
  have hlow : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → (∀ i, x i ≤ B) → ∀ i, -(n * B) ≤ x i := by
    intro x hx hxB i
    have h1 : ∑ k ∈ Finset.univ.erase i, x k ≤ ∑ k ∈ Finset.univ.erase i, B :=
      Finset.sum_le_sum fun k _ => hxB k
    have h2 : ∑ k ∈ Finset.univ.erase i, B ≤ ∑ _k : Fin n, B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hB0
    have h3 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    simp only [Finset.sum_const, nsmul_eq_mul] at h1 h2
    linarith
  -- so the minimum over a compact box is the minimum
  set K : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.Icc (fun _ => -(n * B)) (fun _ => B) ×ˢ Set.Icc (fun _ => -(n * B)) (fun _ => B))
      ∩ ({p | ∑ i, p.1 i = 0} ∩ {p | ∑ j, p.2 j = 0}) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))
  have hnB : -(n * B) ≤ 0 := by nlinarith
  have h0K : (0 : (Fin n → ℝ) × (Fin n → ℝ)) ∈ K := by
    refine ⟨⟨⟨fun _ => hnB, fun _ => hB0⟩, ⟨fun _ => hnB, fun _ => hB0⟩⟩, ?_, ?_⟩ <;> simp
  obtain ⟨p, hpK, hpmin⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ hFc.continuousOn
  refine ⟨p.1, p.2, hpK.2.1, hpK.2.2, fun x' y' hx' hy' => ?_⟩
  by_cases hle : F (x', y') ≤ F 0
  · -- a point with `F ≤ F 0` lies in the box: add up `x_i + y_j ≤ B` over `j` or `i`
    have hb := hB _ hle
    have hxB : ∀ i, x' i ≤ B := fun i => by
      have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hb i j
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hy', add_zero] at h
      exact le_of_mul_le_mul_left h hn
    have hyB : ∀ j, y' j ≤ B := fun j => by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i j
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hx', zero_add] at h
      exact le_of_mul_le_mul_left h hn
    exact hpmin (a := (x', y'))
      ⟨⟨⟨hlow x' hx' hxB, hxB⟩, ⟨hlow y' hy' hyB, hyB⟩⟩, hx', hy'⟩
  · exact (hpmin h0K).trans (not_le.1 hle).le

/-- At the smallest value the derivative vanishes: `∑_ij P_ij (d_i + d'_j) = 0` for all columns `d`,
`d'` with entries that add up to zero. -/
private theorem critical_sink {Ω : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ}
    (hx : ∑ i, x i = 0) (hy : ∑ j, y j = 0)
    (hmin : ∀ x' y' : Fin n → ℝ, ∑ i, x' i = 0 → ∑ j, y' j = 0 →
      ∑ i, ∑ j, Real.exp (Ω i j + x i + y j) ≤ ∑ i, ∑ j, Real.exp (Ω i j + x' i + y' j))
    (d d' : Fin n → ℝ) (hd : ∑ i, d i = 0) (hd' : ∑ j, d' j = 0) :
    ∑ i, ∑ j, Real.exp (Ω i j + x i + y j) * (d i + d' j) = 0 := by
  have hder : HasDerivAt (fun t : ℝ => ∑ i, ∑ j,
      Real.exp (Ω i j + (x i + t * d i) + (y j + t * d' j)))
      (∑ i, ∑ j, Real.exp (Ω i j + x i + y j) * (d i + d' j)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => Ω i j + (x i + t * d i) + (y j + t * d' j))
        (d i + d' j) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (Ω i j + x i + y j) + t * (d i + d' j))
          (1 * (d i + d' j)) 0 := ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
      rw [one_mul] at h2
      exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have h3 := h1.exp
    simpa only [zero_mul, add_zero] using h3
  refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hder
  simp only [zero_mul, add_zero]
  refine hmin (fun i => x i + t * d i) (fun j => y j + t * d' j) ?_ ?_
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hd, mul_zero, add_zero]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy, hd', mul_zero, add_zero]

/-- Every `e^Ω` has a doubly stochastic rescaling. -/
private theorem exists_isScaling_sink (Ω : Matrix (Fin n) (Fin n) ℝ) : ∃ P, IsScaling Ω P := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨1, ⟨Submonoid.one_mem _, 1, 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  have : NeZero n := ⟨hpos.ne'⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hpos
  obtain ⟨x, y, hx, hy, hmin⟩ := exists_min_sink Ω
  have hcrit := critical_sink hx hy hmin
  set P : Fin n → Fin n → ℝ := fun i j => Real.exp (Ω i j + x i + y j) with hP
  -- the sums of the rows are equal, and so are the sums of the columns
  have hrow : ∀ i k, ∑ j, P i j = ∑ j, P k j := fun i k => by
    have h := hcrit (Pi.single i 1 - Pi.single k 1) 0
      (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true, sub_self]) (by simp only [Pi.zero_apply, Finset.sum_const_zero])
    simp only [Pi.sub_apply, Pi.zero_apply, add_zero, ← Finset.sum_mul] at h
    simp only [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact sub_eq_zero.1 h
  have hcol : ∀ j k, ∑ i, P i j = ∑ i, P i k := fun j k => by
    have h := hcrit 0 (Pi.single j 1 - Pi.single k 1)
      (by simp only [Pi.zero_apply, Finset.sum_const_zero])
      (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true, sub_self])
    rw [Finset.sum_comm] at h
    simp only [Pi.sub_apply, Pi.zero_apply, zero_add, ← Finset.sum_mul] at h
    simp only [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact sub_eq_zero.1 h
  -- all these sums are one number `s > 0`, as both kinds add up to the sum of all entries
  set s : ℝ := ∑ j, P 0 j with hs
  have hspos : 0 < s := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hcs : ∀ j, ∑ i, P i j = s := fun j => by
    have h1 : ∑ i, ∑ j, P i j = n * s := by
      rw [Finset.sum_congr rfl fun i _ => hrow i 0, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ i, ∑ j, P i j = n * ∑ i, P i j := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => hcol k j, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_left_cancel₀ hn.ne' (h2.symm.trans h1)
  -- so `P / s` is doubly stochastic
  refine ⟨Matrix.of fun i j => P i j / s, ⟨mem_doublyStochastic_iff_sum.2 ⟨fun i j => ?_,
    fun i => ?_, fun j => ?_⟩, fun i => Real.exp (x i) / s, fun j => Real.exp (y j),
    fun i => div_pos (Real.exp_pos _) hspos, fun j => Real.exp_pos _, fun i j => ?_⟩⟩
  · exact (div_pos (Real.exp_pos _) hspos).le
  · simp only [of_apply, ← Finset.sum_div]
    rw [hrow i 0, div_self hspos.ne']
  · simp only [of_apply, ← Finset.sum_div]
    rw [hcs j, div_self hspos.ne']
  · simp only [of_apply, hP, Real.exp_add]
    ring

/-! ### Uniqueness -/

/-- **Two positive matrices with the same sums of the rows and of the columns are equal** if their
logarithms differ by a matrix of the form `μ_i + μ'_j`. -/
private theorem eq_of_log_sub_sink {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ i j, 0 < P i j)
    (hQ : ∀ i j, 0 < Q i j) (hr : ∀ i, ∑ j, P i j = ∑ j, Q i j)
    (hc : ∀ j, ∑ i, P i j = ∑ i, Q i j) (μ μ' : Fin n → ℝ)
    (h : ∀ i j, Real.log (P i j) - Real.log (Q i j) = μ i + μ' j) : P = Q := by
  -- the sum of the products `(P_ij - Q_ij) (log P_ij - log Q_ij)` is zero
  have h1 : ∑ i, ∑ j, (P i j - Q i j) * (Real.log (P i j) - Real.log (Q i j)) = 0 := by
    simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => (P i j - Q i j) * μ' j)]
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib, hr, hc, sub_self, zero_mul,
      Finset.sum_const_zero, add_zero]
  -- and all of them are nonnegative
  have h2 : ∀ i j, 0 ≤ (P i j - Q i j) * (Real.log (P i j) - Real.log (Q i j)) := fun i j => by
    rcases le_total (P i j) (Q i j) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
        (sub_nonpos.2 (Real.log_le_log (hP i j) hle))
    · exact mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (Real.log_le_log (hQ i j) hle))
  ext i j
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => h2 i j).1 h1
    i (Finset.mem_univ i)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h2 i j).1 h3 j (Finset.mem_univ j)
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact sub_eq_zero.1 h5
  · exact Real.log_injOn_pos (hP i j) (hQ i j) (sub_eq_zero.1 h5)

/-- The entries of a rescaling of `e^Ω` are positive. -/
theorem IsScaling.pos {Ω P : Matrix (Fin n) (Fin n) ℝ} (h : IsScaling Ω P) (i j : Fin n) :
    0 < P i j := by
  obtain ⟨r, c, hr, hc, hrc⟩ := h.exists_scale
  rw [hrc]
  exact mul_pos (mul_pos (hr i) (Real.exp_pos _)) (hc j)

/-- The logarithm of a rescaling of `e^Ω` is `Ω_ij + μ_i + μ'_j`. -/
theorem IsScaling.exists_log {Ω P : Matrix (Fin n) (Fin n) ℝ} (h : IsScaling Ω P) :
    ∃ μ μ' : Fin n → ℝ, ∀ i j, Real.log (P i j) = Ω i j + (μ i + μ' j) := by
  obtain ⟨r, c, hr, hc, hrc⟩ := h.exists_scale
  refine ⟨fun i => Real.log (r i), fun j => Real.log (c j), fun i j => ?_⟩
  rw [hrc, Real.log_mul (mul_pos (hr i) (Real.exp_pos _)).ne' (hc j).ne',
    Real.log_mul (hr i).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **Sinkhorn's theorem for positive matrices:** every `e^Ω` has exactly one doubly stochastic
rescaling. -/
theorem existsUnique_isScaling (Ω : Matrix (Fin n) (Fin n) ℝ) : ∃! P, IsScaling Ω P := by
  obtain ⟨P, hP⟩ := exists_isScaling_sink Ω
  refine ⟨P, hP, fun Q hQ => ?_⟩
  obtain ⟨μ, μ', hμ⟩ := hP.exists_log
  obtain ⟨ρ, ρ', hρ⟩ := hQ.exists_log
  refine eq_of_log_sub_sink hQ.pos hP.pos (fun i => ?_) (fun j => ?_) (ρ - μ) (ρ' - μ')
    fun i j => ?_
  · rw [sum_row_of_mem_doublyStochastic hQ.mem, sum_row_of_mem_doublyStochastic hP.mem]
  · rw [sum_col_of_mem_doublyStochastic hQ.mem, sum_col_of_mem_doublyStochastic hP.mem]
  · rw [hμ, hρ, Pi.sub_apply, Pi.sub_apply]
    ring

/-- **The map `𝒮` of the paper:** the doubly stochastic rescaling of `e^Ω`. -/
noncomputable def sinkhorn (Ω : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (existsUnique_isScaling Ω).choose

/-- The defining property of `𝒮(Ω)`. -/
theorem isScaling_sinkhorn (Ω : Matrix (Fin n) (Fin n) ℝ) : IsScaling Ω (sinkhorn Ω) :=
  (existsUnique_isScaling Ω).choose_spec.1

/-- `𝒮(Ω)` is the only doubly stochastic rescaling of `e^Ω`. -/
theorem IsScaling.eq_sinkhorn {Ω P : Matrix (Fin n) (Fin n) ℝ} (h : IsScaling Ω P) :
    P = sinkhorn Ω :=
  (existsUnique_isScaling Ω).unique h (isScaling_sinkhorn Ω)

/-- **The space `𝒦` of the matrices `μ 𝟏^⊤ + 𝟏 μ'^⊤`,** the redundant directions of the logits. -/
def trivialLogits (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | ∃ μ μ' : Fin n → ℝ, ∀ i j, X i j = μ i + μ' j}
  zero_mem' := ⟨0, 0, fun i j => by simp⟩
  add_mem' := by
    rintro X Y ⟨μ, μ', h⟩ ⟨ρ, ρ', h'⟩
    exact ⟨μ + ρ, μ' + ρ', fun i j => by simp only [Matrix.add_apply, h, h', Pi.add_apply]; ring⟩
  smul_mem' := by
    rintro c X ⟨μ, μ', h⟩
    exact ⟨c • μ, c • μ', fun i j => by
      simp only [Matrix.smul_apply, h, Pi.smul_apply, smul_eq_mul]; ring⟩

end HyperLatent
