import SkipsLean.EqualRows.FreeUnits
import SkipsLean.EqualRows.Separation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The `tanh` units that read the input are determined by the function

Let `K` be a function of the outputs `tanh (a_j · x)` of finitely many units that read the input
`x`. When `x = t u` and `t → ∞`, unit `j` saturates with an error of the order `e^{-2 t |a_j · u|}`.
If the vectors `a_j` are linearly independent over `ℚ`, these rates have no rational relation for
almost all `u`, so the function `x ↦ K (tanh (a_j · x))_j` determines every rate at which `K` moves,
and with the rates the vectors `a_j` up to their order and their signs. After this, an identity
between two such functions holds with free variables in the place of the outputs of the units.

`exists_equiv_of_tanh_comp_eq` is this statement for two functions. It is the step that the global
form for `tanh` layers uses (`Residual/TanhNetworks.lean`, `Residual/GlobalTanhSkipless.lean`).
-/

namespace Skips

open Matrix Filter
open scoped Topology

/-! ### Sums of exponentials -/

/-- **Sums of exponentials determine their coefficients.** If `∑ c_a e^{-μ_a t} = 0` for all large
`t`, and finitely many rates `μ_a` lie below any bound, the coefficients of every rate sum to
zero. -/
private lemma sum_fiber_eq_zero_tun {A : Type*} (μ c : A → ℝ) (t₀ : ℝ)
    (hfin : ∀ B, {a | μ a ≤ B}.Finite)
    (hsum : Summable fun a => |c a| * Real.exp (-(μ a * t₀)))
    (hzero : ∀ t, t₀ ≤ t → HasSum (fun a => c a * Real.exp (-(μ a * t))) 0) (m : ℝ) :
    ∑ a ∈ (hfin m).toFinset with μ a = m, c a = 0 := by
  classical
  let F : ℝ → ℝ := fun m => ∑ a ∈ (hfin m).toFinset with μ a = m, c a
  have hmem : ∀ m a, a ∈ (hfin m).toFinset.filter (fun a => μ a = m) ↔ μ a = m := by
    intro m a
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  by_contra hbad
  -- the smallest rate whose coefficients do not sum to zero
  obtain ⟨m₁, hm₁, hlt⟩ : ∃ m₁, F m₁ ≠ 0 ∧ ∀ m < m₁, F m = 0 := by
    have hex : ∀ m, F m ≠ 0 → ∃ a, μ a = m := fun m h => by
      obtain ⟨a, ha, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact ⟨a, (hmem m a).1 ha⟩
    let W := (hfin m).toFinset.filter fun a => F (μ a) ≠ 0
    have hWm : ∀ a, a ∈ W ↔ μ a ≤ m ∧ F (μ a) ≠ 0 := fun a => by
      simp only [W, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hW : W.Nonempty := by
      obtain ⟨a, ha⟩ := hex m hbad
      exact ⟨a, (hWm a).2 ⟨ha.le, by rw [ha]; exact hbad⟩⟩
    obtain ⟨a₁, h1, h2⟩ := W.exists_min_image μ hW
    refine ⟨μ a₁, ((hWm a₁).1 h1).2, fun m' hm' => ?_⟩
    by_contra h3
    obtain ⟨a, rfl⟩ := hex m' h3
    exact absurd (h2 a ((hWm a).2 ⟨hm'.le.trans ((hWm a₁).1 h1).1, h3⟩)) (not_le.2 hm')
  -- the smaller rates contribute zero
  let L := (hfin m₁).toFinset.filter fun a => μ a < m₁
  have hL : ∀ a, a ∈ L ↔ μ a < m₁ := fun a => by
    simp only [L, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  have hlow : ∀ t, ∑ a ∈ L, c a * Real.exp (-(μ a * t)) = 0 := by
    intro t
    rw [← Finset.sum_fiberwise_of_maps_to (g := μ) (t := L.image μ)
      (fun x hx => Finset.mem_image_of_mem μ hx)]
    refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hm
    have h1 : L.filter (fun x => μ x = μ a)
        = (hfin (μ a)).toFinset.filter (fun x => μ x = μ a) := by
      ext x
      rw [hmem, Finset.mem_filter, hL]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (hL a).1 ha, h⟩⟩
    rw [h1, Finset.sum_congr rfl (fun x hx => by rw [(hmem _ _).1 hx]), ← Finset.sum_mul]
    have h2 := hlt _ ((hL a).1 ha)
    simp only [F] at h2
    rw [h2, zero_mul]
  -- after multiplication by `e^{m₁ t}` the other terms tend to the coefficients of the rate `m₁`
  let f : ℝ → A → ℝ := fun t a =>
    if μ a < m₁ then 0 else c a * Real.exp (-((μ a - m₁) * t))
  have hf : ∀ t, t₀ ≤ t → ∑' a, f t a = 0 := by
    intro t ht
    have h1 : HasSum (fun a => if a ∈ L then c a * Real.exp (-(μ a * t)) else 0) 0 := by
      have h2 : HasSum (fun a => if a ∈ L then c a * Real.exp (-(μ a * t)) else 0)
          (∑ a ∈ L, if a ∈ L then c a * Real.exp (-(μ a * t)) else 0) :=
        hasSum_sum_of_ne_finset_zero fun a ha => by simp only [ha, ite_false]
      rwa [Finset.sum_congr rfl (fun a ha => by rw [ite_eq_left ha]), hlow t] at h2
    have h3 := ((hzero t ht).sub h1).mul_left (Real.exp (m₁ * t))
    rw [sub_zero, mul_zero] at h3
    refine (h3.congr_fun ?_).tsum_eq
    intro a
    by_cases ha : μ a < m₁
    · simp only [f, ha, ite_true, hL, sub_self, mul_zero]
    · simp only [f, ha, ite_false, hL, sub_zero]
      rw [show -((μ a - m₁) * t) = m₁ * t + -(μ a * t) by ring, Real.exp_add]
      ring
  have hlim : Tendsto (fun t => ∑' a, f t a) atTop (𝓝 (∑' a, if μ a = m₁ then c a else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (hsum.mul_left (Real.exp (m₁ * t₀))) (fun a => ?_) ?_
    · rcases lt_trichotomy (μ a) m₁ with ha | ha | ha
      · simp only [f, ha, ite_true, ha.ne, ite_false]
        exact tendsto_const_nhds
      · simp only [f, ha, lt_irrefl, ite_false, sub_self, zero_mul, neg_zero, Real.exp_zero,
          mul_one, ite_true]
        exact tendsto_const_nhds
      · simp only [f, ha.not_gt, ite_false, ha.ne']
        have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (sub_pos.2 ha))).const_mul (c a)
        rw [mul_zero] at h1
        exact h1
    · filter_upwards [eventually_ge_atTop t₀] with t ht a
      by_cases ha : μ a < m₁
      · simp only [f, ha, ite_true, norm_zero]
        positivity
      · simp only [f, ha, ite_false]
        rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
        nlinarith [not_lt.1 ha]
  have h0 : Tendsto (fun t => ∑' a, f t a) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop t₀] with t ht using (hf t ht).symm)
  have h1 := tendsto_nhds_unique hlim h0
  rw [tsum_eq_sum (s := (hfin m₁).toFinset.filter (fun a => μ a = m₁))
    (fun a ha => ite_eq_right (fun h => ha ((hmem m₁ a).2 h)))] at h1
  rw [Finset.sum_congr rfl (fun a ha => ite_eq_left ((hmem m₁ a).1 ha))] at h1
  exact hm₁ h1

/-- The rate `∑_k λ_{r k}` of a word `r` with letters in `ι`. -/
private def rate_tun {ι : Type*} (lam : ι → ℝ) (a : Σ n : ℕ, (Fin n → ι)) : ℝ :=
  ∑ k, lam (a.2 k)

/-- A sum over the letters of a word, grouped by the letter. -/
private lemma sum_word_tun {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (r : Fin n → ι)
    (f : ι → ℝ) :
    ∑ k, f (r k) = ∑ j, ((Finset.univ.filter fun k => r k = j).card : ℝ) * f j := by
  rw [← Finset.sum_fiberwise Finset.univ r (fun k => f (r k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.sum_const,
    nsmul_eq_mul]

/-- If the rates `λ_j` are linearly independent over `ℚ`, only the word with the one letter `j` has
the rate `λ_j`. -/
private lemma word_eq_of_rate_tun {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hlam : LinearIndependent ℚ lam) (j : ι) {a : Σ n : ℕ, (Fin n → ι)}
    (h : rate_tun lam a = lam j) : a = ⟨1, fun _ => j⟩ := by
  classical
  obtain ⟨n, r⟩ := a
  -- the letter `i` occurs `δ_{ij}` times
  have h1 : ∀ i, (Finset.univ.filter fun k => r k = i).card = if i = j then 1 else 0 := by
    intro i
    have h2 := (Fintype.linearIndependent_iff.1 hlam)
      (fun i => ((Finset.univ.filter fun k => r k = i).card : ℚ) - if i = j then 1 else 0) ?_ i
    · have h3 := sub_eq_zero.1 h2
      split_ifs at h3 ⊢ <;> exact_mod_cast h3
    · simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
      rw [← sum_word_tun r lam, show ∑ k, lam (r k) = lam j from h]
      rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right hx, Rat.cast_zero, zero_mul])
        (fun hx => absurd (Finset.mem_univ j) hx), ite_eq_left rfl, Rat.cast_one, one_mul, sub_self]
  have hn : n = 1 := by
    have h2 := sum_word_tun r (fun _ => (1 : ℝ))
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h2
    simpa using h2
  subst hn
  refine congrArg (Sigma.mk 1) (funext fun k => ?_)
  have h2 := h1 (r k)
  by_contra h3
  rw [ite_eq_right h3, Finset.card_eq_zero] at h2
  have h4 : k ∈ Finset.univ.filter fun k' => r k' = r k :=
    Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩
  rw [h2] at h4
  exact absurd h4 (Finset.notMem_empty k)

/-- Finitely many words have a rate below a given bound. -/
private lemma finite_rate_tun {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hpos : ∀ j, 0 < lam j)
    (B : ℝ) : {a | rate_tun lam a ≤ B}.Finite := by
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ j, δ ≤ lam j := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min lam
      exact ⟨lam j₀, hpos j₀, hj₀⟩
  refine ((Finset.range (⌊B / δ⌋₊ + 1)).sigma fun n => (Finset.univ : Finset (Fin n → ι))
    ).finite_toSet.subset fun a ha => ?_
  obtain ⟨n, r⟩ := a
  replace ha : ∑ k, lam (r k) ≤ B := ha
  simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio,
    Finset.coe_univ, Set.mem_univ, and_true]
  have hn : (n : ℝ) * δ ≤ B := by
    have : ∑ k : Fin n, δ ≤ ∑ k, lam (r k) := Finset.sum_le_sum fun k _ => hδle _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this.trans ha
  have : n ≤ ⌊B / δ⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hδ]; exact hn)
  omega

/-- Expansion of a homogeneous polynomial on `ℝ^ι` in monomials:
`f (ζ, …, ζ) = ∑_r f (e_{r 1}, …, e_{r n}) ∏_k ζ_{r k}`. -/
private lemma cmm_diag_tun {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℝ) (ζ : ι → ℝ) :
    f (fun _ => ζ) =
      ∑ r : Fin n → ι, f (fun k => Pi.single (r k) (1 : ℝ)) * ∏ k, ζ (r k) := by
  have hζ : ζ = ∑ j, ζ j • Pi.single j (1 : ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single ζ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 := f.map_sum (fun (_ : Fin n) (j : ι) => ζ j • Pi.single j (1 : ℝ))
  conv_lhs => rw [hζ]
  rw [h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [f.map_smul_univ (fun k => ζ (r k)) (fun k => Pi.single (r k) (1 : ℝ)), smul_eq_mul,
    mul_comm]

/-- **An analytic function of small exponentials is a sum of exponentials.** The rates are those of
the words, and the coefficient of the word with the one letter `j` is the partial derivative
in the direction `j`. -/
private lemma exists_hasSum_words_tun {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ}
    (hpos : ∀ j, 0 < lam j) {G : (ι → ℝ) → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ (c : (Σ n : ℕ, (Fin n → ι)) → ℝ) (t₀ : ℝ),
      (∀ j, c ⟨1, fun _ => j⟩ = fderiv ℝ G 0 (Pi.single j 1)) ∧
      ∀ t, t₀ ≤ t → (Summable fun a => |c a| * Real.exp (-(rate_tun lam a * t))) ∧
        HasSum (fun a => c a * Real.exp (-(rate_tun lam a * t)))
          (G fun j => Real.exp (-(lam j * t))) := by
  obtain ⟨p, R, hr⟩ := hG
  obtain ⟨ρ, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  have hρ0' : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  -- the point `ζ(t) = (e^{-λ_j t})_j`, and the sum of its coordinates
  let ζ : ℝ → ι → ℝ := fun t j => Real.exp (-(lam j * t))
  have hS : Tendsto (fun t => ∑ j, ζ t j) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hpos j))
    simp only [Finset.sum_const_zero] at this
    exact Tendsto.congr (fun t => rfl) this
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((tendsto_order.1 hS).2 ρ hρ0')
  have hζpos : ∀ t j, 0 ≤ ζ t j := fun t j => (Real.exp_pos _).le
  have hζball : ∀ t, t₀ ≤ t → ζ t ∈ Metric.eball (0 : ι → ℝ) R := by
    intro t ht
    have hle : ‖ζ t‖ ≤ ∑ j, ζ t j := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => hζpos t j)).2 fun j => ?_
      rw [Real.norm_of_nonneg (hζpos t j)]
      exact Finset.single_le_sum (fun j _ => hζpos t j) (Finset.mem_univ j)
    have hlt : ‖ζ t‖₊ < ρ := by
      rw [← NNReal.coe_lt_coe, coe_nnNorm]
      exact hle.trans_lt (ht₀ t ht)
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
    exact (ENNReal.coe_lt_coe.2 hlt).trans hρR
  let c : (Σ n : ℕ, (Fin n → ι)) → ℝ := fun a => p a.1 (fun k => Pi.single (a.2 k) (1 : ℝ))
  have hexp : ∀ (a : Σ n : ℕ, (Fin n → ι)) t,
      Real.exp (-(rate_tun lam a * t)) = ∏ k, ζ t (a.2 k) := by
    intro a t
    simp only [rate_tun, ζ]
    rw [← Real.exp_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hsum : ∀ t, t₀ ≤ t → Summable fun a => |c a| * Real.exp (-(rate_tun lam a * t)) := by
    intro t ht
    have hρp : (ρ : ENNReal) < p.radius := hρR.trans_le hr.r_le
    refine (summable_sigma_of_nonneg fun a => by positivity).2 ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun r => by positivity) (fun n => ?_)
      (p.summable_norm_mul_pow hρp)
    rw [tsum_fintype]
    calc ∑ r : Fin n → ι, |c ⟨n, r⟩| * Real.exp (-(rate_tun lam ⟨n, r⟩ * t))
        ≤ ∑ r : Fin n → ι, ‖p n‖ * ∏ k, ζ t (r k) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hexp]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ => hζpos _ _)
          refine ((p n).le_opNorm _).trans (le_of_eq ?_)
          simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
      _ = ‖p n‖ * (∑ j, ζ t j) ^ n := by
          rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) j => ζ t j),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ‖p n‖ * (ρ : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
            hζpos _ _) (ht₀ t ht).le n) (norm_nonneg _)
  refine ⟨c, t₀, fun j => ?_, fun t ht => ⟨hsum t ht, ?_⟩⟩
  · rw [hr.hasFPowerSeriesAt.fderiv_eq]
    rfl
  · have hsm : Summable fun a => c a * Real.exp (-(rate_tun lam a * t)) := by
      refine (hsum t ht).of_norm_bounded fun a => ?_
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 := hsm.hasSum.sigma fun n => hasSum_fintype _
    have h2 : HasSum (fun n => p n (fun _ => ζ t)) (G (ζ t)) := by
      simpa only [zero_add] using hr.hasSum (hζball t ht)
    have h3 : ∀ n, ∑ r : Fin n → ι, c ⟨n, r⟩ * Real.exp (-(rate_tun lam ⟨n, r⟩ * t)) =
        p n (fun _ => ζ t) := by
      intro n
      rw [cmm_diag_tun]
      exact Finset.sum_congr rfl fun r _ => by rw [hexp]
    simp only [h3] at h1
    have h4 := hsm.hasSum
    rwa [h1.unique h2] at h4

/-- **A rate at which the function moves is a sum of the rates of the other side.** If
`G (e^{-λ_j t})_j = G' (e^{-λ'_k t})_k` for all large `t`, the `λ_j` are linearly independent over
`ℚ`, and `∂_j G (0) ≠ 0`, then `λ_j` is a combination of the `λ'_k` with coefficients in `ℕ`. -/
private lemma exists_rate_eq_tun {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {lam : ι → ℝ} {lam' : ι' → ℝ} (hpos : ∀ j, 0 < lam j) (hpos' : ∀ k, 0 < lam' k)
    (hlam : LinearIndependent ℚ lam) {G : (ι → ℝ) → ℝ} {G' : (ι' → ℝ) → ℝ}
    (hG : AnalyticAt ℝ G 0) (hG' : AnalyticAt ℝ G' 0)
    (h : ∀ᶠ t : ℝ in atTop, G (fun j => Real.exp (-(lam j * t)))
      = G' (fun k => Real.exp (-(lam' k * t))))
    (j : ι) (hj : fderiv ℝ G 0 (Pi.single j 1) ≠ 0) :
    ∃ n : ι' → ℕ, lam j = ∑ k, (n k : ℝ) * lam' k := by
  classical
  obtain ⟨c, t₀, hc, hc0⟩ := exists_hasSum_words_tun hpos hG
  obtain ⟨c', t₀', -, hc0'⟩ := exists_hasSum_words_tun hpos' hG'
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 h
  by_contra! hn
  -- the difference of the two sides, as one sum of exponentials
  let μ : (Σ n : ℕ, (Fin n → ι)) ⊕ (Σ n : ℕ, (Fin n → ι')) → ℝ :=
    Sum.elim (rate_tun lam) (rate_tun lam')
  let C : (Σ n : ℕ, (Fin n → ι)) ⊕ (Σ n : ℕ, (Fin n → ι')) → ℝ := Sum.elim c fun a => -c' a
  have hfin : ∀ B, {a | μ a ≤ B}.Finite := fun B => by
    refine (((finite_rate_tun hpos B).image Sum.inl).union
      ((finite_rate_tun hpos' B).image Sum.inr)).subset ?_
    rintro (a | a) ha
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  let T := max t₁ (max t₀ t₀')
  have hT1 : t₁ ≤ T := le_max_left _ _
  have hT2 : t₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT3 : t₀' ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have key := sum_fiber_eq_zero_tun μ C T hfin ?_ ?_ (lam j)
  · -- the rate `λ_j` belongs to one word only
    rw [Finset.sum_eq_single (Sum.inl ⟨1, fun _ => j⟩)] at key
    · exact hj ((hc j).symm.trans key)
    · rintro (a | a) ha hne
      · exact absurd (congrArg Sum.inl
          (word_eq_of_rate_tun hlam j (Finset.mem_filter.1 ha).2)) hne
      · refine absurd ?_ (hn fun k => (Finset.univ.filter fun i => a.2 i = k).card)
        rw [← sum_word_tun a.2 lam']
        exact (Finset.mem_filter.1 ha).2.symm
    · intro h1
      have h2 : μ (Sum.inl ⟨1, fun _ => j⟩) = lam j := by
        show ∑ k : Fin 1, lam j = lam j
        simp
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at h1
      exact absurd ⟨h2.le, h2⟩ h1
  · refine (HasSum.sum (b := ∑' a, |c' a| * Real.exp (-(rate_tun lam' a * T)))
      (hc0 T hT2).1.hasSum ((hc0' T hT3).1.hasSum.congr_fun fun a => ?_)).summable
    show |-c' a| * _ = _
    rw [abs_neg]
    rfl
  · intro t ht
    have h1 := (hc0 t (hT2.trans ht)).2
    have h2 := (hc0' t (hT3.trans ht)).2.neg
    rw [← ht₁ t (hT1.trans ht)] at h2
    rw [← add_neg_cancel (G fun j => Real.exp (-(lam j * t)))]
    refine HasSum.sum h1 (h2.congr_fun fun a => ?_)
    show -c' a * _ = _
    rw [neg_mul]
    rfl

/-- Two families of positive numbers, each made of sums of the numbers of the other one, consist of
the same numbers, if the first family is linearly independent over `ℚ`. -/
private lemma exists_eq_of_sums_tun {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {r : ι → ℝ} {r' : ι' → ℝ} (hpos : ∀ j, 0 < r j) (hpos' : ∀ k, 0 < r' k)
    (hr : LinearIndependent ℚ r) (h : ∀ j, ∃ n : ι' → ℕ, r j = ∑ k, (n k : ℝ) * r' k)
    (h' : ∀ k, ∃ n : ι → ℕ, r' k = ∑ j, (n j : ℝ) * r j) (j : ι) : ∃ k, r' k = r j := by
  choose n hn using h
  choose n' hn' using h'
  -- the products of the coefficients are the coefficients of `r j` in the family `r`
  have h1 : ∀ i, ∑ k, n j k * n' k i = if i = j then 1 else 0 := by
    intro i
    have h2 := (Fintype.linearIndependent_iff.1 hr)
      (fun i => ((∑ k, n j k * n' k i : ℕ) : ℚ) - if i = j then 1 else 0) ?_ i
    · have h3 := sub_eq_zero.1 h2
      split_ifs at h3 ⊢ <;> exact_mod_cast h3
    · simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
      rw [Finset.sum_eq_single (f := fun x => ((if x = j then (1 : ℚ) else 0 : ℚ) : ℝ) * r x) j
        (fun x _ hx => by rw [ite_eq_right hx, Rat.cast_zero, zero_mul])
        (fun hx => absurd (Finset.mem_univ j) hx), ite_eq_left rfl, Rat.cast_one, one_mul,
        sub_eq_zero]
      conv_rhs => rw [hn j, Finset.sum_congr rfl (fun k _ => by rw [hn' k])]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, n j k * n' k j ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1 j, ite_eq_left rfl]; exact one_ne_zero)
  have hk1 : 1 ≤ n j k := Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hk)
  have hk2 : 1 ≤ n' k j := Nat.one_le_iff_ne_zero.2 (right_ne_zero_of_mul hk)
  refine ⟨k, le_antisymm ?_ ?_⟩
  · calc r' k = 1 * r' k := (one_mul _).symm
      _ ≤ (n j k : ℝ) * r' k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) (hpos' k).le
      _ ≤ ∑ k, (n j k : ℝ) * r' k :=
          Finset.single_le_sum (f := fun k => (n j k : ℝ) * r' k)
            (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hpos' k).le) (Finset.mem_univ k)
      _ = r j := (hn j).symm
  · calc r j = 1 * r j := (one_mul _).symm
      _ ≤ (n' k j : ℝ) * r j :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) (hpos j).le
      _ ≤ ∑ j, (n' k j : ℝ) * r j :=
          Finset.single_le_sum (f := fun j => (n' k j : ℝ) * r j)
            (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hpos j).le) (Finset.mem_univ j)
      _ = r' k := (hn' k).symm

/-! ### The outputs of the units near a corner of the cube -/

/-- The map `ζ ↦ s (1 - ζ) / (1 + ζ)`, which sends `0` to the corner `s`. -/
private noncomputable def corner_tun {U : Type*} (s ζ : U → ℝ) : U → ℝ :=
  fun j => s j * ((1 - ζ j) / (1 + ζ j))

/-- The corner itself. -/
private lemma corner_zero_tun {U : Type*} (s : U → ℝ) : corner_tun s 0 = s := by
  funext j
  simp [corner_tun]

/-- The chart is analytic near `0`. -/
private lemma analyticAt_corner_tun {U : Type*} [Fintype U] (s : U → ℝ) :
    AnalyticAt ℝ (corner_tun s) 0 := by
  refine analyticAt_pi_iff.2 fun j => ?_
  have hp : AnalyticAt ℝ (fun ζ : U → ℝ => ζ j) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) j).analyticAt 0
  exact analyticAt_const.fun_mul
    ((analyticAt_const.fun_sub hp).fun_div (analyticAt_const.fun_add hp) (by simp))

/-- The derivative of the chart at `0` in the direction `j`. -/
private lemma fderiv_corner_tun {U : Type*} [Fintype U] [DecidableEq U] (s : U → ℝ) (j : U) :
    fderiv ℝ (corner_tun s) 0 (Pi.single j 1) = (-2 * s j) • Pi.single j (1 : ℝ) := by
  have h1 : ∀ i, HasFDerivAt (fun ζ : U → ℝ => corner_tun s ζ i)
      ((-2 * s i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) i) 0 := by
    intro i
    have h2 : HasDerivAt (fun x : ℝ => s i * ((1 - x) / (1 + x))) (-2 * s i) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_div
        ((hasDerivAt_id (0 : ℝ)).const_add 1) (by simp)).const_mul (s i)
      refine h3.congr_deriv ?_
      simp
      ring
    have h4 : HasFDerivAt (fun ζ : U → ℝ => ζ i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) i) 0 := hasFDerivAt_apply i 0
    have h5 := HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => s i * ((1 - x) / (1 + x)))
      (f := fun ζ : U → ℝ => ζ i) (0 : U → ℝ) h2 h4
    exact h5
  rw [(hasFDerivAt_pi.2 h1).fderiv]
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi]

/-- Every point near a corner is the image of a point near `0`. -/
private lemma eventually_of_corner_tun {U : Type*} [Finite U] {s : U → ℝ}
    (hs : ∀ j, s j = 1 ∨ s j = -1) {p : (U → ℝ) → Prop}
    (h : ∀ᶠ ζ in 𝓝 (0 : U → ℝ), p (corner_tun s ζ)) : ∀ᶠ w in 𝓝 s, p w := by
  have hs0 : ∀ j, s j ≠ 0 := fun j => by rcases hs j with h | h <;> rw [h] <;> norm_num
  have hs2 : ∀ j, s j + s j ≠ 0 := fun j => by rcases hs j with h | h <;> rw [h] <;> norm_num
  let ψ : (U → ℝ) → (U → ℝ) := fun w j => (s j - w j) / (s j + w j)
  have hψ : ContinuousAt ψ s := by
    refine continuousAt_pi.2 fun j => ?_
    exact (continuousAt_const.sub (continuous_apply j).continuousAt).div
      (continuousAt_const.add (continuous_apply j).continuousAt) (hs2 j)
  have hψs : ψ s = 0 := by funext j; simp [ψ]
  have hne : ∀ᶠ w in 𝓝 s, ∀ j, s j + w j ≠ 0 := by
    refine eventually_all.2 fun j => ?_
    exact (continuousAt_const.add (continuous_apply j).continuousAt).eventually_ne (hs2 j)
  have ht := hψ.tendsto
  rw [hψs] at ht
  filter_upwards [ht.eventually h, hne] with w hw1 hw
  have hw2 : corner_tun s (ψ w) = w := by
    funext j
    have h1 : 1 - (s j - w j) / (s j + w j) = 2 * w j / (s j + w j) := by
      field_simp [hw j]; ring
    have h2 : 1 + (s j - w j) / (s j + w j) = 2 * s j / (s j + w j) := by
      field_simp [hw j]; ring
    simp only [corner_tun, ψ]
    rw [h1, h2]
    field_simp [hw j, hs0 j]
  rwa [hw2] at hw1

/-- `tanh x = (1 - e^{-2x}) / (1 + e^{-2x})`. -/
private lemma tanh_eq_tun (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hp1 : 0 < Real.exp x := Real.exp_pos x
  have hp2 : 0 < Real.exp (-x) := Real.exp_pos _
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h1,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.exp (-x)) * h2

/-- **The outputs of the units on a ray.** For numbers `z_j` that are linearly independent over `ℚ`,
`tanh (t z_j) = s_j (1 - ζ_j) / (1 + ζ_j)` with `s_j` the sign of `z_j` and
`ζ_j = e^{-2 |z_j| t}`; the rates `2 |z_j|` are positive and linearly independent over `ℚ`. -/
private lemma exists_corner_tun {U : Type*} [Fintype U] {z : U → ℝ}
    (hz : LinearIndependent ℚ z) :
    ∃ s : U → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧ (∀ j, 0 < 2 * |z j|) ∧
      LinearIndependent ℚ (fun j => 2 * |z j|) ∧
      ∀ t : ℝ, corner_tun s (fun j => Real.exp (-(2 * |z j| * t)))
        = fun j => Real.tanh (t * z j) := by
  have hz0 : ∀ j, z j ≠ 0 := fun j => hz.ne_zero j
  let σ : U → ℚ := fun j => if 0 < z j then 1 else -1
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by simp only [σ]; split_ifs <;> simp
  have habs : ∀ j, |z j| = σ j * z j := fun j => by
    simp only [σ]
    split_ifs with hj
    · simp [abs_of_pos hj]
    · have : z j < 0 := lt_of_le_of_ne (not_lt.1 hj) (hz0 j)
      simp [abs_of_neg this]
  clear_value σ
  have hσ0 : ∀ j, σ j ≠ 0 := fun j => by rcases hσ j with h | h <;> rw [h] <;> norm_num
  refine ⟨fun j => (σ j : ℝ), fun j => ?_, fun j => ?_, ?_, fun t => funext fun j => ?_⟩
  · rcases hσ j with h | h <;> simp only [h] <;> norm_num
  · have := abs_pos.2 (hz0 j)
    linarith
  · have := hz.units_smul (fun j => Units.mk0 (2 * σ j) (mul_ne_zero two_ne_zero (hσ0 j)))
    convert this using 1
    funext j
    simp only [Pi.smul_apply', Units.smul_def, Units.val_mk0, Rat.smul_def, habs]
    push_cast
    ring
  · simp only [corner_tun]
    rw [show 2 * |z j| * t = 2 * (t * |z j|) by ring, ← tanh_eq_tun, habs]
    rcases hσ j with h | h
    · simp [h]
    · simp [h]

/-- A corner is a point of the cube. -/
private lemma corner_mem_tun {U : Type*} {s : U → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1) :
    s ∈ Set.Icc (-1 : U → ℝ) 1 := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases hs j with h | h <;> simp [h]

/-- **One ray, one direction:** the rate `2 |z_j|` of a unit of the first function is a sum of rates
of units of the second function. -/
private lemma exists_nat_tun {U U' E : Type*} [Fintype U] [DecidableEq U] [Fintype U']
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : U → ℝ} {z' : U' → ℝ}
    (hz : LinearIndependent ℚ z) (hz' : LinearIndependent ℚ z')
    {K : (U → ℝ) → E} {K' : (U' → ℝ) → E}
    (hK : AnalyticOnNhd ℝ K (Set.Icc (-1) 1)) (hK' : AnalyticOnNhd ℝ K' (Set.Icc (-1) 1))
    (hd : ∀ s : U → ℝ, (∀ j, s j = 1 ∨ s j = -1) → ∀ j, fderiv ℝ K s (Pi.single j 1) ≠ 0)
    (h : ∀ t : ℝ, K (fun j => Real.tanh (t * z j)) = K' (fun k => Real.tanh (t * z' k)))
    (j : U) : ∃ n : U' → ℕ, 2 * |z j| = ∑ k, (n k : ℝ) * (2 * |z' k|) := by
  obtain ⟨s, hs, hpos, hlam, ht⟩ := exists_corner_tun hz
  obtain ⟨s', hs', hpos', -, ht'⟩ := exists_corner_tun hz'
  -- a functional that sees the partial derivative
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (hd s hs j)
  have hKs : AnalyticAt ℝ K (corner_tun s 0) := by
    rw [corner_zero_tun]; exact hK s (corner_mem_tun hs)
  have hKs' : AnalyticAt ℝ K' (corner_tun s' 0) := by
    rw [corner_zero_tun]; exact hK' s' (corner_mem_tun hs')
  have hG1 : AnalyticAt ℝ (fun ζ => K (corner_tun s ζ)) 0 := hKs.comp (analyticAt_corner_tun s)
  have hG1' : AnalyticAt ℝ (fun ζ => K' (corner_tun s' ζ)) 0 :=
    hKs'.comp (analyticAt_corner_tun s')
  have hG : AnalyticAt ℝ (fun ζ => φ (K (corner_tun s ζ))) 0 := (φ.analyticAt _).comp hG1
  have hG' : AnalyticAt ℝ (fun ζ => φ (K' (corner_tun s' ζ))) 0 := (φ.analyticAt _).comp hG1'
  refine exists_rate_eq_tun hpos hpos' hlam hG hG' (Eventually.of_forall fun t => ?_) j ?_
  · show φ (K (corner_tun s _)) = φ (K' (corner_tun s' _))
    rw [ht t, ht' t, h t]
  · have h1 := (φ.hasFDerivAt (x := K (corner_tun s 0))).comp (0 : U → ℝ)
      (hKs.differentiableAt.hasFDerivAt.comp (0 : U → ℝ)
        (analyticAt_corner_tun s).differentiableAt.hasFDerivAt)
    have h2 : fderiv ℝ (fun ζ => φ (K (corner_tun s ζ))) 0 (Pi.single j 1)
        = φ (fderiv ℝ K (corner_tun s 0) (fderiv ℝ (corner_tun s) 0 (Pi.single j 1))) :=
      DFunLike.congr_fun h1.fderiv _
    rw [h2, fderiv_corner_tun, corner_zero_tun, map_smul, map_smul, smul_eq_mul]
    refine mul_ne_zero ?_ hφ
    rcases hs j with h | h <;> rw [h] <;> norm_num

/-- **One ray:** the numbers `|z'_k|` are the numbers `|z_j|`. -/
private lemma exists_abs_eq_tun {U U' E : Type*} [Fintype U] [DecidableEq U] [Fintype U']
    [DecidableEq U'] [NormedAddCommGroup E] [NormedSpace ℝ E] {z : U → ℝ} {z' : U' → ℝ}
    (hz : LinearIndependent ℚ z) (hz' : LinearIndependent ℚ z')
    {K : (U → ℝ) → E} {K' : (U' → ℝ) → E}
    (hK : AnalyticOnNhd ℝ K (Set.Icc (-1) 1)) (hK' : AnalyticOnNhd ℝ K' (Set.Icc (-1) 1))
    (hd : ∀ s : U → ℝ, (∀ j, s j = 1 ∨ s j = -1) → ∀ j, fderiv ℝ K s (Pi.single j 1) ≠ 0)
    (hd' : ∀ s : U' → ℝ, (∀ k, s k = 1 ∨ s k = -1) → ∀ k, fderiv ℝ K' s (Pi.single k 1) ≠ 0)
    (h : ∀ t : ℝ, K (fun j => Real.tanh (t * z j)) = K' (fun k => Real.tanh (t * z' k)))
    (j : U) : ∃ k, |z' k| = |z j| := by
  obtain ⟨-, -, hpos, hlam, -⟩ := exists_corner_tun hz
  obtain ⟨-, -, hpos', -, -⟩ := exists_corner_tun hz'
  obtain ⟨k, hk⟩ := exists_eq_of_sums_tun hpos hpos' hlam
    (exists_nat_tun hz hz' hK hK' hd h)
    (exists_nat_tun hz' hz hK' hK hd' fun t => (h t).symm) j
  exact ⟨k, by linarith⟩

/-- **Free variables:** a function that is analytic around the cube and vanishes at the points
`(tanh (t z_j))_j` of one ray, with the `z_j` linearly independent over `ℚ`, vanishes on the
cube. -/
private lemma eq_zero_on_cube_tun {U : Type*} [Fintype U] {z : U → ℝ}
    (hz : LinearIndependent ℚ z) {H : (U → ℝ) → ℝ} (hH : AnalyticOnNhd ℝ H (Set.Icc (-1) 1))
    (h : ∀ t : ℝ, H (fun j => Real.tanh (t * z j)) = 0) :
    ∀ τ ∈ Set.Icc (-1 : U → ℝ) 1, H τ = 0 := by
  obtain ⟨s, hs, hpos, hlam, ht⟩ := exists_corner_tun hz
  have hHs : AnalyticAt ℝ H (corner_tun s 0) := by
    rw [corner_zero_tun]; exact hH s (corner_mem_tun hs)
  have hG : AnalyticAt ℝ (fun ζ => H (corner_tun s ζ)) 0 := hHs.comp (analyticAt_corner_tun s)
  have h1 := eventually_eq_zero_of_sum_zpow_mul_exp (fun j => 2 * |z j|) hpos hlam {0}
    (fun _ ζ => H (corner_tun s ζ)) (fun _ _ => hG) (Eventually.of_forall fun t => by
      rw [Finset.sum_singleton, zpow_zero, one_mul, ht t, h t]) 0 (Finset.mem_singleton_self 0)
  have h2 : H =ᶠ[𝓝 s] 0 := eventually_of_corner_tun hs (p := fun w => H w = 0) h1
  exact fun τ hτ => hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_Icc (-1 : U → ℝ) 1).isPreconnected (corner_mem_tun hs) h2 hτ

/-! ### Almost every direction -/

/-- A hyperplane is a null set. -/
private lemma ae_dotProduct_ne_tun {I : Type*} [Fintype I] {w : I → ℝ} (hw : w ≠ 0) :
    ∀ᵐ u : I → ℝ, w ⬝ᵥ u ≠ 0 := by
  classical
  refine MeasureTheory.ae_iff.2 ?_
  simp only [ne_eq, not_not]
  refine volume_zeroSet_of_analytic_pi (f := fun u : I → ℝ => w ⬝ᵥ u) ?_ ?_
  · refine Finset.analyticOnNhd_fun_sum _ fun i _ u _ => analyticAt_const.fun_mul ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).analyticAt u
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    exact ⟨Pi.single i 1, by rw [dotProduct_single, mul_one]; exact hi⟩

/-- If the vectors `a_j` are linearly independent over `ℚ`, then for almost every `u` the numbers
`a_j · u` are linearly independent over `ℚ`. -/
private lemma ae_linearIndependent_tun {I U : Type*} [Fintype I] [Fintype U] {a : U → I → ℝ}
    (ha : LinearIndependent ℚ a) :
    ∀ᵐ u : I → ℝ, LinearIndependent ℚ fun j => a j ⬝ᵥ u := by
  have h1 : ∀ q : U → ℚ, q ≠ 0 → ∀ᵐ u : I → ℝ, (∑ j, q j • a j) ⬝ᵥ u ≠ 0 := fun q hq =>
    ae_dotProduct_ne_tun fun h0 => hq (funext ((Fintype.linearIndependent_iff.1 ha) q h0))
  filter_upwards [MeasureTheory.ae_all_iff.2 fun q : {q : U → ℚ // q ≠ 0} => h1 q q.2] with u hu
  refine Fintype.linearIndependent_iff.2 fun q hq => ?_
  by_contra h2
  refine hu ⟨q, fun h3 => h2 fun j => congrFun h3 j⟩ ?_
  rw [sum_dotProduct, ← hq]
  exact Finset.sum_congr rfl fun j _ => smul_dotProduct _ _ _

/-- Two vectors of a family that is linearly independent over `ℚ` are equal up to the sign only if
they have the same index. -/
private lemma eq_of_smul_eq_tun {I U : Type*} {a : U → I → ℝ} (ha : LinearIndependent ℚ a)
    {i j : U} {c : ℝ} (hc : c = 1 ∨ c = -1) (h : a i = c • a j) : i = j := by
  by_contra hij
  obtain ⟨q, hq⟩ : ∃ q : ℚ, c = q := by
    rcases hc with rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  classical
  have h1 := linearIndependent_iff'.1 ha {i, j} (fun x => if x = i then 1 else -q) ?_ i
    (Finset.mem_insert_self i _)
  · rw [ite_eq_left rfl] at h1
    exact one_ne_zero h1
  · rw [Finset.sum_pair hij, ite_eq_left rfl, ite_eq_right (Ne.symm hij), one_smul, h, hq]
    funext x
    simp [Rat.smul_def]

/-- **The vectors of the units**, one direction: every `a_j` is one of the `a'_k` up to the
sign. -/
private lemma exists_vec_eq_tun {I U U' E : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    [Fintype U'] [DecidableEq U'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : U → I → ℝ} {a' : U' → I → ℝ} (ha : LinearIndependent ℚ a) (ha' : LinearIndependent ℚ a')
    {K : (U → ℝ) → E} {K' : (U' → ℝ) → E}
    (hK : AnalyticOnNhd ℝ K (Set.Icc (-1) 1)) (hK' : AnalyticOnNhd ℝ K' (Set.Icc (-1) 1))
    (hd : ∀ s : U → ℝ, (∀ j, s j = 1 ∨ s j = -1) → ∀ j, fderiv ℝ K s (Pi.single j 1) ≠ 0)
    (hd' : ∀ s : U' → ℝ, (∀ k, s k = 1 ∨ s k = -1) → ∀ k, fderiv ℝ K' s (Pi.single k 1) ≠ 0)
    (h : ∀ x : I → ℝ, K (fun j => Real.tanh (a j ⬝ᵥ x)) = K' (fun k => Real.tanh (a' k ⬝ᵥ x)))
    (j : U) : ∃ (k : U') (c : ℝ), (c = 1 ∨ c = -1) ∧ a' k = c • a j := by
  by_contra! hno
  -- almost every `u` lies outside of the hyperplanes orthogonal to `a'_k - a_j` and `a'_k + a_j`
  have h1 : ∀ᵐ u : I → ℝ, ∀ k, (a' k - a j) ⬝ᵥ u ≠ 0 := MeasureTheory.ae_all_iff.2 fun k =>
    ae_dotProduct_ne_tun fun h0 =>
      hno k 1 (Or.inl rfl) (by rw [one_smul]; exact sub_eq_zero.1 h0)
  have h2 : ∀ᵐ u : I → ℝ, ∀ k, (a' k + a j) ⬝ᵥ u ≠ 0 := MeasureTheory.ae_all_iff.2 fun k =>
    ae_dotProduct_ne_tun fun h0 =>
      hno k (-1) (Or.inr rfl) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0)
  obtain ⟨u, hu1, hu2, hz, hz'⟩ :=
    (h1.and (h2.and ((ae_linearIndependent_tun ha).and (ae_linearIndependent_tun ha')))).exists
  obtain ⟨k, hk⟩ := exists_abs_eq_tun hz hz' hK hK' hd hd' (fun t => by
    have h3 := h (t • u)
    simpa only [dotProduct_smul, smul_eq_mul] using h3) j
  rcases abs_eq_abs.1 hk with h3 | h3
  · exact hu1 k (by rw [sub_dotProduct, h3, sub_self])
  · exact hu2 k (by rw [add_dotProduct, h3, neg_add_cancel])

/-! ### The theorem -/

/-- **The units that read the input, and free variables for their outputs.** Let the vectors `a_j`
be linearly independent over `ℚ`, and the vectors `a'_k` too. Let `K` and `K'` be analytic around
the closed cubes `[-1, 1]^U` and `[-1, 1]^U'`, with nonzero partial derivatives at every corner. If
`K (tanh (a_j · x))_j = K' (tanh (a'_k · x))_k` for all `x`, then there are a bijection `π` of the
units and signs `σ` with `a'_{π j} = σ_j a_j`, and `K τ = K' τ'` for all `τ` in the cube, where
`τ'_{π j} = σ_j τ_j`. -/
theorem exists_equiv_of_tanh_comp_eq {I U U' E : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    [Fintype U'] [DecidableEq U'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : U → I → ℝ} {a' : U' → I → ℝ} (ha : LinearIndependent ℚ a) (ha' : LinearIndependent ℚ a')
    {K : (U → ℝ) → E} {K' : (U' → ℝ) → E}
    (hK : AnalyticOnNhd ℝ K (Set.Icc (-1) 1)) (hK' : AnalyticOnNhd ℝ K' (Set.Icc (-1) 1))
    (hd : ∀ s : U → ℝ, (∀ j, s j = 1 ∨ s j = -1) → ∀ j, fderiv ℝ K s (Pi.single j 1) ≠ 0)
    (hd' : ∀ s : U' → ℝ, (∀ k, s k = 1 ∨ s k = -1) → ∀ k, fderiv ℝ K' s (Pi.single k 1) ≠ 0)
    (h : ∀ x : I → ℝ, K (fun j => Real.tanh (a j ⬝ᵥ x)) = K' (fun k => Real.tanh (a' k ⬝ᵥ x))) :
    ∃ (π : U ≃ U') (σ : U → ℝ), (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ j, a' (π j) = σ j • a j) ∧
      ∀ τ ∈ Set.Icc (-1 : U → ℝ) 1, K τ = K' (fun k => σ (π.symm k) * τ (π.symm k)) := by
  choose f σ hσ hf using exists_vec_eq_tun ha ha' hK hK' hd hd' h
  choose g σ' hσ' hg using exists_vec_eq_tun ha' ha hK' hK hd' hd fun x => (h x).symm
  have hmul : ∀ {c d : ℝ}, (c = 1 ∨ c = -1) → (d = 1 ∨ d = -1) → c * d = 1 ∨ c * d = -1 := by
    rintro c d (rfl | rfl) (rfl | rfl) <;> norm_num
  -- the two maps between the units are inverse to each other
  let π : U ≃ U' :=
    { toFun := f
      invFun := g
      left_inv := fun j => eq_of_smul_eq_tun ha (hmul (hσ' (f j)) (hσ j))
        (by rw [hg, hf, smul_smul])
      right_inv := fun k => eq_of_smul_eq_tun ha' (hmul (hσ (g k)) (hσ' k))
        (by rw [hf, hg, smul_smul]) }
  have hπ : ∀ j, a' (π j) = σ j • a j := hf
  clear_value π
  refine ⟨π, σ, hσ, hπ, fun τ hτ => ?_⟩
  -- one direction `u` with independent numbers `a_j · u`
  obtain ⟨u, hu⟩ := (ae_linearIndependent_tun ha).exists
  let R : (U → ℝ) →L[ℝ] (U' → ℝ) := ContinuousLinearMap.pi fun k =>
    σ (π.symm k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) (π.symm k)
  have hR : ∀ τ, R τ = fun k => σ (π.symm k) * τ (π.symm k) := fun τ => rfl
  have hRm : ∀ τ ∈ Set.Icc (-1 : U → ℝ) 1, R τ ∈ Set.Icc (-1 : U' → ℝ) 1 := by
    intro τ hτ
    rw [hR]
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · have h1 : -1 ≤ τ (π.symm k) := hτ.1 _
      have h2 : τ (π.symm k) ≤ 1 := hτ.2 _
      rcases hσ (π.symm k) with h3 | h3 <;> simp only [h3, Pi.neg_apply, Pi.one_apply] <;>
        linarith
  rw [← hR]
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => ?_
  have h1 := eq_zero_on_cube_tun hu (H := fun τ => φ (K τ) - φ (K' (R τ))) (fun w hw => ?_)
    (fun t => ?_) τ hτ
  · exact sub_eq_zero.1 h1
  · have h2 : AnalyticAt ℝ (fun τ => K' (R τ)) w := (hK' (R w) (hRm w hw)).comp (R.analyticAt w)
    exact ((φ.analyticAt _).comp (hK w hw)).fun_sub ((φ.analyticAt _).comp h2)
  · have h2 := h (t • u)
    simp only [dotProduct_smul, smul_eq_mul] at h2
    have h3 : R (fun j => Real.tanh (t * (a j ⬝ᵥ u)))
        = fun k => Real.tanh (t * (a' k ⬝ᵥ u)) := by
      rw [hR]
      funext k
      have h4 := hπ (π.symm k)
      rw [π.apply_symm_apply] at h4
      rw [h4, smul_dotProduct, smul_eq_mul]
      rcases hσ (π.symm k) with h5 | h5
      · rw [h5, one_mul, one_mul]
      · rw [h5, neg_one_mul, neg_one_mul, mul_neg, Real.tanh_neg]
    show φ (K _) - φ (K' (R _)) = 0
    rw [h3, h2, sub_self]

end Skips
