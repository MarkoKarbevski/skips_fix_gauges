import SkipsLean.Depth.RaySeparation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Separation on a ray, for Gaussian rates and coefficients that are analytic at infinity

The variant of Lemma D.1 of the dimension paper that attention under pre-RMSNorm needs: the small
terms are `exp(-λ_j t²)`, and the coefficients are real-analytic functions of `1/t` near `1/t = 0`.
-/

namespace Skips

open Filter
open scoped Topology

/-- A sum over `k : Fin n` of `f (r k)`, grouped by the value of `r k`. -/
private lemma sum_comp_eq_sum_card_sq {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    {n : ℕ} (r : Fin n → ι) (f : ι → M) :
    ∑ k, f (r k) = ∑ j, (Finset.univ.filter fun k => r k = j).card • f j := by
  rw [← Finset.sum_fiberwise Finset.univ r (fun k => f (r k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.sum_const]

/-- A product over `k : Fin n` of `f (r k)`, grouped by the value of `r k`. -/
private lemma prod_comp_eq_prod_pow_sq {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {n : ℕ} (r : Fin n → ι) (f : ι → M) :
    ∏ k, f (r k) = ∏ j, f j ^ (Finset.univ.filter fun k => r k = j).card := by
  rw [← Finset.prod_fiberwise Finset.univ r (fun k => f (r k))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]

/-- Expansion of a homogeneous polynomial on `ℝ^ι` in monomials:
`f (ζ, …, ζ) = ∑_r (∏_k ζ_{r k}) f (e_{r 1}, …, e_{r n})`. -/
private lemma cmm_apply_diag_eq_sum_sq {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) F) (ζ : ι → ℝ) :
    f (fun _ => ζ) =
      ∑ r : Fin n → ι, (∏ k, ζ (r k)) • f (fun k => Pi.single (r k) (1 : ℝ)) := by
  have hζ : ζ = ∑ j, ζ j • Pi.single j (1 : ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single ζ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 := f.map_sum (fun (_ : Fin n) (j : ι) => ζ j • Pi.single j (1 : ℝ))
  conv_lhs => rw [hζ]
  rw [h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [f.map_smul_univ (fun k => ζ (r k)) (fun k => Pi.single (r k) (1 : ℝ))]

/-- **The power series by multi-indices.** A function on `ℝ^κ` that is analytic at `0` is, on a
cube `|z_j| ≤ ρ`, the sum of an absolutely convergent series `∑_β z^β b_β` over the multi-indices
`β : κ → ℕ`. -/
private lemma exists_multiindex_series_sq {κ F : Type*} [Fintype κ] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {G : (κ → ℝ) → F} (hG : AnalyticAt ℝ G 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : (κ → ℕ) → F, Summable (fun β => (∏ j, ρ ^ β j) * ‖b β‖) ∧
      ∀ z : κ → ℝ, (∀ j, |z j| ≤ ρ) → HasSum (fun β => (∏ j, z j ^ β j) • b β) (G z) := by
  classical
  obtain ⟨p, R, hr⟩ := hG
  obtain ⟨ρ₀, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  have hρ0' : (0 : ℝ) < ρ₀ := by exact_mod_cast hρ0
  have hc1 : (0 : ℝ) < (Fintype.card κ : ℝ) + 1 := by positivity
  set ρ : ℝ := ρ₀ / ((Fintype.card κ : ℝ) + 1) with hρdef
  have hρ : 0 < ρ := div_pos hρ0' hc1
  have hρle : ρ ≤ ρ₀ :=
    div_le_self hρ0'.le (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)])
  have hcard : (Fintype.card κ : ℝ) * ρ ≤ ρ₀ := by
    rw [hρdef, mul_div_assoc', div_le_iff₀ hc1]
    nlinarith
  clear_value ρ
  -- Words `⟨n, r⟩` in the letters `κ`, their coefficients and their multi-indices.
  let A := Σ n : ℕ, (Fin n → κ)
  let c : A → F := fun a => p a.1 (fun k => Pi.single (a.2 k) (1 : ℝ))
  let cnt : A → κ → ℕ := fun a j => (Finset.univ.filter fun k => a.2 k = j).card
  have hmono : ∀ (z : κ → ℝ) (a : A), ∏ k, z (a.2 k) = ∏ j, z j ^ cnt a j := fun z a =>
    prod_comp_eq_prod_pow_sq a.2 z
  have hcn : ∀ a, ‖c a‖ ≤ ‖p a.1‖ := fun a => by
    refine ((p a.1).le_opNorm _).trans (le_of_eq ?_)
    simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
  -- An absolutely summable majorant.
  have hsum : Summable fun a : A => (∏ j, ρ ^ cnt a j) * ‖c a‖ := by
    have hρp : (ρ₀ : ENNReal) < p.radius := hρR.trans_le hr.r_le
    refine (summable_sigma_of_nonneg fun a => by positivity).2 ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun r => by positivity) (fun n => ?_)
      (p.summable_norm_mul_pow hρp)
    rw [tsum_fintype]
    calc ∑ r : Fin n → κ, (∏ j, ρ ^ cnt ⟨n, r⟩ j) * ‖c ⟨n, r⟩‖
        ≤ ∑ r : Fin n → κ, ρ ^ n * ‖p n‖ := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← hmono (fun _ => ρ) ⟨n, r⟩]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (hcn ⟨n, r⟩) (pow_nonneg hρ.le _)
      _ = ‖p n‖ * ((Fintype.card κ : ℝ) * ρ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            mul_pow]
          push_cast
          ring
      _ ≤ ‖p n‖ * (ρ₀ : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard n)
            (norm_nonneg _)
  -- The series over the words.
  have hwords : ∀ z : κ → ℝ, (∀ j, |z j| ≤ ρ) →
      HasSum (fun a : A => (∏ j, z j ^ cnt a j) • c a) (G z) := by
    intro z hz
    have hball : z ∈ Metric.eball (0 : κ → ℝ) R := by
      have hle : ‖z‖ ≤ ρ₀ :=
        ((pi_norm_le_iff_of_nonneg hρ.le).2 fun j => by rw [Real.norm_eq_abs]; exact hz j).trans
          hρle
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
      refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hρR
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hle
    have hsm : Summable fun a : A => (∏ j, z j ^ cnt a j) • c a := by
      refine hsum.of_norm_bounded fun a => ?_
      rw [norm_smul, norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz j) _
    have h1 := hsm.hasSum.sigma fun n => hasSum_fintype _
    have h2 : HasSum (fun n => p n (fun _ => z)) (G z) := by
      simpa only [zero_add] using hr.hasSum hball
    have h3 : ∀ n, ∑ r : Fin n → κ, (∏ j, z j ^ cnt ⟨n, r⟩ j) • c ⟨n, r⟩ = p n (fun _ => z) := by
      intro n
      rw [cmm_apply_diag_eq_sum_sq]
      exact Finset.sum_congr rfl fun r _ => by rw [← hmono z ⟨n, r⟩]
    simp only [h3] at h1
    rw [← h1.unique h2]
    exact hsm.hasSum
  -- Group the words by their multi-index.
  let e := Equiv.sigmaFiberEquiv cnt
  have hsum' := (e.summable_iff).2 hsum
  have hfibn : ∀ β, Summable fun x : {a : A // cnt a = β} => ‖c x‖ := by
    intro β
    have hpos : (0 : ℝ) < ∏ j, ρ ^ β j := Finset.prod_pos fun j _ => pow_pos hρ _
    have h1 := (hsum.subtype fun a : A => cnt a = β).mul_left (∏ j, ρ ^ β j)⁻¹
    refine h1.congr fun x => ?_
    have hx : cnt x.1 = β := x.2
    simp only [Function.comp_apply]
    rw [hx, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  refine ⟨ρ, hρ, fun β => ∑' x : {a : A // cnt a = β}, c x, ?_, fun z hz => ?_⟩
  · refine Summable.of_nonneg_of_le (fun β => by positivity) (fun β => ?_) hsum'.sigma
    have hx : ∀ x : {a : A // cnt a = β},
        ((fun a : A => (∏ j, ρ ^ cnt a j) * ‖c a‖) ∘ e) ⟨β, x⟩ = (∏ j, ρ ^ β j) * ‖c x‖ := by
      intro x
      show (∏ j, ρ ^ cnt x.1 j) * ‖c x.1‖ = _
      rw [x.2]
    rw [tsum_congr hx, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hfibn β)) (by positivity)
  · refine ((e.hasSum_iff).2 (hwords z hz)).sigma fun β => ?_
    have h1 := ((hfibn β).of_norm.hasSum).const_smul (∏ j, z j ^ β j)
    refine h1.congr_fun ?_
    intro x
    show (∏ j, z j ^ cnt x.1 j) • c x.1 = _
    rw [x.2]

/-- **The leading-term argument for the rates `exp(-λ_j t²)`** and an absolutely convergent series
in the monomials `(1/t)^{β_0} ∏_j exp(-λ_j t²)^{β_j}`: if its sum is `0` for all large `t`, then all
its coefficients are `0`. The nonzero term with the smallest rate `∑_j β_j λ_j` and, among these,
the smallest power of `1/t` would dominate all others. -/
private lemma coeff_eq_zero_of_exp_neg_sq_ray {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (lam : ι → ℝ) (hpos : ∀ j, 0 < lam j)
    (hlam : LinearIndependent ℚ lam) {ρ : ℝ} (hρ : 0 < ρ) (b : (Option ι → ℕ) → F)
    (hsum : Summable (fun β => (∏ j, ρ ^ β j) * ‖b β‖))
    (hzero : ∀ᶠ t : ℝ in atTop, ∑' β : Option ι → ℕ,
      ((1 / t) ^ β none * Real.exp (-((∑ j, β (some j) * lam j) * t ^ 2))) • b β = 0) :
    ∀ β, b β = 0 := by
  classical
  by_contra! hbad
  obtain ⟨β₀, hβ₀⟩ := hbad
  -- The rate of a multi-index; it determines the exponents of the small terms.
  let μ : (ι → ℕ) → ℝ := fun α => ∑ j, α j * lam j
  have hμinj : ∀ α α', μ α = μ α' → α = α' := by
    intro α α' h
    funext j
    have := (Fintype.linearIndependent_iff.1 hlam) (fun j => (α j : ℚ) - α' j) ?_ j
    · exact_mod_cast sub_eq_zero.1 this
    · simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
      exact sub_eq_zero.2 h
  -- Finitely many rates lie below any bound.
  have hfin : ∀ B, {α : ι → ℕ | μ α ≤ B}.Finite := by
    intro B
    refine (Set.Finite.pi' fun j => Set.finite_Iic ⌊B / lam j⌋₊).subset fun α hα j => ?_
    refine Set.mem_Iic.2 (Nat.le_floor ?_)
    rw [le_div_iff₀ (hpos j)]
    exact (Finset.single_le_sum (f := fun j => (α j : ℝ) * lam j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hpos j).le) (Finset.mem_univ j)).trans hα
  -- The smallest rate `μ α₁` with a nonzero coefficient, and the smallest power of `1/t` there.
  let S : Set (ι → ℕ) := {α | ∃ β, b β ≠ 0 ∧ (fun j => β (some j)) = α}
  obtain ⟨α₁, ⟨hα₁S, -⟩, hα₁min⟩ := Set.exists_min_image
    (S ∩ {α | μ α ≤ μ (fun j => β₀ (some j))}) μ ((hfin _).subset Set.inter_subset_right)
    ⟨_, ⟨β₀, hβ₀, rfl⟩, le_refl (μ fun j => β₀ (some j))⟩
  have hmin : ∀ β, b β ≠ 0 → μ α₁ ≤ μ (fun j => β (some j)) := by
    intro β hβ
    by_cases hle : μ (fun j => β (some j)) ≤ μ (fun j => β₀ (some j))
    · exact hα₁min _ ⟨⟨β, hβ, rfl⟩, hle⟩
    · exact (hα₁min _ ⟨⟨β₀, hβ₀, rfl⟩, le_refl (μ fun j => β₀ (some j))⟩).trans (not_le.1 hle).le
  have hex : ∃ m, ∃ β, b β ≠ 0 ∧ (fun j => β (some j)) = α₁ ∧ β none = m := by
    obtain ⟨β, h1, h2⟩ := hα₁S
    exact ⟨_, β, h1, h2, rfl⟩
  obtain ⟨β₁, hβ₁, hβ₁α, hβ₁m⟩ := Nat.find_spec hex
  have hmmin : ∀ β, b β ≠ 0 → (fun j => β (some j)) = α₁ → β₁ none ≤ β none := by
    intro β h1 h2
    rw [hβ₁m]
    exact Nat.find_min' hex ⟨β, h1, h2, rfl⟩
  set m₁ := β₁ none with hm₁
  set μ₁ := μ α₁ with hμ₁
  -- The gap `γ` between `μ₁` and the next larger rate.
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ > 0, ∀ α, μ₁ < μ α → μ₁ + γ ≤ μ α := by
    by_cases hS : ({α | μ α ≤ μ₁ + 1} ∩ {α | μ₁ < μ α}).Nonempty
    · obtain ⟨α₂, ⟨-, h2⟩, h3⟩ := Set.exists_min_image _ μ
        ((hfin (μ₁ + 1)).subset Set.inter_subset_left) hS
      replace h2 : μ₁ < μ α₂ := h2
      refine ⟨min 1 (μ α₂ - μ₁), lt_min one_pos (by linarith), fun α hα => ?_⟩
      by_cases h1 : μ α ≤ μ₁ + 1
      · have := h3 α ⟨h1, hα⟩
        have := min_le_right 1 (μ α₂ - μ₁); linarith
      · have := min_le_left 1 (μ α₂ - μ₁); linarith
    · refine ⟨1, one_pos, fun α hα => ?_⟩
      by_contra h1
      exact hS ⟨α, (not_le.1 h1).le, hα⟩
  -- The factor of `b β` after the division by the leading monomial.
  let K : ℝ → (Option ι → ℕ) → ℝ := fun t β =>
    t ^ m₁ * Real.exp (μ₁ * t ^ 2) *
      ((1 / t) ^ β none * Real.exp (-(μ (fun j => β (some j)) * t ^ 2)))
  have hK0 : ∀ t, 0 ≤ t → ∀ β, 0 ≤ K t β := fun t ht β => by positivity
  -- A time `t₀` from which on all variables are at most `ρ`.
  obtain ⟨t₀, ht₀1, ht₀ρ, ht₀e⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ 1 / t₀ ≤ ρ ∧
      ∀ j, Real.exp (-(lam j * t₀ ^ 2)) ≤ ρ := by
    have h1 : ∀ᶠ t : ℝ in atTop, 1 / t < ρ := by
      have := tendsto_inv_atTop_zero (𝕜 := ℝ)
      simp only [one_div]
      exact (tendsto_order.1 this).2 ρ hρ
    have h2 : ∀ᶠ t : ℝ in atTop, ∀ j, Real.exp (-(lam j * t ^ 2)) < ρ := by
      refine eventually_all.2 fun j => ?_
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop (hpos j))
      exact (tendsto_order.1 this).2 ρ hρ
    obtain ⟨t, h1, h2, h3⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
    exact ⟨t, h3, h1.le, fun j => (h2 j).le⟩
  have hvar : ∀ β : Option ι → ℕ, ∀ t, t₀ ≤ t → (1 / t) ^ β none *
      Real.exp (-(μ (fun j => β (some j)) * t₀ ^ 2)) ≤ ∏ j, ρ ^ β j := by
    intro β t ht
    have ht0 : 0 < t := ht₀1.trans_le ht
    rw [Fintype.prod_option]
    have h1 : Real.exp (-(μ (fun j => β (some j)) * t₀ ^ 2))
        = ∏ j, Real.exp (-(lam j * t₀ ^ 2)) ^ β (some j) := by
      simp only [μ, ← Real.exp_nat_mul]
      rw [← Real.exp_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity)
      ((one_div_le_one_div_of_le ht₀1 ht).trans ht₀ρ) _) ?_ (by positivity) (by positivity)
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ =>
      pow_le_pow_left₀ (Real.exp_pos _).le (ht₀e j) _
  -- `θ(t) = t^{m₁} e^{-γ (t² - t₀²)}` tends to `0`.
  let ϑ : ℝ → ℝ := fun t => t ^ m₁ * Real.exp (-(γ * (t ^ 2 - t₀ ^ 2)))
  have hϑ : Tendsto ϑ atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ ((m₁ : ℕ) : ℝ) * Real.exp (-γ * t) *
        Real.exp (γ * t₀ ^ 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m₁ : ℕ) : ℝ) γ hγ).mul_const
          (Real.exp (γ * t₀ ^ 2))
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop 1] with t ht
      rw [Real.rpow_natCast, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (by linarith) _)
      nlinarith [mul_nonneg hγ.le (mul_nonneg (by linarith : (0 : ℝ) ≤ t)
        (by linarith : (0 : ℝ) ≤ t - 1))]
  -- The terms with a larger rate.
  have hbig : ∀ β, μ₁ < μ (fun j => β (some j)) → ∀ t, t₀ ≤ t →
      K t β ≤ ϑ t * (Real.exp (μ₁ * t₀ ^ 2) * ∏ j, ρ ^ β j) := by
    intro β hβ t ht
    have ht0 : 0 < t := ht₀1.trans_le ht
    have hg := hgap _ hβ
    have hsq : t₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht₀1.le ht 2
    set ν := μ (fun j => β (some j)) with hν
    calc K t β = t ^ m₁ * (1 / t) ^ β none * Real.exp (μ₁ * t ^ 2 + -(ν * t ^ 2)) := by
          simp only [K, Real.exp_add, ← hν]; ring
      _ ≤ t ^ m₁ * (1 / t) ^ β none *
          Real.exp (-(γ * (t ^ 2 - t₀ ^ 2)) + (μ₁ * t₀ ^ 2 + -(ν * t₀ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [mul_nonneg (by linarith : 0 ≤ ν - μ₁ - γ) (by linarith : 0 ≤ t ^ 2 - t₀ ^ 2)]
      _ = ϑ t * (Real.exp (μ₁ * t₀ ^ 2) * ((1 / t) ^ β none * Real.exp (-(ν * t₀ ^ 2)))) := by
          simp only [ϑ, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hvar β t ht)
            (Real.exp_pos _).le) (mul_nonneg (pow_nonneg ht0.le _) (Real.exp_pos _).le)
  -- The terms with the rate `μ₁`.
  have hsame : ∀ β, b β ≠ 0 → (fun j => β (some j)) = α₁ → ∀ t, 0 < t →
      K t β = (1 / t) ^ (β none - m₁) := by
    intro β h1 h2 t ht
    have h3 := hmmin β h1 h2
    have h4 : Real.exp (μ₁ * t ^ 2) * Real.exp (-(μ₁ * t ^ 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : t ^ m₁ * (1 / t) ^ m₁ = 1 := by
      rw [← mul_pow, mul_one_div_cancel ht.ne', one_pow]
    simp only [K, h2, ← hμ₁]
    conv_lhs => rw [← Nat.sub_add_cancel h3, pow_add]
    linear_combination (1 / t) ^ (β none - m₁) * h4 * (t ^ m₁ * (1 / t) ^ m₁)
      + (1 / t) ^ (β none - m₁) * h5
  -- The limits of the terms.
  have hlim : ∀ β, Tendsto (fun t => K t β • b β) atTop (𝓝 (if β = β₁ then b β₁ else 0)) := by
    intro β
    by_cases hb : b β = 0
    · have : β ≠ β₁ := fun h => hβ₁ (h ▸ hb)
      simp only [hb, smul_zero, this, ite_false]
      exact tendsto_const_nhds
    rcases (hmin β hb).lt_or_eq with hlt | heq
    · have hne : β ≠ β₁ := by
        rintro rfl
        rw [hβ₁α] at hlt
        exact lt_irrefl _ hlt
      simp only [hne, ite_false]
      have h1 : Tendsto (fun t => K t β) atTop (𝓝 0) := by
        have h2 := hϑ.mul_const (Real.exp (μ₁ * t₀ ^ 2) * ∏ j, ρ ^ β j)
        rw [zero_mul] at h2
        refine squeeze_zero' ?_ ?_ h2
        · filter_upwards [eventually_ge_atTop 0] with t ht using hK0 t ht β
        · filter_upwards [eventually_ge_atTop t₀] with t ht using hbig β hlt t ht
      simpa only [zero_smul] using h1.smul_const (b β)
    · have hα : (fun j => β (some j)) = α₁ := (hμinj _ _ heq).symm
      have h1 : (fun t => (1 / t) ^ (β none - m₁) • b β) =ᶠ[atTop] fun t => K t β • b β := by
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [hsame β hb hα t ht]
      refine Tendsto.congr' h1 ?_
      by_cases hβ : β = β₁
      · subst hβ
        simp only [hm₁, Nat.sub_self, pow_zero, one_smul, ite_true]
        exact tendsto_const_nhds
      · have hlt : m₁ < β none := by
          refine lt_of_le_of_ne (hmmin β hb hα) fun h => hβ ?_
          funext o
          cases o with
          | none => exact h.symm
          | some j => exact congrFun (hα.trans hβ₁α.symm) j
        simp only [hβ, ite_false]
        have h2 : Tendsto (fun t : ℝ => (1 / t) ^ (β none - m₁)) atTop (𝓝 0) := by
          have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (β none - m₁)
          rw [zero_pow (by omega)] at this
          simpa only [one_div] using this
        simpa only [zero_smul] using h2.smul_const (b β)
  -- Dominated convergence.
  have hP₁ : (0 : ℝ) < ∏ j, ρ ^ β₁ j := Finset.prod_pos fun j _ => pow_pos hρ _
  have hT : Tendsto (fun t => ∑' β, K t β • b β) atTop
      (𝓝 (∑' β, if β = β₁ then b β₁ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (hsum.mul_left (Real.exp (μ₁ * t₀ ^ 2) + ∏ j, (ρ ^ β₁ j)⁻¹)) hlim ?_
    have h1 : ∀ᶠ t in atTop, ϑ t < 1 := (tendsto_order.1 hϑ).2 1 one_pos
    filter_upwards [h1, eventually_ge_atTop t₀] with t ht1 ht β
    have ht0 : 0 < t := ht₀1.trans_le ht
    have hPβ : (0 : ℝ) < ∏ j, ρ ^ β j := Finset.prod_pos fun j _ => pow_pos hρ _
    have hinv : (0 : ℝ) ≤ ∏ j, (ρ ^ β₁ j)⁻¹ := Finset.prod_nonneg fun j _ => by positivity
    rw [norm_smul, Real.norm_of_nonneg (hK0 t ht0.le β), ← mul_assoc]
    by_cases hb : b β = 0
    · rw [hb, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases (hmin β hb).lt_or_eq with hlt | heq
    · refine (hbig β hlt t ht).trans ?_
      have h2 : (0 : ℝ) ≤ Real.exp (μ₁ * t₀ ^ 2) * ∏ j, ρ ^ β j := by positivity
      nlinarith [mul_nonneg hinv hPβ.le, mul_nonneg (sub_nonneg.2 ht1.le) h2]
    · have hα : (fun j => β (some j)) = α₁ := (hμinj _ _ heq).symm
      rw [hsame β hb hα t ht0]
      have h2 : (1 / t) ^ (β none - m₁) ≤ ρ ^ (β none - m₁) :=
        pow_le_pow_left₀ (by positivity) ((one_div_le_one_div_of_le ht₀1 ht).trans ht₀ρ) _
      have h3 : ρ ^ (β none - m₁) = (∏ j, (ρ ^ β₁ j)⁻¹) * ∏ j, ρ ^ β j := by
        rw [Fintype.prod_option, Fintype.prod_option]
        have h4 : ∀ j, β (some j) = β₁ (some j) := fun j => congrFun (hα.trans hβ₁α.symm) j
        have h5 : (∏ j, (ρ ^ β₁ (some j))⁻¹) * ∏ j, ρ ^ β (some j) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [h4 j]
          exact inv_mul_cancel₀ (pow_pos hρ _).ne'
        have h6 : ρ ^ β none = ρ ^ (β none - m₁) * ρ ^ m₁ := by
          rw [← pow_add, Nat.sub_add_cancel (hmmin β hb hα)]
        have h7 : (ρ ^ m₁)⁻¹ * ρ ^ m₁ = 1 := inv_mul_cancel₀ (pow_pos hρ _).ne'
        rw [h6, ← hm₁]
        linear_combination (-(ρ ^ (β none - m₁))) * h5 * ((ρ ^ m₁)⁻¹ * ρ ^ m₁)
          - ρ ^ (β none - m₁) * h7
      rw [h3] at h2
      nlinarith [mul_nonneg (Real.exp_pos (μ₁ * t₀ ^ 2)).le hPβ.le]
  -- The sums are `0`, so the leading coefficient is `0`.
  rw [tsum_ite_eq] at hT
  have h0 : (fun t => ∑' β, K t β • b β) =ᶠ[atTop] fun _ => (0 : F) := by
    filter_upwards [hzero] with t ht
    simp only [K, mul_smul (t ^ m₁ * Real.exp (μ₁ * t ^ 2))]
    rw [tsum_const_smul'', ht, smul_zero]
  exact hβ₁ (tendsto_nhds_unique hT (tendsto_const_nhds.congr' h0.symm))

/-- **Separation on a ray, Gaussian rates.** Let the rates `λ_j > 0` be linearly independent over
`ℚ`, and let `G` be real-analytic near `(0, 0)` in the variables `(s, ζ)`. If
`G(1/t, exp(-λ_1 t²), …, exp(-λ_q t²)) = 0` for all large `t`, then `G` vanishes near `(0, 0)`. (In
the expansion `G(s, ζ) = ∑_α g_α(s) ζ^α` the monomial `ζ^α` decays like
`exp(-(∑_j α_j λ_j) t²)`; these rates are pairwise different, finitely many lie below any bound, and
a function of `1/t` that is analytic at `0` and decays faster than every power vanishes.) -/
theorem eventually_eq_zero_of_exp_neg_sq_ray {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (lam : ι → ℝ) (hpos : ∀ j, 0 < lam j) (hlam : LinearIndependent ℚ lam)
    (G : ℝ × (ι → ℝ) → F) (hG : AnalyticAt ℝ G 0)
    (h : ∀ᶠ t : ℝ in atTop, G (1 / t, fun j => Real.exp (-(lam j * t ^ 2))) = 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × (ι → ℝ)), G p = 0 := by
  classical
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  -- `G` as a function of one vector of variables, `s` at `none`.
  let e : (Option ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) none).prod
      (ContinuousLinearMap.pi fun j =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) (some j))
  have he : ∀ z, e z = (z none, fun j => z (some j)) := fun z => rfl
  have hGe : AnalyticAt ℝ (fun z => G (e z)) 0 :=
    AnalyticAt.comp_of_eq hG (e.analyticAt 0) (map_zero e)
  obtain ⟨ρ, hρ, b, hsum, hs⟩ := exists_multiindex_series_sq hGe
  -- All coefficients vanish, by the leading-term argument on the ray.
  have hb : ∀ β, b β = 0 := by
    refine coeff_eq_zero_of_exp_neg_sq_ray lam hpos hlam hρ b hsum ?_
    have h1 : ∀ᶠ t : ℝ in atTop, 1 / t < ρ := by
      have := tendsto_inv_atTop_zero (𝕜 := ℝ)
      simp only [one_div]
      exact (tendsto_order.1 this).2 ρ hρ
    have h2 : ∀ᶠ t : ℝ in atTop, ∀ j, Real.exp (-(lam j * t ^ 2)) < ρ := by
      refine eventually_all.2 fun j => ?_
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop (hpos j))
      exact (tendsto_order.1 this).2 ρ hρ
    filter_upwards [h, h1, h2, eventually_gt_atTop 0] with t ht h1 h2 ht0
    let z : Option ι → ℝ := fun o => o.elim (1 / t) fun j => Real.exp (-(lam j * t ^ 2))
    have hz : ∀ o, |z o| ≤ ρ := by
      intro o
      cases o with
      | none => exact (abs_of_pos (by positivity : 0 < 1 / t)).le.trans h1.le
      | some j => exact (abs_of_pos (Real.exp_pos _)).le.trans (h2 j).le
    have h3 := (hs z hz).tsum_eq
    have h4 : G (e z) = 0 := ht
    rw [h4] at h3
    rw [← h3]
    refine tsum_congr fun β => ?_
    congr 1
    rw [Fintype.prod_option]
    show _ = (1 / t) ^ β none * ∏ j, Real.exp (-(lam j * t ^ 2)) ^ β (some j)
    congr 1
    simp only [← Real.exp_nat_mul]
    rw [← Real.exp_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  -- So `G` vanishes near `0`.
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × (ι → ℝ)) hρ] with p hp
  rw [mem_closedBall_zero_iff] at hp
  let z : Option ι → ℝ := fun o => o.elim p.1 p.2
  have hz : ∀ o, |z o| ≤ ρ := by
    intro o
    cases o with
    | none => exact (norm_fst_le p).trans hp
    | some j => exact ((norm_le_pi_norm p.2 j).trans (norm_snd_le p)).trans hp
  have h3 := hs z hz
  simp only [hb, smul_zero] at h3
  exact h3.unique hasSum_zero

end Skips
