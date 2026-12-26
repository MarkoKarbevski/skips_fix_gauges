import LinearHybrid.General.Functions
import SkipsLean.Depth.RaySeparation
import SkipsLean.Generic.AnalyticZeroSetOn
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Free numbers (Lemma 6)

Paper, Appendix B.3: "When the weights in the argument of a sigmoid grow, the sigmoid approaches `0`
or `1` exponentially fast, and different arguments give different rates. So an identity that holds for
all inputs holds with independent numbers in the place of the sigmoids."

**Lemma 6** (Free numbers). "Let `𝒳 ⊆ ℝⁿ` be open and connected, and let `ρ_1, …, ρ_m` be positive
analytic functions on `𝒳` such that no combination `∑_j k_j ρ_j` with integers `k_j`, not all zero,
is constant. Let `ς_λ(x) = 𝒮(e^{-λ ρ_1(x)}, …, e^{-λ ρ_m(x)})`, where `𝒮` is analytic near `0` with
an analytic inverse. Let `I` be an open interval that contains `[0, 1]`, and `𝒱` a connected open set
that contains `𝒮(0)`.
(a) Let `F(μ, x, ς)` be analytic on `I × 𝒳 × 𝒱` and not identically zero. For almost all `x ∈ 𝒳` we
have `F(1/λ, x, ς_λ(x)) ≠ 0` for all large `λ`.
(b) Let `𝒯_μ(x, ς)` be linear maps on a space of finite dimension that are analytic in
`(μ, x, ς) ∈ I × 𝒳 × 𝒱`. For all large `λ`, the common kernel of the maps `𝒯_{1/λ}(x, ς_λ(x))` has at
most the dimension of the common kernel of the maps `𝒯_1(x, ς)`, where `x` and `ς` are independent."

* `eventually_eq_zero_of_exp`: the case of one point `x`, the leading-term argument of the proof.
* `Rates`, `LocalChart`: the assumptions on `ρ` and on `𝒮`.
* `freeNumbers`: Lemma 6 (a).
* `finrank_iInf_ker_le_of_freeNumbers`: Lemma 6 (b).
* `eq_zero_of_freeNumbers_ray`, `eq_zero_of_freeNumbers_line`: a form for fixed weights and inputs that
  grow along a line. It is not in the paper. The proofs for the memories use it, where the paper lets
  the weights grow.
-/

namespace LinearHybrid

open Filter Topology MeasureTheory

/-! ### One point -/

/-- A product over the letters of a word, grouped by the letters. -/
private theorem prod_word_eq {L M : Type*} [Fintype L] [DecidableEq L] [CommMonoid M]
    {n : ℕ} (w : Fin n → L) (f : L → M) :
    ∏ k, f (w k) = ∏ l, f l ^ (Finset.univ.filter fun k => w k = l).card := by
  rw [← Finset.prod_fiberwise Finset.univ w (fun k => f (w k))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]

/-- The length of a word is the sum of the numbers of occurrences of its letters. -/
private theorem sum_count_eq {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} (w : Fin n → L) :
    ∑ l, (Finset.univ.filter fun k => w k = l).card = n := by
  rw [← Finset.card_eq_sum_card_fiberwise fun k _ => Finset.mem_univ (w k), Finset.card_univ,
    Fintype.card_fin]

/-- A homogeneous polynomial on `ℝ^L`, as a sum over the words of its degree. -/
private theorem multilinear_diag_eq_sum {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => L → ℝ) ℝ) (η : L → ℝ) :
    f (fun _ => η) = ∑ w : Fin n → L, f (fun k => Pi.single (w k) (1 : ℝ)) * ∏ k, η (w k) := by
  have hη : η = ∑ l, η l • Pi.single l (1 : ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single η]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 := f.map_sum (fun (_ : Fin n) (l : L) => η l • Pi.single l (1 : ℝ))
  conv_lhs => rw [hη]
  rw [h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [f.map_smul_univ (fun k => η (w k)) (fun k => Pi.single (w k) (1 : ℝ)), smul_eq_mul, mul_comm]

/-- **The expansion of an analytic function in monomials:** near `0` it is
`∑_β C_β ∏_l η_l^{β_l}`, with a sum that converges absolutely on a cube. -/
private theorem exists_monomials {L : Type*} [Fintype L] {g : (L → ℝ) → ℝ}
    (hg : AnalyticAt ℝ g 0) : ∃ (C : (L → ℕ) → ℝ) (R : ℝ), 0 < R ∧
      (Summable fun β => |C β| * R ^ ∑ l, β l) ∧
      ∀ η : L → ℝ, (∀ l, |η l| ≤ R) → HasSum (fun β => C β * ∏ l, η l ^ β l) (g η) := by
  classical
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ0' : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  obtain ⟨R, hR, hLR⟩ : ∃ R : ℝ, 0 < R ∧ Fintype.card L * R < ρ := by
    refine ⟨ρ / (Fintype.card L + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  -- words, the numbers of occurrences of their letters, and their coefficients
  let A := Σ n : ℕ, (Fin n → L)
  let count : A → L → ℕ := fun a l => (Finset.univ.filter fun k => a.2 k = l).card
  let c : A → ℝ := fun a => p a.1 fun k => Pi.single (a.2 k) (1 : ℝ)
  have hc : ∀ a : A, |c a| ≤ ‖p a.1‖ := fun a => by
    refine ((p a.1).le_opNorm _).trans (le_of_eq ?_)
    simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
  have hcount : ∀ a : A, ∑ l, count a l = a.1 := fun a => sum_count_eq a.2
  -- the sum over the words converges absolutely on the cube
  have hsumR : Summable fun a : A => |c a| * R ^ a.1 := by
    refine (summable_sigma_of_nonneg fun a => by positivity).2 ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun w => by positivity) (fun n => ?_)
      (p.summable_norm_mul_pow (hρr.trans_le hp.r_le))
    rw [tsum_fintype]
    calc ∑ w : Fin n → L, |c ⟨n, w⟩| * R ^ n ≤ ∑ _w : Fin n → L, ‖p n‖ * R ^ n :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hc ⟨n, w⟩) (by positivity)
      _ = ‖p n‖ * (Fintype.card L * R) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            mul_pow]
          push_cast
          ring
      _ ≤ ‖p n‖ * (ρ : ℝ) ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hLR.le n) (norm_nonneg _)
  -- group the words by the numbers of occurrences of their letters
  let e := Equiv.sigmaFiberEquiv count
  have hfib : ∀ (β : L → ℕ) (x : {a // count a = β}), (x : A).1 = ∑ l, β l := fun β x => by
    rw [← hcount, x.2]
  have hsumR' : Summable fun x : Σ β, {a // count a = β} => |c x.2| * R ^ (x.2 : A).1 :=
    (Equiv.summable_iff e).2 hsumR
  refine ⟨fun β => ∑' x : {a // count a = β}, c x, R, hR, ?_, fun η hη => ?_⟩
  · refine Summable.of_nonneg_of_le (fun β => by positivity) (fun β => ?_) hsumR'.sigma
    have h1 := hsumR'.sigma_factor β
    calc |∑' x : {a // count a = β}, c x| * R ^ ∑ l, β l
        = ‖∑' x : {a // count a = β}, c x * R ^ ∑ l, β l‖ := by
          rw [tsum_mul_right, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑' x : {a // count a = β}, |c x| * R ^ (x : A).1 := by
          have h2 : (fun x : {a // count a = β} => |c x| * R ^ (x : A).1)
              = fun x : {a // count a = β} => ‖c x * R ^ ∑ l, β l‖ := funext fun x => by
            rw [hfib β x, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          rw [h2] at h1 ⊢
          exact norm_tsum_le_tsum_norm h1
  · -- the value at `η` as a sum over words
    have hball : η ∈ Metric.eball (0 : L → ℝ) r := by
      have h1 : ‖η‖₊ < ρ := by
        rw [← NNReal.coe_lt_coe, coe_nnNorm]
        rcases isEmpty_or_nonempty L with hL | hL
        · rwa [Subsingleton.elim η 0, norm_zero]
        · refine ((pi_norm_le_iff_of_nonneg hR.le).2 hη).trans_lt (lt_of_le_of_lt ?_ hLR)
          have h2 : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
          nlinarith
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm]
      exact (ENNReal.coe_lt_coe.2 h1).trans hρr
    have hη' : ∀ a : A, ‖∏ k, η (a.2 k)‖ ≤ R ^ a.1 := fun a => by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => hη (a.2 k)).trans
        (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum : Summable fun a : A => c a * ∏ k, η (a.2 k) :=
      Summable.of_norm_bounded hsumR fun a => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hη' a) (norm_nonneg _)
    have h1 : HasSum (fun a : A => c a * ∏ k, η (a.2 k)) (g η) := by
      have h2 := hsum.hasSum.sigma fun n => hasSum_fintype _
      have h3 : HasSum (fun n => p n fun _ => η) (g η) := by
        simpa only [zero_add] using hp.hasSum hball
      have h4 : ∀ n, ∑ w : Fin n → L, c ⟨n, w⟩ * ∏ k, η (w k) = p n fun _ => η := fun n =>
        (multilinear_diag_eq_sum (p n) η).symm
      simp only [h4] at h2
      rw [h3.unique h2]
      exact hsum.hasSum
    obtain ⟨F, hF⟩ : ∃ F : A → ℝ, F = fun a => c a * ∏ k, η (a.2 k) := ⟨_, rfl⟩
    rw [← hF] at h1
    have h2 : HasSum (F ∘ e) (g η) := (Equiv.hasSum_iff e).2 h1
    have h3 := h2.sigma fun β => (h2.summable.sigma_factor β).hasSum
    refine (congrArg (HasSum · (g η)) (funext fun β => ?_)).mp h3
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    show F (x : A) = _
    rw [hF]
    show c x * ∏ k, η ((x : A).2 k) = _
    rw [prod_word_eq (x : A).2 η]
    exact congrArg (c x * ·) (Finset.prod_congr rfl fun l _ => congrArg (η l ^ ·) (congrFun x.2 l))

/-- **The leading-term argument:** let `G(μ, ζ)` be analytic at `(0, 0)`, and let the positive numbers
`r_j` be linearly independent over the rational numbers. If `G(1/λ, e^{-λ r_1}, …, e^{-λ r_m}) = 0` for
arbitrarily large `λ`, then `G` vanishes near `(0, 0)`. -/
theorem eventually_eq_zero_of_exp {ι : Type*} [Fintype ι] {r : ι → ℝ} (hpos : ∀ j, 0 < r j)
    (hr : LinearIndependent ℚ r) {G : ℝ × (ι → ℝ) → ℝ} (hG : AnalyticAt ℝ G 0)
    (h : ∃ᶠ lam : ℝ in atTop, G (lam⁻¹, fun j => Real.exp (-(lam * r j))) = 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × (ι → ℝ)), G p = 0 := by
  classical
  -- `G` as a function of the coordinates `(μ, ζ)`, numbered by `Option ι`
  let l : (Option ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (ContinuousLinearMap.proj (R := ℝ) none).prod
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (some j))
  have hl : ∀ p : ℝ × (ι → ℝ), l (fun o => o.elim p.1 p.2) = p := fun p => rfl
  obtain ⟨C, R, hR, hC, hsum⟩ := exists_monomials (g := fun η => G (l η))
    (hG.comp_of_eq (l.analyticAt 0) (map_zero l))
  by_cases h0 : ∀ β, C β = 0
  · -- if all coefficients vanish, so does `G`
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × (ι → ℝ)) hR] with p hp
    have hp' : ‖p‖ < R := mem_ball_zero_iff.1 hp
    have h1 := hsum (fun o => o.elim p.1 p.2) (by
      rintro (_ | j)
      · exact (norm_fst_le p).trans hp'.le
      · exact ((norm_le_pi_norm p.2 j).trans (norm_snd_le p)).trans hp'.le)
    simp only [h0, zero_mul] at h1
    exact h1.unique hasSum_zero
  exfalso
  push Not at h0
  obtain ⟨β₀, hβ₀⟩ := h0
  -- the rate `ρ(x) = ∑_j r_j x_j` of the exponents `x` of `ζ`
  let ρ : (ι → ℕ) → ℝ := fun x => ∑ j, r j * x j
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hpos j).le (Nat.cast_nonneg _)
  -- different exponents have different rates
  have hinj : Function.Injective ρ := by
    intro x x' hx
    have h1 := Fintype.linearIndependent_iff.1 hr (fun j => (x j : ℚ) - x' j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]
      rw [sub_eq_zero]
      simpa only [ρ, mul_comm] using hx)
    funext j
    exact_mod_cast sub_eq_zero.1 (h1 j)
  -- finitely many rates lie below any bound
  have hfin : ∀ B, {x | ρ x ≤ B}.Finite := by
    intro B
    refine (Fintype.piFinset fun j => Finset.range (⌊B / r j⌋₊ + 1)).finite_toSet.subset
      fun x hx => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_floor ?_)))
    rw [le_div_iff₀ (hpos j), mul_comm]
    exact (Finset.single_le_sum (f := fun j => r j * (x j : ℝ)) (fun i _ =>
      mul_nonneg (hpos i).le (Nat.cast_nonneg _)) (Finset.mem_univ j)).trans hx
  -- the exponents of `ζ` that occur, and the one with the smallest rate
  let S : Set (ι → ℕ) := {x | ∃ m : ℕ, C (fun o => o.elim m x) ≠ 0}
  have hS : ∀ β, C β ≠ 0 → (fun j => β (some j)) ∈ S := fun β hβ => ⟨β none, by
    have e : (fun o : Option ι => o.elim (β none) fun j => β (some j)) = β :=
      funext fun o => by cases o <;> rfl
    rwa [e]⟩
  obtain ⟨x₁, hx₁, hmin⟩ : ∃ x₁ ∈ S, ∀ x ∈ S, ρ x₁ ≤ ρ x := by
    obtain ⟨x₁, hx₁, hm⟩ := Set.exists_min_image (S ∩ {x | ρ x ≤ ρ fun j => β₀ (some j)}) ρ
      ((hfin _).subset Set.inter_subset_right) ⟨_, hS β₀ hβ₀, le_refl (ρ _)⟩
    refine ⟨x₁, hx₁.1, fun x hx => ?_⟩
    by_cases hx' : ρ x ≤ ρ fun j => β₀ (some j)
    · exact hm x ⟨hx, hx'⟩
    · exact hx₁.2.trans (not_le.1 hx').le
  -- the next rate is larger by at least `δ`
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ x ∈ S, x ≠ x₁ → ρ x₁ + δ ≤ ρ x := by
    have hlt : ∀ x ∈ S, x ≠ x₁ → ρ x₁ < ρ x := fun x hx hne =>
      lt_of_le_of_ne (hmin x hx) fun e => hne (hinj e.symm)
    by_cases hne : (S ∩ {x | x ≠ x₁ ∧ ρ x ≤ ρ x₁ + 1}).Nonempty
    · obtain ⟨x₂, hx₂, hm⟩ := Set.exists_min_image (S ∩ {x | x ≠ x₁ ∧ ρ x ≤ ρ x₁ + 1}) ρ
        ((hfin (ρ x₁ + 1)).subset fun x hx => hx.2.2) hne
      refine ⟨min 1 (ρ x₂ - ρ x₁), lt_min one_pos (sub_pos.2 (hlt x₂ hx₂.1 hx₂.2.1)),
        fun x hx hx' => ?_⟩
      by_cases h1 : ρ x ≤ ρ x₁ + 1
      · have := hm x ⟨hx, hx', h1⟩
        have := min_le_right 1 (ρ x₂ - ρ x₁)
        linarith
      · have := min_le_left 1 (ρ x₂ - ρ x₁)
        linarith
    · refine ⟨1, one_pos, fun x hx hx' => ?_⟩
      by_contra h1
      exact hne ⟨x, hx, hx', (not_le.1 h1).le⟩
  -- the smallest power of `μ` that occurs with it
  let m₁ := Nat.find hx₁
  have hm₁ : C (fun o => o.elim m₁ x₁) ≠ 0 := Nat.find_spec hx₁
  have hm₁' : ∀ m, C (fun o => o.elim m x₁) ≠ 0 → m₁ ≤ m := fun m hm => Nat.find_min' hx₁ hm
  -- a time `t₀` after which the point lies in the cube of convergence
  obtain ⟨t₀, ht₀1, ht₀R, ht₀e⟩ : ∃ t₀ : ℝ, 1 ≤ t₀ ∧ t₀⁻¹ ≤ R ∧
      ∀ j, Real.exp (-(t₀ * r j)) ≤ R := by
    have h1 : ∀ᶠ t : ℝ in atTop, t⁻¹ ≤ R :=
      (tendsto_inv_atTop_zero.eventually (ge_mem_nhds hR))
    have h2 : ∀ j, ∀ᶠ t : ℝ in atTop, Real.exp (-(t * r j)) ≤ R := fun j =>
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (hpos j))).eventually (ge_mem_nhds hR)
    obtain ⟨t, ht⟩ := ((eventually_ge_atTop 1).and (h1.and (eventually_all.2 h2))).exists
    exact ⟨t, ht.1, ht.2.1, ht.2.2⟩
  have ht₀ : 0 < t₀ := one_pos.trans_le ht₀1
  -- the leading exponent `β₁`, and the terms multiplied by `t^{m₁} e^{t ρ(x₁)}`
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : Option ι → ℕ, β₁ = fun o => o.elim m₁ x₁ := ⟨_, rfl⟩
  have hCβ₁ : C β₁ ≠ 0 := hβ₁ ▸ hm₁
  let f : ℝ → (Option ι → ℕ) → ℝ := fun t β => C β *
    (t ^ m₁ * t⁻¹ ^ β none * Real.exp (-(t * (ρ (fun j => β (some j)) - ρ x₁))))
  have hcase : ∀ β, C β ≠ 0 → ((fun j => β (some j)) = x₁ ∧ m₁ ≤ β none)
      ∨ ρ x₁ + δ ≤ ρ fun j => β (some j) := by
    intro β hβ
    by_cases hx : (fun j => β (some j)) = x₁
    · refine Or.inl ⟨hx, hm₁' _ ?_⟩
      have e : (fun o : Option ι => o.elim (β none) x₁) = β := by
        rw [← hx]
        exact funext fun o => by cases o <;> rfl
      rwa [e]
    · exact Or.inr (hgap _ (hS β hβ) hx)
  -- a time after which the factor of the terms with a larger rate is small
  have hdecay : Tendsto (fun t : ℝ => t ^ m₁ * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m₁ : ℝ) δ hδ
    refine h1.congr fun t => ?_
    rw [Real.rpow_natCast, neg_mul]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, ∀ t, t₁ ≤ t → t ^ m₁ * Real.exp (-(δ * (t - t₀))) ≤ 1 := by
    have h1 := hdecay.mul_const (Real.exp (δ * t₀))
    rw [zero_mul] at h1
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds one_pos))
    refine ⟨t₁, fun t ht => (le_of_eq ?_).trans (ht₁ t ht)⟩
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  -- the limit of the sum
  have hlim : Tendsto (fun t => ∑' β, f t β) atTop
      (𝓝 (∑' β, if β = β₁ then C β₁ else 0)) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (R ^ (m₁ + ∑ j, x₁ j))⁻¹ + Real.exp (t₀ * ρ x₁) := ⟨_, rfl⟩
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun β => |C β| * R ^ (∑ o, β o) * M) (hC.mul_right M) (fun β => ?_) ?_
    · by_cases hβ : C β = 0
      · have hne : β ≠ β₁ := fun e => hCβ₁ (e ▸ hβ)
        simp only [f, hβ, zero_mul, hne, ite_false]
        exact tendsto_const_nhds
      rcases hcase β hβ with ⟨hx, hm⟩ | hx
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
        -- the exponent of `ζ` is the leading one: a power of `1/t` is left
        have h1 : ∀ᶠ t : ℝ in atTop, C β * t⁻¹ ^ k = f t β := by
          filter_upwards [eventually_gt_atTop 0] with t ht
          simp only [f]
          rw [hx, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, hk, pow_add,
            ← mul_assoc (t ^ m₁), ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
        refine Tendsto.congr' h1 ?_
        have h2 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow k
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · have e : β = β₁ := by
            rw [hβ₁]
            funext o
            cases o with
            | none => exact hk
            | some j => exact congrFun hx j
          simp only [e, ite_true, pow_zero, mul_one]
          exact tendsto_const_nhds
        · have hne : β ≠ β₁ := fun e => by
            have h3 : β none = m₁ := by rw [e, hβ₁]; rfl
            omega
          rw [ite_eq_right hne]
          rw [zero_pow hk0.ne'] at h2
          simpa only [mul_zero] using h2.const_mul (C β)
      · -- the rate is larger: exponential decay
        have hne : β ≠ β₁ := fun e => by
          have h3 : (fun j => β (some j)) = x₁ := by rw [e, hβ₁]; rfl
          rw [h3] at hx
          linarith
        rw [ite_eq_right hne]
        refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hdecay.const_mul |C β|)
        filter_upwards [eventually_ge_atTop 1] with t ht
        have ht0 : 0 < t := one_pos.trans_le ht
        simp only [f, norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_pow, abs_inv, abs_of_pos ht0]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine mul_le_mul ?_ (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
          (inv_le_one_of_one_le₀ ht))
    · -- the majorant
      filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop t₁] with t ht ht'
      intro β
      have ht0 : 0 < t := ht₀.trans_le ht
      have hinv : t⁻¹ ≤ R := (inv_anti₀ ht₀ ht).trans ht₀R
      have hM1 : (R ^ (m₁ + ∑ j, x₁ j))⁻¹ ≤ M := by
        rw [hM]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      have hM2 : Real.exp (t₀ * ρ x₁) ≤ M := by
        rw [hM]; exact le_add_of_nonneg_left (by positivity)
      by_cases hβ : C β = 0
      · simp only [f, hβ, zero_mul, norm_zero, abs_zero, le_refl]
      simp only [f, norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_pow, abs_inv, abs_of_pos ht0]
      rw [mul_assoc |C β|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [Fintype.sum_option]
      rcases hcase β hβ with ⟨hx, hm⟩ | hx
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
        rw [hx, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, hk, pow_add t⁻¹,
          ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
        calc t⁻¹ ^ k ≤ R ^ k := pow_le_pow_left₀ (by positivity) hinv k
          _ = R ^ (m₁ + k + ∑ j, x₁ j) * (R ^ (m₁ + ∑ j, x₁ j))⁻¹ := by
              rw [show m₁ + k + ∑ j, x₁ j = k + (m₁ + ∑ j, x₁ j) by ring, pow_add R k,
                mul_inv_cancel_right₀ (by positivity)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hM1 (by positivity)
      · have hrate : Real.exp (-(t₀ * ρ fun j => β (some j))) ≤ R ^ ∑ j, β (some j) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          have e : Real.exp (-(t₀ * ρ fun j => β (some j)))
              = ∏ j, Real.exp (-(t₀ * r j)) ^ β (some j) := by
            simp only [← Real.exp_nat_mul, ← Real.exp_sum]
            congr 1
            simp only [ρ, Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [e]
          exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ =>
            pow_le_pow_left₀ (Real.exp_pos _).le (ht₀e j) _
        calc t ^ m₁ * t⁻¹ ^ β none * Real.exp (-(t * (ρ (fun j => β (some j)) - ρ x₁)))
            ≤ t ^ m₁ * R ^ β none * (Real.exp (-(δ * (t - t₀)))
                * (Real.exp (-(t₀ * ρ fun j => β (some j))) * Real.exp (t₀ * ρ x₁))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hinv _) (by positivity)) ?_
                (Real.exp_pos _).le (by positivity)
              rw [← Real.exp_add, ← Real.exp_add]
              refine Real.exp_le_exp.2 ?_
              nlinarith [mul_le_mul_of_nonneg_left (by linarith : δ ≤ ρ (fun j => β (some j)) - ρ x₁)
                (sub_nonneg.2 ht)]
          _ = (t ^ m₁ * Real.exp (-(δ * (t - t₀)))) * (R ^ β none
                * Real.exp (-(t₀ * ρ fun j => β (some j))) * Real.exp (t₀ * ρ x₁)) := by ring
          _ ≤ 1 * (R ^ β none * R ^ (∑ j, β (some j)) * M) := by
              refine mul_le_mul (ht₁ t ht') ?_ (by positivity) one_pos.le
              exact mul_le_mul (mul_le_mul_of_nonneg_left hrate (by positivity)) hM2
                (Real.exp_pos _).le (by positivity)
          _ = _ := by rw [one_mul, pow_add]
  rw [tsum_ite_eq] at hlim
  -- the sum is `t^{m₁} e^{t ρ(x₁)} G(1/t, e^{-t r})`
  have hval : ∀ t, t₀ ≤ t → ∑' β, f t β
      = t ^ m₁ * Real.exp (t * ρ x₁) * G (t⁻¹, fun j => Real.exp (-(t * r j))) := by
    intro t ht
    have ht0 : 0 < t := ht₀.trans_le ht
    have h1 := hsum (fun o => o.elim t⁻¹ fun j => Real.exp (-(t * r j))) (by
      rintro (_ | j)
      · show |t⁻¹| ≤ R
        rw [abs_of_pos (inv_pos.2 ht0)]
        exact (inv_anti₀ ht₀ ht).trans ht₀R
      · show |Real.exp (-(t * r j))| ≤ R
        rw [Real.abs_exp]
        exact (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ht (hpos j).le))).trans
          (ht₀e j))
    have h2 := (h1.mul_left (t ^ m₁ * Real.exp (t * ρ x₁))).tsum_eq
    refine Eq.trans (tsum_congr fun β => ?_) h2
    have e : ∏ j, Real.exp (-(t * r j)) ^ β (some j)
        = Real.exp (-(t * ρ fun j => β (some j))) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_sum]
      congr 1
      simp only [ρ, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, f]
    rw [e, show -(t * (ρ (fun j => β (some j)) - ρ x₁))
      = t * ρ x₁ + -(t * ρ fun j => β (some j)) by ring, Real.exp_add]
    ring
  -- so `G` does not vanish for large `t`
  refine h ?_
  filter_upwards [hlim.eventually_ne hCβ₁, eventually_ge_atTop t₀] with t ht ht' h1
  rw [hval t ht', h1, mul_zero] at ht
  exact ht rfl

/-! ### Lemma 6 -/

variable {ι : Type*} [Fintype ι] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The rates of Lemma 6:** positive analytic functions on `𝒳` such that no combination with
integers, not all zero, is constant on `𝒳`. -/
structure Rates (𝒳 : Set X) (ρ : ι → X → ℝ) : Prop where
  analytic : ∀ j, AnalyticOnNhd ℝ (ρ j) 𝒳
  pos : ∀ j, ∀ x ∈ 𝒳, 0 < ρ j x
  independent : ∀ k : ι → ℤ, (∃ c : ℝ, ∀ x ∈ 𝒳, ∑ j, (k j : ℝ) * ρ j x = c) → k = 0

/-- **The map `𝒮` of Lemma 6:** analytic near `0` with an analytic inverse. -/
structure LocalChart (𝒮 : (ι → ℝ) → Y) : Prop where
  analyticAt : AnalyticAt ℝ 𝒮 0
  exists_inverse : ∃ 𝒮' : Y → ι → ℝ, AnalyticAt ℝ 𝒮' (𝒮 0) ∧ (∀ᶠ ζ in 𝓝 (0 : ι → ℝ), 𝒮' (𝒮 ζ) = ζ) ∧
    ∀ᶠ y in 𝓝 (𝒮 0), 𝒮 (𝒮' y) = y

/-- **The numbers** `ς_λ(x) = 𝒮(e^{-λ ρ_1(x)}, …, e^{-λ ρ_m(x)})`. -/
noncomputable def numbers (𝒮 : (ι → ℝ) → Y) (ρ : ι → X → ℝ) (lam : ℝ) (x : X) : Y :=
  𝒮 fun j => Real.exp (-(lam * ρ j x))

/-- **Lemma 6 (a).** -/
theorem freeNumbers [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {𝒳 : Set X}
    (h𝒳 : IsOpen 𝒳) (h𝒳c : IsPreconnected 𝒳) {ρ : ι → X → ℝ} (hρ : Rates 𝒳 ρ)
    {𝒮 : (ι → ℝ) → Y} (h𝒮 : LocalChart 𝒮) {I : Set ℝ} (hIc : IsPreconnected I)
    (h0 : (0 : ℝ) ∈ I) {𝒱 : Set Y} (h𝒱c : IsPreconnected 𝒱) (h𝒮0 : 𝒮 0 ∈ 𝒱)
    {F : ℝ × X × Y → ℝ} (hF : AnalyticOnNhd ℝ F (I ×ˢ 𝒳 ×ˢ 𝒱)) (hne : ∃ p ∈ I ×ˢ 𝒳 ×ˢ 𝒱, F p ≠ 0)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, x ∈ 𝒳 → ∀ᶠ lam : ℝ in atTop, F (lam⁻¹, x, numbers 𝒮 ρ lam x) ≠ 0 := by
  -- for almost all `x` the rates `ρ_j(x)` are linearly independent over the rational numbers
  have h1 : ∀ᵐ x ∂μ, x ∈ 𝒳 → LinearIndependent ℚ fun j => ρ j x := by
    have hk : ∀ k : ι → ℤ, ∀ᵐ x ∂μ, k ≠ 0 → x ∈ 𝒳 → ∑ j, (k j : ℝ) * ρ j x ≠ 0 := by
      intro k
      by_cases hk : k = 0
      · exact Eventually.of_forall fun x h => absurd hk h
      have h2 := Skips.measure_zeroSet_of_analyticOnNhd_of_isPreconnected μ h𝒳 h𝒳c
        (Finset.analyticOnNhd_fun_sum Finset.univ fun j _ =>
          (analyticOnNhd_const (v := (k j : ℝ))).mul (hρ.analytic j)) (by
          by_contra hall
          push Not at hall
          exact hk (hρ.independent k ⟨0, hall⟩))
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) h2
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
      exact ⟨hx.2.1, hx.2.2⟩
    filter_upwards [ae_all_iff.2 hk] with x hx hx𝒳
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
    intro k hk0
    by_contra hne
    refine hx k (fun h => hne fun j => by rw [h]; rfl) hx𝒳 ?_
    simpa only [zsmul_eq_mul] using hk0
  -- for almost all `x` the function `F(·, x, ·)` is not identically zero
  obtain ⟨⟨μ₀, x₀, ς₀⟩, ⟨hμ₀, hx₀, hς₀⟩, hF₀⟩ := hne
  have h2 : ∀ᵐ x ∂μ, x ∈ 𝒳 → F (μ₀, x, ς₀) ≠ 0 := by
    have h3 := Skips.measure_zeroSet_of_analyticOnNhd_of_isPreconnected μ h𝒳 h𝒳c
      (f := fun x => F (μ₀, x, ς₀)) (fun x hx => (hF (μ₀, x, ς₀) ⟨hμ₀, hx, hς₀⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl) ⟨x₀, hx₀, hF₀⟩
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h3
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
    exact ⟨hx.1, hx.2⟩
  filter_upwards [h1, h2] with x hx1 hx2 hx
  by_contra hev
  -- otherwise `F(μ, x, 𝒮 ζ)` vanishes near `(0, 0)`
  have hG : AnalyticAt ℝ (fun p : ℝ × (ι → ℝ) => F (p.1, x, 𝒮 p.2)) 0 :=
    (hF (0, x, 𝒮 0) ⟨h0, hx, h𝒮0⟩).comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod
      (h𝒮.analyticAt.comp_of_eq analyticAt_snd rfl))) rfl
  have hfreq : ∃ᶠ lam : ℝ in atTop, F (lam⁻¹, x, 𝒮 fun j => Real.exp (-(lam * ρ j x))) = 0 := by
    refine fun h => hev (h.mono fun lam hl => hl)
  have hzero := eventually_eq_zero_of_exp (fun j => hρ.pos j x hx) (hx1 hx) hG hfreq
  -- so `F(·, x, ·)` vanishes near `(0, 𝒮 0)`, and everywhere
  obtain ⟨𝒮', h𝒮'a, h𝒮'l, h𝒮'r⟩ := h𝒮.exists_inverse
  have h𝒮'0 : 𝒮' (𝒮 0) = 0 := h𝒮'l.self_of_nhds
  have hnear : ∀ᶠ p in 𝓝 ((0, 𝒮 0) : ℝ × Y), F (p.1, x, p.2) = 0 := by
    have hc : Tendsto (fun p : ℝ × Y => ((p.1, 𝒮' p.2) : ℝ × (ι → ℝ))) (𝓝 (0, 𝒮 0))
        (𝓝 (0, 0)) := by
      have h3 : ContinuousAt (fun p : ℝ × Y => ((p.1, 𝒮' p.2) : ℝ × (ι → ℝ))) (0, 𝒮 0) :=
        continuousAt_fst.prodMk (h𝒮'a.continuousAt.comp_of_eq continuousAt_snd rfl)
      have h4 := h3.tendsto
      rwa [show ((((0, 𝒮 0) : ℝ × Y).1, 𝒮' ((0, 𝒮 0) : ℝ × Y).2) : ℝ × (ι → ℝ)) = (0, 0) from
        Prod.ext rfl h𝒮'0] at h4
    filter_upwards [hc.eventually hzero, continuousAt_snd.eventually h𝒮'r] with p hp hp'
    have h3 : F (p.1, x, 𝒮 (𝒮' p.2)) = 0 := hp
    rwa [show 𝒮 (𝒮' p.2) = p.2 from hp'] at h3
  have han : AnalyticOnNhd ℝ (fun p : ℝ × Y => F (p.1, x, p.2)) (I ×ˢ 𝒱) := fun p hp =>
    (hF (p.1, x, p.2) ⟨hp.1, hx, hp.2⟩).comp_of_eq
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  exact hx2 hx (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hIc.prod h𝒱c)
    (Set.mk_mem_prod h0 h𝒮0) hnear (Set.mk_mem_prod hμ₀ hς₀))

/-- In a finite-dimensional space, finitely many submodules of a family have the same intersection as
the whole family. -/
private theorem exists_finset_iInf_eq {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : κ → Submodule ℝ V) : ∃ s : Finset κ, ⨅ i ∈ s, N i = ⨅ i, N i := by
  classical
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := WellFounded.has_min
    (wellFounded_lt (α := Submodule ℝ V)) (Set.range fun s : Finset κ => ⨅ i ∈ s, N i) ⟨_, ∅, rfl⟩
  refine ⟨s, le_antisymm (le_iInf fun i => ?_) (le_iInf₂ fun i _ => iInf_le N i)⟩
  have h1 : (⨅ j ∈ insert i s, N j) ≤ ⨅ j ∈ s, N j :=
    le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_insert_of_mem hj)
  have h2 : (⨅ j ∈ insert i s, N j) = ⨅ j ∈ s, N j := by
    by_contra hne
    exact hs _ ⟨insert i s, rfl⟩ (lt_of_le_of_ne h1 hne)
  exact h2.ge.trans (iInf₂_le i (Finset.mem_insert_self i s))

/-- A subspace that meets a complement of `K` only in `0` has at most the dimension of `K`. -/
private theorem finrank_le_of_disjoint_compl {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {K C N : Submodule ℝ V} (hC : IsCompl K C) (hN : N ⊓ C = ⊥) :
    Module.finrank ℝ N ≤ Module.finrank ℝ K := by
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq N C
  have h3 := Submodule.finrank_le (N ⊔ C)
  rw [hN, finrank_bot] at h2
  omega

/-- The rates of `m` points together satisfy the assumption of Lemma 6 as well. -/
private theorem Rates.pi {𝒳 : Set X} {ρ : ι → X → ℝ} (hρ : Rates 𝒳 ρ) {x₁ : X} (hx₁ : x₁ ∈ 𝒳)
    (m : ℕ) : Rates (Set.univ.pi fun _ : Fin m => 𝒳)
      fun (k : Fin m × ι) (x : Fin m → X) => ρ k.2 (x k.1) where
  analytic k x hx := (hρ.analytic k.2 (x k.1) (hx k.1 trivial)).comp_of_eq
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X) k.1).analyticAt x) rfl
  pos k x hx := hρ.pos k.2 (x k.1) (hx k.1 trivial)
  independent := by
    classical
    rintro k ⟨c, hc⟩
    -- all points but one are fixed
    have key : ∀ i, (fun j => k (i, j)) = 0 := by
      intro i
      refine hρ.independent _ ⟨c - ∑ i' ∈ Finset.univ.erase i, ∑ j, (k (i', j) : ℝ) * ρ j x₁,
        fun x hx => ?_⟩
      have h1 := hc (Function.update (fun _ => x₁) i x) fun i' _ => by
        rcases eq_or_ne i' i with rfl | hi
        · rwa [Function.update_self]
        · rwa [Function.update_of_ne hi]
      rw [Fintype.sum_prod_type, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h1
      simp only [Function.update_self] at h1
      rw [Finset.sum_congr rfl fun i' hi' => Finset.sum_congr rfl fun j _ => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]] at h1
      linarith
    exact funext fun x => congrFun (key x.1) x.2

/-- The maps `𝒮` of `m` points together. -/
private theorem LocalChart.pi {𝒮 : (ι → ℝ) → Y} (h𝒮 : LocalChart 𝒮) (m : ℕ) :
    LocalChart fun (ζ : Fin m × ι → ℝ) (i : Fin m) => 𝒮 fun j => ζ (i, j) := by
  -- the coordinates of one point
  have hl : ∀ i, Continuous fun (ζ : Fin m × ι → ℝ) (j : ι) => ζ (i, j) := fun i =>
    continuous_pi fun j => continuous_apply (i, j)
  have hla : ∀ i, AnalyticAt ℝ (fun (ζ : Fin m × ι → ℝ) (j : ι) => ζ (i, j)) 0 := fun i =>
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m × ι => ℝ) (i, j)).analyticAt 0
  refine ⟨analyticAt_pi_iff.2 fun i => h𝒮.analyticAt.comp_of_eq (hla i) rfl, ?_⟩
  obtain ⟨𝒮', ha, hleft, hright⟩ := h𝒮.exists_inverse
  refine ⟨fun y k => 𝒮' (y k.1) k.2, ?_, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun k => ?_
    have h1 : AnalyticAt ℝ (fun y : Fin m → Y => 𝒮' (y k.1)) (fun _ => 𝒮 fun _ => 0) :=
      ha.comp_of_eq ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y) k.1).analyticAt _)
        rfl
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k.2).analyticAt _).comp h1
  · have h1 : ∀ i, ∀ᶠ ζ in 𝓝 (0 : Fin m × ι → ℝ),
        𝒮' (𝒮 fun j => ζ (i, j)) = fun j => ζ (i, j) := fun i =>
      ((hl i).tendsto 0).eventually hleft
    filter_upwards [eventually_all.2 h1] with ζ hζ
    exact funext fun k => congrFun (hζ k.1) k.2
  · have h1 : ∀ i, ∀ᶠ y in 𝓝 (fun _ : Fin m => 𝒮 fun _ => 0), 𝒮 (𝒮' (y i)) = y i := fun i =>
      ((continuous_apply i).tendsto (fun _ : Fin m => 𝒮 fun _ => 0)).eventually hright
    filter_upwards [eventually_all.2 h1] with y hy
    exact funext fun i => hy i

/-- **Lemma 6 (b).** -/
theorem finrank_iInf_ker_le_of_freeNumbers [FiniteDimensional ℝ X] {𝒳 : Set X} (h𝒳 : IsOpen 𝒳)
    (h𝒳c : IsPreconnected 𝒳) {ρ : ι → X → ℝ} (hρ : Rates 𝒳 ρ) {𝒮 : (ι → ℝ) → Y}
    (h𝒮 : LocalChart 𝒮) {I : Set ℝ} (hIc : IsPreconnected I) (h0 : (0 : ℝ) ∈ I)
    (h1 : (1 : ℝ) ∈ I) {𝒱 : Set Y} (h𝒱c : IsPreconnected 𝒱) (h𝒮0 : 𝒮 0 ∈ 𝒱)
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒯 : ℝ × X × Y → V →ₗ[ℝ] E} (h𝒯 : ∀ v, AnalyticOnNhd ℝ (fun p => 𝒯 p v) (I ×ˢ 𝒳 ×ˢ 𝒱)) :
    ∀ᶠ lam : ℝ in atTop,
      Module.finrank ℝ (⨅ x : 𝒳, LinearMap.ker (𝒯 (lam⁻¹, x, numbers 𝒮 ρ lam x)) : Submodule ℝ V)
        ≤ Module.finrank ℝ (⨅ p : (𝒳 ×ˢ 𝒱 : Set (X × Y)), LinearMap.ker (𝒯 (1, p)) :
          Submodule ℝ V) := by
  classical
  rcases 𝒳.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · -- without inputs the second common kernel is the whole space
    exact Eventually.of_forall fun lam => Submodule.finrank_mono
      (le_iInf fun p => absurd p.2.1 (Set.notMem_empty _))
  -- `J(μ, x, ς)`: the values of the maps at `m` points, on a complement `C` of the kernel at `μ = 1`
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl
    (⨅ p : (𝒳 ×ˢ 𝒱 : Set (X × Y)), LinearMap.ker (𝒯 (1, p)) : Submodule ℝ V)
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq
    fun p : (𝒳 ×ˢ 𝒱 : Set (X × Y)) => LinearMap.ker (𝒯 (1, p))
  let m := s.card
  let e : Fin m ≃ s := s.equivFin.symm
  let J : ℝ × (Fin m → X) × (Fin m → Y) → C →ₗ[ℝ] (Fin m → E) := fun q =>
    LinearMap.pi fun i => 𝒯 (q.1, q.2.1 i, q.2.2 i) ∘ₗ C.subtype
  have hJ : ∀ q (c : C) i, J q c i = 𝒯 (q.1, q.2.1 i, q.2.2 i) c := fun q c i => rfl
  -- `J` is injective at `μ = 1` and some points
  let q₁ : ℝ × (Fin m → X) × (Fin m → Y) := (1, fun i => (e i : (𝒳 ×ˢ 𝒱 : Set (X × Y))).1.1,
    fun i => (e i : (𝒳 ×ˢ 𝒱 : Set (X × Y))).1.2)
  have hinj₁ : LinearMap.ker (J q₁) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    have h2 : (c : V) ∈ (⨅ p : (𝒳 ×ˢ 𝒱 : Set (X × Y)), LinearMap.ker (𝒯 (1, p)) :
        Submodule ℝ V) := by
      rw [← hs]
      refine (Submodule.mem_iInf _).2 fun p => (Submodule.mem_iInf _).2 fun hp => ?_
      have h3 := congrFun (LinearMap.mem_ker.1 hc) (e.symm ⟨p, hp⟩)
      rw [hJ] at h3
      have h4 : (q₁.2.1 (e.symm ⟨p, hp⟩), q₁.2.2 (e.symm ⟨p, hp⟩)) = (p : X × Y) := by
        show ((e (e.symm ⟨p, hp⟩) : (𝒳 ×ˢ 𝒱 : Set (X × Y))) : X × Y) = p
        rw [Equiv.apply_symm_apply]
      rw [h4] at h3
      exact LinearMap.mem_ker.2 h3
    have h5 : (c : V) ∈ (⊥ : Submodule ℝ V) := by
      rw [← hC.inf_eq_bot]; exact ⟨h2, c.2⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 h5)
  -- with a left inverse `L`, the determinant `Δ(q)` of `L ∘ J(q)`
  obtain ⟨L, hL⟩ := (J q₁).exists_leftInverse_of_injective hinj₁
  let b := Module.finBasis ℝ C
  let Δ : ℝ × (Fin m → X) × (Fin m → Y) → ℝ := fun q => (LinearMap.toMatrix b b (L ∘ₗ J q)).det
  have hΔ₁ : Δ q₁ ≠ 0 := by
    show (LinearMap.toMatrix b b (L ∘ₗ J q₁)).det ≠ 0
    rw [hL, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  have hΔinj : ∀ q, Δ q ≠ 0 → LinearMap.ker (J q) = ⊥ := by
    intro q h
    have hdet : LinearMap.det (L ∘ₗ J q) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b]
      exact h
    have hinj := ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
    rw [LinearMap.coe_comp] at hinj
    exact LinearMap.ker_eq_bot.2 hinj.of_comp
  -- it is analytic
  have hΔ : AnalyticOnNhd ℝ Δ
      (I ×ˢ (Set.univ.pi fun _ : Fin m => 𝒳) ×ˢ (Set.univ.pi fun _ : Fin m => 𝒱)) := by
    have hent : ∀ i j, AnalyticOnNhd ℝ (fun q => LinearMap.toMatrix b b (L ∘ₗ J q) i j)
        (I ×ˢ (Set.univ.pi fun _ : Fin m => 𝒳) ×ˢ (Set.univ.pi fun _ : Fin m => 𝒱)) := by
      intro i j q hq
      have h2 : AnalyticAt ℝ (fun q => J q (b j)) q := by
        refine analyticAt_pi_iff.2 fun l => ?_
        have h3 : AnalyticAt ℝ (fun q : ℝ × (Fin m → X) × (Fin m → Y) =>
            ((q.1, q.2.1 l, q.2.2 l) : ℝ × X × Y)) q :=
          analyticAt_fst.prod
            ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X) l).analyticAt _).comp
              (analyticAt_fst.comp analyticAt_snd)).prod
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y) l).analyticAt _).comp
              (analyticAt_snd.comp analyticAt_snd)))
        exact (h𝒯 (b j : V) (q.1, q.2.1 l, q.2.2 l)
          ⟨hq.1, hq.2.1 l trivial, hq.2.2 l trivial⟩).comp_of_eq h3 rfl
      have h3 : (fun q => LinearMap.toMatrix b b (L ∘ₗ J q) i j)
          = fun q => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ L) (J q (b j)) := funext fun q => by
        rw [LinearMap.toMatrix_apply]
        rfl
      rw [h3]
      exact (ContinuousLinearMap.analyticAt _ _).comp h2
    simp only [Δ, Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hent _ _)
  -- Lemma 6 (a) for the `m` points together
  let _ : MeasurableSpace (Fin m → X) := borel _
  have _ : BorelSpace (Fin m → X) := ⟨rfl⟩
  have hopen : IsOpen (Set.univ.pi fun _ : Fin m => 𝒳) :=
    isOpen_set_pi Set.finite_univ fun _ _ => h𝒳
  have ha := freeNumbers hopen (isPreconnected_univ_pi fun _ => h𝒳c) (hρ.pi hx₁ m) (h𝒮.pi m) hIc h0
    (isPreconnected_univ_pi fun _ => h𝒱c) (fun _ _ => h𝒮0) hΔ
    ⟨q₁, ⟨h1, fun i _ => (e i).1.2.1, fun i _ => (e i).1.2.2⟩, hΔ₁⟩ Measure.addHaar
  obtain ⟨x, hx, hxl⟩ := (Measure.dense_of_ae ha).exists_mem_open hopen ⟨fun _ => x₁, fun _ _ => hx₁⟩
  filter_upwards [hx hxl] with lam hlam
  refine finrank_le_of_disjoint_compl hC ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
  -- a vector of the kernel at `λ` in the complement `C` is zero
  have h2 : (⟨v, hv.2⟩ : C) ∈ LinearMap.ker (J (lam⁻¹, x, numbers (fun (ζ : Fin m × ι → ℝ)
      (i : Fin m) => 𝒮 fun j => ζ (i, j)) (fun (k : Fin m × ι) x => ρ k.2 (x k.1)) lam x)) := by
    refine LinearMap.mem_ker.2 (funext fun i => ?_)
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hv.1 ⟨x i, hxl i trivial⟩)
  rw [hΔinj _ hlam] at h2
  exact congrArg Subtype.val ((Submodule.mem_bot ℝ).1 h2)

/-! ### Fixed weights and inputs on a line -/

/-- The kinds of numbers: the values of sigmoids and of softplus functions. -/
inductive NumKind
  | sigmoid
  | softplus

/-- The function of a kind of numbers. -/
noncomputable def NumKind.fn : NumKind → ℝ → ℝ
  | .sigmoid => Real.sigmoid
  | .softplus => LinearHybrid.softplus

/-- **One number along the line:** the sigmoid or softplus function of `b + λ r` is an analytic
function `φ` of `ζ = e^{-λ |r|}`, also at `ζ = 0`, with a continuous local inverse `φ'`. -/
private theorem exists_chart (k : NumKind) (b : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hneg : k = .softplus → r < 0) : ∃ φ φ' : ℝ → ℝ, AnalyticAt ℝ φ 0 ∧ ContinuousAt φ' (φ 0) ∧
      φ' (φ 0) = 0 ∧ (∀ s, φ (φ' s) = s) ∧
      ∀ lam : ℝ, φ (Real.exp (-(lam * |r|))) = k.fn (b + lam * r) := by
  have hb : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hb' : Real.exp b * Real.exp (-b) = 1 := by rw [mul_comm]; exact hb
  -- `1 + e^{±b} ζ` is analytic and positive at `ζ = 0`
  have hlin : ∀ c : ℝ, AnalyticAt ℝ (fun ζ : ℝ => 1 + c * ζ) 0 := fun c =>
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have h10 : ∀ c : ℝ, (1 + c * 0 : ℝ) ≠ 0 := fun c => by norm_num
  cases k with
  | sigmoid =>
    rcases lt_or_gt_of_ne hr with hr | hr
    · -- the sigmoid tends to `0`
      refine ⟨fun ζ => 1 - (1 + Real.exp b * ζ)⁻¹, fun s => ((1 - s)⁻¹ - 1) * Real.exp (-b),
        analyticAt_const.sub ((hlin _).inv (h10 _)), ?_, ?_, fun s => ?_, fun lam => ?_⟩
      · have h1 : (1 - (1 - (1 + Real.exp b * 0)⁻¹) : ℝ) ≠ 0 := by norm_num
        exact (((continuousAt_const.sub continuousAt_id).inv₀ h1).sub continuousAt_const).mul
          continuousAt_const
      · norm_num
      · show 1 - (1 + Real.exp b * (((1 - s)⁻¹ - 1) * Real.exp (-b)))⁻¹ = s
        rw [mul_left_comm, hb', mul_one, add_sub_cancel, inv_inv, sub_sub_cancel]
      · show 1 - (1 + Real.exp b * Real.exp (-(lam * |r|)))⁻¹ = Real.sigmoid (b + lam * r)
        rw [abs_of_neg hr, ← Real.exp_add, ← neg_neg (b + lam * r), Real.sigmoid_neg,
          Real.sigmoid_def]
        ring_nf
    · -- the sigmoid tends to `1`
      refine ⟨fun ζ => (1 + Real.exp (-b) * ζ)⁻¹, fun s => (s⁻¹ - 1) * Real.exp b,
        (hlin _).inv (h10 _), ?_, ?_, fun s => ?_, fun lam => ?_⟩
      · have h1 : ((1 + Real.exp (-b) * 0)⁻¹ : ℝ) ≠ 0 := by norm_num
        exact ((continuousAt_id.inv₀ h1).sub continuousAt_const).mul continuousAt_const
      · norm_num
      · show (1 + Real.exp (-b) * ((s⁻¹ - 1) * Real.exp b))⁻¹ = s
        rw [mul_left_comm, hb, mul_one, add_sub_cancel, inv_inv]
      · show (1 + Real.exp (-b) * Real.exp (-(lam * |r|)))⁻¹ = Real.sigmoid (b + lam * r)
        rw [abs_of_pos hr, ← Real.exp_add, Real.sigmoid_def, neg_add]
  | softplus =>
    have hr := hneg rfl
    refine ⟨fun ζ => Real.log (1 + Real.exp b * ζ), fun s => (Real.exp s - 1) * Real.exp (-b),
      (hlin _).log (by norm_num), ?_, ?_, fun s => ?_, fun lam => ?_⟩
    · exact ((Real.continuous_exp.continuousAt).sub continuousAt_const).mul continuousAt_const
    · norm_num
    · show Real.log (1 + Real.exp b * ((Real.exp s - 1) * Real.exp (-b))) = s
      rw [mul_left_comm, hb', mul_one, add_sub_cancel, Real.log_exp]
    · show Real.log (1 + Real.exp b * Real.exp (-(lam * |r|))) = softplus (b + lam * r)
      rw [abs_of_neg hr, ← Real.exp_add, softplus]
      ring_nf

/-- **Free numbers at fixed weights:** let the arguments `z_i(x)` of finitely many sigmoids and
softplus functions change by `t r_i` when the input `x` changes by `t y`, where the numbers `|r_i|` are
linearly independent over the rational numbers, and `r_i < 0` for the softplus functions. Let the
function `F(x, ς)` have at most a pole along the line: for every `x` and `μ > 0`, a power of `μ` times
`F(x + μ⁻¹ y, ς)` is a function that is analytic for all `(μ, ς)`, also at `μ = 0`. If `F(x, ς) = 0` at the numbers that belong
to `x`, for all inputs `x`, then `F = 0` for all inputs and all numbers. -/
theorem eq_zero_of_freeNumbers_ray {ι : Type*} [Fintype ι] {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] (kind : ι → NumKind) (z : ι → X → ℝ)
    (y : X) (r : ι → ℝ) (hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * r i)
    (hr0 : ∀ i, r i ≠ 0) (hrneg : ∀ i, kind i = .softplus → r i < 0)
    (hr : LinearIndependent ℚ fun i => |r i|) (F : X → (ι → ℝ) → E)
    (hF : ∀ x, ∃ (N : ℕ) (G : ℝ × (ι → ℝ) → E), AnalyticOnNhd ℝ G Set.univ ∧
      ∀ μ : ℝ, 0 < μ → ∀ ς, G (μ, ς) = μ ^ N • F (x + μ⁻¹ • y) ς)
    (h : ∀ x, F x (fun i => (kind i).fn (z i x)) = 0) (x : X) (ς : ι → ℝ) : F x ς = 0 := by
  -- the point `x = x' + y` on the line through `x'`
  obtain ⟨x', rfl⟩ : ∃ x', x = x' + y := ⟨x - y, (sub_add_cancel x y).symm⟩
  obtain ⟨N, G, hG, hGF⟩ := hF x'
  choose φ φ' hφ hφ'c hφ'0 hφφ' hφval using fun i => exists_chart (kind i) (z i x') (hr0 i) (hrneg i)
  -- `G` vanishes at the numbers of the inputs on the line
  have hline : ∀ lam : ℝ, 0 < lam → G (lam⁻¹, fun i => φ i (Real.exp (-(lam * |r i|)))) = 0 := by
    intro lam hl
    rw [hGF _ (inv_pos.2 hl), inv_inv]
    have h1 := h (x' + lam • y)
    simp only [hz] at h1
    simp only [hφval]
    rw [h1, smul_zero]
  -- one linear functional at a time
  have key : ∀ f : E →L[ℝ] ℝ, f (G (1, ς)) = 0 := by
    intro f
    have hf : AnalyticOnNhd ℝ (fun p => f (G p)) Set.univ :=
      (f.analyticOnNhd Set.univ).comp hG (Set.mapsTo_univ _ _)
    have han : AnalyticAt ℝ (fun p : ℝ × (ι → ℝ) => f (G (p.1, fun i => φ i (p.2 i)))) 0 := by
      refine (hf _ (Set.mem_univ (0, fun i => φ i 0))).comp_of_eq (analyticAt_fst.prod
        (analyticAt_pi_iff.2 fun i => (hφ i).comp_of_eq ?_ rfl)) rfl
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))).analyticAt 0
    have hzero := eventually_eq_zero_of_exp (fun i => abs_pos.2 (hr0 i)) hr han
      ((eventually_gt_atTop 0).mono fun lam hl => by
        show f (G (lam⁻¹, fun i => φ i (Real.exp (-(lam * |r i|))))) = 0
        rw [hline lam hl, map_zero]).frequently
    -- so `f ∘ G` vanishes near `(0, φ(0))`, and everywhere
    have hnear : ∀ᶠ p in 𝓝 ((0, fun i => φ i 0) : ℝ × (ι → ℝ)), f (G p) = 0 := by
      have h3 : ContinuousAt (fun p : ℝ × (ι → ℝ) => ((p.1, fun i => φ' i (p.2 i)) : ℝ × (ι → ℝ)))
          (0, fun i => φ i 0) := by
        refine continuousAt_fst.prodMk (continuousAt_pi.2 fun i => ?_)
        exact (hφ'c i).comp_of_eq ((continuous_apply i).comp continuous_snd).continuousAt rfl
      have h4 := h3.tendsto
      rw [show ((((0, fun i => φ i 0) : ℝ × (ι → ℝ)).1, fun i => φ' i
        (((0, fun i => φ i 0) : ℝ × (ι → ℝ)).2 i)) : ℝ × (ι → ℝ)) = 0 from
          Prod.ext rfl (funext hφ'0)] at h4
      filter_upwards [h4.eventually hzero] with p hp
      have h5 : f (G (p.1, fun i => φ i (φ' i (p.2 i)))) = 0 := hp
      simp only [hφφ'] at h5
      exact h5
    exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _)
      hnear (Set.mem_univ (1, ς))
  have h1 : G (1, ς) = 0 := by
    obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (G (1, ς))
    have h2 : (0 : ℝ) = ‖G (1, ς)‖ := (key g).symm.trans hg
    exact norm_eq_zero.1 h2.symm
  rw [hGF 1 one_pos, one_pow, one_smul, inv_one, one_smul] at h1
  exact h1

/-- `eq_zero_of_freeNumbers_ray` for functions that behave in the same way for negative `μ`, such as
polynomials in the input. -/
theorem eq_zero_of_freeNumbers_line {ι : Type*} [Fintype ι] {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (kind : ι → NumKind) (z : ι → X → ℝ)
    (y : X) (r : ι → ℝ) (hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * r i)
    (hr0 : ∀ i, r i ≠ 0) (hrneg : ∀ i, kind i = .softplus → r i < 0)
    (hr : LinearIndependent ℚ fun i => |r i|) (F : X → (ι → ℝ) → E)
    (hF : ∀ x, ∃ (N : ℕ) (G : ℝ × (ι → ℝ) → E), AnalyticOnNhd ℝ G Set.univ ∧
      ∀ μ : ℝ, μ ≠ 0 → ∀ ς, G (μ, ς) = μ ^ N • F (x + μ⁻¹ • y) ς)
    (h : ∀ x, F x (fun i => (kind i).fn (z i x)) = 0) (x : X) (ς : ι → ℝ) : F x ς = 0 := by
  exact eq_zero_of_freeNumbers_ray kind z y r hz hr0 hrneg hr F
    (fun x => (hF x).imp fun N hN => hN.imp fun G hG => ⟨hG.1, fun μ hμ => hG.2 μ hμ.ne'⟩) h x ς

end LinearHybrid
