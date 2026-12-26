import Diffusion.Pathway.Defs
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The pathway at special weights

Paper, Lemma 9 (The pathway), for almost all weights: "(i) The functions `1, φ_1, …, φ_{d_c}` of `t`
are linearly independent. (ii) If `φ̇ = φ X + x` for all `t`, with a matrix `X` and a row `x`, along
a direction `(Ȧ, ȧ, Ḃ, ḃ)`, then this direction is zero."

Both are conditions on the rank of matrices that are analytic in the weights, so it suffices to know
them at one choice of the weights. Here it is, without biases: `z_j(t) = 2^j cos(ω_{i₀} t)`, and all
entries of column `k` of `B` are `2^k`, so that `e_k = 2^k e` with `e = ∑_j ψ(z_j)`. In the complex
plane `ψ(z) = z / (1 + e^{-z})` has its poles at the odd multiples of `iπ`, and an odd multiple of
`iπ` times `2^k` is no odd multiple for `k ≠ 0`. So different functions never have a pole at the
same point.
-/

namespace Diffusion

open Matrix Filter Topology
open Skips (silu siluDeriv)

/-- The denominator `1 + e^{-2^n v}` of `ψ(2^n v)`, for complex `v`. -/
private noncomputable def den (n : ℕ) (v : ℂ) : ℂ := 1 + Complex.exp (-(2 ^ n * v))

/-- The complex function `ψ(2^n v) = 2^n v / (1 + e^{-2^n v})`. -/
private noncomputable def psi (n : ℕ) (v : ℂ) : ℂ := 2 ^ n * v / den n v

/-- The complex function `ψ'(2^n v)`, written with the denominator. -/
private noncomputable def dpsi (n : ℕ) (v : ℂ) : ℂ :=
  (den n v + 2 ^ n * v * (den n v - 1)) / den n v ^ 2

/-- At a real point `den` is the real denominator. -/
private lemma den_ofReal (n : ℕ) (v : ℝ) :
    den n (v : ℂ) = ((1 + Real.exp (-(2 ^ n * v)) : ℝ) : ℂ) := by
  simp [den]

/-- At a real point `den` does not vanish. -/
private lemma den_ofReal_ne_zero (n : ℕ) (v : ℝ) : den n (v : ℂ) ≠ 0 := by
  rw [den_ofReal]
  exact_mod_cast (by positivity : (1 + Real.exp (-(2 ^ n * v)) : ℝ) ≠ 0)

/-- At a real point `psi` is SiLU. -/
private lemma silu_ofReal (n : ℕ) (v : ℝ) : ((silu (2 ^ n * v) : ℝ) : ℂ) = psi n v := by
  simp [silu, psi, den]

/-- At a real point `dpsi` is the derivative of SiLU. -/
private lemma siluDeriv_ofReal (n : ℕ) (v : ℝ) :
    ((siluDeriv (2 ^ n * v) : ℝ) : ℂ) = dpsi n v := by
  simp [siluDeriv, dpsi, den]

/-- `den` is an entire function. -/
private lemma analyticAt_den (n : ℕ) (v : ℂ) : AnalyticAt ℂ (den n) v := by
  unfold den
  fun_prop

/-- The zeros of `den n` and `den n'` are disjoint: a power of two times an odd number is odd only
for the exponent zero. -/
private lemma den_ne_zero_of_lt {n n' : ℕ} (h : n < n') {v : ℂ} (hv : den n v = 0) :
    den n' v ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 : Complex.exp (-(2 ^ n * v)) = -1 := by
    unfold den at hv
    linear_combination hv
  have h2 : Complex.exp (-(2 ^ (n + d + 1) * v)) = 1 := by
    have : -(2 ^ (n + d + 1) * v) = ((2 ^ (d + 1) : ℕ) : ℂ) * (-(2 ^ n * v)) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul, h1]
    exact Even.neg_one_pow (by simp [pow_succ])
  unfold den
  rw [h2]
  norm_num

/-- If `den n` vanishes at a point, no other `den n'` does. -/
private lemma den_ne_zero_of_ne {n n' : ℕ} (h : n' ≠ n) {v : ℂ} (hv : den n v = 0) :
    den n' v ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact fun h' => den_ne_zero_of_lt h h' hv
  · exact den_ne_zero_of_lt h hv

/-- `den n 0 ≠ 0`. -/
private lemma ne_zero_of_den {n : ℕ} {v : ℂ} (hv : den n v = 0) : v ≠ 0 := by
  rintro rfl
  norm_num [den] at hv

/-- `den n (cos (w t))` is analytic in `t` everywhere. -/
private lemma analyticAt_den_cos (n : ℕ) (w : ℝ) (t : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => den n (Complex.cos (w * t))) t := by
  unfold den
  fun_prop

/-- `psi n (cos (w t))` is analytic in `t` where its denominator does not vanish. -/
private lemma analyticAt_psi_cos {n : ℕ} {w : ℝ} {t : ℂ} (h : den n (Complex.cos (w * t)) ≠ 0) :
    AnalyticAt ℂ (fun t : ℂ => psi n (Complex.cos (w * t))) t := by
  unfold psi
  exact AnalyticAt.fun_div (by fun_prop) (analyticAt_den_cos n w t) h

/-- `dpsi n (cos (w t))` is analytic in `t` where its denominator does not vanish. -/
private lemma analyticAt_dpsi_cos {n : ℕ} {w : ℝ} {t : ℂ} (h : den n (Complex.cos (w * t)) ≠ 0) :
    AnalyticAt ℂ (fun t : ℂ => dpsi n (Complex.cos (w * t))) t := by
  unfold dpsi
  have h1 := analyticAt_den_cos n w t
  exact AnalyticAt.fun_div (by fun_prop) (h1.fun_pow 2) (pow_ne_zero 2 h)

/-- The complex domain: the points `t` where no `z_j(t) = 2^{ν_j} cos(w t)` is a pole of `ψ`. -/
private def dom {m : Type*} (w : ℝ) (ν : m → ℕ) : Set ℂ :=
  {t | ∀ j, den (ν j) (Complex.cos (w * t)) ≠ 0}

/-- The domain is the complement of a countable set. -/
private lemma countable_compl_dom {m : Type*} [Fintype m] (w : ℝ) (ν : m → ℕ) :
    (dom w ν)ᶜ.Countable := by
  have h1 : (dom w ν)ᶜ = ⋃ j, {t : ℂ | den (ν j) (Complex.cos (w * t)) = 0} := by
    ext t
    simp [dom]
  rw [h1]
  refine Set.countable_iUnion fun j => ?_
  -- the zeros of an entire function that does not vanish at `0` are isolated
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => den (ν j) (Complex.cos (w * t))) Set.univ :=
    fun t _ => analyticAt_den_cos (ν j) w t
  rcases h2.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h3 | h3
  · exfalso
    have h4 := h3 (Set.mem_univ 0)
    have h5 := den_ofReal_ne_zero (ν j) 1
    simp at h4 h5
    exact h5 h4
  · have h4 := isDiscrete_of_codiscreteWithin
      (s := {t : ℂ | den (ν j) (Complex.cos (w * t)) = 0}) (U := Set.univ) h3
    rw [Set.inter_univ] at h4
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete h4

/-- The domain is connected. -/
private lemma isPreconnected_dom {m : Type*} [Fintype m] (w : ℝ) (ν : m → ℕ) :
    IsPreconnected (dom w ν) := by
  have h := (countable_compl_dom w ν).isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])
  rw [compl_compl] at h
  exact h.isPreconnected

/-- The real points are in the domain. -/
private lemma ofReal_mem_dom {m : Type*} (w : ℝ) (ν : m → ℕ) (t : ℝ) : (t : ℂ) ∈ dom w ν := by
  intro j
  have h := den_ofReal_ne_zero (ν j) (Real.cos (w * t))
  push_cast at h
  exact h

/-- **The identity theorem on the domain:** an analytic function that vanishes on a real interval
vanishes. -/
private lemma eq_zero_on_dom {m : Type*} [Fintype m] {w : ℝ} {ν : m → ℕ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (dom w ν)) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (h : ∀ t : ℝ, t ∈ Set.Ioo t₀ t₁ → F t = 0) {t : ℂ} (htd : t ∈ dom w ν) : F t = 0 := by
  obtain ⟨r, hr⟩ := exists_between ht
  -- the real points of the interval accumulate at its point `r`
  have h1 : ∃ᶠ s : ℝ in 𝓝[≠] r, F s = 0 := by
    have : ∀ᶠ s : ℝ in 𝓝[≠] r, F s = 0 :=
      eventually_nhdsWithin_of_eventually_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun s hs => h s hs)
    exact this.frequently
  have h2 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] r) (𝓝[≠] (r : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto r).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  exact hF.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_dom w ν)
    (ofReal_mem_dom w ν r) (h2.frequently h1) htd

/-- The sum `e(t) = ∑_j ψ(z_j(t))` for complex `t`. -/
private noncomputable def mid {m : Type*} [Fintype m] (w : ℝ) (ν : m → ℕ) (t : ℂ) : ℂ :=
  ∑ j, psi (ν j) (Complex.cos (w * t))

/-- The sum `mid` is analytic on the domain. -/
private lemma analyticAt_mid {m : Type*} [Fintype m] {w : ℝ} {ν : m → ℕ} {t : ℂ}
    (ht : t ∈ dom w ν) : AnalyticAt ℂ (mid w ν) t := by
  unfold mid
  exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_psi_cos (ht j)

/-- Near a point `p` with `sin (w p) ≠ 0` there is no other zero of `den n (cos (w t))`. -/
private lemma eventually_den_cos_ne {n : ℕ} {w : ℝ} (hw : w ≠ 0) {p : ℂ}
    (hs : Complex.sin (w * p) ≠ 0) : ∀ᶠ t in 𝓝[≠] p, den n (Complex.cos (w * t)) ≠ 0 := by
  -- the derivative at `p` is `2^n w sin (w p) e^{-z}` and does not vanish
  have h1 : HasDerivAt (fun t : ℂ => (w : ℂ) * t) w p := by
    simpa using (hasDerivAt_id p).const_mul (w : ℂ)
  have h2 := ((((Complex.hasDerivAt_cos _).comp p h1).const_mul (2 ^ n : ℂ)).neg.cexp).const_add 1
  refine h2.eventually_ne (c := 0) ?_
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  refine mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.2 ?_)
  exact mul_ne_zero (by simp) (mul_ne_zero (neg_ne_zero.2 hs) hw')

/-- Near a pole of one `ψ(z_j)` all other points are in the domain. -/
private lemma eventually_mem_dom {m : Type*} [Fintype m] {w : ℝ} (hw : w ≠ 0) {ν : m → ℕ}
    (hν : Function.Injective ν) {j : m} {p : ℂ} (hp : den (ν j) (Complex.cos (w * p)) = 0)
    (hs : Complex.sin (w * p) ≠ 0) : ∀ᶠ t in 𝓝[≠] p, t ∈ dom w ν := by
  refine (eventually_all (l := 𝓝[≠] p)).2 fun j' => ?_
  by_cases hj : j' = j
  · subst hj
    exact eventually_den_cos_ne hw hs
  · have h1 : den (ν j') (Complex.cos (w * p)) ≠ 0 := den_ne_zero_of_ne (hν.ne hj) hp
    exact eventually_nhdsWithin_of_eventually_nhds
      ((analyticAt_den_cos (ν j') w p).continuousAt.eventually_ne h1)

/-- The points `1/v` with `den k (1/v) = 0`, `v ≠ 0`, accumulate at `v = 0`. -/
private lemma frequently_den_inv (k : ℕ) : ∃ᶠ v : ℂ in 𝓝 0, v ≠ 0 ∧ den k v⁻¹ = 0 := by
  -- the points `v_N = 2^k / ((2 N + 1) π i)`
  have h1 : Tendsto (fun N : ℕ => (2 ^ k : ℂ) * (((2 * N + 1 : ℕ) : ℂ) * (Real.pi * Complex.I))⁻¹)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (((2 * N + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp ?_
      exact tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id
    have h3 := (h2.mul_const (Real.pi * Complex.I : ℂ)⁻¹).const_mul (2 ^ k : ℂ)
    simpa [mul_inv, mul_comm, mul_left_comm] using h3
  refine h1.frequently (Frequently.of_forall fun N => ?_)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hN : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * N + 1 ≠ 0)
  have h2 : (2 ^ k : ℂ) ≠ 0 := by simp
  refine ⟨mul_ne_zero h2 (inv_ne_zero (mul_ne_zero hN (mul_ne_zero hπ Complex.I_ne_zero))), ?_⟩
  have h3 : -((2 ^ k : ℂ) * ((2 ^ k : ℂ) * (((2 * N + 1 : ℕ) : ℂ) * (Real.pi * Complex.I))⁻¹)⁻¹)
      = ((2 * N + 1 : ℕ) : ℂ) * (-(Real.pi * Complex.I)) := by
    rw [mul_inv, inv_inv]
    field_simp
  have h4 : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  unfold den
  rw [h3, Complex.exp_nat_mul, h4, Odd.neg_one_pow ⟨N, rfl⟩]
  norm_num

/-- **The poles of the second `ψ` accumulate at every pole of the first.** Near a pole `p` of
`ψ(z_j)` there are points `t ≠ p` with `2^k e(t)` an odd multiple of `iπ`. -/
private lemma frequently_den_mid {m : Type*} [Fintype m] {w : ℝ} (hw : w ≠ 0) {ν : m → ℕ}
    (hν : Function.Injective ν) {j : m} {p : ℂ} (hp : den (ν j) (Complex.cos (w * p)) = 0)
    (hs : Complex.sin (w * p) ≠ 0) (k : ℕ) :
    ∃ᶠ t in 𝓝[≠] p, t ∈ dom w ν ∧ den k (mid w ν t) = 0 := by
  classical
  -- `h = 1/e = N / (z + N G)` with `N = 1 + e^{-z_j}` and the sum `G` of the other summands of `e`
  set N : ℂ → ℂ := fun t => den (ν j) (Complex.cos (w * t)) with hN
  set z : ℂ → ℂ := fun t => 2 ^ ν j * Complex.cos (w * t) with hz
  set G : ℂ → ℂ := fun t => ∑ j' ∈ Finset.univ.erase j, psi (ν j') (Complex.cos (w * t)) with hG
  have hNa : AnalyticAt ℂ N p := analyticAt_den_cos (ν j) w p
  have hza : AnalyticAt ℂ z p := by rw [hz]; fun_prop
  have hGa : AnalyticAt ℂ G p := by
    refine Finset.analyticAt_fun_sum _ fun j' hj' => analyticAt_psi_cos ?_
    exact den_ne_zero_of_ne (hν.ne (Finset.ne_of_mem_erase hj')) hp
  have hzp : z p ≠ 0 := mul_ne_zero (by simp) (ne_zero_of_den hp)
  have hNp : N p = 0 := hp
  have hden : z p + N p * G p ≠ 0 := by rw [hNp]; simpa using hzp
  have hha : AnalyticAt ℂ (fun t => N t / (z t + N t * G t)) p :=
    hNa.fun_div (hza.fun_add (hNa.fun_mul hGa)) hden
  have hhp : N p / (z p + N p * G p) = 0 := by rw [hNp, zero_div]
  have hNe : ∀ᶠ t in 𝓝[≠] p, N t ≠ 0 := eventually_den_cos_ne hw hs
  have hde : ∀ᶠ t in 𝓝[≠] p, z t + N t * G t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hza.fun_add (hNa.fun_mul hGa)).continuousAt.eventually_ne hden)
  -- the open mapping theorem: `h` takes all small values near `p`
  have hopen := hha.eventually_constant_or_nhds_le_map_nhds.resolve_left (by
    intro hc
    obtain ⟨t, h1, h2, h3⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds hc).and (hNe.and hde)).exists
    rw [hhp] at h1
    exact div_ne_zero h2 h3 h1)
  rw [hhp] at hopen
  have hfr := (frequently_den_inv k).filter_mono hopen
  rw [frequently_map] at hfr
  have hdom := eventually_nhdsWithin_iff.1 (eventually_mem_dom hw hν hp hs)
  rw [frequently_nhdsWithin_iff]
  refine (hfr.and_eventually hdom).mono ?_
  rintro t ⟨⟨h1, h2⟩, h3⟩
  have htp : t ≠ p := by
    rintro rfl
    exact h1 hhp
  have htd := h3 htp
  refine ⟨⟨htd, ?_⟩, htp⟩
  -- away from `p` the inverse of `h` is `e`
  have hNt : N t ≠ 0 := htd j
  have he : (N t / (z t + N t * G t))⁻¹ = mid w ν t := by
    rw [inv_div, add_div, mul_div_cancel_left₀ _ hNt]
    unfold mid
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rfl
  rwa [he] at h2

/-- The derivative `ė_k(t)` of `2^n e(t)` along a direction, for complex `t`: `Z j` is the
derivative of `z_j`, and `B`, `b` are the derivatives of column `k` of the second weights. -/
private noncomputable def dmid {m : Type*} [Fintype m] (w : ℝ) (ν : m → ℕ) (n : ℕ) (Z : m → ℂ → ℂ)
    (B : m → ℂ) (b : ℂ) (t : ℂ) : ℂ :=
  ∑ j, (dpsi (ν j) (Complex.cos (w * t)) * Z j t * 2 ^ n
    + psi (ν j) (Complex.cos (w * t)) * B j) + b

/-- The derivative `dmid` is analytic on the domain. -/
private lemma analyticAt_dmid {m : Type*} [Fintype m] {w : ℝ} {ν : m → ℕ} (n : ℕ) {Z : m → ℂ → ℂ}
    (hZ : ∀ j t, AnalyticAt ℂ (Z j) t) (B : m → ℂ) (b : ℂ) {t : ℂ} (ht : t ∈ dom w ν) :
    AnalyticAt ℂ (dmid w ν n Z B b) t := by
  unfold dmid
  refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun j _ => ?_) analyticAt_const
  have h1 := analyticAt_dpsi_cos (ht j)
  have h2 := analyticAt_psi_cos (ht j)
  have h3 := hZ j t
  fun_prop

/-- At a real point no second denominator vanishes. -/
private lemma den_mid_ofReal_ne_zero {m : Type*} [Fintype m] (w : ℝ) (ν : m → ℕ) (n : ℕ) (t : ℝ) :
    den n (mid w ν t) ≠ 0 := by
  have h : mid w ν t = ((∑ j, silu (2 ^ ν j * Real.cos (w * t)) : ℝ) : ℂ) := by
    unfold mid
    push_cast [silu_ofReal]
    rfl
  rw [h]
  exact den_ofReal_ne_zero n _

/-- The product of all denominators cancels the one of `ψ(2^{κ_l} v)`. -/
private lemma psi_mul_prod {c : Type*} [Fintype c] [DecidableEq c] (κ : c → ℕ) (v : ℂ) (l : c)
    (h : den (κ l) v ≠ 0) :
    psi (κ l) v * ∏ l', den (κ l') v
      = 2 ^ κ l * v * ∏ l' ∈ Finset.univ.erase l, den (κ l') v := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), psi]
  field_simp

/-- `∏_l D_l(t)` and the partial products are analytic on the domain. -/
private lemma analyticAt_prod_den {m c : Type*} [Fintype m] {w : ℝ} {ν : m → ℕ}
    (κ : c → ℕ) (s : Finset c) {t : ℂ} (ht : t ∈ dom w ν) :
    AnalyticAt ℂ (fun t => ∏ l ∈ s, den (κ l) (mid w ν t)) t :=
  Finset.analyticAt_fun_prod _ fun l _ => (analyticAt_den (κ l) _).fun_comp (analyticAt_mid ht)

/-- The sum `∑_l φ_l X_l + x` times `∏_l D_l`, without denominators. -/
private noncomputable def numer {m c : Type*} [Fintype m] [Fintype c] [DecidableEq c] (w : ℝ)
    (ν : m → ℕ) (κ : c → ℕ) (X : c → ℂ) (x : ℂ) (t : ℂ) : ℂ :=
  ∑ l, 2 ^ κ l * mid w ν t * (∏ l' ∈ Finset.univ.erase l, den (κ l') (mid w ν t)) * X l
    + x * ∏ l, den (κ l) (mid w ν t)

/-- `numer` is analytic on the domain. -/
private lemma analyticAt_numer {m c : Type*} [Fintype m] [Fintype c] [DecidableEq c] {w : ℝ}
    {ν : m → ℕ} (κ : c → ℕ) (X : c → ℂ) (x : ℂ) {t : ℂ} (ht : t ∈ dom w ν) :
    AnalyticAt ℂ (numer w ν κ X x) t := by
  unfold numer
  refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun l _ => ?_)
    (analyticAt_const.fun_mul (analyticAt_prod_den κ _ ht))
  exact ((analyticAt_const.fun_mul (analyticAt_mid ht)).fun_mul
    (analyticAt_prod_den κ _ ht)).fun_mul analyticAt_const

/-- At a real point `numer` is `(∑_l φ_l X_l + x) ∏_l D_l`. -/
private lemma numer_ofReal {m c : Type*} [Fintype m] [Fintype c] [DecidableEq c] (w : ℝ)
    (ν : m → ℕ) (κ : c → ℕ) (X : c → ℂ) (x : ℂ) (t : ℝ) :
    numer w ν κ X x t
      = (∑ l, psi (κ l) (mid w ν t) * X l + x) * ∏ l, den (κ l) (mid w ν t) := by
  unfold numer
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← psi_mul_prod κ _ l (den_mid_ofReal_ne_zero w ν _ t)]
  ring

/-- **The derivative `ė_k` vanishes at the poles of `φ_k`:** if `ψ'(e_k) ė_k = ∑_l φ_l X_l + x` on a
real interval, then `ė_k(t) = 0` at every `t` in the domain with `1 + e^{-e_k(t)} = 0`. -/
private lemma dmid_eq_zero {m c : Type*} [Fintype m] [Fintype c] {w : ℝ} {ν : m → ℕ} {κ : c → ℕ}
    (hκ : Function.Injective κ) (k : c) {Z : m → ℂ → ℂ} (hZ : ∀ j t, AnalyticAt ℂ (Z j) t)
    {B : m → ℂ} {b : ℂ} {X : c → ℂ} {x : ℂ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (h : ∀ t : ℝ, t ∈ Set.Ioo t₀ t₁ → dpsi (κ k) (mid w ν t) * dmid w ν (κ k) Z B b t
      = ∑ l, psi (κ l) (mid w ν t) * X l + x)
    {t : ℂ} (htd : t ∈ dom w ν) (hk : den (κ k) (mid w ν t) = 0) :
    dmid w ν (κ k) Z B b t = 0 := by
  classical
  -- the identity times `D_k ∏_l D_l`, without denominators
  set F : ℂ → ℂ := fun t =>
    (den (κ k) (mid w ν t) + 2 ^ κ k * mid w ν t * (den (κ k) (mid w ν t) - 1))
        * dmid w ν (κ k) Z B b t * ∏ l ∈ Finset.univ.erase k, den (κ l) (mid w ν t)
      - den (κ k) (mid w ν t) * numer w ν κ X x t with hFdef
  have hF : AnalyticOnNhd ℂ F (dom w ν) := by
    intro s hs
    have h1 := analyticAt_mid hs
    have h2 := analyticAt_dmid (κ k) hZ B b hs
    have h3 : AnalyticAt ℂ (fun s => den (κ k) (mid w ν s)) s :=
      (analyticAt_den (κ k) _).fun_comp h1
    have h4 := analyticAt_prod_den κ (Finset.univ.erase k) hs
    have h5 := analyticAt_numer κ X x hs
    exact (((h3.fun_add ((analyticAt_const.fun_mul h1).fun_mul
      (h3.fun_sub analyticAt_const))).fun_mul h2).fun_mul h4).fun_sub (h3.fun_mul h5)
  have hF0 : ∀ s : ℝ, s ∈ Set.Ioo t₀ t₁ → F s = 0 := by
    intro s hs
    have hD := den_mid_ofReal_ne_zero w ν (κ k) s
    have h2 : den (κ k) (mid w ν s) + 2 ^ κ k * mid w ν s * (den (κ k) (mid w ν s) - 1)
        = dpsi (κ k) (mid w ν s) * den (κ k) (mid w ν s) ^ 2 := by
      rw [dpsi, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
    have h3 := Finset.mul_prod_erase Finset.univ (fun l => den (κ l) (mid w ν s))
      (Finset.mem_univ k)
    simp only [hFdef]
    rw [numer_ofReal, h2, ← h3, ← h s hs]
    ring
  -- at the point `t` only the term with `ė_k` stays
  have h1 := eq_zero_on_dom hF ht hF0 htd
  simp only [hFdef, hk, zero_mul, sub_zero, zero_add, zero_sub] at h1
  have h2 : ∏ l ∈ Finset.univ.erase k, den (κ l) (mid w ν t) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l hl => den_ne_zero_of_ne (hκ.ne (Finset.ne_of_mem_erase hl)) hk
  have h3 : (2 : ℂ) ^ κ k * mid w ν t * -1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simp) (ne_zero_of_den hk)) (by norm_num)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)).resolve_left h3

/-- A function that is continuous at `p` and vanishes at points `t ≠ p` near `p` vanishes at `p`. -/
private lemma eq_zero_of_frequently {F : ℂ → ℂ} {p : ℂ} (hF : ContinuousAt F p)
    (h : ∃ᶠ t in 𝓝[≠] p, F t = 0) : F p = 0 := by
  by_contra hne
  obtain ⟨t, h1, h2⟩ :=
    (h.and_eventually (eventually_nhdsWithin_of_eventually_nhds (hF.eventually_ne hne))).exists
  exact h2 h1

/-- The part of `ė_k` without the summand of the hidden number `j`. -/
private noncomputable def rest {m : Type*} [Fintype m] [DecidableEq m] (w : ℝ) (ν : m → ℕ) (n : ℕ)
    (Z : m → ℂ → ℂ) (B : m → ℂ) (b : ℂ) (j : m) (t : ℂ) : ℂ :=
  ∑ j' ∈ Finset.univ.erase j, (dpsi (ν j') (Complex.cos (w * t)) * Z j' t * 2 ^ n
    + psi (ν j') (Complex.cos (w * t)) * B j') + b

/-- `ė_k` is the summand of `j` plus the rest. -/
private lemma dmid_eq_add_rest {m : Type*} [Fintype m] [DecidableEq m] (w : ℝ) (ν : m → ℕ) (n : ℕ)
    (Z : m → ℂ → ℂ) (B : m → ℂ) (b : ℂ) (j : m) (t : ℂ) :
    dmid w ν n Z B b t = dpsi (ν j) (Complex.cos (w * t)) * Z j t * 2 ^ n
      + psi (ν j) (Complex.cos (w * t)) * B j + rest w ν n Z B b j t := by
  unfold dmid rest
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  ring

/-- The rest is continuous at a pole of `ψ(z_j)`. -/
private lemma continuousAt_rest {m : Type*} [Fintype m] [DecidableEq m] {w : ℝ} {ν : m → ℕ}
    (hν : Function.Injective ν) (n : ℕ) {Z : m → ℂ → ℂ} (hZ : ∀ j t, AnalyticAt ℂ (Z j) t)
    (B : m → ℂ) (b : ℂ) {j : m} {p : ℂ} (hp : den (ν j) (Complex.cos (w * p)) = 0) :
    ContinuousAt (rest w ν n Z B b j) p := by
  refine AnalyticAt.continuousAt (𝕜 := ℂ) ?_
  unfold rest
  refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun j' hj' => ?_) analyticAt_const
  have h0 : den (ν j') (Complex.cos (w * p)) ≠ 0 :=
    den_ne_zero_of_ne (hν.ne (Finset.ne_of_mem_erase hj')) hp
  have h1 := analyticAt_dpsi_cos h0
  have h2 := analyticAt_psi_cos h0
  have h3 := hZ j' p
  fun_prop

/-- **The derivative `ż_j` vanishes at the poles of `ψ(z_j)`.** -/
private lemma Z_eq_zero {m : Type*} [Fintype m] {w : ℝ} {ν : m → ℕ} (hν : Function.Injective ν)
    {n : ℕ} {Z : m → ℂ → ℂ} (hZ : ∀ j t, AnalyticAt ℂ (Z j) t) {B : m → ℂ} {b : ℂ} {j : m} {p : ℂ}
    (hp : den (ν j) (Complex.cos (w * p)) = 0)
    (h : ∃ᶠ t in 𝓝[≠] p, t ∈ dom w ν ∧ dmid w ν n Z B b t = 0) : Z j p = 0 := by
  classical
  -- `N² ė_k` with `N = 1 + e^{-z_j}` is continuous at `p`
  have hc : ContinuousAt (fun t : ℂ =>
      (den (ν j) (Complex.cos (w * t)) + 2 ^ ν j * Complex.cos (w * t)
          * (den (ν j) (Complex.cos (w * t)) - 1)) * Z j t * 2 ^ n
        + 2 ^ ν j * Complex.cos (w * t) * den (ν j) (Complex.cos (w * t)) * B j
        + den (ν j) (Complex.cos (w * t)) ^ 2 * rest w ν n Z B b j t) p := by
    have h1 := (analyticAt_den_cos (ν j) w p).continuousAt
    have h2 := continuousAt_rest hν n hZ B b hp
    have h3 := (hZ j p).continuousAt
    have h4 : ContinuousAt (fun t : ℂ => Complex.cos (w * t)) p := by fun_prop
    fun_prop
  have h1 := eq_zero_of_frequently hc (h.mono (by
    rintro t ⟨htd, ht0⟩
    have hN := htd j
    rw [dmid_eq_add_rest w ν n Z B b j t, dpsi, psi] at ht0
    field_simp at ht0
    linear_combination ht0))
  simp only [hp] at h1
  -- at `p` it is `-2^n z_j(p) ż_j(p)`
  have h2 : (2 : ℂ) ^ ν j * Complex.cos (w * p) * 2 ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simp) (ne_zero_of_den hp)) (by simp)
  refine (mul_eq_zero.1 (?_ : (2 : ℂ) ^ ν j * Complex.cos (w * p) * 2 ^ n * Z j p = 0)).resolve_left
    h2
  linear_combination -h1

/-- **The derivative of the second weights vanishes,** if all `ż_j` vanish. -/
private lemma B_eq_zero {m : Type*} [Fintype m] {w : ℝ} {ν : m → ℕ} (hν : Function.Injective ν)
    {n : ℕ} {Z : m → ℂ → ℂ} (hZ : ∀ j t, Z j t = 0) {B : m → ℂ} {b : ℂ} {j : m} {p : ℂ}
    (hp : den (ν j) (Complex.cos (w * p)) = 0)
    (h : ∃ᶠ t in 𝓝[≠] p, t ∈ dom w ν ∧ dmid w ν n Z B b t = 0) : B j = 0 := by
  classical
  have hZa : ∀ j t, AnalyticAt ℂ (Z j) t := by
    intro j t
    rw [show Z j = fun _ => 0 from funext (hZ j)]
    exact analyticAt_const
  -- `N ė_k` is continuous at `p`
  have hc : ContinuousAt (fun t : ℂ => 2 ^ ν j * Complex.cos (w * t) * B j
      + den (ν j) (Complex.cos (w * t)) * rest w ν n Z B b j t) p := by
    have h1 := (analyticAt_den_cos (ν j) w p).continuousAt
    have h2 := continuousAt_rest hν n hZa B b hp
    have h4 : ContinuousAt (fun t : ℂ => Complex.cos (w * t)) p := by fun_prop
    fun_prop
  have h1 := eq_zero_of_frequently hc (h.mono (by
    rintro t ⟨htd, ht0⟩
    have hN := htd j
    rw [dmid_eq_add_rest w ν n Z B b j t, psi, hZ] at ht0
    field_simp at ht0
    linear_combination ht0))
  simp only [hp, zero_mul, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by simp) (ne_zero_of_den hp))

/-- **The functions `1, φ_1, …` are linearly independent:** if `∑_l φ_l X_l + x = 0` on a real
interval, then `X = 0` and `x = 0`. The point `p` is any pole of a `ψ(z_j)`. -/
private lemma X_eq_zero {m c : Type*} [Fintype m] [Fintype c] {w : ℝ} (hw : w ≠ 0) {ν : m → ℕ}
    (hν : Function.Injective ν) {κ : c → ℕ} (hκ : Function.Injective κ) {j : m} {p : ℂ}
    (hp : den (ν j) (Complex.cos (w * p)) = 0) (hs : Complex.sin (w * p) ≠ 0)
    {X : c → ℂ} {x : ℂ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (h : ∀ t : ℝ, t ∈ Set.Ioo t₀ t₁ → ∑ l, psi (κ l) (mid w ν t) * X l + x = 0) :
    X = 0 ∧ x = 0 := by
  classical
  -- the identity times `∏_l D_l`
  have hF : AnalyticOnNhd ℂ (numer w ν κ X x) (dom w ν) := fun s hs => analyticAt_numer κ X x hs
  have hF0 : ∀ s : ℝ, s ∈ Set.Ioo t₀ t₁ → numer w ν κ X x s = 0 := by
    intro s hs
    rw [numer_ofReal, h s hs, zero_mul]
  -- at a pole of `φ_l` only the summand of `l` stays
  have hX : ∀ l, X l = 0 := by
    intro l
    obtain ⟨t, htd, hl⟩ := (frequently_den_mid hw hν hp hs (κ l)).exists
    have h1 := eq_zero_on_dom hF ht hF0 htd
    have h2 : ∏ l', den (κ l') (mid w ν t) = 0 := Finset.prod_eq_zero (Finset.mem_univ l) hl
    have h3 : ∀ l' ∈ Finset.univ, l' ≠ l → 2 ^ κ l' * mid w ν t
        * (∏ l'' ∈ Finset.univ.erase l', den (κ l'') (mid w ν t)) * X l' = 0 := by
      intro l' _ hne
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l⟩) hl]
      ring
    rw [numer, h2, Finset.sum_eq_single_of_mem l (Finset.mem_univ l) h3, mul_zero, add_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (mul_ne_zero (by simp)
      (ne_zero_of_den hl)) ?_)
    exact Finset.prod_ne_zero_iff.2 fun l' hl' =>
      den_ne_zero_of_ne (hκ.ne (Finset.ne_of_mem_erase hl')) hl
  refine ⟨funext hX, ?_⟩
  obtain ⟨r, hr⟩ := exists_between ht
  simpa [hX] using h r hr

/-- `e^{-μ s} → 0` as `s → ∞` for `μ > 0`, as a complex number. -/
private lemma tendsto_cexp_neg {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun s : ℝ => Complex.exp (-(μ * s))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-(μ * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
  have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
  simpa [Function.comp_def] using h2

/-- A cosine and a sine of frequency `ρ` at `π/2 + i s`, times `e^{-r s}` with `r ≥ ρ`: for `s → ∞`
only the frequency `ρ = r` stays, with the factor `α + i β`. -/
private lemma tendsto_term {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r) (α β : ℝ) :
    Tendsto (fun s : ℝ => Complex.exp (-(r * s))
        * (α * Complex.cos (ρ * (Real.pi / 2 + s * Complex.I))
          + β * Complex.sin (ρ * (Real.pi / 2 + s * Complex.I)))) atTop
      (𝓝 (if ρ = r then Complex.exp (-(ρ * (Real.pi / 2) * Complex.I)) * (α + β * Complex.I) / 2
        else 0)) := by
  -- both functions as sums of two exponentials
  have h1 : ∀ s : ℝ, Complex.exp (-(r * s))
        * (α * Complex.cos (ρ * (Real.pi / 2 + s * Complex.I))
          + β * Complex.sin (ρ * (Real.pi / 2 + s * Complex.I)))
      = Complex.exp (-((r + ρ : ℝ) * s))
          * (Complex.exp (ρ * (Real.pi / 2) * Complex.I) * (α - β * Complex.I) / 2)
        + Complex.exp (-((r - ρ : ℝ) * s))
          * (Complex.exp (-(ρ * (Real.pi / 2) * Complex.I)) * (α + β * Complex.I) / 2) := by
    intro s
    have e1 : Complex.exp (ρ * (Real.pi / 2 + s * Complex.I) * Complex.I)
        = Complex.exp (-(ρ * s)) * Complex.exp (ρ * (Real.pi / 2) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (ρ * s : ℂ) * Complex.I_mul_I
    have e2 : Complex.exp (-(ρ * (Real.pi / 2 + s * Complex.I)) * Complex.I)
        = Complex.exp (ρ * s) * Complex.exp (-(ρ * (Real.pi / 2) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -(ρ * s : ℂ) * Complex.I_mul_I
    have e3 : Complex.exp (-((r + ρ : ℝ) * s))
        = Complex.exp (-(r * s)) * Complex.exp (-(ρ * s)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e4 : Complex.exp (-((r - ρ : ℝ) * s))
        = Complex.exp (-(r * s)) * Complex.exp (ρ * s) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Complex.cos, Complex.sin, e1, e2, e3, e4]
    ring
  simp_rw [h1]
  have h2 := (tendsto_cexp_neg (add_pos_of_pos_of_nonneg (hρ.trans_le hr) hρ.le)).mul_const
    (Complex.exp (ρ * (Real.pi / 2) * Complex.I) * (α - β * Complex.I) / 2)
  rw [zero_mul] at h2
  split_ifs with h
  · -- the second exponential is constant
    subst h
    simpa using h2.add_const
      (Complex.exp (-(ρ * (Real.pi / 2) * Complex.I)) * (α + β * Complex.I) / 2)
  · have h3 := (tendsto_cexp_neg (sub_pos.2 (lt_of_le_of_ne hr h))).mul_const
      (Complex.exp (-(ρ * (Real.pi / 2) * Complex.I)) * (α + β * Complex.I) / 2)
    rw [zero_mul] at h3
    simpa using h2.add h3

/-- **Exponentials of different rates:** a sum of cosines and sines at different positive
frequencies and a constant, that vanishes at points `π/2 + i s` with `s → ∞`, is zero. -/
private lemma trig_eq_zero {ι : Type*} [Fintype ι] {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hinj : Function.Injective ρ) {α β : ι → ℝ} {a : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (h : ∀ n, ∑ i, ((α i : ℂ) * Complex.cos (ρ i * (Real.pi / 2 + s n * Complex.I))
      + β i * Complex.sin (ρ i * (Real.pi / 2 + s n * Complex.I))) + a = 0) :
    (∀ i, α i = 0 ∧ β i = 0) ∧ a = 0 := by
  classical
  have h0 : ∀ i, α i = 0 ∧ β i = 0 := by
    by_contra hne
    -- the largest frequency with a coefficient that is not zero
    set S : Finset ι := Finset.univ.filter fun i => ¬(α i = 0 ∧ β i = 0) with hS
    have hSn : S.Nonempty := by
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ i, fun h => hi h.1 h.2⟩⟩
    obtain ⟨i₁, hi₁, hmax⟩ := S.exists_max_image ρ hSn
    -- every summand times `e^{-ρ s}` with the largest `ρ`, for `s → ∞`
    have hterm : ∀ i ∈ Finset.univ, Tendsto (fun s : ℝ => Complex.exp (-(ρ i₁ * s))
        * (α i * Complex.cos (ρ i * (Real.pi / 2 + s * Complex.I))
          + β i * Complex.sin (ρ i * (Real.pi / 2 + s * Complex.I)))) atTop
        (𝓝 (if i = i₁ then Complex.exp (-(ρ i₁ * (Real.pi / 2) * Complex.I))
          * (α i₁ + β i₁ * Complex.I) / 2 else 0)) := by
      intro i _
      by_cases hiS : i ∈ S
      · have h1 := tendsto_term (hρ i) (hmax i hiS) (α i) (β i)
        by_cases hi : i = i₁
        · subst hi
          simpa using h1
        · simpa [hi, hinj.ne hi] using h1
      · have h1 : α i = 0 ∧ β i = 0 := by
          by_contra h2
          exact hiS (by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ i, h2⟩)
        have hi : i ≠ i₁ := fun h2 => hiS (h2 ▸ hi₁)
        simp [h1.1, h1.2, hi]
    have hsum := (tendsto_finsetSum _ hterm).add ((tendsto_cexp_neg (hρ i₁)).mul_const (a : ℂ))
    have h1 := tendsto_nhds_unique (hsum.comp hs) (tendsto_const_nhds.congr (f₁ := fun _ => 0)
      fun n => by
        simp only [Function.comp_apply]
        rw [← Finset.mul_sum, ← mul_add, h n, mul_zero])
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_mul, add_zero] at h1
    -- so `α + i β = 0` with real `α` and `β`
    have h2 : (α i₁ + β i₁ * Complex.I : ℂ) = 0 := by
      have h3 := Complex.exp_ne_zero (-(ρ i₁ * (Real.pi / 2) * Complex.I))
      rcases div_eq_zero_iff.1 h1 with h4 | h4
      · exact (mul_eq_zero.1 h4).resolve_left h3
      · norm_num at h4
    have h3 : α i₁ = 0 := by simpa using congrArg Complex.re h2
    have h4 : β i₁ = 0 := by simpa using congrArg Complex.im h2
    exact (Finset.mem_filter.1 hi₁).2 ⟨h3, h4⟩
  refine ⟨h0, ?_⟩
  have h1 := h 0
  simp only [(h0 _).1, (h0 _).2, Complex.ofReal_zero, zero_mul, add_zero, Finset.sum_const_zero,
    zero_add] at h1
  exact_mod_cast h1

/-- The numbers `s_N = arsinh ((2 N + 1) π / 2^n)`. -/
private noncomputable def sPole (n N : ℕ) : ℝ := Real.arsinh ((2 * N + 1) * Real.pi / 2 ^ n)

/-- `s_N → ∞`. -/
private lemma tendsto_sPole (n : ℕ) : Tendsto (sPole n) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) * Real.pi / 2 ^ n) atTop atTop := by
    refine Tendsto.atTop_div_const (by positivity) (Tendsto.atTop_mul_const Real.pi_pos ?_)
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h2 : Tendsto Real.arsinh atTop atTop :=
    Real.arsinh_strictMono.monotone.tendsto_atTop_atTop fun b =>
      ⟨Real.sinh b, (Real.arsinh_sinh b).ge⟩
  exact h2.comp h1

/-- The points `p_N = (π/2 + i s_N) / w`. -/
private noncomputable def pPole (w : ℝ) (n N : ℕ) : ℂ := (Real.pi / 2 + sPole n N * Complex.I) / w

/-- `w p_N = π/2 + i s_N`. -/
private lemma mul_pPole {w : ℝ} (hw : w ≠ 0) (n N : ℕ) :
    (w : ℂ) * pPole w n N = Real.pi / 2 + sPole n N * Complex.I := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  rw [pPole, mul_div_cancel₀ _ hw']

/-- **The poles:** `2^n cos (w p_N) = -(2 N + 1) π i`, so `ψ(2^n cos (w t))` has a pole at `p_N`. -/
private lemma den_pPole {w : ℝ} (hw : w ≠ 0) (n N : ℕ) :
    den n (Complex.cos (w * pPole w n N)) = 0 := by
  have h1 : Complex.cos (w * pPole w n N)
      = -(((2 * N + 1) * Real.pi / 2 ^ n : ℝ) : ℂ) * Complex.I := by
    rw [mul_pPole hw, add_comm, Complex.cos_add_pi_div_two, Complex.sin_mul_I,
      ← Complex.ofReal_sinh, sPole, Real.sinh_arsinh]
    ring
  have h2 : -(2 ^ n * Complex.cos (w * pPole w n N))
      = ((2 * N + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    rw [h1]
    push_cast
    field_simp
  rw [den, h2, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Odd.neg_one_pow ⟨N, rfl⟩]
  norm_num

/-- `sin (w p_N) = cosh s_N ≠ 0`. -/
private lemma sin_pPole {w : ℝ} (hw : w ≠ 0) (n N : ℕ) :
    Complex.sin (w * pPole w n N) ≠ 0 := by
  rw [mul_pPole hw, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I,
    ← Complex.ofReal_cosh]
  exact_mod_cast (Real.cosh_pos _).ne'

/-- The derivative `ż_j(t)` along the direction `η`, for complex `t`. -/
private noncomputable def zDir {ι m c : Type*} [Fintype ι] (ω : ι → ℝ) (η : PathWts ι m c) (j : m)
    (t : ℂ) : ℂ :=
  ∑ i, ((η.1.1 (Sum.inl i) j : ℂ) * Complex.cos (ω i * t)
    + η.1.1 (Sum.inr i) j * Complex.sin (ω i * t)) + η.1.2 j

/-- `zDir` is an entire function. -/
private lemma analyticAt_zDir {ι m c : Type*} [Fintype ι] (ω : ι → ℝ) (η : PathWts ι m c) (j : m)
    (t : ℂ) : AnalyticAt ℂ (zDir ω η j) t := by
  unfold zDir
  exact AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun i _ => by fun_prop) analyticAt_const

/-- At a real point `zDir` is the derivative of the argument of the first activation. -/
private lemma zDir_ofReal {ι m c : Type*} [Fintype ι] (ω : ι → ℝ) (η : PathWts ι m c) (j : m)
    (t : ℝ) : ((pathIn ω η t j : ℝ) : ℂ) = zDir ω η j t := by
  simp only [pathIn, timeEmb, zDir, Pi.add_apply, vecMul, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable {ι m c : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype c]

/-- **The special weights:** `z_j(t) = 2^j cos(ω_{i₀} t)` and `B_jk = 2^k`, without biases. The
hidden numbers `j` and the outputs `k` are numbered from `0`. -/
noncomputable def specialWts (i₀ : ι) : PathWts ι m c :=
  ((Matrix.of fun i j => Sum.elim (fun i => if i = i₀ then 2 ^ (Fintype.equivFin m j : ℕ) else 0)
      (fun _ => 0) i, 0),
    (Matrix.of fun _ k => 2 ^ (Fintype.equivFin c k : ℕ), 0))

/-- The first argument at the special weights: `z_j(t) = 2^j cos(ω_{i₀} t)`. -/
private lemma pathIn_specialWts (ω : ι → ℝ) (i₀ : ι) (t : ℝ) (j : m) :
    pathIn ω (specialWts i₀ : PathWts ι m c) t j
      = 2 ^ (Fintype.equivFin m j : ℕ) * Real.cos (ω i₀ * t) := by
  simp [pathIn, specialWts, timeEmb, vecMul, dotProduct, Fintype.sum_sum_type, mul_comm]

/-- The second argument at the special weights: `e_k(t) = 2^k e(t)` with `e = ∑_j ψ(z_j)`. -/
private lemma pathMid_specialWts (ω : ι → ℝ) (i₀ : ι) (t : ℝ) (k : c) :
    pathMid ω (specialWts i₀ : PathWts ι m c) t k = 2 ^ (Fintype.equivFin c k : ℕ)
      * ∑ j : m, silu (2 ^ (Fintype.equivFin m j : ℕ) * Real.cos (ω i₀ * t)) := by
  simp only [pathMid, Pi.add_apply, vecMul, dotProduct, pathIn_specialWts]
  simp [specialWts, ← Finset.sum_mul, mul_comm]

/-- The sum `e(t)` at a real point is `mid`. -/
private lemma mid_ofReal (w : ℝ) (t : ℝ) :
    ((∑ j : m, silu (2 ^ (Fintype.equivFin m j : ℕ) * Real.cos (w * t)) : ℝ) : ℂ)
      = mid w (fun j : m => (Fintype.equivFin m j : ℕ)) t := by
  unfold mid
  push_cast [silu_ofReal]
  rfl

/-- **The hypothesis for complex numbers:** output `k` of `φ̇ = φ X + x` at a real point `t`. -/
private lemma complex_identity {ω : ι → ℝ} {i₀ : ι} {η : PathWts ι m c} {X : Matrix c c ℝ}
    {x : c → ℝ} {t : ℝ} (h : pathwayDir ω (specialWts i₀ : PathWts ι m c) η t
      = pathway ω (specialWts i₀ : PathWts ι m c) t ᵥ* X + x) (k : c) :
    dpsi (Fintype.equivFin c k) (mid (ω i₀) (fun j : m => (Fintype.equivFin m j : ℕ)) t)
        * dmid (ω i₀) (fun j : m => (Fintype.equivFin m j : ℕ)) (Fintype.equivFin c k) (zDir ω η)
          (fun j => (η.2.1 j k : ℂ)) (η.2.2 k) t
      = ∑ l, psi (Fintype.equivFin c l) (mid (ω i₀) (fun j : m => (Fintype.equivFin m j : ℕ)) t)
          * (X l k : ℂ) + (x k : ℂ) := by
  have h1 := congrArg (fun r : ℝ => (r : ℂ)) (congrFun h k)
  simp only [pathwayDir, pathway, Pi.add_apply, vecMul, dotProduct, pathMid_specialWts,
    pathIn_specialWts] at h1
  have hcos : Complex.cos ((ω i₀ : ℂ) * (t : ℂ)) = ((Real.cos (ω i₀ * t) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hB : ∀ j, (specialWts i₀ : PathWts ι m c).2.1 j k = 2 ^ (Fintype.equivFin c k : ℕ) :=
    fun j => rfl
  simp only [hB] at h1
  rw [← mid_ofReal]
  simp only [dmid, hcos, ← siluDeriv_ofReal, ← silu_ofReal, ← zDir_ofReal]
  exact_mod_cast h1

/-- **Lemma 9 (i) and (ii) at the special weights,** on any interval: if `φ̇(t) = φ(t) X + x` for
all `t` in the interval, along a direction `η` of the weights and the biases, then `η`, `X` and `x`
vanish. For `η = 0` this says that `1, φ_1, …, φ_{d_c}` are linearly independent. -/
theorem eq_zero_of_specialWts [Nonempty m] [Nonempty c] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    (hinj : Function.Injective ω) (i₀ : ι) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {η : PathWts ι m c}
    {X : Matrix c c ℝ} {x : c → ℝ}
    (h : ∀ t ∈ Set.Ioo t₀ t₁, pathwayDir ω (specialWts i₀ : PathWts ι m c) η t
      = pathway ω (specialWts i₀ : PathWts ι m c) t ᵥ* X + x) :
    η = 0 ∧ X = 0 ∧ x = 0 := by
  -- the numbering of the hidden numbers and of the outputs
  set ν : m → ℕ := fun j => (Fintype.equivFin m j : ℕ) with hνdef
  set κ : c → ℕ := fun k => (Fintype.equivFin c k : ℕ) with hκdef
  have hν : Function.Injective ν := Fin.val_injective.comp (Fintype.equivFin m).injective
  have hκ : Function.Injective κ := Fin.val_injective.comp (Fintype.equivFin c).injective
  have hw : ω i₀ ≠ 0 := (hω i₀).ne'
  have hid : ∀ k : c, ∀ t : ℝ, t ∈ Set.Ioo t₀ t₁ → dpsi (κ k) (mid (ω i₀) ν t)
      * dmid (ω i₀) ν (κ k) (zDir ω η) (fun j => (η.2.1 j k : ℂ)) (η.2.2 k) t
      = ∑ l, psi (κ l) (mid (ω i₀) ν t) * (X l k : ℂ) + (x k : ℂ) :=
    fun k t hts => complex_identity (h t hts) k
  -- `ė_k` vanishes at points that accumulate at every pole of every `ψ(z_j)`
  have hfr : ∀ (j : m) (k : c) (N : ℕ), ∃ᶠ t in 𝓝[≠] pPole (ω i₀) (ν j) N, t ∈ dom (ω i₀) ν ∧
      dmid (ω i₀) ν (κ k) (zDir ω η) (fun j => (η.2.1 j k : ℂ)) (η.2.2 k) t = 0 :=
    fun j k N => (frequently_den_mid hw hν (den_pPole hw (ν j) N) (sin_pPole hw (ν j) N)
      (κ k)).mono fun t hts =>
        ⟨hts.1, dmid_eq_zero hκ k (analyticAt_zDir ω η) ht (hid k) hts.1 hts.2⟩
  obtain ⟨k₀⟩ := ‹Nonempty c›
  obtain ⟨j₀⟩ := ‹Nonempty m›
  -- so `ż_j` vanishes at all poles, and with the exponentials the first weights do not move
  have hA : ∀ j, (∀ i, η.1.1 (Sum.inl i) j = 0 ∧ η.1.1 (Sum.inr i) j = 0) ∧ η.1.2 j = 0 := by
    intro j
    refine trig_eq_zero (ρ := fun i => ω i / ω i₀) (fun i => div_pos (hω i) (hω i₀))
      (fun i i' hii => hinj ((div_left_inj₀ hw).1 hii)) (tendsto_sPole (ν j)) fun N => ?_
    have h1 := Z_eq_zero hν (analyticAt_zDir ω η) (den_pPole hw (ν j) N) (hfr j k₀ N)
    have h2 : ∀ i, (ω i : ℂ) * pPole (ω i₀) (ν j) N
        = ((ω i / ω i₀ : ℝ) : ℂ) * (Real.pi / 2 + sPole (ν j) N * Complex.I) := by
      intro i
      rw [pPole]
      push_cast
      ring
    simpa only [zDir, h2] using h1
  have hZ : ∀ j t, zDir ω η j t = 0 := by
    intro j t
    simp [zDir, (hA j).1, (hA j).2]
  -- the second weights and biases do not move
  have hB : ∀ j k, η.2.1 j k = 0 := by
    intro j k
    have h1 := B_eq_zero hν hZ (den_pPole hw (ν j) 0) (hfr j k 0)
    exact_mod_cast h1
  have hd : ∀ k t, dmid (ω i₀) ν (κ k) (zDir ω η) (fun j => (η.2.1 j k : ℂ)) (η.2.2 k) t
      = η.2.2 k := by
    intro k t
    simp [dmid, hZ, hB]
  have hb : ∀ k, η.2.2 k = 0 := by
    intro k
    obtain ⟨t, -, h1⟩ := (hfr j₀ k 0).exists
    rw [hd] at h1
    exact_mod_cast h1
  -- the functions `1, φ_1, …` are linearly independent
  have hX : ∀ k, (fun l => (X l k : ℂ)) = 0 ∧ (x k : ℂ) = 0 := by
    intro k
    refine X_eq_zero hw hν hκ (den_pPole hw (ν j₀) 0) (sin_pPole hw (ν j₀) 0) ht fun t hts => ?_
    rw [← hid k t hts, hd, hb]
    simp
  refine ⟨?_, ?_, ?_⟩
  · refine Prod.ext (Prod.ext ?_ (funext fun j => (hA j).2))
      (Prod.ext (Matrix.ext hB) (funext hb))
    ext i j
    rcases i with i | i
    · exact ((hA j).1 i).1
    · exact ((hA j).1 i).2
  · ext l k
    have h1 := congrFun (hX k).1 l
    simp only [Pi.zero_apply] at h1
    exact_mod_cast h1
  · funext k
    exact_mod_cast (hX k).2

end Diffusion
