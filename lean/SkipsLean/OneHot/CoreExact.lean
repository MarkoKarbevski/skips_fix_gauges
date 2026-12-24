import SkipsLean.OneHot.Defs

/-!
# The first attention block on one-hot inputs: no normalization, and `ε > 0`

Paper (extended abstract): the appendix on language models. The words are the rows `n` that the
first block reads, near one row `n₀`, and `j n` is what the skip adds: `0` without skips, `n` with
skips and no normalization, `N_ε⁻¹(n)` with skips and `ε > 0`. The value–output products of the
heads are nonzero matrices `P_i` with sum `1`. A direction moves the word `n` along `ν n`, for an
arbitrary function `ν`, and a row `h` of the output along `γ h`. The hypothesis `h1` is the
identity for a token with the word `n` that gives the weight `ω_i` in head `i` to a token with the
word `n'`, for several pairs `s` of tokens. The conclusion: `ν` and `γ` are linear, and the
direction is that of a change of basis `A` before the block and `Z` after it.
-/

namespace Skips

open Matrix Filter
open scoped Topology

/-! ### General lemmas: polynomials of degree at most two -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A polynomial of degree at most two with the zeros `0`, `δ`, `δ / 2` is zero. -/
private theorem poly2_cex {a b c : F} {δ : ℝ} (hδ : δ ≠ 0) (h0 : a = 0)
    (h1 : a + δ • b + δ ^ 2 • c = 0) (h2 : a + (δ / 2) • b + (δ / 2) ^ 2 • c = 0) :
    b = 0 ∧ c = 0 := by
  subst h0
  have e1 : (δ ^ 2 / 2) • c = 0 := by
    have : (δ ^ 2 / 2) • c
        = (0 + δ • b + δ ^ 2 • c) - (2 : ℝ) • (0 + (δ / 2) • b + (δ / 2) ^ 2 • c) := by module
    rw [this, h1, h2, smul_zero, sub_zero]
  have hc : c = 0 := (smul_eq_zero.1 e1).resolve_left (by positivity)
  subst hc
  refine ⟨(smul_eq_zero.1 (?_ : δ • b = 0)).resolve_left hδ, rfl⟩
  simpa using h1

/-- A polynomial of degree at most two that is `O(t³)` at `0` is zero. -/
private theorem poly2_bigO_cex {a b c : F} {K : ℝ}
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖a + t • b + t ^ 2 • c‖ ≤ K * t ^ 3) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  -- a continuous function that is bounded by `K t` for `0 < t ≤ 1` is zero at `0`
  have key : ∀ g : ℝ → F, Continuous g → (∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ ≤ K * t) → g 0 = 0 := by
    intro g hg hb
    have h1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (hg.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => K * t) ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hb t ht
      · have : Tendsto (fun t : ℝ => K * t) (𝓝 0) (𝓝 (K * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 h2
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h 1 ⟨one_pos, le_rfl⟩); linarith
  have ha : a = 0 := by
    have := key (fun t => a + t • b + t ^ 2 • c) (by fun_prop) fun t ht => (h t ht).trans (by
      have : t ^ 3 ≤ t := by
        calc t ^ 3 = t * t ^ 2 := by ring
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2) ht.1.le
          _ = t := mul_one t
      exact mul_le_mul_of_nonneg_left this hK)
    simpa using this
  subst ha
  have hb : b = 0 := by
    have := key (fun t => b + t • c) (by fun_prop) fun t ht => by
      have h3 := h t ht
      have e : (0 : F) + t • b + t ^ 2 • c = t • (b + t • c) := by module
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h3
      have h4 : t * ‖b + t • c‖ ≤ t * (K * t ^ 2) := by linarith [h3]
      refine (le_of_mul_le_mul_left h4 ht.1).trans (mul_le_mul_of_nonneg_left ?_ hK)
      nlinarith [ht.1, ht.2]
    simpa using this
  subst hb
  refine ⟨rfl, rfl, ?_⟩
  refine key (fun _ => c) continuous_const fun t ht => ?_
  have h3 := h t ht
  have e : (0 : F) + t • (0 : F) + t ^ 2 • c = t ^ 2 • c := by module
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 2)] at h3
  have h4 : t ^ 2 * ‖c‖ ≤ t ^ 2 * (K * t) := by linarith [h3]
  exact le_of_mul_le_mul_left h4 (pow_pos ht.1 2)

/-- An analytic function that is quadratic on every ray from `v₀` is quadratic near `v₀`. -/
private theorem quad_of_rays_cex {γ : E → F} {v₀ : E} (hγ : AnalyticAt ℝ γ v₀)
    (h : ∀ᶠ x in 𝓝 (0 : E), ∃ a b : F, ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      γ (v₀ + ω • x) = γ v₀ + ω • a + ω ^ 2 • b) :
    ∃ (c : F) (L : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F), (∀ x y, B x y = B y x) ∧
      ∀ᶠ v in 𝓝 v₀, γ v = c + L v + B v v := by
  obtain ⟨p, hp⟩ := hγ
  -- the first and the second Taylor coefficient
  set p1 : E →L[ℝ] F := continuousMultilinearCurryFin1 ℝ E F (p 1) with hp1
  set B0 : E →L[ℝ] E →L[ℝ] F :=
    ((continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (p 2).curryLeft with hB0
  have e1 : ∀ (t : ℝ) (x : E), p 1 (fun _ => t • x) = t • p1 x := by
    intro t x
    have := (p 1).map_smul_univ (fun _ => t) (fun _ => x)
    rw [this, Fin.prod_const, pow_one, hp1, continuousMultilinearCurryFin1_apply]
    congr 2
  have e2 : ∀ (t : ℝ) (x : E), p 2 (fun _ => t • x) = t ^ 2 • B0 x x := by
    intro t x
    have := (p 2).map_smul_univ (fun _ => t) (fun _ => x)
    rw [this, Fin.prod_const]
    congr 1
    show _ = (p 2).curryLeft x (Fin.snoc 0 x)
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hT : ∀ᶠ x in 𝓝 (0 : E), γ (v₀ + x) = γ v₀ + p1 x + B0 x x := by
    obtain ⟨K, hK⟩ := (hp.isBigO_sub_partialSum_pow 3).bound
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hK
    filter_upwards [h, Metric.ball_mem_nhds (0 : E) hr] with x ⟨a, b, hab⟩ hx
    have hq := poly2_bigO_cex (a := (0 : F)) (b := a - p1 x) (c := b - B0 x x)
      (K := K * ‖x‖ ^ 3) (fun t ht => by
        have htx : t • x ∈ Metric.ball (0 : E) r := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          rw [mem_ball_zero_iff] at hx
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
        have h3 := hb _ htx
        rw [hab t ⟨ht.1.le, ht.2⟩, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, hp.coeff_zero, e1, e2, norm_pow, norm_norm,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h3
        refine le_of_eq_of_le (congrArg norm ?_) (h3.trans (le_of_eq (by ring)))
        module)
    have h1 := hab 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul, one_smul, one_pow, one_smul] at h1
    rw [h1, sub_eq_zero.1 hq.2.1, sub_eq_zero.1 hq.2.2]
  -- symmetrize, and move the center to `0`
  set B : E →L[ℝ] E →L[ℝ] F := (1 / 2 : ℝ) • (B0 + B0.flip) with hB
  have hBs : ∀ x y, B x y = (1 / 2 : ℝ) • (B0 x y + B0 y x) := fun x y => rfl
  refine ⟨γ v₀ - p1 v₀ + B v₀ v₀, p1 - (2 : ℝ) • B v₀, B, ?_, ?_⟩
  · intro x y
    rw [hBs, hBs, add_comm]
  · have ht : Tendsto (fun v => v - v₀) (𝓝 v₀) (𝓝 (0 : E)) := by
      have : Continuous fun v : E => v - v₀ := by fun_prop
      simpa using this.tendsto v₀
    filter_upwards [ht.eventually hT] with v hv
    rw [add_sub_cancel] at hv
    rw [hv]
    show _ = γ v₀ - p1 v₀ + B v₀ v₀ + (p1 v - (2 : ℝ) • B v₀ v) + B v v
    simp only [hBs, map_sub, _root_.sub_apply]
    module

/-- A function that is differentiable at `x₀` and affine on every ray from `x₀` is affine near
`x₀`. -/
private theorem affine_of_rays_cex {f : E → F} {x₀ : E} (hf : DifferentiableAt ℝ f x₀)
    (h : ∀ᶠ x in 𝓝 (0 : E), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f (x₀ + t • x) - f x₀ = t • (f (x₀ + x) - f x₀)) :
    ∀ᶠ x in 𝓝 (0 : E), f (x₀ + x) = f x₀ + fderiv ℝ f x₀ x := by
  filter_upwards [h] with x hx
  have hl : HasDerivAt (fun t : ℝ => x₀ + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x₀
  have h1 : HasDerivAt (fun t : ℝ => f (x₀ + t • x)) (fderiv ℝ f x₀ x) 0 := by
    have hc := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf.hasFDerivAt hl (by simp)
    exact hc
  have h2 : HasDerivWithinAt (fun t : ℝ => f (x₀ + t • x)) (f (x₀ + x) - f x₀)
      (Set.Icc 0 1) 0 := by
    have h3 : HasDerivWithinAt (fun t : ℝ => f x₀ + t • (f (x₀ + x) - f x₀))
        (f (x₀ + x) - f x₀) (Set.Icc 0 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (f (x₀ + x) - f x₀)).const_add
        (f x₀)).hasDerivWithinAt
    refine h3.congr (fun t ht => ?_) (by simp)
    rw [← hx t ht]; abel
  have h4 := (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _
    h1.hasDerivWithinAt h2
  rw [h4]; abel

/-- The value of a symmetric bilinear map on a line. -/
private theorem bilin_expand_cex {B : E →L[ℝ] E →L[ℝ] F} (hB : ∀ x y, B x y = B y x) (w u : E)
    (ω : ℝ) : B (w + ω • u) (w + ω • u) = B w w + ω • ((2 : ℝ) • B w u) + ω ^ 2 • B u u := by
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, hB u w]
  module

/-- Collect the powers of `ω`. -/
private theorem collect_cex {c a₀ a₁ b₀ b₁ b₂ m₁ m₂ : F} {ω : ℝ}
    (h : c + (a₀ + ω • a₁) + (b₀ + ω • ((2 : ℝ) • b₁) + ω ^ 2 • b₂)
      = c + a₀ + b₀ + (ω • m₁ + ω ^ 2 • m₂)) :
    0 + ω • (a₁ + (2 : ℝ) • b₁ - m₁) + ω ^ 2 • (b₂ - m₂) = 0 := by
  rw [← sub_eq_zero] at h
  rw [zero_add]
  rw [← h]
  module

/-- A quadratic polynomial that vanishes near a point has zero coefficients. -/
private theorem quad_zero_cex {n₀ : E} {c : F} {M : E →ₗ[ℝ] F} {B : E →ₗ[ℝ] E →ₗ[ℝ] F}
    (hB : ∀ x y, B x y = B y x) (h : ∀ᶠ n in 𝓝 n₀, c + M n + B n n = 0) :
    c = 0 ∧ (∀ y, M y = 0) ∧ ∀ x y, B x y = 0 := by
  have hq : ∀ y, M y + (2 : ℝ) • B n₀ y = 0 ∧ B y y = 0 := by
    intro y
    have ht : Tendsto (fun t : ℝ => n₀ + t • y) (𝓝 0) (𝓝 n₀) := by
      have : Continuous fun t : ℝ => n₀ + t • y := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ht.eventually h)
    have hval : ∀ t ∈ Metric.ball (0 : ℝ) r,
        (c + M n₀ + B n₀ n₀) + t • (M y + (2 : ℝ) • B n₀ y) + t ^ 2 • B y y = 0 := by
      intro t htr
      rw [← hb t htr]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB y n₀]
      module
    refine poly2_cex (δ := r / 2) (by positivity) ?_ (hval (r / 2) ?_) (hval (r / 2 / 2) ?_)
    · simpa using hval 0 (Metric.mem_ball_self hr)
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hB0 : ∀ x y, B x y = 0 := by
    intro x y
    have h1 := (hq (x + y)).2
    simp only [map_add, LinearMap.add_apply, (hq x).2, (hq y).2, hB y x, zero_add,
      add_zero] at h1
    rw [← two_smul ℝ] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  have hM : ∀ y, M y = 0 := fun y => by simpa [hB0] using (hq y).1
  refine ⟨?_, hM, hB0⟩
  simpa [hB0, hM] using h.self_of_nhds

/-- An affine function that is constant near a point: the linear part vanishes. -/
private theorem lin_zero_cex {n₀ : E} {c : F} (M : E →ₗ[ℝ] F) (h : ∀ᶠ n in 𝓝 n₀, M n = c) :
    c = 0 ∧ ∀ y, M y = 0 := by
  have := quad_zero_cex (c := -c) (M := M) (B := 0) (fun _ _ => rfl) (n₀ := n₀) (by
    filter_upwards [h] with n hn
    simp [hn])
  exact ⟨neg_eq_zero.1 this.1, this.2.1⟩

end General

/-! ### The change of the scores -/

section Scores

variable {d : Type*} [Fintype d]

/-- If two functions are continuous at `x` and agree near `x` at the points that `P` does not send
to `0`, they agree at `x`. -/
private theorem dense_eq_cex {P : Matrix d d ℝ} (hP : P ≠ 0) {f g : (d → ℝ) → ℝ} {x : d → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, y ᵥ* P ≠ 0 → f y = g y) : f x = g x := by
  -- a direction `w` with `x P + t w P ≠ 0` for all `t > 0`
  obtain ⟨w, hw⟩ : ∃ w : d → ℝ, ∀ t : ℝ, 0 < t → (x + t • w) ᵥ* P ≠ 0 := by
    by_cases hx : x ᵥ* P = 0
    · obtain ⟨w, hw⟩ : ∃ w : d → ℝ, w ᵥ* P ≠ 0 := by
        by_contra hcon
        push Not at hcon
        classical
        refine hP (Matrix.ext fun a b => ?_)
        have := congrFun (hcon (Pi.single a 1)) b
        rwa [single_one_vecMul] at this
      refine ⟨w, fun t ht => ?_⟩
      rw [add_vecMul, smul_vecMul, hx, zero_add]
      exact smul_ne_zero ht.ne' hw
    · exact ⟨0, fun t _ => by rwa [smul_zero, add_zero]⟩
  have ht : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • w := by fun_prop
    have h0 := this.tendsto 0
    simp only [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht) ?_
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with t h1 h2
  exact h1 (hw t h2)

/-- `scoreChange` in terms of the difference of its values: the part that contains `n'` is
`(x Γ + n Γd) · n' + (n Γ) · x'`. -/
private theorem scoreChange_sub_cex (Γ Γd Γ0 Γd0 : Matrix d d ℝ) (n n' n'' x x' x'' : d → ℝ) :
    scoreChange Γ Γd Γ0 Γd0 n n' x x' - scoreChange Γ Γd Γ0 Γd0 n n'' x x''
      = (x ᵥ* Γ + n ᵥ* Γd) ⬝ᵥ (n' - n'') + (n ᵥ* Γ) ⬝ᵥ (x' - x'') := by
  simp only [scoreChange, add_dotProduct, dotProduct_sub]
  ring

private theorem scoreChange_continuousAt_cex (Γ Γd Γ0 Γd0 : Matrix d d ℝ) {n : d → ℝ}
    {ν : (d → ℝ) → d → ℝ} {a : (d → ℝ) → d → ℝ} {x : d → ℝ} (ha : ContinuousAt a x)
    (hν : ContinuousAt ν (a x)) :
    ContinuousAt (fun y => scoreChange Γ Γd Γ0 Γd0 n (a y) (ν n) (ν (a y))) x := by
  have h2 : ContinuousAt (fun y => ν (a y)) x := ContinuousAt.comp (f := a) hν ha
  have hF : Continuous fun q : (d → ℝ) × (d → ℝ) =>
      scoreChange Γ Γd Γ0 Γd0 n q.1 (ν n) q.2 := by
    simp only [scoreChange, dotProduct]
    fun_prop
  exact ContinuousAt.comp (f := fun y => (a y, ν (a y))) hF.continuousAt (ha.prodMk h2)

private theorem scoreChange_differentiableAt_cex (Γ Γd Γ0 Γd0 : Matrix d d ℝ) {n : d → ℝ}
    {ν : (d → ℝ) → d → ℝ} {a : (d → ℝ) → d → ℝ} {x : d → ℝ} (ha : DifferentiableAt ℝ a x)
    (hν : DifferentiableAt ℝ ν (a x)) :
    DifferentiableAt ℝ (fun y => scoreChange Γ Γd Γ0 Γd0 n (a y) (ν n) (ν (a y))) x := by
  have h2 : DifferentiableAt ℝ (fun y => ν (a y)) x := DifferentiableAt.comp (f := a) x hν ha
  have h1' := fun k => (differentiableAt_pi.1 ha) k
  have h2' := fun k => (differentiableAt_pi.1 h2) k
  simp only [scoreChange, dotProduct]
  fun_prop

/-- **`κ` is linear in `n' - n`:** if `κ(n, n') u = - B(u, u)` for `u = (n' - n) P`, `P ≠ 0`. -/
private theorem score_linear_cex {P Γ Γd Γ0 Γd0 : Matrix d d ℝ} (hP : P ≠ 0) {n₀ : d → ℝ}
    {ν : (d → ℝ) → d → ℝ} (hν : AnalyticAt ℝ ν n₀)
    {B : (d → ℝ) →L[ℝ] (d → ℝ) →L[ℝ] (d → ℝ)}
    (h : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      B ((p.2 - p.1) ᵥ* P) ((p.2 - p.1) ᵥ* P)
        = -(scoreChange Γ Γd Γ0 Γd0 p.1 p.2 (ν p.1) (ν p.2)) • ((p.2 - p.1) ᵥ* P)) :
    ∃ ℓ : (d → ℝ) →ₗ[ℝ] ℝ, ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      scoreChange Γ Γd Γ0 Γd0 p.1 p.2 (ν p.1) (ν p.2) = ℓ (p.2 - p.1) := by
  set K : (d → ℝ) → (d → ℝ) → ℝ := fun n n' => scoreChange Γ Γd Γ0 Γd0 n n' (ν n) (ν n') with hK
  -- a ball on which the identity holds and `ν` is continuous
  obtain ⟨r, hr, hb⟩ : ∃ r > 0, ∀ n ∈ Metric.ball n₀ r, ContinuousAt ν n ∧
      ∀ n' ∈ Metric.ball n₀ r,
        B ((n' - n) ᵥ* P) ((n' - n) ᵥ* P) = -(K n n') • ((n' - n) ᵥ* P) := by
    have h1 : ∀ᶠ n in 𝓝 n₀, ContinuousAt ν n :=
      hν.eventually_analyticAt.mono fun n hn => hn.continuousAt
    obtain ⟨r1, hr1, hb1⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨r2, hr2, hb2⟩ := Metric.eventually_nhds_iff_ball.1 h
    refine ⟨min r1 r2, lt_min hr1 hr2, fun n hn => ⟨hb1 n ?_, fun n' hn' => ?_⟩⟩
    · exact Metric.ball_subset_ball (min_le_left _ _) hn
    · refine hb2 (n, n') ?_
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball (min_le_right _ _) hn,
        Metric.ball_subset_ball (min_le_right _ _) hn'⟩
  have hn₀ : n₀ ∈ Metric.ball n₀ r := Metric.mem_ball_self hr
  have hKc : ∀ n, ∀ a : (d → ℝ) → d → ℝ, ∀ x, ContinuousAt a x → a x ∈ Metric.ball n₀ r →
      ContinuousAt (fun y => K n (a y)) x := fun n a x ha hx =>
    scoreChange_continuousAt_cex Γ Γd Γ0 Γd0 ha (hb _ hx).1
  have hopen : ∀ a : (d → ℝ) → d → ℝ, ∀ x, ContinuousAt a x → a x ∈ Metric.ball n₀ r →
      ∀ᶠ y in 𝓝 x, a y ∈ Metric.ball n₀ r := fun a x ha hx =>
    ha.eventually (Metric.isOpen_ball.mem_nhds hx)
  -- `κ(n, n + x)` does not depend on `n`
  have c1 : ∀ n x, n ∈ Metric.ball n₀ r → n + x ∈ Metric.ball n₀ r → n₀ + x ∈ Metric.ball n₀ r →
      K n (n + x) = K n₀ (n₀ + x) := by
    intro n x hn hnx hx
    have ha1 : ContinuousAt (fun y : d → ℝ => n + y) x := by fun_prop
    have ha2 : ContinuousAt (fun y : d → ℝ => n₀ + y) x := by fun_prop
    refine dense_eq_cex hP (f := fun y => K n (n + y)) (g := fun y => K n₀ (n₀ + y))
      (hKc n _ x ha1 hnx) (hKc n₀ _ x ha2 hx) ?_
    filter_upwards [hopen _ x ha1 hnx, hopen _ x ha2 hx] with y h1 h2 hy
    have e1 := (hb n hn).2 _ h1
    have e2 := (hb n₀ hn₀).2 _ h2
    rw [add_sub_cancel_left] at e1 e2
    have e3 := e1.symm.trans e2
    exact neg_injective (smul_left_injective ℝ hy e3)
  -- `κ(n₀, n₀ + x)` is homogeneous of degree one in `x`
  have hseg : ∀ x, n₀ + x ∈ Metric.ball n₀ r → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      n₀ + t • x ∈ Metric.ball n₀ r := by
    intro x hx t ht
    rw [mem_ball_iff_norm, add_sub_cancel_left] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  have c2 : ∀ x, n₀ + x ∈ Metric.ball n₀ r → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      K n₀ (n₀ + t • x) = t * K n₀ (n₀ + x) := by
    intro x hx t ht
    have ha1 : ContinuousAt (fun y : d → ℝ => n₀ + t • y) x := by fun_prop
    have ha2 : ContinuousAt (fun y : d → ℝ => n₀ + y) x := by fun_prop
    refine dense_eq_cex hP (f := fun y => K n₀ (n₀ + t • y)) (g := fun y => t * K n₀ (n₀ + y))
      (hKc n₀ _ x ha1 (hseg x hx t ⟨ht.1.le, ht.2⟩)) (continuousAt_const.mul (hKc n₀ _ x ha2 hx)) ?_
    filter_upwards [hopen _ x ha2 hx] with y h2 hy
    have e1 := (hb n₀ hn₀).2 _ (hseg y h2 t ⟨ht.1.le, ht.2⟩)
    have e2 := (hb n₀ hn₀).2 _ h2
    rw [add_sub_cancel_left] at e1 e2
    rw [smul_vecMul, map_smul, map_smul, _root_.smul_apply, e2] at e1
    have e3 : (t * (t * K n₀ (n₀ + y))) • (y ᵥ* P) = (t * K n₀ (n₀ + t • y)) • (y ᵥ* P) := by
      have := congrArg Neg.neg e1
      simp only [neg_smul, smul_neg, neg_neg, smul_smul, neg_mul] at this
      rw [this, mul_comm t]
    exact (mul_left_cancel₀ ht.1.ne' (smul_left_injective ℝ hy e3)).symm
  have c0 : K n₀ n₀ = 0 := by
    have := c2 0 (by simpa using hn₀) (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [smul_zero, add_zero] at this
    linarith
  -- so it is linear
  have hd : DifferentiableAt ℝ (K n₀) n₀ :=
    scoreChange_differentiableAt_cex Γ Γd Γ0 Γd0 (a := fun y => y) differentiableAt_id
      hν.differentiableAt
  have hlin := affine_of_rays_cex hd (by
    have hev : ∀ᶠ x in 𝓝 (0 : d → ℝ), n₀ + x ∈ Metric.ball n₀ r :=
      hopen (fun x => n₀ + x) 0 (by fun_prop) (by simpa using hn₀)
    filter_upwards [hev] with x hx t ht
    rw [c0, sub_zero, sub_zero, smul_eq_mul]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_smul, add_zero, c0, zero_mul]
    · exact c2 x hx t ⟨h0, ht.2⟩)
  refine ⟨(fderiv ℝ (K n₀) n₀).toLinearMap, ?_⟩
  have hc : Tendsto (fun p : (d → ℝ) × (d → ℝ) => p.2 - p.1) (𝓝 (n₀, n₀)) (𝓝 0) := by
    have : Continuous fun p : (d → ℝ) × (d → ℝ) => p.2 - p.1 := by fun_prop
    simpa using this.tendsto (n₀, n₀)
  have hc2 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ∈ Metric.ball n₀ r ∧ p.2 ∈ Metric.ball n₀ r := by
    have := (Metric.ball_mem_nhds n₀ hr)
    exact ((continuous_fst.tendsto (n₀, n₀)).eventually this).and
      ((continuous_snd.tendsto (n₀, n₀)).eventually this)
  have hc3 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), n₀ + (p.2 - p.1) ∈ Metric.ball n₀ r :=
    hc.eventually (hopen (fun x => n₀ + x) 0 (by fun_prop) (by simpa using hn₀))
  filter_upwards [hc.eventually hlin, hc2, hc3] with p h1 h2 h3
  have h4 := c1 p.1 (p.2 - p.1) h2.1 (by rw [add_sub_cancel]; exact h2.2) h3
  rw [add_sub_cancel, h1, c0, zero_add] at h4
  exact h4

/-- **`ν` is affine:** if `κ_i(n, n')` is linear in `n' - n` for all heads `i`. -/
private theorem words_affine_cex [DecidableEq d] {H : Type*} [Finite H]
    {Γ Γd Γ0 Γd0 : H → Matrix d d ℝ}
    (hK : ∀ y : d → ℝ, (∀ i, Γ i *ᵥ y = 0) → y = 0) {n₀ : d → ℝ}
    {ν : (d → ℝ) → d → ℝ} (hν : AnalyticAt ℝ ν n₀) {ℓ : H → (d → ℝ) →ₗ[ℝ] ℝ}
    (h : ∀ i, ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2) = ℓ i (p.2 - p.1)) :
    ∃ (g₀ : d → ℝ) (A : Matrix d d ℝ), ∀ᶠ n in 𝓝 n₀, ν n = g₀ + n ᵥ* A := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h)
  have hb' : ∀ n ∈ Metric.ball n₀ r, ∀ n' ∈ Metric.ball n₀ r, ∀ i,
      scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' (ν n) (ν n') = ℓ i (n' - n) :=
    fun n hn n' hn' => hb (n, n') (by rw [← ball_prod_same]; exact ⟨hn, hn'⟩)
  have hn₀ : n₀ ∈ Metric.ball n₀ r := Metric.mem_ball_self hr
  have hlin := affine_of_rays_cex hν.differentiableAt (by
    filter_upwards [Metric.ball_mem_nhds (0 : d → ℝ) hr] with x hx t ht
    rw [mem_ball_zero_iff] at hx
    have hx1 : n₀ + x ∈ Metric.ball n₀ r := by
      rwa [mem_ball_iff_norm, add_sub_cancel_left]
    have hx2 : n₀ + t • x ∈ Metric.ball n₀ r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
    refine sub_eq_zero.1 (hK _ fun i => ?_)
    set w := ν (n₀ + t • x) - ν n₀ - t • (ν (n₀ + x) - ν n₀) with hw
    -- `n Γ_i · w = 0` for all `n` near `n₀`
    have hz : ∀ᶠ n in 𝓝 n₀, (dotProductBilin ℝ ℝ).flip (Γ i *ᵥ w) n = (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds n₀ hr] with n hn
      show n ⬝ᵥ (Γ i *ᵥ w) = 0
      have e1 := scoreChange_sub_cex (Γ i) (Γd i) (Γ0 i) (Γd0 i) n (n₀ + t • x) n₀ (ν n)
        (ν (n₀ + t • x)) (ν n₀)
      have e2 := scoreChange_sub_cex (Γ i) (Γd i) (Γ0 i) (Γd0 i) n (n₀ + x) n₀ (ν n)
        (ν (n₀ + x)) (ν n₀)
      rw [hb' n hn _ hx2 i, hb' n hn _ hn₀ i, ← map_sub] at e1
      rw [hb' n hn _ hx1 i, hb' n hn _ hn₀ i, ← map_sub] at e2
      have a1 : n₀ + t • x - n - (n₀ - n) = t • x := by abel
      have a2 : n₀ + x - n - (n₀ - n) = x := by abel
      rw [a1, add_sub_cancel_left, map_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e1
      rw [a2, add_sub_cancel_left] at e2
      rw [dotProduct_mulVec, hw, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linear_combination t * e2 - e1
    have hz' := (lin_zero_cex _ hz).2
    exact dotProduct_eq_zero _ fun y => by rw [dotProduct_comm]; exact hz' y)
  set D : (d → ℝ) →ₗ[ℝ] (d → ℝ) := (fderiv ℝ ν n₀).toLinearMap with hD
  have hA : ∀ y, y ᵥ* (LinearMap.toMatrix' D)ᵀ = D y := fun y => by
    rw [vecMul_transpose, LinearMap.toMatrix'_mulVec]
  refine ⟨ν n₀ - D n₀, (LinearMap.toMatrix' D)ᵀ, ?_⟩
  have ht : Tendsto (fun v => v - n₀) (𝓝 n₀) (𝓝 (0 : d → ℝ)) := by
    have : Continuous fun v : d → ℝ => v - n₀ := by fun_prop
    simpa using this.tendsto n₀
  filter_upwards [ht.eventually hlin] with n hn
  rw [add_sub_cancel] at hn
  rw [hn, hA]
  show ν n₀ + D (n - n₀) = _
  rw [map_sub]; abel

/-- **The bilinear part of `κ`:** with `ν n = g₀ + n A`, `Γd = -(A Γ + Γ Aᵀ)`, and `κ` is
`g₀ Γ · (n' - n)`. -/
private theorem scores_compare_cex {Γ Γd Γ0 Γd0 A : Matrix d d ℝ} {g₀ n₀ : d → ℝ}
    {ν : (d → ℝ) → d → ℝ} (hν : ∀ᶠ n in 𝓝 n₀, ν n = g₀ + n ᵥ* A) {ℓ : (d → ℝ) →ₗ[ℝ] ℝ}
    (h : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      scoreChange Γ Γd Γ0 Γd0 p.1 p.2 (ν p.1) (ν p.2) = ℓ (p.2 - p.1)) :
    Γd = -(A * Γ + Γ * Aᵀ) ∧ ∀ z, (g₀ ᵥ* Γ) ⬝ᵥ z = ℓ z := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hb' : ∀ n ∈ Metric.ball n₀ r, ∀ n' ∈ Metric.ball n₀ r,
      scoreChange Γ Γd Γ0 Γd0 n n' (ν n) (ν n') = ℓ (n' - n) :=
    fun n hn n' hn' => hb (n, n') (by rw [← ball_prod_same]; exact ⟨hn, hn'⟩)
  have hn₀ : n₀ ∈ Metric.ball n₀ r := Metric.mem_ball_self hr
  -- the part that is linear in `n'`
  have h1 : ∀ᶠ n in 𝓝 n₀, ∀ z, n ⬝ᵥ ((A * Γ + Γ * Aᵀ + Γd) *ᵥ z) = ℓ z - (g₀ ᵥ* Γ) ⬝ᵥ z := by
    filter_upwards [Metric.ball_mem_nhds n₀ hr, hν] with n hn hνn z
    set M : (d → ℝ) →ₗ[ℝ] ℝ :=
      dotProductBilin ℝ ℝ (g₀ ᵥ* Γ + n ᵥ* (A * Γ + Γ * Aᵀ + Γd)) - ℓ with hM
    have hMz : ∀ z, M z = (g₀ ᵥ* Γ + n ᵥ* (A * Γ + Γ * Aᵀ + Γd)) ⬝ᵥ z - ℓ z := fun z => rfl
    have h2 : ∀ᶠ n' in 𝓝 n₀, M n' = M n₀ := by
      filter_upwards [Metric.ball_mem_nhds n₀ hr, hν] with n' hn' hνn'
      have e1 := scoreChange_sub_cex Γ Γd Γ0 Γd0 n n' n₀ (ν n) (ν n') (ν n₀)
      rw [hb' n hn n' hn', hb' n hn n₀ hn₀, ← map_sub, hνn, hνn', hν.self_of_nhds] at e1
      have a1 : n' - n - (n₀ - n) = n' - n₀ := by abel
      have a2 : g₀ + n' ᵥ* A - (g₀ + n₀ ᵥ* A) = (n' - n₀) ᵥ* A := by rw [sub_vecMul]; abel
      have a3 : (n ᵥ* Γ) ⬝ᵥ ((n' - n₀) ᵥ* A) = (n ᵥ* (Γ * Aᵀ)) ⬝ᵥ (n' - n₀) := by
        rw [← vecMul_vecMul, ← dotProduct_mulVec (n ᵥ* Γ), mulVec_transpose]
      rw [a1, a2, a3, add_vecMul, vecMul_vecMul] at e1
      rw [← sub_eq_zero, ← map_sub, hMz, e1]
      simp only [vecMul_add, add_dotProduct]
      ring
    have h3 := (lin_zero_cex M h2).2 z
    rw [hMz, add_dotProduct, ← dotProduct_mulVec n] at h3
    linarith
  have h4 : ∀ z, (∀ n, n ⬝ᵥ ((A * Γ + Γ * Aᵀ + Γd) *ᵥ z) = 0) ∧ (g₀ ᵥ* Γ) ⬝ᵥ z = ℓ z := by
    intro z
    have h5 := lin_zero_cex ((dotProductBilin ℝ ℝ).flip ((A * Γ + Γ * Aᵀ + Γd) *ᵥ z))
      (n₀ := n₀) (c := ℓ z - (g₀ ᵥ* Γ) ⬝ᵥ z) (h1.mono fun n hn => hn z)
    exact ⟨h5.2, (sub_eq_zero.1 h5.1).symm⟩
  refine ⟨?_, fun z => (h4 z).2⟩
  have h6 : A * Γ + Γ * Aᵀ + Γd = 0 := by
    classical
    refine Matrix.ext fun a b => ?_
    have := (h4 (Pi.single b 1)).1 (Pi.single a 1)
    simpa using this
  exact eq_neg_of_add_eq_zero_right h6

end Scores

/-! ### The identity `h1`, coefficient by coefficient in `ω` -/

section HeadsIdentity

variable {d H S : Type*} [Fintype d] [Fintype H]

/-- `headsChange` with the same `ω` in all heads. -/
private theorem headsChange_const_cex (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ) (ω : ℝ)
    (n n' x x' : d → ℝ) :
    headsChange P Cd Γ Γd Γ0 Γd0 (fun _ => ω) n n' x x'
      = ω • ∑ i, ((x' - x) ᵥ* P i + (n' - n) ᵥ* Cd i
          + scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x' • ((n' - n) ᵥ* P i))
        + ω ^ 2 • ∑ i, -(scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x')
          • ((n' - n) ᵥ* P i) := by
  rw [headsChange, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  module

/-- `headsChange` with `ω ≠ 0` in one head only. -/
private theorem headsChange_single_cex [DecidableEq H] (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ)
    (i : H) (ω : ℝ) (n n' x x' : d → ℝ) :
    headsChange P Cd Γ Γd Γ0 Γd0 (Pi.single i ω) n n' x x'
      = ω • ((x' - x) ᵥ* P i + (n' - n) ᵥ* Cd i
          + scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x' • ((n' - n) ᵥ* P i))
        + ω ^ 2 • -(scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x')
          • ((n' - n) ᵥ* P i) := by
  rw [headsChange, Fintype.sum_eq_single i]
  · rw [Pi.single_eq_same]; module
  · intro k hk
    rw [Pi.single_eq_of_ne hk]; module

/-- **`γ` is quadratic,** and the coefficients of `ω` and `ω²` for one head at a time. -/
private theorem heads_quadratic_cex [DecidableEq d] [DecidableEq H] {n₀ : d → ℝ}
    {φ ν γ : (d → ℝ) → d → ℝ} (hφ : ContinuousAt φ n₀) (hγ : AnalyticAt ℝ γ (φ n₀))
    {P : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1)
    {Cd : H → Matrix d d ℝ} {Γ Γd : S → H → Matrix d d ℝ} {Γ0 Γd0 : H → Matrix d d ℝ} (s₁ : S)
    (h1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) →
      γ (φ p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i))
        = γ (φ p.1) + headsChange P Cd (Γ s) (Γd s) Γ0 Γd0 ω p.1 p.2 (ν p.1) (ν p.2)) :
    ∃ (c : d → ℝ) (L : (d → ℝ) →L[ℝ] (d → ℝ)) (B : (d → ℝ) →L[ℝ] (d → ℝ) →L[ℝ] (d → ℝ)),
      (∀ x y, B x y = B y x) ∧ (∀ᶠ v in 𝓝 (φ n₀), γ v = c + L v + B v v) ∧
      ∀ s i, ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
        B ((p.2 - p.1) ᵥ* P i) ((p.2 - p.1) ᵥ* P i)
          = -(scoreChange (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2))
              • ((p.2 - p.1) ᵥ* P i) ∧
        L ((p.2 - p.1) ᵥ* P i) + (2 : ℝ) • B (φ p.1) ((p.2 - p.1) ᵥ* P i)
          = (ν p.2 - ν p.1) ᵥ* P i + (p.2 - p.1) ᵥ* Cd i
            + scoreChange (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2)
              • ((p.2 - p.1) ᵥ* P i) := by
  -- all `ω_i` equal: `γ` is quadratic on every ray from `φ n₀`
  obtain ⟨c, L, B, hBs, hq⟩ := quad_of_rays_cex hγ (by
    have ht : Tendsto (fun x : d → ℝ => (n₀, n₀ + x)) (𝓝 0) (𝓝 (n₀, n₀)) := by
      have : Continuous fun x : d → ℝ => (n₀, n₀ + x) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ht.eventually h1] with x hx
    refine ⟨∑ i, ((ν (n₀ + x) - ν n₀) ᵥ* P i + x ᵥ* Cd i
        + scoreChange (Γ s₁ i) (Γd s₁ i) (Γ0 i) (Γd0 i) n₀ (n₀ + x) (ν n₀) (ν (n₀ + x))
          • (x ᵥ* P i)),
      ∑ i, -(scoreChange (Γ s₁ i) (Γd s₁ i) (Γ0 i) (Γd0 i) n₀ (n₀ + x) (ν n₀) (ν (n₀ + x)))
        • (x ᵥ* P i), fun ω hω => ?_⟩
    have h2 := hx s₁ (fun _ => ω) fun _ => hω
    rw [headsChange_const_cex, ← Finset.smul_sum, ← Matrix.vecMul_sum, hP1, vecMul_one] at h2
    simp only [add_sub_cancel_left] at h2
    rw [h2, ← add_assoc])
  refine ⟨c, L, B, hBs, hq, fun s i => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hq
  -- `φ n` is near `φ n₀` and `(n' - n) P_i` is small
  have a1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), ‖φ p.1 - φ n₀‖ < r / 2 := by
    have h2 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => ‖φ p.1 - φ n₀‖) (n₀, n₀) :=
      ((ContinuousAt.comp (f := Prod.fst) (x := (n₀, n₀)) hφ continuousAt_fst).sub
        continuousAt_const).norm
    refine h2.eventually (gt_mem_nhds ?_)
    simpa using hr
  have a2 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), ‖(p.2 - p.1) ᵥ* P i‖ < r / 2 := by
    have h2 : Continuous fun p : (d → ℝ) × (d → ℝ) => ‖(p.2 - p.1) ᵥ* P i‖ :=
      ((Matrix.vecMulLinear (P i)).continuous_of_finiteDimensional.comp
        (continuous_snd.sub continuous_fst)).norm
    refine h2.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using hr
  filter_upwards [h1, a1, a2] with p h2 h3 h4
  set u := (p.2 - p.1) ᵥ* P i with hu
  set K := scoreChange (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2) with hK
  have hmem : ∀ ω ∈ Set.Icc (0 : ℝ) 1, φ p.1 + ω • u ∈ Metric.ball (φ n₀) r := by
    intro ω hω
    rw [mem_ball_iff_norm]
    calc ‖φ p.1 + ω • u - φ n₀‖ = ‖(φ p.1 - φ n₀) + ω • u‖ := by congr 1; abel
      _ ≤ ‖φ p.1 - φ n₀‖ + ‖ω • u‖ := norm_add_le _ _
      _ ≤ ‖φ p.1 - φ n₀‖ + ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
          exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hω.2)
      _ < r := by linarith
  -- the identity in `ω`
  have hω : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      (0 : d → ℝ) + ω • (L u + (2 : ℝ) • B (φ p.1) u
          - ((ν p.2 - ν p.1) ᵥ* P i + (p.2 - p.1) ᵥ* Cd i + K • u))
        + ω ^ 2 • (B u u - -K • u) = 0 := by
    intro ω hω
    have h5 := h2 s (Pi.single i ω) (fun k => by
      by_cases hk : k = i
      · subst hk; rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk]; exact ⟨le_rfl, zero_le_one⟩)
    rw [headsChange_single_cex, Fintype.sum_eq_single i (fun k hk => by
      rw [Pi.single_eq_of_ne hk, zero_smul]), Pi.single_eq_same, ← hu, ← hK,
      hb _ (hmem ω hω), hb (φ p.1) (by simpa using hmem 0 ⟨le_rfl, zero_le_one⟩)] at h5
    rw [bilin_expand_cex hBs, map_add, map_smul] at h5
    exact collect_cex h5
  have h6 := poly2_cex (δ := 1) one_ne_zero rfl (hω 1 ⟨zero_le_one, le_rfl⟩)
    (hω (1 / 2) ⟨by norm_num, by norm_num⟩)
  exact ⟨sub_eq_zero.1 h6.2, sub_eq_zero.1 h6.1⟩

end HeadsIdentity

/-! ### The skip `N_ε⁻¹` with `ε > 0`: from the ball to the sphere -/

section Ball

variable {d : Type*} [Fintype d]

/-- `|n|² / d` along a line. -/
private theorem dot_line_cex (n y : d → ℝ) (t : ℝ) :
    (n + t • y) ⬝ᵥ (n + t • y) = n ⬝ᵥ n + 2 * t * (n ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ y) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y n]
  ring

/-- The number under the root is positive in the ball. -/
private theorem ball_pos_cex {ε : ℝ} (hε : 0 < ε) {n : d → ℝ}
    (hn : n ⬝ᵥ n < (Fintype.card d : ℝ)) :
    0 < (Fintype.card d : ℝ) ∧ 0 < 1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ) ∧
      0 < ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ)) := by
  have hD : 0 < (Fintype.card d : ℝ) :=
    (Finset.sum_nonneg fun j _ => mul_self_nonneg (n j)).trans_lt hn
  have h1 : 0 < 1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ) := by
    rw [sub_pos, div_lt_one hD]; exact hn
  exact ⟨hD, h1, div_pos hε h1⟩

/-- `√` is analytic at a positive number. -/
private theorem analyticAt_sqrt_cex {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

/-- `n ↦ a(n) · b(n)` is analytic. -/
private theorem analyticAt_dot_cex {a b : (d → ℝ) → d → ℝ} {n : d → ℝ} (ha : AnalyticAt ℝ a n)
    (hb : AnalyticAt ℝ b n) : AnalyticAt ℝ (fun m => a m ⬝ᵥ b m) n := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (analyticAt_pi_iff.1 ha k).fun_mul (analyticAt_pi_iff.1 hb k)

/-- `ρ(n) = √(ε / (1 - |n|² / d))` is analytic in the ball. -/
private theorem analyticAt_rho_cex {ε : ℝ} (hε : 0 < ε) {n : d → ℝ}
    (hn : n ⬝ᵥ n < (Fintype.card d : ℝ)) :
    AnalyticAt ℝ (fun m : d → ℝ => Real.sqrt (ε / (1 - (m ⬝ᵥ m) / (Fintype.card d : ℝ)))) n := by
  obtain ⟨-, h1, h2⟩ := ball_pos_cex hε hn
  have h3 : AnalyticAt ℝ (fun m : d → ℝ => ε / (1 - (m ⬝ᵥ m) / (Fintype.card d : ℝ))) n :=
    analyticAt_const.fun_div (analyticAt_const.fun_sub
      ((analyticAt_dot_cex analyticAt_id analyticAt_id).fun_div analyticAt_const
        (ball_pos_cex hε hn).1.ne')) h1.ne'
  exact AnalyticAt.comp (g := Real.sqrt) (analyticAt_sqrt_cex h2) h3

private theorem analyticAt_rmsInv_cex {ε : ℝ} (hε : 0 < ε) {n : d → ℝ}
    (hn : n ⬝ᵥ n < (Fintype.card d : ℝ)) : AnalyticAt ℝ (rmsInv ε : (d → ℝ) → d → ℝ) n :=
  (analyticAt_rho_cex hε hn).fun_smul analyticAt_id

/-- The derivative of `N_ε⁻¹`: `y ↦ ρ y + ρ³ (n · y) / (d ε) n`. -/
private theorem fderiv_rmsInv_cex {ε : ℝ} (hε : 0 < ε) {n : d → ℝ}
    (hn : n ⬝ᵥ n < (Fintype.card d : ℝ)) (y : d → ℝ) :
    fderiv ℝ (rmsInv ε) n y
      = Real.sqrt (ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ))) • y
        + (Real.sqrt (ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ))) ^ 3 * (n ⬝ᵥ y)
            / ((Fintype.card d : ℝ) * ε)) • n := by
  obtain ⟨hD, h1, h2⟩ := ball_pos_cex hε hn
  set D : ℝ := (Fintype.card d : ℝ) with hDdef
  set q : ℝ := n ⬝ᵥ n with hq
  have hl : HasDerivAt (fun t : ℝ => n + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add n
  have e1 : HasDerivAt (fun t : ℝ => rmsInv ε (n + t • y)) (fderiv ℝ (rmsInv ε) n y) 0 := by
    have hc := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (analyticAt_rmsInv_cex hε hn).differentiableAt.hasFDerivAt hl (by simp)
    exact hc
  -- the same derivative, by the chain rule on `ℝ`
  have a1 : HasDerivAt (fun t : ℝ => q + 2 * t * (n ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ y))
      (2 * (n ⬝ᵥ y)) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (n ⬝ᵥ y)).const_add q).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (y ⬝ᵥ y))
    simpa using this
  have a2 : HasDerivAt
      (fun t : ℝ => ε / (1 - (q + 2 * t * (n ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ y)) / D))
      (ε * (2 * (n ⬝ᵥ y) / D) / (1 - q / D) ^ 2) 0 := by
    have h3 := (hasDerivAt_const (0 : ℝ) ε).fun_div ((a1.div_const D).const_sub 1)
      (by simpa using h1.ne')
    refine h3.congr_deriv ?_
    simp
  have a3 := a2.sqrt (by simpa using h2.ne')
  have a4 := a3.fun_smul hl
  have e2 : (fun t : ℝ => rmsInv ε (n + t • y))
      = fun t : ℝ => Real.sqrt (ε / (1 - (q + 2 * t * (n ⬝ᵥ y) + t ^ 2 * (y ⬝ᵥ y)) / D))
          • (n + t • y) := by
    funext t
    rw [rmsInv, dot_line_cex]
  rw [e2] at e1
  rw [e1.unique a4]
  have b0 : q + 2 * 0 * (n ⬝ᵥ y) + 0 ^ 2 * (y ⬝ᵥ y) = q := by ring
  rw [b0, zero_smul, add_zero]
  congr 2
  -- `ρ² = ε / (1 - q / D)`
  set ρ := Real.sqrt (ε / (1 - q / D)) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 h2
  have hρ2 : ρ ^ 2 = ε / (1 - q / D) := Real.sq_sqrt h2.le
  have hw : 1 - q / D = ε / ρ ^ 2 := by rw [hρ2]; field_simp
  rw [hw]
  field_simp

/-- Two continuous functions that agree at small `s > 0` agree at `0`. -/
private theorem eq_at_zero_cex {F : Type*} [TopologicalSpace F] [T2Space F] {f g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s = g s) : f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) h

end Ball

/-! ### The skip `N_ε⁻¹`: the identity on the ball gives `g₀ = 0`, `B = 0`, `L = A` -/

section Sphere

/-- Multiply the identity at `ρ = 1 / s` by `s³`. -/
private theorem mul_s3_cex {F : Type*} [AddCommGroup F] [Module ℝ F] {c l b g a k x : F}
    {s t p e : ℝ} (hs : s ≠ 0)
    (h : c + (s⁻¹ + 1) • t • l + (s⁻¹ + 1) ^ 2 • t ^ 2 • b
      = (s⁻¹ + 1) • (g + t • a) + t • k + (s⁻¹ ^ 3 * p / e) • t • x) :
    s ^ 3 • c + (s ^ 2 + s ^ 3) • t • l + (s * (1 + s) ^ 2) • t ^ 2 • b
      = (s ^ 2 + s ^ 3) • (g + t • a) + s ^ 3 • t • k + (p / e) • t • x := by
  have e1 : s ^ 2 + s ^ 3 = s ^ 3 * (s⁻¹ + 1) := by field_simp
  have e2 : s * (1 + s) ^ 2 = s ^ 3 * (s⁻¹ + 1) ^ 2 := by field_simp
  have e3 : p / e = s ^ 3 * (s⁻¹ ^ 3 * p / e) := by field_simp
  have h2 := congrArg (s ^ 3 • ·) h
  simp only [smul_add _ (_ + _), smul_add _ (_ • _ : F), smul_smul (s ^ 3)] at h2
  rw [e1, e2, e3]
  simp only [smul_add, smul_smul, mul_assoc] at h2 ⊢
  exact h2

/-- Multiply the identity at `ρ = 1 / s` by `s²`, when the terms of order `ρ³` are `0`. -/
private theorem mul_s2_cex {F : Type*} [AddCommGroup F] [Module ℝ F] {c l b a k : F}
    {s t : ℝ} (hs : s ≠ 0)
    (h : c + (s⁻¹ + 1) • t • l + (s⁻¹ + 1) ^ 2 • t ^ 2 • b = (s⁻¹ + 1) • t • a + t • k) :
    s ^ 2 • c + (s + s ^ 2) • t • l + (1 + s) ^ 2 • t ^ 2 • b
      = (s + s ^ 2) • t • a + s ^ 2 • t • k := by
  have e1 : s + s ^ 2 = s ^ 2 * (s⁻¹ + 1) := by field_simp
  have e2 : (1 + s) ^ 2 = s ^ 2 * (s⁻¹ + 1) ^ 2 := by field_simp
  have h2 := congrArg (s ^ 2 • ·) h
  rw [e1, e2]
  simp only [smul_add, smul_smul, mul_assoc] at h2 ⊢
  exact h2

/-- Multiply the identity at `ρ = 1 / s` by `s`, when the terms of order `ρ²` are `0` too. -/
private theorem mul_s1_cex {F : Type*} [AddCommGroup F] [Module ℝ F] {c l a k : F}
    {s t : ℝ} (hs : s ≠ 0)
    (h : c + (s⁻¹ + 1) • t • l = (s⁻¹ + 1) • t • a + t • k) :
    s • c + (1 + s) • t • l = (1 + s) • t • a + s • t • k := by
  have e1 : 1 + s = s * (s⁻¹ + 1) := by field_simp
  have h2 := congrArg (s • ·) h
  rw [e1]
  simp only [smul_add, smul_smul, mul_assoc] at h2 ⊢
  exact h2

variable {d : Type*} [Fintype d]

/-- The identity `h0` for `j = N_ε⁻¹`, near one row, holds in the whole ball. -/
private theorem ball_identity_cex {ε : ℝ} (hε : 0 < ε) {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ < (Fintype.card d : ℝ)) {c g₀ : d → ℝ} {L : (d → ℝ) →L[ℝ] (d → ℝ)}
    {B : (d → ℝ) →L[ℝ] (d → ℝ) →L[ℝ] (d → ℝ)} {A C : Matrix d d ℝ}
    (h : ∀ᶠ n in 𝓝 n₀, c + L (rmsInv ε n + n) + B (rmsInv ε n + n) (rmsInv ε n + n)
      = fderiv ℝ (rmsInv ε) n (g₀ + n ᵥ* A) + (g₀ + n ᵥ* A) + n ᵥ* C) {n : d → ℝ}
    (hn : n ⬝ᵥ n < (Fintype.card d : ℝ)) {ρ : ℝ}
    (hρ : ρ = Real.sqrt (ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ)))) :
    c + (ρ + 1) • L n + (ρ + 1) ^ 2 • B n n
      = (ρ + 1) • (g₀ + n ᵥ* A) + n ᵥ* C
        + (ρ ^ 3 * (n ⬝ᵥ (g₀ + n ᵥ* A)) / ((Fintype.card d : ℝ) * ε)) • n := by
  set R : (d → ℝ) → ℝ :=
    fun m => Real.sqrt (ε / (1 - (m ⬝ᵥ m) / (Fintype.card d : ℝ))) with hR
  set G : (d → ℝ) → d → ℝ := fun m =>
    c + (R m + 1) • L m + (R m + 1) ^ 2 • B m m
      - ((R m + 1) • (g₀ + m ᵥ* A) + m ᵥ* C
        + (R m ^ 3 * (m ⬝ᵥ (g₀ + m ᵥ* A)) / ((Fintype.card d : ℝ) * ε)) • m) with hG
  set U : Set (d → ℝ) := {m | m ⬝ᵥ m < (Fintype.card d : ℝ)} with hU
  -- `G` is analytic in the ball
  have hGa : AnalyticOnNhd ℝ G U := by
    intro m hm
    have a0 : AnalyticAt ℝ R m := analyticAt_rho_cex hε hm
    have a1 : ∀ M : Matrix d d ℝ, AnalyticAt ℝ (fun m : d → ℝ => m ᵥ* M) m := fun M =>
      (LinearMap.toContinuousLinearMap (Matrix.vecMulLinear M)).analyticAt m
    have a2 : AnalyticAt ℝ (fun m => L m) m := L.analyticAt m
    have a3 : AnalyticAt ℝ (fun m => B m m) m :=
      AnalyticAt.comp (g := fun p : (d → ℝ) × (d → ℝ) => B p.1 p.2) (f := fun m => (m, m))
        (B.analyticAt_bilinear (m, m)) (analyticAt_id.prod analyticAt_id)
    have a4 : AnalyticAt ℝ (fun m => g₀ + m ᵥ* A) m := analyticAt_const.fun_add (a1 A)
    have a5 : AnalyticAt ℝ (fun m => R m + 1) m := a0.fun_add analyticAt_const
    have a6 : AnalyticAt ℝ (fun m : d → ℝ => m) m := analyticAt_id
    exact ((analyticAt_const.fun_add (a5.fun_smul a2)).fun_add ((a5.fun_pow 2).fun_smul a3)).fun_sub
      (((a5.fun_smul a4).fun_add (a1 C)).fun_add
        ((((a0.fun_pow 3).fun_mul (analyticAt_dot_cex a6 a4)).fun_div analyticAt_const
          (mul_pos (ball_pos_cex hε hn₀).1 hε).ne').fun_smul a6))
  -- the ball is connected
  have hUc : IsPreconnected U := by
    have hstar : StarConvex ℝ (0 : d → ℝ) U := by
      rw [starConvex_zero_iff]
      intro m hm t ht0 ht1
      show (t • m) ⬝ᵥ (t • m) < _
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have h0 : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun j _ => mul_self_nonneg (m j)
      exact (mul_le_of_le_one_left h0 (by nlinarith)).trans_lt hm
    have h0U : (0 : d → ℝ) ∈ U := by
      show (0 : d → ℝ) ⬝ᵥ 0 < _
      rw [zero_dotProduct]; exact (ball_pos_cex hε hn₀).1
    exact (hstar.isPathConnected h0U).isConnected.isPreconnected
  -- near `n₀` it vanishes by `h`
  have hGz : G =ᶠ[𝓝 n₀] 0 := by
    have hUo : IsOpen U := by
      have : Continuous fun m : d → ℝ => m ⬝ᵥ m := by
        simp only [dotProduct]; fun_prop
      exact isOpen_lt this continuous_const
    filter_upwards [h, hUo.mem_nhds hn₀] with m hm hmU
    have e1 : rmsInv ε m + m = (R m + 1) • m := by rw [rmsInv, add_smul, one_smul]
    rw [e1, fderiv_rmsInv_cex hε hmU] at hm
    show G m = 0
    have e2 : B ((R m + 1) • m) ((R m + 1) • m) = (R m + 1) ^ 2 • B m m := by
      rw [map_smul, map_smul, _root_.smul_apply, smul_smul, pow_two]
    rw [map_smul, e2] at hm
    rw [hG]
    show c + (R m + 1) • L m + (R m + 1) ^ 2 • B m m - _ = 0
    rw [hm, sub_eq_zero, add_smul, one_smul]
    abel
  have hz := hGa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hn₀ hGz hn
  rw [hρ]
  exact sub_eq_zero.1 hz

/-- **The case `j = N_ε⁻¹`:** as `|n|² → d`, the terms of order `ρ³`, `ρ²` and `ρ` give `g₀ = 0` and
`A` antisymmetric, `B = 0`, and `L = A`. -/
private theorem ball_core_cex {ε : ℝ} (hε : 0 < ε) {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ < (Fintype.card d : ℝ)) {c g₀ : d → ℝ} {L : (d → ℝ) →L[ℝ] (d → ℝ)}
    {B : (d → ℝ) →L[ℝ] (d → ℝ) →L[ℝ] (d → ℝ)} (hBs : ∀ x y, B x y = B y x) {A C : Matrix d d ℝ}
    (h : ∀ᶠ n in 𝓝 n₀, c + L (rmsInv ε n + n) + B (rmsInv ε n + n) (rmsInv ε n + n)
      = fderiv ℝ (rmsInv ε) n (g₀ + n ᵥ* A) + (g₀ + n ᵥ* A) + n ᵥ* C) :
    g₀ = 0 ∧ c = 0 ∧ (∀ x y, B x y = 0) ∧ ∀ y, L y = y ᵥ* A := by
  have hD := (ball_pos_cex hε hn₀).1
  set D : ℝ := (Fintype.card d : ℝ) with hDdef
  set τ : ℝ → ℝ := fun s => Real.sqrt (1 - ε * s ^ 2) with hτ
  have hτc : Continuous τ := by fun_prop
  have hτ0 : τ 0 = 1 := by simp [hτ]
  -- the identity at `n = τ ξ` with `ξ` on the sphere, where `ρ = 1 / s`
  have hs : ∀ ξ : d → ℝ, ξ ⬝ᵥ ξ = D → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ≠ 0 ∧ c + (s⁻¹ + 1) • τ s • L ξ + (s⁻¹ + 1) ^ 2 • τ s ^ 2 • B ξ ξ
        = (s⁻¹ + 1) • (g₀ + τ s • (ξ ᵥ* A)) + τ s • (ξ ᵥ* C)
          + (s⁻¹ ^ 3 * (τ s * (ξ ⬝ᵥ g₀) + τ s ^ 2 * (ξ ⬝ᵥ (ξ ᵥ* A))) / (D * ε)) • τ s • ξ := by
    intro ξ hξ
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < 1 - ε * s ^ 2 := by
      have h2 : Continuous fun s : ℝ => 1 - ε * s ^ 2 := by fun_prop
      exact ((h2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with s h3 (h4 : 0 < s)
    refine ⟨h4.ne', ?_⟩
    have h5 : τ s ^ 2 = 1 - ε * s ^ 2 := Real.sq_sqrt h3.le
    have h6 : (τ s • ξ) ⬝ᵥ (τ s • ξ) = (1 - ε * s ^ 2) * D := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, h5,
        hξ]
    have h7 : (τ s • ξ) ⬝ᵥ (τ s • ξ) < D := by
      rw [h6]
      have : 0 < ε * s ^ 2 * D := by positivity
      linarith
    have h8 : s⁻¹ = Real.sqrt (ε / (1 - ((τ s • ξ) ⬝ᵥ (τ s • ξ)) / D)) := by
      rw [h6, mul_div_assoc, div_self hD.ne', mul_one, sub_sub_cancel]
      have : ε / (ε * s ^ 2) = s⁻¹ ^ 2 := by field_simp
      rw [this, Real.sqrt_sq (inv_nonneg.2 h4.le)]
    have h9 := ball_identity_cex hε hn₀ h h7 h8
    rw [map_smul, map_smul, map_smul, _root_.smul_apply, smul_smul (τ s) (τ s), ← pow_two,
      smul_vecMul, smul_vecMul, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc (τ s) (τ s), ← pow_two] at h9
    exact h9
  have hne : ∀ ξ : d → ℝ, ξ ⬝ᵥ ξ = D → ξ ≠ 0 := by
    rintro ξ hξ rfl
    rw [zero_dotProduct] at hξ
    exact hD.ne hξ
  -- every row but `0` is a multiple of a row of the sphere
  have hscale : ∀ y : d → ℝ, y ≠ 0 → ∃ k : ℝ, k ≠ 0 ∧ (k • y) ⬝ᵥ (k • y) = D := by
    intro y hy
    have h1 : 0 < y ⬝ᵥ y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (y j))
        fun h => hy (dotProduct_self_eq_zero.1 h.symm)
    refine ⟨Real.sqrt (D / (y ⬝ᵥ y)), (Real.sqrt_pos.2 (div_pos hD h1)).ne', ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (div_pos hD h1).le, div_mul_cancel₀ _ h1.ne']
  -- order `ρ³`
  have o3 : ∀ ξ : d → ℝ, ξ ⬝ᵥ ξ = D → ξ ⬝ᵥ g₀ + ξ ⬝ᵥ (ξ ᵥ* A) = 0 := by
    intro ξ hξ
    have h1 := eq_at_zero_cex
      (f := fun s => s ^ 3 • c + (s ^ 2 + s ^ 3) • τ s • L ξ + (s * (1 + s) ^ 2) • τ s ^ 2 • B ξ ξ)
      (g := fun s => (s ^ 2 + s ^ 3) • (g₀ + τ s • (ξ ᵥ* A)) + s ^ 3 • τ s • (ξ ᵥ* C)
        + ((τ s * (ξ ⬝ᵥ g₀) + τ s ^ 2 * (ξ ⬝ᵥ (ξ ᵥ* A))) / (D * ε)) • τ s • ξ)
      (by fun_prop) (by fun_prop) ((hs ξ hξ).mono fun s h => mul_s3_cex h.1 h.2)
    simp only [hτ0] at h1
    have h2 : ((ξ ⬝ᵥ g₀ + ξ ⬝ᵥ (ξ ᵥ* A)) / (D * ε)) • ξ = 0 := by
      simpa using h1.symm
    have h3 := (smul_eq_zero.1 h2).resolve_right (hne ξ hξ)
    exact (div_eq_zero_iff.1 h3).resolve_right (mul_pos hD hε).ne'
  have o3' : ∀ ξ : d → ℝ, ξ ⬝ᵥ ξ = D → ξ ⬝ᵥ g₀ = 0 ∧ ξ ⬝ᵥ (ξ ᵥ* A) = 0 := by
    intro ξ hξ
    have h1 := o3 ξ hξ
    have h2 := o3 (-ξ) (by rw [neg_dotProduct_neg, hξ])
    rw [neg_vecMul, neg_dotProduct_neg, neg_dotProduct] at h2
    constructor <;> linarith
  have hg : g₀ = 0 := by
    refine dotProduct_eq_zero _ fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · exact dotProduct_zero _
    · obtain ⟨k, hk, hky⟩ := hscale y hy
      have := (o3' _ hky).1
      rw [smul_dotProduct, smul_eq_mul] at this
      rw [dotProduct_comm]
      exact (mul_eq_zero.1 this).resolve_left hk
  -- order `ρ²`
  have hs2 : ∀ ξ : d → ℝ, ξ ⬝ᵥ ξ = D → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s ≠ 0 ∧ c + (s⁻¹ + 1) • τ s • L ξ + (s⁻¹ + 1) ^ 2 • τ s ^ 2 • B ξ ξ
        = (s⁻¹ + 1) • τ s • (ξ ᵥ* A) + τ s • (ξ ᵥ* C) := by
    intro ξ hξ
    filter_upwards [hs ξ hξ] with s h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [(o3' ξ hξ).1, (o3' ξ hξ).2, hg, zero_add, mul_zero, mul_zero, add_zero, mul_zero, zero_div,
      zero_smul, add_zero]
  have o2 : ∀ ξ : d → ℝ, ξ ⬝ᵥ ξ = D → B ξ ξ = 0 := by
    intro ξ hξ
    have h1 := eq_at_zero_cex
      (f := fun s => s ^ 2 • c + (s + s ^ 2) • τ s • L ξ + (1 + s) ^ 2 • τ s ^ 2 • B ξ ξ)
      (g := fun s => (s + s ^ 2) • τ s • (ξ ᵥ* A) + s ^ 2 • τ s • (ξ ᵥ* C))
      (by fun_prop) (by fun_prop) ((hs2 ξ hξ).mono fun s h => mul_s2_cex h.1 h.2)
    simp only [hτ0] at h1
    simpa using h1
  have hBq : ∀ y, B y y = 0 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · rw [map_zero]
    · obtain ⟨k, hk, hky⟩ := hscale y hy
      have := o2 _ hky
      rw [map_smul, map_smul, _root_.smul_apply] at this
      exact (smul_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hk)).resolve_left hk
  -- order `ρ`
  have o1 : ∀ ξ : d → ℝ, ξ ⬝ᵥ ξ = D → L ξ = ξ ᵥ* A := by
    intro ξ hξ
    have h1 := eq_at_zero_cex
      (f := fun s => s • c + (1 + s) • τ s • L ξ)
      (g := fun s => (1 + s) • τ s • (ξ ᵥ* A) + s • τ s • (ξ ᵥ* C))
      (by fun_prop) (by fun_prop) ((hs2 ξ hξ).mono fun s h => mul_s1_cex h.1 (by
        have h2 := h.2
        rwa [hBq, smul_zero, smul_zero, add_zero] at h2))
    simp only [hτ0] at h1
    simpa using h1
  refine ⟨hg, ?_, ?_, ?_⟩
  · -- the identity at `n = 0`
    have := ball_identity_cex hε hn₀ h (n := 0) (by rwa [zero_dotProduct]) rfl
    simpa [hg] using this
  · intro x y
    have h1 := hBq (x + y)
    have h2 := bilin_expand_cex hBs x y 1
    rw [one_smul, h1, hBq, hBq, smul_zero, add_zero, zero_add, one_smul] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left two_ne_zero
  · intro y
    rcases eq_or_ne y 0 with rfl | hy
    · rw [map_zero, zero_vecMul]
    · obtain ⟨k, hk, hky⟩ := hscale y hy
      have := o1 _ hky
      rw [map_smul, smul_vecMul] at this
      exact smul_right_injective _ hk this

end Sphere

/-! ### The theorem -/

section Assembly

/-- A property that holds near `0` holds at a multiple of every vector. -/
private theorem near_zero_cex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → Prop}
    (h : ∀ᶠ x in 𝓝 (0 : E), Q x) (x : E) : ∃ t : ℝ, t ≠ 0 ∧ Q (t • x) := by
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 (0 : E)) := by
    have : Continuous fun t : ℝ => t • x := by fun_prop
    have h0 := this.tendsto 0
    rw [zero_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

variable {d : Type*} [Fintype d]

/-- If `γ` has no quadratic part, `g₀ Γ_i = 0` for all heads, and `g₀ = 0`. -/
private theorem const_zero_cex [DecidableEq d] {H : Type*} {P Γ Γd Γ0 Γd0 : H → Matrix d d ℝ}
    (hP0 : ∀ i, P i ≠ 0)
    {n₀ g₀ : d → ℝ} {ν : (d → ℝ) → d → ℝ} (hQ : ∀ g : d → ℝ, (∀ i, g ᵥ* Γ i = 0) → g = 0)
    {ℓ : H → (d → ℝ) →ₗ[ℝ] ℝ} (hg : ∀ i z, (g₀ ᵥ* Γ i) ⬝ᵥ z = ℓ i z)
    (hℓ : ∀ i, ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2) = ℓ i (p.2 - p.1))
    (h : ∀ i, ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2)
        • ((p.2 - p.1) ᵥ* P i) = 0) : g₀ = 0 := by
  refine hQ g₀ fun i => dotProduct_eq_zero _ fun z => ?_
  rw [hg]
  -- `ℓ_i(x) x P_i = 0` for all `x`
  have ht : Tendsto (fun x : d → ℝ => (n₀, n₀ + x)) (𝓝 0) (𝓝 (n₀, n₀)) := by
    have : Continuous fun x : d → ℝ => (n₀, n₀ + x) := by fun_prop
    simpa using this.tendsto 0
  have h1 : ∀ᶠ x in 𝓝 (0 : d → ℝ), ℓ i x • (x ᵥ* P i) = 0 := by
    filter_upwards [ht.eventually (h i), ht.eventually (hℓ i)] with x h2 h3
    simp only [add_sub_cancel_left] at h2 h3
    rw [← h3, h2]
  have h4 : ∀ x : d → ℝ, x ᵥ* P i ≠ 0 → ℓ i x = 0 := by
    intro x hx
    obtain ⟨t, ht0, h5⟩ := near_zero_cex h1 x
    rw [smul_vecMul, map_smul] at h5
    have h6 := (smul_eq_zero.1 h5).resolve_right (smul_ne_zero ht0 hx)
    exact (smul_eq_zero.1 h6).resolve_left ht0
  exact dense_eq_cex (hP0 i) (f := ℓ i) (g := fun _ => 0)
    (ℓ i).continuous_of_finiteDimensional.continuousAt continuousAt_const (Eventually.of_forall h4)

/-- Matrices with the same products `x M` are equal. -/
private theorem ext_vecMul_cex [DecidableEq d] {M N : Matrix d d ℝ}
    (h : ∀ x : d → ℝ, x ᵥ* M = x ᵥ* N) : M = N := by
  refine Matrix.ext fun a b => ?_
  have := congrFun (h (Pi.single a 1)) b
  rwa [single_one_vecMul, single_one_vecMul] at this

end Assembly

/-- **The directions with free attention weights,** without normalization or for `ε > 0`. -/
theorem core_exact {d H S : Type*} [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H]
    {n₀ : d → ℝ} {j : (d → ℝ) → (d → ℝ)}
    (hj : j = (fun _ => 0) ∨ j = id ∨
      ∃ ε : ℝ, 0 < ε ∧ n₀ ⬝ᵥ n₀ < (Fintype.card d : ℝ) ∧ j = rmsInv ε)
    {P : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1)
    (hP0 : ∀ i, P i ≠ 0)
    {ν γ : (d → ℝ) → (d → ℝ)} (hν : AnalyticAt ℝ ν n₀) (hγ : AnalyticAt ℝ γ (j n₀ + n₀))
    {Cd : H → Matrix d d ℝ} {Γ Γd : S → H → Matrix d d ℝ} {Γ0 Γd0 : H → Matrix d d ℝ} (s₁ : S)
    (hQ : ∀ g : d → ℝ, (∀ i, g ᵥ* Γ s₁ i = 0) → g = 0)
    (hK : ∀ y : d → ℝ, (∀ i, Γ s₁ i *ᵥ y = 0) → y = 0)
    (h0 : ∀ᶠ n in 𝓝 n₀, γ (j n + n) = fderiv ℝ j n (ν n) + ν n + n ᵥ* ∑ i, Cd i)
    (h1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) →
      γ (j p.1 + p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i))
        = γ (j p.1 + p.1) + headsChange P Cd (Γ s) (Γd s) Γ0 Γd0 ω p.1 p.2 (ν p.1) (ν p.2)) :
    ∃ A Z : Matrix d d ℝ, (∀ᶠ n in 𝓝 n₀, ν n = n ᵥ* A) ∧
      (∀ᶠ v in 𝓝 (j n₀ + n₀), γ v = v ᵥ* Z) ∧ (∀ i, Cd i = P i * Z - A * P i) ∧
      (∀ s i, Γd s i = -(A * Γ s i + Γ s i * Aᵀ)) ∧ (j = (fun _ => 0) ∨ Z = A) := by
  have hφ : ContinuousAt (fun n => j n + n) n₀ := by
    refine ContinuousAt.add ?_ continuousAt_id
    rcases hj with rfl | rfl | ⟨ε, hε, hn, rfl⟩
    · exact continuousAt_const
    · exact continuousAt_id
    · exact (analyticAt_rmsInv_cex hε hn).continuousAt
  -- `γ` is quadratic, `κ_i` is linear in `n' - n`, `ν` is affine
  obtain ⟨c, L, B, hBs, hγq, hω⟩ := heads_quadratic_cex (φ := fun n => j n + n) hφ hγ hP1 s₁ h1
  have hlin := fun s i => score_linear_cex (hP0 i) hν ((hω s i).mono fun p hp => hp.1)
  choose ℓ hℓ using hlin
  obtain ⟨g₀, A, hνA⟩ := words_affine_cex hK hν (hℓ s₁)
  have hcmp := fun s i => scores_compare_cex hνA (hℓ s i)
  set C : Matrix d d ℝ := ∑ i, Cd i with hC
  -- without a quadratic part `g₀ = 0`
  have hg0 : (∀ x y, B x y = 0) → g₀ = 0 := fun hB0 =>
    const_zero_cex hP0 hQ (fun i => (hcmp s₁ i).2) (hℓ s₁) fun i => by
      filter_upwards [hω s₁ i] with p hp
      have := hp.1
      rw [hB0, neg_smul] at this
      exact neg_eq_zero.1 this.symm
  -- `h0` with the polynomials in the place of `γ` and `ν`
  have h0' : ∀ᶠ n in 𝓝 n₀, c + L (j n + n) + B (j n + n) (j n + n)
      = fderiv ℝ j n (g₀ + n ᵥ* A) + (g₀ + n ᵥ* A) + n ᵥ* C := by
    filter_upwards [h0, hνA, hφ.eventually hγq] with n a1 a2 a3
    rw [← a3, ← a2, a1]
  -- the three kinds of skips
  have hcore : g₀ = 0 ∧ c = 0 ∧ (∀ x y, B x y = 0) ∧
      (j = (fun _ => 0) ∨ (∀ y, (2 : ℝ) • L y = (2 : ℝ) • (y ᵥ* A) + y ᵥ* C) ∨
        ∀ y, L y = y ᵥ* A) := by
    rcases hj with hj | hj | ⟨ε, hε, hn, hj⟩
    · -- no skips: `γ n = ν n + n C`
      have h2 := quad_zero_cex (n₀ := n₀) (c := c - g₀)
        (M := L.toLinearMap - Matrix.vecMulLinear A - Matrix.vecMulLinear C)
        (B := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap) hBs (by
          filter_upwards [h0'] with n hn
          subst hj
          have e1 : fderiv ℝ (fun _ : d → ℝ => (0 : d → ℝ)) n (g₀ + n ᵥ* A) = 0 := by
            rw [(hasFDerivAt_const (0 : d → ℝ) n).fderiv]; rfl
          rw [e1] at hn
          simp only [zero_add] at hn
          show c - g₀ + (L n - n ᵥ* A - n ᵥ* C) + B n n = 0
          rw [← sub_eq_zero] at hn
          rw [← hn]; abel)
      have h3 := hg0 h2.2.2
      exact ⟨h3, by simpa [h3] using h2.1, h2.2.2, Or.inl hj⟩
    · -- the identity: `γ (2 n) = 2 ν n + n C`
      have h2 := quad_zero_cex (n₀ := n₀) (c := (1 / 4 : ℝ) • (c - (2 : ℝ) • g₀))
        (M := (1 / 4 : ℝ) • ((2 : ℝ) • L.toLinearMap - (2 : ℝ) • Matrix.vecMulLinear A
          - Matrix.vecMulLinear C))
        (B := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap) hBs (by
          filter_upwards [h0'] with n hn
          subst hj
          have e1 : fderiv ℝ (id : (d → ℝ) → d → ℝ) n = ContinuousLinearMap.id ℝ (d → ℝ) :=
            fderiv_id
          have e2 : id n + n = (2 : ℝ) • n := (two_smul ℝ n).symm
          rw [e1, e2, map_smul, map_smul, map_smul, _root_.smul_apply] at hn
          have e3 : (ContinuousLinearMap.id ℝ (d → ℝ)) (g₀ + n ᵥ* A) = g₀ + n ᵥ* A := rfl
          rw [e3] at hn
          show (1 / 4 : ℝ) • (c - (2 : ℝ) • g₀)
            + (1 / 4 : ℝ) • ((2 : ℝ) • L n - (2 : ℝ) • (n ᵥ* A) - n ᵥ* C) + B n n = 0
          have e4 : (1 / 4 : ℝ) • (c + (2 : ℝ) • L n + (2 : ℝ) • (2 : ℝ) • B n n
              - (g₀ + n ᵥ* A + (g₀ + n ᵥ* A) + n ᵥ* C)) = 0 := by
            rw [hn, sub_self, smul_zero]
          rw [← e4]; module)
      have h3 := hg0 h2.2.2
      refine ⟨h3, by simpa [h3] using h2.1, h2.2.2, Or.inr (Or.inl fun y => ?_)⟩
      have h5 : (1 / 4 : ℝ) • ((2 : ℝ) • L y - (2 : ℝ) • (y ᵥ* A) - y ᵥ* C) = 0 := h2.2.1 y
      have h4 := (smul_eq_zero.1 h5).resolve_left (by norm_num)
      rw [sub_sub] at h4
      exact sub_eq_zero.1 h4
    · -- `N_ε⁻¹`: the limit `|n|² → d`
      subst hj
      obtain ⟨a1, a2, a3, a4⟩ := ball_core_cex hε hn hBs h0'
      exact ⟨a1, a2, a3, Or.inr (Or.inr a4)⟩
  obtain ⟨hg, hc, hB0, hL⟩ := hcore
  -- the matrix of `γ`
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix d d ℝ, ∀ y, L y = y ᵥ* Z :=
    ⟨(LinearMap.toMatrix' L.toLinearMap)ᵀ, fun y => by
      rw [vecMul_transpose, LinearMap.toMatrix'_mulVec]; rfl⟩
  have hνA' : ∀ᶠ n in 𝓝 n₀, ν n = n ᵥ* A := hνA.mono fun n hn => by rw [hn, hg, zero_add]
  -- the terms linear in `ω_i`
  have hCd : ∀ i, Cd i = P i * Z - A * P i := by
    intro i
    have ht : Tendsto (fun x : d → ℝ => (n₀, n₀ + x)) (𝓝 0) (𝓝 (n₀, n₀)) := by
      have : Continuous fun x : d → ℝ => (n₀, n₀ + x) := by fun_prop
      simpa using this.tendsto 0
    have ht2 : Tendsto (fun x : d → ℝ => n₀ + x) (𝓝 0) (𝓝 n₀) := by
      have : Continuous fun x : d → ℝ => n₀ + x := by fun_prop
      simpa using this.tendsto 0
    have h2 : ∀ᶠ x in 𝓝 (0 : d → ℝ), x ᵥ* (P i * Z - A * P i) = x ᵥ* Cd i := by
      filter_upwards [ht.eventually (hω s₁ i), ht2.eventually hνA'] with x h3 h4
      simp only [add_sub_cancel_left] at h3
      obtain ⟨h5, h6⟩ := h3
      rw [hB0, neg_smul] at h5
      rw [hB0, neg_eq_zero.1 h5.symm, smul_zero, add_zero, add_zero, hZ, h4,
        hνA'.self_of_nhds, add_vecMul, add_sub_cancel_left] at h6
      rw [vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul, h6, add_sub_cancel_left]
    refine (ext_vecMul_cex fun x => ?_).symm
    obtain ⟨t, ht0, h3⟩ := near_zero_cex h2 x
    rw [smul_vecMul, smul_vecMul] at h3
    exact smul_right_injective _ ht0 h3
  refine ⟨A, Z, hνA', ?_, hCd, fun s i => (hcmp s i).1, ?_⟩
  · filter_upwards [hγq] with v hv
    rw [hv, hB0, hc, hZ, zero_add, add_zero]
  · rcases hL with hL | hL | hL
    · exact Or.inl hL
    · -- `2 Z = 2 A + C` and `C = Z - A`
      right
      have hCZ : C = Z - A := by
        rw [hC, Finset.sum_congr rfl fun i _ => hCd i, Finset.sum_sub_distrib, ← Matrix.sum_mul,
          ← Matrix.mul_sum, hP1, Matrix.one_mul, Matrix.mul_one]
      refine ext_vecMul_cex fun y => ?_
      have h2 := hL y
      rw [hZ, hCZ, vecMul_sub] at h2
      have h3 : y ᵥ* Z - y ᵥ* A
          = (2 : ℝ) • (y ᵥ* Z) - ((2 : ℝ) • (y ᵥ* A) + (y ᵥ* Z - y ᵥ* A)) := by module
      rw [h2, sub_self] at h3
      exact sub_eq_zero.1 h3
    · right
      exact ext_vecMul_cex fun y => by rw [← hZ, hL]

end Skips
