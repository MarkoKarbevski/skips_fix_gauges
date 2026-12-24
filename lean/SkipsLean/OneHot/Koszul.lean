import SkipsLean.OneHot.Defs

/-!
# Maps that are polynomials after a wedge product with the point

Paper (extended abstract): the appendix on language models, the case `ε = 0`. For a map `γ` near a
row `v₀ ≠ 0` only the class of `γ(h)` modulo multiples of `h` matters there, that is the
antisymmetric matrix `γ(h) ∧ h`. If it is a polynomial of degree at most `3` along an open set of
directions, and `γ` is homogeneous of degree one, or zero, modulo multiples of `h`, then `γ` is a
linear map, or a constant, modulo multiples of `h`: the Koszul complex is exact.
-/

namespace Skips

open Matrix Filter
open scoped Topology

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- `u ∧ v`, as an antisymmetric matrix. -/
def wedge (u v : d → ℝ) : Matrix d d ℝ := Matrix.of fun j k => u j * v k - u k * v j

/-- A function that is analytic at `v₀` and is a polynomial of degree at most `3` in `t` along
`v₀ + t y`, for the `y` of an open set, agrees near `v₀` with a function that is analytic
everywhere. -/
private theorem exists_global_ksz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {v₀ : E} (hf : AnalyticAt ℝ f v₀) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hpol : ∀ y ∈ U, ∃ q : ℕ → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      f (v₀ + t • y) = ∑ m ∈ Finset.range 4, t ^ m * q m) :
    ∃ g : E → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ f =ᶠ[𝓝 v₀] g := by
  obtain ⟨p, hp⟩ := hf
  -- the homogeneous parts of the power series are analytic everywhere
  have hP : ∀ n, AnalyticOnNhd ℝ (fun y : E => p n fun _ => y) Set.univ := by
    intro n y _
    have h1 : AnalyticAt ℝ (fun y : E => ((p n, fun _ => y) :
        (E [×n]→L[ℝ] ℝ) × (Fin n → E))) y :=
      analyticAt_const.prod (AnalyticAt.pi fun _ => analyticAt_id)
    exact (ContinuousMultilinearMap.analyticAt_apply).comp h1
  have hsum : ∀ᶠ y in 𝓝 (0 : E), HasSum (fun n => p n fun _ => y) (f (v₀ + y)) :=
    hp.eventually_hasSum
  -- the parts of degree at least `4` vanish on `U`
  have hz : ∀ y ∈ U, ∀ n, 4 ≤ n → (p n fun _ => y) = 0 := by
    intro y hy n hn
    obtain ⟨q, hq⟩ := hpol y hy
    have ht : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => t • y := by fun_prop
      simpa using h.tendsto 0
    have hl : AnalyticAt ℝ (fun t : ℝ => v₀ + t • y) 0 := by fun_prop
    have h1 : AnalyticAt ℝ (fun t : ℝ => f (v₀ + t • y)) 0 :=
      AnalyticAt.comp_of_eq (g := f) hp.analyticAt hl (by simp)
    have h2 : AnalyticAt ℝ (fun t : ℝ => ∑ m ∈ Finset.range 4, t ^ m * q m) 0 := by fun_prop
    -- the polynomial formula holds on both sides of `t = 0`
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), f (v₀ + t • y) = ∑ m ∈ Finset.range 4, t ^ m * q m :=
      (h1.frequently_eq_iff_eventually_eq h2).1
        (hq.frequently.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht))
    -- so the difference of the two power series in `t` is zero
    let a : ℕ → ℝ := fun n => (p n fun _ => y) - if n ∈ Finset.range 4 then q n else 0
    have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), HasSum (fun n => t ^ n • a n) 0 := by
      filter_upwards [ht.eventually hsum, h3] with t h5 h6
      have h7 : HasSum (fun n => t ^ n * if n ∈ Finset.range 4 then q n else 0)
          (∑ m ∈ Finset.range 4, t ^ m * if m ∈ Finset.range 4 then q m else 0) :=
        hasSum_sum_of_ne_finset_zero fun m hm => by rw [ite_eq_right hm, mul_zero]
      have h8 : (∑ m ∈ Finset.range 4, t ^ m * if m ∈ Finset.range 4 then q m else 0)
          = f (v₀ + t • y) := by
        rw [h6]
        exact Finset.sum_congr rfl fun m hm => by rw [ite_eq_left hm]
      rw [h8] at h7
      have h9 := h5.sub h7
      rw [sub_self] at h9
      refine h9.congr_fun fun n => ?_
      have h10 : (p n fun _ => t • y) = t ^ n * p n fun _ => y := by
        have := (p n).map_smul_univ (fun _ => t) (fun _ => y)
        simpa using this
      rw [h10]
      simp only [a, smul_eq_mul]
      ring
    let P : FormalMultilinearSeries ℝ ℝ ℝ :=
      fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
    have hc : ∀ n, P.coeff n = a n := by
      intro n
      simp [P, FormalMultilinearSeries.coeff]
    have h5 : HasFPowerSeriesAt (0 : ℝ → ℝ) P 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards [h4] with t h6
      simp only [hc]
      exact h6
    have h6 : a n = 0 := by
      rw [← hc, h5.eq_zero]
      rfl
    have h7 : n ∉ Finset.range 4 := by simpa using hn
    simpa only [a, ite_eq_right h7, sub_zero] using h6
  -- hence everywhere
  have hz' : ∀ n, 4 ≤ n → ∀ y : E, (p n fun _ => y) = 0 := by
    intro n hn y
    obtain ⟨y₀, hy₀⟩ := hne
    have h1 : (fun y : E => p n fun _ => y) = fun _ => 0 :=
      (hP n).eq_of_eventuallyEq (fun _ _ => analyticAt_const) (z₀ := y₀)
        ((hU.eventually_mem hy₀).mono fun y hy => hz y hy n hn)
    exact congrFun h1 y
  refine ⟨fun v => ∑ n ∈ Finset.range 4, p n fun _ => v - v₀, ?_, ?_⟩
  · refine Finset.analyticOnNhd_fun_sum _ fun n _ v _ => ?_
    exact AnalyticAt.comp (g := fun y : E => p n fun _ => y) (f := fun v => v - v₀)
      (hP n _ trivial) (analyticAt_id.sub analyticAt_const)
  · have ht : Tendsto (fun v : E => v - v₀) (𝓝 v₀) (𝓝 0) := by
      have h : Continuous fun v : E => v - v₀ := by fun_prop
      simpa using h.tendsto v₀
    filter_upwards [ht.eventually hsum] with v hv
    rw [add_sub_cancel] at hv
    exact hv.unique (hasSum_sum_of_ne_finset_zero fun n hn => hz' n (by simpa using hn) _)

/-- A function that is analytic everywhere and homogeneous near a point is homogeneous. -/
private theorem homog_ksz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) {v₀ : E} {r : ℕ}
    (h : ∀ᶠ v in 𝓝 v₀, ∀ᶠ c in 𝓝 (1 : ℝ), g (c • v) = c ^ r * g v) (c : ℝ) (v : E) :
    g (c • v) = c ^ r * g v := by
  -- first for `v` near `v₀` and every `c`
  have h1 : ∀ᶠ v in 𝓝 v₀, ∀ c : ℝ, g (c • v) = c ^ r * g v := by
    filter_upwards [h] with v hv
    have h2 : AnalyticOnNhd ℝ (fun c : ℝ => g (c • v)) Set.univ := fun c _ =>
      AnalyticAt.comp (g := g) (f := fun c : ℝ => c • v) (hg _ trivial) (by fun_prop)
    have h3 : AnalyticOnNhd ℝ (fun c : ℝ => c ^ r * g v) Set.univ := fun c _ => by fun_prop
    exact congrFun (h2.eq_of_eventuallyEq h3 hv)
  -- then for every `v`
  have h2 : AnalyticOnNhd ℝ (fun v : E => g (c • v)) Set.univ := fun v _ =>
    AnalyticAt.comp (g := g) (f := fun v : E => c • v) (hg _ trivial)
      (analyticAt_const.smul analyticAt_id)
  have h3 : AnalyticOnNhd ℝ (fun v : E => c ^ r * g v) Set.univ := fun v _ =>
    analyticAt_const.mul (hg v trivial)
  exact congrFun (h2.eq_of_eventuallyEq h3 (h1.mono fun v hv => hv c)) v

/-- The derivative along the line `x + t y` at `t = 0`. -/
private theorem line_ksz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) (x y : E) :
    HasDerivAt (fun t : ℝ => g (x + t • y)) (fderiv ℝ g x y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • y) ((1 : ℝ) • y) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  rw [one_smul] at h1
  exact (hg x trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)

/-- The derivative of a homogeneous function of degree `s + 1` is homogeneous of degree `s`. -/
private theorem fderiv_homog_ksz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) {s : ℕ}
    (h : ∀ (c : ℝ) (v : E), g (c • v) = c ^ (s + 1) * g v) (c : ℝ) (v w : E) :
    fderiv ℝ g (c • v) w = c ^ s * fderiv ℝ g v w := by
  have hd := line_ksz hg
  -- for `c ≠ 0`, differentiate `g (c (v + t w)) = c ^ (s + 1) g (v + t w)`
  have h1 : ∀ c : ℝ, c ≠ 0 → fderiv ℝ g (c • v) w = c ^ s * fderiv ℝ g v w := by
    intro c hc
    have h2 := hd (c • v) (c • w)
    have h3 := (hd v w).const_mul (c ^ (s + 1))
    have h4 : (fun t : ℝ => g (c • v + t • c • w)) = fun t => c ^ (s + 1) * g (v + t • w) := by
      funext t
      rw [← h, smul_add, smul_comm]
    rw [h4] at h2
    have h5 := h2.unique h3
    rw [map_smul, smul_eq_mul, pow_succ] at h5
    exact mul_left_cancel₀ hc (by linear_combination h5)
  -- `c = 0` by continuity
  have hD : Continuous fun x : E => fderiv ℝ g x w := by
    have h2 : Continuous (fderiv ℝ g) := continuousOn_univ.mp hg.fderiv.continuousOn
    exact h2.clm_apply continuous_const
  have h2 : Continuous fun c : ℝ => fderiv ℝ g (c • v) w :=
    hD.comp (continuous_id.smul continuous_const)
  have h3 : Continuous fun c : ℝ => c ^ s * fderiv ℝ g v w := by fun_prop
  exact congrFun (h2.ext_on (dense_compl_singleton (0 : ℝ)) h3 fun c hc => h1 c hc) c

/-- **The Koszul complex is exact,** the explicit formula: for a `2`-form `q` that is homogeneous
of degree `s + 1` with `q(h) ∧ h = 0`, `(d + s - 1) q(h) = h ∧ p(h)` with the divergence `p` of
`q`. -/
private theorem koszul_ksz {q : d → d → (d → ℝ) → ℝ}
    (hq : ∀ j k, AnalyticOnNhd ℝ (q j k) Set.univ) {s : ℕ}
    (hh : ∀ j k (c : ℝ) (v : d → ℝ), q j k (c • v) = c ^ (s + 1) * q j k v)
    (hanti : ∀ j k v, q j k v = -q k j v)
    (hid : ∀ j k l v, q j k v * v l + q k l v * v j + q l j v * v k = 0) (j k : d) (v : d → ℝ) :
    ((Fintype.card d : ℝ) + s - 1) * q j k v
      = (∑ l, fderiv ℝ (q l k) v (Pi.single l 1)) * v j
        - (∑ l, fderiv ℝ (q l j) v (Pi.single l 1)) * v k := by
  have hd : ∀ j k (y : d → ℝ),
      HasDerivAt (fun t : ℝ => q j k (v + t • y)) (fderiv ℝ (q j k) v y) 0 := fun j k y =>
    line_ksz (hq j k) v y
  have hc : ∀ (y : d → ℝ) (i : d), HasDerivAt (fun t : ℝ => (v + t • y) i) (y i) 0 := by
    intro y i
    have h1 : HasDerivAt (fun t : ℝ => v i + t * y i) (1 * y i) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (y i)).const_add (v i)
    rw [one_mul] at h1
    exact h1
  -- the derivative of the identity along the coordinate `l`
  have h1 : ∀ l, (fderiv ℝ (q j k) v (Pi.single l 1) * v l + q j k v)
      + (fderiv ℝ (q k l) v (Pi.single l 1) * v j + q k l v * (Pi.single l 1 : d → ℝ) j)
      + (fderiv ℝ (q l j) v (Pi.single l 1) * v k + q l j v * (Pi.single l 1 : d → ℝ) k)
        = 0 := by
    intro l
    have h2 := (((hd j k (Pi.single l 1)).fun_mul (hc (Pi.single l 1) l)).fun_add
      ((hd k l (Pi.single l 1)).fun_mul (hc (Pi.single l 1) j))).fun_add
      ((hd l j (Pi.single l 1)).fun_mul (hc (Pi.single l 1) k))
    have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hid j k l (v + t • Pi.single l 1)))
    simpa only [zero_smul, add_zero, Pi.single_eq_same, mul_one] using h3
  -- Euler's identity
  have h2 : ∑ l, fderiv ℝ (q j k) v (Pi.single l 1) * v l = (s + 1) * q j k v := by
    have h3 : v = ∑ l, v l • (Pi.single l 1 : d → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have h4 : fderiv ℝ (q j k) v v = ∑ l, fderiv ℝ (q j k) v (Pi.single l 1) * v l := by
      have h5 := congrArg (fderiv ℝ (q j k) v) h3
      rw [map_sum] at h5
      rw [h5]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have h5 : HasDerivAt (fun t : ℝ => (1 + t) ^ (s + 1) * q j k v) ((s + 1) * q j k v) 0 := by
      have h6 := ((((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow (s + 1)).mul_const (q j k v))
      simpa using h6
    have h6 : (fun t : ℝ => q j k (v + t • v)) = fun t => (1 + t) ^ (s + 1) * q j k v := by
      funext t
      rw [← hh, add_smul, one_smul]
    have h7 := hd j k v
    rw [h6] at h7
    rw [← h4]
    exact h7.unique h5
  -- the divergence of the antisymmetric form in its other index
  have h3 : ∑ l, fderiv ℝ (q k l) v (Pi.single l 1)
      = -∑ l, fderiv ℝ (q l k) v (Pi.single l 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h4 := (hd l k (Pi.single l 1)).fun_neg
    have h5 : (fun t : ℝ => -q l k (v + t • Pi.single l 1))
        = fun t : ℝ => q k l (v + t • Pi.single l 1) := by
      funext t
      rw [← hanti]
    rw [h5] at h4
    exact (hd k l (Pi.single l 1)).unique h4
  -- sum over `l`
  have h4 := Finset.sum_eq_zero fun l (_ : l ∈ Finset.univ) => h1 l
  have h5 : ∑ l, q k l v * (Pi.single l 1 : d → ℝ) j = q k j v := by
    simp [Pi.single_apply]
  have h6 : ∑ l, q l j v * (Pi.single l 1 : d → ℝ) k = q k j v := by
    simp [Pi.single_apply]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h4
  rw [h2, h3, h5, h6, hanti k j v] at h4
  linear_combination h4

/-- If `u ∧ v = 0` and `v ≠ 0`, then `u` is a multiple of `v`. -/
private theorem parallel_ksz {n : Type*} {u v : n → ℝ} (hv : v ≠ 0)
    (h : ∀ j k, u j * v k - u k * v j = 0) : ∃ a : ℝ, u = a • v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi' : v i ≠ 0 := hi
  refine ⟨u i / v i, funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi']
  linear_combination h k i

/-- Both theorems at once: a map `γ` that is homogeneous of degree `s` modulo multiples of the row
is, modulo multiples of the row, an analytic map that is homogeneous of degree `s`. -/
private theorem exists_homog_mod_row_ksz (hd : 2 ≤ Fintype.card d) {v₀ : d → ℝ} (hv₀ : v₀ ≠ 0)
    {γ : (d → ℝ) → (d → ℝ)} (hγ : AnalyticAt ℝ γ v₀) (s : ℕ)
    (hhom : ∀ᶠ v in 𝓝 v₀, ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ, γ (c • v) = c ^ s • γ v + a • v)
    (hpol : ∃ U : Set (d → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ q : ℕ → Matrix d d ℝ,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), wedge (γ (v₀ + t • y)) (v₀ + t • y)
        = ∑ m ∈ Finset.range 4, t ^ m • q m) :
    ∃ p : d → (d → ℝ) → ℝ, (∀ j, AnalyticOnNhd ℝ (p j) Set.univ) ∧
      (∀ j (c : ℝ) (v : d → ℝ), p j (c • v) = c ^ s * p j v) ∧
      ∀ᶠ v in 𝓝 v₀, ∃ a : ℝ, γ v = (fun j => p j v) + a • v := by
  obtain ⟨U, hU, hne, hpol⟩ := hpol
  have hcoord : ∀ j : d, AnalyticAt ℝ (fun v : d → ℝ => v j) v₀ := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).analyticAt v₀
  have hγj : ∀ j : d, AnalyticAt ℝ (fun v => γ v j) v₀ := fun j => analyticAt_pi_iff.1 hγ j
  -- the entries of `γ(v) ∧ v` agree near `v₀` with functions that are analytic everywhere
  have h1 : ∀ j k, ∃ g : (d → ℝ) → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (fun v => γ v j * v k - γ v k * v j) =ᶠ[𝓝 v₀] g := by
    intro j k
    refine exists_global_ksz (((hγj j).fun_mul (hcoord k)).fun_sub ((hγj k).fun_mul (hcoord j)))
      hU hne fun y hy => ?_
    obtain ⟨q, hq⟩ := hpol y hy
    refine ⟨fun m => q m j k, hq.mono fun t ht => ?_⟩
    have h2 := congrFun (congrFun ht j) k
    rw [Matrix.sum_apply] at h2
    exact h2
  choose q hq hfq using h1
  have hall : ∀ᶠ v in 𝓝 v₀, ∀ j k, γ v j * v k - γ v k * v j = q j k v :=
    eventually_all.2 fun j => eventually_all.2 fun k => hfq j k
  -- they are homogeneous of degree `s + 1`
  have hh : ∀ j k (c : ℝ) (v : d → ℝ), q j k (c • v) = c ^ (s + 1) * q j k v := by
    intro j k
    refine homog_ksz (hq j k) (v₀ := v₀) ?_
    filter_upwards [hhom, hall.eventually_nhds] with v hv1 hv2
    have h2 : Tendsto (fun c : ℝ => c • v) (𝓝 1) (𝓝 v) := by
      have h : Continuous fun c : ℝ => c • v := by fun_prop
      simpa using h.tendsto 1
    filter_upwards [hv1, h2.eventually hv2] with c ⟨a, ha⟩ h3
    rw [← h3 j k, ← hv2.self_of_nhds j k, ha]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- antisymmetry and `q(v) ∧ v = 0`, near `v₀` and hence everywhere
  have hanti : ∀ j k v, q j k v = -q k j v := by
    intro j k
    refine congrFun ((hq j k).eq_of_eventuallyEq (fun v hv => (hq k j v hv).fun_neg) (z₀ := v₀) ?_)
    filter_upwards [hall] with v hv
    rw [← hv j k, ← hv k j]
    ring
  have hid : ∀ j k l v, q j k v * v l + q k l v * v j + q l j v * v k = 0 := by
    intro j k l
    have hco : ∀ j : d, AnalyticOnNhd ℝ (fun v : d → ℝ => v j) Set.univ := fun j v _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).analyticAt v
    have h2 : AnalyticOnNhd ℝ
        (fun v : d → ℝ => q j k v * v l + q k l v * v j + q l j v * v k) Set.univ :=
      fun v hv => (((hq j k v hv).fun_mul (hco l v hv)).fun_add
        ((hq k l v hv).fun_mul (hco j v hv))).fun_add ((hq l j v hv).fun_mul (hco k v hv))
    refine congrFun (h2.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const)
      (z₀ := v₀) ?_)
    filter_upwards [hall] with v hv
    rw [← hv j k, ← hv k l, ← hv l j]
    ring
  -- the explicit formula
  have hD : (0 : ℝ) < (Fintype.card d : ℝ) + s - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card d := by exact_mod_cast hd
    have h3 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  refine ⟨fun j v => -((Fintype.card d : ℝ) + s - 1)⁻¹
    * ∑ l, fderiv ℝ (q l j) v (Pi.single l 1), fun j => ?_, fun j c v => ?_, ?_⟩
  · intro v _
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun l _ => ?_)
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1 : d → ℝ)).analyticAt _).comp
      ((hq l j).fderiv v trivial)
  · simp only [fderiv_homog_ksz (hq _ j) (hh _ j) c v, ← Finset.mul_sum]
    ring
  · filter_upwards [hall, isOpen_ne.eventually_mem hv₀] with v hv hv0
    obtain ⟨a, ha⟩ := parallel_ksz (u := fun j => γ v j - -((Fintype.card d : ℝ) + s - 1)⁻¹
      * ∑ l, fderiv ℝ (q l j) v (Pi.single l 1)) hv0 fun j k => by
        have h2 := koszul_ksz hq hh hanti hid j k v
        rw [← hv j k] at h2
        have h3 := inv_mul_cancel₀ hD.ne'
        linear_combination ((Fintype.card d : ℝ) + s - 1)⁻¹ * h2
          - (γ v j * v k - γ v k * v j) * h3
    refine ⟨a, funext fun j => ?_⟩
    have h2 := congrFun ha j
    simp only [Pi.smul_apply] at h2
    simp only [Pi.add_apply, Pi.smul_apply, ← h2]
    ring

/-- **Homogeneous of degree one:** `γ(h) = h Z` modulo multiples of `h`. -/
theorem exists_matrix_mod_row (hd : 2 ≤ Fintype.card d) {v₀ : d → ℝ} (hv₀ : v₀ ≠ 0)
    {γ : (d → ℝ) → (d → ℝ)} (hγ : AnalyticAt ℝ γ v₀)
    (hhom : ∀ᶠ v in 𝓝 v₀, ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ, γ (c • v) = c • γ v + a • v)
    (hpol : ∃ U : Set (d → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ q : ℕ → Matrix d d ℝ,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), wedge (γ (v₀ + t • y)) (v₀ + t • y)
        = ∑ m ∈ Finset.range 4, t ^ m • q m) :
    ∃ Z : Matrix d d ℝ, ∀ᶠ v in 𝓝 v₀, ∃ a : ℝ, γ v = v ᵥ* Z + a • v := by
  obtain ⟨p, hp, hph, h⟩ := exists_homog_mod_row_ksz hd hv₀ hγ 1
    (hhom.mono fun v hv => hv.mono fun c hc => by simpa only [pow_one] using hc) hpol
  -- an analytic map that is homogeneous of degree one is its derivative at `0`
  have h1 : ∀ j v, p j v = fderiv ℝ (p j) 0 v := by
    intro j v
    have h2 : HasDerivAt (fun t : ℝ => p j (0 + t • v)) (fderiv ℝ (p j) 0 v) 0 :=
      line_ksz (hp j) 0 v
    have h3 : (fun t : ℝ => p j (0 + t • v)) = fun t => t * p j v := by
      funext t
      rw [zero_add, hph, pow_one]
    have h4 : HasDerivAt (fun t : ℝ => t * p j v) (1 * p j v) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (p j v)
    rw [h3] at h2
    rw [one_mul] at h4
    exact h4.unique h2
  refine ⟨Matrix.of fun i j => fderiv ℝ (p j) 0 (Pi.single i 1), h.mono fun v ⟨a, ha⟩ => ⟨a, ?_⟩⟩
  rw [ha]
  congr 1
  ext j
  have h3 : v = ∑ l, v l • (Pi.single l 1 : d → ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h4 := congrArg (fderiv ℝ (p j) 0) h3
  rw [map_sum] at h4
  rw [h1, h4]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]; rfl

/-- **Homogeneous of degree zero:** `γ(h)` is constant modulo multiples of `h`. -/
theorem exists_vector_mod_row (hd : 2 ≤ Fintype.card d) {v₀ : d → ℝ} (hv₀ : v₀ ≠ 0)
    {γ : (d → ℝ) → (d → ℝ)} (hγ : AnalyticAt ℝ γ v₀)
    (hhom : ∀ᶠ v in 𝓝 v₀, ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ, γ (c • v) = γ v + a • v)
    (hpol : ∃ U : Set (d → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ q : ℕ → Matrix d d ℝ,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), wedge (γ (v₀ + t • y)) (v₀ + t • y)
        = ∑ m ∈ Finset.range 4, t ^ m • q m) :
    ∃ z : d → ℝ, ∀ᶠ v in 𝓝 v₀, ∃ a : ℝ, γ v = z + a • v := by
  obtain ⟨p, -, hph, h⟩ := exists_homog_mod_row_ksz hd hv₀ hγ 0
    (hhom.mono fun v hv => hv.mono fun c hc => by simpa only [pow_zero, one_smul] using hc) hpol
  -- a map that is homogeneous of degree zero, also for the factor `0`, is constant
  refine ⟨fun j => p j 0, h.mono fun v ⟨a, ha⟩ => ⟨a, ?_⟩⟩
  rw [ha]
  congr 1
  ext j
  have h1 := hph j 0 v
  rw [zero_smul, pow_zero, one_mul] at h1
  exact h1.symm

end Skips
