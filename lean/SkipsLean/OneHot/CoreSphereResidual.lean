import SkipsLean.OneHot.Koszul

/-!
# The first attention block on one-hot inputs: `ε = 0`, with skips

Paper (extended abstract): the appendix on language models. As `OneHot/CoreSphere.lean`, with the
identity skip, in the limit in which the writes of the later blocks are small. The words are the
rows `e ≠ 0` near one row `e₀`, the first block reads `n = N_0(e)`, and `f` is the change of the
later blocks, which read `N_0(h)`. `Y` is the direction of the readout.
-/

namespace Skips

open Matrix Filter
open scoped Topology

variable {d H S : Type*} [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H]

/-! ### The normalization `N_0` near a row that is not zero -/

omit [DecidableEq d] in
/-- `N_0` forgets a positive scale. -/
private theorem rmsRow_zero_smul_csr {c : ℝ} (hc : 0 < c) (w : d → ℝ) :
    rmsRow 0 (c • w) = rmsRow 0 w := by
  unfold rmsRow
  have hs : Real.sqrt ((c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
    have : (c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [DecidableEq d] in
private theorem card_pos_csr (hd : 2 ≤ Fintype.card d) : (0 : ℝ) < Fintype.card d := by
  positivity

/-- The radius `ρ(e)` with `e = ρ(e) N_0(e)`. -/
private noncomputable def rad_csr (e : d → ℝ) : ℝ :=
  Real.sqrt ((e ⬝ᵥ e) / (Fintype.card d : ℝ))

omit [DecidableEq d] in
private theorem rad_pos_csr (hd : 2 ≤ Fintype.card d) {e : d → ℝ} (he : e ≠ 0) :
    0 < rad_csr e := by
  have hw2 : 0 < e ⬝ᵥ e := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (e i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr he))
  exact Real.sqrt_pos.2 (div_pos hw2 (card_pos_csr hd))

omit [DecidableEq d] in
private theorem rad_smul_csr {c : ℝ} (hc : 0 < c) (e : d → ℝ) :
    rad_csr (c • e) = c * rad_csr e := by
  unfold rad_csr
  have : (c • e ⬝ᵥ c • e) / (Fintype.card d : ℝ) = c ^ 2 * ((e ⬝ᵥ e) / (Fintype.card d : ℝ)) := by
    rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

omit [DecidableEq d] in
/-- `e = ρ(e) N_0(e)`. -/
private theorem rad_smul_rmsRow_csr (hd : 2 ≤ Fintype.card d) {e : d → ℝ} (he : e ≠ 0) :
    rad_csr e • rmsRow 0 e = e := by
  have h := (rad_pos_csr hd he).ne'
  unfold rad_csr at h ⊢
  rw [rmsRow, add_zero, smul_smul, mul_inv_cancel₀ h, one_smul]

omit [DecidableEq d] in
/-- `|N_0(e)|² = d`. -/
private theorem rmsRow_dot_self_csr (hd : 2 ≤ Fintype.card d) {e : d → ℝ} (he : e ≠ 0) :
    rmsRow 0 e ⬝ᵥ rmsRow 0 e = Fintype.card d := by
  have h := rad_pos_csr hd he
  have hc := card_pos_csr hd
  have h2 : rad_csr e * rad_csr e = (e ⬝ᵥ e) / (Fintype.card d : ℝ) :=
    Real.mul_self_sqrt (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (e i)) hc.le)
  have h3 : e ⬝ᵥ e = rad_csr e * rad_csr e * (rmsRow 0 e ⬝ᵥ rmsRow 0 e) := by
    conv_lhs => rw [← rad_smul_rmsRow_csr hd he]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have h4 : e ⬝ᵥ e = rad_csr e * rad_csr e * Fintype.card d := by
    rw [h2, div_mul_cancel₀ _ hc.ne']
  exact mul_left_cancel₀ (mul_pos h h).ne' (h3.symm.trans h4)

omit [DecidableEq d] in
private theorem rmsRow_ne_zero_csr (hd : 2 ≤ Fintype.card d) {e : d → ℝ} (he : e ≠ 0) :
    rmsRow 0 e ≠ 0 := fun h => he (by rw [← rad_smul_rmsRow_csr hd he, h, smul_zero])

open scoped Matrix.Norms.Elementwise in
omit [DecidableEq d] in
/-- `N_0` is analytic at every row that is not zero. -/
private theorem analyticAt_rmsRow_csr {v : d → ℝ} (hv : v ≠ 0) :
    AnalyticAt ℝ (rmsRow 0 : (d → ℝ) → d → ℝ) v := by
  have h0 : AnalyticAt ℝ (fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ)) v :=
    analyticAt_pi_iff.2 fun _ => analyticAt_id
  have h1 : AnalyticAt ℝ
      (fun w : d → ℝ => rmsNorm 0 (Matrix.of fun _ => w : Matrix Unit d ℝ)) v :=
    AnalyticAt.comp (g := rmsNorm 0)
      (f := fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ))
      (analyticAt_rmsNorm_zero (T := Unit) (Matrix.of fun _ => v) fun _ => hv) h0
  exact analyticAt_pi_iff.1 h1 ()

omit [DecidableEq d] in
/-- The derivative of `N_0` is tangent to the sphere. -/
private theorem fderiv_dot_csr (hd : 2 ≤ Fintype.card d) {e : d → ℝ} (he : e ≠ 0) (u : d → ℝ) :
    fderiv ℝ (rmsRow 0) e u ⬝ᵥ rmsRow 0 e = 0 := by
  have hN : HasFDerivAt (rmsRow 0) (fderiv ℝ (rmsRow 0) e) e :=
    (analyticAt_rmsRow_csr he).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => e + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add e
  have h1 : HasDerivAt (fun t : ℝ => rmsRow 0 (e + t • u)) (fderiv ℝ (rmsRow 0) e u) 0 :=
    hN.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => rmsRow 0 (e + t • u) ⬝ᵥ rmsRow 0 (e + t • u))
      (∑ i, (fderiv ℝ (rmsRow 0) e u i * rmsRow 0 (e + (0 : ℝ) • u) i
        + rmsRow 0 (e + (0 : ℝ) • u) i * fderiv ℝ (rmsRow 0) e u i)) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ)
      fun i (_ : i ∈ Finset.univ) => (hasDerivAt_pi.1 h1 i).fun_mul (hasDerivAt_pi.1 h1 i)
    exact this
  have h3 : (fun t : ℝ => rmsRow 0 (e + t • u) ⬝ᵥ rmsRow 0 (e + t • u))
      =ᶠ[𝓝 0] fun _ => (Fintype.card d : ℝ) := by
    have hc : ContinuousAt (fun t : ℝ => e + t • u) 0 := hl.continuousAt
    have : ∀ᶠ t : ℝ in 𝓝 0, e + t • u ≠ 0 := hc.eventually_ne (by simpa using he)
    filter_upwards [this] with t ht
    exact rmsRow_dot_self_csr hd ht
  have h4 := h2.unique ((hasDerivAt_const (0 : ℝ) (Fintype.card d : ℝ)).congr_of_eventuallyEq h3)
  simp only [zero_smul, add_zero] at h4
  rw [Finset.sum_add_distrib] at h4
  have h5 : ∑ i, rmsRow 0 e i * fderiv ℝ (rmsRow 0) e u i
      = ∑ i, fderiv ℝ (rmsRow 0) e u i * rmsRow 0 e i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h5] at h4
  show ∑ i, fderiv ℝ (rmsRow 0) e u i * rmsRow 0 e i = 0
  linarith

omit [DecidableEq d] in
/-- The part of `u` orthogonal to `e` is `ρ(e)` times the derivative of `N_0` along `u`. -/
private theorem exists_fderiv_csr (hd : 2 ≤ Fintype.card d) {e : d → ℝ} (he : e ≠ 0)
    (u : d → ℝ) : ∃ τ : ℝ, u = rad_csr e • fderiv ℝ (rmsRow 0) e u + τ • rmsRow 0 e := by
  have hN : HasFDerivAt (rmsRow 0) (fderiv ℝ (rmsRow 0) e) e :=
    (analyticAt_rmsRow_csr he).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => e + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add e
  have h1 : HasDerivAt (fun t : ℝ => rmsRow 0 (e + t • u)) (fderiv ℝ (rmsRow 0) e u) 0 :=
    hN.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hc := card_pos_csr hd
  -- the radius along the line is differentiable, as `ρ(e)² = |e|² / d > 0`
  have hr : DifferentiableAt ℝ (fun t : ℝ => rad_csr (e + t • u)) 0 := by
    unfold rad_csr
    refine DifferentiableAt.sqrt ?_ ?_
    · refine DifferentiableAt.div_const ?_ _
      have h := DifferentiableAt.fun_sum (u := Finset.univ) (x := (0 : ℝ))
        fun i (_ : i ∈ Finset.univ) =>
          ((hasDerivAt_pi.1 hl i).differentiableAt).fun_mul (hasDerivAt_pi.1 hl i).differentiableAt
      exact h
    · have := (Real.sqrt_pos.1 (rad_pos_csr hd he)).ne'
      simpa using this
  have h2 := hr.hasDerivAt.fun_smul h1
  have h3 : (fun t : ℝ => rad_csr (e + t • u) • rmsRow 0 (e + t • u))
      =ᶠ[𝓝 0] fun t => e + t • u := by
    have hc : ContinuousAt (fun t : ℝ => e + t • u) 0 := hl.continuousAt
    have : ∀ᶠ t : ℝ in 𝓝 0, e + t • u ≠ 0 := hc.eventually_ne (by simpa using he)
    filter_upwards [this] with t ht
    exact rad_smul_rmsRow_csr hd ht
  have h4 := h2.unique (hl.congr_of_eventuallyEq h3)
  simp only [zero_smul, add_zero] at h4
  exact ⟨_, h4.symm⟩

/-! ### Linear and affine functions of `N_0(e)` that vanish near one row -/

omit [Fintype d] [DecidableEq d] in
/-- Near a point of an open set there is a point on every line. -/
private theorem exists_line_csr [Finite d] {B : Set (d → ℝ)} (hB : IsOpen B) {e : d → ℝ}
    (he : e ∈ B) (u : d → ℝ) : ∃ t : ℝ, t ≠ 0 ∧ e + t • u ∈ B := by
  have hc : Continuous fun t : ℝ => e + t • u := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝 0, e + t • u ∈ B :=
    hc.continuousAt.eventually_mem (hB.mem_nhds (by simpa using he))
  obtain ⟨t, ht, ht0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  exact ⟨t, ht0, ht⟩

omit [Fintype d] [DecidableEq d] in
/-- Near a point of an open set there is another positive multiple of it. -/
private theorem exists_scale_csr [Finite d] {B : Set (d → ℝ)} (hB : IsOpen B) {e : d → ℝ}
    (he : e ∈ B) : ∃ c : ℝ, 0 < c ∧ c ≠ 1 ∧ c • e ∈ B := by
  have hc : Continuous fun t : ℝ => t • e := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝 1, t • e ∈ B :=
    hc.continuousAt.eventually_mem (hB.mem_nhds (by simpa using he))
  have h2 : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := lt_mem_nhds one_pos
  obtain ⟨t, ht, ht0⟩ := (((h.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {1}ᶜ ∈ 𝓝[≠] (1 : ℝ))).exists
  exact ⟨t, ht.2, ht0, ht.1⟩

omit [Fintype d] [DecidableEq d] in
/-- A linear map that vanishes on a nonempty open set is zero. -/
private theorem linear_eq_zero_csr [Finite d] {F : Type*} [AddCommGroup F] [Module ℝ F]
    (l : (d → ℝ) →ₗ[ℝ] F) {B : Set (d → ℝ)} (hB : IsOpen B) {e : d → ℝ} (he : e ∈ B)
    (h : ∀ x ∈ B, l x = 0) (u : d → ℝ) : l u = 0 := by
  obtain ⟨t, ht0, ht⟩ := exists_line_csr hB he u
  have h1 := h _ ht
  rw [map_add, map_smul, h e he, zero_add] at h1
  exact (smul_eq_zero.1 h1).resolve_left ht0

/-- A matrix `K` with `e K = 0` on a nonempty open set is zero. -/
private theorem matrix_eq_zero_csr {m : Type*} {K : Matrix d m ℝ} {B : Set (d → ℝ)}
    (hB : IsOpen B) {e : d → ℝ} (he : e ∈ B) (h : ∀ x ∈ B, x ᵥ* K = 0) : K = 0 := by
  have h1 := linear_eq_zero_csr K.vecMulLinear hB he h
  ext i j
  have h2 := congrFun (h1 (Pi.single i 1)) j
  simpa using h2

/-- A row `w` with `w ∧ N_0(e) = 0` for all `e` of a nonempty open set is zero. -/
private theorem eq_zero_of_wedge_csr (hd : 2 ≤ Fintype.card d) {w : d → ℝ} {B : Set (d → ℝ)}
    (hB : IsOpen B) (hB0 : ∀ e ∈ B, e ≠ 0) {e : d → ℝ} (he : e ∈ B)
    (h : ∀ x ∈ B, wedge w (rmsRow 0 x) = 0) : w = 0 := by
  -- `w j * x k - w k * x j = 0` for all `x ∈ B`, hence for all `x`
  have h1 : ∀ (j k : d) (x : d → ℝ), w j * x k - w k * x j = 0 := by
    intro j k
    refine linear_eq_zero_csr
      (w j • LinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) k
        - w k • LinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j) hB he fun x hx => ?_
    show w j * x k - w k * x j = 0
    have h2 : w j * rmsRow 0 x k - w k * rmsRow 0 x j = 0 := congrFun (congrFun (h x hx) j) k
    have h3 : ∀ l, x l = rad_csr x * rmsRow 0 x l := fun l =>
      (congrFun (rad_smul_rmsRow_csr hd (hB0 x hx)) l).symm
    rw [h3 k, h3 j]
    linear_combination rad_csr x * h2
  funext j
  have : Nontrivial d := Fintype.one_lt_card_iff_nontrivial.1 hd
  obtain ⟨k, hk⟩ := exists_ne j
  have h2 := h1 j k (Pi.single k 1)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hk.symm] at h2
  simpa using h2

omit [DecidableEq d] in
/-- **The identity theorem on the sphere:** an analytic function that vanishes on the sphere near
one row vanishes on the whole sphere. -/
private theorem sphere_ext_csr (hd : 2 ≤ Fintype.card d) {g : (d → ℝ) → ℝ}
    (hg : ∀ x, AnalyticAt ℝ g x) {B : Set (d → ℝ)} (hB : IsOpen B) {e : d → ℝ} (he : e ∈ B)
    (he0 : e ≠ 0) (h : ∀ x ∈ B, g (rmsRow 0 x) = 0) {x : d → ℝ} (hx : x ≠ 0) :
    g (rmsRow 0 x) = 0 := by
  have hc : IsPreconnected ({0}ᶜ : Set (d → ℝ)) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
    rw [rank_fun']
    exact_mod_cast hd
  have ha : AnalyticOnNhd ℝ (fun x : d → ℝ => g (rmsRow 0 x)) ({0}ᶜ : Set (d → ℝ)) :=
    fun x hx => (hg _).comp (f := rmsRow 0) (analyticAt_rmsRow_csr hx)
  have hev : (fun x : d → ℝ => g (rmsRow 0 x)) =ᶠ[𝓝 e] 0 := by
    filter_upwards [hB.mem_nhds he] with x hx
    exact h x hx
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc he0 hev hx

omit [DecidableEq d] in
/-- An affine function of `N_0(e)` that vanishes near one row is zero. -/
private theorem affine_eq_zero_csr (hd : 2 ≤ Fintype.card d) {c : ℝ} {u : d → ℝ}
    {B : Set (d → ℝ)} (hB : IsOpen B) {e : d → ℝ} (he : e ∈ B) (he0 : e ≠ 0)
    (h : ∀ x ∈ B, rmsRow 0 x ⬝ᵥ u = c) : u = 0 ∧ c = 0 := by
  have hg : ∀ x : d → ℝ, AnalyticAt ℝ (fun x : d → ℝ => x ⬝ᵥ u - c) x := fun x =>
    (Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 analyticAt_id i).fun_mul analyticAt_const).fun_sub analyticAt_const
  have h1 : ∀ x : d → ℝ, x ≠ 0 → rmsRow 0 x ⬝ᵥ u = c := fun x hx =>
    sub_eq_zero.1 (sphere_ext_csr hd hg hB he he0 (fun x hx => sub_eq_zero.2 (h x hx)) hx)
  -- the sphere contains `-n` with `n`
  have hneg : ∀ x : d → ℝ, rmsRow 0 (-x) = -rmsRow 0 x := fun x => by
    unfold rmsRow
    rw [neg_dotProduct_neg, smul_neg]
  have hc : c = 0 := by
    have h2 := h1 e he0
    have h3 := h1 (-e) (neg_ne_zero.2 he0)
    rw [hneg, neg_dotProduct] at h3
    linarith
  refine ⟨?_, hc⟩
  by_contra hu
  have h2 := h1 u hu
  have h3 : u ⬝ᵥ u = rad_csr u * (rmsRow 0 u ⬝ᵥ u) := by
    calc u ⬝ᵥ u = (rad_csr u • rmsRow 0 u) ⬝ᵥ u := by rw [rad_smul_rmsRow_csr hd hu]
      _ = _ := by rw [smul_dotProduct, smul_eq_mul]
  rw [h2, hc, mul_zero] at h3
  exact hu (dotProduct_self_eq_zero.1 h3)

omit [DecidableEq d] in
/-- The same for a matrix: if `N_0(e) K` is constant near one row, `K = 0`. -/
private theorem affine_matrix_eq_zero_csr (hd : 2 ≤ Fintype.card d) {m : Type*} {c : m → ℝ}
    {K : Matrix d m ℝ} {B : Set (d → ℝ)} (hB : IsOpen B) {e : d → ℝ} (he : e ∈ B) (he0 : e ≠ 0)
    (h : ∀ x ∈ B, rmsRow 0 x ᵥ* K = c) : K = 0 := by
  ext i j
  have h1 := (affine_eq_zero_csr hd (c := c j) (u := fun i => K i j) hB he he0
    fun x hx => congrFun (h x hx) j).1
  exact congrFun h1 i

omit [DecidableEq d] in
/-- `n A n^T + c n^T = 0` near one row of the sphere: `c = 0` and `A` is antisymmetric. -/
private theorem quadratic_eq_zero_csr (hd : 2 ≤ Fintype.card d) {c : d → ℝ} {A : Matrix d d ℝ}
    {B : Set (d → ℝ)} (hB : IsOpen B) {e : d → ℝ} (he : e ∈ B) (he0 : e ≠ 0)
    (h : ∀ x ∈ B, (c + rmsRow 0 x ᵥ* A) ⬝ᵥ rmsRow 0 x = 0) : c = 0 ∧ A ∈ antisymmetric d := by
  have hco : ∀ (i : d) (x : d → ℝ), AnalyticAt ℝ (fun x : d → ℝ => x i) x := fun i x =>
    analyticAt_pi_iff.1 analyticAt_id i
  have hg : ∀ x : d → ℝ, AnalyticAt ℝ (fun x : d → ℝ => (c + x ᵥ* A) ⬝ᵥ x) x := fun x => by
    refine Finset.analyticAt_fun_sum _ fun i _ => AnalyticAt.fun_mul ?_ (hco i x)
    refine AnalyticAt.fun_add analyticAt_const ?_
    exact Finset.analyticAt_fun_sum _ fun j _ => (hco j x).fun_mul analyticAt_const
  have h1 : ∀ x : d → ℝ, x ≠ 0 → (c + rmsRow 0 x ᵥ* A) ⬝ᵥ rmsRow 0 x = 0 := fun x hx =>
    sphere_ext_csr hd hg hB he he0 h hx
  have hneg : ∀ x : d → ℝ, rmsRow 0 (-x) = -rmsRow 0 x := fun x => by
    unfold rmsRow
    rw [neg_dotProduct_neg, smul_neg]
  -- the odd and the even part
  have h2 : ∀ x : d → ℝ, x ≠ 0 → c ⬝ᵥ rmsRow 0 x = 0 ∧ (rmsRow 0 x ᵥ* A) ⬝ᵥ rmsRow 0 x = 0 := by
    intro x hx
    have h3 := h1 x hx
    have h4 := h1 (-x) (neg_ne_zero.2 hx)
    rw [hneg, neg_vecMul, dotProduct_neg, add_dotProduct, neg_dotProduct] at h4
    rw [add_dotProduct] at h3
    exact ⟨by linarith, by linarith⟩
  constructor
  · refine (affine_eq_zero_csr hd (c := 0) hB he he0 fun x _ => ?_).1
    by_cases hx : x = 0
    · have : rmsRow 0 (0 : d → ℝ) = 0 := by unfold rmsRow; rw [smul_zero]
      rw [hx, this, zero_dotProduct]
    · rw [dotProduct_comm]
      exact (h2 x hx).1
  · -- the quadratic form of `A` vanishes at every row
    have h3 : ∀ x : d → ℝ, (x ᵥ* A) ⬝ᵥ x = 0 := by
      intro x
      by_cases hx : x = 0
      · rw [hx, dotProduct_zero]
      · rw [← rad_smul_rmsRow_csr hd hx, smul_vecMul, smul_dotProduct, dotProduct_smul,
          (h2 x hx).2, smul_zero, smul_zero]
    have h4 : ∀ x y : d → ℝ, (x ᵥ* A) ⬝ᵥ y + (y ᵥ* A) ⬝ᵥ x = 0 := by
      intro x y
      have h5 := h3 (x + y)
      rw [add_vecMul, add_dotProduct, dotProduct_add, dotProduct_add, h3 x, h3 y] at h5
      linarith
    show Aᵀ = -A
    classical
    ext i j
    have h5 := h4 (Pi.single i 1) (Pi.single j 1)
    simp only [single_one_vecMul, dotProduct_single_one, Matrix.row_apply] at h5
    rw [transpose_apply, Matrix.neg_apply]
    linarith

/-! ### Rows in general position -/

/-- A continuous function that vanishes at the pairs with `(N_0(e') - N_0(e)) P` not parallel to
`N_0(e)` vanishes at all pairs. -/
private theorem eq_zero_of_dense_csr (hd : 2 ≤ Fintype.card d) {P : Matrix d d ℝ} (hP : P ≠ 0)
    {B : Set (d → ℝ)} (hB : IsOpen B) (hB0 : ∀ e ∈ B, e ≠ 0) {g : (d → ℝ) × (d → ℝ) → ℝ}
    (hg : ContinuousOn g (B ×ˢ B))
    (h : ∀ e ∈ B, ∀ e' ∈ B,
      wedge ((rmsRow 0 e' - rmsRow 0 e) ᵥ* P) (rmsRow 0 e) ≠ 0 → g (e, e') = 0)
    {e e' : d → ℝ} (he : e ∈ B) (he' : e' ∈ B) : g (e, e') = 0 := by
  by_contra hne
  -- the set where `g ≠ 0` is open, and there the two rows are parallel
  have hO : IsOpen (B ×ˢ B ∩ g ⁻¹' {0}ᶜ) :=
    hg.isOpen_inter_preimage (hB.prod hB) isOpen_compl_singleton
  obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := isOpen_prod_iff.1 hO e e' ⟨⟨he, he'⟩, hne⟩
  have hw : ∀ x ∈ U, ∀ y ∈ V,
      wedge ((rmsRow 0 y - rmsRow 0 x) ᵥ* P) (rmsRow 0 x) = 0 := by
    intro x hx y hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hUV (show (x, y) ∈ U ×ˢ V from ⟨hx, hy⟩)
    by_contra h4
    exact h3 (h x h1 y h2 h4)
  have hUB : ∀ x ∈ U, x ≠ 0 := fun x hx =>
    hB0 x (hUV (show (x, e') ∈ U ×ˢ V from ⟨hx, heV⟩)).1.1
  refine hP (affine_matrix_eq_zero_csr hd (c := rmsRow 0 e' ᵥ* P) hV heV (hB0 e' he')
    fun y hy => sub_eq_zero.1 ?_)
  refine eq_zero_of_wedge_csr hd hU hUB heU fun x hx => ?_
  have h1 := hw x hx y hy
  have h2 := hw x hx e' heV
  ext j k
  have h3 := congrFun (congrFun h1 j) k
  have h4 := congrFun (congrFun h2 j) k
  simp only [wedge, of_apply, sub_vecMul, Pi.sub_apply, Matrix.zero_apply] at h3 h4 ⊢
  linear_combination h3 - h4

omit [Fintype d] [DecidableEq d] in
/-- A row that is parallel to two independent rows is zero. -/
private theorem eq_zero_of_wedge_wedge_csr {w y n : d → ℝ} (h1 : wedge w n = 0)
    (h2 : wedge w y = 0) (h3 : wedge y n ≠ 0) : w = 0 := by
  obtain ⟨j, k, hjk⟩ : ∃ j k, y j * n k - y k * n j ≠ 0 := by
    by_contra h
    push Not at h
    exact h3 (Matrix.ext h)
  funext l
  have e1 : ∀ j k, w j * n k - w k * n j = 0 := fun j k => congrFun (congrFun h1 j) k
  have e2 : ∀ j k, w j * y k - w k * y j = 0 := fun j k => congrFun (congrFun h2 j) k
  refine (mul_eq_zero.1 (?_ : (y j * n k - y k * n j) * w l = 0)).resolve_left hjk
  linear_combination y j * e1 l k - y k * e1 l j - n l * e2 j k

/-! ### The two rows of a pair of words, and equation (star) of the paper -/

/-- The row `x P`, `x = N_0(e') - N_0(e)`. -/
private noncomputable def yr_csr (P : Matrix d d ℝ) (e e' : d → ℝ) : d → ℝ :=
  (rmsRow 0 e' - rmsRow 0 e) ᵥ* P

/-- The row `(ν(e') - ν(e)) P + x C`. -/
private noncomputable def br_csr (P C : Matrix d d ℝ) (ν : (d → ℝ) → d → ℝ) (e e' : d → ℝ) :
    d → ℝ :=
  (ν e' - ν e) ᵥ* P + (rmsRow 0 e' - rmsRow 0 e) ᵥ* C

/-- The number `κ` of a pair of words. -/
private noncomputable def sc_csr (Γ Γd Γ0 Γd0 : Matrix d d ℝ) (ν : (d → ℝ) → d → ℝ)
    (e e' : d → ℝ) : ℝ :=
  scoreChange Γ Γd Γ0 Γd0 (rmsRow 0 e) (rmsRow 0 e') (ν e) (ν e')

/-- **Equation (star)** for one head, as two equations between antisymmetric matrices, which need
no general position: with `n = N_0(e)`, `y = x P`, `v = e + n = (ρ(e) + 1) n` and the row `b` of
`br_csr`, `b ∧ y = κ y ∧ v` and `b ∧ n = (μ(e) - κ) y ∧ n`. -/
private def Star_csr (P C Γ Γd Γ0 Γd0 : Matrix d d ℝ) (ν : (d → ℝ) → d → ℝ) (μ : (d → ℝ) → ℝ)
    (B : Set (d → ℝ)) : Prop :=
  ∀ e ∈ B, ∀ e' ∈ B,
    wedge (br_csr P C ν e e') (yr_csr P e e')
        = (sc_csr Γ Γd Γ0 Γd0 ν e e' * (rad_csr e + 1)) • wedge (yr_csr P e e') (rmsRow 0 e)
      ∧ wedge (br_csr P C ν e e') (rmsRow 0 e)
        = (μ e - sc_csr Γ Γd Γ0 Γd0 ν e e') • wedge (yr_csr P e e') (rmsRow 0 e)

/-- `ν(e') P` depends only on the direction of `e'`. Vary the radius of `e`: the row `v` moves and
the rest does not. -/
private theorem nu_scale_aux_csr (hd : 2 ≤ Fintype.card d) {P C Γ Γd Γ0 Γd0 : Matrix d d ℝ}
    {ν : (d → ℝ) → d → ℝ} {μ : (d → ℝ) → ℝ} {B : Set (d → ℝ)} (hB : IsOpen B)
    (hB0 : ∀ e ∈ B, e ≠ 0) (hst : Star_csr P C Γ Γd Γ0 Γd0 ν μ B) {e' : d → ℝ} (he' : e' ∈ B)
    {c : ℝ} (hc : 0 < c) (hce : c • e' ∈ B) : (ν (c • e') - ν e') ᵥ* P = 0 := by
  refine eq_zero_of_wedge_csr hd hB hB0 he' fun x hx => ?_
  obtain ⟨r, hr0, hr1, hr⟩ := exists_scale_csr hB hx
  -- the change of `κ` does not depend on the radius of `x`
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (rmsRow 0 x ᵥ* Γ) ⬝ᵥ (ν (c • e') - ν e') := ⟨_, rfl⟩
  have hs : ∀ z : d → ℝ, rmsRow 0 z = rmsRow 0 x →
      sc_csr Γ Γd Γ0 Γd0 ν z (c • e') = sc_csr Γ Γd Γ0 Γd0 ν z e' + κ := by
    intro z hz
    rw [hκ, dotProduct_sub]
    unfold sc_csr scoreChange
    rw [rmsRow_zero_smul_csr hc, hz]
    ring
  have hb : ∀ (z : d → ℝ) j, br_csr P C ν z (c • e') j
      = br_csr P C ν z e' j + ((ν (c • e') - ν e') ᵥ* P) j := by
    intro z j
    unfold br_csr
    rw [rmsRow_zero_smul_csr hc]
    simp only [sub_vecMul, Pi.add_apply, Pi.sub_apply]
    ring
  have hy : ∀ z : d → ℝ, yr_csr P z (c • e') = yr_csr P z e' := fun z => by
    unfold yr_csr
    rw [rmsRow_zero_smul_csr hc]
  have hry : yr_csr P (r • x) e' = yr_csr P x e' := by
    unfold yr_csr
    rw [rmsRow_zero_smul_csr hr0]
  have hrn := rmsRow_zero_smul_csr hr0 x
  ext j k
  -- the four equations at the entry `(j, k)`
  have a1 := congrFun (congrFun (hst x hx e' he').1 j) k
  have a2 := congrFun (congrFun (hst x hx _ hce).1 j) k
  have a3 := congrFun (congrFun (hst _ hr e' he').1 j) k
  have a4 := congrFun (congrFun (hst _ hr _ hce).1 j) k
  have a5 := congrFun (congrFun (hst x hx e' he').2 j) k
  have a6 := congrFun (congrFun (hst x hx _ hce).2 j) k
  simp only [wedge, of_apply, Matrix.smul_apply, smul_eq_mul, hs x rfl, hs _ hrn, hb, hy, hry, hrn,
    rad_smul_csr hr0, Matrix.zero_apply] at a1 a2 a3 a4 a5 a6 ⊢
  have h1 : (κ * (yr_csr P x e' j * rmsRow 0 x k - yr_csr P x e' k * rmsRow 0 x j))
      * ((1 - r) * rad_csr x) = 0 := by
    linear_combination a1 - a2 - a3 + a4
  have h2 := (mul_eq_zero.1 h1).resolve_right
    (mul_ne_zero (sub_ne_zero.2 hr1.symm) (rad_pos_csr hd (hB0 x hx)).ne')
  linear_combination a6 - a5 - h2

/-- **`κ = 0`, and what is left of (star).** If `ν` depends only on the direction, then only the row
`v` and the number `μ(e)` in (star) depend on the radius of `e`. -/
private theorem star_zero_csr (hd : 2 ≤ Fintype.card d) {P C Γ Γd Γ0 Γd0 : Matrix d d ℝ}
    (hP : P ≠ 0) {ν : (d → ℝ) → d → ℝ} {μ : (d → ℝ) → ℝ} {B : Set (d → ℝ)} (hB : IsOpen B)
    (hB0 : ∀ e ∈ B, e ≠ 0) (hν : ContinuousOn ν B) (hμ : ContinuousOn μ B)
    (hst : Star_csr P C Γ Γd Γ0 Γd0 ν μ B)
    (hsc : ∀ e ∈ B, ∀ c : ℝ, 0 < c → c • e ∈ B → ν (c • e) = ν e) :
    ∀ e ∈ B, ∀ e' ∈ B, sc_csr Γ Γd Γ0 Γd0 ν e e' = 0
      ∧ br_csr P C ν e e' = μ e • yr_csr P e e' := by
  have hN : ContinuousOn (rmsRow 0 : (d → ℝ) → d → ℝ) B := fun e he =>
    (analyticAt_rmsRow_csr (hB0 e he)).continuousAt.continuousWithinAt
  -- `κ (y ∧ n) = 0`
  have h1 : ∀ e ∈ B, ∀ e' ∈ B,
      sc_csr Γ Γd Γ0 Γd0 ν e e' • wedge (yr_csr P e e') (rmsRow 0 e) = 0 := by
    intro e he e' he'
    obtain ⟨r, hr0, hr1, hr⟩ := exists_scale_csr hB he
    have hrn := rmsRow_zero_smul_csr hr0 e
    have hrν := hsc e he r hr0 hr
    have b1 : br_csr P C ν (r • e) e' = br_csr P C ν e e' := by unfold br_csr; rw [hrn, hrν]
    have b2 : yr_csr P (r • e) e' = yr_csr P e e' := by unfold yr_csr; rw [hrn]
    have b3 : sc_csr Γ Γd Γ0 Γd0 ν (r • e) e' = sc_csr Γ Γd Γ0 Γd0 ν e e' := by
      unfold sc_csr
      rw [hrn, hrν]
    have a1 := (hst e he e' he').1
    have a2 := (hst _ hr e' he').1
    rw [b1, b2, b3, hrn, rad_smul_csr hr0, a1] at a2
    have a3 : ((1 - r) * rad_csr e) •
        (sc_csr Γ Γd Γ0 Γd0 ν e e' • wedge (yr_csr P e e') (rmsRow 0 e)) = 0 := by
      rw [smul_smul, ← sub_eq_zero.2 a2, ← sub_smul]
      congr 1
      ring
    exact (smul_eq_zero.1 a3).resolve_left
      (mul_ne_zero (sub_ne_zero.2 hr1.symm) (rad_pos_csr hd (hB0 e he)).ne')
  have hf : ContinuousOn (Prod.fst : (d → ℝ) × (d → ℝ) → d → ℝ) (B ×ˢ B) :=
    continuous_fst.continuousOn
  have hs : ContinuousOn (Prod.snd : (d → ℝ) × (d → ℝ) → d → ℝ) (B ×ˢ B) :=
    continuous_snd.continuousOn
  have hmf : Set.MapsTo (Prod.fst : (d → ℝ) × (d → ℝ) → d → ℝ) (B ×ˢ B) B := fun p hp => hp.1
  have hms : Set.MapsTo (Prod.snd : (d → ℝ) × (d → ℝ) → d → ℝ) (B ×ˢ B) B := fun p hp => hp.2
  have c1 := hN.comp hf hmf
  have c2 := hN.comp hs hms
  have c3 := hν.comp hf hmf
  have c4 := hν.comp hs hms
  have c5 := hμ.comp hf hmf
  -- `κ = 0`: where `y ∧ n ≠ 0`, and by continuity everywhere
  have h2 : ∀ e ∈ B, ∀ e' ∈ B, sc_csr Γ Γd Γ0 Γd0 ν e e' = 0 := by
    intro e he e' he'
    have hc : Continuous fun q : ((d → ℝ) × (d → ℝ)) × ((d → ℝ) × (d → ℝ)) =>
        scoreChange Γ Γd Γ0 Γd0 q.1.1 q.1.2 q.2.1 q.2.2 := by
      unfold scoreChange
      fun_prop
    have hcs : ContinuousOn (fun p : (d → ℝ) × (d → ℝ) => sc_csr Γ Γd Γ0 Γd0 ν p.1 p.2)
        (B ×ˢ B) := by
      have h := hc.comp_continuousOn ((c1.prodMk c2).prodMk (c3.prodMk c4))
      exact h
    exact eq_zero_of_dense_csr hd hP hB hB0 hcs
      (fun e he e' he' hne => (smul_eq_zero.1 (h1 e he e' he')).resolve_right hne) he he'
  refine fun e he e' he' => ⟨h2 e he e' he', ?_⟩
  funext j
  refine sub_eq_zero.1 ?_
  have hcb : ContinuousOn (fun p : (d → ℝ) × (d → ℝ) =>
      br_csr P C ν p.1 p.2 j - (μ p.1 • yr_csr P p.1 p.2) j) (B ×ˢ B) := by
    have hc : Continuous fun q : ((d → ℝ) × (d → ℝ)) × ((d → ℝ) × (d → ℝ)) × ℝ =>
        ((q.2.1.2 - q.2.1.1) ᵥ* P + (q.1.2 - q.1.1) ᵥ* C) j
          - (q.2.2 • ((q.1.2 - q.1.1) ᵥ* P)) j := by
      fun_prop
    have h := hc.comp_continuousOn ((c1.prodMk c2).prodMk ((c3.prodMk c4).prodMk c5))
    exact h
  refine eq_zero_of_dense_csr hd hP hB hB0 hcb (fun e he e' he' hne => ?_) he he'
  -- `b - μ(e) y` is parallel to the independent rows `y` and `n`
  have a1 := (hst e he e' he').1
  have a2 := (hst e he e' he').2
  rw [h2 e he e' he'] at a1 a2
  rw [← Pi.sub_apply]
  refine congrFun (eq_zero_of_wedge_wedge_csr (n := rmsRow 0 e) (y := yr_csr P e e') ?_ ?_ hne) j
  · ext k l
    have := congrFun (congrFun a2 k) l
    simp only [wedge, of_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      Matrix.zero_apply] at this ⊢
    linear_combination this
  · ext k l
    have := congrFun (congrFun a1 k) l
    simp only [wedge, of_apply, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      Matrix.zero_apply] at this ⊢
    linear_combination this

omit [DecidableEq H] in
/-- **The end of the proof for the first block:** `μ` is constant and `ν(e) = N_0(e) A` with `A`
antisymmetric. -/
private theorem end_csr (hd : 2 ≤ Fintype.card d) {P Ch : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1)
    {ν : (d → ℝ) → d → ℝ} {μ : (d → ℝ) → ℝ} {B : Set (d → ℝ)} (hB : IsOpen B)
    (hB0 : ∀ e ∈ B, e ≠ 0) {e₀ : d → ℝ} (he₀ : e₀ ∈ B)
    (hνt : ∀ e ∈ B, ν e ⬝ᵥ rmsRow 0 e = 0)
    (h : ∀ i, ∀ e ∈ B, ∀ e' ∈ B, br_csr (P i) (Ch i) ν e e' = μ e • yr_csr (P i) e e') :
    ∃ A ∈ antisymmetric d, (∀ e ∈ B, ν e = rmsRow 0 e ᵥ* A) ∧ (∀ e ∈ B, μ e = μ e₀) ∧
      ∀ i, Ch i = μ e₀ • P i - A * P i := by
  have hs : ∀ (x : d → ℝ) (M : H → Matrix d d ℝ), ∑ i, x ᵥ* M i = x ᵥ* ∑ i, M i := fun x M =>
    (Matrix.vecMul_sum x Finset.univ M).symm
  -- the sum over the heads
  have h1 : ∀ e ∈ B, ∀ e' ∈ B, ν e' - ν e + (rmsRow 0 e' - rmsRow 0 e) ᵥ* ∑ i, Ch i
      = μ e • (rmsRow 0 e' - rmsRow 0 e) := by
    intro e he e' he'
    have h2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h i e he e' he'
    simp only [br_csr, yr_csr] at h2
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hs, hs, hs, hP1, vecMul_one, vecMul_one] at h2
    exact h2
  obtain ⟨A, hA⟩ : ∃ A : Matrix d d ℝ, A = μ e₀ • (1 : Matrix d d ℝ) - ∑ i, Ch i := ⟨_, rfl⟩
  have hxA : ∀ x : d → ℝ, x ᵥ* A = μ e₀ • x - x ᵥ* ∑ i, Ch i := fun x => by
    rw [hA, vecMul_sub, vecMul_smul, vecMul_one]
  obtain ⟨c, hc⟩ : ∃ c : d → ℝ, c = ν e₀ - rmsRow 0 e₀ ᵥ* A := ⟨_, rfl⟩
  have h2 : ∀ e ∈ B, ν e = c + rmsRow 0 e ᵥ* A := by
    intro e he
    have h3 := h1 e₀ he₀ e he
    have h4 : ν e = ν e₀ + (rmsRow 0 e - rmsRow 0 e₀) ᵥ* A := by
      rw [hxA, ← h3]
      abel
    rw [h4, hc, sub_vecMul]
    abel
  obtain ⟨hc0, hAa⟩ := quadratic_eq_zero_csr hd (c := c) (A := A) hB he₀ (hB0 _ he₀)
    fun x hx => by rw [← h2 x hx]; exact hνt x hx
  have h3 : ∀ e ∈ B, ν e = rmsRow 0 e ᵥ* A := fun e he => by rw [h2 e he, hc0, zero_add]
  refine ⟨A, hAa, h3, fun e he => ?_, fun i => ?_⟩
  · -- `(μ(e₀) - μ(e)) (N_0(e') - N_0(e)) = 0` for all `e'`
    have h4 : (μ e₀ - μ e) • (1 : Matrix d d ℝ) = 0 := by
      refine affine_matrix_eq_zero_csr hd (c := (μ e₀ - μ e) • rmsRow 0 e) hB he₀ (hB0 _ he₀)
        fun x hx => ?_
      have h5 := h1 e he x hx
      rw [h3 e he, h3 x hx, hxA, hxA, sub_vecMul] at h5
      rw [vecMul_smul, vecMul_one, ← sub_eq_zero, ← smul_sub, sub_smul, ← h5, smul_sub]
      abel
    obtain ⟨j⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
    have h5 := congrFun (congrFun h4 j) j
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at h5
    linarith
  · have h4 : A * P i + Ch i - μ e₀ • P i = 0 := by
      refine affine_matrix_eq_zero_csr hd (c := rmsRow 0 e₀ ᵥ* (A * P i + Ch i - μ e₀ • P i)) hB
        he₀ (hB0 _ he₀) fun x hx => ?_
      have h5 := h i e₀ he₀ x hx
      unfold br_csr yr_csr at h5
      rw [h3 _ he₀, h3 x hx, ← sub_vecMul, vecMul_vecMul, ← vecMul_smul, ← vecMul_add,
        ← sub_eq_zero, ← vecMul_sub, sub_vecMul, sub_eq_zero] at h5
      exact h5
    rw [← sub_eq_zero, ← h4]
    abel

omit [DecidableEq d] in
/-- `κ = 0` for all pairs gives the change of the score matrix. -/
private theorem score_csr (hd : 2 ≤ Fintype.card d) {A Γ Γd Γ0 Γd0 : Matrix d d ℝ}
    {ν : (d → ℝ) → d → ℝ} {B : Set (d → ℝ)} (hB : IsOpen B)
    (hB0 : ∀ e ∈ B, e ≠ 0) {e₀ : d → ℝ} (he₀ : e₀ ∈ B) (hν : ∀ e ∈ B, ν e = rmsRow 0 e ᵥ* A)
    (h : ∀ e ∈ B, ∀ e' ∈ B, sc_csr Γ Γd Γ0 Γd0 ν e e' = 0) : Γd = -(A * Γ + Γ * Aᵀ) := by
  have h1 : A * Γ + Γ * Aᵀ + Γd = 0 := by
    refine affine_matrix_eq_zero_csr hd (c := 0) hB he₀ (hB0 _ he₀) fun x hx => ?_
    -- for a fixed `n` the score is a constant minus a linear function of `n'`
    refine (affine_eq_zero_csr hd (c := (ν x ᵥ* Γ0) ⬝ᵥ rmsRow 0 x + (rmsRow 0 x ᵥ* Γ0) ⬝ᵥ ν x
      + (rmsRow 0 x ᵥ* Γd0) ⬝ᵥ rmsRow 0 x) hB he₀ (hB0 _ he₀) fun x' hx' => ?_).1
    have h2 := h x hx x' hx'
    unfold sc_csr scoreChange at h2
    rw [← sub_eq_zero.1 h2, hν x hx, hν x' hx', dotProduct_comm, vecMul_add, vecMul_add,
      add_dotProduct, add_dotProduct, vecMul_vecMul, ← vecMul_vecMul _ Γ Aᵀ, vecMul_transpose,
      dotProduct_comm (A *ᵥ _), dotProduct_mulVec, dotProduct_comm (_ ᵥ* A)]
  rw [← add_eq_zero_iff_eq_neg', h1]

omit [DecidableEq d] in
/-- `x K x^T = 0` for an antisymmetric matrix `K`. -/
private theorem antisymm_dot_csr {K : Matrix d d ℝ} (hK : K ∈ antisymmetric d) (x : d → ℝ) :
    (x ᵥ* K) ⬝ᵥ x = 0 := by
  have h1 : Kᵀ = -K := hK
  have h2 : (x ᵥ* K) ⬝ᵥ x = -((x ᵥ* K) ⬝ᵥ x) := by
    conv_lhs => rw [← dotProduct_mulVec, ← vecMul_transpose, h1, vecMul_neg, dotProduct_neg,
      dotProduct_comm]
  linarith

/-- **The change of basis of the whole network.** If `e X + z` is a multiple of `e` near one row,
with `X` antisymmetric, then `X = 0` and `z = 0`. -/
private theorem skip_csr (hd : 2 ≤ Fintype.card d) {X : Matrix d d ℝ} (hX : X ∈ antisymmetric d)
    {z : d → ℝ} {B : Set (d → ℝ)} (hB : IsOpen B) (hB0 : ∀ e ∈ B, e ≠ 0) {e₀ : d → ℝ}
    (he₀ : e₀ ∈ B) (h : ∀ e ∈ B, ∃ τ : ℝ, e ᵥ* X + z = τ • rmsRow 0 e) : X = 0 ∧ z = 0 := by
  have h1 : ∀ e ∈ B, wedge z (rmsRow 0 e) = 0 ∧ wedge (e ᵥ* X) (rmsRow 0 e) = 0 := by
    intro e he
    obtain ⟨r, hr0, hr1, hr⟩ := exists_scale_csr hB he
    obtain ⟨τ, h2⟩ := h e he
    obtain ⟨τ', h3⟩ := h _ hr
    rw [rmsRow_zero_smul_csr hr0, smul_vecMul] at h3
    have h4 : ∀ j k, (e ᵥ* X) j * rmsRow 0 e k - (e ᵥ* X) k * rmsRow 0 e j = 0 := by
      intro j k
      have a1 := congrFun h2 j
      have a2 := congrFun h2 k
      have a3 := congrFun h3 j
      have a4 := congrFun h3 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 a3 a4
      refine (mul_eq_zero.1 (?_ : (1 - r) * _ = 0)).resolve_left (sub_ne_zero.2 hr1.symm)
      linear_combination rmsRow 0 e k * a1 - rmsRow 0 e j * a2 - rmsRow 0 e k * a3
        + rmsRow 0 e j * a4
    refine ⟨?_, Matrix.ext h4⟩
    ext j k
    have a1 := congrFun h2 j
    have a2 := congrFun h2 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2
    show z j * rmsRow 0 e k - z k * rmsRow 0 e j = 0
    linear_combination rmsRow 0 e k * a1 - rmsRow 0 e j * a2 - h4 j k
  refine ⟨matrix_eq_zero_csr hB he₀ fun e he => ?_,
    eq_zero_of_wedge_csr hd hB hB0 he₀ fun e he => (h1 e he).1⟩
  -- `e X` is parallel to `e` and orthogonal to it
  funext j
  have h2 := antisymm_dot_csr hX (rmsRow 0 e)
  have h3 := rmsRow_dot_self_csr hd (hB0 e he)
  have h4 : ∀ j k, (e ᵥ* X) j * rmsRow 0 e k = (e ᵥ* X) k * rmsRow 0 e j := fun j k =>
    sub_eq_zero.1 (congrFun (congrFun (h1 e he).2 j) k)
  have h5 : (e ᵥ* X) ⬝ᵥ rmsRow 0 e = 0 := by
    calc (e ᵥ* X) ⬝ᵥ rmsRow 0 e
        = ((rad_csr e • rmsRow 0 e) ᵥ* X) ⬝ᵥ rmsRow 0 e := by
          rw [rad_smul_rmsRow_csr hd (hB0 e he)]
      _ = 0 := by rw [smul_vecMul, smul_dotProduct, h2, smul_zero]
  have h6 : (e ᵥ* X) j * (rmsRow 0 e ⬝ᵥ rmsRow 0 e) = ((e ᵥ* X) ⬝ᵥ rmsRow 0 e) * rmsRow 0 e j := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, h4 j k]
    ring
  rw [h5, h3, zero_mul] at h6
  exact (mul_eq_zero.1 h6).resolve_right (card_pos_csr hd).ne'

/-! ### The heads -/

omit [DecidableEq d] in
/-- The change of the heads when only head `i` gives a weight to the other token. -/
private theorem headsChange_single_csr (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ) (i : H) (t : ℝ)
    (n n' x x' : d → ℝ) : headsChange P Cd Γ Γd Γ0 Γd0 (Pi.single i t) n n' x x'
      = t • ((x' - x) ᵥ* P i + (n' - n) ᵥ* Cd i)
        + (t * (1 - t) * scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x')
          • ((n' - n) ᵥ* P i) := by
  unfold headsChange
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp only [zero_smul, zero_mul, add_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

omit [DecidableEq d] in
/-- The state `h` when only head `i` gives a weight to the other token. -/
private theorem state_single_csr (P : H → Matrix d d ℝ) (i : H) (t : ℝ) (x : d → ℝ) :
    ∑ j, (Pi.single i t : H → ℝ) j • (x ᵥ* P j) = t • (x ᵥ* P i) := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

omit [Fintype d] [DecidableEq d] in
/-- The equations for the weights `0`, `1/2` and `1` of one head give (star). -/
private theorem star_of_csr {n y b g : d → ℝ} {κ m σ : ℝ} (hσ : σ ≠ 0) (h0 : g = m • σ • n)
    (h1 : ∃ a : ℝ, g + b = a • (σ • n + y))
    (h2 : ∃ a : ℝ, g + (1 / 2 : ℝ) • b + (1 / 4 * κ) • y = a • (σ • n + (1 / 2 : ℝ) • y)) :
    wedge b y = (κ * σ) • wedge y n ∧ wedge b n = (m - κ) • wedge y n := by
  obtain ⟨a₁, h1⟩ := h1
  obtain ⟨a₂, h2⟩ := h2
  rw [h0] at h1 h2
  have e1 : ∀ j, m * (σ * n j) + b j = a₁ * (σ * n j + y j) := fun j => congrFun h1 j
  have e2 : ∀ j, m * (σ * n j) + 1 / 2 * b j + 1 / 4 * κ * y j = a₂ * (σ * n j + 1 / 2 * y j) :=
    fun j => congrFun h2 j
  have f1 : ∀ j k, (b j * y k - b k * y j) = κ * σ * (y j * n k - y k * n j) := by
    intro j k
    linear_combination 2 * (σ * n k + y k) * e1 j - 2 * (σ * n j + y j) * e1 k
      - 4 * (σ * n k + 1 / 2 * y k) * e2 j + 4 * (σ * n j + 1 / 2 * y j) * e2 k
  refine ⟨Matrix.ext f1, Matrix.ext fun j k => ?_⟩
  show b j * n k - b k * n j = (m - κ) * (y j * n k - y k * n j)
  refine mul_left_cancel₀ hσ ?_
  linear_combination (σ * n k + y k) * e1 j - (σ * n j + y j) * e1 k - f1 j k

omit [Fintype d] [DecidableEq d] in
/-- A quadratic polynomial, plus a multiple of `v + t y`, gives a wedge product with `v + t y` that
is a polynomial of degree at most `3`. -/
private theorem wedge_poly_csr (p₀ p₁ p₂ v y : d → ℝ) : ∃ q : ℕ → Matrix d d ℝ, ∀ t a : ℝ,
    wedge (p₀ + t • p₁ + t ^ 2 • p₂ + a • (v + t • y)) (v + t • y)
      = ∑ m ∈ Finset.range 4, t ^ m • q m := by
  refine ⟨fun m => if m = 0 then wedge p₀ v else if m = 1 then wedge p₀ y + wedge p₁ v
    else if m = 2 then wedge p₁ y + wedge p₂ v else wedge p₂ y, fun t a => ?_⟩
  ext j k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, wedge, of_apply, Pi.add_apply, Pi.smul_apply]
  norm_num [wedge]
  ring

/-! ### The directions from `e₀` to the other words -/

/-- **An open set of directions.** The directions `N_0(e') - N_0(e₀)` with `e'` near `e₀`, with
their positive multiples, fill a nonempty open set. -/
private theorem exists_directions_csr (hd : 2 ≤ Fintype.card d) {e₀ : d → ℝ} (he₀ : e₀ ≠ 0)
    {W : Set (d → ℝ)} (hW : IsOpen W) (hW0 : e₀ ∈ W) :
    ∃ U : Set (d → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ e' ∈ W, ∃ s : ℝ, 0 < s ∧
      rmsRow 0 e' - rmsRow 0 e₀ = s • y := by
  obtain ⟨n, hn⟩ : ∃ n : d → ℝ, n = rmsRow 0 e₀ := ⟨_, rfl⟩
  have hnn : n ⬝ᵥ n = Fintype.card d := by rw [hn]; exact rmsRow_dot_self_csr hd he₀
  have hc := card_pos_csr hd
  have hρ := rad_pos_csr hd he₀
  -- the line from `n` along `y` meets the sphere again at `s = -2 (y n^T) / |y|²`
  obtain ⟨σ, hσ⟩ : ∃ σ : (d → ℝ) → ℝ, σ = fun y => -2 * (y ⬝ᵥ n) / (y ⬝ᵥ y) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (d → ℝ) → d → ℝ, E = fun y => e₀ + (rad_csr e₀ * σ y) • y := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Set (d → ℝ), O = {y | y ⬝ᵥ n < 0} := ⟨_, rfl⟩
  have hdot : Continuous fun y : d → ℝ => y ⬝ᵥ n := by fun_prop
  have hdot2 : Continuous fun y : d → ℝ => y ⬝ᵥ y := by fun_prop
  have hyy : ∀ y : d → ℝ, y ≠ 0 → 0 < y ⬝ᵥ y := fun y hy =>
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hy))
  have hO0 : ∀ y ∈ O, y ≠ 0 := by
    intro y hy h0
    rw [hO] at hy
    have h1 : y ⬝ᵥ n < 0 := hy
    rw [h0, zero_dotProduct] at h1
    exact lt_irrefl _ h1
  have hOo : IsOpen O := by rw [hO]; exact isOpen_lt hdot continuous_const
  have hEc : ∀ y : d → ℝ, y ≠ 0 → ContinuousAt E y := by
    intro y hy
    have h1 : ContinuousAt σ y := by
      rw [hσ]
      exact ((continuous_const.mul hdot).continuousAt).div hdot2.continuousAt (hyy y hy).ne'
    rw [hE]
    exact continuousAt_const.add ((continuousAt_const.mul h1).smul continuousAt_id)
  refine ⟨O ∩ E ⁻¹' W, ContinuousOn.isOpen_inter_preimage
    (fun y hy => (hEc y (hO0 y hy)).continuousWithinAt) hOo hW, ?_, ?_⟩
  · -- a row `u ≠ 0` orthogonal to `n`, and the directions `u - τ n` for small `τ > 0`
    obtain ⟨u, hu0, hu⟩ : ∃ u : d → ℝ, u ≠ 0 ∧ u ⬝ᵥ n = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
        rw [hn]; exact Function.ne_iff.1 (rmsRow_ne_zero_csr hd he₀)
      have : Nontrivial d := Fintype.one_lt_card_iff_nontrivial.1 hd
      obtain ⟨k, hk⟩ := exists_ne j
      refine ⟨n k • Pi.single j 1 - n j • Pi.single k 1, fun h => hj ?_, ?_⟩
      · have h1 := congrFun h k
        simpa [Pi.single_eq_of_ne hk] using h1
      · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct,
          single_one_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
    have hl : Continuous fun τ : ℝ => u - τ • n := by fun_prop
    have h1 : ContinuousAt (fun τ : ℝ => E (u - τ • n)) 0 :=
      ContinuousAt.comp (g := E) (f := fun τ : ℝ => u - τ • n)
        (by simpa using hEc u hu0) hl.continuousAt
    have h2 : E (u - (0 : ℝ) • n) = e₀ := by
      rw [hE, hσ]
      simp [hu]
    have h3 : ∀ᶠ τ : ℝ in 𝓝 0, E (u - τ • n) ∈ W :=
      h1.eventually_mem (hW.mem_nhds (by rw [h2]; exact hW0))
    obtain ⟨τ, hτ, hτ0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi 0 ∈ 𝓝[>] (0 : ℝ))).exists
    refine ⟨u - τ • n, ?_, hτ⟩
    rw [hO]
    show (u - τ • n) ⬝ᵥ n < 0
    rw [sub_dotProduct, smul_dotProduct, hu, hnn, smul_eq_mul, zero_sub]
    exact neg_neg_of_pos (mul_pos hτ0 hc)
  · rintro y ⟨hy, hyW⟩
    have hy0 := hyy y (hO0 y hy)
    have hyn : y ⬝ᵥ n < 0 := by rw [hO] at hy; exact hy
    refine ⟨E y, hyW, σ y, ?_, ?_⟩
    · rw [hσ]
      exact div_pos (by linarith) hy0
    · -- `n + s y` lies on the sphere
      have h1 : E y = rad_csr e₀ • (n + σ y • y) := by
        rw [hE, smul_add, hn, rad_smul_rmsRow_csr hd he₀, smul_smul]
      have h2 : (n + σ y • y) ⬝ᵥ (n + σ y • y) = Fintype.card d := by
        have h3 : σ y * (y ⬝ᵥ y) = -2 * (y ⬝ᵥ n) := by
          rw [hσ]
          exact div_mul_cancel₀ _ hy0.ne'
        rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, hnn, dotProduct_comm n y]
        simp only [smul_eq_mul]
        linear_combination σ y * h3
      have h4 : rmsRow 0 (n + σ y • y) = n + σ y • y := by
        rw [rmsRow, h2, div_self hc.ne', add_zero, Real.sqrt_one, inv_one, one_smul]
      rw [h1, rmsRow_zero_smul_csr hρ, h4, ← hn, add_sub_cancel_left]

/-! ### The later blocks -/

omit [DecidableEq d] [DecidableEq H] in
/-- The change of the heads when all heads give the same weight to the other token. -/
private theorem headsChange_const_csr (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ) (t : ℝ)
    (n n' x x' : d → ℝ) : headsChange P Cd Γ Γd Γ0 Γd0 (fun _ => t) n n' x x'
      = t • ∑ i, ((x' - x) ᵥ* P i + (n' - n) ᵥ* Cd i)
        + (t * (1 - t)) • ∑ i, scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x'
          • ((n' - n) ᵥ* P i) := by
  unfold headsChange
  rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]

omit [DecidableEq H] in
/-- **The change of the later blocks is constant, modulo multiples of the row.** With `e = e₀` and
the same weight `t` in all heads, `h = v₀ + t x`, and `f(h) ∧ h` is a polynomial of degree at most
`3` in `t`. -/
private theorem later_blocks_csr (hd : 2 ≤ Fintype.card d) {e₀ : d → ℝ} (he₀ : e₀ ≠ 0)
    {P : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1)
    {δ f : (d → ℝ) → (d → ℝ)} (hf : AnalyticAt ℝ f (e₀ + rmsRow 0 e₀)) {Y : Matrix d d ℝ}
    (hhom : ∀ᶠ v in 𝓝 (e₀ + rmsRow 0 e₀), ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ, f (c • v) = f v + a • v)
    {Cd : H → Matrix d d ℝ} {Γ Γd : S → H → Matrix d d ℝ} {Γ0 Γd0 : H → Matrix d d ℝ} (s₁ : S)
    (h1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (e₀, e₀), ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) →
      ∀ h : d → ℝ, h = p.1 + rmsRow 0 p.1
          + ∑ i, ω i • ((rmsRow 0 p.2 - rmsRow 0 p.1) ᵥ* P i) →
      ∃ a : ℝ, δ p.1 + fderiv ℝ (rmsRow 0) p.1 (δ p.1) + rmsRow 0 p.1 ᵥ* ∑ i, Cd i
          + headsChange P Cd (Γ s) (Γd s) Γ0 Γd0 ω (rmsRow 0 p.1) (rmsRow 0 p.2)
              (fderiv ℝ (rmsRow 0) p.1 (δ p.1)) (fderiv ℝ (rmsRow 0) p.2 (δ p.2))
          + h ᵥ* Y + f h = a • h) :
    ∃ z : d → ℝ, ∀ᶠ v in 𝓝 (e₀ + rmsRow 0 e₀), ∃ a : ℝ, f v = z + a • v := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : d → ℝ, v₀ = e₀ + rmsRow 0 e₀ := ⟨_, rfl⟩
  have hv0 : v₀ ≠ 0 := by
    have h2 : v₀ = (rad_csr e₀ + 1) • rmsRow 0 e₀ := by
      rw [add_smul, one_smul, rad_smul_rmsRow_csr hd he₀, hv₀]
    rw [h2]
    exact smul_ne_zero (add_pos (rad_pos_csr hd he₀) one_pos).ne' (rmsRow_ne_zero_csr hd he₀)
  rw [← hv₀] at hf hhom ⊢
  refine exists_vector_mod_row hd hv0 hf hhom ?_
  have h2 := h1.curry_nhds.self_of_nhds
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 h2
  obtain ⟨U, hUo, hUn, hU⟩ := exists_directions_csr hd he₀ hWo hW0
  refine ⟨U, hUo, hUn, fun y hy => ?_⟩
  obtain ⟨e', he', s, hs, hx⟩ := hU y hy
  -- the parts of the change of the heads that are linear and quadratic in the weight
  obtain ⟨β, hβ⟩ : ∃ β : d → ℝ, β = ∑ i, ((fderiv ℝ (rmsRow 0) e' (δ e')
      - fderiv ℝ (rmsRow 0) e₀ (δ e₀)) ᵥ* P i + (rmsRow 0 e' - rmsRow 0 e₀) ᵥ* Cd i) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : d → ℝ, η = ∑ i, scoreChange (Γ s₁ i) (Γd s₁ i) (Γ0 i) (Γd0 i)
      (rmsRow 0 e₀) (rmsRow 0 e') (fderiv ℝ (rmsRow 0) e₀ (δ e₀))
      (fderiv ℝ (rmsRow 0) e' (δ e')) • ((rmsRow 0 e' - rmsRow 0 e₀) ᵥ* P i) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : d → ℝ, g = δ e₀ + fderiv ℝ (rmsRow 0) e₀ (δ e₀)
      + rmsRow 0 e₀ ᵥ* ∑ i, Cd i := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := wedge_poly_csr (-(g + v₀ ᵥ* Y)) (-(s⁻¹ • (β + η) + y ᵥ* Y))
    ((s⁻¹ ^ 2) • η) v₀ y
  refine ⟨q, ?_⟩
  have hts : ∀ᶠ t : ℝ in 𝓝[>] 0, t < s := (gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hts] with t ht0 hts
  have ht0' : (0 : ℝ) < t := ht0
  have hr : t * s⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(mul_pos ht0' (inv_pos.2 hs)).le, ?_⟩
    rw [← div_eq_mul_inv]
    exact (div_le_one hs).2 hts.le
  -- all heads give the weight `t / s`, and `h = v₀ + t y`
  have hh : v₀ + t • y = e₀ + rmsRow 0 e₀
      + ∑ i, (fun _ : H => t * s⁻¹) i • ((rmsRow 0 e' - rmsRow 0 e₀) ᵥ* P i) := by
    rw [← Finset.smul_sum, ← Matrix.vecMul_sum, hP1, vecMul_one, hx, smul_smul, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one, hv₀]
  obtain ⟨a, ha⟩ := hW e' he' s₁ (fun _ => t * s⁻¹) (fun _ => hr) _ hh
  have h3 : f (v₀ + t • y) = -(g + v₀ ᵥ* Y) + t • (-(s⁻¹ • (β + η) + y ᵥ* Y))
      + t ^ 2 • ((s⁻¹ ^ 2) • η) + a • (v₀ + t • y) := by
    rw [headsChange_const_csr, ← hβ, ← hη, ← hg, add_vecMul, smul_vecMul] at ha
    funext j
    have h4 := congrFun ha j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h4 ⊢
    linear_combination h4
  rw [h3, hq]

omit [DecidableEq d] in
/-- The equations of `core_sphere_residual` when only head `i` gives a weight `t` to the other
token, without `f`. -/
private theorem one_head_csr {e₀ : d → ℝ} (he₀ : e₀ ≠ 0) {P : H → Matrix d d ℝ}
    {δ f : (d → ℝ) → (d → ℝ)} {Y : Matrix d d ℝ}
    {Cd : H → Matrix d d ℝ} {Γ Γd : S → H → Matrix d d ℝ} {Γ0 Γd0 : H → Matrix d d ℝ}
    (h1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (e₀, e₀), ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) →
      ∀ h : d → ℝ, h = p.1 + rmsRow 0 p.1
          + ∑ i, ω i • ((rmsRow 0 p.2 - rmsRow 0 p.1) ᵥ* P i) →
      ∃ a : ℝ, δ p.1 + fderiv ℝ (rmsRow 0) p.1 (δ p.1) + rmsRow 0 p.1 ᵥ* ∑ i, Cd i
          + headsChange P Cd (Γ s) (Γd s) Γ0 Γd0 ω (rmsRow 0 p.1) (rmsRow 0 p.2)
              (fderiv ℝ (rmsRow 0) p.1 (δ p.1)) (fderiv ℝ (rmsRow 0) p.2 (δ p.2))
          + h ᵥ* Y + f h = a • h)
    {z : d → ℝ} (hz : ∀ᶠ v in 𝓝 (e₀ + rmsRow 0 e₀), ∃ a : ℝ, f v = z + a • v)
    {ν : (d → ℝ) → d → ℝ} (hν : ν = fun e => fderiv ℝ (rmsRow 0) e (δ e)) (i : H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (e₀, e₀), ∀ s, ∃ a : ℝ,
      δ p.1 + ν p.1 + rmsRow 0 p.1 ᵥ* ∑ i, Cd i + (p.1 + rmsRow 0 p.1) ᵥ* Y + z
        + t • br_csr (P i) (Cd i + P i * Y) ν p.1 p.2
        + (t * (1 - t) * sc_csr (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) ν p.1 p.2)
          • yr_csr (P i) p.1 p.2
        = a • (p.1 + rmsRow 0 p.1 + t • yr_csr (P i) p.1 p.2) := by
  -- the state `h` tends to `v₀ = e₀ + N_0(e₀)`
  have hN : ContinuousAt (rmsRow 0 : (d → ℝ) → d → ℝ) e₀ := (analyticAt_rmsRow_csr he₀).continuousAt
  have hN1 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => rmsRow 0 p.1) (e₀, e₀) :=
    ContinuousAt.comp (g := rmsRow 0) (f := Prod.fst) (x := (e₀, e₀)) hN continuousAt_fst
  have hN2 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => rmsRow 0 p.2) (e₀, e₀) :=
    ContinuousAt.comp (g := rmsRow 0) (f := Prod.snd) (x := (e₀, e₀)) hN continuousAt_snd
  have hst : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) =>
      p.1 + rmsRow 0 p.1 + t • yr_csr (P i) p.1 p.2) (e₀, e₀) := by
    have hc : Continuous fun q : (d → ℝ) × (d → ℝ) × (d → ℝ) =>
        q.1 + q.2.1 + t • ((q.2.2 - q.2.1) ᵥ* P i) := by
      fun_prop
    have h2 := ContinuousAt.comp (f := fun p : (d → ℝ) × (d → ℝ) =>
      (p.1, rmsRow 0 p.1, rmsRow 0 p.2)) (x := (e₀, e₀)) hc.continuousAt
      (continuousAt_fst.prodMk (hN1.prodMk hN2))
    exact h2
  have hst0 : e₀ + rmsRow 0 e₀ + t • yr_csr (P i) e₀ e₀ = e₀ + rmsRow 0 e₀ := by
    unfold yr_csr
    rw [sub_self, zero_vecMul, smul_zero, add_zero]
  have hfz := hst.eventually (p := fun v => ∃ a : ℝ, f v = z + a • v) (by
    show ∀ᶠ v in 𝓝 (e₀ + rmsRow 0 e₀ + t • yr_csr (P i) e₀ e₀), _
    rw [hst0]
    exact hz)
  filter_upwards [h1, hfz] with p hp hfp s
  obtain ⟨a', ha'⟩ := hfp
  have hω : ∀ j, (Pi.single i t : H → ℝ) j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]
      exact ht
    · rw [Pi.single_eq_of_ne hj]
      exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, ha⟩ := hp s (Pi.single i t) hω (p.1 + rmsRow 0 p.1 + t • yr_csr (P i) p.1 p.2)
    (by rw [state_single_csr]; rfl)
  refine ⟨a - a', ?_⟩
  rw [headsChange_single_csr, ha', add_vecMul Y (p.1 + rmsRow 0 p.1), smul_vecMul] at ha
  unfold br_csr sc_csr
  rw [vecMul_add (Cd i), ← vecMul_vecMul, hν]
  unfold yr_csr at ha ⊢
  funext j
  have h4 := congrFun ha j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢
  linear_combination h4

/-- **The directions with free attention weights for `ε = 0`, with skips,** in the limit of small
writes of the later blocks. -/
theorem core_sphere_residual (hd : 2 ≤ Fintype.card d) {e₀ : d → ℝ} (he₀ : e₀ ≠ 0)
    {P : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1)
    (hP0 : ∀ i, P i ≠ 0)
    {δ f : (d → ℝ) → (d → ℝ)} (hδ : AnalyticAt ℝ δ e₀) (hf : AnalyticAt ℝ f (e₀ + rmsRow 0 e₀))
    {Y : Matrix d d ℝ} (hY : Y ∈ antisymmetric d)
    (hhom : ∀ᶠ v in 𝓝 (e₀ + rmsRow 0 e₀), ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ, f (c • v) = f v + a • v)
    {Cd : H → Matrix d d ℝ} {Γ Γd : S → H → Matrix d d ℝ} {Γ0 Γd0 : H → Matrix d d ℝ} (s₁ : S)
    (h1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (e₀, e₀), ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) →
      ∀ h : d → ℝ, h = p.1 + rmsRow 0 p.1
          + ∑ i, ω i • ((rmsRow 0 p.2 - rmsRow 0 p.1) ᵥ* P i) →
      ∃ a : ℝ, δ p.1 + fderiv ℝ (rmsRow 0) p.1 (δ p.1) + rmsRow 0 p.1 ᵥ* ∑ i, Cd i
          + headsChange P Cd (Γ s) (Γd s) Γ0 Γd0 ω (rmsRow 0 p.1) (rmsRow 0 p.2)
              (fderiv ℝ (rmsRow 0) p.1 (δ p.1)) (fderiv ℝ (rmsRow 0) p.2 (δ p.2))
          + h ᵥ* Y + f h = a • h) :
    ∃ μ : ℝ, (∀ᶠ e in 𝓝 e₀, δ e = e ᵥ* (μ • (1 : Matrix d d ℝ) - Y)) ∧
      (∀ i, Cd i = P i * (μ • (1 : Matrix d d ℝ) - Y) + Y * P i) ∧
      (∀ s i, Γd s i = Y * Γ s i + Γ s i * Yᵀ) ∧
      ∀ᶠ v in 𝓝 (e₀ + rmsRow 0 e₀), ∃ a : ℝ, f v = a • v := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the later blocks
  obtain ⟨z, hz⟩ := later_blocks_csr hd he₀ hP1 hf hhom s₁ h1
  obtain ⟨ν, hν⟩ : ∃ ν : (d → ℝ) → d → ℝ, ν = fun e => fderiv ℝ (rmsRow 0) e (δ e) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix d d ℝ, C = ∑ i, Cd i := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (d → ℝ) → d → ℝ, g = fun e => δ e + ν e + rmsRow 0 e ᵥ* C
      + (e + rmsRow 0 e) ᵥ* Y + z := ⟨_, rfl⟩
  obtain ⟨i₀⟩ : Nonempty H := by
    by_contra hH
    rw [not_nonempty_iff] at hH
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hP1
    exact zero_ne_one hP1
  -- the equations with one head and the weights `0`, `1/2` and `1`
  have hE := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) =>
    eventually_all.2 fun i : H => one_head_csr (P := P) he₀ h1 hz hν i ht
  have hE0 := hE 0 ⟨le_rfl, zero_le_one⟩
  have hE2 := hE (1 / 2) ⟨by norm_num, by norm_num⟩
  have hE1 := hE 1 ⟨zero_le_one, le_rfl⟩
  -- an open set `B` of words for which everything holds
  obtain ⟨B, hB, he₀B, hB0, hBδ, hBE⟩ : ∃ B : Set (d → ℝ), IsOpen B ∧ e₀ ∈ B ∧
      (∀ e ∈ B, e ≠ 0) ∧ (∀ e ∈ B, AnalyticAt ℝ δ e) ∧ ∀ e ∈ B, ∀ e' ∈ B, ∀ i,
        (∃ a : ℝ, g e = a • (e + rmsRow 0 e)) ∧ ∀ s,
        (∃ a : ℝ, g e + (1 / 2 : ℝ) • br_csr (P i) (Cd i + P i * Y) ν e e'
          + (1 / 4 * sc_csr (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) ν e e') • yr_csr (P i) e e'
          = a • (e + rmsRow 0 e + (1 / 2 : ℝ) • yr_csr (P i) e e')) ∧
        ∃ a : ℝ, g e + br_csr (P i) (Cd i + P i * Y) ν e e'
          = a • (e + rmsRow 0 e + yr_csr (P i) e e') := by
    obtain ⟨U, V, hU, heU, hV, heV, hUV⟩ :=
      mem_nhds_prod_iff'.1 (hE0.and (hE2.and hE1))
    obtain ⟨W, hW, hWo, heW⟩ := eventually_nhds_iff.1
      ((eventually_ne_nhds he₀).and hδ.eventually_analyticAt)
    refine ⟨U ∩ V ∩ W, (hU.inter hV).inter hWo, ⟨⟨heU, heV⟩, heW⟩, fun e he => (hW e he.2).1,
      fun e he => (hW e he.2).2, fun e he e' he' i => ?_⟩
    obtain ⟨k0, k2, k1⟩ := hUV (show (e, e') ∈ U ×ˢ V from ⟨he.1.1, he'.1.2⟩)
    rw [hg, hC]
    refine ⟨?_, fun s => ⟨?_, ?_⟩⟩
    · obtain ⟨a, ha⟩ := k0 i s₁
      refine ⟨a, ?_⟩
      simpa only [zero_smul, zero_mul, add_zero] using ha
    · obtain ⟨a, ha⟩ := k2 i s
      refine ⟨a, ?_⟩
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num] at ha
      exact ha
    · obtain ⟨a, ha⟩ := k1 i s
      refine ⟨a, ?_⟩
      simpa only [sub_self, mul_zero, zero_mul, zero_smul, add_zero, one_smul] using ha
  have hv : ∀ e ∈ B, e + rmsRow 0 e = (rad_csr e + 1) • rmsRow 0 e := fun e he => by
    rw [add_smul, one_smul, rad_smul_rmsRow_csr hd (hB0 e he)]
  have hvv : ∀ e ∈ B, (e + rmsRow 0 e) ⬝ᵥ (e + rmsRow 0 e) ≠ 0 := fun e he => by
    rw [hv e he]
    exact dotProduct_self_eq_zero.not.2 (smul_ne_zero
      (add_pos (rad_pos_csr hd (hB0 e he)) one_pos).ne' (rmsRow_ne_zero_csr hd (hB0 e he)))
  -- the number `μ(e)`
  obtain ⟨μ, hμ⟩ : ∃ μ : (d → ℝ) → ℝ, μ = fun e =>
      (g e ⬝ᵥ (e + rmsRow 0 e)) / ((e + rmsRow 0 e) ⬝ᵥ (e + rmsRow 0 e)) := ⟨_, rfl⟩
  have hgμ : ∀ e ∈ B, g e = μ e • (e + rmsRow 0 e) := by
    intro e he
    obtain ⟨a, ha⟩ := (hBE e he e he i₀).1
    have h2 : μ e = a := by
      rw [hμ]
      show (g e ⬝ᵥ (e + rmsRow 0 e)) / ((e + rmsRow 0 e) ⬝ᵥ (e + rmsRow 0 e)) = a
      rw [ha, smul_dotProduct, smul_eq_mul, mul_div_assoc, div_self (hvv e he), mul_one]
    rw [h2, ha]
  -- continuity on `B`
  have hNc : ContinuousOn (rmsRow 0 : (d → ℝ) → d → ℝ) B := fun e he =>
    (analyticAt_rmsRow_csr (hB0 e he)).continuousAt.continuousWithinAt
  have hδc : ContinuousOn δ B := fun e he => (hBδ e he).continuousAt.continuousWithinAt
  have hνc : ContinuousOn ν B := by
    rw [hν]
    exact fun e he => ((analyticAt_rmsRow_csr (hB0 e he)).fderiv.continuousAt.clm_apply
      (hBδ e he).continuousAt).continuousWithinAt
  have hgc : ContinuousOn g B := by
    have hc : Continuous fun q : ((d → ℝ) × (d → ℝ)) × ((d → ℝ) × (d → ℝ)) =>
        q.2.1 + q.2.2 + q.1.2 ᵥ* C + (q.1.1 + q.1.2) ᵥ* Y + z := by
      fun_prop
    have h2 := hc.comp_continuousOn ((continuousOn_id.prodMk hNc).prodMk (hδc.prodMk hνc))
    rw [hg]
    exact h2
  have hμc : ContinuousOn μ B := by
    have hc : Continuous fun q : (d → ℝ) × (d → ℝ) => q.1 ⬝ᵥ q.2 := by fun_prop
    have h2 : ContinuousOn (fun e : d → ℝ => e + rmsRow 0 e) B := continuousOn_id.add hNc
    have h3 := hc.comp_continuousOn (hgc.prodMk h2)
    have h4 := hc.comp_continuousOn (h2.prodMk h2)
    rw [hμ]
    exact ContinuousOn.div h3 h4 hvv
  -- equation (star) for every head
  have hst : ∀ s i, Star_csr (P i) (Cd i + P i * Y) (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) ν μ B := by
    intro s i e he e' he'
    obtain ⟨-, h2⟩ := hBE e he e' he' i
    obtain ⟨k2, k1⟩ := h2 s
    rw [hv e he] at k1 k2
    exact star_of_csr (add_pos (rad_pos_csr hd (hB0 e he)) one_pos).ne'
      (by rw [hgμ e he, hv e he]) k1 k2
  -- `ν` depends only on the direction of the word
  have hsc : ∀ e ∈ B, ∀ c : ℝ, 0 < c → c • e ∈ B → ν (c • e) = ν e := by
    intro e he c hc hce
    have h2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      nu_scale_aux_csr hd hB hB0 (hst s₁ i) he hc hce
    rw [← Matrix.vecMul_sum, hP1, vecMul_one, Finset.sum_const_zero] at h2
    exact sub_eq_zero.1 h2
  have hz0 := fun s i => star_zero_csr hd (hP0 i) hB hB0 hνc hμc (hst s i) hsc
  have hνt : ∀ e ∈ B, ν e ⬝ᵥ rmsRow 0 e = 0 := fun e he => by
    rw [hν]
    exact fderiv_dot_csr hd (hB0 e he) _
  obtain ⟨A, hA, hνA, hμ0, hCh⟩ := end_csr hd hP1 hB hB0 he₀B hνt
    fun i e he e' he' => (hz0 s₁ i e he e' he').2
  -- the change of the words: `δ(e) = μ e - e Y - z`
  have hCY : C + Y = μ e₀ • (1 : Matrix d d ℝ) - A := by
    have h2 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hCh i
    rw [Finset.sum_add_distrib, ← hC, ← Matrix.sum_mul, hP1, Matrix.one_mul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hP1, ← Matrix.mul_sum, hP1, Matrix.mul_one] at h2
    exact h2
  have hδe : ∀ e ∈ B, δ e + e ᵥ* Y + z = μ e₀ • e := by
    intro e he
    have h2 := hgμ e he
    have h3 : rmsRow 0 e ᵥ* C + rmsRow 0 e ᵥ* Y = μ e₀ • rmsRow 0 e - rmsRow 0 e ᵥ* A := by
      rw [← vecMul_add, hCY, vecMul_sub, vecMul_smul, vecMul_one]
    rw [hμ0 e he, hg] at h2
    have h4 : δ e + ν e + rmsRow 0 e ᵥ* C + (e + rmsRow 0 e) ᵥ* Y + z
        = μ e₀ • (e + rmsRow 0 e) := h2
    rw [hνA e he, add_vecMul] at h4
    funext j
    have a1 := congrFun h3 j
    have a2 := congrFun h4 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 ⊢
    linear_combination a2 - a1
  -- `A = -Y` and `z = 0`
  obtain ⟨hX, hz00⟩ := skip_csr hd (X := A + Y) (Submodule.add_mem _ hA hY) (z := z) hB hB0 he₀B
    (by
      intro e he
      obtain ⟨τ, hτ⟩ := exists_fderiv_csr hd (hB0 e he) (δ e)
      have h2 : fderiv ℝ (rmsRow 0) e (δ e) = rmsRow 0 e ᵥ* A := by
        rw [← hνA e he, hν]
      rw [h2, ← smul_vecMul, rad_smul_rmsRow_csr hd (hB0 e he)] at hτ
      refine ⟨μ e₀ * rad_csr e - τ, ?_⟩
      have h3 := hδe e he
      have h4 := rad_smul_rmsRow_csr hd (hB0 e he)
      rw [vecMul_add]
      funext j
      have a1 := congrFun hτ j
      have a2 := congrFun h3 j
      have a3 := congrFun h4 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a1 a2 a3 ⊢
      linear_combination a2 - a1 - μ e₀ * a3)
  have hAY : A = -Y := eq_neg_of_add_eq_zero_left hX
  refine ⟨μ e₀, ?_, fun i => ?_, fun s i => ?_, ?_⟩
  · filter_upwards [hB.mem_nhds he₀B] with e he
    have h2 := hδe e he
    rw [hz00, add_zero] at h2
    rw [vecMul_sub, vecMul_smul, vecMul_one, ← h2, add_sub_cancel_right]
  · have h2 := hCh i
    rw [hAY, Matrix.neg_mul, sub_neg_eq_add] at h2
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, eq_sub_of_add_eq h2]
    abel
  · rw [score_csr hd hB hB0 he₀B hνA fun e he e' he' => (hz0 s i e he e' he').1, hAY,
      transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_add, neg_neg, neg_neg]
  · filter_upwards [hz] with v hv
    obtain ⟨a, ha⟩ := hv
    exact ⟨a, by rw [ha, hz00, zero_add]⟩

end Skips
