import SkipsLean.OneHot.Koszul

/-!
# The first attention block on one-hot inputs: `ε = 0`, without skips

Paper (extended abstract): the appendix on language models. As `OneHot/CoreExact.lean`, under
pre-RMSNorm with `ε = 0`, where the identities hold up to a multiple of the row. The words are rows
`n` of the sphere `|n|² = d`, near one row `n₀`.
-/

namespace Skips

open Matrix Filter
open scoped Topology

variable {d H S : Type*} [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H]

/-! ### The sphere: perpendicular rows, great circles, the identity principle -/

omit [DecidableEq d] in
private lemma dot_self_nonneg_csp (v : d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

omit [DecidableEq d] in
/-- For `d ≥ 2` every row has a perpendicular row of a given length. -/
private lemma exists_perp_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R) (v : d → ℝ) :
    ∃ w : d → ℝ, w ⬝ᵥ w = R ∧ w ⬝ᵥ v = 0 := by
  let f : (d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w ⬝ᵥ v
      map_add' := fun a b => add_dotProduct a b v
      map_smul' := fun c a => smul_dotProduct c a v }
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_self, Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hwv : w ⬝ᵥ v = 0 := hw
  have hpos : 0 < w ⬝ᵥ w := by
    rcases (dot_self_nonneg_csp w).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hw0
  refine ⟨Real.sqrt (R / (w ⬝ᵥ w)) • w, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)]
    field_simp
  · rw [smul_dotProduct, hwv, smul_zero]

omit [DecidableEq d] in
/-- Two rows of the sphere lie on a great circle. -/
private lemma exists_circle_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R) {p q : d → ℝ}
    (hp : p ⬝ᵥ p = R) (hq : q ⬝ᵥ q = R) :
    ∃ w : d → ℝ, w ⬝ᵥ w = R ∧ w ⬝ᵥ p = 0 ∧ ∃ θ : ℝ, q = Real.cos θ • p + Real.sin θ • w := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, p ⬝ᵥ q = c * R := ⟨p ⬝ᵥ q / R, by field_simp⟩
  obtain ⟨u, hu⟩ : ∃ u : d → ℝ, u = q - c • p := ⟨_, rfl⟩
  have huu : u ⬝ᵥ u = R * (1 - c ^ 2) := by
    rw [hu]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hp, hq, dotProduct_comm q p, hc]
    ring
  have hup : u ⬝ᵥ p = 0 := by
    rw [hu, sub_dotProduct, smul_dotProduct, hp, dotProduct_comm q p, hc, smul_eq_mul, sub_self]
  have hc2 : 0 ≤ 1 - c ^ 2 := by
    have h := dot_self_nonneg_csp u
    rw [huu] at h
    exact nonneg_of_mul_nonneg_right h hR
  have hcos : Real.cos (Real.arccos c) = c :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  rcases hc2.lt_or_eq with h | h
  · have hs : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 h
    have hss : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 := Real.mul_self_sqrt hc2
    refine ⟨(Real.sqrt (1 - c ^ 2))⁻¹ • u, ?_, ?_, Real.arccos c, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, huu]
      nth_rewrite 3 [← hss]
      generalize Real.sqrt (1 - c ^ 2) = s at hs
      field_simp
    · rw [smul_dotProduct, hup, smul_zero]
    · rw [hcos, hsin, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hu]
      abel
  · obtain ⟨w, hw, hwp⟩ := exists_perp_csp hd hR p
    refine ⟨w, hw, hwp, Real.arccos c, ?_⟩
    have hu0 : u = 0 := dotProduct_self_eq_zero.1 (by rw [huu, ← h, mul_zero])
    rw [hcos, hsin, ← h, Real.sqrt_zero, zero_smul, add_zero]
    exact sub_eq_zero.1 (hu ▸ hu0)

omit [DecidableEq d] in
/-- **The identity principle on the sphere:** an analytic function that vanishes on the sphere near
one point vanishes on the whole sphere. -/
private lemma sphere_identity_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R)
    {F : (d → ℝ) → ℝ} (hF : ∀ n, AnalyticAt ℝ F n) {p : d → ℝ} (hp : p ⬝ᵥ p = R)
    (h : ∀ᶠ n in 𝓝 p, n ⬝ᵥ n = R → F n = 0) {q : d → ℝ} (hq : q ⬝ᵥ q = R) : F q = 0 := by
  obtain ⟨w, hw, hwp, θ, hθ⟩ := exists_circle_csp hd hR hp hq
  -- the great circle through `p` and `q`
  obtain ⟨c, hc⟩ : ∃ c : ℝ → (d → ℝ), c = fun θ => Real.cos θ • p + Real.sin θ • w := ⟨_, rfl⟩
  have hca : ∀ θ, AnalyticAt ℝ c θ := by
    intro θ
    rw [hc]
    exact (Real.analyticAt_cos.smul analyticAt_const).add
      (Real.analyticAt_sin.smul analyticAt_const)
  have hc0 : c 0 = p := by simp [hc]
  have hcS : ∀ θ, c θ ⬝ᵥ c θ = R := by
    intro θ
    simp only [hc, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hp, hw, hwp, dotProduct_comm p w]
    linear_combination R * Real.sin_sq_add_cos_sq θ
  have hG : AnalyticOnNhd ℝ (fun θ => F (c θ)) Set.univ := fun θ _ =>
    AnalyticAt.comp (f := c) (x := θ) (hF (c θ)) (hca θ)
  have hev : (fun θ => F (c θ)) =ᶠ[𝓝 0] fun _ => 0 := by
    have ht : Tendsto c (𝓝 0) (𝓝 p) := by
      have := (hca 0).continuousAt
      rwa [ContinuousAt, hc0] at this
    filter_upwards [ht.eventually h] with θ hθ
    exact hθ (hcS θ)
  have hall := hG.eq_of_eventuallyEq (fun θ _ => analyticAt_const) hev
  have := congrFun hall θ
  rw [hθ]
  simpa only [hc] using this

omit [DecidableEq d] in
/-- **Density on pairs of points of the sphere:** what holds where `F ≠ 0` holds everywhere. -/
private lemma sphere_dense_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R)
    {F : (d → ℝ) → (d → ℝ) → ℝ} (hF1 : ∀ n' n, AnalyticAt ℝ (fun m => F m n') n)
    (hF2 : ∀ n n', AnalyticAt ℝ (fun m => F n m) n') {q q' : d → ℝ} (hq : q ⬝ᵥ q = R)
    (hq' : q' ⬝ᵥ q' = R) (hne : F q q' ≠ 0) {X : Type*} [TopologicalSpace X] [T1Space X] [Zero X]
    {g : (d → ℝ) × (d → ℝ) → X} {n₀ : d → ℝ}
    (hg : ∀ᶠ p in 𝓝 (n₀, n₀), ContinuousAt g p)
    (h : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), p.1 ⬝ᵥ p.1 = R → p.2 ⬝ᵥ p.2 = R →
      F p.1 p.2 ≠ 0 → g p = 0) :
    ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), p.1 ⬝ᵥ p.1 = R → p.2 ⬝ᵥ p.2 = R → g p = 0 := by
  filter_upwards [hg, h.eventually_nhds] with p hgp hp hp1 hp2
  by_contra hgne
  -- near `p` the function `F` vanishes on the sphere
  have hF0 : ∀ᶠ r : (d → ℝ) × (d → ℝ) in 𝓝 (p.1, p.2), r.1 ⬝ᵥ r.1 = R → r.2 ⬝ᵥ r.2 = R →
      F r.1 r.2 = 0 := by
    filter_upwards [hp, hgp.eventually_ne hgne] with r hr hr0 h1 h2
    by_contra hFr
    exact hr0 (hr h1 h2 hFr)
  rw [nhds_prod_eq] at hF0
  refine hne (sphere_identity_csp hd hR (F := fun m => F m q') (hF1 q') hp1 ?_ hq)
  filter_upwards [hF0.curry] with n hn hnS
  exact sphere_identity_csp hd hR (F := fun m => F n m) (hF2 n) hp2
    (hn.mono fun n' hn' h' => hn' hnS h') hq'

/-- A matrix that vanishes on the sphere is zero. -/
private lemma matrix_eq_zero_csp {R : ℝ} (hR : 0 < R) {G : Matrix d d ℝ}
    (h : ∀ q : d → ℝ, q ⬝ᵥ q = R → q ᵥ* G = 0) : G = 0 := by
  ext j k
  have h1 := h (Real.sqrt R • Pi.single j (1 : ℝ)) (by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt hR.le]
    simp)
  rw [smul_vecMul, Matrix.single_one_vecMul] at h1
  have h2 := congrFun h1 k
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
  exact (mul_eq_zero.1 h2).resolve_left (Real.sqrt_pos.2 hR).ne'

/-- A bilinear form that vanishes on the diagonal of the sphere is antisymmetric. -/
private lemma antisymmetric_csp {R : ℝ} (hR : 0 < R) {A : Matrix d d ℝ}
    (h : ∀ q : d → ℝ, q ⬝ᵥ q = R → (q ᵥ* A) ⬝ᵥ q = 0) : A ∈ antisymmetric d := by
  -- all rows, by scaling
  have hall : ∀ v : d → ℝ, (v ᵥ* A) ⬝ᵥ v = 0 := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hpos : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (dot_self_nonneg_csp v) fun e => hv (dotProduct_self_eq_zero.1 e.symm)
    have h1 := h (Real.sqrt (R / (v ⬝ᵥ v)) • v) (by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt (by positivity)]
      field_simp)
    rw [smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  show Aᵀ = -A
  ext j k
  have h1 := hall (Pi.single j 1 + Pi.single k 1)
  have h2 := hall (Pi.single j 1)
  have h3 := hall (Pi.single k 1)
  simp only [add_vecMul, dotProduct_add, Matrix.single_one_vecMul, dotProduct_single_one,
    Pi.add_apply, Matrix.row_apply] at h1 h2 h3
  rw [transpose_apply, Matrix.neg_apply]
  linarith

/-! ### One head and two heads -/

omit [Fintype d] [DecidableEq d] in
/-- The coefficients of a vanishing combination of two independent rows vanish. -/
private lemma coeff_zero_csp {n y : d → ℝ} {j k : d} (hdet : n j * y k - n k * y j ≠ 0)
    {α β : ℝ} (h : α • n + β • y = 0) : α = 0 ∧ β = 0 := by
  have hj : α * n j + β * y j = 0 := congrFun h j
  have hk : α * n k + β * y k = 0 := congrFun h k
  constructor
  · have : α * (n j * y k - n k * y j) = 0 := by linear_combination y k * hj - y j * hk
    exact (mul_eq_zero.1 this).resolve_right hdet
  · have : β * (n j * y k - n k * y j) = 0 := by linear_combination n j * hk - n k * hj
    exact (mul_eq_zero.1 this).resolve_right hdet

omit [Fintype d] [DecidableEq d] in
/-- **One head at a time,** equation (star) of the note. -/
private lemma one_head_csp {n y b : d → ℝ} {κ : ℝ} {j k : d}
    (hdet : n j * y k - n k * y j ≠ 0)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ a : ℝ,
      t • b + (t * (1 - t) * κ) • y = a • (n + t • y)) : b + κ • (n + y) = 0 := by
  obtain ⟨a₁, h1⟩ := h 1 ⟨by norm_num, le_refl _⟩
  obtain ⟨a₂, h2⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have hb : b = a₁ • (n + y) := by
    simpa using h1
  have h3 : (a₁ / 2 - a₂) • n + (a₁ / 2 + κ / 4 - a₂ / 2) • y = 0 := by
    rw [hb] at h2
    funext l
    have := congrFun h2 l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination this
  obtain ⟨h4, h5⟩ := coeff_zero_csp hdet h3
  have hκ : κ = -a₁ := by linarith
  rw [hb, hκ, ← add_smul, add_neg_cancel, zero_smul]

omit [Fintype d] [DecidableEq d] in
/-- **At least two heads:** the number `κ` vanishes. -/
private lemma two_heads_csp {n y z : d → ℝ} {κ κ' : ℝ}
    (hind : ∀ α β : ℝ, α • y + β • z = 0 → α = 0 ∧ β = 0)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∃ a : ℝ,
      (t • -(κ • (n + y)) + (t * (1 - t) * κ) • y)
        + (t' • -(κ' • (n + z)) + (t' * (1 - t') * κ') • z) = a • (n + (t • y + t' • z))) :
    κ = 0 := by
  -- `κ z + κ' y` is a multiple of `n + t y + t' z`
  have key : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ t' ∈ Set.Ioc (0 : ℝ) 1, ∃ a : ℝ,
      κ' • y + κ • z = a • (n + (t • y + t' • z)) := by
    intro t ht t' ht'
    obtain ⟨a, ha⟩ := h t ⟨ht.1.le, ht.2⟩ t' ⟨ht'.1.le, ht'.2⟩
    have h0 : t ≠ 0 := ht.1.ne'
    have h0' : t' ≠ 0 := ht'.1.ne'
    refine ⟨(a + κ * t + κ' * t') / (t * t'), ?_⟩
    funext l
    have := congrFun ha l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this ⊢
    field_simp
    linear_combination this
  have hh : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  obtain ⟨a₁, e1⟩ := key 1 h1 1 h1
  obtain ⟨a₂, e2⟩ := key (1 / 2) hh 1 h1
  obtain ⟨a₃, e3⟩ := key 1 h1 (1 / 2) hh
  -- eliminate `n` from the three equations
  have e4 : ((a₁ - a₃) * (a₂ / 2)) • y + (-((a₁ - a₂) * (a₃ / 2))) • z = 0 := by
    funext l
    have f1 := congrFun e1 l
    have f2 := congrFun e2 l
    have f3 := congrFun e3 l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at f1 f2 f3 ⊢
    linear_combination (a₁ - a₂) * (f1 - f3) - (a₁ - a₃) * (f1 - f2)
  have hu : κ' • y + κ • z = 0 := by
    rcases mul_eq_zero.1 (hind _ _ e4).1 with h13 | h2
    · -- `a₁ = a₃`: the difference of the two equations is a multiple of `z`
      have e5 : (0 : ℝ) • y + (a₁ / 2) • z = 0 := by
        funext l
        have f1 := congrFun e1 l
        have f3 := congrFun e3 l
        have h13' : a₃ = a₁ := by linarith
        rw [h13'] at f3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at f1 f3 ⊢
        linear_combination f3 - f1
      have h6 := (hind _ _ e5).2
      have h7 : a₁ = 0 := by linarith
      rw [e1, h7, zero_smul]
    · have h7 : a₂ = 0 := by linarith
      rw [e2, h7, zero_smul]
  exact (hind _ _ hu).2

/-- For a matrix `P ≠ 0` and `d ≥ 2` there are rows `q`, `q'` of the sphere for which `q` and
`(q' - q) P` are independent. -/
private lemma exists_independent_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R)
    {P : Matrix d d ℝ} (hP : P ≠ 0) :
    ∃ (j k : d) (q q' : d → ℝ), q ⬝ᵥ q = R ∧ q' ⬝ᵥ q' = R ∧
      q j * ((q' - q) ᵥ* P) k - q k * ((q' - q) ᵥ* P) j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hP
  refine matrix_eq_zero_csp hR fun q' hq' => ?_
  obtain ⟨q, hq, hqv⟩ := exists_perp_csp hd hR (q' ᵥ* P)
  -- `q ∧ q' P = 0`, by the points `q'` and `-q'`
  have h1 : ∀ j k, q j * (q' ᵥ* P) k = q k * (q' ᵥ* P) j := by
    intro j k
    have e1 := hcon j k q q' hq hq'
    have e2 := hcon j k q (-q') hq (by rw [neg_dotProduct_neg, hq'])
    rw [sub_vecMul] at e1 e2
    rw [neg_vecMul] at e2
    simp only [Pi.sub_apply, Pi.neg_apply] at e1 e2
    linear_combination (e1 - e2) / 2
  funext k
  have h2 : R * (q' ᵥ* P) k = 0 := by
    calc R * (q' ᵥ* P) k = ∑ j, q j * (q j * (q' ᵥ* P) k) := by
          rw [← hq, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, q k * (q j * (q' ᵥ* P) j) :=
          Finset.sum_congr rfl fun j _ => by rw [h1 j k]; ring
      _ = q k * (q ⬝ᵥ (q' ᵥ* P)) := by rw [dotProduct, Finset.mul_sum]
      _ = 0 := by rw [hqv, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left hR.ne'

/-! ### The matrix `Z` -/

omit [DecidableEq H] in
/-- With all weights `ω_i = t` the row of the output moves on a segment. -/
private lemma sum_smul_proj_csp {P : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1) (t : ℝ)
    (x : d → ℝ) : ∑ i, t • (x ᵥ* P i) = t • x := by
  rw [← Finset.smul_sum, ← vecMul_sum, hP1, vecMul_one]

omit [DecidableEq d] in
/-- The directions `n' - n₀`, with their positive multiples, fill an open set. -/
private lemma directions_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R) {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ = R) {p : (d → ℝ) → Prop} (hp : ∀ᶠ n in 𝓝 n₀, p n) :
    ∃ U : Set (d → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ s : ℝ, 0 < s ∧
      (n₀ + s • y) ⬝ᵥ (n₀ + s • y) = R ∧ p (n₀ + s • y) := by
  obtain ⟨W, hWp, hWo, hW0⟩ := eventually_nhds_iff.1 hp
  -- the second point of the line through `n₀` along `y`
  obtain ⟨s, hs⟩ : ∃ s : (d → ℝ) → ℝ, s = fun y => -2 * (y ⬝ᵥ n₀) / (y ⬝ᵥ y) := ⟨_, rfl⟩
  have hc1 : Continuous fun y : d → ℝ => y ⬝ᵥ n₀ := by
    unfold dotProduct; fun_prop
  have hc2 : Continuous fun y : d → ℝ => y ⬝ᵥ y := by
    unfold dotProduct; fun_prop
  have hpos : ∀ y : d → ℝ, y ⬝ᵥ n₀ < 0 → 0 < y ⬝ᵥ y := by
    intro y hy
    refine lt_of_le_of_ne (dot_self_nonneg_csp y) fun e => ?_
    rw [dotProduct_self_eq_zero.1 e.symm, zero_dotProduct] at hy
    exact lt_irrefl _ hy
  have hO : IsOpen {y : d → ℝ | y ⬝ᵥ n₀ < 0} := isOpen_lt hc1 continuous_const
  have hcs : ContinuousOn (fun y => n₀ + s y • y) {y : d → ℝ | y ⬝ᵥ n₀ < 0} := by
    have hn : Continuous fun y : d → ℝ => -2 * (y ⬝ᵥ n₀) := continuous_const.mul hc1
    have hsc : ContinuousOn s {y : d → ℝ | y ⬝ᵥ n₀ < 0} := by
      rw [hs]
      exact hn.continuousOn.div hc2.continuousOn fun y hy => (hpos y hy).ne'
    exact continuousOn_const.add (hsc.smul continuousOn_id)
  refine ⟨_, hcs.isOpen_inter_preimage hO hWo, ?_, ?_⟩
  · -- near a perpendicular direction `w` the second point is near `n₀`
    obtain ⟨w, hw, hwn⟩ := exists_perp_csp hd hR n₀
    have ht : Tendsto (fun η : ℝ => n₀ + s (w - η • n₀) • (w - η • n₀)) (𝓝 0) (𝓝 n₀) := by
      have hc : ContinuousAt (fun η : ℝ => n₀ + s (w - η • n₀) • (w - η • n₀)) 0 := by
        have hi : Continuous fun η : ℝ => w - η • n₀ := by fun_prop
        have hi1 : Continuous fun η : ℝ => -2 * ((w - η • n₀) ⬝ᵥ n₀) :=
          continuous_const.mul (hc1.comp hi)
        have hi2 : Continuous fun η : ℝ => (w - η • n₀) ⬝ᵥ (w - η • n₀) := hc2.comp hi
        have hsc : ContinuousAt (fun η : ℝ => s (w - η • n₀)) 0 := by
          rw [hs]
          refine hi1.continuousAt.div hi2.continuousAt ?_
          rw [zero_smul, sub_zero, hw]
          exact hR.ne'
        exact continuousAt_const.add (hsc.smul hi.continuousAt)
      have h0 : n₀ + s (w - (0 : ℝ) • n₀) • (w - (0 : ℝ) • n₀) = n₀ := by
        simp [hs, hwn]
      rw [ContinuousAt, h0] at hc
      exact hc
    have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, n₀ + s (w - η • n₀) • (w - η • n₀) ∈ W :=
      (ht.mono_left nhdsWithin_le_nhds).eventually (hWo.mem_nhds hW0)
    obtain ⟨η, hη, hη0⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨w - η • n₀, ?_, hη⟩
    show (w - η • n₀) ⬝ᵥ n₀ < 0
    rw [sub_dotProduct, hwn, smul_dotProduct, hn₀, smul_eq_mul, zero_sub]
    have : 0 < η * R := mul_pos hη0 hR
    linarith
  · rintro y ⟨hy, hyW⟩
    have hy' : y ⬝ᵥ n₀ < 0 := hy
    have hyy := hpos y hy'
    have hsy : s y * (y ⬝ᵥ y) = -2 * (y ⬝ᵥ n₀) := by
      rw [hs]
      field_simp
    refine ⟨s y, ?_, ?_, hWp _ hyW⟩
    · rw [hs]
      exact div_pos (by linarith) hyy
    · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hn₀, dotProduct_comm n₀ y]
      linear_combination s y * hsy

omit [Fintype d] [DecidableEq d] in
/-- The wedge product with a point of a segment is a polynomial of degree at most `3`. -/
private lemma wedge_poly_csp (c u w n x : d → ℝ) : ∃ q : ℕ → Matrix d d ℝ, ∀ (t a : ℝ)
    (g : d → ℝ), g = c + (t • u + (t * (1 - t)) • w) + a • (n + t • x) →
      wedge g (n + t • x) = ∑ m ∈ Finset.range 4, t ^ m • q m := by
  refine ⟨fun m => if m = 0 then wedge c n else if m = 1 then wedge (u + w) n + wedge c x else
    if m = 2 then wedge (u + w) x - wedge w n else - wedge w x, fun t a g hg => ?_⟩
  subst hg
  ext j k
  simp [Finset.sum_range_succ, wedge]
  ring

/-- **The first step:** `γ` is linear modulo multiples of the row. -/
private lemma exists_Z_csp (hd : 2 ≤ Fintype.card d) {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ))
    {γ : (d → ℝ) → (d → ℝ)} (hγ : AnalyticAt ℝ γ n₀)
    (hhom : ∀ᶠ v in 𝓝 n₀, ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ, γ (c • v) = c • γ v + a • v)
    (h1 : ∀ᶠ n' in 𝓝 n₀, n' ⬝ᵥ n' = (Fintype.card d : ℝ) →
      ∃ c u w : d → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ a : ℝ,
        γ (n₀ + t • (n' - n₀)) = c + (t • u + (t * (1 - t)) • w) + a • (n₀ + t • (n' - n₀))) :
    ∃ Z : Matrix d d ℝ, ∀ᶠ v in 𝓝 n₀, ∃ a : ℝ, γ v = v ᵥ* Z + a • v := by
  have hR : (0 : ℝ) < Fintype.card d := by exact_mod_cast (by omega : 0 < Fintype.card d)
  have hne : n₀ ≠ 0 := by
    rintro rfl
    rw [zero_dotProduct] at hn₀
    exact hR.ne hn₀
  refine exists_matrix_mod_row hd hne hγ hhom ?_
  obtain ⟨U, hUo, hUn, hU⟩ := directions_csp hd hR hn₀ h1
  refine ⟨U, hUo, hUn, fun y hy => ?_⟩
  obtain ⟨s, hs, hsS, hsp⟩ := hU y hy
  obtain ⟨c, u, w, hcuw⟩ := hsp hsS
  rw [add_sub_cancel_left] at hcuw
  obtain ⟨q, hq⟩ := wedge_poly_csp c u w n₀ (s • y)
  refine ⟨fun m => (s⁻¹) ^ m • q m, ?_⟩
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < s := nhdsWithin_le_nhds (Iio_mem_nhds hs)
  filter_upwards [hlt, self_mem_nhdsWithin] with t hts ht0
  have ht0' : (0 : ℝ) < t := ht0
  obtain ⟨a, ha⟩ := hcuw (t * s⁻¹) ⟨by positivity, by
    rw [← div_eq_mul_inv, div_le_one hs]; exact hts.le⟩
  have hy' : (t * s⁻¹) • s • y = t • y := by
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  have h := hq (t * s⁻¹) a _ ha
  rw [hy'] at h
  rw [h]
  exact Finset.sum_congr rfl fun m _ => by rw [mul_pow, smul_smul]

/-! ### The equation of a pair of rows -/

/-- The number `μ(n)` with `ν n + n C = n Z + μ(n) n`, for `x = ν n` and a row `n` of the
sphere. -/
private noncomputable def mu_csp (C Z : Matrix d d ℝ) (n x : d → ℝ) : ℝ :=
  ((x + n ᵥ* C - n ᵥ* Z) ⬝ᵥ n) / (Fintype.card d : ℝ)

/-- The term of one head that is linear in its weight, minus `(n' - n) P (Z + μ(n))`. -/
private noncomputable def lin_csp (P Cd C Z : Matrix d d ℝ) (n n' x x' : d → ℝ) : d → ℝ :=
  (x' - x) ᵥ* P + (n' - n) ᵥ* Cd - ((n' - n) ᵥ* P) ᵥ* Z - mu_csp C Z n x • ((n' - n) ᵥ* P)

omit [DecidableEq d] [DecidableEq H] in
/-- The identity `h1` with `γ v = v Z` modulo `v`: only the terms with the weights are left. -/
private lemma pair_csp {P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ} {Z : Matrix d d ℝ} {ω : H → ℝ}
    {n n' x x' g v : d → ℝ} (hv : v = n + ∑ i, ω i • ((n' - n) ᵥ* P i))
    (hself : x + n ᵥ* ∑ i, Cd i = n ᵥ* Z + mu_csp (∑ i, Cd i) Z n x • n)
    (h : ∃ a : ℝ, g = x + n ᵥ* ∑ i, Cd i + headsChange P Cd Γ Γd Γ0 Γd0 ω n n' x x' + a • v)
    (hg : ∃ a : ℝ, g = v ᵥ* Z + a • v) :
    ∃ a : ℝ, ∑ i, (ω i • lin_csp (P i) (Cd i) (∑ i, Cd i) Z n n' x x'
      + (ω i * (1 - ω i) * scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x')
        • ((n' - n) ᵥ* P i)) = a • v := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ha'⟩ := hg
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = mu_csp (∑ i, Cd i) Z n x := ⟨_, rfl⟩
  -- the sum of the heads, in terms of `headsChange`
  have e1 : ∑ i, (ω i • lin_csp (P i) (Cd i) (∑ i, Cd i) Z n n' x x'
      + (ω i * (1 - ω i) * scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x')
        • ((n' - n) ᵥ* P i))
      = headsChange P Cd Γ Γd Γ0 Γd0 ω n n' x x' - ∑ i, ω i • (((n' - n) ᵥ* P i) ᵥ* Z)
        - μ • ∑ i, ω i • ((n' - n) ᵥ* P i) := by
    rw [headsChange, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lin_csp, ← hμ]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : v ᵥ* Z = n ᵥ* Z + ∑ i, ω i • (((n' - n) ᵥ* P i) ᵥ* Z) := by
    rw [hv, add_vecMul, sum_vecMul]
    simp only [smul_vecMul]
  refine ⟨a' - a - μ, ?_⟩
  rw [e1]
  rw [← hμ] at hself
  rw [ha', e2, hself] at ha
  have e3 : ∑ i, ω i • ((n' - n) ᵥ* P i) = v - n := by rw [hv, add_sub_cancel_left]
  rw [e3]
  funext l
  have := congrFun ha l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linear_combination -this

/-! ### Analytic and continuous expressions -/

omit [DecidableEq d] in
private lemma analyticAt_vecMul_csp {f : (d → ℝ) → (d → ℝ)} {n : d → ℝ} (hf : AnalyticAt ℝ f n)
    (G : Matrix d d ℝ) : AnalyticAt ℝ (fun m => f m ᵥ* G) n := by
  rw [analyticAt_pi_iff] at hf ⊢
  intro k
  show AnalyticAt ℝ (fun m => ∑ j, f m j * G j k) n
  exact Finset.analyticAt_fun_sum _ fun j _ => (hf j).fun_mul analyticAt_const

omit [DecidableEq d] in
private lemma analyticAt_dot_csp {f g : (d → ℝ) → (d → ℝ)} {n : d → ℝ} (hf : AnalyticAt ℝ f n)
    (hg : AnalyticAt ℝ g n) : AnalyticAt ℝ (fun m => f m ⬝ᵥ g m) n := by
  rw [analyticAt_pi_iff] at hf hg
  show AnalyticAt ℝ (fun m => ∑ j, f m j * g m j) n
  exact Finset.analyticAt_fun_sum _ fun j _ => (hf j).fun_mul (hg j)

omit [DecidableEq d] in
/-- The minor of `n ∧ (n' - n) P` is analytic in each of the two rows. -/
private lemma analyticAt_minor_csp {f g : (d → ℝ) → (d → ℝ)} {n : d → ℝ}
    (hf : AnalyticAt ℝ f n) (hg : AnalyticAt ℝ g n) (P : Matrix d d ℝ) (j k : d) :
    AnalyticAt ℝ (fun m => f m j * ((g m - f m) ᵥ* P) k - f m k * ((g m - f m) ᵥ* P) j) n := by
  have h1 := analyticAt_vecMul_csp (hg.fun_sub hf) P
  rw [analyticAt_pi_iff] at hf h1
  exact ((hf j).fun_mul (h1 k)).fun_sub ((hf k).fun_mul (h1 j))

/-- What holds where `n` and `(n' - n) P` are independent, for `P ≠ 0`, holds for all pairs of
rows of the sphere, by continuity: the other pairs are nowhere dense. -/
private lemma dense_head_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R)
    {P : Matrix d d ℝ} (hP : P ≠ 0) {X : Type*} [TopologicalSpace X] [T1Space X] [Zero X]
    {g : (d → ℝ) × (d → ℝ) → X} {n₀ : d → ℝ} (hg : ∀ᶠ p in 𝓝 (n₀, n₀), ContinuousAt g p)
    (h : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), p.1 ⬝ᵥ p.1 = R → p.2 ⬝ᵥ p.2 = R →
      ∀ j k, p.1 j * ((p.2 - p.1) ᵥ* P) k - p.1 k * ((p.2 - p.1) ᵥ* P) j ≠ 0 → g p = 0) :
    ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), p.1 ⬝ᵥ p.1 = R → p.2 ⬝ᵥ p.2 = R → g p = 0 := by
  obtain ⟨j, k, q, q', hq, hq', hqq⟩ := exists_independent_csp hd hR hP
  exact sphere_dense_csp hd hR
    (F := fun n n' => n j * ((n' - n) ᵥ* P) k - n k * ((n' - n) ᵥ* P) j)
    (fun n' n => analyticAt_minor_csp analyticAt_id analyticAt_const P j k)
    (fun n n' => analyticAt_minor_csp (f := fun _ => n) analyticAt_const analyticAt_id P j k)
    hq hq' hqq hg (h.mono fun p hp h1 h2 => hp h1 h2 j k)

omit [DecidableEq d] in
private lemma continuous_score_csp (Γ Γd Γ0 Γd0 : Matrix d d ℝ) :
    Continuous fun q : (d → ℝ) × (d → ℝ) × (d → ℝ) × (d → ℝ) =>
      scoreChange Γ Γd Γ0 Γd0 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold scoreChange vecMul dotProduct
  fun_prop

omit [DecidableEq d] in
private lemma continuous_lin_csp (P Cd C Z : Matrix d d ℝ) :
    Continuous fun q : (d → ℝ) × (d → ℝ) × (d → ℝ) × (d → ℝ) =>
      lin_csp P Cd C Z q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold lin_csp mu_csp vecMul dotProduct
  refine continuous_pi fun k => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-! ### Linear equations on the sphere -/

/-- A row that is perpendicular to the sphere is zero. -/
private lemma row_eq_zero_csp {R : ℝ} (hR : 0 < R) {v : d → ℝ}
    (h : ∀ q : d → ℝ, q ⬝ᵥ q = R → v ⬝ᵥ q = 0) : v = 0 := by
  funext k
  have h1 := h (Real.sqrt R • Pi.single k (1 : ℝ)) (by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt hR.le]
    simp)
  rw [dotProduct_smul, dotProduct_single_one, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Real.sqrt_pos.2 hR).ne'

/-- A linear form that is constant on an open part of the sphere is zero. -/
private lemma row_const_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R) {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ = R) {v : d → ℝ} {c : ℝ}
    (h : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = R → v ⬝ᵥ n = c) : v = 0 := by
  have hall : ∀ q : d → ℝ, q ⬝ᵥ q = R → v ⬝ᵥ q - c = 0 := fun q hq =>
    sphere_identity_csp hd hR (F := fun n => v ⬝ᵥ n - c)
      (fun n => (analyticAt_dot_csp analyticAt_const analyticAt_id).fun_sub analyticAt_const) hn₀
      (h.mono fun n hn hS => sub_eq_zero.2 (hn hS)) hq
  refine row_eq_zero_csp hR fun q hq => ?_
  -- the points `q` and `-q`
  have e1 := hall q hq
  have e2 := hall (-q) (by rw [neg_dotProduct_neg, hq])
  rw [dotProduct_neg] at e2
  linarith

/-- A linear map that is constant on an open part of the sphere is zero. -/
private lemma matrix_const_csp (hd : 2 ≤ Fintype.card d) {R : ℝ} (hR : 0 < R) {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ = R) {G : Matrix d d ℝ} {c : d → ℝ}
    (h : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = R → n ᵥ* G = c) : G = 0 := by
  ext j k
  have h1 : (fun j => G j k) = 0 := by
    refine row_const_csp hd hR hn₀ (c := c k) (h.mono fun n hn hS => ?_)
    rw [dotProduct_comm]
    exact congrFun (hn hS) k
  exact congrFun h1 j

/-! ### The numbers `κ` vanish -/

omit [DecidableEq d] in
/-- **One head.** With `ν n = μ(n) n + n A₀` the equation `κ = μ(n) - μ(n')` extends to the whole
sphere, and its even part in `n'` says that `μ` is constant. -/
private lemma only_head_csp (hd : 2 ≤ Fintype.card d) {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ)) {ν : (d → ℝ) → (d → ℝ)} {μ : (d → ℝ) → ℝ}
    {A₀ Γ Γd Γ0 Γd0 : Matrix d d ℝ}
    (hself : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) → ν n = μ n • n + n ᵥ* A₀)
    (hνt : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) → ν n ⬝ᵥ n = 0)
    (h : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      scoreChange Γ Γd Γ0 Γd0 p.1 p.2 (ν p.1) (ν p.2) = μ p.1 - μ p.2) :
    ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      scoreChange Γ Γd Γ0 Γd0 p.1 p.2 (ν p.1) (ν p.2) = 0 := by
  have hR : (0 : ℝ) < Fintype.card d := by exact_mod_cast (by omega : 0 < Fintype.card d)
  -- `μ` is a quadratic form on the sphere
  obtain ⟨m, hm⟩ : ∃ m : (d → ℝ) → ℝ,
      m = fun n => -((n ᵥ* A₀) ⬝ᵥ n) / (Fintype.card d : ℝ) := ⟨_, rfl⟩
  have hman : ∀ n, AnalyticAt ℝ m n := fun n => by
    rw [hm]
    have hq := analyticAt_dot_csp (analyticAt_vecMul_csp (n := n) analyticAt_id A₀) analyticAt_id
    exact hq.fun_neg.fun_div analyticAt_const hR.ne'
  have hmneg : ∀ n, m (-n) = m n := fun n => by
    simp only [hm, neg_vecMul, neg_dotProduct_neg]
  have hμm : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) → μ n = m n := by
    filter_upwards [hself, hνt] with n h1 h2 hS
    have h3 := h2 hS
    rw [h1 hS, add_dotProduct, smul_dotProduct, hS, smul_eq_mul] at h3
    rw [hm]
    field_simp
    linarith
  -- `m` is constant on the sphere
  have hconst : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) →
      ∀ q : d → ℝ, q ⬝ᵥ q = (Fintype.card d : ℝ) → m q = m n := by
    rw [nhds_prod_eq] at h
    filter_upwards [h.curry, hμm] with n hn hμn hS
    -- the polynomial identity in `n'`
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = (ν n ᵥ* Γ0) ⬝ᵥ n + (n ᵥ* Γ0) ⬝ᵥ ν n + (n ᵥ* Γd0) ⬝ᵥ n := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : (d → ℝ) → ℝ, F = fun q => (ν n ᵥ* Γ) ⬝ᵥ q
        + (m q * ((n ᵥ* Γ) ⬝ᵥ q) + (n ᵥ* Γ) ⬝ᵥ (q ᵥ* A₀)) + (n ᵥ* Γd) ⬝ᵥ q - σ
        - (μ n - m q) := ⟨_, rfl⟩
    have hFan : ∀ q, AnalyticAt ℝ F q := fun q => by
      have hl : ∀ v : d → ℝ, AnalyticAt ℝ (fun q => v ⬝ᵥ q) q := fun v =>
        analyticAt_dot_csp analyticAt_const analyticAt_id
      have hl' : AnalyticAt ℝ (fun q => (n ᵥ* Γ) ⬝ᵥ (q ᵥ* A₀)) q :=
        analyticAt_dot_csp analyticAt_const (analyticAt_vecMul_csp analyticAt_id A₀)
      rw [hF]
      exact ((((hl _).fun_add (((hman q).fun_mul (hl _)).fun_add hl')).fun_add (hl _)).fun_sub
        analyticAt_const).fun_sub (analyticAt_const.fun_sub (hman q))
    have hF0 : ∀ q : d → ℝ, q ⬝ᵥ q = (Fintype.card d : ℝ) → F q = 0 := fun q hq => by
      refine sphere_identity_csp hd hR hFan hn₀ ?_ hq
      filter_upwards [hn, hself, hμm] with n' h1 h2 h3 hS'
      have e := h1 hS hS'
      rw [scoreChange, ← hσ, h2 hS', h3 hS', dotProduct_add, dotProduct_smul, smul_eq_mul] at e
      simp only [hF]
      linear_combination e
    -- its even part in `n'`
    have hev : ∀ q : d → ℝ, q ⬝ᵥ q = (Fintype.card d : ℝ) → m q = μ n + σ := fun q hq => by
      have e1 := hF0 q hq
      have e2 := hF0 (-q) (by rw [neg_dotProduct_neg, hq])
      simp only [hF, hmneg, neg_vecMul, dotProduct_neg] at e1 e2
      linear_combination (e1 + e2) / 2
    exact fun q hq => by rw [hev q hq, hev n hS]
  have hfst : Tendsto (Prod.fst : (d → ℝ) × (d → ℝ) → (d → ℝ)) (𝓝 (n₀, n₀)) (𝓝 n₀) :=
    continuous_fst.tendsto' _ _ rfl
  have hsnd : Tendsto (Prod.snd : (d → ℝ) × (d → ℝ) → (d → ℝ)) (𝓝 (n₀, n₀)) (𝓝 n₀) :=
    continuous_snd.tendsto' _ _ rfl
  filter_upwards [h, hfst.eventually hconst, hfst.eventually hμm, hsnd.eventually hμm]
    with p h1 h2 h3 h4 hS hS'
  rw [h1 hS hS', h3 hS, h4 hS', h2 hS _ hS', sub_self]

omit [DecidableEq H] in
/-- The equation (star) of all heads, with `κ = 0`, says that `μ` is constant; summed over the
heads it gives `ν n' + n' C = n' Z + μ(n) n'`. -/
private lemma sum_lin_csp {P Cd : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1) {Z : Matrix d d ℝ}
    {n n' x x' : d → ℝ}
    (hself : x + n ᵥ* ∑ i, Cd i = n ᵥ* Z + mu_csp (∑ i, Cd i) Z n x • n)
    (h : ∀ i, lin_csp (P i) (Cd i) (∑ i, Cd i) Z n n' x x' = 0) :
    x' + n' ᵥ* ∑ i, Cd i = n' ᵥ* Z + mu_csp (∑ i, Cd i) Z n x • n' := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = mu_csp (∑ i, Cd i) Z n x := ⟨_, rfl⟩
  have e1 : ∑ i, lin_csp (P i) (Cd i) (∑ i, Cd i) Z n n' x x'
      = (x' - x) + (n' - n) ᵥ* ∑ i, Cd i - (n' - n) ᵥ* Z - μ • (n' - n) := by
    simp only [lin_csp, ← hμ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← vecMul_sum, ← sum_vecMul, hP1, vecMul_one]
  rw [Finset.sum_eq_zero fun i _ => h i] at e1
  rw [← hμ] at hself ⊢
  funext l
  have f1 := congrFun e1 l
  have f2 := congrFun hself l
  simp only [sub_vecMul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at f1 f2 ⊢
  linear_combination f2 - f1

/-- **The directions with free attention weights for `ε = 0`, without skips.** -/
theorem core_sphere (hd : 2 ≤ Fintype.card d) {n₀ : d → ℝ} (hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ))
    {P : H → Matrix d d ℝ} (hP1 : ∑ i, P i = 1)
    (hP2 : ∀ i i', P i * P i' = if i = i' then P i else 0)
    (hP0 : ∀ i, P i ≠ 0)
    {ν γ : (d → ℝ) → (d → ℝ)} (hν : AnalyticAt ℝ ν n₀) (hγ : AnalyticAt ℝ γ n₀)
    (hνt : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) → ν n ⬝ᵥ n = 0)
    (hhom : ∀ᶠ v in 𝓝 n₀, ∀ᶠ c in 𝓝 (1 : ℝ), ∃ a : ℝ, γ (c • v) = c • γ v + a • v)
    {Cd : H → Matrix d d ℝ} {Γ Γd : S → H → Matrix d d ℝ} {Γ0 Γd0 : H → Matrix d d ℝ} (s₁ : S)
    (h1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) → ∃ a : ℝ,
        γ (p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i))
          = ν p.1 + p.1 ᵥ* ∑ i, Cd i
            + headsChange P Cd (Γ s) (Γd s) Γ0 Γd0 ω p.1 p.2 (ν p.1) (ν p.2)
            + a • (p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i))) :
    ∃ A Z : Matrix d d ℝ, A ∈ antisymmetric d ∧
      (∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) → ν n = n ᵥ* A) ∧
      (∀ᶠ v in 𝓝 n₀, ∃ a : ℝ, γ v = v ᵥ* Z + a • v) ∧ (∀ i, Cd i = P i * Z - A * P i) ∧
      ∀ s i, Γd s i = -(A * Γ s i + Γ s i * Aᵀ) := by
  have hR : (0 : ℝ) < Fintype.card d := by exact_mod_cast (by omega : 0 < Fintype.card d)
  have hne : ∀ n : d → ℝ, n ⬝ᵥ n = (Fintype.card d : ℝ) → n ≠ 0 := by
    rintro n hn rfl
    rw [zero_dotProduct] at hn
    exact hR.ne hn
  have hfst : Tendsto (Prod.fst : (d → ℝ) × (d → ℝ) → (d → ℝ)) (𝓝 (n₀, n₀)) (𝓝 n₀) :=
    continuous_fst.tendsto' _ _ rfl
  have hsnd : Tendsto (Prod.snd : (d → ℝ) × (d → ℝ) → (d → ℝ)) (𝓝 (n₀, n₀)) (𝓝 n₀) :=
    continuous_snd.tendsto' _ _ rfl
  -- the pairs `(n₀, n')`
  have hslice : Tendsto (fun n' : d → ℝ => (n₀, n')) (𝓝 n₀) (𝓝 (n₀, n₀)) :=
    (Continuous.prodMk_right n₀).tendsto' _ _ rfl
  /- Step 1: `γ v = v Z` modulo `v`. -/
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix d d ℝ, ∀ᶠ v in 𝓝 n₀, ∃ a : ℝ, γ v = v ᵥ* Z + a • v := by
    refine exists_Z_csp hd hn₀ hγ hhom ?_
    filter_upwards [hslice.eventually h1] with n' hn' hS'
    refine ⟨ν n₀ + n₀ ᵥ* ∑ i, Cd i, ∑ i, ((ν n' - ν n₀) ᵥ* P i + (n' - n₀) ᵥ* Cd i),
      ∑ i, scoreChange (Γ s₁ i) (Γd s₁ i) (Γ0 i) (Γd0 i) n₀ n' (ν n₀) (ν n') •
        ((n' - n₀) ᵥ* P i), fun t ht => ?_⟩
    obtain ⟨a, ha⟩ := hn' hn₀ hS' s₁ (fun _ => t) fun _ => ht
    refine ⟨a, ?_⟩
    rw [sum_smul_proj_csp hP1] at ha
    rw [ha, headsChange, Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
    simp only [smul_smul]
  /- Step 2: the numbers `μ(n)`. -/
  have hself : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) →
      ν n + n ᵥ* ∑ i, Cd i = n ᵥ* Z + mu_csp (∑ i, Cd i) Z n (ν n) • n := by
    have hdiag : Tendsto (fun n : d → ℝ => (n, n)) (𝓝 n₀) (𝓝 (n₀, n₀)) :=
      (continuous_id.prodMk continuous_id).tendsto' _ _ rfl
    filter_upwards [hdiag.eventually h1, hZ] with n hn hZn hS
    obtain ⟨a, ha⟩ := hn hS hS s₁ (fun _ => 0) fun _ => ⟨le_refl _, zero_le_one⟩
    obtain ⟨a', ha'⟩ := hZn
    simp only [headsChange, zero_smul, zero_mul, add_zero, Finset.sum_const_zero] at ha
    have e : ν n + n ᵥ* ∑ i, Cd i - n ᵥ* Z = (a' - a) • n := by
      rw [ha'] at ha
      funext l
      have := congrFun ha l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination -this
    rw [mu_csp, e, smul_dotProduct, hS, smul_eq_mul, mul_div_assoc, div_self hR.ne', mul_one, ← e]
    abel
  /- Step 3: the equation of a pair of rows, for all weights. -/
  have hpair : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) → ∃ a : ℝ,
        ∑ i, (ω i • lin_csp (P i) (Cd i) (∑ i, Cd i) Z p.1 p.2 (ν p.1) (ν p.2)
          + (ω i * (1 - ω i) * scoreChange (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) p.1 p.2
              (ν p.1) (ν p.2)) • ((p.2 - p.1) ᵥ* P i))
          = a • (p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i)) := by
    -- the rows of the output are near `n₀`, uniformly in the weights
    have hnear : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), ∀ ω : H → ℝ,
        (∀ i, ω i ∈ Set.Icc 0 1) → ∃ a : ℝ, γ (p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i))
          = (p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i)) ᵥ* Z
            + a • (p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i)) := by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hZ
      have hc : Continuous fun p : (d → ℝ) × (d → ℝ) =>
          ‖p.1 - n₀‖ + ∑ i, ‖(p.2 - p.1) ᵥ* P i‖ := by
        have hv : ∀ i, Continuous fun p : (d → ℝ) × (d → ℝ) => (p.2 - p.1) ᵥ* P i := fun i =>
          (continuous_snd.sub continuous_fst).matrix_vecMul continuous_const
        exact (continuous_fst.sub continuous_const).norm.add
          (continuous_finsetSum _ fun i _ => (hv i).norm)
      have ht := hc.tendsto' (n₀, n₀) 0 (by simp)
      filter_upwards [ht.eventually (Iio_mem_nhds hε)] with p hp ω hω
      refine hball ?_
      rw [dist_eq_norm, add_sub_right_comm]
      refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add_right ?_ _)) hp
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hω i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω i).2
    filter_upwards [h1, hnear, hfst.eventually hself] with p hp hpn hps hS hS' s ω hω
    exact pair_csp rfl (hps hS) (hp hS hS' s ω hω) (hpn ω hω)
  /- Step 4: continuity of the terms. -/
  have hG : ∀ᶠ p in 𝓝 (n₀, n₀), ContinuousAt
      (fun p : (d → ℝ) × (d → ℝ) => (p.1, p.2, ν p.1, ν p.2)) p := by
    have hνc : ∀ᶠ n in 𝓝 n₀, ContinuousAt ν n :=
      hν.eventually_analyticAt.mono fun n hn => hn.continuousAt
    filter_upwards [hfst.eventually hνc, hsnd.eventually hνc] with p hp hp'
    have c1 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => ν p.1) p :=
      ContinuousAt.comp (f := Prod.fst) (x := p) hp continuousAt_fst
    have c2 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => ν p.2) p :=
      ContinuousAt.comp (f := Prod.snd) (x := p) hp' continuousAt_snd
    exact continuousAt_fst.prodMk (continuousAt_snd.prodMk (c1.prodMk c2))
  obtain ⟨κ, hκ⟩ : ∃ κ : S → H → (d → ℝ) × (d → ℝ) → ℝ, κ = fun s i p =>
      scoreChange (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : H → (d → ℝ) × (d → ℝ) → (d → ℝ), b = fun i p =>
      lin_csp (P i) (Cd i) (∑ i, Cd i) Z p.1 p.2 (ν p.1) (ν p.2) := ⟨_, rfl⟩
  have hκc : ∀ s i, ∀ᶠ p in 𝓝 (n₀, n₀), ContinuousAt (κ s i) p := fun s i => by
    filter_upwards [hG] with p hp
    have h := ContinuousAt.comp (x := p)
      (continuous_score_csp (Γ s i) (Γd s i) (Γ0 i) (Γd0 i)).continuousAt hp
    rw [hκ]
    exact h
  have hbc : ∀ i, ∀ᶠ p in 𝓝 (n₀, n₀), ContinuousAt (b i) p := fun i => by
    filter_upwards [hG] with p hp
    have h := ContinuousAt.comp (x := p)
      (continuous_lin_csp (P i) (Cd i) (∑ i, Cd i) Z).continuousAt hp
    rw [hb]
    exact h
  have hpair' : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      ∀ s, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) → ∃ a : ℝ,
        ∑ i, (ω i • b i p + (ω i * (1 - ω i) * κ s i p) • ((p.2 - p.1) ᵥ* P i))
          = a • (p.1 + ∑ i, ω i • ((p.2 - p.1) ᵥ* P i)) := by
    rw [hb, hκ]
    exact hpair
  /- Step 5: one head at a time, equation (star). -/
  have hstar : ∀ s i, ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      b i p + κ s i p • (p.1 + (p.2 - p.1) ᵥ* P i) = 0 := by
    intro s i
    refine dense_head_csp hd hR (hP0 i)
      (g := fun p => b i p + κ s i p • (p.1 + (p.2 - p.1) ᵥ* P i)) ?_ ?_
    · filter_upwards [hbc i, hκc s i] with p h2 h3
      have hv : Continuous fun p : (d → ℝ) × (d → ℝ) => p.1 + (p.2 - p.1) ᵥ* P i :=
        continuous_fst.add
          ((continuous_snd.sub continuous_fst).matrix_vecMul continuous_const)
      exact h2.add (h3.smul hv.continuousAt)
    · filter_upwards [hpair'] with p hp hS hS' j k hdet
      refine one_head_csp hdet fun t ht => ?_
      obtain ⟨a, ha⟩ := hp hS hS' s (fun l => if l = i then t else 0) fun l => by
        split_ifs
        · exact ht
        · exact ⟨le_refl _, zero_le_one⟩
      refine ⟨a, ?_⟩
      rw [Fintype.sum_eq_single i fun l hl => by simp [hl],
        Fintype.sum_eq_single i fun l hl => by simp [hl]] at ha
      simpa using ha
  /- Step 6: `κ = 0`. -/
  have hκ0 : ∀ s i, ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      κ s i p = 0 := by
    intro s i
    by_cases hi : ∃ i', i' ≠ i
    · -- at least two heads
      obtain ⟨i', hii⟩ := hi
      refine dense_head_csp hd hR (hP0 i') (hκc s i) ?_
      -- the rows `(n' - n) P i` and `(n' - n) P i'` are not zero on a dense set
      have h2 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
          p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
          κ s i p • ((p.2 - p.1) ᵥ* P i') = 0 := by
        refine dense_head_csp hd hR (hP0 i) (g := fun p => κ s i p • ((p.2 - p.1) ᵥ* P i')) ?_ ?_
        · filter_upwards [hκc s i] with p h3
          have hv : Continuous fun p : (d → ℝ) × (d → ℝ) => (p.2 - p.1) ᵥ* P i' :=
            (continuous_snd.sub continuous_fst).matrix_vecMul continuous_const
          exact h3.smul hv.continuousAt
        · filter_upwards [hpair', hstar s i, hstar s i'] with p hp hst hst' hS hS' j k hdet
          by_cases hz : (p.2 - p.1) ᵥ* P i' = 0
          · rw [hz, smul_zero]
          have hy : (p.2 - p.1) ᵥ* P i ≠ 0 := fun h0 => hdet (by rw [h0]; simp)
          have e1 : b i p = -(κ s i p • (p.1 + (p.2 - p.1) ᵥ* P i)) :=
            eq_neg_of_add_eq_zero_left (hst hS hS')
          have e2 : b i' p = -(κ s i' p • (p.1 + (p.2 - p.1) ᵥ* P i')) :=
            eq_neg_of_add_eq_zero_left (hst' hS hS')
          have hκi : κ s i p = 0 := by
            refine two_heads_csp (n := p.1) (y := (p.2 - p.1) ᵥ* P i)
              (z := (p.2 - p.1) ᵥ* P i') (κ' := κ s i' p) ?_ ?_
            · -- the rows of two heads are independent
              intro α β hαβ
              have f1 := congrArg (· ᵥ* P i) hαβ
              have f2 := congrArg (· ᵥ* P i') hαβ
              simp only [add_vecMul, smul_vecMul, vecMul_vecMul, hP2, ite_eq_right hii,
                ite_eq_right hii.symm, ite_true, vecMul_zero, smul_zero, add_zero, zero_add,
                zero_vecMul] at f1 f2
              exact ⟨(smul_eq_zero.1 f1).resolve_right hy, (smul_eq_zero.1 f2).resolve_right hz⟩
            · intro t ht t' ht'
              obtain ⟨a, ha⟩ := hp hS hS' s
                (fun l => if l = i then t else if l = i' then t' else 0) fun l => by
                split_ifs
                · exact ht
                · exact ht'
                · exact ⟨le_refl _, zero_le_one⟩
              refine ⟨a, ?_⟩
              rw [Fintype.sum_eq_add i i' hii.symm fun l hl => by simp [hl.1, hl.2],
                Fintype.sum_eq_add i i' hii.symm fun l hl => by simp [hl.1, hl.2]] at ha
              simpa only [ite_eq_right hii, ite_true, e1, e2] using ha
          rw [hκi, zero_smul]
      filter_upwards [h2] with p hp hS hS' j k hdet
      refine (smul_eq_zero.1 (hp hS hS')).resolve_right fun h0 => hdet ?_
      rw [h0]
      simp
    · -- one head: `P i = 1`
      push Not at hi
      have hsum : ∀ f : H → Matrix d d ℝ, ∑ l, f l = f i := fun f =>
        Fintype.sum_eq_single i fun l hl => absurd (hi l) hl
      have hPi : P i = 1 := by rw [← hsum P, hP1]
      have hself' : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) →
          ν n = mu_csp (∑ i, Cd i) Z n (ν n) • n + n ᵥ* (Z - ∑ i, Cd i) := by
        filter_upwards [hself] with n hn hS
        rw [vecMul_sub, ← add_sub_assoc, add_comm (_ • n), ← hn hS, add_sub_cancel_right]
      have h3 := only_head_csp hd hn₀ (Γ := Γ s i) (Γd := Γd s i) (Γ0 := Γ0 i) (Γd0 := Γd0 i)
        (μ := fun n => mu_csp (∑ i, Cd i) Z n (ν n)) hself' hνt ?_
      · rw [hκ]
        exact h3
      filter_upwards [hstar s i, hfst.eventually hself, hsnd.eventually hself]
        with p hst hs1 hs2 hS hS'
      have e1 := hst hS hS'
      have e2 := hs1 hS
      have e3 := hs2 hS'
      have hκp : κ s i p
          = scoreChange (Γ s i) (Γd s i) (Γ0 i) (Γd0 i) p.1 p.2 (ν p.1) (ν p.2) := by
        rw [hκ]
      have hbp : b i p = lin_csp (P i) (Cd i) (∑ i, Cd i) Z p.1 p.2 (ν p.1) (ν p.2) := by
        rw [hb]
      rw [← hκp]
      rw [hbp, lin_csp, hPi, vecMul_one, vecMul_one, add_sub_cancel] at e1
      rw [hsum Cd] at e1 e2 e3 ⊢
      -- a multiple of `n'` vanishes
      have e4 : (mu_csp (Cd i) Z p.2 (ν p.2) - mu_csp (Cd i) Z p.1 (ν p.1) + κ s i p) • p.2
          = 0 := by
        funext l
        have f1 := congrFun e1 l
        have f2 := congrFun e2 l
        have f3 := congrFun e3 l
        simp only [sub_vecMul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at f1 f2 f3 ⊢
        linear_combination f1 + f2 - f3
      have e5 := (smul_eq_zero.1 e4).resolve_right (hne _ hS')
      linarith
  /- Step 7: the end. All terms that are linear in the weights vanish. -/
  have hb0 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀),
      p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) →
      ∀ i, lin_csp (P i) (Cd i) (∑ i, Cd i) Z p.1 p.2 (ν p.1) (ν p.2) = 0 := by
    have h2 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), ∀ i,
        p.1 ⬝ᵥ p.1 = (Fintype.card d : ℝ) → p.2 ⬝ᵥ p.2 = (Fintype.card d : ℝ) → b i p = 0 := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [hstar s₁ i, hκ0 s₁ i] with p h3 h4 hS hS'
      have h5 := h3 hS hS'
      rwa [h4 hS hS', zero_smul, add_zero] at h5
    filter_upwards [h2] with p hp hS hS' i
    have h3 := hp i hS hS'
    rwa [hb] at h3
  -- the number `μ` is constant, and `ν n = n A`
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = mu_csp (∑ i, Cd i) Z n₀ (ν n₀) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Matrix d d ℝ, Z' = Z + μ • (1 : Matrix d d ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix d d ℝ, A = Z' - ∑ i, Cd i := ⟨_, rfl⟩
  have hself₀ := hself.self_of_nhds hn₀
  have hνA : ∀ᶠ n in 𝓝 n₀, n ⬝ᵥ n = (Fintype.card d : ℝ) → ν n = n ᵥ* A := by
    filter_upwards [hslice.eventually hb0] with n hn hS
    have h2 := sum_lin_csp hP1 hself₀ (hn hn₀ hS)
    rw [← hμ] at h2
    rw [hA, hZ', vecMul_sub, vecMul_add, vecMul_smul, vecMul_one, ← h2, add_sub_cancel_right]
  refine ⟨A, Z', ?_, hνA, ?_, fun i => ?_, fun s i => ?_⟩
  · -- `A` is antisymmetric, as `ν n` is perpendicular to `n`
    refine antisymmetric_csp hR fun q hq => ?_
    refine sphere_identity_csp hd hR (F := fun n => (n ᵥ* A) ⬝ᵥ n)
      (fun n => analyticAt_dot_csp (analyticAt_vecMul_csp analyticAt_id A) analyticAt_id) hn₀ ?_ hq
    filter_upwards [hνA, hνt] with n h2 h3 hS
    rw [← h2 hS]
    exact h3 hS
  · filter_upwards [hZ] with v hv
    obtain ⟨a, ha⟩ := hv
    refine ⟨a - μ, ?_⟩
    rw [ha, hZ', vecMul_add, vecMul_smul, vecMul_one, sub_smul]
    abel
  · -- the products of the heads
    have h2 : A * P i + Cd i - P i * Z' = 0 := by
      refine matrix_const_csp hd hR hn₀ (c := n₀ ᵥ* (A * P i + Cd i - P i * Z')) ?_
      filter_upwards [hslice.eventually hb0, hνA] with n hn hν' hS
      have h3 := hn hn₀ hS i
      rw [lin_csp, hν' hS, hνA.self_of_nhds hn₀] at h3
      have hμ' : mu_csp (∑ i, Cd i) Z n₀ (n₀ ᵥ* A) = μ := by rw [hμ, hνA.self_of_nhds hn₀]
      rw [hμ'] at h3
      funext l
      have f := congrFun h3 l
      simp only [hZ', sub_vecMul, vecMul_sub, vecMul_add, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_one, vecMul_smul, ← vecMul_vecMul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at f ⊢
      linear_combination f
    rw [sub_eq_zero] at h2
    rw [← h2, add_sub_cancel_left]
  · -- the score matrices
    have h2 : A * Γ s i + Γ s i * Aᵀ + Γd s i = 0 := by
      refine matrix_const_csp hd hR hn₀ (c := 0) ?_
      have h3 := hκ0 s i
      rw [nhds_prod_eq] at h3
      filter_upwards [h3.curry, hνA] with n hn hνn hS
      refine row_const_csp hd hR hn₀ (c := (ν n ᵥ* Γ0 i) ⬝ᵥ n + (n ᵥ* Γ0 i) ⬝ᵥ ν n
        + (n ᵥ* Γd0 i) ⬝ᵥ n) ?_
      filter_upwards [hn, hνA] with n' hn' hνn' hS'
      have h4 := hn' hS hS'
      rw [hκ] at h4
      dsimp only at h4
      rw [scoreChange, sub_eq_zero, hνn' hS'] at h4
      rw [← h4, hνn hS]
      have e1 : (n ᵥ* (Γ s i * Aᵀ)) ⬝ᵥ n' = (n ᵥ* Γ s i) ⬝ᵥ (n' ᵥ* A) := by
        rw [← vecMul_vecMul, vecMul_transpose, dotProduct_comm, dotProduct_mulVec,
          dotProduct_comm]
      rw [vecMul_add, vecMul_add, add_dotProduct, add_dotProduct, e1, ← vecMul_vecMul]
    rw [add_eq_zero_iff_neg_eq] at h2
    exact h2.symm

end Skips
