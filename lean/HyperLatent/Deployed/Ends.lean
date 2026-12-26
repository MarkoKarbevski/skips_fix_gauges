import HyperLatent.Deployed.FirstOrder
import Mathlib.LinearAlgebra.Center

/-!
# Lemma 15: gates at the end

Paper, Appendix D.2, Lemma 15 (Gates at the end), which takes the place of Lemma 7
(`HyperLatent/General/Ends.lean`) in the proof of Theorem 14. The gates at the end are
`c_i = σ(r_i û f)` with a column `f ≠ 0` and different numbers `r_i > 0`, so the block sum of
their matrix is `φ̄ = f r`. If the limit `gateEndExpr` of the derivative of the output vanishes
for all inputs, with a bounded part `Λ`, then `Ė = E Ξ`, `Ḋ = -Ξ D`, `φ̄̇ = -Ξ φ̄` with an
antisymmetric matrix `Ξ`, and `β̇ = 0` and `Λ = 0`: this is `gateEnds`. The paper writes `υ_i` for
`r_i`, `Ψ` for `Λ` and `z` for the number `y` below.

The steps of the proof:
* `step_one_en`: `Ḋ = -Ξ' D`, and the equation for every row `v = u_t` of `u = x E`;
* `ray_en`, `core_en`: along `u_t = s a`, `‖a‖² = d`, the order `s³` says that `Ξ'` is
  antisymmetric, and the order `s` that `Ξ - Ξ' = ϑ I`, with an identity for the gates on the
  sphere `‖a‖² = d`;
* `sphere_en`, `coeff_eq_zero_en`, `scalar_eq_zero_en`: this identity holds for all real
  `y = a f`, and the rates `e^{-r_i y}` of the gates as `y → ∞` make all its coefficients zero.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {n : ℕ}

/-- The block sum `φ̄ = f r` of the gates at the end: its column `i` is `r_i f`. -/
def endPoint (f : d → ℝ) (r : Fin n → ℝ) : Matrix d (Fin n) ℝ := Matrix.of fun j i => r i * f j

section Helpers

omit [Nonempty T]

/-! ### The rates of the gates as `y → ∞` -/

/-- A linear function of `y` times `e^{-c y}`, `c > 0`, goes to zero as `y → ∞`. -/
private theorem tendsto_linear_mul_exp_en {c : ℝ} (hc : 0 < c) (α β : ℝ) :
    Tendsto (fun y : ℝ => (y * α + β) * Real.exp (-(c * y))) atTop (𝓝 0) := by
  have hcy : Tendsto (fun y : ℝ => c * y) atTop atTop := tendsto_id.const_mul_atTop hc
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcy
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hcy
  have h := (h1.const_mul (α / c)).add (h0.const_mul β)
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr fun y => ?_
  simp only [Function.comp_apply, pow_one, pow_zero, one_mul]
  field_simp

/-- `σ(z) (1 - σ(z)) = σ(z)² e^{-z}`. -/
private theorem sigmoid_slope_en (z : ℝ) :
    Real.sigmoid z * (1 - Real.sigmoid z) = Real.sigmoid z ^ 2 * Real.exp (-z) := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg]
  ring

/-- `σ(r y) → 1` as `y → ∞`, for `r > 0`. -/
private theorem tendsto_sigmoid_mul_en {r : ℝ} (hr : 0 < r) :
    Tendsto (fun y : ℝ => Real.sigmoid (r * y)) atTop (𝓝 1) :=
  Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop hr)

/-- **The rates of the gates.** If `∑_i σ'(r_i y) (α_i y + β_i) = 0` for all `y`, with different
numbers `r_i > 0`, all `α_i` and `β_i` vanish: the term with the smallest `r_i` decays the most
slowly. -/
private theorem coeff_eq_zero_en {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hr' : Function.Injective r) (α β : Fin n → ℝ)
    (h : ∀ y : ℝ, ∑ i, Real.sigmoid (r i * y) * (1 - Real.sigmoid (r i * y))
      * (y * α i + β i) = 0) (i : Fin n) : α i = 0 ∧ β i = 0 := by
  classical
  by_contra hi
  -- the smallest `r_i` among the terms with a coefficient that is not zero
  obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter fun i => ¬ (α i = 0 ∧ β i = 0)).exists_min_image r
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine (Finset.mem_filter.1 hm).2 ?_
  -- multiplied by `e^{r_m y}`, all other terms go to zero
  have hother : ∀ j ∈ Finset.univ.erase m, Tendsto (fun y : ℝ => Real.sigmoid (r j * y) ^ 2
      * ((y * α j + β j) * Real.exp (-((r j - r m) * y)))) atTop (𝓝 0) := by
    intro j hj
    by_cases h0 : α j = 0 ∧ β j = 0
    · simp only [h0.1, h0.2, mul_zero, add_zero, zero_mul]
      exact tendsto_const_nhds
    · have hlt : r m < r j := lt_of_le_of_ne
        (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩))
        fun e => (Finset.mem_erase.1 hj).1 (hr' e).symm
      have h1 := ((tendsto_sigmoid_mul_en (hr j)).pow 2).mul
        (tendsto_linear_mul_exp_en (sub_pos.2 hlt) (α j) (β j))
      rwa [mul_zero] at h1
  have hsum := tendsto_finsetSum _ hother
  rw [Finset.sum_const_zero] at hsum
  -- so the term `σ(r_m y)² (α_m y + β_m)` goes to zero
  have hterm : Tendsto (fun y : ℝ => Real.sigmoid (r m * y) ^ 2 * (y * α m + β m)) atTop
      (𝓝 0) := by
    have h1 := hsum.neg
    rw [neg_zero] at h1
    refine h1.congr fun y => ?_
    have e := congrArg (Real.exp (r m * y) * ·) (h y)
    simp only [mul_zero, Finset.mul_sum] at e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at e
    have e1 : ∀ j, Real.exp (r m * y) * (Real.sigmoid (r j * y) * (1 - Real.sigmoid (r j * y))
        * (y * α j + β j)) = Real.sigmoid (r j * y) ^ 2
          * ((y * α j + β j) * Real.exp (-((r j - r m) * y))) := by
      intro j
      have e2 : Real.exp (-((r j - r m) * y)) = Real.exp (r m * y) * Real.exp (-(r j * y)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [sigmoid_slope_en, e2]
      ring
    simp only [e1, sub_self, zero_mul, neg_zero, Real.exp_zero, mul_one] at e
    linarith
  -- and `α_m y + β_m → 0`
  have hlin : Tendsto (fun y : ℝ => y * α m + β m) atTop (𝓝 0) := by
    have h1 := hterm.mul (((tendsto_sigmoid_mul_en (hr m)).pow 2).inv₀ (by norm_num))
    rw [zero_mul] at h1
    refine h1.congr fun y => ?_
    have := (Real.sigmoid_pos (r m * y)).ne'
    field_simp
  -- the differences of its values at `y + 1` and `y` are `α_m`
  have hα : α m = 0 := by
    have h1 := (hlin.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).sub hlin
    rw [sub_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun y => ?_) h1
    simp only [Function.comp_apply, id_eq]
    ring
  refine ⟨hα, tendsto_nhds_unique (tendsto_const_nhds.congr fun y => ?_) hlin⟩
  rw [hα, mul_zero, zero_add]

/-- **The constant term.** If `ϑ ∑_i σ(r_i y) + ∑_i σ'(r_i y) (α_i y + β_i) = 0` for all `y`, with
`r_i > 0` and at least one gate, then `ϑ = 0`: let `y → ∞`. -/
private theorem scalar_eq_zero_en (hn : 1 ≤ n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (ϑ : ℝ) (α β : Fin n → ℝ)
    (h : ∀ y : ℝ, ϑ * ∑ i, Real.sigmoid (r i * y)
      + ∑ i, Real.sigmoid (r i * y) * (1 - Real.sigmoid (r i * y)) * (y * α i + β i) = 0) :
    ϑ = 0 := by
  have h1 : Tendsto (fun y : ℝ => ∑ i, Real.sigmoid (r i * y)) atTop (𝓝 (∑ _i : Fin n, 1)) :=
    tendsto_finsetSum _ fun i _ => tendsto_sigmoid_mul_en (hr i)
  have h2 : Tendsto (fun y : ℝ => ∑ i, Real.sigmoid (r i * y) * (1 - Real.sigmoid (r i * y))
      * (y * α i + β i)) atTop (𝓝 (∑ _i : Fin n, 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h3 := ((tendsto_sigmoid_mul_en (hr i)).pow 2).mul
      (tendsto_linear_mul_exp_en (hr i) (α i) (β i))
    rw [mul_zero] at h3
    refine h3.congr fun y => ?_
    rw [sigmoid_slope_en]
    ring
  have h4 := (h1.const_mul ϑ).add h2
  have h5 := tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (h y).symm) h4
  rw [Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h5
  exact (mul_eq_zero.1 h5.symm).resolve_right (Nat.cast_ne_zero.2 (by omega))

/-! ### Rows -/

/-- The sum `c̄ = ∑_i σ(r_i y)` of the gates at `y = û f`. -/
private noncomputable def gateSum_en (r : Fin n → ℝ) (y : ℝ) : ℝ := ∑ i, Real.sigmoid (r i * y)

/-- The sum `∑_i σ(r_i y) (1 - σ(r_i y)) z_i`: the change of `c̄` when the logits move by `z`. -/
private noncomputable def gateSlope_en (r : Fin n → ℝ) (y : ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i, Real.sigmoid (r i * y) * (1 - Real.sigmoid (r i * y)) * z i

/-- One row of the derivative of RMSNorm: `DN(v)[w]`. -/
private noncomputable def rmsDir_en (ε : ℝ) (v w : d → ℝ) : d → ℝ :=
  (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))⁻¹ • w
    - ((v ⬝ᵥ w) / (Fintype.card d : ℝ)
        * (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))⁻¹ ^ 3) • v

/-- The sum of the gates is positive. -/
private theorem gateSum_pos_en (hn : 1 ≤ n) (r : Fin n → ℝ) (y : ℝ) : 0 < gateSum_en r y :=
  Finset.sum_pos (fun _ _ => Real.sigmoid_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- The sum of the gates is continuous. -/
private theorem continuous_gateSum_en (r : Fin n → ℝ) : Continuous (gateSum_en r) :=
  continuous_finsetSum _ fun _ _ => continuous_sigmoid.comp (continuous_const.mul continuous_id)

/-- The change of the sum of the gates is continuous. -/
private theorem continuous_gateSlope_en (r : Fin n → ℝ) {y : ℝ → ℝ} {z : ℝ → Fin n → ℝ}
    (hy : Continuous y) (hz : ∀ i, Continuous fun ρ => z ρ i) :
    Continuous fun ρ => gateSlope_en r (y ρ) (z ρ) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun ρ => Real.sigmoid (r i * y ρ) :=
    continuous_sigmoid.comp (continuous_const.mul hy)
  exact (h1.mul (continuous_const.sub h1)).mul (hz i)

/-- A bounded quantity `s g(s)` with `g(s) → L` has `L = 0`. -/
private theorem limit_eq_zero_en {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {g : ℝ → M} {L : M} {B : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (h : ∀ s : ℝ, 1 ≤ s → ‖s • g s‖ ≤ B) : L = 0 := by
  refine tendsto_nhds_unique hg (squeeze_zero_norm' (a := fun s : ℝ => |B| * s⁻¹) ?_ ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    have h1 := h s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at h1
    rw [← div_eq_mul_inv, le_div_iff₀ hs0, mul_comm]
    exact h1.trans (le_abs_self B)
  · have := tendsto_inv_atTop_zero.const_mul |B| (α := ℝ)
    rwa [mul_zero] at this

/-- The factor `ρ = s (s² + ε)^{-1/2}` of `û` along `u = s a` goes to one. -/
private theorem tendsto_factor_en (ε : ℝ) :
    Tendsto (fun s : ℝ => (Real.sqrt (s ^ 2 + ε))⁻¹ * s) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => ε * s⁻¹ ^ 2 + 1) atTop (𝓝 (ε * 0 ^ 2 + 1)) :=
    ((tendsto_inv_atTop_zero.pow 2).const_mul ε).add_const 1
  have h2 := (h1.sqrt).inv₀ (by norm_num)
  norm_num at h2
  refine Tendsto.congr' ?_ h2
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have e : s ^ 2 + ε = s ^ 2 * (ε * s⁻¹ ^ 2 + 1) := by field_simp; ring
  rw [e, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hs.ne', mul_one]
  simp

/-- **The two orders along a ray.** Let `ρ(s) → 1`. If `s G(ρ(s)) - s³ C(ρ(s)) k` is bounded, with
continuous `G`, `C` and `C(1) ≠ 0`, then `k = 0` (order `s³`) and `G(1) = 0` (order `s`). -/
private theorem ray_en {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {ρ : ℝ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 1)) {G : ℝ → M} (hG : Continuous G) {C : ℝ → ℝ} (hC : Continuous C)
    (hC1 : C 1 ≠ 0) {k : M} {B : ℝ}
    (h : ∀ s : ℝ, 1 ≤ s → ‖s • G (ρ s) - (s ^ 3 * C (ρ s)) • k‖ ≤ B) : k = 0 ∧ G 1 = 0 := by
  have hG1 : Tendsto (fun s => G (ρ s)) atTop (𝓝 (G 1)) := (hG.tendsto 1).comp hρ
  have hC1' : Tendsto (fun s => C (ρ s)) atTop (𝓝 (C 1)) := (hC.tendsto 1).comp hρ
  have hk : k = 0 := by
    -- divided by `s³`
    have hlim : Tendsto (fun s => s⁻¹ ^ 2 • G (ρ s) - C (ρ s) • k) atTop
        (𝓝 ((0 : ℝ) ^ 2 • G 1 - C 1 • k)) :=
      ((tendsto_inv_atTop_zero.pow 2).smul hG1).sub (hC1'.smul_const k)
    have h0 := limit_eq_zero_en (B := B) hlim fun s hs => ?_
    · rw [zero_pow two_ne_zero, zero_smul, zero_sub, neg_eq_zero] at h0
      exact (smul_eq_zero.1 h0).resolve_left hC1
    · have hs0 : 0 < s := by linarith
      have e : s • G (ρ s) - (s ^ 3 * C (ρ s)) • k
          = s ^ 2 • s • (s⁻¹ ^ 2 • G (ρ s) - C (ρ s) • k) := by
        simp only [smul_sub, smul_smul]
        congr 2
        · field_simp
        · ring
      have h1 := h s hs
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hs0 2)] at h1
      refine le_trans ?_ h1
      exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)
  refine ⟨hk, limit_eq_zero_en (B := B) hG1 fun s hs => ?_⟩
  have h1 := h s hs
  rwa [hk, smul_zero, sub_zero] at h1

/-- The square of a row that is not zero is positive. -/
private theorem dotProduct_self_pos_en {a : d → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a :=
  lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (a j))
    fun e => ha (dotProduct_self_eq_zero.1 e.symm)

/-- A row that is not zero has a positive multiple with `‖a‖² = d`. -/
private theorem exists_scale_en {a : d → ℝ} (ha : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (c • a) ⬝ᵥ (c • a) = (Fintype.card d : ℝ) := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 ha
  have hD : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  have haa := dotProduct_self_pos_en ha
  refine ⟨Real.sqrt ((Fintype.card d : ℝ) / (a ⬝ᵥ a)), Real.sqrt_pos.2 (div_pos hD haa), ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (div_pos hD haa).le, div_mul_cancel₀ _ haa.ne']

/-- A square matrix that maps every row with `‖a‖² = d` to a multiple of itself is a multiple of
the identity matrix. -/
private theorem eq_smul_one_en [DecidableEq d] {M : Matrix d d ℝ}
    (h : ∀ a : d → ℝ, a ⬝ᵥ a = (Fintype.card d : ℝ) → ∃ μ : ℝ, a ᵥ* M = μ • a) :
    ∃ ϑ : ℝ, M = ϑ • (1 : Matrix d d ℝ) := by
  -- by scaling, every row is mapped to a multiple of itself
  have hall : ∀ a : d → ℝ, a ≠ 0 → ∃ μ : ℝ, a ᵥ* M = μ • a := by
    intro a ha
    obtain ⟨c, hc, hca⟩ := exists_scale_en ha
    obtain ⟨μ, hμ⟩ := h _ hca
    refine ⟨μ, smul_right_injective _ hc.ne' ?_⟩
    show c • (a ᵥ* M) = c • (μ • a)
    rw [← smul_vecMul, hμ, smul_comm]
  obtain ⟨ϑ, hϑ⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := Matrix.vecMulLinear M) fun a ha => by
      obtain ⟨μ, hμ⟩ := hall a (ha.ne_zero 0)
      have h1 := LinearIndependent.pair_iff.1 ha μ (-1) (by
        show μ • a + (-1 : ℝ) • (a ᵥ* M) = 0
        rw [hμ, neg_one_smul, add_neg_cancel])
      norm_num at h1
  refine ⟨ϑ, Matrix.ext_of_single_vecMul fun i => ?_⟩
  have h1 := LinearMap.congr_fun hϑ (Pi.single i 1)
  rw [Matrix.vecMul_smul, Matrix.vecMul_one]
  exact h1

/-- A matrix with `a Y a^⊤ = 0` for every row `a` with `‖a‖² = d` is antisymmetric: scale the row,
then polarise. -/
private theorem transpose_eq_neg_en [DecidableEq d] {Y : Matrix d d ℝ}
    (h : ∀ a : d → ℝ, a ⬝ᵥ a = (Fintype.card d : ℝ) → (a ᵥ* Y) ⬝ᵥ a = 0) : Yᵀ = -Y := by
  have hq : ∀ a : d → ℝ, (a ᵥ* Y) ⬝ᵥ a = 0 := by
    intro a
    by_cases ha : a = 0
    · rw [ha, dotProduct_zero]
    obtain ⟨c, hc, hca⟩ := exists_scale_en ha
    have h1 := h _ hca
    rw [smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hc.ne')).resolve_left hc.ne')
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  have hi := hq (Pi.single i 1)
  have hj := hq (Pi.single j 1)
  have hij := hq (Pi.single i 1 + Pi.single j 1)
  simp only [add_vecMul, dotProduct_add, single_one_vecMul, dotProduct_single, Pi.add_apply,
    Matrix.row_apply, mul_one] at hi hj hij
  linarith

/-! ### The gates on the sphere -/

/-- The change of the sum of the gates is additive in the logits. -/
private theorem gateSlope_add_en (r : Fin n → ℝ) (y : ℝ) (z z' : Fin n → ℝ) :
    gateSlope_en r y (fun i => z i + z' i) = gateSlope_en r y z + gateSlope_en r y z' := by
  simp only [gateSlope_en, mul_add, Finset.sum_add_distrib]

/-- The change of the sum of the gates is homogeneous in the logits. -/
private theorem gateSlope_smul_en (r : Fin n → ℝ) (y c : ℝ) (z : Fin n → ℝ) :
    gateSlope_en r y (fun i => c * z i) = c * gateSlope_en r y z := by
  simp only [gateSlope_en, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Analytic continuation in `y`:** the identity on a neighbourhood of `y = 0` holds for all
real `y`. -/
private theorem identity_all_en (r : Fin n → ℝ) (ϑ : ℝ) (α β : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y : ℝ, y ^ 2 < δ →
      ϑ * gateSum_en r y + gateSlope_en r y (fun i => y * α i + β i) = 0) (y : ℝ) :
    ϑ * gateSum_en r y + gateSlope_en r y (fun i => y * α i + β i) = 0 := by
  have hσ : ∀ i, AnalyticOnNhd ℝ (fun y : ℝ => Real.sigmoid (r i * y)) Set.univ := fun i y _ =>
    (analyticAt_const.fun_mul analyticAt_id).sigmoid'
  have hf : AnalyticOnNhd ℝ (fun y : ℝ => ϑ * gateSum_en r y
      + gateSlope_en r y (fun i => y * α i + β i)) Set.univ := by
    intro y _
    refine (analyticAt_const.fun_mul ?_).fun_add ?_
    · exact Finset.analyticAt_fun_sum _ fun i _ => hσ i y (Set.mem_univ _)
    · refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have h1 := hσ i y (Set.mem_univ _)
      exact (h1.fun_mul (analyticAt_const.fun_sub h1)).fun_mul
        ((analyticAt_id.fun_mul analyticAt_const).fun_add analyticAt_const)
  have hev : (fun y : ℝ => ϑ * gateSum_en r y + gateSlope_en r y (fun i => y * α i + β i))
      =ᶠ[𝓝 0] fun _ => 0 := by
    have hopen : IsOpen {y : ℝ | y ^ 2 < δ} := isOpen_lt (by fun_prop) continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds (by simpa using hδ)) fun y hy => h y hy
  exact congrFun (hf.eq_of_eventuallyEq analyticOnNhd_const hev) y

/-- **The gates along the sphere `‖a‖² = d`.** If
`ϑ ∑_i σ(r_i a f) + ∑_i σ'(r_i a f) (a η_i + β_i) = 0` for all rows `a` with `‖a‖² = d`, with
`d ≥ 2`, `f ≠ 0` and different `r_i > 0`, then `ϑ = 0`, `η_i = 0` and `β = 0`. The row
`a = y f / ‖f‖² ± s w` with `w ⊥ f` splits the identity in two; both hold for all real `y`, and
`y → ∞`. -/
private theorem sphere_en (hd : 2 ≤ Fintype.card d) (hn : 1 ≤ n) {f : d → ℝ} (hf : f ≠ 0)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hr' : Function.Injective r) (ϑ : ℝ)
    (η : Fin n → d → ℝ) (β : Fin n → ℝ)
    (h : ∀ a : d → ℝ, a ⬝ᵥ a = (Fintype.card d : ℝ) →
      ϑ * gateSum_en r (a ⬝ᵥ f) + gateSlope_en r (a ⬝ᵥ f) (fun i => a ⬝ᵥ η i + β i) = 0) :
    ϑ = 0 ∧ (∀ i, η i = 0) ∧ β = 0 := by
  classical
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast (by omega : 0 < Fintype.card d)
  have hF : 0 < f ⬝ᵥ f := dotProduct_self_pos_en hf
  -- the two rows `y f / ‖f‖² ± s w`, for `w ⊥ f`, `w ≠ 0`
  have key : ∀ w : d → ℝ, w ≠ 0 → w ⬝ᵥ f = 0 → ∀ y : ℝ, y ^ 2 < Fintype.card d * (f ⬝ᵥ f) →
      gateSlope_en r y (fun i => w ⬝ᵥ η i) = 0
      ∧ ϑ * gateSum_en r y + gateSlope_en r y (fun i => y * ((f ⬝ᵥ η i) / (f ⬝ᵥ f)) + β i)
        = 0 := by
    intro w hw hwf y hy
    have hW : 0 < w ⬝ᵥ w := dotProduct_self_pos_en hw
    have hfw : f ⬝ᵥ w = 0 := by rw [dotProduct_comm, hwf]
    have hs2 : 0 < ((Fintype.card d : ℝ) - y ^ 2 / (f ⬝ᵥ f)) / (w ⬝ᵥ w) :=
      div_pos (sub_pos.2 ((div_lt_iff₀ hF).2 hy)) hW
    obtain ⟨s, hs, hss⟩ : ∃ s : ℝ, 0 < s ∧ s * s * (w ⬝ᵥ w)
        = (Fintype.card d : ℝ) - y ^ 2 / (f ⬝ᵥ f) :=
      ⟨_, Real.sqrt_pos.2 hs2, by rw [Real.mul_self_sqrt hs2.le, div_mul_cancel₀ _ hW.ne']⟩
    have hrow : ∀ c : ℝ, c * c = s * s →
        ϑ * gateSum_en r y + gateSlope_en r y (fun i => y * ((f ⬝ᵥ η i) / (f ⬝ᵥ f)) + β i)
          + c * gateSlope_en r y (fun i => w ⬝ᵥ η i) = 0 := by
      intro c hc
      have haf : ((y / (f ⬝ᵥ f)) • f + c • w) ⬝ᵥ f = y := by
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hwf, smul_zero, add_zero,
          smul_eq_mul, div_mul_cancel₀ _ hF.ne']
      have h1 := h ((y / (f ⬝ᵥ f)) • f + c • w) (by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hwf, hfw,
          smul_eq_mul, mul_zero, add_zero, zero_add]
        rw [← mul_assoc c, hc, hss]
        field_simp
        ring)
      rw [haf] at h1
      rw [← gateSlope_smul_en, add_assoc, ← gateSlope_add_en, ← h1]
      congr 2
      funext i
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    have hp := hrow s rfl
    have hm := hrow (-s) (by ring)
    have h2 : s * gateSlope_en r y (fun i => w ⬝ᵥ η i) = 0 := by linarith
    refine ⟨(mul_eq_zero.1 h2).resolve_left hs.ne', ?_⟩
    rw [h2, add_zero] at hp
    exact hp
  have hδ : 0 < Fintype.card d * (f ⬝ᵥ f) := mul_pos hD hF
  -- a row `w ≠ 0` with `w ⊥ f`
  obtain ⟨w, hw, hwf⟩ : ∃ w : d → ℝ, w ≠ 0 ∧ w ⬝ᵥ f = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
    obtain ⟨j', hj'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card d) j
    refine ⟨f j • Pi.single j' 1 - f j' • Pi.single j 1, fun e => hj ?_, ?_⟩
    · have := congrFun e j'
      simpa [hj'] using this
    · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct,
        single_one_dotProduct, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  -- the part along `f`: `ϑ = 0`, `f^⊤ η_i = 0` and `β = 0`
  have h2 := identity_all_en r ϑ _ β hδ fun y hy => (key w hw hwf y hy).2
  have hϑ : ϑ = 0 := scalar_eq_zero_en hn hr ϑ _ β h2
  have h3 := coeff_eq_zero_en hr hr' (fun i => (f ⬝ᵥ η i) / (f ⬝ᵥ f)) β fun y => by
    have := h2 y
    rwa [hϑ, zero_mul, zero_add] at this
  refine ⟨hϑ, fun i => ?_, funext fun i => (h3 i).2⟩
  -- the part orthogonal to `f`, for `w = η_i`
  by_contra hη
  have hfη : f ⬝ᵥ η i = 0 := (div_eq_zero_iff.1 (h3 i).1).resolve_right hF.ne'
  have h4 := identity_all_en r 0 (fun _ => 0) (fun j => η i ⬝ᵥ η j) hδ fun y hy => by
    have := (key (η i) hη (by rw [dotProduct_comm, hfη]) y hy).1
    simpa only [zero_mul, mul_zero, zero_add] using this
  have h5 := coeff_eq_zero_en hr hr' (fun _ => 0) (fun j => η i ⬝ᵥ η j) fun y => by
    have := h4 y
    rwa [zero_mul, zero_add] at this
  exact (dotProduct_self_pos_en hη).ne' (h5 i).2

/-! ### The row equations -/

/-- One row of `DN(h)[k] = N(h) Y`, with `v = h_t` and `w = h_t Y`, solved for the row `k` of the
direction: `k = w + (⟨w, v⟩ / (d ε)) v`. (As in `HyperLatent/General/Ends.lean`.) -/
private theorem row_eq_of_fderiv_en {ε : ℝ} (hε : 0 < ε) (hd : 0 < Fintype.card d)
    (v k w : d → ℝ)
    (e : rmsDir_en ε v k = (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))⁻¹ • w) :
    k = w + ((w ⬝ᵥ v) / ((Fintype.card d : ℝ) * ε)) • v := by
  rw [rmsDir_en] at e
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast hd
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have hpos : 0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε := by
    have := div_nonneg hvv hD.le
    linarith
  have hρpos : 0 < Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) := Real.sqrt_pos.2 hpos
  have hρ2 : Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) ^ 2
      = (v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε := Real.sq_sqrt hpos.le
  generalize Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) = ρ at e hρpos hρ2
  generalize (Fintype.card d : ℝ) = D at e hρ2 hD ⊢
  have hρ0 : ρ ≠ 0 := hρpos.ne'
  have hD0 : D ≠ 0 := hD.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = (v ⬝ᵥ k) / D * ρ⁻¹ ^ 2 := ⟨_, rfl⟩
  -- multiplying the row by `ρ`: `k = w + c v`
  have hk : k = w + c • v := by
    funext i
    have ei := congrFun e i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ei
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
    rw [hc]
    linear_combination ρ * ei - (k i - w i - (v ⬝ᵥ k) / D * ρ⁻¹ ^ 2 * v i) * hinv
  -- the product with `v`: `c d ε = ⟨w, v⟩`
  have hdot : v ⬝ᵥ k = v ⬝ᵥ w + c * (v ⬝ᵥ v) := by
    rw [hk, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : c * (D * ρ ^ 2) = v ⬝ᵥ k := by
    rw [hc]
    field_simp
  have hcD : c * (D * ε) = w ⬝ᵥ v := by
    rw [hρ2] at h1
    rw [dotProduct_comm]
    have h2 : c * (D * ((v ⬝ᵥ v) / D + ε)) = c * (v ⬝ᵥ v) + c * (D * ε) := by
      field_simp
    linarith
  rw [hk]
  congr 2
  rw [eq_div_iff (mul_ne_zero hD0 hε.ne')]
  exact hcD

/-- The rows of a direction `k` with `DN(h)[k] = N(h) Y`. -/
private theorem rows_of_fderiv_rmsNorm_en {ε : ℝ} (hε : 0 < ε) (hd : 0 < Fintype.card d)
    (h k : Matrix T d ℝ) (Y : Matrix d d ℝ)
    (hk : fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) h k = Skips.rmsNorm ε h * Y)
    (t : T) :
    k t = h t ᵥ* Y + (((h t ᵥ* Y) ⬝ᵥ h t) / ((Fintype.card d : ℝ) * ε)) • h t := by
  classical
  refine row_eq_of_fderiv_en hε hd (h t) (k t) (h t ᵥ* Y) ?_
  have e := congrFun hk t
  rw [Skips.fderiv_rmsNorm_apply hε] at e
  refine e.trans ?_
  show Skips.rmsRow ε (h t) ᵥ* Y = _
  rw [Skips.rmsRow, smul_vecMul]

/-- `N(s a) = ρ a` with `ρ = s (s² + ε)^{-1/2}`, for a row with `‖a‖² = d`. -/
private theorem rmsRow_smul_en (ε : ℝ) (hd : 0 < Fintype.card d) {a : d → ℝ}
    (ha : a ⬝ᵥ a = (Fintype.card d : ℝ)) (s : ℝ) :
    Skips.rmsRow ε (s • a) = ((Real.sqrt (s ^ 2 + ε))⁻¹ * s) • a := by
  have hD : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ((s • a) ⬝ᵥ (s • a)) / (Fintype.card d : ℝ) = s ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, ha, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [Skips.rmsRow, e, smul_smul]

/-- `DN(s a)[s b] = ρ b - ρ³ (⟨a, b⟩ / d) a` with `ρ = s (s² + ε)^{-1/2}`, for a row with
`‖a‖² = d`. -/
private theorem rmsDir_smul_en (ε : ℝ) (hd : 0 < Fintype.card d) {a : d → ℝ}
    (ha : a ⬝ᵥ a = (Fintype.card d : ℝ)) (b : d → ℝ) (s : ℝ) :
    rmsDir_en ε (s • a) (s • b) = ((Real.sqrt (s ^ 2 + ε))⁻¹ * s) • b
      - ((a ⬝ᵥ b) / (Fintype.card d : ℝ) * ((Real.sqrt (s ^ 2 + ε))⁻¹ * s) ^ 3) • a := by
  have hD : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ((s • a) ⬝ᵥ (s • a)) / (Fintype.card d : ℝ) = s ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, ha, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [rmsDir_en, e, smul_smul, smul_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  congr 2
  ring

/-- The change of the logits of the gates when the row `u` moves along `w`:
`û φ̇_i + β̇_i + r_i DN(u)[w] f`. -/
private noncomputable def logitMove_en (ε : ℝ) (f : d → ℝ) (r : Fin n → ℝ)
    (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ) (v w : d → ℝ) (i : Fin n) : ℝ :=
  Skips.rmsRow ε v ⬝ᵥ (fun j => φd j i) + βd i + r i * (rmsDir_en ε v w ⬝ᵥ f)

/-- **The core of the lemma on the ends with gates:** if the row equations
`c̄ v Ξ + (∑_i c_i (1 - c_i) (v̂ φ̇_i + β̇_i + r_i DN(v)[v Ξ] f)) v + Λ(u)_t
  = c̄ v Ξ' + c̄³ (v Ξ' v^⊤ / (d ε)) v` hold for all `u`, with `v = u_t` and a bounded `Λ`, then
`Ξ' = Ξ` is antisymmetric, `φ̇_i = -r_i Ξ f` and `β̇ = 0`. -/
private theorem core_en [Nonempty T] [DecidableEq d] {ε εe : ℝ} (hε : 0 < ε)
    (hd : 2 ≤ Fintype.card d) (hn : 1 ≤ n) {f : d → ℝ} (hf : f ≠ 0) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hr' : Function.Injective r) (Λ : Matrix T d ℝ → Matrix T d ℝ) {B : ℝ}
    (hΛ : ∀ u, ‖Λ u‖ ≤ B) (X Y : Matrix d d ℝ) (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ)
    (h : ∀ (u : Matrix T d ℝ) (t : T),
      gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) • (u t ᵥ* X)
        + gateSlope_en r (Skips.rmsRow εe (u t) ⬝ᵥ f)
            (logitMove_en εe f r φd βd (u t) (u t ᵥ* X)) • u t + Λ u t
      = gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) • (u t ᵥ* Y)
        + (gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) ^ 3
            * (((u t ᵥ* Y) ⬝ᵥ u t) / ((Fintype.card d : ℝ) * ε))) • u t) :
    Yᵀ = -Y ∧ X = Y ∧ (∀ i, (fun j => φd j i) + r i • (Y *ᵥ f) = 0) ∧ βd = 0 := by
  have hd0 : 0 < Fintype.card d := by omega
  have hD : (0 : ℝ) < Fintype.card d := by exact_mod_cast hd0
  obtain ⟨t₀⟩ := id ‹Nonempty T›
  -- the two orders along the ray `u = s a`
  have hray : ∀ a : d → ℝ, a ⬝ᵥ a = (Fintype.card d : ℝ) →
      (a ᵥ* Y) ⬝ᵥ a = 0 ∧
      gateSum_en r (a ⬝ᵥ f) • (a ᵥ* X - a ᵥ* Y) + gateSlope_en r (a ⬝ᵥ f) (fun i =>
        a ⬝ᵥ (fun j => φd j i) + βd i + r i * ((a ᵥ* X) ⬝ᵥ f
          - (a ⬝ᵥ (a ᵥ* X)) / (Fintype.card d : ℝ) * (a ⬝ᵥ f))) • a = 0 := by
    intro a ha
    have hk := ray_en (tendsto_factor_en εe)
      (G := fun ρ => gateSum_en r (ρ * (a ⬝ᵥ f)) • (a ᵥ* X - a ᵥ* Y)
        + gateSlope_en r (ρ * (a ⬝ᵥ f)) (fun i =>
          ρ * (a ⬝ᵥ (fun j => φd j i)) + βd i + r i * (ρ * ((a ᵥ* X) ⬝ᵥ f)
            - (a ⬝ᵥ (a ᵥ* X)) / (Fintype.card d : ℝ) * ρ ^ 3 * (a ⬝ᵥ f))) • a)
      (C := fun ρ => gateSum_en r (ρ * (a ⬝ᵥ f)) ^ 3)
      (k := (((a ᵥ* Y) ⬝ᵥ a) / ((Fintype.card d : ℝ) * ε)) • a) (B := B) ?_ ?_ ?_ ?_
    · obtain ⟨h1, h2⟩ := hk
      refine ⟨?_, ?_⟩
      · have ha0 : a ≠ 0 := fun e => hD.ne' (by rw [← ha, e, dotProduct_zero])
        have h3 := (smul_eq_zero.1 h1).resolve_right ha0
        exact (div_eq_zero_iff.1 h3).resolve_right (mul_ne_zero hD.ne' hε.ne')
      · simpa only [one_mul, one_pow, mul_one] using h2
    · -- `G` is continuous
      refine Continuous.add ?_ ?_
      · exact ((continuous_gateSum_en r).comp (continuous_id.mul continuous_const)).smul
          continuous_const
      · refine Continuous.smul (continuous_gateSlope_en r (by fun_prop) fun i => ?_)
          continuous_const
        fun_prop
    · exact ((continuous_gateSum_en r).comp (continuous_id.mul continuous_const)).pow 3
    · exact (pow_pos (gateSum_pos_en hn r _) 3).ne'
    · -- the bound, by the row equation at `u = s a`
      intro s _
      have e := h (Matrix.of fun _ => s • a) t₀
      have e0 : (Matrix.of fun _ => s • a : Matrix T d ℝ) t₀ = s • a := rfl
      have e1 : gateSlope_en r (Skips.rmsRow εe (s • a) ⬝ᵥ f)
          (logitMove_en εe f r φd βd (s • a) (s • (a ᵥ* X)))
          = gateSlope_en r ((Real.sqrt (s ^ 2 + εe))⁻¹ * s * (a ⬝ᵥ f)) (fun i =>
            (Real.sqrt (s ^ 2 + εe))⁻¹ * s * (a ⬝ᵥ (fun j => φd j i)) + βd i
              + r i * ((Real.sqrt (s ^ 2 + εe))⁻¹ * s * ((a ᵥ* X) ⬝ᵥ f)
                - (a ⬝ᵥ (a ᵥ* X)) / (Fintype.card d : ℝ)
                  * ((Real.sqrt (s ^ 2 + εe))⁻¹ * s) ^ 3 * (a ⬝ᵥ f))) := by
        rw [rmsRow_smul_en εe hd0 ha, smul_dotProduct, smul_eq_mul]
        refine congrArg _ (funext fun i => ?_)
        rw [logitMove_en, rmsRow_smul_en εe hd0 ha, rmsDir_smul_en εe hd0 ha, sub_dotProduct,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
      rw [e0, smul_vecMul, smul_vecMul, e1, rmsRow_smul_en εe hd0 ha, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e
      refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ t₀).trans (hΛ (Matrix.of fun _ => s • a)))
      rw [← norm_neg]
      congr 1
      funext j
      have ej := congrFun e j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at ej ⊢
      linear_combination -ej
  -- order `s³`: `Ξ'` is antisymmetric
  have hY : Yᵀ = -Y := transpose_eq_neg_en fun a ha => (hray a ha).1
  -- order `s`: `Ξ - Ξ' = ϑ I`
  obtain ⟨ϑ, hϑ⟩ := eq_smul_one_en (M := X - Y) fun a ha => by
    have h2 := (hray a ha).2
    generalize gateSlope_en r (a ⬝ᵥ f) _ = S at h2
    have hc := (gateSum_pos_en hn r (a ⬝ᵥ f)).ne'
    refine ⟨-((gateSum_en r (a ⬝ᵥ f))⁻¹ * S), ?_⟩
    rw [Matrix.vecMul_sub, neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hc]
    exact eq_neg_of_add_eq_zero_left h2
  have hXY : X = Y + ϑ • (1 : Matrix d d ℝ) := by rw [← hϑ, add_sub_cancel]
  -- the identity on the sphere
  obtain ⟨h0, h1, h2⟩ := sphere_en hd hn hf hr hr' ϑ
    (fun i => (fun j => φd j i) + r i • (Y *ᵥ f)) βd fun a ha => by
      obtain ⟨h1, h2⟩ := hray a ha
      have ha0 : a ≠ 0 := fun e => hD.ne' (by rw [← ha, e, dotProduct_zero])
      have e1 : a ᵥ* X = a ᵥ* Y + ϑ • a := by
        rw [hXY, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]
      have e2 : a ⬝ᵥ (a ᵥ* X) / (Fintype.card d : ℝ) = ϑ := by
        rw [e1, dotProduct_add, dotProduct_comm a, h1, dotProduct_smul, ha, zero_add, smul_eq_mul,
          mul_div_cancel_right₀ _ hD.ne']
      have e3 : ∀ i, a ⬝ᵥ (fun j => φd j i) + βd i + r i * ((a ᵥ* X) ⬝ᵥ f
          - (a ⬝ᵥ (a ᵥ* X)) / (Fintype.card d : ℝ) * (a ⬝ᵥ f))
          = a ⬝ᵥ ((fun j => φd j i) + r i • (Y *ᵥ f)) + βd i := by
        intro i
        rw [e2, e1, add_dotProduct, smul_dotProduct, smul_eq_mul, add_sub_cancel_right,
          dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]
        ring
      simp only [e3] at h2
      rw [e1, add_sub_cancel_left, smul_smul, ← add_smul] at h2
      rw [mul_comm ϑ]
      exact (smul_eq_zero.1 h2).resolve_right ha0
  refine ⟨hY, ?_, h1, h2⟩
  rw [hXY, h0, zero_smul, add_zero]

/-! ### From the matrices to the rows -/

omit [Fintype T] in
/-- The columns of `W φ̄` for `φ̄ = f r`. -/
private theorem mul_endPoint_en (W : Matrix T d ℝ) (f : d → ℝ) (r : Fin n → ℝ) (t : T)
    (i : Fin n) : (W * endPoint f r) t i = r i * (W t ⬝ᵥ f) := by
  rw [Matrix.mul_apply, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

omit [Fintype T] in
/-- The gates at the end with `φ̄ = f r`: `c_i = σ(r_i û f)`. -/
private theorem endRow_endPoint_en (εe : ℝ) (f : d → ℝ) (r : Fin n → ℝ) (u : Matrix T d ℝ) (t : T)
    (i : Fin n) :
    endRow εe (endPoint f r) u t i = Real.sigmoid (r i * (Skips.rmsRow εe (u t) ⬝ᵥ f)) := by
  rw [endRow, mul_endPoint_en]
  rfl

omit [Fintype T] in
/-- The sum of the gates at the end. -/
private theorem sum_endRow_en (εe : ℝ) (f : d → ℝ) (r : Fin n → ℝ) (u : Matrix T d ℝ) (t : T) :
    ∑ i, endRow εe (endPoint f r) u t i = gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) :=
  Finset.sum_congr rfl fun i _ => endRow_endPoint_en εe f r u t i

/-- The direction in the brackets of `gateEndExpr`, for `φ̄ = f r`. -/
private noncomputable def endDir_en (εe : ℝ) (f : d → ℝ) (r : Fin n → ℝ) (u p Λ : Matrix T d ℝ)
    (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ) : Matrix T d ℝ :=
  Matrix.of fun t j => (∑ i, endRow εe (endPoint f r) u t i) * p t j
    + (∑ i, endRow εe (endPoint f r) u t i * (1 - endRow εe (endPoint f r) u t i)
        * ((Skips.rmsNorm εe u * φd) t i + βd i
          + (fderiv ℝ (Skips.rmsNorm εe) u p * endPoint f r) t i)) * u t j
    + Λ t j

/-- The rows of that direction:
`c̄ p + (∑_i c_i (1 - c_i) (û φ̇_i + β̇_i + r_i DN(u)[p] f)) u + Λ`. -/
private theorem endDir_row_en {εe : ℝ} (hεe : 0 < εe) (f : d → ℝ) (r : Fin n → ℝ)
    (u p Λ : Matrix T d ℝ) (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ) (t : T) :
    endDir_en εe f r u p Λ φd βd t
      = gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) • p t
        + gateSlope_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) (logitMove_en εe f r φd βd (u t) (p t)) • u t
        + Λ t := by
  classical
  have e1 : ∀ i, (fderiv ℝ (Skips.rmsNorm εe) u p * endPoint f r) t i
      = r i * (rmsDir_en εe (u t) (p t) ⬝ᵥ f) := by
    intro i
    rw [mul_endPoint_en]
    exact congrArg (fun w : d → ℝ => r i * (w ⬝ᵥ f))
      (congrFun (Skips.fderiv_rmsNorm_apply hεe u p) t)
  have e2 : ∑ i, endRow εe (endPoint f r) u t i * (1 - endRow εe (endPoint f r) u t i)
        * ((Skips.rmsNorm εe u * φd) t i + βd i
          + (fderiv ℝ (Skips.rmsNorm εe) u p * endPoint f r) t i)
      = gateSlope_en r (Skips.rmsRow εe (u t) ⬝ᵥ f)
          (logitMove_en εe f r φd βd (u t) (p t)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1, endRow_endPoint_en]
    rfl
  funext j
  exact congrArg₂ (fun a b : ℝ => a * p t j + b * u t j + Λ t j) (sum_endRow_en εe f r u t) e2

/-- **Step 1:** from the equation `DN(h)[q] D + N(h) Ḋ = 0` at `h = c̄ u` for all `u = x E`, the
matrix `Ḋ = -Ξ' D` and the rows of `q`. `Dp` is a right inverse of `D`. -/
private theorem step_one_en [Nonempty T] [DecidableEq d] {ε εe : ℝ} (hε : 0 < ε) (hεe : 0 < εe)
    (hd : 0 < Fintype.card d) (hn : 1 ≤ n) {E : Matrix dIn d ℝ} {D : Matrix d dOut ℝ}
    {Ep : Matrix d dIn ℝ} {Dp : Matrix dOut d ℝ} (hEp : Ep * E = 1) (hDp : D * Dp = 1)
    (f : d → ℝ) (r : Fin n → ℝ) (Λ : Matrix T d ℝ → Matrix T d ℝ) (Ed : Matrix dIn d ℝ)
    (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ) (Dd : Matrix d dOut ℝ)
    (h : ∀ x : Matrix T dIn ℝ, gateEndExpr (.rms ε) εe (endPoint f r) D (x * E) (x * Ed)
      (Λ (x * E)) φd βd Dd = 0) :
    ∃ Y : Matrix d d ℝ, Dd = -(Y * D) ∧ ∀ (x : Matrix T dIn ℝ) (t : T),
      gateSum_en r (Skips.rmsRow εe ((x * E) t) ⬝ᵥ f) • (x * Ed) t
        + gateSlope_en r (Skips.rmsRow εe ((x * E) t) ⬝ᵥ f)
            (logitMove_en εe f r φd βd ((x * E) t) ((x * Ed) t)) • (x * E) t + Λ (x * E) t
      = gateSum_en r (Skips.rmsRow εe ((x * E) t) ⬝ᵥ f) • ((x * E) t ᵥ* Y)
        + (gateSum_en r (Skips.rmsRow εe ((x * E) t) ⬝ᵥ f) ^ 3
            * ((((x * E) t ᵥ* Y) ⬝ᵥ (x * E) t) / ((Fintype.card d : ℝ) * ε))) • (x * E) t := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix d d ℝ, Y = -(Dd * Dp) := ⟨_, rfl⟩
  have hx : ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)
          (scaleRows (fun t => ∑ i, endRow εe (endPoint f r) (x * E) t i) (x * E))
          (endDir_en εe f r (x * E) (x * Ed) (Λ (x * E)) φd βd) * D
        + Skips.rmsNorm ε (scaleRows (fun t => ∑ i, endRow εe (endPoint f r) (x * E) t i) (x * E))
          * Dd = 0 := h
  -- multiplying by `D⁺`: `DN(h)[q] = N(h) Ξ'`
  have h1 : ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)
          (scaleRows (fun t => ∑ i, endRow εe (endPoint f r) (x * E) t i) (x * E))
          (endDir_en εe f r (x * E) (x * Ed) (Λ (x * E)) φd βd)
        = Skips.rmsNorm ε (scaleRows (fun t => ∑ i, endRow εe (endPoint f r) (x * E) t i) (x * E))
          * Y := by
    intro x
    have e := congrArg (· * Dp) (hx x)
    simp only [Matrix.add_mul, Matrix.mul_assoc, hDp, Matrix.mul_one, Matrix.zero_mul] at e
    rw [hY, Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left e
  refine ⟨Y, ?_, fun x t => ?_⟩
  · -- substituting back: `N(h) (Ξ' D + Ḋ) = 0` for all `u`, and the rows of the `N(h)` span
    refine eq_neg_of_add_eq_zero_right (Matrix.ext_of_single_vecMul fun i => ?_)
    rw [Matrix.vecMul_zero]
    obtain ⟨t₀⟩ := id ‹Nonempty T›
    have e := hx ((Matrix.of fun _ => Pi.single i 1 : Matrix T d ℝ) * Ep)
    rw [h1, Matrix.mul_assoc _ Ep E, hEp, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_add] at e
    have e1 := congrFun e t₀
    have e2 : Skips.rmsRow ε ((∑ i', endRow εe (endPoint f r)
        (Matrix.of fun _ => Pi.single i 1 : Matrix T d ℝ) t₀ i') • Pi.single i (1 : ℝ))
          ᵥ* (Y * D + Dd) = 0 := e1
    rw [sum_endRow_en, Skips.rmsRow, smul_vecMul, smul_vecMul] at e2
    refine (smul_eq_zero.1 ((smul_eq_zero.1 e2).resolve_left (inv_ne_zero
      (Real.sqrt_pos.2 ?_).ne'))).resolve_left (gateSum_pos_en hn r _).ne'
    have : ∀ v : d → ℝ, 0 ≤ (v ⬝ᵥ v) / (Fintype.card d : ℝ) := fun v =>
      div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    exact add_pos_of_nonneg_of_pos (this _) hε
  · -- the rows of `q`
    have e := rows_of_fderiv_rmsNorm_en hε hd _ _ Y (h1 x) t
    rw [endDir_row_en hεe] at e
    refine e.trans ?_
    have e1 : scaleRows (fun t => ∑ i, endRow εe (endPoint f r) (x * E) t i) (x * E) t
        = gateSum_en r (Skips.rmsRow εe ((x * E) t) ⬝ᵥ f) • (x * E) t := by
      rw [← sum_endRow_en]
      rfl
    rw [e1, smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_smul]
    congr 2
    ring

end Helpers

/-- **Lemma 15 (Gates at the end).** -/
theorem gateEnds {ε εe : ℝ} (hε : 0 < ε) (hεe : 0 < εe) (hd : 2 ≤ Fintype.card d) (hn : 1 ≤ n)
    {E : Matrix dIn d ℝ} {D : Matrix d dOut ℝ} (hE : E.rank = Fintype.card d)
    (hD : D.rank = Fintype.card d) {f : d → ℝ} (hf : f ≠ 0) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hr' : Function.Injective r) (Λ : Matrix T d ℝ → Matrix T d ℝ) (hΛ : ∃ C : ℝ, ∀ u, ‖Λ u‖ ≤ C)
    (Ed : Matrix dIn d ℝ) (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ) (Dd : Matrix d dOut ℝ)
    (h : ∀ x : Matrix T dIn ℝ, gateEndExpr (.rms ε) εe (endPoint f r) D (x * E) (x * Ed)
      (Λ (x * E)) φd βd Dd = 0) :
    ∃ Ξ : Matrix d d ℝ, Ξᵀ = -Ξ ∧ Ed = E * Ξ ∧ Dd = -(Ξ * D) ∧ φd = -(Ξ * endPoint f r)
      ∧ βd = 0 ∧ ∀ u, Λ u = 0 := by
  classical
  -- a left inverse `E⁺` of `E` and a right inverse `D⁺` of `D`
  obtain ⟨Ep, hEp⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  obtain ⟨Dp, hDp⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
  obtain ⟨C, hC⟩ := hΛ
  have hd0 : 0 < Fintype.card d := by omega
  have hu : ∀ u : Matrix T d ℝ, u * Ep * E = u := fun u => by
    rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
  obtain ⟨t₀⟩ := id ‹Nonempty T›
  -- steps 1 and 2: `Ḋ = -Ξ' D` and the row equations
  obtain ⟨Y, hDd, hrow⟩ := step_one_en hε hεe hd0 hn hEp hDp f r Λ Ed φd βd Dd h
  -- step 3: at `u = 0` the equations say `Λ(0) = 0` and `x Ė = 0` for all `x` with `x E = 0`
  have hzero : ∀ x : Matrix T dIn ℝ, x * E = 0 → ∀ t,
      gateSum_en r (Skips.rmsRow εe ((0 : Matrix T d ℝ) t) ⬝ᵥ f) • (x * Ed) t
        + Λ 0 t = 0 := by
    intro x hx t
    have e := hrow x t
    rw [hx] at e
    have h0 : (0 : Matrix T d ℝ) t = 0 := rfl
    rw [h0] at e ⊢
    rwa [smul_zero, smul_zero, Matrix.zero_vecMul, smul_zero, add_zero, add_zero] at e
  have hEd : Ed = E * (Ep * Ed) := by
    refine sub_eq_zero.1 (Matrix.ext_of_single_vecMul fun i => ?_)
    rw [Matrix.vecMul_zero]
    obtain ⟨X, hX⟩ : ∃ X : Matrix T dIn ℝ, X = Matrix.of fun _ => Pi.single i 1 := ⟨_, rfl⟩
    have e1 := hzero (X - X * E * Ep) (by rw [Matrix.sub_mul, hu, sub_self]) t₀
    have e0 := hzero 0 (Matrix.zero_mul _) t₀
    rw [Matrix.zero_mul] at e0
    have e2 : Λ 0 t₀ = 0 := by
      refine Eq.trans ?_ e0
      rw [show (0 : Matrix T d ℝ) t₀ = 0 from rfl, smul_zero, zero_add]
    rw [e2, add_zero] at e1
    have e3 := (smul_eq_zero.1 e1).resolve_left (gateSum_pos_en hn r _).ne'
    have e4 : (X - X * E * Ep) * Ed = X * (Ed - E * (Ep * Ed)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [e4, hX] at e3
    exact e3
  -- so the row equations hold with `v Ξ`, `Ξ = E⁺ Ė`, for all `u`
  have hall : ∀ (u : Matrix T d ℝ) (t : T),
      gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) • (u t ᵥ* (Ep * Ed))
        + gateSlope_en r (Skips.rmsRow εe (u t) ⬝ᵥ f)
            (logitMove_en εe f r φd βd (u t) (u t ᵥ* (Ep * Ed))) • u t + Λ u t
      = gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) • (u t ᵥ* Y)
        + (gateSum_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) ^ 3
            * (((u t ᵥ* Y) ⬝ᵥ u t) / ((Fintype.card d : ℝ) * ε))) • u t := by
    intro u t
    have e := hrow (u * Ep) t
    rw [hu, Matrix.mul_assoc u Ep Ed] at e
    exact e
  -- steps 4 and 5
  obtain ⟨hYt, hXY, hφ, hβ⟩ := core_en hε hd hn hf hr hr' Λ hC (Ep * Ed) Y φd βd hall
  refine ⟨Y, hYt, by rw [hEd, hXY], hDd, ?_, hβ, fun u => ?_⟩
  · ext j i
    have e := congrFun (hφ i) j
    have e1 : (Y * endPoint f r) j i = r i * (Y *ᵥ f) j := mul_endPoint_en Y f r j i
    rw [Matrix.neg_apply, e1]
    exact eq_neg_of_add_eq_zero_left e
  · -- step 6: the logits do not move, so `Λ(u) = 0`
    funext t
    have hq : ∀ v : d → ℝ, (v ᵥ* Y) ⬝ᵥ v = 0 := by
      intro v
      have e : (v ᵥ* Y) ⬝ᵥ v = -((v ᵥ* Y) ⬝ᵥ v) := by
        conv_lhs => rw [dotProduct_comm, ← Matrix.mulVec_transpose, hYt, Matrix.neg_mulVec,
          dotProduct_neg, Matrix.dotProduct_mulVec]
      linarith
    have hz : logitMove_en εe f r φd βd (u t) (u t ᵥ* Y) = fun _ => 0 := by
      funext i
      have e1 : (fun j => φd j i) = -(r i • (Y *ᵥ f)) := eq_neg_of_add_eq_zero_left (hφ i)
      have e2 : u t ⬝ᵥ (u t ᵥ* Y) = 0 := by rw [dotProduct_comm, hq]
      rw [logitMove_en, e1, hβ, rmsDir_en, e2, zero_div, zero_mul,
        zero_smul, sub_zero, Skips.rmsRow, smul_dotProduct, smul_dotProduct, dotProduct_neg,
        dotProduct_smul, Matrix.dotProduct_mulVec, Pi.zero_apply]
      simp only [smul_eq_mul]
      ring
    have e := hall u t
    rw [hXY, hz, hq, zero_div, mul_zero, zero_smul, add_zero] at e
    have e2 : gateSlope_en r (Skips.rmsRow εe (u t) ⬝ᵥ f) (fun _ => 0) = 0 :=
      Finset.sum_eq_zero fun i _ => mul_zero _
    rw [e2, zero_smul, add_zero] at e
    exact left_eq_add.1 e.symm

/-- **The dimension count behind it:** the directions `(Ė, (m, (φ̄̇, β̇)), Ḋ)` for which the limit
vanishes for all inputs, with the part `Λ(u) m`, form a space of dimension at most `d (d - 1)/2`
plus that of the common kernel of the maps `Λ(u)`. -/
theorem finrank_gateEnds_le {M₀ : Type*} [AddCommGroup M₀] [Module ℝ M₀] [FiniteDimensional ℝ M₀]
    {ε εe : ℝ} (hε : 0 < ε) (hεe : 0 < εe) (hd : 2 ≤ Fintype.card d) (hn : 1 ≤ n)
    {E : Matrix dIn d ℝ} {D : Matrix d dOut ℝ} (hE : E.rank = Fintype.card d)
    (hD : D.rank = Fintype.card d) {f : d → ℝ} (hf : f ≠ 0) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hr' : Function.Injective r) (Λ : Matrix T d ℝ → M₀ →ₗ[ℝ] Matrix T d ℝ)
    (hΛ : ∀ m, ∃ C : ℝ, ∀ u, ‖Λ u m‖ ≤ C)
    (K : Submodule ℝ
      (Matrix dIn d ℝ × (M₀ × (Matrix d (Fin n) ℝ × (Fin n → ℝ))) × Matrix d dOut ℝ))
    (hK : ∀ η ∈ K, ∀ x : Matrix T dIn ℝ, gateEndExpr (.rms ε) εe (endPoint f r) D (x * E) (x * η.1)
      (Λ (x * E) η.2.1.1) η.2.1.2.1 η.2.1.2.2 η.2.2 = 0) :
    Module.finrank ℝ K ≤ Fintype.card d * (Fintype.card d - 1) / 2
      + Module.finrank ℝ (⨅ u, LinearMap.ker (Λ u) : Submodule ℝ M₀) := by
  classical
  obtain ⟨Ep, hEp⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  have key := fun η (hη : η ∈ K) => gateEnds hε hεe hd hn hE hD hf hr hr'
    (fun u => Λ u η.2.1.1) (hΛ η.2.1.1) η.1 η.2.1.2.1 η.2.1.2.2 η.2.2 (hK η hη)
  have hEΞ : ∀ Ξ : Matrix d d ℝ, Ep * (E * Ξ) = Ξ := fun Ξ => by
    rw [← Matrix.mul_assoc, hEp, Matrix.one_mul]
  -- the linear map `(Ė, (m, (φ̇, β̇)), Ḋ) ↦ (E⁺ Ė, m)` to the antisymmetric matrices times the
  -- kernel
  let l : K →ₗ[ℝ] (Skips.antisymmetric d)
      × (⨅ u, LinearMap.ker (Λ u) : Submodule ℝ M₀) :=
    { toFun := fun η => (⟨Ep * η.1.1, by
          obtain ⟨Ξ, h1, h2, -⟩ := key η.1 η.2
          rw [h2, hEΞ]
          exact h1⟩,
        ⟨η.1.2.1.1, by
          obtain ⟨Ξ, -, -, -, -, -, h6⟩ := key η.1 η.2
          exact (Submodule.mem_iInf _).2 fun u => LinearMap.mem_ker.2 (h6 u)⟩)
      map_add' := fun η η' => Prod.ext (Subtype.ext (Matrix.mul_add _ _ _)) rfl
      map_smul' := fun c η => Prod.ext (Subtype.ext (Matrix.mul_smul _ _ _)) rfl }
  -- it is injective: `Ė`, `Ḋ`, `φ̇` and `β̇` are given by `Ξ`
  have hl : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro η hη
    obtain ⟨Ξ, -, h2, h3, h4, h5, -⟩ := key η.1 η.2
    have e := LinearMap.mem_ker.1 hη
    have e1 : Ep * η.1.1 = 0 := congrArg (fun p => (p.1 : Matrix d d ℝ)) e
    have e2 : η.1.2.1.1 = 0 := congrArg (fun p => (p.2 : M₀)) e
    rw [h2, hEΞ] at e1
    rw [e1, Matrix.mul_zero] at h2
    rw [e1, Matrix.zero_mul, neg_zero] at h3 h4
    exact Subtype.ext (Prod.ext h2 (Prod.ext (Prod.ext e2 (Prod.ext h4 h5)) h3))
  calc Module.finrank ℝ K
      ≤ Module.finrank ℝ ((Skips.antisymmetric d)
          × (⨅ u, LinearMap.ker (Λ u) : Submodule ℝ M₀)) :=
        LinearMap.finrank_le_finrank_of_injective hl
    _ = _ := by rw [Module.finrank_prod, Skips.finrank_antisymmetric]

end HyperLatent
