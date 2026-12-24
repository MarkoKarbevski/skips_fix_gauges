import SkipsLean.Lossless.Family
import SkipsLean.Basic.RMSNorm
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.TietzeExtension

/-!
# Lossless reductions: the examples of the appendix

Paper (extended abstract): Appendix B, "What [the proposition 'No lossless reduction goes further']
covers", "What it leaves out" and "Explicit parameters".

* "The smallest example is the network `x ↦ x a b` with the two parameters `a` and `b`. Its
  functional dimension is `1`. The map `(a, b) ↦ (1, a b)` is a lossless parameter reduction that
  fixes the first entry, and […] no second entry can be fixed as well."
  `finrank_range_fderiv_productExample`, `productExample_fix_first`, `productExample_not_fix_both`.
* "Continuity is not enough: a space-filling curve is a continuous map of `ℝ` onto `ℝ^Params`."
  `exists_continuous_surjective_real`.
* "The functions `x ↦ (tanh a + tanh b) x` have two parameters and functional dimension `1`, but
  fixing `a` or `b` is not lossless: with `a` fixed, the slopes fill an interval of length `2`, and
  with both parameters they fill `(-2, 2)`." `range_tanh_add_tanh_left`, `range_tanh_add_tanh`,
  `tanhExample_not_fix_first`, `finrank_range_fderiv_tanhExample`.
* "The orthogonal `d × d` matrices […] span `ℝ^{d × d}` […]. So none of their entries is fixed, and
  none is a combination of the others." `span_orthogonalGroup_eq_top`,
  `eq_zero_of_forall_orthogonal_sum_eq`.
* "[…] the Cayley transform `Q = (I - S)(I + S)⁻¹` of an antisymmetric matrix `S`, which gives the
  orthogonal matrices without the eigenvalue `-1` […]." `cayleyTransform_spec`,
  `exists_cayley_of_isUnit`.
-/

namespace Skips

open Matrix MeasureTheory

/-! ### The network `x ↦ x a b` -/

/-- **Fixing the first entry of `x ↦ x a b` to `1` is lossless:** for every `(a, b)` the weights
`(1, a b)` give the same function. -/
theorem productExample_fix_first (p : ℝ × ℝ) :
    (fun x : ℝ => x * 1 * (p.1 * p.2)) = fun x => x * p.1 * p.2 := by
  funext x
  ring

/-- **No second entry of `x ↦ x a b` can be fixed as well:** for any values `a₀, b₀` chosen in
advance, almost all weights have another function than `x ↦ x a₀ b₀`. -/
theorem productExample_not_fix_both (a₀ b₀ : ℝ) :
    ∀ᵐ p : ℝ × ℝ, (fun x : ℝ => x * p.1 * p.2) ≠ fun x => x * a₀ * b₀ := by
  -- the weights with `a b = a₀ b₀` form a closed set
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = a₀ * b₀} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have h0 : volume {p : ℝ × ℝ | p.1 * p.2 = a₀ * b₀} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    -- for every `a ≠ 0` at most one `b` satisfies the equation
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with a ha
    refine Set.Subsingleton.measure_zero (fun b hb b' hb' => ?_) volume
    have e : a * b = a₀ * b₀ := hb
    have e' : a * b' = a₀ * b₀ := hb'
    exact mul_left_cancel₀ ha (e.trans e'.symm)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp h
  -- equal functions have the same value at `x = 1`
  have h1 := congrFun h 1
  simp only [one_mul] at h1
  exact hp h1

/-- **The functional dimension of `x ↦ x a b` is `1` at all weights `(a, b) ≠ (0, 0)`:** the rank of
the Jacobian of the outputs on a batch is at most `1`, with equality for the batch of the one input
`1`. -/
theorem finrank_range_fderiv_productExample {p : ℝ × ℝ} (hp : p ≠ 0) :
    (∀ (n : ℕ) (X : Fin n → ℝ), Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun q : ℝ × ℝ => fun i => X i * q.1 * q.2) p).toLinearMap) ≤ 1) ∧
    Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun q : ℝ × ℝ => fun _ : Fin 1 => 1 * q.1 * q.2) p).toLinearMap) = 1 := by
  -- the derivative along `v` is `(v₁ b + a v₂) X`
  have hd : ∀ (n : ℕ) (X : Fin n → ℝ) (v : ℝ × ℝ), fderiv ℝ
      (fun q : ℝ × ℝ => fun i => X i * q.1 * q.2) p v = (v.1 * p.2 + p.1 * v.2) • X := by
    intro n X v
    have h : HasFDerivAt (fun q : ℝ × ℝ => fun i => X i * q.1 * q.2)
        (ContinuousLinearMap.pi fun i => (X i * p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ
          + p.2 • (X i • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      refine hasFDerivAt_pi.2 fun i => ?_
      exact (hasFDerivAt_fst.const_mul (X i)).mul hasFDerivAt_snd
    rw [h.fderiv]
    funext i
    simp only [ContinuousLinearMap.pi_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      smul_eq_mul, Pi.smul_apply]
    ring
  have hle : ∀ (n : ℕ) (X : Fin n → ℝ), Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun q : ℝ × ℝ => fun i => X i * q.1 * q.2) p).toLinearMap) ≤ 1 := by
    intro n X
    refine (Submodule.finrank_mono (t := Submodule.span ℝ {X}) ?_).trans
      ((finrank_span_le_card ({X} : Set (Fin n → ℝ))).trans (by simp))
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨v.1 * p.2 + p.1 * v.2, (hd n X v).symm⟩
  refine ⟨hle, le_antisymm (hle 1 fun _ => 1) ?_⟩
  -- the derivative along `(b, a)` is `a² + b² ≠ 0`
  rw [Submodule.one_le_finrank_iff]
  intro h0
  have hm : fderiv ℝ (fun q : ℝ × ℝ => fun _ : Fin 1 => 1 * q.1 * q.2) p (p.2, p.1)
      ∈ LinearMap.range (fderiv ℝ
        (fun q : ℝ × ℝ => fun _ : Fin 1 => 1 * q.1 * q.2) p).toLinearMap := ⟨(p.2, p.1), rfl⟩
  rw [h0, Submodule.mem_bot, hd 1 (fun _ => 1)] at hm
  have h1 : p.2 * p.2 + p.1 * p.1 = 0 := by simpa using congrFun hm 0
  have h2 : p.1 = 0 := by nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
  have h3 : p.2 = 0 := by nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
  exact hp (Prod.ext h2 h3)

/-! ### A continuous family with one parameter can contain all functions -/

/-- The points `2 k + c`, with `k` a natural number and `c` in the Cantor set, form a closed subset
of `ℝ`, homeomorphic to `ℕ × 2^ℕ`. -/
private theorem exists_isClosedEmbedding_exl :
    ∃ e : ℕ × (ℕ → Bool) → ℝ, Topology.IsClosedEmbedding e := by
  -- `ι` is the inclusion of the Cantor set, with values in `[0, 1]`
  obtain ⟨ι, hc, hi, h01⟩ : ∃ ι : (ℕ → Bool) → ℝ, Continuous ι ∧ Function.Injective ι ∧
      ∀ c, ι c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨fun c => (cantorSetHomeomorphNatToBool.symm c : ℝ),
      continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous,
      Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective,
      fun c => cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm c).2⟩
  have hcont : Continuous fun p : ℕ × (ℕ → Bool) => 2 * (p.1 : ℝ) + ι p.2 := by fun_prop
  refine ⟨fun p => 2 * (p.1 : ℝ) + ι p.2, .of_continuous_injective_isClosedMap hcont ?_ ?_⟩
  · -- injective: the intervals `[2 k, 2 k + 1]` are disjoint
    rintro ⟨k, c⟩ ⟨k', c'⟩ h
    have h' : 2 * (k : ℝ) + ι c = 2 * (k' : ℝ) + ι c' := h
    have h1 := h01 c
    have h2 := h01 c'
    have l1 : (k : ℝ) < k' + 1 := by linarith [h1.1, h2.2]
    have l2 : (k' : ℝ) < k + 1 := by linarith [h2.1, h1.2]
    have hk : k = k' := by
      have l1' : k < k' + 1 := by exact_mod_cast l1
      have l2' : k' < k + 1 := by exact_mod_cast l2
      omega
    subst hk
    rw [hi (add_left_cancel h')]
  · -- proper: a bounded set meets finitely many of the intervals
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩).isClosedMap
    obtain ⟨M, hM⟩ := hK.bddAbove
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ((Set.finite_Iic N).isCompact.prod isCompact_univ).of_isClosed_subset
      (hK.isClosed.preimage hcont) ?_
    rintro ⟨k, c⟩ hp
    have h1 : 2 * (k : ℝ) + ι c ≤ M := hM hp
    have h2 := (h01 c).1
    have h3 : (k : ℝ) ≤ N := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact ⟨Set.mem_Iic.2 (by exact_mod_cast h3), Set.mem_univ _⟩

/-- **Continuity is not enough:** for every `n` there is a continuous map of `ℝ` onto `ℝ^n`. -/
theorem exists_continuous_surjective_real (n : ℕ) :
    ∃ f : ℝ → (Fin n → ℝ), Continuous f ∧ Function.Surjective f := by
  obtain ⟨e, he⟩ := exists_isClosedEmbedding_exl
  -- the unit ball is a continuous image of the Cantor set
  have : Nonempty (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have : CompactSpace (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨ψ, hψ, hs⟩ :=
    exists_nat_bool_continuous_surjective_of_compact (Metric.closedBall (0 : Fin n → ℝ) 1)
  -- so `(k, c) ↦ k ψ(c)` is onto the union of the balls of radius `k`; extend it to `ℝ`
  have hF : Continuous fun p : ℕ × (ℕ → Bool) => (p.1 : ℝ) • (ψ p.2 : Fin n → ℝ) := by fun_prop
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' he ⟨_, hF⟩
  refine ⟨g, g.continuous, fun v => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖v‖
  have hk0 : (0 : ℝ) < k := (norm_nonneg v).trans_lt hk
  have hv : (k : ℝ)⁻¹ • v ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hk0.le,
      inv_mul_le_iff₀ hk0, mul_one]
    exact hk.le
  obtain ⟨c, hc⟩ := hs ⟨_, hv⟩
  refine ⟨e (k, c), (congrFun hg (k, c)).trans ?_⟩
  show (k : ℝ) • (ψ c : Fin n → ℝ) = v
  rw [hc]
  exact smul_inv_smul₀ hk0.ne' v

/-! ### The functions `x ↦ (tanh a + tanh b) x` -/

/-- The range of `tanh` is `(-1, 1)`. -/
private theorem exists_tanh_eq_exl {y : ℝ} (h1 : -1 < y) (h2 : y < 1) :
    ∃ b, Real.tanh b = y :=
  ⟨Real.artanh y, Real.tanh_artanh ⟨h1, h2⟩⟩

/-- With `a` fixed the slopes fill an interval of length `2`. -/
theorem range_tanh_add_tanh_left (a : ℝ) :
    Set.range (fun b : ℝ => Real.tanh a + Real.tanh b)
      = Set.Ioo (Real.tanh a - 1) (Real.tanh a + 1) := by
  ext y
  constructor
  · rintro ⟨b, rfl⟩
    have h1 := Real.neg_one_lt_tanh b
    have h2 := Real.tanh_lt_one b
    constructor <;> dsimp only <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hb⟩ := exists_tanh_eq_exl (y := y - Real.tanh a) (by linarith) (by linarith)
    exact ⟨b, by dsimp only; rw [hb]; ring⟩

/-- With both parameters the slopes fill `(-2, 2)`. -/
theorem range_tanh_add_tanh :
    Set.range (fun p : ℝ × ℝ => Real.tanh p.1 + Real.tanh p.2) = Set.Ioo (-2) 2 := by
  ext y
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    have h1 := Real.neg_one_lt_tanh a
    have h2 := Real.tanh_lt_one a
    have h3 := Real.neg_one_lt_tanh b
    have h4 := Real.tanh_lt_one b
    constructor <;> dsimp only <;> linarith
  · rintro ⟨h1, h2⟩
    -- both summands are `y / 2`
    obtain ⟨b, hb⟩ := exists_tanh_eq_exl (y := y / 2) (by linarith) (by linarith)
    exact ⟨(b, b), by dsimp only; rw [hb]; ring⟩

/-- `tanh` is continuous. -/
private theorem continuous_tanh_exl : Continuous Real.tanh := by
  have h : Real.tanh = fun z => Real.sinh z / Real.cosh z :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun z => (Real.cosh_pos z).ne'

/-- **Fixing `a` in `x ↦ (tanh a + tanh b) x` is not lossless:** for every `a₀` the weights whose
function is not computed with `a = a₀` do not form a null set. The parameter `b` is symmetric. -/
theorem tanhExample_not_fix_first (a₀ : ℝ) :
    ¬ ∀ᵐ p : ℝ × ℝ, ∃ b, (fun x : ℝ => (Real.tanh a₀ + Real.tanh b) * x)
      = fun x => (Real.tanh p.1 + Real.tanh p.2) * x := by
  intro h
  -- the weights with a slope below `tanh a₀ - 1` form an open set, which is not empty
  have ho : IsOpen {p : ℝ × ℝ | Real.tanh p.1 + Real.tanh p.2 < Real.tanh a₀ - 1} :=
    isOpen_lt ((continuous_tanh_exl.comp continuous_fst).add
      (continuous_tanh_exl.comp continuous_snd)) continuous_const
  have hne : {p : ℝ × ℝ | Real.tanh p.1 + Real.tanh p.2 < Real.tanh a₀ - 1}.Nonempty := by
    have h1 := Real.neg_one_lt_tanh a₀
    have h2 := Real.tanh_lt_one a₀
    have hy : (Real.tanh a₀ - 3) / 2 ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
    rw [← range_tanh_add_tanh] at hy
    obtain ⟨p, hp⟩ := hy
    refine ⟨p, ?_⟩
    show Real.tanh p.1 + Real.tanh p.2 < Real.tanh a₀ - 1
    have hp' : Real.tanh p.1 + Real.tanh p.2 = (Real.tanh a₀ - 3) / 2 := hp
    linarith
  -- so it contains weights whose function is computed with `a = a₀`: a contradiction at `x = 1`
  obtain ⟨p, hp, b, hb⟩ := (Measure.dense_of_ae h).inter_open_nonempty _ ho hne
  have hp' : Real.tanh p.1 + Real.tanh p.2 < Real.tanh a₀ - 1 := hp
  have h1 := congrFun hb 1
  simp only [mul_one] at h1
  linarith [Real.neg_one_lt_tanh b]

/-- `tanh' = 1 - tanh²`. -/
private theorem hasDerivAt_tanh_exl (y : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  have hfun : Real.tanh = fun z => Real.sinh z / Real.cosh z :=
    funext Real.tanh_eq_sinh_div_cosh
  have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  have hc := (Real.cosh_pos y).ne'
  have heq : 1 - Real.tanh y ^ 2
      = (Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y) / Real.cosh y ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [heq, hfun]
  exact h

/-- The derivative of the outputs `(tanh a + tanh b) X i` is the derivative of the slope times
`X`. -/
private theorem fderiv_tanhExample_exl (p : ℝ × ℝ) : ∃ s : ℝ × ℝ →L[ℝ] ℝ, s (1, 0) ≠ 0 ∧
    ∀ (n : ℕ) (X : Fin n → ℝ) (v : ℝ × ℝ), fderiv ℝ
      (fun q : ℝ × ℝ => fun i => (Real.tanh q.1 + Real.tanh q.2) * X i) p v = s v • X := by
  have h1 := (hasDerivAt_tanh_exl p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h2 := (hasDerivAt_tanh_exl p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  refine ⟨(1 - Real.tanh p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
    + (1 - Real.tanh p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, fun n X v => ?_⟩
  rotate_left
  · have h3 : HasFDerivAt (fun q : ℝ × ℝ => fun i => (Real.tanh q.1 + Real.tanh q.2) * X i)
        (ContinuousLinearMap.pi fun i => (X i) • ((1 - Real.tanh p.1 ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - Real.tanh p.2 ^ 2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_pi.2 fun i => (h1.add h2).mul_const (X i)
    rw [h3.fderiv]
    funext i
    exact mul_comm (X i) (((1 - Real.tanh p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (1 - Real.tanh p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) v)
  · -- the derivative in `a` is `1 - tanh² a ≠ 0`
    have h4 : Real.tanh p.1 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (Real.abs_tanh_lt_one _)
    have h5 : ((1 - Real.tanh p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (1 - Real.tanh p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ))
        = 1 - Real.tanh p.1 ^ 2 := by simp
    rw [h5]
    linarith

/-- **The functional dimension of `x ↦ (tanh a + tanh b) x` is `1` at all weights:** the rank of
the Jacobian of the outputs on a batch is at most `1`, with equality for the batch of the one input
`1`. -/
theorem finrank_range_fderiv_tanhExample (p : ℝ × ℝ) :
    (∀ (n : ℕ) (X : Fin n → ℝ), Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun q : ℝ × ℝ => fun i => (Real.tanh q.1 + Real.tanh q.2) * X i) p).toLinearMap) ≤ 1) ∧
    Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun q : ℝ × ℝ => fun _ : Fin 1 => (Real.tanh q.1 + Real.tanh q.2) * 1) p).toLinearMap)
        = 1 := by
  obtain ⟨s, hs, hd⟩ := fderiv_tanhExample_exl p
  -- the range is contained in the line of `X`
  have hle : ∀ (n : ℕ) (X : Fin n → ℝ), Module.finrank ℝ (LinearMap.range (fderiv ℝ
      (fun q : ℝ × ℝ => fun i => (Real.tanh q.1 + Real.tanh q.2) * X i) p).toLinearMap) ≤ 1 := by
    intro n X
    refine (Submodule.finrank_mono (t := Submodule.span ℝ {X}) ?_).trans
      ((finrank_span_le_card ({X} : Set (Fin n → ℝ))).trans (by simp))
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨s v, (hd n X v).symm⟩
  refine ⟨hle, le_antisymm (hle 1 fun _ => 1) ?_⟩
  -- and it is not zero for `X = 1`
  rw [Submodule.one_le_finrank_iff]
  intro h0
  have hm : fderiv ℝ (fun q : ℝ × ℝ => fun _ : Fin 1 => (Real.tanh q.1 + Real.tanh q.2) * 1) p
      (1, 0) ∈ LinearMap.range (fderiv ℝ
      (fun q : ℝ × ℝ => fun _ : Fin 1 => (Real.tanh q.1 + Real.tanh q.2) * 1) p).toLinearMap :=
    ⟨(1, 0), rfl⟩
  rw [h0, Submodule.mem_bot, hd 1 (fun _ => 1) (1, 0)] at hm
  have h1 := congrFun hm 0
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h1
  exact hs h1

/-! ### Orthogonal matrices -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A permutation matrix is orthogonal. -/
private theorem permMatrix_mem_exl (σ : Equiv.Perm d) :
    (Matrix.of fun i j => if σ i = j then (1 : ℝ) else 0) ∈ Matrix.orthogonalGroup d ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  show (Matrix.of fun i j => if σ i = j then (1 : ℝ) else 0)
    * (Matrix.of fun i j => if σ i = j then (1 : ℝ) else 0)ᵀ = 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]

/-- A diagonal matrix with entries `±1` is orthogonal. -/
private theorem diagonal_mem_exl (ε : d → ℝ) (h : ∀ i, ε i * ε i = 1) :
    Matrix.diagonal ε ∈ Matrix.orthogonalGroup d ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  show Matrix.diagonal ε * (Matrix.diagonal ε)ᵀ = 1
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext h)

/-- **The orthogonal matrices span all matrices.** -/
theorem span_orthogonalGroup_eq_top :
    Submodule.span ℝ (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun M => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  -- `P` exchanges `i` and `j`, and `D` changes the sign of row `i`: `P - D P` is twice the matrix
  -- unit of the entry `(i, j)`
  set P : Matrix d d ℝ := Matrix.of fun a b =>
    if Equiv.swap i j a = b then 1 else 0 with hP
  set D : Matrix d d ℝ := Matrix.diagonal fun k => if k = i then -1 else 1 with hD
  have hPm : P ∈ Matrix.orthogonalGroup d ℝ := permMatrix_mem_exl _
  have hDm : D ∈ Matrix.orthogonalGroup d ℝ :=
    diagonal_mem_exl _ fun k => by split_ifs <;> norm_num
  have e : Matrix.single i j (M i j) = (M i j / 2) • (P - D * P) := by
    ext a b
    rw [Matrix.smul_apply, Matrix.sub_apply, hD, Matrix.diagonal_mul, hP,
      Matrix.of_apply, Matrix.single_apply]
    by_cases ha : a = i
    · subst ha
      by_cases hb : j = b
      · subst hb
        simp
        ring
      · simp [hb]
    · simp [ha, Ne.symm ha]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hPm)
    (Submodule.subset_span (mul_mem hDm hPm)))

/-- **No entry of the orthogonal matrices is fixed or a combination of the others:** if a linear
combination of the entries, with coefficients `a`, vanishes at all orthogonal matrices, or has the
same value `c` at all of them, then all coefficients vanish. -/
theorem eq_zero_of_forall_orthogonal_sum_eq (a : Matrix d d ℝ) (c : ℝ)
    (h : ∀ Q ∈ Matrix.orthogonalGroup d ℝ, ∑ i, ∑ j, a i j * Q i j = c) : a = 0 := by
  -- the linear combination as a linear form
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix d d ℝ →ₗ[ℝ] ℝ, ∀ Q, φ Q = ∑ i, ∑ j, a i j * Q i j :=
    ⟨{ toFun := fun Q => ∑ i, ∑ j, a i j * Q i j
       map_add' := fun Q R => by
         simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
       map_smul' := fun r Q => by
         simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring },
      fun _ => rfl⟩
  -- `1` and `-1` are orthogonal, so `c = -c`
  have h1 : φ 1 = c := (hφ 1).trans (h 1 (one_mem _))
  have hneg : (-1 : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    show (-1 : Matrix d d ℝ) * (-1)ᵀ = 1
    simp
  have h2 : φ (-1) = c := (hφ (-1)).trans (h _ hneg)
  have hc : c = 0 := by
    rw [map_neg, h1] at h2
    linarith
  -- the form vanishes on the span, which is everything
  have hker : Submodule.span ℝ (Matrix.orthogonalGroup d ℝ : Set (Matrix d d ℝ))
      ≤ LinearMap.ker φ :=
    Submodule.span_le.2 fun Q hQ => LinearMap.mem_ker.2 ((hφ Q).trans ((h Q hQ).trans hc))
  rw [span_orthogonalGroup_eq_top] at hker
  ext i j
  have h3 : φ (Matrix.single i j 1) = 0 := LinearMap.mem_ker.1 (hker Submodule.mem_top)
  rw [hφ, Finset.sum_eq_single i, Finset.sum_eq_single j] at h3
  · simpa using h3
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- `1 + S` is invertible for an antisymmetric `S`: `(1 + S) v = 0` gives
`v · v = - v · S v = 0`. -/
private theorem isUnit_one_add_exl {S : Matrix d d ℝ} (hS : Sᵀ = -S) : IsUnit (1 + S).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  -- `v · S v = 0`
  have h1 : v ⬝ᵥ (S *ᵥ v) = 0 := by
    have e : v ⬝ᵥ (S *ᵥ v) = -(v ⬝ᵥ (S *ᵥ v)) := by
      calc v ⬝ᵥ (S *ᵥ v) = (Sᵀ *ᵥ v) ⬝ᵥ v := by
            rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
        _ = -(v ⬝ᵥ (S *ᵥ v)) := by
            rw [hS, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  have h2 : v ⬝ᵥ ((1 + S) *ᵥ v) = 0 := by rw [h, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, h1, add_zero] at h2
  exact hv (dotProduct_self_eq_zero.1 h2)

/-- **The Cayley transform of an antisymmetric matrix is orthogonal,** and `-1` is not an eigenvalue
of it. -/
theorem cayleyTransform_spec {S : Matrix d d ℝ} (hS : Sᵀ = -S) :
    IsUnit (1 + S).det ∧ (1 - S) * (1 + S)⁻¹ ∈ Matrix.orthogonalGroup d ℝ ∧
      IsUnit (1 + (1 - S) * (1 + S)⁻¹).det := by
  have hA := isUnit_one_add_exl hS
  have hAt : (1 + S)ᵀ = 1 - S := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hS, sub_eq_add_neg]
  have hBt : (1 - S)ᵀ = 1 + S := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hS, sub_neg_eq_add]
  have hB : IsUnit (1 - S).det := by rw [← hAt, Matrix.det_transpose]; exact hA
  have hcomm : (1 + S) * (1 - S) = (1 - S) * (1 + S) := by noncomm_ring
  refine ⟨hA, ?_, ?_⟩
  · -- `Qᵀ Q = (1 - S)⁻¹ (1 + S) (1 - S) (1 + S)⁻¹ = 1`
    rw [Matrix.mem_orthogonalGroup_iff']
    show ((1 - S) * (1 + S)⁻¹)ᵀ * ((1 - S) * (1 + S)⁻¹) = 1
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hAt, hBt]
    calc (1 - S)⁻¹ * (1 + S) * ((1 - S) * (1 + S)⁻¹)
        = (1 - S)⁻¹ * ((1 + S) * (1 - S)) * (1 + S)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((1 - S)⁻¹ * (1 - S)) * ((1 + S) * (1 + S)⁻¹) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hB, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
  · -- `1 + Q = 2 (1 + S)⁻¹`
    have e : (1 + (1 - S) * (1 + S)⁻¹) * (1 + S) = (2 : ℝ) • (1 : Matrix d d ℝ) := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, two_smul]
      noncomm_ring
    have h2 : IsUnit ((1 + (1 - S) * (1 + S)⁻¹) * (1 + S)).det := by
      rw [e, Matrix.det_smul, Matrix.det_one, mul_one]
      exact (isUnit_iff_ne_zero.2 two_ne_zero).pow _
    rw [Matrix.det_mul] at h2
    exact isUnit_of_mul_isUnit_left h2

/-- **Every orthogonal matrix without the eigenvalue `-1` is the Cayley transform of exactly one
antisymmetric matrix.** -/
theorem exists_cayley_of_isUnit {Q : Matrix d d ℝ} (hQ : Q ∈ Matrix.orthogonalGroup d ℝ)
    (h : IsUnit (1 + Q).det) : ∃! S : Matrix d d ℝ, Sᵀ = -S ∧ (1 - S) * (1 + S)⁻¹ = Q := by
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' d ℝ).1 hQ
  -- `S = (1 - Q) (1 + Q)⁻¹`, by the two equations that define it
  obtain ⟨S, hSd⟩ : ∃ S : Matrix d d ℝ, S = (1 - Q) * (1 + Q)⁻¹ := ⟨_, rfl⟩
  have hSA : S * (1 + Q) = 1 - Q := by
    rw [hSd, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]
  have hcomm : (1 + Q) * (1 - Q) = (1 - Q) * (1 + Q) := by noncomm_ring
  have hAS : (1 + Q) * S = 1 - Q := by
    rw [hSd, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h,
      Matrix.mul_one]
  have hAt : IsUnit (1 + Q)ᵀ.det := by rw [Matrix.det_transpose]; exact h
  have hcancel : ∀ M : Matrix d d ℝ, M * (1 + Q) = 0 → M = 0 := fun M hM => by
    rw [← Matrix.mul_one M, ← Matrix.mul_nonsing_inv _ h, ← Matrix.mul_assoc, hM, Matrix.zero_mul]
  have hcancel' : ∀ M : Matrix d d ℝ, (1 + Q)ᵀ * M = 0 → M = 0 := fun M hM => by
    rw [← Matrix.one_mul M, ← Matrix.nonsing_inv_mul _ hAt, Matrix.mul_assoc, hM, Matrix.mul_zero]
  -- `S` is antisymmetric: `(1 + Q)ᵀ (Sᵀ + S) (1 + Q) = (1 - Q)ᵀ (1 + Q) + (1 + Q)ᵀ (1 - Q) = 0`
  have hanti : Sᵀ = -S := by
    refine eq_neg_of_add_eq_zero_left (hcancel' _ (hcancel _ ?_))
    have e1 : (1 + Q)ᵀ * Sᵀ = 1 - Qᵀ := by
      rw [← Matrix.transpose_mul, hSA, Matrix.transpose_sub, Matrix.transpose_one]
    rw [Matrix.mul_add (1 + Q)ᵀ Sᵀ S, e1, Matrix.add_mul, Matrix.mul_assoc _ S, hSA,
      Matrix.transpose_add, Matrix.transpose_one]
    have e2 : (1 - Qᵀ) * (1 + Q) + (1 + Qᵀ) * (1 - Q) = (2 : ℝ) • (1 - Qᵀ * Q) := by
      rw [two_smul]; noncomm_ring
    rw [e2, hQQ, sub_self, smul_zero]
  refine ⟨S, ⟨hanti, ?_⟩, ?_⟩
  · -- `1 - S = Q (1 + S)` is `(1 + Q) S = 1 - Q`
    have hu := isUnit_one_add_exl hanti
    have e : 1 - S = Q * (1 + S) := by
      rw [Matrix.add_mul, Matrix.one_mul] at hAS
      rw [Matrix.mul_add, Matrix.mul_one, sub_eq_iff_eq_add, add_assoc, add_comm (Q * S), hAS]
      abel
    rw [e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  · -- the same equation determines `S`
    rintro S' ⟨hS', hQ'⟩
    have hu := isUnit_one_add_exl hS'
    have e : 1 - S' = Q * (1 + S') := by
      rw [← hQ', Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    have e' : (1 + Q) * S' = 1 - Q := by
      rw [Matrix.mul_add, Matrix.mul_one, sub_eq_iff_eq_add] at e
      rw [Matrix.add_mul, Matrix.one_mul, eq_sub_iff_add_eq, e]
      abel
    calc S' = (1 + Q)⁻¹ * ((1 + Q) * S') := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
      _ = (1 + Q)⁻¹ * ((1 + Q) * S) := by rw [e', hAS]
      _ = S := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.one_mul]

end Skips
