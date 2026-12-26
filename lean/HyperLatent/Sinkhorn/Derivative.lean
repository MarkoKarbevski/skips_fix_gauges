import HyperLatent.Sinkhorn.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The derivative of the map to doubly stochastic matrices

Paper, Section 4.2 and Appendix D: adding a matrix of `𝒦 = {μ 𝟏^⊤ + 𝟏 μ'^⊤}` to the logits does not
change `𝒮(Ω)`, nothing else does, `dim 𝒦 = 2n - 1`, `𝒮` is analytic, and `𝒦` is the kernel of its
derivative at every `Ω`. "As doubly stochastic matrices remain doubly stochastic, `Ȧ_ℓ 𝟏 = 0` and
`𝟏^⊤ Ȧ_ℓ = 0`."

* `centerLogits n`: the map `X ↦ Π X Π` with `Π = I - 𝟏 𝟏^⊤ / n`, whose kernel is `𝒦`.
* `centerLogits_fderiv_sinkhorn`: with the entrywise quotient, `Π (D𝒮(Ω)[X] / 𝒮(Ω)) Π = Π X Π`.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

/-! ### The projection along `𝒦` -/

/-- **The map `X ↦ Π X Π` with `Π = I - 𝟏 𝟏^⊤ / n`:** it subtracts from every entry the means of its
row and of its column, and adds the mean of all entries. -/
noncomputable def centerLogits (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun X := Matrix.of fun i j =>
    X i j - (∑ k, X i k) / n - (∑ k, X k j) / n + (∑ k, ∑ l, X k l) / (n * n)
  map_add' X Y := by
    ext i j
    simp only [Matrix.add_apply, of_apply, Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- The entries of `Π X Π`. -/
theorem centerLogits_apply (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    centerLogits n X i j
      = X i j - (∑ k, X i k) / n - (∑ k, X k j) / n + (∑ k, ∑ l, X k l) / (n * n) := rfl

/-- An index of `Fin n` shows that `n ≠ 0`, also as a real number. -/
private theorem cast_ne_zero_sink (i : Fin n) : (n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 i.pos.ne'

/-- The rows of `Π X Π` add up to zero. -/
theorem sum_row_centerLogits (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, centerLogits n X i j = 0 := by
  have hn := cast_ne_zero_sink i
  simp only [centerLogits_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun j k => X k j)]
  field_simp
  ring

/-- The columns of `Π X Π` add up to zero. -/
theorem sum_col_centerLogits (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i, centerLogits n X i j = 0 := by
  have hn := cast_ne_zero_sink j
  simp only [centerLogits_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

/-- A matrix whose rows and columns add up to zero does not change: `Π X Π = X`. -/
theorem centerLogits_eq_self {X : Matrix (Fin n) (Fin n) ℝ} (hr : ∀ i, ∑ j, X i j = 0)
    (hc : ∀ j, ∑ i, X i j = 0) : centerLogits n X = X := by
  ext i j
  simp only [centerLogits_apply, hr, hc, Finset.sum_const_zero, zero_div, sub_zero, add_zero]

/-- `X ↦ Π X Π` is a projection. -/
theorem centerLogits_centerLogits (X : Matrix (Fin n) (Fin n) ℝ) :
    centerLogits n (centerLogits n X) = centerLogits n X :=
  centerLogits_eq_self (sum_row_centerLogits X) (sum_col_centerLogits X)

/-- **The kernel of `X ↦ Π X Π` is `𝒦`.** -/
theorem centerLogits_eq_zero_iff {X : Matrix (Fin n) (Fin n) ℝ} :
    centerLogits n X = 0 ↔ X ∈ trivialLogits n := by
  constructor
  · intro h
    refine ⟨fun i => (∑ k, X i k) / n - (∑ k, ∑ l, X k l) / (n * n), fun j => (∑ k, X k j) / n,
      fun i j => ?_⟩
    have h1 : centerLogits n X i j = 0 := by rw [h]; rfl
    rw [centerLogits_apply] at h1
    linarith
  · rintro ⟨μ, μ', h⟩
    ext i j
    have hn := cast_ne_zero_sink i
    simp only [centerLogits_apply, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Matrix.zero_apply]
    field_simp
    ring

/-- `Π X Π = Π Y Π` if and only if `X - Y` lies in `𝒦`. -/
theorem centerLogits_eq_iff {X Y : Matrix (Fin n) (Fin n) ℝ} :
    centerLogits n X = centerLogits n Y ↔ X - Y ∈ trivialLogits n := by
  rw [← centerLogits_eq_zero_iff, map_sub, sub_eq_zero]

/-- The derivative of `Π M(t) Π` is `Π M'(t) Π`, entry by entry. -/
theorem hasDerivAt_centerLogits {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {t₀ : ℝ} (h : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) (i j : Fin n) :
    HasDerivAt (fun t => centerLogits n (M t) i j) (centerLogits n M' i j) t₀ := by
  simp only [centerLogits_apply]
  exact (((h i j).fun_sub ((HasDerivAt.fun_sum fun k _ => h i k).div_const _)).fun_sub
    ((HasDerivAt.fun_sum fun k _ => h k j).div_const _)).fun_add
    ((HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => h k l).div_const _)

/-- The space `𝒦` has the dimension `2n - 1`. -/
theorem finrank_trivialLogits (n : ℕ) : Module.finrank ℝ (trivialLogits n) = 2 * n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Module.finrank_zero_of_subsingleton
  have : NeZero n := ⟨hpos.ne'⟩
  -- `𝒦` is the range of the map `(μ, μ') ↦ μ 𝟏^⊤ + 𝟏 μ'^⊤`
  let f : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun p => Matrix.of fun i j => p.1 i + p.2 j
      map_add' := fun p q => by
        ext i j
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply, of_apply]
        ring
      map_smul' := fun c p => by
        ext i j
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, of_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hrange : LinearMap.range f = trivialLogits n := by
    ext X
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, fun i j => rfl⟩
    · rintro ⟨μ, μ', h⟩
      exact ⟨(μ, μ'), by ext i j; exact (h i j).symm⟩
  -- the kernel of this map is spanned by `(𝟏, -𝟏)`
  have hker : LinearMap.ker f = Submodule.span ℝ {((1 : Fin n → ℝ), (-1 : Fin n → ℝ))} := by
    ext p
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h1 : ∀ i j, p.1 i + p.2 j = 0 := fun i j => congrFun (congrFun h i) j
      refine ⟨p.1 0, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
      · simp only [Prod.smul_fst, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith [h1 0 0, h1 i 0]
      · simp only [Prod.smul_snd, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul]
        linarith [h1 0 j]
    · rintro ⟨c, rfl⟩
      ext i j
      show (c • (1 : Fin n → ℝ)) i + (c • (-1 : Fin n → ℝ)) j = 0
      simp only [Pi.smul_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul]
      ring
  have hne : ((1 : Fin n → ℝ), (-1 : Fin n → ℝ)) ≠ 0 := fun h =>
    one_ne_zero (congrFun (congrArg Prod.fst h) 0)
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_span_singleton hne, Module.finrank_prod, Module.finrank_fin_fun] at h
  omega

/-- **Two matrices of logits have the same doubly stochastic matrix if and only if they differ by a
matrix of `𝒦`.** -/
theorem sinkhorn_eq_sinkhorn_iff (Ω Ω' : Matrix (Fin n) (Fin n) ℝ) :
    sinkhorn Ω = sinkhorn Ω' ↔ Ω' - Ω ∈ trivialLogits n := by
  constructor
  · -- both logarithms of the common matrix have the form `Ω_ij + μ_i + μ'_j`
    intro h
    obtain ⟨μ, μ', hμ⟩ := (isScaling_sinkhorn Ω).exists_log
    obtain ⟨ρ, ρ', hρ⟩ := (isScaling_sinkhorn Ω').exists_log
    refine ⟨μ - ρ, μ' - ρ', fun i j => ?_⟩
    have h1 := hμ i j
    rw [h, hρ i j] at h1
    simp only [Matrix.sub_apply, Pi.sub_apply]
    linarith
  · -- the matrix of `𝒦` changes only the rescaling
    rintro ⟨μ, μ', hμ⟩
    obtain ⟨r, c, hr, hc, hrc⟩ := (isScaling_sinkhorn Ω).exists_scale
    refine IsScaling.eq_sinkhorn ⟨(isScaling_sinkhorn Ω).mem, fun i => r i * Real.exp (-μ i),
      fun j => c j * Real.exp (-μ' j), fun i => mul_pos (hr i) (Real.exp_pos _),
      fun j => mul_pos (hc j) (Real.exp_pos _), fun i j => ?_⟩
    have h1 : Ω i j = -μ i + Ω' i j + -μ' j := by
      have h2 := hμ i j
      rw [Matrix.sub_apply] at h2
      linarith
    rw [hrc, h1, Real.exp_add, Real.exp_add]
    ring

/-! ### The map `𝒮` is analytic -/

/-- **The analytic inverse function theorem in the form used here:** where the derivative of an
analytic map `H : E → E` is injective, `H` has an analytic local right inverse. -/
private theorem exists_analyticAt_rightInverse_sink {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : E → E} {a : E} (hH : AnalyticAt ℝ H a)
    (hinj : ∀ X, fderiv ℝ H a X = 0 → X = 0) :
    ∃ G : E → E, AnalyticAt ℝ G (H a) ∧ ∀ᶠ y in 𝓝 (H a), H (G y) = y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- an injective linear map of `E` into itself is invertible
  let e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ H a).toLinearMap
    ((injective_iff_map_eq_zero _).2 hinj)).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = fderiv ℝ H a := by ext X; rfl
  have hc : ContDiffAt ℝ ⊤ H a := hH.contDiffAt
  have hd : HasFDerivAt H (e : E →L[ℝ] E) a := by
    rw [he]
    exact hH.differentiableAt.hasFDerivAt
  exact ⟨hc.localInverse hd (by decide), (hc.to_localInverse hd (by decide)).analyticAt,
    (hc.hasStrictFDerivAt hd (by decide)).eventually_right_inverse⟩

/-- The derivative along a line, for an entry of a differentiable map of matrices. -/
theorem hasDerivAt_line_apply {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hF : DifferentiableAt ℝ F Ω) (X : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : HasDerivAt (fun t : ℝ => F (Ω + t • X) i j) (fderiv ℝ F Ω X i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Ω + t • X) X 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add Ω
    rw [one_smul] at h2
    exact h2
  have h3 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 i) j

/-- The entrywise exponential is analytic. -/
private theorem analyticAt_exp_sink (Λ : Matrix (Fin n) (Fin n) ℝ) :
    AnalyticAt ℝ (fun Λ : Matrix (Fin n) (Fin n) ℝ => Λ.map Real.exp) Λ := by
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  have h1 : AnalyticAt ℝ (fun Λ : Fin n → Fin n → ℝ => Λ i j) Λ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i)).analyticAt Λ
  exact h1.rexp

/-- The linear map `X ↦ Π X Π` is analytic. -/
private theorem analyticAt_centerLogits_sink (Λ : Matrix (Fin n) (Fin n) ℝ) :
    AnalyticAt ℝ (centerLogits n) Λ :=
  (LinearMap.toContinuousLinearMap (centerLogits n)).analyticAt Λ

/-- The map whose local inverse gives `𝒮`: `H(Λ) = Π (Λ - e^Λ) Π + e^Λ`, with the entrywise
exponential. Its value at `Λ = log 𝒮(Ω)` is `Π Ω Π + 𝟏 𝟏^⊤ / n`. -/
private noncomputable def chartSink (Λ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  centerLogits n (Λ - Λ.map Real.exp) + Λ.map Real.exp

/-- The map `H` is analytic. -/
private theorem analyticAt_chartSink (Λ : Matrix (Fin n) (Fin n) ℝ) :
    AnalyticAt ℝ (chartSink (n := n)) Λ :=
  (AnalyticAt.comp (g := centerLogits n) (analyticAt_centerLogits_sink _)
    (analyticAt_id.fun_sub (analyticAt_exp_sink Λ))).fun_add (analyticAt_exp_sink Λ)

/-- The derivative of `H` is injective: if `Π (X - e^Λ ∘ X) Π + e^Λ ∘ X = 0`, then `X` lies in `𝒦`,
the rows and columns of `e^Λ ∘ X` add up to zero, and so `∑_ij e^{Λ_ij} X_ij² = 0`. -/
private theorem fderiv_chartSink_injective (Λ X : Matrix (Fin n) (Fin n) ℝ)
    (h : fderiv ℝ chartSink Λ X = 0) : X = 0 := by
  -- the derivative, entry by entry
  set Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.exp (Λ i j) * X i j with hY
  have hlin : ∀ i j, HasDerivAt (fun t : ℝ => (Λ + t • X) i j) (X i j) 0 := fun i j => by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (X i j)).const_add (Λ i j)
    rw [one_mul] at h1
    exact h1
  have hexp : ∀ i j, HasDerivAt (fun t : ℝ => (Λ + t • X).map Real.exp i j) (Y i j) 0 :=
    fun i j => by
      have h1 := (hlin i j).exp
      rw [zero_smul, add_zero] at h1
      exact h1
  have hD : centerLogits n (X - Y) + Y = 0 := by
    ext i j
    have h1 := hasDerivAt_line_apply (analyticAt_chartSink Λ).differentiableAt X i j
    have h2 : HasDerivAt (fun t : ℝ => chartSink (Λ + t • X) i j)
        ((centerLogits n (X - Y) + Y) i j) 0 :=
      (hasDerivAt_centerLogits (fun i j => (hlin i j).fun_sub (hexp i j)) i j).fun_add (hexp i j)
    rw [← h1.unique h2, h]
  -- apply `Π · Π`: `X` lies in `𝒦`
  have hX : X ∈ trivialLogits n := by
    have h1 := congrArg (centerLogits n) hD
    rw [map_add, centerLogits_centerLogits, map_sub, sub_add_cancel, map_zero] at h1
    exact centerLogits_eq_zero_iff.1 h1
  -- the rows and the columns of `Y` add up to zero
  have hYe : ∀ i j, Y i j = -centerLogits n (X - Y) i j := fun i j => by
    have h1 : (centerLogits n (X - Y) + Y) i j = 0 := by rw [hD]; rfl
    rw [Matrix.add_apply] at h1
    linarith
  have hYr : ∀ i, ∑ j, Y i j = 0 := fun i => by
    simp only [hYe, Finset.sum_neg_distrib, sum_row_centerLogits, neg_zero]
  have hYc : ∀ j, ∑ i, Y i j = 0 := fun j => by
    simp only [hYe, Finset.sum_neg_distrib, sum_col_centerLogits, neg_zero]
  -- so `∑ Y_ij X_ij = 0`, a sum of nonnegative terms
  obtain ⟨μ, μ', hμ⟩ := hX
  have hsum : ∑ i, ∑ j, Y i j * X i j = 0 := by
    simp only [hμ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hYr, zero_mul, zero_add]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hYc, zero_mul, Finset.sum_const_zero]
  have hnn : ∀ i j, 0 ≤ Y i j * X i j := fun i j => by
    rw [hY, of_apply, mul_assoc]
    exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j).1
    hsum i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1 h1 j (Finset.mem_univ j)
  rw [hY, of_apply, mul_assoc] at h2
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')

/-- `Π 𝒮(Ω) Π = 𝒮(Ω) - 𝟏 𝟏^⊤ / n`. -/
private theorem centerLogits_sinkhorn (Ω : Matrix (Fin n) (Fin n) ℝ) :
    centerLogits n (sinkhorn Ω) = sinkhorn Ω - Matrix.of fun _ _ => (n : ℝ)⁻¹ := by
  ext i j
  have hn := cast_ne_zero_sink i
  simp only [centerLogits_apply, sum_row_of_mem_doublyStochastic (isScaling_sinkhorn Ω).mem,
    sum_col_of_mem_doublyStochastic (isScaling_sinkhorn Ω).mem, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Matrix.sub_apply, of_apply]
  field_simp
  ring

/-- `Π (log 𝒮(Ω)) Π = Π Ω Π`, with the entrywise logarithm. -/
theorem centerLogits_log_sinkhorn (Ω : Matrix (Fin n) (Fin n) ℝ) :
    centerLogits n ((sinkhorn Ω).map Real.log) = centerLogits n Ω := by
  obtain ⟨μ, μ', h⟩ := (isScaling_sinkhorn Ω).exists_log
  refine centerLogits_eq_iff.2 ⟨μ, μ', fun i j => ?_⟩
  rw [Matrix.sub_apply, Matrix.map_apply, h, add_sub_cancel_left]

/-- The entries of `𝒮(Ω)` are positive. -/
theorem sinkhorn_pos (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : 0 < sinkhorn Ω i j :=
  (isScaling_sinkhorn Ω).pos i j

/-- `H(log 𝒮(Ω)) = Π Ω Π + 𝟏 𝟏^⊤ / n`. -/
private theorem chartSink_log (Ω : Matrix (Fin n) (Fin n) ℝ) :
    chartSink ((sinkhorn Ω).map Real.log) = centerLogits n Ω + Matrix.of fun _ _ => (n : ℝ)⁻¹ := by
  have h1 : ((sinkhorn Ω).map Real.log).map Real.exp = sinkhorn Ω := by
    ext i j
    exact Real.exp_log (sinkhorn_pos Ω i j)
  rw [chartSink, h1, map_sub, centerLogits_log_sinkhorn, centerLogits_sinkhorn]
  abel

/-- Conversely, `H(Λ) = Π Ω Π + 𝟏 𝟏^⊤ / n` implies `e^Λ = 𝒮(Ω)`. -/
private theorem exp_eq_sinkhorn_of_chartSink {Ω Λ : Matrix (Fin n) (Fin n) ℝ}
    (h : chartSink Λ = centerLogits n Ω + Matrix.of fun _ _ => (n : ℝ)⁻¹) :
    Λ.map Real.exp = sinkhorn Ω := by
  have hJ : centerLogits n (Matrix.of fun _ _ => (n : ℝ)⁻¹) = 0 :=
    centerLogits_eq_zero_iff.2 ⟨fun _ => (n : ℝ)⁻¹, 0, fun i j => by
      rw [of_apply, Pi.zero_apply, add_zero]⟩
  -- apply `Π · Π`: `Λ - Ω` lies in `𝒦`
  obtain ⟨μ, μ', hμ⟩ : Λ - Ω ∈ trivialLogits n := by
    have h1 := congrArg (centerLogits n) h
    rw [chartSink, map_add, centerLogits_centerLogits, map_sub, sub_add_cancel, map_add, hJ,
      add_zero, centerLogits_centerLogits] at h1
    exact centerLogits_eq_iff.1 h1
  -- the rows and the columns of `e^Λ` add up to one
  have he : ∀ i j, Real.exp (Λ i j)
      = centerLogits n Ω i j + (n : ℝ)⁻¹ - centerLogits n (Λ - Λ.map Real.exp) i j := fun i j => by
    have h1 := congrFun (congrFun h i) j
    simp only [chartSink, Matrix.add_apply, Matrix.map_apply, of_apply] at h1
    linarith
  refine IsScaling.eq_sinkhorn ⟨mem_doublyStochastic_iff_sum.2 ⟨fun i j => (Real.exp_pos _).le,
    fun i => ?_, fun j => ?_⟩, fun i => Real.exp (μ i), fun j => Real.exp (μ' j),
    fun i => Real.exp_pos _, fun j => Real.exp_pos _, fun i j => ?_⟩
  · simp only [Matrix.map_apply, he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_row_centerLogits, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      zero_add, sub_zero]
    exact mul_inv_cancel₀ (cast_ne_zero_sink i)
  · simp only [Matrix.map_apply, he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_col_centerLogits, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      zero_add, sub_zero]
    exact mul_inv_cancel₀ (cast_ne_zero_sink j)
  · have h1 := hμ i j
    rw [Matrix.sub_apply] at h1
    rw [Matrix.map_apply, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith

/-- **The map `𝒮` is analytic.** -/
theorem analyticOnNhd_sinkhorn :
    AnalyticOnNhd ℝ (sinkhorn : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) Set.univ := by
  intro Ω₀ _
  -- near `Ω₀`, `𝒮(Ω) = e^{G(Π Ω Π + 𝟏 𝟏^⊤ / n)}` with a local inverse `G` of `H`
  obtain ⟨G, hG, hGr⟩ := exists_analyticAt_rightInverse_sink
    (analyticAt_chartSink ((sinkhorn Ω₀).map Real.log)) (fderiv_chartSink_injective _)
  rw [chartSink_log] at hG hGr
  have hc : AnalyticAt ℝ (fun Ω : Matrix (Fin n) (Fin n) ℝ =>
      centerLogits n Ω + Matrix.of fun _ _ => (n : ℝ)⁻¹) Ω₀ :=
    (analyticAt_centerLogits_sink Ω₀).fun_add analyticAt_const
  have hGc := hG.comp_of_eq hc rfl
  have hE := (analyticAt_exp_sink _).comp_of_eq hGc rfl
  refine hE.congr ?_
  filter_upwards [hc.continuousAt.eventually hGr] with Ω hΩ
  exact exp_eq_sinkhorn_of_chartSink hΩ

/-! ### The derivative of `𝒮` -/

/-- The derivative of the entries of `𝒮` along a line. -/
theorem hasDerivAt_sinkhorn_line (Ω X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => sinkhorn (Ω + t • X) i j) (fderiv ℝ sinkhorn Ω X i j) 0 :=
  hasDerivAt_line_apply (analyticOnNhd_sinkhorn Ω (Set.mem_univ Ω)).differentiableAt X i j

/-- **The equation of the derivative:** `Π (D𝒮(Ω)[X] / 𝒮(Ω)) Π = Π X Π`, with the entrywise
quotient. It is the derivative of `Π (log 𝒮(Ω)) Π = Π Ω Π`. -/
theorem centerLogits_fderiv_sinkhorn (Ω X : Matrix (Fin n) (Fin n) ℝ) :
    centerLogits n (Matrix.of fun i j => fderiv ℝ sinkhorn Ω X i j / sinkhorn Ω i j)
      = centerLogits n X := by
  ext i j
  -- the derivative of the left side along the line `Ω + t X`
  have h1 : ∀ i j, HasDerivAt (fun t : ℝ => (sinkhorn (Ω + t • X)).map Real.log i j)
      ((Matrix.of fun i j => fderiv ℝ sinkhorn Ω X i j / sinkhorn Ω i j) i j) 0 := fun i j => by
    have h2 := (hasDerivAt_sinkhorn_line Ω X i j).log (sinkhorn_pos _ i j).ne'
    rw [zero_smul, add_zero] at h2
    exact h2
  have h3 := hasDerivAt_centerLogits h1 i j
  simp only [centerLogits_log_sinkhorn] at h3
  -- the derivative of the right side
  have h4 : ∀ i j, HasDerivAt (fun t : ℝ => (Ω + t • X) i j) (X i j) 0 := fun i j => by
    have h5 := ((hasDerivAt_id (0 : ℝ)).mul_const (X i j)).const_add (Ω i j)
    rw [one_mul] at h5
    exact h5
  exact h3.unique (hasDerivAt_centerLogits h4 i j)

/-- The rows of a derivative of `𝒮` add up to zero, as sums. -/
theorem sum_row_fderiv_sinkhorn (Ω X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, fderiv ℝ sinkhorn Ω X i j = 0 := by
  have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hasDerivAt_sinkhorn_line Ω X i j
  simp only [sum_row_of_mem_doublyStochastic (isScaling_sinkhorn _).mem] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- The columns of a derivative of `𝒮` add up to zero, as sums. -/
theorem sum_col_fderiv_sinkhorn (Ω X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i, fderiv ℝ sinkhorn Ω X i j = 0 := by
  have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hasDerivAt_sinkhorn_line Ω X i j
  simp only [sum_col_of_mem_doublyStochastic (isScaling_sinkhorn _).mem] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- **The kernel of the derivative of `𝒮` is `𝒦`,** at every matrix of logits. -/
theorem ker_fderiv_sinkhorn (Ω : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.ker (fderiv ℝ sinkhorn Ω).toLinearMap = trivialLogits n := by
  ext X
  rw [LinearMap.mem_ker]
  constructor
  · -- if the derivative vanishes, then `Π X Π = 0`
    intro h
    have h1 : ∀ i j, fderiv ℝ sinkhorn Ω X i j = 0 := fun i j => congrFun (congrFun h i) j
    rw [← centerLogits_eq_zero_iff, ← centerLogits_fderiv_sinkhorn Ω X]
    simp only [h1, zero_div]
    exact map_zero (centerLogits n)
  · -- along a matrix of `𝒦` the map `𝒮` is constant
    intro hX
    ext i j
    have h1 : ∀ t : ℝ, sinkhorn (Ω + t • X) = sinkhorn Ω := fun t =>
      ((sinkhorn_eq_sinkhorn_iff _ _).2 (by
        rw [add_sub_cancel_left]
        exact (trivialLogits n).smul_mem t hX)).symm
    have h2 := hasDerivAt_sinkhorn_line Ω X i j
    simp only [h1] at h2
    exact h2.unique (hasDerivAt_const _ _)

/-- The rows of a derivative of `𝒮` add up to zero. -/
theorem fderiv_sinkhorn_mulVec_one (Ω X : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ sinkhorn Ω X *ᵥ 1 = 0 := by
  ext i
  rw [mulVec, dotProduct_one]
  exact sum_row_fderiv_sinkhorn Ω X i

/-- The columns of a derivative of `𝒮` add up to zero. -/
theorem one_vecMul_fderiv_sinkhorn (Ω X : Matrix (Fin n) (Fin n) ℝ) :
    1 ᵥ* fderiv ℝ sinkhorn Ω X = 0 := by
  ext j
  rw [vecMul, one_dotProduct]
  exact sum_col_fderiv_sinkhorn Ω X j

end HyperLatent
