import LinearHybrid.General.Analytic
import LinearHybrid.General.FreeNumbers
import LinearHybrid.General.Isolated
import LinearHybrid.Layers.Core

/-!
# The numbers of the output gates

Paper, Appendix B.3 and the step "The output gates" in the proof of Lemma 7. The function `a` of an
output gate is a sigmoid or a SiLU, with an argument `z / μ` that grows like `λ = 1/μ`. With the
number `ς = σ(z / μ)` its value and its derivative are, up to a factor `a.unit μ`, functions of `μ`,
`z` and `ς` that are analytic also at `μ = 0`, `a.level z ς` and `a.slope μ z ς`.

* `Act.unit_mul_fn`, `Act.unit_mul_deriv`: these formulas.
* `Act.eq_zero_of_forall`, `Act.norm_eq_zero_of_forall`: what an identity for all numbers `ς` says
  about its coefficients, without and with a normalization after the gate.
* `rates_of_gates`: the arguments of the gates are rates of Lemma 6, if for some input they are
  positive and linearly independent over the rational numbers.
* `exists_nhd_of_gates`: a small set of hidden states on which they are positive and finitely many
  analytic functions do not vanish.
* `eventually_finrank_le_of_gates`: Lemma 6 (b) for the numbers of the output gates.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### The function of an output gate and its number -/

namespace Act

/-- The factor that makes the formulas below analytic at `μ = 0`. -/
def unit : Act → ℝ → ℝ
  | .sigmoid, _ => 1
  | .silu, μ => μ

/-- The value of an output gate, as a function of `z` and of its number `ς`. -/
def level : Act → ℝ → ℝ → ℝ
  | .sigmoid, _, s => s
  | .silu, z, s => z * s

/-- The derivative of an output gate, as a function of `μ`, `z` and of its number `ς`. -/
def slope : Act → ℝ → ℝ → ℝ → ℝ
  | .sigmoid, _, _, s => s * (1 - s)
  | .silu, μ, z, s => μ * s + z * (s * (1 - s))

theorem unit_one (a : Act) : a.unit 1 = 1 := by cases a <;> rfl

theorem unit_pos (a : Act) {μ : ℝ} (hμ : 0 < μ) : 0 < a.unit μ := by
  cases a
  · exact one_pos
  · exact hμ

/-- The value of an output gate with the argument `z / μ`. -/
theorem unit_mul_fn (a : Act) {μ : ℝ} (hμ : μ ≠ 0) (z : ℝ) :
    a.unit μ * a.fn (μ⁻¹ * z) = a.level z (Real.sigmoid (μ⁻¹ * z)) := by
  cases a with
  | sigmoid => exact one_mul _
  | silu =>
    show μ * Skips.silu (μ⁻¹ * z) = z * Real.sigmoid (μ⁻¹ * z)
    rw [silu_eq, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]

/-- The function of an output gate has the derivative `a.slope 1 z ς` with `ς = σ(z)`. -/
theorem hasDerivAt (a : Act) (z : ℝ) : HasDerivAt a.fn (a.slope 1 z (Real.sigmoid z)) z := by
  cases a with
  | sigmoid => exact Real.hasDerivAt_sigmoid z
  | silu =>
    show HasDerivAt Skips.silu (1 * Real.sigmoid z + z * (Real.sigmoid z * (1 - Real.sigmoid z))) z
    rw [one_mul]
    exact hasDerivAt_silu z

/-- The derivative of an output gate at the argument `z / μ`. -/
theorem unit_mul_slope (a : Act) {μ : ℝ} (hμ : μ ≠ 0) (z s : ℝ) :
    a.unit μ * a.slope 1 (μ⁻¹ * z) s = a.slope μ z s := by
  cases a with
  | sigmoid => exact one_mul _
  | silu =>
    show μ * (1 * s + μ⁻¹ * z * (s * (1 - s))) = μ * s + z * (s * (1 - s))
    field_simp

/-- The motion of an output gate and of the number `p` that it multiplies, at the argument `λ z`. -/
theorem scaled (a : Act) {lam : ℝ} (hlam : 0 < lam) (z x y : ℝ) :
    a.slope lam⁻¹ z (Real.sigmoid (lam * z)) * x + a.level z (Real.sigmoid (lam * z)) * y
      = a.unit lam⁻¹ * (a.slope 1 (lam * z) (Real.sigmoid (lam * z)) * x + a.fn (lam * z) * y) := by
  have hμ : lam⁻¹ ≠ 0 := inv_ne_zero hlam.ne'
  have h1 := a.unit_mul_slope hμ z (Real.sigmoid (lam * z))
  have h2 := a.unit_mul_fn hμ z
  rw [inv_inv] at h1 h2
  rw [← h1, ← h2]
  ring

theorem level_zero (a : Act) (z : ℝ) : a.level z 0 = 0 := by
  cases a
  · rfl
  · exact mul_zero z

theorem slope_zero (a : Act) (μ z : ℝ) : a.slope μ z 0 = 0 := by
  cases a
  · exact zero_mul _
  · show μ * 0 + z * (0 * (1 - 0)) = 0
    ring

/-- At the number `ς = 1` the value of an output gate with `z ≠ 0` is not zero. -/
theorem level_ne_zero (a : Act) {z s : ℝ} (hz : z ≠ 0) (hs : s ≠ 0) : a.level z s ≠ 0 := by
  cases a
  · exact hs
  · exact mul_ne_zero hz hs

/-- **An identity for all numbers `ς` of one output gate:** the coefficients of the motion of the
gate and of its value vanish. -/
theorem eq_zero_of_forall (a : Act) {z x y : ℝ} (hz : z ≠ 0)
    (h : ∀ s, a.slope 1 z s * x + a.level z s * y = 0) : x = 0 ∧ y = 0 := by
  have h1 := h 1
  have h2 := h 2
  cases a with
  | sigmoid =>
    simp only [slope, level] at h1 h2
    constructor <;> linarith
  | silu =>
    simp only [slope, level] at h1 h2
    have h3 : z * x = 0 := by linarith
    have h4 : x = 0 := (mul_eq_zero.1 h3).resolve_left hz
    rw [h4] at h1
    have h5 : z * y = 0 := by linarith
    exact ⟨h4, (mul_eq_zero.1 h5).resolve_left hz⟩

/-- **The same with a normalization after the gate:** `x` and `y` are the coefficients of the
motions of the gate and of the output `o`, and `w` is the motion of what the normalized output is
multiplied by. -/
theorem norm_eq_zero_of_forall (a : Act) {z o ε m x y w : ℝ} (hz : z ≠ 0) (ho : o ≠ 0) (hε : 0 < ε)
    (hm : 0 < m) (h : ∀ s, ε * (a.slope 1 z s * x + a.level z s * y)
      + a.level z s * o * ((a.level z s * o) ^ 2 / m + ε) * w = 0) : x = 0 ∧ y = 0 ∧ w = 0 := by
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  cases a with
  | sigmoid =>
    simp only [slope, level] at h1 h2 h3 h4
    have e1 : ε * x = 0 := by linear_combination (-1 / 2) * h1 + (-1 / 2) * h2
    obtain rfl : x = 0 := (mul_eq_zero.1 e1).resolve_left hε.ne'
    have e2 : o ^ 3 / m * w = 0 := by linear_combination (1 / 6) * h3 - (1 / 3) * h1
    obtain rfl : w = 0 :=
      (mul_eq_zero.1 e2).resolve_left (div_ne_zero (pow_ne_zero 3 ho) hm.ne')
    have e3 : ε * y = 0 := by linear_combination h1
    exact ⟨rfl, (mul_eq_zero.1 e3).resolve_left hε.ne', rfl⟩
  | silu =>
    simp only [slope, level] at h1 h2 h3 h4
    have e2 : (z * o) ^ 3 / m * w = 0 := by
      linear_combination (1 / 12) * (h3 - h4) - (1 / 6) * (h1 - h2)
    obtain rfl : w = 0 := (mul_eq_zero.1 e2).resolve_left
      (div_ne_zero (pow_ne_zero 3 (mul_ne_zero hz ho)) hm.ne')
    have e3 : ε * (z * x) = 0 := by linear_combination (-1 / 2) * h1 + (-1 / 2) * h2
    obtain rfl : x = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left hε.ne')).resolve_left hz
    have e4 : ε * (z * y) = 0 := by linear_combination h1
    exact ⟨rfl, (mul_eq_zero.1 ((mul_eq_zero.1 e4).resolve_left hε.ne')).resolve_left hz, rfl⟩

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}

theorem analyticAt_unit (a : Act) {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => a.unit (f x)) x₀ := by
  cases a
  · exact analyticAt_const
  · exact hf

theorem analyticAt_level (a : Act) {f g : P → ℝ} (hf : AnalyticAt ℝ f x₀)
    (hg : AnalyticAt ℝ g x₀) : AnalyticAt ℝ (fun x => a.level (f x) (g x)) x₀ := by
  cases a
  · exact hg
  · exact hf.fun_mul hg

theorem analyticAt_slope (a : Act) {e f g : P → ℝ} (he : AnalyticAt ℝ e x₀)
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    AnalyticAt ℝ (fun x => a.slope (e x) (f x) (g x)) x₀ := by
  cases a
  · exact hg.fun_mul (analyticAt_const.fun_sub hg)
  · exact (he.fun_mul hg).fun_add (hf.fun_mul (hg.fun_mul (analyticAt_const.fun_sub hg)))

end Analytic

end Act

/-! ### The arguments of the output gates as rates -/

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

omit [Fintype J] in
/-- The argument of an output gate is analytic in the hidden state. -/
theorem analyticOnNhd_gateArg {χ : Normalization} (hχ : χ.Pos) (c : Matrix d J ℝ) (t : T) (j : J) :
    AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => (χ.map h * c) t j) Set.univ := fun h _ =>
  analyticAt_mul_apply
    (fun l => analyticAt_entry (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)) t l)
    fun _ => analyticAt_const

/-- **The arguments of the output gates are rates of Lemma 6** on every open set of hidden states on
which they are positive, if at some input `y` they are linearly independent over the rational
numbers. -/
theorem rates_of_gates {χ : Normalization} (hχ : χ.Pos) {c : Matrix d J ℝ} {y : d → ℝ}
    (hy : LinearIndependent ℚ (y ᵥ* c)) {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳)
    (hne : 𝒳.Nonempty) (hpos : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * c) t j) :
    Rates 𝒳 fun (i : T × J) h => (χ.map h * c) i.1 i.2 := by
  classical
  refine ⟨fun i => (analyticOnNhd_gateArg hχ c i.1 i.2).mono (Set.subset_univ _),
    fun i h hh => hpos h hh i.1 i.2, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hk
  -- the combination is constant for all hidden states, and for all inputs
  have h1 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => ∑ i : T × J, (k i : ℝ) * (v * c) i.1 i.2 - C)
      Set.univ := fun v _ => (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul
        (analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id i.1 l)
          fun _ => analyticAt_const)).fun_sub analyticAt_const
  have h2 : ∀ h : Matrix T d ℝ, ∑ i : T × J, (k i : ℝ) * (χ.map h * c) i.1 i.2 - C = 0 := by
    intro h
    obtain ⟨h₀, hh₀⟩ := hne
    refine (h1.comp (Normalization.analyticOnNhd_map hχ)
      (Set.mapsTo_univ _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ h₀) (Filter.eventually_of_mem (h𝒳.mem_nhds hh₀) fun h hh => ?_)
          (Set.mem_univ h)
    exact sub_eq_zero.2 (hC h hh)
  have h3 := eq_zero_of_comp_map hχ h1 h2
  have h0 : C = 0 := by
    have h4 := h3 0
    simp only [Matrix.zero_mul, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub,
      neg_eq_zero] at h4
    exact h4
  -- an input with one row `y`
  funext ⟨t, j⟩
  have h4 := h3 (Matrix.of fun s => if s = t then y else 0)
  rw [h0, sub_zero, Fintype.sum_prod_type, Finset.sum_eq_single t] at h4
  · have h5 : ∀ l, ((Matrix.of fun s => if s = t then y else 0) * c) t l = (y ᵥ* c) l := by
      intro l
      simp only [Matrix.mul_apply, Matrix.of_apply, ite_true]
      rfl
    simp only [h5] at h4
    have h6 := Fintype.linearIndependent_iff.1 hy (fun l => (k (t, l) : ℚ)) (by
      rw [← h4]
      exact Finset.sum_congr rfl fun l _ => by rw [Rat.smul_def, Rat.cast_intCast]) j
    exact_mod_cast h6
  · intro s _ hs
    refine Finset.sum_eq_zero fun l _ => ?_
    have h5 : ((Matrix.of fun s => if s = t then y else 0) * c) s l = 0 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, ite_eq_right hs, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero]
    exact mul_eq_zero_of_right _ h5
  · exact fun h => absurd (Finset.mem_univ t) h

/-- **A small set of hidden states** on which the arguments of all output gates are positive and
finitely many analytic functions of the input, none of them zero everywhere, do not vanish. -/
theorem exists_nhd_of_gates {χ : Normalization} (hχ : χ.Pos) {c : Matrix d J ℝ} {y : d → ℝ}
    (hy : ∀ j, 0 < (y ᵥ* c) j) {ι : Type*} [Finite ι] {f : ι → Matrix T d ℝ → ℝ}
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) Set.univ) (hne : ∀ i, ∃ v, f i v ≠ 0) :
    ∃ 𝒳 : Set (Matrix T d ℝ), IsOpen 𝒳 ∧ IsPreconnected 𝒳 ∧ 𝒳.Nonempty ∧
      (∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * c) t j) ∧ ∀ h ∈ 𝒳, ∀ i, f i (χ.map h) ≠ 0 := by
  -- the arguments are positive near the state whose rows are all `y`
  let O : Set (Matrix T d ℝ) := {h | ∀ t j, 0 < (χ.map h * c) t j}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuousOn_univ.1 (analyticOnNhd_gateArg hχ c t j).continuousOn)
  obtain ⟨a, ha, hay⟩ := exists_map_const (T := T) hχ y
  have hyO : (Matrix.of fun _ : T => y) ∈ O := by
    intro t j
    have h1 : ((Matrix.of fun t => a t • y) * c) t j = a t * (y ᵥ* c) j := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct,
        Finset.mul_sum, mul_assoc]
    rw [hay, h1]
    exact mul_pos (ha t) (hy j)
  -- the functions do not vanish at generic states
  obtain ⟨G, hG, ⟨x, hx⟩, hGf⟩ := Generically.all fun i => show
    Generically fun h : Matrix T d ℝ => f i (χ.map h) ≠ 0 from ⟨fun h => f i (χ.map h),
      (hf i).comp (Normalization.analyticOnNhd_map hχ) (Set.mapsTo_univ _ _), by
        by_contra hall
        push Not at hall
        obtain ⟨v, hv⟩ := hne i
        exact hv (eq_zero_of_comp_map hχ (hf i) hall v), fun h hh => hh⟩
  obtain ⟨h₁, hh₁, hGh₁⟩ : ∃ h ∈ O, G h ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) (Filter.eventually_of_mem (hO.mem_nhds hyO) hall) (Set.mem_univ x))
  -- a ball around such a state
  have h2 : O ∩ {h | G h ≠ 0} ∈ 𝓝 h₁ := (hO.inter
    (isOpen_ne_fun (continuousOn_univ.1 hG.continuousOn) continuous_const)).mem_nhds ⟨hh₁, hGh₁⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h2
  exact ⟨Metric.ball h₁ r, Metric.isOpen_ball, (convex_ball h₁ r).isPreconnected,
    ⟨h₁, Metric.mem_ball_self hr⟩, fun h hh => (hball hh).1, fun h hh => hGf h (hball hh).2⟩

/-- The numbers of the output gates as functions of `e^{-λ ρ}`. -/
theorem localChart_gates {ι : Type*} [Fintype ι] :
    LocalChart fun (ζ : ι → ℝ) i => (1 + ζ i)⁻¹ := by
  have h1 : ∀ i, AnalyticAt ℝ (fun ζ : ι → ℝ => ζ i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _
  refine ⟨analyticAt_pi_iff.2 fun i => (analyticAt_const.fun_add (h1 i)).fun_inv (by simp),
    fun y i => (y i)⁻¹ - 1, analyticAt_pi_iff.2 fun i => ?_, ?_, ?_⟩
  · refine AnalyticAt.fun_sub (AnalyticAt.fun_inv ?_ (by simp)) analyticAt_const
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _
  · refine Eventually.of_forall fun ζ => funext fun i => ?_
    show ((1 + ζ i)⁻¹)⁻¹ - 1 = ζ i
    rw [inv_inv, add_sub_cancel_left]
  · refine Eventually.of_forall fun y => funext fun i => ?_
    show (1 + ((y i)⁻¹ - 1))⁻¹ = y i
    rw [add_sub_cancel, inv_inv]

/-- **Lemma 6 (b) for the output gates:** when the weights of the output gates grow by a factor `λ`,
the common kernel of linear maps that depend analytically on `μ = 1/λ`, on the hidden state and on
the numbers of the gates has for large `λ` at most the dimension that it has with free numbers. -/
theorem eventually_finrank_le_of_gates {χ : Normalization} (hχ : χ.Pos) {c : Matrix d J ℝ}
    {y : d → ℝ} (hy : LinearIndependent ℚ (y ᵥ* c)) {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳)
    (h𝒳c : IsPreconnected 𝒳) (hne : 𝒳.Nonempty)
    (hpos : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * c) t j) {𝒱 : Set (T × J → ℝ)} (h𝒱 : IsPreconnected 𝒱)
    (h1 : (fun _ => 1) ∈ 𝒱) {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒯 : ℝ × Matrix T d ℝ × (T × J → ℝ) → V →ₗ[ℝ] E}
    (h𝒯 : ∀ x, AnalyticOnNhd ℝ (fun p => 𝒯 p x) (Set.univ ×ˢ 𝒳 ×ˢ 𝒱)) :
    ∀ᶠ lam : ℝ in atTop, Module.finrank ℝ (⨅ h : 𝒳, LinearMap.ker (𝒯 (lam⁻¹, h, fun i =>
        Real.sigmoid (lam * (χ.map (h : Matrix T d ℝ) * c) i.1 i.2))) : Submodule ℝ V)
      ≤ Module.finrank ℝ (⨅ p : (𝒳 ×ˢ 𝒱 : Set (Matrix T d ℝ × (T × J → ℝ))),
          LinearMap.ker (𝒯 (1, p)) : Submodule ℝ V) := by
  have h2 := finrank_iInf_ker_le_of_freeNumbers h𝒳 h𝒳c (rates_of_gates hχ hy h𝒳 hne hpos)
    (localChart_gates (ι := T × J)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1) h𝒱
    (by simpa using h1) h𝒯
  exact h2

end LinearHybrid
