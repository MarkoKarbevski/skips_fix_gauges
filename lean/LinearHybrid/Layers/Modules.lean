import LinearHybrid.Layers.Core
import LinearHybrid.Layers.Forget
import SkipsLean.EqualRows.GenericUnits

/-!
# The output gates and forget gates of the models

The symmetries of the two forms of output gates of `LinearHybrid/Layers/Core.lean` and of the three
forms of forget gates of `LinearHybrid/Layers/Forget.lean`: none for a matrix `W_G` and for the
forget gates of Gated DeltaNet, the maps (iii) of Proposition 2 for products `W↓ W↑` of rank `r`, of
dimension `r²`, and for the forget gates of Kimi K3 also "for every head and `λ > 0` the map
`a ↦ λ a` that divides `b` and the columns of `W↑` of this head by `λ`" (Appendix A).
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d : Type} [Fintype d]

/-! ### Tools -/

section Tools

/-- Positive real numbers that are linearly independent over `ℚ`. -/
private theorem exists_pos_independent (A : Type) [Fintype A] :
    ∃ r : A → ℝ, (∀ a, 0 < r a) ∧ LinearIndependent ℚ r := by
  have hop : IsOpen {c : Unit → A → ℝ | ∀ j, 0 < c () j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_apply ()))
  obtain ⟨c, hc, hpos⟩ := (MeasureTheory.Measure.dense_of_ae
    (Skips.ae_linearIndependent_columns (d := Unit) (hid := A) (by simp))).exists_mem_open hop
    ⟨fun _ _ => 1, fun _ => one_pos⟩
  let l : (Unit → ℝ) →ₗ[ℚ] ℝ := LinearMap.proj ()
  exact ⟨fun j => c () j, hpos, LinearIndependent.map' hc l
    (LinearMap.ker_eq_bot.2 fun x y h => funext fun _ => h)⟩

/-- A linear function on a finite-dimensional space is analytic. -/
private theorem analyticAt_of_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (h1 : ∀ x y, f (x + y) = f x + f y)
    (h2 : ∀ (c : ℝ) x, f (c • x) = c * f x) (x : E) : AnalyticAt ℝ f x :=
  let l : E →ₗ[ℝ] ℝ := { toFun := f, map_add' := h1, map_smul' := h2 }
  l.toContinuousLinearMap.analyticAt x

/-- The derivative at zero of a polynomial of degree two. -/
private theorem hasDerivAt_quadratic (a b c : ℝ) :
    HasDerivAt (fun s : ℝ => a + s * b + s * s * c) b 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const c)
  exact h.congr_deriv (by simp)

/-! #### Products of rank `r` -/

variable {C J : Type} [Fintype C] {r : ℕ}

omit [Fintype d] in
/-- The product of two matrices that move along lines. -/
private theorem line_mul_line (W W' : Matrix d C ℝ) (U U' : Matrix C J ℝ) (s : ℝ) :
    (W + s • W') * (U + s • U') = W * U + s • (W' * U + W * U') + (s * s) • (W' * U') := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  abel

omit [Fintype d] in
/-- The motion of an entry of a product. -/
private theorem hasDerivAt_mul_line (W W' : Matrix d C ℝ) (U U' : Matrix C J ℝ) (i : d) (j : J) :
    HasDerivAt (fun s : ℝ => ((W + s • W') * (U + s • U')) i j) ((W' * U + W * U') i j) 0 := by
  simp only [line_mul_line]
  exact hasDerivAt_quadratic _ _ _

/-- The motion of an entry of a row times a product. -/
private theorem hasDerivAt_vecMul_line (x : d → ℝ) (W W' : Matrix d C ℝ) (U U' : Matrix C J ℝ)
    (j : J) : HasDerivAt (fun s : ℝ => ((x ᵥ* (W + s • W')) ᵥ* (U + s • U')) j)
      ((x ᵥ* (W' * U + W * U')) j) 0 := by
  have h : ∀ s : ℝ, (x ᵥ* (W + s • W')) ᵥ* (U + s • U') = x ᵥ* (W * U)
      + s • x ᵥ* (W' * U + W * U') + (s * s) • x ᵥ* (W' * U') := fun s => by
    rw [Matrix.vecMul_vecMul, line_mul_line, Matrix.vecMul_add, Matrix.vecMul_add,
      Matrix.vecMul_smul, Matrix.vecMul_smul]
  simp only [h]
  exact hasDerivAt_quadratic _ _ _

/-- The motion of a product `W U` along a direction, as a linear map. -/
private def mulDot (W : Matrix d C ℝ) (U : Matrix C J ℝ) :
    Matrix d C ℝ × Matrix C J ℝ →ₗ[ℝ] Matrix d J ℝ where
  toFun x := x.1 * U + W * x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      RingHom.id_apply]

omit [Fintype d] in
/-- A product whose columns are scaled. -/
private theorem mul_scale (W : Matrix d C ℝ) (U : Matrix C J ℝ) (c : J → ℝ) :
    W * (Matrix.of fun i j => c j * U i j) = Matrix.of fun i j => c j * (W * U) i j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- **The maps (iii) of Proposition 2:** the direction `(W B, -B U)`. -/
private def gaugeDir (W : Matrix d C ℝ) (U : Matrix C J ℝ) :
    Matrix C C ℝ →ₗ[ℝ] Matrix d C ℝ × Matrix C J ℝ where
  toFun B := (W * B, -(B * U))
  map_add' B B' := by rw [Matrix.mul_add, Matrix.add_mul, neg_add, Prod.mk_add_mk]
  map_smul' c B := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, RingHom.id_apply, Prod.smul_mk]

omit [Fintype d] in
/-- The product does not move along the maps (iii). -/
private theorem mulDot_gaugeDir (W : Matrix d C ℝ) (U : Matrix C J ℝ) (B : Matrix C C ℝ) :
    mulDot W U (gaugeDir W U B) = 0 := by
  show W * B * U + W * -(B * U) = 0
  rw [Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]

/-- **The maps (iii) of Proposition 2** are the only ones that fix a product of full rank. -/
private theorem finrank_ker_mulDot_le [Fintype J] {W : Matrix d (Fin r) ℝ}
    {U : Matrix (Fin r) J ℝ} {W₁ : Matrix (Fin r) d ℝ} {U₁ : Matrix J (Fin r) ℝ} (hW : W₁ * W = 1)
    (hU : U * U₁ = 1) : Module.finrank ℝ (LinearMap.ker (mulDot W U)) ≤ r ^ 2 := by
  let l : LinearMap.ker (mulDot W U) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    { toFun := fun x => W₁ * x.1.1
      map_add' := fun x y => Matrix.mul_add _ _ _
      map_smul' := fun c x => Matrix.mul_smul _ _ _ }
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => ?_
    have h1 : W₁ * x.1.1 = 0 := hx
    have h2 : x.1.1 * U + W * x.1.2 = 0 := x.2
    have h3 : x.1.2 = 0 := by
      have h4 := congrArg (W₁ * ·) h2
      simpa only [Matrix.mul_add, ← Matrix.mul_assoc, h1, hW, Matrix.zero_mul, Matrix.one_mul,
        zero_add, Matrix.mul_zero] using h4
    have h5 : x.1.1 = 0 := by
      have h4 := congrArg (· * U₁) h2
      simpa only [h3, Matrix.mul_zero, add_zero, Matrix.mul_assoc, hU, Matrix.mul_one,
        Matrix.zero_mul] using h4
    exact Subtype.ext (Prod.ext h5 h3)
  refine (LinearMap.finrank_le_finrank_of_injective hl).trans (le_of_eq ?_)
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, sq]

/-- At generic `W` with at most as many columns as rows, `W B = 0` only for `B = 0`. -/
private theorem generically_mul_injective (hr : r ≤ Fintype.card d) :
    Generically fun W : Matrix d (Fin r) ℝ =>
      ∀ B : Matrix (Fin r) (Fin r) ℝ, W * B = 0 → B = 0 := by
  classical
  obtain ⟨κ⟩ : Nonempty (Fin r ↪ d) := Function.Embedding.nonempty_of_card_le (by simpa using hr)
  refine ⟨fun W => (W.submatrix κ id).det, fun W _ => ?_, ?_, fun W hW B hB => ?_⟩
  · simp only [Matrix.det_apply', Matrix.submatrix_apply]
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul ?_
    exact Finset.analyticAt_fun_prod _ fun i _ =>
      analyticAt_of_linear _ (fun _ _ => rfl) (fun _ _ => rfl) _
  · refine ⟨Matrix.of fun i k => if i = κ k then 1 else 0, ?_⟩
    have h : (Matrix.of fun i k => if i = κ k then 1 else 0 : Matrix d (Fin r) ℝ).submatrix κ id
        = 1 := by
      ext i k
      simp [Matrix.one_apply, κ.injective.eq_iff]
    exact ne_of_eq_of_ne ((congrArg Matrix.det h).trans Matrix.det_one) one_ne_zero
  · have h1 : W.submatrix κ id * B = 0 := by
      ext i k
      exact congrFun (congrFun hB (κ i)) k
    have h2 : IsUnit (W.submatrix κ id).det := isUnit_iff_ne_zero.2 hW
    have h3 := congrArg ((W.submatrix κ id)⁻¹ * ·) h1
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ h2, Matrix.mul_zero] using h3

/-- **Special weights:** a product `W U` of full rank `r` for which some row `y` gives
`y W U = ρ`. -/
private theorem exists_product [Fintype J] (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card d)
    (hrJ : r ≤ Fintype.card J) {ρ : J → ℝ} (hρ : ∀ j, 0 < ρ j) :
    ∃ (W : Matrix d (Fin r) ℝ) (U : Matrix (Fin r) J ℝ) (W₁ : Matrix (Fin r) d ℝ)
      (U₁ : Matrix J (Fin r) ℝ) (y : d → ℝ), W₁ * W = 1 ∧ U * U₁ = 1 ∧ y ᵥ* (W * U) = ρ := by
  classical
  obtain ⟨κ⟩ : Nonempty (Fin r ↪ d) := Function.Embedding.nonempty_of_card_le (by simpa using hr)
  obtain ⟨ι⟩ : Nonempty (Fin r ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa using hrJ)
  let i₀ : Fin r := ⟨0, hr1⟩
  -- the columns `ι i` of `U` are unit vectors, and the other ones are multiples of the first one
  let U : Matrix (Fin r) J ℝ := Matrix.of fun i j =>
    if j ∈ Set.range ι then (if j = ι i then 1 else 0) else if i = i₀ then ρ j / ρ (ι i₀) else 0
  let W : Matrix d (Fin r) ℝ := Matrix.of fun i k => if i = κ k then 1 else 0
  have hW : Wᵀ * W = 1 := by
    ext i k
    simp [W, Matrix.mul_apply, Matrix.one_apply, Function.swap, κ.injective.eq_iff, eq_comm]
  refine ⟨W, U, Wᵀ, Matrix.of fun j i => if j = ι i then 1 else 0, (fun i => ρ (ι i)) ᵥ* Wᵀ, hW,
    ?_, ?_⟩
  · ext i k
    simp [U, Matrix.mul_apply, Matrix.one_apply, ι.injective.eq_iff, eq_comm]
  · rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    funext j
    by_cases hj : j ∈ Set.range ι
    · obtain ⟨k, rfl⟩ := hj
      simp [U, Matrix.vecMul, dotProduct, ι.injective.eq_iff]
    · have h1 := (hρ (ι i₀)).ne'
      simp only [Matrix.vecMul, dotProduct, U, Matrix.of_apply, ite_eq_right hj, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp

/-! #### The function softplus -/

/-- The derivative of softplus is the sigmoid. -/
private theorem hasDerivAt_softplus_sigmoid (z : ℝ) :
    HasDerivAt softplus (Real.sigmoid z) z := by
  have h1 : 0 < 1 + Real.exp z := by positivity
  refine (((Real.hasDerivAt_exp z).const_add 1).log h1.ne').congr_deriv ?_
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- Softplus of an analytic function is analytic. -/
private theorem analyticAt_softplus_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℝ} {x₀ : P} (hf : AnalyticAt ℝ f x₀) : AnalyticAt ℝ (fun x => softplus (f x)) x₀ :=
  (analyticAt_log (by positivity : 0 < 1 + Real.exp (f x₀))).comp (f := fun x => 1 + Real.exp (f x))
    (analyticAt_const.fun_add hf.rexp')

/-- The motion of a number along a line. -/
private theorem hasDerivAt_line_apply (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
  have h := hasDerivAt_quadratic a b 0
  simpa only [mul_zero, add_zero] using h

/-- The motion of `exp(-(a softplus z))`. -/
private theorem hasDerivAt_gate {a z : ℝ → ℝ} {a₀ z₀ a' z' : ℝ} (ha : HasDerivAt a a' 0)
    (hz : HasDerivAt z z' 0) (ha₀ : a 0 = a₀) (hz₀ : z 0 = z₀) :
    HasDerivAt (fun s => Real.exp (-(a s * softplus (z s))))
      (Real.exp (-(a₀ * softplus z₀)) * -(a' * softplus z₀ + a₀ * (Real.sigmoid z₀ * z'))) 0 := by
  subst ha₀ hz₀
  exact (ha.fun_mul ((hasDerivAt_softplus_sigmoid _).comp (0 : ℝ) hz)).fun_neg.exp

/-- The motion of `exp(-(5 σ(a z)))` is a nonzero multiple of the motion of `a z`. -/
private theorem hasDerivAt_boundedGate {a z : ℝ → ℝ} {a₀ z₀ a' z' : ℝ} (ha : HasDerivAt a a' 0)
    (hz : HasDerivAt z z' 0) (ha₀ : a 0 = a₀) (hz₀ : z 0 = z₀) : ∃ c : ℝ, c ≠ 0 ∧
      HasDerivAt (fun s => Real.exp (-(5 * Real.sigmoid (a s * z s))))
        (c * (a' * z₀ + a₀ * z')) 0 := by
  subst ha₀ hz₀
  have h := (((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) (ha.fun_mul hz)).const_mul 5).fun_neg.exp
  refine ⟨Real.exp (-(5 * Real.sigmoid (a 0 * z 0))) * -(5 * (Real.sigmoid (a 0 * z 0)
    * (1 - Real.sigmoid (a 0 * z 0)))), ?_, h.congr_deriv ?_⟩
  · exact mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.2 (mul_ne_zero (by norm_num)
      (mul_ne_zero (Real.sigmoid_pos _).ne' (sub_pos.2 (Real.sigmoid_lt_one _)).ne')))
  · simp only [Function.comp_apply]
    ring

/-- The function `softplus / σ` is not affine: its values at `-log 2`, `0` and `log 2` show it. -/
private theorem softplus_not_affine {p m β : ℝ}
    (h : ∀ t : ℝ, p * softplus t + Real.sigmoid t * (t * m + β) = 0) : p = 0 := by
  have e1 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have h0 := h 0
  have h1 := h (Real.log 2)
  have h2 := h (-Real.log 2)
  simp only [softplus, Real.sigmoid_def, neg_neg, neg_zero, Real.exp_zero, Real.exp_neg, e1]
    at h0 h1 h2
  rw [show (1 + 2⁻¹ : ℝ) = 3 / 2 by norm_num, Real.log_div three_ne_zero two_ne_zero] at h2
  rw [show (1 + 2 : ℝ) = 3 by norm_num] at h1
  rw [show (1 + 1 : ℝ) = 2 by norm_num] at h0
  have h3 : p * (9 * Real.log 3 - 14 * Real.log 2) = 0 := by linarith
  refine (mul_eq_zero.1 h3).resolve_right fun h4 => ?_
  -- `3 ^ 9 ≠ 2 ^ 14`
  have h5 : Real.log ((2 : ℝ) ^ 14) < Real.log ((3 : ℝ) ^ 9) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h5
  push_cast at h5
  linarith

/-- An affine function of a row that vanishes has no coefficients. -/
private theorem affine_eq_zero {c : d → ℝ} {β : ℝ} (h : ∀ x : d → ℝ, x ⬝ᵥ c + β = 0) :
    c = 0 ∧ β = 0 := by
  have h0 : β = 0 := by simpa using h 0
  exact ⟨dotProduct_eq_zero _ fun x => by simpa [h0, dotProduct_comm] using h x, h0⟩

/-- **The motion of one channel:** if `p softplus(x c) + σ(x c) (x c' + β)` vanishes for all rows
`x`, and `c ≠ 0`, then `p`, `c'` and `β` vanish. -/
private theorem channel_eq_zero {c c' : d → ℝ} {p β : ℝ} {y : d → ℝ} (hy : y ⬝ᵥ c ≠ 0)
    (h : ∀ x : d → ℝ, p * softplus (x ⬝ᵥ c) + Real.sigmoid (x ⬝ᵥ c) * (x ⬝ᵥ c' + β) = 0) :
    p = 0 ∧ c' = 0 ∧ β = 0 := by
  have hp : p = 0 := by
    refine softplus_not_affine (m := (y ⬝ᵥ c)⁻¹ * (y ⬝ᵥ c')) (β := β) fun t => ?_
    have h1 := h ((t * (y ⬝ᵥ c)⁻¹) • y)
    simpa only [smul_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one] using h1
  refine ⟨hp, affine_eq_zero fun x => ?_⟩
  have h1 := h x
  rw [hp, zero_mul, zero_add] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Real.sigmoid_pos _).ne'

end Tools

section Gates

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A matrix `W_G` has no symmetries. -/
theorem Gate.full_symmetric : (Gate.full J).Symmetric d 0 := by
  exact ⟨analyticOnNhd_const, Generically.of_forall fun _ => Nat.zero_le _⟩

omit [DecidableEq J] in
/-- The motion of the columns of a gate, if they are products of matrices that move along lines. -/
private theorem Gate.fderiv_col {G : Gate J} {φ η : G.Wt d} {M : Matrix d J ℝ}
    (h : DifferentiableAt ℝ G.col φ)
    (hM : ∀ i j, HasDerivAt (fun s : ℝ => G.col (φ + s • η) i j) (M i j) 0) :
    fderiv ℝ G.col φ η = M := by
  have h2 : HasDerivAt (fun s : ℝ => φ + s • η) η 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add φ
    rwa [one_smul] at h3
  have h3 := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero])
  ext i j
  exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 i) j).unique (hM i j)

omit [Fintype d] [DecidableEq J] in
/-- A map into the matrices with analytic entries is differentiable. -/
private theorem differentiableAt_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix d J ℝ} {x : E} (h : ∀ i j, AnalyticAt ℝ (fun x => f x i j) x) :
    DifferentiableAt ℝ f x :=
  differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (h i j).differentiableAt

theorem Gate.full_rigid (hd : 1 ≤ Fintype.card d) : (Gate.full J).Rigid d 0 := by
  classical
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 hd
  obtain ⟨ρ, hρ, hli⟩ := exists_pos_independent J
  let W : Matrix d J ℝ := Matrix.of fun i j => if i = i₀ then ρ j else 0
  have hcol : ∀ φ : (Gate.full J).Wt d, (Gate.full J).col φ = φ.1 := fun φ =>
    Matrix.mul_one (n := J) φ.1
  have hy : (Pi.single i₀ 1 : d → ℝ) ᵥ* (Gate.full J).col (W, (0 : Fin 0 → ℝ)) = ρ := by
    rw [hcol, Matrix.single_one_vecMul]
    funext j
    exact ite_eq_left rfl
  refine ⟨(W, (0 : Fin 0 → ℝ)), le_of_eq ?_, Pi.single i₀ 1, fun j => ?_, ?_⟩
  · have h1 : (Gate.full J).still (W, (0 : Fin 0 → ℝ))
        = (⊥ : Submodule ℝ ((Gate.full J).Wt d)) := by
      refine (Submodule.eq_bot_iff _).2 fun η hη => ?_
      have h2 : fderiv ℝ (Gate.full J).col (W, (0 : Fin 0 → ℝ)) η = η.1 := by
        refine Gate.fderiv_col ?_ fun i j => ?_
        · refine differentiableAt_of_entries fun i j => ?_
          simp only [hcol]
          exact analyticAt_of_linear _ (fun _ _ => rfl) (fun _ _ => rfl) _
        · simp only [hcol]
          have h3 := hasDerivAt_quadratic (W i j) (η.1 i j) 0
          simp only [mul_zero, add_zero] at h3
          exact h3
      exact Prod.ext (h2.symm.trans hη) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
    rw [h1]
    exact finrank_bot ℝ _
  · rw [hy]
    exact hρ j
  · rw [hy]
    exact hli

omit [DecidableEq J] in
/-- The directions along which the columns `W↓ W↑` do not move. -/
private theorem Gate.mem_still_lowRank {r : ℕ} (φ η : (Gate.lowRank r J).Wt d) :
    η ∈ (Gate.lowRank r J).still φ ↔ mulDot (C := Fin r) φ.1 φ.2 η = 0 := by
  have h : fderiv ℝ (Gate.lowRank r J).col φ η = mulDot (C := Fin r) φ.1 φ.2 η := by
    refine Gate.fderiv_col ?_ fun i j => ?_
    · refine differentiableAt_of_entries fun i j => ?_
      show AnalyticAt ℝ (fun φ : Matrix d (Fin r) ℝ × Matrix (Fin r) J ℝ => (φ.1 * φ.2) i j) φ
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ =>
        (analyticAt_of_linear _ (fun _ _ => rfl) (fun _ _ => rfl) _).fun_mul
          (analyticAt_of_linear _ (fun _ _ => rfl) (fun _ _ => rfl) _)
    · exact hasDerivAt_mul_line (C := Fin r) φ.1 η.1 φ.2 η.2 i j
  rw [← h]
  rfl

set_option linter.unusedSectionVars false in
/-- A product `W↓ W↑` has the maps (iii) of Proposition 2, if `r ≤ d`. -/
theorem Gate.lowRank_symmetric {r : ℕ} (hr : r ≤ Fintype.card d) :
    (Gate.lowRank r J).Symmetric d (r ^ 2) := by
  refine ⟨analyticOnNhd_id, ?_⟩
  refine ((generically_mul_injective hr).comp_linearMap (ContinuousLinearMap.fst ℝ
    (Matrix d (Fin r) ℝ) (Matrix (Fin r) J ℝ)) Prod.fst_surjective).mono fun φ hφ => ?_
  let l : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Gate.lowRank r J).still φ :=
    (gaugeDir (J := J) φ.1 φ.2).codRestrict _ fun B =>
      (Gate.mem_still_lowRank φ _).2 (mulDot_gaugeDir _ _ B)
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun B hB => hφ B ?_
    exact congrArg Prod.fst (congrArg Subtype.val hB)
  refine (le_of_eq ?_).trans (LinearMap.finrank_le_finrank_of_injective hl)
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, sq]

set_option linter.unusedSectionVars false in
theorem Gate.lowRank_rigid {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card d)
    (hrJ : r ≤ Fintype.card J) : (Gate.lowRank r J).Rigid d (r ^ 2) := by
  obtain ⟨ρ, hρ, hli⟩ := exists_pos_independent J
  obtain ⟨W, U, W₁, U₁, y, hW, hU, hy⟩ := exists_product hr1 hr hrJ hρ
  refine ⟨(W, U), ?_, y, fun j => ?_, ?_⟩
  · have h1 : (Gate.lowRank r J).still (W, U) = LinearMap.ker (mulDot W U) :=
      Submodule.ext fun η => Gate.mem_still_lowRank (W, U) η
    rw [h1]
    exact finrank_ker_mulDot_le hW hU
  · exact (hρ j).trans_eq (congrFun hy j).symm
  · exact hy.symm ▸ hli

end Gates

section ForgetGates

variable {H K : Type} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

omit [DecidableEq H] [DecidableEq K] in
/-- The forget gates of Gated DeltaNet are analytic. -/
private theorem Forget.perHead_analytic : (Forget.perHead H K).Analytic := by
  refine fun x _ => analyticAt_pi_iff.2 fun h => analyticAt_pi_iff.2 fun _ => ?_
  have hl := fun (f : (H → ℝ) × (H → ℝ) × (H → ℝ) → ℝ)
    (h1 : ∀ x y, f (x + y) = f x + f y) (h2 : ∀ (c : ℝ) x, f (c • x) = c * f x) =>
      analyticAt_of_linear f h1 h2 x
  exact ((hl (fun x => x.2.1 h) (fun _ _ => rfl) (fun _ _ => rfl)).fun_mul
    (analyticAt_softplus_comp ((hl (fun x => x.1 h) (fun _ _ => rfl) (fun _ _ => rfl)).fun_add
      (hl (fun x => x.2.2 h) (fun _ _ => rfl) (fun _ _ => rfl))))).fun_neg.rexp'

omit [DecidableEq H] [DecidableEq K] in
/-- The directions along which the forget gates of Gated DeltaNet do not move. -/
private theorem Forget.eq_zero_of_mem_perHead [Nonempty K] {φ η : Matrix d H ℝ × (H → ℝ) × (H → ℝ)}
    (hη : η ∈ (Forget.perHead H K).still φ) (x : d → ℝ) (h : H) :
    η.2.1 h * softplus (x ⬝ᵥ (fun i => φ.1 i h) + φ.2.2 h)
      + φ.2.1 h * (Real.sigmoid (x ⬝ᵥ (fun i => φ.1 i h) + φ.2.2 h)
        * (x ⬝ᵥ (fun i => η.1 i h) + η.2.2 h)) = 0 := by
  obtain ⟨l₀⟩ := ‹Nonempty K›
  have h1 := Forget.perHead_analytic.hasDerivAt_line φ η x h l₀
  rw [hη x] at h1
  have hz : HasDerivAt (fun s : ℝ => (x ᵥ* (φ.1 + s • η.1)) h + (φ.2.2 h + s * η.2.2 h))
      (x ⬝ᵥ (fun i => η.1 i h) + η.2.2 h) 0 := by
    simp only [Matrix.vecMul_add, Matrix.vecMul_smul]
    exact (hasDerivAt_line_apply _ _).add (hasDerivAt_line_apply _ _)
  have h2 := hasDerivAt_gate (a₀ := φ.2.1 h) (z₀ := x ⬝ᵥ (fun i => φ.1 i h) + φ.2.2 h)
    (hasDerivAt_line_apply (φ.2.1 h) (η.2.1 h)) hz (by rw [zero_mul, add_zero])
    (by rw [zero_smul, zero_mul, add_zero, add_zero]; rfl)
  exact neg_eq_zero.1 ((mul_eq_zero.1 (h2.unique h1)).resolve_left (Real.exp_pos _).ne')

set_option linter.unusedSectionVars false in
/-- The forget gates of Gated DeltaNet have no symmetries. -/
theorem Forget.perHead_symmetric : (Forget.perHead H K).Symmetric d 0 := by
  exact ⟨Forget.perHead_analytic, Generically.of_forall fun _ => Nat.zero_le _⟩

set_option linter.unusedSectionVars false in
theorem Forget.perHead_rigid [Nonempty K] (hd : 1 ≤ Fintype.card d) :
    (Forget.perHead H K).Rigid d 0 := by
  classical
  refine ⟨Forget.perHead_analytic, ?_⟩
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 hd
  let φ : Matrix d H ℝ × (H → ℝ) × (H → ℝ) := (Matrix.of fun _ _ => 1, (fun _ => 1, 0))
  refine ⟨φ, le_of_eq ?_⟩
  have h1 : (Forget.perHead H K).still φ = (⊥ : Submodule ℝ ((Forget.perHead H K).Wt d)) := by
    refine (Submodule.eq_bot_iff _).2 fun (η : Matrix d H ℝ × (H → ℝ) × (H → ℝ)) hη => ?_
    have h2 : ∀ h : H, η.2.1 h = 0 ∧ (fun i => η.1 i h) = 0 ∧ η.2.2 h = 0 := fun h => by
      refine channel_eq_zero (c := fun i => φ.1 i h) (y := Pi.single i₀ 1) ?_ fun x => ?_
      · rw [single_one_dotProduct]
        exact one_ne_zero
      · have h3 := Forget.eq_zero_of_mem_perHead hη x h
        rwa [show φ.2.2 h = 0 from rfl, show φ.2.1 h = 1 from rfl, add_zero, one_mul] at h3
    exact Prod.ext (Matrix.ext fun i h => congrFun (h2 h).2.1 i)
      (Prod.ext (funext fun h => (h2 h).1) (funext fun h => (h2 h).2.2))
  rw [h1]
  exact finrank_bot ℝ _

section Products

variable {r : ℕ}

/-- The parameters `(a, b, W↑)` of the forget gates of Kimi Delta Attention and of Kimi K3. -/
private abbrev Par (r : ℕ) (H K : Type) : Type :=
  (H → ℝ) × (H × K → ℝ) × Matrix (Fin r) (H × K) ℝ

omit [DecidableEq H] [DecidableEq K] in
/-- The coordinates of these parameters and of `z` are analytic. -/
private theorem analyticAt_coord (f : (Fin r → ℝ) × Par r H K → ℝ)
    (h1 : ∀ x y, f (x + y) = f x + f y) (h2 : ∀ (c : ℝ) x, f (c • x) = c * f x)
    (x : (Fin r → ℝ) × Par r H K) : AnalyticAt ℝ f x := analyticAt_of_linear f h1 h2 x

omit [DecidableEq H] [DecidableEq K] in
/-- The arguments `(z W↑)_j + b_j` are analytic. -/
private theorem analyticAt_arg (j : H × K) (x : (Fin r → ℝ) × Par r H K) :
    AnalyticAt ℝ (fun x : (Fin r → ℝ) × Par r H K => (x.1 ᵥ* x.2.2.2) j + x.2.2.1 j) x := by
  simp only [Matrix.vecMul, dotProduct]
  exact (Finset.analyticAt_fun_sum _ fun k _ =>
    (analyticAt_coord (fun x => x.1 k) (fun _ _ => rfl) (fun _ _ => rfl) x).fun_mul
      (analyticAt_coord (fun x => x.2.2.2 k j) (fun _ _ => rfl) (fun _ _ => rfl) x)).fun_add
        (analyticAt_coord (fun x => x.2.2.1 j) (fun _ _ => rfl) (fun _ _ => rfl) x)

omit [DecidableEq H] [DecidableEq K] in
/-- The forget gates of Kimi Delta Attention are analytic. -/
private theorem Forget.perChannel_analytic : (Forget.perChannel r H K).Analytic :=
  fun x _ => analyticAt_pi_iff.2 fun h => analyticAt_pi_iff.2 fun l =>
    ((analyticAt_coord (fun x => x.2.1 h) (fun _ _ => rfl) (fun _ _ => rfl) x).fun_mul
      (analyticAt_softplus_comp (analyticAt_arg (h, l) x))).fun_neg.rexp'

omit [DecidableEq H] [DecidableEq K] in
/-- The forget gates of Kimi K3 are analytic. -/
private theorem Forget.bounded_analytic : (Forget.bounded r H K).Analytic :=
  fun x _ => analyticAt_pi_iff.2 fun h => analyticAt_pi_iff.2 fun l =>
    (analyticAt_const.fun_mul
      ((analyticAt_coord (fun x => x.2.1 h) (fun _ _ => rfl) (fun _ _ => rfl) x).fun_mul
        (analyticAt_arg (h, l) x)).sigmoid').fun_neg.rexp'

/-- The argument `x W↓ W↑ + b` of the channel `j` at the weights `φ`. -/
private def arg (φ : Matrix d (Fin r) ℝ × Par r H K) (x : d → ℝ) (j : H × K) : ℝ :=
  (x ᵥ* (φ.1 * φ.2.2.2)) j + φ.2.2.1 j

/-- The motion of the argument along the direction `η`. -/
private def argDot (φ η : Matrix d (Fin r) ℝ × Par r H K) (x : d → ℝ) (j : H × K) : ℝ :=
  (x ᵥ* mulDot φ.1 φ.2.2.2 (η.1, η.2.2.2)) j + η.2.2.1 j

omit [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] in
/-- `argDot` is the motion of the argument. -/
private theorem hasDerivAt_arg (φ η : Matrix d (Fin r) ℝ × Par r H K) (x : d → ℝ) (j : H × K) :
    HasDerivAt (fun s : ℝ => ((x ᵥ* (φ.1 + s • η.1)) ᵥ* (φ.2.2.2 + s • η.2.2.2)) j
      + (φ.2.2.1 j + s * η.2.2.1 j)) (argDot φ η x j) 0 :=
  (hasDerivAt_vecMul_line x φ.1 η.1 φ.2.2.2 η.2.2.2 j).add (hasDerivAt_line_apply _ _)

omit [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] in
/-- The value of the moving argument at zero. -/
private theorem arg_zero (φ η : Matrix d (Fin r) ℝ × Par r H K) (x : d → ℝ) (j : H × K) :
    ((x ᵥ* (φ.1 + (0 : ℝ) • η.1)) ᵥ* (φ.2.2.2 + (0 : ℝ) • η.2.2.2)) j
      + (φ.2.2.1 j + 0 * η.2.2.1 j) = arg φ x j := by
  rw [zero_smul, zero_smul, add_zero, add_zero, zero_mul, add_zero, Matrix.vecMul_vecMul, arg]

omit [DecidableEq H] [DecidableEq K] in
/-- **The directions along which the forget gates of Kimi Delta Attention do not move.** -/
private theorem Forget.mem_still_perChannel (φ η : Matrix d (Fin r) ℝ × Par r H K) :
    η ∈ (Forget.perChannel r H K).still φ ↔ ∀ x h l,
      η.2.1 h * softplus (arg φ x (h, l))
        + φ.2.1 h * (Real.sigmoid (arg φ x (h, l)) * argDot φ η x (h, l)) = 0 := by
  have h1 : ∀ x h l, (Forget.perChannel r H K).dot φ x η h l
      = Real.exp (-(φ.2.1 h * softplus (arg φ x (h, l)))) * -(η.2.1 h * softplus (arg φ x (h, l))
        + φ.2.1 h * (Real.sigmoid (arg φ x (h, l)) * argDot φ η x (h, l))) := fun x h l => by
    have h2 := hasDerivAt_gate (hasDerivAt_line_apply (φ.2.1 h) (η.2.1 h))
      (hasDerivAt_arg φ η x (h, l)) (by rw [zero_mul, add_zero]) (arg_zero φ η x (h, l))
    exact (Forget.perChannel_analytic.hasDerivAt_line φ η x h l).unique h2
  constructor
  · intro h x i l
    have h2 := (h1 x i l).symm.trans (congrFun (congrFun (h x) i) l)
    exact neg_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')
  · intro h x
    refine funext fun i => funext fun l => (h1 x i l).trans ?_
    rw [h x i l, neg_zero, mul_zero]
    rfl

omit [DecidableEq H] [DecidableEq K] in
/-- **The directions along which the forget gates of Kimi K3 do not move.** -/
private theorem Forget.mem_still_bounded (φ η : Matrix d (Fin r) ℝ × Par r H K) :
    η ∈ (Forget.bounded r H K).still φ ↔ ∀ x h l,
      η.2.1 h * arg φ x (h, l) + φ.2.1 h * argDot φ η x (h, l) = 0 := by
  -- the derivative of `exp(-5 σ)` is a negative number at every point
  have h1 : ∀ x h l, ∃ c : ℝ, c ≠ 0 ∧ (Forget.bounded r H K).dot φ x η h l
      = c * (η.2.1 h * arg φ x (h, l) + φ.2.1 h * argDot φ η x (h, l)) := fun x h l => by
    obtain ⟨c, hc, h2⟩ := hasDerivAt_boundedGate (hasDerivAt_line_apply (φ.2.1 h) (η.2.1 h))
      (hasDerivAt_arg φ η x (h, l)) (by rw [zero_mul, add_zero]) (arg_zero φ η x (h, l))
    exact ⟨c, hc, (Forget.bounded_analytic.hasDerivAt_line φ η x h l).unique h2⟩
  constructor
  · intro h x i l
    obtain ⟨c, hc, h2⟩ := h1 x i l
    have h3 := h2.symm.trans (congrFun (congrFun (h x) i) l)
    exact (mul_eq_zero.1 h3).resolve_left hc
  · intro h x
    refine funext fun i => funext fun l => ?_
    obtain ⟨c, hc, h2⟩ := h1 x i l
    rw [h2, h x i l, mul_zero]
    rfl

/-- **The symmetries** of the parameters: the maps (iii), and the rescaling of the parameters of
every head `h` by the rate `c h`. -/
private def symDir (φ : Matrix d (Fin r) ℝ × Par r H K) :
    Matrix (Fin r) (Fin r) ℝ × (H → ℝ) →ₗ[ℝ] Matrix d (Fin r) ℝ × Par r H K where
  toFun x := (φ.1 * x.1, (fun h => x.2 h * φ.2.1 h, fun j => -(x.2 j.1 * φ.2.2.1 j),
    -(x.1 * φ.2.2.2) - Matrix.of fun i j => x.2 j.1 * φ.2.2.2 i j))
  map_add' x y := by
    refine Prod.ext (Matrix.mul_add _ _ _) (Prod.ext (funext fun h => add_mul _ _ _) (Prod.ext
      (funext fun j => ?_) (Matrix.ext fun i j => ?_)))
    · show -((x.2 j.1 + y.2 j.1) * φ.2.2.1 j) = -(x.2 j.1 * φ.2.2.1 j) + -(y.2 j.1 * φ.2.2.1 j)
      ring
    · show -(((x.1 + y.1) * φ.2.2.2) i j) - (x.2 j.1 + y.2 j.1) * φ.2.2.2 i j
        = (-((x.1 * φ.2.2.2) i j) - x.2 j.1 * φ.2.2.2 i j)
          + (-((y.1 * φ.2.2.2) i j) - y.2 j.1 * φ.2.2.2 i j)
      rw [Matrix.add_mul, Matrix.add_apply]
      ring
  map_smul' c x := by
    refine Prod.ext (Matrix.mul_smul _ _ _) (Prod.ext (funext fun h => mul_assoc _ _ _) (Prod.ext
      (funext fun j => ?_) (Matrix.ext fun i j => ?_)))
    · show -(c * x.2 j.1 * φ.2.2.1 j) = c * -(x.2 j.1 * φ.2.2.1 j)
      ring
    · show -(((c • x.1) * φ.2.2.2) i j) - c * x.2 j.1 * φ.2.2.2 i j
        = c * (-((x.1 * φ.2.2.2) i j) - x.2 j.1 * φ.2.2.2 i j)
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      ring

omit [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] in
/-- Along the symmetries the argument moves by a multiple of itself. -/
private theorem argDot_symDir (φ : Matrix d (Fin r) ℝ × Par r H K)
    (y : Matrix (Fin r) (Fin r) ℝ × (H → ℝ)) (x : d → ℝ) (j : H × K) :
    argDot φ (symDir φ y) x j = -(y.2 j.1 * arg φ x j) := by
  have h1 : ∀ i, mulDot φ.1 φ.2.2.2 ((symDir φ y).1, (symDir φ y).2.2.2) i j
      = -(y.2 j.1 * (φ.1 * φ.2.2.2) i j) := fun i => by
    show (φ.1 * y.1 * φ.2.2.2 + φ.1 * (-(y.1 * φ.2.2.2)
      - Matrix.of fun i j => y.2 j.1 * φ.2.2.2 i j)) i j = _
    rw [Matrix.mul_sub, Matrix.mul_neg, mul_scale φ.1 φ.2.2.2 fun j => y.2 j.1, ← Matrix.mul_assoc,
      ← add_sub_assoc, add_neg_cancel, zero_sub]
    rfl
  show ∑ i, x i * mulDot φ.1 φ.2.2.2 ((symDir φ y).1, (symDir φ y).2.2.2) i j
    + -(y.2 j.1 * φ.2.2.1 j) = -(y.2 j.1 * (∑ i, x i * (φ.1 * φ.2.2.2) i j + φ.2.2.1 j))
  simp only [h1, mul_add, neg_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  ring

end Products

set_option linter.unusedSectionVars false in
/-- The forget gates of Kimi Delta Attention have the maps (iii) of Proposition 2. -/
theorem Forget.perChannel_symmetric {r : ℕ} (hr : r ≤ Fintype.card d) :
    (Forget.perChannel r H K).Symmetric d (r ^ 2) := by
  refine ⟨Forget.perChannel_analytic, ?_⟩
  refine ((generically_mul_injective hr).comp_linearMap (ContinuousLinearMap.fst ℝ
    (Matrix d (Fin r) ℝ) (Par r H K)) Prod.fst_surjective).mono fun φ hφ => ?_
  let l : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Forget.perChannel r H K).still φ :=
    ((symDir φ).comp (LinearMap.inl ℝ _ (H → ℝ))).codRestrict _ fun B =>
      (Forget.mem_still_perChannel φ _).2 fun x h l => by
        have h1 := argDot_symDir φ (B, 0) x (h, l)
        have h2 : argDot φ (symDir φ (B, 0)) x (h, l) = 0 :=
          h1.trans (neg_eq_zero.2 (zero_mul _))
        show 0 * φ.2.1 h * _ + φ.2.1 h * (_ * argDot φ (symDir φ (B, 0)) x (h, l)) = 0
        rw [h2]
        ring
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun B hB => hφ B ?_
    exact congrArg Prod.fst (congrArg Subtype.val hB)
  refine (le_of_eq ?_).trans (LinearMap.finrank_le_finrank_of_injective hl)
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, sq]

set_option linter.unusedSectionVars false in
theorem Forget.perChannel_rigid [Nonempty K] {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card d)
    (hrJ : r ≤ Fintype.card H * Fintype.card K) : (Forget.perChannel r H K).Rigid d (r ^ 2) := by
  refine ⟨Forget.perChannel_analytic, ?_⟩
  obtain ⟨l₀⟩ := ‹Nonempty K›
  obtain ⟨W, U, W₁, U₁, y, hW, hU, hy⟩ := exists_product (J := H × K) hr1 hr
    (by rwa [Fintype.card_prod]) (ρ := fun _ => 1) fun _ => one_pos
  let φ : Matrix d (Fin r) ℝ × Par r H K := (W, (fun _ => 1, 0, U))
  refine ⟨φ, ?_⟩
  -- nothing but the matrices moves, and their product does not
  have h1 : ∀ η : Matrix d (Fin r) ℝ × Par r H K, η ∈ (Forget.perChannel r H K).still φ →
      ∀ j : H × K, η.2.1 j.1 = 0 ∧ (fun i => mulDot W U (η.1, η.2.2.2) i j) = 0 ∧
        η.2.2.1 j = 0 := fun η hη j => by
    refine channel_eq_zero (c := fun i => (W * U) i j) (y := y) ?_ fun x => ?_
    · exact ne_of_eq_of_ne (congrFun hy j) one_ne_zero
    · have h2 := (Forget.mem_still_perChannel φ η).1 hη x j.1 j.2
      have h3 : arg φ x (j.1, j.2) = x ⬝ᵥ fun i => (W * U) i j := add_zero _
      rw [h3] at h2
      exact (congrArg _ (one_mul _).symm).trans h2
  let l : (Forget.perChannel r H K).still φ →ₗ[ℝ] LinearMap.ker (mulDot W U) :=
    { toFun := fun η => ⟨(η.1.1, η.1.2.2.2),
        Matrix.ext fun i j => congrFun (h1 η.1 η.2 j).2.1 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun η hη => ?_
    have h2 : (η.1.1, η.1.2.2.2) = (0 : Matrix d (Fin r) ℝ × Matrix (Fin r) (H × K) ℝ) :=
      congrArg Subtype.val hη
    exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h2).1 (Prod.ext
      (funext fun h => (h1 η.1 η.2 (h, l₀)).1) (Prod.ext (funext fun j => (h1 η.1 η.2 j).2.2)
        (Prod.ext_iff.1 h2).2)))
  exact (LinearMap.finrank_le_finrank_of_injective hl).trans (finrank_ker_mulDot_le hW hU)

set_option linter.unusedSectionVars false in
/-- The forget gates of Kimi K3 have the maps (iii), and one rescaling for every head. -/
theorem Forget.bounded_symmetric {r : ℕ} (hr : r ≤ Fintype.card d) :
    (Forget.bounded r H K).Symmetric d (r ^ 2 + Fintype.card H) := by
  refine ⟨Forget.bounded_analytic, ?_⟩
  -- at generic weights `W↓` is injective and no number `a` is zero
  have h1 : Generically fun φ : (Forget.bounded r H K).Wt d => ∀ h : H, φ.2.1 h ≠ 0 :=
    Generically.all fun h => ⟨fun φ : Matrix d (Fin r) ℝ × Par r H K => φ.2.1 h,
      fun x _ => analyticAt_of_linear _ (fun _ _ => rfl) (fun _ _ => rfl) x,
      ⟨((0 : Matrix d (Fin r) ℝ), ((fun _ => 1, 0, 0) : Par r H K)), one_ne_zero⟩, fun _ h => h⟩
  refine (((generically_mul_injective hr).comp_linearMap (ContinuousLinearMap.fst ℝ
    (Matrix d (Fin r) ℝ) (Par r H K)) Prod.fst_surjective).and h1).mono fun φ hφ => ?_
  let l : Matrix (Fin r) (Fin r) ℝ × (H → ℝ) →ₗ[ℝ] (Forget.bounded r H K).still φ :=
    (symDir φ).codRestrict _ fun y => (Forget.mem_still_bounded φ _).2 fun x h l => by
      rw [argDot_symDir φ y x (h, l)]
      show y.2 h * φ.2.1 h * _ + φ.2.1 h * -(y.2 h * _) = 0
      ring
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun y hy => ?_
    have h2 : symDir φ y = 0 := congrArg Subtype.val hy
    refine Prod.ext (hφ.1 y.1 (congrArg Prod.fst h2)) (funext fun h => ?_)
    have h3 : y.2 h * φ.2.1 h = 0 := congrFun (congrArg (fun x => x.2.1) h2) h
    exact (mul_eq_zero.1 h3).resolve_right (hφ.2 h)
  refine (le_of_eq ?_).trans (LinearMap.finrank_le_finrank_of_injective hl)
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one,
    sq, Module.finrank_fintype_fun_eq_card]

set_option linter.unusedSectionVars false in
theorem Forget.bounded_rigid [Nonempty K] {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card d)
    (hrJ : r ≤ Fintype.card H * Fintype.card K) :
    (Forget.bounded r H K).Rigid d (r ^ 2 + Fintype.card H) := by
  refine ⟨Forget.bounded_analytic, ?_⟩
  obtain ⟨W, U, W₁, U₁, y, hW, hU, hy⟩ := exists_product (J := H × K) hr1 hr
    (by rwa [Fintype.card_prod]) (ρ := fun _ => 1) fun _ => one_pos
  let φ : Matrix d (Fin r) ℝ × Par r H K := (W, (fun _ => 1, 0, U))
  refine ⟨φ, ?_⟩
  -- the motions of the other parameters are determined by those of the numbers `a`
  have h1 : ∀ η : Matrix d (Fin r) ℝ × Par r H K, η ∈ (Forget.bounded r H K).still φ →
      ∀ j : H × K, (fun i => η.2.1 j.1 * (W * U) i j + mulDot W U (η.1, η.2.2.2) i j) = 0 ∧
        η.2.2.1 j = 0 := fun η hη j => by
    refine affine_eq_zero fun x => ?_
    have h2 := (Forget.mem_still_bounded φ η).1 hη x j.1 j.2
    have h3 : arg φ x (j.1, j.2) = x ⬝ᵥ fun i => (W * U) i j := add_zero _
    have h4 : argDot φ η x (j.1, j.2)
        = x ⬝ᵥ (fun i => mulDot W U (η.1, η.2.2.2) i j) + η.2.2.1 j := rfl
    have h5 : φ.2.1 j.1 = 1 := rfl
    rw [h3, h4, h5, one_mul, ← add_assoc] at h2
    refine (congrArg (· + _) ?_).trans h2
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- so the maps (iii) remain if the columns of `W↑` are corrected by the motion of `a`
  have h2 : ∀ η : Matrix d (Fin r) ℝ × Par r H K, η ∈ (Forget.bounded r H K).still φ →
      mulDot W U (η.1, η.2.2.2 + Matrix.of fun i j => η.2.1 j.1 * U i j) = 0 := fun η hη => by
    ext i j
    show (η.1 * U + W * (η.2.2.2 + Matrix.of fun i j => η.2.1 j.1 * U i j)) i j = 0
    rw [Matrix.mul_add, mul_scale W U fun j => η.2.1 j.1, ← add_assoc, Matrix.add_apply, add_comm]
    exact congrFun (h1 η hη j).1 i
  let l : (Forget.bounded r H K).still φ →ₗ[ℝ] LinearMap.ker (mulDot W U) × (H → ℝ) :=
    { toFun := fun η => (⟨(η.1.1, η.1.2.2.2 + Matrix.of fun i j => η.1.2.1 j.1 * U i j),
        h2 η.1 η.2⟩, η.1.2.1)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl (Matrix.ext fun i j => ?_))) rfl
        show x.1.2.2.2 i j + y.1.2.2.2 i j + (x.1.2.1 j.1 + y.1.2.1 j.1) * U i j
          = x.1.2.2.2 i j + x.1.2.1 j.1 * U i j + (y.1.2.2.2 i j + y.1.2.1 j.1 * U i j)
        ring
      map_smul' := fun c x => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl (Matrix.ext fun i j => ?_))) rfl
        show c * x.1.2.2.2 i j + c * x.1.2.1 j.1 * U i j
          = c * (x.1.2.2.2 i j + x.1.2.1 j.1 * U i j)
        ring }
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun η hη => ?_
    have h2 : η.1.2.1 = 0 := congrArg Prod.snd hη
    have h3 : (η.1.1, η.1.2.2.2 + Matrix.of fun i j => η.1.2.1 j.1 * U i j)
        = (0 : Matrix d (Fin r) ℝ × Matrix (Fin r) (H × K) ℝ) :=
      congrArg (fun x => x.1.val) hη
    have h4 : η.1.2.2.2 = (0 : Matrix (Fin r) (H × K) ℝ) := Matrix.ext fun i j => by
      have h5 : η.1.2.2.2 i j + η.1.2.1 j.1 * U i j = 0 :=
        congrFun (congrFun (congrArg Prod.snd h3) i) j
      rwa [show η.1.2.1 j.1 = 0 from congrFun h2 j.1, zero_mul, add_zero] at h5
    exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h3).1 (Prod.ext h2 (Prod.ext
      (funext fun j => (h1 η.1 η.2 j).2) h4)))
  refine (LinearMap.finrank_le_finrank_of_injective hl).trans ?_
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  exact Nat.add_le_add_right (finrank_ker_mulDot_le hW hU) _

end ForgetGates

end LinearHybrid
