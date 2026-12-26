import LinearHybrid.General.RayPole
import LinearHybrid.Layers.Mamba3Defs

/-!
# The motions of queries, keys and rotations

Facts for the proof that the memory of Mamba-3 has no other symmetries
(`LinearHybrid/Layers/Mamba3.lean`).

* `gainDot_eq`: the motion of a row `γ ⊙ N(x W)`, written out. So this row and its motion are
  analytic in `x`, and they have at most a pole along rays (`rayPole_gainRow`, `rayPole_gainDot`).
* `hasDerivAt_rot`: the motion of a rotation when its angles move.
* `oneRow_cubic`, `oneRow_algebra`: what the equations (8) and (9) of the paper say about one token
  whose numbers are free.
-/

namespace LinearHybrid

open Matrix SoftmaxHead
open scoped Matrix.Norms.Elementwise

/-- `σ(z) = 1 - e^{-softplus(z)}`. -/
theorem sigmoid_eq_softplus (z : ℝ) : Real.sigmoid z = 1 - Real.exp (-softplus z) := by
  have h1 : 0 < 1 + Real.exp z := add_pos one_pos (Real.exp_pos z)
  rw [softplus, Real.exp_neg, Real.exp_log h1, Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos z
  field_simp
  ring

/-- `softplus` is positive. -/
theorem softplus_pos (z : ℝ) : 0 < softplus z :=
  Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos z))

section Rows

variable {d K : Type} [Fintype d] [Fintype K]

/-- The factor `1/√(‖x W‖²/m + ε)` of an RMSNorm. -/
noncomputable def normFactor (ε : ℝ) (W : Matrix d K ℝ) (x : d → ℝ) : ℝ :=
  (Real.sqrt ((x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε))⁻¹

theorem normFactor_arg_pos {ε : ℝ} (hε : 0 < ε) (W : Matrix d K ℝ) (x : d → ℝ) :
    0 < (x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε := add_pos_of_nonneg_of_pos
  (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)) hε

theorem normFactor_pos {ε : ℝ} (hε : 0 < ε) (W : Matrix d K ℝ) (x : d → ℝ) :
    0 < normFactor ε W x := inv_pos.2 (Real.sqrt_pos.2 (normFactor_arg_pos hε W x))

theorem gainRow_eq (ε : ℝ) (γ : K → ℝ) (W : Matrix d K ℝ) (x : d → ℝ) (l : K) :
    gainRow ε γ W x l = γ l * (normFactor ε W x * (x ᵥ* W) l) := rfl

/-- **The motion of a row** `γ ⊙ N(x W)`. -/
theorem gainDot_eq {ε : ℝ} (hε : 0 < ε) (γ γ' : K → ℝ) (W W' : Matrix d K ℝ) (x : d → ℝ) (l : K) :
    gainDot ε γ γ' W W' x l = γ' l * (normFactor ε W x * (x ᵥ* W) l)
      + γ l * (normFactor ε W x * ((x ᵥ* W') l - normFactor ε W x * normFactor ε W x
        * ((x ᵥ* W ⬝ᵥ x ᵥ* W') / (Fintype.card K : ℝ)) * (x ᵥ* W) l)) := by
  have h1 : ∀ l, HasDerivAt (fun s : ℝ => (x ᵥ* (W + s • W')) l) ((x ᵥ* W') l) 0 := by
    intro l
    have h2 : ∀ s : ℝ, (x ᵥ* (W + s • W')) l = (x ᵥ* W) l + s * (x ᵥ* W') l := fun s => by
      rw [Matrix.vecMul_add, Matrix.vecMul_smul]
      rfl
    simp only [h2]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((x ᵥ* W') l)).const_add ((x ᵥ* W) l)
  have h3 : HasDerivAt (fun s : ℝ => γ l + s * γ' l) (γ' l) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (γ' l)).const_add (γ l)
  have h4 := (hasDerivAt_gainRow hε γ γ' W W' x l).unique
    (h3.fun_mul (hasDerivAt_rmsRow hε h1 l))
  simp only [zero_smul, add_zero, zero_mul] at h4
  have h5 : ((x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε)⁻¹
      = normFactor ε W x * normFactor ε W x := by
    rw [normFactor, ← mul_inv, Real.mul_self_sqrt (normFactor_arg_pos hε W x).le]
  rw [h4, h5]
  rfl

variable {ι : Type*} [Fintype ι] {y : d → ℝ}

omit [Fintype K] in
/-- The products `x W` are affine along rays. -/
theorem vecMul_ray (W : Matrix d K ℝ) (l : K) (x : d → ℝ) (t : ℝ) :
    ((x + t • y) ᵥ* W) l = (x ᵥ* W) l + t * (y ᵥ* W) l := by
  rw [Matrix.add_vecMul, Matrix.smul_vecMul]
  rfl

omit [Fintype K] in
theorem rayPole_vecMul (W : Matrix d K ℝ) (l : K) :
    RayPole y fun (x : d → ℝ) (_ : ι → ℝ) => (x ᵥ* W) l := .affine (vecMul_ray W l)

theorem rayPole_normFactor {ε : ℝ} (hε : 0 < ε) {W : Matrix d K ℝ} (hy : y ᵥ* W ≠ 0) :
    RayPole y fun (x : d → ℝ) (_ : ι → ℝ) => normFactor ε W x :=
  .inv_sqrt hε (fun x t l => vecMul_ray W l x t) hy

/-- A row `γ ⊙ N(x W)` has at most a pole along the rays in a direction `y` with `y W ≠ 0`. -/
theorem rayPole_gainRow {ε : ℝ} (hε : 0 < ε) (γ : K → ℝ) {W : Matrix d K ℝ} (hy : y ᵥ* W ≠ 0)
    (l : K) : RayPole y fun (x : d → ℝ) (_ : ι → ℝ) => gainRow ε γ W x l :=
  (RayPole.const (γ l)).mul ((rayPole_normFactor hε hy).mul (rayPole_vecMul W l))

/-- The motion of such a row has at most a pole. -/
theorem rayPole_gainDot {ε : ℝ} (hε : 0 < ε) (γ γ' : K → ℝ) {W : Matrix d K ℝ} (W' : Matrix d K ℝ)
    (hy : y ᵥ* W ≠ 0) (l : K) :
    RayPole y fun (x : d → ℝ) (_ : ι → ℝ) => gainDot ε γ γ' W W' x l := by
  have h1 : RayPole y fun (x : d → ℝ) (_ : ι → ℝ) => normFactor ε W x := rayPole_normFactor hε hy
  have h2 : RayPole y fun (x : d → ℝ) (_ : ι → ℝ) =>
      (x ᵥ* W ⬝ᵥ x ᵥ* W') / (Fintype.card K : ℝ) := by
    simp only [div_eq_mul_inv, dotProduct]
    exact (RayPole.sum _ fun i => (rayPole_vecMul W i).mul (rayPole_vecMul W' i)).mul (.const _)
  simp only [gainDot_eq hε]
  exact ((RayPole.const (γ' l)).mul (h1.mul (rayPole_vecMul W l))).add ((RayPole.const (γ l)).mul
    (h1.mul ((rayPole_vecMul W' l).sub (((h1.mul h1).mul h2).mul (rayPole_vecMul W l)))))

omit [Fintype K] in
theorem analyticAt_vecMul (W : Matrix d K ℝ) (l : K) (x : d → ℝ) :
    AnalyticAt ℝ (fun x : d → ℝ => (x ᵥ* W) l) x :=
  Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i).analyticAt x).fun_mul
      analyticAt_const

theorem analyticAt_normFactor {ε : ℝ} (hε : 0 < ε) (W : Matrix d K ℝ) (x : d → ℝ) :
    AnalyticAt ℝ (normFactor ε W) x := by
  have h1 : AnalyticAt ℝ (fun x : d → ℝ => (x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε) x :=
    ((Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_vecMul W l x).fun_mul
      (analyticAt_vecMul W l x)).div_const).fun_add analyticAt_const
  exact ((analyticAt_sqrt (normFactor_arg_pos hε W x)).comp_of_eq h1 rfl).fun_inv
    (Real.sqrt_pos.2 (normFactor_arg_pos hε W x)).ne'

/-- A row `γ ⊙ N(x W)` is analytic in `x`. -/
theorem analyticAt_gainRow {ε : ℝ} (hε : 0 < ε) (γ : K → ℝ) (W : Matrix d K ℝ) (l : K)
    (x : d → ℝ) : AnalyticAt ℝ (fun x => gainRow ε γ W x l) x :=
  analyticAt_const.fun_mul ((analyticAt_normFactor hε W x).fun_mul (analyticAt_vecMul W l x))

/-- The motion of such a row is analytic in `x`. -/
theorem analyticAt_gainDot {ε : ℝ} (hε : 0 < ε) (γ γ' : K → ℝ) (W W' : Matrix d K ℝ) (l : K)
    (x : d → ℝ) : AnalyticAt ℝ (fun x => gainDot ε γ γ' W W' x l) x := by
  simp only [gainDot_eq hε]
  have h1 := analyticAt_normFactor hε W x
  have h2 : AnalyticAt ℝ (fun x : d → ℝ => (x ᵥ* W ⬝ᵥ x ᵥ* W') / (Fintype.card K : ℝ)) x :=
    (Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_vecMul W l x).fun_mul
      (analyticAt_vecMul W' l x)).div_const
  exact (analyticAt_const.fun_mul (h1.fun_mul (analyticAt_vecMul W l x))).fun_add
    (analyticAt_const.fun_mul (h1.fun_mul ((analyticAt_vecMul W' l x).fun_sub
      (((h1.fun_mul h1).fun_mul h2).fun_mul (analyticAt_vecMul W l x)))))

end Rows

/-! ### The equations of one token with free numbers -/

/-- **The terms of degree three** in the number `s` of the write gate, in equation (9) of the paper
for one token: `κ = q kᵀ`, `u` and `u'` are the products of the row with a column of `W_V` and its
motion, `T = ∑_l ϑ_l u_l²`. -/
theorem oneRow_cubic {κ κ' a g δ' u u' ϑ c T : ℝ}
    (h : ∀ s D : ℝ, (s * (1 - s) * a * D * κ + s * ((1 - Real.exp (-D)) * g) * κ + s * D * κ' + δ')
        * u + (s * D * κ + 1) * u'
      = (ϑ + c * (T * (s * D * κ + 1) ^ 2)) * ((s * D * κ + 1) * u)) : c * T * κ ^ 3 * u = 0 := by
  linear_combination (-1 / 6) * h 2 1 + (1 / 2) * h 1 1 - (1 / 2) * h 0 1 + (1 / 6) * h (-1) 1

/-- **The other terms** if there is no term of degree three: the value moves by a multiple of
itself, the arguments of the two gates do not move, and `κ` moves by `δ'` times itself. -/
theorem oneRow_algebra {κ κ' a g δ' u u' ϑ : ℝ}
    (h : ∀ s D : ℝ, (s * (1 - s) * a * D * κ + s * ((1 - Real.exp (-D)) * g) * κ + s * D * κ' + δ')
        * u + (s * D * κ + 1) * u' = ϑ * ((s * D * κ + 1) * u)) :
    u' = (ϑ - δ') * u ∧ κ * u * a = 0 ∧ κ * u * g = 0 ∧ u * (κ' - δ' * κ) = 0 := by
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 2 1
  have h3 := h 1 2
  have hu : u' = (ϑ - δ') * u := by linear_combination h0
  have ha : κ * u * a = 0 := by linear_combination h1 - (1 / 2) * h2 - (1 / 2) * h0
  -- the numbers `1 - e^{-Δ}` and `Δ` are independent functions of `Δ`
  have he : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have he1 : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by norm_num)
  have hg : (1 - Real.exp (-1)) ^ 2 * (κ * u * g) = 0 := by
    rw [he] at h3
    linear_combination 2 * h1 - h3 - h0
  have hg' : κ * u * g = 0 := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero 2 (by linarith))
  refine ⟨hu, ha, hg', ?_⟩
  rw [hu] at h1
  linear_combination h1 - (1 - Real.exp (-1)) * hg'

/-! ### Rotations whose angles move -/

section Rotations

variable {R U : Type} [DecidableEq R] [DecidableEq U]

/-- The numbers `ψ_m` on the channels of the pairs, and `0` on the other channels. -/
def onPairs (ψ : R → ℝ) : RotChan R U → ℝ := Sum.elim (fun x => ψ x.1) fun _ => 0

/-- **The motion of a rotation** by the angles `φ` that move by `ψ`. -/
noncomputable def rotDot (φ ψ : R → ℝ) : Matrix (RotChan R U) (RotChan R U) ℝ :=
  Matrix.of fun l l' => onPairs ψ l * rot (fun m => φ m + Real.pi / 2) l l'

/-- `rotDot` is the derivative. -/
theorem hasDerivAt_rot {φ : ℝ → R → ℝ} {ψ : R → ℝ} (h : ∀ m, HasDerivAt (fun s => φ s m) (ψ m) 0)
    (l l' : RotChan R U) :
    HasDerivAt (fun s => (rot (φ s) : Matrix (RotChan R U) (RotChan R U) ℝ) l l')
      (rotDot (φ 0) ψ l l') 0 := by
  rcases l with ⟨m, a⟩ | u <;> rcases l' with ⟨m', b⟩ | u'
  · by_cases hm : m = m'
    · subst hm
      have hc := (h m).cos
      have hs := (h m).sin
      fin_cases a <;> fin_cases b
      · refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · simp [rot]
        · simp [rotDot, onPairs, rot, Real.cos_add_pi_div_two]
          ring
      · refine (hs.fun_neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · simp [rot]
        · simp [rotDot, onPairs, rot, Real.sin_add_pi_div_two]
          ring
      · refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · simp [rot]
        · simp [rotDot, onPairs, rot, Real.sin_add_pi_div_two]
          ring
      · refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · simp [rot]
        · simp [rotDot, onPairs, rot, Real.cos_add_pi_div_two]
          ring
    · have h1 : ∀ φ : R → ℝ, (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ)
          (.inl (m, a)) (.inl (m', b)) = 0 := fun φ => ite_eq_right hm
      simp only [rotDot, Matrix.of_apply, h1, mul_zero]
      exact hasDerivAt_const _ _
  · simp only [rotDot, Matrix.of_apply, rot, fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero]
    exact hasDerivAt_const _ _
  · simp only [rotDot, Matrix.of_apply, rot, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero]
    exact hasDerivAt_const _ _
  · simp only [rotDot, Matrix.of_apply, rot, fromBlocks_apply₂₂, onPairs, Sum.elim_inr, zero_mul]
    exact hasDerivAt_const _ _

/-- The entries of a rotation are analytic in the angles. -/
theorem analyticAt_rot {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → R → ℝ} {p₀ : P}
    (hφ : ∀ m, AnalyticAt ℝ (fun p => φ p m) p₀) (l l' : RotChan R U) :
    AnalyticAt ℝ (fun p => (rot (φ p) : Matrix (RotChan R U) (RotChan R U) ℝ) l l') p₀ := by
  rcases l with ⟨m, a⟩ | u <;> rcases l' with ⟨m', b⟩ | u'
  · by_cases hm : m = m'
    · subst hm
      have hc : AnalyticAt ℝ (fun p => Real.cos (φ p m)) p₀ :=
        Real.analyticAt_cos.comp_of_eq (hφ m) rfl
      have hs : AnalyticAt ℝ (fun p => Real.sin (φ p m)) p₀ :=
        Real.analyticAt_sin.comp_of_eq (hφ m) rfl
      fin_cases a <;> fin_cases b
      · simpa [rot] using hc
      · simpa [rot] using hs.fun_neg
      · simpa [rot] using hs
      · simpa [rot] using hc
    · have h1 : ∀ φ : R → ℝ, (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ)
          (.inl (m, a)) (.inl (m', b)) = 0 := fun φ => ite_eq_right hm
      simp only [h1]
      exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const

end Rotations

end LinearHybrid
