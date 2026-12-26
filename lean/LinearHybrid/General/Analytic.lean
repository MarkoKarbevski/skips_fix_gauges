import LinearHybrid.General.Functions
import SkipsLean.Activations.Analytic
import SkipsLean.EqualRows.GenericUnits

/-!
# The functions of the layers are analytic

Small facts that the proofs for all layers use: the functions of `General/Functions.lean` are analytic,
their derivatives, entries of products of matrices, and positive numbers that are linearly independent
over the rational numbers.
-/

namespace LinearHybrid

open Matrix
open scoped Matrix.Norms.Elementwise

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}

/-! ### Functions of one variable -/

/-- `√` is analytic at a positive number. -/
theorem analyticAt_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

/-- The softplus function of an analytic function is analytic. -/
theorem analyticAt_softplus {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => softplus (f x)) x₀ := by
  have h1 : AnalyticAt ℝ (fun x => 1 + Real.exp (f x)) x₀ := analyticAt_const.fun_add hf.rexp
  exact (analyticAt_log (add_pos one_pos (Real.exp_pos (f x₀)))).comp_of_eq h1 rfl

/-- The sigmoid of an analytic function is analytic. -/
theorem analyticAt_sigmoid' {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => Real.sigmoid (f x)) x₀ := hf.sigmoid'

/-- SiLU of an analytic function is analytic. -/
theorem analyticAt_silu {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => Skips.silu (f x)) x₀ :=
  (Skips.analyticOnNhd_silu _ (Set.mem_univ _)).comp (f := f) hf

/-- The function of an output gate is analytic. -/
theorem analyticAt_act (a : Act) {f : P → ℝ} (hf : AnalyticAt ℝ f x₀) :
    AnalyticAt ℝ (fun x => a.fn (f x)) x₀ := by
  cases a with
  | sigmoid => exact analyticAt_sigmoid' hf
  | silu => exact analyticAt_silu hf

/-- `SiLU(z) = z σ(z)`. -/
theorem silu_eq (z : ℝ) : Skips.silu z = z * Real.sigmoid z := by
  rw [Skips.silu, Real.sigmoid_def, div_eq_mul_inv]

/-- The derivative of `softplus` is `σ`. -/
theorem hasDerivAt_softplus (z : ℝ) : HasDerivAt softplus (Real.sigmoid z) z := by
  have h1 : HasDerivAt softplus (Real.exp z / (1 + Real.exp z)) z :=
    ((Real.hasDerivAt_exp z).const_add 1).log (add_pos one_pos (Real.exp_pos z)).ne'
  have h2 : Real.exp z / (1 + Real.exp z) = Real.sigmoid z := by
    rw [Real.sigmoid_def, Real.exp_neg]
    have := Real.exp_pos z
    field_simp
    ring
  rwa [h2] at h1

/-- `SiLU` moves by `ς (1 + z - z ς) ż` with `ς = σ(z)`, as after equation (5) of the
paper. -/
theorem hasDerivAt_silu (z : ℝ) : HasDerivAt Skips.silu
    (Real.sigmoid z + z * (Real.sigmoid z * (1 - Real.sigmoid z))) z := by
  have h1 := (hasDerivAt_id z).mul (Real.hasDerivAt_sigmoid z)
  have h2 : (id * Real.sigmoid : ℝ → ℝ) = Skips.silu := funext fun z => (silu_eq z).symm
  rw [h2] at h1
  convert h1 using 1
  simp only [id]
  ring

/-! ### Matrices -/

/-- A map into the matrices is analytic if its entries are. -/
theorem analyticAt_matrix {m n : Type*} [Fintype m] [Fintype n] {f : P → Matrix m n ℝ}
    (hf : ∀ i j, AnalyticAt ℝ (fun x => f x i j) x₀) : AnalyticAt ℝ f x₀ :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => hf i j

/-- The entries of an analytic map into the matrices are analytic. -/
theorem analyticAt_entry {m n : Type*} [Fintype m] [Fintype n] {f : P → Matrix m n ℝ}
    (hf : AnalyticAt ℝ f x₀) (i : m) (j : n) : AnalyticAt ℝ (fun x => f x i j) x₀ :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hf i) j

/-- The entries of a product of matrices are analytic if those of the factors are. -/
theorem analyticAt_mul_apply {m k n : Type*} [Fintype k] {f : P → Matrix m k ℝ}
    {g : P → Matrix k n ℝ} {i : m} {j : n} (hf : ∀ l, AnalyticAt ℝ (fun x => f x i l) x₀)
    (hg : ∀ l, AnalyticAt ℝ (fun x => g x l j) x₀) :
    AnalyticAt ℝ (fun x => (f x * g x) i j) x₀ := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun l _ => (hf l).fun_mul (hg l)

/-- The product of two analytic maps into the matrices is analytic. -/
theorem analyticAt_matrix_mul {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    {f : P → Matrix m k ℝ} {g : P → Matrix k n ℝ} (hf : AnalyticAt ℝ f x₀)
    (hg : AnalyticAt ℝ g x₀) : AnalyticAt ℝ (fun x => f x * g x) x₀ :=
  analyticAt_matrix fun i j => analyticAt_mul_apply (analyticAt_entry hf i)
    fun l => analyticAt_entry hg l j

/-- The entries of a product of matrices that move along curves. -/
theorem hasDerivAt_mul_apply {m k n : Type*} [Fintype k] {f : ℝ → Matrix m k ℝ}
    {g : ℝ → Matrix k n ℝ} {f' : Matrix m k ℝ} {g' : Matrix k n ℝ} {s : ℝ} {i : m} {j : n}
    (hf : ∀ l, HasDerivAt (fun r => f r i l) (f' i l) s)
    (hg : ∀ l, HasDerivAt (fun r => g r l j) (g' l j) s) :
    HasDerivAt (fun r => (f r * g r) i j) ((f' * g s + f s * g') i j) s := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hf l).mul (hg l)

/-! ### Normalizations -/

/-- The number under the root of an RMSNorm on groups is positive. -/
theorem rmsGroups_pos {J B : Type*} [Fintype J] [DecidableEq B] (grp : J → B) {ε : B → ℝ}
    (hε : ∀ b, 0 < ε b) (x : J → ℝ) (j : J) : 0 < (∑ l with grp l = grp j, x l ^ 2) /
      ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j) :=
  add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)) (hε _)

/-- An RMSNorm on groups is analytic. -/
theorem analyticAt_rmsGroups {J B : Type*} [Fintype J] [DecidableEq B] (grp : J → B) {ε : B → ℝ}
    (hε : ∀ b, 0 < ε b) {f : P → J → ℝ} (hf : ∀ l, AnalyticAt ℝ (fun x => f x l) x₀) (j : J) :
    AnalyticAt ℝ (fun x => rmsGroups grp ε (f x) j) x₀ := by
  have h1 : AnalyticAt ℝ (fun x => (∑ l with grp l = grp j, f x l ^ 2) /
      ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j)) x₀ :=
    ((Finset.analyticAt_fun_sum _ fun l _ => (hf l).fun_pow 2).div_const).fun_add analyticAt_const
  have h2 := rmsGroups_pos grp hε (f x₀) j
  exact (((analyticAt_sqrt h2).comp_of_eq h1 rfl).fun_inv (Real.sqrt_pos.2 h2).ne').fun_mul (hf j)

/-- An RMSNorm of one row is analytic. -/
theorem analyticAt_rmsRow {K : Type*} [Fintype K] {ε : ℝ} (hε : 0 < ε) {f : P → K → ℝ}
    (hf : ∀ l, AnalyticAt ℝ (fun x => f x l) x₀) (l : K) :
    AnalyticAt ℝ (fun x => Skips.rmsRow ε (f x) l) x₀ := by
  have h2 : 0 < (f x₀ ⬝ᵥ f x₀) / (Fintype.card K : ℝ) + ε := add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)) hε
  have h1 : AnalyticAt ℝ (fun x => (f x ⬝ᵥ f x) / (Fintype.card K : ℝ) + ε) x₀ :=
    ((Finset.analyticAt_fun_sum _ fun l _ => (hf l).fun_mul (hf l)).div_const).fun_add
      analyticAt_const
  exact (((analyticAt_sqrt h2).comp_of_eq h1 rfl).fun_inv (Real.sqrt_pos.2 h2).ne').fun_mul (hf l)

/-- The derivative of the inverse of a root. -/
theorem hasDerivAt_inv_sqrt {n : ℝ → ℝ} {n' s : ℝ} (hn : HasDerivAt n n' s) (h : 0 < n s) :
    HasDerivAt (fun r => (Real.sqrt (n r))⁻¹)
      (-((Real.sqrt (n s))⁻¹ * (n s)⁻¹ * (n' / 2))) s := by
  have h1 := (hn.sqrt h.ne').fun_inv (Real.sqrt_pos.2 h).ne'
  refine h1.congr_deriv ?_
  have h2 : Real.sqrt (n s) ^ 2 = n s := Real.sq_sqrt h.le
  have h3 : Real.sqrt (n s) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [h2]
  field_simp

/-- **The motion of a row under an RMSNorm** of the row `v` that moves by `v'`. -/
theorem hasDerivAt_rmsRow {K : Type*} [Fintype K] {ε : ℝ} (hε : 0 < ε) {v : ℝ → K → ℝ}
    {v' : K → ℝ} {s : ℝ} (hv : ∀ l, HasDerivAt (fun r => v r l) (v' l) s) (l : K) :
    HasDerivAt (fun r => Skips.rmsRow ε (v r) l)
      ((Real.sqrt ((v s ⬝ᵥ v s) / (Fintype.card K : ℝ) + ε))⁻¹ * (v' l
        - ((v s ⬝ᵥ v s) / (Fintype.card K : ℝ) + ε)⁻¹ * ((v s ⬝ᵥ v') / (Fintype.card K : ℝ))
          * v s l)) s := by
  have h1 : HasDerivAt (fun r => (v r ⬝ᵥ v r) / (Fintype.card K : ℝ) + ε)
      (2 * ((v s ⬝ᵥ v') / (Fintype.card K : ℝ))) s := by
    have h2 : HasDerivAt (fun r => v r ⬝ᵥ v r) (∑ l, (v' l * v s l + v s l * v' l)) s :=
      HasDerivAt.fun_sum fun l _ => (hv l).mul (hv l)
    refine ((h2.div_const _).add_const ε).congr_deriv ?_
    rw [← mul_div_assoc, dotProduct, Finset.mul_sum]
    exact congrArg (· / _) (Finset.sum_congr rfl fun l _ => by ring)
  have h0 : 0 < (v s ⬝ᵥ v s) / (Fintype.card K : ℝ) + ε := add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)) hε
  refine ((hasDerivAt_inv_sqrt h1 h0).fun_mul (hv l)).congr_deriv ?_
  ring

/-- **The motion of a row under an RMSNorm on groups.** -/
theorem hasDerivAt_rmsGroups {J B : Type*} [Fintype J] [DecidableEq B] (grp : J → B) {ε : B → ℝ}
    (hε : ∀ b, 0 < ε b) {v : ℝ → J → ℝ} {v' : J → ℝ} {s : ℝ}
    (hv : ∀ l, HasDerivAt (fun r => v r l) (v' l) s) (j : J) :
    HasDerivAt (fun r => rmsGroups grp ε (v r) j)
      ((Real.sqrt ((∑ l with grp l = grp j, v s l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j)))⁻¹ * (v' j
        - ((∑ l with grp l = grp j, v s l ^ 2) /
            ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
          * ((∑ l with grp l = grp j, v s l * v' l) /
            ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)) * v s j)) s := by
  have h1 : HasDerivAt (fun r => (∑ l with grp l = grp j, v r l ^ 2) /
      ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))
      (2 * ((∑ l with grp l = grp j, v s l * v' l) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ))) s := by
    have h2 : HasDerivAt (fun r => ∑ l with grp l = grp j, v r l ^ 2)
        (∑ l with grp l = grp j, 2 * (v s l * v' l)) s := by
      refine HasDerivAt.fun_sum fun l _ => ((hv l).fun_pow 2).congr_deriv ?_
      push_cast
      ring
    refine ((h2.div_const _).add_const (ε (grp j))).congr_deriv ?_
    rw [← mul_div_assoc, Finset.mul_sum]
  refine ((hasDerivAt_inv_sqrt h1 (rmsGroups_pos grp hε (v s) j)).fun_mul (hv j)).congr_deriv ?_
  ring

/-! ### Derivatives in one of two variables -/

/-- The derivative of an analytic function in one variable is analytic in the other one. -/
theorem analyticAt_fderiv_partial {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : E × X → Y} (hf : AnalyticOnNhd ℝ f Set.univ) (φ η : E) (x : X) :
    AnalyticAt ℝ (fun x => fderiv ℝ (fun φ' => f (φ', x)) φ η) x := by
  -- it is the derivative of `f` in the direction `(η, 0)`
  have h1 : ∀ x, fderiv ℝ (fun φ' => f (φ', x)) φ η = fderiv ℝ f (φ, x) (η, 0) := by
    intro x
    have h2 : HasFDerivAt (fun φ' : E => (φ', x))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] X)) φ :=
      (hasFDerivAt_id φ).prodMk (hasFDerivAt_const x φ)
    have h3 := HasFDerivAt.comp (g := f) (f := fun φ' : E => (φ', x)) φ
      (hf (φ, x) (Set.mem_univ _)).differentiableAt.hasFDerivAt h2
    exact DFunLike.congr_fun h3.fderiv η
  simp only [h1]
  exact ((ContinuousLinearMap.apply ℝ Y ((η, 0) : E × X)).analyticAt _).comp
    ((hf (φ, x) (Set.mem_univ _)).fderiv.comp (f := fun x : X => (φ, x))
      (analyticAt_const.prod analyticAt_id))

/-! ### Independent numbers -/

/-- Positive real numbers that are linearly independent over `ℚ`. -/
theorem exists_pos_independent (A : Type) [Fintype A] :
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

end LinearHybrid
