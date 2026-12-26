import HyperLatent.Layers.FreeForm
import HyperLatent.Layers.Kinds
import SkipsLean.EqualRows.FreeUnits
import SkipsLean.EqualRows.GenericUnits
import SkipsLean.PositionDepth.FreeFamiliesRMS
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Hidden units: the free form and the symmetries of MLP layers

Paper, Appendix B.2, the group (b): "for all hidden units of an MLP layer and all `t`, with
`z = v(u_t) g_j`, the number `ϰ = tanh(z)` for `tanh` layers, `ϰ = σ(z)` for SwiGLU layers, and
the values `ϰ` and `ϰ'` at `z` of the distribution function and of the density of the normal law for
GELU and GeGLU layers. […] For GELU, SwiGLU and GeGLU layers we also multiply the rows `ω_j` by
`1/λ`." And (U): "They give the value `ρ_j` and the derivative `ρ'_j` of the activation at `z`:
`(ρ_j, ρ'_j)` is `(ϰ, 1 - ϰ²)` for `tanh`, `(zϰ, ϰ + zϰ(1 - ϰ))` for SiLU, and `(zϰ, ϰ + zϰ')` for
GELU. So for fixed `z ≠ 0` the functions `1`, `ρ_j` and `ρ'_j` of the free numbers are linearly
independent."

For each of the four kinds of MLP layers with at least `d` hidden units:
* `exists_freeForm_*`: there are weights with a free form (`HyperLatent/Layers/FreeForm.lean`): the
  steps "Hidden units" of the proofs of Theorem 2 and Lemma 12, and Lemmas 10 and 11. The matrix `B`
  of Lemma 10 has the columns `g_j` of all hidden units.
* `hasSymmetries_*`: what the upper bounds use (`HyperLatent/Layers/Spec.lean`): the rescalings
  `(e_j, ω_j) ↦ (λ e_j, ω_j / λ)` of the gated units, and the change of basis (2).

All four kinds are cases of one layer (`unitLayer_uni`) and one description of the numbers of a
hidden unit (`UnitForm_uni`), so every step of the proofs is made once.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

section HiddenUnits

variable {T d : Type} [Fintype T] [Fintype d]
  {hid : Type} [Fintype hid] {In : Type} [NormedAddCommGroup In] [NormedSpace ℝ In]
  [FiniteDimensional ℝ In]

/-- **The common form of the four kinds of MLP layers:** hidden unit `j` adds `σ(v g_j) (c + v e_j)
ω_j`, where the columns `g_j` and `e_j` are linear in the inner weights. A layer without gates has
`e_j = 0` and `c = 1`, a gated layer has `c = 0`. -/
private noncomputable abbrev unitLayer_uni (T : Type) (σ : ℝ → ℝ) (γ ε : In →ₗ[ℝ] Matrix d hid ℝ)
    (c : ℝ) : LayerSpec T d where
  In := In
  w := hid
  f R v := Matrix.of fun t j => σ ((v * γ R) t j) * (c + (v * ε R) t j)

/-- **The sum over the hidden units** that gives the output and all derivatives of a layer: for the
numbers `Q`, the values `Z = z'`, the numbers `R`, the write `W` and a direction `(a, b, Ẇ)`, row
`t` is `∑_j Q_tj a_tj z'_tj ω_j + R_tj (b_tj ω_j + z'_tj ω̇_j)`. In the paper `Q = ρ'_j` and `R =
ρ_j`. -/
private def units_uni (Q Z R : Matrix T hid ℝ) (W : Matrix hid d ℝ) :
    (Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix T d ℝ where
  toFun x := Matrix.of fun t i => ∑ j, (Q t j * x.1 t j * Z t j * W j i
    + R t j * (x.2.1 t j * W j i + Z t j * x.2.2 j i))
  map_add' x y := by
    ext t i
    simp only [Matrix.add_apply, Matrix.of_apply, Prod.fst_add, Prod.snd_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' r x := by
    ext t i
    simp only [Matrix.smul_apply, Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype T] [Fintype d] in
/-- The entries of `units_uni`. -/
private theorem units_apply_uni (Q Z R : Matrix T hid ℝ) (W : Matrix hid d ℝ)
    (x : Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ) (t : T) (i : d) :
    units_uni Q Z R W x t i = ∑ j, (Q t j * x.1 t j * Z t j * W j i
      + R t j * (x.2.1 t j * W j i + Z t j * x.2.2 j i)) := rfl

/-- What a direction of the weights moves, at a fixed input `v`: `(v ġ_j, v ė_j, ω̇_j)`. -/
private def wtDir_uni (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (v : Matrix T d ℝ) :
    In × Matrix hid d ℝ →ₗ[ℝ] Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ where
  toFun η := (v * γ η.1, v * ε η.1, η.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.mul_add, Prod.mk_add_mk]
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mul_smul, Prod.smul_mk,
      RingHom.id_apply]

/-- What a direction `p` of the input moves: `(p g_j, p e_j, 0)`. -/
private def inDir_uni (G E : Matrix d hid ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ where
  toFun p := (p * G, p * E, 0)
  map_add' x y := by simp only [Matrix.add_mul, Prod.mk_add_mk, add_zero]
  map_smul' r x := by simp only [Matrix.smul_mul, Prod.smul_mk, smul_zero, RingHom.id_apply]

/-! ### Analyticity -/

omit [Fintype T] in
/-- Linear functions are analytic. -/
private theorem analyticOnNhd_lin_uni {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) : AnalyticOnNhd ℝ (fun x => l x) Set.univ :=
  (LinearMap.toContinuousLinearMap l).analyticOnNhd _

/-- A map into matrices is analytic if its entries are. -/
private theorem analyticOnNhd_matrix_uni {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix T d ℝ} (h : ∀ t i, AnalyticOnNhd ℝ (fun x => f x t i) Set.univ) :
    AnalyticOnNhd ℝ f Set.univ := fun x _ =>
  AnalyticAt.pi fun t => AnalyticAt.pi fun i => h t i x trivial

/-- The entries of a matrix are analytic. -/
private theorem analyticOnNhd_entry_uni (t : T) (i : d) :
    AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => v t i) Set.univ :=
  analyticOnNhd_lin_uni (Matrix.entryLinearMap ℝ ℝ t i)

/-- The entries of a product of two matrices are analytic if the entries of the factors are. -/
private theorem analyticOnNhd_mul_uni {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n o : Type} [Fintype n]
    {f : E → Matrix m n ℝ} {g : E → Matrix n o ℝ}
    (hf : ∀ t i, AnalyticOnNhd ℝ (fun x => f x t i) Set.univ)
    (hg : ∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) Set.univ) (t : m) (j : o) :
    AnalyticOnNhd ℝ (fun x => (f x * g x) t j) Set.univ := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => (hf t i).mul (hg i j)

/-- The layer is analytic in its weights and its input together. -/
private theorem analytic_out_uni {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (c : ℝ) :
    AnalyticOnNhd ℝ (fun p : (In × Matrix hid d ℝ) × Matrix T d ℝ =>
      (unitLayer_uni T σ γ ε c).out p.1 p.2) Set.univ := by
  have hv : ∀ t i, AnalyticOnNhd ℝ (fun p : (In × Matrix hid d ℝ) × Matrix T d ℝ => p.2 t i)
      Set.univ := fun t i => analyticOnNhd_lin_uni
    (Matrix.entryLinearMap ℝ ℝ t i ∘ₗ LinearMap.snd ℝ (In × Matrix hid d ℝ) (Matrix T d ℝ))
  have hW : ∀ j i, AnalyticOnNhd ℝ (fun p : (In × Matrix hid d ℝ) × Matrix T d ℝ => p.1.2 j i)
      Set.univ := fun j i => analyticOnNhd_lin_uni
    (Matrix.entryLinearMap ℝ ℝ j i ∘ₗ LinearMap.snd ℝ In (Matrix hid d ℝ)
      ∘ₗ LinearMap.fst ℝ (In × Matrix hid d ℝ) (Matrix T d ℝ))
  have hR : ∀ (δ : In →ₗ[ℝ] Matrix d hid ℝ) i j,
      AnalyticOnNhd ℝ (fun p : (In × Matrix hid d ℝ) × Matrix T d ℝ => δ p.1.1 i j)
      Set.univ := fun δ i j => analyticOnNhd_lin_uni
    (Matrix.entryLinearMap ℝ ℝ i j ∘ₗ δ ∘ₗ LinearMap.fst ℝ In (Matrix hid d ℝ)
      ∘ₗ LinearMap.fst ℝ (In × Matrix hid d ℝ) (Matrix T d ℝ))
  refine analyticOnNhd_matrix_uni fun t i => ?_
  refine analyticOnNhd_mul_uni (fun t j => ?_) hW t i
  exact (hσ.comp (analyticOnNhd_mul_uni hv (hR γ) t j) (Set.mapsTo_univ _ _)).mul
    (analyticOnNhd_const.add (analyticOnNhd_mul_uni hv (hR ε) t j))

/-! ### The derivatives -/

/-- A derivative along a direction, from the derivatives of the entries along a line. -/
private theorem fderiv_eq_uni {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix T d ℝ} {x v : E} {D : Matrix T d ℝ} (hf : DifferentiableAt ℝ f x)
    (h : ∀ t i, HasDerivAt (fun s : ℝ => f (x + s • v) t i) (D t i) 0) : fderiv ℝ f x v = D := by
  have h1 : HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 :=
    HasFDerivAt.hasLineDerivAt hf.hasFDerivAt v
  have h2 : HasDerivAt (fun s : ℝ => f (x + s • v)) D 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 (h t)
  exact h1.unique h2

omit [Fintype T] [Fintype hid] [FiniteDimensional ℝ In] in
/-- What the hidden units read, along a line in the weights and the input together. -/
private theorem hasDerivAt_read_uni (δ : In →ₗ[ℝ] Matrix d hid ℝ) (R R' : In)
    (v p : Matrix T d ℝ) (t : T) (j : hid) :
    HasDerivAt (fun s : ℝ => ((v + s • p) * δ (R + s • R')) t j)
      ((v * δ R' + p * δ R) t j) 0 := by
  have h1 : ∀ s : ℝ, ((v + s • p) * δ (R + s • R')) t j
      = (v * δ R) t j + s * (v * δ R' + p * δ R) t j + s ^ 2 * (p * δ R') t j := fun s => by
    simp only [map_add, map_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : HasDerivAt (fun s : ℝ => (v * δ R) t j + s * (v * δ R' + p * δ R) t j
      + s ^ 2 * (p * δ R') t j) (0 + 1 * (v * δ R' + p * δ R) t j
        + (2 : ℕ) * (0 : ℝ) ^ 1 * 1 * (p * δ R') t j) 0 :=
    ((hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const _)).fun_add
      (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const _)
  rw [funext h1]
  refine h2.congr_deriv ?_
  ring

omit [Fintype T] in
/-- **The output along a line** in the weights and the input together. -/
private theorem hasDerivAt_out_uni {σ σ' : ℝ → ℝ} (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (c : ℝ) (q η : In × Matrix hid d ℝ) (v p : Matrix T d ℝ)
    (t : T) (i : d) :
    HasDerivAt (fun s : ℝ => (unitLayer_uni T σ γ ε c).out (q + s • η) (v + s • p) t i)
      (units_uni (Matrix.of fun t j => σ' ((v * γ q.1) t j))
        (Matrix.of fun t j => c + (v * ε q.1) t j) (Matrix.of fun t j => σ ((v * γ q.1) t j)) q.2
        (wtDir_uni γ ε v η + inDir_uni (γ q.1) (ε q.1) p) t i) 0 := by
  have h0 : ∀ δ : In →ₗ[ℝ] Matrix d hid ℝ, ∀ j,
      ((v + (0 : ℝ) • p) * δ (q.1 + (0 : ℝ) • η.1)) t j = (v * δ q.1) t j := fun δ j => by
    rw [zero_smul, zero_smul, add_zero, add_zero]
  have h1 : ∀ j ∈ (Finset.univ : Finset hid), HasDerivAt (fun s : ℝ =>
      σ (((v + s • p) * γ (q.1 + s • η.1)) t j) * (c + ((v + s • p) * ε (q.1 + s • η.1)) t j)
        * (q.2 + s • η.2) j i)
      ((σ' ((v * γ q.1) t j) * (v * γ η.1 + p * γ q.1) t j * (c + (v * ε q.1) t j)
        + σ ((v * γ q.1) t j) * (v * ε η.1 + p * ε q.1) t j) * q.2 j i
        + σ ((v * γ q.1) t j) * (c + (v * ε q.1) t j) * η.2 j i) 0 := fun j _ => by
    have h2 : HasDerivAt (fun s : ℝ => σ (((v + s • p) * γ (q.1 + s • η.1)) t j))
        (σ' ((v * γ q.1) t j) * (v * γ η.1 + p * γ q.1) t j) 0 :=
      (hσ _).comp_of_eq (0 : ℝ) (hasDerivAt_read_uni γ q.1 η.1 v p t j) (h0 γ j).symm
    have h3 := (hasDerivAt_read_uni ε q.1 η.1 v p t j).const_add c
    have h4 : HasDerivAt (fun s : ℝ => (q.2 + s • η.2) j i) (η.2 j i) 0 := by
      have h5 := ((hasDerivAt_id' (0 : ℝ)).mul_const (η.2 j i)).const_add (q.2 j i)
      rw [one_mul] at h5
      exact h5
    refine ((h2.fun_mul h3).fun_mul h4).congr_deriv ?_
    rw [h0, h0, zero_smul, add_zero]
  have h5 := HasDerivAt.fun_sum h1
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [units_apply_uni]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = σ' ((v * γ q.1) t j) * ((v * γ η.1 + p * γ q.1) t j) * (c + (v * ε q.1) t j) * q.2 j i
      + σ ((v * γ q.1) t j) * ((v * ε η.1 + p * ε q.1) t j * q.2 j i
        + (c + (v * ε q.1) t j) * (η.2 + 0) j i)
    rw [add_zero]
    ring
  · exact Matrix.mul_apply

/-- The derivative in the weights. -/
private theorem fderiv_weights_uni {σ σ' : ℝ → ℝ} (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (c : ℝ) (q η : In × Matrix hid d ℝ) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' => (unitLayer_uni T σ γ ε c).out q' v) q η
      = units_uni (Matrix.of fun t j => σ' ((v * γ q.1) t j))
        (Matrix.of fun t j => c + (v * ε q.1) t j) (Matrix.of fun t j => σ ((v * γ q.1) t j)) q.2
        (wtDir_uni γ ε v η) := by
  have ha : AnalyticAt ℝ (fun q' => (unitLayer_uni T σ γ ε c).out q' v) q :=
    (analytic_out_uni hσa γ ε c (q, v) trivial).comp_of_eq
      (g := fun p : (In × Matrix hid d ℝ) × Matrix T d ℝ => (unitLayer_uni T σ γ ε c).out p.1 p.2)
      (f := fun q' => (q', v)) (analyticAt_id.prod analyticAt_const) rfl
  refine fderiv_eq_uni ha.differentiableAt fun t i => ?_
  have h := hasDerivAt_out_uni hσ γ ε c q η v 0 t i
  simp only [smul_zero, add_zero, map_zero] at h
  exact h

/-- The derivative in the input. -/
private theorem fderiv_input_uni {σ σ' : ℝ → ℝ} (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (c : ℝ) (q : In × Matrix hid d ℝ) (v p : Matrix T d ℝ) :
    fderiv ℝ ((unitLayer_uni T σ γ ε c).out q) v p
      = units_uni (Matrix.of fun t j => σ' ((v * γ q.1) t j))
        (Matrix.of fun t j => c + (v * ε q.1) t j) (Matrix.of fun t j => σ ((v * γ q.1) t j)) q.2
        (inDir_uni (γ q.1) (ε q.1) p) := by
  have ha : AnalyticAt ℝ ((unitLayer_uni T σ γ ε c).out q) v :=
    (analytic_out_uni hσa γ ε c (q, v) trivial).comp_of_eq
      (g := fun p : (In × Matrix hid d ℝ) × Matrix T d ℝ => (unitLayer_uni T σ γ ε c).out p.1 p.2)
      (f := fun v' => (q, v')) (analyticAt_const.prod analyticAt_id) rfl
  refine fderiv_eq_uni ha.differentiableAt fun t i => ?_
  have h := hasDerivAt_out_uni hσ γ ε c q 0 v p t i
  simp only [smul_zero, add_zero, map_zero, zero_add] at h
  exact h

/-! ### The numbers of a hidden unit -/

/-- **The numbers of a hidden unit with the activation `σ`,** the group (b) and the property (U) of
the paper: the unit has the number `κ(z)`; with the factor `s(λ)` of its row `ω_j`, its value and
its derivative at the scale `λ` are `R` and `Q₀ + λ Q₁` at `z` and this number; and for fixed `z ≠
0` the functions `1`, `R` and `Q₀ + Q₁` of the free number are linearly independent. -/
private structure UnitForm_uni (σ σ' : ℝ → ℝ) (N : Type) [NormedAddCommGroup N]
    [NormedSpace ℝ N] where
  κ : ℝ → N
  R : ℝ × N → ℝ
  Q₀ : ℝ × N → ℝ
  Q₁ : ℝ × N → ℝ
  s : ℝ → ℝ
  s_ne : ∀ lam, 0 < lam → s lam ≠ 0
  analytic_σ : AnalyticOnNhd ℝ σ Set.univ
  hasDerivAt : ∀ z, HasDerivAt σ (σ' z) z
  analytic_κ : AnalyticOnNhd ℝ κ Set.univ
  analytic_R : AnalyticOnNhd ℝ R Set.univ
  analytic_Q₀ : AnalyticOnNhd ℝ Q₀ Set.univ
  analytic_Q₁ : AnalyticOnNhd ℝ Q₁ Set.univ
  value : ∀ lam, 0 < lam → ∀ z, σ (lam * z) * s lam = R (z, κ (lam * z))
  deriv : ∀ lam, 0 < lam → ∀ z,
    lam * s lam * σ' (lam * z) = Q₀ (z, κ (lam * z)) + lam * Q₁ (z, κ (lam * z))
  indep : ∀ z, z ≠ 0 → ∀ α β : ℝ, (∀ y y', (Q₀ (z, y) + Q₁ (z, y)) * α + R (z, y) * β
    = (Q₀ (z, y') + Q₁ (z, y')) * α + R (z, y') * β) → α = 0 ∧ β = 0

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] {σ σ' : ℝ → ℝ}

/-- The values `z'_tj = c + v_t e_j` of the hidden units. -/
private def valM_uni (c : ℝ) (E : Matrix d hid ℝ) (v : Matrix T d ℝ) : Matrix T hid ℝ :=
  Matrix.of fun t j => c + (v * E) t j

/-- A function `F` of `z_tj = v_t g_j` and of the number `y_tj`, for all tokens and hidden units. -/
private def numM_uni (F : ℝ × N → ℝ) (G : Matrix d hid ℝ) (x : Matrix T d ℝ × (T → hid → N)) :
    Matrix T hid ℝ :=
  Matrix.of fun t j => F ((x.1 * G) t j, x.2 t j)

/-- **(U) for a sum over the hidden units:** if the sum does not depend on the free numbers, all
coefficients vanish. -/
private theorem coeff_zero_uni
    (U : UnitForm_uni σ σ' N) {z α β : hid → ℝ}
    (hz : ∀ j, z j ≠ 0) (h : ∀ y y' : hid → N,
      ∑ j, ((U.Q₀ (z j, y j) + U.Q₁ (z j, y j)) * α j + U.R (z j, y j) * β j)
        = ∑ j, ((U.Q₀ (z j, y' j) + U.Q₁ (z j, y' j)) * α j + U.R (z j, y' j) * β j)) (j : hid) :
    α j = 0 ∧ β j = 0 := by
  classical
  refine U.indep (z j) (hz j) (α j) (β j) fun u u' => ?_
  -- the numbers `u` and `u'` at the unit `j`, and `0` at the others
  have h1 := h (Function.update 0 j u) (Function.update 0 j u')
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
  rw [Finset.sum_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
      ← Function.update_of_ne (Finset.ne_of_mem_erase hk) u' (0 : hid → N)]] at h1
  have h2 := add_right_cancel h1
  rwa [Function.update_self, Function.update_self] at h2

omit [Fintype T] in
/-- **(U) for the row of a token:** if it does not depend on the free numbers, the coefficients of
`ρ'_j` and `ρ_j` vanish. -/
private theorem row_zero_uni (U : UnitForm_uni σ σ' N) (G E : Matrix d hid ℝ) (c : ℝ)
    (W : Matrix hid d ℝ) (v : Matrix T d ℝ) (t : T)
    (x : Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ) (hz : ∀ j, (v * G) t j ≠ 0)
    (h : ∀ y y' : T → hid → N,
      (units_uni (numM_uni U.Q₀ G (v, y)) (valM_uni c E v) (numM_uni U.R G (v, y)) W x
        + units_uni (numM_uni U.Q₁ G (v, y)) (valM_uni c E v) 0 W x) t
      = (units_uni (numM_uni U.Q₀ G (v, y')) (valM_uni c E v) (numM_uni U.R G (v, y')) W x
        + units_uni (numM_uni U.Q₁ G (v, y')) (valM_uni c E v) 0 W x) t) (j : hid) (i : d) :
    x.1 t j * valM_uni c E v t j * W j i = 0
      ∧ x.2.1 t j * W j i + valM_uni c E v t j * x.2.2 j i = 0 := by
  refine coeff_zero_uni U (z := fun j => (v * G) t j)
    (α := fun j => x.1 t j * valM_uni c E v t j * W j i)
    (β := fun j => x.2.1 t j * W j i + valM_uni c E v t j * x.2.2 j i) hz (fun y y' => ?_) j
  have h1 := congrFun (h (fun _ => y) fun _ => y') i
  have h2 : ∀ y : hid → N,
      (units_uni (numM_uni U.Q₀ G (v, fun _ => y)) (valM_uni c E v)
          (numM_uni U.R G (v, fun _ => y)) W x
        + units_uni (numM_uni U.Q₁ G (v, fun _ => y)) (valM_uni c E v) 0 W x) t i
      = ∑ j, ((U.Q₀ ((v * G) t j, y j) + U.Q₁ ((v * G) t j, y j))
          * (x.1 t j * valM_uni c E v t j * W j i) + U.R ((v * G) t j, y j)
          * (x.2.1 t j * W j i + valM_uni c E v t j * x.2.2 j i)) := fun y => by
    rw [Matrix.add_apply, units_apply_uni, units_apply_uni, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [numM_uni, Matrix.of_apply, Matrix.zero_apply]
    ring
  rw [h2, h2] at h1
  exact h1

/-! ### Generic rows -/

omit [Fintype d] in
/-- An analytic function that vanishes at generic points vanishes. -/
private theorem eq_zero_of_generic_uni {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Prop} (hP : Generically P) {F : E → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ)
    (h : ∀ x, P x → F x = 0) (x : E) : F x = 0 := by
  by_contra hx
  have h1 : Generically fun x => F x ≠ 0 := ⟨F, hF, ⟨x, hx⟩, fun _ h => h⟩
  obtain ⟨y, hy1, hy2⟩ := (hP.and h1).exists_mem
  exact hy2 (h y hy1)

omit [Fintype hid] in
/-- The number `a g_j` is analytic in the row `a`. -/
private theorem analyticOnNhd_row_uni (G : Matrix d hid ℝ) (j : hid) :
    AnalyticOnNhd ℝ (fun a : d → ℝ => (a ᵥ* G) j) Set.univ :=
  analyticOnNhd_lin_uni (LinearMap.proj j ∘ₗ G.vecMulLinear)

/-- For generic rows `a` all numbers `a g_j` and `c + a e_j` are not zero. -/
private theorem generic_row_uni {G E : Matrix d hid ℝ} {c : ℝ}
    (hg : ∀ j, ∃ a : d → ℝ, (a ᵥ* G) j ≠ 0) (he : ∀ j, ∃ a : d → ℝ, c + (a ᵥ* E) j ≠ 0) :
    Generically fun a : d → ℝ => ∀ j, (a ᵥ* G) j ≠ 0 ∧ c + (a ᵥ* E) j ≠ 0 :=
  Generically.all fun j => Generically.and
    ⟨_, analyticOnNhd_row_uni G j, hg j, fun _ h => h⟩
    ⟨_, analyticOnNhd_const.add (analyticOnNhd_row_uni E j), he j, fun _ h => h⟩

/-! ### Analyticity at free numbers -/

/-- The sum over the hidden units is analytic if its parts are. -/
private theorem analyticOnNhd_units_uni {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q Z R a b : E → Matrix T hid ℝ} (W W' : Matrix hid d ℝ)
    (hQ : ∀ t j, AnalyticOnNhd ℝ (fun x => Q x t j) Set.univ)
    (hZ : ∀ t j, AnalyticOnNhd ℝ (fun x => Z x t j) Set.univ)
    (hR : ∀ t j, AnalyticOnNhd ℝ (fun x => R x t j) Set.univ)
    (ha : ∀ t j, AnalyticOnNhd ℝ (fun x => a x t j) Set.univ)
    (hb : ∀ t j, AnalyticOnNhd ℝ (fun x => b x t j) Set.univ) :
    AnalyticOnNhd ℝ (fun x => units_uni (Q x) (Z x) (R x) W (a x, b x, W')) Set.univ := by
  refine analyticOnNhd_matrix_uni fun t i => ?_
  simp only [units_apply_uni]
  exact Finset.analyticOnNhd_fun_sum _ fun j _ =>
    ((((hQ t j).mul (ha t j)).mul (hZ t j)).mul analyticOnNhd_const).add
      ((hR t j).mul (((hb t j).mul analyticOnNhd_const).add ((hZ t j).mul analyticOnNhd_const)))

/-- What the hidden units read is analytic in the input. -/
private theorem analyticOnNhd_read_uni (M : Matrix d hid ℝ) (t : T) (j : hid) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (T → hid → N) => (x.1 * M) t j) Set.univ :=
  analyticOnNhd_mul_uni (f := fun x : Matrix T d ℝ × (T → hid → N) => x.1) (g := fun _ => M)
    (fun t i => (analyticOnNhd_entry_uni t i).comp analyticOnNhd_fst (Set.mapsTo_univ _ _))
    (fun _ _ => analyticOnNhd_const) t j

/-- The values of the hidden units are analytic in the input. -/
private theorem analyticOnNhd_valM_uni (c : ℝ) (E : Matrix d hid ℝ) (t : T) (j : hid) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (T → hid → N) => valM_uni c E x.1 t j) Set.univ :=
  analyticOnNhd_const.add (analyticOnNhd_read_uni E t j)

/-- Analytic functions of `z_tj` and of the free numbers. -/
private theorem analyticOnNhd_numM_uni {F : ℝ × N → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ)
    (G : Matrix d hid ℝ) (t : T) (j : hid) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (T → hid → N) => numM_uni F G x t j) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (T → hid → N) => x.2 t j) Set.univ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : hid => N) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => hid → N) t).comp
        (ContinuousLinearMap.snd ℝ (Matrix T d ℝ) (T → hid → N)))).analyticOnNhd _
  exact hF.comp ((analyticOnNhd_read_uni G t j).prod h1) (Set.mapsTo_univ _ _)

/-! ### The free form -/

/-- **Good weights:** the matrix of the columns `g_j` has the rank `d`; `g_j ≠ 0`; the value `c + a
e_j` does not vanish for all `a`; the rows `ω_j` are not zero and span `ℝ^d`; the numbers are free
near the states whose rows are positive multiples of `e₀`; and a space of directions with `ġ_j = 0`
and `(a ė_j) ω_j + (c + a e_j) ω̇_j = 0` for all rows `a` has at most the dimension `sym`. -/
private structure Good_uni (T : Type) [Fintype T] (U : UnitForm_uni σ σ' N)
    (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (c : ℝ) (q : In × Matrix hid d ℝ) (e₀ : d → ℝ) (sym : ℕ) :
    Prop where
  read_inj : ∀ p : d → ℝ, p ᵥ* γ q.1 = 0 → p = 0
  read_ne : ∀ j, ∃ a : d → ℝ, (a ᵥ* γ q.1) j ≠ 0
  value_ne : ∀ j, ∃ a : d → ℝ, c + (a ᵥ* ε q.1) j ≠ 0
  write_ne : ∀ j, q.2 j ≠ 0
  write_span : Submodule.span ℝ (Set.range fun j => q.2 j) = ⊤
  free : ∀ m : T → ℝ, (∀ t, 0 < m t) → ∃ O ∈ 𝓝 (Matrix.of fun t => m t • e₀ : Matrix T d ℝ),
    FreeOn O fun lam v t j => U.κ (lam * (v * γ q.1) t j)
  flat : ∀ V : Submodule ℝ (In × Matrix hid d ℝ), (∀ η ∈ V, γ η.1 = 0 ∧ ∀ (a : d → ℝ) j i,
    (a ᵥ* ε η.1) j * q.2 j i + (c + (a ᵥ* ε q.1) j) * η.2 j i = 0) → Module.finrank ℝ V ≤ sym

section FreeForm

variable (U : UnitForm_uni σ σ' N) (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (c : ℝ)
  (q : In × Matrix hid d ℝ)

/-- The derivative at free numbers `x = (v, y)` is `Pl_uni₀ + λ Pl_uni₁`; this is the first part. -/
private def Pl_uni₀ (x : Matrix T d ℝ × (T → hid → N)) :
    (Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix T d ℝ :=
  units_uni (numM_uni U.Q₀ (γ q.1) x) (valM_uni c (ε q.1) x.1) (numM_uni U.R (γ q.1) x) q.2

/-- The part of the derivative at free numbers with the factor `λ`. -/
private def Pl_uni₁ (x : Matrix T d ℝ × (T → hid → N)) :
    (Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix T d ℝ :=
  units_uni (numM_uni U.Q₁ (γ q.1) x) (valM_uni c (ε q.1) x.1) 0 q.2

/-- The output at free numbers. -/
private def out_uni (x : Matrix T d ℝ × (T → hid → N)) : Matrix T d ℝ :=
  units_uni 0 (valM_uni c (ε q.1) x.1) (numM_uni U.R (γ q.1) x) q.2 (0, 0, q.2)

omit [Fintype T] [FiniteDimensional ℝ In] in
/-- Row `t` of the output at free numbers is `∑_j ρ_j z'_j ω_j`. -/
private theorem out_apply_uni (x : Matrix T d ℝ × (T → hid → N)) (t : T) :
    out_uni U γ ε c q x t
      = ∑ j, (U.R ((x.1 * γ q.1) t j, x.2 t j) * (c + (x.1 * ε q.1) t j)) • q.2 j := by
  funext i
  rw [Finset.sum_apply]
  refine (units_apply_uni _ _ _ _ _ t i).trans (Finset.sum_congr rfl fun j _ => ?_)
  simp only [numM_uni, valM_uni, Matrix.of_apply, Matrix.zero_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype T] [FiniteDimensional ℝ In] in
/-- The output is `P₀ + P₁` on the direction that moves the write along itself. -/
private theorem Pl_write_uni (x : Matrix T d ℝ × (T → hid → N)) (r : ℝ) :
    Pl_uni₀ U γ ε c q x (0, 0, r • q.2) + Pl_uni₁ U γ ε c q x (0, 0, r • q.2)
      = r • out_uni U γ ε c q x := by
  ext t i
  rw [Matrix.add_apply, Matrix.smul_apply, Pl_uni₀, Pl_uni₁, out_uni, units_apply_uni,
    units_apply_uni, units_apply_uni, ← Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable {γ ε c q} {e₀ : d → ℝ} {sym : ℕ}

omit [FiniteDimensional ℝ In] in
/-- **The step "Hidden units":** where all `z_j` and `z'_j` are not zero, a combination in the row
of the token `t` that does not depend on the free numbers has `a_j = 0` and `b_j ω_j + z'_j ω̇_j =
0`. -/
private theorem Good_uni.row_zero (hq : Good_uni T U γ ε c q e₀ sym) (v : Matrix T d ℝ) (t : T)
    (hv : ∀ j, (v * γ q.1) t j ≠ 0 ∧ c + (v * ε q.1) t j ≠ 0)
    (x : Matrix T hid ℝ × Matrix T hid ℝ × Matrix hid d ℝ)
    (h : ∀ y y' : T → hid → N, (Pl_uni₀ U γ ε c q (v, y) x + Pl_uni₁ U γ ε c q (v, y) x) t
      = (Pl_uni₀ U γ ε c q (v, y') x + Pl_uni₁ U γ ε c q (v, y') x) t) (j : hid) :
    x.1 t j = 0 ∧ ∀ i, x.2.1 t j * q.2 j i + (c + (v * ε q.1) t j) * x.2.2 j i = 0 := by
  have h1 := row_zero_uni U (γ q.1) (ε q.1) c q.2 v t x (fun j => (hv j).1) h j
  refine ⟨?_, fun i => (h1 i).2⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hq.write_ne j)
  have h2 := (mul_eq_zero.1 (h1 i).1).resolve_right hi
  exact (mul_eq_zero.1 h2).resolve_right (hv j).2

/-- The numbers of the layer at the scale `λ`. -/
private def num_uni (G : Matrix d hid ℝ) (lam : ℝ) (v : Matrix T d ℝ) : T → hid → N :=
  fun t j => U.κ (lam * (v * G) t j)

/-- The weights at the scale `λ`. -/
private def scale_uni (sc : ℝ → In →ₗ[ℝ] In) (lam : ℝ) :
    In × Matrix hid d ℝ →ₗ[ℝ] In × Matrix hid d ℝ :=
  LinearMap.prodMap (sc lam) (U.s lam • LinearMap.id)

variable {sc : ℝ → In →ₗ[ℝ] In}

omit [Fintype T] [FiniteDimensional ℝ In] in
/-- The coefficients at the scale `λ`. -/
private theorem units_scale_uni (hγ : ∀ lam R, γ (sc lam R) = lam • γ R)
    (hε : ∀ lam R, ε (sc lam R) = ε R) {lam : ℝ} (hl : 0 < lam) (v : Matrix T d ℝ)
    (a b : Matrix T hid ℝ) (W' : Matrix hid d ℝ) :
    units_uni (Matrix.of fun t j => σ' ((v * γ (scale_uni U sc lam q).1) t j))
        (Matrix.of fun t j => c + (v * ε (scale_uni U sc lam q).1) t j)
        (Matrix.of fun t j => σ ((v * γ (scale_uni U sc lam q).1) t j)) (scale_uni U sc lam q).2
        (lam • a, b, U.s lam • W')
      = Pl_uni₀ U γ ε c q (v, num_uni U (γ q.1) lam v) (a, b, W')
        + lam • Pl_uni₁ U γ ε c q (v, num_uni U (γ q.1) lam v) (a, b, W') := by
  have e1 : γ (scale_uni U sc lam q).1 = lam • γ q.1 := hγ lam q.1
  have e2 : ε (scale_uni U sc lam q).1 = ε q.1 := hε lam q.1
  have e3 : (scale_uni U sc lam q).2 = U.s lam • q.2 := rfl
  ext t i
  rw [e1, e2, e3, Matrix.add_apply, Matrix.smul_apply, Pl_uni₀, Pl_uni₁, units_apply_uni,
    units_apply_uni, units_apply_uni, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [numM_uni, valM_uni, num_uni, Matrix.of_apply, Matrix.zero_apply, Matrix.smul_apply,
    Matrix.mul_smul, smul_eq_mul]
  have h1 := U.value lam hl ((v * γ q.1) t j)
  have h2 := U.deriv lam hl ((v * γ q.1) t j)
  linear_combination (a t j * (c + (v * ε q.1) t j) * q.2 j i) * h2
    + (b t j * q.2 j i + (c + (v * ε q.1) t j) * W' j i) * h1

omit [Fintype T] in
/-- The output at the scale `λ`. -/
private theorem out_scale_uni (hγ : ∀ lam R, γ (sc lam R) = lam • γ R)
    (hε : ∀ lam R, ε (sc lam R) = ε R) {lam : ℝ} (hl : 0 < lam) (v : Matrix T d ℝ) :
    (unitLayer_uni T σ γ ε c).out (scale_uni U sc lam q) v
      = out_uni U γ ε c q (v, num_uni U (γ q.1) lam v) := by
  have e1 : γ (scale_uni U sc lam q).1 = lam • γ q.1 := hγ lam q.1
  have e2 : ε (scale_uni U sc lam q).1 = ε q.1 := hε lam q.1
  ext t i
  rw [out_apply_uni]
  show ((Matrix.of fun t j => σ ((v * γ (scale_uni U sc lam q).1) t j)
    * (c + (v * ε (scale_uni U sc lam q).1) t j)) * (U.s lam • q.2)) t i = _
  rw [e1, e2, Matrix.mul_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [num_uni, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, smul_eq_mul,
    Pi.smul_apply]
  linear_combination ((c + (v * ε q.1) t j) * q.2 j i) * U.value lam hl ((v * γ q.1) t j)

/-- The derivative in the weights at the scale `λ`. -/
private theorem fderiv_weights_scale_uni (hγ : ∀ lam R, γ (sc lam R) = lam • γ R)
    (hε : ∀ lam R, ε (sc lam R) = ε R) {lam : ℝ} (hl : 0 < lam) (v : Matrix T d ℝ)
    (η : In × Matrix hid d ℝ) :
    fderiv ℝ (fun q' => (unitLayer_uni T σ γ ε c).out q' v) (scale_uni U sc lam q)
        (scale_uni U sc lam η)
      = Pl_uni₀ U γ ε c q (v, num_uni U (γ q.1) lam v) (wtDir_uni γ ε v η)
        + lam • Pl_uni₁ U γ ε c q (v, num_uni U (γ q.1) lam v) (wtDir_uni γ ε v η) := by
  refine (fderiv_weights_uni U.analytic_σ U.hasDerivAt γ ε c _ _ v).trans ?_
  have e1 : wtDir_uni γ ε v (scale_uni U sc lam η)
      = (lam • (v * γ η.1), v * ε η.1, U.s lam • η.2) := by
    show (v * γ (sc lam η.1), v * ε (sc lam η.1), U.s lam • η.2) = _
    rw [hγ, hε, Matrix.mul_smul]
  rw [e1]
  exact units_scale_uni U hγ hε hl v _ _ _

/-- The derivative in the input at the scale `λ`. -/
private theorem fderiv_input_scale_uni (hγ : ∀ lam R, γ (sc lam R) = lam • γ R)
    (hε : ∀ lam R, ε (sc lam R) = ε R) {lam : ℝ} (hl : 0 < lam) (v p : Matrix T d ℝ) :
    fderiv ℝ ((unitLayer_uni T σ γ ε c).out (scale_uni U sc lam q)) v p
      = Pl_uni₀ U γ ε c q (v, num_uni U (γ q.1) lam v) (inDir_uni (γ q.1) (ε q.1) p)
        + lam • Pl_uni₁ U γ ε c q (v, num_uni U (γ q.1) lam v)
          (inDir_uni (γ q.1) (ε q.1) p) := by
  refine (fderiv_input_uni U.analytic_σ U.hasDerivAt γ ε c _ v p).trans ?_
  have e1 : inDir_uni (γ (scale_uni U sc lam q).1) (ε (scale_uni U sc lam q).1) p
      = (lam • (p * γ q.1), p * ε q.1, U.s lam • (0 : Matrix hid d ℝ)) := by
    show (p * γ (sc lam q.1), p * ε (sc lam q.1), (0 : Matrix hid d ℝ)) = _
    rw [hγ, hε, Matrix.mul_smul, smul_zero]
  rw [e1]
  exact units_scale_uni U hγ hε hl v _ _ _

/-- The matrix with all rows equal to `a`. -/
private def rows_uni (T : Type) (a : d → ℝ) : Matrix T d ℝ := Matrix.of fun _ => a

omit [Fintype T] [Fintype hid] in
/-- Every token reads `a g_j`. -/
private theorem rows_mul_uni (a : d → ℝ) (M : Matrix d hid ℝ) (t : T) (j : hid) :
    (rows_uni T a * M) t j = (a ᵥ* M) j := rfl

omit [FiniteDimensional ℝ In] in
/-- **Nothing but the symmetries moves the output at free numbers:** the step "Hidden units", with
all rows of `v` equal to a row `a`. -/
private theorem finrank_flat_uni (hq : Good_uni T U γ ε c q e₀ sym) (t : T)
    (V : Submodule ℝ (In × Matrix hid d ℝ))
    (hV : ∀ η ∈ V, ∀ (v : Matrix T d ℝ) (y y' : T → hid → N),
      Pl_uni₀ U γ ε c q (v, y) (wtDir_uni γ ε v η) + Pl_uni₁ U γ ε c q (v, y) (wtDir_uni γ ε v η)
      = Pl_uni₀ U γ ε c q (v, y') (wtDir_uni γ ε v η)
        + Pl_uni₁ U γ ε c q (v, y') (wtDir_uni γ ε v η)) : Module.finrank ℝ V ≤ sym := by
  classical
  refine hq.flat V fun η hη => ?_
  -- for generic rows `a` the coefficients of `ρ'_j` and `ρ_j` vanish
  have h1 : ∀ a : d → ℝ, (∀ j, (a ᵥ* γ q.1) j ≠ 0 ∧ c + (a ᵥ* ε q.1) j ≠ 0) → ∀ j,
      (a ᵥ* γ η.1) j = 0 ∧ ∀ i, (a ᵥ* ε η.1) j * q.2 j i + (c + (a ᵥ* ε q.1) j) * η.2 j i = 0 :=
    fun a ha j => hq.row_zero U (rows_uni T a) t ha (wtDir_uni γ ε (rows_uni T a) η)
      (fun y y' => congrFun (hV η hη (rows_uni T a) y y') t) j
  -- hence for all rows
  have hgen := generic_row_uni hq.read_ne hq.value_ne
  refine ⟨?_, fun a j i => ?_⟩
  · ext k j
    have h2 := eq_zero_of_generic_uni hgen (analyticOnNhd_row_uni (γ η.1) j)
      (fun a ha => (h1 a ha j).1) (Pi.single k 1)
    rwa [Matrix.single_one_vecMul] at h2
  · exact eq_zero_of_generic_uni hgen
      (F := fun a => (a ᵥ* ε η.1) j * q.2 j i + (c + (a ᵥ* ε q.1) j) * η.2 j i)
      (((analyticOnNhd_row_uni (ε η.1) j).mul analyticOnNhd_const).add
        ((analyticOnNhd_const.add (analyticOnNhd_row_uni (ε q.1) j)).mul analyticOnNhd_const))
      (fun a ha => (h1 a ha j).2 i) a

omit [FiniteDimensional ℝ In] in
/-- **Lemma 10 (What a layer sees)** for a layer of hidden units. -/
private theorem sees_scale_uni [Nonempty hid] (hq : Good_uni T U γ ε c q e₀ sym) (t : T)
    (v : Matrix T d ℝ) (hv : ∀ j, (v * γ q.1) t j ≠ 0 ∧ c + (v * ε q.1) t j ≠ 0)
    (p : Matrix T d ℝ) (ϑ : ℝ) (h : ∀ y y' : T → hid → N,
      (Pl_uni₀ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) p)
        + Pl_uni₁ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) p)) t + ϑ • out_uni U γ ε c q (v, y) t
      = (Pl_uni₀ U γ ε c q (v, y') (inDir_uni (γ q.1) (ε q.1) p)
        + Pl_uni₁ U γ ε c q (v, y') (inDir_uni (γ q.1) (ε q.1) p)) t
        + ϑ • out_uni U γ ε c q (v, y') t) : ϑ = 0 ∧ p t ᵥ* γ q.1 = 0 := by
  -- the direction `(p g_j, p e_j, ϑ ω_j)`
  have h1 : ∀ y : T → hid → N,
      (Pl_uni₀ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) p + (0, 0, ϑ • q.2))
        + Pl_uni₁ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) p + (0, 0, ϑ • q.2))) t
      = (Pl_uni₀ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) p)
        + Pl_uni₁ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) p)) t
        + ϑ • out_uni U γ ε c q (v, y) t := fun y => by
    rw [map_add, map_add, add_add_add_comm, Pl_write_uni]
    rfl
  have h2 := hq.row_zero U v t hv (inDir_uni (γ q.1) (ε q.1) p + (0, 0, ϑ • q.2))
    fun y y' => by rw [h1, h1]; exact h y y'
  -- `p_t g_j = 0` for all `j`, so `p_t = 0`
  have h3 : p t ᵥ* γ q.1 = 0 := funext fun j => by
    have h4 : (p t ᵥ* γ q.1) j + 0 = 0 := (h2 j).1
    rwa [add_zero] at h4
  refine ⟨?_, h3⟩
  -- and `ϑ = 0`
  obtain ⟨j⟩ := ‹Nonempty hid›
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hq.write_ne j)
  have h5 : ((p t ᵥ* ε q.1) j + 0) * q.2 j i + (c + (v * ε q.1) t j) * (0 + ϑ * q.2 j i) = 0 :=
    (h2 j).2 i
  rw [hq.read_inj _ h3, Matrix.zero_vecMul, Pi.zero_apply, zero_add, zero_mul, zero_add,
    zero_add] at h5
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (hv j).2)).resolve_right hi

omit [FiniteDimensional ℝ In] in
/-- **Lemma 11 (What a layer reaches)** for a layer of hidden units: "the differences contain
multiples of all rows `ω_j`". -/
private theorem reaches_uni [DecidableEq T] (hq : Good_uni T U γ ε c q e₀ sym) (t : T)
    (v : Matrix T d ℝ) (hv : ∀ j, (v * γ q.1) t j ≠ 0 ∧ c + (v * ε q.1) t j ≠ 0) :
    Submodule.span ℝ {r : d → ℝ | ∃ v' : Matrix T d ℝ, v' t = v t ∧
      ∃ (y : T → hid → N) (z : hid → N), r = out_uni U γ ε c q (v', Function.update y t z) t
        - out_uni U γ ε c q (v', y) t} = ⊤ := by
  classical
  refine top_le_iff.1 (hq.write_span.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨j, rfl⟩
  -- two numbers of the unit `j` at which it has different values
  obtain ⟨u, u', hu⟩ : ∃ u u', U.R ((v * γ q.1) t j, u) ≠ U.R ((v * γ q.1) t j, u') := by
    by_contra hall
    push Not at hall
    exact one_ne_zero (U.indep _ (hv j).1 0 1 fun y y' => by rw [hall y y']; ring).2
  have h1 : out_uni U γ ε c q (v, Function.update (fun _ => Function.update 0 j u') t
        (Function.update 0 j u)) t - out_uni U γ ε c q (v, fun _ => Function.update 0 j u') t
      = ((U.R ((v * γ q.1) t j, u) - U.R ((v * γ q.1) t j, u')) * (c + (v * ε q.1) t j))
        • q.2 j := by
    rw [out_apply_uni, out_apply_uni, ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single j (fun k _ hk => ?_)
      fun h => absurd (Finset.mem_univ j) h).trans ?_
    · simp only [Function.update_self, Function.update_of_ne hk, sub_self]
    · simp only [Function.update_self]
      rw [← sub_smul, sub_mul]
  exact (Submodule.smul_mem_iff _ (mul_ne_zero (sub_ne_zero.2 hu) (hv j).2)).1
    (Submodule.subset_span ⟨v, rfl, _, _, h1.symm⟩)

omit [Fintype T] [Fintype hid] in
/-- What the hidden units read of the rows `(1 - ‖a‖² / d) a`. -/
private theorem radialDir_mul_uni (a : d → ℝ) (M : Matrix d hid ℝ) (t : T) (j : hid) :
    (radialDir (rows_uni T a) * M) t j = (1 - (a ⬝ᵥ a) / (Fintype.card d : ℝ)) * (a ᵥ* M) j := by
  show (((1 - (a ⬝ᵥ a) / (Fintype.card d : ℝ)) • a) ᵥ* M) j = _
  rw [Matrix.smul_vecMul]
  rfl

omit [FiniteDimensional ℝ In] in
/-- **The step "All `ξ_k` vanish":** "`a ġ_j + ξ_k (1 - ‖a‖² / d) a g_j = 0` for all `a`, and the
part of degree three gives `ξ_k = 0`", here from the rows `a` and `2 a`. -/
private theorem radial_uni [Nonempty hid] (hq : Good_uni T U γ ε c q e₀ sym) (t : T)
    (η : In × Matrix hid d ℝ) (ξ : ℝ) (h : ∀ (v : Matrix T d ℝ) (y y' : T → hid → N),
      Pl_uni₀ U γ ε c q (v, y) (wtDir_uni γ ε v η) + Pl_uni₁ U γ ε c q (v, y) (wtDir_uni γ ε v η)
        + ξ • (Pl_uni₀ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) (radialDir v))
          + Pl_uni₁ U γ ε c q (v, y) (inDir_uni (γ q.1) (ε q.1) (radialDir v)))
      = Pl_uni₀ U γ ε c q (v, y') (wtDir_uni γ ε v η)
        + Pl_uni₁ U γ ε c q (v, y') (wtDir_uni γ ε v η)
        + ξ • (Pl_uni₀ U γ ε c q (v, y') (inDir_uni (γ q.1) (ε q.1) (radialDir v))
          + Pl_uni₁ U γ ε c q (v, y') (inDir_uni (γ q.1) (ε q.1) (radialDir v)))) : ξ = 0 := by
  obtain ⟨j⟩ := ‹Nonempty hid›
  have hgen := generic_row_uni hq.read_ne hq.value_ne
  -- `a ġ_j + ξ (1 - ‖a‖² / d) a g_j = 0` for generic rows `a`, hence for all
  have h1 : ∀ a : d → ℝ, (a ᵥ* γ η.1) j
      + ξ * ((1 - (a ⬝ᵥ a) / (Fintype.card d : ℝ)) * (a ᵥ* γ q.1) j) = 0 := by
    refine eq_zero_of_generic_uni hgen ?_ fun a ha => ?_
    · have h0 : AnalyticOnNhd ℝ (fun a : d → ℝ => (∑ i, a i * a i) * (Fintype.card d : ℝ)⁻¹)
          Set.univ := (Finset.analyticOnNhd_fun_sum _ fun i _ =>
        (analyticOnNhd_lin_uni (LinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i)).mul
          (analyticOnNhd_lin_uni (LinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i))).mul
        analyticOnNhd_const
      exact (analyticOnNhd_row_uni _ j).add (analyticOnNhd_const.mul
        ((analyticOnNhd_const.sub h0).mul (analyticOnNhd_row_uni _ j)))
    · have h2 := (hq.row_zero U (rows_uni T a) t ha (wtDir_uni γ ε (rows_uni T a) η
        + ξ • inDir_uni (γ q.1) (ε q.1) (radialDir (rows_uni T a))) (fun y y' => ?_) j).1
      · have h3 : (a ᵥ* γ η.1) j + ξ * (radialDir (rows_uni T a) * γ q.1) t j = 0 := h2
        rwa [radialDir_mul_uni] at h3
      · have h3 := congrFun (h (rows_uni T a) y y') t
        simp only [map_add, map_smul, smul_add] at h3 ⊢
        rw [add_add_add_comm, h3, add_add_add_comm]
  -- at `a` and `2 a`
  obtain ⟨a, ha⟩ := hgen.exists_mem
  have h2 := h1 a
  have h3 := h1 ((2 : ℝ) • a)
  rw [Matrix.smul_vecMul, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul] at h3
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  have hga := (ha j).1
  have ha0 : a ≠ 0 := fun h0 => hga (by rw [h0, Matrix.zero_vecMul]; rfl)
  have hd : (Fintype.card d : ℝ) ≠ 0 := by
    obtain ⟨i, _⟩ := Function.ne_iff.1 ha0
    exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have h4 : ξ * ((a ⬝ᵥ a) / (Fintype.card d : ℝ) * (a ᵥ* γ q.1) j) = 0 := by
    linear_combination (1 / 3 : ℝ) * h2 - (1 / 6 : ℝ) * h3
  refine (mul_eq_zero.1 h4).resolve_right (mul_ne_zero (div_ne_zero ?_ hd) hga)
  exact fun h5 => ha0 (dotProduct_self_eq_zero.1 h5)

/-- A matrix whose rows are independent has the rank `d`. -/
private theorem rank_eq_uni {G : Matrix d hid ℝ}
    (hG : ∀ p : d → ℝ, p ᵥ* G = 0 → p = 0) : G.rank = Fintype.card d := by
  classical
  have h1 : Function.Injective Gᵀ.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => hG p ?_
    rw [← Matrix.mulVec_transpose]
    exact hp
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj h1,
    Module.finrank_fintype_fun_eq_card]

/-- **The free form of a layer of hidden units.** -/
private noncomputable def freeForm_uni [DecidableEq T] [Nonempty hid] (hd : 2 ≤ Fintype.card d)
    (hq : Good_uni T U γ ε c q e₀ sym) (hγ : ∀ lam R, γ (sc lam R) = lam • γ R)
    (hε : ∀ lam R, ε (sc lam R) = ε R) (hsc : ∀ lam, 0 < lam → Function.Injective (sc lam))
    (t : T) :
    FreeForm (unitLayer_uni T σ γ ε c) q t e₀ sym where
  Y _ := hid → N
  scale := scale_uni U sc
  num := num_uni U (γ q.1)
  o := out_uni U γ ε c q
  P₀ x := Pl_uni₀ U γ ε c q x ∘ₗ wtDir_uni γ ε x.1
  P₁ x := Pl_uni₁ U γ ε c q x ∘ₗ wtDir_uni γ ε x.1
  V₀ x := Pl_uni₀ U γ ε c q x ∘ₗ inDir_uni (γ q.1) (ε q.1)
  V₁ x := Pl_uni₁ U γ ε c q x ∘ₗ inDir_uni (γ q.1) (ε q.1)
  rB := hid
  B := γ q.1
  g v := ∏ j, (v * γ q.1) t j * (c + (v * ε q.1) t j)
  scale_injective lam hl := by
    rintro ⟨R, W⟩ ⟨R', W'⟩ h
    have h1 : (sc lam R, U.s lam • W) = (sc lam R', U.s lam • W') := h
    have h2 := Prod.ext_iff.1 h1
    exact Prod.ext (hsc lam hl h2.1) (smul_right_injective _ (U.s_ne lam hl) h2.2)
  out_eq lam hl v := out_scale_uni U hγ hε hl v
  fderiv_weights lam hl v η := fderiv_weights_scale_uni U hγ hε hl v η
  fderiv_input lam hl v p := fderiv_input_scale_uni U hγ hε hl v p
  analytic_num lam _ v _ := AnalyticAt.pi fun t => AnalyticAt.pi fun j =>
    (U.analytic_κ _ trivial).comp_of_eq (analyticAt_const.fun_mul
      (analyticOnNhd_mul_uni (f := fun v : Matrix T d ℝ => v) (g := fun _ => γ q.1)
        analyticOnNhd_entry_uni (fun _ _ => analyticOnNhd_const) t j v trivial)) rfl
  analytic_o := analyticOnNhd_units_uni (Q := fun _ => 0) (a := fun _ => 0) (b := fun _ => 0) _ _
    (fun _ _ => analyticOnNhd_const) (analyticOnNhd_valM_uni c _)
    (analyticOnNhd_numM_uni U.analytic_R _) (fun _ _ => analyticOnNhd_const)
    fun _ _ => analyticOnNhd_const
  analytic_P₀ η := analyticOnNhd_units_uni _ _ (analyticOnNhd_numM_uni U.analytic_Q₀ _)
    (analyticOnNhd_valM_uni c _) (analyticOnNhd_numM_uni U.analytic_R _)
    (analyticOnNhd_read_uni _) (analyticOnNhd_read_uni _)
  analytic_P₁ η := analyticOnNhd_units_uni (R := fun _ => 0) _ _
    (analyticOnNhd_numM_uni U.analytic_Q₁ _) (analyticOnNhd_valM_uni c _)
    (fun _ _ => analyticOnNhd_const) (analyticOnNhd_read_uni _) (analyticOnNhd_read_uni _)
  analytic_V₀ p := analyticOnNhd_units_uni (a := fun _ => p * γ q.1) (b := fun _ => p * ε q.1) _ _
    (analyticOnNhd_numM_uni U.analytic_Q₀ _) (analyticOnNhd_valM_uni c _)
    (analyticOnNhd_numM_uni U.analytic_R _) (fun _ _ => analyticOnNhd_const)
    fun _ _ => analyticOnNhd_const
  analytic_V₁ p := analyticOnNhd_units_uni (R := fun _ => 0) (a := fun _ => p * γ q.1)
    (b := fun _ => p * ε q.1) _ _ (analyticOnNhd_numM_uni U.analytic_Q₁ _)
    (analyticOnNhd_valM_uni c _) (fun _ _ => analyticOnNhd_const) (fun _ _ => analyticOnNhd_const)
    fun _ _ => analyticOnNhd_const
  free := hq.free
  local_o v y t' z t'' h := by
    rw [out_apply_uni, out_apply_uni]
    simp only [Function.update_of_ne h]
  finrank_flat_le V hV := finrank_flat_uni U hq t V hV
  B_ne_zero h := by
    have h1 := (rank_eq_uni hq.read_inj).symm.trans
      ((congrArg Matrix.rank h).trans Matrix.rank_zero)
    omega
  analytic_g := Finset.analyticOnNhd_fun_prod _ fun j _ =>
    (analyticOnNhd_mul_uni (f := fun v : Matrix T d ℝ => v) (g := fun _ => γ q.1)
      analyticOnNhd_entry_uni (fun _ _ => analyticOnNhd_const) t j).mul (analyticOnNhd_const.add
      (analyticOnNhd_mul_uni (f := fun v : Matrix T d ℝ => v) (g := fun _ => ε q.1)
        analyticOnNhd_entry_uni (fun _ _ => analyticOnNhd_const) t j))
  g_ne_zero := by
    obtain ⟨a, ha⟩ := (generic_row_uni hq.read_ne hq.value_ne).exists_mem
    exact ⟨rows_uni T a, Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (ha j).1 (ha j).2⟩
  sees v hv p _ h := by
    have hv' := fun j => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hv j (Finset.mem_univ j))
    refine (sees_scale_uni U hq t v hv' p 0 fun y y' => ?_).2
    rw [zero_smul, zero_smul, add_zero, add_zero]
    exact h y y'
  reaches v hv := reaches_uni U hq t v fun j =>
    mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hv j (Finset.mem_univ j))
  radial η ξ h := radial_uni U hq t η ξ h

end FreeForm

/-! ### The numbers of `tanh`, SiLU and GELU units -/

/-- **(U) for `tanh`:** `(ρ, ρ') = (ϰ, 1 - ϰ²)`; the rows `ω_j` are not scaled. -/
private noncomputable def tanhForm_uni :
    UnitForm_uni Real.tanh (fun z => 1 - Real.tanh z ^ 2) ℝ where
  κ := Real.tanh
  R p := p.2
  Q₀ _ := 0
  Q₁ p := 1 - p.2 ^ 2
  s _ := 1
  s_ne _ _ := one_ne_zero
  analytic_σ := Skips.analyticOnNhd_tanh
  hasDerivAt := Skips.hasDerivAt_tanh
  analytic_κ := Skips.analyticOnNhd_tanh
  analytic_R := analyticOnNhd_snd
  analytic_Q₀ := analyticOnNhd_const
  analytic_Q₁ := analyticOnNhd_const.sub (analyticOnNhd_snd.pow 2)
  value lam _ z := mul_one _
  deriv lam _ z := by rw [mul_one, zero_add]
  indep z _ α β h := by
    -- the numbers `0`, `1` and `-1`
    have h1 := h 1 (-1)
    have h2 := h 0 1
    dsimp only at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- **(U) for SiLU:** `(ρ, ρ') = (z ϰ, ϰ + z ϰ (1 - ϰ))` with `ϰ = σ(z)`, and `ω_j` goes to `ω_j /
λ`. -/
private noncomputable def siluForm_uni : UnitForm_uni Skips.silu Skips.siluDeriv ℝ where
  κ z := (1 + Real.exp (-z))⁻¹
  R p := p.1 * p.2
  Q₀ p := p.2
  Q₁ p := p.1 * (p.2 * (1 - p.2))
  s lam := lam⁻¹
  s_ne _ hl := inv_ne_zero hl.ne'
  analytic_σ := Skips.analyticOnNhd_silu
  hasDerivAt := Skips.hasDerivAt_silu
  analytic_κ z _ := (analyticAt_const.fun_add (analyticAt_id.fun_neg.rexp')).fun_inv
    (by positivity)
  analytic_R := analyticOnNhd_fst.mul analyticOnNhd_snd
  analytic_Q₀ := analyticOnNhd_snd
  analytic_Q₁ := analyticOnNhd_fst.mul (analyticOnNhd_snd.mul (analyticOnNhd_const.sub
    analyticOnNhd_snd))
  value lam hl z := by
    have h1 : 0 < 1 + Real.exp (-(lam * z)) := by positivity
    simp only [Skips.silu]
    field_simp
  deriv lam hl z := by
    have h1 : 0 < 1 + Real.exp (-(lam * z)) := by positivity
    simp only [Skips.siluDeriv]
    field_simp
    ring
  indep z hz α β h := by
    -- the numbers `0`, `1` and `2`
    have h1 := h 1 0
    have h2 := h 2 0
    dsimp only at h1 h2
    have h3 : z * α = 0 := by linear_combination h1 - (1 / 2 : ℝ) * h2
    have hα := (mul_eq_zero.1 h3).resolve_left hz
    have h4 : z * β = 0 := by rw [hα] at h1; linear_combination h1
    exact ⟨hα, (mul_eq_zero.1 h4).resolve_left hz⟩

/-- **(U) for GELU:** `(ρ, ρ') = (z ϰ, ϰ + z ϰ')` with `ϰ = Φ(z)`, `ϰ' = φ(z)`, and `ω_j` goes to
`ω_j / λ`. -/
private noncomputable def geluForm_uni : UnitForm_uni Skips.gelu Skips.geluDeriv (ℝ × ℝ) where
  κ z := (Skips.gaussCdf z, Skips.gaussPdf z)
  R p := p.1 * p.2.1
  Q₀ p := p.2.1
  Q₁ p := p.1 * p.2.2
  s lam := lam⁻¹
  s_ne _ hl := inv_ne_zero hl.ne'
  analytic_σ := Skips.analyticOnNhd_gelu
  hasDerivAt := Skips.hasDerivAt_gelu
  analytic_κ := Skips.analyticOnNhd_gaussCdf.prod Skips.analyticOnNhd_gaussPdf
  analytic_R := analyticOnNhd_fst.mul fun p _ => analyticAt_fst.fun_comp analyticAt_snd
  analytic_Q₀ := fun p _ => analyticAt_fst.fun_comp analyticAt_snd
  analytic_Q₁ := analyticOnNhd_fst.mul fun p _ => analyticAt_snd.fun_comp analyticAt_snd
  value lam hl z := by
    simp only [Skips.gelu]
    field_simp
  deriv lam hl z := by
    simp only [Skips.geluDeriv]
    field_simp
  indep z hz α β h := by
    -- the numbers `(0, 0)`, `(1, 0)` and `(0, 1)`
    have h1 := h (0, 1) (0, 0)
    have h2 := h (1, 0) (0, 0)
    dsimp only at h1 h2
    have h3 : z * α = 0 := by linear_combination h1
    have hα := (mul_eq_zero.1 h3).resolve_left hz
    have h4 : z * β = 0 := by rw [hα] at h2; linear_combination h2
    exact ⟨hα, (mul_eq_zero.1 h4).resolve_left hz⟩

/-! ### The numbers are free -/

/-- Free numbers stay free under a linear map of the numbers that is onto. -/
private theorem FreeOn.map_uni {X Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {O : Set X} {wf : ℝ → X → Y} (h : FreeOn O wf) (e : Y →L[ℝ] Y')
    (he : Function.Surjective e) : FreeOn O fun lam x => e (wf lam x) := by
  rintro m P hP hPO S ψ hψ hz a ha ⟨x, y⟩ hp
  choose y₀ hy₀ using fun i => he (y i)
  let l : (Fin m → X) × (Fin m → Y) →L[ℝ] (Fin m → X) × (Fin m → Y') :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.pi fun i => e.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y) i)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have h1 := h m P hP hPO S (fun a p => ψ a (l p))
    (fun b hb p hp => (hψ b hb (l p) ⟨hp.1, trivial⟩).comp_of_eq (l.analyticAt p) rfl)
    (fun x hx => hz x hx) a ha (x, y₀) ⟨hp.1, trivial⟩
  have h2 : l (x, y₀) = (x, y) := Prod.ext rfl (funext hy₀)
  rwa [h2] at h1

/-- Near a state with rows `m_t e₀`, `m_t > 0`, all hidden units read numbers above some `δ > 0`. -/
private theorem exists_nhds_uni [Nonempty T] [Nonempty hid] {G : Matrix d hid ℝ} {e₀ : d → ℝ}
    (hG : ∀ j, 0 < (e₀ ᵥ* G) j) {m : T → ℝ} (hm : ∀ t, 0 < m t) : ∃ δ : ℝ, 0 < δ ∧
      {h : Matrix T d ℝ | ∀ t j, δ ≤ (h * G) t j} ∈ 𝓝 (Matrix.of fun t => m t • e₀) := by
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min fun p : T × hid => m p.1 * (e₀ ᵥ* G) p.2
  have hpos := mul_pos (hm p₀.1) (hG p₀.2)
  refine ⟨m p₀.1 * (e₀ ᵥ* G) p₀.2 / 2, half_pos hpos, ?_⟩
  refine eventually_all.2 fun t => eventually_all.2 fun j => ?_
  have h1 : ContinuousAt (fun h : Matrix T d ℝ => (h * G) t j) (Matrix.of fun t => m t • e₀) :=
    (analyticOnNhd_mul_uni (f := fun v : Matrix T d ℝ => v) (g := fun _ => G)
      analyticOnNhd_entry_uni (fun _ _ => analyticOnNhd_const) t j _ trivial).continuousAt
  refine (h1.eventually (lt_mem_nhds ?_)).mono fun h hh => le_of_lt hh
  have h2 : ((Matrix.of fun t => m t • e₀ : Matrix T d ℝ) * G) t j = m t * (e₀ ᵥ* G) j := by
    show ((m t • e₀) ᵥ* G) j = _
    rw [Matrix.smul_vecMul]
    rfl
  exact ((half_lt_self hpos).trans_le (hp₀ (t, j))).trans_eq h2.symm

/-- **The numbers are free near the states with rows `m_t e₀`,** if they are a free family on every
open set of states at which the hidden units read numbers above some `δ > 0`. -/
private theorem exists_freeOn_uni [Nonempty T] [Nonempty d] [Nonempty hid] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Matrix d hid ℝ} {e₀ : d → ℝ}
    (hG : ∀ j, 0 < (e₀ ᵥ* G) j) (wf : ℝ → Matrix T d ℝ → Y) {W : Set Y} (hW : IsOpen W)
    (hWne : W.Nonempty)
    (h : ∀ δ : ℝ, 0 < δ → ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      (∀ h ∈ B, ∀ t j, δ ≤ (h * G) t j) → Skips.FreeFamily B W wf) (m : T → ℝ)
    (hm : ∀ t, 0 < m t) :
    ∃ O ∈ 𝓝 (Matrix.of fun t => m t • e₀ : Matrix T d ℝ), FreeOn O wf := by
  obtain ⟨δ, hδ, hO⟩ := exists_nhds_uni (T := T) hG hm
  have : Nontrivial (Matrix T d ℝ) := inferInstanceAs (Nontrivial (T → d → ℝ))
  refine ⟨_, hO, freeOn_of_freeFamily hW hWne fun B hB hBO => h δ hδ B hB (fun k hk t h0 => ?_)
    fun k hk => hBO hk⟩
  -- a row at which the hidden units read positive numbers is not zero
  obtain ⟨j⟩ := ‹Nonempty hid›
  have h1 : δ ≤ (k t ᵥ* G) j := hBO hk t j
  rw [h0, Matrix.zero_vecMul] at h1
  exact absurd h1 (not_le.2 hδ)

/-! ### The weights -/

/-- **The reads:** almost all of them have a given generic property, and some have the rank `d` and
satisfy `e₀ g_j > 0` for all `j`. -/
private theorem exists_read_uni {P : (d → hid → ℝ) → Prop} (hP : ∀ᵐ G : d → hid → ℝ, P G)
    (hw : Fintype.card d ≤ Fintype.card hid) {e₀ : d → ℝ} (he : e₀ ≠ 0) :
    ∃ G : Matrix d hid ℝ, P G ∧ (∀ p : d → ℝ, p ᵥ* G = 0 → p = 0) ∧ ∀ j, 0 < (e₀ ᵥ* G) j := by
  classical
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hw
  -- the determinant of `d` columns does not vanish
  have hent : ∀ (i : d) (j : hid), AnalyticOnNhd ℝ (fun G : d → hid → ℝ => G i j) Set.univ :=
    fun i j => analyticOnNhd_entry_uni (T := d) (d := hid) i j
  have hdet : AnalyticOnNhd ℝ (fun G : d → hid → ℝ => (Matrix.of fun i k => G i (ι k)).det)
      Set.univ := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun π _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hent _ _)
  have h1 : ∀ᵐ G : d → hid → ℝ, (Matrix.of fun i k => G i (ι k)).det ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp only [not_not]
    refine Skips.measure_zeroSet_of_analytic _ hdet ⟨fun i j => if ι i = j then 1 else 0, ?_⟩
    have h2 : (Matrix.of fun i k => if ι i = ι k then (1 : ℝ) else 0) = 1 := by
      ext i k
      simp only [Matrix.of_apply, Matrix.one_apply, ι.injective.eq_iff]
    rw [h2, Matrix.det_one]
    exact one_ne_zero
  -- the condition `e₀ g_j > 0` is open, and `g_j = e₀` satisfies it
  have hop : IsOpen {G : d → hid → ℝ | ∀ j, 0 < ∑ i, e₀ i * G i j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      (continuous_finsetSum _ fun i _ => continuous_const.mul
        ((continuous_apply j).comp (continuous_apply i)))
  obtain ⟨G, hG1, hG⟩ := (MeasureTheory.Measure.dense_of_ae (hP.and h1)).exists_mem_open hop
    ⟨fun i _ => e₀ i, fun _ => (Finset.sum_nonneg fun i _ => mul_self_nonneg (e₀ i)).lt_of_ne'
      fun h => he (dotProduct_self_eq_zero.1 h)⟩
  refine ⟨G, hG1.1, fun p hp => ?_, hG⟩
  refine Matrix.eq_zero_of_vecMul_eq_zero hG1.2 (funext fun k => ?_)
  exact congrFun hp (ι k)

/-- **The writes:** rows `ω_j` that are standard basis vectors, every one of them for some `j`. -/
private theorem exists_write_uni (hd : 0 < Fintype.card d)
    (hw : Fintype.card d ≤ Fintype.card hid) : ∃ (W : Matrix hid d ℝ) (f : hid → d),
      (∀ j, W j (f j) = 1) ∧ Submodule.span ℝ (Set.range fun j => W j) = ⊤ := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 hd
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hw
  refine ⟨fun j => Pi.single (Function.invFun ι j) 1, Function.invFun ι,
    fun j => Pi.single_eq_same _ _, top_le_iff.1 ?_⟩
  rw [← (Pi.basisFun ℝ d).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, rfl⟩ := Function.invFun_surjective ι.injective i
  exact ⟨j, (Pi.basisFun_apply ℝ d _).symm⟩

/-- An MLP layer is of the common form, with the value `1`. -/
private theorem mlpLayer_eq_uni (T d : Type) [Fintype d] (σ : ℝ → ℝ) (hid : Type) [Fintype hid] :
    mlpLayer T d σ hid = unitLayer_uni T (d := d) (hid := hid) σ LinearMap.id 0 1 := by
  have h : (fun (G : Matrix d hid ℝ) (v : Matrix T d ℝ) =>
      (Matrix.of fun t j => σ ((v * G) t j) : Matrix T hid ℝ))
      = fun G v => Matrix.of fun t j => σ ((v * G) t j) * (1 + (v * (0 : Matrix d hid ℝ)) t j) := by
    funext G v
    ext t j
    simp only [Matrix.of_apply, Matrix.mul_zero, Matrix.zero_apply, add_zero, mul_one]
  exact congrArg (fun f => LayerSpec.mk (Matrix d hid ℝ) hid f) h

/-- A gated layer is of the common form, with the value `v e_j`. -/
private theorem gatedLayer_eq_uni (T d : Type) [Fintype d] (σ : ℝ → ℝ) (hid : Type)
    [Fintype hid] : gatedLayer T d σ hid = unitLayer_uni T (d := d) (hid := hid) σ
      (LinearMap.fst ℝ (Matrix d hid ℝ) (Matrix d hid ℝ))
      (LinearMap.snd ℝ (Matrix d hid ℝ) (Matrix d hid ℝ)) 0 := by
  have h : (fun (R : Matrix d hid ℝ × Matrix d hid ℝ) (v : Matrix T d ℝ) =>
      (Matrix.of fun t j => σ ((v * R.1) t j) * (v * R.2) t j : Matrix T hid ℝ))
      = fun R v => Matrix.of fun t j => σ ((v * R.1) t j) * (0 + (v * R.2) t j) := by
    funext R v
    ext t j
    simp only [Matrix.of_apply, zero_add]
  exact congrArg (fun f => LayerSpec.mk (Matrix d hid ℝ × Matrix d hid ℝ) hid f) h

/-- The numbers of almost all reads are free near the states with rows `m_t e₀`, if `e₀ g_j > 0`. -/
private def FreeReads_uni (T : Type) [Fintype T] (κ : ℝ → N) (e₀ : d → ℝ) (G : d → hid → ℝ) :
    Prop :=
  (∀ j, 0 < (e₀ ᵥ* Matrix.of G) j) → ∀ m : T → ℝ, (∀ t, 0 < m t) →
    ∃ O ∈ 𝓝 (Matrix.of fun t => m t • e₀ : Matrix T d ℝ),
      FreeOn O fun lam v t j => κ (lam * (v * Matrix.of G) t j)

/-- **The free form of a layer without gates:** no direction is left at free numbers. -/
private theorem exists_freeForm_mlp_uni [DecidableEq T] (U : UnitForm_uni σ σ' N)
    (hd : 2 ≤ Fintype.card d) (hw : Fintype.card d ≤ Fintype.card hid) (t : T) {e₀ : d → ℝ}
    (he : e₀ ≠ 0) (hfree : ∀ᵐ G : d → hid → ℝ, FreeReads_uni T U.κ e₀ G) :
    ∃ q, Nonempty (FreeForm (mlpLayer T d σ hid) q t e₀ 0) := by
  have : Nonempty hid := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨G, hG, hinj, hpos⟩ := exists_read_uni hfree hw he
  obtain ⟨W, f, hWf, hW⟩ := exists_write_uni (by omega) hw
  rw [mlpLayer_eq_uni]
  refine ⟨(G, W), ⟨freeForm_uni U (sc := fun lam => lam • LinearMap.id) hd ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun lam hl => smul_right_injective _ hl.ne') t⟩⟩
  refine ⟨hinj, fun j => ⟨e₀, (hpos j).ne'⟩, fun j => ⟨0, ?_⟩, fun j h0 => ?_, hW, hG hpos,
    fun V hV => ?_⟩
  · rw [Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    exact one_ne_zero
  · have h1 : W j (f j) = 0 := congrFun h0 (f j)
    rw [hWf] at h1
    exact one_ne_zero h1
  -- `ġ_j = 0` and `ω̇_j = 0`
  · have h1 : V = ⊥ := (Submodule.eq_bot_iff V).2 fun η hη => by
      refine Prod.ext (hV η hη).1 ?_
      ext j i
      have h2 : ((0 : d → ℝ) ᵥ* (0 : Matrix d hid ℝ)) j * W j i
          + (1 + ((0 : d → ℝ) ᵥ* (0 : Matrix d hid ℝ)) j) * η.2 j i = 0 := (hV η hη).2 0 j i
      rwa [Matrix.zero_vecMul, Pi.zero_apply, zero_mul, zero_add, add_zero, one_mul] at h2
    rw [h1, finrank_bot]

/-- **The free form of a gated layer:** at free numbers one direction is left for every hidden unit.
-/
private theorem exists_freeForm_gated_uni [DecidableEq T] (U : UnitForm_uni σ σ' N)
    (hd : 2 ≤ Fintype.card d) (hw : Fintype.card d ≤ Fintype.card hid) (t : T) {e₀ : d → ℝ}
    (he : e₀ ≠ 0) (hfree : ∀ᵐ G : d → hid → ℝ, FreeReads_uni T U.κ e₀ G) :
    ∃ q, Nonempty (FreeForm (gatedLayer T d σ hid) q t e₀ (Fintype.card hid)) := by
  classical
  have : Nonempty hid := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨k₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨G, hG, hinj, hpos⟩ := exists_read_uni hfree hw he
  obtain ⟨W, f, hWf, hW⟩ := exists_write_uni (by omega) hw
  rw [gatedLayer_eq_uni]
  -- all entries of the columns `e_j` are `1`
  let E : Matrix d hid ℝ := Matrix.of fun _ _ => 1
  have hE : ∀ (k : d) (M : Matrix d hid ℝ) j, ((Pi.single k 1 : d → ℝ) ᵥ* M) j = M k j :=
    fun k M j => congrFun (Matrix.single_one_vecMul k M) j
  refine ⟨((G, E), W), ⟨freeForm_uni U (sc := fun lam => LinearMap.prodMap (lam • LinearMap.id)
    LinearMap.id) hd ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun lam hl => ?_) t⟩⟩
  swap
  · rintro ⟨A, B⟩ ⟨A', B'⟩ h
    have h1 : (lam • A, B) = (lam • A', B') := h
    exact Prod.ext (smul_right_injective _ hl.ne' (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  refine ⟨hinj, fun j => ⟨e₀, (hpos j).ne'⟩, fun j => ⟨Pi.single k₀ 1, ?_⟩, fun j h0 => ?_, hW,
    hG hpos, fun V hV => ?_⟩
  · show 0 + ((Pi.single k₀ 1 : d → ℝ) ᵥ* E) j ≠ 0
    rw [hE, zero_add]
    exact one_ne_zero
  · have h1 : W j (f j) = 0 := congrFun h0 (f j)
    rw [hWf] at h1
    exact one_ne_zero h1
  -- `ġ_j = 0` and `ė_j ω_j = -e_j ω̇_j`: one number for every hidden unit
  · have h1 : ∀ η ∈ V, ∀ k j i, η.1.2 k j * W j i + η.2 j i = 0 := fun η hη k j i => by
      have h2 : ((Pi.single k 1 : d → ℝ) ᵥ* η.1.2) j * W j i
        + (0 + ((Pi.single k 1 : d → ℝ) ᵥ* E) j) * η.2 j i = 0 := (hV η hη).2 (Pi.single k 1) j i
      rw [hE, hE, zero_add] at h2
      rwa [show E k j = 1 from rfl, one_mul] at h2
    let L : V →ₗ[ℝ] hid → ℝ :=
      LinearMap.pi fun j => Matrix.entryLinearMap ℝ ℝ j (f j) ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ V.subtype
    have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun η hη => by
      have h2 : ∀ j, (η : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ).2 j (f j) = 0 :=
        fun j => congrFun hη j
      have h3 : ∀ k j, (η : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ).1.2 k j = 0 :=
        fun k j => by
          have h4 := h1 η η.2 k j (f j)
          rwa [hWf, h2, mul_one, add_zero] at h4
      refine Subtype.ext (Prod.ext (Prod.ext (hV η η.2).1 ?_) ?_)
      · ext k j
        exact h3 k j
      · ext j i
        have h4 := h1 η η.2 k₀ j i
        rwa [h3, zero_mul, zero_add] at h4
    have h2 := LinearMap.finrank_le_finrank_of_injective hL
    rwa [Module.finrank_fintype_fun_eq_card] at h2

/-- The numbers of almost all reads are free, for `tanh`: the columns `g_j` are linearly independent
over `ℚ`. -/
private theorem ae_free_tanh_uni [Nonempty T] [Nonempty hid] (hd : 2 ≤ Fintype.card d)
    (e₀ : d → ℝ) : ∀ᵐ G : d → hid → ℝ, FreeReads_uni T Real.tanh e₀ G := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [Skips.ae_linearIndependent_columns (by omega)] with G hG hpos m hm
  exact exists_freeOn_uni (Y := Matrix T hid ℝ) hpos _ isOpen_univ Set.univ_nonempty
    (fun δ hδ B hB hB0 hBδ => Skips.freeFamily_tanh false hd G hG B hB hB0 δ hδ hBδ Set.univ
      isOpen_univ isPreconnected_univ trivial) m hm

/-- The numbers of almost all reads are free, for SiLU: the columns `g_j` are linearly independent
over `ℚ`. -/
private theorem ae_free_silu_uni [Nonempty T] [Nonempty hid] (hd : 2 ≤ Fintype.card d)
    (e₀ : d → ℝ) :
    ∀ᵐ G : d → hid → ℝ, FreeReads_uni T (fun z => (1 + Real.exp (-z))⁻¹) e₀ G := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [Skips.ae_linearIndependent_columns (by omega)] with G hG hpos m hm
  exact exists_freeOn_uni (Y := Matrix T hid ℝ) hpos _ isOpen_univ Set.univ_nonempty
    (fun δ hδ B hB hB0 hBδ => Skips.freeFamily_sigmoid false hd G hG B hB hB0 δ hδ hBδ Set.univ
      isOpen_univ isPreconnected_univ trivial) m hm

/-- The numbers of almost all reads are free, for GELU: no rational combination of the matrices `g_j
g_j^⊤` is a multiple of `I`. -/
private theorem ae_free_gelu_uni [Nonempty T] [Nonempty hid] (hd : 2 ≤ Fintype.card d)
    (e₀ : d → ℝ) : ∀ᵐ G : d → hid → ℝ,
      FreeReads_uni T (fun z => (Skips.gaussCdf z, Skips.gaussPdf z)) e₀ G := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [Skips.ae_no_combination_vecMulVec hd] with G hG hpos m hm
  obtain ⟨O, hO, h1⟩ := exists_freeOn_uni (Y := Matrix T hid ℝ × Matrix T hid ℝ) hpos _
    isOpen_univ Set.univ_nonempty (fun δ hδ B hB hB0 hBδ => Skips.freeFamily_gauss false hd G hG B
      hB hB0 δ hδ hBδ Set.univ isOpen_univ isPreconnected_univ trivial) m hm
  -- the pairs of matrices as a matrix of pairs
  let e : Matrix T hid ℝ × Matrix T hid ℝ →ₗ[ℝ] T → hid → ℝ × ℝ :=
    { toFun := fun y t j => (y.1 t j, y.2 t j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨O, hO, h1.map_uni (LinearMap.toContinuousLinearMap e) fun y =>
    ⟨(fun t j => (y t j).1, fun t j => (y t j).2), rfl⟩⟩

/-! ### The symmetries -/

/-- **The change of basis (2) to first order:** the reads move along `-Y W_read`, the write along
`W_write Y`. -/
private theorem changeOfBasis_uni (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (γ ε : In →ₗ[ℝ] Matrix d hid ℝ) (c : ℝ) (q : In × Matrix hid d ℝ) (β : Matrix d d ℝ →ₗ[ℝ] In)
    (hγ : ∀ Y, γ (β Y) = -(Y * γ q.1)) (hε : ∀ Y, ε (β Y) = -(Y * ε q.1)) :
    ∃ ρ : Matrix d d ℝ →ₗ[ℝ] (unitLayer_uni T σ γ ε c).Wt, ∀ (Y : Matrix d d ℝ) (v : Matrix T d ℝ),
      fderiv ℝ (fun q' => (unitLayer_uni T σ γ ε c).out q' v) q (ρ Y)
        + fderiv ℝ ((unitLayer_uni T σ γ ε c).out q) v (v * Y)
      = (unitLayer_uni T σ γ ε c).out q v * Y := by
  have hσ' : ∀ z, HasDerivAt σ (deriv σ z) z := fun z =>
    (hσ z trivial).differentiableAt.hasDerivAt
  let ω : Matrix d d ℝ →ₗ[ℝ] Matrix hid d ℝ :=
    { toFun := fun Y => q.2 * Y
      map_add' := fun X Y => Matrix.mul_add _ _ _
      map_smul' := fun r Y => Matrix.mul_smul _ _ _ }
  refine ⟨β.prod ω, fun Y v => ?_⟩
  -- what the hidden units read does not move
  have h1 : wtDir_uni γ ε v (β Y, q.2 * Y) + inDir_uni (γ q.1) (ε q.1) (v * Y)
      = (0, 0, q.2 * Y) := by
    show (v * γ (β Y) + v * Y * γ q.1, v * ε (β Y) + v * Y * ε q.1, q.2 * Y + 0) = _
    rw [hγ, hε, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc,
      neg_add_cancel, neg_add_cancel, add_zero]
  calc _ = _ := congrArg₂ (· + ·) (fderiv_weights_uni hσ hσ' γ ε c q (β Y, q.2 * Y) v)
        (fderiv_input_uni hσ hσ' γ ε c q v (v * Y))
    _ = _ := by
      rw [← map_add, h1]
      show _ = Matrix.of (fun t j => σ ((v * γ q.1) t j) * (c + (v * ε q.1) t j)) * q.2 * Y
      rw [Matrix.mul_assoc]
      ext t i
      rw [units_apply_uni, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.of_apply, Matrix.zero_apply]
      ring

/-- **The rescalings `(e_j, ω_j) ↦ (λ e_j, ω_j / λ)` are flat to first order,** and they are
independent if no column `e_j` vanishes. -/
private theorem generic_flat_gated_uni [Nonempty d] (hσ : AnalyticOnNhd ℝ σ Set.univ) :
    Generically fun q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ =>
      ∃ V : Submodule ℝ ((Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ),
        Fintype.card hid ≤ Module.finrank ℝ V ∧ ∀ η ∈ V, ∀ v : Matrix T d ℝ,
          fderiv ℝ (fun q' => (unitLayer_uni T (d := d) (hid := hid) σ
            (LinearMap.fst ℝ (Matrix d hid ℝ) (Matrix d hid ℝ))
            (LinearMap.snd ℝ (Matrix d hid ℝ) (Matrix d hid ℝ)) 0).out q' v) q η = 0 := by
  have hσ' : ∀ z, HasDerivAt σ (deriv σ z) z := fun z =>
    (hσ z trivial).differentiableAt.hasDerivAt
  obtain ⟨k₀⟩ := ‹Nonempty d›
  -- at generic weights the entries `k₀` of all columns `e_j` are not zero
  have h1 : Generically fun q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ =>
      ∀ j, q.1.2 k₀ j ≠ 0 := Generically.all fun j =>
    ⟨_, analyticOnNhd_lin_uni (Matrix.entryLinearMap ℝ ℝ k₀ j ∘ₗ LinearMap.snd ℝ _ _
      ∘ₗ LinearMap.fst ℝ (Matrix d hid ℝ × Matrix d hid ℝ) (Matrix hid d ℝ)),
      ⟨((0, Matrix.of fun _ _ => 1), 0), one_ne_zero⟩, fun _ h => h⟩
  refine h1.mono fun q hq => ?_
  -- the directions `(0, e_j x_j, -ω_j x_j)`
  let l : (hid → ℝ) →ₗ[ℝ] (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ :=
    { toFun := fun x => ((0, Matrix.of fun k j => q.1.2 k j * x j),
        Matrix.of fun j i => -(x j * q.2 j i))
      map_add' := fun x y => by
        refine Prod.ext (Prod.ext (add_zero _).symm ?_) ?_ <;> ext a b <;>
          simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply, Prod.snd_add, Prod.fst_add]
          <;> ring
      map_smul' := fun r x => by
        refine Prod.ext (Prod.ext (smul_zero _).symm ?_) ?_ <;> ext a b <;>
          simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, Prod.smul_snd,
            Prod.smul_fst, smul_eq_mul, RingHom.id_apply] <;> ring }
  have hl : Function.Injective l := (injective_iff_map_eq_zero _).2 fun x hx => funext fun j => by
    have h2 : q.1.2 k₀ j * x j = 0 := congrFun (congrFun (congrArg (fun p => p.1.2) hx) k₀) j
    exact (mul_eq_zero.1 h2).resolve_left (hq j)
  refine ⟨LinearMap.range l, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hl, Module.finrank_fintype_fun_eq_card]
  · rintro _ ⟨x, rfl⟩ v
    refine (fderiv_weights_uni hσ hσ' _ _ 0 q (l x) v).trans ?_
    ext t i
    rw [units_apply_uni]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : (v * Matrix.of fun k j => q.1.2 k j * x j) t j = (v * q.1.2) t j * x j := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    show _ * (v * (0 : Matrix d hid ℝ)) t j * _ * _ + σ ((v * q.1.1) t j)
      * ((v * Matrix.of fun k j => q.1.2 k j * x j) t j * q.2 j i
        + (0 + (v * q.1.2) t j) * -(x j * q.2 j i)) = 0
    rw [h2, Matrix.mul_zero, Matrix.zero_apply]
    ring

end HiddenUnits

/-! ### The four kinds of layers -/

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- `tanh` layers have a free form at some weights. -/
theorem exists_freeForm_tanh (hid : Type) [Fintype hid] (hd : 2 ≤ Fintype.card d)
    (hw : Fintype.card d ≤ Fintype.card hid) (t : T) (e₀ : d → ℝ) (he : e₀ ≠ 0) :
    ∃ q, Nonempty (FreeForm (mlpLayer T d Real.tanh hid) q t e₀ 0) := by
  have : Nonempty hid := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  exact exists_freeForm_mlp_uni tanhForm_uni hd hw t he (ae_free_tanh_uni hd e₀)

omit [DecidableEq d] in
/-- GELU layers have a free form at some weights. -/
theorem exists_freeForm_gelu (hid : Type) [Fintype hid] (hd : 2 ≤ Fintype.card d)
    (hw : Fintype.card d ≤ Fintype.card hid) (t : T) (e₀ : d → ℝ) (he : e₀ ≠ 0) :
    ∃ q, Nonempty (FreeForm (mlpLayer T d Skips.gelu hid) q t e₀ 0) := by
  have : Nonempty hid := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  exact exists_freeForm_mlp_uni geluForm_uni hd hw t he (ae_free_gelu_uni hd e₀)

omit [DecidableEq d] in
/-- SwiGLU layers have a free form at some weights. -/
theorem exists_freeForm_swiglu (hid : Type) [Fintype hid] (hd : 2 ≤ Fintype.card d)
    (hw : Fintype.card d ≤ Fintype.card hid) (t : T) (e₀ : d → ℝ) (he : e₀ ≠ 0) :
    ∃ q, Nonempty (FreeForm (gatedLayer T d Skips.silu hid) q t e₀ (Fintype.card hid)) := by
  have : Nonempty hid := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  exact exists_freeForm_gated_uni siluForm_uni hd hw t he (ae_free_silu_uni hd e₀)

omit [DecidableEq d] in
/-- GeGLU layers have a free form at some weights. -/
theorem exists_freeForm_geglu (hid : Type) [Fintype hid] (hd : 2 ≤ Fintype.card d)
    (hw : Fintype.card d ≤ Fintype.card hid) (t : T) (e₀ : d → ℝ) (he : e₀ ≠ 0) :
    ∃ q, Nonempty (FreeForm (gatedLayer T d Skips.gelu hid) q t e₀ (Fintype.card hid)) := by
  have : Nonempty hid := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  exact exists_freeForm_gated_uni geluForm_uni hd hw t he (ae_free_gelu_uni hd e₀)

omit [DecidableEq T] [DecidableEq d] in
/-- An MLP layer with an analytic activation has no symmetries that the upper bounds count, and the
change of basis (2) acts on it. -/
theorem hasSymmetries_mlp (σ : ℝ → ℝ) (hσ : AnalyticOnNhd ℝ σ Set.univ) (hid : Type)
    [Fintype hid] : (mlpLayer T d σ hid).HasSymmetries 0 := by
  rw [mlpLayer_eq_uni]
  refine ⟨analytic_out_uni hσ _ _ _, Generically.of_forall fun q => ⟨⊥, Nat.zero_le _, ?_⟩,
    fun q => ?_⟩
  · intro η hη v
    rw [(Submodule.mem_bot ℝ).1 hη]
    exact map_zero _
  · refine changeOfBasis_uni hσ _ _ _ q
      { toFun := fun Y => -(Y * q.1)
        map_add' := fun X Y => by rw [Matrix.add_mul, neg_add]
        map_smul' := fun r Y => by rw [Matrix.smul_mul, smul_neg, RingHom.id_apply] }
      (fun Y => rfl) fun Y => ?_
    rw [LinearMap.zero_apply, LinearMap.zero_apply, Matrix.mul_zero, neg_zero]

omit [DecidableEq T] [DecidableEq d] in
/-- A gated layer with an analytic activation has one symmetry for every hidden unit, the rescaling
`(e_j, ω_j) ↦ (λ e_j, ω_j / λ)`. -/
theorem hasSymmetries_gated [Nonempty d] (σ : ℝ → ℝ) (hσ : AnalyticOnNhd ℝ σ Set.univ) (hid : Type)
    [Fintype hid] : (gatedLayer T d σ hid).HasSymmetries (Fintype.card hid) := by
  rw [gatedLayer_eq_uni]
  refine ⟨analytic_out_uni hσ _ _ _, generic_flat_gated_uni hσ, fun q => ?_⟩
  exact changeOfBasis_uni hσ _ _ _ q
    { toFun := fun Y => (-(Y * q.1.1), -(Y * q.1.2))
      map_add' := fun X Y => by
        rw [Matrix.add_mul, Matrix.add_mul, neg_add, neg_add, Prod.mk_add_mk]
      map_smul' := fun r Y => by
        rw [Matrix.smul_mul, Matrix.smul_mul, ← smul_neg, ← smul_neg, RingHom.id_apply,
          Prod.smul_mk] }
    (fun Y => rfl) fun Y => rfl

end HyperLatent
