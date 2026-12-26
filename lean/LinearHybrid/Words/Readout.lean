import HyperLatent.SoftmaxOutput
import LinearHybrid.Words.Defs

/-!
# One-hot inputs: almost all weights, all readouts, and a softmax at the end

Paper, Appendix G.

* `funDimWords_le_funDimOf`: proof of Theorem 10, "The bounds": "All sequences of words are one
  batch of real inputs, so the value of Theorem 3 is an upper bound."
* `ae_funDimWords_ge`: "By analyticity it is enough to find […] weights".
* `ae_funDimWords_readout`: "The readout. We may assume `d_out = d`, so the bound on the vocabulary
  does not depend on `d_out`." Here the count for `d` and for `d + 1` outputs gives the count for
  every number of outputs that is at least `d`.
* `ae_funDimWords_softmaxFam`: Proposition 9 for one-hot inputs. "The softmax of a row is a function
  of the differences between its entries and its last entry, and this function has a smooth left
  inverse. So on every batch, the Jacobian has the same rank as that of the network without the
  softmax and with the readout `D'`."
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]

/-- The rank of the derivative does not change when a linear map with a linear left inverse follows.
Nothing is assumed on `f`: if it is not differentiable, both derivatives are `0`. -/
private theorem finrank_range_fderiv_comp_rdt {P Y Y' : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] (f : P → Y) (A : Y →L[ℝ] Y') (B : Y' →L[ℝ] Y) (hBA : ∀ y, B (A y) = y)
    (θ : P) : Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun q => A (f q)) θ).toLinearMap)
      = Module.finrank ℝ (LinearMap.range (fderiv ℝ f θ).toLinearMap) := by
  have hinj : Function.Injective A.toLinearMap := Function.LeftInverse.injective hBA
  -- the derivative is `A ∘ f'`, also where `f` is not differentiable
  have h : fderiv ℝ (fun q => A (f q)) θ = A.comp (fderiv ℝ f θ) := by
    by_cases hf : DifferentiableAt ℝ f θ
    · exact (A.hasFDerivAt.comp θ hf.hasFDerivAt).fderiv
    · have hn : ¬ DifferentiableAt ℝ (fun q => A (f q)) θ := fun hc => hf (by
        have h1 := B.differentiableAt.comp θ hc
        have h2 : (B ∘ fun q => A (f q)) = f := funext fun q => hBA (f q)
        rwa [h2] at h1)
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hn,
        ContinuousLinearMap.comp_zero]
  have h' : (fderiv ℝ (fun q => A (f q)) θ).toLinearMap
      = A.toLinearMap ∘ₗ (fderiv ℝ f θ).toLinearMap := congrArg ContinuousLinearMap.toLinearMap h
  rw [h', LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

section Rank

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {dOut : Type}
  [Fintype dOut]

/-- The rank of the Jacobian on all sequences of words is at most the functional dimension. -/
theorem funDimWords_le_funDimOf (F : P → Matrix T V ℝ → Matrix T dOut ℝ) (θ : P) :
    funDimWords F θ ≤ Skips.funDimOf F θ := by
  -- all sequences, as a batch of inputs
  let e := Fintype.equivFin (T → V)
  have h := finrank_range_fderiv_comp_rdt (onWords F)
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm i) :
      ((T → V) → Matrix T dOut ℝ) →L[ℝ] (Fin (Fintype.card (T → V)) → Matrix T dOut ℝ))
    (ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (e c))
    (fun g => funext fun c => congrArg g (e.symm_apply_apply c)) θ
  unfold funDimWords
  rw [← h]
  refine le_csSup ⟨Module.finrank ℝ P, ?_⟩
    ⟨Fintype.card (T → V), fun i => Skips.oneHot (e.symm i), rfl⟩
  rintro _ ⟨n, X, rfl⟩
  exact LinearMap.finrank_range_le _

omit [DecidableEq T] [Fintype V] in
/-- The rank and the dimension of the directions that are flat on all sequences of words add up to
the number of parameters. -/
theorem funDimWords_add_finrank_ker (F : P → Matrix T V ℝ → Matrix T dOut ℝ) (θ : P) :
    funDimWords F θ + Module.finrank ℝ (LinearMap.ker (fderiv ℝ (onWords F) θ).toLinearMap)
      = Module.finrank ℝ P := by
  exact LinearMap.finrank_range_add_finrank_ker _

/-- **The rank that is reached at one point is reached at almost all points,** if the outputs are
analytic in the weights. -/
theorem ae_funDimWords_ge [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → Matrix T V ℝ → Matrix T dOut ℝ)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun θ => F θ x) Set.univ) (θ₀ : P) :
    ∀ᵐ θ ∂μ, funDimWords F θ₀ ≤ funDimWords F θ := by
  have hG : AnalyticOnNhd ℝ (onWords F) Set.univ :=
    fun q hq => AnalyticAt.pi fun c => hF (Skips.oneHot c) q hq
  exact Skips.ae_finrank_range_fderiv_ge_of_isPreconnected μ isOpen_univ isPreconnected_univ
    (by rw [Set.compl_univ, measure_empty]) hG (Set.mem_univ θ₀)

end Rank

/-! ### Helpers: the kernel of the Jacobian for two readouts -/

section Kernel

variable {Ω N T d o : Type*} [AddCommGroup Ω] [Module ℝ Ω] [Fintype d]

/-- The pairs `(η, H)` with `B(η)_c D + Y_c H = 0` for all `c`. For the network, `η` is a
direction at the weights before the readout `D`, `Y_c` is the normalized last hidden state on the
context `c`, `B` its derivative and `H` a direction at `D`. -/
private def flatPairs_rdt (B : Ω →ₗ[ℝ] (N → Matrix T d ℝ)) (Y : N → Matrix T d ℝ)
    (D : Matrix d o ℝ) : Submodule ℝ (Ω × Matrix d o ℝ) where
  carrier := {p | ∀ c, B p.1 c * D + Y c * p.2 = 0}
  zero_mem' := fun c => by
    show B 0 c * D + Y c * (0 : Matrix d o ℝ) = 0
    rw [map_zero, Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  add_mem' := fun {p q} hp hq c => by
    show B (p.1 + q.1) c * D + Y c * (p.2 + q.2) = 0
    have h := congrArg₂ (· + ·) (hp c) (hq c)
    simp only [add_zero] at h
    rw [map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add, ← h]
    abel
  smul_mem' := fun a p hp c => by
    show B (a • p.1) c * D + Y c * (a • p.2) = 0
    rw [map_smul, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hp c, smul_zero]

/-- The matrices `H` with `Y_c H = 0` for all `c`. -/
private def nullMats_rdt (Y : N → Matrix T d ℝ) (o : Type*) : Submodule ℝ (Matrix d o ℝ) where
  carrier := {H | ∀ c, Y c * H = 0}
  zero_mem' := fun _ => Matrix.mul_zero _
  add_mem' := fun {p q} hp hq c => by rw [Matrix.mul_add, hp c, hq c, add_zero]
  smul_mem' := fun a p hp c => by rw [Matrix.mul_smul, hp c, smul_zero]

/-- The columns `v` with `Y_c v = 0` for all `c`. -/
private def nullCols_rdt (Y : N → Matrix T d ℝ) : Submodule ℝ (d → ℝ) where
  carrier := {v | ∀ c, Y c *ᵥ v = 0}
  zero_mem' := fun _ => Matrix.mulVec_zero _
  add_mem' := fun {p q} hp hq c => by rw [Matrix.mulVec_add, hp c, hq c, add_zero]
  smul_mem' := fun a p hp c => by rw [Matrix.mulVec_smul, hp c, smul_zero]

/-- The columns of a matrix `H` with `Y_c H = 0` for all `c` are any vectors of `nullCols_rdt`. -/
private theorem finrank_nullMats_rdt [Fintype o] (Y : N → Matrix T d ℝ) :
    Module.finrank ℝ (nullMats_rdt Y o)
      = Fintype.card o * Module.finrank ℝ (nullCols_rdt Y) := by
  let e : nullMats_rdt Y o ≃ₗ[ℝ] (o → nullCols_rdt Y) :=
    { toFun := fun H j => ⟨fun i => H.1 i j,
        fun c => funext fun t => congrFun (congrFun (H.2 c) t) j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨Matrix.of fun i j => (v j).1 i,
        fun c => Matrix.ext fun t j => congrFun ((v j).2 c) t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **How the kernel depends on the readout.** If `D` has a right inverse `R`, the pairs for
`D` and the pairs for the readout `1` correspond to each other, up to matrices that `Y` maps to `0`:
`(η, H), M' ↦ (η, M), H - M D` with `M = H R + M'`. -/
private theorem finrank_flatPairs_rdt [FiniteDimensional ℝ Ω] [Fintype o] [DecidableEq d]
    (B : Ω →ₗ[ℝ] (N → Matrix T d ℝ)) (Y : N → Matrix T d ℝ) (D : Matrix d o ℝ)
    {R : Matrix o d ℝ} (hR : D * R = 1) :
    Module.finrank ℝ (flatPairs_rdt B Y D) + Fintype.card d * Module.finrank ℝ (nullCols_rdt Y)
      = Module.finrank ℝ (flatPairs_rdt B Y (1 : Matrix d d ℝ))
        + Fintype.card o * Module.finrank ℝ (nullCols_rdt Y) := by
  -- `(η, M)` is a pair for the readout `1`
  have h1 : ∀ (p : flatPairs_rdt B Y D) (M' : nullMats_rdt Y d) (c : N),
      B p.1.1 c + Y c * (p.1.2 * R + M'.1) = 0 := by
    intro p M' c
    have h := congrArg (· * R) (p.2 c)
    simp only [Matrix.add_mul, Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.zero_mul] at h
    rw [Matrix.mul_add, M'.2 c, add_zero, h]
  let e : (flatPairs_rdt B Y D × nullMats_rdt Y d) ≃ₗ[ℝ]
      (flatPairs_rdt B Y (1 : Matrix d d ℝ) × nullMats_rdt Y o) :=
    { toFun := fun q => (⟨(q.1.1.1, q.1.1.2 * R + q.2.1), fun c => by
          show B q.1.1.1 c * (1 : Matrix d d ℝ) + _ = 0
          rw [Matrix.mul_one]
          exact h1 q.1 q.2 c⟩,
        ⟨q.1.1.2 - (q.1.1.2 * R + q.2.1) * D, fun c => by
          have h2 : Y c * (q.1.1.2 * R + q.2.1) = -B q.1.1.1 c :=
            eq_neg_of_add_eq_zero_right (h1 q.1 q.2 c)
          have h3 : B q.1.1.1 c * D + Y c * q.1.1.2 = 0 := q.1.2 c
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.neg_mul, sub_neg_eq_add, add_comm]
          exact h3⟩)
      map_add' := fun p q => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Subtype.ext ?_)
        · show (p.1.1.2 + q.1.1.2) * R + (p.2.1 + q.2.1)
            = p.1.1.2 * R + p.2.1 + (q.1.1.2 * R + q.2.1)
          rw [Matrix.add_mul]; abel
        · show p.1.1.2 + q.1.1.2 - ((p.1.1.2 + q.1.1.2) * R + (p.2.1 + q.2.1)) * D
            = p.1.1.2 - (p.1.1.2 * R + p.2.1) * D + (q.1.1.2 - (q.1.1.2 * R + q.2.1) * D)
          simp only [Matrix.add_mul]; abel
      map_smul' := fun a p => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Subtype.ext ?_)
        · show (a • p.1.1.2) * R + a • p.2.1 = a • (p.1.1.2 * R + p.2.1)
          rw [Matrix.smul_mul, smul_add]
        · show a • p.1.1.2 - ((a • p.1.1.2) * R + a • p.2.1) * D
            = a • (p.1.1.2 - (p.1.1.2 * R + p.2.1) * D)
          rw [Matrix.smul_mul, ← smul_add, Matrix.smul_mul, smul_sub]
      invFun := fun q => (⟨(q.1.1.1, q.1.1.2 * D + q.2.1), fun c => by
          have h2 : B q.1.1.1 c * (1 : Matrix d d ℝ) + Y c * q.1.1.2 = 0 := q.1.2 c
          show B q.1.1.1 c * D + Y c * (q.1.1.2 * D + q.2.1) = 0
          rw [Matrix.mul_add, q.2.2 c, add_zero, ← Matrix.mul_assoc, ← Matrix.add_mul]
          rw [Matrix.mul_one] at h2
          rw [h2, Matrix.zero_mul]⟩,
        ⟨-(q.2.1 * R), fun c => by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, q.2.2 c, Matrix.zero_mul, neg_zero]⟩)
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Subtype.ext ?_)
        · show (q.1.1.2 * R + q.2.1) * D + (q.1.1.2 - (q.1.1.2 * R + q.2.1) * D) = q.1.1.2
          abel
        · show -((q.1.1.2 - (q.1.1.2 * R + q.2.1) * D) * R) = q.2.1
          rw [Matrix.sub_mul, Matrix.mul_assoc _ D R, hR, Matrix.mul_one]
          abel
      right_inv := fun q => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Subtype.ext ?_)
        · show (q.1.1.2 * D + q.2.1) * R + -(q.2.1 * R) = q.1.1.2
          rw [Matrix.add_mul, Matrix.mul_assoc _ D R, hR, Matrix.mul_one]
          abel
        · show q.1.1.2 * D + q.2.1 - ((q.1.1.2 * D + q.2.1) * R + -(q.2.1 * R)) * D = q.2.1
          rw [Matrix.add_mul _ _ R, Matrix.mul_assoc _ D R, hR, Matrix.mul_one,
            add_neg_cancel_right]
          abel }
  have h := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, finrank_nullMats_rdt, finrank_nullMats_rdt] at h
  exact h

end Kernel

/-- The product rule for matrix-valued maps. -/
private theorem hasFDerivAt_mul_rdt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℝ}
    {g : E → Matrix n p ℝ} {f' : E →L[ℝ] Matrix m n ℝ} {g' : E →L[ℝ] Matrix n p ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    ∃ h' : E →L[ℝ] Matrix m p ℝ, HasFDerivAt (fun z => f z * g z) h' y ∧
      ∀ v, h' v = f' v * g y + f y * g' v := by
  let B : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ
        LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
          Matrix.mul_add (fun c a b => Matrix.mul_smul a c b))
  -- the derivative of the bilinear map `(a, b) ↦ a b` along `(f, g)`
  have h := B.hasFDerivAt_of_bilinear hf hg
  refine ⟨_, h, fun v => ?_⟩
  show f y * g' v + f' v * g y = _
  exact add_comm _ _

/-! ### Helpers: the outputs on all sequences as a product with the readout -/

section Outputs

variable {d Mid : Type} [Fintype d] [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
  [FiniteDimensional ℝ Mid] {dOut o : Type} [Fintype dOut] [Fintype o]

/-- The weights before the readout, as a linear function of the weights. -/
private noncomputable def init_rdt :
    NetParams d V dOut Mid →L[ℝ] Matrix V d ℝ × Mid :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => (θ.1, θ.2.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The readout, as a linear function of the weights. -/
private noncomputable def last_rdt : NetParams d V dOut Mid →L[ℝ] Matrix d dOut ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The weights as the weights before the readout and the readout. -/
private def split_rdt : NetParams d V dOut Mid ≃ₗ[ℝ] ((Matrix V d ℝ × Mid) × Matrix d dOut ℝ) where
  toFun θ := ((θ.1, θ.2.1), θ.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (p.1.1, p.1.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The weights with the columns `κ` of the readout, as a linear map. -/
private def cols_rdt (κ : o → dOut) : NetParams d V dOut Mid →ₗ[ℝ] NetParams d V o Mid where
  toFun θ := (θ.1, θ.2.1, θ.2.2.submatrix id κ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq T] in
/-- The derivative of the outputs on all sequences of words. -/
private theorem fderiv_onWords_rdt (H : Matrix V d ℝ × Mid → Matrix T V ℝ → Matrix T d ℝ)
    (θ : NetParams d V dOut Mid) (hH : DifferentiableAt ℝ (onWords H) (θ.1, θ.2.1))
    (η : NetParams d V dOut Mid) (c : T → V) :
    fderiv ℝ (onWords (readoutFam (dOut := dOut) H)) θ η c
      = fderiv ℝ (onWords H) (θ.1, θ.2.1) (η.1, η.2.1) c * θ.2.2
        + onWords H (θ.1, θ.2.1) c * η.2.2 := by
  have h0 : HasFDerivAt (init_rdt : NetParams d V dOut Mid →L[ℝ] Matrix V d ℝ × Mid) init_rdt θ :=
    ContinuousLinearMap.hasFDerivAt _
  have h1 : HasFDerivAt (fun θ' : NetParams d V dOut Mid => onWords H (init_rdt θ'))
      ((fderiv ℝ (onWords H) (θ.1, θ.2.1)).comp init_rdt) θ :=
    HasFDerivAt.comp θ (g := onWords H) (f := init_rdt) hH.hasFDerivAt h0
  -- the product rule on every sequence
  have h2 : ∀ c : T → V, ∃ h' : NetParams d V dOut Mid →L[ℝ] Matrix T dOut ℝ,
      HasFDerivAt (fun θ' : NetParams d V dOut Mid => onWords (readoutFam H) θ' c) h' θ ∧
        ∀ v, h' v = fderiv ℝ (onWords H) (θ.1, θ.2.1) (v.1, v.2.1) c * θ.2.2
          + onWords H (θ.1, θ.2.1) c * v.2.2 := by
    intro c
    obtain ⟨h', hh', hv⟩ := hasFDerivAt_mul_rdt (hasFDerivAt_pi'.1 h1 c) last_rdt.hasFDerivAt
    exact ⟨h', hh', hv⟩
  choose h' hh' hv using h2
  have h4 : HasFDerivAt (onWords (readoutFam (dOut := dOut) H)) (ContinuousLinearMap.pi h') θ :=
    hasFDerivAt_pi.2 hh'
  rw [h4.fderiv]
  exact hv c η

omit [DecidableEq T] in
/-- The functional dimension on one-hot inputs and the pairs of `flatPairs_rdt` add up to the number
of parameters. -/
private theorem funDimWords_add_flatPairs_rdt
    (H : Matrix V d ℝ × Mid → Matrix T V ℝ → Matrix T d ℝ) (θ : NetParams d V dOut Mid)
    (hH : DifferentiableAt ℝ (onWords H) (θ.1, θ.2.1)) :
    funDimWords (readoutFam (dOut := dOut) H) θ + Module.finrank ℝ (flatPairs_rdt
        (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap (onWords H (θ.1, θ.2.1)) θ.2.2)
      = Module.finrank ℝ (NetParams d V dOut Mid) := by
  -- the pairs are the kernel of the Jacobian
  have h : LinearMap.ker (fderiv ℝ (onWords (readoutFam (dOut := dOut) H)) θ).toLinearMap
      = (flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
        (onWords H (θ.1, θ.2.1)) θ.2.2).comap
          (split_rdt (d := d) (V := V) (dOut := dOut) (Mid := Mid)).toLinearMap := by
    ext η
    constructor
    · intro hη c
      have h1 : fderiv ℝ (onWords (readoutFam (dOut := dOut) H)) θ η = 0 := hη
      exact (fderiv_onWords_rdt H θ hH η c).symm.trans (congrFun h1 c)
    · intro hη
      show fderiv ℝ (onWords (readoutFam (dOut := dOut) H)) θ η = 0
      exact funext fun c => (fderiv_onWords_rdt H θ hH η c).trans (hη c)
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (onWords (readoutFam (dOut := dOut) H)) θ).toLinearMap
  rw [h, ((split_rdt (d := d) (V := V) (dOut := dOut) (Mid := Mid)).ofSubmodule' _).finrank_eq]
    at h1
  exact h1

omit [DecidableEq V] in
/-- What holds at almost all weights of the network with the outputs `o` holds at the columns `κ` of
almost all weights. -/
private theorem ae_cols_rdt (κ : o ↪ dOut) (μ : Measure (NetParams d V dOut Mid))
    [μ.IsAddHaarMeasure] {p : NetParams d V o Mid → Prop}
    (h : ∀ (μ' : Measure (NetParams d V o Mid)) [μ'.IsAddHaarMeasure], ∀ᵐ θ' ∂μ', p θ') :
    ∀ᵐ θ ∂μ, p (cols_rdt κ θ) := by
  have : ProperSpace (NetParams d V dOut Mid) := FiniteDimensional.proper ℝ _
  have : ProperSpace (NetParams d V o Mid) := FiniteDimensional.proper ℝ _
  -- the choice of columns is onto: fill the other columns with zeros
  have hsurj : Function.Surjective (cols_rdt (V := V) (d := d) (Mid := Mid) κ) := by
    intro ψ
    refine ⟨(ψ.1, ψ.2.1, Matrix.of fun i => Function.extend κ (ψ.2.2 i) 0),
      Prod.ext rfl (Prod.ext rfl (Matrix.ext fun i j => ?_))⟩
    exact κ.injective.extend_apply (ψ.2.2 i) 0 j
  -- the exceptional set lies in a measurable null set, whose preimage is null
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h Measure.addHaar))
  have h1 := (ae_comp_linearMap_mem_iff (cols_rdt κ) μ Measure.addHaar hsurj hN.compl).2
    (compl_mem_ae_iff.2 hN0)
  refine h1.mono fun θ hθ => ?_
  by_contra hn
  exact hθ (hsub hn)

omit [DecidableEq V] in
/-- At almost all weights the readout has a right inverse, if there are at least `d` outputs. -/
private theorem ae_rightInv_rdt [DecidableEq d] (hOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (NetParams d V dOut Mid)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ R : Matrix dOut d ℝ, θ.2.2 * R = (1 : Matrix d d ℝ) := by
  let l : NetParams d V dOut Mid →L[ℝ] Matrix dOut d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.2ᵀ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (generically_rank_eq_card hOut).comp_linearMap l
    fun M => ⟨(0, 0, Mᵀ), Matrix.transpose_transpose M⟩
  refine (h.ae μ).mono fun θ hθ => ?_
  have h1 : (θ.2.2ᵀ).rank = Fintype.card d := hθ
  rw [Matrix.rank_transpose] at h1
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 h1)

end Outputs

variable {d Mid : Type} [Fintype d] [DecidableEq d] [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
  [FiniteDimensional ℝ Mid]

omit [DecidableEq T] in
/-- **One bound for all readouts.** Let the outputs be `H(E, m)(x) D`, with maps `H` that are
analytic in the weights. If on one-hot inputs the network with `d` outputs and the one with `d + 1`
outputs have `ρ` redundant parameters at almost all weights, then so has the network with any number
`d_out ≥ d` of outputs. -/
theorem ae_funDimWords_readout (H : Matrix V d ℝ × Mid → Matrix T V ℝ → Matrix T d ℝ)
    (hH : ∀ x, AnalyticOnNhd ℝ (fun p => H p x) Set.univ) {ρ : ℕ}
    (h₁ : ∀ (μ : Measure (NetParams d V d Mid)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      funDimWords (readoutFam (dOut := d) H) θ + ρ = Module.finrank ℝ (NetParams d V d Mid))
    (h₂ : ∀ (μ : Measure (NetParams d V (Option d) Mid)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      funDimWords (readoutFam (dOut := Option d) H) θ + ρ
        = Module.finrank ℝ (NetParams d V (Option d) Mid))
    {dOut : Type} [Fintype dOut] (hOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (NetParams d V dOut Mid)) [μ.IsAddHaarMeasure] : ∀ᵐ θ ∂μ,
      funDimWords (readoutFam (dOut := dOut) H) θ + ρ
        = Module.finrank ℝ (NetParams d V dOut Mid) := by
  have hd : ∀ p, DifferentiableAt ℝ (onWords H) p := fun p =>
    differentiableAt_pi.2 fun c => (hH (Skips.oneHot c) p (Set.mem_univ p)).differentiableAt
  -- a right inverse of the readout at almost all weights of the two networks
  have h₁' : ∀ (μ : Measure (NetParams d V d Mid)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      (∃ R : Matrix d d ℝ, θ.2.2 * R = (1 : Matrix d d ℝ))
        ∧ funDimWords (readoutFam (dOut := d) H) θ + ρ
          = Module.finrank ℝ (NetParams d V d Mid) := fun μ _ =>
    (ae_rightInv_rdt le_rfl μ).and (h₁ μ)
  have h₂' : ∀ (μ : Measure (NetParams d V (Option d) Mid)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      (∃ R : Matrix (Option d) d ℝ, θ.2.2 * R = (1 : Matrix d d ℝ))
        ∧ funDimWords (readoutFam (dOut := Option d) H) θ + ρ
          = Module.finrank ℝ (NetParams d V (Option d) Mid) := fun μ _ =>
    (ae_rightInv_rdt (by rw [Fintype.card_option]; exact Nat.le_succ _) μ).and (h₂ μ)
  -- the count of the pairs at `p` for the readout `D`, from the functional dimension
  have hpairs : ∀ {o : Type} [Fintype o] (θ : NetParams d V o Mid),
      funDimWords (readoutFam (dOut := o) H) θ + ρ = Module.finrank ℝ (NetParams d V o Mid) →
      Module.finrank ℝ (flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
        (onWords H (θ.1, θ.2.1)) θ.2.2) = ρ := fun θ h =>
    Nat.add_left_cancel ((funDimWords_add_flatPairs_rdt H θ (hd _)).trans h.symm)
  rcases hOut.eq_or_lt with hc | hc
  · -- as many outputs as `d`
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc.le
    filter_upwards [ae_cols_rdt ι μ h₁', ae_rightInv_rdt hOut μ] with θ hθ hD
    obtain ⟨⟨R₁, hR₁⟩, hθ⟩ := hθ
    obtain ⟨R, hR⟩ := hD
    have e := funDimWords_add_flatPairs_rdt H θ (hd _)
    have f := finrank_flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
      (onWords H (θ.1, θ.2.1)) θ.2.2 hR
    have f₁ := finrank_flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
      (onWords H (θ.1, θ.2.1)) (cols_rdt ι θ).2.2 hR₁
    have g₁ : Module.finrank ℝ (flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
        (onWords H (θ.1, θ.2.1)) (cols_rdt ι θ).2.2) = ρ := hpairs (cols_rdt ι θ) hθ
    rw [g₁] at f₁
    rw [← hc] at f
    rw [← e]
    omega
  · -- at least one output more
    obtain ⟨κ⟩ : Nonempty (Option d ↪ dOut) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option]; exact hc)
    filter_upwards [ae_cols_rdt (Function.Embedding.some.trans κ) μ h₁', ae_cols_rdt κ μ h₂',
      ae_rightInv_rdt hOut μ] with θ hθ₁ hθ₂ hD
    obtain ⟨⟨R₁, hR₁⟩, hθ₁⟩ := hθ₁
    obtain ⟨⟨R₂, hR₂⟩, hθ₂⟩ := hθ₂
    obtain ⟨R, hR⟩ := hD
    have e := funDimWords_add_flatPairs_rdt H θ (hd _)
    have f := finrank_flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
      (onWords H (θ.1, θ.2.1)) θ.2.2 hR
    have f₁ := finrank_flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
      (onWords H (θ.1, θ.2.1)) (cols_rdt (Function.Embedding.some.trans κ) θ).2.2 hR₁
    have f₂ := finrank_flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
      (onWords H (θ.1, θ.2.1)) (cols_rdt κ θ).2.2 hR₂
    have g₁ : Module.finrank ℝ (flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
        (onWords H (θ.1, θ.2.1)) (cols_rdt (Function.Embedding.some.trans κ) θ).2.2) = ρ :=
      hpairs (cols_rdt (Function.Embedding.some.trans κ) θ) hθ₁
    have g₂ : Module.finrank ℝ (flatPairs_rdt (fderiv ℝ (onWords H) (θ.1, θ.2.1)).toLinearMap
        (onWords H (θ.1, θ.2.1)) (cols_rdt κ θ).2.2) = ρ := hpairs (cols_rdt κ θ) hθ₂
    -- the two counts show that no column is mapped to `0` by the last hidden states
    rw [g₁] at f₁
    rw [g₂, Fintype.card_option, Nat.add_mul, Nat.one_mul] at f₂
    have hw : Module.finrank ℝ (nullCols_rdt (onWords H (θ.1, θ.2.1))) = 0 := by omega
    rw [hw] at f f₁
    rw [← e]
    omega

/-- **The sequences as tokens of one input:** if the rows of `F' θ x` are the rows of the outputs of
`F` on all sequences of words, for any input `x`, the functional dimension of `F'` is that of `F` on
one-hot inputs. -/
private theorem funDimOf_eq_funDimWords_rdt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {dOut : Type} [Fintype dOut]
    (F : P → Matrix T V ℝ → Matrix T dOut ℝ)
    (F' : P → Matrix (T × (T → V)) V ℝ → Matrix (T × (T → V)) dOut ℝ)
    (hF : ∀ θ x, F' θ x = Matrix.of fun i => F θ (Skips.oneHot i.2) i.1) (θ : P) :
    Skips.funDimOf F' θ = funDimWords F θ := by
  -- the outputs on a batch are the same linear function of the outputs on all sequences
  let A : ∀ n : ℕ, ((T → V) → Matrix T dOut ℝ) →L[ℝ]
      (Fin n → Matrix (T × (T → V)) dOut ℝ) := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun g _ => Matrix.of fun i => g i.2 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hA : ∀ (n : ℕ) (X : Fin n → Matrix (T × (T → V)) V ℝ),
      (fun (q : P) (i : Fin n) => F' q (X i)) = fun q => A n (onWords F q) :=
    fun n X => funext fun q => funext fun i => hF q (X i)
  -- with one input at least, the linear function has a left inverse
  have key : ∀ (n : ℕ) (X : Fin (n + 1) → Matrix (T × (T → V)) V ℝ),
      Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun (q : P) (i : Fin (n + 1)) => F' q (X i)) θ).toLinearMap)
        = funDimWords F θ := by
    intro n X
    let B : (Fin (n + 1) → Matrix (T × (T → V)) dOut ℝ) →L[ℝ] ((T → V) → Matrix T dOut ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun g c => Matrix.of fun t => g 0 (t, c)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    rw [hA]
    exact finrank_range_fderiv_comp_rdt (onWords F) (A (n + 1)) B (fun _ => rfl) θ
  refine le_antisymm (csSup_le ⟨_, 0, fun i => i.elim0, rfl⟩ ?_)
    (le_csSup ⟨Module.finrank ℝ P, ?_⟩ ⟨1, 0, (key 0 0).symm⟩)
  · rintro _ ⟨n, X, rfl⟩
    cases n with
    | zero =>
      -- no inputs, no outputs
      refine le_trans (Submodule.finrank_le _) ?_
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    | succ n => exact (key n X).le
  · rintro _ ⟨n, X, rfl⟩
    exact LinearMap.finrank_range_le _

omit [DecidableEq d] in
/-- **A softmax at the end, for one-hot inputs.** If the network with one output less has `ρ`
redundant parameters at almost all weights, the network with a softmax at the end has `d + ρ`. -/
theorem ae_funDimWords_softmaxFam {dOut : Type} [Fintype dOut] [DecidableEq dOut]
    (H : Matrix V d ℝ × Mid → Matrix T V ℝ → Matrix T d ℝ) (o : dOut) {ρ : ℕ}
    (μ : Measure (NetParams d V dOut Mid)) [μ.IsAddHaarMeasure]
    (h : ∀ (μ' : Measure (NetParams d V {j : dOut // j ≠ o} Mid)) [μ'.IsAddHaarMeasure],
      ∀ᵐ θ' ∂μ', funDimWords (readoutFam (dOut := {j : dOut // j ≠ o}) H) θ' + ρ
        = Module.finrank ℝ (NetParams d V {j : dOut // j ≠ o} Mid)) :
    ∀ᵐ θ ∂μ, funDimWords (softmaxFam H) θ + (Fintype.card d + ρ)
      = Module.finrank ℝ (NetParams d V dOut Mid) := by
  -- all sequences of words as the tokens of one input
  let H' : Matrix V d ℝ × Mid → Matrix (T × (T → V)) V ℝ → Matrix (T × (T → V)) d ℝ :=
    fun p _ => Matrix.of fun i => H p (Skips.oneHot i.2) i.1
  have h1 := ae_funDimOf_softmaxFam H' o (r := ρ) μ fun μ' _ => by
    refine (h μ').mono fun θ' hθ' => ?_
    rw [funDimOf_eq_funDimWords_rdt (readoutFam H) (readoutFam H') (fun _ _ => rfl) θ']
    exact hθ'
  refine h1.mono fun θ hθ => ?_
  rw [funDimOf_eq_funDimWords_rdt (softmaxFam H) (softmaxFam H') (fun _ _ => rfl) θ] at hθ
  exact hθ

end LinearHybrid
