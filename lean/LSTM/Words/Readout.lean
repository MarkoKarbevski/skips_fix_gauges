import LSTM.Words.Defs
import LinearHybrid.Words.Readout

/-!
# Readouts with a bias, and a softmax at the end

Paper, Appendix C.1.

* `ae_funDimWords_readFam`: "We may also assume `d_out = d`", so the bound on the vocabulary does
  not depend on `d_out`. Here the count for `d` and for `d + 1` outputs gives the count for every
  number of outputs that is at least `d`.
* `ae_funDimWords_softmaxReadFam`: "The softmax of a row is a function of the differences between
  its entries and its last entry, and this function has a smooth left inverse. So on every batch,
  the Jacobian has the same rank as that of the network without the softmax whose readout has the
  columns of `D`, and the entries of `b_D`, minus the last one. […] It has `d` parameters less, or
  `d + 1` with a bias."
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {T V d β Ω : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype d]
  [DecidableEq d] [Fintype β] [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]

/-! ### Helpers: the kernel of the Jacobian for two readouts -/

section Kernel

variable {Ω N T d e o : Type*} [AddCommGroup Ω] [Module ℝ Ω] [Fintype d] [Fintype e]

/-- The pairs `(η, H)` with `B(η)_c D + Y_c H = 0` for all `c`. For the network, `η` is a
direction at the weights before the readout, `B(η)_c` moves what the readout reads on the sequence
`c`, `Y_c` has the same rows with the entries `1`, `H` is a direction at the readout, and `D` is the
readout without the bias. -/
private def flatPairs_wr (B : Ω →ₗ[ℝ] (N → Matrix T d ℝ)) (Y : N → Matrix T e ℝ)
    (D : Matrix d o ℝ) : Submodule ℝ (Ω × Matrix e o ℝ) where
  carrier := {p | ∀ c, B p.1 c * D + Y c * p.2 = 0}
  zero_mem' := fun c => by
    show B 0 c * D + Y c * (0 : Matrix e o ℝ) = 0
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
private def nullMats_wr (Y : N → Matrix T e ℝ) (o : Type*) : Submodule ℝ (Matrix e o ℝ) where
  carrier := {H | ∀ c, Y c * H = 0}
  zero_mem' := fun _ => Matrix.mul_zero _
  add_mem' := fun {p q} hp hq c => by rw [Matrix.mul_add, hp c, hq c, add_zero]
  smul_mem' := fun a p hp c => by rw [Matrix.mul_smul, hp c, smul_zero]

/-- The columns `v` with `Y_c v = 0` for all `c`. -/
private def nullCols_wr (Y : N → Matrix T e ℝ) : Submodule ℝ (e → ℝ) where
  carrier := {v | ∀ c, Y c *ᵥ v = 0}
  zero_mem' := fun _ => Matrix.mulVec_zero _
  add_mem' := fun {p q} hp hq c => by rw [Matrix.mulVec_add, hp c, hq c, add_zero]
  smul_mem' := fun a p hp c => by rw [Matrix.mulVec_smul, hp c, smul_zero]

/-- The columns of a matrix `H` with `Y_c H = 0` for all `c` are any vectors of `nullCols_wr`. -/
private theorem finrank_nullMats_wr [Fintype o] (Y : N → Matrix T e ℝ) :
    Module.finrank ℝ (nullMats_wr Y o)
      = Fintype.card o * Module.finrank ℝ (nullCols_wr Y) := by
  let l : nullMats_wr Y o ≃ₗ[ℝ] (o → nullCols_wr Y) :=
    { toFun := fun H j => ⟨fun i => H.1 i j,
        fun c => funext fun t => congrFun (congrFun (H.2 c) t) j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨Matrix.of fun i j => (v j).1 i,
        fun c => Matrix.ext fun t j => congrFun ((v j).2 c) t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [l.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **How the kernel depends on the readout.** If `D` has a right inverse `R`, the pairs for
`D` and the pairs for the readout `1` correspond to each other, up to matrices that `Y` maps to `0`:
`(η, H), M' ↦ (η, M), H - M D` with `M = H R + M'`. -/
private theorem finrank_flatPairs_wr [FiniteDimensional ℝ Ω] [Fintype o] [DecidableEq d]
    (B : Ω →ₗ[ℝ] (N → Matrix T d ℝ)) (Y : N → Matrix T e ℝ) (D : Matrix d o ℝ)
    {R : Matrix o d ℝ} (hR : D * R = 1) :
    Module.finrank ℝ (flatPairs_wr B Y D) + Fintype.card d * Module.finrank ℝ (nullCols_wr Y)
      = Module.finrank ℝ (flatPairs_wr B Y (1 : Matrix d d ℝ))
        + Fintype.card o * Module.finrank ℝ (nullCols_wr Y) := by
  -- `(η, M)` is a pair for the readout `1`
  have h1 : ∀ (p : flatPairs_wr B Y D) (M' : nullMats_wr Y d) (c : N),
      B p.1.1 c + Y c * (p.1.2 * R + M'.1) = 0 := by
    intro p M' c
    have h := congrArg (· * R) (p.2 c)
    simp only [Matrix.add_mul, Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.zero_mul] at h
    rw [Matrix.mul_add, M'.2 c, add_zero, h]
  let l : (flatPairs_wr B Y D × nullMats_wr Y d) ≃ₗ[ℝ]
      (flatPairs_wr B Y (1 : Matrix d d ℝ) × nullMats_wr Y o) :=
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
  have h := l.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, finrank_nullMats_wr, finrank_nullMats_wr] at h
  exact h

end Kernel

/-- The product rule for matrix-valued maps. -/
private theorem hasFDerivAt_mul_wr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

variable {T V d β Ω dOut o : Type} [Fintype T] [Fintype V] [DecidableEq V] [Fintype d]
  [Fintype β] [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Fintype dOut] [Fintype o]

/-- The weights with the columns `κ` of the readout, as a linear map. -/
private def cols_wr (κ : o → dOut) :
    ReadParams Ω (d ⊕ β) dOut →ₗ[ℝ] ReadParams Ω (d ⊕ β) o where
  toFun θ := (θ.1, θ.2.submatrix id κ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rows of the readout without the bias. -/
private def rows_wr (D : Matrix (d ⊕ β) dOut ℝ) : Matrix d dOut ℝ := D.submatrix Sum.inl id

/-- The rows of a matrix with further entries `0`, as a continuous linear map. -/
private noncomputable def zeros_wr : Matrix T d ℝ →L[ℝ] Matrix T (d ⊕ β) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => Matrix.of fun t => Sum.elim (h t) fun _ => 0
      map_add' := fun h h' => Matrix.ext fun t i => by
        rcases i with i | i
        · rfl
        · exact (add_zero (0 : ℝ)).symm
      map_smul' := fun a h => Matrix.ext fun t i => by
        rcases i with i | i
        · rfl
        · exact (mul_zero a).symm }

omit [Fintype dOut] in
/-- The bias does not see rows with further entries `0`. -/
private theorem zeros_mul_wr (h : Matrix T d ℝ) (D : Matrix (d ⊕ β) dOut ℝ) :
    (zeros_wr h : Matrix T (d ⊕ β) ℝ) * D = h * rows_wr D := by
  refine Matrix.ext fun t j => ?_
  show ∑ i, Sum.elim (h t) (fun _ => (0 : ℝ)) i * D i j = ∑ i, h t i * D (Sum.inl i) j
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
    add_zero]

/-- The further entries `1` do not move. -/
private theorem hasFDerivAt_withOnes_wr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix T d ℝ} {f' : E →L[ℝ] Matrix T d ℝ} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => withOnes β (f y)) (zeros_wr.comp f') x := by
  have h1 : HasFDerivAt (fun y => (zeros_wr (f y) : Matrix T (d ⊕ β) ℝ) + withOnes β 0)
      (zeros_wr.comp f') x :=
    (HasFDerivAt.comp x (ContinuousLinearMap.hasFDerivAt zeros_wr) hf).add_const _
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Matrix.ext fun t i => ?_)
  rcases i with i | i
  · exact (add_zero (f y t i)).symm
  · exact (zero_add (1 : ℝ)).symm

omit [Fintype V] in
/-- The derivative of the outputs on all sequences of words. -/
private theorem fderiv_onWords_wr (H : Ω → Matrix T V ℝ → Matrix T d ℝ)
    (θ : ReadParams Ω (d ⊕ β) dOut) (hH : DifferentiableAt ℝ (onWords H) θ.1)
    (η : ReadParams Ω (d ⊕ β) dOut) (c : T → V) :
    fderiv ℝ (onWords (readFam (dOut := dOut) β H)) θ η c
      = fderiv ℝ (onWords H) θ.1 η.1 c * rows_wr θ.2 + withOnes β (onWords H θ.1 c) * η.2 := by
  let init : ReadParams Ω (d ⊕ β) dOut →L[ℝ] Ω :=
    ContinuousLinearMap.fst ℝ Ω (Matrix (d ⊕ β) dOut ℝ)
  let last : ReadParams Ω (d ⊕ β) dOut →L[ℝ] Matrix (d ⊕ β) dOut ℝ :=
    ContinuousLinearMap.snd ℝ Ω (Matrix (d ⊕ β) dOut ℝ)
  have h1 : HasFDerivAt (fun θ' : ReadParams Ω (d ⊕ β) dOut => onWords H (init θ'))
      ((fderiv ℝ (onWords H) θ.1).comp init) θ :=
    HasFDerivAt.comp θ (g := onWords H) (f := init) hH.hasFDerivAt init.hasFDerivAt
  -- the product rule on every sequence
  have h2 : ∀ c : T → V, ∃ h' : ReadParams Ω (d ⊕ β) dOut →L[ℝ] Matrix T dOut ℝ,
      HasFDerivAt (fun θ' : ReadParams Ω (d ⊕ β) dOut => onWords (readFam β H) θ' c) h' θ ∧
        ∀ v, h' v = fderiv ℝ (onWords H) θ.1 v.1 c * rows_wr θ.2
          + withOnes β (onWords H θ.1 c) * v.2 := by
    intro c
    obtain ⟨h', hh', hv⟩ := hasFDerivAt_mul_wr
      (hasFDerivAt_withOnes_wr (β := β) (hasFDerivAt_pi'.1 h1 c)) last.hasFDerivAt
    exact ⟨h', hh', fun v => (hv v).trans (congrArg (· + _) (zeros_mul_wr _ _))⟩
  choose h' hh' hv using h2
  have h4 : HasFDerivAt (onWords (readFam (dOut := dOut) β H)) (ContinuousLinearMap.pi h') θ :=
    hasFDerivAt_pi.2 hh'
  rw [h4.fderiv]
  exact hv c η

variable [FiniteDimensional ℝ Ω]

omit [Fintype V] in
/-- The functional dimension on words and the pairs of `flatPairs_wr` add up to the number of
parameters. -/
private theorem funDimWords_add_flatPairs_wr [DecidableEq T]
    (H : Ω → Matrix T V ℝ → Matrix T d ℝ) (θ : ReadParams Ω (d ⊕ β) dOut)
    (hH : DifferentiableAt ℝ (onWords H) θ.1) :
    funDimWords (readFam (dOut := dOut) β H) θ + Module.finrank ℝ (flatPairs_wr
        (fderiv ℝ (onWords H) θ.1).toLinearMap (fun c => withOnes β (onWords H θ.1 c))
          (rows_wr θ.2))
      = Module.finrank ℝ (ReadParams Ω (d ⊕ β) dOut) := by
  -- the pairs are the kernel of the Jacobian
  have h : LinearMap.ker (fderiv ℝ (onWords (readFam (dOut := dOut) β H)) θ).toLinearMap
      = flatPairs_wr (fderiv ℝ (onWords H) θ.1).toLinearMap
        (fun c => withOnes β (onWords H θ.1 c)) (rows_wr θ.2) := by
    ext η
    constructor
    · intro hη c
      have h1 : fderiv ℝ (onWords (readFam (dOut := dOut) β H)) θ η = 0 := hη
      exact (fderiv_onWords_wr H θ hH η c).symm.trans (congrFun h1 c)
    · intro hη
      show fderiv ℝ (onWords (readFam (dOut := dOut) β H)) θ η = 0
      exact funext fun c => (fderiv_onWords_wr H θ hH η c).trans (hη c)
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (onWords (readFam (dOut := dOut) β H)) θ).toLinearMap
  rw [h] at h1
  exact h1

/-- What holds at almost all parameters holds at the values of an onto linear map at almost all
points. -/
private theorem ae_comp_wr {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (l : E →ₗ[ℝ] F)
    (hl : Function.Surjective l) (μ : Measure E) [μ.IsAddHaarMeasure] {p : F → Prop}
    (h : ∀ (μ' : Measure F) [μ'.IsAddHaarMeasure], ∀ᵐ θ' ∂μ', p θ') : ∀ᵐ θ ∂μ, p (l θ) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  have : ProperSpace F := FiniteDimensional.proper ℝ _
  -- the exceptional set lies in a measurable null set, whose preimage is null
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h Measure.addHaar))
  have h1 := (ae_comp_linearMap_mem_iff l μ Measure.addHaar hl hN.compl).2
    (compl_mem_ae_iff.2 hN0)
  refine h1.mono fun θ hθ => ?_
  by_contra hn
  exact hθ (hsub hn)

/-- What holds at almost all weights of the network with the outputs `o` holds at the columns `κ` of
almost all weights. -/
private theorem ae_cols_wr (κ : o ↪ dOut) (μ : Measure (ReadParams Ω (d ⊕ β) dOut))
    [μ.IsAddHaarMeasure] {p : ReadParams Ω (d ⊕ β) o → Prop}
    (h : ∀ (μ' : Measure (ReadParams Ω (d ⊕ β) o)) [μ'.IsAddHaarMeasure], ∀ᵐ θ' ∂μ', p θ') :
    ∀ᵐ θ ∂μ, p (cols_wr κ θ) := by
  -- the choice of columns is onto: fill the other columns with zeros
  refine ae_comp_wr (cols_wr κ) (fun ψ => ?_) μ h
  refine ⟨(ψ.1, Matrix.of fun i => Function.extend κ (ψ.2 i) 0),
    Prod.ext rfl (Matrix.ext fun i j => ?_)⟩
  exact κ.injective.extend_apply (ψ.2 i) 0 j

/-- At almost all weights the readout without the bias has a right inverse, if there are at least
`d` outputs. -/
private theorem ae_rightInv_wr [DecidableEq d] (hOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (ReadParams Ω (d ⊕ β) dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ R : Matrix dOut d ℝ, rows_wr θ.2 * R = (1 : Matrix d d ℝ) := by
  let l : ReadParams Ω (d ⊕ β) dOut →L[ℝ] Matrix dOut d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ => (rows_wr θ.2)ᵀ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (generically_rank_eq_card hOut).comp_linearMap l
    fun M => ⟨(0, Matrix.of fun i j => Sum.elim (fun i => M j i) (fun _ => 0) i), rfl⟩
  refine (h.ae μ).mono fun θ hθ => ?_
  have h1 : ((rows_wr θ.2)ᵀ).rank = Fintype.card d := hθ
  rw [Matrix.rank_transpose] at h1
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 h1)

end Outputs

omit [Fintype V] in
/-- **One bound for all readouts.** If on all sequences of words the network with `d` outputs and
the one with `d + 1` outputs have `ρ` redundant parameters at almost all weights, then so has the
network with any number `d_out ≥ d` of outputs, with or without a bias. -/
theorem ae_funDimWords_readFam (H : Ω → Matrix T V ℝ → Matrix T d ℝ)
    (hH : ∀ x, AnalyticOnNhd ℝ (fun ω => H ω x) Set.univ) {ρ : ℕ}
    (h₁ : ∀ (μ : Measure (ReadParams Ω (d ⊕ β) d)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      funDimWords (readFam (dOut := d) β H) θ + ρ = Module.finrank ℝ (ReadParams Ω (d ⊕ β) d))
    (h₂ : ∀ (μ : Measure (ReadParams Ω (d ⊕ β) (Option d))) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      funDimWords (readFam (dOut := Option d) β H) θ + ρ
        = Module.finrank ℝ (ReadParams Ω (d ⊕ β) (Option d)))
    {dOut : Type} [Fintype dOut] (hOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (ReadParams Ω (d ⊕ β) dOut)) [μ.IsAddHaarMeasure] : ∀ᵐ θ ∂μ,
      funDimWords (readFam (dOut := dOut) β H) θ + ρ
        = Module.finrank ℝ (ReadParams Ω (d ⊕ β) dOut) := by
  have hd : ∀ p, DifferentiableAt ℝ (onWords H) p := fun p =>
    differentiableAt_pi.2 fun c => (hH (Skips.oneHot c) p (Set.mem_univ p)).differentiableAt
  -- a right inverse of the readout at almost all weights of the two networks
  have h₁' : ∀ (μ : Measure (ReadParams Ω (d ⊕ β) d)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      (∃ R : Matrix d d ℝ, rows_wr θ.2 * R = (1 : Matrix d d ℝ))
        ∧ funDimWords (readFam (dOut := d) β H) θ + ρ
          = Module.finrank ℝ (ReadParams Ω (d ⊕ β) d) := fun μ _ =>
    (ae_rightInv_wr le_rfl μ).and (h₁ μ)
  have h₂' : ∀ (μ : Measure (ReadParams Ω (d ⊕ β) (Option d))) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      (∃ R : Matrix (Option d) d ℝ, rows_wr θ.2 * R = (1 : Matrix d d ℝ))
        ∧ funDimWords (readFam (dOut := Option d) β H) θ + ρ
          = Module.finrank ℝ (ReadParams Ω (d ⊕ β) (Option d)) := fun μ _ =>
    (ae_rightInv_wr (by rw [Fintype.card_option]; exact Nat.le_succ _) μ).and (h₂ μ)
  -- the pairs at the weights `ω` before the readout, for the readout `D` without the bias
  let pairs (ω : Ω) {o : Type} (D : Matrix d o ℝ) : ℕ :=
    Module.finrank ℝ (flatPairs_wr (fderiv ℝ (onWords H) ω).toLinearMap
      (fun c => withOnes β (onWords H ω c)) D)
  let null (ω : Ω) : ℕ := Module.finrank ℝ (nullCols_wr fun c => withOnes β (onWords H ω c))
  have hf : ∀ (ω : Ω) {o : Type} [Fintype o] (D : Matrix d o ℝ) (R : Matrix o d ℝ), D * R = 1 →
      pairs ω D + Fintype.card d * null ω
        = pairs ω (1 : Matrix d d ℝ) + Fintype.card o * null ω := fun ω _ _ D R hR =>
    finrank_flatPairs_wr _ _ D hR
  -- the count of the pairs from the functional dimension
  have hpairs : ∀ {o : Type} [Fintype o] (θ : ReadParams Ω (d ⊕ β) o),
      funDimWords (readFam (dOut := o) β H) θ + ρ = Module.finrank ℝ (ReadParams Ω (d ⊕ β) o) →
      pairs θ.1 (rows_wr θ.2) = ρ := fun θ h =>
    Nat.add_left_cancel ((funDimWords_add_flatPairs_wr H θ (hd _)).trans h.symm)
  rcases hOut.eq_or_lt with hc | hc
  · -- as many outputs as `d`
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc.le
    filter_upwards [ae_cols_wr ι μ h₁', ae_rightInv_wr hOut μ] with θ hθ hD
    obtain ⟨⟨R₁, hR₁⟩, hθ⟩ := hθ
    obtain ⟨R, hR⟩ := hD
    have e : _ + pairs θ.1 (rows_wr θ.2) = _ := funDimWords_add_flatPairs_wr H θ (hd _)
    have f := hf θ.1 _ R hR
    have f₁ := hf θ.1 _ R₁ hR₁
    have g₁ : pairs θ.1 (rows_wr (cols_wr ι θ).2) = ρ := hpairs (cols_wr ι θ) hθ
    rw [g₁] at f₁
    rw [← hc] at f
    rw [← e]
    omega
  · -- at least one output more
    obtain ⟨κ⟩ : Nonempty (Option d ↪ dOut) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option]; exact hc)
    filter_upwards [ae_cols_wr (Function.Embedding.some.trans κ) μ h₁', ae_cols_wr κ μ h₂',
      ae_rightInv_wr hOut μ] with θ hθ₁ hθ₂ hD
    obtain ⟨⟨R₁, hR₁⟩, hθ₁⟩ := hθ₁
    obtain ⟨⟨R₂, hR₂⟩, hθ₂⟩ := hθ₂
    obtain ⟨R, hR⟩ := hD
    have e : _ + pairs θ.1 (rows_wr θ.2) = _ := funDimWords_add_flatPairs_wr H θ (hd _)
    have f := hf θ.1 _ R hR
    have f₁ := hf θ.1 _ R₁ hR₁
    have f₂ := hf θ.1 _ R₂ hR₂
    have g₁ : pairs θ.1 (rows_wr (cols_wr (Function.Embedding.some.trans κ) θ).2) = ρ :=
      hpairs (cols_wr (Function.Embedding.some.trans κ) θ) hθ₁
    have g₂ : pairs θ.1 (rows_wr (cols_wr κ θ).2) = ρ := hpairs (cols_wr κ θ) hθ₂
    -- the two counts show that no column is mapped to `0` by what the readout reads
    rw [g₁] at f₁
    rw [g₂, Fintype.card_option, Nat.add_mul, Nat.one_mul] at f₂
    have hw : null θ.1 = 0 := by omega
    rw [hw] at f f₁
    rw [← e]
    omega

/-! ### Helpers: the softmax as a function of the differences with one output

The lemmas of this part are those of `HyperLatent/SoftmaxOutput.lean`, where they are private. -/

section Softmax

variable {T V d β Ω dOut : Type} [Fintype T] [Fintype V] [DecidableEq V] [Fintype d] [Fintype β]
  [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Fintype dOut] [DecidableEq dOut]

/-- The rank of the derivative does not change when a map `B` is composed with an onto linear map
`P` before it and with a differentiable map `G` that has a differentiable left inverse `H` after
it. The map `s` is a differentiable section of `P` through `θ`. Nothing is assumed on `B`: if it is
not differentiable, both derivatives are `0`. -/
private theorem finrank_range_fderiv_comp_ws {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (P : E →L[ℝ] E') (s : E' → E) (B : E' → F') (G : F' → F) (H : F → F') (θ : E)
    (hs : Differentiable ℝ s) (hPs : ∀ ψ, P (s ψ) = ψ) (hsθ : s (P θ) = θ)
    (hP : Function.Surjective P) (hG : Differentiable ℝ G)
    (hH : ∀ y, DifferentiableAt ℝ H (G y)) (hHG : ∀ y, H (G y) = y) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun x => G (B (P x))) θ).toLinearMap)
      = Module.finrank ℝ (LinearMap.range (fderiv ℝ B (P θ)).toLinearMap) := by
  by_cases hB : DifferentiableAt ℝ B (P θ)
  · -- the chain rule: the derivative is `G' ∘ B' ∘ P`
    have h1 : HasFDerivAt (fun x => B (P x)) ((fderiv ℝ B (P θ)).comp P) θ :=
      hB.hasFDerivAt.comp θ P.hasFDerivAt
    have h2 : HasFDerivAt (fun x => G (B (P x)))
        ((fderiv ℝ G (B (P θ))).comp ((fderiv ℝ B (P θ)).comp P)) θ :=
      (hG (B (P θ))).hasFDerivAt.comp θ h1
    -- `G'` is injective, as `H' ∘ G' = 1`
    have h3 : HasFDerivAt (fun y => H (G y))
        ((fderiv ℝ H (G (B (P θ)))).comp (fderiv ℝ G (B (P θ)))) (B (P θ)) :=
      (hH (B (P θ))).hasFDerivAt.comp (B (P θ)) (hG (B (P θ))).hasFDerivAt
    have h4 : HasFDerivAt (fun y => H (G y)) (ContinuousLinearMap.id ℝ F') (B (P θ)) := by
      simp only [hHG]
      exact hasFDerivAt_id _
    have h5 := h3.unique h4
    have hinj : Function.Injective (fderiv ℝ G (B (P θ))).toLinearMap := by
      intro a b hab
      have ha := DFunLike.congr_fun h5 a
      have hb := DFunLike.congr_fun h5 b
      have hab' : fderiv ℝ G (B (P θ)) a = fderiv ℝ G (B (P θ)) b := hab
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab']
    -- so the range is the image under `G'` of the range of `B'`
    have h6 : LinearMap.range (fderiv ℝ (fun x => G (B (P x))) θ).toLinearMap
        = (LinearMap.range (fderiv ℝ B (P θ)).toLinearMap).map
          (fderiv ℝ G (B (P θ))).toLinearMap := by
      rw [h2.fderiv]
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨P x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        obtain ⟨x, rfl⟩ := hP y
        exact ⟨x, rfl⟩
    rw [h6]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  · -- if the composition were differentiable at `θ`, then `B = H ∘ (G ∘ B ∘ P) ∘ s` would be too
    have hn : ¬ DifferentiableAt ℝ (fun x => G (B (P x))) θ := by
      intro hc
      apply hB
      have hc' : DifferentiableAt ℝ (fun x => G (B (P x))) (s (P θ)) := by rwa [hsθ]
      have h1 : DifferentiableAt ℝ (fun ψ => G (B (P (s ψ)))) (P θ) :=
        hc'.comp (P θ) (hs (P θ))
      simp only [hPs] at h1
      have h2 : DifferentiableAt ℝ (fun ψ => H (G (B ψ))) (P θ) :=
        (hH (B (P θ))).comp (P θ) h1
      simpa only [hHG] using h2
    rw [fderiv_zero_of_not_differentiableAt hB, fderiv_zero_of_not_differentiableAt hn]
    show Module.finrank ℝ (LinearMap.range (0 : E →ₗ[ℝ] F))
      = Module.finrank ℝ (LinearMap.range (0 : E' →ₗ[ℝ] F'))
    rw [LinearMap.range_zero, LinearMap.range_zero, finrank_bot, finrank_bot]

/-- The differences with the column `o`. -/
private def subCol_ws (o : dOut) (Z : Matrix T dOut ℝ) : Matrix T {j : dOut // j ≠ o} ℝ :=
  Matrix.of fun t j => Z t j - Z t o

/-- The softmax as a function of the differences with the column `o`, which gets the entry `0`. -/
private noncomputable def ofSub_ws (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) :
    Matrix T dOut ℝ :=
  Matrix.of fun t j => Real.exp (if h : j ≠ o then Y t ⟨j, h⟩ else 0)
    / ∑ k, Real.exp (if h : k ≠ o then Y t ⟨k, h⟩ else 0)

/-- The logarithms of the ratios `p_j / p_o`: the left inverse of `ofSub_ws`. -/
private noncomputable def logRatio_ws (o : dOut) (p : Matrix T dOut ℝ) :
    Matrix T {j : dOut // j ≠ o} ℝ :=
  Matrix.of fun t j => Real.log (p t j) - Real.log (p t o)

omit [Fintype T] in
/-- The softmax depends only on the differences with the column `o`. -/
private theorem softmaxRows_eq_ws (o : dOut) (Z : Matrix T dOut ℝ) :
    Skips.softmaxRows Z = ofSub_ws o (subCol_ws o Z) := by
  ext t j
  -- `exp (Z_j - Z_o) = exp Z_j / exp Z_o`, also for `j = o`
  have h : ∀ k, Real.exp (if h : k ≠ o then subCol_ws o Z t ⟨k, h⟩ else 0)
      = Real.exp (Z t k) / Real.exp (Z t o) := by
    intro k
    rw [← Real.exp_sub]
    by_cases hk : k = o
    · subst hk; simp
    · simp [hk, subCol_ws]
  simp only [Skips.softmaxRows, ofSub_ws, Matrix.of_apply, h]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

omit [DecidableEq dOut] in
/-- The sum of the exponentials is positive. -/
private theorem sum_exp_pos_ws (o : dOut) (f : dOut → ℝ) : 0 < ∑ k, Real.exp (f k) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨o, Finset.mem_univ o⟩

omit [Fintype T] in
/-- `logRatio_ws` is a left inverse of `ofSub_ws`. -/
private theorem logRatio_ofSub_ws (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) :
    logRatio_ws o (ofSub_ws o Y) = Y := by
  ext t j
  have hS := (sum_exp_pos_ws o fun k => if h : k ≠ o then Y t ⟨k, h⟩ else 0).ne'
  simp only [logRatio_ws, ofSub_ws, Matrix.of_apply]
  rw [Real.log_div (Real.exp_pos _).ne' hS, Real.log_div (Real.exp_pos _).ne' hS,
    Real.log_exp, Real.log_exp]
  simp [j.2]

omit [Fintype T] in
/-- The entries of `ofSub_ws` are positive. -/
private theorem ofSub_pos_ws (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) (t : T) (j : dOut) :
    0 < ofSub_ws o Y t j :=
  div_pos (Real.exp_pos _) (sum_exp_pos_ws o _)

/-- The softmax of a batch is a differentiable function of the differences. -/
private theorem differentiable_ofSub_ws {ι : Type*} [Fintype ι] (o : dOut) :
    Differentiable ℝ (fun (Y : ι → Matrix T {j : dOut // j ≠ o} ℝ) i => ofSub_ws o (Y i)) := by
  -- every entry is a differentiable function
  have hc : ∀ (i : ι) (t : T) (k : dOut), Differentiable ℝ
      (fun Y : ι → T → {j : dOut // j ≠ o} → ℝ => if h : k ≠ o then Y i t ⟨k, h⟩ else 0) := by
    intro i t k
    by_cases hk : k = o
    · simp [hk]
    · simp only [ne_eq, hk, not_false_eq_true, dite_true]
      fun_prop
  refine differentiable_pi.2 fun i => differentiable_pi.2 fun t => differentiable_pi.2 fun j => ?_
  have hsum : Differentiable ℝ (fun Y : ι → T → {j : dOut // j ≠ o} → ℝ =>
      ∑ k, Real.exp (if h : k ≠ o then Y i t ⟨k, h⟩ else 0)) :=
    Differentiable.fun_sum fun k _ => (hc i t k).exp
  -- the quotient is the product with the inverse of the sum
  simp only [ofSub_ws, Matrix.of_apply, div_eq_mul_inv]
  exact ((hc i t j).exp).fun_mul (hsum.fun_inv fun Y => (sum_exp_pos_ws o _).ne')

/-- `logRatio_ws` on a batch is differentiable at positive entries. -/
private theorem differentiableAt_logRatio_ws {ι : Type*} [Fintype ι] (o : dOut)
    (p : ι → Matrix T dOut ℝ) (hp : ∀ i t j, 0 < p i t j) :
    DifferentiableAt ℝ (fun (q : ι → Matrix T dOut ℝ) i => logRatio_ws o (q i)) p := by
  have hc : ∀ (i : ι) (t : T) (k : dOut), DifferentiableAt ℝ
      (fun q : ι → T → dOut → ℝ => q i t k) p := by
    intro i t k
    fun_prop
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun t =>
    differentiableAt_pi.2 fun j => ?_
  exact ((hc i t j).log (hp i t j).ne').fun_sub ((hc i t o).log (hp i t o).ne')

/-- The weights with the readout `D_j - D_o`, `j ≠ o`, as a linear map of the weights. -/
private def subLogit_ws (o : dOut) :
    ReadParams Ω (d ⊕ β) dOut →ₗ[ℝ] ReadParams Ω (d ⊕ β) {j : dOut // j ≠ o} where
  toFun θ := (θ.1, Matrix.of fun i j => θ.2 i j - θ.2 i o)
  map_add' θ η := by
    refine Prod.ext rfl (Matrix.ext fun i j => ?_)
    exact add_sub_add_comm (θ.2 i j) (η.2 i j) (θ.2 i o) (η.2 i o)
  map_smul' c θ := by
    refine Prod.ext rfl (Matrix.ext fun i j => ?_)
    exact (mul_sub c (θ.2 i j) (θ.2 i o)).symm

/-- The linear right inverse of `subLogit_ws`: the column `o` of the readout is `0`. -/
private def addLogit_ws (o : dOut) :
    ReadParams Ω (d ⊕ β) {j : dOut // j ≠ o} →ₗ[ℝ] ReadParams Ω (d ⊕ β) dOut where
  toFun ψ := (ψ.1, Matrix.of fun i j => if h : j ≠ o then ψ.2 i ⟨j, h⟩ else 0)
  map_add' θ η := by
    refine Prod.ext rfl (Matrix.ext fun i j => ?_)
    show (if h : j ≠ o then θ.2 i ⟨j, h⟩ + η.2 i ⟨j, h⟩ else 0)
      = (if h : j ≠ o then θ.2 i ⟨j, h⟩ else 0) + (if h : j ≠ o then η.2 i ⟨j, h⟩ else 0)
    by_cases hj : j = o <;> simp [hj]
  map_smul' c θ := by
    refine Prod.ext rfl (Matrix.ext fun i j => ?_)
    show (if h : j ≠ o then c * θ.2 i ⟨j, h⟩ else 0)
      = c * (if h : j ≠ o then θ.2 i ⟨j, h⟩ else 0)
    by_cases hj : j = o <;> simp [hj]

/-- `addLogit_ws` is a right inverse of `subLogit_ws`. -/
private theorem subLogit_addLogit_ws (o : dOut)
    (ψ : ReadParams Ω (d ⊕ β) {j : dOut // j ≠ o}) : subLogit_ws o (addLogit_ws o ψ) = ψ := by
  refine Prod.ext rfl (Matrix.ext fun i j => ?_)
  show (if h : (j : dOut) ≠ o then ψ.2 i ⟨j, h⟩ else 0)
    - (if h : o ≠ o then ψ.2 i ⟨o, h⟩ else 0) = ψ.2 i j
  simp [j.2]

omit [Fintype T] [Fintype V] [DecidableEq V] in
/-- The network with the softmax as a function of the network with one output less. -/
private theorem softmaxReadFam_eq_ws (H : Ω → Matrix T V ℝ → Matrix T d ℝ) (o : dOut)
    (θ : ReadParams Ω (d ⊕ β) dOut) (x : Matrix T V ℝ) :
    softmaxReadFam β H θ x = ofSub_ws o (readFam β H (subLogit_ws o θ) x) := by
  -- the outputs with one output less are the differences of the outputs
  have h : readFam β H (subLogit_ws o θ) x = subCol_ws o (readFam β H θ x) := by
    ext t j
    show ∑ i, withOnes β (H θ.1 x) t i * (θ.2 i j - θ.2 i o)
      = ∑ i, withOnes β (H θ.1 x) t i * θ.2 i j - ∑ i, withOnes β (H θ.1 x) t i * θ.2 i o
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h, ← softmaxRows_eq_ws]
  rfl

variable [FiniteDimensional ℝ Ω]

/-- **The functional dimension on words with a softmax at the end** is that of the network with one
output less, at the weights with the readout `D_j - D_o`. -/
private theorem funDimWords_softmaxReadFam_ws [DecidableEq T] (H : Ω → Matrix T V ℝ → Matrix T d ℝ)
    (o : dOut) (θ : ReadParams Ω (d ⊕ β) dOut) :
    funDimWords (softmaxReadFam β H) θ
      = funDimWords (readFam (dOut := {j : dOut // j ≠ o}) β H) (subLogit_ws o θ) := by
  -- the linear map and its right inverse, as continuous maps
  let P := LinearMap.toContinuousLinearMap (subLogit_ws (d := d) (β := β) (Ω := Ω) o)
  let Q := LinearMap.toContinuousLinearMap (addLogit_ws (d := d) (β := β) (Ω := Ω) o)
  have hPQ : ∀ ψ, P (Q ψ) = ψ := subLogit_addLogit_ws o
  have hfun : onWords (V := V) (T := T) (softmaxReadFam (dOut := dOut) β H)
      = fun q c => ofSub_ws o (onWords (readFam β H) (P q) c) :=
    funext fun q => funext fun c => softmaxReadFam_eq_ws H o q (Skips.oneHot c)
  unfold funDimWords
  rw [hfun]
  exact finrank_range_fderiv_comp_ws P (fun ψ => θ + (Q ψ - Q (P θ)))
    (onWords (readFam (dOut := {j : dOut // j ≠ o}) β H))
    (fun Y c => ofSub_ws o (Y c)) (fun p c => logRatio_ws o (p c)) θ
    ((Q.differentiable.sub_const _).const_add _)
    (fun ψ => by rw [map_add, map_sub, hPQ, hPQ]; abel)
    (by simp only [sub_self, add_zero])
    (fun ψ => ⟨_, hPQ ψ⟩) (differentiable_ofSub_ws o)
    (fun Y => differentiableAt_logRatio_ws o _ fun i t j => ofSub_pos_ws o (Y i) t j)
    (fun Y => funext fun i => logRatio_ofSub_ws o (Y i))

/-- The network with one output less has `d` parameters less, and one less with a bias. -/
private theorem finrank_subLogit_ws (o : dOut) : Module.finrank ℝ (ReadParams Ω (d ⊕ β) dOut)
    = Module.finrank ℝ (ReadParams Ω (d ⊕ β) {j : dOut // j ≠ o})
      + (Fintype.card d + Fintype.card β) := by
  -- `dOut` has one element more than `{j // j ≠ o}`
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  show Module.finrank ℝ (Ω × Matrix (d ⊕ β) dOut ℝ)
    = Module.finrank ℝ (Ω × Matrix (d ⊕ β) {j : dOut // j ≠ o} ℝ) + _
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, hc,
    Fintype.card_sum]
  ring

end Softmax

omit [DecidableEq d] in
/-- **A softmax at the end.** If the network with one output less has `ρ` redundant parameters at
almost all weights, the network with a softmax at the end has `d` more, and one more with a bias. -/
theorem ae_funDimWords_softmaxReadFam {dOut : Type} [Fintype dOut] [DecidableEq dOut]
    (H : Ω → Matrix T V ℝ → Matrix T d ℝ) (o : dOut) {ρ : ℕ}
    (μ : Measure (ReadParams Ω (d ⊕ β) dOut)) [μ.IsAddHaarMeasure]
    (h : ∀ (μ' : Measure (ReadParams Ω (d ⊕ β) {j : dOut // j ≠ o})) [μ'.IsAddHaarMeasure],
      ∀ᵐ θ' ∂μ', funDimWords (readFam (dOut := {j : dOut // j ≠ o}) β H) θ' + ρ
        = Module.finrank ℝ (ReadParams Ω (d ⊕ β) {j : dOut // j ≠ o})) :
    ∀ᵐ θ ∂μ, funDimWords (softmaxReadFam β H) θ + (Fintype.card d + Fintype.card β + ρ)
      = Module.finrank ℝ (ReadParams Ω (d ⊕ β) dOut) := by
  refine (ae_comp_wr (subLogit_ws o) (fun ψ => ⟨_, subLogit_addLogit_ws o ψ⟩) μ h).mono
    fun θ hθ => ?_
  rw [funDimWords_softmaxReadFam_ws H o θ, finrank_subLogit_ws o, ← hθ]
  ring

end LSTM
