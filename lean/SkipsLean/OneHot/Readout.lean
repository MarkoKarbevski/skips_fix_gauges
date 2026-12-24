import SkipsLean.OneHot.Theorem
import SkipsLean.OneHot.LaterStates

/-!
# One-hot inputs: a bound on the vocabulary that does not depend on the readout

Paper (extended abstract): Theorem "One-hot inputs": "If the vocabulary is large enough, with a
bound that depends only on `T` and on the layers, then for almost all weights the functional
dimension on one-hot inputs is the following." Its proof: "For the lower bounds we may assume that
`d_out = d_model`, so the size of the vocabulary does not depend on `d_out`. Indeed, let `D_1` be
the first `d_model` columns of `D`. Where the network with the readout `D_1` attains its bound, its
flat directions are those of the symmetries, for almost all weights. None of them moves `D_1`
alone, so the rows of `χ(h_L)` on all sequences span `ℝ^{1×d_model}`. The other columns of `D` enter
only the other outputs, so they raise the rank by the number `d_model (d_out - d_model)` of their
entries."

The theorems of `OneHot/Theorem.lean` give a bound `V₀` for every readout. Here one `V₀` serves all
numbers `d_out ≥ d_model` of outputs (`d_out > d_model` with a softmax at the end). The names are
those of `OneHot/Theorem.lean` with `_readout` at the end.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

/-! ### Helpers: the kernel of the Jacobian for two readouts -/

section Kernel

variable {Ω N T d o : Type*} [AddCommGroup Ω] [Module ℝ Ω] [Fintype d]

/-- Helper: the pairs `(η, H)` with `B(η)_c D + Y_c H = 0` for all `c`. For the network, `η` is a
direction at the weights before the readout `D`, `Y_c` is the normalized last hidden state on the
context `c`, `B` its derivative and `H` a direction at `D`. -/
private def flatPairs_rdo (B : Ω →ₗ[ℝ] (N → Matrix T d ℝ)) (Y : N → Matrix T d ℝ)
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

/-- Helper: the matrices `H` with `Y_c H = 0` for all `c`. -/
private def nullMats_rdo (Y : N → Matrix T d ℝ) (o : Type*) : Submodule ℝ (Matrix d o ℝ) where
  carrier := {H | ∀ c, Y c * H = 0}
  zero_mem' := fun _ => Matrix.mul_zero _
  add_mem' := fun {p q} hp hq c => by rw [Matrix.mul_add, hp c, hq c, add_zero]
  smul_mem' := fun a p hp c => by rw [Matrix.mul_smul, hp c, smul_zero]

/-- Helper: the columns `v` with `Y_c v = 0` for all `c`. -/
private def nullCols_rdo (Y : N → Matrix T d ℝ) : Submodule ℝ (d → ℝ) where
  carrier := {v | ∀ c, Y c *ᵥ v = 0}
  zero_mem' := fun _ => Matrix.mulVec_zero _
  add_mem' := fun {p q} hp hq c => by rw [Matrix.mulVec_add, hp c, hq c, add_zero]
  smul_mem' := fun a p hp c => by rw [Matrix.mulVec_smul, hp c, smul_zero]

/-- Helper: such a matrix has any such columns. -/
private theorem finrank_nullMats_rdo [Fintype o] (Y : N → Matrix T d ℝ) :
    Module.finrank ℝ (nullMats_rdo Y o)
      = Fintype.card o * Module.finrank ℝ (nullCols_rdo Y) := by
  let e : nullMats_rdo Y o ≃ₗ[ℝ] (o → nullCols_rdo Y) :=
    { toFun := fun H j => ⟨fun i => H.1 i j,
        fun c => funext fun t => congrFun (congrFun (H.2 c) t) j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨Matrix.of fun i j => (v j).1 i,
        fun c => Matrix.ext fun t j => congrFun ((v j).2 c) t⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Helper: **how the kernel depends on the readout.** If `D` has a right inverse `R`, the pairs for
`D` and the pairs for the readout `1` correspond to each other, up to matrices that `Y` maps to `0`:
`(η, H), M' ↦ (η, M), H - M D` with `M = H R + M'`. -/
private theorem finrank_flatPairs_rdo [FiniteDimensional ℝ Ω] [Fintype o] [DecidableEq d]
    (B : Ω →ₗ[ℝ] (N → Matrix T d ℝ)) (Y : N → Matrix T d ℝ) (D : Matrix d o ℝ)
    {R : Matrix o d ℝ} (hR : D * R = 1) :
    Module.finrank ℝ (flatPairs_rdo B Y D) + Fintype.card d * Module.finrank ℝ (nullCols_rdo Y)
      = Module.finrank ℝ (flatPairs_rdo B Y (1 : Matrix d d ℝ))
        + Fintype.card o * Module.finrank ℝ (nullCols_rdo Y) := by
  -- `(η, M)` is a pair for the readout `1`
  have h1 : ∀ (p : flatPairs_rdo B Y D) (M' : nullMats_rdo Y d) (c : N),
      B p.1.1 c + Y c * (p.1.2 * R + M'.1) = 0 := by
    intro p M' c
    have h := congrArg (· * R) (p.2 c)
    simp only [Matrix.add_mul, Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.zero_mul] at h
    rw [Matrix.mul_add, M'.2 c, add_zero, h]
  let e : (flatPairs_rdo B Y D × nullMats_rdo Y d) ≃ₗ[ℝ]
      (flatPairs_rdo B Y (1 : Matrix d d ℝ) × nullMats_rdo Y o) :=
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
  rw [Module.finrank_prod, Module.finrank_prod, finrank_nullMats_rdo, finrank_nullMats_rdo] at h
  exact h

end Kernel

/-! ### Helpers: the outputs on all contexts as a product with the readout -/

section Outputs

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dOut] [Fintype V]
variable {o : Type*} [Fintype o]

/-- Helper: the weights with the columns `κ` of the readout. -/
private def cols_rdo {A : Arch T d L} (κ : o → dOut) (θ : Params A V dOut) : Params A V o :=
  ⟨θ.E, θ.read, θ.write, θ.D.submatrix id κ⟩

omit [Fintype T] [Fintype d] [Fintype dOut] [Fintype V] [Fintype o] in
/-- Helper: the weights before the readout do not depend on the choice of columns. -/
private theorem cols_cols_rdo {A : Arch T d L} (κ : o → dOut) (θ : Params A V dOut) :
    cols_rdo Empty.elim (cols_rdo κ θ) = cols_rdo Empty.elim θ :=
  Params.ext' rfl (fun _ => rfl) (fun _ => rfl) (Matrix.ext fun _ j => j.elim)

omit [Fintype T] [Fintype d] [Fintype dOut] [Fintype V] in
/-- Helper: nor on taking the differences with one output. -/
private theorem cols_subLogit_rdo [DecidableEq dOut] {A : Arch T d L} (o : dOut)
    (θ : Params A V dOut) : cols_rdo Empty.elim θ = cols_rdo Empty.elim (θ.subLogit o) :=
  Params.ext' rfl (fun _ => rfl) (fun _ => rfl) (Matrix.ext fun _ j => j.elim)

/-- Helper: `cols_rdo κ` as a linear map. -/
private def colsLin_rdo (A : Arch T d L) (κ : o → dOut) : Params A V dOut →ₗ[ℝ] Params A V o where
  toFun := cols_rdo κ
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Helper: the weights as the weights before the readout and the readout. -/
private def splitD_rdo (A : Arch T d L) :
    Params A V dOut ≃ₗ[ℝ] (Params A V Empty × Matrix d dOut ℝ) where
  toFun θ := (cols_rdo Empty.elim θ, θ.D)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1.E, p.1.read, p.1.write, p.2⟩
  left_inv _ := rfl
  right_inv _ := Prod.ext (Params.ext' rfl (fun _ => rfl) (fun _ => rfl)
    (Matrix.ext fun _ j => j.elim)) rfl

/-- Helper: the normalized last hidden states on all contexts, as a function of the weights before
the readout. -/
private def lastState_rdo [DecidableEq V] (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (ω : Params A V Empty) : (T → V) → Matrix T d ℝ :=
  fun c => A.χ (hidden A S ω (oneHot c) (Fin.last L))

/-- Helper: the product rule for matrix-valued maps (the private `hasFDerivAt_mul_SW`). -/
private theorem hasFDerivAt_mul_rdo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

variable [DecidableEq T] [DecidableEq V]

omit [DecidableEq T] in
/-- Helper: the derivative of the outputs on all contexts. -/
private theorem fderiv_evalContexts_rdo (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Params A V dOut)
    (hX : DifferentiableAt ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)) (η : Params A V dOut)
    (c : T → V) :
    fderiv ℝ (evalContexts A S) θ η c
      = fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ) (cols_rdo Empty.elim η) c * θ.D
        + lastState_rdo A S (cols_rdo Empty.elim θ) c * η.D := by
  -- the weights before the readout, and the readout, are linear functions of the weights
  let l₀ : Params A V dOut →L[ℝ] Params A V Empty :=
    LinearMap.toContinuousLinearMap (colsLin_rdo A Empty.elim)
  let lD : Params A V dOut →L[ℝ] Matrix d dOut ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 : HasFDerivAt (fun θ' : Params A V dOut => lastState_rdo A S (l₀ θ'))
      ((fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).comp l₀) θ :=
    HasFDerivAt.comp θ (g := lastState_rdo A S) hX.hasFDerivAt l₀.hasFDerivAt
  -- the product rule on every context
  have h2 : ∀ c : T → V, ∃ h' : Params A V dOut →L[ℝ] Matrix T dOut ℝ,
      HasFDerivAt (fun θ' : Params A V dOut => evalContexts A S θ' c) h' θ ∧
        ∀ v, h' v = fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)
            (cols_rdo Empty.elim v) c * θ.D
          + lastState_rdo A S (cols_rdo Empty.elim θ) c * v.D := by
    intro c
    have h3 := hasFDerivAt_pi'.1 h1 c
    obtain ⟨h', hh', hv⟩ := hasFDerivAt_mul_rdo h3 lD.hasFDerivAt
    exact ⟨h', hh', hv⟩
  choose h' hh' hv using h2
  have h4 : HasFDerivAt (evalContexts (dOut := dOut) A S) (ContinuousLinearMap.pi h') θ :=
    hasFDerivAt_pi.2 hh'
  rw [h4.fderiv]
  exact hv c η

omit [DecidableEq T] in
/-- Helper: the functional dimension and the pairs of `flatPairs_rdo` add up to `P`. -/
private theorem funDimOneHot_add_flatPairs_rdo (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Params A V dOut)
    (hX : DifferentiableAt ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)) :
    funDimOneHot A S θ + Module.finrank ℝ (flatPairs_rdo
        (fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).toLinearMap
        (lastState_rdo A S (cols_rdo Empty.elim θ)) θ.D)
      = Module.finrank ℝ (Params A V dOut) := by
  -- the pairs are the kernel of the Jacobian
  have h : LinearMap.ker (fderiv ℝ (evalContexts A S) θ).toLinearMap
      = (flatPairs_rdo (fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).toLinearMap
        (lastState_rdo A S (cols_rdo Empty.elim θ)) θ.D).comap (splitD_rdo A).toLinearMap := by
    ext η
    constructor
    · intro hη c
      have h1 : fderiv ℝ (evalContexts A S) θ η = 0 := hη
      exact (fderiv_evalContexts_rdo A S θ hX η c).symm.trans (congrFun h1 c)
    · intro hη
      show fderiv ℝ (evalContexts A S) θ η = 0
      exact funext fun c => (fderiv_evalContexts_rdo A S θ hX η c).trans (hη c)
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (evalContexts (dOut := dOut) A S) θ).toLinearMap
  rw [h, ((splitD_rdo (V := V) (dOut := dOut) A).ofSubmodule' _).finrank_eq] at h1
  exact h1

omit [DecidableEq T] in
/-- Helper: **the step to more outputs, at one choice of the weights.** Let the readouts be onto. If
the network with the columns `ι` of the readout, as many as `d`, and the network with the columns
`κ`, one more, have the functional dimension `P - m`, then so does the whole network. -/
private theorem funDimOneHot_of_cols_rdo [DecidableEq d] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut)
    (hX : DifferentiableAt ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)) {o₁ o₂ : Type*}
    [Fintype o₁] [Fintype o₂] (ι : o₁ → dOut) (κ : o₂ → dOut)
    (h₁ : Fintype.card o₁ = Fintype.card d)
    (hD : ∃ R : Matrix dOut d ℝ, θ.D * R = 1) (hD₁ : ∃ R : Matrix o₁ d ℝ, (cols_rdo ι θ).D * R = 1)
    (hD₂ : ∃ R : Matrix o₂ d ℝ, (cols_rdo κ θ).D * R = 1) {m : ℕ}
    (hm₁ : funDimOneHot A S (cols_rdo ι θ) + m = Module.finrank ℝ (Params A V o₁))
    (hm₂ : funDimOneHot A S (cols_rdo κ θ) + m = Module.finrank ℝ (Params A V o₂))
    (h₂ : Fintype.card dOut = Fintype.card d ∨ Fintype.card o₂ = Fintype.card d + 1) :
    funDimOneHot A S θ + m = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨R, hR⟩ := hD
  obtain ⟨R₁, hR₁⟩ := hD₁
  obtain ⟨R₂, hR₂⟩ := hD₂
  -- the three networks have the same weights before the readout
  have e := funDimOneHot_add_flatPairs_rdo A S θ hX
  have e₁ := funDimOneHot_add_flatPairs_rdo A S (cols_rdo ι θ) (by rwa [cols_cols_rdo])
  have e₂ := funDimOneHot_add_flatPairs_rdo A S (cols_rdo κ θ) (by rwa [cols_cols_rdo])
  rw [cols_cols_rdo] at e₁ e₂
  have f := finrank_flatPairs_rdo
    (fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).toLinearMap
    (lastState_rdo A S (cols_rdo Empty.elim θ)) θ.D hR
  have f₁ := finrank_flatPairs_rdo
    (fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).toLinearMap
    (lastState_rdo A S (cols_rdo Empty.elim θ)) (cols_rdo ι θ).D hR₁
  have f₂ := finrank_flatPairs_rdo
    (fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).toLinearMap
    (lastState_rdo A S (cols_rdo Empty.elim θ)) (cols_rdo κ θ).D hR₂
  have g₁ : Module.finrank ℝ (flatPairs_rdo
      (fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).toLinearMap
      (lastState_rdo A S (cols_rdo Empty.elim θ)) (cols_rdo ι θ).D) = m :=
    Nat.add_left_cancel (e₁.trans hm₁.symm)
  have g₂ : Module.finrank ℝ (flatPairs_rdo
      (fderiv ℝ (lastState_rdo A S) (cols_rdo Empty.elim θ)).toLinearMap
      (lastState_rdo A S (cols_rdo Empty.elim θ)) (cols_rdo κ θ).D) = m :=
    Nat.add_left_cancel (e₂.trans hm₂.symm)
  rw [g₁, h₁] at f₁
  rw [g₂] at f₂
  rw [← e]
  congr 1
  rcases h₂ with h₂ | h₂
  · -- no more outputs than `d`
    rw [h₂] at f
    omega
  · -- the two counts show that no column is mapped to `0` by the last hidden states
    rw [h₂, Nat.add_mul, Nat.one_mul] at f₂
    have hw : Module.finrank ℝ (nullCols_rdo (lastState_rdo A S (cols_rdo Empty.elim θ))) = 0 := by
      omega
    rw [hw] at f f₁
    omega

end Outputs

/-! ### Helpers: from `d` and `d + 1` outputs to any number of outputs, at almost all weights -/

section AlmostAll

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq V] in
/-- Helper: a readout with an invertible square part is onto. -/
private theorem exists_rightInv_rdo {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (M : Matrix m n ℝ) (c : m ↪ n) (h : IsUnit (M.submatrix id c).det) :
    ∃ R : Matrix n m ℝ, M * R = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 (rank_eq_card_of_isUnit_det M c h))

omit [DecidableEq V] [Fintype T] [DecidableEq T] in
/-- Helper: what holds at almost all weights of the network with the outputs `o` holds at the
columns `κ` of almost all weights (as `ae_subLogit`). -/
private theorem ae_cols_rdo {o : Type*} [Fintype o] {A : Arch T d L} (κ : o ↪ dOut)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] {p : Params A V o → Prop}
    (h : ∀ᵐ θ ∂(Measure.addHaar : Measure (Params A V o)), p θ) :
    ∀ᵐ θ ∂μ, p (cols_rdo κ θ) := by
  -- the choice of columns is onto: fill the other columns with zeros
  have hsurj : Function.Surjective (colsLin_rdo (V := V) A κ) := by
    intro ψ
    refine ⟨⟨ψ.E, ψ.read, ψ.write, Matrix.of fun i => Function.extend κ (ψ.D i) 0⟩,
      Params.ext' rfl (fun _ => rfl) (fun _ => rfl) (Matrix.ext fun i j => ?_)⟩
    exact κ.injective.extend_apply (ψ.D i) 0 j
  -- the exceptional set lies in a measurable null set, whose preimage is null
  rw [ae_iff] at h
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null h
  have hc : ∀ᵐ y ∂(Measure.addHaar : Measure (Params A V o)), y ∈ Nᶜ :=
    measure_eq_zero_iff_ae_notMem.1 hN0
  have h1 := (ae_comp_linearMap_mem_iff (colsLin_rdo A κ) μ Measure.addHaar hsurj hN.compl).2 hc
  refine h1.mono fun θ hθ => ?_
  by_contra hn
  exact hθ (hsub hn)

omit [DecidableEq T] in
/-- Helper: **the step to more outputs at almost all weights.** `p` is a condition on the weights
before the readout under which the last hidden states are differentiable there. -/
private theorem ae_readout_rdo (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (μ : Measure (Params A V dOut))
    [μ.IsAddHaarMeasure] {m : ℕ} (p : Params A V Empty → Prop)
    (hX : ∀ ω, p ω → DifferentiableAt ℝ (lastState_rdo A S) ω)
    (h₁ : ∀ᵐ θ ∂(Measure.addHaar : Measure (Params A V d)), p (cols_rdo Empty.elim θ) →
      funDimOneHot A S θ + m = Module.finrank ℝ (Params A V d))
    (h₂ : ∀ᵐ θ ∂(Measure.addHaar : Measure (Params A V (Option d))), p (cols_rdo Empty.elim θ) →
      funDimOneHot A S θ + m = Module.finrank ℝ (Params A V (Option d))) :
    ∀ᵐ θ ∂μ, p (cols_rdo Empty.elim θ) →
      funDimOneHot A S θ + m = Module.finrank ℝ (Params A V dOut) := by
  classical
  rcases hdOut.eq_or_lt with hc | hc
  · -- as many outputs as `d`
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc.le
    filter_upwards [ae_cols_rdo ι μ h₁, ae_isUnit_det_submatrix μ] with θ h₃ hθ hp
    rw [cols_cols_rdo] at h₃
    exact funDimOneHot_of_cols_rdo A S θ (hX _ hp) ι ι rfl
      (exists_rightInv_rdo _ ι (hθ.2.1 ι))
      (exists_rightInv_rdo _ (Function.Embedding.refl d) (hθ.2.1 ι))
      (exists_rightInv_rdo _ (Function.Embedding.refl d) (hθ.2.1 ι)) (h₃ hp) (h₃ hp)
      (Or.inl hc.symm)
  · -- at least one output more
    obtain ⟨κ⟩ : Nonempty (Option d ↪ dOut) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option]; exact hc)
    let ι : d ↪ dOut := Function.Embedding.some.trans κ
    filter_upwards [ae_cols_rdo ι μ h₁, ae_cols_rdo κ μ h₂, ae_isUnit_det_submatrix μ]
      with θ h₃ h₄ hθ hp
    rw [cols_cols_rdo] at h₃ h₄
    exact funDimOneHot_of_cols_rdo A S θ (hX _ hp) ι κ rfl
      (exists_rightInv_rdo _ ι (hθ.2.1 ι))
      (exists_rightInv_rdo _ (Function.Embedding.refl d) (hθ.2.1 ι))
      (exists_rightInv_rdo _ Function.Embedding.some (hθ.2.1 ι)) (h₃ hp) (h₄ hp)
      (Or.inr Fintype.card_option)

/-! ### Helpers: the last hidden states are differentiable -/

omit [DecidableEq T] [Fintype T] [Fintype d] [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_rdo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f x, g x)).comp₂ hf hg

omit [Fintype T] [DecidableEq T] [DecidableEq V] in
/-- Helper: a linear map of the parameters is analytic. -/
private theorem analyticAt_lin_rdo {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A V dOut →ₗ[ℝ] F) (θ : Params A V dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [DecidableEq T] [DecidableEq V] in
/-- Helper (the private `analyticAt_hidden_skips_lst`): `h_j` is analytic in the weights where `χ`
is analytic at the earlier hidden states. -/
private theorem analyticAt_hidden_rdo (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A V dOut) (x : Matrix T V ℝ)
    (h : ∀ i, AnalyticAt ℝ A.χ (hidden A S θ x i)) (j : Fin (L + 1)) :
    AnalyticAt ℝ (fun θ' : Params A V dOut => hidden A S θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    simp only [hidden_zero]
    exact analyticAt_matMul_rdo analyticAt_const
      (analyticAt_lin_rdo (Params.linE (A := A) (dIn := V) (dOut := dOut)) θ)
  | succ ℓ ih =>
    have hN : AnalyticAt ℝ (fun θ' : Params A V dOut => A.χ (hidden A S θ' x ℓ.castSucc)) θ :=
      AnalyticAt.comp (f := fun θ' : Params A V dOut => hidden A S θ' x ℓ.castSucc) (x := θ)
        (h ℓ.castSucc) ih
    simp only [hidden_succ]
    exact (analyticAt_matMul_rdo ih analyticAt_const).add
      (analyticAt_matMul_rdo ((hf ℓ _ (Set.mem_univ _)).comp (analyticAt_matMul_rdo hN
        (analyticAt_lin_rdo (Params.linRead (A := A) (dIn := V) (dOut := dOut) ℓ) θ)))
        (analyticAt_lin_rdo (Params.linWrite (A := A) (dIn := V) (dOut := dOut) ℓ) θ))

omit [DecidableEq T] in
/-- Helper: the last hidden states on all contexts are differentiable where `χ` is analytic at all
hidden states. -/
private theorem differentiableAt_lastState_rdo (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (ω : Params A V Empty)
    (h : ∀ (c : T → V) i, AnalyticAt ℝ A.χ (hidden A S ω (oneHot c) i)) :
    DifferentiableAt ℝ (lastState_rdo A S) ω := by
  refine differentiableAt_pi.2 fun c => ?_
  have h1 : AnalyticAt ℝ (fun ω' : Params A V Empty =>
      A.χ (hidden A S ω' (oneHot c) (Fin.last L))) ω :=
    AnalyticAt.comp (f := fun ω' : Params A V Empty => hidden A S ω' (oneHot c) (Fin.last L))
      (x := ω) (h c _) (analyticAt_hidden_rdo A S hf ω (oneHot c) (h c) _)
  exact h1.differentiableAt

omit [Fintype T] [DecidableEq T] in
/-- Helper: weights that can be joined to weights with equal words stay so under a continuous map
of the weights that changes the readout only. -/
private theorem joined_map_rdo {o₁ o₂ : Type*} [Fintype o₁] [Fintype o₂] {A : Arch T d L}
    (f : Params A V o₁ → Params A V o₂) (hf : Continuous f) (hE : ∀ θ, (f θ).E = θ.E)
    (hh : ∀ θ x, hidden A 0 (f θ) x = hidden A 0 θ x) {θ : Params A V o₁}
    (h : JoinedToEqualWords A θ) : JoinedToEqualWords A (f θ) := by
  obtain ⟨θ₀, hE₀, hθ⟩ := h
  have h₀ : θ₀ ∈ nonzeroContexts A := connectedComponentIn_nonempty_iff.1 ⟨θ, hθ⟩
  have hsub : f '' connectedComponentIn (nonzeroContexts A) θ₀ ⊆ nonzeroContexts A := by
    rintro _ ⟨θ', hθ', rfl⟩ c j t
    rw [hh]
    exact connectedComponentIn_subset _ _ hθ' c j t
  -- the image of the component is connected and contains `f θ₀`
  exact ⟨f θ₀, fun v v' => by rw [hE]; exact hE₀ v v',
    (isPreconnected_connectedComponentIn.image _ hf.continuousOn).subset_connectedComponentIn
      ⟨θ₀, mem_connectedComponentIn h₀, rfl⟩ hsub ⟨θ, hθ, rfl⟩⟩

omit [Fintype T] [DecidableEq T] in
/-- Helper: the condition does not depend on the readout. -/
private theorem joined_iff_rdo {A : Arch T d L} (θ : Params A V dOut) :
    JoinedToEqualWords A (cols_rdo Empty.elim θ) ↔ JoinedToEqualWords A θ := by
  constructor
  · -- put the readout of `θ` back
    refine joined_map_rdo (fun ω => (splitD_rdo A).symm (ω, θ.D)) ?_ (fun _ => rfl) fun _ _ => rfl
    exact ((splitD_rdo (V := V) (dOut := dOut)
      A).symm.toLinearMap.continuous_of_finiteDimensional).comp (Continuous.prodMk_left θ.D)
  · exact joined_map_rdo (cols_rdo Empty.elim)
      (colsLin_rdo (V := V) (dOut := dOut) A Empty.elim).continuous_of_finiteDimensional
      (fun _ => rfl) fun _ _ => rfl

end AlmostAll

/-! ### Helpers: one bound for all readouts -/

section OneBound

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d]

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: **without normalization, and for `ε > 0`.** -/
private theorem exists_readout_rdo (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {m : ℕ}
    (h₁ : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V d)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A S θ + m = Module.finrank ℝ (Params A V d))
    (h₂ : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V (Option d))) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A S θ + m = Module.finrank ℝ (Params A V (Option d))) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A S θ + m = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨V₁, h₁⟩ := h₁
  obtain ⟨V₂, h₂⟩ := h₂
  refine ⟨max V₁ V₂, fun dOut _ hdOut V _ _ hV μ _ => ?_⟩
  have h := ae_readout_rdo A S hdOut μ (fun _ => True)
    (fun ω _ => differentiableAt_lastState_rdo A S hf ω fun _ _ => hχ _ (Set.mem_univ _))
    ((h₁ V ((le_max_left _ _).trans hV) Measure.addHaar).mono fun _ hθ _ => hθ)
    ((h₂ V ((le_max_right _ _).trans hV) Measure.addHaar).mono fun _ hθ _ => hθ)
  exact h.mono fun _ hθ => hθ trivial

/-- Helper: **with identity skips, for `ε = 0`.** -/
private theorem exists_readout_residual_zero_rdo (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {m : ℕ}
    (h₁ : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V d)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn A (contextBatch T V) θ ∧
        funDimOneHot A 1 θ + m = Module.finrank ℝ (Params A V d))
    (h₂ : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V (Option d))) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn A (contextBatch T V) θ ∧
        funDimOneHot A 1 θ + m = Module.finrank ℝ (Params A V (Option d))) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn A (contextBatch T V) θ ∧
        funDimOneHot A 1 θ + m = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨V₁, h₁⟩ := h₁
  obtain ⟨V₂, h₂⟩ := h₂
  refine ⟨max V₁ V₂, fun dOut _ hdOut V _ _ hV μ _ => ?_⟩
  have h₃ := h₁ V ((le_max_left _ _).trans hV) Measure.addHaar
  have h := ae_readout_rdo A 1 hdOut μ (fun ω => NonzeroOn A (contextBatch T V) ω)
    (fun ω hω => differentiableAt_lastState_rdo A 1 hf ω fun c i => by
      rw [hχ]
      refine analyticAt_rmsNorm_zero _ fun t => ?_
      have h4 := hω (Fintype.equivFin (T → V) c) i t
      rwa [contextBatch, Equiv.symm_apply_apply] at h4)
    (h₃.mono fun _ hθ _ => hθ.2)
    ((h₂ V ((le_max_right _ _).trans hV) Measure.addHaar).mono fun _ hθ _ => hθ.2)
  -- the hidden states do not read `D`
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hdOut
  filter_upwards [h, ae_cols_rdo ι μ (h₃.mono fun _ hθ => hθ.1)] with θ h5 h6
  exact ⟨h6, h5 h6⟩

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: **without skips, for `ε = 0`.** The number `m` may depend on the number of words. -/
private theorem exists_readout_skipless_zero_rdo (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {m : ℕ → ℕ}
    (h₁ : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V d)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ, JoinedToEqualWords A θ →
        funDimOneHot A 0 θ + m (Fintype.card V) = Module.finrank ℝ (Params A V d))
    (h₂ : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V (Option d))) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords A θ →
        funDimOneHot A 0 θ + m (Fintype.card V) = Module.finrank ℝ (Params A V (Option d))) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ, JoinedToEqualWords A θ →
        funDimOneHot A 0 θ + m (Fintype.card V) = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨V₁, h₁⟩ := h₁
  obtain ⟨V₂, h₂⟩ := h₂
  refine ⟨max V₁ V₂, fun dOut _ hdOut V _ _ hV μ _ => ?_⟩
  have h := ae_readout_rdo A 0 hdOut μ (fun ω => JoinedToEqualWords A ω)
    (fun ω hω => differentiableAt_lastState_rdo A 0 hf ω fun c i => by
      rw [hχ]
      obtain ⟨θ₀, -, hθ⟩ := hω
      exact analyticAt_rmsNorm_zero _ fun t => connectedComponentIn_subset _ _ hθ c i t)
    ((h₁ V ((le_max_left _ _).trans hV) Measure.addHaar).mono fun θ hθ hj =>
      hθ ((joined_iff_rdo θ).1 hj))
    ((h₂ V ((le_max_right _ _).trans hV) Measure.addHaar).mono fun θ hθ hj =>
      hθ ((joined_iff_rdo θ).1 hj))
  exact h.mono fun θ hθ hj => hθ ((joined_iff_rdo θ).2 hj)

/-- Helper: one output less leaves at least `d` outputs. -/
private theorem exists_output_rdo (dOut : Type*) [Fintype dOut] [DecidableEq dOut] {n : ℕ}
    (h : n < Fintype.card dOut) : ∃ o : dOut, n ≤ Fintype.card {j : dOut // j ≠ o} := by
  obtain ⟨o⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  exact ⟨o, by omega⟩

omit [DecidableEq d] in
/-- Helper: **a softmax at the end,** from the value with one output less. -/
private theorem exists_softmax_rdo (A : Arch T d L) (S : Fin L → Matrix d d ℝ) {m : ℕ}
    (h : ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A S θ + m = Module.finrank ℝ (Params A V dOut)) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax A S θ + (Fintype.card d + m)
          = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨V₀, h⟩ := h
  refine ⟨V₀, fun dOut _ _ hdOut V _ _ hV μ _ => ?_⟩
  obtain ⟨o, ho⟩ := exists_output_rdo dOut hdOut
  exact ae_funDimOneHotSoftmax A S o μ Measure.addHaar (h _ ho V hV Measure.addHaar)

omit [DecidableEq d] in
/-- Helper: a softmax at the end, without skips and for `ε = 0`. -/
private theorem exists_softmax_zero_rdo (A : Arch T d L) {m : ℕ → ℕ}
    (h : ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ, JoinedToEqualWords A θ →
        funDimOneHot A 0 θ + m (Fintype.card V) = Module.finrank ℝ (Params A V dOut)) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ, JoinedToEqualWords A θ →
        funDimOneHotSoftmax A 0 θ + (Fintype.card d + m (Fintype.card V))
          = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨V₀, h⟩ := h
  refine ⟨V₀, fun dOut _ _ hdOut V _ _ hV μ _ => ?_⟩
  obtain ⟨o, ho⟩ := exists_output_rdo dOut hdOut
  filter_upwards [ae_subLogit A o μ Measure.addHaar (h _ ho V hV Measure.addHaar)] with θ hθ hj
  -- the hidden states of the network with one output less are the same
  have h1 := hθ ((joined_iff_rdo _).1 (cols_subLogit_rdo o θ ▸ (joined_iff_rdo θ).2 hj))
  rw [funDimOneHotSoftmax_eq A 0 o θ, finrank_params_subLogit A o]
  omega

end OneBound

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-! ### Helpers: the maps of the blocks are analytic (copies from `OneHot/Theorem.lean`) -/

private theorem analytic_mlp_act_rdo (hσ : σ = Real.tanh ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_tanh
  · exact analyticOnNhd_gelu

private theorem analytic_gated_act_rdo (hσ : σ = silu ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_silu
  · exact analyticOnNhd_gelu

omit [DecidableEq T] [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the maps of the blocks are analytic. -/
private theorem analytic_mlp_rdo (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_mlp (analytic_mlp_act_rdo hσ) ℓ)

omit [DecidableEq T] [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analytic_gated_rdo (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_gated (analytic_gated_act_rdo hσ) ℓ)

/-! ### A linear readout at the end -/

/-- Identity skips, no normalization, `tanh` or GELU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_residual_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
            + (Fintype.card d ^ 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_readout_rdo _ 1 (analytic_mlp_rdo hσ _) analyticOnNhd_id
    (exists_ae_funDimOneHot_attentionPosMlp_residual (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosMlp_residual (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- Identity skips, no normalization, SwiGLU or GeGLU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosGated_residual_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
            + (Fintype.card d ^ 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_readout_rdo _ 1 (analytic_gated_rdo hσ _) analyticOnNhd_id
    (exists_ae_funDimOneHot_attentionPosGated_residual (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosGated_residual (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- Identity skips, `ε > 0`, `tanh` or GELU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d * (Fintype.card d - 1) / 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  exact exists_readout_rdo _ 1 (analytic_mlp_rdo hσ _) (analyticOnNhd_rmsNorm hε)
    (exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm (dOut := d) (b := b)
      hε hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm (dOut := Option d) (b := b)
      hε hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- Identity skips, `ε > 0`, SwiGLU or GeGLU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d * (Fintype.card d - 1) / 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  exact exists_readout_rdo _ 1 (analytic_gated_rdo hσ _) (analyticOnNhd_rmsNorm hε)
    (exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm (dOut := d) (b := b)
      hε hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm (dOut := Option d) (b := b)
      hε hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- Identity skips, `ε = 0`, `tanh` or GELU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_zero_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b)
          (contextBatch T V) θ ∧
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  exact exists_readout_residual_zero_rdo _ rfl (analytic_mlp_rdo hσ _)
    (exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_zero (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_zero (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- Identity skips, `ε = 0`, SwiGLU or GeGLU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_zero_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b)
          (contextBatch T V) θ ∧
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  exact exists_readout_residual_zero_rdo _ rfl (analytic_gated_rdo hσ _)
    (exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_zero (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_zero (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- No skips, no normalization, `tanh` or GELU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_skipless_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_readout_rdo _ 0 (analytic_mlp_rdo hσ _) analyticOnNhd_id
    (exists_ae_funDimOneHot_attentionPosMlp_skipless (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosMlp_skipless (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- No skips, no normalization, SwiGLU or GeGLU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosGated_skipless_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_readout_rdo _ 0 (analytic_gated_rdo hσ _) analyticOnNhd_id
    (exists_ae_funDimOneHot_attentionPosGated_skipless (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosGated_skipless (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- No skips, `ε > 0`, `tanh` or GELU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  exact exists_readout_rdo _ 0 (analytic_mlp_rdo hσ _) (analyticOnNhd_rmsNorm hε)
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm (dOut := d) (b := b)
      hε hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm (dOut := Option d) (b := b)
      hε hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- No skips, `ε > 0`, SwiGLU or GeGLU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  exact exists_readout_rdo _ 0 (analytic_gated_rdo hσ _) (analyticOnNhd_rmsNorm hε)
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm (dOut := d) (b := b)
      hε hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm (dOut := Option d) (b := b)
      hε hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- No skips, `ε = 0`, `tanh` or GELU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_zero_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                  + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  exact exists_readout_skipless_zero_rdo _ rfl (analytic_mlp_rdo hσ _)
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + ∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_zero (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_zero (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-- No skips, `ε = 0`, SwiGLU or GeGLU. One bound for all readouts. -/
theorem exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_zero_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut],
      Fintype.card d ≤ Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                  + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  exact exists_readout_skipless_zero_rdo _ rfl (analytic_gated_rdo hσ _)
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + (∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
      + ∑ ℓ, Fintype.card (hid ℓ)))
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_zero (dOut := d) (b := b)
      hσ hd le_rfl hk h0 hH hrefl hK)
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_zero (dOut := Option d) (b := b)
      hσ hd (by rw [Fintype.card_option]; omega) hk h0 hH hrefl hK)

/-! ### A softmax at the end -/

/-- Identity skips, no normalization, `tanh` or GELU, with a softmax at the end. One bound for all
readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_residual_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d ^ 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_softmax_rdo _ 1
    (exists_ae_funDimOneHot_attentionPosMlp_residual_readout (b := b)
      hσ hd hk h0 hH hrefl hK)

/-- Identity skips, no normalization, SwiGLU or GeGLU, with a softmax at the end. One bound for all
readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_residual_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d ^ 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_softmax_rdo _ 1
    (exists_ae_funDimOneHot_attentionPosGated_residual_readout (b := b)
      hσ hd hk h0 hH hrefl hK)

/-- Identity skips, `ε > 0`, `tanh` or GELU, with a softmax at the end. One bound for all readouts.
-/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_residual_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  exact exists_softmax_rdo _ 1
    (exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_readout (b := b)
      hε hσ hd hk h0 hH hrefl hK)

/-- Identity skips, `ε > 0`, SwiGLU or GeGLU, with a softmax at the end. One bound for all
readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_residual_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  exact exists_softmax_rdo _ 1
    (exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_readout (b := b)
      hε hσ hd hk h0 hH hrefl hK)

/-- Identity skips, `ε = 0`, `tanh` or GELU, with a softmax at the end. One bound for all readouts.
-/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_residual_rmsNorm_zero_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  obtain ⟨V₀, h⟩ := exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_zero_readout (b := b)
      hσ hd hk h0 hH hrefl hK
  exact exists_softmax_rdo _ 1 ⟨V₀, fun dOut _ hdOut V _ _ hV μ _ =>
    (h dOut hdOut V hV μ).mono fun _ hθ => hθ.2⟩

/-- Identity skips, `ε = 0`, SwiGLU or GeGLU, with a softmax at the end. One bound for all
readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_residual_rmsNorm_zero_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  obtain ⟨V₀, h⟩ := exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_zero_readout (b := b)
      hσ hd hk h0 hH hrefl hK
  exact exists_softmax_rdo _ 1 ⟨V₀, fun dOut _ hdOut V _ _ hV μ _ =>
    (h dOut hdOut V hV μ).mono fun _ hθ => hθ.2⟩

/-- No skips, no normalization, `tanh` or GELU, with a softmax at the end. One bound for all
readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_skipless_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_softmax_rdo _ 0
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_readout (b := b)
      hσ hd hk h0 hH hrefl hK)

/-- No skips, no normalization, SwiGLU or GeGLU, with a softmax at the end. One bound for all
readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_skipless_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  exact exists_softmax_rdo _ 0
    (exists_ae_funDimOneHot_attentionPosGated_skipless_readout (b := b)
      hσ hd hk h0 hH hrefl hK)

/-- No skips, `ε > 0`, `tanh` or GELU, with a softmax at the end. One bound for all readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_skipless_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  exact exists_softmax_rdo _ 0
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_readout (b := b)
      hε hσ hd hk h0 hH hrefl hK)

/-- No skips, `ε > 0`, SwiGLU or GeGLU, with a softmax at the end. One bound for all readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_skipless_rmsNorm_readout
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  exact exists_softmax_rdo _ 0
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_readout (b := b)
      hε hσ hd hk h0 hH hrefl hK)

/-- No skips, `ε = 0`, `tanh` or GELU, with a softmax at the end. One bound for all readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_skipless_rmsNorm_zero_readout
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  exact exists_softmax_zero_rdo _
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + ∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_zero_readout (b := b)
      hσ hd hk h0 hH hrefl hK)

/-- No skips, `ε = 0`, SwiGLU or GeGLU, with a softmax at the end. One bound for all readouts. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_skipless_rmsNorm_zero_readout
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut],
      Fintype.card d < Fintype.card dOut →
      ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  exact exists_softmax_zero_rdo _
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + (∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
      + ∑ ℓ, Fintype.card (hid ℓ)))
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_zero_readout (b := b)
      hσ hd hk h0 hH hrefl hK)

end Skips
