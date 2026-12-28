import HyperLatent.General.Identifiable
import LSTM.Consequences
import LSTM.Maps
import SkipsLean.Dimension.ExpOrbit

/-!
# Local identifiability

Paper, Section 6: "The networks are locally identifiable at almost all weights: nearby weights with
the same function differ only by the changes of basis (3) and, in sLSTM layers, by the biases `b_i`
(Appendix D). In a plain network with identity skips there are none, and no other weights nearby
have the same function." Appendix D: "near almost all weights `θ` the weights with the function of
`θ` form a submanifold whose dimension is `Params` minus the functional dimension. The maps (3) near
the identity and the changes of the biases `b_i` already give a submanifold of this dimension. So no
other weights near `θ` have the same function."

* `ae_identifiable`: **for almost all weights `θ`, the weights near `θ` with the function of `θ` are
  exactly the images of `θ` under the maps (3) and the changes of the biases `b_i`.**
* `ae_isolated_plain`: **in a plain network without sLSTM layers and with identity skips, no other
  weights near `θ` have the function of `θ`.**
-/

namespace LSTM

open Matrix MeasureTheory Filter Topology HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d dIn dOut L T : ℕ}

/-! ### Families of matrices with strict derivatives -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The determinant of a matrix of analytic functions is analytic. -/
private theorem analyticAt_det_idn {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    {x : X} (hg : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x) :
    AnalyticAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

/-- The inverse of an analytic matrix is analytic where the matrix is invertible: its entries are
`det(A)⁻¹` times determinants. -/
private theorem analyticAt_inv_idn {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    {x : X} (hg : AnalyticAt ℝ g x) (hx : IsUnit (g x).det) :
    AnalyticAt ℝ (fun y => (g y)⁻¹) x := by
  have hent : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x := fun a b =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hg a) b
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv,
    smul_eq_mul]
  refine ((analyticAt_det_idn hent).inv hx.ne_zero).mul (analyticAt_det_idn fun i j => ?_)
  -- the matrix of the adjugate entry: row `b` replaced by a unit row
  rcases eq_or_ne i b with rfl | h
  · simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hent i j

/-- The inverse of a moving matrix that starts at the identity is strictly differentiable. -/
private theorem hasStrictFDerivAt_inv_idn {m : Type*} [Fintype m] [DecidableEq m]
    {g : X → Matrix m m ℝ} {g' : X →L[ℝ] Matrix m m ℝ} (hg : HasStrictFDerivAt g g' 0)
    (hg0 : g 0 = 1) :
    ∃ D : X →L[ℝ] Matrix m m ℝ, HasStrictFDerivAt (fun x => (g x)⁻¹) D 0 := by
  have h1 : AnalyticAt ℝ (fun G : Matrix m m ℝ => G⁻¹) (g 0) :=
    analyticAt_inv_idn analyticAt_id (by
      show IsUnit (g 0).det
      rw [hg0, Matrix.det_one]
      exact isUnit_one)
  exact ⟨_, HasStrictFDerivAt.comp (g := fun G : Matrix m m ℝ => G⁻¹) (0 : X)
    h1.hasStrictFDerivAt hg⟩

/-- The product rule for a product of two moving matrices. -/
private theorem hasStrictFDerivAt_mul_idn {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : X → Matrix m n ℝ} {f' : X →L[ℝ] Matrix m n ℝ} {g : X → Matrix n p ℝ}
    {g' : X →L[ℝ] Matrix n p ℝ} {x : X} (hf : HasStrictFDerivAt f f' x)
    (hg : HasStrictFDerivAt g g' x) :
    ∃ P : X →L[ℝ] Matrix m p ℝ, HasStrictFDerivAt (fun y => f y * g y) P x
      ∧ ∀ v, P v = f x * g' v + f' v * g x := by
  let B : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun M N => M * N) Matrix.add_mul (fun c M N => Matrix.smul_mul c M N)
        Matrix.mul_add (fun c M N => Matrix.mul_smul M c N))
  exact ⟨_, B.hasStrictFDerivAt_of_bilinear hf hg, fun v => rfl⟩

/-- A fixed matrix times a moving one. -/
private theorem hasStrictFDerivAt_mulLeft_idn {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (E : Matrix m n ℝ) {g : X → Matrix n p ℝ} {g' : X →L[ℝ] Matrix n p ℝ} {x : X}
    (hg : HasStrictFDerivAt g g' x) :
    ∃ P : X →L[ℝ] Matrix m p ℝ, HasStrictFDerivAt (fun y => E * g y) P x
      ∧ ∀ v, P v = E * g' v := by
  obtain ⟨P, hP, hP'⟩ := hasStrictFDerivAt_mul_idn (hasStrictFDerivAt_const E x) hg
  refine ⟨P, hP, fun v => (hP' v).trans ?_⟩
  rw [_root_.zero_apply, Matrix.zero_mul, add_zero]

/-- A moving matrix times a fixed one. -/
private theorem hasStrictFDerivAt_mulRight_idn {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] (W : Matrix n p ℝ) {f : X → Matrix m n ℝ} {f' : X →L[ℝ] Matrix m n ℝ} {x : X}
    (hf : HasStrictFDerivAt f f' x) :
    ∃ P : X →L[ℝ] Matrix m p ℝ, HasStrictFDerivAt (fun y => f y * W) P x := by
  obtain ⟨P, hP, -⟩ := hasStrictFDerivAt_mul_idn hf (hasStrictFDerivAt_const W x)
  exact ⟨P, hP⟩

/-- `exp` of a matrix that depends linearly on the parameters: the derivative at `0` is that
matrix. -/
private theorem hasStrictFDerivAt_exp_idn {m : Type*} [Fintype m] [DecidableEq m]
    (l : X →L[ℝ] Matrix m m ℝ) :
    HasStrictFDerivAt (fun x => NormedSpace.exp (l x)) l 0 := by
  have h1 : HasStrictFDerivAt (fun Y : Matrix m m ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix m m ℝ)) (l 0) := by
    rw [map_zero]
    exact Skips.hasStrictFDerivAt_matrix_exp_zero
  exact HasStrictFDerivAt.comp (g := fun Y : Matrix m m ℝ => NormedSpace.exp Y) (0 : X) h1
    l.hasStrictFDerivAt

end Smooth

/-! ### The maps of one layer near the identity -/

section Moves

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- LSTM cells follow moving matrices `B` and `Y` that start at the identity. -/
private theorem exists_move_lstm {D n ρ : Type} [Fintype D] [Fintype n] [Fintype ρ]
    [DecidableEq D] [DecidableEq ρ] (p : Slot (Peep × n → ℝ)) {B : X → Matrix D D ℝ}
    {B' : X →L[ℝ] Matrix D D ℝ} (hB : HasStrictFDerivAt B B' 0) (hB0 : B 0 = 1)
    {Y : X → Matrix ρ ρ ℝ} {Y' : X →L[ℝ] Matrix ρ ρ ℝ} (hY : HasStrictFDerivAt Y Y' 0)
    (hY0 : Y 0 = 1) (β : X →L[ℝ] (Fin 0 → ℝ)) (w : (lstm p : Cells D n ρ).Wt) :
    ∃ (ψ : X → (lstm p : Cells D n ρ).Wt) (ψ' : X →L[ℝ] (lstm p : Cells D n ρ).Wt),
      HasStrictFDerivAt ψ ψ' 0 ∧ ψ 0 = w ∧ (∀ x, changeLstm p (B x) (Y x) w (ψ x))
        ∧ ∀ v, ψ' v = 0 → β v = 0 := by
  obtain ⟨P, hP⟩ := hasStrictFDerivAt_mulRight_idn w.1 hB
  obtain ⟨Q, hQ⟩ := hasStrictFDerivAt_mulRight_idn w.2.1 hY
  refine ⟨fun x => (B x * w.1, Y x * w.2.1, w.2.2), _,
    hP.prodMk (hQ.prodMk (hasStrictFDerivAt_const w.2.2 (0 : X))), ?_, fun x => rfl,
    fun v _ => Subsingleton.elim _ _⟩
  show (B 0 * w.1, Y 0 * w.2.1, w.2.2) = w
  rw [hB0, hY0, Matrix.one_mul, Matrix.one_mul]
  rfl

/-- GRU cells follow a moving matrix `B` that starts at the identity. -/
private theorem exists_move_gru {D n : Type} [Fintype D] [Fintype n] [DecidableEq D]
    {B : X → Matrix D D ℝ} {B' : X →L[ℝ] Matrix D D ℝ} (hB : HasStrictFDerivAt B B' 0)
    (hB0 : B 0 = 1) (β : X →L[ℝ] (Fin 0 → ℝ)) (w : (gru : Cells D n n).Wt) :
    ∃ (ψ : X → (gru : Cells D n n).Wt) (ψ' : X →L[ℝ] (gru : Cells D n n).Wt),
      HasStrictFDerivAt ψ ψ' 0 ∧ ψ 0 = w ∧ (∀ x, changeGru (B x) w (ψ x))
        ∧ ∀ v, ψ' v = 0 → β v = 0 := by
  obtain ⟨P, hP⟩ := hasStrictFDerivAt_mulRight_idn w.1 hB
  refine ⟨fun x => (B x * w.1, w.2), _, hP.prodMk (hasStrictFDerivAt_const w.2 (0 : X)), ?_,
    fun x => rfl, fun v _ => Subsingleton.elim _ _⟩
  show (B 0 * w.1, w.2) = w
  rw [hB0, Matrix.one_mul]
  rfl

/-- The biases of sLSTM cells that change `b_i` by `β` and leave the others. -/
private noncomputable def biasInput (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Gate × Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β j => if j.1 = .i then β j.2 else 0
      map_add' := fun β β' => funext fun j => by
        by_cases h : j.1 = .i <;> simp [h]
      map_smul' := fun c β => funext fun j => by
        by_cases h : j.1 = .i <;> simp [h] }

/-- sLSTM cells follow moving matrices `B` and `Y` that start at the identity, and the biases `b_i`
move by `β`. -/
private theorem exists_move_slstm {D ρ : Type} {n : ℕ} [Fintype D] [Fintype ρ] [DecidableEq D]
    [DecidableEq ρ] {B : X → Matrix D D ℝ} {B' : X →L[ℝ] Matrix D D ℝ}
    (hB : HasStrictFDerivAt B B' 0) (hB0 : B 0 = 1) {Y : X → Matrix ρ ρ ℝ}
    {Y' : X →L[ℝ] Matrix ρ ρ ℝ} (hY : HasStrictFDerivAt Y Y' 0) (hY0 : Y 0 = 1)
    (β : X →L[ℝ] (Fin n → ℝ)) (w : (slstm : Cells D (Fin n) ρ).Wt) :
    ∃ (ψ : X → (slstm : Cells D (Fin n) ρ).Wt) (ψ' : X →L[ℝ] (slstm : Cells D (Fin n) ρ).Wt),
      HasStrictFDerivAt ψ ψ' 0 ∧ ψ 0 = w ∧ (∀ x, changeSlstm (B x) (Y x) w (ψ x))
        ∧ ∀ v, ψ' v = 0 → β v = 0 := by
  obtain ⟨P, hP⟩ := hasStrictFDerivAt_mulRight_idn w.1 hB
  obtain ⟨Q, hQ⟩ := hasStrictFDerivAt_mulRight_idn w.2.1 hY
  refine ⟨fun x => (B x * w.1, Y x * w.2.1, w.2.2 + (biasInput n).comp β x), _,
    hP.prodMk (hQ.prodMk (((biasInput n).comp β).hasStrictFDerivAt.const_add w.2.2)), ?_,
    fun x => ⟨rfl, rfl, fun g j hg => ?_⟩, fun v hv => funext fun j => ?_⟩
  · show (B 0 * w.1, Y 0 * w.2.1, w.2.2 + (biasInput n).comp β 0) = w
    rw [hB0, hY0, Matrix.one_mul, Matrix.one_mul, map_zero, add_zero]
    rfl
  · show w.2.2 (g, j) + (if g = Gate.i then β x j else 0) = w.2.2 (g, j)
    rw [ite_eq_right hg, add_zero]
  · have h1 : (biasInput n).comp β v = 0 := congrArg (fun z => z.2.2) hv
    have h2 : (if Gate.i = Gate.i then β v j else 0) = 0 := congrFun h1 (Gate.i, j)
    rwa [ite_eq_left rfl] at h2

/-- The write of a plain layer does not move. -/
private theorem generically_move_fixed {p : Prop} (hp : p) (g' : X → Matrix (Fin d) (Fin d) ℝ)
    (l' : X →L[ℝ] Matrix (Fin d) (Fin d) ℝ) :
    Generically fun a : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q =>
      ∃ (ω : X → (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q)
        (ω' : X →L[ℝ] (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q),
        HasStrictFDerivAt ω ω' 0 ∧ ω 0 = a
          ∧ (∀ x, (p → g' x = 1) → (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val (ω x)
            = (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val a * g' x)
          ∧ ∀ v, ω' v = 0 → ¬ p → l' v = 0 :=
  Generically.of_forall fun a => ⟨fun _ => a, 0, hasStrictFDerivAt_const a 0, rfl,
    fun x hx => by rw [hx hp, Matrix.mul_one], fun _ _ h => absurd hp h⟩

/-- `P Z = 0` only for `Z = 0`, for a generic matrix `P` with at least `d` rows. -/
private theorem generically_mul_eq_zero_idn {m : ℕ} (h : d ≤ m) :
    Generically fun P : Matrix (Fin m) (Fin d) ℝ =>
      ∀ Z : Matrix (Fin d) (Fin d) ℝ, P * Z = 0 → Z = 0 := by
  refine (generically_rank_eq_card (by rwa [Fintype.card_fin, Fintype.card_fin])).mono
    fun P hP Z hZ => ?_
  -- a left inverse of `P`
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d) (Fin m) ℝ, B * P = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hP)
  rw [← Matrix.one_mul Z, ← hB, Matrix.mul_assoc, hZ, Matrix.mul_zero]

/-- A trained projection `P` follows the moving matrix `G'`. At a generic `P` its motion determines
that of `G'`. -/
private theorem generically_move_trained {m : ℕ} (h : d ≤ m) (p : Prop)
    {g' : X → Matrix (Fin d) (Fin d) ℝ} {l' : X →L[ℝ] Matrix (Fin d) (Fin d) ℝ}
    (hg' : HasStrictFDerivAt g' l' 0) (hg'0 : g' 0 = 1) :
    Generically fun a : (Slot.trained (E := Matrix (Fin m) (Fin d) ℝ)).Q =>
      ∃ (ω : X → (Slot.trained (E := Matrix (Fin m) (Fin d) ℝ)).Q)
        (ω' : X →L[ℝ] (Slot.trained (E := Matrix (Fin m) (Fin d) ℝ)).Q),
        HasStrictFDerivAt ω ω' 0 ∧ ω 0 = a
          ∧ (∀ x, (p → g' x = 1) → (Slot.trained (E := Matrix (Fin m) (Fin d) ℝ)).val (ω x)
            = (Slot.trained (E := Matrix (Fin m) (Fin d) ℝ)).val a * g' x)
          ∧ ∀ v, ω' v = 0 → ¬ p → l' v = 0 := by
  refine Generically.mono (E := Matrix (Fin m) (Fin d) ℝ) (generically_mul_eq_zero_idn h)
    fun P hP => ?_
  obtain ⟨Q, hQ, hQ'⟩ := hasStrictFDerivAt_mulLeft_idn P hg'
  refine ⟨fun x => P * g' x, Q, hQ, ?_, fun x _ => ?_, fun v hv _ => hP _ ((hQ' v).symm.trans hv)⟩
  · show P * g' 0 = P
    rw [hg'0, Matrix.mul_one]
  · rw [Slot.val_trained, Slot.val_trained]

/-- Every skip follows the moving matrices that it lets through. -/
private theorem exists_move_skip (s : Skip) {g g' : X → Matrix (Fin d) (Fin d) ℝ}
    {l l' : X →L[ℝ] Matrix (Fin d) (Fin d) ℝ} (hg : HasStrictFDerivAt g l 0) (hg0 : g 0 = 1)
    (hg' : HasStrictFDerivAt g' l' 0) (hg'0 : g' 0 = 1) (a : (s.slot d).Q) :
    ∃ (α : X → (s.slot d).Q) (α' : X →L[ℝ] (s.slot d).Q), HasStrictFDerivAt α α' 0 ∧ α 0 = a
      ∧ ∀ x, IsUnit (g x).det → (s = .identity → g' x = g x) →
        (s.slot d).val (α x) = (g x)⁻¹ * (s.slot d).val a * g' x := by
  cases s with
  | none =>
    refine ⟨fun _ => a, 0, hasStrictFDerivAt_const a 0, rfl, fun x _ _ => ?_⟩
    have h1 : (Skip.none.slot d).val a = 0 := Slot.val_fixed _ a
    rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  | identity =>
    refine ⟨fun _ => a, 0, hasStrictFDerivAt_const a 0, rfl, fun x hx h => ?_⟩
    have h1 : (Skip.identity.slot d).val a = 1 := Slot.val_fixed _ a
    rw [h1, Matrix.mul_one, h rfl, Matrix.nonsing_inv_mul _ hx]
  | learned =>
    obtain ⟨D, hD⟩ := hasStrictFDerivAt_inv_idn hg hg0
    let A : Matrix (Fin d) (Fin d) ℝ := a
    obtain ⟨P, hP⟩ := hasStrictFDerivAt_mulRight_idn A hD
    obtain ⟨Q, hQ, -⟩ := hasStrictFDerivAt_mul_idn hP hg'
    have hv : ∀ b : Matrix (Fin d) (Fin d) ℝ, (Skip.learned.slot d).val b = b := fun b =>
      Slot.val_trained b
    refine ⟨fun x => (g x)⁻¹ * A * g' x, Q, hQ, ?_, fun x _ _ => ?_⟩
    · show (g 0)⁻¹ * A * g' 0 = A
      rw [hg0, hg'0, inv_one, Matrix.one_mul, Matrix.mul_one]
    · exact (hv _).trans (congrArg (fun b => (g x)⁻¹ * b * g' x) (hv A).symm)

/-- **A layer follows the moving matrices,** if its cells, its write and its skip do. -/
private theorem generically_move_block {n ρ : Type} [Fintype n] [Fintype ρ] {k : ℕ}
    {C : Cells (Fin d) n ρ} {write : Slot (Matrix n (Fin d) ℝ)} {s : Skip} {p : Prop}
    {cells : X → C.Wt → C.Wt → Prop} {g g' : X → Matrix (Fin d) (Fin d) ℝ}
    {l l' : X →L[ℝ] Matrix (Fin d) (Fin d) ℝ} (hg : HasStrictFDerivAt g l 0) (hg0 : g 0 = 1)
    (hg' : HasStrictFDerivAt g' l' 0) (hg'0 : g' 0 = 1) (β : X →L[ℝ] (Fin k → ℝ))
    (hC : ∀ w : C.Wt, ∃ (ψ : X → C.Wt) (ψ' : X →L[ℝ] C.Wt), HasStrictFDerivAt ψ ψ' 0 ∧ ψ 0 = w
      ∧ (∀ x, cells x w (ψ x)) ∧ ∀ v, ψ' v = 0 → β v = 0)
    (hwrite : Generically fun a : write.Q => ∃ (ω : X → write.Q) (ω' : X →L[ℝ] write.Q),
      HasStrictFDerivAt ω ω' 0 ∧ ω 0 = a
        ∧ (∀ x, (p → g' x = 1) → write.val (ω x) = write.val a * g' x)
        ∧ ∀ v, ω' v = 0 → ¬ p → l' v = 0) :
    Generically fun q : C.Wt × write.Q × (s.slot d).Q =>
      ∃ (φ : X → C.Wt × write.Q × (s.slot d).Q) (φ' : X →L[ℝ] C.Wt × write.Q × (s.slot d).Q),
        HasStrictFDerivAt φ φ' 0 ∧ φ 0 = q
          ∧ (∀ x, IsUnit (g x).det → (p → g' x = 1) → (s = .identity → g' x = g x) →
            ChangeBlock C write (s.slot d) (cells x) (g x) (g' x) q (φ x))
          ∧ ∀ v, φ' v = 0 → (¬ p → l' v = 0) ∧ β v = 0 := by
  refine (hwrite.comp_linearMap ((ContinuousLinearMap.fst ℝ write.Q (s.slot d).Q).comp
    (ContinuousLinearMap.snd ℝ C.Wt (write.Q × (s.slot d).Q)))
      fun a => ⟨(0, a, 0), rfl⟩).mono fun q hq => ?_
  obtain ⟨ω, ω', h1, h2, h3, h4⟩ := hq
  obtain ⟨ψ, ψ', c1, c2, c3, c4⟩ := hC q.1
  obtain ⟨α, α', a1, a2, a3⟩ := exists_move_skip s hg hg0 hg' hg'0 q.2.2
  exact ⟨fun x => (ψ x, ω x, α x), _, c1.prodMk (h1.prodMk a1),
    Prod.ext c2 (Prod.ext h2 a2), fun x hx hp hs => ⟨c3 x, h3 x hp, a3 x hx hs⟩, fun v hv =>
      ⟨h4 v (congrArg (fun z => z.2.1) hv), c4 v (congrArg (fun z => z.1) hv)⟩⟩

/-- The weights `q` of a layer follow the moving matrices `G`, `G'` and the changes `β` of the
biases `b_i`: there are weights `φ x` that are images of `q` under the maps with `G x` and `G' x`
and under changes of the `b_i`. If the motion of `φ` along `v` is zero, then so is that of `β`, and
that of `G'` behind a projected layer. -/
private def LayerFollows (χ : Normalization) (s : Skip) (y : Layer)
    (g g' : X → Matrix (Fin d) (Fin d) ℝ) (l' : X →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (β : X →L[ℝ] (Fin (y.numSlstm d) → ℝ)) (q : (y.block d χ s).Wt) : Prop :=
  ∃ (φ : X → (y.block d χ s).Wt) (φ' : X →L[ℝ] (y.block d χ s).Wt),
    HasStrictFDerivAt φ φ' 0 ∧ φ 0 = q
      ∧ (∀ x, IsUnit (g x).det → (y.IsPlain → g' x = 1) → (s = .identity → g' x = g x) →
        y.Change χ s (g x) (g' x) q (φ x))
      ∧ ∀ v, φ' v = 0 → (¬ y.IsPlain → l' v = 0) ∧ β v = 0

/-- **The maps (3) of one layer near the identity:** generic weights of a layer follow the moving
matrices. -/
private theorem generically_move_layer (χ : Normalization) (s : Skip) (y : Layer)
    (hy : y.InScope d) {g g' : X → Matrix (Fin d) (Fin d) ℝ}
    {l l' : X →L[ℝ] Matrix (Fin d) (Fin d) ℝ} (hg : HasStrictFDerivAt g l 0) (hg0 : g 0 = 1)
    (hg' : HasStrictFDerivAt g' l' 0) (hg'0 : g' 0 = 1)
    (β : X →L[ℝ] (Fin (y.numSlstm d) → ℝ)) :
    Generically (LayerFollows χ s y g g' l' β) := by
  -- the inverses `G⁻¹` and `G'⁻¹`
  obtain ⟨B, hB⟩ := hasStrictFDerivAt_inv_idn hg hg0
  obtain ⟨B', hB'⟩ := hasStrictFDerivAt_inv_idn hg' hg'0
  have hB0 : (g 0)⁻¹ = 1 := by rw [hg0, inv_one]
  have hB'0 : (g' 0)⁻¹ = 1 := by rw [hg'0, inv_one]
  cases y with
  | lstm p =>
    exact generically_move_block (C := LSTM.lstm (n := Fin d) (ρ := Fin d) (peepholeSlot d p))
      (write := .fixed 1) (cells := fun x => changeLstm (peepholeSlot d p) (g x)⁻¹ 1)
      hg hg0 hg' hg'0 β
      (exists_move_lstm _ hB hB0 (hasStrictFDerivAt_const 1 0) rfl β)
      (generically_move_fixed trivial g' l')
  | projectedLstm n r p =>
    cases r with
    | true =>
      exact generically_move_block (C := LSTM.lstm (n := Fin n) (ρ := Fin d) (peepholeSlot n p))
        (write := .trained) (cells := fun x => changeLstm (peepholeSlot n p) (g x)⁻¹ (g' x)⁻¹)
        hg hg0 hg' hg'0 β (exists_move_lstm _ hB hB0 hB' hB'0 β)
        (generically_move_trained hy _ hg' hg'0)
    | false =>
      exact generically_move_block (C := LSTM.lstm (n := Fin n) (ρ := Fin n) (peepholeSlot n p))
        (write := .trained) (cells := fun x => changeLstm (peepholeSlot n p) (g x)⁻¹ 1)
        hg hg0 hg' hg'0 β
        (exists_move_lstm _ hB hB0 (hasStrictFDerivAt_const 1 0) rfl β)
        (generically_move_trained hy _ hg' hg'0)
  | gru =>
    exact generically_move_block (C := LSTM.gru (n := Fin d)) (write := .fixed 1)
      (cells := fun x => changeGru (g x)⁻¹) hg hg0 hg' hg'0 β (exists_move_gru hB hB0 β)
      (generically_move_fixed trivial g' l')
  | slstm =>
    exact generically_move_block (C := LSTM.slstm (n := Fin d) (ρ := Fin d)) (write := .fixed 1)
      (cells := fun x => changeSlstm (g x)⁻¹ 1) hg hg0 hg' hg'0 β
      (exists_move_slstm hB hB0 (hasStrictFDerivAt_const 1 0) rfl β)
      (generically_move_fixed trivial g' l')
  | projectedSlstm n r =>
    cases r with
    | true =>
      exact generically_move_block (C := LSTM.slstm (n := Fin n) (ρ := Fin d))
        (write := .trained) (cells := fun x => changeSlstm (g x)⁻¹ (g' x)⁻¹)
        hg hg0 hg' hg'0 β (exists_move_slstm hB hB0 hB' hB'0 β)
        (generically_move_trained hy _ hg' hg'0)
    | false =>
      exact generically_move_block (C := LSTM.slstm (n := Fin n) (ρ := Fin n))
        (write := .trained) (cells := fun x => changeSlstm (g x)⁻¹ 1)
        hg hg0 hg' hg'0 β (exists_move_slstm hB hB0 (hasStrictFDerivAt_const 1 0) rfl β)
        (generically_move_trained hy _ hg' hg'0)

end Moves

/-! ### The maps of a network near the identity -/

/-- The matrices `exp Z`, `Z ∈ 𝔤`, are changes of basis of the network. -/
private theorem passes_exp_idn (χ : HiddenNorm L) {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z ∈ χ.lie (Fin d)) : χ.Passes (NormedSpace.exp Z) := by
  cases χ with
  | none => exact (Matrix.isUnit_iff_isUnit_det _).1 (Skips.expGL Z).isUnit
  | rms ε => exact Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hZ

/-- The embedding, as a linear map of the weights. -/
private noncomputable def embedCoord (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) :
    Weights d dIn dOut χ layers skips →L[ℝ] Matrix (Fin dIn) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The weights of the layer `ℓ`, as a linear map of the weights of the network. -/
private noncomputable def layerCoord (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) (ℓ : Fin L) :
    Weights d dIn dOut χ layers skips →L[ℝ] ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.1 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- All weights of the layer `ℓ` are those of some weights of the network. -/
private theorem layerCoord_surjective (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) (ℓ : Fin L) :
    Function.Surjective (layerCoord (d := d) (dIn := dIn) (dOut := dOut) χ layers skips ℓ) :=
  fun q => ⟨(0, Pi.single (M := fun ℓ => ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt) ℓ q, 0),
    Pi.single_eq_same (M := fun ℓ => ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt) ℓ q⟩

/-- **The maps of a network near the identity:** changes of basis `exp (l k x)`, with matrices
`l k x ∈ 𝔤` that go together at every layer, and changes `β ℓ x` of the biases `b_i`. At generic
weights `θ` they give a family of images of `θ` with a strict derivative at `0`, and the derivative
is zero only along the directions in which all `l k` and `β ℓ` are zero. -/
private theorem generically_exists_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hIn : d ≤ dIn) {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d)
    (skips : Fin L → Skip) (χ : HiddenNorm L) (l : Fin (L + 1) → X →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hlmem : ∀ k x, l k x ∈ χ.lie (Fin d))
    (hlrel : ∀ x ℓ, (links layers skips ℓ).Rel (l ℓ.castSucc x) (l ℓ.succ x))
    (β : ∀ ℓ, X →L[ℝ] (Fin ((layers ℓ).numSlstm d) → ℝ)) :
    Generically fun θ : Weights d dIn dOut χ layers skips =>
      ∃ (Φ : X → Weights d dIn dOut χ layers skips)
        (Φ' : X →L[ℝ] Weights d dIn dOut χ layers skips),
        HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = θ ∧ (∀ x, Named χ layers skips θ (Φ x))
          ∧ ∀ v, Φ' v = 0 → (∀ k, l k v = 0) ∧ ∀ ℓ, β ℓ v = 0 := by
  have hG := fun k => hasStrictFDerivAt_exp_idn (l k)
  have hG0 : ∀ k, NormedSpace.exp (l k 0) = 1 := fun k => by rw [map_zero, NormedSpace.exp_zero]
  have hdet : ∀ k x, IsUnit (NormedSpace.exp (l k x)).det := fun k x =>
    (Matrix.isUnit_iff_isUnit_det _).1 (Skips.expGL (l k x)).isUnit
  -- what is needed of generic weights
  have hgenE : Generically fun θ : Weights d dIn dOut χ layers skips =>
      ∀ Z : Matrix (Fin d) (Fin d) ℝ, θ.1 * Z = 0 → Z = 0 :=
    (generically_mul_eq_zero_idn hIn).comp_linearMap (embedCoord χ layers skips)
      fun E => ⟨(E, 0, 0), rfl⟩
  have hgenW : Generically fun θ : Weights d dIn dOut χ layers skips => ∀ ℓ,
      LayerFollows (χ ℓ.castSucc) (skips ℓ) (layers ℓ) (fun x => NormedSpace.exp (l ℓ.castSucc x))
        (fun x => NormedSpace.exp (l ℓ.succ x)) (l ℓ.succ) (β ℓ) (θ.2.1 ℓ) :=
    Generically.all fun ℓ => (generically_move_layer (χ ℓ.castSucc) (skips ℓ) (layers ℓ) (hl ℓ)
      (hG ℓ.castSucc) (hG0 _) (hG ℓ.succ) (hG0 _) (β ℓ)).comp_linearMap
        (layerCoord χ layers skips ℓ) (layerCoord_surjective χ layers skips ℓ)
  refine (hgenE.and hgenW).mono fun θ hθ => ?_
  obtain ⟨hE, hw⟩ := hθ
  choose φ φ' hφ hφ0 hφc hφk using hw
  -- the images of `θ`
  obtain ⟨E', hE', hE'v⟩ := hasStrictFDerivAt_mulLeft_idn θ.1 (hG 0)
  obtain ⟨V, hV⟩ := hasStrictFDerivAt_inv_idn (hG (Fin.last L)) (hG0 _)
  obtain ⟨D', hD'⟩ := hasStrictFDerivAt_mulRight_idn θ.2.2 hV
  let Φ : X → Weights d dIn dOut χ layers skips := fun x =>
    (θ.1 * NormedSpace.exp (l 0 x), fun ℓ => φ ℓ x,
      (NormedSpace.exp (l (Fin.last L) x))⁻¹ * θ.2.2)
  let Φ' : X →L[ℝ] Weights d dIn dOut χ layers skips :=
    E'.prod ((ContinuousLinearMap.pi φ').prod D')
  have hΦ : HasStrictFDerivAt Φ Φ' 0 := hE'.prodMk ((hasStrictFDerivAt_pi.2 hφ).prodMk hD')
  have hΦ0 : Φ 0 = θ := by
    refine Prod.ext ?_ (Prod.ext (funext fun ℓ => hφ0 ℓ) ?_)
    · show θ.1 * NormedSpace.exp (l 0 0) = θ.1
      rw [hG0, Matrix.mul_one]
    · show (NormedSpace.exp (l (Fin.last L) 0))⁻¹ * θ.2.2 = θ.2.2
      rw [hG0, inv_one, Matrix.one_mul]
  have hnamed : ∀ x, Named χ layers skips θ (Φ x) := fun x =>
    ⟨fun k => NormedSpace.exp (l k x), fun k => passes_exp_idn χ (hlmem k x), rfl,
      fun ℓ => hφc ℓ x (hdet _ x)
        (fun hp => (congrArg NormedSpace.exp ((hlrel x ℓ).1 hp)).trans NormedSpace.exp_zero)
        (fun hs => congrArg NormedSpace.exp ((hlrel x ℓ).2 hs)), rfl⟩
  refine ⟨Φ, Φ', hΦ, hΦ0, hnamed, fun v hv => ?_⟩
  have h1 : ∀ ℓ, φ' ℓ v = 0 := fun ℓ => congrArg (fun p => p.2.1 ℓ) hv
  refine ⟨fun k => ?_, fun ℓ => (hφk ℓ v (h1 ℓ)).2⟩
  -- `E Z_0 = 0`, and `Z_ℓ = 0` behind every layer
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨ℓ, rfl⟩
  · exact hE _ ((hE'v v).symm.trans (congrArg (fun p => p.1) hv))
  · by_cases hp : (layers ℓ).IsPlain
    · exact (hlrel v ℓ).1 hp
    · exact (hφk ℓ v (h1 ℓ)).1 hp

/-- **Local identifiability** (see the header). -/
theorem ae_identifiable (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (skips : Fin L → Skip)
    {χ : HiddenNorm L} (hχ : χ.Pos) (μ : Measure (Weights d dIn dOut χ layers skips))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      network χ layers skips T θ' = network χ layers skips T θ ↔ Named χ layers skips θ θ' := by
  classical
  -- one change of basis for every free segment, and the changes of the biases `b_i`
  obtain ⟨S, hS, hrel⟩ := exists_segments (links layers skips) (χ.lie (Fin d))
  let I := {k : Fin (L + 1) // StartsSegment (links layers skips) k
    ∧ FreeFrom (links layers skips) k}
  let M := (I → χ.lie (Fin d)) × (∀ ℓ, Fin ((layers ℓ).numSlstm d) → ℝ)
  let l : Fin (L + 1) → M →L[ℝ] Matrix (Fin d) (Fin d) ℝ := fun k =>
    LinearMap.toContinuousLinearMap ((χ.lie (Fin d)).subtype ∘ₗ LinearMap.proj k ∘ₗ S
      ∘ₗ LinearMap.fst ℝ _ _)
  let β : ∀ ℓ, M →L[ℝ] (Fin ((layers ℓ).numSlstm d) → ℝ) := fun ℓ =>
    LinearMap.toContinuousLinearMap (LinearMap.proj ℓ ∘ₗ LinearMap.snd ℝ _ _)
  have hlmem : ∀ k x, l k x ∈ χ.lie (Fin d) := fun k x => (S x.1 k).2
  have hlrel : ∀ x ℓ, (links layers skips ℓ).Rel (l ℓ.castSucc x) (l ℓ.succ x) := fun x ℓ =>
    hrel x.1 ℓ
  filter_upwards [funDim_recurrent hd hIn hOut hT hl skips hχ μ,
    (generically_exists_family hIn hl skips χ l hlmem hlrel β).ae μ] with θ hdim hgen
  obtain ⟨Φ, Φ', hΦ, hΦ0, hnamed, hker⟩ := hgen
  -- the derivative is injective
  have hinj : Function.Injective Φ' := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := hker v hv
    have h3 : S v.1 = 0 := funext fun k => Subtype.ext (h1 k)
    exact Prod.ext ((map_eq_zero_iff S hS).1 h3) (funext h2)
  -- the number of the parameters `(ζ, β)`
  have hfin : Module.finrank ℝ M
      = numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, HiddenNorm.finrank_lie, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [numFree, freeSegments, Nat.card_eq_fintype_card]
  -- so no other weights near `θ` have the same function
  have h := exists_mem_orbit_of_fam_eq (analyticOnNhd_network hχ layers skips) hΦ hΦ0 hinj
    (Filter.Eventually.of_forall fun x => (hnamed x).network_eq T)
    (by rw [hfin, hdim, finrank_weights]) Filter.univ_mem
  filter_upwards [h] with θ' hθ'
  refine ⟨fun hF => ?_, fun hN => hN.network_eq T⟩
  obtain ⟨x, -, rfl⟩ := hθ' hF
  exact hnamed x

/-- With `G = G' = 1` the maps leave the weights of a plain layer with an identity skip as they
are, if it is not an sLSTM layer. -/
private theorem Layer.Change.eq_of_one {χ : Normalization} {y : Layer} (hp : y.IsPlain)
    (hs : y ≠ .slstm) {q q' : (y.block d χ .identity).Wt}
    (h : y.Change χ .identity 1 1 q q') : q' = q := by
  -- fixed places have no trained numbers
  have h0 : ∀ (e : Matrix (Fin d) (Fin d) ℝ) (a a' : (Slot.fixed e).Q), a = a' := fun e a a' =>
    Subsingleton.elim (α := Fin 0 → ℝ) a a'
  cases y with
  | lstm p =>
    refine Prod.ext (h.1.trans ?_) (Prod.ext (h0 _ _ _) (h0 _ _ _))
    rw [inv_one, Matrix.one_mul, Matrix.one_mul]
    rfl
  | projectedLstm n r p => exact hp.elim
  | gru =>
    refine Prod.ext (h.1.trans ?_) (Prod.ext (h0 _ _ _) (h0 _ _ _))
    rw [inv_one, Matrix.one_mul]
    rfl
  | slstm => exact absurd rfl hs
  | projectedSlstm n r => exact hp.elim

/-- **"In a plain network with identity skips there are none, and no other weights nearby have the
same function."** The layers are LSTM layers with or without peephole weights and GRU layers. -/
theorem ae_isolated_plain (hL : 1 ≤ L) (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hp : ∀ ℓ, (layers ℓ).IsPlain) (hs : ∀ ℓ, layers ℓ ≠ .slstm)
    {χ : HiddenNorm L} (hχ : χ.Pos)
    (μ : Measure (Weights d dIn dOut χ layers fun _ => .identity)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ, network χ layers (fun _ => .identity) T θ'
      = network χ layers (fun _ => .identity) T θ → θ' = θ := by
  have hl : ∀ ℓ, (layers ℓ).InScope d := fun ℓ => by
    have h := hp ℓ
    cases hy : layers ℓ with
    | projectedLstm n r p => rw [hy] at h; exact h.elim
    | projectedSlstm n r => rw [hy] at h; exact h.elim
    | _ => trivial
  filter_upwards [ae_identifiable hd hIn hOut hT hl (fun _ => .identity) hχ μ] with θ hθ
  filter_upwards [hθ] with θ' hθ' hF
  obtain ⟨G, hG, hE, hw, hD⟩ := hθ'.1 hF
  -- all matrices are the identity: `G_ℓ = 1` behind every layer, and `G_0 = G_1`
  have h1 : ∀ ℓ : Fin L, G ℓ.succ = 1 := fun ℓ => (hw ℓ).eq_one (hp ℓ)
  have h2 : ∀ k, G k = 1 := by
    intro k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨ℓ, rfl⟩
    · let ℓ : Fin L := ⟨0, hL⟩
      have h3 : G ℓ.succ = G ℓ.castSucc :=
        (hw ℓ).eq_of_identity ((hG ℓ.castSucc).get 0).isUnit_det rfl
      exact h3.symm.trans (h1 ℓ)
    · exact h1 ℓ
  refine Prod.ext ?_ (Prod.ext (funext fun ℓ => ?_) ?_)
  · rw [hE, h2, Matrix.mul_one]
  · have h3 := hw ℓ
    rw [h2, h2] at h3
    exact h3.eq_of_one (hp ℓ) (hs ℓ)
  · rw [hD, h2, inv_one, Matrix.one_mul]

end LSTM
