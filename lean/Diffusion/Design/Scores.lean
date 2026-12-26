import SkipsLean.Imports
import SkipsLean.Basic.RMSNorm

/-!
# The scores of heads with normalized queries and keys

Paper, Appendix B.2: "For rows `a, b ∈ ℝ^{1×d}` let `σ_𝓡(a, b) = ν(a W_Q) [γ_Q] 𝓡 [γ_K] ν(b W_K)^⊤`
be the score of a head without the factor `1/√d_h`. With rotary embeddings the matrices `𝓡` rotate
`d_h/2` coordinate planes. We say that a set of these matrices *separates the planes* if only the
matrices that act on every plane as a multiple of a rotation commute with all products `𝓡 𝓡'^{-1}`
of its members."

The coordinates of a head are pairs `(j, i)` of a plane `j` and `i ∈ {0, 1}`.

* `rotPlanes θ`: the rotation of the plane `j` by the angle `θ j`, for all planes.
* `SeparatesPlanes`: a set of rotations separates the planes; `separatesPlanes_of_cos_ne`: a
  criterion in terms of the angles.
* `ScoreWts`, `qkScore`: the matrices `W_Q`, `W_K` and the gains `γ_Q`, `γ_K` of a head, and `σ_𝓡`.
* `scores`: **Lemma 8** (Scores). `scores_kernel`: for all rows and any invertible kernel.
  `scores_plain`: the remark after its proof, `𝓡 = I`.
-/

namespace Diffusion

open Matrix
open Skips (rmsRow)
open scoped Matrix.Norms.Elementwise

variable {d h p : Type*} [Fintype d] [Fintype h] [Fintype p] [DecidableEq h] [DecidableEq p]

/-- **The rotation of all planes** of a head, of the plane `j` by the angle `θ j`. -/
noncomputable def rotPlanes (θ : p → ℝ) : Matrix (p × Fin 2) (p × Fin 2) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then
      (if x.2 = y.2 then Real.cos (θ x.1)
        else if x.2 = 0 then -Real.sin (θ x.1) else Real.sin (θ x.1))
    else 0

/-- **A matrix that acts on every plane as a multiple of a rotation:** the block of the plane `j` is
`α_j I + β_j J` with the rotation `J` by a quarter turn, and all other blocks are zero. -/
def planewise (α β : p → ℝ) : Matrix (p × Fin 2) (p × Fin 2) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (if x.2 = y.2 then α x.1 else if x.2 = 0 then -β x.1 else β x.1) else 0

/-- **A set of rotations separates the planes,** if only the matrices that act on every plane as a
multiple of a rotation commute with all products `𝓡 𝓡'^{-1}` of its members. The set is given by the
angles, and `𝓡 𝓡'^{-1}` is the rotation by the differences of the angles. -/
def SeparatesPlanes (Θ : Set (p → ℝ)) : Prop :=
  ∀ Y : Matrix (p × Fin 2) (p × Fin 2) ℝ,
    (∀ θ ∈ Θ, ∀ θ' ∈ Θ, Y * rotPlanes (θ - θ') = rotPlanes (θ - θ') * Y) →
      ∃ α β : p → ℝ, Y = planewise α β

omit [Fintype p] in
/-- The rotation of all planes acts on every plane as a multiple of a rotation. -/
private theorem rotPlanes_eq (θ : p → ℝ) :
    rotPlanes θ = planewise (fun j => Real.cos (θ j)) fun j => Real.sin (θ j) := rfl

/-- The entries of a product with a `planewise` matrix on the right. -/
private theorem mul_planewise_apply (M : Matrix (p × Fin 2) (p × Fin 2) ℝ) (α β : p → ℝ)
    (x : p × Fin 2) (j : p) :
    (M * planewise α β) x (j, 0) = M x (j, 0) * α j + M x (j, 1) * β j ∧
      (M * planewise α β) x (j, 1) = -(M x (j, 0) * β j) + M x (j, 1) * α j := by
  constructor <;> rw [Matrix.mul_apply, Fintype.sum_prod_type] <;>
    simp only [Fin.sum_univ_two, planewise, Matrix.of_apply] <;>
    rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp)] <;> simp

/-- The entries of a product with a `planewise` matrix on the left. -/
private theorem planewise_mul_apply (M : Matrix (p × Fin 2) (p × Fin 2) ℝ) (α β : p → ℝ)
    (j : p) (y : p × Fin 2) :
    (planewise α β * M) (j, 0) y = α j * M (j, 0) y - β j * M (j, 1) y ∧
      (planewise α β * M) (j, 1) y = β j * M (j, 0) y + α j * M (j, 1) y := by
  constructor <;> rw [Matrix.mul_apply, Fintype.sum_prod_type] <;>
    simp only [Fin.sum_univ_two, planewise, Matrix.of_apply] <;>
    rw [Finset.sum_eq_single j (fun j' _ h => by simp [h.symm]) (by simp)] <;> simp [sub_eq_add_neg]

omit [Fintype p] [DecidableEq p] in
/-- Two matrices on the planes are equal, if their entries at the pairs `(j, 0)`, `(j, 1)` are. -/
private theorem planes_ext {M N : Matrix (p × Fin 2) (p × Fin 2) ℝ}
    (h : ∀ j j', M (j, 0) (j', 0) = N (j, 0) (j', 0) ∧ M (j, 0) (j', 1) = N (j, 0) (j', 1) ∧
      M (j, 1) (j', 0) = N (j, 1) (j', 0) ∧ M (j, 1) (j', 1) = N (j, 1) (j', 1)) : M = N := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  obtain ⟨h1, h2, h3, h4⟩ := h j j'
  fin_cases i <;> fin_cases i' <;> assumption

omit [Fintype p] in
/-- The entries of a `planewise` matrix in the block of the planes `j` and `j'`. -/
private theorem planewise_entries (α β : p → ℝ) (j j' : p) :
    planewise α β (j, 0) (j', 0) = (if j = j' then α j else 0) ∧
      planewise α β (j, 0) (j', 1) = (if j = j' then -β j else 0) ∧
      planewise α β (j, 1) (j', 0) = (if j = j' then β j else 0) ∧
      planewise α β (j, 1) (j', 1) = (if j = j' then α j else 0) := by
  simp [planewise]

/-- The product of two `planewise` matrices, as for complex numbers. -/
private theorem planewise_mul (α β α' β' : p → ℝ) :
    planewise α β * planewise α' β'
      = planewise (fun j => α j * α' j - β j * β' j) fun j => α j * β' j + β j * α' j := by
  refine planes_ext fun j j' => ?_
  obtain ⟨h1, h2, h3, h4⟩ := planewise_entries α β j j'
  obtain ⟨h5, h6, h7, h8⟩ := planewise_entries
    (fun j => α j * α' j - β j * β' j) (fun j => α j * β' j + β j * α' j) j j'
  rw [(mul_planewise_apply _ α' β' (j, 0) j').1, (mul_planewise_apply _ α' β' (j, 0) j').2,
    (mul_planewise_apply _ α' β' (j, 1) j').1, (mul_planewise_apply _ α' β' (j, 1) j').2,
    h1, h2, h3, h4, h5, h6, h7, h8]
  by_cases hj : j = j'
  · subst hj
    simp only [ite_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp [hj]

/-- `planewise` matrices commute. -/
private theorem planewise_comm (α β α' β' : p → ℝ) :
    planewise α β * planewise α' β' = planewise α' β' * planewise α β := by
  rw [planewise_mul, planewise_mul]
  congr 1 <;> funext j <;> ring

/-- The product of two rotations of the planes is the rotation by the sums of the angles. -/
private theorem rotPlanes_mul (θ θ' : p → ℝ) :
    rotPlanes θ * rotPlanes θ' = rotPlanes (θ + θ') := by
  rw [rotPlanes_eq, rotPlanes_eq, rotPlanes_eq, planewise_mul]
  refine congrArg₂ planewise (funext fun j => (Real.cos_add _ _).symm) (funext fun j => ?_)
  rw [Pi.add_apply, Real.sin_add]
  ring

omit [Fintype p] in
/-- The rotation by the angles zero is the identity. -/
private theorem rotPlanes_zero : rotPlanes (0 : p → ℝ) = 1 := by
  ext x y
  simp only [rotPlanes, Matrix.of_apply, Pi.zero_apply, Real.cos_zero, Real.sin_zero, neg_zero,
    ite_self, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- A rotation of the planes is invertible. -/
private theorem isUnit_rotPlanes (θ : p → ℝ) : IsUnit (rotPlanes θ) :=
  IsUnit.of_mul_eq_one (rotPlanes (-θ)) (by
    rw [rotPlanes_mul, add_neg_cancel, rotPlanes_zero])

/-- **One block of a matrix that commutes with a rotation:** it vanishes, if the cosines of the
angles in the two planes are different. -/
private theorem block_eq_zero {c c' s s' x y z t : ℝ} (hc : c ≠ c')
    (h1 : x * c' + y * s' = c * x - s * z) (h2 : -(x * s') + y * c' = c * y - s * t)
    (h3 : z * c' + t * s' = s * x + c * z) (h4 : -(z * s') + t * c' = s * y + c * t) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  have hd : c' - c ≠ 0 := sub_ne_zero.2 hc.symm
  have hp : ∀ r : ℝ, (c' - c) ^ 2 + r ^ 2 ≠ 0 := fun r => by positivity
  -- the sums and the differences of the entries on the two diagonals
  have h5 : x + t = 0 := (mul_eq_zero.1 (show ((c' - c) ^ 2 + (s' - s) ^ 2) * (x + t) = 0 by
    linear_combination (c' - c) * (h1 + h4) - (s' - s) * (h2 - h3))).resolve_left (hp _)
  have h6 : x - t = 0 := (mul_eq_zero.1 (show ((c' - c) ^ 2 + (s' + s) ^ 2) * (x - t) = 0 by
    linear_combination (c' - c) * (h1 - h4) - (s' + s) * (h2 + h3))).resolve_left (hp _)
  have h7 : y - z = 0 := (mul_eq_zero.1 (show (c' - c) * (y - z) = 0 by
    linear_combination h2 - h3 + (s' - s) * h5)).resolve_left hd
  have h8 : y + z = 0 := (mul_eq_zero.1 (show (c' - c) * (y + z) = 0 by
    linear_combination h2 + h3 + (s' + s) * h6)).resolve_left hd
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **A criterion in terms of the angles:** every plane is moved by some product `𝓡 𝓡'^{-1}`, by an
angle that is no multiple of `π`, and any two planes are turned by some product by angles with
different cosines. -/
theorem separatesPlanes_of_cos_ne {Θ : Set (p → ℝ)}
    (h1 : ∀ j, ∃ θ ∈ Θ, ∃ θ' ∈ Θ, Real.sin (θ j - θ' j) ≠ 0)
    (h2 : ∀ j j', j ≠ j' → ∃ θ ∈ Θ, ∃ θ' ∈ Θ, Real.cos (θ j - θ' j) ≠ Real.cos (θ j' - θ' j')) :
    SeparatesPlanes Θ := by
  intro Y hY
  -- the four equations of the block of the planes `j` and `j'`
  have key : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ j j', _ := fun θ hθ θ' hθ' j j' => by
    have h3 := hY θ hθ θ' hθ'
    rw [rotPlanes_eq] at h3
    have h4 := fun x y => congrFun (congrFun h3 x) y
    have e1 := h4 (j, 0) (j', 0)
    have e2 := h4 (j, 0) (j', 1)
    have e3 := h4 (j, 1) (j', 0)
    have e4 := h4 (j, 1) (j', 1)
    rw [(mul_planewise_apply _ _ _ _ _).1, (planewise_mul_apply _ _ _ _ _).1] at e1
    rw [(mul_planewise_apply _ _ _ _ _).2, (planewise_mul_apply _ _ _ _ _).1] at e2
    rw [(mul_planewise_apply _ _ _ _ _).1, (planewise_mul_apply _ _ _ _ _).2] at e3
    rw [(mul_planewise_apply _ _ _ _ _).2, (planewise_mul_apply _ _ _ _ _).2] at e4
    exact And.intro e1 (And.intro e2 (And.intro e3 e4))
  refine ⟨fun j => Y (j, 0) (j, 0), fun j => Y (j, 1) (j, 0), planes_ext fun j j' => ?_⟩
  obtain ⟨h5, h6, h7, h8⟩ := planewise_entries
    (fun j => Y (j, 0) (j, 0)) (fun j => Y (j, 1) (j, 0)) j j'
  rw [h5, h6, h7, h8]
  by_cases hj : j = j'
  · -- in one plane an angle with a sine that is not zero gives the form `α I + β J`
    subst hj
    obtain ⟨θ, hθ, θ', hθ', hs⟩ := h1 j
    obtain ⟨e1, e2, -, -⟩ := key θ hθ θ' hθ' j j
    simp only [Pi.sub_apply] at e1 e2
    simp only [ite_true, true_and]
    constructor
    · exact mul_left_cancel₀ hs (by linear_combination e1)
    · exact mul_left_cancel₀ hs (by linear_combination e2)
  · -- between two planes an angle with different cosines makes the block zero
    obtain ⟨θ, hθ, θ', hθ', hc⟩ := h2 j j' hj
    obtain ⟨e1, e2, e3, e4⟩ := key θ hθ θ' hθ' j j'
    simp only [Pi.sub_apply] at e1 e2 e3 e4
    simpa only [hj, ite_false] using block_eq_zero hc e1 e2 e3 e4

/-- **The weights that enter the score of a head:** `((W_Q, W_K), (γ_Q, γ_K))`. -/
abbrev ScoreWts (d h : Type*) : Type _ := (Matrix d h ℝ × Matrix d h ℝ) × ((h → ℝ) × (h → ℝ))

/-- **The score** `σ_𝓡(a, b) = ν(a W_Q) [γ_Q] 𝓡 [γ_K] ν(b W_K)^⊤` of a head with normalized queries
and keys, with the RMSNorm `ν` on `ℝ^{1×d_h}` with the constant `ε`. -/
noncomputable def qkScore (ε : ℝ) (R : Matrix h h ℝ) (w : ScoreWts d h) (a b : d → ℝ) : ℝ :=
  ((rmsRow ε (a ᵥ* w.1.1) * w.2.1) ᵥ* R) ⬝ᵥ (rmsRow ε (b ᵥ* w.1.2) * w.2.2)

/-! ### The derivative of a score, and flat scores as linear equations -/

/-- The number under the square root of the RMSNorm of the row `v`. -/
private noncomputable def nrm (ε : ℝ) (v : h → ℝ) : ℝ := (v ⬝ᵥ v) / (Fintype.card h : ℝ) + ε

/-- The matrix `[γ_Q] R [γ_K]` between a query and a key. -/
private def gainMat (R : Matrix h h ℝ) (γ : (h → ℝ) × (h → ℝ)) : Matrix h h ℝ :=
  diagonal γ.1 * R * diagonal γ.2

/-- The derivative `[γ̇_Q] R [γ_K] + [γ_Q] R [γ̇_K]` of `gainMat` along `δ`. -/
private def gainDir (R : Matrix h h ℝ) (γ δ : (h → ℝ) × (h → ℝ)) : Matrix h h ℝ :=
  diagonal δ.1 * R * diagonal γ.2 + diagonal γ.1 * R * diagonal δ.2

/-- The derivative of `q [γ_Q] R [γ_K] k^⊤`, with the rows `q = a W_Q` and `k = b W_K`. -/
private def pairDir (R : Matrix h h ℝ) (w η : ScoreWts d h) (a b : d → ℝ) : ℝ :=
  (a ᵥ* η.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2)) + (a ᵥ* w.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ (b ᵥ* η.1.2))
    + (a ᵥ* w.1.1) ⬝ᵥ (gainDir R w.2 η.2 *ᵥ (b ᵥ* w.1.2))

omit [DecidableEq h] in
/-- The number under the square root is positive. -/
private theorem nrm_pos {ε : ℝ} (hε : 0 < ε) (v : h → ℝ) : 0 < nrm ε v := by
  have h1 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  unfold nrm
  positivity

/-- The pairing with a matrix between two diagonal matrices, as a double sum. -/
private theorem dot_diag_mulVec (R : Matrix h h ℝ) (γ δ q k : h → ℝ) :
    q ⬝ᵥ ((diagonal γ * R * diagonal δ) *ᵥ k)
      = ∑ x, ∑ y, q x * γ x * R x y * (k y * δ y) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_diagonal, diagonal_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq h] in
/-- The score is the pairing of the query and the key, divided by their two lengths. -/
private theorem qkScore_eq (ε : ℝ) (R : Matrix h h ℝ) (w : ScoreWts d h) (a b : d → ℝ) :
    qkScore ε R w a b = (Real.sqrt (nrm ε (a ᵥ* w.1.1)))⁻¹ * (Real.sqrt (nrm ε (b ᵥ* w.1.2)))⁻¹
      * ∑ x, ∑ y, (a ᵥ* w.1.1) x * w.2.1 x * R x y * ((b ᵥ* w.1.2) y * w.2.2 y) := by
  show ∑ y, (∑ x, (Real.sqrt (nrm ε (a ᵥ* w.1.1)))⁻¹ * (a ᵥ* w.1.1) x * w.2.1 x * R x y)
    * ((Real.sqrt (nrm ε (b ᵥ* w.1.2)))⁻¹ * (b ᵥ* w.1.2) y * w.2.2 y) = _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq h] in
/-- The score is differentiable in the weights. -/
private theorem differentiable_qkScore {ε : ℝ} (hε : 0 < ε) (R : Matrix h h ℝ) (a b : d → ℝ) :
    Differentiable ℝ fun w : ScoreWts d h => qkScore ε R w a b := by
  have hQ : ∀ x, Differentiable ℝ fun w : ScoreWts d h => (a ᵥ* w.1.1) x := fun x => by
    refine Differentiable.fun_sum fun i _ => ?_
    have h1 : Differentiable ℝ fun w : ScoreWts d h => w.1.1 := differentiable_fst.fst
    exact (differentiable_const _).mul (differentiable_pi.1 (differentiable_pi.1 h1 i) x)
  have hK : ∀ x, Differentiable ℝ fun w : ScoreWts d h => (b ᵥ* w.1.2) x := fun x => by
    refine Differentiable.fun_sum fun i _ => ?_
    have h1 : Differentiable ℝ fun w : ScoreWts d h => w.1.2 := differentiable_fst.snd
    exact (differentiable_const _).mul (differentiable_pi.1 (differentiable_pi.1 h1 i) x)
  have hγ : ∀ x, Differentiable ℝ fun w : ScoreWts d h => w.2.1 x := fun x =>
    differentiable_pi.1 differentiable_snd.fst x
  have hγ' : ∀ x, Differentiable ℝ fun w : ScoreWts d h => w.2.2 x := fun x =>
    differentiable_pi.1 differentiable_snd.snd x
  have hn : ∀ f : ScoreWts d h → h → ℝ, (∀ x, Differentiable ℝ fun w => f w x) →
      Differentiable ℝ fun w => (Real.sqrt (nrm ε (f w)))⁻¹ := by
    intro f hf
    have h2 : Differentiable ℝ fun w => f w ⬝ᵥ f w :=
      Differentiable.fun_sum fun x _ => (hf x).mul (hf x)
    have h1 : Differentiable ℝ fun w => nrm ε (f w) := by
      have h3 := (h2.mul_const (Fintype.card h : ℝ)⁻¹).add_const ε
      simp only [← div_eq_mul_inv] at h3
      exact h3
    exact (h1.sqrt fun w => (nrm_pos hε _).ne').inv fun w =>
      (Real.sqrt_pos.2 (nrm_pos hε _)).ne'
  simp only [qkScore_eq]
  exact ((hn _ hQ).mul (hn _ hK)).mul <| Differentiable.fun_sum fun x _ =>
    Differentiable.fun_sum fun y _ =>
      (((hQ x).mul (hγ x)).mul (differentiable_const _)).mul ((hK y).mul (hγ' y))

omit [DecidableEq h] in
/-- The derivative of one over the length of a row that moves along a line. -/
private theorem hasDerivAt_inv_sqrt_nrm {ε : ℝ} (hε : 0 < ε) (v u : h → ℝ) :
    HasDerivAt (fun s : ℝ => (Real.sqrt (nrm ε (v + s • u)))⁻¹)
      (-((Real.sqrt (nrm ε v))⁻¹ * ((v ⬝ᵥ u) / (Fintype.card h : ℝ) / nrm ε v))) 0 := by
  have h0 : v + (0 : ℝ) • u = v := by rw [zero_smul, add_zero]
  have hN := nrm_pos hε v
  have hs := Real.sqrt_pos.2 hN
  -- the number under the root
  have h1 : HasDerivAt (fun s : ℝ => nrm ε (v + s • u))
      (2 * ((v ⬝ᵥ u) / (Fintype.card h : ℝ))) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (v + s • u) ⬝ᵥ (v + s • u)) (∑ x, 2 * (v x * u x)) 0 := by
      refine HasDerivAt.fun_sum fun x _ => ?_
      have h3 : HasDerivAt (fun s : ℝ => v x + s * u x) (u x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u x)).const_add (v x)
      refine (h3.fun_mul h3).congr_deriv ?_
      ring
    refine ((h2.div_const _).add_const _).congr_deriv ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    rfl
  have h4 := (h1.sqrt (by rw [h0]; exact hN.ne')).fun_inv (by rw [h0]; exact hs.ne')
  refine h4.congr_deriv ?_
  rw [h0, Real.sq_sqrt hN.le]
  field_simp

/-- **When the derivative of a score vanishes:** the first equation of the proof in the paper. -/
private theorem fderiv_qkScore_eq_zero_iff {ε : ℝ} (hε : 0 < ε) (R : Matrix h h ℝ)
    (w η : ScoreWts d h) (a b : d → ℝ) :
    fderiv ℝ (fun w => qkScore ε R w a b) w η = 0 ↔
      pairDir R w η a b * (nrm ε (a ᵥ* w.1.1) * nrm ε (b ᵥ* w.1.2))
        = (a ᵥ* w.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2))
          * (((a ᵥ* w.1.1) ⬝ᵥ (a ᵥ* η.1.1)) / (Fintype.card h : ℝ) * nrm ε (b ᵥ* w.1.2)
            + ((b ᵥ* w.1.2) ⬝ᵥ (b ᵥ* η.1.2)) / (Fintype.card h : ℝ) * nrm ε (a ᵥ* w.1.1)) := by
  -- the derivative along the line through `w`
  have hline : HasDerivAt (fun s : ℝ => w + s • η) η 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add w).congr_deriv (one_smul ℝ η)
  have h0 : w + (0 : ℝ) • η = w := by rw [zero_smul, add_zero]
  have h1 := ((differentiable_qkScore hε R a b) w).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline h0.symm
  -- the rows and the gains move along lines
  have hq : ∀ s : ℝ, a ᵥ* (w + s • η).1.1 = a ᵥ* w.1.1 + s • (a ᵥ* η.1.1) := fun s => by
    show a ᵥ* (w.1.1 + s • η.1.1) = _
    rw [vecMul_add, vecMul_smul]
  have hk : ∀ s : ℝ, b ᵥ* (w + s • η).1.2 = b ᵥ* w.1.2 + s • (b ᵥ* η.1.2) := fun s => by
    show b ᵥ* (w.1.2 + s • η.1.2) = _
    rw [vecMul_add, vecMul_smul]
  have hl : ∀ u v : ℝ, HasDerivAt (fun s : ℝ => u + s * v) v 0 := fun u v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
  -- the derivative of the pairing
  have hB : HasDerivAt (fun s : ℝ => ∑ x, ∑ y, (a ᵥ* (w + s • η).1.1) x * (w + s • η).2.1 x * R x y
      * ((b ᵥ* (w + s • η).1.2) y * (w + s • η).2.2 y)) (pairDir R w η a b) 0 := by
    have h2 : pairDir R w η a b = ∑ x, ∑ y,
        (((a ᵥ* η.1.1) x * w.2.1 x + (a ᵥ* w.1.1) x * η.2.1 x) * R x y
            * ((b ᵥ* w.1.2) y * w.2.2 y)
          + (a ᵥ* w.1.1) x * w.2.1 x * R x y
            * ((b ᵥ* η.1.2) y * w.2.2 y + (b ᵥ* w.1.2) y * η.2.2 y)) := by
      simp only [pairDir, gainMat, gainDir, add_mulVec, dotProduct_add, dot_diag_mulVec,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h2]
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
    simp only [hq, hk]
    have h3 := (((hl ((a ᵥ* w.1.1) x) ((a ᵥ* η.1.1) x)).fun_mul
      (hl (w.2.1 x) (η.2.1 x))).mul_const (R x y)).fun_mul
      ((hl ((b ᵥ* w.1.2) y) ((b ᵥ* η.1.2) y)).fun_mul (hl (w.2.2 y) (η.2.2 y)))
    refine h3.congr_deriv ?_
    simp only [zero_mul, add_zero]
  -- the derivative of the score
  have h4 : HasDerivAt (fun s : ℝ => qkScore ε R (w + s • η) a b)
      ((Real.sqrt (nrm ε (a ᵥ* w.1.1)))⁻¹ * (Real.sqrt (nrm ε (b ᵥ* w.1.2)))⁻¹ *
        (pairDir R w η a b - (a ᵥ* w.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2))
          * (((a ᵥ* w.1.1) ⬝ᵥ (a ᵥ* η.1.1)) / (Fintype.card h : ℝ) / nrm ε (a ᵥ* w.1.1)
            + ((b ᵥ* w.1.2) ⬝ᵥ (b ᵥ* η.1.2)) / (Fintype.card h : ℝ) / nrm ε (b ᵥ* w.1.2)))) 0 := by
    simp only [qkScore_eq]
    have h5 := ((hasDerivAt_inv_sqrt_nrm hε (a ᵥ* w.1.1) (a ᵥ* η.1.1)).fun_mul
      (hasDerivAt_inv_sqrt_nrm hε (b ᵥ* w.1.2) (b ᵥ* η.1.2)))
    simp only [← hq, ← hk] at h5
    refine (h5.fun_mul hB).congr_deriv ?_
    simp only [h0, gainMat, dot_diag_mulVec]
    ring
  have h6 := h1.unique h4
  have hN := nrm_pos hε (a ᵥ* w.1.1)
  have hN' := nrm_pos hε (b ᵥ* w.1.2)
  have hs := Real.sqrt_pos.2 hN
  have hs' := Real.sqrt_pos.2 hN'
  rw [show fderiv ℝ (fun w => qkScore ε R w a b) w η = _ from h6, mul_eq_zero,
    or_iff_right (by positivity), sub_eq_zero]
  field_simp

/-- The derivative of the pairing is linear in both rows. -/
private theorem pairDir_smul_smul (R : Matrix h h ℝ) (w η : ScoreWts d h) (a b : d → ℝ) (x y : ℝ) :
    pairDir R w η (x • a) (y • b) = x * y * pairDir R w η a b := by
  simp only [pairDir, smul_vecMul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **The parts of the first equation:** if the derivative of the score vanishes at all multiples of
two rows, then equation (7) holds, and the pairing vanishes or both `q·q̇` and `k·k̇` do. -/
private theorem parts_of_flat {ε : ℝ} (hε : 0 < ε) (R : Matrix h h ℝ) (w η : ScoreWts d h)
    (a b : d → ℝ)
    (hflat : ∀ x y : ℝ, fderiv ℝ (fun w => qkScore ε R w (x • a) (y • b)) w η = 0) :
    pairDir R w η a b = 0 ∧
      (a ᵥ* w.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2))
        * ((a ᵥ* w.1.1) ⬝ᵥ (a ᵥ* η.1.1)) = 0 ∧
      (a ᵥ* w.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2))
        * ((b ᵥ* w.1.2) ⬝ᵥ (b ᵥ* η.1.2)) = 0 := by
  rcases isEmpty_or_nonempty h with hh | hh
  · simp [pairDir, dotProduct]
  have hn : (Fintype.card h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the first equation at the rows `x a` and `y b`
  have key : ∀ x y : ℝ, _ := fun x y =>
    (fderiv_qkScore_eq_zero_iff hε R w η (x • a) (y • b)).1 (hflat x y)
  simp only [pairDir_smul_smul, nrm, smul_vecMul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul] at key
  generalize pairDir R w η a b = P at key ⊢
  generalize (a ᵥ* w.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2)) = B at key ⊢
  generalize (a ᵥ* w.1.1) ⬝ᵥ (a ᵥ* w.1.1) = Q at key
  generalize (b ᵥ* w.1.2) ⬝ᵥ (b ᵥ* w.1.2) = K at key
  generalize (a ᵥ* w.1.1) ⬝ᵥ (a ᵥ* η.1.1) = r at key ⊢
  generalize (b ᵥ* w.1.2) ⬝ᵥ (b ᵥ* η.1.2) = s at key ⊢
  generalize (Fintype.card h : ℝ) = n at key hn
  -- four values of `(x, y)` separate the coefficients of the polynomial
  have h11 := key 1 1
  have h21 := key 2 1
  have h12 := key 1 2
  have h22 := key 2 2
  have hP : P = 0 := by
    have h1 : ε ^ 2 * P = 0 := by
      linear_combination (16 / 9) * h11 - (2 / 9) * h21 - (2 / 9) * h12 + (1 / 36) * h22
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hε.ne')
  subst hP
  refine ⟨rfl, ?_, ?_⟩
  · have h1 : ε * (B * r / n) = 0 := by
      linear_combination (-4 / 3) * h11 + (1 / 6) * h12
    have h2 := (mul_eq_zero.1 h1).resolve_left hε.ne'
    exact (div_eq_zero_iff.1 h2).resolve_right hn
  · have h1 : ε * (B * s / n) = 0 := by
      linear_combination (-4 / 3) * h11 + (1 / 6) * h21
    have h2 := (mul_eq_zero.1 h1).resolve_left hε.ne'
    exact (div_eq_zero_iff.1 h2).resolve_right hn

omit [Fintype h] [DecidableEq h] in
/-- A linear form that vanishes on subspaces that span everything is zero. -/
private theorem dot_eq_zero_of_sSup {S : Set (Submodule ℝ (d → ℝ))} (hS : sSup S = ⊤) (u : d → ℝ)
    (hu : ∀ V ∈ S, ∀ a ∈ V, a ⬝ᵥ u = 0) (a : d → ℝ) : a ⬝ᵥ u = 0 := by
  -- the zeros of the form are a subspace
  let Z : Submodule ℝ (d → ℝ) :=
    { carrier := {a | a ⬝ᵥ u = 0}
      add_mem' := fun {x y} hx hy => by
        have hx' : x ⬝ᵥ u = 0 := hx
        have hy' : y ⬝ᵥ u = 0 := hy
        show (x + y) ⬝ᵥ u = 0
        rw [add_dotProduct, hx', hy', add_zero]
      zero_mem' := zero_dotProduct u
      smul_mem' := fun c x hx => by
        have hx' : x ⬝ᵥ u = 0 := hx
        show (c • x) ⬝ᵥ u = 0
        rw [smul_dotProduct, hx', smul_zero] }
  have h1 : sSup S ≤ Z := sSup_le fun V hV a ha => hu V hV a ha
  rw [hS] at h1
  exact h1 Submodule.mem_top

/-- The derivative of the pairing as a linear form in the row `a`. -/
private theorem pairDir_eq_dot (R : Matrix h h ℝ) (w η : ScoreWts d h) (a b : d → ℝ) :
    pairDir R w η a b = a ⬝ᵥ (η.1.1 *ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2))
      + w.1.1 *ᵥ (gainMat R w.2 *ᵥ (b ᵥ* η.1.2))
      + w.1.1 *ᵥ (gainDir R w.2 η.2 *ᵥ (b ᵥ* w.1.2))) := by
  simp only [pairDir, dotProduct_add, dotProduct_mulVec a]

/-- **From flat scores to linear equations:** equation (7) holds for all `a` and all `b ∈ ℬ`, and
`q·q̇ = 0` and `k·k̇ = 0` on the subspaces. -/
private theorem linear_of_flat {ε : ℝ} (hε : 0 < ε) {S : Set (Submodule ℝ (d → ℝ))}
    (hS : sSup S = ⊤) (ℬ : Submodule ℝ (d → ℝ)) (R : Matrix h h ℝ) (w η : ScoreWts d h)
    (hG : IsUnit (gainMat R w.2))
    (hflat : ∀ V ∈ S, ∀ a ∈ V, ∀ b ∈ ℬ, fderiv ℝ (fun w => qkScore ε R w a b) w η = 0)
    (hQ : ∀ q, ∃ a : d → ℝ, a ᵥ* w.1.1 = q) (hK : ∀ k, ∃ b ∈ ℬ, b ᵥ* w.1.2 = k) :
    (∀ a, ∀ b ∈ ℬ, pairDir R w η a b = 0) ∧
      (∀ V ∈ S, ∀ a ∈ V, (a ᵥ* w.1.1) ⬝ᵥ (a ᵥ* η.1.1) = 0) ∧
      (∀ b ∈ ℬ, (b ᵥ* w.1.2) ⬝ᵥ (b ᵥ* η.1.2) = 0) := by
  have hp : ∀ V ∈ S, ∀ a ∈ V, ∀ b ∈ ℬ, _ := fun V hV a ha b hb =>
    parts_of_flat hε R w η a b fun x y =>
      hflat V hV _ (V.smul_mem x ha) _ (ℬ.smul_mem y hb)
  refine ⟨fun a b hb => ?_, fun V hV a ha => ?_, fun b hb => ?_⟩
  · -- equation (7) is linear in `a`
    rw [pairDir_eq_dot]
    refine dot_eq_zero_of_sSup hS _ (fun V hV a ha => ?_) a
    rw [← pairDir_eq_dot]
    exact (hp V hV a ha b hb).1
  · -- if `q·q̇ ≠ 0`, the pairing of `q` with all `k` vanishes, so `q = 0`
    by_contra hne
    have h1 : ∀ k, (a ᵥ* w.1.1) ⬝ᵥ (gainMat R w.2 *ᵥ k) = 0 := fun k => by
      obtain ⟨b, hb, rfl⟩ := hK k
      exact (mul_eq_zero.1 (hp V hV a ha b hb).2.1).resolve_right hne
    have h2 : a ᵥ* w.1.1 = 0 := by
      refine dotProduct_eq_zero _ fun k => ?_
      obtain ⟨k', rfl⟩ := mulVec_surjective_iff_isUnit.2 hG k
      exact h1 k'
    exact hne (by rw [h2, zero_dotProduct])
  · -- if `k·k̇ ≠ 0`, the pairing of `k` with all `q` vanishes, so `k = 0`
    by_contra hne
    have h1 : ∀ a, a ⬝ᵥ (w.1.1 *ᵥ (gainMat R w.2 *ᵥ (b ᵥ* w.1.2))) = 0 := by
      refine dot_eq_zero_of_sSup hS _ fun V hV a ha => ?_
      rw [dotProduct_mulVec a]
      exact (mul_eq_zero.1 (hp V hV a ha b hb).2.2).resolve_right hne
    have h2 : gainMat R w.2 *ᵥ (b ᵥ* w.1.2) = 0 := by
      refine dotProduct_eq_zero _ fun q => ?_
      obtain ⟨a, rfl⟩ := hQ q
      rw [dotProduct_comm, ← dotProduct_mulVec]
      exact h1 a
    have h3 : b ᵥ* w.1.2 = 0 :=
      mulVec_injective_iff_isUnit.2 hG (by rw [h2, mulVec_zero])
    exact hne (by rw [h3, zero_dotProduct])

/-- A matrix whose pairings of all rows vanish is zero. -/
private theorem eq_zero_of_dot_mulVec {M : Matrix h h ℝ} (hM : ∀ q k, q ⬝ᵥ (M *ᵥ k) = 0) :
    M = 0 := by
  ext x y
  simpa using hM (Pi.single x 1) (Pi.single y 1)

/-- A matrix whose quadratic form vanishes is antisymmetric. -/
private theorem antisymm_of_dot {X : Matrix h h ℝ} (hX : ∀ q, q ⬝ᵥ (q ᵥ* X) = 0) (x y : h) :
    X x y = -X y x := by
  have h1 := hX (Pi.single x 1 + Pi.single y 1)
  have h2 := hX (Pi.single x 1)
  have h3 := hX (Pi.single y 1)
  simp only [add_vecMul, dotProduct_add, add_dotProduct, single_one_vecMul, single_dotProduct,
    one_mul, row_apply] at h1 h2 h3
  linarith

/-- **The derivatives of the weights are products:** `Ẇ_Q = W_Q X`, and `b Ẇ_K = b W_K X'` for all
`b ∈ ℬ`. With them equation (7) is a matrix equation for every member of a set of matrices. -/
private theorem exists_factors (ℬ : Submodule ℝ (d → ℝ)) (Rs : Set (Matrix h h ℝ))
    (w η : ScoreWts d h) (hne : Rs.Nonempty) (hG : ∀ R ∈ Rs, IsUnit (gainMat R w.2))
    (hlin : ∀ R ∈ Rs, ∀ a, ∀ b ∈ ℬ, pairDir R w η a b = 0)
    (hQ : ∀ q, ∃ a : d → ℝ, a ᵥ* w.1.1 = q) (hK : ∀ k, ∃ b ∈ ℬ, b ᵥ* w.1.2 = k) :
    ∃ X X' : Matrix h h ℝ, (∀ a, a ᵥ* η.1.1 = (a ᵥ* w.1.1) ᵥ* X) ∧
      (∀ b ∈ ℬ, b ᵥ* η.1.2 = (b ᵥ* w.1.2) ᵥ* X') ∧
      ∀ R ∈ Rs, X * gainMat R w.2 + gainMat R w.2 * X'ᵀ + gainDir R w.2 η.2 = 0 := by
  obtain ⟨R₀, hR₀⟩ := hne
  have hG₀ := hG R₀ hR₀
  choose f hf using hQ
  choose g hgm hg using hK
  -- the derivative of a query depends on the query only
  have hX : ∀ a, a ᵥ* η.1.1
      = (a ᵥ* w.1.1) ᵥ* Matrix.of fun x => f (Pi.single x 1) ᵥ* η.1.1 := by
    intro a
    have h1 : ∀ c : d → ℝ, c ᵥ* w.1.1 = 0 → c ᵥ* η.1.1 = 0 := by
      intro c hc
      refine dotProduct_eq_zero _ fun k => ?_
      obtain ⟨k', rfl⟩ := mulVec_surjective_iff_isUnit.2 hG₀ k
      have h2 := hlin R₀ hR₀ c (g k') (hgm k')
      simpa only [pairDir, hc, hg, zero_dotProduct, add_zero] using h2
    have h3 := h1 (a - ∑ x, (a ᵥ* w.1.1) x • f (Pi.single x 1)) (by
      rw [sub_vecMul, sum_vecMul]
      simp only [smul_vecMul, hf]
      rw [← pi_eq_sum_univ' (a ᵥ* w.1.1), sub_self])
    rw [sub_vecMul, sub_eq_zero] at h3
    rw [h3, sum_vecMul, vecMul_eq_sum (a ᵥ* w.1.1)]
    simp only [smul_vecMul]
    rfl
  -- the derivative of a key depends on the key only
  have hX' : ∀ b ∈ ℬ, b ᵥ* η.1.2
      = (b ᵥ* w.1.2) ᵥ* Matrix.of fun x => g (Pi.single x 1) ᵥ* η.1.2 := by
    intro b hb
    have h1 : ∀ c ∈ ℬ, c ᵥ* w.1.2 = 0 → c ᵥ* η.1.2 = 0 := by
      intro c hcm hc
      have h4 : gainMat R₀ w.2 *ᵥ (c ᵥ* η.1.2) = 0 := by
        refine dotProduct_eq_zero _ fun q => ?_
        have h2 := hlin R₀ hR₀ (f q) c hcm
        rw [dotProduct_comm]
        simpa only [pairDir, hc, hf, mulVec_zero, dotProduct_zero, add_zero, zero_add] using h2
      exact mulVec_injective_iff_isUnit.2 hG₀ (by rw [h4, mulVec_zero])
    have h3 := h1 (b - ∑ x, (b ᵥ* w.1.2) x • g (Pi.single x 1))
      (ℬ.sub_mem hb (ℬ.sum_mem fun x _ => ℬ.smul_mem _ (hgm _))) (by
      rw [sub_vecMul, sum_vecMul]
      simp only [smul_vecMul, hg]
      rw [← pi_eq_sum_univ' (b ᵥ* w.1.2), sub_self])
    rw [sub_vecMul, sub_eq_zero] at h3
    rw [h3, sum_vecMul, vecMul_eq_sum (b ᵥ* w.1.2)]
    simp only [smul_vecMul]
    rfl
  refine ⟨_, _, hX, hX', fun R hR => eq_zero_of_dot_mulVec fun q k => ?_⟩
  -- equation (7) at rows with the query `q` and the key `k`
  have h1 := hlin R hR (f q) (g k) (hgm k)
  rw [pairDir, hX, hX' _ (hgm k), hf, hg] at h1
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_transpose, dotProduct_mulVec q]
  exact h1

/-- **Without the gains,** equation (7) reads `Y R + R Y' = 0`. -/
private theorem conj_eq {γ δ : (h → ℝ) × (h → ℝ)} (hγQ : ∀ x, γ.1 x ≠ 0) (hγK : ∀ x, γ.2 x ≠ 0)
    {R X X' : Matrix h h ℝ}
    (hX : X * gainMat R γ + gainMat R γ * X'ᵀ + gainDir R γ δ = 0) :
    (Matrix.of fun x y => (γ.1 x)⁻¹ * (X x y * γ.1 y + diagonal δ.1 x y)) * R
      + R * (Matrix.of fun x y => (γ.2 x * X' y x + diagonal δ.2 x y) * (γ.2 y)⁻¹) = 0 := by
  have h1 : (Matrix.of fun x y => (γ.1 x)⁻¹ * (X x y * γ.1 y + diagonal δ.1 x y))
      = diagonal (fun x => (γ.1 x)⁻¹) * (X * diagonal γ.1 + diagonal δ.1) := by
    ext x y
    rw [diagonal_mul, Matrix.add_apply, mul_diagonal]
    rfl
  have h2 : (Matrix.of fun x y => (γ.2 x * X' y x + diagonal δ.2 x y) * (γ.2 y)⁻¹)
      = (diagonal γ.2 * X'ᵀ + diagonal δ.2) * diagonal (fun x => (γ.2 x)⁻¹) := by
    ext x y
    rw [mul_diagonal, Matrix.add_apply, diagonal_mul]
    rfl
  have h3 : diagonal (fun x => (γ.1 x)⁻¹) * diagonal γ.1 = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun x => inv_mul_cancel₀ (hγQ x))
  have h4 : diagonal γ.2 * diagonal (fun x => (γ.2 x)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun x => mul_inv_cancel₀ (hγK x))
  rw [h1, h2]
  generalize diagonal (fun x => (γ.1 x)⁻¹) = U at h3 ⊢
  generalize diagonal (fun x => (γ.2 x)⁻¹) = U' at h4 ⊢
  -- multiply equation (7) by the inverse gains from both sides
  have h5 : U * (X * diagonal γ.1 + diagonal δ.1) * R * (diagonal γ.2 * U')
      + (U * diagonal γ.1) * R * ((diagonal γ.2 * X'ᵀ + diagonal δ.2) * U')
      = U * (X * gainMat R γ + gainMat R γ * X'ᵀ + gainDir R γ δ) * U' := by
    simp only [gainMat, gainDir]
    noncomm_ring
  rw [h3, h4, hX] at h5
  simpa using h5

/-- The matrix between a query and a key is invertible, if `R` is and no gain is zero. -/
private theorem isUnit_gainMat {γ : (h → ℝ) × (h → ℝ)} (hγQ : ∀ x, γ.1 x ≠ 0)
    (hγK : ∀ x, γ.2 x ≠ 0) {R : Matrix h h ℝ} (hR : IsUnit R) : IsUnit (gainMat R γ) := by
  have h1 : ∀ δ : h → ℝ, (∀ x, δ x ≠ 0) → IsUnit (diagonal δ) := fun δ hδ =>
    isUnit_diagonal.2 (Pi.isUnit_iff.2 fun x => (hδ x).isUnit)
  exact ((h1 _ hγQ).mul hR).mul (h1 _ hγK)

/-- **The rotations separate `Y` and `Y'`:** if `Y R + R Y' = 0` for a set of rotations that
separates the planes, then `Y'` acts on every plane as a multiple of a rotation, and `Y = -Y'`. -/
private theorem planewise_of_conj {Θ : Set (p → ℝ)} (hΘ : SeparatesPlanes Θ) (hne : Θ.Nonempty)
    {Y Y' : Matrix (p × Fin 2) (p × Fin 2) ℝ}
    (h : ∀ θ ∈ Θ, Y * rotPlanes θ + rotPlanes θ * Y' = 0) :
    ∃ α β : p → ℝ, Y' = planewise α β ∧ Y = -planewise α β := by
  -- `Y = -R(θ) Y' R(-θ)` for all members of the set
  have h1 : ∀ θ ∈ Θ, Y = -(rotPlanes θ * Y' * rotPlanes (-θ)) := fun θ hθ => by
    have h2 : Y * (rotPlanes θ * rotPlanes (-θ)) + rotPlanes θ * Y' * rotPlanes (-θ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.add_mul, h θ hθ, Matrix.zero_mul]
    rw [rotPlanes_mul, add_neg_cancel, rotPlanes_zero, Matrix.mul_one] at h2
    exact eq_neg_of_add_eq_zero_left h2
  -- so `Y'` commutes with all products
  obtain ⟨α, β, hY'⟩ := hΘ Y' fun θ hθ θ' hθ' => by
    have h2 : rotPlanes θ * Y' * rotPlanes (-θ) = rotPlanes θ' * Y' * rotPlanes (-θ') :=
      neg_injective ((h1 θ hθ).symm.trans (h1 θ' hθ'))
    have h3 : (rotPlanes (-θ') * rotPlanes θ) * Y' * (rotPlanes (-θ) * rotPlanes θ)
        = (rotPlanes (-θ') * rotPlanes θ') * Y' * (rotPlanes (-θ') * rotPlanes θ) := by
      have h4 := congrArg (fun M => rotPlanes (-θ') * M * rotPlanes θ) h2
      simpa only [Matrix.mul_assoc] using h4
    simp only [rotPlanes_mul, neg_add_cancel, rotPlanes_zero, Matrix.mul_one, Matrix.one_mul,
      neg_add_eq_sub] at h3
    exact h3.symm
  refine ⟨α, β, hY', ?_⟩
  obtain ⟨θ, hθ⟩ := hne
  rw [h1 θ hθ, hY', rotPlanes_eq θ, planewise_comm, ← rotPlanes_eq, Matrix.mul_assoc, rotPlanes_mul,
    add_neg_cancel, rotPlanes_zero, Matrix.mul_one]

/-- A set that separates the planes is not empty, if there is a plane. -/
private theorem SeparatesPlanes.nonempty {Θ : Set (p → ℝ)} (hΘ : SeparatesPlanes Θ) (j : p) :
    Θ.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  -- a matrix with one entry `1` would be a multiple of a rotation in the plane `j`
  obtain ⟨α, β, h⟩ := hΘ (Matrix.single (j, 0) (j, 0) 1) fun θ hθ => absurd hθ (Set.notMem_empty θ)
  have h0 := congrFun (congrFun h (j, 0)) (j, 0)
  have h1 := congrFun (congrFun h (j, 1)) (j, 1)
  rw [(planewise_entries α β j j).1] at h0
  rw [(planewise_entries α β j j).2.2.2] at h1
  simp at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

/-- The scaling of the planes by `α` and `-α` in the two gains does not change the pairing. -/
private theorem gainDir_eq_zero {γ δ : (p × Fin 2 → ℝ) × (p × Fin 2 → ℝ)} {α : p → ℝ}
    (hα : ∀ j i, δ.2 (j, i) = α j * γ.2 (j, i) ∧ δ.1 (j, i) = -(α j * γ.1 (j, i))) (θ : p → ℝ) :
    gainDir (rotPlanes θ) γ δ = 0 := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  simp only [gainDir, Matrix.add_apply, mul_diagonal, diagonal_mul, (hα j i).2, (hα j' i').1,
    Matrix.zero_apply]
  by_cases hj : j = j'
  · subst hj
    ring
  · simp [rotPlanes, hj]

omit [DecidableEq h] in
/-- The number under the square root for a multiple of a row. -/
private theorem nrm_smul (ε y : ℝ) (v : h → ℝ) :
    nrm ε (y • v) = y ^ 2 * ((v ⬝ᵥ v) / (Fintype.card h : ℝ)) + ε := by
  rw [nrm, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The keys outside of a hyperplane:** if `Ẇ_Q = 0`, `b Ẇ_K = 0` on the hyperplane `ℬ`, the
gains move by scalings of the planes, and one rotation has flat scores at the multiples of a row
outside of `ℬ`, then `Ẇ_K = 0`. -/
private theorem keys_eq_zero_of_hyperplane {ε : ℝ} (hε : 0 < ε) {S : Set (Submodule ℝ (d → ℝ))}
    (hS : sSup S = ⊤) (ℬ : Submodule ℝ (d → ℝ)) (w η : ScoreWts d (p × Fin 2)) {u : d → ℝ}
    (hu : u ≠ 0) (hℬ : ∀ b, b ∈ ℬ ↔ b ⬝ᵥ u = 0) (θ : p → ℝ)
    (hflat : ∀ V ∈ S, ∀ a ∈ V, ∃ b ∉ ℬ, ∀ y : ℝ,
      fderiv ℝ (fun w => qkScore ε (rotPlanes θ) w a (y • b)) w η = 0)
    (hG : IsUnit (gainMat (rotPlanes θ) w.2)) (hQ : ∀ q, ∃ a : d → ℝ, a ᵥ* w.1.1 = q)
    (hηQ : ∀ a, a ᵥ* η.1.1 = 0) (hηK : ∀ b ∈ ℬ, b ᵥ* η.1.2 = 0) {α : p → ℝ}
    (hα : ∀ j i, η.2.2 (j, i) = α j * w.2.2 (j, i) ∧ η.2.1 (j, i) = -(α j * w.2.1 (j, i))) :
    ∀ b, b ᵥ* η.1.2 = 0 := by
  have huu : u ⬝ᵥ u ≠ 0 := fun h => hu (dotProduct_self_eq_zero.1 h)
  -- `b Ẇ_K` is a multiple of the row `u Ẇ_K`
  have h1 : ∀ b, b ᵥ* η.1.2 = ((b ⬝ᵥ u) / (u ⬝ᵥ u)) • (u ᵥ* η.1.2) := fun b => by
    have h2 := hηK (b - ((b ⬝ᵥ u) / (u ⬝ᵥ u)) • u) ((hℬ _).2 (by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ huu, sub_self]))
    rwa [sub_vecMul, smul_vecMul, sub_eq_zero] at h2
  -- the pairing of all queries with that row vanishes
  have h2 : ∀ V ∈ S, ∀ a ∈ V,
      a ⬝ᵥ (w.1.1 *ᵥ (gainMat (rotPlanes θ) w.2 *ᵥ (u ᵥ* η.1.2))) = 0 := by
    intro V hV a ha
    obtain ⟨b, hb, hy⟩ := hflat V hV a ha
    have hc : (b ⬝ᵥ u) / (u ⬝ᵥ u) ≠ 0 := div_ne_zero (fun h => hb ((hℬ b).2 h)) huu
    -- the first equation at the rows `a` and `y b`
    have key : ∀ y : ℝ, _ := fun y =>
      (fderiv_qkScore_eq_zero_iff hε (rotPlanes θ) w η a (y • b)).1 (hy y)
    simp only [pairDir, gainDir_eq_zero hα, hηQ, zero_mulVec, dotProduct_zero, zero_dotProduct,
      zero_add, zero_div, zero_mul, smul_vecMul, nrm_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at key
    have hN := (nrm_pos hε (a ᵥ* w.1.1)).ne'
    rw [dotProduct_mulVec a]
    have h3 : (a ᵥ* w.1.1) ⬝ᵥ (gainMat (rotPlanes θ) w.2 *ᵥ (b ᵥ* η.1.2)) = 0 := by
      have e1 := key 1
      have e2 := key 2
      have h4 : (3 * ε * nrm ε (a ᵥ* w.1.1))
          * ((a ᵥ* w.1.1) ⬝ᵥ (gainMat (rotPlanes θ) w.2 *ᵥ (b ᵥ* η.1.2))) = 0 := by
        linear_combination 4 * e1 - (1 / 2) * e2
      exact (mul_eq_zero.1 h4).resolve_left (by positivity)
    rw [h1 b, mulVec_smul, dotProduct_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left hc
  -- so the row is zero
  have h3 : gainMat (rotPlanes θ) w.2 *ᵥ (u ᵥ* η.1.2) = 0 := by
    refine dotProduct_eq_zero _ fun q => ?_
    obtain ⟨a, rfl⟩ := hQ q
    rw [dotProduct_comm, ← dotProduct_mulVec]
    exact dot_eq_zero_of_sSup hS _ h2 a
  have h4 : u ᵥ* η.1.2 = 0 := mulVec_injective_iff_isUnit.2 hG (by rw [h3, mulVec_zero])
  intro b
  rw [h1 b, h4, smul_zero]

/-- A matrix that maps all rows to zero is zero. -/
private theorem eq_zero_of_vecMul {n : Type*} {M : Matrix d n ℝ} (hM : ∀ a, a ᵥ* M = 0) :
    M = 0 := by
  classical
  ext i x
  have h1 := congrFun (hM (Pi.single i 1)) x
  rwa [single_one_vecMul] at h1

/-! ### The two theorems -/

/-- **Lemma 8 (Scores).** "Let `𝒜` be a union of linear subspaces of `ℝ^{1×d}` that spans it, and
let `ℬ` be `ℝ^{1×d}` or a hyperplane in it. Along a direction `(Ẇ_Q, Ẇ_K, γ̇_Q, γ̇_K)` let
`σ̇_𝓡(a, b) = 0` for all `a ∈ 𝒜`, `b ∈ ℬ` and all `𝓡` in a set that separates the planes. If `ℬ` is
a hyperplane, let there also be one `𝓡`, a rotation of the planes, such that every `a ∈ 𝒜` has a row
`b ∉ ℬ` with `σ̇_𝓡(a, y b) = 0` for all numbers `y`. Let `W_Q` and the restriction of `W_K` to `ℬ`
have rank `d_h`, let the gains have no zero entries, and let the two entries of `γ_K` in every plane
have different squares. Let `0` be the only diagonal matrix `Ξ` with `q Ξ q^⊤ = 0` for all
`q ∈ 𝒜 W_Q`. Then `Ẇ_Q = 0`, `Ẇ_K = 0`, and there is one number `α` for every plane such that
`γ̇_K = α γ_K` and `γ̇_Q = -α γ_Q` on its two coordinates." The set `S` holds the subspaces of `𝒜`,
and `u` is a column that vanishes on the hyperplane `ℬ`. -/
theorem scores {ε : ℝ} (hε : 0 < ε) {S : Set (Submodule ℝ (d → ℝ))} (hS : sSup S = ⊤)
    (ℬ : Submodule ℝ (d → ℝ)) {Θ : Set (p → ℝ)} (hΘ : SeparatesPlanes Θ)
    (w η : ScoreWts d (p × Fin 2))
    (hflat : ∀ V ∈ S, ∀ a ∈ V, ∀ b ∈ ℬ, ∀ θ ∈ Θ,
      fderiv ℝ (fun w => qkScore ε (rotPlanes θ) w a b) w η = 0)
    (hℬ : ℬ = ⊤ ∨ (∃ u : d → ℝ, u ≠ 0 ∧ ∀ b, b ∈ ℬ ↔ b ⬝ᵥ u = 0) ∧
      ∃ θ : p → ℝ, ∀ V ∈ S, ∀ a ∈ V, ∃ b ∉ ℬ, ∀ y : ℝ,
        fderiv ℝ (fun w => qkScore ε (rotPlanes θ) w a (y • b)) w η = 0)
    (hQ : w.1.1.rank = Fintype.card (p × Fin 2)) (hK : ∀ k, ∃ b ∈ ℬ, b ᵥ* w.1.2 = k)
    (hγQ : ∀ x, w.2.1 x ≠ 0) (hγK : ∀ x, w.2.2 x ≠ 0)
    (hplane : ∀ j, w.2.2 (j, 0) ^ 2 ≠ w.2.2 (j, 1) ^ 2)
    (hdiag : ∀ ξ : p × Fin 2 → ℝ,
      (∀ V ∈ S, ∀ a ∈ V, ∑ x, ξ x * (a ᵥ* w.1.1) x ^ 2 = 0) → ξ = 0) :
    η.1.1 = 0 ∧ η.1.2 = 0 ∧ ∃ α : p → ℝ, ∀ j i,
      η.2.2 (j, i) = α j * w.2.2 (j, i) ∧ η.2.1 (j, i) = -(α j * w.2.1 (j, i)) := by
  rcases isEmpty_or_nonempty p with hp | ⟨⟨j₀⟩⟩
  · -- without planes there is nothing to prove
    exact ⟨by ext i x; exact isEmptyElim x.1, by ext i x; exact isEmptyElim x.1, 0,
      fun j => isEmptyElim j⟩
  have hne := hΘ.nonempty j₀
  have hQs : ∀ q, ∃ a : d → ℝ, a ᵥ* w.1.1 = q := vecMul_surjective_iff_rank_eq_card.2 hQ
  have hG : ∀ θ : p → ℝ, IsUnit (gainMat (rotPlanes θ) w.2) := fun θ =>
    isUnit_gainMat hγQ hγK (isUnit_rotPlanes θ)
  -- equation (7), `q·q̇ = 0` and `k·k̇ = 0`
  have hlin := fun θ (hθ : θ ∈ Θ) => linear_of_flat hε hS ℬ (rotPlanes θ) w η (hG θ)
    (fun V hV a ha b hb => hflat V hV a ha b hb θ hθ) hQs hK
  obtain ⟨-, hqq, hkk⟩ := hlin _ hne.some_mem
  -- `Ẇ_Q = W_Q X` and `Ẇ_K = W_K X'` on `ℬ`
  obtain ⟨X, X', hX, hX', hXX⟩ := exists_factors ℬ (rotPlanes '' Θ) w η (hne.image _)
    (by rintro _ ⟨θ, -, rfl⟩; exact hG θ) (by rintro _ ⟨θ, hθ, rfl⟩; exact (hlin θ hθ).1) hQs hK
  -- `Y R + R Y' = 0`, and the rotations separate the planes
  obtain ⟨α, β, hY', hY⟩ := planewise_of_conj hΘ hne fun θ hθ =>
    conj_eq hγQ hγK (hXX _ ⟨θ, hθ, rfl⟩)
  have eY' := fun x y => congrFun (congrFun hY' x) y
  have eY := fun x y => congrFun (congrFun hY x) y
  simp only [Matrix.of_apply, Matrix.neg_apply] at eY' eY
  -- `X'` is antisymmetric
  have hanti : ∀ x y, X' x y = -X' y x := antisymm_of_dot fun k => by
    obtain ⟨b, hb, rfl⟩ := hK k
    rw [← hX' b hb]
    exact hkk b hb
  -- in one plane the squares of the two gains differ, so `X'` vanishes there
  have hin : ∀ j, X' (j, 1) (j, 0) = 0 ∧ β j = 0 := by
    intro j
    have e1 := eY' (j, 0) (j, 1)
    have e2 := eY' (j, 1) (j, 0)
    rw [(planewise_entries α β j j).2.1] at e1
    rw [(planewise_entries α β j j).2.2.1, hanti] at e2
    rw [diagonal_apply_ne _ (by simp), add_zero, ← div_eq_mul_inv, div_eq_iff (hγK _)] at e1 e2
    simp only [ite_true] at e1 e2
    have h1 : X' (j, 1) (j, 0) = 0 := by
      have h2 : X' (j, 1) (j, 0) * (w.2.2 (j, 0) ^ 2 - w.2.2 (j, 1) ^ 2) = 0 := by
        linear_combination w.2.2 (j, 0) * e1 + w.2.2 (j, 1) * e2
      exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (hplane j))
    refine ⟨h1, ?_⟩
    rw [h1, mul_zero] at e1
    have h3 : β j * w.2.2 (j, 1) = 0 := by linear_combination e1
    exact (mul_eq_zero.1 h3).resolve_right (hγK _)
  have hβ : β = 0 := funext fun j => (hin j).2
  subst hβ
  -- the entries of a `planewise` matrix without the part `J`
  have hpl : ∀ x y : p × Fin 2, planewise α 0 x y = if x = y then α x.1 else 0 := by
    rintro ⟨j, i⟩ ⟨j', i'⟩
    by_cases hj : j = j' <;> by_cases hi : i = i' <;> simp [planewise, hj, hi]
  simp only [hpl] at eY' eY
  -- `X' = 0`
  have hX'0 : X' = 0 := by
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · have h1 := hanti x x
      rw [Matrix.zero_apply]
      linarith
    · have h1 := eY' y x
      rw [diagonal_apply_ne _ hxy.symm, add_zero] at h1
      simp only [hxy.symm, ite_false] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (inv_ne_zero (hγK x)))).resolve_left
        (hγK y)
  have hγ' : ∀ x, η.2.2 x = α x.1 * w.2.2 x := fun x => by
    have h1 := eY' x x
    rw [hX'0, Matrix.zero_apply, mul_zero, zero_add, diagonal_apply_eq, ← div_eq_mul_inv,
      div_eq_iff (hγK x)] at h1
    simpa using h1
  -- `X` is diagonal
  have hXd : X = diagonal fun x => -(α x.1) - (w.2.1 x)⁻¹ * η.2.1 x := by
    ext x y
    have h1 := eY x y
    rcases eq_or_ne x y with rfl | hxy
    · rw [diagonal_apply_eq] at h1 ⊢
      simp only [ite_true] at h1
      have h2 := inv_mul_cancel₀ (hγQ x)
      linear_combination h1 - X x x * h2
    · rw [diagonal_apply_ne _ hxy] at h1 ⊢
      simp only [hxy, ite_false, add_zero, neg_zero] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (inv_ne_zero (hγQ x)))).resolve_right
        (hγQ y)
  -- no diagonal matrix but `0` has a form that vanishes on the queries, so `X = 0`
  have hξ := hdiag (fun x => -(α x.1) - (w.2.1 x)⁻¹ * η.2.1 x) fun V hV a ha => by
    have h1 := hqq V hV a ha
    rw [hX, hXd] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [vecMul_diagonal]
    ring
  have hηQ : ∀ a, a ᵥ* η.1.1 = 0 := fun a => by
    rw [hX, hXd, hξ]
    simp
  have hγ : ∀ x, η.2.1 x = -(α x.1 * w.2.1 x) := fun x => by
    have h1 := congrFun hξ x
    have h2 := mul_inv_cancel₀ (hγQ x)
    simp only [Pi.zero_apply] at h1
    linear_combination -(w.2.1 x) * h1 - η.2.1 x * h2
  have hα : ∀ j i, η.2.2 (j, i) = α j * w.2.2 (j, i) ∧ η.2.1 (j, i) = -(α j * w.2.1 (j, i)) :=
    fun j i => ⟨hγ' (j, i), hγ (j, i)⟩
  have hηK : ∀ b ∈ ℬ, b ᵥ* η.1.2 = 0 := fun b hb => by rw [hX' b hb, hX'0, vecMul_zero]
  refine ⟨eq_zero_of_vecMul hηQ, eq_zero_of_vecMul ?_, α, hα⟩
  -- the keys outside of `ℬ`
  rcases hℬ with rfl | ⟨⟨u, hu, hu'⟩, θ, hθ⟩
  · exact fun b => hηK b Submodule.mem_top
  · exact keys_eq_zero_of_hyperplane hε hS ℬ w η hu hu' θ hθ (hG θ) hQs hηQ hηK hα

/-- **All rows and any invertible kernel `R`:** if the scores with the kernels `R` and `R²` do not
move, as for a token and the two tokens before it, then `W_Q` and `W_K` do not move, and the gains
move along `-α` and `α` for a row `α` that commutes with `R` as a diagonal matrix. The squares of
`γ_{Q,c} γ_{K,c}` are pairwise different. -/
theorem scores_kernel {ε : ℝ} (hε : 0 < ε) {R : Matrix h h ℝ} (hR : IsUnit R.det)
    (w η : ScoreWts d h) (h₁ : ∀ a b, fderiv ℝ (fun w => qkScore ε R w a b) w η = 0)
    (h₂ : ∀ a b, fderiv ℝ (fun w => qkScore ε (R * R) w a b) w η = 0)
    (hQ : w.1.1.rank = Fintype.card h) (hK : w.1.2.rank = Fintype.card h)
    (hγQ : ∀ x, w.2.1 x ≠ 0) (hγK : ∀ x, w.2.2 x ≠ 0)
    (hsq : ∀ x y, x ≠ y → (w.2.1 x * w.2.2 x) ^ 2 ≠ (w.2.1 y * w.2.2 y) ^ 2) :
    η.1.1 = 0 ∧ η.1.2 = 0 ∧ ∃ α : h → ℝ, diagonal α * R = R * diagonal α ∧ ∀ x,
      η.2.2 x = α x * w.2.2 x ∧ η.2.1 x = -(α x * w.2.1 x) := by
  have hQs : ∀ q, ∃ a : d → ℝ, a ᵥ* w.1.1 = q := vecMul_surjective_iff_rank_eq_card.2 hQ
  have hKs : ∀ k, ∃ b ∈ (⊤ : Submodule ℝ (d → ℝ)), b ᵥ* w.1.2 = k := fun k => by
    obtain ⟨b, hb⟩ := vecMul_surjective_iff_rank_eq_card.2 hK k
    exact ⟨b, Submodule.mem_top, hb⟩
  have hU : IsUnit R := (isUnit_iff_isUnit_det R).2 hR
  have hG₁ : IsUnit (gainMat R w.2) := isUnit_gainMat hγQ hγK hU
  have hG₂ : IsUnit (gainMat (R * R) w.2) := isUnit_gainMat hγQ hγK (hU.mul hU)
  -- equation (7) for both kernels, `q·q̇ = 0` and `k·k̇ = 0`
  obtain ⟨hlin₁, hqq, hkk⟩ := linear_of_flat hε (S := {⊤}) sSup_singleton ⊤ R w η hG₁
    (fun V _ a _ b _ => h₁ a b) hQs hKs
  obtain ⟨hlin₂, -, -⟩ := linear_of_flat hε (S := {⊤}) sSup_singleton ⊤ (R * R) w η hG₂
    (fun V _ a _ b _ => h₂ a b) hQs hKs
  -- `Ẇ_Q = W_Q X` and `Ẇ_K = W_K X'`
  obtain ⟨X, X', hX, hX', hXX⟩ := exists_factors ⊤ {R, R * R} w η (Set.insert_nonempty _ _)
    (by rintro _ (rfl | rfl) <;> assumption) (by rintro _ (rfl | rfl) <;> assumption) hQs hKs
  have h3 := conj_eq hγQ hγK (hXX R (Or.inl rfl))
  have h4 := conj_eq hγQ hγK (hXX (R * R) (Or.inr rfl))
  -- `Y R + R Y' = 0` and `Y R² + R² Y' = 0` give that `Y'` commutes with `R`, and `Y = -Y'`
  have key : ∀ Y Y' : Matrix h h ℝ, Y * R + R * Y' = 0 → Y * (R * R) + R * R * Y' = 0 →
      Y' * R = R * Y' ∧ Y + Y' = 0 := by
    intro Y Y' e1 e2
    have e3 : R * (R * Y' - Y' * R) = 0 := by
      have e4 : R * (R * Y' - Y' * R) = Y * (R * R) + R * R * Y' - (Y * R + R * Y') * R := by
        noncomm_ring
      rw [e4, e1, e2, Matrix.zero_mul, sub_zero]
    have e5 : R * Y' - Y' * R = 0 := by
      have e6 := congrArg (R⁻¹ * ·) e3
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul,
        Matrix.mul_zero] using e6
    have e7 : R * Y' = Y' * R := sub_eq_zero.1 e5
    refine ⟨e7.symm, ?_⟩
    rw [e7, ← Matrix.add_mul] at e1
    have e8 := congrArg (· * R⁻¹) e1
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one,
      Matrix.zero_mul] using e8
  obtain ⟨hcomm, hYY⟩ := key _ _ h3 h4
  have e4 := fun x y => congrFun (congrFun hYY x) y
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply] at e4
  -- `X` and `X'` are antisymmetric
  have hanti : ∀ x y, X x y = -X y x := antisymm_of_dot fun q => by
    obtain ⟨a, rfl⟩ := hQs q
    rw [← hX a]
    exact hqq ⊤ rfl a Submodule.mem_top
  have hanti' : ∀ x y, X' x y = -X' y x := antisymm_of_dot fun k => by
    obtain ⟨b, hb, rfl⟩ := hKs k
    rw [← hX' b hb]
    exact hkk b hb
  have hdiag : ∀ x, X x x = 0 ∧ X' x x = 0 := fun x =>
    ⟨by linarith [hanti x x], by linarith [hanti' x x]⟩
  -- the entries at `(x, y)` and `(y, x)` give two values of `X' / X`
  have hoff : ∀ x y, x ≠ y → X x y = 0 ∧ X' y x = 0 := by
    intro x y hxy
    have e1 := e4 x y
    have e2 := e4 y x
    rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ hxy, add_zero, add_zero] at e1
    rw [diagonal_apply_ne _ hxy.symm, diagonal_apply_ne _ hxy.symm, add_zero, add_zero,
      hanti y x, hanti' x y] at e2
    have hx := hγQ x
    have hy := hγQ y
    have hx' := hγK x
    have hy' := hγK y
    have f1 : X x y * (w.2.1 y * w.2.2 y) + w.2.1 x * w.2.2 x * X' y x = 0 := by
      field_simp at e1
      linear_combination e1
    have f2 : X x y * (w.2.1 x * w.2.2 x) + w.2.1 y * w.2.2 y * X' y x = 0 := by
      field_simp at e2
      linear_combination -e2
    have h1 : X x y = 0 := by
      have h2 : X x y * ((w.2.1 x * w.2.2 x) ^ 2 - (w.2.1 y * w.2.2 y) ^ 2) = 0 := by
        linear_combination w.2.1 x * w.2.2 x * f2 - w.2.1 y * w.2.2 y * f1
      exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (hsq x y hxy))
    rw [h1, zero_mul, zero_add] at f1
    exact ⟨h1, (mul_eq_zero.1 f1).resolve_left (mul_ne_zero hx hx')⟩
  have hX0 : X = 0 := by
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · exact (hdiag x).1
    · exact (hoff x y hxy).1
  have hX'0 : X' = 0 := by
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · exact (hdiag x).2
    · exact (hoff y x hxy.symm).2
  refine ⟨eq_zero_of_vecMul fun a => by rw [hX, hX0, vecMul_zero],
    eq_zero_of_vecMul fun b => by rw [hX' b Submodule.mem_top, hX'0, vecMul_zero],
    fun x => η.2.2 x * (w.2.2 x)⁻¹, ?_, fun x => ⟨?_, ?_⟩⟩
  · -- `Y'` is this diagonal matrix
    have e5 : (Matrix.of fun x y => (w.2.2 x * X' y x + diagonal η.2.2 x y) * (w.2.2 y)⁻¹)
        = diagonal fun x => η.2.2 x * (w.2.2 x)⁻¹ := by
      ext x y
      rcases eq_or_ne x y with rfl | hxy
      · simp [hX'0]
      · simp [hX'0, hxy]
    rw [e5] at hcomm
    exact hcomm
  · rw [inv_mul_cancel_right₀ (hγK x)]
  · -- the diagonal entries
    have e1 := e4 x x
    rw [hX0, hX'0, diagonal_apply_eq, diagonal_apply_eq] at e1
    simp only [Matrix.zero_apply, zero_mul, mul_zero, zero_add] at e1
    have h2 := mul_inv_cancel₀ (hγQ x)
    linear_combination w.2.1 x * e1 - η.2.1 x * h2

/-- **Without rotary embeddings:** "`𝓡 = I`, the same argument with `𝒜 = ℬ = ℝ^{1×d}` shows that
`X` and `X'` are antisymmetric, and `Y = -Y'` gives `X = X' = 0` if the squares of `γ_{Q,c} γ_{K,c}`
are pairwise different. One number `α` per coordinate is left." -/
theorem scores_plain {ε : ℝ} (hε : 0 < ε) (w η : ScoreWts d h)
    (hflat : ∀ a b, fderiv ℝ (fun w => qkScore ε (1 : Matrix h h ℝ) w a b) w η = 0)
    (hQ : w.1.1.rank = Fintype.card h) (hK : w.1.2.rank = Fintype.card h)
    (hγQ : ∀ x, w.2.1 x ≠ 0) (hγK : ∀ x, w.2.2 x ≠ 0)
    (hsq : ∀ x y, x ≠ y → (w.2.1 x * w.2.2 x) ^ 2 ≠ (w.2.1 y * w.2.2 y) ^ 2) :
    η.1.1 = 0 ∧ η.1.2 = 0 ∧ ∃ α : h → ℝ, ∀ x,
      η.2.2 x = α x * w.2.2 x ∧ η.2.1 x = -(α x * w.2.1 x) := by
  obtain ⟨h1, h2, α, -, h3⟩ := scores_kernel hε (R := 1) (by rw [det_one]; exact isUnit_one) w η
    hflat (by rw [Matrix.one_mul]; exact hflat) hQ hK hγQ hγK hsq
  exact ⟨h1, h2, α, h3⟩

end Diffusion
