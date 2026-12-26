import Diffusion.Modulated.Layers

/-!
# Comparing two timesteps

Paper, Appendix B.3, the linear algebra in the proof of Theorem 2. A direction `η` of the weights
and modulations is flat if and only if at every timestep `j` there are antisymmetric matrices
`Ξ^j_0, …, Ξ^j_L`, all equal if the network has skips, and layer symmetries `X^j_ℓ` with equations
(8) to (11). "We show that a flat direction is a sum of" rescalings and layer symmetries.

* `Rigid`, `Rigid₀`: what the proof uses of the read of a layer, for two scales and for one.
* `rigid_of_rank`: "A matrix without layer symmetries": a matrix of rank `d` is rigid.
* `eq_zero_of_gates`: equation (12), at the gates of two timesteps.
* `GoodAt`: the generic conditions on the parameters.
* `symDir`: the rescalings of the scales and gates, and the layer symmetries.
* `eq_zero_residual`, `eq_zero_skipless`: at two or more timesteps the matrices `Ξ^j_ℓ` vanish.
* `exists_symDir_of_zero`: a flat direction without changes of basis is a sum of rescalings and
  layer symmetries.
-/

namespace Diffusion

open Matrix Skips
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-! ### Rigid reads -/

/-- **The read `W` of a layer is rigid at the scales `s₁`, `s₂` of two timesteps:** equation (9) at
the two timesteps, with the same `Ξ`, has only the solution in which `Ξ` vanishes, the scales move
by the same rescaling and the layer symmetries are the same. Here `μ` is the difference of the
entrywise quotients `ṡ_1/s_1 - ṡ_2/s_2` and `X` the difference of the layer symmetries. Without the
factors `s₁ s₂` the equation is
`diag(s₁)⁻¹ Ξ diag(s₁) W - diag(s₂)⁻¹ Ξ diag(s₂) W + diag(μ) W = W X`. -/
def Rigid {r w : Type*} [Fintype r] (alg : Submodule ℝ (Matrix r r ℝ × Matrix w w ℝ))
    (W : Matrix d r ℝ) (s₁ s₂ : d → ℝ) : Prop :=
  ∀ Ξ : Matrix d d ℝ, Ξᵀ = -Ξ → ∀ μ : d → ℝ, ∀ X ∈ alg,
    (∀ a k, s₂ a * (Ξ * (diagonal s₁ * W)) a k - s₁ a * (Ξ * (diagonal s₂ * W)) a k
      + s₁ a * s₂ a * (μ a * W a k - (W * X.1) a k) = 0) → Ξ = 0 ∧ μ = 0 ∧ X = 0

/-- **The read `W` of a layer is rigid:** no rescaling of its rows is a layer symmetry, and the
layer symmetries move it independently. -/
def Rigid₀ {r w : Type*} [Fintype r] (alg : Submodule ℝ (Matrix r r ℝ × Matrix w w ℝ))
    (W : Matrix d r ℝ) : Prop :=
  ∀ μ : d → ℝ, ∀ X ∈ alg, (∀ a k, μ a * W a k = (W * X.1) a k) → μ = 0 ∧ X = 0

/-- Rigidity at two timesteps contains the one without a change of basis. -/
theorem Rigid.rigid₀ {r w : Type*} [Fintype r]
    {alg : Submodule ℝ (Matrix r r ℝ × Matrix w w ℝ)} {W : Matrix d r ℝ} {s₁ s₂ : d → ℝ}
    (h : Rigid alg W s₁ s₂) : Rigid₀ alg W := by
  intro μ X hX he
  refine (h 0 (by simp) μ X hX fun a k => ?_).2
  rw [he a k]
  simp

/-- **"A matrix without layer symmetries":** for a matrix `W` of rank `d` and two scales with
`s_{1,a} s_{2,b} ≠ s_{2,a} s_{1,b}` for `a ≠ b`, equation (11) at the two timesteps has only the
trivial solution. -/
theorem rigid_of_rank {r : Type*} [Fintype r] {W : Matrix d r ℝ} (hW : W.rank = Fintype.card d)
    {s₁ s₂ : d → ℝ} (h₁ : ∀ a, s₁ a ≠ 0) (h₂ : ∀ a, s₂ a ≠ 0)
    (hs : ∀ a b, a ≠ b → s₁ a * s₂ b ≠ s₂ a * s₁ b) {Ξ : Matrix d d ℝ} (hΞ : Ξᵀ = -Ξ) {μ : d → ℝ}
    (h : ∀ a k, s₂ a * (Ξ * (diagonal s₁ * W)) a k - s₁ a * (Ξ * (diagonal s₂ * W)) a k
      + s₁ a * s₂ a * (μ a * W a k) = 0) : Ξ = 0 ∧ μ = 0 := by
  -- multiply by a right inverse of `W`
  obtain ⟨V, hV⟩ : ∃ V : Matrix r d ℝ, W * V = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hW)
  have hM : diagonal s₂ * (Ξ * (diagonal s₁ * W)) - diagonal s₁ * (Ξ * (diagonal s₂ * W))
      + diagonal (fun a => s₁ a * s₂ a * μ a) * W = 0 := by
    ext a k
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
      Matrix.diagonal_mul, Matrix.zero_apply, ← h a k]
    ring
  have hN : diagonal s₂ * (Ξ * diagonal s₁) - diagonal s₁ * (Ξ * diagonal s₂)
      + diagonal (fun a => s₁ a * s₂ a * μ a) = 0 := by
    have h1 := congrArg (· * V) hM
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hV, Matrix.mul_one,
      Matrix.zero_mul] at h1
    exact h1
  have e : ∀ a b, (s₂ a * s₁ b - s₁ a * s₂ b) * Ξ a b
      + (if a = b then s₁ a * s₂ a * μ a else 0) = 0 := by
    intro a b
    have h1 := congrFun (congrFun hN a) b
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply] at h1
    linear_combination h1
  constructor
  · ext a b
    by_cases hab : a = b
    · -- the diagonal of an antisymmetric matrix vanishes
      subst hab
      have h1 := congrFun (congrFun hΞ a) a
      rw [Matrix.transpose_apply, Matrix.neg_apply] at h1
      rw [Matrix.zero_apply]
      linarith
    · have h1 := e a b
      rw [ite_eq_right hab, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (hs a b hab).symm)
  · funext a
    have h1 := e a a
    rw [ite_eq_left rfl, mul_comm (s₂ a), sub_self, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (h₁ a) (h₂ a))

/-- **Equation (12), at the gates of two timesteps:** if `Ξ^j = diag(g^j)⁻¹ Z diag(g^j) +
diag(ġ^j/g^j)` is antisymmetric for `j = 1, 2` with one matrix `Z`, both `Ξ^j` vanish for generic
gates. -/
theorem eq_zero_of_gates {Z Ξ₁ Ξ₂ : Matrix d d ℝ} {g₁ g₂ e₁ e₂ : d → ℝ} (h₁ : ∀ a, g₁ a ≠ 0)
    (hg : ∀ a b, a ≠ b → g₁ a ^ 2 * g₂ b ^ 2 ≠ g₂ a ^ 2 * g₁ b ^ 2)
    (hΞ₁ : Ξ₁ᵀ = -Ξ₁) (hΞ₂ : Ξ₂ᵀ = -Ξ₂)
    (eq₁ : Z * diagonal g₁ + diagonal e₁ = diagonal g₁ * Ξ₁)
    (eq₂ : Z * diagonal g₂ + diagonal e₂ = diagonal g₂ * Ξ₂) : Ξ₁ = 0 := by
  -- the entries off the diagonal
  have o : ∀ (Ξ : Matrix d d ℝ) (g e : d → ℝ), Ξᵀ = -Ξ →
      Z * diagonal g + diagonal e = diagonal g * Ξ → ∀ a b, a ≠ b →
      Z a b * g b = g a * Ξ a b ∧ Z a b * g b ^ 2 + Z b a * g a ^ 2 = 0 := by
    intro Ξ g e hΞ he a b hab
    have h1 := congrFun (congrFun he a) b
    have h2 := congrFun (congrFun he b) a
    have h3 := congrFun (congrFun hΞ a) b
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1 h2
    rw [Matrix.diagonal_apply_ne _ hab, add_zero] at h1
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hab), add_zero] at h2
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h3
    refine ⟨h1, ?_⟩
    calc Z a b * g b ^ 2 + Z b a * g a ^ 2 = Z a b * g b * g b + Z b a * g a * g a := by ring
      _ = g a * Ξ a b * g b + g b * Ξ b a * g a := by rw [h1, h2]
      _ = 0 := by rw [h3]; ring
  ext a b
  rw [Matrix.zero_apply]
  by_cases hab : a = b
  · subst hab
    have h1 := congrFun (congrFun hΞ₁ a) a
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h1
    linarith
  · obtain ⟨h1, h2⟩ := o Ξ₁ g₁ e₁ hΞ₁ eq₁ a b hab
    obtain ⟨-, h3⟩ := o Ξ₂ g₂ e₂ hΞ₂ eq₂ a b hab
    -- the determinant of the two equations for `Z_ab`, `Z_ba` is not zero
    have h4 : Z a b * (g₁ a ^ 2 * g₂ b ^ 2 - g₂ a ^ 2 * g₁ b ^ 2) = 0 := by
      calc Z a b * (g₁ a ^ 2 * g₂ b ^ 2 - g₂ a ^ 2 * g₁ b ^ 2)
          = g₁ a ^ 2 * (Z a b * g₂ b ^ 2 + Z b a * g₂ a ^ 2)
            - g₂ a ^ 2 * (Z a b * g₁ b ^ 2 + Z b a * g₁ a ^ 2) := by ring
        _ = 0 := by rw [h2, h3]; ring
    have h5 : Z a b = 0 := (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 (hg a b hab))
    rw [h5, zero_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (h₁ a)

/-! ### The generic conditions -/

/-- **The generic conditions on the parameters** in the proof of Theorem 2. -/
structure GoodAt (c : Sharing L I G) (Y : LayerSyms A) (p : ModParams A I G S dIn dOut) :
    Prop where
  ne_zero : ∀ j, (p.2 j).NeZero
  scale_ne : ∀ i j j', j ≠ j' → ∀ a b, a ≠ b →
    (p.2 j).1 i a * (p.2 j').1 i b ≠ (p.2 j').1 i a * (p.2 j).1 i b
  gate_ne : ∀ i j j', j ≠ j' → ∀ a b, a ≠ b →
    (p.2 j).2 i a ^ 2 * (p.2 j').2 i b ^ 2 ≠ (p.2 j').2 i a ^ 2 * (p.2 j).2 i b ^ 2
  rank_E : p.1.E.rank = Fintype.card d
  rank_write : ∀ ℓ, (p.1.write ℓ).rank = Fintype.card d
  rank_D : p.1.D.rank = Fintype.card d
  rigid : ∀ ℓ i, c.scale ℓ.castSucc = some i → ∀ j j', j ≠ j' →
    Rigid (Y.alg ℓ) (p.1.read ℓ) ((p.2 j).1 i) ((p.2 j').1 i)
  rigid₀ : ∀ ℓ, Rigid₀ (Y.alg ℓ) (p.1.read ℓ)

/-- **The rescalings and the layer symmetries as a direction** at the parameters `p`: the scale `i`
moves along `λ_i ⊙ s_i` at every timestep and the reads behind it along `-diag(λ_i) W_read`, the
gate `i` moves along `κ_i ⊙ g_i` and the writes before it along `-W_write diag(κ_i)`, and the layer
symmetries are those of `inDir`. -/
def symDir (c : Sharing L I G) (Y : LayerSyms A) (p : ModParams A I G S dIn dOut)
    (l : Modulation I G d) (X : ∀ ℓ, Y.alg ℓ) : ModParams A I G S dIn dOut :=
  (⟨0, fun ℓ => p.1.read ℓ * (X ℓ).1.1 - diagonal (c.scalesDir l ℓ.castSucc) * p.1.read ℓ,
    fun ℓ => -((X ℓ).1.2 * p.1.write ℓ) - p.1.write ℓ * diagonal (c.gatesDir l ℓ),
    -(diagonal (c.scalesDir l (Fin.last L)) * p.1.D)⟩,
    fun j => (fun i a => l.1 i a * (p.2 j).1 i a, fun i a => l.2 i a * (p.2 j).2 i a))

/-! ### The equations at one timestep -/

section Equations

variable {c : Sharing L I G} {Y : LayerSyms A} {p η : ModParams A I G S dIn dOut} {j : Fin S}
  {Ξ : Fin (L + 1) → Matrix d d ℝ} {X : ∀ ℓ, Y.alg ℓ}

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- Equation (8). -/
private theorem eqE (h : foldDir c j p η
    = cobDir (foldAt c j p) Ξ + inDir (foldAt c j p) fun ℓ => (X ℓ).1) : η.1.E = p.1.E * Ξ 0 := by
  have h1 := congrArg Params.E h
  exact h1.trans (add_zero _)

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- Equation (9), entry by entry. -/
private theorem eqR (h : foldDir c j p η
    = cobDir (foldAt c j p) Ξ + inDir (foldAt c j p) fun ℓ => (X ℓ).1) (ℓ : Fin L) (a : d)
    (k : A.r ℓ) :
    c.scalesDir (η.2 j) ℓ.castSucc a * p.1.read ℓ a k
      + c.scales (p.2 j) ℓ.castSucc a * η.1.read ℓ a k
      = -(Ξ ℓ.castSucc * (diagonal (c.scales (p.2 j) ℓ.castSucc) * p.1.read ℓ)) a k
        + c.scales (p.2 j) ℓ.castSucc a * (p.1.read ℓ * (X ℓ).1.1) a k := by
  have h1 := congrFun (congrFun (congrArg (fun θ : Params A dIn dOut => θ.read ℓ) h) a) k
  have h2 : ((foldDir c j p η).read ℓ) a k = c.scalesDir (η.2 j) ℓ.castSucc a * p.1.read ℓ a k
      + c.scales (p.2 j) ℓ.castSucc a * η.1.read ℓ a k := by
    simp only [foldDir, Matrix.add_apply, Matrix.diagonal_mul]
  rw [← h2]
  refine h1.trans ?_
  show (-(Ξ ℓ.castSucc * (diagonal (c.scales (p.2 j) ℓ.castSucc) * p.1.read ℓ))
    + diagonal (c.scales (p.2 j) ℓ.castSucc) * p.1.read ℓ * (X ℓ).1.1) a k = _
  rw [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_assoc (diagonal _), Matrix.diagonal_mul]

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- Equation (10). -/
private theorem eqW (h : foldDir c j p η
    = cobDir (foldAt c j p) Ξ + inDir (foldAt c j p) fun ℓ => (X ℓ).1) (ℓ : Fin L) :
    η.1.write ℓ * diagonal (c.gates (p.2 j) ℓ) + p.1.write ℓ * diagonal (c.gatesDir (η.2 j) ℓ)
      = p.1.write ℓ * diagonal (c.gates (p.2 j) ℓ) * Ξ ℓ.succ
        + -((X ℓ).1.2 * (p.1.write ℓ * diagonal (c.gates (p.2 j) ℓ))) :=
  congrArg (fun θ : Params A dIn dOut => θ.write ℓ) h

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- Equation (11), entry by entry. -/
private theorem eqD (h : foldDir c j p η
    = cobDir (foldAt c j p) Ξ + inDir (foldAt c j p) fun ℓ => (X ℓ).1) (a : d) (k : dOut) :
    c.scalesDir (η.2 j) (Fin.last L) a * p.1.D a k
      + c.scales (p.2 j) (Fin.last L) a * η.1.D a k
      = -(Ξ (Fin.last L) * (diagonal (c.scales (p.2 j) (Fin.last L)) * p.1.D)) a k := by
  have h1 := congrFun (congrFun (congrArg Params.D h) a) k
  have h2 : ((foldDir c j p η).D) a k = c.scalesDir (η.2 j) (Fin.last L) a * p.1.D a k
      + c.scales (p.2 j) (Fin.last L) a * η.1.D a k := by
    simp only [foldDir, Matrix.add_apply, Matrix.diagonal_mul]
  rw [← h2]
  refine h1.trans ?_
  show (-(Ξ (Fin.last L) * (diagonal (c.scales (p.2 j) (Fin.last L)) * p.1.D))
    + (0 : Matrix d dOut ℝ)) a k = _
  rw [add_zero, Matrix.neg_apply]

end Equations

/-! ### Two timesteps -/

section Two

variable {c : Sharing L I G} {Y : LayerSyms A} {p η : ModParams A I G S dIn dOut}
  {Ξ : Fin S → Fin (L + 1) → Matrix d d ℝ} {X : Fin S → ∀ ℓ, Y.alg ℓ}

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem scales_of_some {ℓ : Fin (L + 1)} {i : I} (h : c.scale ℓ = some i)
    (m : Modulation I G d) : c.scales m ℓ = m.1 i := by
  unfold Sharing.scales; rw [h]; rfl

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem scalesDir_of_some {ℓ : Fin (L + 1)} {i : I} (h : c.scale ℓ = some i)
    (m : Modulation I G d) : c.scalesDir m ℓ = m.1 i := by
  unfold Sharing.scalesDir; rw [h]; rfl

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem gates_of_some {ℓ : Fin L} {i : G} (h : c.gate ℓ = some i)
    (m : Modulation I G d) : c.gates m ℓ = m.2 i := by
  unfold Sharing.gates; rw [h]; rfl

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem gatesDir_of_some {ℓ : Fin L} {i : G} (h : c.gate ℓ = some i)
    (m : Modulation I G d) : c.gatesDir m ℓ = m.2 i := by
  unfold Sharing.gatesDir; rw [h]; rfl

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- **A hidden state with the same `Ξ` at two timesteps, behind which there is a free scale:** `Ξ`
vanishes. -/
theorem eq_zero_of_scale (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1)
    (hanti : ∀ j ℓ, (Ξ j ℓ)ᵀ = -Ξ j ℓ) {ℓ : Fin (L + 1)} {i : I} (hi : c.scale ℓ = some i)
    {j j' : Fin S} (hj : j ≠ j') (hΞ : Ξ j ℓ = Ξ j' ℓ) : Ξ j ℓ = 0 := by
  have n₁ := (hp.ne_zero j).1 i
  have n₂ := (hp.ne_zero j').1 i
  cases ℓ using Fin.lastCases with
  | last =>
    -- the readout: equation (11) at the two timesteps
    refine (rigid_of_rank hp.rank_D n₁ n₂ (hp.scale_ne i j j' hj) (hanti j _)
      (μ := fun a => (η.2 j).1 i a / (p.2 j).1 i a - (η.2 j').1 i a / (p.2 j').1 i a)
      fun a k => ?_).1
    have e₁ := eqD (h j) a k
    have e₂ := eqD (h j') a k
    rw [← hΞ] at e₂
    simp only [scales_of_some hi, scalesDir_of_some hi] at e₁ e₂
    have h1 := n₁ a
    have h2 := n₂ a
    have e₃ : (p.2 j).1 i a * (p.2 j').1 i a * ((η.2 j).1 i a / (p.2 j).1 i a
        - (η.2 j').1 i a / (p.2 j').1 i a) = (η.2 j).1 i a * (p.2 j').1 i a
          - (p.2 j).1 i a * (η.2 j').1 i a := by
      field_simp
    linear_combination (p.2 j').1 i a * e₁ - (p.2 j).1 i a * e₂ + p.1.D a k * e₃
  | cast ℓ =>
    -- a layer: equation (9) at the two timesteps
    refine (hp.rigid ℓ i hi j j' hj (Ξ j ℓ.castSucc) (hanti j _)
      (fun a => (η.2 j).1 i a / (p.2 j).1 i a - (η.2 j').1 i a / (p.2 j').1 i a)
      ((X j ℓ).1 - (X j' ℓ).1) (Submodule.sub_mem _ (X j ℓ).2 (X j' ℓ).2) fun a k => ?_).1
    have e₁ := eqR (h j) ℓ a k
    have e₂ := eqR (h j') ℓ a k
    rw [← hΞ] at e₂
    simp only [scales_of_some hi, scalesDir_of_some hi] at e₁ e₂
    have h1 := n₁ a
    have h2 := n₂ a
    have e₃ : (p.2 j).1 i a * (p.2 j').1 i a * ((η.2 j).1 i a / (p.2 j).1 i a
        - (η.2 j').1 i a / (p.2 j').1 i a) = (η.2 j).1 i a * (p.2 j').1 i a
          - (p.2 j).1 i a * (η.2 j').1 i a := by
      field_simp
    have e₄ : (p.1.read ℓ * ((X j ℓ).1 - (X j' ℓ).1).1) a k
        = (p.1.read ℓ * (X j ℓ).1.1) a k - (p.1.read ℓ * (X j' ℓ).1.1) a k := by
      rw [Prod.fst_sub, Matrix.mul_sub, Matrix.sub_apply]
    rw [e₄]
    linear_combination (p.2 j').1 i a * e₁ - (p.2 j).1 i a * e₂ + p.1.read ℓ a k * e₃

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- **Behind a hidden state without a change of basis** the layer symmetries and the relative motion
of the scale are the same at two timesteps. -/
theorem sym_eq_of_zero (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1)
    {ℓ : Fin L} {j j' : Fin S} (h0 : Ξ j ℓ.castSucc = 0) (h0' : Ξ j' ℓ.castSucc = 0) :
    X j ℓ = X j' ℓ ∧ ∀ a, c.scalesDir (η.2 j) ℓ.castSucc a / c.scales (p.2 j) ℓ.castSucc a
      = c.scalesDir (η.2 j') ℓ.castSucc a / c.scales (p.2 j') ℓ.castSucc a := by
  -- equation (9) divided by the scale
  have e : ∀ i, Ξ i ℓ.castSucc = 0 → ∀ a k,
      c.scalesDir (η.2 i) ℓ.castSucc a / c.scales (p.2 i) ℓ.castSucc a * p.1.read ℓ a k
        + η.1.read ℓ a k = (p.1.read ℓ * (X i ℓ).1.1) a k := by
    intro i hi a k
    have e₁ := eqR (h i) ℓ a k
    rw [hi, Matrix.zero_mul, Matrix.zero_apply, neg_zero, zero_add] at e₁
    have n := c.scales_ne_zero (hp.ne_zero i) ℓ.castSucc a
    field_simp
    linear_combination e₁
  obtain ⟨h1, h2⟩ := hp.rigid₀ ℓ
    (fun a => c.scalesDir (η.2 j) ℓ.castSucc a / c.scales (p.2 j) ℓ.castSucc a
      - c.scalesDir (η.2 j') ℓ.castSucc a / c.scales (p.2 j') ℓ.castSucc a)
    ((X j ℓ).1 - (X j' ℓ).1) (Submodule.sub_mem _ (X j ℓ).2 (X j' ℓ).2) fun a k => by
      rw [Prod.fst_sub, Matrix.mul_sub, Matrix.sub_apply, ← e j h0, ← e j' h0']
      ring
  exact ⟨Subtype.ext (sub_eq_zero.1 h2), fun a => sub_eq_zero.1 (congrFun h1 a)⟩

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- Behind a hidden state with the same `Ξ` at two timesteps, a layer with a fixed scale has the
same symmetries at both. -/
private theorem sym_eq_of_fixed (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1)
    {ℓ : Fin L} (hs : c.scale ℓ.castSucc = none) {j j' : Fin S}
    (hΞ : Ξ j ℓ.castSucc = Ξ j' ℓ.castSucc) : X j ℓ = X j' ℓ := by
  have hu : ∀ m : Modulation I G d, c.scales m ℓ.castSucc = 1 := fun m => by
    unfold Sharing.scales; rw [hs]; rfl
  have hv : ∀ m : Modulation I G d, c.scalesDir m ℓ.castSucc = 0 := fun m => by
    unfold Sharing.scalesDir; rw [hs]; rfl
  have h2 := (hp.rigid₀ ℓ 0 ((X j ℓ).1 - (X j' ℓ).1)
    (Submodule.sub_mem _ (X j ℓ).2 (X j' ℓ).2) fun a k => by
      have e₁ := eqR (h j) ℓ a k
      have e₂ := eqR (h j') ℓ a k
      rw [← hΞ] at e₂
      simp only [hu, hv, Pi.zero_apply, Pi.one_apply, zero_mul, zero_add, one_mul] at e₁ e₂
      rw [Prod.fst_sub, Matrix.mul_sub, Matrix.sub_apply, Pi.zero_apply, zero_mul]
      linear_combination e₁ - e₂).2
  exact Subtype.ext (sub_eq_zero.1 h2)

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- Equation (10) after a left inverse `B` of the write, equation (12). -/
private theorem eqGate {j : Fin S} (h : foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1) {ℓ : Fin L}
    {B : Matrix d (A.w ℓ) ℝ} (hB : B * p.1.write ℓ = 1) :
    B * (η.1.write ℓ + (X j ℓ).1.2 * p.1.write ℓ) * diagonal (c.gates (p.2 j) ℓ)
      + diagonal (c.gatesDir (η.2 j) ℓ) = diagonal (c.gates (p.2 j) ℓ) * Ξ j ℓ.succ := by
  have e := congrArg (B * ·) (eqW h ℓ)
  have e₁ : B * (p.1.write ℓ * diagonal (c.gatesDir (η.2 j) ℓ))
      = diagonal (c.gatesDir (η.2 j) ℓ) := by rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  have e₂ : B * (p.1.write ℓ * diagonal (c.gates (p.2 j) ℓ) * Ξ j ℓ.succ)
      = diagonal (c.gates (p.2 j) ℓ) * Ξ j ℓ.succ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  simp only [Matrix.mul_add, e₁, e₂] at e
  calc _ = B * (η.1.write ℓ * diagonal (c.gates (p.2 j) ℓ)) + diagonal (c.gatesDir (η.2 j) ℓ)
        + B * ((X j ℓ).1.2 * (p.1.write ℓ * diagonal (c.gates (p.2 j) ℓ))) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
    _ = _ := by rw [e, Matrix.mul_neg, neg_add_cancel_right]

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- **A free gate:** if the layer symmetries before it are the same at two timesteps, there is no
change of basis behind it. -/
theorem eq_zero_of_gate (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1)
    (hanti : ∀ j ℓ, (Ξ j ℓ)ᵀ = -Ξ j ℓ) {ℓ : Fin L} {i : G} (hi : c.gate ℓ = some i)
    {j j' : Fin S} (hj : j ≠ j') (hX : X j ℓ = X j' ℓ) : Ξ j ℓ.succ = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix d (A.w ℓ) ℝ, B * p.1.write ℓ = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 (hp.rank_write ℓ))
  have e₁ := eqGate (h j) hB
  have e₂ := eqGate (h j') hB
  rw [← hX] at e₂
  simp only [gates_of_some hi, gatesDir_of_some hi] at e₁ e₂
  exact eq_zero_of_gates ((hp.ne_zero j).2 i) (hp.gate_ne i j j' hj) (hanti j _) (hanti j' _) e₁ e₂

omit [Fintype T] [Fintype I] [Fintype G] in
/-- The embedding has rank `d`, so by equation (8) the change of basis of the first hidden state is
the same at all timesteps. -/
theorem first_eq (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1) (j j' : Fin S) :
    Ξ j 0 = Ξ j' 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix d dIn ℝ, B * p.1.E = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hp.rank_E)
  have e : ∀ i, Ξ i 0 = B * η.1.E := fun i => by
    rw [eqE (h i), ← Matrix.mul_assoc, hB, Matrix.one_mul]
  rw [e, e]

omit [Fintype T] [Fintype I] [Fintype G] in
/-- **Without skips:** if every layer has a free scale and a free gate, and the readout a free
scale, two timesteps leave no change of basis, "from the first hidden state to the last". -/
theorem eq_zero_skipless (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1)
    (hanti : ∀ j ℓ, (Ξ j ℓ)ᵀ = -Ξ j ℓ) (hs : ∀ ℓ, ∃ i, c.scale ℓ = some i)
    (hg : ∀ ℓ, ∃ i, c.gate ℓ = some i) (hS : ∀ j : Fin S, ∃ j', j ≠ j') (ℓ : Fin (L + 1)) :
    ∀ j, Ξ j ℓ = 0 := by
  induction ℓ using Fin.induction with
  | zero =>
    intro j
    obtain ⟨j', hj⟩ := hS j
    obtain ⟨i, hi⟩ := hs 0
    exact eq_zero_of_scale hp h hanti hi hj (first_eq hp h j j')
  | succ ℓ ih =>
    intro j
    obtain ⟨j', hj⟩ := hS j
    obtain ⟨i, hi⟩ := hg ℓ
    exact eq_zero_of_gate hp h hanti hi hj (sym_eq_of_zero hp h (ih j) (ih j')).1

omit [Fintype T] [Fintype I] [Fintype G] in
/-- **With skips:** "it is enough that one scale or gate is free". -/
theorem eq_zero_residual (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1)
    (hanti : ∀ j ℓ, (Ξ j ℓ)ᵀ = -Ξ j ℓ) (hconst : ∀ j ℓ, Ξ j ℓ = Ξ j 0)
    (hfree : Nonempty (I ⊕ G)) (hS : ∀ j : Fin S, ∃ j', j ≠ j') (ℓ : Fin (L + 1)) (j : Fin S) :
    Ξ j ℓ = 0 := by
  obtain ⟨j', hj⟩ := hS j
  have hall : ∀ k, Ξ j k = Ξ j' k := fun k => by
    rw [hconst j k, hconst j' k]; exact first_eq hp h j j'
  -- it suffices that the matrix vanishes at one hidden state
  suffices hk : ∃ k, Ξ j k = 0 by
    obtain ⟨k, hk⟩ := hk
    rw [hconst j ℓ, ← hconst j k, hk]
  obtain ⟨i | i⟩ := hfree
  · obtain ⟨k, hk⟩ := c.scale_used i
    exact ⟨k, eq_zero_of_scale hp h hanti hk hj (hall k)⟩
  · obtain ⟨k, hk⟩ := c.gate_used i
    cases hs : c.scale k.castSucc with
    | some i' => exact ⟨k.castSucc, eq_zero_of_scale hp h hanti hs hj (hall _)⟩
    | none => exact ⟨k.succ, eq_zero_of_gate hp h hanti hk hj (sym_eq_of_fixed hp h hs (hall _))⟩

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- **Without a change of basis a flat direction is a sum of rescalings and layer symmetries.** -/
theorem exists_symDir_of_zero (hp : GoodAt c Y p)
    (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1)
    (h0 : ∀ ℓ j, Ξ j ℓ = 0) (j₀ : Fin S) : ∃ l X', η = symDir c Y p l X' := by
  let l : Modulation I G d := (fun i a => (η.2 j₀).1 i a / (p.2 j₀).1 i a,
    fun i a => (η.2 j₀).2 i a / (p.2 j₀).2 i a)
  -- the relative motion of the scales and gates at the timestep `j₀`
  have hl : ∀ ℓ a, c.scalesDir l ℓ a
      = c.scalesDir (η.2 j₀) ℓ a / c.scales (p.2 j₀) ℓ a := by
    intro ℓ a
    unfold Sharing.scalesDir Sharing.scales
    cases c.scale ℓ with
    | none => simp
    | some i => rfl
  have hl' : ∀ ℓ a, c.gatesDir l ℓ a
      = c.gatesDir (η.2 j₀) ℓ a / c.gates (p.2 j₀) ℓ a := by
    intro ℓ a
    unfold Sharing.gatesDir Sharing.gates
    cases c.gate ℓ with
    | none => simp
    | some i => rfl
  -- equation (11) divided by the scale
  have eD : ∀ j a k, c.scalesDir (η.2 j) (Fin.last L) a / c.scales (p.2 j) (Fin.last L) a
      * p.1.D a k + η.1.D a k = 0 := by
    intro j a k
    have e₁ := eqD (h j) a k
    rw [h0, Matrix.zero_mul, Matrix.zero_apply, neg_zero] at e₁
    have n := c.scales_ne_zero (hp.ne_zero j) (Fin.last L) a
    field_simp
    linear_combination e₁
  -- equation (10) divided by the gate
  have eG : ∀ j ℓ b a, η.1.write ℓ b a + ((X j ℓ).1.2 * p.1.write ℓ) b a
      + p.1.write ℓ b a * (c.gatesDir (η.2 j) ℓ a / c.gates (p.2 j) ℓ a) = 0 := by
    intro j ℓ b a
    have e₁ := congrFun (congrFun (eqW (h j) ℓ) b) a
    rw [h0, Matrix.mul_zero, zero_add, ← Matrix.mul_assoc, Matrix.add_apply, Matrix.neg_apply,
      Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.mul_diagonal] at e₁
    have n := c.gates_ne_zero (hp.ne_zero j) ℓ a
    field_simp
    linear_combination e₁
  refine ⟨l, X j₀, Prod.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_) (funext fun j => ?_)⟩
  · -- the embedding does not move
    show η.1.E = 0
    rw [eqE (h j₀), h0, Matrix.mul_zero]
  · -- the reads
    ext a k
    show η.1.read ℓ a k = (p.1.read ℓ * (X j₀ ℓ).1.1
      - diagonal (c.scalesDir l ℓ.castSucc) * p.1.read ℓ) a k
    rw [Matrix.sub_apply, Matrix.diagonal_mul, hl]
    have e₁ := eqR (h j₀) ℓ a k
    rw [h0, Matrix.zero_mul, Matrix.zero_apply, neg_zero, zero_add] at e₁
    have n := c.scales_ne_zero (hp.ne_zero j₀) ℓ.castSucc a
    field_simp
    linear_combination e₁
  · -- the writes
    ext b a
    show η.1.write ℓ b a = (-((X j₀ ℓ).1.2 * p.1.write ℓ)
      - p.1.write ℓ * diagonal (c.gatesDir l ℓ)) b a
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_diagonal, hl']
    linear_combination eG j₀ ℓ b a
  · -- the readout
    ext a k
    show η.1.D a k = (-(diagonal (c.scalesDir l (Fin.last L)) * p.1.D)) a k
    rw [Matrix.neg_apply, Matrix.diagonal_mul, hl]
    linear_combination eD j₀ a k
  · -- the modulation at the timestep `j`: the relative motion is that at `j₀`
    refine Prod.ext (funext fun i => funext fun a => ?_) (funext fun i => funext fun a => ?_)
    · show (η.2 j).1 i a = (η.2 j₀).1 i a / (p.2 j₀).1 i a * (p.2 j).1 i a
      have n := (hp.ne_zero j).1 i a
      obtain ⟨ℓ, hℓ⟩ := c.scale_used i
      have key : (η.2 j).1 i a / (p.2 j).1 i a = (η.2 j₀).1 i a / (p.2 j₀).1 i a := by
        cases ℓ using Fin.lastCases with
        | last =>
          -- a row of `D` is not zero
          obtain ⟨V, hV⟩ : ∃ V : Matrix dOut d ℝ, p.1.D * V = 1 :=
            Matrix.mulVec_surjective_iff_exists_right_inverse.1
              (Matrix.mulVec_surjective_iff_rank_eq_card.2 hp.rank_D)
          have hr : ∃ k, p.1.D a k ≠ 0 := by
            by_contra hk
            push Not at hk
            have h1 := congrFun (congrFun hV a) a
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
            simp only [hk, zero_mul, Finset.sum_const_zero] at h1
            exact zero_ne_one h1
          obtain ⟨k, hk⟩ := hr
          have e₁ := eD j a k
          have e₂ := eD j₀ a k
          simp only [scales_of_some hℓ, scalesDir_of_some hℓ] at e₁ e₂
          exact mul_right_cancel₀ hk (by linear_combination e₁ - e₂)
        | cast ℓ =>
          have e₁ := (sym_eq_of_zero hp h (h0 ℓ.castSucc j) (h0 ℓ.castSucc j₀)).2 a
          simpa only [scales_of_some hℓ, scalesDir_of_some hℓ] using e₁
      rw [← key, div_mul_cancel₀ _ n]
    · show (η.2 j).2 i a = (η.2 j₀).2 i a / (p.2 j₀).2 i a * (p.2 j).2 i a
      have n := (hp.ne_zero j).2 i a
      obtain ⟨ℓ, hℓ⟩ := c.gate_used i
      have key : (η.2 j).2 i a / (p.2 j).2 i a = (η.2 j₀).2 i a / (p.2 j₀).2 i a := by
        -- a column of the write is not zero
        obtain ⟨B, hB⟩ : ∃ B : Matrix d (A.w ℓ) ℝ, B * p.1.write ℓ = 1 :=
          Matrix.vecMul_surjective_iff_exists_left_inverse.1
            (Matrix.vecMul_surjective_iff_rank_eq_card.2 (hp.rank_write ℓ))
        have hr : ∃ b, p.1.write ℓ b a ≠ 0 := by
          by_contra hb
          push Not at hb
          have h1 := congrFun (congrFun hB a) a
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
          simp only [hb, mul_zero, Finset.sum_const_zero] at h1
          exact zero_ne_one h1
        obtain ⟨b, hb⟩ := hr
        have hX := (sym_eq_of_zero hp h (h0 ℓ.castSucc j) (h0 ℓ.castSucc j₀)).1
        have e₁ := eG j ℓ b a
        have e₂ := eG j₀ ℓ b a
        rw [hX] at e₁
        simp only [gates_of_some hℓ, gatesDir_of_some hℓ] at e₁ e₂
        exact mul_left_cancel₀ hb (by linear_combination e₁ - e₂)
      rw [← key, div_mul_cancel₀ _ n]

end Two

end Diffusion
