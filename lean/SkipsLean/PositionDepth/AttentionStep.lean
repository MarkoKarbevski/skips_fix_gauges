import SkipsLean.PositionDepth.Defs

/-!
# The step for an attention block with a position kernel, from the identity with free weights

The statement of `DepthMixed/AttentionStep.lean` with one matrix `Γ_i(t, s)` for every pair of
tokens. The identity in one row involves the pair `(t, s)` of a token and another token that it
sees, through `Γ_i(t, s)`, and the token itself, through `Γ_i(t, t)`. Its parts of order one, two
and three in the weight of `s` give an antisymmetric `Z` and
`Γ̇_i(t, s) = -Z Γ_i(t, s) - Γ_i(t, s) Z^⊤` for every such pair.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]

/-! ### The identity in one row, and what follows from it -/

/-- The number `c(v) = ⟨v Z, v⟩ / d`. -/
private noncomputable def quadP (Z : Matrix d d ℝ) (v : d → ℝ) : ℝ :=
  (v ᵥ* Z) ⬝ᵥ v / (Fintype.card d : ℝ)

/-- The derivative `v Z - c(v) v` of a normalized row `v`. -/
private noncomputable def tanP (Z : Matrix d d ℝ) (v : d → ℝ) : d → ℝ :=
  v ᵥ* Z - quadP Z v • v

/-- The derivative of the score of a token with the row `a`, minus that of the token itself, at a
token with the row `b`. The other token has the matrices `Γ`, `Γ̇`, the token itself `Γ₀`, `Γ̇₀`. -/
private noncomputable def scoreP (Z Γ Γd Γ₀ Γd₀ : Matrix d d ℝ) (a b : d → ℝ) : ℝ :=
  (tanP Z b ᵥ* Γ) ⬝ᵥ a + (b ᵥ* Γ) ⬝ᵥ tanP Z a + (b ᵥ* Γd) ⬝ᵥ a
    - ((tanP Z b ᵥ* Γ₀) ⬝ᵥ b + (b ᵥ* Γ₀) ⬝ᵥ tanP Z b + (b ᵥ* Γd₀) ⬝ᵥ b)

omit [DecidableEq d] in
/-- `c(b + τ g) = c(b) + τ (⟨b Z, g⟩ + ⟨g Z, b⟩) / d + τ² c(g)`. -/
private theorem quadP_add_smul (Z : Matrix d d ℝ) (b g : d → ℝ) (τ : ℝ) :
    quadP Z (b + τ • g) = quadP Z b
      + τ * (((b ᵥ* Z) ⬝ᵥ g + (g ᵥ* Z) ⬝ᵥ b) / (Fintype.card d : ℝ)) + τ ^ 2 * quadP Z g := by
  unfold quadP
  simp only [add_vecMul, smul_vecMul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

omit [DecidableEq d] in
private theorem quadP_smul (Z : Matrix d d ℝ) (b : d → ℝ) (μ : ℝ) :
    quadP Z (μ • b) = μ ^ 2 * quadP Z b := by
  unfold quadP
  simp only [smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

omit [DecidableEq d] in
private theorem continuous_quadP (Z : Matrix d d ℝ) : Continuous (quadP Z) :=
  ((continuous_id.matrix_vecMul continuous_const).dotProduct continuous_id).div_const _

omit [DecidableEq d] in
private theorem continuous_tanP (Z : Matrix d d ℝ) : Continuous (tanP Z) :=
  (continuous_id.matrix_vecMul continuous_const).sub ((continuous_quadP Z).smul continuous_id)

/-- Helper: a continuous `f` with `f(s) (w + s v) = 0` for all `s` vanishes at `0` if `v ≠ 0`. -/
private theorem eq_zero_of_smul_line_P {m : Type*} {f : ℝ → ℝ} (hf : Continuous f) {w v : m → ℝ}
    (hv : v ≠ 0) (h : ∀ s, f s • (w + s • v) = 0) : f 0 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hv (funext hne)
  have h1 : ∀ s, f s * (w j + s * v j) = 0 := fun s => congrFun (h s) j
  by_cases hw : w j = 0
  · -- `f` vanishes at every `s ≠ 0`
    have h2 : Set.EqOn f (fun _ => 0) {0}ᶜ := fun s hs => by
      have h3 := h1 s
      rw [hw, zero_add] at h3
      exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero hs hj)
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf continuous_const h2) 0
  · have h3 := h1 0
    rw [zero_mul, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right hw

/-- Helper: a cubic without constant term that vanishes near `0` has the coefficients `0`. -/
private theorem coeffs_eq_zero_P {x y z δ : ℝ} (hδ : 0 < δ)
    (h : ∀ τ : ℝ, |τ| < δ → τ * x + τ ^ 2 * y + τ ^ 3 * z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = δ / 4 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have h1 := h σ (by rw [abs_of_pos hσ0]; linarith)
  have h2 := h (-σ) (by rw [abs_neg, abs_of_pos hσ0]; linarith)
  have h3 := h (2 * σ) (by rw [abs_of_pos (by linarith)]; linarith)
  have hy : y = 0 := by
    have e : σ ^ 2 * y = 0 := by linear_combination (h1 + h2) / 2
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero 2 hσ0.ne')
  rw [hy] at h1 h3
  have hz : z = 0 := by
    have e : σ ^ 3 * z = 0 := by linear_combination (h3 - 2 * h1) / 6
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero 3 hσ0.ne')
  rw [hz] at h1
  have e : σ * x = 0 := by linear_combination h1
  exact ⟨(mul_eq_zero.1 e).resolve_left hσ0.ne', hy, hz⟩

/-- Helper: a matrix `M` with `b M a = 0` for all rows `b` and `a` vanishes. -/
private theorem eq_zero_of_bilin_P {M : Matrix d d ℝ} (h : ∀ a b : d → ℝ, (b ᵥ* M) ⬝ᵥ a = 0) :
    M = 0 := by
  ext i j
  have e := h (Pi.single j 1) (Pi.single i 1)
  simp only [single_one_vecMul, dotProduct_single, Matrix.row_apply, mul_one] at e
  exact e

/-- Helper: a matrix `M` with `b M = 0` for every row `b` vanishes. -/
private theorem eq_zero_of_vecMul_P {M : Matrix d d ℝ} (h : ∀ b : d → ℝ, b ᵥ* M = 0) : M = 0 :=
  eq_zero_of_bilin_P fun a b => by rw [h b, zero_dotProduct]

/-- Helper: a matrix `Z` with `⟨ξ Z, ξ⟩ = 0` for every row `ξ` is antisymmetric (polarization; as in
`Depth/StepsPlus.lean`). -/
private theorem mem_antisymmetric_P {Z : Matrix d d ℝ}
    (hq : ∀ ξ : d → ℝ, (ξ ᵥ* Z) ⬝ᵥ ξ = 0) : Z ∈ antisymmetric d := by
  have hd : ∀ i, Z i i = 0 := fun i => by
    simpa only [single_one_vecMul, dotProduct_single, Matrix.row_apply, mul_one] using
      hq (Pi.single i 1)
  show Zᵀ = -Z
  ext i j
  have e := hq (Pi.single j 1 + Pi.single i 1)
  simp only [add_vecMul, dotProduct_add, single_one_vecMul, dotProduct_single, mul_one,
    Pi.add_apply, Matrix.row_apply, hd, zero_add, add_zero] at e
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

/-- **From the identity in one row to the products of one head.** The rows `a`, `b` are free, and
the weight `τ` of the token with the row `a` at the token with the row `b` is small. Nothing follows
for the matrix `Γ̇₀` of the token itself. -/
private theorem products_of_row_P {Z Γ Γ₀ C Γd Γd₀ Cd S Sd R Z' : Matrix d d ℝ}
    (hΓ : Γ ≠ 0) (hC : C ≠ 0) (hSR : S * R = 1) (hZ' : S * Z' = Z * S + Sd) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ τ : ℝ, |τ| < δ → ∀ a b : d → ℝ,
      tanP Z b ᵥ* S + b ᵥ* Sd + τ • ((tanP Z a - tanP Z b) ᵥ* C + (a - b) ᵥ* Cd)
          + (τ * (1 - τ) * scoreP Z Γ Γd Γ₀ Γd₀ a b) • ((a - b) ᵥ* C)
        = (b ᵥ* S + τ • ((a - b) ᵥ* C)) ᵥ* Z'
          - quadP Z ((b ᵥ* S + τ • ((a - b) ᵥ* C)) ᵥ* R) • (b ᵥ* S + τ • ((a - b) ᵥ* C))) :
    Z ∈ antisymmetric d ∧ Γd = -(Z * Γ) - Γ * Zᵀ ∧ Cd = -(Z * C) + C * Z' := by
  -- the number `κ(a, b)`, the first order of `c` at `b`
  obtain ⟨κ, hκ⟩ : ∃ κ : (d → ℝ) → (d → ℝ) → ℝ, ∀ a b, κ a b
      = ((b ᵥ* Z) ⬝ᵥ ((a - b) ᵥ* (C * R)) + (((a - b) ᵥ* (C * R)) ᵥ* Z) ⬝ᵥ b)
        / (Fintype.card d : ℝ) := ⟨_, fun _ _ => rfl⟩
  -- the coefficients of `τ`, `τ²` and `τ³`
  have hcoef : ∀ a b : d → ℝ,
      (a - b) ᵥ* (Z * C + Cd - C * Z') - (quadP Z a - quadP Z b) • (a ᵥ* C)
          + scoreP Z Γ Γd Γ₀ Γd₀ a b • ((a - b) ᵥ* C) + κ a b • (b ᵥ* S) = 0 ∧
      -(scoreP Z Γ Γd Γ₀ Γd₀ a b • ((a - b) ᵥ* C)) + quadP Z ((a - b) ᵥ* (C * R)) • (b ᵥ* S)
          + κ a b • ((a - b) ᵥ* C) = 0 ∧
      quadP Z ((a - b) ᵥ* (C * R)) • ((a - b) ᵥ* C) = 0 := by
    intro a b
    have hj : ∀ j, _ := fun j => coeffs_eq_zero_P (x := ((a - b) ᵥ* (Z * C + Cd - C * Z')
        - (quadP Z a - quadP Z b) • (a ᵥ* C)
          + scoreP Z Γ Γd Γ₀ Γd₀ a b • ((a - b) ᵥ* C) + κ a b • (b ᵥ* S)) j)
        (y := (-(scoreP Z Γ Γd Γ₀ Γd₀ a b • ((a - b) ᵥ* C))
          + quadP Z ((a - b) ᵥ* (C * R)) • (b ᵥ* S) + κ a b • ((a - b) ᵥ* C)) j)
        (z := (quadP Z ((a - b) ᵥ* (C * R)) • ((a - b) ᵥ* C)) j) hδ fun τ hτ => by
      have h1 := congrFun (h τ hτ a b) j
      -- `out S⁻¹ = b + τ (a - b) C S⁻¹`
      have e1 : (b ᵥ* S + τ • ((a - b) ᵥ* C)) ᵥ* R = b + τ • ((a - b) ᵥ* (C * R)) := by
        rw [add_vecMul, smul_vecMul, vecMul_vecMul, vecMul_vecMul, hSR, vecMul_one]
      -- `b (Z S + Ṡ) = b S Z'`
      have e2 : (b ᵥ* (Z * S)) j + (b ᵥ* Sd) j = (b ᵥ* (S * Z')) j := by
        rw [hZ', vecMul_add]
        rfl
      generalize scoreP Z Γ Γd Γ₀ Γd₀ a b = q at h1 ⊢
      rw [e1, quadP_add_smul, ← hκ] at h1
      simp only [tanP, add_vecMul, sub_vecMul, smul_vecMul, vecMul_vecMul, vecMul_add, vecMul_sub,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1 e2 ⊢
      linear_combination h1 - e2
    exact ⟨funext fun j => (hj j).1, funext fun j => (hj j).2.1, funext fun j => (hj j).2.2⟩
  -- a row `v` with `v C ≠ 0`
  obtain ⟨v, hv⟩ : ∃ v : d → ℝ, v ᵥ* C ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hC (eq_zero_of_vecMul_P hne)
  -- `c((a - b) C S⁻¹) = 0`, from the third order in `τ`
  have hc2 : ∀ a b : d → ℝ, quadP Z ((a - b) ᵥ* (C * R)) = 0 := by
    intro a b
    have h1 := eq_zero_of_smul_line_P (f := fun s : ℝ => quadP Z ((a + s • v - b) ᵥ* (C * R)))
      ((continuous_quadP Z).comp ((((continuous_const.add
        (continuous_id.smul continuous_const)).sub continuous_const)).matrix_vecMul
          continuous_const)) (w := (a - b) ᵥ* C) hv fun s => by
        have h2 := (hcoef (a + s • v) b).2.2
        have e : (a + s • v - b) ᵥ* C = (a - b) ᵥ* C + s • (v ᵥ* C) := by
          simp only [add_vecMul, sub_vecMul, smul_vecMul]
          abel
        rw [← e]
        exact h2
    simpa only [zero_smul, add_zero] using h1
  -- so `(κ - q) (a - b) C = 0`, from the second order in `τ`
  have hκq : ∀ a b : d → ℝ, (κ a b - scoreP Z Γ Γd Γ₀ Γd₀ a b) • ((a - b) ᵥ* C) = 0 := by
    intro a b
    have h1 := (hcoef a b).2.1
    rw [hc2 a b, zero_smul, add_zero, neg_add_eq_sub, ← sub_smul] at h1
    exact h1
  -- the part of degree 2 and the part of degree 4 of `κ - q`
  let G : Matrix d d ℝ := Z * Γ + Γ * Zᵀ + Γd
  let G₀ : Matrix d d ℝ := Z * Γ₀ + Γ₀ * Zᵀ + Γd₀
  obtain ⟨p, hp⟩ : ∃ p : (d → ℝ) → (d → ℝ) → ℝ, ∀ a b, p a b
      = κ a b - ((b ᵥ* G) ⬝ᵥ a - (b ᵥ* G₀) ⬝ᵥ b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (d → ℝ) → (d → ℝ) → ℝ, ∀ a b, r a b
      = quadP Z b * ((b ᵥ* Γ) ⬝ᵥ a - 2 * ((b ᵥ* Γ₀) ⬝ᵥ b)) + quadP Z a * ((b ᵥ* Γ) ⬝ᵥ a) :=
    ⟨_, fun _ _ => rfl⟩
  have hsplit : ∀ a b, κ a b - scoreP Z Γ Γd Γ₀ Γd₀ a b = p a b + r a b := by
    intro a b
    rw [hp, hr]
    have e : ∀ (Γ : Matrix d d ℝ) (x : d → ℝ),
        (b ᵥ* Γ) ⬝ᵥ (x ᵥ* Z) = (b ᵥ* (Γ * Zᵀ)) ⬝ᵥ x := fun Γ x => by
      rw [← vecMul_vecMul, vecMul_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    simp only [scoreP, tanP, G, G₀, sub_vecMul, smul_vecMul, vecMul_vecMul, vecMul_add,
      add_dotProduct, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, e]
    ring
  have hpr : ∀ a b, p a b • ((a - b) ᵥ* C) = 0 ∧ r a b • ((a - b) ᵥ* C) = 0 := by
    intro a b
    have h1 := hκq a b
    have h2 := hκq ((2 : ℝ) • a) ((2 : ℝ) • b)
    have ep : p ((2 : ℝ) • a) ((2 : ℝ) • b) = 4 * p a b := by
      rw [hp, hp, hκ, hκ]
      simp only [← smul_sub, smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have er : r ((2 : ℝ) • a) ((2 : ℝ) • b) = 16 * r a b := by
      rw [hr, hr, quadP_smul, quadP_smul]
      simp only [smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hsplit] at h1
    rw [hsplit, ep, er, ← smul_sub, smul_vecMul] at h2
    constructor
    · funext j
      have h1' := congrFun h1 j
      have h2' := congrFun h2 j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1' h2' ⊢
      linear_combination (32 * h1' - h2') / 24
    · funext j
      have h1' := congrFun h1 j
      have h2' := congrFun h2 j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1' h2' ⊢
      linear_combination (h2' - 8 * h1') / 24
  -- both vanish, since `(a - b) C ≠ 0` for a dense set of `a`
  have hr0 : ∀ a b, r a b = 0 := by
    intro a b
    have h1 := eq_zero_of_smul_line_P (f := fun s : ℝ => r (a + s • v) b) (by
        have hl : Continuous fun s : ℝ => a + s • v :=
          continuous_const.add (continuous_id.smul continuous_const)
        simp only [hr]
        exact (continuous_const.mul ((continuous_const.dotProduct hl).sub continuous_const)).add
          (((continuous_quadP Z).comp hl).mul (continuous_const.dotProduct hl)))
      (w := (a - b) ᵥ* C) hv fun s => by
        have h2 := (hpr (a + s • v) b).2
        have e : (a + s • v - b) ᵥ* C = (a - b) ᵥ* C + s • (v ᵥ* C) := by
          simp only [add_vecMul, sub_vecMul, smul_vecMul]
          abel
        rw [← e]
        exact h2
    simpa only [zero_smul, add_zero] using h1
  have hp0 : ∀ a b, p a b = 0 := by
    intro a b
    have h1 := eq_zero_of_smul_line_P (f := fun s : ℝ => p (a + s • v) b) (by
        have hl₀ : Continuous fun s : ℝ => a + s • v :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hl : Continuous fun s : ℝ => a + s • v - b := hl₀.sub continuous_const
        simp only [hp, hκ]
        have hl' : Continuous fun s : ℝ => (a + s • v - b) ᵥ* (C * R) :=
          hl.matrix_vecMul continuous_const
        exact (((continuous_const.dotProduct hl').add
          ((hl'.matrix_vecMul continuous_const).dotProduct continuous_const)).div_const _).sub
          ((continuous_const.dotProduct hl₀).sub continuous_const))
      (w := (a - b) ᵥ* C) hv fun s => by
        have h2 := (hpr (a + s • v) b).1
        have e : (a + s • v - b) ᵥ* C = (a - b) ᵥ* C + s • (v ᵥ* C) := by
          simp only [add_vecMul, sub_vecMul, smul_vecMul]
          abel
        rw [← e]
        exact h2
    simpa only [zero_smul, add_zero] using h1
  -- `c(a) (b Γ aᵀ) = 0`: compare `r` at `(±a, b)` and at `(2a, ±b)`
  have hca : ∀ a b : d → ℝ, quadP Z a * ((b ᵥ* Γ) ⬝ᵥ a) = 0 := by
    intro a b
    have h1 := hr0 a b
    have h2 := hr0 ((-1 : ℝ) • a) b
    have h3 := hr0 ((2 : ℝ) • a) b
    rw [hr] at h1 h2 h3
    rw [quadP_smul] at h2 h3
    simp only [dotProduct_smul, smul_eq_mul] at h2 h3
    linear_combination (h3 - h1 - (h1 - h2) / 2) / 6
  -- so `c = 0`, since `b Γ aᵀ ≠ 0` for some `a`, `b`
  have hc0 : ∀ a : d → ℝ, quadP Z a = 0 := by
    intro a
    obtain ⟨a₁, b₁, hab⟩ : ∃ a₁ b₁ : d → ℝ, (b₁ ᵥ* Γ) ⬝ᵥ a₁ ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hΓ (eq_zero_of_bilin_P hne)
    have h1 := eq_zero_of_smul_line_P (f := fun s : ℝ => quadP Z (a + s • a₁))
      ((continuous_quadP Z).comp (continuous_const.add (continuous_id.smul continuous_const)))
      (w := fun _ : Unit => (b₁ ᵥ* Γ) ⬝ᵥ a) (v := fun _ : Unit => (b₁ ᵥ* Γ) ⬝ᵥ a₁)
      (fun h => hab (congrFun h ())) fun s => funext fun _ => by
        have h2 := hca (a + s • a₁) b₁
        rw [dotProduct_add, dotProduct_smul] at h2
        exact h2
    simpa only [zero_smul, add_zero] using h1
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := by
    intro h0
    have : IsEmpty d := Fintype.card_eq_zero_iff.1 (Nat.cast_eq_zero.1 h0)
    exact hΓ (Subsingleton.elim _ _)
  have hq0 : ∀ a : d → ℝ, (a ᵥ* Z) ⬝ᵥ a = 0 := fun a =>
    (div_eq_zero_iff.1 (hc0 a)).resolve_right hd0
  -- the first order of `c` vanishes as well
  have hκ0 : ∀ a b, κ a b = 0 := by
    intro a b
    have h1 := hq0 (b + (a - b) ᵥ* (C * R))
    rw [add_vecMul, add_dotProduct, dotProduct_add, dotProduct_add, hq0 b, hq0 (_ ᵥ* _), zero_add,
      add_zero] at h1
    rw [hκ, h1, zero_div]
  refine ⟨mem_antisymmetric_P hq0, ?_, ?_⟩
  · -- `b (Z Γ + Γ Zᵀ + Γ̇) aᵀ = b (Z Γ₀ + Γ₀ Zᵀ + Γ̇₀) bᵀ` for all `a`, `b`;
    -- subtract this at `a = 0`
    have hG : G = 0 := eq_zero_of_bilin_P fun a b => by
      have h1 := hp0 a b
      have h2 := hp0 0 b
      rw [hp, hκ0] at h1 h2
      rw [dotProduct_zero] at h2
      linarith
    have h2 : Z * Γ + Γ * Zᵀ + Γd = 0 := hG
    rw [← sub_eq_zero, ← h2]
    abel
  · -- `(a - b) (Z C + Ċ - C Z') = 0` for all `a`, `b`
    have hN : Z * C + Cd - C * Z' = 0 := eq_zero_of_vecMul_P fun a => by
      have h1 := (hcoef a 0).1
      have h2 := hκq a 0
      rw [hκ0, zero_sub, neg_smul, neg_eq_zero] at h2
      rw [h2, hκ0, hc0, hc0, sub_self, zero_smul, zero_smul, sub_zero, add_zero, add_zero,
        sub_zero] at h1
      exact h1
    rw [← sub_eq_zero, ← hN]
    abel

/-! ### The weights that move in one row -/

/-- The weights that are `1` on the token itself, but for `σ` of the weight of token `t₂`, which
goes to token `t₁`. -/
private def moveP [DecidableEq T] (t₁ t₂ : T) (σ : ℝ) : Matrix T T ℝ :=
  1 + σ • (Matrix.single t₂ t₁ 1 - Matrix.single t₂ t₂ 1)

omit [Fintype d] [DecidableEq d] in
/-- Row `t₂` of `π M` is `M_{t₂} + σ (M_{t₁} - M_{t₂})`. -/
private theorem moveP_mul_row [DecidableEq T] (t₁ t₂ : T) (σ : ℝ) {m : Type*} (M : Matrix T m ℝ) :
    (moveP t₁ t₂ σ * M) t₂ = M t₂ + σ • (M t₁ - M t₂) := by
  funext j
  show (moveP t₁ t₂ σ * M) t₂ j = M t₂ j + σ * (M t₁ j - M t₂ j)
  rw [moveP, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.single_mul_apply_same, Matrix.single_mul_apply_same,
    one_mul, one_mul, smul_eq_mul]

omit [Fintype d] [DecidableEq d] in
/-- The other rows of `π M` are those of `M`. -/
private theorem moveP_mul_row_ne [DecidableEq T] (t₁ t₂ : T) (σ : ℝ) {m : Type*} (M : Matrix T m ℝ)
    {t : T} (ht : t ≠ t₂) : (moveP t₁ t₂ σ * M) t = M t := by
  funext j
  rw [moveP, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.single_mul_apply_of_ne _ _ _ _ _ ht,
    Matrix.single_mul_apply_of_ne _ _ _ _ _ ht, sub_self, smul_zero, add_zero]

/-- The rows of the weights have the sum `1`. -/
private theorem moveP_sum [DecidableEq T] (t₁ t₂ : T) (σ : ℝ) (t : T) :
    ∑ s, moveP t₁ t₂ σ t s = 1 := by
  have h : ∑ s, moveP t₁ t₂ σ t s
      = (moveP t₁ t₂ σ * (Matrix.of fun _ _ => 1 : Matrix T Unit ℝ)) t () := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => (mul_one _).symm
  rw [h]
  by_cases ht : t = t₂
  · rw [ht, moveP_mul_row]
    simp
  · rw [moveP_mul_row_ne _ _ _ _ ht]
    rfl

omit [Fintype T] in
/-- The weights vanish where the mask excludes a token. -/
private theorem moveP_mask [DecidableEq T] {sees : T → T → Prop} (hrefl : ∀ t, sees t t) {t₁ t₂ : T}
    (hs : sees t₂ t₁) (σ : ℝ) {t s : T} (hts : ¬ sees t s) : moveP t₁ t₂ σ t s = 0 := by
  have h1 : t ≠ s := fun h => hts (h ▸ hrefl t)
  have h2 : ¬ (t₂ = t ∧ t₁ = s) := fun h => hts (h.1 ▸ h.2 ▸ hs)
  have h3 : ¬ (t₂ = t ∧ t₂ = s) := fun h => h1 (h.1.symm.trans h.2)
  rw [moveP, Matrix.add_apply, Matrix.one_apply_ne h1, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.single_apply_of_ne _ _ _ _ _ h2, Matrix.single_apply_of_ne _ _ _ _ _ h3, sub_self,
    smul_zero, add_zero]

omit [Fintype d] [DecidableEq d] in
/-- Row `t₂` of the derivative of the weights, times `M`: `σ (1 - σ) (Q_{t₂t₁} - Q_{t₂t₂})` times
`M_{t₁} - M_{t₂}`. -/
private theorem weightDot_moveP_mul_row [DecidableEq T] (t₁ t₂ : T) (σ : ℝ) (Q : Matrix T T ℝ)
    {m : Type*} (M : Matrix T m ℝ) :
    (weightDot (moveP t₁ t₂ σ) Q * M) t₂
      = (σ * (1 - σ) * (Q t₂ t₁ - Q t₂ t₂)) • (M t₁ - M t₂) := by
  -- the mean of the row `t₂` of `Q`
  have hmean : ∑ r, moveP t₁ t₂ σ t₂ r * Q t₂ r = Q t₂ t₂ + σ * (Q t₂ t₁ - Q t₂ t₂) := by
    have h := congrFun (moveP_mul_row t₁ t₂ σ Qᵀ) t₂
    rw [Matrix.mul_apply] at h
    exact h
  funext j
  have h := congrFun (moveP_mul_row t₁ t₂ σ (Matrix.of fun s j =>
    (Q t₂ s - ∑ r, moveP t₁ t₂ σ t₂ r * Q t₂ r) * M s j)) j
  rw [Matrix.mul_apply] at h
  have e : (weightDot (moveP t₁ t₂ σ) Q * M) t₂ j
      = ∑ s, moveP t₁ t₂ σ t₂ s * (Matrix.of fun s j =>
          (Q t₂ s - ∑ r, moveP t₁ t₂ σ t₂ r * Q t₂ r) * M s j) s j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    show moveP t₁ t₂ σ t₂ s * (Q t₂ s - ∑ r, moveP t₁ t₂ σ t₂ r * Q t₂ r) * M s j
      = moveP t₁ t₂ σ t₂ s * ((Q t₂ s - ∑ r, moveP t₁ t₂ σ t₂ r * Q t₂ r) * M s j)
    ring
  rw [e, h, hmean]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- With all weights on the token itself the weights do not move. -/
private theorem weightDot_one_P [DecidableEq T] (Q : Matrix T T ℝ) : weightDot 1 Q = 0 := by
  ext t s
  show (1 : Matrix T T ℝ) t s * (Q t s - ∑ r, (1 : Matrix T T ℝ) t r * Q t r) = 0
  by_cases h : t = s
  · subst h
    have e : ∑ r, (1 : Matrix T T ℝ) t r * Q t r = Q t t := by
      rw [Finset.sum_eq_single t, Matrix.one_apply_eq, one_mul]
      · intro r _ hr
        rw [Matrix.one_apply_ne (Ne.symm hr), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [e, sub_self, mul_zero]
  · rw [Matrix.one_apply_ne h, zero_mul]

/-- The weights of all heads: those of head `i₀` move, the others stay on the token itself. -/
private def movesP [DecidableEq T] {H : Type*} [DecidableEq H] (t₁ t₂ : T) (i₀ : H) (τ : ℝ) :
    H → Matrix T T ℝ :=
  fun i => moveP t₁ t₂ (if i = i₀ then τ else 0)

omit [DecidableEq d] in
/-- Row `t₂` of the output of the heads. -/
private theorem headsOut_movesP_row [DecidableEq T] {H : Type*} [Fintype H] [DecidableEq H]
    (C : H → Matrix d d ℝ) (t₁ t₂ : T) (i₀ : H) (τ : ℝ) (n : Matrix T d ℝ) :
    headsOut C (movesP t₁ t₂ i₀ τ) n t₂
      = n t₂ ᵥ* (∑ i, C i) + τ • ((n t₁ - n t₂) ᵥ* C i₀) := by
  have h1 : headsOut C (movesP t₁ t₂ i₀ τ) n t₂
      = ∑ i, (movesP t₁ t₂ i₀ τ i * n * C i) t₂ := Finset.sum_apply _ _ _
  have h2 : ∀ i, (movesP t₁ t₂ i₀ τ i * n * C i) t₂
      = n t₂ ᵥ* C i + if i = i₀ then τ • ((n t₁ - n t₂) ᵥ* C i) else 0 := by
    intro i
    rw [Matrix.mul_apply_eq_vecMul, movesP, moveP_mul_row, add_vecMul, smul_vecMul]
    split_ifs
    · rfl
    · rw [zero_smul]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Matrix.vecMul_sum]
  simp only [Finset.mem_univ, ite_true]

omit [DecidableEq d] in
/-- The other rows of the output of the heads. -/
private theorem headsOut_movesP_row_ne [DecidableEq T] {H : Type*} [Fintype H] [DecidableEq H]
    (C : H → Matrix d d ℝ) (t₁ t₂ : T) (i₀ : H) (τ : ℝ) (n : Matrix T d ℝ) {t : T} (ht : t ≠ t₂) :
    headsOut C (movesP t₁ t₂ i₀ τ) n t = n t ᵥ* (∑ i, C i) := by
  have h1 : headsOut C (movesP t₁ t₂ i₀ τ) n t
      = ∑ i, (movesP t₁ t₂ i₀ τ i * n * C i) t := Finset.sum_apply _ _ _
  have h2 : ∀ i, (movesP t₁ t₂ i₀ τ i * n * C i) t = n t ᵥ* C i := by
    intro i
    rw [Matrix.mul_apply_eq_vecMul, movesP, moveP_mul_row_ne _ _ _ _ ht]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Matrix.vecMul_sum]

omit [DecidableEq d] in
/-- Row `t₂` of the derivative of the output of the heads. -/
private theorem headsDot_movesP_row [DecidableEq T] {H : Type*} [Fintype H] [DecidableEq H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ) (Γd : H → T → T → Matrix d d ℝ)
    (Cd : H → Matrix d d ℝ) (t₁ t₂ : T) (i₀ : H) (τ : ℝ) (nd n : Matrix T d ℝ) :
    pairHeadsDot Γ C Γd Cd (movesP t₁ t₂ i₀ τ) nd n t₂
      = nd t₂ ᵥ* (∑ i, C i) + n t₂ ᵥ* (∑ i, Cd i)
        + τ • ((nd t₁ - nd t₂) ᵥ* C i₀ + (n t₁ - n t₂) ᵥ* Cd i₀)
        + (τ * (1 - τ) * (pairScoreDot Γ Γd nd n i₀ t₂ t₁ - pairScoreDot Γ Γd nd n i₀ t₂ t₂))
          • ((n t₁ - n t₂) ᵥ* C i₀) := by
  have h1 : pairHeadsDot Γ C Γd Cd (movesP t₁ t₂ i₀ τ) nd n t₂
      = ∑ i, ((weightDot (movesP t₁ t₂ i₀ τ i) (pairScoreDot Γ Γd nd n i) * n * C i) t₂
        + (movesP t₁ t₂ i₀ τ i * nd * C i) t₂ + (movesP t₁ t₂ i₀ τ i * n * Cd i) t₂) :=
    Finset.sum_apply _ _ _
  have h2 : ∀ i, (weightDot (movesP t₁ t₂ i₀ τ i) (pairScoreDot Γ Γd nd n i) * n * C i) t₂
        + (movesP t₁ t₂ i₀ τ i * nd * C i) t₂ + (movesP t₁ t₂ i₀ τ i * n * Cd i) t₂
      = nd t₂ ᵥ* C i + n t₂ ᵥ* Cd i
        + if i = i₀ then τ • ((nd t₁ - nd t₂) ᵥ* C i + (n t₁ - n t₂) ᵥ* Cd i)
          + (τ * (1 - τ) * (pairScoreDot Γ Γd nd n i t₂ t₁ - pairScoreDot Γ Γd nd n i t₂ t₂))
            • ((n t₁ - n t₂) ᵥ* C i) else 0 := by
    intro i
    rw [Matrix.mul_apply_eq_vecMul (weightDot _ _ * n), Matrix.mul_apply_eq_vecMul (_ * nd),
      Matrix.mul_apply_eq_vecMul (movesP t₁ t₂ i₀ τ i * n), movesP, moveP_mul_row,
      moveP_mul_row, weightDot_moveP_mul_row, add_vecMul, add_vecMul, smul_vecMul, smul_vecMul,
      smul_vecMul]
    split_ifs
    · rw [smul_add]
      abel
    · simp only [zero_smul, zero_mul, add_zero, zero_add]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_add_distrib, Matrix.vecMul_sum, Matrix.vecMul_sum]
  simp only [Finset.mem_univ, ite_true]
  abel

/-! ### The outputs of the heads at small weights -/

/-- Helper: for a small weight `τ` every hidden state is an output of the heads. -/
private theorem surjective_headsOut_movesP [DecidableEq T] {H : Type*} [Fintype H] [DecidableEq H]
    (C : H → Matrix d d ℝ) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (i₀ : H) (τ : ℝ) {R : Matrix d d ℝ}
    (hRS : R * ∑ i, C i = 1) (hdet : IsUnit (∑ i, C i - τ • C i₀).det) :
    Function.Surjective (headsOut C (movesP t₁ t₂ i₀ τ) : Matrix T d ℝ → Matrix T d ℝ) := by
  intro h
  have hB : (∑ i, C i - τ • C i₀)⁻¹ * (∑ i, C i - τ • C i₀) = 1 := Matrix.nonsing_inv_mul _ hdet
  generalize (∑ i, C i - τ • C i₀)⁻¹ = B at hB
  -- the rows `t ≠ t₂` are `h_t S⁻¹`, and row `t₂` solves `x (S - τ C) = h_{t₂} - τ h_{t₁} S⁻¹ C`
  obtain ⟨n, hn₂, hn⟩ : ∃ n : Matrix T d ℝ,
      n t₂ = (h t₂ - τ • ((h t₁ ᵥ* R) ᵥ* C i₀)) ᵥ* B ∧ ∀ t, t ≠ t₂ → n t = h t ᵥ* R :=
    ⟨Function.update (fun t => h t ᵥ* R) t₂ ((h t₂ - τ • ((h t₁ ᵥ* R) ᵥ* C i₀)) ᵥ* B),
      Function.update_self _ _ _, fun t ht => Function.update_of_ne ht _ _⟩
  refine ⟨n, funext fun t => ?_⟩
  by_cases ht : t = t₂
  · rw [ht, headsOut_movesP_row]
    have e : n t₂ ᵥ* (∑ i, C i) + τ • ((n t₁ - n t₂) ᵥ* C i₀)
        = n t₂ ᵥ* (∑ i, C i - τ • C i₀) + τ • (n t₁ ᵥ* C i₀) := by
      rw [vecMul_sub, sub_vecMul, vecMul_smul, smul_sub]
      abel
    rw [e, hn₂, hn t₁ h12, vecMul_vecMul, hB, vecMul_one, sub_add_cancel]
  · rw [headsOut_movesP_row_ne _ _ _ _ _ _ ht, hn t ht, vecMul_vecMul, hRS, vecMul_one]

/-- Helper: for a small weight `τ` the outputs of the heads lie in a dense set for a dense set of
`n`. -/
private theorem dense_preimage_headsOut_movesP [DecidableEq T] {H : Type*} [Fintype H]
    [DecidableEq H] (C : H → Matrix d d ℝ) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (i₀ : H) (τ : ℝ)
    {R : Matrix d d ℝ} (hRS : R * ∑ i, C i = 1) (hdet : IsUnit (∑ i, C i - τ • C i₀).det)
    {U : Set (Matrix T d ℝ)} (hU : Dense U) :
    Dense ((headsOut C (movesP t₁ t₂ i₀ τ) : Matrix T d ℝ → Matrix T d ℝ) ⁻¹' U) := by
  let l : Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ :=
    { toFun := headsOut C (movesP t₁ t₂ i₀ τ)
      map_add' := fun a b => by
        simp only [headsOut, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [headsOut, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] }
  exact hU.preimage (l.isOpenMap_of_finiteDimensional
    (surjective_headsOut_movesP C h12 i₀ τ hRS hdet))

omit [Fintype T] [DecidableEq d] in
/-- Helper: a row of `ż(n)`. -/
private theorem tangentRMS_row_P (Z : Matrix d d ℝ) (n : Matrix T d ℝ) (t : T) :
    tangentRMS Z n t = tanP Z (n t) := rfl

omit [Fintype T] [DecidableEq d] in
/-- Helper: the derivative of the score of `t₁` minus that of `t₂` itself, at token `t₂`. -/
private theorem scoreDot_sub_P {H : Type*} (Γ Γd : H → T → T → Matrix d d ℝ)
    (Z : Matrix d d ℝ) (n : Matrix T d ℝ) (i : H) (t₁ t₂ : T) :
    pairScoreDot Γ Γd (tangentRMS Z n) n i t₂ t₁ - pairScoreDot Γ Γd (tangentRMS Z n) n i t₂ t₂
      = scoreP Z (Γ i t₂ t₁) (Γd i t₂ t₁) (Γ i t₂ t₂) (Γd i t₂ t₂) (n t₁) (n t₂) := by
  have e : ∀ s, pairScoreDot Γ Γd (tangentRMS Z n) n i t₂ s
      = (tanP Z (n t₂) ᵥ* Γ i t₂ s) ⬝ᵥ n s + (n t₂ ᵥ* Γ i t₂ s) ⬝ᵥ tanP Z (n s)
        + (n t₂ ᵥ* Γd i t₂ s) ⬝ᵥ n s :=
    fun s => rfl
  rw [e, e, scoreP]

/-- **The step for an attention block with a position kernel, in the products of its heads,**
under pre-RMSNorm with `ε > 0`, at a parameter `θ` that is `Regular`. Let every token see itself and
let token `t₂` see another token `t₁`. Let `∑_i C_i` be invertible, let
no `C_i` vanish, and no `Γ_i(t, s)` of two different tokens such that `t` sees `s`. If the identity
for the block holds with free weights, then `Z` is antisymmetric, and there is a `Z'` with
`Γ̇_i(t, s) = -Z Γ_i(t, s) - Γ_i(t, s) Z^⊤` for all heads and all these pairs and
`Ċ_i = -Z C_i + C_i Z'` for every head, such that `Z'` and `η` satisfy the identity (16) after the
block. -/
theorem pairHeadsStep_of_free [DecidableEq T] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L}
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (hθ : Regular A θ) (k : Fin (L + 1)) (η : Params A dIn dOut) (sees : T → T → Prop)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) {H : Type*} [Fintype H]
    [Nonempty H] [DecidableEq H] (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ) (Z : Matrix d d ℝ)
    (hΓ : ∀ i t s, t ≠ s → sees t s → Γ i t s ≠ 0) (hC : ∀ i, C i ≠ 0)
    (hS : IsUnit (∑ i, C i).det)
    (h : ∀ (n : Matrix T d ℝ) (π : H → Matrix T T ℝ), (∀ i t, ∑ s, π i t s = 1) →
      (∀ i t s, ¬ sees t s → π i t s = 0) → pairHeadsLHS A θ k η Γ C Γd Cd Z π n = 0) :
    Z ∈ antisymmetric d ∧ ∃ Z' : Matrix d d ℝ,
      (∀ i t s, t ≠ s → sees t s → Γd i t s = -(Z * Γ i t s) - Γ i t s * Zᵀ) ∧
      (∀ i, Cd i = -(Z * C i) + C i * Z') ∧ SuffixFlat A θ k Z' η := by
  -- `S = ∑_i C_i`, its inverse `R`, `Ṡ = ∑_i Ċ_i`, and `Z' = S⁻¹ (Z S + Ṡ)`
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i, C i := ⟨_, rfl⟩
  obtain ⟨Sd, hSd⟩ : ∃ Sd, Sd = ∑ i, Cd i := ⟨_, rfl⟩
  rw [← hSdef] at hS
  obtain ⟨R, hSR, hRS⟩ : ∃ R, S * R = 1 ∧ R * S = 1 :=
    ⟨S⁻¹, Matrix.mul_nonsing_inv _ hS, Matrix.nonsing_inv_mul _ hS⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', S * Z' = Z * S + Sd :=
    ⟨R * (Z * S + Sd), by rw [← Matrix.mul_assoc, hSR, Matrix.one_mul]⟩
  -- the identity with all weights on the token itself, at the hidden state `h₀ = n S`
  have hV : ∀ h₀ : Matrix T d ℝ,
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h₀
          (Matrix.of fun t => h₀ t ᵥ* Z' - quadP Z (h₀ t ᵥ* R) • h₀ t)
        + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' k h₀) θ η = 0 := by
    intro h₀
    have h1 := h (h₀ * R) (fun _ => 1) (fun _ t => by
      simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true])
      (fun _ t s hts => Matrix.one_apply_ne fun e => hts (e ▸ hrefl t))
    have e1 : headsOut C (fun _ => 1) (h₀ * R) = h₀ := by
      simp only [headsOut, Matrix.one_mul]
      rw [← Matrix.mul_sum, ← hSdef, Matrix.mul_assoc, hRS, Matrix.mul_one]
    have e2 : pairHeadsDot Γ C Γd Cd (fun _ => 1) (tangentRMS Z (h₀ * R)) (h₀ * R)
        = Matrix.of fun t => h₀ t ᵥ* Z' - quadP Z (h₀ t ᵥ* R) • h₀ t := by
      have e3 : pairHeadsDot Γ C Γd Cd (fun _ => 1) (tangentRMS Z (h₀ * R)) (h₀ * R)
          = tangentRMS Z (h₀ * R) * S + h₀ * R * Sd := by
        simp only [pairHeadsDot, weightDot_one_P, Matrix.one_mul, Matrix.zero_mul, zero_add]
        rw [Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.mul_sum, ← hSdef, ← hSd]
      rw [e3]
      funext t
      show (tangentRMS Z (h₀ * R) * S) t + (h₀ * R * Sd) t = _
      rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, tangentRMS_row_P,
        Matrix.mul_apply_eq_vecMul h₀ R]
      show tanP Z (h₀ t ᵥ* R) ᵥ* S + (h₀ t ᵥ* R) ᵥ* Sd = h₀ t ᵥ* Z' - quadP Z (h₀ t ᵥ* R) • h₀ t
      have e4 : h₀ t ᵥ* Z' = (h₀ t ᵥ* R) ᵥ* (Z * S) + (h₀ t ᵥ* R) ᵥ* Sd := by
        rw [← vecMul_add, ← hZ', vecMul_vecMul, ← Matrix.mul_assoc, hRS, Matrix.one_mul]
      have e5 : (h₀ t ᵥ* R) ᵥ* S = h₀ t := by rw [vecMul_vecMul, hRS, vecMul_one]
      rw [e4, tanP, sub_vecMul, smul_vecMul, e5, vecMul_vecMul _ Z S]
      abel
    unfold pairHeadsLHS at h1
    rw [e1, e2] at h1
    exact h1
  -- the derivative of the later network is injective on a dense set
  obtain ⟨U, -, hUd, hU⟩ := exists_open_dense_injective_fderiv_suffix_rmsNorm A θ hε hχ hf hθ k
  -- the products of every head, for every pair of a token `t₂` and another token `t₁` that it sees
  have hprod : ∀ (t₁ t₂ : T), t₁ ≠ t₂ → sees t₂ t₁ → ∀ i₀, Z ∈ antisymmetric d ∧
      Γd i₀ t₂ t₁ = -(Z * Γ i₀ t₂ t₁) - Γ i₀ t₂ t₁ * Zᵀ ∧
      Cd i₀ = -(Z * C i₀) + C i₀ * Z' := by
    intro t₁ t₂ h12 hs i₀
    -- for small `τ` the matrix `S - τ C_{i₀}` is invertible
    obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ τ : ℝ, |τ| < δ → IsUnit (S - τ • C i₀).det := by
      have hcont : Continuous fun τ : ℝ => (S - τ • C i₀).det :=
        (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
      have h0 : (fun τ : ℝ => (S - τ • C i₀).det) 0 ≠ 0 := by
        simp only [zero_smul, sub_zero]
        exact hS.ne_zero
      obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1
        (hcont.continuousAt.eventually_ne h0)
      exact ⟨δ, hδ, fun τ hτ => isUnit_iff_ne_zero.2
        (h1 (by rw [Real.dist_eq, sub_zero]; exact hτ))⟩
    refine products_of_row_P (Γ₀ := Γ i₀ t₂ t₂) (Γd₀ := Γd i₀ t₂ t₂)
      (hΓ i₀ t₂ t₁ h12.symm hs) (hC i₀) hSR hZ' hδ fun τ hτ => ?_
    -- both sides are continuous in the rows `a`, `b`
    have ha : Continuous fun n : Matrix T d ℝ => n t₁ := continuous_apply (A := fun _ => d → ℝ) t₁
    have hb : Continuous fun n : Matrix T d ℝ => n t₂ := continuous_apply (A := fun _ => d → ℝ) t₂
    have hta := (continuous_tanP Z).comp ha
    have htb := (continuous_tanP Z).comp hb
    have hw := (ha.sub hb).matrix_vecMul (continuous_const (y := C i₀))
    have hsc : Continuous fun n : Matrix T d ℝ =>
        scoreP Z (Γ i₀ t₂ t₁) (Γd i₀ t₂ t₁) (Γ i₀ t₂ t₂) (Γd i₀ t₂ t₂) (n t₁) (n t₂) :=
      ((((htb.matrix_vecMul continuous_const).dotProduct ha).add
        ((hb.matrix_vecMul continuous_const).dotProduct hta)).add
          ((hb.matrix_vecMul continuous_const).dotProduct ha)).sub
        ((((htb.matrix_vecMul continuous_const).dotProduct hb).add
          ((hb.matrix_vecMul continuous_const).dotProduct htb)).add
            ((hb.matrix_vecMul continuous_const).dotProduct hb))
    have hout := (hb.matrix_vecMul (continuous_const (y := S))).add (hw.const_smul τ)
    have hdense := dense_preimage_headsOut_movesP (T := T) C h12 i₀ τ (hSdef ▸ hRS)
      (hSdef ▸ hδS τ hτ) hUd
    have hEq : ∀ n : Matrix T d ℝ, _ := fun n => congrFun (Continuous.ext_on hdense
      (f := fun n : Matrix T d ℝ =>
        tanP Z (n t₂) ᵥ* S + n t₂ ᵥ* Sd
          + τ • ((tanP Z (n t₁) - tanP Z (n t₂)) ᵥ* C i₀ + (n t₁ - n t₂) ᵥ* Cd i₀)
          + (τ * (1 - τ) * scoreP Z (Γ i₀ t₂ t₁) (Γd i₀ t₂ t₁) (Γ i₀ t₂ t₂) (Γd i₀ t₂ t₂)
            (n t₁) (n t₂)) • ((n t₁ - n t₂) ᵥ* C i₀))
      (g := fun n : Matrix T d ℝ =>
        (n t₂ ᵥ* S + τ • ((n t₁ - n t₂) ᵥ* C i₀)) ᵥ* Z'
          - quadP Z ((n t₂ ᵥ* S + τ • ((n t₁ - n t₂) ᵥ* C i₀)) ᵥ* R)
            • (n t₂ ᵥ* S + τ • ((n t₁ - n t₂) ᵥ* C i₀))) ?_ ?_ ?_) n
    · intro a b
      -- the matrix with the rows `a` and `b`
      have h1 := hEq (Function.update (fun _ => a) t₂ b : T → d → ℝ)
      rw [Function.update_self, Function.update_of_ne h12] at h1
      exact h1
    · refine (((htb.matrix_vecMul continuous_const).add (hb.matrix_vecMul continuous_const)).add
        ((((hta.sub htb).matrix_vecMul continuous_const).add
          ((ha.sub hb).matrix_vecMul continuous_const)).const_smul τ)).add
        ((continuous_const.fun_mul hsc).smul hw)
    · exact (hout.matrix_vecMul continuous_const).sub
        (((continuous_quadP Z).comp (hout.matrix_vecMul continuous_const)).smul hout)
    · -- on the dense set: subtract `hV` at the output
      intro n hn
      have h1 := h n (movesP t₁ t₂ i₀ τ) (fun i t => moveP_sum t₁ t₂ _ t)
        (fun i t s hts => moveP_mask hrefl hs _ hts)
      unfold pairHeadsLHS at h1
      have h2 := hU _ hn (add_right_cancel (h1.trans (hV _).symm))
      have h3 := congrFun h2 t₂
      rw [headsDot_movesP_row, scoreDot_sub_P, tangentRMS_row_P, tangentRMS_row_P, ← hSdef,
        ← hSd] at h3
      refine h3.trans ?_
      show headsOut C (movesP t₁ t₂ i₀ τ) n t₂ ᵥ* Z'
        - quadP Z (headsOut C (movesP t₁ t₂ i₀ τ) n t₂ ᵥ* R)
          • headsOut C (movesP t₁ t₂ i₀ τ) n t₂ = _
      rw [headsOut_movesP_row, ← hSdef]
  obtain ⟨i₁⟩ := ‹Nonempty H›
  have hZ := (hprod t₁ t₂ h12 hs i₁).1
  refine ⟨hZ, Z', fun i t s hts hsee => (hprod s t hts.symm hsee i).2.1,
    fun i => (hprod t₁ t₂ h12 hs i).2.2, fun h₀ => ?_⟩
  -- `c = 0`, so `hV` is the identity (16) with `Z'`
  have hq : ∀ v : d → ℝ, quadP Z v = 0 := fun v => by
    have h1 : (v ᵥ* Z) ⬝ᵥ v = -((v ᵥ* Z) ⬝ᵥ v) := by
      have h2 : Zᵀ = -Z := hZ
      calc (v ᵥ* Z) ⬝ᵥ v = v ⬝ᵥ (Z *ᵥ v) := (dotProduct_mulVec _ _ _).symm
        _ = v ⬝ᵥ (v ᵥ* Zᵀ) := by rw [vecMul_transpose]
        _ = -((v ᵥ* Z) ⬝ᵥ v) := by rw [h2, vecMul_neg, dotProduct_neg, dotProduct_comm]
    unfold quadP
    rw [show (v ᵥ* Z) ⬝ᵥ v = 0 by linarith, zero_div]
  have h1 := hV h₀
  have h2 : (Matrix.of fun t => h₀ t ᵥ* Z' - quadP Z (h₀ t ᵥ* R) • h₀ t) = h₀ * Z' := by
    funext t
    rw [Matrix.mul_apply_eq_vecMul]
    show h₀ t ᵥ* Z' - quadP Z (h₀ t ᵥ* R) • h₀ t = h₀ t ᵥ* Z'
    rw [hq, zero_smul, sub_zero]
  rw [h2] at h1
  exact h1

end Skips
