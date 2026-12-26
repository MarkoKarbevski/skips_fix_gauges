import Diffusion.Basis.LayerNorm

/-!
# Theorem 5: the first layer at one timestep

Paper, Appendix B.5, Step 2 of the proof of Theorem 5. A target token `r` attends in the first layer
to itself and to text tokens, with free attention weights. In the limit of small writes the output
at `r` is `y D / √(‖y‖² + c)`, up to a constant factor, for the centered row `y = h P` of the state
`h` after the first layer, with `P = I - 𝟏 𝟏^⊤/d`, `D = P [s''] D` and `c = d ε`.

A dash marks the derivative along a direction. The state of the token depends on its attention
weights `ω_i` for one text token, and `ω'_i` for another one, in the heads `i`:

  `y = α + ∑_i ω_i Δ_i(b) + ∑_i ω'_i Δ_i(b')`,  `Δ_i(b) = (b - a) C_i`,

where `a` is what the layer reads at `r`, `b` and `b'` what it reads at the text tokens, and `C_i`
stands for `W_{V,i} W_{O,i} [g] P`.

* `NormFlat`: the derivative of `y D / √(‖y‖² + c)` vanishes.
* `score_eq_zero`: if this holds for all weights `ω` of two heads, the scores do not move.
* `normFlat_affine`: if the scores do not move, the scalar products of the rows `α`, `Δ_i(b)` do not
  change, up to a common factor.
* `exists_antisymmetric`: a map with `⟨v, f(v')⟩ + ⟨f(v), v'⟩ = 0` on a spanning set is linear and
  antisymmetric.
* `exists_rotation`: **one rotation:** the direction moves all rows of the target token by one
  antisymmetric matrix `Y`, which does not depend on the inputs, and `D` by `-Y D`.
-/

namespace Diffusion

open Matrix

variable {d o H : Type*} [Fintype d] [DecidableEq d] [Fintype o] [Fintype H] [DecidableEq H]

/-- **The derivative of a normalized row that is read through a matrix vanishes.** The row `y` moves
along `y'` and the matrix `D` along `D'`; the derivative of `y D / √(‖y‖² + c)`, multiplied by
`(‖y‖² + c)^{3/2}`, is `(‖y‖² + c) (y' D + y D') - ⟨y, y'⟩ y D`. -/
def NormFlat (c : ℝ) (D D' : Matrix d o ℝ) (y y' : d → ℝ) : Prop :=
  (y ⬝ᵥ y + c) • (y' ᵥ* D + y ᵥ* D') = (y ⬝ᵥ y') • (y ᵥ* D)

omit [Fintype o] in
/-- **A factor of degree one.** If `p(τ) (A₀ + τ A₁ + τ² A₂) = B(τ) (z₀ + τ z₁)` for all real `τ`,
with continuous functions `p > 0` and `B`, and `z₁ ≠ 0`, then `B = (l₀ + l₁ τ) p` with two numbers
`l₀` and `l₁`, and `A₀ + τ A₁ + τ² A₂ = (l₀ + l₁ τ) (z₀ + τ z₁)`, one coefficient after another. -/
private theorem exists_factor {p B : ℝ → ℝ} (hp : Continuous p) (hB : Continuous B)
    (hp0 : ∀ τ, 0 < p τ) {A₀ A₁ A₂ z₀ z₁ : o → ℝ} (hz : z₁ ≠ 0)
    (h : ∀ τ, p τ • (A₀ + τ • A₁ + τ ^ 2 • A₂) = B τ • (z₀ + τ • z₁)) :
    ∃ l₀ l₁ : ℝ, (∀ τ, B τ = (l₀ + l₁ * τ) * p τ) ∧ A₀ = l₀ • z₀ ∧ A₁ = l₀ • z₁ + l₁ • z₀
      ∧ A₂ = l₁ • z₁ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
  rw [Pi.zero_apply] at hk
  have h' : ∀ τ j, p τ * (A₀ j + τ * A₁ j + τ ^ 2 * A₂ j) = B τ * (z₀ j + τ * z₁ j) :=
    fun τ j => congrFun (h τ) j
  -- at the root `τ₀` of the coordinate `k` of the right side the left side vanishes
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, z₀ k = -(τ₀ * z₁ k) := ⟨-z₀ k / z₁ k, by field_simp⟩
  have hA : A₀ k + τ₀ * A₁ k + τ₀ ^ 2 * A₂ k = 0 := by
    have a := h' τ₀ k
    rw [hτ₀, neg_add_cancel, mul_zero] at a
    exact (mul_eq_zero.1 a).resolve_left (hp0 τ₀).ne'
  -- so the coordinate `k` of the left side has the factor `z₀ k + τ z₁ k`
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℝ, A₂ k = l₁ * z₁ k := ⟨A₂ k / z₁ k, by field_simp⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℝ, A₁ k + τ₀ * A₂ k = l₀ * z₁ k :=
    ⟨(A₁ k + τ₀ * A₂ k) / z₁ k, by field_simp⟩
  -- cancel it for `τ ≠ τ₀`; the two sides are continuous
  have hBp : B = fun τ => (l₀ + l₁ * τ) * p τ := by
    refine Continuous.ext_on (dense_compl_singleton τ₀) hB (by fun_prop) fun τ hτ => ?_
    have hτ' : (τ - τ₀) * z₁ k ≠ 0 := mul_ne_zero (sub_ne_zero.2 hτ) hk
    refine mul_right_cancel₀ hτ' ?_
    have a := h' τ k
    rw [hτ₀] at a
    linear_combination -a + p τ * hA + p τ * (τ - τ₀) * hl₀ + p τ * (τ - τ₀) * τ * hl₁
  have hBp' : ∀ τ, B τ = (l₀ + l₁ * τ) * p τ := fun τ => congrFun hBp τ
  -- cancel `p > 0`, and compare the coefficients with the values at `0`, `1` and `-1`
  have key : ∀ τ j, A₀ j + τ * A₁ j + τ ^ 2 * A₂ j = (l₀ + l₁ * τ) * (z₀ j + τ * z₁ j) := by
    intro τ j
    refine mul_left_cancel₀ (hp0 τ).ne' ?_
    rw [h' τ j, hBp' τ]
    ring
  refine ⟨l₀, l₁, hBp', funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · have a := key 0 j
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  · have a := key 1 j
    have b := key (-1) j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith
  · have a := key 0 j
    have b := key 1 j
    have c := key (-1) j
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith

omit [DecidableEq d] [Fintype o] in
/-- `‖y‖² + c > 0` for `c > 0`. -/
private theorem normSq_add_pos {c : ℝ} (hc : 0 < c) (y : d → ℝ) : 0 < y ⬝ᵥ y + c :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)) hc

omit [DecidableEq d] [Fintype o] in
/-- **The condition on a line.** If `NormFlat` holds for all `y = y₀ + τ y₁` with the derivative
`y₀' + τ y₁' + τ² y₂'`, and `y₁ D ≠ 0`, then `⟨y, y'⟩ = (l₀ + l₁ τ) (‖y‖² + c)` with two numbers
`l₀` and `l₁`, and `y' D + y D' = (l₀ + l₁ τ) y D`, one coefficient after another. -/
private theorem normFlat_line {c : ℝ} (hc : 0 < c) {D D' : Matrix d o ℝ}
    {y₀ y₁ y₀' y₁' y₂' : d → ℝ}
    (h : ∀ τ : ℝ, NormFlat c D D' (y₀ + τ • y₁) (y₀' + τ • y₁' + τ ^ 2 • y₂'))
    (hne : y₁ ᵥ* D ≠ 0) :
    ∃ l₀ l₁ : ℝ, (∀ τ : ℝ, (y₀ + τ • y₁) ⬝ᵥ (y₀' + τ • y₁' + τ ^ 2 • y₂')
        = (l₀ + l₁ * τ) * ((y₀ + τ • y₁) ⬝ᵥ (y₀ + τ • y₁) + c))
      ∧ y₀' ᵥ* D + y₀ ᵥ* D' = l₀ • (y₀ ᵥ* D)
      ∧ y₁' ᵥ* D + y₁ ᵥ* D' = l₀ • (y₁ ᵥ* D) + l₁ • (y₀ ᵥ* D)
      ∧ y₂' ᵥ* D = l₁ • (y₁ ᵥ* D) := by
  refine exists_factor (p := fun τ => (y₀ + τ • y₁) ⬝ᵥ (y₀ + τ • y₁) + c)
    (B := fun τ => (y₀ + τ • y₁) ⬝ᵥ (y₀' + τ • y₁' + τ ^ 2 • y₂'))
    (by simp only [dotProduct]; fun_prop) (by simp only [dotProduct]; fun_prop)
    (fun τ => normSq_add_pos hc _) hne fun τ => ?_
  have a := h τ
  simp only [NormFlat, add_vecMul, smul_vecMul] at a
  rw [← a]
  congr 1
  rw [smul_add]
  abel

set_option linter.unusedSectionVars false in
/-- **The scores do not move.** With one text token, head `i` gives it the weight `ω_i`, and `κ_i`
is the derivative of its score minus that of the token `r` for itself, so the derivative of `y` has
the terms `ω_i (1 - ω_i) κ_i Δ_i`. If the derivative of the output vanishes for all weights `ω`,
then `κ_i = 0`, for every head `i` for which there is another head `j` such that `Δ_i D` and `Δ_j D`
are linearly independent. -/
theorem score_eq_zero {c : ℝ} (hc : 0 < c) {D D' : Matrix d o ℝ} {α α' : d → ℝ}
    {Δ Δ' : H → d → ℝ} {κ : H → ℝ}
    (h : ∀ ω : H → ℝ, NormFlat c D D' (α + ∑ i, ω i • Δ i)
      (α' + ∑ i, ω i • Δ' i + ∑ i, (ω i * (1 - ω i) * κ i) • Δ i))
    {i j : H} (hij : i ≠ j) (hD : LinearIndependent ℝ ![Δ i ᵥ* D, Δ j ᵥ* D]) : κ i = 0 := by
  -- the weights `τ` for the head `i`, `τ t` for the head `j`, and `0` for the other heads
  have key : ∀ t : ℝ, ∃ l : ℝ, κ i = l ∧ t ^ 2 * κ j = l * t := by
    intro t
    have hsum : ∀ (f : H → ℝ → ℝ) (v : H → d → ℝ), (∀ k, f k 0 = 0) → ∀ τ : ℝ,
        ∑ k, f k ((Pi.single i τ + Pi.single j (τ * t) : H → ℝ) k) • v k
          = f i τ • v i + f j (τ * t) • v j := by
      intro f v hf τ
      rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
      · simp [hij, hij.symm]
      · rintro k - ⟨hki, hkj⟩
        simp [hki, hkj, hf]
    have hline : ∀ τ : ℝ, NormFlat c D D' (α + τ • (Δ i + t • Δ j))
        (α' + τ • (Δ' i + t • Δ' j + κ i • Δ i + (t * κ j) • Δ j)
          + τ ^ 2 • (-(κ i • Δ i + (t ^ 2 * κ j) • Δ j))) := by
      intro τ
      have a := h (Pi.single i τ + Pi.single j (τ * t))
      rw [hsum (fun _ x => x) Δ (fun _ => rfl), hsum (fun _ x => x) Δ' (fun _ => rfl),
        hsum (fun k x => x * (1 - x) * κ k) Δ (fun k => by ring)] at a
      convert a using 1
      · module
      · module
    -- the two read rows are linearly independent
    have hind := LinearIndependent.pair_iff.1 hD
    have hne : (Δ i + t • Δ j) ᵥ* D ≠ 0 := by
      intro h0
      rw [add_vecMul, smul_vecMul] at h0
      exact one_ne_zero (hind 1 t (by rw [one_smul, h0])).1
    -- the coefficient of `τ²`
    obtain ⟨-, l, -, -, -, h2⟩ := normFlat_line hc hline hne
    simp only [neg_vecMul, add_vecMul, smul_vecMul] at h2
    have a := hind (κ i + l) (t ^ 2 * κ j + l * t) (by
      linear_combination (norm := module) (-1 : ℝ) • h2)
    exact ⟨-l, by linarith [a.1], by linarith [a.2]⟩
  -- `t = 1` and `t = 2`
  obtain ⟨l, h1, h2⟩ := key 1
  obtain ⟨m, h3, h4⟩ := key 2
  linarith

set_option linter.unusedSectionVars false in
/-- **The scalar products do not change, up to a common factor.** If the derivative of the output
vanishes for all `y = α + ∑_j ω_j Δ_j` with the derivative `α' + ∑_j ω_j Δ'_j`, there is one number
`l` such that `⟨α, α'⟩ = l (‖α‖² + c)`, `⟨α, Δ'_j⟩ + ⟨Δ_j, α'⟩ = 2 l ⟨α, Δ_j⟩` and
`⟨Δ_j, Δ'_k⟩ + ⟨Δ_k, Δ'_j⟩ = 2 l ⟨Δ_j, Δ_k⟩`, and the read rows move by the factor `l`. -/
theorem normFlat_affine {J : Type*} [Fintype J] [DecidableEq J] {c : ℝ} (hc : 0 < c)
    {D D' : Matrix d o ℝ} {α α' : d → ℝ} {Δ Δ' : J → d → ℝ}
    (h : ∀ ω : J → ℝ, NormFlat c D D' (α + ∑ j, ω j • Δ j) (α' + ∑ j, ω j • Δ' j))
    (hne : ∃ j, Δ j ᵥ* D ≠ 0) :
    ∃ l : ℝ, α ⬝ᵥ α' = l * (α ⬝ᵥ α + c)
      ∧ (∀ j, α ⬝ᵥ Δ' j + Δ j ⬝ᵥ α' = 2 * l * (α ⬝ᵥ Δ j))
      ∧ (∀ j k, Δ j ⬝ᵥ Δ' k + Δ k ⬝ᵥ Δ' j = 2 * l * (Δ j ⬝ᵥ Δ k))
      ∧ α' ᵥ* D + α ᵥ* D' = l • (α ᵥ* D)
      ∧ ∀ j, Δ' j ᵥ* D + Δ j ᵥ* D' = l • (Δ j ᵥ* D) := by
  -- the sums `∑_j u_j Δ_j` and `∑_j u_j Δ'_j` as linear functions of `u`
  let W : (J → ℝ) →ₗ[ℝ] d → ℝ := Fintype.linearCombination ℝ Δ
  let W' : (J → ℝ) →ₗ[ℝ] d → ℝ := Fintype.linearCombination ℝ Δ'
  have hW : ∀ j, W (Pi.single j 1) = Δ j := fun j => by
    simp only [W, Fintype.linearCombination_apply_single, one_smul]
  have hW' : ∀ j, W' (Pi.single j 1) = Δ' j := fun j => by
    simp only [W', Fintype.linearCombination_apply_single, one_smul]
  have hp := normSq_add_pos hc α
  obtain ⟨l, hl⟩ : ∃ l : ℝ, α ⬝ᵥ α' = l * (α ⬝ᵥ α + c) :=
    ⟨α ⬝ᵥ α' / (α ⬝ᵥ α + c), (div_mul_cancel₀ _ hp.ne').symm⟩
  -- the claims for all `u` with `W u D ≠ 0`: the condition on the line `α + τ W u`
  have good : ∀ u, W u ᵥ* D ≠ 0 → α ⬝ᵥ W' u + W u ⬝ᵥ α' = 2 * l * (α ⬝ᵥ W u)
      ∧ W u ⬝ᵥ W' u = l * (W u ⬝ᵥ W u) ∧ α' ᵥ* D + α ᵥ* D' = l • (α ᵥ* D)
      ∧ W' u ᵥ* D + W u ᵥ* D' = l • (W u ᵥ* D) := by
    intro u hu
    have hline : ∀ τ : ℝ, NormFlat c D D' (α + τ • W u) (α' + τ • W' u + τ ^ 2 • (0 : d → ℝ)) := by
      intro τ
      have a := h (τ • u)
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] at a
      rw [smul_zero, add_zero]
      exact a
    obtain ⟨l₀, l₁, hB, h0, h1, h2⟩ := normFlat_line hc hline hu
    -- there is no term with `τ²`, so `l₁ = 0`; at `τ = 0` one gets `l₀ = l`
    have hl₁ : l₁ = 0 := by
      rw [zero_vecMul, eq_comm, smul_eq_zero] at h2
      exact h2.resolve_right hu
    subst hl₁
    have b0 := hB 0
    have b1 := hB 1
    have b2 := hB (-1)
    simp only [zero_smul, add_zero, smul_zero, one_smul, neg_smul, add_dotProduct, dotProduct_add,
      neg_dotProduct, dotProduct_neg, zero_mul, dotProduct_comm (W u) α] at b0 b1 b2
    have hl₀ : l₀ = l := mul_right_cancel₀ hp.ne' (b0.symm.trans hl)
    subst hl₀
    rw [zero_smul, add_zero] at h1
    refine ⟨by linarith, by linarith, h0, h1⟩
  -- a fixed `u₀` of this kind; if `u` is not of this kind, `u + u₀` and `-u + u₀` are
  obtain ⟨u₀, hu₀⟩ : ∃ u, W u ᵥ* D ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨Pi.single j 1, by rwa [hW]⟩
  have hall : ∀ u, α ⬝ᵥ W' u + W u ⬝ᵥ α' = 2 * l * (α ⬝ᵥ W u)
      ∧ W u ⬝ᵥ W' u = l * (W u ⬝ᵥ W u) ∧ W' u ᵥ* D + W u ᵥ* D' = l • (W u ᵥ* D) := by
    intro u
    by_cases hu : W u ᵥ* D = 0
    · obtain ⟨a1, a2, -, a4⟩ := good u₀ hu₀
      obtain ⟨b1, b2, -, b4⟩ := good (u + u₀) (by rwa [map_add, add_vecMul, hu, zero_add])
      obtain ⟨c1, c2, -, -⟩ := good (-u + u₀) (by
        rwa [map_add, map_neg, add_vecMul, neg_vecMul, hu, neg_zero, zero_add])
      simp only [map_add, map_neg, add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg,
        add_vecMul, smul_add] at b1 b2 b4 c1 c2
      refine ⟨by linarith, by linarith, ?_⟩
      linear_combination (norm := module) b4 - a4
    · obtain ⟨a1, a2, -, a4⟩ := good u hu
      exact ⟨a1, a2, a4⟩
  -- insert the unit vectors, and for the scalar products the sum of two unit vectors
  refine ⟨l, hl, fun j => ?_, fun j k => ?_, (good u₀ hu₀).2.2.1, fun j => ?_⟩
  · have a := (hall (Pi.single j 1)).1
    rwa [hW, hW'] at a
  · have a := (hall (Pi.single j 1)).2.1
    have b := (hall (Pi.single k 1)).2.1
    have e := (hall (Pi.single j 1 + Pi.single k 1)).2.1
    simp only [map_add, hW, hW', add_dotProduct, dotProduct_add, dotProduct_comm (Δ k) (Δ j)]
      at a b e
    linarith
  · have a := (hall (Pi.single j 1)).2.2
    rwa [hW, hW'] at a

omit [DecidableEq d] in
/-- **Linear and antisymmetric:** let the rows `v_i` span the image of a symmetric projection `Q`,
let the rows `w_i` lie in it, and let `⟨v_i, w_j⟩ + ⟨v_j, w_i⟩ = 0` for all `i` and `j`. Then `w_i =
v_i Y` with one antisymmetric matrix `Y = Q Y = Y Q`. -/
theorem exists_antisymmetric {ι : Type*} {Q : Matrix d d ℝ} (hQ : Qᵀ = Q) (hQ2 : Q * Q = Q)
    {v w : ι → d → ℝ} (hv : ∀ i, v i ᵥ* Q = v i) (hw : ∀ i, w i ᵥ* Q = w i)
    (hspan : ∀ z : d → ℝ, z ᵥ* Q ∈ Submodule.span ℝ (Set.range v))
    (h : ∀ i j, v i ⬝ᵥ w j + v j ⬝ᵥ w i = 0) :
    ∃ Y : Matrix d d ℝ, Yᵀ = -Y ∧ Q * Y = Y ∧ Y * Q = Y ∧ ∀ i, w i = v i ᵥ* Y := by
  classical
  -- `⟨z Q, z'⟩ = ⟨z, z' Q⟩`
  have hsymm : ∀ z z' : d → ℝ, (z ᵥ* Q) ⬝ᵥ z' = z ⬝ᵥ (z' ᵥ* Q) := fun z z' => by
    rw [← dotProduct_mulVec, ← vecMul_transpose, hQ]
  let V : (ι →₀ ℝ) →ₗ[ℝ] d → ℝ := Finsupp.linearCombination ℝ v
  let W : (ι →₀ ℝ) →ₗ[ℝ] d → ℝ := Finsupp.linearCombination ℝ w
  have hV1 : ∀ i, V (Finsupp.single i 1) = v i := fun i => by simp [V]
  have hW1 : ∀ i, W (Finsupp.single i 1) = w i := fun i => by simp [W]
  -- the relation for all combinations of the rows
  have hVW : ∀ a b, V a ⬝ᵥ W b + V b ⬝ᵥ W a = 0 := by
    intro a b
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ =>
      simp only [map_add, add_dotProduct, dotProduct_add]
      linarith
    | single i r =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ =>
        simp only [map_add, add_dotProduct, dotProduct_add]
        linarith
      | single j t =>
        simp only [V, W, Finsupp.linearCombination_single, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        linear_combination r * t * h i j
  have hWQ : ∀ a, W a ᵥ* Q = W a := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => rw [map_add, add_vecMul, h₁, h₂]
    | single i r => simp only [W, Finsupp.linearCombination_single, smul_vecMul, hw]
  have hsurj : ∀ z : d → ℝ, ∃ a, V a = z ᵥ* Q := fun z =>
    (Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan z)).imp fun a ha => ha
  -- a combination of the `v_i` that vanishes gives a combination of the `w_i` that vanishes
  have hker : LinearMap.ker V ≤ LinearMap.ker W := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    obtain ⟨b, hb⟩ := hsurj (W a)
    have e := hVW b a
    rw [ha, zero_dotProduct, add_zero, hb, hWQ] at e
    exact dotProduct_self_eq_zero.1 e
  -- so there is a linear function `f` with `f (V a) = W a`
  obtain ⟨f, hf⟩ : ∃ f : (d → ℝ) →ₗ[ℝ] d → ℝ, ∀ a, f (V a) = W a := by
    obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective V.rangeRestrict
      V.range_rangeRestrict
    obtain ⟨f, hf⟩ := LinearMap.exists_extend (W ∘ₗ g)
    refine ⟨f, fun a => ?_⟩
    have e1 : f (V a) = W (g (V.rangeRestrict a)) := LinearMap.congr_fun hf (V.rangeRestrict a)
    have e2 : V (g (V.rangeRestrict a)) = V a :=
      congrArg Subtype.val (LinearMap.congr_fun hg (V.rangeRestrict a))
    rw [e1, ← sub_eq_zero, ← map_sub]
    exact hker (by rw [LinearMap.mem_ker, map_sub, e2, sub_self])
  -- the matrix of `z ↦ f (z Q)`
  have hF : ∀ z, z ᵥ* (LinearMap.toMatrix' f)ᵀ = f z := fun z => by
    rw [vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hY : ∀ z, z ᵥ* (Q * (LinearMap.toMatrix' f)ᵀ) = f (z ᵥ* Q) := fun z => by
    rw [← vecMul_vecMul, hF]
  have hfQ : ∀ z, f (z ᵥ* Q) ᵥ* Q = f (z ᵥ* Q) := fun z => by
    obtain ⟨a, ha⟩ := hsurj z
    rw [← ha, hf, hWQ]
  refine ⟨Q * (LinearMap.toMatrix' f)ᵀ, ?_, ?_, ?_, fun i => ?_⟩
  · -- `⟨z Y, z'⟩ + ⟨z' Y, z⟩ = 0`
    have e : ∀ z z' : d → ℝ, f (z ᵥ* Q) ⬝ᵥ z' + f (z' ᵥ* Q) ⬝ᵥ z = 0 := by
      intro z z'
      obtain ⟨a, ha⟩ := hsurj z
      obtain ⟨b, hb⟩ := hsurj z'
      rw [← hfQ z, ← hfQ z', hsymm, hsymm, ← ha, ← hb, hf, hf, dotProduct_comm, add_comm,
        dotProduct_comm (W b)]
      exact hVW a b
    ext i j
    have a := e (Pi.single j 1) (Pi.single i 1)
    rw [← hY, ← hY, single_one_vecMul, single_one_vecMul, dotProduct_single_one,
      dotProduct_single_one] at a
    exact eq_neg_of_add_eq_zero_left a
  · rw [← Matrix.mul_assoc, hQ2]
  · refine ext_of_single_vecMul fun i => ?_
    rw [← vecMul_vecMul, hY, hfQ]
  · rw [hY, hv, ← hV1, hf, hW1]

/-- `P = I - 𝟏 𝟏^⊤/d` is symmetric. -/
private theorem centering_transpose : (centering d)ᵀ = centering d := by
  rw [centering, transpose_sub, transpose_smul, transpose_one]
  rfl

/-- `P P = P`. -/
private theorem centering_mul_self : centering d * centering d = centering d := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact Subsingleton.elim _ _
  · have hd0 : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    -- the square of the all-ones matrix is `d` times this matrix
    have h1 : (Matrix.of fun _ _ => 1 : Matrix d d ℝ) * (Matrix.of fun _ _ => 1)
        = (Fintype.card d : ℝ) • Matrix.of fun _ _ => 1 := by
      ext i j
      simp [Matrix.mul_apply]
    rw [centering, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hd0, mul_one, sub_self, sub_zero]

omit [DecidableEq d] in
/-- If the set `S` spans the rows `z Q`, and `r M = 0` for all rows `r` in `S`, then `Q M = 0`. -/
private theorem mul_eq_zero_of_span {n : Type*} {Q : Matrix d d ℝ} {S : Set (d → ℝ)}
    (hS : ∀ z : d → ℝ, z ᵥ* Q ∈ Submodule.span ℝ S) {M : Matrix d n ℝ}
    (h : ∀ r ∈ S, r ᵥ* M = 0) : Q * M = 0 := by
  classical
  have h1 : ∀ r ∈ Submodule.span ℝ S, r ᵥ* M = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr => exact h r hr
    | zero => exact zero_vecMul _
    | add r r' _ _ hr hr' => rw [add_vecMul, hr, hr', add_zero]
    | smul t r _ hr => rw [smul_vecMul, hr, smul_zero]
  refine ext_of_single_vecMul fun i => ?_
  rw [← vecMul_vecMul, h1 _ (hS _), vecMul_zero]

/-- **One rotation for one input of the target token,** with the rows `α`, `Δ_i(e)` of
`exists_rotation` and any symmetric projection `Q` in the place of `P`. -/
private theorem exists_rotation_at {E : Type*} {c : ℝ} (hc : 0 < c) {Q : Matrix d d ℝ}
    (hQ : Qᵀ = Q) (hQ2 : Q * Q = Q) {D D' : Matrix d o ℝ} (hD : Q * D = D) (hD' : Q * D' = D')
    (hD0 : D ≠ 0) {α α' : d → ℝ} {Δ Δ' : E → H → d → ℝ} (hα : α ᵥ* Q = α) (hα' : α' ᵥ* Q = α')
    (hΔ : ∀ e i, Δ e i ᵥ* Q = Δ e i) (hΔ' : ∀ e i, Δ' e i ᵥ* Q = Δ' e i)
    (h : ∀ e₁ e₂ (ω₁ ω₂ : H → ℝ), NormFlat c D D'
      (α + ∑ i, ω₁ i • Δ e₁ i + ∑ i, ω₂ i • Δ e₂ i)
      (α' + ∑ i, ω₁ i • Δ' e₁ i + ∑ i, ω₂ i • Δ' e₂ i))
    (hspan : ∀ z : d → ℝ, z ᵥ* Q ∈ Submodule.span ℝ
      {r | ∃ e i, (∃ j, Δ e j ᵥ* D ≠ 0) ∧ r = Δ e i}) :
    ∃ Y : Matrix d d ℝ, Yᵀ = -Y ∧ Q * Y = Y ∧ Y * Q = Y ∧ D' = -(Y * D) ∧ α' = α ᵥ* Y
      ∧ ∀ e i, Δ' e i = Δ e i ᵥ* Y := by
  -- some `e₀` is visible behind `D`, since `D = Q D` is not zero
  obtain ⟨e₀, he₀⟩ : ∃ e, ∃ j, Δ e j ᵥ* D ≠ 0 := by
    by_contra hne
    refine hD0 (hD.symm.trans (mul_eq_zero_of_span hspan ?_))
    rintro r ⟨e, i, he, -⟩
    exact absurd ⟨e, he⟩ hne
  -- `normFlat_affine` for a visible `e₁` and any `e₂`, with one number `l` for all of them
  have hp := normSq_add_pos hc α
  obtain ⟨l, hl⟩ : ∃ l : ℝ, α ⬝ᵥ α' = l * (α ⬝ᵥ α + c) :=
    ⟨α ⬝ᵥ α' / (α ⬝ᵥ α + c), (div_mul_cancel₀ _ hp.ne').symm⟩
  have key : ∀ e₁, (∃ j, Δ e₁ j ᵥ* D ≠ 0) → ∀ e₂,
      (∀ j, α ⬝ᵥ Δ' e₂ j + Δ e₂ j ⬝ᵥ α' = 2 * l * (α ⬝ᵥ Δ e₂ j))
      ∧ (∀ i j, Δ e₁ i ⬝ᵥ Δ' e₂ j + Δ e₂ j ⬝ᵥ Δ' e₁ i = 2 * l * (Δ e₁ i ⬝ᵥ Δ e₂ j))
      ∧ ∀ j, Δ' e₂ j ᵥ* D + Δ e₂ j ᵥ* D' = l • (Δ e₂ j ᵥ* D) := by
    rintro e₁ ⟨j₁, hj₁⟩ e₂
    obtain ⟨m, h1, h2, h3, -, h5⟩ := normFlat_affine (J := H ⊕ H) hc (D := D) (D' := D') (α := α)
      (α' := α') (Δ := Sum.elim (Δ e₁) (Δ e₂)) (Δ' := Sum.elim (Δ' e₁) (Δ' e₂)) (fun ω => by
        simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
          using h e₁ e₂ (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)))
      ⟨Sum.inl j₁, hj₁⟩
    obtain rfl : m = l := mul_right_cancel₀ hp.ne' (h1.symm.trans hl)
    exact ⟨fun j => h2 (Sum.inr j), fun i j => h3 (Sum.inl i) (Sum.inr j),
      fun j => h5 (Sum.inr j)⟩
  -- the visible rows, and the antisymmetric matrix for them
  let ι := {q : E × H // ∃ j, Δ q.1 j ᵥ* D ≠ 0}
  have hS : {r | ∃ e i, (∃ j, Δ e j ᵥ* D ≠ 0) ∧ r = Δ e i}
      = Set.range fun q : ι => Δ q.1.1 q.1.2 := by
    ext r
    constructor
    · rintro ⟨e, i, he, rfl⟩
      exact ⟨⟨(e, i), he⟩, rfl⟩
    · rintro ⟨⟨⟨e, i⟩, he⟩, rfl⟩
      exact ⟨e, i, he, rfl⟩
  rw [hS] at hspan
  obtain ⟨Y, hY, hQY, hYQ, hf⟩ := exists_antisymmetric hQ hQ2
    (v := fun q : ι => Δ q.1.1 q.1.2) (w := fun q : ι => Δ' q.1.1 q.1.2 - l • Δ q.1.1 q.1.2)
    (fun q => hΔ _ _) (fun q => by rw [sub_vecMul, smul_vecMul, hΔ, hΔ']) hspan (fun q q' => by
      have a := (key q.1.1 q.2 q'.1.1).2.1 q.1.2 q'.1.2
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (Δ q'.1.1 q'.1.2) (Δ q.1.1 q.1.2)]
      linarith)
  -- `⟨z, z' Y⟩ = -⟨z Y, z'⟩`
  have hanti : ∀ z z' : d → ℝ, z ⬝ᵥ (z' ᵥ* Y) = -((z ᵥ* Y) ⬝ᵥ z') := fun z z' => by
    rw [← dotProduct_mulVec, ← vecMul_transpose, hY, vecMul_neg, dotProduct_neg, neg_neg]
  -- a row `r = r Q` that is orthogonal to all visible rows is zero
  have hnon : ∀ r : d → ℝ, r ᵥ* Q = r → (∀ q : ι, Δ q.1.1 q.1.2 ⬝ᵥ r = 0) → r = 0 := by
    intro r hr h0
    have a := mul_eq_zero_of_span hspan (M := Matrix.of fun i (_ : Unit) => r i) (by
      rintro _ ⟨q, rfl⟩
      exact funext fun _ => h0 q)
    refine dotProduct_self_eq_zero.1 ?_
    have b := congrFun (congrArg (fun M => r ᵥ* M) a) ()
    simp only [← vecMul_vecMul, hr, vecMul_zero] at b
    exact b
  -- so `Y` moves all rows `Δ_i(e)`, and also `α`, up to the number `l`
  have hΔY : ∀ e i, Δ' e i - l • Δ e i = Δ e i ᵥ* Y := by
    intro e i
    refine sub_eq_zero.1 (hnon _ ?_ fun q => ?_)
    · rw [sub_vecMul, sub_vecMul, smul_vecMul, hΔ, hΔ', vecMul_vecMul, hYQ]
    · have a := (key q.1.1 q.2 e).2.1 q.1.2 i
      have b := congrArg (fun z => Δ e i ⬝ᵥ z) (hf q)
      simp only [hanti, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (Δ e i) (Δ q.1.1 q.1.2)] at b
      rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm _ (Δ e i ᵥ* Y)]
      linarith
  have hαY : α' - l • α = α ᵥ* Y := by
    refine sub_eq_zero.1 (hnon _ ?_ fun q => ?_)
    · rw [sub_vecMul, sub_vecMul, smul_vecMul, hα, hα', vecMul_vecMul, hYQ]
    · have a := (key q.1.1 q.2 q.1.1).1 q.1.2
      have b := congrArg (fun z => α ⬝ᵥ z) (hf q)
      simp only [hanti, dotProduct_sub, dotProduct_smul, smul_eq_mul] at b
      rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm _ (α ᵥ* Y), dotProduct_comm _ α]
      linarith
  -- `⟨α, α Y⟩ = 0`, so `⟨α, α'⟩ = l ‖α‖²`, and `l = 0`
  have hl0 : l = 0 := by
    have a := hanti α α
    have b := congrArg (fun z => α ⬝ᵥ z) hαY
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at b
    rw [dotProduct_comm (α ᵥ* Y)] at a
    have e : l * c = 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_right hc.ne'
  subst hl0
  simp only [zero_smul, sub_zero] at hΔY hαY
  refine ⟨Y, hY, hQY, hYQ, ?_, hαY, hΔY⟩
  -- `Δ_i(e) (Y D + D') = 0` for all rows
  have a := mul_eq_zero_of_span hspan (M := Y * D + D') (by
    rintro _ ⟨q, rfl⟩
    have b := (key e₀ he₀ q.1.1).2.2 q.1.2
    rw [zero_smul, hΔY] at b
    simp only [vecMul_add, ← vecMul_vecMul]
    exact b)
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hQY, hD'] at a
  exact eq_neg_of_add_eq_zero_right a

/-- **One rotation.** At one timestep, let `x` be the inputs of the target token, with the embedded
centered row `y₀(x)` and the row `a(x)` that the first layer reads, and let `e` be the inputs of a
text token, with the row `b(e)` that the layer reads. Let the derivative of the output vanish for
all inputs of the target token and of two text tokens, and for all attention weights `ω₁`, `ω₂` of
the heads for the two text tokens; the scores do not move. For every `x`, let the rows `(b(e) -
a(x)) C_i` span the centered rows, already for those `e` whose rows are not all invisible behind
`D`, and let the rows `(b(e) - b(e')) C_i` span them as well. Then there is one antisymmetric matrix
`Y = P Y P`, the same for all inputs, such that all rows of the state move by `Y`, and `D` moves
along `-Y D`. -/
theorem exists_rotation {X E : Type*} [Nonempty X] {c : ℝ} (hc : 0 < c) (y₀ y₀' a a' : X → d → ℝ)
    (b b' : E → d → ℝ) (C C' : H → Matrix d d ℝ) (D D' : Matrix d o ℝ)
    (hy₀ : ∀ x, y₀ x ᵥ* centering d = y₀ x) (hy₀' : ∀ x, y₀' x ᵥ* centering d = y₀' x)
    (hC : ∀ i, C i * centering d = C i) (hC' : ∀ i, C' i * centering d = C' i)
    (hD : centering d * D = D) (hD' : centering d * D' = D') (hD0 : D ≠ 0)
    (h : ∀ x e₁ e₂ (ω₁ ω₂ : H → ℝ), NormFlat c D D'
      (y₀ x + a x ᵥ* ∑ i, C i + ∑ i, ω₁ i • ((b e₁ - a x) ᵥ* C i)
        + ∑ i, ω₂ i • ((b e₂ - a x) ᵥ* C i))
      (y₀' x + a' x ᵥ* ∑ i, C i + a x ᵥ* ∑ i, C' i
        + ∑ i, ω₁ i • ((b' e₁ - a' x) ᵥ* C i + (b e₁ - a x) ᵥ* C' i)
        + ∑ i, ω₂ i • ((b' e₂ - a' x) ᵥ* C i + (b e₂ - a x) ᵥ* C' i)))
    (hspan₁ : ∀ x (z : d → ℝ), z ᵥ* centering d ∈ Submodule.span ℝ
      {r | ∃ e i, (∃ j, ((b e - a x) ᵥ* C j) ᵥ* D ≠ 0) ∧ r = (b e - a x) ᵥ* C i})
    (hspan₂ : ∀ z : d → ℝ, z ᵥ* centering d
      ∈ Submodule.span ℝ {r | ∃ e e' i, r = (b e - b e') ᵥ* C i}) :
    ∃ Y : Matrix d d ℝ, Yᵀ = -Y ∧ centering d * Y = Y ∧ Y * centering d = Y ∧ D' = -(Y * D)
      ∧ (∀ x, y₀' x + a' x ᵥ* ∑ i, C i + a x ᵥ* ∑ i, C' i = (y₀ x + a x ᵥ* ∑ i, C i) ᵥ* Y)
      ∧ ∀ x e i, (b' e - a' x) ᵥ* C i + (b e - a x) ᵥ* C' i = ((b e - a x) ᵥ* C i) ᵥ* Y := by
  have hS : (∑ i, C i) * centering d = ∑ i, C i := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hC i
  have hS' : (∑ i, C' i) * centering d = ∑ i, C' i := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hC' i
  -- a matrix `Y x` for every input `x` of the target token
  choose Y hY hPY hYP hDY hαY hΔY using fun x => exists_rotation_at hc centering_transpose
    centering_mul_self hD hD' hD0 (α := y₀ x + a x ᵥ* ∑ i, C i)
    (α' := y₀' x + a' x ᵥ* ∑ i, C i + a x ᵥ* ∑ i, C' i) (Δ := fun e i => (b e - a x) ᵥ* C i)
    (Δ' := fun e i => (b' e - a' x) ᵥ* C i + (b e - a x) ᵥ* C' i)
    (by rw [add_vecMul, hy₀, vecMul_vecMul, hS])
    (by rw [add_vecMul, add_vecMul, hy₀', vecMul_vecMul, vecMul_vecMul, hS, hS'])
    (fun e i => by rw [vecMul_vecMul, hC])
    (fun e i => by rw [add_vecMul, vecMul_vecMul, vecMul_vecMul, hC, hC'])
    (h x) (hspan₁ x)
  -- the differences of the rows of two text tokens do not depend on `x`, so `Y x` does not either
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hx : ∀ x, Y x = Y x₀ := by
    intro x
    have e := mul_eq_zero_of_span hspan₂ (M := Y x - Y x₀) (by
      rintro _ ⟨e, e', i, rfl⟩
      have h1 := hΔY x e i
      have h2 := hΔY x e' i
      have h3 := hΔY x₀ e i
      have h4 := hΔY x₀ e' i
      simp only [sub_vecMul, vecMul_sub] at h1 h2 h3 h4 ⊢
      linear_combination (norm := module) h3 - h4 - h1 + h2)
    rwa [Matrix.mul_sub, hPY, hPY, sub_eq_zero] at e
  refine ⟨Y x₀, hY x₀, hPY x₀, hYP x₀, hDY x₀, fun x => ?_, fun x e i => ?_⟩
  · rw [hαY x, hx x]
  · rw [hΔY x e i, hx x]

end Diffusion
