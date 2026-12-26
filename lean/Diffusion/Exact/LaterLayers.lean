import Diffusion.Design.Ops
import Diffusion.Exact.OneTimestep
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Theorem 5: the later layers

Paper, Appendix B.5, Step 1 of the proof of Theorem 5. In the limit of small writes a layer after
the first one adds the derivative of its output to the derivative of the state `h` of the target
token, and the layer reads `N(h P)`, with free numbers for the hidden units and the attention
weights. The condition `NormFlat` then holds for the part of the derivative that depends on these
numbers, for all states.

Here `n(h) = N(h P)` is `lnRow ε h`, `P = centering d`, the matrix `D` is `P [s''] D`, and the
constant is `d ε`. For a hidden unit, `q`, `e` and `a` stand for the gate column `c_j ⊙ s'`, the
value column `e_j ⊙ s'` and the output row `a_j ⊙ g'`, and `z` is the free number `1/(1 + e^{-n
q})`.

* `unit_flat`: "*Hidden units*", at one timestep: the gate column does not move, and the value
  column and the output row move by opposite factors, up to what LayerNorm removes.
* `units_two_timesteps`: the comparison of the timesteps: rescalings of `s'` and `g'`, and one of
  each hidden unit.
* `heads_flat`: "*Heads*", at one timestep, for a token `q` that the target token attends to.
* `eq_zero_of_heads`: the comparison of the timesteps: the matrix `W_V W_O` of a head does not move.
-/

namespace Diffusion

open Matrix

variable {d o H : Type*} [Fintype d] [DecidableEq d] [Fintype o] [Fintype H] [DecidableEq H]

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

/-- `P v = v P` for the symmetric matrix `P`. -/
private theorem centering_mulVec (v : d → ℝ) : centering d *ᵥ v = v ᵥ* centering d := by
  rw [← vecMul_transpose, centering_transpose]

/-- `⟨x P, v⟩ = ⟨x, P v⟩`. -/
private theorem vecMul_centering_dotProduct (x v : d → ℝ) :
    (x ᵥ* centering d) ⬝ᵥ v = x ⬝ᵥ (centering d *ᵥ v) :=
  (dotProduct_mulVec _ _ _).symm

/-- `⟨x P, v P⟩ = ⟨x P, v⟩`. -/
private theorem vecMul_centering_dotProduct_vecMul (x v : d → ℝ) :
    (x ᵥ* centering d) ⬝ᵥ (v ᵥ* centering d) = (x ᵥ* centering d) ⬝ᵥ v := by
  rw [vecMul_centering_dotProduct, vecMul_centering_dotProduct, centering_mulVec,
    centering_mulVec, vecMul_vecMul, centering_mul_self]

/-- The entries of `x P`: the mean is subtracted. -/
private theorem vecMul_centering_apply (x : d → ℝ) (j : d) :
    (x ᵥ* centering d) j = x j - (∑ i, x i) / (Fintype.card d : ℝ) := by
  rw [centering, vecMul_sub, vecMul_one, vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_inv_mul]
  simp [vecMul, dotProduct]

/-- `P v = 0` says that all entries of `v` are equal. -/
private theorem eq_of_centering_mulVec {v : d → ℝ} (h : centering d *ᵥ v = 0) (i j : d) :
    v i = v j := by
  have h1 : ∀ i, v i = (∑ i, v i) / (Fintype.card d : ℝ) := fun i => by
    have a := congrFun h i
    rwa [centering_mulVec, vecMul_centering_apply, Pi.zero_apply, sub_eq_zero] at a
  rw [h1 i, ← h1 j]

/-- **LayerNorm of one row** is a positive multiple of the centered row. -/
private theorem lnRow_eq_smul {ε : ℝ} (hε : 0 < ε) (x : d → ℝ) :
    ∃ r : ℝ, 0 < r ∧ lnRow ε x = r • (x ᵥ* centering d) := by
  have h1 : (fun j => x j - (∑ i, x i) / (Fintype.card d : ℝ)) = x ᵥ* centering d :=
    funext fun j => (vecMul_centering_apply x j).symm
  refine ⟨(Real.sqrt (((x ᵥ* centering d) ⬝ᵥ (x ᵥ* centering d)) / (Fintype.card d : ℝ) + ε))⁻¹,
    inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (div_nonneg
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Nat.cast_nonneg _)) hε)), ?_⟩
  rw [lnRow, h1]
  rfl

omit [DecidableEq d] in
/-- For finitely many vectors `p_i ≠ 0` there is one vector `x` with `⟨x, p_i⟩ ≠ 0` for all `i`. -/
private theorem exists_dotProduct_ne_zero {n : ℕ} (p : Fin n → d → ℝ) (hp : ∀ i, p i ≠ 0) :
    ∃ x : d → ℝ, ∀ i, x ⬝ᵥ p i ≠ 0 :=
  Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℝ)
    (fun i => { toFun := fun x => x ⬝ᵥ p i
                map_add' := fun x y => add_dotProduct x y (p i)
                map_smul' := fun t x => smul_dotProduct t x (p i) })
    fun i => ⟨p i, fun h => hp i (dotProduct_self_eq_zero.1 h)⟩

set_option linter.unusedSectionVars false in
/-- **A hidden unit at one timestep.** The unit adds `z (n q) (n e) a` to the output, `n = N(h P)`,
with the free number `z`. Along a direction the number moves by `z (1 - z) (n q')`. If the condition
for the target token holds for all its states `h` and all `z`, then `P q' = 0`, and there is a
number `μ` with `P e' = μ P e` and `a' P = -μ a P`. -/
theorem unit_flat [Nonempty d] {ε : ℝ} (hε : 0 < ε) {D : Matrix d o ℝ} (hD : centering d * D = D)
    {q q' e e' a a' : d → ℝ}
    (h : ∀ (x : d → ℝ) (z : ℝ), NormFlat (Fintype.card d * ε) D 0 (x ᵥ* centering d)
      (((z * (1 - z) * (lnRow ε x ⬝ᵥ q') * (lnRow ε x ⬝ᵥ q) * (lnRow ε x ⬝ᵥ e)
            + z * (lnRow ε x ⬝ᵥ q') * (lnRow ε x ⬝ᵥ e)
            + z * (lnRow ε x ⬝ᵥ q) * (lnRow ε x ⬝ᵥ e')) • a
          + (z * (lnRow ε x ⬝ᵥ q) * (lnRow ε x ⬝ᵥ e)) • a') ᵥ* centering d))
    (hq : centering d *ᵥ q ≠ 0) (he : centering d *ᵥ e ≠ 0) (ha : a ᵥ* D ≠ 0) :
    centering d *ᵥ q' = 0
      ∧ ∃ μ : ℝ, centering d *ᵥ e' = μ • (centering d *ᵥ e)
        ∧ a' ᵥ* centering d = -μ • (a ᵥ* centering d) := by
  have hc : 0 < (Fintype.card d : ℝ) * ε :=
    mul_pos (by exact_mod_cast Fintype.card_pos) hε
  set c := (Fintype.card d : ℝ) * ε
  have hPD : ∀ v : d → ℝ, (v ᵥ* centering d) ᵥ* D = v ᵥ* D := fun v => by
    rw [vecMul_vecMul, hD]
  -- the conditions for `z = 1` and `z = 2`, without the factors that LayerNorm multiplies
  have key : ∀ (x : d → ℝ) (k : o),
      ((x ᵥ* centering d) ⬝ᵥ q') * ((x ᵥ* centering d) ⬝ᵥ q) * ((x ᵥ* centering d) ⬝ᵥ e)
        * (((x ᵥ* centering d) ⬝ᵥ (x ᵥ* centering d) + c) * (a ᵥ* D) k
          - ((x ᵥ* centering d) ⬝ᵥ a) * (x ᵥ* D) k) = 0
      ∧ ((x ᵥ* centering d) ⬝ᵥ (x ᵥ* centering d) + c)
        * ((((x ᵥ* centering d) ⬝ᵥ q') * ((x ᵥ* centering d) ⬝ᵥ e)
            + ((x ᵥ* centering d) ⬝ᵥ q) * ((x ᵥ* centering d) ⬝ᵥ e')) * (a ᵥ* D) k
          + ((x ᵥ* centering d) ⬝ᵥ q) * ((x ᵥ* centering d) ⬝ᵥ e) * (a' ᵥ* D) k)
        = ((((x ᵥ* centering d) ⬝ᵥ q') * ((x ᵥ* centering d) ⬝ᵥ e)
            + ((x ᵥ* centering d) ⬝ᵥ q) * ((x ᵥ* centering d) ⬝ᵥ e'))
              * ((x ᵥ* centering d) ⬝ᵥ a)
          + ((x ᵥ* centering d) ⬝ᵥ q) * ((x ᵥ* centering d) ⬝ᵥ e)
              * ((x ᵥ* centering d) ⬝ᵥ a')) * (x ᵥ* D) k := by
    intro x k
    obtain ⟨r, hr, hn⟩ := lnRow_eq_smul hε x
    have h1 := congrFun (h x 1) k
    have h2 := congrFun (h x 2) k
    simp only [hn, add_vecMul, smul_vecMul, hPD, vecMul_zero, add_zero, dotProduct_add,
      dotProduct_smul, smul_dotProduct, vecMul_centering_dotProduct_vecMul, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul] at h1 h2
    rw [vecMul_centering_dotProduct_vecMul x x]
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 3 hr.ne')
      linear_combination h1 - h2 / 2
    · refine mul_left_cancel₀ (pow_ne_zero 2 hr.ne') ?_
      linear_combination h1
  -- a coordinate `k` with `(a D)_k ≠ 0`
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
  rw [Pi.zero_apply] at hk
  -- **the gate column:** otherwise there is `x` with `⟨x P, q'⟩, ⟨x P, q⟩, ⟨x P, e⟩ ≠ 0`; the last
  -- factor then vanishes at `x` and at `2 x`
  have hq' : centering d *ᵥ q' = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := exists_dotProduct_ne_zero
      ![centering d *ᵥ q', centering d *ᵥ q, centering d *ᵥ e] (by
        intro i
        fin_cases i
        exacts [hne, hq, he])
    have x1 : (x ᵥ* centering d) ⬝ᵥ q' ≠ 0 := by
      rw [vecMul_centering_dotProduct]
      exact hx 0
    have x2 : (x ᵥ* centering d) ⬝ᵥ q ≠ 0 := by
      rw [vecMul_centering_dotProduct]
      exact hx 1
    have x3 : (x ᵥ* centering d) ⬝ᵥ e ≠ 0 := by
      rw [vecMul_centering_dotProduct]
      exact hx 2
    have a1 := (mul_eq_zero.1 (key x k).1).resolve_left (mul_ne_zero (mul_ne_zero x1 x2) x3)
    have a2 := (key ((2 : ℝ) • x) k).1
    simp only [smul_vecMul, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul] at a2
    have a3 := (mul_eq_zero.1 a2).resolve_left (mul_ne_zero (mul_ne_zero
      (mul_ne_zero two_ne_zero x1) (mul_ne_zero two_ne_zero x2)) (mul_ne_zero two_ne_zero x3))
    have a4 : c * (a ᵥ* D) k = 0 := by linarith
    exact (mul_ne_zero hc.ne' hk) a4
  -- **the other condition** at `x` and at `2 x`, for `⟨x P, q⟩ ≠ 0`
  have key₂ : ∀ x : d → ℝ, x ⬝ᵥ (centering d *ᵥ q) ≠ 0 →
      (x ⬝ᵥ (centering d *ᵥ e')) * (a ᵥ* D) k + (x ⬝ᵥ (centering d *ᵥ e)) * (a' ᵥ* D) k = 0
      ∧ ((x ⬝ᵥ (centering d *ᵥ e')) * (x ⬝ᵥ (a ᵥ* centering d))
          + (x ⬝ᵥ (centering d *ᵥ e)) * (x ⬝ᵥ (a' ᵥ* centering d))) * (x ᵥ* D) k = 0 := by
    intro x hx
    have a1 := (key x k).2
    have a2 := (key ((2 : ℝ) • x) k).2
    simp only [smul_vecMul, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
      vecMul_centering_dotProduct x q', vecMul_centering_dotProduct x q,
      vecMul_centering_dotProduct x e', vecMul_centering_dotProduct x e,
      vecMul_centering_dotProduct x a', vecMul_centering_dotProduct x a, hq', dotProduct_zero,
      centering_mulVec a, centering_mulVec a'] at a1 a2
    have b1 : (x ⬝ᵥ (centering d *ᵥ e')) * (a ᵥ* D) k
        + (x ⬝ᵥ (centering d *ᵥ e)) * (a' ᵥ* D) k = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero hc.ne' hx)
      linear_combination (4 / 3) * a1 - (1 / 12) * a2
    refine ⟨b1, (mul_eq_zero.1 ?_).resolve_left hx⟩
    linear_combination (((x ᵥ* centering d) ⬝ᵥ (x ᵥ* centering d) + c)
      * (x ⬝ᵥ (centering d *ᵥ q))) * b1 - a1
  -- **the value column**
  have he' : (a ᵥ* D) k • (centering d *ᵥ e') + (a' ᵥ* D) k • (centering d *ᵥ e) = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := exists_dotProduct_ne_zero
      ![centering d *ᵥ q, (a ᵥ* D) k • (centering d *ᵥ e') + (a' ᵥ* D) k • (centering d *ᵥ e)] (by
        intro i
        fin_cases i
        exacts [hq, hne])
    refine hx 1 ?_
    have a1 := (key₂ x (hx 0)).1
    simp only [cons_val_one, cons_val_fin_one, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, (a' ᵥ* D) k = -μ * (a ᵥ* D) k :=
    ⟨-(a' ᵥ* D) k / (a ᵥ* D) k, by field_simp⟩
  have heμ : centering d *ᵥ e' = μ • (centering d *ᵥ e) := by
    refine smul_right_injective _ hk ?_
    rw [hμ] at he'
    linear_combination (norm := module) he'
  refine ⟨hq', μ, heμ, ?_⟩
  -- **the output row:** otherwise there is `x` for which no factor of the second equation vanishes
  have hr : μ • (a ᵥ* centering d) + a' ᵥ* centering d = 0 := by
    by_contra hne
    have hDk : (fun i => D i k) ≠ 0 := fun h0 => hk (by
      change a ⬝ᵥ (fun i => D i k) = 0
      rw [h0, dotProduct_zero])
    obtain ⟨x, hx⟩ := exists_dotProduct_ne_zero ![centering d *ᵥ q, centering d *ᵥ e,
        μ • (a ᵥ* centering d) + a' ᵥ* centering d, fun i => D i k] (by
      intro i
      fin_cases i
      exacts [hq, he, hne, hDk])
    have a1 := (mul_eq_zero.1 (key₂ x (hx 0)).2).resolve_right (hx 3)
    refine mul_ne_zero (hx 1) (hx 2) ?_
    rw [heμ, dotProduct_smul, smul_eq_mul] at a1
    simp only [cons_val, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  linear_combination (norm := module) hr

/-- **The hidden units at several timesteps:** let the conclusions of `unit_flat` hold for all
hidden units `j` and all timesteps `t`, for the columns `q_j ⊙ s_t`, `e_j ⊙ s_t` and the rows `a_j ⊙
g_t`. Then the scale and the gate move by one rescaling each, `s_t' = λ ⊙ s_t` and `g_t' = κ ⊙ g_t`,
and there is a number `μ_j` for every hidden unit such that `q_j' = -λ ⊙ q_j`, `e_j' = (μ_j - λ) ⊙
e_j` and `a_j' = -(μ_j + κ) ⊙ a_j`. -/
theorem units_two_timesteps {T J : Type*} [Nontrivial T] [Nonempty J] (hd : 4 ≤ Fintype.card d)
    {q q' e e' : Matrix d J ℝ} {a a' : Matrix J d ℝ} {s s' g g' : T → d → ℝ}
    (hs : ∀ t i, s t i ≠ 0) (hg : ∀ t i, g t i ≠ 0)
    (hsr : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ i j, i ≠ j → s t₂ i / s t₁ i ≠ s t₂ j / s t₁ j)
    (hgr : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ i j, i ≠ j → g t₂ i / g t₁ i ≠ g t₂ j / g t₁ j)
    (hq : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![q i, q j, q l])
    (ha : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![aᵀ i, aᵀ j, aᵀ l])
    (he : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ j, LinearIndependent ℝ ![(s t₁)⁻¹, (s t₂)⁻¹, eᵀ j])
    (h₁ : ∀ t j, centering d *ᵥ (qᵀ j * s' t + q'ᵀ j * s t) = 0) {μ : T → J → ℝ}
    (h₂ : ∀ t j, centering d *ᵥ (eᵀ j * s' t + e'ᵀ j * s t)
      = μ t j • (centering d *ᵥ (eᵀ j * s t)))
    (h₃ : ∀ t j, (a j * g' t + a' j * g t) ᵥ* centering d
      = -μ t j • ((a j * g t) ᵥ* centering d)) :
    ∃ (l κ : d → ℝ) (m : J → ℝ), (∀ t, s' t = l * s t) ∧ (∀ t, g' t = κ * g t)
      ∧ (∀ i j, q' i j = -(l i * q i j)) ∧ (∀ i j, e' i j = (m j - l i) * e i j)
      ∧ ∀ j i, a' j i = -((m j + κ i) * a j i) := by
  obtain ⟨t₁, t₂, ht⟩ := exists_pair_ne T
  -- `P M = 0`, one column after another
  have hcol : ∀ M : Matrix d J ℝ, (∀ j, centering d *ᵥ (fun i => M i j) = 0) →
      centering d * M = 0 := fun M hM => by
    ext i j
    exact congrFun (hM j) i
  -- **the gate columns:** `diagonals` for `t₁` and any other `t`
  have hgate : ∀ t, t₁ ≠ t → ∃ l : d → ℝ, s' t₁ = l * s t₁ ∧ s' t = l * s t
      ∧ q' = -(diagonal l * q) := by
    intro t h
    have e : ∀ t, centering d * (diagonal (s' t) * q + diagonal (s t) * q') = 0 := by
      refine fun t => hcol _ fun j => ?_
      rw [← h₁ t j]
      congr 1
      funext i
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Pi.add_apply, Pi.mul_apply,
        Matrix.transpose_apply]
      ring
    exact diagonals hd (Z := q) (Z' := q') hq (hs t₁) (hs t) (hsr t₁ t h) (e t₁) (e t)
  obtain ⟨l, hl₁, -, hq'⟩ := hgate t₂ ht
  have hl : ∀ t, s' t = l * s t := by
    intro t
    rcases eq_or_ne t₁ t with rfl | h
    · exact hl₁
    · obtain ⟨l', h1, h2, -⟩ := hgate t h
      have h3 : l' = l := funext fun i =>
        mul_right_cancel₀ (hs t₁ i) (congrFun (h1.symm.trans hl₁) i)
      rw [h2, h3]
  -- **the value columns:** `s_t ⊙ ((λ - μ_tj) ⊙ e_j + e_j')` is constant
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hval : ∀ t j, ∃ w : ℝ, ∀ i, (l i - μ t j) * e i j + e' i j = w * (s t i)⁻¹ := by
    intro t j
    have a : centering d *ᵥ (eᵀ j * s' t + e'ᵀ j * s t - μ t j • (eᵀ j * s t)) = 0 := by
      rw [mulVec_sub, mulVec_smul, h₂ t j, sub_self]
    refine ⟨(eᵀ j * s' t + e'ᵀ j * s t - μ t j • (eᵀ j * s t)) i₀, fun i => ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (hs t i), ← eq_of_centering_mulVec a i i₀, hl t]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  -- compare two timesteps
  have hμ : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ j, μ t₁ j = μ t₂ j
      ∧ ∀ i, (l i - μ t₁ j) * e i j + e' i j = 0 := by
    intro t₁ t₂ ht j
    obtain ⟨w₁, hw₁⟩ := hval t₁ j
    obtain ⟨w₂, hw₂⟩ := hval t₂ j
    have a := Fintype.linearIndependent_iff.1 (he t₁ t₂ ht j) ![w₁, -w₂, μ t₁ j - μ t₂ j] (by
      funext i
      simp only [Fin.sum_univ_three, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, Pi.inv_apply,
        Matrix.transpose_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hw₂ i - hw₁ i)
    have a0 : w₁ = 0 := a 0
    have a2 : μ t₁ j - μ t₂ j = 0 := a 2
    exact ⟨sub_eq_zero.1 a2, fun i => by rw [hw₁ i, a0, zero_mul]⟩
  have hm : ∀ t j, μ t j = μ t₁ j := by
    intro t j
    rcases eq_or_ne t t₁ with rfl | h
    · rfl
    · exact (hμ t t₁ h j).1
  -- **the output rows:** `diagonals` for the columns `a_i` and `a_i' + m a_i`
  have hout : ∀ t, t₁ ≠ t → ∃ κ : d → ℝ, g' t₁ = κ * g t₁ ∧ g' t = κ * g t
      ∧ (Matrix.of fun i j => a' j i + μ t₁ j * a j i) = -(diagonal κ * aᵀ) := by
    intro t h
    have e : ∀ t, centering d * (diagonal (g' t) * aᵀ
        + diagonal (g t) * (Matrix.of fun i j => a' j i + μ t₁ j * a j i)) = 0 := by
      refine fun t => hcol _ fun j => ?_
      have b := h₃ t j
      rw [hm t j, neg_smul, eq_neg_iff_add_eq_zero, ← smul_vecMul, ← add_vecMul,
        ← centering_mulVec] at b
      rw [← b]
      congr 1
      funext i
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
      ring
    exact diagonals hd (Z := aᵀ) ha (hg t₁) (hg t) (hgr t₁ t h) (e t₁) (e t)
  obtain ⟨κ, hκ₁, -, ha'⟩ := hout t₂ ht
  have hκ : ∀ t, g' t = κ * g t := by
    intro t
    rcases eq_or_ne t₁ t with rfl | h
    · exact hκ₁
    · obtain ⟨κ', h1, h2, -⟩ := hout t h
      have h3 : κ' = κ := funext fun i =>
        mul_right_cancel₀ (hg t₁ i) (congrFun (h1.symm.trans hκ₁) i)
      rw [h2, h3]
  refine ⟨l, κ, μ t₁, hl, hκ, fun i j => ?_, fun i j => ?_, fun j i => ?_⟩
  · rw [hq', Matrix.neg_apply, Matrix.diagonal_mul]
  · linear_combination (hμ t₁ t₂ ht j).2 i
  · have b := congrFun (congrFun ha' i) j
    rw [Matrix.of_apply, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.transpose_apply] at b
    linear_combination b

omit [DecidableEq d] [Fintype o] in
/-- For fixed `y` and `D' = 0` the condition `NormFlat` passes to linear combinations of the rows
`y'`. -/
private theorem normFlat_comb {c : ℝ} {D : Matrix d o ℝ} {y u v : d → ℝ}
    (hu : NormFlat c D 0 y u) (hv : NormFlat c D 0 y v) (a b : ℝ) :
    NormFlat c D 0 y (a • u + b • v) := by
  simp only [NormFlat, vecMul_zero, add_zero] at hu hv ⊢
  rw [add_vecMul, smul_vecMul, smul_vecMul, smul_add, smul_comm _ a, smul_comm _ b, hu, hv,
    dotProduct_add, dotProduct_smul, dotProduct_smul, add_smul, smul_smul, smul_smul, smul_eq_mul,
    smul_eq_mul]

omit [Fintype o] in
/-- If one row `p = p P` satisfies the condition, in the place of `y'`, at all states `x`, then
`p = 0`. -/
private theorem eq_zero_of_normFlat {c : ℝ} (hc : 0 < c) {D : Matrix d o ℝ}
    (hD : centering d * D = D) (hD0 : D ≠ 0) {p : d → ℝ} (hp : p ᵥ* centering d = p)
    (h : ∀ x : d → ℝ, NormFlat c D 0 (x ᵥ* centering d) p) : p = 0 := by
  have h' : ∀ x : d → ℝ, ((x ᵥ* centering d) ⬝ᵥ (x ᵥ* centering d) + c) • (p ᵥ* D)
      = (x ⬝ᵥ p) • (x ᵥ* D) := by
    intro x
    have a := h x
    rwa [NormFlat, vecMul_zero, add_zero, vecMul_vecMul, hD, vecMul_centering_dotProduct x p,
      centering_mulVec, hp] at a
  -- the state `0`
  have h0 : p ᵥ* D = 0 := by
    have a := h' 0
    rw [zero_vecMul, zero_vecMul, zero_dotProduct, zero_add, smul_zero] at a
    exact (smul_eq_zero.1 a).resolve_left hc.ne'
  -- a product of two linear functions of `x` that vanishes
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, (fun i => D i k) ≠ 0 := by
    by_contra hk
    push Not at hk
    exact hD0 (Matrix.ext fun i k => congrFun (hk k) i)
  obtain ⟨x, hx⟩ := exists_dotProduct_ne_zero ![p, fun i => D i k] (by
    intro i
    fin_cases i
    exacts [hne, hk])
  have a := congrFun (h' x) k
  rw [h0, smul_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at a
  exact mul_ne_zero (hx 0) (hx 1) a.symm

omit [Fintype o] in
/-- If the row `(N(y P) ⊙ s₂ - N(x P) ⊙ s) X P` satisfies the condition at all states `x` and `y`,
then `P [s₂] X P = 0`. -/
private theorem eq_zero_of_normFlat_head [Nonempty d] {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {D : Matrix d o ℝ} (hD : centering d * D = D) (hD0 : D ≠ 0) {X : Matrix d d ℝ} {s s₂ : d → ℝ}
    (h : ∀ x y : d → ℝ, NormFlat c D 0 (x ᵥ* centering d)
      (((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* X) ᵥ* centering d)) :
    centering d * diagonal s₂ * X * centering d = 0 := by
  have hln0 : lnRow ε (0 : d → ℝ) = 0 := by
    obtain ⟨r, -, hr⟩ := lnRow_eq_smul hε (0 : d → ℝ)
    rw [hr, zero_vecMul, smul_zero]
  -- subtract the condition for `y = 0`
  have h1 : ∀ y : d → ℝ, ((lnRow ε y * s₂) ᵥ* X) ᵥ* centering d = 0 := by
    intro y
    refine eq_zero_of_normFlat hc hD hD0 (by rw [vecMul_vecMul _ (centering d),
      centering_mul_self]) fun x => ?_
    have a := normFlat_comb (h x y) (h x 0) 1 (-1)
    rw [hln0, zero_mul] at a
    convert a using 1
    simp only [sub_vecMul, zero_vecMul]
    module
  refine ext_of_single_vecMul fun i => ?_
  obtain ⟨r, hr, hn⟩ := lnRow_eq_smul hε (Pi.single i 1 : d → ℝ)
  have a := h1 (Pi.single i 1)
  have b : ∀ v : d → ℝ, v ᵥ* diagonal s₂ = v * s₂ := fun v =>
    funext fun j => vecMul_diagonal _ _ _
  rw [hn, smul_mul_assoc, smul_vecMul, smul_vecMul, smul_eq_zero] at a
  rw [← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, b, vecMul_zero]
  exact a.resolve_left hr.ne'

omit [DecidableEq d] in
/-- The entries of `N(x P)` are analytic functions of `x`, for `ε > 0`. -/
private theorem contDiff_lnRow {ε : ℝ} (hε : 0 < ε) (j : d) :
    ContDiff ℝ ⊤ (fun x : d → ℝ => lnRow ε x j) := by
  -- the number under the root is a positive polynomial
  have h1 : ContDiff ℝ ⊤ (fun x : d → ℝ =>
      ((fun j => x j - (∑ i, x i) / (Fintype.card d : ℝ)) ⬝ᵥ
        (fun j => x j - (∑ i, x i) / (Fintype.card d : ℝ))) / (Fintype.card d : ℝ) + ε) := by
    simp only [dotProduct]
    fun_prop
  have hpos : ∀ v : d → ℝ, 0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε := fun v =>
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Nat.cast_nonneg _)) hε
  exact ((h1.sqrt fun x => (hpos _).ne').inv fun x => (Real.sqrt_pos.2 (hpos _)).ne').mul
    (by fun_prop)

set_option linter.unusedSectionVars false in
/-- **The heads of a later attention layer at one timestep.** The target token with the state `x`
gives in head `i` the weight `w_i` to a token with the state `y`, and `1 - w_i` to itself. The part
of the derivative that depends on `w` consists of the terms `w_i (v_q - v_r) C_i'` and `w_i (1 -
w_i) κ_i (v_q - v_r) C_i` with `v_r = N(x P) ⊙ s`, `v_q = N(y P) ⊙ s₂`, the matrix `C_i = W_{V,i}
W_{O,i} [g]`, and `κ_i(x, y)` the derivative of the score for the other token minus the one for the
token itself. If the condition holds for all states and weights, then `P [s₂] C_i' P = 0`, and `κ_i
= 0` for all states. -/
theorem heads_flat [Nonempty d] {ε : ℝ} (hε : 0 < ε) {D : Matrix d o ℝ} (hD : centering d * D = D)
    {C C' : H → Matrix d d ℝ} {s s₂ : d → ℝ} {κ : H → (d → ℝ) → (d → ℝ) → ℝ}
    (hκ : ∀ i, Continuous fun p : (d → ℝ) × (d → ℝ) => κ i p.1 p.2)
    (h : ∀ (x y : d → ℝ) (w : H → ℝ), NormFlat (Fintype.card d * ε) D 0 (x ᵥ* centering d)
      ((∑ i, w i • ((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* C' i)
          + ∑ i, (w i * (1 - w i) * κ i x y) • ((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* C i))
        ᵥ* centering d))
    (hD0 : D ≠ 0) (hC : ∀ i, centering d * diagonal s₂ * C i * D ≠ 0) (i : H) :
    centering d * diagonal s₂ * C' i * centering d = 0 ∧ ∀ x y, κ i x y = 0 := by
  have hc : 0 < (Fintype.card d : ℝ) * ε :=
    mul_pos (by exact_mod_cast Fintype.card_pos) hε
  set c := (Fintype.card d : ℝ) * ε
  -- the weight `ζ` in the head `i`, and `0` in the other heads
  have hone : ∀ (x y : d → ℝ) (ζ : ℝ), NormFlat c D 0 (x ᵥ* centering d)
      ((ζ • ((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* C' i)
        + (ζ * (1 - ζ) * κ i x y) • ((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* C i))
          ᵥ* centering d) := by
    intro x y ζ
    have a := h x y (Pi.single i ζ)
    rwa [Fintype.sum_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zero_smul],
      Fintype.sum_eq_single i fun j hj => by
        rw [Pi.single_eq_of_ne hj, zero_mul, zero_mul, zero_smul], Pi.single_eq_same] at a
  -- `ζ = 1` and `ζ = 2`
  have h1 : ∀ x y : d → ℝ, NormFlat c D 0 (x ᵥ* centering d)
      (((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* C' i) ᵥ* centering d) := by
    intro x y
    simpa only [one_smul, sub_self, mul_zero, zero_mul, zero_smul, add_zero] using hone x y 1
  have h2 : ∀ x y : d → ℝ, κ i x y ≠ 0 → NormFlat c D 0 (x ᵥ* centering d)
      (((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* C i) ᵥ* centering d) := by
    intro x y hxy
    convert normFlat_comb (h1 x y) (hone x y 2) (κ i x y)⁻¹ (-(2 * κ i x y)⁻¹) using 1
    simp only [add_vecMul, smul_vecMul, smul_add, smul_smul]
    rw [show -(2 * κ i x y)⁻¹ * (2 * (1 - 2) * κ i x y) = 1 by field_simp; norm_num,
      show -(2 * κ i x y)⁻¹ * 2 = -(κ i x y)⁻¹ by field_simp]
    module
  refine ⟨eq_zero_of_normFlat_head hε hc hD hD0 h1, ?_⟩
  -- **the scores:** if `κ_i(x₀, y₀) ≠ 0`, the condition for `C_i` holds near `(x₀, y₀)`, and both
  -- sides are analytic, so it holds everywhere
  by_contra hne
  push Not at hne
  obtain ⟨x₀, y₀, h0⟩ := hne
  have h3 : ∀ x y : d → ℝ, NormFlat c D 0 (x ᵥ* centering d)
      (((lnRow ε y * s₂ - lnRow ε x * s) ᵥ* C i) ᵥ* centering d) := by
    have ha : ∀ k : o, (fun p : (d → ℝ) × (d → ℝ) =>
        ((p.1 ᵥ* centering d ⬝ᵥ p.1 ᵥ* centering d + c)
          • ((((lnRow ε p.2 * s₂ - lnRow ε p.1 * s) ᵥ* C i) ᵥ* centering d) ᵥ* D)
        - (p.1 ᵥ* centering d ⬝ᵥ ((lnRow ε p.2 * s₂ - lnRow ε p.1 * s) ᵥ* C i) ᵥ* centering d)
          • ((p.1 ᵥ* centering d) ᵥ* D)) k) = 0 := by
      intro k
      refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (z₀ := (x₀, y₀)) (fun p _ => ?_)
        (fun p _ => analyticAt_const) ?_
      · have hln := fun j => contDiff_lnRow (d := d) hε j
        refine ContDiffAt.analyticAt (ContDiff.contDiffAt ?_)
        simp only [vecMul, dotProduct, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      · filter_upwards [(hκ i).continuousAt.eventually_ne h0] with p hp
        have a := h2 p.1 p.2 hp
        rw [NormFlat, vecMul_zero, add_zero] at a
        rw [a, sub_self]
        rfl
    intro x y
    rw [NormFlat, vecMul_zero, add_zero, ← sub_eq_zero]
    exact funext fun k => congrFun (ha k) (x, y)
  have a := eq_zero_of_normFlat_head hε hc hD hD0 h3
  refine hC i ?_
  rw [← hD, ← Matrix.mul_assoc, a, Matrix.zero_mul]

/-- **The matrix `W_V W_O` of a later head does not move:** `P [s_t] X [g_t] P = 0` and
`P [s_0] X [g_t] P = 0` for two timesteps `t` imply `X = 0`. -/
theorem eq_zero_of_heads {X : Matrix d d ℝ} {s₀ s₁ s₂ g₁ g₂ : d → ℝ} (hs₀ : ∀ i, s₀ i ≠ 0)
    (hs₁ : ∀ i, s₁ i ≠ 0) (hs₂ : ∀ i, s₂ i ≠ 0) (hg₁ : ∀ i, g₁ i ≠ 0) (hg₂ : ∀ i, g₂ i ≠ 0)
    (h₁ : LinearIndependent ℝ ![s₁⁻¹, s₀⁻¹]) (h₂ : LinearIndependent ℝ ![s₂⁻¹, s₀⁻¹])
    (hg : LinearIndependent ℝ ![g₁⁻¹, g₂⁻¹])
    (e₁ : centering d * diagonal s₁ * (X * diagonal g₁) * centering d = 0)
    (e₂ : centering d * diagonal s₀ * (X * diagonal g₁) * centering d = 0)
    (e₃ : centering d * diagonal s₂ * (X * diagonal g₂) * centering d = 0)
    (e₄ : centering d * diagonal s₀ * (X * diagonal g₂) * centering d = 0) : X = 0 := by
  -- `P [s] G = P [s₀] G = 0` with independent `1/s` and `1/s₀` gives `G = 0`
  have key : ∀ (G : Matrix d d ℝ) (s : d → ℝ), (∀ i, s i ≠ 0) →
      LinearIndependent ℝ ![s⁻¹, s₀⁻¹] → centering d * diagonal s * G = 0 →
      centering d * diagonal s₀ * G = 0 → G = 0 := by
    intro G s hs hind h h'
    ext i k
    -- the column `k` of `[s] G` and of `[s₀] G` is constant
    have a : ∀ s : d → ℝ, centering d * diagonal s * G = 0 → ∀ i', s i' * G i' k = s i * G i k := by
      intro s h i'
      rw [Matrix.mul_assoc] at h
      have b := eq_of_centering_mulVec (v := fun i => (diagonal s * G) i k)
        (funext fun i => congrFun (congrFun h i) k) i' i
      simpa only [Matrix.diagonal_mul] using b
    have b := LinearIndependent.pair_iff.1 hind (s i * G i k) (-(s₀ i * G i k)) (by
      funext i'
      simp only [Pi.add_apply, Pi.smul_apply, Pi.inv_apply, smul_eq_mul, Pi.zero_apply]
      rw [← a s h i', ← a s₀ h' i']
      have e1 := hs i'
      have e2 := hs₀ i'
      field_simp
      ring)
    exact (mul_eq_zero.1 b.1).resolve_left (hs i)
  have k₁ := key (X * diagonal g₁ * centering d) s₁ hs₁ h₁ (by rw [← Matrix.mul_assoc, e₁])
    (by rw [← Matrix.mul_assoc, e₂])
  have k₂ := key (X * diagonal g₂ * centering d) s₂ hs₂ h₂ (by rw [← Matrix.mul_assoc, e₃])
    (by rw [← Matrix.mul_assoc, e₄])
  -- so the rows of `X [g₁]` and of `X [g₂]` are constant
  have hrow : ∀ g : d → ℝ, X * diagonal g * centering d = 0 → ∀ i j k,
      X i j * g j = X i k * g k := by
    intro g h i j k
    have b := eq_of_centering_mulVec (v := (X * diagonal g) i)
      (by rw [centering_mulVec]; exact congrFun h i) j k
    simpa only [Matrix.mul_diagonal] using b
  ext i k
  have b := LinearIndependent.pair_iff.1 hg (X i k * g₁ k) (-(X i k * g₂ k)) (by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.inv_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hrow g₁ k₁ i j k, ← hrow g₂ k₂ i j k]
    have e1 := hg₁ j
    have e2 := hg₂ j
    field_simp
    ring)
  exact (mul_eq_zero.1 b.1).resolve_right (hg₁ k)

end Diffusion
