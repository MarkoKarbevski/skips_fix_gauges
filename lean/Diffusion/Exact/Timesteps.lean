import Diffusion.Basis.LayerNorm

/-!
# Theorem 5: the first layer at several timesteps

Paper, Appendix B.5, Steps 3 and 4 of the proof of Theorem 5, in a shorter form that uses the
equations of the single heads. At every timestep `t` the rows of a target token move by one
antisymmetric matrix `Y_t` (`exists_rotation`). The matrices of the first layer, the embedding and
what the layer reads at the text tokens do not depend on `t`. Comparing the timesteps gives `Y_t =
0`.

Rows: a target token with the input `x` has the embedded row `x E` and is read as `a_t(x)`; a text
token `e` is read as `b(e)`, a row of the hyperplane `b v₀ = 0`, `v₀ = 1/s_0`. Head `i` has the
matrices `W_{V,i}`, `W_{O,i}`, and `g_t` is the gate. A dash marks the derivative.

* `outMat`, `outMatDir`: the matrix `W_{V,i} W_{O,i} [g] P` and its derivative.
* `exists_common`: `Y_t = 0` for all `t`; the gates move by one rescaling `κ`; all rows that the
  layer reads move by one matrix `M`, and `W_{V,i} W_{O,i}` by `-M` and `-κ`.

The proof. The sum over the heads shows that `b'(e) = b(e) M₀` with one matrix `M₀`, and that the
embedding moves by `E' P = E P Y_t`. For a single head this gives `W_{V,i} W_{O,i} [g_t] P Y_t =
(W_{V,i} W_{O,i} [g_t] P)' + M₀ W_{V,i} W_{O,i} [g_t] P + v₀ q_{t,i}` with rows `q_{t,i}`. The rows
of this equation that belong to another head show that `q_{t,i} = f_i W_{O,i} [g_t] P`, where `f_i`
does not depend on `t`. So `[g_t] Y_t = (Z [g_t] + [g_t']) P` with a matrix `Z` that does not depend
on `t`. As `Y_t` is antisymmetric, `Z_{ij} g_j/g_i + Z_{ji} g_i/g_j = q_i + q_j` for `i ≠ j`. For
four indices this is a relation between eight products `g_j/g_i`, so `Z_{ij} = 0` if there are eight
generic timesteps.
-/

namespace Diffusion

open Matrix

variable {d H k : Type*} [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H] [Fintype k]
  [DecidableEq k]

/-- **What a head writes, behind the gate and the normalization:** `W_V W_O [g] P`. -/
noncomputable def outMat (g : d → ℝ) (WV : Matrix d k ℝ) (WO : Matrix k d ℝ) : Matrix d d ℝ :=
  WV * WO * diagonal g * centering d

/-- The derivative of `outMat` along `(g', W_V', W_O')`. -/
noncomputable def outMatDir (g g' : d → ℝ) (WV WV' : Matrix d k ℝ) (WO WO' : Matrix k d ℝ) :
    Matrix d d ℝ :=
  (WV' * WO + WV * WO') * diagonal g * centering d + WV * WO * diagonal g' * centering d

/-! ### Gates and the matrix `P` -/

/-- The entries of `A P`. -/
private theorem mul_centering_apply {m : Type*} (A : Matrix m d ℝ) (i : m) (j : d) :
    (A * centering d) i j = A i j - (Fintype.card d : ℝ)⁻¹ * ∑ l, A i l := by
  rw [centering, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply]
  simp

/-- `q [g] P = 0` only for the multiples `q` of the row `1/g`. -/
private theorem exists_of_vecMul_gate {g q : d → ℝ} (hg : ∀ i, g i ≠ 0)
    (h : q ᵥ* (diagonal g * centering d) = 0) : ∃ c : ℝ, q = c • g⁻¹ := by
  refine ⟨(Fintype.card d : ℝ)⁻¹ * ∑ l, q l * g l, funext fun j => ?_⟩
  have h1 := congrFun h j
  rw [← Matrix.vecMul_vecMul] at h1
  have h2 := mul_centering_apply (Matrix.of fun _ : Unit => q ᵥ* diagonal g) () j
  have h3 : (Matrix.of (fun _ : Unit => q ᵥ* diagonal g) * centering d) () j
      = (q ᵥ* diagonal g ᵥ* centering d) j := rfl
  rw [h3, h1] at h2
  simp only [Matrix.of_apply, Matrix.vecMul_diagonal, Pi.zero_apply] at h2
  rw [Pi.smul_apply, Pi.inv_apply, smul_eq_mul, ← div_eq_mul_inv, eq_div_iff (hg j)]
  linarith

/-- A row `q` with `q [g] P = 0` for two generic gates is zero. -/
private theorem eq_zero_of_two_gates {g₁ g₂ q : d → ℝ} (h₁ : ∀ i, g₁ i ≠ 0) (h₂ : ∀ i, g₂ i ≠ 0)
    (hp : LinearIndependent ℝ ![g₁⁻¹, g₂⁻¹]) (e₁ : q ᵥ* (diagonal g₁ * centering d) = 0)
    (e₂ : q ᵥ* (diagonal g₂ * centering d) = 0) : q = 0 := by
  obtain ⟨c₁, hc₁⟩ := exists_of_vecMul_gate h₁ e₁
  obtain ⟨c₂, hc₂⟩ := exists_of_vecMul_gate h₂ e₂
  have h3 := LinearIndependent.pair_iff.1 hp c₁ (-c₂) (by
    rw [neg_smul, ← hc₁, ← hc₂, add_neg_cancel])
  rw [hc₁, h3.1, zero_smul]

/-- A matrix `G` with `G [g] P = 0` for two generic gates is zero. -/
private theorem mat_eq_zero_of_two_gates {m : Type*} {g₁ g₂ : d → ℝ} (h₁ : ∀ i, g₁ i ≠ 0)
    (h₂ : ∀ i, g₂ i ≠ 0) (hp : LinearIndependent ℝ ![g₁⁻¹, g₂⁻¹]) {G : Matrix m d ℝ}
    (e₁ : G * (diagonal g₁ * centering d) = 0) (e₂ : G * (diagonal g₂ * centering d) = 0) :
    G = 0 :=
  funext fun i => eq_zero_of_two_gates h₁ h₂ hp (congrFun e₁ i) (congrFun e₂ i)

/-- A matrix that every row orthogonal to `v₀` maps to zero is a column `v₀` times a row. -/
private theorem exists_eq_vecMulVec {m : Type*} {G : Matrix d m ℝ} {v₀ : d → ℝ} (hv : v₀ ≠ 0)
    (h : ∀ z : d → ℝ, z ⬝ᵥ v₀ = 0 → z ᵥ* G = 0) : ∃ q : m → ℝ, G = vecMulVec v₀ q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  rw [Pi.zero_apply] at hj
  refine ⟨(v₀ j)⁻¹ • G j, ?_⟩
  ext i l
  -- the row with the entry `v₀_j` at `i`, minus the one with the entry `v₀_i` at `j`
  have h1 := congrFun (h (Pi.single i (v₀ j) - Pi.single j (v₀ i)) (by
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self])) l
  rw [Matrix.sub_vecMul, Matrix.single_vecMul, Matrix.single_vecMul] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] at h1
  rw [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

omit [DecidableEq d] in
/-- There is an index outside of any set of at most three indices. -/
private theorem exists_notMem (hd : 4 ≤ Fintype.card d) (s : Finset d) (hs : s.card ≤ 3) :
    ∃ i, i ∉ s := by
  by_contra h
  push Not at h
  have h1 := Finset.card_le_card (fun i _ => h i : (Finset.univ : Finset d) ⊆ s)
  rw [Finset.card_univ] at h1
  omega

/-- Two different indices have two more different indices next to them. -/
private theorem exists_two_more (hd : 4 ≤ Fintype.card d) (i j : d) :
    ∃ l m, i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m := by
  obtain ⟨l, hl⟩ := exists_notMem hd {i, j} (Finset.card_le_two.trans (by norm_num))
  obtain ⟨m, hm⟩ := exists_notMem hd {i, j, l} Finset.card_le_three
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl hm
  exact ⟨l, m, Ne.symm hl.1, Ne.symm hm.1, Ne.symm hl.2, Ne.symm hm.2.1, Ne.symm hm.2.2⟩

/-- **The gates and the antisymmetric matrices:** if `[g_t] Y_t = (Z [g_t] + [g_t']) P` for all
timesteps, with one matrix `Z` and antisymmetric matrices `Y_t`, then `Y_t = 0`, and the gates move
by one rescaling. -/
private theorem gates_rigid (hd : 4 ≤ Fintype.card d) {T : Type*} {g g' : T → d → ℝ}
    {Y : T → Matrix d d ℝ} {Z : Matrix d d ℝ} (hY : ∀ t, (Y t)ᵀ = -Y t) (hg : ∀ t i, g t i ≠ 0)
    (hmono : ∀ (Z : Matrix d d ℝ) (i j l m : d), i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      (∀ t, Z i j * (g t j / g t i) + Z j i * (g t i / g t j) + Z l m * (g t m / g t l)
          + Z m l * (g t l / g t m)
        = Z i l * (g t l / g t i) + Z l i * (g t i / g t l) + Z j m * (g t m / g t j)
          + Z m j * (g t j / g t m)) → Z i j = 0)
    (h : ∀ t, (Z * diagonal (g t) + diagonal (g' t)) * centering d = diagonal (g t) * Y t) :
    ∃ κ : d → ℝ, (∀ t, Y t = 0) ∧ ∀ t, g' t = κ * g t := by
  -- the entries: `c t i` is the mean of the row `i` of `Z [g_t] + [g_t']`, divided by `g_{t,i}`
  obtain ⟨c, hc⟩ : ∃ c : T → d → ℝ, ∀ t i j,
      Y t i j = Z i j * (g t j / g t i) + (if i = j then g' t i / g t i else 0) - c t i := by
    refine ⟨fun t i => (Fintype.card d : ℝ)⁻¹ *
      (∑ l, (Z * diagonal (g t) + diagonal (g' t)) i l) / g t i, fun t i j => ?_⟩
    have h1 := congrFun (congrFun (h t) i) j
    have h2 := hg t i
    rw [mul_centering_apply, Matrix.diagonal_mul, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_apply] at h1
    beta_reduce
    generalize (Fintype.card d : ℝ)⁻¹ * ∑ l, (Z * diagonal (g t) + diagonal (g' t)) i l = m
      at h1 ⊢
    by_cases hij : i = j
    · rw [ite_eq_left hij] at h1 ⊢
      field_simp
      linarith
    · rw [ite_eq_right hij] at h1 ⊢
      field_simp
      linarith
  have hanti : ∀ t i j, Y t j i = -Y t i j := fun t i j => congrFun (congrFun (hY t) i) j
  -- the entries off the diagonal
  have h1 : ∀ t i j, i ≠ j →
      Z i j * (g t j / g t i) + Z j i * (g t i / g t j) = c t i + c t j := by
    intro t i j hij
    have a := hc t i j
    have b := hc t j i
    rw [ite_eq_right hij] at a
    rw [ite_eq_right hij.symm, hanti] at b
    linarith
  have hZ : ∀ i j, i ≠ j → Z i j = 0 := by
    intro i j hij
    obtain ⟨l, m, hil, him, hjl, hjm, hlm⟩ := exists_two_more hd i j
    refine hmono Z i j l m hij hil him hjl hjm hlm fun t => ?_
    linarith [h1 t i j hij, h1 t l m hlm, h1 t i l hil, h1 t j m hjm]
  have hc0 : ∀ t i, c t i = 0 := by
    intro t i
    obtain ⟨j, l, hij, hil, -, -, hjl⟩ := exists_two_more hd i i
    have a := h1 t i j hij
    have b := h1 t i l hil
    have e := h1 t j l hjl
    rw [hZ _ _ hij, hZ _ _ hij.symm] at a
    rw [hZ _ _ hil, hZ _ _ hil.symm] at b
    rw [hZ _ _ hjl, hZ _ _ hjl.symm] at e
    linarith
  have hY0 : ∀ t, Y t = 0 := by
    intro t
    ext i j
    by_cases hij : i = j
    · subst hij
      have a := hanti t i i
      rw [Matrix.zero_apply]
      linarith
    · rw [hc, hZ i j hij, ite_eq_right hij, hc0, Matrix.zero_apply]
      ring
  refine ⟨fun i => -Z i i, hY0, fun t => funext fun i => ?_⟩
  have a := hc t i i
  have b := hg t i
  rw [hY0, hc0, ite_eq_left rfl, Matrix.zero_apply] at a
  rw [Pi.mul_apply]
  field_simp at a
  linarith

/-! ### The rows of the heads -/

/-- Rows `b'(e)` with `b'(e) C [g] P = b(e) N` for two generic gates move by one matrix `M₀`. -/
private theorem exists_rows_matrix {E : Type*} {g₁ g₂ : d → ℝ} (h₁ : ∀ i, g₁ i ≠ 0)
    (h₂ : ∀ i, g₂ i ≠ 0) (hp : LinearIndependent ℝ ![g₁⁻¹, g₂⁻¹]) {C S N₁ N₂ : Matrix d d ℝ}
    (hS : C * S = 1) {b b' : E → d → ℝ}
    (e₁ : ∀ e, b' e ᵥ* (C * (diagonal g₁ * centering d)) = b e ᵥ* N₁)
    (e₂ : ∀ e, b' e ᵥ* (C * (diagonal g₂ * centering d)) = b e ᵥ* N₂) :
    ∃ M₀ : Matrix d d ℝ, ∀ e, b' e = b e ᵥ* M₀ := by
  -- the map `r ↦ (r C [g₁] P, r C [g₂] P)` has a left inverse
  let φ : (d → ℝ) →ₗ[ℝ] (d → ℝ) × (d → ℝ) :=
    (Matrix.vecMulLinear (C * (diagonal g₁ * centering d))).prod
      (Matrix.vecMulLinear (C * (diagonal g₂ * centering d)))
  have hφ : LinearMap.ker φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun r hr => ?_
    have h3 : r ᵥ* (C * (diagonal g₁ * centering d)) = 0 := congrArg Prod.fst hr
    have h4 : r ᵥ* (C * (diagonal g₂ * centering d)) = 0 := congrArg Prod.snd hr
    rw [← Matrix.vecMul_vecMul] at h3 h4
    have h5 := congrArg (fun v => v ᵥ* S) (eq_zero_of_two_gates h₁ h₂ hp h3 h4)
    simpa only [Matrix.vecMul_vecMul, hS, Matrix.vecMul_one, Matrix.zero_vecMul] using h5
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective φ hφ
  let ψ : (d → ℝ) →ₗ[ℝ] d → ℝ :=
    L ∘ₗ (Matrix.vecMulLinear N₁).prod (Matrix.vecMulLinear N₂)
  refine ⟨Matrix.of fun i => ψ fun j => if i = j then 1 else 0, fun e => ?_⟩
  have h3 : φ (b' e) = (Matrix.vecMulLinear N₁).prod (Matrix.vecMulLinear N₂) (b e) :=
    Prod.ext (e₁ e) (e₂ e)
  have h4 : b' e = ψ (b e) := by
    show b' e = L _
    rw [← h3]
    exact (congrArg (fun f => f (b' e)) hL).symm
  rw [h4, LinearMap.pi_apply_eq_sum_univ ψ (b e)]
  funext j
  simp [Matrix.vecMul, dotProduct]

omit [DecidableEq d] [DecidableEq H] in
/-- **The sum over the heads:** the text rows and the embedding for one timestep. -/
private theorem sum_heads {E n : Type*} [Fintype n] {K K' : H → Matrix d d ℝ} {Y : Matrix d d ℝ}
    {F F' : Matrix n d ℝ} {a a' : (n → ℝ) → d → ℝ} {b b' : E → d → ℝ} (e₀ : E)
    (hα : ∀ x, x ᵥ* F' + a' x ᵥ* ∑ i, K i + a x ᵥ* ∑ i, K' i
      = (x ᵥ* F + a x ᵥ* ∑ i, K i) ᵥ* Y)
    (hΔ : ∀ x e i, (b' e - a' x) ᵥ* K i + (b e - a x) ᵥ* K' i = ((b e - a x) ᵥ* K i) ᵥ* Y) :
    (∀ e, b' e ᵥ* ∑ i, K i = b e ᵥ* ((∑ i, K i) * Y - ∑ i, K' i)) ∧
      ∀ x, x ᵥ* F' = x ᵥ* (F * Y) := by
  -- the equations of the heads, added up
  have h1 : ∀ x e, (b' e - a' x) ᵥ* (∑ i, K i) + (b e - a x) ᵥ* (∑ i, K' i)
      = (b e - a x) ᵥ* ((∑ i, K i) * Y) := by
    intro x e
    rw [Finset.sum_mul, Matrix.vecMul_sum, Matrix.vecMul_sum, Matrix.vecMul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΔ x e i, Matrix.vecMul_vecMul]
  have h2 : ∀ x e, b' e ᵥ* (∑ i, K i) - b e ᵥ* ((∑ i, K i) * Y - ∑ i, K' i)
      = x ᵥ* (F * Y) - x ᵥ* F' := by
    intro x e
    have h3 := h1 x e
    have h4 := hα x
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at h4
    simp only [Matrix.sub_vecMul] at h3
    rw [Matrix.vecMul_sub]
    funext j
    have h5 := congrFun h3 j
    have h6 := congrFun h4 j
    simp only [Pi.add_apply, Pi.sub_apply] at h5 h6 ⊢
    linear_combination h5 + h6
  -- compare with `x = 0`
  have h3 : ∀ e, b' e ᵥ* ∑ i, K i = b e ᵥ* ((∑ i, K i) * Y - ∑ i, K' i) := by
    intro e
    have h4 := h2 0 e
    rwa [Matrix.zero_vecMul, Matrix.zero_vecMul, sub_self, sub_eq_zero] at h4
  refine ⟨h3, fun x => ?_⟩
  have h4 := h2 x e₀
  rw [h3 e₀, sub_self] at h4
  exact (sub_eq_zero.1 h4.symm).symm

/-- **One head at one timestep:** the difference of the two sides of its equation maps the rows
orthogonal to `v₀` to zero, and the equation holds for the target rows alone. -/
private theorem head_eq {E X : Type*} [Nonempty X] {K K' Y M₀ : Matrix d d ℝ} {a a' : X → d → ℝ}
    {b b' : E → d → ℝ} (e₀ : E) {v₀ : d → ℝ} (hv : v₀ ≠ 0) (hM : ∀ e, b' e = b e ᵥ* M₀)
    (hb₀ : ∀ e, b e ⬝ᵥ v₀ = 0)
    (hb : ∀ z : d → ℝ, z ⬝ᵥ v₀ = 0 → z ∈ Submodule.span ℝ {r | ∃ e e', r = b e - b e'})
    (hΔ : ∀ x e, (b' e - a' x) ᵥ* K + (b e - a x) ᵥ* K' = ((b e - a x) ᵥ* K) ᵥ* Y) :
    (∃ q : d → ℝ, M₀ * K + K' - K * Y = vecMulVec v₀ q) ∧
      ∀ x, a' x ᵥ* K + a x ᵥ* K' = a x ᵥ* (K * Y) := by
  have h1 : ∀ x e, b e ᵥ* (M₀ * K + K' - K * Y)
      = a' x ᵥ* K + a x ᵥ* K' - a x ᵥ* (K * Y) := by
    intro x e
    have h2 := hΔ x e
    rw [hM, Matrix.vecMul_vecMul] at h2
    simp only [Matrix.sub_vecMul, Matrix.vecMul_vecMul] at h2
    rw [Matrix.vecMul_sub, Matrix.vecMul_add]
    funext j
    have h3 := congrFun h2 j
    simp only [Pi.add_apply, Pi.sub_apply] at h3 ⊢
    linear_combination h3
  obtain ⟨x₀⟩ := ‹Nonempty X›
  -- the differences of the rows `b(e)`, and so all rows orthogonal to `v₀`, are mapped to zero
  have h2 : ∀ z : d → ℝ, z ⬝ᵥ v₀ = 0 → z ᵥ* (M₀ * K + K' - K * Y) = 0 := by
    intro z hz
    have h3 : Submodule.span ℝ {r | ∃ e e', r = b e - b e'}
        ≤ LinearMap.ker (Matrix.vecMulLinear (M₀ * K + K' - K * Y)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨e, e', rfl⟩
      show (b e - b e') ᵥ* _ = 0
      rw [Matrix.sub_vecMul, h1 x₀ e, h1 x₀ e', sub_self]
    exact h3 (hb z hz)
  refine ⟨exists_eq_vecMulVec hv h2, fun x => ?_⟩
  have h3 := h1 x e₀
  rw [h2 _ (hb₀ e₀)] at h3
  exact sub_eq_zero.1 h3.symm

omit [DecidableEq d] [DecidableEq k] in
/-- **The rows of another head:** `U` belongs to another head, so `U W_V = 0`. Then the rows `q_t`
are `f W_O D_t` with a row `f` that does not depend on `t`. -/
private theorem exists_row_factor {T : Type*} {WV WV' : Matrix d k ℝ} {WO WO' : Matrix k d ℝ}
    {U : Matrix k d ℝ} (hU : U * WV = 0) {M₀ : Matrix d d ℝ} {D D' Y : T → Matrix d d ℝ}
    {v₀ : d → ℝ} (hv : U *ᵥ v₀ ≠ 0) {q : T → d → ℝ}
    (h : ∀ t, M₀ * (WV * WO * D t) + ((WV' * WO + WV * WO') * D t + WV * WO * D' t)
      - WV * WO * D t * Y t = vecMulVec v₀ (q t)) :
    ∃ f : k → ℝ, ∀ t, q t = f ᵥ* WO ᵥ* D t := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hv
  rw [Pi.zero_apply] at hc
  refine ⟨((U *ᵥ v₀) c)⁻¹ • (U * (M₀ * WV + WV')) c, fun t => ?_⟩
  -- multiply by `U` from the left
  have h1 : U * (M₀ * WV + WV') * (WO * D t) = vecMulVec (U *ᵥ v₀) (q t) := by
    rw [← Matrix.mul_vecMulVec, ← h t]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, ← Matrix.mul_assoc, hU,
      Matrix.zero_mul, add_zero, sub_zero]
  -- the row `c`
  have h2 : (U * (M₀ * WV + WV')) c ᵥ* (WO * D t) = (U *ᵥ v₀) c • q t := by
    funext j
    exact congrFun (congrFun h1 c) j
  rw [Matrix.vecMul_vecMul, Matrix.smul_vecMul, h2, smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [DecidableEq d] [DecidableEq H] in
/-- **The heads together:** the equations of the heads, multiplied by the inverses `U_i` and `R_i`
of their matrices and added up. -/
private theorem sum_inverse {WV : H → Matrix d k ℝ} {WO : H → Matrix k d ℝ}
    {U : H → Matrix k d ℝ} {R : H → Matrix d k ℝ} (hU : ∀ i, U i * WV i = 1) {I : Matrix d d ℝ}
    (hR : ∑ i, R i * WO i = I) {B : H → Matrix d d ℝ} {D D' Y : Matrix d d ℝ}
    (h : ∀ i, B i * D + WV i * WO i * D' = WV i * WO i * (D * Y)) :
    (∑ i, R i * (U i * B i)) * D + I * D' = I * (D * Y) := by
  rw [← hR, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (fun A => R i * (U i * A)) (h i)
  simp only [Matrix.mul_add] at h1
  rw [Matrix.mul_assoc (WV i), Matrix.mul_assoc (WV i), ← Matrix.mul_assoc (U i) (WV i),
    ← Matrix.mul_assoc (U i) (WV i), hU, Matrix.one_mul, Matrix.one_mul] at h1
  simpa only [Matrix.mul_assoc] using h1

/-- **Several timesteps:** let the equations of `exists_rotation` hold for the first layer at all
timesteps `t`, with antisymmetric matrices `Y_t = P Y_t`. If the matrices are generic and there are
enough generic timesteps, then `Y_t = 0` for all `t`, the embedding moves by a multiple of the
all-ones row, the gates by one rescaling, `g_t' = κ ⊙ g_t`, and there is one matrix `M` with `a_t' =
a_t M`, `b' = b M` and `(W_{V,i} W_{O,i})' = -M W_{V,i} W_{O,i} - W_{V,i} W_{O,i} [κ]` for all
heads. The generic conditions:
* `hWV`, `hWO`: the matrices of all heads together are invertible;
* `hb`: the differences of the rows `b(e)` span the hyperplane;
* `hv₀`: a representation of `v₀` by the columns of all `W_{V,j}` uses those of every head;
* `hpair`: two of the rows `1/g_t` are linearly independent;
* `hrow`: no multiple of `1/g_t` but zero lies in the row space of a `W_{O,i}`;
* `hmono`: the relation for four indices at all timesteps has only the trivial solution. -/
theorem exists_common [Nontrivial H] (hd : 4 ≤ Fintype.card d) {T E n : Type*} [Fintype n]
    {WV WV' : H → Matrix d k ℝ} {WO WO' : H → Matrix k d ℝ} {g g' : T → d → ℝ}
    {E₀ E₀' : Matrix n d ℝ} {a a' : T → (n → ℝ) → d → ℝ} {b b' : E → d → ℝ} {v₀ : d → ℝ}
    {Y : T → Matrix d d ℝ} (hY : ∀ t, (Y t)ᵀ = -Y t) (hPY : ∀ t, centering d * Y t = Y t)
    (hα : ∀ t x, x ᵥ* E₀' ᵥ* centering d + a' t x ᵥ* ∑ i, outMat (g t) (WV i) (WO i)
        + a t x ᵥ* ∑ i, outMatDir (g t) (g' t) (WV i) (WV' i) (WO i) (WO' i)
      = (x ᵥ* E₀ ᵥ* centering d + a t x ᵥ* ∑ i, outMat (g t) (WV i) (WO i)) ᵥ* Y t)
    (hΔ : ∀ t x e i, (b' e - a' t x) ᵥ* outMat (g t) (WV i) (WO i)
        + (b e - a t x) ᵥ* outMatDir (g t) (g' t) (WV i) (WV' i) (WO i) (WO' i)
      = ((b e - a t x) ᵥ* outMat (g t) (WV i) (WO i)) ᵥ* Y t)
    (hWV : ∃ U : H → Matrix k d ℝ, (∀ i j, U i * WV j = if i = j then 1 else 0)
      ∧ ∑ i, WV i * U i = 1)
    (hWO : ∃ R : H → Matrix d k ℝ, (∀ i j, WO i * R j = if i = j then 1 else 0)
      ∧ ∑ i, R i * WO i = 1)
    (hb₀ : ∀ e, b e ⬝ᵥ v₀ = 0)
    (hb : ∀ z : d → ℝ, z ⬝ᵥ v₀ = 0 → z ∈ Submodule.span ℝ {r | ∃ e e', r = b e - b e'})
    (hv₀ : ∀ i (w : H → k → ℝ), v₀ = ∑ j, WV j *ᵥ w j → w i ≠ 0) (hg : ∀ t i, g t i ≠ 0)
    (hpair : ∃ t₁ t₂, LinearIndependent ℝ ![(g t₁)⁻¹, (g t₂)⁻¹])
    (hrow : ∀ t i (r : k → ℝ) (c : ℝ), r ᵥ* WO i = c • (g t)⁻¹ → c = 0)
    (hmono : ∀ (Z : Matrix d d ℝ) (i j l m : d), i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      (∀ t, Z i j * (g t j / g t i) + Z j i * (g t i / g t j) + Z l m * (g t m / g t l)
          + Z m l * (g t l / g t m)
        = Z i l * (g t l / g t i) + Z l i * (g t i / g t l) + Z j m * (g t m / g t j)
          + Z m j * (g t j / g t m)) → Z i j = 0) :
    ∃ (M : Matrix d d ℝ) (κ : d → ℝ), (∀ t, Y t = 0) ∧ E₀' * centering d = 0
      ∧ (∀ t, g' t = κ * g t) ∧ (∀ t x, a' t x = a t x ᵥ* M) ∧ (∀ e, b' e = b e ᵥ* M)
      ∧ ∀ i, WV' i * WO i + WV i * WO' i
        = -(M * (WV i * WO i)) - WV i * WO i * diagonal κ := by
  obtain ⟨U, hU, hU1⟩ := hWV
  obtain ⟨R, hR, hR1⟩ := hWO
  obtain ⟨t₁, t₂, hp⟩ := hpair
  have hUs : ∀ i, U i * WV i = 1 := fun i => by rw [hU, ite_eq_left rfl]
  have hUo : ∀ i j, i ≠ j → U i * WV j = 0 := fun i j hij => by rw [hU, ite_eq_right hij]
  -- `v₀` is not zero, and no `U_i v₀` is
  obtain ⟨i₀⟩ : Nonempty H := inferInstance
  have hv : v₀ ≠ 0 := fun h => hv₀ i₀ (fun _ => 0) (by simp [h]) rfl
  have hUv : ∀ i, U i *ᵥ v₀ ≠ 0 := fun i => hv₀ i (fun j => U j *ᵥ v₀) (by
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.sum_mulVec, hU1, Matrix.one_mulVec])
  -- there is a text token: the hyperplane is not zero
  obtain ⟨e₀⟩ : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    obtain ⟨i, -, hji, -⟩ := exists_two_more hd j j
    have h1 := hb (Pi.single i (v₀ j) - Pi.single j (v₀ i)) (by
      rw [sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm, sub_self])
    have h2 : {r | ∃ e e', r = b e - b e'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun r ⟨e, _⟩ => hE.elim e
    rw [h2, Submodule.span_empty, Submodule.mem_bot] at h1
    have h3 := congrFun h1 i
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm, sub_zero] at h3
    exact hj h3
  -- the matrices of the heads
  have hK : ∀ t i, outMat (g t) (WV i) (WO i)
      = WV i * WO i * (diagonal (g t) * centering d) := fun t i => Matrix.mul_assoc _ _ _
  have hK' : ∀ t i, outMatDir (g t) (g' t) (WV i) (WV' i) (WO i) (WO' i)
      = (WV' i * WO i + WV i * WO' i) * (diagonal (g t) * centering d)
        + WV i * WO i * (diagonal (g' t) * centering d) := fun t i => by
    rw [outMatDir, Matrix.mul_assoc _ (diagonal (g t)), Matrix.mul_assoc _ (diagonal (g' t))]
  -- Step 1: the sum over the heads
  have hsum := fun t => sum_heads (F := E₀ * centering d) (F' := E₀' * centering d) e₀
    (fun x => by simpa only [← Matrix.vecMul_vecMul] using hα t x) (hΔ t)
  -- Step 2: one matrix `M₀` for the text rows
  have hKsum : ∀ t, ∑ i, outMat (g t) (WV i) (WO i)
      = (∑ i, WV i * WO i) * (diagonal (g t) * centering d) := fun t => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hK t i
  have hC : (∑ i, WV i * WO i) * ∑ j, R j * U j = 1 := by
    rw [← hU1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (WO i), hR, ite_eq_right hj.symm, Matrix.zero_mul,
        Matrix.mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      Matrix.mul_assoc, ← Matrix.mul_assoc (WO i), hR, ite_eq_left rfl, Matrix.one_mul]
  obtain ⟨M₀, hM₀⟩ := exists_rows_matrix (b := b) (b' := b') (hg t₁) (hg t₂) hp hC
    (fun e => (congrArg _ (hKsum t₁)).symm.trans ((hsum t₁).1 e))
    (fun e => (congrArg _ (hKsum t₂)).symm.trans ((hsum t₂).1 e))
  -- Step 3: the equation of one head
  have hhead := fun t i => head_eq (K := outMat (g t) (WV i) (WO i))
    (K' := outMatDir (g t) (g' t) (WV i) (WV' i) (WO i) (WO' i)) (Y := Y t) (a := a t)
    (a' := a' t) e₀ hv hM₀ hb₀ hb fun x e => hΔ t x e i
  choose q hq using fun t i => (hhead t i).1
  simp only [hK, hK'] at hq
  -- Step 4: the rows of another head
  have hf : ∀ i, ∃ f : k → ℝ, ∀ t, q t i = f ᵥ* WO i ᵥ* (diagonal (g t) * centering d) := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    exact exists_row_factor (hUo j i hj) (hUv j) fun t => hq t i
  choose f hf using hf
  -- Step 5: the rows of the head itself
  have hB : ∀ t i, (M₀ * (WV i * WO i) + (WV' i * WO i + WV i * WO' i)
        - vecMulVec v₀ (f i ᵥ* WO i)) * (diagonal (g t) * centering d)
      + WV i * WO i * (diagonal (g' t) * centering d)
      = WV i * WO i * (diagonal (g t) * centering d * Y t) := by
    intro t i
    have h1 := hq t i
    rw [hf, ← vecMulVec_mul, sub_eq_iff_eq_add] at h1
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc M₀, ← Matrix.mul_assoc _ _ (Y t),
      sub_add_eq_add_sub, sub_eq_iff_eq_add, add_assoc, h1, add_comm]
  have hZ := fun t => sum_inverse hUs hR1 (hB t)
  -- Steps 6 and 7: the gates
  obtain ⟨κ, hY0, hκ⟩ := gates_rigid hd hY hg hmono fun t => by
    have h1 := hZ t
    rw [Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc (diagonal (g t)), hPY,
      ← Matrix.mul_assoc, ← Matrix.add_mul] at h1
    exact h1
  have hD' : ∀ t, diagonal (g' t) * centering d
      = diagonal κ * (diagonal (g t) * centering d) := by
    intro t
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hκ]
    rfl
  -- Step 8: the products `W_{V,i} W_{O,i}`
  have hC' : ∀ i, WV' i * WO i + WV i * WO' i
      = vecMulVec v₀ (f i ᵥ* WO i) - M₀ * (WV i * WO i) - WV i * WO i * diagonal κ := by
    intro i
    have h1 : ∀ t, (M₀ * (WV i * WO i) + (WV' i * WO i + WV i * WO' i)
        - vecMulVec v₀ (f i ᵥ* WO i) + WV i * WO i * diagonal κ)
          * (diagonal (g t) * centering d) = 0 := by
      intro t
      have h2 := hB t i
      rw [hY0, Matrix.mul_zero, Matrix.mul_zero, hD', ← Matrix.mul_assoc _ (diagonal κ),
        ← Matrix.add_mul] at h2
      exact h2
    have h2 := mat_eq_zero_of_two_gates (hg t₁) (hg t₂) hp (h1 t₁) (h1 t₂)
    rw [← sub_eq_zero, ← h2]
    abel
  -- the row `f = ∑ f_i U_i`
  have hfs : ∀ i, (∑ j, f j ᵥ* U j) ᵥ* WV i = f i := by
    intro i
    rw [Matrix.sum_vecMul, Finset.sum_eq_single i (fun j _ hj => by
      rw [Matrix.vecMul_vecMul, hUo j i hj, Matrix.vecMul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Matrix.vecMul_vecMul, hUs, Matrix.vecMul_one]
  refine ⟨M₀ - vecMulVec v₀ (∑ j, f j ᵥ* U j), κ, hY0, ?_, hκ, fun t x => ?_, fun e => ?_,
    fun i => ?_⟩
  · -- the embedding
    have h1 := (hsum t₁).2
    rw [hY0, Matrix.mul_zero] at h1
    classical
    funext i
    have h2 := h1 (Pi.single i 1)
    rw [Matrix.vecMul_zero, Matrix.single_one_vecMul] at h2
    exact h2
  · -- Step 9: the target rows
    have h1 : ∀ i, (a' t x - a t x ᵥ* M₀) ᵥ* WV i + (a t x ⬝ᵥ v₀) • f i = 0 := by
      intro i
      have h2 := (hhead t i).2 x
      rw [hY0, Matrix.mul_zero, Matrix.vecMul_zero, hK, hK', hD', hC',
        ← Matrix.mul_assoc _ (diagonal κ), ← Matrix.add_mul, sub_add_cancel,
        ← Matrix.vecMul_vecMul (a' t x) (WV i * WO i), ← Matrix.vecMul_vecMul (a t x) (_ - _),
        ← Matrix.add_vecMul] at h2
      have h3 : a' t x ᵥ* (WV i * WO i) + a t x ᵥ* (vecMulVec v₀ (f i ᵥ* WO i)
          - M₀ * (WV i * WO i))
          = ((a' t x - a t x ᵥ* M₀) ᵥ* WV i + (a t x ⬝ᵥ v₀) • f i) ᵥ* WO i := by
        rw [Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, Matrix.add_vecMul, Matrix.sub_vecMul,
          Matrix.sub_vecMul, Matrix.smul_vecMul]
        simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
        abel
      rw [h3] at h2
      -- it is a multiple of `1/g_t` in the row space of `W_{O,i}`
      obtain ⟨c, hc⟩ := exists_of_vecMul_gate (hg t) h2
      rw [hrow t i _ c hc, zero_smul] at hc
      have h4 := congrArg (fun r => r ᵥ* R i) hc
      simpa only [Matrix.vecMul_vecMul, hR, ite_true, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h4
    -- multiply by `U_i` and add up
    have h2 : ∑ i, ((a' t x - a t x ᵥ* M₀) ᵥ* WV i + (a t x ⬝ᵥ v₀) • f i) ᵥ* U i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h1, Matrix.zero_vecMul]
    simp only [Matrix.add_vecMul, Finset.sum_add_distrib, Matrix.vecMul_vecMul,
      Matrix.smul_vecMul, ← Finset.smul_sum] at h2
    rw [← Matrix.vecMul_sum, hU1, Matrix.vecMul_one] at h2
    rw [Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, ← sub_eq_zero, ← h2]
    abel
  · -- the text rows
    rw [Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, hb₀, zero_smul, sub_zero, hM₀]
  · -- the products `W_{V,i} W_{O,i}`
    rw [hC', Matrix.sub_mul, vecMulVec_mul, ← Matrix.vecMul_vecMul, hfs]
    abel

end Diffusion
