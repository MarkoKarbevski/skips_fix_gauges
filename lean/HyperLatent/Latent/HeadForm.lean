import HyperLatent.Layers.HeadForm
import HyperLatent.Layers.Kinds
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Latent attention as a layer of heads

Paper, Appendix A ("Layers"): for a head of a layer of latent attention,

  `val_i(b) = ν(b W_DKV) W_UV,i W_O,i`,
  `sc_i(a, b, δ) = ν(a W_DQ) (W_UQ,i W_UK,i^⊤ ν(b W_DKV)^⊤ + W_QR,i 𝓡^δ W_KR^⊤ b^⊤) / √(d_h + d_R)`.

Here the latent of the queries has its own normalization `ν'`, as in `HyperLatent/Latent/Defs.lean`.

"The matrices `W_O,i` are the writes of the layer." The scale `λ` multiplies `W_UQ,i` and `W_QR,i`
(Appendix B.2). Appendix B.3, "One MLA layer": equation (10), `∂val_i = 0` and
`∂sc_i(·, ·, δ) = 0` for `δ = 1, 2`, is solved. "By the scope, for almost all weights `S`, `Q_i` and
`[P | Y]` have independent columns, `[V_1 | … | V_H]` has rank `d_c`, and the columns of
`F_1, …, F_H` span `ℝ^{d_c' × 1}`", where `P`, `S`, `Y`, `Q_i` stand for `W_DKV`, `W_DQ`, `W_KR`,
`W_QR,i`, and `V_i = W_UV,i W_O,i`, `F_i = W_UQ,i W_UK,i^⊤`.

* `Normalization.row`: the normalization `ν` of one row; `Normalization.fderiv_row` its derivative,
  and `Normalization.exists_lie_of_stationary` the argument for the values and for the queries.
* `mlaVal`, `mlaScore`: the maps `val_i` and `sc_i`; `fderiv_mlaVal`, `fderiv_mlaScore` their
  derivatives along a direction of the weights.
* `exists_headForm_mla`: the head form.
* `MlaRegular`: the rank conditions on the weights quoted above.
* `mlaDir`: the directions of the maps (i) to (v) of Proposition 1.
* `finrank_flat_mla_le`: equation (10) leaves only these directions.

What the theorems use, `exists_freeForm_mla` and `hasSymmetries_mla`, is in the files
`HyperLatent/Latent/FreeForm.lean` and `HyperLatent/Latent/Directions.lean`.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

/-- The normalization `ν` of one row. -/
noncomputable def Normalization.row {m : Type*} [Fintype m] : Normalization → (m → ℝ) → m → ℝ
  | none, v => v
  | rms ε, v => Skips.rmsRow ε v

/-! ### The normalization of one row -/

namespace Normalization

variable {m : Type*} [Fintype m]

/-- The coefficient `α` in `ν(v) = v / √(α ‖v‖² + β)`: `0` without normalization, `1/m` for RMSNorm
on rows of width `m`. -/
noncomputable def coef (m : Type*) [Fintype m] : Normalization → ℝ
  | none => 0
  | rms _ => (Fintype.card m : ℝ)⁻¹

/-- The constant `β` in `ν(v) = v / √(α ‖v‖² + β)`: `1` without normalization, `ε` for RMSNorm. -/
def const : Normalization → ℝ
  | none => 1
  | rms ε => ε

/-- The number `ς = α ‖v‖² + β`; for RMSNorm it is `‖v‖²/m + ε`. -/
noncomputable def sq (ν : Normalization) (v : m → ℝ) : ℝ := ν.coef m * (v ⬝ᵥ v) + ν.const

/-- **One formula for both normalizations:** `ν(v) = v / √ς(v)`. -/
theorem row_eq (ν : Normalization) (v : m → ℝ) : ν.row v = (Real.sqrt (ν.sq v))⁻¹ • v := by
  cases ν with
  | none => simp only [row, sq, coef, const, zero_mul, zero_add, Real.sqrt_one, inv_one, one_smul]
  | rms ε => simp only [row, sq, coef, const, Skips.rmsRow, div_eq_inv_mul]

/-- `α ≥ 0`. -/
theorem coef_nonneg (ν : Normalization) : 0 ≤ ν.coef m := by
  cases ν with
  | none => exact le_rfl
  | rms ε => exact inv_nonneg.2 (Nat.cast_nonneg _)

/-- `β > 0`, since `ε > 0`. -/
theorem const_pos {ν : Normalization} (hν : ν.Pos) : 0 < ν.const := by
  cases ν with
  | none => exact one_pos
  | rms ε => exact hν

/-- `‖v‖² ≥ 0`. -/
private theorem dotProduct_self_nonneg_mlh (v : m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)

/-- `ς > 0`. -/
theorem sq_pos {ν : Normalization} (hν : ν.Pos) (v : m → ℝ) : 0 < ν.sq v :=
  add_pos_of_nonneg_of_pos (mul_nonneg ν.coef_nonneg (dotProduct_self_nonneg_mlh v)) (const_pos hν)

/-- `1 / √ς > 0`. -/
theorem sqrt_sq_inv_pos {ν : Normalization} (hν : ν.Pos) (v : m → ℝ) :
    0 < (Real.sqrt (ν.sq v))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (sq_pos hν v))

/-- `ν(0) = 0`. -/
theorem row_zero (ν : Normalization) : ν.row (0 : m → ℝ) = 0 := by
  rw [row_eq, smul_zero]

/-- `ς` is even. -/
theorem sq_neg (ν : Normalization) (v : m → ℝ) : ν.sq (-v) = ν.sq v := by
  rw [sq, sq, neg_dotProduct_neg]

/-- `ν` is odd. -/
theorem row_neg (ν : Normalization) (v : m → ℝ) : ν.row (-v) = -ν.row v := by
  rw [row_eq, row_eq, sq_neg, smul_neg]

/-- `ς(s v) = s² α ‖v‖² + β`. -/
theorem sq_smul (ν : Normalization) (s : ℝ) (v : m → ℝ) :
    ν.sq (s • v) = s ^ 2 * (ν.coef m * (v ⬝ᵥ v)) + ν.const := by
  rw [sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The normalization of one row is the row of the normalization. -/
theorem map_apply {T : Type*} (ν : Normalization) (h : Matrix T m ℝ) (t : T) :
    ν.map h t = ν.row (h t) := by
  cases ν <;> rfl

/-- Helper: `√` is analytic at a positive number, where it agrees with `x ↦ exp (log x / 2)`. -/
private theorem analyticAt_sqrt_mlh {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

/-- `ν` is analytic, since `ε > 0`. -/
theorem analyticOnNhd_row {ν : Normalization} (hν : ν.Pos) :
    AnalyticOnNhd ℝ (ν.row : (m → ℝ) → m → ℝ) Set.univ := by
  have h1 : (ν.row : (m → ℝ) → m → ℝ) = fun v i => (Real.sqrt (ν.sq v))⁻¹ * v i := by
    funext v i; rw [row_eq]; rfl
  rw [h1]
  refine AnalyticOnNhd.pi fun i v _ => ?_
  have h2 : ∀ j, AnalyticAt ℝ (fun v : m → ℝ => v j) v := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => ℝ) j).analyticAt v
  have h3 : AnalyticAt ℝ (fun v : m → ℝ => ν.sq v) v :=
    (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ => (h2 j).mul (h2 j))).add
      analyticAt_const
  exact (((analyticAt_sqrt_mlh (sq_pos hν v)).comp (f := fun v : m → ℝ => ν.sq v) h3).inv
    (Real.sqrt_pos.2 (sq_pos hν v)).ne').mul (h2 i)

/-- `ν` is differentiable. -/
theorem differentiable_row {ν : Normalization} (hν : ν.Pos) :
    Differentiable ℝ (ν.row : (m → ℝ) → m → ℝ) := fun v =>
  (analyticOnNhd_row hν v (Set.mem_univ v)).differentiableAt

/-- **The derivative of `ν`,** with `ς = ς(v)`: `(p - (α ⟨v, p⟩ / ς) v) / √ς`, equation (8). -/
theorem fderiv_row {ν : Normalization} (hν : ν.Pos) (v p : m → ℝ) :
    fderiv ℝ ν.row v p
      = (Real.sqrt (ν.sq v))⁻¹ • (p - (ν.coef m * (v ⬝ᵥ p) / ν.sq v) • v) := by
  have hς := sq_pos hν v
  have hs := Real.sqrt_pos.2 hς
  -- the line `v + τ p`, entry by entry
  have hl : ∀ i, HasDerivAt (fun τ : ℝ => (v + τ • p) i) (p i) 0 := fun i => by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (p i)).const_add (v i)
    rw [one_mul] at h
    exact h
  have hl' : HasDerivAt (fun τ : ℝ => v + τ • p) p 0 := hasDerivAt_pi.2 hl
  -- the derivative of `ς` along the line is `2 α ⟨v, p⟩`
  have h1 : HasDerivAt (fun τ : ℝ => ν.sq (v + τ • p)) (2 * (ν.coef m * (v ⬝ᵥ p))) 0 := by
    have h := ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hl i).fun_mul (hl i)).const_mul (ν.coef m)).add_const ν.const
    refine h.congr_deriv ?_
    have e : ∑ i, (p i * (v + (0 : ℝ) • p) i + (v + (0 : ℝ) • p) i * p i) = 2 * (v ⬝ᵥ p) := by
      rw [zero_smul, add_zero, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; ring
  -- so the derivative of `ν` along the line is as stated
  have h0 : v + (0 : ℝ) • p = v := by rw [zero_smul, add_zero]
  have h2 : HasDerivAt (fun τ : ℝ => ν.row (v + τ • p))
      ((Real.sqrt (ν.sq v))⁻¹ • (p - (ν.coef m * (v ⬝ᵥ p) / ν.sq v) • v)) 0 := by
    have h := ((h1.sqrt (by rw [h0]; exact hς.ne')).fun_inv
      (by rw [h0]; exact hs.ne')).fun_smul hl'
    simp only [row_eq]
    refine h.congr_deriv ?_
    rw [h0, Real.sq_sqrt hς.le, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  have h3 := ((differentiable_row hν) v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl' h0.symm
  exact h3.unique h2

/-- **`Dν` is injective:** a direction that does not move `ν(v)` is zero. -/
theorem eq_zero_of_fderiv_row {ν : Normalization} (hν : ν.Pos) {v p : m → ℝ}
    (h : fderiv ℝ ν.row v p = 0) : p = 0 := by
  have hς := sq_pos hν v
  rw [fderiv_row hν, smul_eq_zero_iff_right (sqrt_sq_inv_pos hν v).ne'] at h
  -- `p` is a multiple `c v` of `v`
  set c := ν.coef m * (v ⬝ᵥ p) / ν.sq v with hc
  have hp : p = c • v := sub_eq_zero.1 h
  -- and `c ς = α ⟨v, c v⟩` gives `c β = 0`
  have h1 : c * ν.sq v = c * (ν.coef m * (v ⬝ᵥ v)) := by
    have h2 : c * ν.sq v = ν.coef m * (v ⬝ᵥ p) := by rw [hc, div_mul_cancel₀ _ hς.ne']
    rw [h2]
    conv_lhs => rw [hp]
    rw [dotProduct_smul, smul_eq_mul]; ring
  have h3 : c * ν.const = 0 := by
    have : ν.sq v = ν.coef m * (v ⬝ᵥ v) + ν.const := rfl
    rw [this] at h1; linarith
  rw [hp, (mul_eq_zero.1 h3).resolve_right (const_pos hν).ne', zero_smul]

/-- `Dν(v)[v] = (β / ς) v / √ς`. -/
theorem fderiv_row_self {ν : Normalization} (hν : ν.Pos) (v : m → ℝ) :
    fderiv ℝ ν.row v v = ((Real.sqrt (ν.sq v))⁻¹ * (ν.const / ν.sq v)) • v := by
  have hς := (sq_pos hν v).ne'
  have e : v - (ν.coef m * (v ⬝ᵥ v) / ν.sq v) • v = (ν.const / ν.sq v) • v := by
    have h1 : ν.const / ν.sq v = 1 - ν.coef m * (v ⬝ᵥ v) / ν.sq v := by
      rw [eq_sub_iff_add_eq, ← add_div, add_comm]; exact div_self hς
    rw [h1, sub_smul, one_smul]
  rw [fderiv_row hν, e, smul_smul]

/-- A matrix `γ` belongs to `𝔤_ν` if `α c γ c^⊤ = 0` for all rows `c`. -/
theorem mem_lie_of_forall (ν : Normalization) {γ : Matrix m m ℝ}
    (h : ∀ c : m → ℝ, ν.coef m * (c ⬝ᵥ (c ᵥ* γ)) = 0) : γ ∈ ν.lie m := by
  classical
  cases ν with
  | none => exact Submodule.mem_top
  | rms ε =>
    show γᵀ = -γ
    ext i j
    -- the width is not zero
    have : Nonempty m := ⟨i⟩
    have hα : ((Fintype.card m : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h' : ∀ c : m → ℝ, c ⬝ᵥ (c ᵥ* γ) = 0 := fun c => (mul_eq_zero.1 (h c)).resolve_left hα
    -- the quadratic form vanishes at `e_i`, `e_j` and `e_i + e_j`
    have e : ∀ k l : m, (Pi.single k (1 : ℝ) : m → ℝ)
        ⬝ᵥ ((Pi.single l (1 : ℝ) : m → ℝ) ᵥ* γ) = γ l k :=
      fun k l => by rw [single_one_dotProduct, single_one_vecMul]; rfl
    have h1 := h' (Pi.single i 1 + Pi.single j 1)
    have h2 := h' (Pi.single i 1)
    have h3 := h' (Pi.single j 1)
    rw [add_vecMul, dotProduct_add, add_dotProduct, add_dotProduct, e, e, e, e] at h1
    rw [e] at h2 h3
    rw [transpose_apply, Matrix.neg_apply]
    linarith

/-- `c γ c^⊤ = 0` for `γ ∈ 𝔤_ν`, if `ν` is RMSNorm. -/
theorem coef_mul_of_mem_lie (ν : Normalization) {γ : Matrix m m ℝ} (h : γ ∈ ν.lie m) (c : m → ℝ) :
    ν.coef m * (c ⬝ᵥ (c ᵥ* γ)) = 0 := by
  cases ν with
  | none => exact zero_mul _
  | rms ε =>
    have h1 : γᵀ = -γ := h
    -- `c γ c^⊤` is equal to its negative
    have h2 : c ⬝ᵥ (c ᵥ* γ) = -(c ⬝ᵥ (c ᵥ* γ)) := by
      conv_lhs => rw [← mulVec_transpose, h1, neg_mulVec, dotProduct_neg, dotProduct_mulVec,
        dotProduct_comm]
    rw [show c ⬝ᵥ (c ᵥ* γ) = 0 by linarith, mul_zero]

/-- **`ν(v)` moves by `ν(v) γ`** along `v γ`, for `γ ∈ 𝔤_ν`. -/
theorem fderiv_row_vecMul {ν : Normalization} (hν : ν.Pos) {γ : Matrix m m ℝ} (h : γ ∈ ν.lie m)
    (v : m → ℝ) : fderiv ℝ ν.row v (v ᵥ* γ) = ν.row v ᵥ* γ := by
  rw [fderiv_row hν, coef_mul_of_mem_lie ν h, zero_div, zero_smul, sub_zero, row_eq, smul_vecMul]

/-- **The argument for the values and for the queries.** Let `P` have independent columns
(`L P = 1`) and let the columns `k_j` span. If `ν(b P) k_j` does not move for any `b` and `j`, when
`P` moves along `P'` and `k_j` along `k'_j`, then `P' = P γ` and `k'_j = -γ k_j` with `γ ∈ 𝔤_ν`.

The equation is `ς(b) b (P' k_j + P k'_j) = α (b P P'^⊤ b^⊤) (b P k_j)`. The paper uses that `ς` is
irreducible; here `b` and `2 b` are compared, that is, the powers of `s` at `s b`. -/
theorem exists_lie_of_stationary {ν : Normalization} (hν : ν.Pos) {d J : Type*} [Fintype d]
    [DecidableEq m] {P P' : Matrix d m ℝ} {L : Matrix m d ℝ} (hL : L * P = 1) {k k' : J → m → ℝ}
    (hk : ∀ c : m → ℝ, (∀ j, c ⬝ᵥ k j = 0) → c = 0)
    (h : ∀ b j, fderiv ℝ ν.row (b ᵥ* P) (b ᵥ* P') ⬝ᵥ k j + ν.row (b ᵥ* P) ⬝ᵥ k' j = 0) :
    ∃ γ ∈ ν.lie m, P' = P * γ ∧ ∀ j, k' j = -(γ *ᵥ k j) := by
  classical
  -- the equation without the roots
  have h1 : ∀ b j, ν.sq (b ᵥ* P) * ((b ᵥ* P') ⬝ᵥ k j + (b ᵥ* P) ⬝ᵥ k' j)
      = ν.coef m * ((b ᵥ* P) ⬝ᵥ (b ᵥ* P')) * ((b ᵥ* P) ⬝ᵥ k j) := by
    intro b j
    have h2 := h b j
    have hς := (sq_pos hν (b ᵥ* P)).ne'
    rw [fderiv_row hν, row_eq, smul_dotProduct, smul_dotProduct, ← smul_add,
      smul_eq_zero_iff_right (sqrt_sq_inv_pos hν _).ne', sub_dotProduct, smul_dotProduct,
      smul_eq_mul] at h2
    have h3 : (b ᵥ* P') ⬝ᵥ k j + (b ᵥ* P) ⬝ᵥ k' j
        = ν.coef m * ((b ᵥ* P) ⬝ᵥ (b ᵥ* P')) / ν.sq (b ᵥ* P) * ((b ᵥ* P) ⬝ᵥ k j) := by linarith
    rw [h3, ← mul_assoc, mul_div_cancel₀ _ hς]
  -- the first power of `s` at `s b`: `b P' k_j = - b P k'_j`
  have h2 : ∀ b j, (b ᵥ* P') ⬝ᵥ k j + (b ᵥ* P) ⬝ᵥ k' j = 0 := by
    intro b j
    have e1 := h1 b j
    have e2 := h1 ((2 : ℝ) • b) j
    simp only [smul_vecMul, sq_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e2
    rw [sq] at e1
    have e3 : ν.const * ((b ᵥ* P') ⬝ᵥ k j + (b ᵥ* P) ⬝ᵥ k' j) = 0 := by linarith
    exact (mul_eq_zero.1 e3).resolve_left (const_pos hν).ne'
  -- the third power: `α (b P P'^⊤ b^⊤) = 0`
  have h3 : ∀ b, ν.coef m * ((b ᵥ* P) ⬝ᵥ (b ᵥ* P')) = 0 := by
    intro b
    by_contra hne
    have h4 : b ᵥ* P = 0 := hk _ fun j => by
      have e := h1 b j
      rw [h2, mul_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hne
    exact hne (by rw [h4, zero_dotProduct, mul_zero])
  -- a row `p` with `p P = 0` satisfies `p P' = 0`, so `P' = P (L P')`
  have h5 : P' = P * (L * P') := by
    refine Matrix.ext_of_single_vecMul fun i => ?_
    set b : d → ℝ := Pi.single i 1
    have h6 : (b - b ᵥ* (P * L)) ᵥ* P = 0 := by
      rw [sub_vecMul, vecMul_vecMul, Matrix.mul_assoc, hL, Matrix.mul_one, sub_self]
    have h7 : (b - b ᵥ* (P * L)) ᵥ* P' = 0 := hk _ fun j => by
      have e := h2 (b - b ᵥ* (P * L)) j
      rwa [h6, zero_dotProduct, add_zero] at e
    rw [sub_vecMul, vecMul_vecMul, Matrix.mul_assoc, sub_eq_zero] at h7
    exact h7
  -- every row `c` is `b P` with `b = c L`
  have h6 : ∀ c : m → ℝ, (c ᵥ* L) ᵥ* P = c := fun c => by rw [vecMul_vecMul, hL, vecMul_one]
  have h7 : ∀ c : m → ℝ, (c ᵥ* L) ᵥ* P' = c ᵥ* (L * P') := fun c => vecMul_vecMul _ _ _
  refine ⟨L * P', mem_lie_of_forall ν fun c => ?_, h5, fun j => ?_⟩
  · have e := h3 (c ᵥ* L)
    rwa [h6, h7] at e
  · refine dotProduct_eq _ _ fun c => ?_
    have e := h2 (c ᵥ* L) j
    rw [h6, h7, ← dotProduct_mulVec] at e
    rw [dotProduct_comm, dotProduct_comm (-_), dotProduct_neg]
    linarith

end Normalization

/-! ### The maps of a head -/

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
variable {H dh dc dq dR : Type} [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc]
  [DecidableEq dc] [Fintype dq] [DecidableEq dq] [Fintype dR] [DecidableEq dR]

/-- The values of head `i` of a layer of latent attention:
`val_i(b) = ν(b W_DKV) W_UV,i W_O,i`. -/
noncomputable def mlaVal (ν : Normalization) (i : H)
    (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) (b : d → ℝ) : d → ℝ :=
  ν.row (b ᵥ* q.1.DKV) ᵥ* (q.1.UV i * headWrite q.2 i)

/-- The scores of head `i` of a layer of latent attention, with the kernel `Kr` of the pair of
tokens:
`sc_i(a, b) = ν'(a W_DQ) (W_UQ,i W_UK,i^⊤ ν(b W_DKV)^⊤ + W_QR,i Kr W_KR^⊤ b^⊤) / √(d_h + d_R)`,
where `ν'` is the normalization of the latent of the queries. -/
noncomputable def mlaScore (ν ν' : Normalization) (Kr : Matrix dR dR ℝ) (i : H)
    (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) (a b : d → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
    (ν'.row (a ᵥ* q.1.DQ) ⬝ᵥ ((q.1.UQ i * (q.1.UK i)ᵀ) *ᵥ ν.row (b ᵥ* q.1.DKV)
      + (q.1.QR i * Kr * (q.1.KR)ᵀ) *ᵥ b))

/-! ### Derivatives along a line, and analyticity -/

section Calculus

variable {l m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- The line `x + τ x'` has the derivative `x'`. -/
theorem hasDerivAt_line_mlh {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x x' : F) :
    HasDerivAt (fun τ : ℝ => x + τ • x') x' 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x
  rw [one_smul] at h
  exact h

/-- **The product rule for a row times a matrix.** -/
theorem hasDerivAt_vecMul_mlh {u : ℝ → m → ℝ} {M : ℝ → Matrix m n ℝ} {u' : m → ℝ}
    {M' : Matrix m n ℝ} {τ : ℝ} (hu : HasDerivAt u u' τ) (hM : HasDerivAt M M' τ) :
    HasDerivAt (fun τ => u τ ᵥ* M τ) (u' ᵥ* M τ + u τ ᵥ* M') τ := by
  refine hasDerivAt_pi.2 fun j => ?_
  -- entry `j` is a sum of products
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hasDerivAt_pi.1 hu i).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hM i) j)
  exact h.congr_deriv Finset.sum_add_distrib

/-- **The product rule for two matrices.** -/
theorem hasDerivAt_mul_mlh [Fintype l] {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ}
    {A' : Matrix l m ℝ} {B' : Matrix m n ℝ} {τ : ℝ} (hA : HasDerivAt A A' τ)
    (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B τ + A τ * B') τ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_vecMul_mlh (hasDerivAt_pi.1 hA i) hB

/-- The derivative of the transpose. -/
theorem hasDerivAt_transpose_mlh {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {τ : ℝ}
    (hA : HasDerivAt A A' τ) : HasDerivAt (fun τ => (A τ)ᵀ) A'ᵀ τ :=
  hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA i) j

/-- **The product rule for a matrix times a column.** -/
theorem hasDerivAt_mulVec_mlh {u : ℝ → n → ℝ} {M : ℝ → Matrix m n ℝ} {u' : n → ℝ}
    {M' : Matrix m n ℝ} {τ : ℝ} (hM : HasDerivAt M M' τ) (hu : HasDerivAt u u' τ) :
    HasDerivAt (fun τ => M τ *ᵥ u τ) (M' *ᵥ u τ + M τ *ᵥ u') τ := by
  have h := hasDerivAt_vecMul_mlh hu (hasDerivAt_transpose_mlh hM)
  simp only [vecMul_transpose] at h
  exact h.congr_deriv (add_comm _ _)

/-- **The product rule for the product of two rows.** -/
theorem hasDerivAt_dotProduct_mlh {u v : ℝ → m → ℝ} {u' v' : m → ℝ} {τ : ℝ}
    (hu : HasDerivAt u u' τ) (hv : HasDerivAt v v' τ) :
    HasDerivAt (fun τ => u τ ⬝ᵥ v τ) (u' ⬝ᵥ v τ + u τ ⬝ᵥ v') τ := by
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hasDerivAt_pi.1 hu i).fun_mul (hasDerivAt_pi.1 hv i)
  exact h.congr_deriv Finset.sum_add_distrib

/-- The derivative along a direction is the derivative along a line. -/
theorem fderiv_eq_of_line_mlh {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x x' : E} {y : F}
    (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun τ : ℝ => f (x + τ • x')) y 0) :
    fderiv ℝ f x x' = y := by
  have h0 : x = x + (0 : ℝ) • x' := by rw [zero_smul, add_zero]
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_mlh x x') h0).unique h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first component of an analytic map into a product is analytic. -/
theorem analyticOnNhd_fst_mlh {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F × G} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).1) Set.univ :=
  analyticOnNhd_fst.comp hf (Set.mapsTo_univ _ _)

/-- The second component of an analytic map into a product is analytic. -/
theorem analyticOnNhd_snd_mlh {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F × G} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).2) Set.univ :=
  analyticOnNhd_snd.comp hf (Set.mapsTo_univ _ _)

/-- A row times a matrix is analytic if both are. -/
theorem analyticOnNhd_vecMul_mlh {u : E → m → ℝ} {M : E → Matrix m n ℝ}
    (hu : AnalyticOnNhd ℝ u Set.univ) (hM : AnalyticOnNhd ℝ M Set.univ) :
    AnalyticOnNhd ℝ (fun x => u x ᵥ* M x) Set.univ := by
  refine AnalyticOnNhd.pi fun j => ?_
  exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
    (analyticOnNhd_pi_iff.1 hu i).mul (analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hM i) j)

/-- The product of two matrices is analytic if both are. -/
theorem analyticOnNhd_mul_mlh [Fintype l] {A : E → Matrix l m ℝ} {B : E → Matrix m n ℝ}
    (hA : AnalyticOnNhd ℝ A Set.univ) (hB : AnalyticOnNhd ℝ B Set.univ) :
    AnalyticOnNhd ℝ (fun x => A x * B x) Set.univ :=
  AnalyticOnNhd.pi fun i => analyticOnNhd_vecMul_mlh (analyticOnNhd_pi_iff.1 hA i) hB

/-- The transpose is analytic. -/
theorem analyticOnNhd_transpose_mlh {M : E → Matrix m n ℝ} (hM : AnalyticOnNhd ℝ M Set.univ) :
    AnalyticOnNhd ℝ (fun x => (M x)ᵀ) Set.univ :=
  AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun i =>
    analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hM i) j

/-- A matrix times a column is analytic if both are. -/
theorem analyticOnNhd_mulVec_mlh {u : E → n → ℝ} {M : E → Matrix m n ℝ}
    (hM : AnalyticOnNhd ℝ M Set.univ) (hu : AnalyticOnNhd ℝ u Set.univ) :
    AnalyticOnNhd ℝ (fun x => M x *ᵥ u x) Set.univ := by
  have h := analyticOnNhd_vecMul_mlh hu (analyticOnNhd_transpose_mlh hM)
  simp only [vecMul_transpose] at h
  exact h

/-- The product of two rows is analytic if both are. -/
theorem analyticOnNhd_dotProduct_mlh {u v : E → m → ℝ} (hu : AnalyticOnNhd ℝ u Set.univ)
    (hv : AnalyticOnNhd ℝ v Set.univ) : AnalyticOnNhd ℝ (fun x => u x ⬝ᵥ v x) Set.univ :=
  Finset.analyticOnNhd_fun_sum _ fun i _ =>
    (analyticOnNhd_pi_iff.1 hu i).mul (analyticOnNhd_pi_iff.1 hv i)

end Calculus

/-! ### The weights and their derivatives -/

/-- The weights of a layer of latent attention: the inner weights and the writes `W_O,i`. -/
abbrev MlaWt (d H dh dc dq dR : Type) : Type := MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- The eight matrices of the layer are analytic if the point of the weights is: `W_DKV`, `W_DQ`,
`W_KR`, `W_UQ,i`, `W_UK,i`, `W_UV,i`, `W_QR,i` and `W_O,i`. -/
theorem analyticOnNhd_mlaWt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → MlaWt d H dh dc dq dR} (hR : AnalyticOnNhd ℝ R Set.univ) :
    AnalyticOnNhd ℝ (fun x => (R x).1.DKV) Set.univ
      ∧ AnalyticOnNhd ℝ (fun x => (R x).1.DQ) Set.univ
      ∧ AnalyticOnNhd ℝ (fun x => (R x).1.KR) Set.univ
      ∧ (∀ i, AnalyticOnNhd ℝ (fun x => (R x).1.UQ i) Set.univ)
      ∧ (∀ i, AnalyticOnNhd ℝ (fun x => (R x).1.UK i) Set.univ)
      ∧ (∀ i, AnalyticOnNhd ℝ (fun x => (R x).1.UV i) Set.univ)
      ∧ (∀ i, AnalyticOnNhd ℝ (fun x => (R x).1.QR i) Set.univ)
      ∧ ∀ i, AnalyticOnNhd ℝ (fun x => headWrite (R x).2 i) Set.univ := by
  -- the projections of a product, one after the other
  have h1 := analyticOnNhd_fst_mlh hR
  have h2 := analyticOnNhd_snd_mlh h1
  have h3 := analyticOnNhd_snd_mlh h2
  have h4 := analyticOnNhd_snd_mlh h3
  have h5 := analyticOnNhd_snd_mlh h4
  have h6 := analyticOnNhd_snd_mlh h5
  exact ⟨analyticOnNhd_fst_mlh h1, analyticOnNhd_fst_mlh h2, analyticOnNhd_fst_mlh h3,
    analyticOnNhd_pi_iff.1 (analyticOnNhd_fst_mlh h4),
    analyticOnNhd_pi_iff.1 (analyticOnNhd_fst_mlh h5),
    analyticOnNhd_pi_iff.1 (analyticOnNhd_fst_mlh h6),
    analyticOnNhd_pi_iff.1 (analyticOnNhd_snd_mlh h6), fun i => AnalyticOnNhd.pi fun k =>
      analyticOnNhd_pi_iff.1 (analyticOnNhd_snd_mlh hR) (i, k)⟩

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **The values are analytic** in the weights and the row together. -/
theorem analyticOnNhd_mlaVal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Normalization} (hν : ν.Pos) (i : H) {R : E → MlaWt d H dh dc dq dR} {b : E → d → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) (hb : AnalyticOnNhd ℝ b Set.univ) :
    AnalyticOnNhd ℝ (fun x => mlaVal ν i (R x) (b x)) Set.univ := by
  obtain ⟨hP, -, -, -, -, hUV, -, hO⟩ := analyticOnNhd_mlaWt hR
  exact analyticOnNhd_vecMul_mlh
    ((Normalization.analyticOnNhd_row hν).comp (analyticOnNhd_vecMul_mlh hb hP)
      (Set.mapsTo_univ _ _)) (analyticOnNhd_mul_mlh (hUV i) (hO i))

/-- The column `k_i(b, δ) = F_i ν(b W_DKV)^⊤ + W_QR,i 𝓡^δ W_KR^⊤ b^⊤` of the paper, with
`F_i = W_UQ,i W_UK,i^⊤` and the kernel `Kr` in the place of `𝓡^δ`. -/
noncomputable def mlaCol (ν : Normalization) (Kr : Matrix dR dR ℝ) (i : H)
    (R : MlaIn d H dh dc dq dR) (b : d → ℝ) : dq → ℝ :=
  (R.UQ i * (R.UK i)ᵀ) *ᵥ ν.row (b ᵥ* R.DKV) + (R.QR i * Kr * R.KRᵀ) *ᵥ b

/-- The derivative of `k_i(b, δ)` at the inner weights `R` along the direction `R'`. -/
noncomputable def mlaColDir (ν : Normalization) (Kr : Matrix dR dR ℝ) (i : H)
    (R R' : MlaIn d H dh dc dq dR) (b : d → ℝ) : dq → ℝ :=
  (R'.UQ i * (R.UK i)ᵀ + R.UQ i * (R'.UK i)ᵀ) *ᵥ ν.row (b ᵥ* R.DKV)
    + (R.UQ i * (R.UK i)ᵀ) *ᵥ fderiv ℝ ν.row (b ᵥ* R.DKV) (b ᵥ* R'.DKV)
    + (R'.QR i * Kr * R.KRᵀ + R.QR i * Kr * R'.KRᵀ) *ᵥ b

omit [Fintype H] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- `sc_i(a, b, δ) = ν'(a W_DQ) k_i(b, δ) / √(d_h + d_R)`. -/
theorem mlaScore_eq (ν ν' : Normalization) (Kr : Matrix dR dR ℝ) (i : H)
    (q : MlaWt d H dh dc dq dR) (a b : d → ℝ) :
    mlaScore ν ν' Kr i q a b = (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
      (ν'.row (a ᵥ* q.1.DQ) ⬝ᵥ mlaCol ν Kr i q.1 b) := rfl

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **The scores are analytic** in the weights and the two rows together. -/
theorem analyticOnNhd_mlaScore {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos) (Kr : Matrix dR dR ℝ) (i : H)
    {R : E → MlaWt d H dh dc dq dR} {a b : E → d → ℝ} (hR : AnalyticOnNhd ℝ R Set.univ)
    (ha : AnalyticOnNhd ℝ a Set.univ) (hb : AnalyticOnNhd ℝ b Set.univ) :
    AnalyticOnNhd ℝ (fun x => mlaScore ν ν' Kr i (R x) (a x) (b x)) Set.univ := by
  obtain ⟨hP, hS, hY, hUQ, hUK, -, hQR, -⟩ := analyticOnNhd_mlaWt hR
  have hc := (Normalization.analyticOnNhd_row hν).comp (analyticOnNhd_vecMul_mlh hb hP)
    (Set.mapsTo_univ _ _)
  have hc' := (Normalization.analyticOnNhd_row hν').comp (analyticOnNhd_vecMul_mlh ha hS)
    (Set.mapsTo_univ _ _)
  have h1 := analyticOnNhd_mulVec_mlh
    (analyticOnNhd_mul_mlh (hUQ i) (analyticOnNhd_transpose_mlh (hUK i))) hc
  have h2 := analyticOnNhd_mulVec_mlh (analyticOnNhd_mul_mlh
    (analyticOnNhd_mul_mlh (hQR i) (analyticOnNhd_const (v := Kr)))
    (analyticOnNhd_transpose_mlh hY)) hb
  exact analyticOnNhd_const.mul (analyticOnNhd_dotProduct_mlh hc' (h1.add h2))

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **The derivative `∂val_i` of the values** along a direction `η` of the weights. -/
theorem fderiv_mlaVal {ν : Normalization} (hν : ν.Pos) (i : H) (q η : MlaWt d H dh dc dq dR)
    (b : d → ℝ) : fderiv ℝ (fun q' => mlaVal ν i q' b) q η
      = fderiv ℝ ν.row (b ᵥ* q.1.DKV) (b ᵥ* η.1.DKV) ᵥ* (q.1.UV i * headWrite q.2 i)
        + ν.row (b ᵥ* q.1.DKV)
          ᵥ* (η.1.UV i * headWrite q.2 i + q.1.UV i * headWrite η.2 i) := by
  refine fderiv_eq_of_line_mlh (analyticOnNhd_mlaVal hν i analyticOnNhd_id analyticOnNhd_const q
    (Set.mem_univ _)).differentiableAt ?_
  -- the latent `ν(b W_DKV)` along the line
  have h1 : HasDerivAt (fun τ : ℝ => b ᵥ* (q.1.DKV + τ • η.1.DKV)) (b ᵥ* η.1.DKV) 0 := by
    have h := hasDerivAt_line_mlh (b ᵥ* q.1.DKV) (b ᵥ* η.1.DKV)
    simpa only [vecMul_add, vecMul_smul] using h
  have h2 := (Normalization.differentiable_row hν (b ᵥ* q.1.DKV)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  -- the product rule
  have h3 := hasDerivAt_vecMul_mlh h2 (hasDerivAt_mul_mlh
    (hasDerivAt_line_mlh (q.1.UV i) (η.1.UV i))
    (hasDerivAt_line_mlh (headWrite q.2 i) (headWrite η.2 i)))
  refine h3.congr_deriv ?_
  simp only [Function.comp_apply, zero_smul, add_zero]

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **The derivative `∂sc_i` of the scores** along a direction `η` of the weights. -/
theorem fderiv_mlaScore {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos) (Kr : Matrix dR dR ℝ)
    (i : H) (q η : MlaWt d H dh dc dq dR) (a b : d → ℝ) :
    fderiv ℝ (fun q' => mlaScore ν ν' Kr i q' a b) q η
      = (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
        (fderiv ℝ ν'.row (a ᵥ* q.1.DQ) (a ᵥ* η.1.DQ) ⬝ᵥ mlaCol ν Kr i q.1 b
          + ν'.row (a ᵥ* q.1.DQ) ⬝ᵥ mlaColDir ν Kr i q.1 η.1 b) := by
  refine fderiv_eq_of_line_mlh (analyticOnNhd_mlaScore hν hν' Kr i analyticOnNhd_id
    analyticOnNhd_const analyticOnNhd_const q (Set.mem_univ _)).differentiableAt ?_
  -- the latents along the line
  have hl : ∀ {ν₀ : Normalization} (_ : ν₀.Pos) {n : Type} [Fintype n] (c : d → ℝ)
      (M M' : Matrix d n ℝ), HasDerivAt (fun τ : ℝ => ν₀.row (c ᵥ* (M + τ • M')))
        (fderiv ℝ ν₀.row (c ᵥ* M) (c ᵥ* M')) 0 := by
    intro ν₀ hν₀ n _ c M M'
    have h1 : HasDerivAt (fun τ : ℝ => c ᵥ* (M + τ • M')) (c ᵥ* M') 0 := by
      have h := hasDerivAt_line_mlh (c ᵥ* M) (c ᵥ* M')
      simpa only [vecMul_add, vecMul_smul] using h
    exact (Normalization.differentiable_row hν₀ (c ᵥ* M)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  -- the products of matrices along the line
  have h1 := hasDerivAt_mulVec_mlh (hasDerivAt_mul_mlh (hasDerivAt_line_mlh (q.1.UQ i) (η.1.UQ i))
    (hasDerivAt_transpose_mlh (hasDerivAt_line_mlh (q.1.UK i) (η.1.UK i))))
    (hl hν b q.1.DKV η.1.DKV)
  have h2 := hasDerivAt_mulVec_mlh (hasDerivAt_mul_mlh (hasDerivAt_mul_mlh
    (hasDerivAt_line_mlh (q.1.QR i) (η.1.QR i)) (hasDerivAt_const (0 : ℝ) Kr))
    (hasDerivAt_transpose_mlh (hasDerivAt_line_mlh q.1.KR η.1.KR))) (hasDerivAt_const (0 : ℝ) b)
  have h3 := (hasDerivAt_dotProduct_mlh (hl hν' a q.1.DQ η.1.DQ) (h1.fun_add h2)).const_mul
    (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero, mulVec_zero]
  rfl

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **The derivative of the values in the row `b`** along a direction `p`. -/
theorem fderiv_mlaVal_row {ν : Normalization} (hν : ν.Pos) (i : H) (q : MlaWt d H dh dc dq dR)
    (b p : d → ℝ) : fderiv ℝ (mlaVal ν i q) b p
      = fderiv ℝ ν.row (b ᵥ* q.1.DKV) (p ᵥ* q.1.DKV) ᵥ* (q.1.UV i * headWrite q.2 i) := by
  refine fderiv_eq_of_line_mlh (f := fun b' => mlaVal ν i q b') (analyticOnNhd_mlaVal hν i
    analyticOnNhd_const analyticOnNhd_id b (Set.mem_univ _)).differentiableAt ?_
  have h1 : HasDerivAt (fun τ : ℝ => (b + τ • p) ᵥ* q.1.DKV) (p ᵥ* q.1.DKV) 0 := by
    have h := hasDerivAt_line_mlh (b ᵥ* q.1.DKV) (p ᵥ* q.1.DKV)
    simpa only [add_vecMul, smul_vecMul] using h
  have h2 := (Normalization.differentiable_row hν (b ᵥ* q.1.DKV)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  have h3 := hasDerivAt_vecMul_mlh h2
    (hasDerivAt_const (0 : ℝ) (q.1.UV i * headWrite q.2 i))
  refine h3.congr_deriv ?_
  rw [vecMul_zero, add_zero]

/-! ### The head form -/

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] [Fintype T] [Fintype H] in
/-- The scores of the layer are the numbers `sc_i(v_t, v_s)`. -/
theorem mlaScores_apply (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization)
    (q : MlaWt d H dh dc dq dR) (v : Matrix T d ℝ) (i : H) (t s : T) :
    mlaScores K ν ν' q.1 v i t s = mlaScore ν ν' (K t s) i q (v t) (v s) := by
  -- the rows of the latents
  have h1 : ∀ (ν₀ : Normalization) {n : Type} [Fintype n] (M : Matrix d n ℝ) (r : T),
      ν₀.map (v * M) r = ν₀.row (v r ᵥ* M) := fun _ _ _ M r => by
    rw [Normalization.map_apply, Matrix.mul_apply_eq_vecMul]
  rw [mlaScores, Matrix.of_apply, mlaScore]
  congr 1
  rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul,
    Matrix.mul_apply_eq_vecMul v, h1, h1, dotProduct_add, ← dotProduct_mulVec, ← dotProduct_mulVec,
    ← mulVec_transpose (q.1.UK i), ← mulVec_transpose q.1.KR, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- **The output of the layer:** token `t` receives `∑_i ∑_s π^i_ts val_i(v_s)`. -/
theorem mlaLayer_apply (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν ν' : Normalization) (q : MlaWt d H dh dc dq dR) (v : Matrix T d ℝ) (t : T) :
    mlaLayer sees K ν ν' q.1 q.2 v t = ∑ i, ∑ t', Skips.attnWeights sees
      (Matrix.of fun r r' => mlaScore ν ν' (K r r') i q (v r) (v r')) t t'
        • mlaVal ν i q (v t') := by
  have h1 : ∀ i, (Matrix.of fun r r' => mlaScore ν ν' (K r r') i q (v r) (v r'))
      = mlaScores K ν ν' q.1 v i := fun i => by
    ext r r'
    rw [mlaScores_apply, Matrix.of_apply]
  -- the values of a token times the write `W_O,i`
  have h2 : ∀ i t', mlaVal ν i q (v t')
      = (ν.map (v * q.1.DKV) * q.1.UV i) t' ᵥ* headWrite q.2 i := fun i t' => by
    rw [mlaVal, Matrix.mul_apply_eq_vecMul, Normalization.map_apply, Matrix.mul_apply_eq_vecMul,
      vecMul_vecMul]
  funext j
  rw [Finset.sum_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  -- the rows of the write are the pairs of a head and a coordinate
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [mlaMap, Matrix.of_apply, Finset.sum_mul, vecMul, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dq] [DecidableEq dR] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq]
  [Fintype dR] in
/-- **The scale `λ` of a layer of latent attention** multiplies `W_UQ,i` and `W_QR,i`. -/
def mlaScale (lam : ℝ) : MlaWt d H dh dc dq dR →ₗ[ℝ] MlaWt d H dh dc dq dR where
  toFun q := ((q.1.DKV, q.1.DQ, q.1.KR, lam • q.1.UQ, q.1.UK, q.1.UV, lam • q.1.QR), q.2)
  map_add' _ _ := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (smul_add _ _ _)
    (Prod.ext rfl (Prod.ext rfl (smul_add _ _ _))))))) rfl
  map_smul' _ _ := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext
    (smul_comm _ _ _) (Prod.ext rfl (Prod.ext rfl (smul_comm _ _ _))))))) rfl

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dq] [DecidableEq dR] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq]
  [Fintype dR] in
/-- A positive scale can be undone. -/
theorem mlaScale_injective {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (mlaScale lam : MlaWt d H dh dc dq dR →ₗ[ℝ] MlaWt d H dh dc dq dR) := by
  intro q q' h
  have h1 : q.1.DKV = q'.1.DKV := congrArg (fun r => r.1.DKV) h
  have h2 : q.1.DQ = q'.1.DQ := congrArg (fun r => r.1.DQ) h
  have h3 : q.1.KR = q'.1.KR := congrArg (fun r => r.1.KR) h
  have h4 : lam • q.1.UQ = lam • q'.1.UQ := congrArg (fun r => r.1.UQ) h
  have h5 : q.1.UK = q'.1.UK := congrArg (fun r => r.1.UK) h
  have h6 : q.1.UV = q'.1.UV := congrArg (fun r => r.1.UV) h
  have h7 : lam • q.1.QR = lam • q'.1.QR := congrArg (fun r => r.1.QR) h
  have h8 : q.2 = q'.2 := congrArg (fun r => r.2) h
  exact Prod.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext
    (smul_right_injective _ hlam.ne' h4) (Prod.ext h5 (Prod.ext h6
      (smul_right_injective _ hlam.ne' h7))))))) h8

section Maps

variable (ν ν' : Normalization) (Kr : Matrix dR dR ℝ) (i : H) (q : MlaWt d H dh dc dq dR)
  (a b : d → ℝ)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dq] [DecidableEq dR] [Fintype H]

/-- The scale multiplies the scores. -/
theorem mlaScore_scale (lam : ℝ) :
    mlaScore ν ν' Kr i (mlaScale lam q) a b = lam * mlaScore ν ν' Kr i q a b := by
  show _ * (ν'.row (a ᵥ* q.1.DQ) ⬝ᵥ (((lam • q.1.UQ i) * (q.1.UK i)ᵀ) *ᵥ ν.row (b ᵥ* q.1.DKV)
    + ((lam • q.1.QR i) * Kr * (q.1.KR)ᵀ) *ᵥ b)) = _
  simp only [mlaScore, Matrix.smul_mul, smul_mulVec, ← smul_add, dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype dq] [Fintype dR] in
/-- The values are odd in `b`. -/
theorem mlaVal_neg : mlaVal ν i q (-b) = -mlaVal ν i q b := by
  rw [mlaVal, mlaVal, neg_vecMul, Normalization.row_neg, neg_vecMul]

/-- The scores are odd in `a`. -/
theorem mlaScore_neg_left : mlaScore ν ν' Kr i q (-a) b = -mlaScore ν ν' Kr i q a b := by
  rw [mlaScore, mlaScore, neg_vecMul, Normalization.row_neg, neg_dotProduct, mul_neg]

/-- The scores are odd in `b`. -/
theorem mlaScore_neg_right : mlaScore ν ν' Kr i q a (-b) = -mlaScore ν ν' Kr i q a b := by
  rw [mlaScore, mlaScore, neg_vecMul, Normalization.row_neg, mulVec_neg, mulVec_neg, ← neg_add,
    dotProduct_neg, mul_neg]

end Maps

omit [DecidableEq T] [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dq]
  [DecidableEq dR] in
/-- **The head form of a layer of latent attention,** with the maps `val_i` and `sc_i` of
Appendix A. -/
theorem exists_headForm_mla (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) (hν : ν.Pos) (hν' : ν'.Pos) :
    ∃ F : HeadForm (mlaSpec d sees H dh dc dq dR K ν ν') sees H,
      (∀ i q b, F.val i q b = mlaVal ν i q b)
        ∧ ∀ i r r' q a b, F.sc i r r' q a b = mlaScore ν ν' (K r r') i q a b := by
  exact ⟨{
    val := mlaVal ν
    sc := fun i r r' => mlaScore ν ν' (K r r') i
    bias := fun _ _ _ => 0
    scale := mlaScale
    out_eq := fun q v t => by
      simp only [add_zero]
      exact mlaLayer_apply sees K ν ν' q v t
    scale_injective := fun lam hlam => mlaScale_injective hlam
    val_scale := fun _ _ _ _ => rfl
    sc_scale := fun lam i r r' q a b => mlaScore_scale ν ν' (K r r') i q a b lam
    analytic_val := fun i => analyticOnNhd_mlaVal hν i analyticOnNhd_fst analyticOnNhd_snd
    analytic_sc := fun i r r' => analyticOnNhd_mlaScore hν hν' (K r r') i analyticOnNhd_fst
      (analyticOnNhd_fst_mlh analyticOnNhd_snd) (analyticOnNhd_snd_mlh analyticOnNhd_snd)
    val_neg := fun i q b => mlaVal_neg ν i q b
    sc_neg_left := fun i r r' q a b => mlaScore_neg_left ν ν' (K r r') i q a b
    sc_neg_right := fun i r r' q a b => mlaScore_neg_right ν ν' (K r r') i q a b },
    fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- **The rank conditions of the step "One MLA layer":** `W_DQ`, every `W_QR,i` and
`[W_DKV | W_KR]` have independent columns, `[V_1 | … | V_H]` has rank `d_c`, the columns of
`F_1, …, F_H` span `ℝ^{d_c'}`, and `W_UQ,i`, `W_UK,i`, `W_UV,i` and `W_O,i` have rank `d_h`. -/
structure MlaRegular (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) : Prop where
  rank_DQ : q.1.DQ.rank = Fintype.card dq
  rank_QR : ∀ i, (q.1.QR i).rank = Fintype.card dR
  rank_DKV_KR : (Matrix.fromCols q.1.DKV q.1.KR).rank = Fintype.card dc + Fintype.card dR
  values : ∀ c : dc → ℝ, (∀ i, c ᵥ* (q.1.UV i * headWrite q.2 i) = 0) → c = 0
  queries : ∀ c : dq → ℝ, (∀ i, c ᵥ* (q.1.UQ i * (q.1.UK i)ᵀ) = 0) → c = 0
  rank_UQ : ∀ i, (q.1.UQ i).rank = Fintype.card dh
  rank_UK : ∀ i, (q.1.UK i).rank = Fintype.card dh
  rank_UV : ∀ i, (q.1.UV i).rank = Fintype.card dh
  rank_O : ∀ i, (headWrite q.2 i).rank = Fintype.card dh

/-! ### The directions of the symmetries -/

section Algebra

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
  [DecidableEq p]

omit [Fintype p] [DecidableEq m] [DecidableEq p] in
/-- A matrix with independent columns has a left inverse. -/
theorem exists_left_inverse_mlh {A : Matrix m n ℝ} (h : A.rank = Fintype.card n) :
    ∃ L : Matrix n m ℝ, L * A = 1 :=
  Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 h)

omit [Fintype p] [DecidableEq m] [DecidableEq p] in
/-- A matrix with independent rows has a right inverse. -/
theorem exists_right_inverse_mlh {A : Matrix n m ℝ} (h : A.rank = Fintype.card n) :
    ∃ X : Matrix m n ℝ, A * X = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 h)

omit [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- **A product `U N` of full rank fixes its factors:** if `U` has independent columns, `N` has
independent rows and `U' N + U N' = 0`, then `U' = U κ` and `N' = -κ N`. -/
theorem exists_factor_mlh {U U' : Matrix p m ℝ} {N N' : Matrix m n ℝ} {L : Matrix m p ℝ}
    {X : Matrix n m ℝ} [Fintype p] (hL : L * U = 1) (hX : N * X = 1) (h : U' * N + U * N' = 0) :
    ∃ κ : Matrix m m ℝ, U' = U * κ ∧ N' = -(κ * N) := by
  have h1 : U' = U * -(N' * X) := by
    calc U' = U' * N * X := by rw [Matrix.mul_assoc, hX, Matrix.mul_one]
      _ = -(U * N') * X := by rw [eq_neg_of_add_eq_zero_left h]
      _ = U * -(N' * X) := by rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  refine ⟨-(N' * X), h1, ?_⟩
  -- multiply `U (κ N + N') = 0` by the left inverse of `U`
  have h2 : U * (-(N' * X) * N + N') = 0 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← h1, h]
  have h3 : -(N' * X) * N + N' = 0 := by
    calc -(N' * X) * N + N' = L * (U * (-(N' * X) * N + N')) := by
          rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
      _ = 0 := by rw [h2, Matrix.mul_zero]
  exact eq_neg_of_add_eq_zero_right h3

omit [DecidableEq m] [DecidableEq p] [Fintype p] in
/-- A matrix with a left inverse can be cancelled on the left. -/
theorem mul_left_cancel_mlh {Q : Matrix m n ℝ} {L : Matrix n m ℝ} (hL : L * Q = 1)
    {A B : Matrix n p ℝ} (h : Q * A = Q * B) : A = B := by
  rw [← Matrix.one_mul A, ← hL, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hL, Matrix.one_mul]

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- **The rotary part, for one head:** if `Q` has independent columns, `𝓡` is orthogonal and
`M 𝓡^δ = -Q 𝓡^δ ζ^⊤` for `δ = 1, 2`, then `ζ` commutes with `𝓡` and `M = -Q ζ^⊤`. -/
theorem commute_of_rotary_mlh {Q M : Matrix p m ℝ} [Fintype p] {L : Matrix m p ℝ}
    {Rot Z : Matrix m m ℝ} (hL : L * Q = 1) (hR : Rot ∈ Matrix.orthogonalGroup m ℝ)
    (h1 : M * Rot + Q * Rot * Zᵀ = 0) (h2 : M * (Rot * Rot) + Q * (Rot * Rot) * Zᵀ = 0) :
    Z * Rot = Rot * Z ∧ M = -(Q * Zᵀ) := by
  have r1 : Rot * Rotᵀ = 1 := (mem_orthogonalGroup_iff m ℝ).1 hR
  have r2 : Rotᵀ * Rot = 1 := (mem_orthogonalGroup_iff' m ℝ).1 hR
  -- the case `δ = 1` times `𝓡` and the case `δ = 2`: `Q 𝓡 ζ^⊤ 𝓡 = Q 𝓡² ζ^⊤`
  have h3 : Q * (Rot * (Zᵀ * Rot)) = Q * (Rot * (Rot * Zᵀ)) := by
    have e1 : M * (Rot * Rot) = -(Q * (Rot * (Zᵀ * Rot))) := by
      rw [← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h1, Matrix.neg_mul]
      simp only [Matrix.mul_assoc]
    have e2 : M * (Rot * Rot) = -(Q * (Rot * (Rot * Zᵀ))) := by
      rw [eq_neg_of_add_eq_zero_left h2]
      simp only [Matrix.mul_assoc]
    exact neg_injective (e1.symm.trans e2)
  -- cancel `Q` and `𝓡`
  have h4 : Zᵀ * Rot = Rot * Zᵀ := by
    refine mul_left_cancel_mlh r2 (mul_left_cancel_mlh hL h3)
  refine ⟨?_, ?_⟩
  · -- the transpose of `ζ^⊤ 𝓡 = 𝓡 ζ^⊤`
    have h5 : Rotᵀ * Z = Z * Rotᵀ := by
      have e := congrArg Matrix.transpose h4
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at e
    calc Z * Rot = Rot * (Rotᵀ * Z) * Rot := by rw [← Matrix.mul_assoc, r1, Matrix.one_mul]
      _ = Rot * Z := by rw [h5, Matrix.mul_assoc, Matrix.mul_assoc, r2, Matrix.mul_one]
  · -- cancel `𝓡` in the case `δ = 1`
    calc M = M * Rot * Rotᵀ := by rw [Matrix.mul_assoc, r1, Matrix.mul_one]
      _ = -(Q * Rot * Zᵀ) * Rotᵀ := by rw [eq_neg_of_add_eq_zero_left h1]
      _ = -(Q * Zᵀ) := by
        rw [Matrix.mul_assoc Q, ← h4, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Rot,
          r1, Matrix.mul_one]

end Algebra

/-- The space of the matrices `γ`, `γ'`, `ζ`, `κ_i` and `κ'_i`, the tangent space at the identity of
the matrices `G`, `G'`, `Z`, `K_i` and `K'_i` of Proposition 1. -/
abbrev MlaLie (H dh dc dq dR : Type) [Fintype dc] [Fintype dq] [Fintype dR] (ν ν' : Normalization)
    (Rot : Matrix dR dR ℝ) : Type :=
  ν.lie dc × ν'.lie dq × Skips.commutant Rot × (H → Matrix dh dh ℝ) × (H → Matrix dh dh ℝ)

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] [DecidableEq dh] [DecidableEq dc]
  [DecidableEq dq] [DecidableEq dR] [Fintype H] in
/-- **The directions of the maps (i) to (v) of Proposition 1** at the weights `q`: with
`G = I + γ`, `G' = I + γ'`, `Z = I + ζ`, `K_i = I + κ_i` and `K'_i = I + κ'_i`, to first order. -/
def mlaDir (ν ν' : Normalization) (Rot : Matrix dR dR ℝ) (q : MlaWt d H dh dc dq dR) :
    MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] MlaWt d H dh dc dq dR where
  toFun x := ((q.1.DKV * (x.1 : Matrix dc dc ℝ), q.1.DQ * (x.2.1 : Matrix dq dq ℝ),
    q.1.KR * (x.2.2.1 : Matrix dR dR ℝ),
    fun i => q.1.UQ i * x.2.2.2.1 i - (x.2.1 : Matrix dq dq ℝ) * q.1.UQ i,
    fun i => -(q.1.UK i * (x.2.2.2.1 i)ᵀ) - (x.1 : Matrix dc dc ℝ) * q.1.UK i,
    fun i => q.1.UV i * x.2.2.2.2 i - (x.1 : Matrix dc dc ℝ) * q.1.UV i,
    fun i => -(q.1.QR i * (x.2.2.1 : Matrix dR dR ℝ)ᵀ) - (x.2.1 : Matrix dq dq ℝ) * q.1.QR i),
    Matrix.of fun p k => -(x.2.2.2.2 p.1 * headWrite q.2 p.1) p.2 k)
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext ?_ ?_)))))) ?_
    · exact Matrix.mul_add _ _ _
    · exact Matrix.mul_add _ _ _
    · exact Matrix.mul_add _ _ _
    · funext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.mul_add,
        Matrix.add_mul]
      abel
    · funext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.transpose_add]
      abel
    · funext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.mul_add,
        Matrix.add_mul]
      abel
    · funext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.transpose_add]
      abel
    · ext p k
      simp only [Prod.snd_add, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, Matrix.add_mul]
      ring
  map_smul' c x := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext ?_ ?_)))))) ?_
    · exact Matrix.mul_smul _ _ _
    · exact Matrix.mul_smul _ _ _
    · exact Matrix.mul_smul _ _ _
    · funext i
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, RingHom.id_apply]
    · funext i
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, RingHom.id_apply, Matrix.transpose_smul, smul_neg]
    · funext i
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, RingHom.id_apply]
    · funext i
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, RingHom.id_apply, Matrix.transpose_smul, smul_neg]
    · ext p k
      simp only [Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.smul_mul, RingHom.id_apply, smul_neg]

omit [DecidableEq dh] [DecidableEq dc] [DecidableEq dq] [DecidableEq dR] in
/-- **The number of the directions:** `dim 𝔤_ν(d_c) + dim 𝔤_ν'(d_c') + 2 H d_h² + r`. -/
theorem finrank_mlaLie (ν ν' : Normalization) (Rot : Matrix dR dR ℝ) :
    Module.finrank ℝ (MlaLie H dh dc dq dR ν ν' Rot)
      = ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
        + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot) := by
  have h : Module.finrank ℝ (H → Matrix dh dh ℝ) = Fintype.card H * Fintype.card dh ^ 2 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Module.finrank_matrix, Module.finrank_self,
      mul_one, smul_eq_mul, Finset.card_univ, pow_two]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, h,
    Normalization.finrank_lie, Normalization.finrank_lie]
  ring

/-! ### Equation (10) for one layer -/

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dq] [DecidableEq dR] in
/-- **The values.** If no value moves along `η`, then `W_DKV` moves along `W_DKV γ` with
`γ ∈ 𝔤_ν(d_c)`, and `V_i = W_UV,i W_O,i` along `-γ V_i`. -/
theorem exists_lie_values {ν : Normalization} (hν : ν.Pos) {q η : MlaWt d H dh dc dq dR}
    {L : Matrix dc d ℝ} (hL : L * q.1.DKV = 1)
    (hq : ∀ c : dc → ℝ, (∀ i, c ᵥ* (q.1.UV i * headWrite q.2 i) = 0) → c = 0)
    (h : ∀ i b, fderiv ℝ (fun q' => mlaVal ν i q' b) q η = 0) :
    ∃ γ ∈ ν.lie dc, η.1.DKV = q.1.DKV * γ ∧ ∀ i,
      η.1.UV i * headWrite q.2 i + q.1.UV i * headWrite η.2 i
        = -(γ * (q.1.UV i * headWrite q.2 i)) := by
  -- the columns `k_(i, j)` are the columns of the matrices `V_i`
  obtain ⟨γ, hγ, h1, h2⟩ := Normalization.exists_lie_of_stationary hν (J := H × d) hL
    (k := fun j c => (q.1.UV j.1 * headWrite q.2 j.1) c j.2)
    (k' := fun j c => (η.1.UV j.1 * headWrite q.2 j.1 + q.1.UV j.1 * headWrite η.2 j.1) c j.2)
    (fun c hc => hq c fun i => funext fun j => hc (i, j)) fun b j => by
      have e := h j.1 b
      rw [fderiv_mlaVal hν] at e
      exact congrFun e j.2
  exact ⟨γ, hγ, h1, fun i => Matrix.ext fun c j => congrFun (h2 (i, j)) c⟩

omit [DecidableEq d] [DecidableEq dh] [DecidableEq dR] in
/-- **The queries.** If no score with one of the kernels `Kr δ` moves along `η`, then `W_DQ` moves
along `W_DQ γ'` with `γ' ∈ 𝔤_ν'(d_c')`, and the columns `k_i(b, δ)` along `-γ' k_i(b, δ)`. -/
theorem exists_lie_queries {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos) {ι : Type*}
    [Nonempty ι]
    (Kr : ι → Matrix dR dR ℝ) {q η : MlaWt d H dh dc dq dR} {L : Matrix dq d ℝ}
    (hL : L * q.1.DQ = 1) {L₁ : Matrix dc d ℝ} (hP : L₁ * q.1.DKV = 1) (hY : L₁ * q.1.KR = 0)
    (hq : ∀ c : dq → ℝ, (∀ i, c ᵥ* (q.1.UQ i * (q.1.UK i)ᵀ) = 0) → c = 0)
    (h : ∀ δ i a b, fderiv ℝ (fun q' => mlaScore ν ν' (Kr δ) i q' a b) q η = 0) :
    ∃ γ' ∈ ν'.lie dq, η.1.DQ = q.1.DQ * γ' ∧ ∀ δ i b,
      mlaColDir ν (Kr δ) i q.1 η.1 b = -(γ' *ᵥ mlaCol ν (Kr δ) i q.1 b) := by
  -- the columns `k_i(b, δ)` span: at `b = c L₁` they are `F_i ν(c)^⊤`
  have hspan : ∀ c : dq → ℝ, (∀ j : ι × H × (d → ℝ),
      c ⬝ᵥ mlaCol ν (Kr j.1) j.2.1 q.1 j.2.2 = 0) → c = 0 := by
    intro c hc
    refine hq c fun i => dotProduct_eq _ _ fun u => ?_
    have e := hc (Classical.arbitrary ι, i, u ᵥ* L₁)
    have e1 : (u ᵥ* L₁) ᵥ* q.1.DKV = u := by rw [vecMul_vecMul, hP, vecMul_one]
    have e2 : (q.1.KR)ᵀ *ᵥ (u ᵥ* L₁) = 0 := by
      rw [mulVec_transpose, vecMul_vecMul, hY, vecMul_zero]
    simp only [mlaCol] at e
    rw [e1, ← mulVec_mulVec (u ᵥ* L₁), e2, mulVec_zero, add_zero, Normalization.row_eq, mulVec_smul,
      dotProduct_smul, dotProduct_mulVec] at e
    rw [zero_dotProduct]
    exact (mul_eq_zero.1 e).resolve_left (Normalization.sqrt_sq_inv_pos hν u).ne'
  obtain ⟨γ', hγ', h1, h2⟩ := Normalization.exists_lie_of_stationary hν' (J := ι × H × (d → ℝ)) hL
    (k := fun j => mlaCol ν (Kr j.1) j.2.1 q.1 j.2.2)
    (k' := fun j => mlaColDir ν (Kr j.1) j.2.1 q.1 η.1 j.2.2) hspan fun a j => by
      by_cases hw : (0 : ℝ) < Fintype.card dh + Fintype.card dR
      · -- the factor `1 / √(d_h + d_R)` is not zero
        have e := h j.1 j.2.1 a j.2.2
        rw [fderiv_mlaScore hν hν'] at e
        exact (mul_eq_zero.1 e).resolve_left (inv_pos.2 (Real.sqrt_pos.2 hw)).ne'
      · -- without a coordinate of the heads there is none of the latent `c'`
        have h3 : IsEmpty dh := by
          rw [← Fintype.card_eq_zero_iff]
          by_contra hne
          have h4 : (0 : ℝ) < Fintype.card dh := Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)
          exact hw (add_pos_of_pos_of_nonneg h4 (Nat.cast_nonneg _))
        have h4 : ∀ c : dq → ℝ, c = 0 := fun c => hq c fun i => by
          have e : q.1.UQ i * (q.1.UK i)ᵀ = 0 := by
            ext k l
            exact Finset.sum_of_isEmpty _
          rw [e, vecMul_zero]
        rw [h4 (mlaCol _ _ _ _ _), h4 (mlaColDir _ _ _ _ _ _), dotProduct_zero, dotProduct_zero,
          add_zero]
  exact ⟨γ', hγ', h1, fun δ i b => h2 (δ, i, b)⟩

omit [DecidableEq d] [Fintype H] [DecidableEq dh] [DecidableEq dq] in
/-- **Equation (12) of the paper,** in the coordinates of `[W_DKV | W_KR]`: if
`(A_i) ν(b P)^⊤ + (M_i 𝓡^δ Y^⊤ + Q_i 𝓡^δ Y'^⊤) b^⊤ = 0` for all `b` and `δ = 1, 2`, then `A_i = 0`,
and there is a matrix `ζ` that commutes with `𝓡`, with `Y' = Y ζ` and `M_i = -Q_i ζ^⊤`. -/
theorem exists_commutant_rotary [Nonempty H] {ν : Normalization} (hν : ν.Pos)
    {Rot : Matrix dR dR ℝ} (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hR1 : IsUnit (Rot - 1).det)
    {P : Matrix d dc ℝ} {Y Y' : Matrix d dR ℝ} {L₁ : Matrix dc d ℝ} {L₂ : Matrix dR d ℝ}
    (h11 : L₁ * P = 1) (h12 : L₁ * Y = 0) (h21 : L₂ * P = 0) (h22 : L₂ * Y = 1)
    {Q M : H → Matrix dq dR ℝ} {LQ : H → Matrix dR dq ℝ} (hQ : ∀ i, LQ i * Q i = 1)
    {A : H → Matrix dq dc ℝ}
    (h : ∀ i b, ∀ Kr ∈ ({Rot, Rot * Rot} : Set (Matrix dR dR ℝ)),
      A i *ᵥ ν.row (b ᵥ* P) + (M i * Kr * Yᵀ + Q i * Kr * Y'ᵀ) *ᵥ b = 0) :
    (∀ i, A i = 0) ∧ ∃ ζ : Matrix dR dR ℝ, ζ * Rot = Rot * ζ ∧ Y' = Y * ζ
      ∧ ∀ i, M i = -(Q i * ζᵀ) := by
  classical
  have r2 : Rotᵀ * Rot = 1 := (mem_orthogonalGroup_iff' dR ℝ).1 hR
  -- first `b P = 0`: the rows `b = r L₂` give the matrix `ζ = L₂ Y'`
  have h1 : ∀ i, ∀ Kr ∈ ({Rot, Rot * Rot} : Set (Matrix dR dR ℝ)),
      M i * Kr + Q i * Kr * (L₂ * Y')ᵀ = 0 := by
    intro i Kr hKr
    refine Matrix.ext_of_mulVec_single fun j => ?_
    set r : dR → ℝ := Pi.single j 1
    have e := h i (r ᵥ* L₂) Kr hKr
    have e1 : (r ᵥ* L₂) ᵥ* P = 0 := by rw [vecMul_vecMul, h21, vecMul_zero]
    have e2 : Yᵀ *ᵥ (r ᵥ* L₂) = r := by rw [mulVec_transpose, vecMul_vecMul, h22, vecMul_one]
    have e3 : Y'ᵀ *ᵥ (r ᵥ* L₂) = (L₂ * Y')ᵀ *ᵥ r := by
      rw [mulVec_transpose, vecMul_vecMul, mulVec_transpose]
    rw [e1, Normalization.row_zero, mulVec_zero, zero_add, add_mulVec, ← mulVec_mulVec _ _ Yᵀ, e2,
      ← mulVec_mulVec _ _ Y'ᵀ, e3, mulVec_mulVec] at e
    rw [add_mulVec, e, zero_mulVec]
  have h2 : ∀ i, (L₂ * Y') * Rot = Rot * (L₂ * Y') ∧ M i = -(Q i * (L₂ * Y')ᵀ) := fun i =>
    commute_of_rotary_mlh (hQ i) hR (h1 i Rot (Or.inl rfl)) (h1 i (Rot * Rot) (Or.inr rfl))
  -- for a head `i₀`: `Q 𝓡` can be cancelled
  let i₀ : H := Classical.arbitrary H
  have hc : ∀ x : dR → ℝ, (Q i₀ * Rot) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have e := congrArg (fun y => (Rotᵀ * LQ i₀) *ᵥ y) hx
    simp only [mulVec_mulVec, mulVec_zero] at e
    rwa [Matrix.mul_assoc, ← Matrix.mul_assoc (LQ i₀), hQ, Matrix.one_mul, r2, one_mulVec] at e
  -- if also `b Y = 0`, then `b Y' = 0`
  have h3 : ∀ b : d → ℝ, b ᵥ* P = 0 → b ᵥ* Y = 0 → b ᵥ* Y' = 0 := by
    intro b hbP hbY
    have e := h i₀ b Rot (Or.inl rfl)
    rw [hbP, Normalization.row_zero, mulVec_zero, zero_add, add_mulVec, ← mulVec_mulVec _ _ Yᵀ,
      mulVec_transpose Y, hbY, mulVec_zero, zero_add, ← mulVec_mulVec, mulVec_transpose] at e
    exact hc _ e
  -- then the rows `b = c L₁`, where `b P = c` and `b Y = 0`
  have h4 : ∀ i (c : dc → ℝ), ∀ Kr ∈ ({Rot, Rot * Rot} : Set (Matrix dR dR ℝ)),
      A i *ᵥ ν.row c + (Q i * Kr) *ᵥ (c ᵥ* (L₁ * Y')) = 0 := by
    intro i c Kr hKr
    have e := h i (c ᵥ* L₁) Kr hKr
    rwa [vecMul_vecMul, h11, vecMul_one, add_mulVec, ← mulVec_mulVec _ _ Yᵀ, mulVec_transpose Y,
      vecMul_vecMul, h12, vecMul_zero, mulVec_zero, zero_add, ← mulVec_mulVec, mulVec_transpose,
      vecMul_vecMul] at e
  -- the difference of the cases `δ = 2` and `δ = 1`: `Q 𝓡 (𝓡 - I) (c L₁ Y')^⊤ = 0`
  have h5 : ∀ c : dc → ℝ, c ᵥ* (L₁ * Y') = 0 := by
    intro c
    have e1 := h4 i₀ c Rot (Or.inl rfl)
    have e2 := h4 i₀ c (Rot * Rot) (Or.inr rfl)
    have e3 : (Q i₀ * Rot) *ᵥ ((Rot - 1) *ᵥ (c ᵥ* (L₁ * Y'))) = 0 := by
      rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, sub_mulVec, Matrix.mul_assoc]
      exact sub_eq_zero.2 (add_left_cancel (e2.trans e1.symm))
    have e4 := congrArg (fun y => (Rot - 1)⁻¹ *ᵥ y) (hc _ e3)
    simp only [mulVec_mulVec, mulVec_zero] at e4
    rwa [Matrix.nonsing_inv_mul _ hR1, one_mulVec] at e4
  refine ⟨fun i => ?_, L₂ * Y', (h2 i₀).1, ?_, fun i => (h2 i).2⟩
  · -- so `A_i ν(c)^⊤ = 0` for all `c`
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have e := h4 i (Pi.single j 1) Rot (Or.inl rfl)
    rw [h5, mulVec_zero, add_zero, Normalization.row_eq, mulVec_smul] at e
    rw [zero_mulVec]
    exact (smul_eq_zero.1 e).resolve_left (Normalization.sqrt_sq_inv_pos hν _).ne'
  · -- `Y' = Y ζ`: the row `b - b P L₁ - b Y L₂` is annihilated by `P` and `Y`
    refine Matrix.ext_of_single_vecMul fun j => ?_
    set b : d → ℝ := Pi.single j 1
    have e := h3 (b - b ᵥ* (P * L₁) - b ᵥ* (Y * L₂))
      (by rw [sub_vecMul, sub_vecMul, vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc,
        Matrix.mul_assoc, h11, h21, Matrix.mul_one, Matrix.mul_zero, vecMul_zero, sub_self,
        sub_zero])
      (by rw [sub_vecMul, sub_vecMul, vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc,
        Matrix.mul_assoc, h12, h22, Matrix.mul_one, Matrix.mul_zero, vecMul_zero, sub_zero,
        sub_self])
    rw [sub_vecMul, sub_vecMul, vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← vecMul_vecMul _ P, h5, sub_zero, sub_eq_zero] at e
    exact e

omit [DecidableEq d] in
/-- **Equation (10) for one layer:** at weights with the rank conditions, a direction along which no
value and no score moves is a direction of the maps (i) to (v). -/
theorem exists_mlaDir_eq [Nonempty H] {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos)
    {Rot : Matrix dR dR ℝ} (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hR1 : IsUnit (Rot - 1).det)
    {q : MlaWt d H dh dc dq dR} (hq : MlaRegular q) {η : MlaWt d H dh dc dq dR}
    (h1 : ∀ i b, fderiv ℝ (fun q' => mlaVal ν i q' b) q η = 0)
    (h2 : ∀ i a b, fderiv ℝ (fun q' => mlaScore ν ν' Rot i q' a b) q η = 0
      ∧ fderiv ℝ (fun q' => mlaScore ν ν' (Rot * Rot) i q' a b) q η = 0) :
    ∃ x, mlaDir ν ν' Rot q x = η := by
  -- left inverses of the matrices of the layer
  obtain ⟨L, hL⟩ := exists_left_inverse_mlh (A := Matrix.fromCols q.1.DKV q.1.KR)
    (by rw [hq.rank_DKV_KR, Fintype.card_sum])
  have hL' : Matrix.fromBlocks (L.toRows₁ * q.1.DKV) (L.toRows₁ * q.1.KR) (L.toRows₂ * q.1.DKV)
      (L.toRows₂ * q.1.KR) = Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromRows_mul_fromCols, Matrix.fromRows_toRows, hL, Matrix.fromBlocks_one]
  obtain ⟨h11, h12, h21, h22⟩ := Matrix.fromBlocks_inj.1 hL'
  obtain ⟨LS, hLS⟩ := exists_left_inverse_mlh hq.rank_DQ
  choose LQ hLQ using fun i => exists_left_inverse_mlh (hq.rank_QR i)
  choose LUQ hLUQ using fun i => exists_left_inverse_mlh (hq.rank_UQ i)
  choose LUK hLUK using fun i => exists_left_inverse_mlh (hq.rank_UK i)
  choose LUV hLUV using fun i => exists_left_inverse_mlh (hq.rank_UV i)
  choose XO hXO using fun i => exists_right_inverse_mlh (hq.rank_O i)
  -- the values and the queries
  obtain ⟨γ, hγ, hP, hV⟩ := exists_lie_values hν h11 hq.values h1
  obtain ⟨γ', hγ', hS, hk⟩ := exists_lie_queries hν hν' (fun δ : Bool => cond δ (Rot * Rot) Rot) hLS
    h11 h12 hq.queries fun δ i a b => by
      cases δ
      · exact (h2 i a b).1
      · exact (h2 i a b).2
  -- the rotary part
  obtain ⟨hF, ζ, hζ, hY, hQ⟩ := exists_commutant_rotary hν hR hR1 h11 h12 h21 h22 hLQ
    (Y' := η.1.KR) (M := fun i => η.1.QR i + γ' * q.1.QR i)
    (A := fun i => η.1.UQ i * (q.1.UK i)ᵀ + q.1.UQ i * (η.1.UK i)ᵀ
      + q.1.UQ i * (q.1.UK i)ᵀ * γᵀ + γ' * (q.1.UQ i * (q.1.UK i)ᵀ)) fun i b Kr hKr => by
      have e : mlaColDir ν Kr i q.1 η.1 b = -(γ' *ᵥ mlaCol ν Kr i q.1 b) := by
        rcases hKr with rfl | rfl
        · exact hk false i b
        · exact hk true i b
      rw [mlaColDir, mlaCol, hP, ← vecMul_vecMul, Normalization.fderiv_row_vecMul hν hγ,
        ← mulVec_transpose γ] at e
      rw [← add_eq_zero_iff_eq_neg] at e
      refine Eq.trans ?_ e
      simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.add_mul, Matrix.mul_assoc]
      abel
  -- the factors of `F_i = W_UQ,i W_UK,i^⊤` and of `V_i = W_UV,i W_O,i`
  have h3 : ∀ i, ∃ κ : Matrix dh dh ℝ, η.1.UQ i + γ' * q.1.UQ i = q.1.UQ i * κ
      ∧ (η.1.UK i + γ * q.1.UK i)ᵀ = -(κ * (q.1.UK i)ᵀ) := fun i => by
    refine exists_factor_mlh (hLUQ i) (X := (LUK i)ᵀ)
      (by rw [← Matrix.transpose_mul, hLUK, Matrix.transpose_one]) (Eq.trans ?_ (hF i))
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  have h4 : ∀ i, ∃ κ : Matrix dh dh ℝ, η.1.UV i + γ * q.1.UV i = q.1.UV i * κ
      ∧ headWrite η.2 i = -(κ * headWrite q.2 i) := fun i => by
    refine exists_factor_mlh (hLUV i) (hXO i) ?_
    have e := hV i
    rw [← add_eq_zero_iff_eq_neg] at e
    refine Eq.trans ?_ e
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    abel
  choose κ hκ hκ2 using h3
  choose κ' hκ' hκ2' using h4
  -- so `η` is the direction of `γ`, `γ'`, `ζ`, `κ_i` and `κ'_i`
  refine ⟨(⟨γ, hγ⟩, ⟨γ', hγ'⟩, ⟨ζ, hζ⟩, κ, κ'), Prod.ext (Prod.ext hP.symm (Prod.ext hS.symm
    (Prod.ext hY.symm (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_))))))) ?_⟩
  · exact (eq_sub_of_add_eq (hκ i)).symm
  · have e := congrArg Matrix.transpose (hκ2 i)
    rw [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose] at e
    exact (eq_sub_of_add_eq e).symm
  · exact (eq_sub_of_add_eq (hκ' i)).symm
  · exact (eq_sub_of_add_eq (hQ i)).symm
  · ext p k
    exact (congrFun (congrFun (hκ2' p.1) p.2) k).symm

omit [DecidableEq d] in
/-- **The step "One MLA layer" of the proof of Theorem 2,** for at least one head. At weights with
the rank conditions, the directions along which no value `val_i` and none of the scores
`sc_i(·, ·, δ)`, `δ = 1, 2`, moves form a space of dimension at most
`dim 𝔤_ν(d_c) + dim 𝔤_ν'(d_c') + 2 H d_h² + r`, with `r` the dimension of the space of the matrices
that commute with `𝓡`. -/
theorem finrank_flat_mla_le [Nonempty H] (ν ν' : Normalization) (hν : ν.Pos) (hν' : ν'.Pos)
    (Rot : Matrix dR dR ℝ)
    (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ) (hR1 : IsUnit (Rot - 1).det)
    (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) (hq : MlaRegular q)
    (V : Submodule ℝ (MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ))
    (hV : ∀ η ∈ V, (∀ i b, fderiv ℝ (fun q' => mlaVal ν i q' b) q η = 0)
      ∧ ∀ i a b, fderiv ℝ (fun q' => mlaScore ν ν' Rot i q' a b) q η = 0
        ∧ fderiv ℝ (fun q' => mlaScore ν ν' (Rot * Rot) i q' a b) q η = 0) :
    Module.finrank ℝ V ≤ ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot) := by
  -- the space lies in the range of the directions of the maps (i) to (v)
  have h1 : V ≤ LinearMap.range (mlaDir ν ν' Rot q) := fun η hη =>
    exists_mlaDir_eq hν hν' hR hR1 hq (hV η hη).1 (hV η hη).2
  rw [← finrank_mlaLie ν ν' Rot]
  exact (Submodule.finrank_mono h1).trans (LinearMap.finrank_range_le _)

end HyperLatent
