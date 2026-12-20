import SkipsLean.Residual.SmallWritesNorm
import SkipsLean.Depth.SuffixZero
import SkipsLean.Residual.SmallParameterOn

/-!
# Small writes under pre-RMSNorm with `ε = 0`

Note of 21 December 2026 ("GELU networks: the two cases left open"), Lemma 3.1 (Small writes,
`ε = 0`): "Let `d_model ≥ 2`, `d_in, d_out ≥ d_model`, let `E` and `D` have rank `d_model`, and let
the blocks have any weights `W^ℓ, V^ℓ`. For a number `τ` let `θ_τ` be the parameters with the writes
`τ V^ℓ` in the place of `V^ℓ`. If `𝒱(W, V) = {0}`, then for all small `τ ≠ 0` the residual network
has functional dimension `P − d_model(d_model − 1)/2 − 1` at `θ_τ`." Here `𝒱(W, V)` is the space of
the directions `ψ` of the weights of the wide block `g(n) = ∑_ℓ σ(n W^ℓ) V^ℓ` with
`𝐃_θ g(n) ψ ∈ ℝ n` for every `n` on the sphere `‖n‖² = d_model`.

Its proof has two parts, stated here separately and for any fixed maps of the blocks.

* Steps 1 and 2 ("the readout", "rays"): a direction `η` that is flat for the limit `J_0`
  (`smallWritesLimitNorm`, at the inputs `x` with no zero row of `x E`) has `η_E = E (Y + c I)` and
  `η_D = −Y D` with an antisymmetric `Y` and a number `c`, and at every such input every row of the
  derivative of the wide block along `η` is a multiple of the same row of `N_0(x E)`
  (`exists_co_of_smallWritesLimitNorm_rmsNorm_zero`). "This is where `ε = 0` differs from `ε > 0`,
  which gives `𝐃_θ g(n) ψ = 0`" (for `ε > 0`: `exists_antisymm_of_smallWritesLimitNorm_rmsNorm` in
  `Residual/SmallWritesRMSSteps.lean`).
* "The rank": if every direction that is flat for `J_0` at these inputs lies in a subspace `V`,
  then `fd(θ_τ) ≥ P − dim V` for all small `τ ≠ 0` (`eventually_funDim_smallWrites_ge_rmsNorm_zero`;
  for a normalization that is analytic everywhere: `eventually_funDim_smallWrites_ge_norm` in
  `Residual/SmallWritesNorm.lean`). Lean's RMSNorm with `ε = 0` is a total map (`0` at a zero row),
  and `funDim` is that of this total network, as everywhere in the library.

Not stated here: the converse of Steps 1 and 2 (that these directions are flat for `J_0`) and the
upper bound. The lemma as stated, with the equality under `𝒱(W, V) = {0}`, is in
`Residual/SmallWritesRMSZeroMlp.lean`.

Hidden states have the rows `T`; RMSNorm acts on every row.
-/

namespace Skips

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-! ### Helpers for Steps 1 and 2 -/

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `N_0` forgets a positive scale on a row (as `rmsRow_zero_smul'` in
`Absorb/Limits.lean`). -/
private theorem rmsRow_zero_smul_swz {c : ℝ} (hc : 0 < c) (w : d → ℝ) :
    rmsRow 0 (c • w) = rmsRow 0 w := by
  unfold rmsRow
  have hs : Real.sqrt ((c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
    have : (c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `N_0(c h) = N_0(h)` for `c > 0`. -/
private theorem rmsNorm_zero_smul_swz {c : ℝ} (hc : 0 < c) (h : Matrix T d ℝ) :
    rmsNorm 0 (c • h) = rmsNorm 0 h := by
  ext t j
  exact congrFun (rmsRow_zero_smul_swz hc (h t)) j

omit [DecidableEq d] in
/-- Helper: one row of `𝐃N_0(h) k = N_0(h) Y` at a row `v ≠ 0`: with `ρ = ‖v‖/√d`,
`ρ⁻¹ k − (⟨v, k⟩/(d ρ³)) v = ρ⁻¹ w` (`w = v Y`) gives `⟨w, v⟩ = 0` and `k = w + μ v`. -/
private theorem row_eq_of_fderiv_zero_swz (v k w : d → ℝ) (hv : v ≠ 0)
    (e : (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)))⁻¹ • k
      - ((v ⬝ᵥ k) / (Fintype.card d : ℝ)
          * (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)))⁻¹ ^ 3) • v
      = (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)))⁻¹ • w) :
    w ⬝ᵥ v = 0 ∧ ∃ μ : ℝ, k = w + μ • v := by
  -- `‖v‖² > 0`, `d > 0`, and `ρ = √(‖v‖²/d) > 0` with `ρ² = ‖v‖²/d`
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
      (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  obtain ⟨j, -⟩ := Function.ne_iff.1 hv
  have hD : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  have hpos : 0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) := div_pos hvv hD
  have hρpos : 0 < Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)) := Real.sqrt_pos.2 hpos
  have hρ2 : Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)) ^ 2
      = (v ⬝ᵥ v) / (Fintype.card d : ℝ) := Real.sq_sqrt hpos.le
  generalize Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)) = ρ at e hρpos hρ2
  generalize (Fintype.card d : ℝ) = D at e hρ2 hD
  have hρ0 : ρ ≠ 0 := hρpos.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = (v ⬝ᵥ k) / D * ρ⁻¹ ^ 2 := ⟨_, rfl⟩
  -- multiplying by `ρ`: `k = w + c v`
  have hk : k = w + c • v := by
    funext i
    have ei := congrFun e i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ei
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
    rw [hc]
    linear_combination ρ * ei - (k i - w i - (v ⬝ᵥ k) / D * ρ⁻¹ ^ 2 * v i) * hinv
  -- the product with `v`: `c ‖v‖² = ⟨v, k⟩`, so `⟨w, v⟩ = 0`
  have hdot : v ⬝ᵥ k = v ⬝ᵥ w + c * (v ⬝ᵥ v) := by
    rw [hk, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : c * (v ⬝ᵥ v) = v ⬝ᵥ k := by
    have hv2 : v ⬝ᵥ v = D * ρ ^ 2 := by
      rw [hρ2]
      field_simp
    rw [hc, hv2]
    field_simp
  refine ⟨?_, c, hk⟩
  rw [dotProduct_comm]
  linarith

omit [DecidableEq d] in
/-- Helper (Step 1, row by row): if `𝐃N_0(h) k = N_0(h) Y` at a state `h` without a zero row,
then every row has `⟨h_t Y, h_t⟩ = 0` and `k_t = h_t Y + μ h_t`. -/
private theorem rows_of_fderiv_rmsNorm_zero_swz (h k : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0)
    (Y : Matrix d d ℝ)
    (hk : fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) h k = rmsNorm 0 h * Y) (t : T) :
    (h t ᵥ* Y) ⬝ᵥ h t = 0 ∧ ∃ μ : ℝ, k t = h t ᵥ* Y + μ • h t := by
  -- row `t` of `𝐃N_0(h) k`, by the formula of the derivative
  have e := congrFun hk t
  rw [fderiv_rmsNorm_zero_apply h k hh] at e
  have e' : (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ • k t
      - ((h t ⬝ᵥ k t) / (Fintype.card d : ℝ)
          * (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ ^ 3) • h t
      = (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ • (h t ᵥ* Y) := by
    refine e.trans ?_
    show rmsRow 0 (h t) ᵥ* Y = _
    rw [rmsRow, smul_vecMul, add_zero]
  exact row_eq_of_fderiv_zero_swz (h t) (k t) (h t ᵥ* Y) (hh t) e'

omit [Fintype T] [Fintype dOut] in
/-- Helper: with a left inverse `E⁺` of `E`, every row `v` is a row of some `x E`, at every
token. -/
private theorem exists_input_swz {E : Matrix dIn d ℝ} {Ep : Matrix d dIn ℝ} (hEp : Ep * E = 1)
    (v : d → ℝ) : ∃ x : Matrix T dIn ℝ, ∀ t, (x * E) t = v :=
  ⟨Matrix.of fun _ => v ᵥ* Ep, fun t => by
    show (v ᵥ* Ep) ᵥ* E = v
    rw [vecMul_vecMul, hEp, vecMul_one]⟩

omit [Fintype T] [Fintype dOut] in
/-- Helper: if `N_0(x E) M = 0` at every input without a zero row of `x E`, then `M = 0`. -/
private theorem eq_zero_of_rmsNorm_zero_mul_swz [Nonempty T] {m : Type*} {E : Matrix dIn d ℝ}
    {Ep : Matrix d dIn ℝ} (hEp : Ep * E = 1) {M : Matrix d m ℝ}
    (h : ∀ x : Matrix T dIn ℝ, (∀ t, (x * E) t ≠ 0) → rmsNorm 0 (x * E) * M = 0) : M = 0 := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine Matrix.ext_of_single_vecMul fun i => ?_
  rw [Matrix.vecMul_zero]
  -- the input whose rows of `x E` are all `e_i`
  obtain ⟨x, hx⟩ := exists_input_swz (T := T) hEp (Pi.single i 1)
  have hne : (Pi.single i (1 : ℝ) : d → ℝ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 i
  have e : rmsRow 0 ((x * E) t₀) ᵥ* M = 0 :=
    congrFun (h x fun t => by rw [hx t]; exact hne) t₀
  rw [hx t₀, rmsRow, smul_vecMul] at e
  -- `N_0(e_i) = ρ⁻¹ e_i` with `ρ > 0`
  refine (smul_eq_zero.1 e).resolve_left (inv_ne_zero (Real.sqrt_pos.2 ?_).ne')
  have h1 : 0 < Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i 1 := by
    rw [dotProduct_single, Pi.single_eq_same, mul_one]
    exact one_pos
  have hD : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  rw [add_zero]
  exact div_pos h1 hD

omit [DecidableEq d] in
/-- Helper: a matrix `S` with `ξ S ∈ ℝ ξ` for every row `ξ ≠ 0` is a multiple of `1`. -/
private theorem exists_eq_smul_one_swz [DecidableEq d] (S : Matrix d d ℝ)
    (h : ∀ ξ : d → ℝ, ξ ≠ 0 → ∃ a : ℝ, ξ ᵥ* S = a • ξ) :
    ∃ c : ℝ, S = c • (1 : Matrix d d ℝ) := by
  -- the rows `e_i` are eigenvectors: `S` is diagonal
  have hdiag : ∀ i j, i ≠ j → S i j = 0 := by
    intro i j hij
    obtain ⟨a, ha⟩ := h (Pi.single i 1) (fun h0 => by simpa using congrFun h0 i)
    have e := congrFun ha j
    rw [single_one_vecMul] at e
    simpa [Pi.single_apply, hij.symm] using e
  -- the rows `e_i + e_j` are eigenvectors: the diagonal is constant
  have hsame : ∀ i j, S i i = S j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨a, ha⟩ := h (Pi.single i 1 + Pi.single j 1) (fun h0 => by
      have e := congrFun h0 i
      simp [hij] at e)
    have hi := congrFun ha i
    have hj := congrFun ha j
    simp only [add_vecMul, single_one_vecMul, Pi.add_apply, Matrix.row_apply, Pi.smul_apply,
      smul_eq_mul] at hi hj
    rw [hdiag j i (Ne.symm hij)] at hi
    rw [hdiag i j hij] at hj
    simp [hij, Ne.symm hij] at hi hj
    linarith
  by_cases hne : Nonempty d
  · obtain ⟨i₀⟩ := hne
    refine ⟨S i₀ i₀, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hsame i i₀]
    · simp [Matrix.one_apply_ne hij, hdiag i j hij]
  · refine ⟨0, ?_⟩
    ext i
    exact (hne ⟨i⟩).elim

/-- The derivative of the wide block along the reads and writes of `η`, at the input `n`. -/
private noncomputable def blockDir_swz (A : Arch T d L) (θ η : Params A dIn dOut)
    (n : Matrix T d ℝ) : Matrix T d ℝ :=
  ∑ ℓ, (fderiv ℝ (A.f ℓ) (n * θ.read ℓ) (n * η.read ℓ) * θ.write ℓ
    + A.f ℓ (n * θ.read ℓ) * η.write ℓ)

omit [DecidableEq d] in
/-- Helper: `‖v‖²/d > 0` for a row `v ≠ 0`. -/
private theorem dotProduct_self_div_pos_swz {v : d → ℝ} (hv : v ≠ 0) :
    0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) := by
  have h1 : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
      (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  obtain ⟨j, -⟩ := Function.ne_iff.1 hv
  have h2 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  exact div_pos h1 h2

/-- **Lemma 3.1 of the note of 21 December 2026, Steps 1 and 2:** under pre-RMSNorm with `ε = 0`,
let `E` and `D` have rank `d ≥ 2`, and let `η` be flat for the limit `J_0` at every input `x` with
no zero row of `x E`. Then `η_E = E (Y + c I)` and `η_D = −Y D` for an antisymmetric `Y` and a
number `c`, and at every such input, every row `t` of the derivative of the wide block
`n ↦ ∑_ℓ f_ℓ(n W_read^ℓ) W_write^ℓ` along the entries of `η` at the reads and the writes, at
`n = N_0(x E)`, is a multiple of row `t` of `N_0(x E)`. -/
theorem exists_co_of_smallWritesLimitNorm_rmsNorm_zero [Nonempty T] {A : Arch T d L}
    (hA : A.χ = rmsNorm 0) (θ : Params A dIn dOut) (hd : 2 ≤ Fintype.card d)
    (hE : θ.E.rank = Fintype.card d) (hD : θ.D.rank = Fintype.card d)
    (η : Params A dIn dOut)
    (hη : ∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) → smallWritesLimitNorm A θ η x = 0) :
    ∃ (Y : Matrix d d ℝ) (c : ℝ), Yᵀ = -Y ∧ η.E = θ.E * (Y + c • (1 : Matrix d d ℝ)) ∧
      η.D = -(Y * θ.D) ∧
      ∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) → ∀ t : T, ∃ m : ℝ,
        (∑ ℓ, (fderiv ℝ (A.f ℓ) (rmsNorm 0 (x * θ.E) * θ.read ℓ)
                (rmsNorm 0 (x * θ.E) * η.read ℓ) * θ.write ℓ
              + A.f ℓ (rmsNorm 0 (x * θ.E) * θ.read ℓ) * η.write ℓ)) t
          = m • (rmsNorm 0 (x * θ.E)) t := by
  classical
  -- the hypothesis with `N = N_0` and the block term `B(n) = blockDir_swz A θ η n`, at the
  -- inputs without a zero row of `x E`; write `k(x) = x η_E + B(N(x E))`
  have hη' : ∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) →
      fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (x * θ.E)
          (x * η.E + blockDir_swz A θ η (rmsNorm 0 (x * θ.E))) * θ.D
        + rmsNorm 0 (x * θ.E) * η.D = 0 := by
    intro x hx
    have e := hη x hx
    rw [smallWritesLimitNorm, hA] at e
    exact e
  -- Step 1: a right inverse `D⁺` of `D` and a left inverse `E⁺` of `E`; `Y = −η_D D⁺`
  obtain ⟨Dp, hDp⟩ : ∃ B : Matrix dOut d ℝ, θ.D * B = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
  obtain ⟨Ep, hEp⟩ : ∃ B : Matrix d dIn ℝ, B * θ.E = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix d d ℝ, Y = -(η.D * Dp) := ⟨_, rfl⟩
  -- multiplying by `D⁺`: `𝐃N_0(h) k(x) = N_0(h) Y`
  have h1 : ∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) →
      fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) (x * θ.E)
          (x * η.E + blockDir_swz A θ η (rmsNorm 0 (x * θ.E)))
        = rmsNorm 0 (x * θ.E) * Y := by
    intro x hx
    have e := congrArg (· * Dp) (hη' x hx)
    simp only [Matrix.add_mul, Matrix.mul_assoc, hDp, Matrix.mul_one, Matrix.zero_mul] at e
    rw [hY, Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left e
  -- substituting back: `N_0(h) (Y D + η_D) = 0`, so `η_D = −Y D` (the part `Z_⊥` vanishes)
  have hDeq : η.D = -(Y * θ.D) := by
    have e : ∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) →
        rmsNorm 0 (x * θ.E) * (Y * θ.D + η.D) = 0 := by
      intro x hx
      have e := hη' x hx
      rw [h1 x hx] at e
      rw [Matrix.mul_add, ← Matrix.mul_assoc]
      exact e
    exact eq_neg_of_add_eq_zero_right (eq_zero_of_rmsNorm_zero_mul_swz hEp e)
  -- row by row: `⟨h_t Y, h_t⟩ = 0` and `k(x)_t = h_t Y + μ h_t`
  have hrow : ∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) → ∀ t,
      ((x * θ.E) t ᵥ* Y) ⬝ᵥ (x * θ.E) t = 0 ∧ ∃ μ : ℝ,
        (x * η.E + blockDir_swz A θ η (rmsNorm 0 (x * θ.E))) t
          = (x * θ.E) t ᵥ* Y + μ • (x * θ.E) t :=
    fun x hx t => rows_of_fderiv_rmsNorm_zero_swz _ _ hx Y (h1 x hx) t
  obtain ⟨t₀⟩ := ‹Nonempty T›
  -- the rows `h_t = x_t E` take every value, so `⟨u Y, u⟩ = 0` for every row `u`
  have hq : ∀ u : d → ℝ, (u ᵥ* Y) ⬝ᵥ u = 0 := by
    intro u
    by_cases hu : u = 0
    · rw [hu, dotProduct_zero]
    obtain ⟨x, hx⟩ := exists_input_swz (T := T) hEp u
    have e := (hrow x (fun t => by rw [hx t]; exact hu) t₀).1
    rwa [hx t₀] at e
  -- polarisation: `Y` is antisymmetric
  have hYt : Yᵀ = -Y := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    have hi := hq (Pi.single i 1)
    have hj := hq (Pi.single j 1)
    have hij := hq (Pi.single i 1 + Pi.single j 1)
    simp only [add_vecMul, dotProduct_add, single_one_vecMul, dotProduct_single, Pi.add_apply,
      Matrix.row_apply, mul_one] at hi hj hij
    linarith
  -- Step 2, rays: with `Λ = η_E − E Y`, along `x = s w` (`s > 0`), `N_0(s w E) = N_0(w E)`, so
  -- `s (w Λ)_t + B(N_0(w E))_t = μ s (w E)_t`
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Matrix dIn d ℝ, Λ = η.E - θ.E * Y := ⟨_, rfl⟩
  have hray : ∀ w : Matrix T dIn ℝ, (∀ t, (w * θ.E) t ≠ 0) → ∀ t, ∀ s : ℝ, 0 < s →
      ∃ m : ℝ, s • (w * Λ) t + blockDir_swz A θ η (rmsNorm 0 (w * θ.E)) t
        = m • (w * θ.E) t := by
    intro w hw t s hs
    have hsw : ∀ t, (s • w * θ.E) t ≠ 0 := fun t => by
      rw [Matrix.smul_mul]
      exact smul_ne_zero hs.ne' (hw t)
    obtain ⟨-, μ, hμ⟩ := hrow (s • w) hsw t
    simp only [Matrix.smul_mul] at hμ
    rw [rmsNorm_zero_smul_swz hs] at hμ
    refine ⟨μ * s, ?_⟩
    have e1 : (w * Λ) t = (w * η.E) t - (w * θ.E) t ᵥ* Y := by
      rw [hΛ, Matrix.mul_sub, ← Matrix.mul_assoc]
      rfl
    rw [e1]
    have r1 : (s • (w * θ.E)) t = s • (w * θ.E) t := rfl
    have r2 : (s • (w * η.E)) t = s • (w * η.E) t := rfl
    have r3 : (s • (w * η.E) + blockDir_swz A θ η (rmsNorm 0 (w * θ.E))) t
        = (s • (w * η.E)) t + blockDir_swz A θ η (rmsNorm 0 (w * θ.E)) t := rfl
    rw [r3, r1, r2, smul_vecMul] at hμ
    funext i
    have e := congrFun hμ i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e ⊢
    linear_combination e
  -- two values of `s`: `(w Λ)_t ∈ ℝ (w E)_t` and `B(N_0(w E))_t ∈ ℝ (w E)_t`
  have hsplit : ∀ w : Matrix T dIn ℝ, (∀ t, (w * θ.E) t ≠ 0) → ∀ t,
      (∃ a : ℝ, (w * Λ) t = a • (w * θ.E) t) ∧
      ∃ b : ℝ, blockDir_swz A θ η (rmsNorm 0 (w * θ.E)) t = b • (w * θ.E) t := by
    intro w hw t
    obtain ⟨m1, e1⟩ := hray w hw t 1 one_pos
    obtain ⟨m2, e2⟩ := hray w hw t 2 two_pos
    refine ⟨⟨m2 - m1, ?_⟩, ⟨2 * m1 - m2, ?_⟩⟩
    · funext i
      have f1 := congrFun e1 i
      have f2 := congrFun e2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f1 f2 ⊢
      linear_combination f2 - f1
    · funext i
      have f1 := congrFun e1 i
      have f2 := congrFun e2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f1 f2 ⊢
      linear_combination 2 * f1 - f2
  -- for a row `u` of an input: `u Λ ∈ ℝ (u E)` when `u E ≠ 0`
  have hrowΛ : ∀ u : dIn → ℝ, u ᵥ* θ.E ≠ 0 → ∃ a : ℝ, u ᵥ* Λ = a • (u ᵥ* θ.E) := fun u hu =>
    (hsplit (Matrix.of fun _ => u) (fun _ => hu) t₀).1
  -- `v (E⁺ Λ) ∈ ℝ v` for every row `v ≠ 0`, so `E⁺ Λ = c I`
  have hS : ∀ ξ : d → ℝ, ξ ≠ 0 → ∃ a : ℝ, ξ ᵥ* (Ep * Λ) = a • ξ := by
    intro ξ hξ
    have huE : (ξ ᵥ* Ep) ᵥ* θ.E = ξ := by rw [vecMul_vecMul, hEp, vecMul_one]
    obtain ⟨a, ha⟩ := hrowΛ (ξ ᵥ* Ep) (by rw [huE]; exact hξ)
    refine ⟨a, ?_⟩
    rw [← vecMul_vecMul, ha, huE]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_swz (Ep * Λ) hS
  -- a row `u₀` with `u₀ E = 0` has `u₀ Λ ∈ ℝ ξ` for every `ξ ≠ 0`; with `d ≥ 2`, `u₀ Λ = 0`
  have hker : ∀ u₀ : dIn → ℝ, u₀ ᵥ* θ.E = 0 → u₀ ᵥ* Λ = 0 := by
    intro u₀ h0
    have hpar : ∀ ξ : d → ℝ, ξ ≠ 0 → ∃ a : ℝ, u₀ ᵥ* Λ = a • ξ := by
      intro ξ hξ
      have huE : (u₀ + ξ ᵥ* Ep) ᵥ* θ.E = ξ := by
        rw [add_vecMul, h0, vecMul_vecMul, hEp, vecMul_one, zero_add]
      obtain ⟨a, ha⟩ := hrowΛ _ (by rw [huE]; exact hξ)
      rw [huE, add_vecMul] at ha
      have hS' : (ξ ᵥ* Ep) ᵥ* Λ = c • ξ := by
        rw [vecMul_vecMul, hc, vecMul_smul, vecMul_one]
      refine ⟨a - c, ?_⟩
      rw [sub_smul, ← ha, hS', add_sub_cancel_right]
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hd
    obtain ⟨a, ha⟩ := hpar (Pi.single i 1) (fun h0 => by simpa using congrFun h0 i)
    obtain ⟨b, hb⟩ := hpar (Pi.single j 1) (fun h0 => by simpa using congrFun h0 j)
    have ha0 : a = 0 := by
      have e := congrFun (ha.symm.trans hb) i
      simpa [hij] using e
    rw [ha, ha0, zero_smul]
  -- so `Λ = E E⁺ Λ = c E`, and `η_E = E (Y + c I)`
  have hΛE : Λ = θ.E * (Ep * Λ) := by
    refine Matrix.ext_of_single_vecMul fun i => ?_
    have h0 : (Pi.single i (1 : ℝ) - (Pi.single i (1 : ℝ) ᵥ* θ.E) ᵥ* Ep) ᵥ* θ.E = 0 := by
      rw [sub_vecMul, vecMul_vecMul, hEp, vecMul_one, sub_self]
    have e := hker _ h0
    rw [sub_vecMul, sub_eq_zero] at e
    rw [e, vecMul_vecMul, vecMul_vecMul]
  have hEeq : η.E = θ.E * (Y + c • (1 : Matrix d d ℝ)) := by
    have e : η.E = θ.E * Y + Λ := by
      rw [hΛ]
      abel
    rw [e, hΛE, hc, Matrix.mul_add]
  refine ⟨Y, c, hYt, hEeq, hDeq, fun x hx t => ?_⟩
  -- the block term: `B(N_0(x E))_t = b (x E)_t = (b ρ) N_0(x E)_t` with `ρ = ‖(x E)_t‖/√d`
  obtain ⟨b, hb⟩ := (hsplit x hx t).2
  have hr : 0 < Real.sqrt (((x * θ.E) t ⬝ᵥ (x * θ.E) t) / (Fintype.card d : ℝ) + 0) := by
    rw [add_zero]
    exact Real.sqrt_pos.2 (dotProduct_self_div_pos_swz (hx t))
  refine ⟨b * Real.sqrt (((x * θ.E) t ⬝ᵥ (x * θ.E) t) / (Fintype.card d : ℝ) + 0), ?_⟩
  show blockDir_swz A θ η (rmsNorm 0 (x * θ.E)) t = _ • rmsRow 0 ((x * θ.E) t)
  rw [hb, rmsRow, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]

/-! ### Helpers: the network at `θ_τ` (copies of private helpers of `SmallWritesNorm.lean`) -/

section rank

variable (A : Arch T d L) (θ : Params A dIn dOut)

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_E_swz (τ : ℝ) : (θ.smallWrites τ).E = θ.E := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_read_swz (τ : ℝ) (ℓ : Fin L) :
    (θ.smallWrites τ).read ℓ = θ.read ℓ := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_write_swz (τ : ℝ) (ℓ : Fin L) :
    (θ.smallWrites τ).write ℓ = τ • θ.write ℓ := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_D_swz (τ : ℝ) : (θ.smallWrites τ).D = θ.D := rfl

omit [Fintype T] [Fintype dOut] in
/-- Helper: the residual step at `θ_τ`, `h_{k+1} = h_k + τ (f_k(χ(h_k) W_read^k) W_write^k)`. -/
private theorem hidden_smallWrites_succ_swz (x : Matrix T dIn ℝ) (τ : ℝ) (k : Fin L) :
    hidden A 1 (θ.smallWrites τ) x k.succ = hidden A 1 (θ.smallWrites τ) x k.castSucc
      + τ • (A.f k (A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc) * θ.read k) * θ.write k) := by
  rw [hidden_succ, Pi.one_apply, Matrix.mul_one, smallWrites_read_swz, smallWrites_write_swz,
    Matrix.mul_smul]

omit [Fintype T] [Fintype dOut] in
/-- Helper: at `τ = 0` every hidden state is `x E`. -/
private theorem hidden_smallWrites_zero_swz (x : Matrix T dIn ℝ) (k : Fin (L + 1)) :
    hidden A 1 (θ.smallWrites 0) x k = x * θ.E := by
  induction k using Fin.induction with
  | zero => rw [hidden_zero, smallWrites_E_swz]
  | succ k ih => rw [hidden_smallWrites_succ_swz A θ, ih, zero_smul, add_zero]

/-- Helper: the derivative at `0` of `τ ↦ τ g(τ)`, for `g` continuous at `0`, is `g(0)`. -/
private theorem hasDerivAt_smul_self_swz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContinuousAt g 0) : HasDerivAt (fun τ : ℝ => τ • g τ) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Tendsto.congr' ?_ (hg.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- Helper: a sum over the blocks before `k + 1` is the sum over the blocks before `k` plus the
term of block `k`. -/
private theorem sum_ite_lt_succ_swz {M : Type*} [AddCommMonoid M] {m : ℕ} (a : Fin m → M)
    (k : Fin m) :
    (∑ ℓ : Fin m, if (ℓ : ℕ) < (k : ℕ) + 1 then a ℓ else 0)
      = (∑ ℓ : Fin m, if (ℓ : ℕ) < (k : ℕ) then a ℓ else 0) + a k := by
  have h : ∀ ℓ : Fin m, (if (ℓ : ℕ) < (k : ℕ) + 1 then a ℓ else 0)
      = (if (ℓ : ℕ) < (k : ℕ) then a ℓ else 0) + (if ℓ = k then a ℓ else 0) := by
    intro ℓ
    by_cases h1 : (ℓ : ℕ) < k
    · have h2 : ℓ ≠ k := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      have h3 : (ℓ : ℕ) < k + 1 := by omega
      simp only [h1, h2, h3, ite_true, ite_false, add_zero]
    · by_cases h2 : ℓ = k
      · subst h2
        simp only [lt_add_iff_pos_right, Order.lt_one_iff, ↓reduceIte, lt_self_iff_false, zero_add]
      · have h3 : ¬ (ℓ : ℕ) < k + 1 := fun h => h2 (Fin.ext (by omega))
        simp only [h1, h2, h3, ite_false, add_zero]
  rw [Finset.sum_congr rfl fun ℓ _ => h ℓ, Finset.sum_add_distrib]
  simp only [Fin.val_fin_lt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [Fintype dOut] in
/-- Helper: the derivative at `τ = 0` of the hidden state `h_k` at `θ_τ` is the sum over the
blocks `ℓ < k` of `f_ℓ(χ(x E) W_read^ℓ) W_write^ℓ`, when `χ` is continuous at `x E` (it need
not be continuous elsewhere). -/
private theorem hasDerivAt_hidden_smallWrites_swz (x : Matrix T dIn ℝ)
    (hχ : ContinuousAt A.χ (x * θ.E)) (hf : ∀ ℓ, Continuous (A.f ℓ)) (k : Fin (L + 1)) :
    HasDerivAt (fun τ : ℝ => hidden A 1 (θ.smallWrites τ) x k)
      (∑ ℓ : Fin L, if (ℓ : ℕ) < (k : ℕ)
        then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0) 0 := by
  induction k using Fin.induction with
  | zero =>
    -- `h_0 = x E` does not depend on `τ`
    simp only [hidden_zero, smallWrites_E_swz, Fin.val_zero, Nat.not_lt_zero, ite_false,
      Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    -- `h_{k+1}(τ) = h_k(τ) + τ g(τ)`, and the derivative of `τ g(τ)` at `0` is `g(0)`
    simp only [hidden_smallWrites_succ_swz A θ]
    -- `g` is continuous at `0`: `h_k` is (it has a derivative), and `χ` is at `h_k(0) = x E`
    have hχk : ContinuousAt (fun τ : ℝ => A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc)) 0 :=
      ContinuousAt.comp_of_eq hχ ih.continuousAt (hidden_smallWrites_zero_swz A θ x _)
    have hg : ContinuousAt (fun τ : ℝ =>
        A.f k (A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc) * θ.read k) * θ.write k) 0 := by
      have h1 : Continuous fun M : Matrix T d ℝ => A.f k (M * θ.read k) * θ.write k :=
        ((hf k).comp (continuous_id.matrix_mul continuous_const)).matrix_mul continuous_const
      exact h1.continuousAt.comp hχk
    have h2 := ih.add (hasDerivAt_smul_self_swz hg)
    -- `g(0)` is the term of block `k` at `h_k(0) = x E`
    have hv : (∑ ℓ : Fin L, if (ℓ : ℕ) < (k.castSucc : ℕ)
          then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0)
        + A.f k (A.χ (hidden A 1 (θ.smallWrites 0) x k.castSucc) * θ.read k) * θ.write k
        = ∑ ℓ : Fin L, if (ℓ : ℕ) < (k.succ : ℕ)
          then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0 := by
      rw [hidden_smallWrites_zero_swz A θ, Fin.val_succ, Fin.val_castSucc]
      exact (sum_ite_lt_succ_swz (fun ℓ => A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ) k).symm
    rw [hv] at h2
    exact h2

/-- Helper: `y ↦ y M`, as a continuous linear map. -/
private noncomputable def mulRightCLM_swz {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix n p ℝ) : Matrix m n ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X * M, map_add' := fun X Y => Matrix.add_mul X Y M,
      map_smul' := fun c X => Matrix.smul_mul c X M }

/-- Helper: the term of order `τ` of the output at `θ_τ`, when `χ` is differentiable at `x E`:
the derivative of `τ ↦ F_{θ_τ}(x)` at `τ = 0` is `𝐃χ(x E)(∑_ℓ f_ℓ(χ(x E) W_read^ℓ) W_write^ℓ) D`. -/
private theorem hasDerivAt_eval_smallWrites_swz (x : Matrix T dIn ℝ)
    (hχ : DifferentiableAt ℝ A.χ (x * θ.E)) (hf : ∀ ℓ, Continuous (A.f ℓ)) :
    HasDerivAt (fun τ : ℝ => eval A 1 (θ.smallWrites τ) x)
      (fderiv ℝ A.χ (x * θ.E) (∑ ℓ, A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ) * θ.D) 0 := by
  -- the derivative of the last hidden state: every block is before `L`
  have hL := hasDerivAt_hidden_smallWrites_swz A θ x hχ.continuousAt hf (Fin.last L)
  have hsum : (∑ ℓ : Fin L, if (ℓ : ℕ) < ((Fin.last L : Fin (L + 1)) : ℕ)
      then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0)
        = ∑ ℓ, A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ :=
    Finset.sum_congr rfl fun ℓ _ => by simp only [Fin.val_last, ℓ.isLt, ↓reduceIte]
  rw [hsum] at hL
  -- the chain rule through `χ` at `h_L(0) = x E`
  have h1 := hχ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL
    (hidden_smallWrites_zero_swz A θ x (Fin.last L)).symm
  -- the output is `χ(h_L) D`, and `y ↦ y D` is linear
  have hc := (mulRightCLM_swz (m := T) θ.D).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  simp only [eval, smallWrites_D_swz]
  exact hc

/-! ### Helpers for the rank: derivatives in the parameters -/

/-- Helper: matrix multiplication as a continuous bilinear map. -/
private noncomputable def mulB_swz (m n p : Type*) [Fintype m] [Fintype n] [Fintype p] :
    Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
        Matrix.mul_add (fun c a b => Matrix.mul_smul a c b))

/-- Helper: the product rule for matrix-valued maps, with the value of the derivative,
`(f g)' v = f' v g + f g' v`. -/
private theorem hasFDerivAt_mul_swz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℝ}
    {g : E → Matrix n p ℝ} {f' : E →L[ℝ] Matrix m n ℝ} {g' : E →L[ℝ] Matrix n p ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    ∃ h' : E →L[ℝ] Matrix m p ℝ, HasFDerivAt (fun z => f z * g z) h' y ∧
      ∀ v, h' v = f' v * g y + f y * g' v := by
  have h := (mulB_swz m n p).hasFDerivAt_of_bilinear hf hg
  refine ⟨_, h, fun v => ?_⟩
  show f y * g' v + f' v * g y = _
  exact add_comm _ _

/-- Helper: the product rule for matrix-valued maps of a real number,
`(f g)' = f' g + f g'`. -/
private theorem hasDerivAt_mul_swz {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ}
    {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun z => f z * g z) (f' * g s + f s * g') s := by
  obtain ⟨h', hh, hv⟩ := hasFDerivAt_mul_swz hf.hasFDerivAt hg.hasFDerivAt
  refine hh.hasDerivAt.congr_deriv ?_
  rw [hv, ContinuousLinearMap.toSpanSingleton_apply_one,
    ContinuousLinearMap.toSpanSingleton_apply_one]

/-- Helper: the embedding, as a continuous linear map of the parameters. -/
private noncomputable def clmE_swz : Params A dIn dOut →L[ℝ] Matrix dIn d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: the readout, as a continuous linear map of the parameters. -/
private noncomputable def clmD_swz : Params A dIn dOut →L[ℝ] Matrix d dOut ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: the read of block `ℓ`, as a continuous linear map of the parameters. -/
private noncomputable def clmRead_swz (ℓ : Fin L) :
    Params A dIn dOut →L[ℝ] Matrix d (A.r ℓ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: the write of block `ℓ`, as a continuous linear map of the parameters. -/
private noncomputable def clmWrite_swz (ℓ : Fin L) :
    Params A dIn dOut →L[ℝ] Matrix (A.w ℓ) d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmE_swz_apply (v : Params A dIn dOut) : clmE_swz A v = v.E := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmD_swz_apply (v : Params A dIn dOut) : clmD_swz A v = v.D := rfl

omit [DecidableEq d] in
/-- Helper: the derivative of `θ' ↦ χ(x E') D'` at `θ` along `v` is
`𝐃χ(x E)(x v_E) D + χ(x E) v_D`, when `χ` is differentiable at `x E`. -/
private theorem hasFDerivAt_chiED_swz (x : Matrix T dIn ℝ)
    (hχ : DifferentiableAt ℝ A.χ (x * θ.E)) :
    ∃ g' : Params A dIn dOut →L[ℝ] Matrix T dOut ℝ,
      HasFDerivAt (fun θ' : Params A dIn dOut => A.χ (x * θ'.E) * θ'.D) g' θ ∧
        ∀ v, g' v = fderiv ℝ A.χ (x * θ.E) (x * v.E) * θ.D + A.χ (x * θ.E) * v.D := by
  -- `θ' ↦ x E'`
  obtain ⟨a', ha, hav⟩ := hasFDerivAt_mul_swz (hasFDerivAt_const x θ) (clmE_swz A).hasFDerivAt
  have hxE : HasFDerivAt (fun θ' : Params A dIn dOut => x * θ'.E) a' θ := ha
  -- the chain rule through `χ`
  have hc := hχ.hasFDerivAt.comp θ hxE
  have hc' : HasFDerivAt (fun θ' : Params A dIn dOut => A.χ (x * θ'.E))
      ((fderiv ℝ A.χ (x * θ.E)).comp a') θ := hc
  -- the product with `D'`
  obtain ⟨b', hb, hbv⟩ := hasFDerivAt_mul_swz hc' (clmD_swz A).hasFDerivAt
  refine ⟨b', hb, fun v => ?_⟩
  rw [hbv, ContinuousLinearMap.comp_apply, hav]
  simp only [clmE_swz_apply, clmD_swz_apply, _root_.zero_apply, Matrix.zero_mul, zero_add]

omit [DecidableEq d] in
/-- Helper: along a line in the read and the write of block `ℓ`, at a fixed input `n`, the
derivative at `0` of `s ↦ f_ℓ(n (R + s R')) (W + s W')` is `𝐃f_ℓ(n R)(n R') W + f_ℓ(n R) W'`. -/
private theorem hasDerivAt_block_line_swz (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (n : Matrix T d ℝ) (ℓ : Fin L) (R R' : Matrix d (A.r ℓ) ℝ) (W W' : Matrix (A.w ℓ) d ℝ) :
    HasDerivAt (fun s : ℝ => A.f ℓ (n * (R + s • R')) * (W + s • W'))
      (fderiv ℝ (A.f ℓ) (n * R) (n * R') * W + A.f ℓ (n * R) * W') 0 := by
  have hR : HasDerivAt (fun s : ℝ => R + s • R') ((1 : ℝ) • R') 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const R').const_add R
  have hW : HasDerivAt (fun s : ℝ => W + s • W') ((1 : ℝ) • W') 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const W').const_add W
  have hnR : HasDerivAt (fun s : ℝ => n * (R + s • R')) (n * R') 0 := by
    refine (hasDerivAt_mul_swz (hasDerivAt_const (0 : ℝ) n) hR).congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, one_smul]
  have hfl : HasFDerivAt (A.f ℓ) (fderiv ℝ (A.f ℓ) (n * R)) (n * R) := (hf ℓ _).hasFDerivAt
  have hc := hfl.comp_hasDerivAt_of_eq (0 : ℝ) hnR (by rw [zero_smul, add_zero])
  have hp := hasDerivAt_mul_swz hc hW
  refine hp.congr_deriv ?_
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul]
  rfl

/-! ### Helpers for the rank: the maps of the small-parameter lemma -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem sub_E_swz (v w : Params A dIn dOut) : (v - w).E = v.E - w.E := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem sub_D_swz (v w : Params A dIn dOut) : (v - w).D = v.D - w.D := rfl

/-- Helper: the part `π η = (0, η_read, η_write, 0)` of a direction, as a linear map. -/
private def linPi_swz : Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun η := ⟨0, η.read, η.write, 0⟩
  map_add' _ _ := Params.ext' (add_zero 0).symm (fun _ => rfl) (fun _ => rfl) (add_zero 0).symm
  map_smul' c _ := Params.ext' (smul_zero c).symm (fun _ => rfl) (fun _ => rfl) (smul_zero c).symm

/-- Helper: `π` as a continuous linear map. -/
private noncomputable def clmPi_swz : Params A dIn dOut →L[ℝ] Params A dIn dOut :=
  LinearMap.toContinuousLinearMap (linPi_swz A)

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_swz_E (η : Params A dIn dOut) : (clmPi_swz A η).E = 0 := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_swz_read (η : Params A dIn dOut) (ℓ : Fin L) :
    (clmPi_swz A η).read ℓ = η.read ℓ := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_swz_write (η : Params A dIn dOut) (ℓ : Fin L) :
    (clmPi_swz A η).write ℓ = η.write ℓ := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_swz_D (η : Params A dIn dOut) : (clmPi_swz A η).D = 0 := rfl

/-- Helper: the writes `η ↦ (0, 0, η_write, 0)`, as a linear map. -/
private def linW_swz : Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun η := ⟨0, fun _ => 0, η.write, 0⟩
  map_add' _ _ := Params.ext' (add_zero 0).symm (fun _ => (add_zero 0).symm) (fun _ => rfl)
    (add_zero 0).symm
  map_smul' c _ := Params.ext' (smul_zero c).symm (fun _ => (smul_zero c).symm) (fun _ => rfl)
    (smul_zero c).symm

/-- Helper: `θ' ↦ θ'_τ` as a linear map, for a fixed `τ`. -/
private def linSmall_swz (τ : ℝ) : Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun θ' := θ'.smallWrites τ
  map_add' _ _ := Params.ext' rfl (fun _ => rfl) (fun _ => smul_add τ _ _) rfl
  map_smul' c _ := Params.ext' rfl (fun _ => rfl) (fun _ => smul_comm τ c _) rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `θ'_τ = (θ' - W θ') + τ W θ'`, with `W θ' = (0, 0, θ'_write, 0)`. -/
private theorem smallWrites_eq_swz (τ : ℝ) (θ' : Params A dIn dOut) :
    θ'.smallWrites τ = (θ' - linW_swz A θ') + τ • linW_swz A θ' := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · show θ'.E = θ'.E - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]
  · show θ'.read ℓ = θ'.read ℓ - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]
  · show τ • θ'.write ℓ = θ'.write ℓ - θ'.write ℓ + τ • θ'.write ℓ
    rw [sub_self, zero_add]
  · show θ'.D = θ'.D - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]

/-- Helper: `η ↦ J_0 η` at one input `x` is linear in `η`. -/
private noncomputable def limitLin_swz (x : Matrix T dIn ℝ) :
    Params A dIn dOut →ₗ[ℝ] Matrix T dOut ℝ where
  toFun η := smallWritesLimitNorm A θ η x
  map_add' η η' := by
    simp only [smallWritesLimitNorm, Params.add_E, Params.add_D, Params.add_read,
      Params.add_write, Matrix.add_mul, Matrix.mul_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c η := by
    simp only [smallWritesLimitNorm, Params.smul_E, Params.smul_D, Params.smul_read,
      Params.smul_write, Matrix.smul_mul, Matrix.mul_smul, map_smul, ← Finset.smul_sum,
      ← smul_add, RingHom.id_apply]

/-- Helper (kernel stabilisation): for a family of linear maps on a finite-dimensional space,
finitely many of them have the common kernel of all of them. -/
private theorem exists_batch_ker_swz {ι P F : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup F] [Module ℝ F] (Λ : ι → P →ₗ[ℝ] F) :
    ∃ (n : ℕ) (X : Fin n → ι), ∀ η, (∀ i, Λ (X i) η = 0) → ∀ x, Λ x η = 0 := by
  -- the common kernel of a batch
  let K : ∀ n : ℕ, (Fin n → ι) → Submodule ℝ P := fun n X => ⨅ i, LinearMap.ker (Λ (X i))
  have hmem : ∀ n (X : Fin n → ι) η, η ∈ K n X ↔ ∀ i, Λ (X i) η = 0 := by
    intro n X η
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  -- a batch whose common kernel has least dimension
  obtain ⟨n, X, hX⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ (n : ℕ) (X : Fin n → ι),
      k = Module.finrank ℝ (K n X)}) ⟨_, 0, Fin.elim0, rfl⟩
  refine ⟨n, X, fun η hη x => ?_⟩
  -- adding the input `x` can only shrink the kernel, and not its dimension: it stays the same
  have hle : K (n + 1) (Fin.cons x X) ≤ K n X := by
    intro ξ hξ
    rw [hmem] at hξ ⊢
    intro i
    simpa only [Fin.cons_succ] using hξ i.succ
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [← hX]
    exact Nat.sInf_le ⟨n + 1, Fin.cons x X, rfl⟩)
  have hηK : η ∈ K (n + 1) (Fin.cons x X) := by
    rw [heq, hmem]
    exact hη
  rw [hmem] at hηK
  simpa only [Fin.cons_zero] using hηK 0

/-- Helper: if `(τ, θ') ↦ G τ θ'` is `C²` at `(0, θ)`, then `θ' ↦ ∂_τ G(0, θ')` is differentiable
at `θ`. -/
private theorem differentiableAt_deriv_swz {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : ℝ → P → Y) (θ : P)
    (hG : ContDiffAt ℝ 2 (fun p : ℝ × P => G p.1 p.2) ((0 : ℝ), θ)) :
    DifferentiableAt ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ := by
  set F : ℝ × P → Y := fun p => G p.1 p.2 with hF
  -- `F` is differentiable near `(0, θ)`, so near `θ`, `∂_τ G(0, θ') = D F(0, θ') (1, 0)`
  have hin : Continuous fun θ' : P => ((0 : ℝ), θ') := continuous_const.prodMk continuous_id
  have hev : ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ F ((0 : ℝ), θ') :=
    hin.continuousAt.eventually ((hG.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have h2 : (fun θ' => fderiv ℝ F ((0 : ℝ), θ') ((1 : ℝ), (0 : P)))
      =ᶠ[𝓝 θ] fun θ' => deriv (fun τ => G τ θ') 0 := by
    filter_upwards [hev] with θ' hθ'
    have hl : HasDerivAt (fun τ : ℝ => (τ, θ')) ((1 : ℝ), (0 : P)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ')
    have hc := hθ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    exact hc.deriv.symm
  -- `θ' ↦ D F(0, θ')` is differentiable at `θ`, since `F` is `C²` at `(0, θ)`
  have hA1 : ContDiffAt ℝ 1 (fderiv ℝ F) ((0 : ℝ), θ) := hG.fderiv_right (by norm_num)
  have hd := (hA1.differentiableAt (by norm_num)).comp θ
    ((differentiableAt_const _).prodMk differentiableAt_id)
  exact (hd.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq h2.symm

/-- Helper: the derivative of a differentiable map along `v` is the derivative at `0` of the map
on the line `s ↦ θ + s v`. -/
private theorem fderiv_apply_eq_of_line_swz {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Φ : P → Y} {θ v : P} {y : Y}
    (hΦ : DifferentiableAt ℝ Φ θ) (hl : HasDerivAt (fun s : ℝ => Φ (θ + s • v)) y 0) :
    fderiv ℝ Φ θ v = y := by
  have hline : HasDerivAt (fun s : ℝ => θ + s • v) ((1 : ℝ) • v) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add θ
  have hc := hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by rw [zero_smul, add_zero])
  rw [one_smul] at hc
  exact hc.unique hl

/-! ### Helpers for the rank: analyticity away from the zero rows -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_swz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => f y * g y) y := by
  have hB : (fun y => f y * g y) = fun y => mulB_swz m n p (f y) (g y) := rfl
  rw [hB]
  exact ((mulB_swz m n p).analyticAt_bilinear (f y, g y)).comp₂ hf hg

/-- Helper: under pre-RMSNorm with `ε = 0`, for analytic blocks, the output at `x` is analytic in
the parameters at `θ₀` if no hidden state of `x` at `θ₀` has a zero row. -/
private theorem analyticAt_eval_swz (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ₀ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ k t, hidden A 1 θ₀ x k t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => eval A 1 θ' x) θ₀ := by
  -- the weights are linear functions of the parameters
  have hE : AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.E) θ₀ :=
    (clmE_swz A (dIn := dIn) (dOut := dOut)).analyticAt θ₀
  have hD : AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.D) θ₀ :=
    (clmD_swz A (dIn := dIn) (dOut := dOut)).analyticAt θ₀
  have hr : ∀ ℓ, AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.read ℓ) θ₀ := fun ℓ =>
    (clmRead_swz A (dIn := dIn) (dOut := dOut) ℓ).analyticAt θ₀
  have hw : ∀ ℓ, AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.write ℓ) θ₀ := fun ℓ =>
    (clmWrite_swz A (dIn := dIn) (dOut := dOut) ℓ).analyticAt θ₀
  -- `χ = N_0` after a hidden state: analytic, as that hidden state has no zero row at `θ₀`
  have hN : ∀ k, AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 1 θ' x k) θ₀ →
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 1 θ' x k)) θ₀ := by
    intro k hk
    rw [hA]
    exact (analyticAt_rmsNorm_zero _ (h k)).comp
      (f := fun θ' : Params A dIn dOut => hidden A 1 θ' x k) hk
  -- every hidden state is analytic at `θ₀`, by induction
  have hh : ∀ k : Fin (L + 1),
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 1 θ' x k) θ₀ := by
    intro k
    induction k using Fin.induction with
    | zero =>
      simp only [hidden_zero]
      exact analyticAt_matMul_swz analyticAt_const hE
    | succ k ih =>
      simp only [hidden_succ]
      exact (analyticAt_matMul_swz ih analyticAt_const).add
        (analyticAt_matMul_swz ((hf k _ (Set.mem_univ _)).comp
          (analyticAt_matMul_swz (hN _ ih) (hr k))) (hw k))
  simp only [eval]
  exact analyticAt_matMul_swz (hN _ (hh (Fin.last L))) hD

end rank

/-- **Lemma 3.1 of the note of 21 December 2026, "The rank":** under pre-RMSNorm with `ε = 0`, for
real-analytic blocks, if every direction that is flat for the limit `J_0` at the inputs `x` with no
zero row of `x E` lies in a subspace `V`, then for all small `τ ≠ 0` the residual network has
`fd(θ_τ) ≥ P − dim V`. -/
theorem eventually_funDim_smallWrites_ge_rmsNorm_zero {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (V : Submodule ℝ (Params A dIn dOut))
    (hV : ∀ η : Params A dIn dOut,
      (∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) → smallWritesLimitNorm A θ η x = 0) →
        η ∈ V) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      Module.finrank ℝ (Params A dIn dOut)
        ≤ funDim A 1 (θ.smallWrites τ) + Module.finrank ℝ V := by
  -- the maps `f_ℓ` are differentiable; `χ = N_0` is differentiable at the states without a zero row
  have hfd : ∀ ℓ, Differentiable ℝ (A.f ℓ) := fun ℓ z =>
    ((hf ℓ) z (Set.mem_univ z)).differentiableAt
  have hfc : ∀ ℓ, Continuous (A.f ℓ) := fun ℓ => (hfd ℓ).continuous
  have hχd : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → DifferentiableAt ℝ A.χ h := fun h hh => by
    rw [hA]
    exact (analyticAt_rmsNorm_zero h hh).differentiableAt
  -- a finite batch `X` of inputs with no zero row of `x E` on which the flat directions of `J_0`
  -- at all such inputs are decided
  obtain ⟨n, Xs, hXs⟩ := exists_batch_ker_swz
    (fun x : {x : Matrix T dIn ℝ // ∀ t, (x * θ.E) t ≠ 0} => limitLin_swz A θ (dOut := dOut) x.1)
  obtain ⟨X, hXdef⟩ : ∃ X : Fin n → Matrix T dIn ℝ, X = fun i => (Xs i).1 := ⟨_, rfl⟩
  have hXne : ∀ i t, (X i * θ.E) t ≠ 0 := fun i => by rw [hXdef]; exact (Xs i).2
  -- at `θ_0` every hidden state on the batch is `x E`, so the outputs are analytic there
  have hev : AnalyticAt ℝ (evalBatch A 1 X) (θ.smallWrites 0) := by
    refine AnalyticAt.pi fun i => ?_
    refine analyticAt_eval_swz A hA hf _ (X i) fun k t => ?_
    rw [hidden_smallWrites_zero_swz A θ]
    exact hXne i t
  -- `τ ↦ θ_τ` is continuous, so for `τ` near `0` the outputs are analytic at `θ_τ`
  have hcont : Continuous fun τ : ℝ => θ.smallWrites τ := by
    have e : (fun τ : ℝ => θ.smallWrites τ)
        = fun τ : ℝ => (θ - linW_swz A θ) + τ • linW_swz A θ :=
      funext fun τ => smallWrites_eq_swz A τ θ
    rw [e]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ), AnalyticAt ℝ (evalBatch A 1 X) (θ.smallWrites τ) :=
    hcont.continuousAt.eventually hev.eventually_analyticAt
  -- `G τ θ'` is the batch of outputs at `θ'_τ`
  set G : ℝ → Params A dIn dOut → (Fin n → Matrix T dOut ℝ) :=
    fun τ θ' => evalBatch A 1 X (θ'.smallWrites τ) with hGdef
  -- `(τ, θ') ↦ G τ θ'` is `C²` at `(0, θ)`: `θ'_τ = (θ' - W θ') + τ W θ'` is smooth in `(τ, θ')`
  have hGc : ContDiffAt ℝ 2 (fun p : ℝ × Params A dIn dOut => G p.1 p.2) ((0 : ℝ), θ) := by
    let Wl := LinearMap.toContinuousLinearMap (linW_swz A (dIn := dIn) (dOut := dOut))
    have hS : ContDiff ℝ 2 (fun p : ℝ × Params A dIn dOut => (p.2 - Wl p.2) + p.1 • Wl p.2) :=
      (contDiff_snd.sub (Wl.contDiff.comp contDiff_snd)).add
        (contDiff_fst.smul (Wl.contDiff.comp contDiff_snd))
    have hE : ContDiffAt ℝ 2 (evalBatch A 1 X) ((θ - Wl θ) + (0 : ℝ) • Wl θ) := by
      have h : ContDiffAt ℝ 2 (evalBatch A 1 X) (θ.smallWrites 0) := hev.contDiffAt
      rw [smallWrites_eq_swz A 0 θ] at h
      exact h
    have hc := hE.comp ((0 : ℝ), θ) hS.contDiffAt
    have hfun : (fun p : ℝ × Params A dIn dOut => G p.1 p.2)
        = evalBatch A 1 X ∘ (fun p : ℝ × Params A dIn dOut => (p.2 - Wl p.2) + p.1 • Wl p.2) := by
      funext p
      show evalBatch A 1 X (p.2.smallWrites p.1) = evalBatch A 1 X ((p.2 - Wl p.2) + p.1 • Wl p.2)
      rw [smallWrites_eq_swz A p.1 p.2]
      rfl
    rw [hfun]
    exact hc
  obtain ⟨U, hU, hGU⟩ := hGc.contDiffOn (m := 2) le_rfl (by simp)
  -- `G 0 θ' = (χ(X_i E') D')_i`, and its derivative at `θ`
  have hG0 : G 0 = fun θ' i => A.χ (X i * θ'.E) * θ'.D := by
    funext θ' i
    exact eval_smallWrites_zero_norm A θ' (X i)
  choose a' ha ha' using fun i => hasFDerivAt_chiED_swz A θ (dOut := dOut) (X i)
    (hχd _ (hXne i))
  have hD0 : ∀ v, fderiv ℝ (G 0) θ v
      = fun i => fderiv ℝ A.χ (X i * θ.E) (X i * v.E) * θ.D + A.χ (X i * θ.E) * v.D := by
    intro v
    have hd : HasFDerivAt (G 0) (ContinuousLinearMap.pi a') θ := by
      rw [hG0]
      exact hasFDerivAt_pi.2 ha
    rw [hd.fderiv]
    funext i
    exact ha' i v
  -- `∂_τ G(0, θ') = (𝐃χ(X_i E')(∑_ℓ f_ℓ(χ(X_i E') W'_read) W'_write) D')_i` where no row of
  -- `X_i E'` vanishes
  have hG1 : ∀ θ' : Params A dIn dOut, (∀ i t, (X i * θ'.E) t ≠ 0) →
      deriv (fun τ => G τ θ') 0
        = fun i => fderiv ℝ A.χ (X i * θ'.E)
            (∑ ℓ, A.f ℓ (A.χ (X i * θ'.E) * θ'.read ℓ) * θ'.write ℓ) * θ'.D := by
    intro θ' hθ'
    have hd : HasDerivAt (fun τ => G τ θ') (fun i => fderiv ℝ A.χ (X i * θ'.E)
        (∑ ℓ, A.f ℓ (A.χ (X i * θ'.E) * θ'.read ℓ) * θ'.write ℓ) * θ'.D) 0 :=
      hasDerivAt_pi.2 fun i =>
        hasDerivAt_eval_smallWrites_swz A θ' (X i) (hχd _ (hθ' i)) hfc
    exact hd.deriv
  -- the derivative of `∂_τ G(0, ·)` at `θ` along `π η`: on the line `θ + s π η` the embedding
  -- and the readout stay those of `θ`, so only the reads and the writes move
  have hD1 : ∀ η, fderiv ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ (clmPi_swz A η)
      = fun i => fderiv ℝ A.χ (X i * θ.E)
          (∑ ℓ, (fderiv ℝ (A.f ℓ) (A.χ (X i * θ.E) * θ.read ℓ) (A.χ (X i * θ.E) * η.read ℓ)
              * θ.write ℓ
            + A.f ℓ (A.χ (X i * θ.E) * θ.read ℓ) * η.write ℓ)) * θ.D := by
    intro η
    refine fderiv_apply_eq_of_line_swz (differentiableAt_deriv_swz G θ hGc) ?_
    have he : ∀ s : ℝ, deriv (fun τ => G τ (θ + s • clmPi_swz A η)) 0
        = fun i => fderiv ℝ A.χ (X i * θ.E)
          (∑ ℓ, A.f ℓ (A.χ (X i * θ.E) * (θ.read ℓ + s • η.read ℓ))
            * (θ.write ℓ + s • η.write ℓ)) * θ.D := by
      intro s
      have hEs : (θ + s • clmPi_swz A η).E = θ.E := by
        simp only [Params.add_E, Params.smul_E, clmPi_swz_E, smul_zero, add_zero]
      rw [hG1 _ (fun i t => by rw [hEs]; exact hXne i t)]
      simp only [Params.add_E, Params.smul_E, clmPi_swz_E, smul_zero, add_zero, Params.add_D,
        Params.smul_D, clmPi_swz_D, Params.add_read, Params.smul_read, clmPi_swz_read,
        Params.add_write, Params.smul_write, clmPi_swz_write]
    simp only [he]
    refine hasDerivAt_pi.2 fun i => ?_
    -- the sum over the blocks, then the linear maps `𝐃χ(X_i E)` and `y ↦ y D`
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ =>
      hasDerivAt_block_line_swz A hfd (A.χ (X i * θ.E)) ℓ (θ.read ℓ) (η.read ℓ) (θ.write ℓ)
        (η.write ℓ)
    have hc := (fderiv ℝ A.χ (X i * θ.E)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
    have hc2 := (mulRightCLM_swz (m := T) θ.D).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    exact hc2
  -- `G 0` does not move along `π η = (0, η_read, η_write, 0)`
  have h0 : ∀ η, fderiv ℝ (G 0) θ (clmPi_swz A η) = 0 := by
    intro η
    rw [hD0]
    funext i
    simp only [clmPi_swz_E, clmPi_swz_D, Matrix.mul_zero, map_zero, Matrix.zero_mul, add_zero,
      Pi.zero_apply]
  -- the limit `D_θ G(0, θ)(η - π η) + D_θ(∂_τ G(0, ·))(θ)(π η)` is `(J_0 η)(X_i)`, so its
  -- kernel is flat for `J_0` on the batch, hence at every input without a zero row of `x E`,
  -- hence in `V`
  have hV' : ∀ η, fderiv ℝ (G 0) θ (η - clmPi_swz A η)
      + fderiv ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ (clmPi_swz A η) = 0 → η ∈ V := by
    intro η hη
    rw [hD0, hD1] at hη
    refine hV η fun x hx => hXs η (fun i => ?_) ⟨x, hx⟩
    have hi := congrFun hη i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    show smallWritesLimitNorm A θ η (Xs i).1 = 0
    rw [hXdef] at hi
    refine Eq.trans ?_ hi
    simp only [smallWritesLimitNorm, sub_E_swz, sub_D_swz, clmPi_swz_E, clmPi_swz_D, sub_zero,
      map_add, Matrix.add_mul]
    exact add_right_comm _ _ _
  -- the small-parameter lemma, for `G` smooth on `U`
  have key := eventually_finrank_le_of_small_parameter_of_contDiffOn G θ U hU hGU (clmPi_swz A)
    h0 V hV'
  -- `D_θ G(τ, θ) = J(θ_τ) ∘ S_τ`, so its rank is at most `jacobianRank` at `θ_τ`, at most
  -- `fd(θ_τ)`
  have hrank : ∀ τ, AnalyticAt ℝ (evalBatch A 1 X) (θ.smallWrites τ) →
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (G τ) θ).toLinearMap)
        ≤ funDim A 1 (θ.smallWrites τ) := by
    intro τ han
    let S := LinearMap.toContinuousLinearMap (linSmall_swz A (dIn := dIn) (dOut := dOut) τ)
    have hEv : DifferentiableAt ℝ (evalBatch A 1 X) (S θ) := han.differentiableAt
    have hcomp : HasFDerivAt (G τ) ((fderiv ℝ (evalBatch A 1 X) (S θ)).comp S) θ := by
      have hc := hEv.hasFDerivAt.comp θ S.hasFDerivAt
      exact hc
    rw [hcomp.fderiv]
    calc Module.finrank ℝ
          (LinearMap.range ((fderiv ℝ (evalBatch A 1 X) (S θ)).comp S).toLinearMap)
        ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (evalBatch A 1 X) (S θ)).toLinearMap) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ = jacobianRank A 1 X (θ.smallWrites τ) := rfl
      _ ≤ funDim A 1 (θ.smallWrites τ) := jacobianRank_le_funDim _ X
  filter_upwards [key, hnear.filter_mono nhdsWithin_le_nhds] with τ hτ han
  exact hτ.trans (Nat.add_le_add_right (hrank τ han) _)

end Skips
