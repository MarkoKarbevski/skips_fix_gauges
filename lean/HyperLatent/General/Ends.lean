import HyperLatent.Basic.Normalization
import SkipsLean.Depth.SuffixRMS

/-!
# The ends (Lemma 7)

Paper, Appendix B.3, **Lemma 7** (The ends). "Let `E` and `D` have rank `d`, let `m > 0`, and let
`Ψ` be a map of `ℝ^{T × d}` to itself, bounded in the case (N). If

  `Dχ(m u)[m x Ė + Ψ(u)] D + χ(m u) Ḋ = 0` for all inputs `x` and `u = x E`,

then `Ė = E Ξ` and `Ḋ = -Ξ' D` with two `d × d` matrices. In the case (id), `Ψ(u) = m u (Ξ' - Ξ)`.
In the case (N), `Ξ = Ξ'` is antisymmetric and `Ψ = 0`."

* `ends`: the lemma.
* `finrank_ends_le`: what the proofs of Theorems 2, 4 and 5 take from it. If `Ψ(u)` depends linearly
  on the components `η` of a direction at the layers, the directions `(Ė, η, Ḋ)` that satisfy the
  equation form a space of dimension at most `dim 𝔤` plus that of the space of the `η` with
  `Ψ(u) η = u Ξ''` for all `u`, where `Ξ'' = 0` in the case (N).
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- A vector whose multiples `s b`, `s ≥ 1`, are bounded is zero. -/
private theorem eq_zero_of_norm_smul_le_ends {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] {b : M} {B : ℝ} (h : ∀ s : ℝ, 1 ≤ s → ‖s • b‖ ≤ B) : b = 0 := by
  by_contra hb
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hs1 : (1 : ℝ) ≤ max 1 ((|B| + 1) / ‖b‖) := le_max_left _ _
  have hs2 : (|B| + 1) / ‖b‖ ≤ max 1 ((|B| + 1) / ‖b‖) := le_max_right _ _
  have h1 := h _ hs1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
  rw [div_le_iff₀ hb'] at hs2
  linarith [le_abs_self B]

/-- If `s³ a + s b` is bounded for `s ≥ 1`, the cubic coefficient `a` is zero. -/
private theorem eq_zero_of_norm_cube_smul_add_le_ends {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] {a b : M} {B : ℝ} (h : ∀ s : ℝ, 1 ≤ s → ‖s ^ 3 • a + s • b‖ ≤ B) :
    a = 0 := by
  refine eq_zero_of_norm_smul_le_ends (B := |B| + ‖b‖) fun s hs => ?_
  have h1 := h s hs
  have hs0 : 0 < s := by linarith
  have h2 : ‖s ^ 3 • a‖ ≤ ‖s ^ 3 • a + s • b‖ + ‖s • b‖ := by
    have := norm_sub_le (s ^ 3 • a + s • b) (s • b)
    simpa using this
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs0 3),
    abs_of_pos hs0] at h2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hB := le_abs_self B
  have hB0 := abs_nonneg B
  have e1 : s * (s ^ 2 * ‖a‖) ≤ s * (|B| + ‖b‖) := by nlinarith
  have e2 : s ^ 2 * ‖a‖ ≤ |B| + ‖b‖ := le_of_mul_le_mul_left e1 hs0
  have e3 : s * ‖a‖ ≤ s ^ 2 * ‖a‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha
  linarith

/-- One row of `𝐃N(h)[k] = N(h) Y`, with `v = h_t` and `w = h_t Y`, solved for the row `k` of the
direction: `k = w + (⟨w, v⟩ / (d ε)) v`. -/
private theorem row_eq_of_fderiv_ends {ε : ℝ} (hε : 0 < ε) (v k w : d → ℝ)
    (e : (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))⁻¹ • k
      - ((v ⬝ᵥ k) / (Fintype.card d : ℝ)
          * (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))⁻¹ ^ 3) • v
      = (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))⁻¹ • w) :
    k = w + ((w ⬝ᵥ v) / ((Fintype.card d : ℝ) * ε)) • v := by
  rcases (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ Fintype.card d).eq_or_lt with hD | hD
  · have : IsEmpty d := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hD.symm)
    funext i
    exact isEmptyElim i
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have hpos : 0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε := by
    have := div_nonneg hvv hD.le
    linarith
  have hρpos : 0 < Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) := Real.sqrt_pos.2 hpos
  have hρ2 : Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) ^ 2
      = (v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε := Real.sq_sqrt hpos.le
  generalize Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) = ρ at e hρpos hρ2
  generalize (Fintype.card d : ℝ) = D at e hρ2 hD ⊢
  have hρ0 : ρ ≠ 0 := hρpos.ne'
  have hD0 : D ≠ 0 := hD.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = (v ⬝ᵥ k) / D * ρ⁻¹ ^ 2 := ⟨_, rfl⟩
  -- multiplying the row by `ρ`: `k = w + c v`
  have hk : k = w + c • v := by
    funext i
    have ei := congrFun e i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ei
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
    rw [hc]
    linear_combination ρ * ei - (k i - w i - (v ⬝ᵥ k) / D * ρ⁻¹ ^ 2 * v i) * hinv
  -- the product with `v`: `c d ε = ⟨w, v⟩`
  have hdot : v ⬝ᵥ k = v ⬝ᵥ w + c * (v ⬝ᵥ v) := by
    rw [hk, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : c * (D * ρ ^ 2) = v ⬝ᵥ k := by
    rw [hc]
    field_simp
  have hcD : c * (D * ε) = w ⬝ᵥ v := by
    rw [hρ2] at h1
    rw [dotProduct_comm]
    have h2 : c * (D * ((v ⬝ᵥ v) / D + ε)) = c * (v ⬝ᵥ v) + c * (D * ε) := by
      field_simp
    linarith
  rw [hk]
  congr 2
  rw [eq_div_iff (mul_ne_zero hD0 hε.ne')]
  exact hcD

omit [Nonempty T] in
/-- The rows of a direction `k` with `𝐃N(h)[k] = N(h) Y`, by equation (8). -/
private theorem rows_of_fderiv_rmsNorm_ends [DecidableEq d] {ε : ℝ} (hε : 0 < ε)
    (h k : Matrix T d ℝ) (Y : Matrix d d ℝ)
    (hk : fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) h k
      = Skips.rmsNorm ε h * Y)
    (t : T) :
    k t = h t ᵥ* Y + (((h t ᵥ* Y) ⬝ᵥ h t) / ((Fintype.card d : ℝ) * ε)) • h t := by
  refine row_eq_of_fderiv_ends hε (h t) (k t) (h t ᵥ* Y) ?_
  have e := congrFun hk t
  rw [Skips.fderiv_rmsNorm_apply hε] at e
  refine e.trans ?_
  show Skips.rmsRow ε (h t) ᵥ* Y = _
  rw [Skips.rmsRow, smul_vecMul]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- A matrix that every matrix with rows in `T` multiplies to zero is zero. -/
private theorem eq_zero_of_forall_mul_eq_zero_ends {m n : Type*} [Fintype m]
    {M : Matrix m n ℝ} (h : ∀ w : Matrix T m ℝ, w * M = 0) : M = 0 := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine Matrix.ext_of_single_vecMul fun i => ?_
  rw [Matrix.vecMul_zero]
  exact congrFun (h (Matrix.of fun _ => Pi.single i 1)) t₀

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The rows of the values of `N` span the whole space: a matrix that every `N(u)` multiplies to
zero is zero. -/
private theorem eq_zero_of_rmsNorm_mul_eq_zero_ends {n : Type*} {ε : ℝ} (hε : 0 < ε)
    {M : Matrix d n ℝ} (h : ∀ u : Matrix T d ℝ, Skips.rmsNorm ε u * M = 0) : M = 0 := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine Matrix.ext_of_single_vecMul fun i => ?_
  rw [Matrix.vecMul_zero]
  have e : Skips.rmsRow ε (Pi.single i 1) ᵥ* M = 0 :=
    congrFun (h (Matrix.of fun _ => Pi.single i 1)) t₀
  rw [Skips.rmsRow, smul_vecMul] at e
  refine (smul_eq_zero.1 e).resolve_left (inv_ne_zero (Real.sqrt_pos.2 ?_).ne')
  have : 0 ≤ (Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i 1) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  linarith

omit [Fintype T] in
/-- **Lemma 7, the case (id).** `Dp` is a right inverse of `D` and `Ep` a left inverse of `E`. -/
private theorem ends_id_ends [DecidableEq d] {E : Matrix dIn d ℝ} {D : Matrix d dOut ℝ}
    {Ep : Matrix d dIn ℝ} {Dp : Matrix dOut d ℝ} (hEp : Ep * E = 1) (hDp : D * Dp = 1) {m : ℝ}
    (hm : 0 < m) (Ψ : Matrix T d ℝ → Matrix T d ℝ) (Ed : Matrix dIn d ℝ) (Dd : Matrix d dOut ℝ)
    (h : ∀ x : Matrix T dIn ℝ,
      (m • (x * Ed) + Ψ (x * E)) * D + (m • (x * E)) * Dd = 0) :
    ∃ Ξ Ξ' : Matrix d d ℝ, Ed = E * Ξ ∧ Dd = -(Ξ' * D)
      ∧ ∀ u, Ψ u = m • (u * (Ξ' - Ξ)) := by
  classical
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix d d ℝ, Y = -(Dd * Dp) := ⟨_, rfl⟩
  have hu : ∀ u : Matrix T d ℝ, u * Ep * E = u := fun u => by
    rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
  -- multiplying by `D⁺`: `m x Ė + Ψ(x E) = m x E Ξ'`
  have h1 : ∀ x : Matrix T dIn ℝ, m • (x * Ed) + Ψ (x * E) = m • (x * E * Y) := by
    intro x
    have e := congrArg (· * Dp) (h x)
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.smul_mul, hDp, Matrix.mul_one,
      Matrix.zero_mul] at e
    rw [hY, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_left e
  -- substituting back: `m u (Ξ' D + Ḋ) = 0` for all `u`
  have hDeq : Dd = -(Y * D) := by
    refine eq_neg_of_add_eq_zero_right (eq_zero_of_forall_mul_eq_zero_ends (T := T) fun u => ?_)
    have e := h (u * Ep)
    rw [h1, hu, Matrix.smul_mul, Matrix.smul_mul, ← smul_add] at e
    rw [Matrix.mul_add, ← Matrix.mul_assoc]
    exact (smul_eq_zero.1 e).resolve_left hm.ne'
  -- the value of `Ψ`, with `Ξ = E⁺ Ė`
  have hΨ : ∀ u, Ψ u = m • (u * (Y - Ep * Ed)) := by
    intro u
    have e := h1 (u * Ep)
    rw [hu] at e
    rw [eq_sub_of_add_eq' e, Matrix.mul_sub, smul_sub, Matrix.mul_assoc]
  refine ⟨Ep * Ed, Y, ?_, hDeq, hΨ⟩
  -- `x Ė = x E Ξ` for all `x`
  refine sub_eq_zero.1 (eq_zero_of_forall_mul_eq_zero_ends (T := T) fun x => ?_)
  have e := h1 x
  rw [hΨ, ← smul_add] at e
  have e1 := smul_right_injective _ hm.ne' e
  rw [Matrix.mul_sub] at e1
  rw [Matrix.mul_sub, ← Matrix.mul_assoc x E, sub_eq_zero]
  exact add_right_cancel (e1.trans (by abel) :
    x * Ed + (x * E * Y - x * E * (Ep * Ed)) = _ + (x * E * Y - x * E * (Ep * Ed)))

/-- **Lemma 7, the case (N).** `Dp` is a right inverse of `D` and `Ep` a left inverse of `E`. -/
private theorem ends_rms_ends [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {E : Matrix dIn d ℝ}
    {D : Matrix d dOut ℝ} {Ep : Matrix d dIn ℝ} {Dp : Matrix dOut d ℝ} (hEp : Ep * E = 1)
    (hDp : D * Dp = 1) {m : ℝ} (hm : 0 < m) (Ψ : Matrix T d ℝ → Matrix T d ℝ) {C : ℝ}
    (hΨ : ∀ u, ‖Ψ u‖ ≤ C) (Ed : Matrix dIn d ℝ) (Dd : Matrix d dOut ℝ)
    (h : ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) (m • (x * E))
        (m • (x * Ed) + Ψ (x * E)) * D + Skips.rmsNorm ε (m • (x * E)) * Dd = 0) :
    ∃ Y : Matrix d d ℝ, Yᵀ = -Y ∧ Ed = E * Y ∧ Dd = -(Y * D) ∧ ∀ u, Ψ u = 0 := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix d d ℝ, Y = -(Dd * Dp) := ⟨_, rfl⟩
  have hu : ∀ u : Matrix T d ℝ, u * Ep * E = u := fun u => by
    rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
  -- multiplying by `D⁺`: `𝐃N(m u)[m x Ė + Ψ(u)] = N(m u) Ξ'`
  have h1 : ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) (m • (x * E))
        (m • (x * Ed) + Ψ (x * E)) = Skips.rmsNorm ε (m • (x * E)) * Y := by
    intro x
    have e := congrArg (· * Dp) (h x)
    simp only [Matrix.add_mul, Matrix.mul_assoc, hDp, Matrix.mul_one, Matrix.zero_mul] at e
    rw [hY, Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left e
  -- substituting back: `N(u) (Ξ' D + Ḋ) = 0` for all `u`, and the values of `N` span
  have hDeq : Dd = -(Y * D) := by
    refine eq_neg_of_add_eq_zero_right (eq_zero_of_rmsNorm_mul_eq_zero_ends (T := T) hε
      fun u => ?_)
    have e := h (m⁻¹ • u * Ep)
    rw [h1, hu, smul_smul, mul_inv_cancel₀ hm.ne', one_smul] at e
    rw [Matrix.mul_add, ← Matrix.mul_assoc]
    exact e
  -- the rows of the direction: `(m x Ė + Ψ(u))_t = h_t Ξ' + μ_t h_t` with `h = m u` and
  -- `μ_t = ⟨h_t Ξ', h_t⟩ / (d ε)`
  have hrow : ∀ (x : Matrix T dIn ℝ) (t : T),
      (m • (x * Ed) + Ψ (x * E)) t = (m • (x * E)) t ᵥ* Y
        + ((((m • (x * E)) t ᵥ* Y) ⬝ᵥ (m • (x * E)) t) / ((Fintype.card d : ℝ) * ε))
          • (m • (x * E)) t :=
    fun x t => rows_of_fderiv_rmsNorm_ends hε _ _ Y (h1 x) t
  obtain ⟨t₀⟩ := id ‹Nonempty T›
  -- along a ray `s w` the cubic term vanishes, as `Ψ` is bounded: `⟨u Ξ', u⟩ = 0` for all rows
  have hq : ∀ u : d → ℝ, (u ᵥ* Y) ⬝ᵥ u = 0 := by
    intro u
    obtain ⟨w, hw⟩ : ∃ w : Matrix T dIn ℝ, m • (w * E) = Matrix.of fun _ => u :=
      ⟨m⁻¹ • (Matrix.of fun _ => u) * Ep, by
        rw [hu, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]⟩
    have key : ∀ s : ℝ, 1 ≤ s →
        ‖s ^ 3 • ((((u ᵥ* Y) ⬝ᵥ u) / ((Fintype.card d : ℝ) * ε)) • u)
          + s • (u ᵥ* Y - (m • (w * Ed)) t₀)‖ ≤ C := by
      intro s _
      have e := hrow (s • w) t₀
      have e1 : (m • (s • w * Ed) + Ψ (s • w * E)) t₀
          = s • (m • (w * Ed)) t₀ + Ψ (s • w * E) t₀ := by
        rw [Matrix.smul_mul, smul_comm m s]
        rfl
      have e2 : (m • (s • w * E)) t₀ = s • u := by
        rw [Matrix.smul_mul, smul_comm m s, hw]
        rfl
      rw [e1, e2, smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
      have e3 : Ψ (s • w * E) t₀
          = s ^ 3 • ((((u ᵥ* Y) ⬝ᵥ u) / ((Fintype.card d : ℝ) * ε)) • u)
            + s • (u ᵥ* Y - (m • (w * Ed)) t₀) := by
        funext i
        have ei := congrFun e i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at ei ⊢
        linear_combination ei
      rw [← e3]
      exact (norm_le_pi_norm _ t₀).trans (hΨ _)
    have ha := eq_zero_of_norm_cube_smul_add_le_ends key
    rcases smul_eq_zero.1 ha with h0 | h0
    · rcases div_eq_zero_iff.1 h0 with h0 | h0
      · exact h0
      · have hD0 : (Fintype.card d : ℝ) = 0 := (mul_eq_zero.1 h0).resolve_right hε.ne'
        have : IsEmpty d := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hD0)
        rw [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    · rw [h0, dotProduct_zero]
  -- polarisation: `Ξ'` is antisymmetric
  have hYt : Yᵀ = -Y := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    have hi := hq (Pi.single i 1)
    have hj := hq (Pi.single j 1)
    have hij := hq (Pi.single i 1 + Pi.single j 1)
    simp only [add_vecMul, dotProduct_add, single_one_vecMul, dotProduct_single, Pi.add_apply,
      Matrix.row_apply, mul_one] at hi hj hij
    linarith
  -- with `μ = 0`: `m x Ė + Ψ(u) = m u Ξ'`
  have hk : ∀ x : Matrix T dIn ℝ, m • (x * Ed) + Ψ (x * E) = m • (x * E) * Y := by
    intro x
    funext t
    rw [hrow x t, hq, zero_div, zero_smul, add_zero]
    rfl
  have hk' : ∀ x : Matrix T dIn ℝ, Ψ (x * E) = m • (x * (E * Y - Ed)) := by
    intro x
    rw [eq_sub_of_add_eq' (hk x), Matrix.mul_sub, smul_sub, Matrix.smul_mul, Matrix.mul_assoc]
  -- along a ray, `s m w (E Ξ' - Ė) = Ψ(s w E)` is bounded, so `Ė = E Ξ'`
  have hEeq : E * Y - Ed = 0 := by
    refine eq_zero_of_forall_mul_eq_zero_ends (T := T) fun w => ?_
    have h0 : m • (w * (E * Y - Ed)) = 0 := by
      refine eq_zero_of_norm_smul_le_ends (B := C) fun s _ => ?_
      have e : s • m • (w * (E * Y - Ed)) = Ψ (s • w * E) := by
        rw [hk', Matrix.smul_mul, smul_comm]
      rw [e]
      exact hΨ _
    exact (smul_eq_zero.1 h0).resolve_left hm.ne'
  refine ⟨Y, hYt, (sub_eq_zero.1 hEeq).symm, hDeq, fun u => ?_⟩
  -- so `Ψ = 0`
  have e := hk' (u * Ep)
  rw [hu, hEeq, Matrix.mul_zero, smul_zero] at e
  exact e

omit [Nonempty T] [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The derivative of the identity map in the case (id). -/
private theorem fderiv_map_none_ends (h k : Matrix T d ℝ) :
    fderiv ℝ (Normalization.none.map : Matrix T d ℝ → Matrix T d ℝ) h k = k := by
  have e : fderiv ℝ (fun h : Matrix T d ℝ => h) h = ContinuousLinearMap.id ℝ _ := fderiv_fun_id
  exact DFunLike.congr_fun e k

/-- A matrix with as many independent columns as its rank says has a left inverse, and one with
independent rows a right inverse. -/
private theorem exists_inverses_ends [DecidableEq d] {E : Matrix dIn d ℝ} {D : Matrix d dOut ℝ}
    (hE : E.rank = Fintype.card d) (hD : D.rank = Fintype.card d) :
    (∃ Ep : Matrix d dIn ℝ, Ep * E = 1) ∧ ∃ Dp : Matrix dOut d ℝ, D * Dp = 1 := by
  classical
  exact ⟨Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE),
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)⟩

/-- **Lemma 7 (The ends).** The case (id) is `χ = none`, the case (N) is `χ = rms ε` with
`ε > 0`. -/
theorem ends {χ : Normalization} (hχ : χ.Pos) {E : Matrix dIn d ℝ} {D : Matrix d dOut ℝ}
    (hE : E.rank = Fintype.card d) (hD : D.rank = Fintype.card d) {m : ℝ} (hm : 0 < m)
    (Ψ : Matrix T d ℝ → Matrix T d ℝ) (hΨ : χ ≠ .none → ∃ C : ℝ, ∀ u, ‖Ψ u‖ ≤ C)
    (Ed : Matrix dIn d ℝ) (Dd : Matrix d dOut ℝ)
    (h : ∀ x : Matrix T dIn ℝ, fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) (m • (x * E))
      (m • (x * Ed) + Ψ (x * E)) * D + χ.map (m • (x * E)) * Dd = 0) :
    ∃ Ξ Ξ' : Matrix d d ℝ, Ed = E * Ξ ∧ Dd = -(Ξ' * D) ∧ Ξ ∈ χ.lie d
      ∧ (χ = .none → ∀ u, Ψ u = m • (u * (Ξ' - Ξ)))
      ∧ (χ ≠ .none → Ξ' = Ξ ∧ ∀ u, Ψ u = 0) := by
  classical
  -- a left inverse `E⁺` of `E` and a right inverse `D⁺` of `D`
  obtain ⟨⟨Ep, hEp⟩, Dp, hDp⟩ := exists_inverses_ends hE hD
  cases χ with
  | none =>
    obtain ⟨Ξ, Ξ', h1, h2, h3⟩ := ends_id_ends hEp hDp hm Ψ Ed Dd fun x => by
      have e := h x
      rw [fderiv_map_none_ends] at e
      exact e
    exact ⟨Ξ, Ξ', h1, h2, Submodule.mem_top, fun _ => h3, fun h0 => absurd rfl h0⟩
  | rms ε =>
    have hne : Normalization.rms ε ≠ .none := fun h0 => Normalization.noConfusion h0
    obtain ⟨C, hC⟩ := hΨ hne
    obtain ⟨Y, h0, h1, h2, h3⟩ := ends_rms_ends hχ hEp hDp hm Ψ hC Ed Dd h
    exact ⟨Y, Y, h1, h2, h0, fun h4 => absurd h4 hne, fun _ => ⟨rfl, h3⟩⟩

/-- The components `η` at the layers with `Ψ(u) η = u Ξ''` for all `u`, for a matrix `Ξ''` that is
zero in the case (N): the solutions of equations (9) and (14), and of `Ψ = 0` in the proof of
Theorem 5. -/
def layerSolutions {M : Type*} [AddCommGroup M] [Module ℝ M] (χ : Normalization)
    (Ψ : Matrix T d ℝ → M →ₗ[ℝ] Matrix T d ℝ) : Submodule ℝ M where
  carrier := {η | ∃ Ξ : Matrix d d ℝ, (χ ≠ .none → Ξ = 0) ∧ ∀ u, Ψ u η = u * Ξ}
  zero_mem' := ⟨0, fun _ => rfl, fun u => by rw [map_zero, Matrix.mul_zero]⟩
  add_mem' := by
    rintro η η' ⟨Ξ, h0, h⟩ ⟨Ξ', h0', h'⟩
    exact ⟨Ξ + Ξ', fun hχ => by rw [h0 hχ, h0' hχ, add_zero], fun u => by
      rw [map_add, h, h', Matrix.mul_add]⟩
  smul_mem' := by
    rintro c η ⟨Ξ, h0, h⟩
    exact ⟨c • Ξ, fun hχ => by rw [h0 hχ, smul_zero], fun u => by
      rw [map_smul, h, Matrix.mul_smul]⟩

/-- **The dimension count behind Lemma 7:** the directions `(Ė, η, Ḋ)` with
`Dχ(m u)[m x Ė + Ψ(u) η] D + χ(m u) Ḋ = 0` for all inputs form a space of dimension at most
`dim 𝔤` plus that of `layerSolutions χ Ψ`. -/
theorem finrank_ends_le {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    {χ : Normalization} (hχ : χ.Pos) {E : Matrix dIn d ℝ} {D : Matrix d dOut ℝ}
    (hE : E.rank = Fintype.card d) (hD : D.rank = Fintype.card d) {m : ℝ} (hm : 0 < m)
    (Ψ : Matrix T d ℝ → M →ₗ[ℝ] Matrix T d ℝ)
    (hΨ : χ ≠ .none → ∀ η, ∃ C : ℝ, ∀ u, ‖Ψ u η‖ ≤ C)
    (K : Submodule ℝ (Matrix dIn d ℝ × M × Matrix d dOut ℝ))
    (hK : ∀ η ∈ K, ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) (m • (x * E))
        (m • (x * η.1) + Ψ (x * E) η.2.1) * D + χ.map (m • (x * E)) * η.2.2 = 0) :
    Module.finrank ℝ K ≤ χ.dim (Fintype.card d) + Module.finrank ℝ (layerSolutions χ Ψ) := by
  classical
  obtain ⟨⟨Ep, hEp⟩, -⟩ := exists_inverses_ends hE hD
  -- Lemma 7 for a direction of `K`; in both cases `Ψ(u) η = m u (Ξ' - Ξ)`
  have key : ∀ η ∈ K, ∃ Ξ Ξ' : Matrix d d ℝ, η.1 = E * Ξ ∧ η.2.2 = -(Ξ' * D) ∧ Ξ ∈ χ.lie d
      ∧ (χ ≠ .none → Ξ' = Ξ) ∧ ∀ u, Ψ u η.2.1 = m • (u * (Ξ' - Ξ)) := by
    intro η hη
    obtain ⟨Ξ, Ξ', h1, h2, h3, h4, h5⟩ := ends hχ hE hD hm (fun u => Ψ u η.2.1)
      (fun h0 => hΨ h0 η.2.1) η.1 η.2.2 (hK η hη)
    refine ⟨Ξ, Ξ', h1, h2, h3, fun h0 => (h5 h0).1, fun u => ?_⟩
    by_cases h0 : χ = .none
    · exact h4 h0 u
    · rw [(h5 h0).1, sub_self, Matrix.mul_zero, smul_zero]
      exact (h5 h0).2 u
  have hEΞ : ∀ Ξ : Matrix d d ℝ, Ep * (E * Ξ) = Ξ := fun Ξ => by
    rw [← Matrix.mul_assoc, hEp, Matrix.one_mul]
  -- the linear map `(Ė, η, Ḋ) ↦ (E⁺ Ė, η)` from `K` to `𝔤 × layerSolutions`
  let l : K →ₗ[ℝ] (χ.lie d) × (layerSolutions χ Ψ) :=
    { toFun := fun η => (⟨Ep * (η : Matrix dIn d ℝ × M × Matrix d dOut ℝ).1, by
          obtain ⟨Ξ, Ξ', h1, -, h3, -⟩ := key η η.2
          rw [h1, hEΞ]
          exact h3⟩,
        ⟨(η : Matrix dIn d ℝ × M × Matrix d dOut ℝ).2.1, by
          obtain ⟨Ξ, Ξ', -, -, -, h4, h5⟩ := key η η.2
          exact ⟨m • (Ξ' - Ξ), fun h0 => by rw [h4 h0, sub_self, smul_zero], fun u => by
            rw [h5, Matrix.mul_smul]⟩⟩)
      map_add' := fun η η' => Prod.ext (Subtype.ext (Matrix.mul_add _ _ _)) rfl
      map_smul' := fun c η => Prod.ext (Subtype.ext (Matrix.mul_smul _ _ _)) rfl }
  -- it is injective: if `Ξ = 0` and `η = 0`, then `m u Ξ' = 0` for all `u`, so `Ξ' = 0`
  have hl : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro η hη
    obtain ⟨Ξ, Ξ', h1, h2, -, -, h5⟩ := key η η.2
    have e := LinearMap.mem_ker.1 hη
    have e1 : Ep * (η : Matrix dIn d ℝ × M × Matrix d dOut ℝ).1 = 0 :=
      congrArg (fun p => (p.1 : Matrix d d ℝ)) e
    have e2 : (η : Matrix dIn d ℝ × M × Matrix d dOut ℝ).2.1 = 0 :=
      congrArg (fun p => (p.2 : M)) e
    rw [h1, hEΞ] at e1
    have hΞ' : Ξ' = 0 := eq_zero_of_forall_mul_eq_zero_ends (T := T) fun u => by
      have e3 := h5 u
      rw [e2, map_zero, e1, sub_zero] at e3
      exact (smul_eq_zero.1 e3.symm).resolve_left hm.ne'
    refine Subtype.ext (Prod.ext ?_ (Prod.ext e2 ?_))
    · rw [h1, e1, Matrix.mul_zero]
      rfl
    · rw [h2, hΞ', Matrix.zero_mul, neg_zero]
      rfl
  calc Module.finrank ℝ K ≤ Module.finrank ℝ ((χ.lie d) × (layerSolutions χ Ψ)) :=
      LinearMap.finrank_le_finrank_of_injective hl
    _ = _ := by rw [Module.finrank_prod, Normalization.finrank_lie]

end HyperLatent
