import SkipsLean.EqualRows.Step

/-!
# The count for an MLP block

The note's "Proof of the step", for `tanh`, GELU and gated blocks. The free variables are, for every
token and every hidden unit, the output of the activation (`tanh`), the sigmoid of the gate
(SwiGLU), or the values of `Φ` and of `φ` at what the unit reads (GELU, GeGLU). The read columns of
the hidden units are `λ c_j` (in a gated block those of the gates, and `e_j` those of the values),
and the write rows are `a_j`, or `a_j / λ` where the activation is not bounded.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d : Type*} [Fintype T] [Fintype d] [DecidableEq d]
variable {hid : Type} [Fintype hid] [DecidableEq hid]

/-! ### Rows of the hidden states, and the sphere -/

/-- Helper: one row of `chi0 z h`. -/
private noncomputable def nu_b4 (z : Bool) (x : d → ℝ) : d → ℝ := if z then rmsRow 0 x else x

omit [Fintype T] [DecidableEq d] in
private theorem chi0_row_b4 (z : Bool) (h : Matrix T d ℝ) (t : T) :
    chi0 z h t = nu_b4 z (h t) := by
  cases z <;> rfl

/-- Helper: the values of `nu_b4 z` at rows that are not zero: `n ≠ 0`, and `‖n‖² = d` in the
case (0). -/
private def Sph_b4 (z : Bool) (n : d → ℝ) : Prop :=
  n ≠ 0 ∧ (z = true → n ⬝ᵥ n = (Fintype.card d : ℝ))

omit [DecidableEq d] in
private theorem dot_self_pos_b4 {x : d → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact lt_of_le_of_ne h0 fun h => hx (dotProduct_self_eq_zero.1 h.symm)

omit [DecidableEq d] in
private theorem card_pos_b4 {x : d → ℝ} (hx : x ≠ 0) : (0 : ℝ) < Fintype.card d := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 hx
  exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩

omit [DecidableEq d] in
/-- Helper: `nu_b4 z x = s x` with `s > 0`, and `s² ‖x‖² = d` in the case (0). -/
private theorem nu_eq_b4 (z : Bool) {x : d → ℝ} (hx : x ≠ 0) : ∃ s : ℝ, 0 < s ∧
    nu_b4 z x = s • x ∧ (z = true → s ^ 2 * (x ⬝ᵥ x) = (Fintype.card d : ℝ)) := by
  cases z
  · exact ⟨1, one_pos, (one_smul ℝ x).symm, fun h => absurd h (by decide)⟩
  · have h1 := dot_self_pos_b4 hx
    have h2 := card_pos_b4 hx
    have h3 : 0 < (x ⬝ᵥ x) / (Fintype.card d : ℝ) + 0 := by rw [add_zero]; positivity
    refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 h3), rfl, fun _ => ?_⟩
    rw [inv_pow, Real.sq_sqrt h3.le, add_zero]
    field_simp

omit [DecidableEq d] in
private theorem nu_sph_b4 (z : Bool) {x : d → ℝ} (hx : x ≠ 0) : Sph_b4 z (nu_b4 z x) := by
  obtain ⟨s, hs, h1, h2⟩ := nu_eq_b4 z hx
  refine ⟨h1 ▸ smul_ne_zero hs.ne' hx, fun hz => ?_⟩
  rw [h1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← h2 hz]
  ring

omit [DecidableEq d] in
private theorem nu_of_sph_b4 {z : Bool} {n : d → ℝ} (hn : Sph_b4 z n) : nu_b4 z n = n := by
  cases z
  · rfl
  · show (Real.sqrt ((n ⬝ᵥ n) / (Fintype.card d : ℝ) + 0))⁻¹ • n = n
    rw [hn.2 rfl, div_self (card_pos_b4 hn.1).ne', add_zero, Real.sqrt_one, inv_one, one_smul]

omit [DecidableEq d] in
private theorem Sph_b4.neg {z : Bool} {n : d → ℝ} (hn : Sph_b4 z n) : Sph_b4 z (-n) :=
  ⟨neg_ne_zero.2 hn.1, fun hz => by rw [neg_dotProduct_neg]; exact hn.2 hz⟩

private theorem analyticAt_sqrt_b4 {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y * (1 / 2))) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

omit [DecidableEq d] in
private theorem analyticAt_dot_b4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → d → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y ⬝ᵥ g y) x := by
  have h1 := analyticAt_pi_iff.1 hf
  have h2 := analyticAt_pi_iff.1 hg
  exact Finset.analyticAt_fun_sum _ fun i _ => (h1 i).fun_mul (h2 i)

omit [DecidableEq d] in
private theorem analyticAt_nu_b4 (z : Bool) {x : d → ℝ} (hx : x ≠ 0) :
    AnalyticAt ℝ (nu_b4 z) x := by
  cases z
  · exact analyticAt_id
  · have h1 := dot_self_pos_b4 hx
    have h2 := card_pos_b4 hx
    have h3 : 0 < (x ⬝ᵥ x) / (Fintype.card d : ℝ) + 0 := by rw [add_zero]; positivity
    have h4 : AnalyticAt ℝ (fun y : d → ℝ => (y ⬝ᵥ y) / (Fintype.card d : ℝ) + 0) x :=
      ((analyticAt_dot_b4 analyticAt_id analyticAt_id).fun_div analyticAt_const h2.ne').fun_add
        analyticAt_const
    have h5 := AnalyticAt.comp (g := Real.sqrt) (x := x)
      (f := fun y : d → ℝ => (y ⬝ᵥ y) / (Fintype.card d : ℝ) + 0) (analyticAt_sqrt_b4 h3) h4
    exact (h5.inv (Real.sqrt_pos.2 h3).ne').smul analyticAt_id

/-- Helper: an analytic function that vanishes on a nonempty open set vanishes everywhere. -/
private theorem ext_univ_b4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ∀ x, AnalyticAt ℝ g x) {A : Set E} (hA : IsOpen A) (hAn : A.Nonempty)
    (h : ∀ x ∈ A, g x = 0) (x : E) : g x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hAn
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun x _ => hg x)
    isPreconnected_univ (Set.mem_univ x₀)
    (by filter_upwards [hA.mem_nhds hx₀] with y hy using h y hy) (Set.mem_univ x)

omit [DecidableEq d] in
/-- Helper: an analytic function of `n = nu z x` that vanishes for `x` in a nonempty open set
vanishes on the whole sphere (`{x ≠ 0}` is connected, as `d ≥ 2`). -/
private theorem ext_sph_b4 (z : Bool) (hd : 2 ≤ Fintype.card d) {g : (d → ℝ) → ℝ}
    (hg : ∀ x, AnalyticAt ℝ g x) {A : Set (d → ℝ)} (hA : IsOpen A) (hAn : A.Nonempty)
    (hA0 : ∀ x ∈ A, x ≠ 0) (h : ∀ x ∈ A, g (nu_b4 z x) = 0) {n : d → ℝ} (hn : Sph_b4 z n) :
    g n = 0 := by
  obtain ⟨x₀, hx₀⟩ := hAn
  have hc : IsPreconnected ({0}ᶜ : Set (d → ℝ)) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
    rw [rank_fun']
    exact_mod_cast hd
  have h1 : AnalyticOnNhd ℝ (fun x => g (nu_b4 z x)) ({0}ᶜ : Set (d → ℝ)) := fun x hx =>
    AnalyticAt.comp (g := g) (hg _) (analyticAt_nu_b4 z hx)
  have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (hA0 _ hx₀)
    (by filter_upwards [hA.mem_nhds hx₀] with y hy using h y hy)
    (show n ∈ ({0}ᶜ : Set _) from hn.1)
  have h3 : g (nu_b4 z n) = 0 := h2
  rwa [nu_of_sph_b4 hn] at h3

/-! ### The symmetries `Z` of one hidden state -/

/-- Helper: the number `c` of the note: `trace Z / d` in the case (0), `0` in the case (n). -/
private noncomputable def mu_b4 (z : Bool) : Matrix d d ℝ →ₗ[ℝ] ℝ :=
  if z then (Fintype.card d : ℝ)⁻¹ • Matrix.traceLinearMap d ℝ ℝ else 0

/-- Helper: `Z - c I`. -/
private noncomputable def yy_b4 (z : Bool) : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ :=
  LinearMap.id - (mu_b4 z).smulRight (1 : Matrix d d ℝ)

private theorem yy_apply_b4 (z : Bool) (Z : Matrix d d ℝ) : yy_b4 z Z = Z - mu_b4 z Z • 1 := rfl

/-- Helper: all matrices in the case (n), antisymmetric plus multiples of `I` in the case (0). -/
private noncomputable def symLie_b4 (z : Bool) : Submodule ℝ (Matrix d d ℝ) :=
  if z then (antisymmetric d).comap (yy_b4 true) else ⊤

private theorem finrank_symLie_b4 (z : Bool) :
    Module.finrank ℝ (symLie_b4 z : Submodule ℝ (Matrix d d ℝ)) ≤ symDim z d := by
  cases z
  · show Module.finrank ℝ (⊤ : Submodule ℝ (Matrix d d ℝ)) ≤ Fintype.card d ^ 2
    rw [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  · show Module.finrank ℝ ((antisymmetric d).comap (yy_b4 true)) ≤ _
    -- `Z ↦ (Z - c I, c)` is injective
    let f : (antisymmetric d).comap (yy_b4 (d := d) true) →ₗ[ℝ] antisymmetric d × ℝ :=
      ((yy_b4 (d := d) true).restrict (p := (antisymmetric d).comap (yy_b4 true))
        (q := antisymmetric d) fun _ hx => hx).prod ((mu_b4 true).comp (Submodule.subtype _))
    have hf : Function.Injective f := by
      intro a b hab
      have h1 : yy_b4 true (a : Matrix d d ℝ) = yy_b4 true (b : Matrix d d ℝ) :=
        congrArg (fun p : antisymmetric d × ℝ => (p.1 : Matrix d d ℝ)) hab
      have h2 : mu_b4 true (a : Matrix d d ℝ) = mu_b4 true (b : Matrix d d ℝ) :=
        congrArg Prod.snd hab
      rw [yy_apply_b4, yy_apply_b4, h2] at h1
      exact Subtype.ext (sub_left_injective h1)
    have h := LinearMap.finrank_le_finrank_of_injective hf
    rwa [Module.finrank_prod, finrank_antisymmetric, Module.finrank_self] at h

/-- Helper: one row of `tangent0 z Z n`. -/
private noncomputable def tau_b4 (z : Bool) (Z : Matrix d d ℝ) (n : d → ℝ) : d → ℝ :=
  n ᵥ* Z - (if z then (n ᵥ* Z ⬝ᵥ n) / (Fintype.card d : ℝ) else 0) • n

omit [Fintype T] [DecidableEq d] in
private theorem tangent0_row_b4 (z : Bool) (Z : Matrix d d ℝ) (n : Matrix T d ℝ) (t : T) :
    tangent0 z Z n t = tau_b4 z Z (n t) := by
  cases z
  · show (n * Z) t = n t ᵥ* Z - (0 : ℝ) • n t
    rw [zero_smul, sub_zero]; rfl
  · rfl

omit [DecidableEq d] in
private theorem tau_neg_b4 (z : Bool) (Z : Matrix d d ℝ) (n : d → ℝ) :
    tau_b4 z Z (-n) = -tau_b4 z Z n := by
  unfold tau_b4
  rw [Matrix.neg_vecMul, neg_dotProduct_neg, smul_neg]
  abel

omit [DecidableEq d] in
private theorem analyticAt_vecMul_b4 {m : Type*} [Fintype m] (Z : Matrix d m ℝ) (x : d → ℝ) :
    AnalyticAt ℝ (fun n : d → ℝ => n ᵥ* Z) x :=
  (LinearMap.toContinuousLinearMap (Matrix.vecMulLinear Z)).analyticAt x

omit [DecidableEq d] in
private theorem analyticAt_tau_b4 (z : Bool) (Z : Matrix d d ℝ) (x : d → ℝ) :
    AnalyticAt ℝ (tau_b4 z Z) x := by
  refine (analyticAt_vecMul_b4 Z x).fun_sub (AnalyticAt.fun_smul ?_ analyticAt_id)
  cases z
  · exact analyticAt_const
  · exact AnalyticAt.fun_mul (analyticAt_dot_b4 (analyticAt_vecMul_b4 Z x) analyticAt_id)
      analyticAt_const

/-- Helper: for `Z` in the space of the symmetries, `ñ = n (Z - c I)` on the sphere. -/
private theorem tau_of_mem_b4 {z : Bool} {Z : Matrix d d ℝ} (hZ : Z ∈ symLie_b4 z) {n : d → ℝ}
    (hn : Sph_b4 z n) : tau_b4 z Z n = n ᵥ* yy_b4 z Z := by
  have h0 : n ᵥ* yy_b4 z Z = n ᵥ* Z - mu_b4 z Z • n := by
    rw [yy_apply_b4, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
  cases z
  · rw [h0]; rfl
  · have h1 : (yy_b4 true Z)ᵀ = -yy_b4 true Z := hZ
    -- `⟨n (Z - c I), n⟩ = 0`
    have h2 : n ᵥ* yy_b4 true Z ⬝ᵥ n = 0 := by
      have e : n ᵥ* yy_b4 true Z ⬝ᵥ n = -(n ᵥ* yy_b4 true Z ⬝ᵥ n) := by
        conv_lhs => rw [dotProduct_comm, ← Matrix.mulVec_transpose, h1, Matrix.neg_mulVec,
          dotProduct_neg, Matrix.dotProduct_mulVec]
      linarith
    rw [h0, sub_dotProduct, smul_dotProduct, hn.2 rfl, smul_eq_mul] at h2
    have h3 : (n ᵥ* Z ⬝ᵥ n) / (Fintype.card d : ℝ) = mu_b4 true Z := by
      rw [div_eq_iff (card_pos_b4 hn.1).ne']; linarith
    rw [h0]
    show n ᵥ* Z - ((n ᵥ* Z ⬝ᵥ n) / (Fintype.card d : ℝ)) • n = _
    rw [h3]

/-- Helper: `⟨x Z, x⟩ = ν ‖x‖²` for all `x` means that `Z` is `ν I` plus an antisymmetric matrix,
and `ν = trace Z / d`. -/
private theorem mem_symLie_true_b4 [Nonempty d] {Z : Matrix d d ℝ} {ν : ℝ}
    (h : ∀ x : d → ℝ, x ᵥ* Z ⬝ᵥ x = ν * (x ⬝ᵥ x)) :
    mu_b4 true Z = ν ∧ Z ∈ symLie_b4 true := by
  -- polarization at the coordinate vectors
  have h1 : ∀ i j, Z i j + Z j i = 2 * ν * (1 : Matrix d d ℝ) i j := by
    intro i j
    have e := h (Pi.single i 1 + Pi.single j 1)
    have ei := h (Pi.single i 1)
    have ej := h (Pi.single j 1)
    simp only [Matrix.add_vecMul, dotProduct_add, Matrix.single_one_vecMul, dotProduct_single,
      Matrix.row_apply, mul_one, Pi.add_apply, Pi.single_apply] at e ei ej
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [ite_true] at ei ⊢; linarith
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [hij, hji, ite_false, ite_true] at e ei ej ⊢; linarith
  have h2 : ∀ i, Z i i = ν := fun i => by have := h1 i i; rw [Matrix.one_apply_eq] at this; linarith
  have h3 : mu_b4 true Z = ν := by
    show (Fintype.card d : ℝ)⁻¹ * ∑ i, Z i i = ν
    have hc : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨h3, ?_⟩
  show (yy_b4 true Z)ᵀ = -yy_b4 true Z
  rw [yy_apply_b4, h3]
  ext i j
  have e := h1 i j
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, Matrix.one_apply] at e ⊢
  by_cases hij : i = j
  · subst hij; simp only [ite_true] at e ⊢; linarith
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, hji, ite_false] at e ⊢; linarith

/-- Helper, (L3) of the note: if `λ ñ c + n ρ = 0` on the sphere for a column `c ≠ 0`, then `Z` is a
symmetry and `ρ = -λ (Z - c I) c`. -/
private theorem l3_b4 (z : Bool) {Z : Matrix d d ℝ} {c ρ : d → ℝ} (hc : c ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) (h : ∀ n, Sph_b4 z n → lam * (tau_b4 z Z n ⬝ᵥ c) + n ⬝ᵥ ρ = 0) :
    Z ∈ symLie_b4 z ∧ ρ = -(lam • (yy_b4 z Z *ᵥ c)) := by
  cases z
  · refine ⟨show Z ∈ (⊤ : Submodule ℝ (Matrix d d ℝ)) from trivial, ?_⟩
    have h1 : ∀ n : d → ℝ, n ⬝ᵥ (lam • (Z *ᵥ c) + ρ) = 0 := by
      intro n
      by_cases hn : n = 0
      · rw [hn, zero_dotProduct]
      · have e := h n ⟨hn, fun h => absurd h (by decide)⟩
        have e1 : tau_b4 false Z n = n ᵥ* Z := by
          show n ᵥ* Z - (0 : ℝ) • n = _; rw [zero_smul, sub_zero]
        rw [e1] at e
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]; exact e
    have h2 := dotProduct_self_eq_zero.1 (h1 (lam • (Z *ᵥ c) + ρ))
    have h3 : yy_b4 false Z = Z := by
      rw [yy_apply_b4]; show Z - (0 : ℝ) • 1 = Z; rw [zero_smul, sub_zero]
    rw [h3]; exact eq_neg_of_add_eq_zero_right h2
  · have : Nonempty d := (Function.ne_iff.1 hc).nonempty
    set X : d → ℝ := lam • (Z *ᵥ c) + ρ with hX
    have hnX : ∀ x : d → ℝ, x ⬝ᵥ X = lam * (x ᵥ* Z ⬝ᵥ c) + x ⬝ᵥ ρ := fun x => by
      rw [hX, dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]
    -- the identity for every row `x`, without the denominators
    have h1 : ∀ x : d → ℝ, (x ⬝ᵥ x) * (x ⬝ᵥ X) = lam * (x ᵥ* Z ⬝ᵥ x) * (x ⬝ᵥ c) := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · obtain ⟨s, hs, e1, e2⟩ := nu_eq_b4 true hx
        have e := h _ (nu_sph_b4 true hx)
        have hdp := card_pos_b4 hx
        have e3 : tau_b4 true Z (nu_b4 true x)
            = s • (x ᵥ* Z) - (s ^ 2 * (x ᵥ* Z ⬝ᵥ x) / (Fintype.card d : ℝ) * s) • x := by
          rw [e1]
          show (s • x) ᵥ* Z - (((s • x) ᵥ* Z ⬝ᵥ (s • x)) / (Fintype.card d : ℝ)) • (s • x) = _
          rw [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            smul_smul]
          congr 3; ring
        rw [e3, e1, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct] at e
        simp only [smul_eq_mul] at e
        have e4 := e2 rfl
        have hxx := dot_self_pos_b4 hx
        rw [hnX]
        have e5 : s ^ 2 / (Fintype.card d : ℝ) = (x ⬝ᵥ x)⁻¹ := by
          rw [← e4]; field_simp
        have e6 : s * (lam * (x ᵥ* Z ⬝ᵥ c) + x ⬝ᵥ ρ
            - lam * ((x ⬝ᵥ x)⁻¹ * (x ᵥ* Z ⬝ᵥ x) * (x ⬝ᵥ c))) = 0 := by
          rw [← e5, ← e]; ring
        have e7 := (mul_eq_zero.1 e6).resolve_left hs.ne'
        have e8 : lam * (x ᵥ* Z ⬝ᵥ c) + x ⬝ᵥ ρ
            = lam * ((x ⬝ᵥ x)⁻¹ * (x ᵥ* Z ⬝ᵥ x) * (x ⬝ᵥ c)) := by linarith
        rw [e8]; field_simp
    have hcc := dot_self_pos_b4 hc
    -- `X` is a multiple of `c`: look at the part of `X` that is orthogonal to `c`
    obtain ⟨m, hm⟩ : ∃ m : ℝ, X = m • c := by
      refine ⟨(X ⬝ᵥ c) / (c ⬝ᵥ c), ?_⟩
      set m := (X ⬝ᵥ c) / (c ⬝ᵥ c)
      have e1 : (X - m • c) ⬝ᵥ c = 0 := by
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hcc.ne', sub_self]
      have e2 := h1 (X - m • c)
      have e3 : (X - m • c) ⬝ᵥ X = (X - m • c) ⬝ᵥ (X - m • c) := by
        rw [dotProduct_sub (X - m • c) X (m • c), dotProduct_smul, e1, smul_zero, sub_zero]
      rw [e1, mul_zero, e3] at e2
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (mul_self_eq_zero.1 e2))
    -- the quadratic form `m ‖x‖² - λ ⟨x Z, x⟩` vanishes where `x c ≠ 0`, hence everywhere
    have h2 : ∀ x : d → ℝ, x ⬝ᵥ c ≠ 0 → m * (x ⬝ᵥ x) = lam * (x ᵥ* Z ⬝ᵥ x) := by
      intro x hx
      have e := h1 x
      rw [hm, dotProduct_smul, smul_eq_mul] at e
      refine mul_right_cancel₀ hx ?_
      linarith
    have h3 : ∀ x : d → ℝ, m * (x ⬝ᵥ x) = lam * (x ᵥ* Z ⬝ᵥ x) := by
      intro x
      by_cases hx : x ⬝ᵥ c = 0
      · have e1 := h2 (x + c) (by rw [add_dotProduct, hx, zero_add]; exact hcc.ne')
        have e2 := h2 (x - c) (by rw [sub_dotProduct, hx, zero_sub]; exact neg_ne_zero.2 hcc.ne')
        have e3 := h2 c hcc.ne'
        simp only [Matrix.add_vecMul, Matrix.sub_vecMul, add_dotProduct, sub_dotProduct,
          dotProduct_add, dotProduct_sub] at e1 e2
        linarith
      · exact h2 x hx
    obtain ⟨h4, h5⟩ := mem_symLie_true_b4 (Z := Z) (ν := m / lam) fun x => by
      have := h3 x
      field_simp; linarith
    refine ⟨h5, ?_⟩
    rw [yy_apply_b4, h4, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub,
      smul_smul, mul_div_cancel₀ _ hlam, ← hm, hX]
    abel

/-! ### The linear algebra of the write rows, (L1) and (L2) of the note -/

/-- Helper: a `2 × 2` minor of the rows `v` and `w`. -/
private def mn_b4 (v w : d → ℝ) (i k : d) : ℝ := v i * w k - v k * w i

/-- Helper: `v` is a multiple of `w`, written with minors; `v = 0` in the case (n). -/
private def Par_b4 (z : Bool) (v w : d → ℝ) : Prop :=
  (∀ i k, mn_b4 v w i k = 0) ∧ (z = false → v = 0)

omit [Fintype d] [DecidableEq d] in
private theorem par_of_rad_b4 {z : Bool} {v w : d → ℝ}
    (h : ∃ a : ℝ, v = a • w ∧ (z = false → a = 0)) : Par_b4 z v w := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨fun i k => ?_, fun hz => by rw [h1, h2 hz, zero_smul]⟩
  rw [h1]; simp only [mn_b4, Pi.smul_apply, smul_eq_mul]; ring

omit [Fintype d] [DecidableEq d] in
private theorem Par_b4.sub {z : Bool} {v v' w : d → ℝ} (h : Par_b4 z v w) (h' : Par_b4 z v' w) :
    Par_b4 z (v - v') w := by
  refine ⟨fun i k => ?_, fun hz => by rw [h.2 hz, h'.2 hz, sub_zero]⟩
  have e1 := h.1 i k
  have e2 := h'.1 i k
  simp only [mn_b4, Pi.sub_apply] at e1 e2 ⊢
  linarith

omit [DecidableEq d] in
/-- Helper: in a matrix of rank at least 2, every row that is not zero has another row that is
independent of it. -/
private theorem exists_ind_b4 {ι : Type*} [Fintype ι] {M : Matrix ι d ℝ} (hM : 2 ≤ M.rank) {j : ι}
    (hj : M j ≠ 0) : ∃ l i k, mn_b4 (M j) (M l) i k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
  have hi' : M j i ≠ 0 := hi
  have e : M = Matrix.vecMulVec (fun l => M l i / M j i) (M j) := by
    ext l k
    have h := hcon l i k
    simp only [mn_b4] at h
    rw [Matrix.vecMulVec_apply]
    field_simp
    linarith
  have h1 : M.rank ≤ 1 := by rw [e]; exact Matrix.rank_vecMulVec_le _ _
  omega

omit [Fintype d] [DecidableEq d] in
private theorem mn_self_b4 (v : d → ℝ) (i k : d) : mn_b4 v v i k = 0 := by
  simp only [mn_b4]; ring

omit [DecidableEq d] [DecidableEq hid] in
private theorem analyticAt_mn_b4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → d → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (i k : d) :
    AnalyticAt ℝ (fun y => mn_b4 (f y) (g y) i k) x := by
  have h1 := analyticAt_pi_iff.1 hf
  have h2 := analyticAt_pi_iff.1 hg
  exact ((h1 i).fun_mul (h2 k)).fun_sub ((h1 k).fun_mul (h2 i))

omit [DecidableEq d] [DecidableEq hid] in
private theorem analyticAt_comp_vecMul_b4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Matrix hid d ℝ) {f : E → hid → ℝ} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => f y ᵥ* a) x :=
  AnalyticAt.comp (g := fun u : hid → ℝ => u ᵥ* a) (analyticAt_vecMul_b4 a _) hf

omit [Fintype d] [DecidableEq d] in
/-- Helper: the output for hidden units that are `0` except two. -/
private theorem two_vecMul_b4 (a : Matrix hid d ℝ) (l m : hid) (s t : ℝ) :
    (Pi.single l s + Pi.single m t : hid → ℝ) ᵥ* a = s • a l + t • a m := by
  rw [Matrix.add_vecMul, Matrix.single_vecMul, Matrix.single_vecMul]; rfl

omit [DecidableEq d] in
/-- Helper, (L1) of the note for `tanh`: if `∑ (1 - y_j²) β_j a_j` is a multiple of `∑ y_j a_j` for
all `y` in an open set, then `β = 0`. -/
private theorem l1_tanh_b4 {a : Matrix hid d ℝ}
    (hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0) {Q : Set (hid → ℝ)} (hQ : IsOpen Q)
    (hQn : Q.Nonempty) (β : hid → ℝ)
    (h : ∀ y ∈ Q, ∀ i k, mn_b4 ((fun j => (1 - y j ^ 2) * β j) ᵥ* a) (y ᵥ* a) i k = 0) :
    β = 0 := by
  -- the minors are polynomials in `y`, so they vanish for all `y`
  have h1 : ∀ y : hid → ℝ, ∀ i k,
      mn_b4 ((fun j => (1 - y j ^ 2) * β j) ᵥ* a) (y ᵥ* a) i k = 0 := fun y i k => by
    refine ext_univ_b4 (g := fun y : hid → ℝ =>
      mn_b4 ((fun j => (1 - y j ^ 2) * β j) ᵥ* a) (y ᵥ* a) i k) (fun x => ?_) hQ hQn
      (fun y hy => h y hy i k) y
    refine analyticAt_mn_b4 (analyticAt_comp_vecMul_b4 a (analyticAt_pi_iff.2 fun j => ?_))
      (analyticAt_vecMul_b4 a x) i k
    exact (analyticAt_const.fun_sub ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : hid => ℝ) j).analyticAt x |>.fun_pow 2)).fun_mul analyticAt_const
  funext l
  obtain ⟨m, i, k, hD⟩ := hind l
  have hlm : l ≠ m := fun e => hD (by rw [← e]; exact mn_self_b4 _ _ _)
  -- all `y` are `0` but `y_l = s` and `y_m = t`
  have h2 : ∀ s t : ℝ, s * mn_b4 (β ᵥ* a) (a l) i k + t * mn_b4 (β ᵥ* a) (a m) i k
      - β l * s ^ 2 * t * mn_b4 (a l) (a m) i k + β m * t ^ 2 * s * mn_b4 (a l) (a m) i k = 0 := by
    intro s t
    have e := h1 (Pi.single l s + Pi.single m t) i k
    have e1 : (fun j => (1 - (Pi.single l s + Pi.single m t : hid → ℝ) j ^ 2) * β j)
        = β - (Pi.single l (s ^ 2 * β l) + Pi.single m (t ^ 2 * β m) : hid → ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      by_cases hjl : j = l
      · subst hjl; simp only [ite_true, hlm, ite_false]; ring
      · by_cases hjm : j = m
        · subst hjm; simp only [ite_true, hjl, ite_false]; ring
        · simp only [hjl, hjm, ite_false]; ring
    rw [e1, Matrix.sub_vecMul, two_vecMul_b4, two_vecMul_b4] at e
    simp only [mn_b4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    linarith
  have a1 := h2 1 0
  have a2 := h2 0 1
  have a3 := h2 1 1
  have a4 := h2 2 1
  refine (mul_eq_zero.1 (?_ : β l * mn_b4 (a l) (a m) i k = 0)).resolve_right hD
  linarith

omit [DecidableEq d] in
/-- Helper, (L1) of the note for gated blocks: if `∑ u_j (α_j - β_j u_j) a_j` is a multiple of
`∑ u_j a_j` for all `u` in an open set, then `β = 0` and all `α_j` are equal. -/
private theorem l1_gated_b4 {a : Matrix hid d ℝ} (ha : ∀ j, a j ≠ 0)
    (hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0) {Q : Set (hid → ℝ)} (hQ : IsOpen Q)
    (hQn : Q.Nonempty) (α β : hid → ℝ)
    (h : ∀ u ∈ Q, ∀ i k, mn_b4 ((fun j => u j * (α j - β j * u j)) ᵥ* a) (u ᵥ* a) i k = 0) :
    β = 0 ∧ ∀ j l, α j = α l := by
  have h1 : ∀ u : hid → ℝ, ∀ i k,
      mn_b4 ((fun j => u j * (α j - β j * u j)) ᵥ* a) (u ᵥ* a) i k = 0 := fun u i k => by
    refine ext_univ_b4 (g := fun u : hid → ℝ =>
      mn_b4 ((fun j => u j * (α j - β j * u j)) ᵥ* a) (u ᵥ* a) i k) (fun x => ?_) hQ hQn
      (fun y hy => h y hy i k) u
    refine analyticAt_mn_b4 (analyticAt_comp_vecMul_b4 a (analyticAt_pi_iff.2 fun j => ?_))
      (analyticAt_vecMul_b4 a x) i k
    have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : hid => ℝ) j).analyticAt x
    exact hj.fun_mul (analyticAt_const.fun_sub (analyticAt_const.fun_mul hj))
  -- all `u` are `0` but `u_l = s` and `u_m = t`
  have h2 : ∀ l m i k, mn_b4 (a l) (a m) i k ≠ 0 → ∀ s t : ℝ,
      s * t * ((α l - β l * s) - (α m - β m * t)) = 0 := by
    intro l m i k hD s t
    have hlm : l ≠ m := fun e => hD (by rw [← e]; exact mn_self_b4 _ _ _)
    have e := h1 (Pi.single l s + Pi.single m t) i k
    have e1 : (fun j => (Pi.single l s + Pi.single m t : hid → ℝ) j
          * (α j - β j * (Pi.single l s + Pi.single m t : hid → ℝ) j))
        = (Pi.single l (s * (α l - β l * s)) + Pi.single m (t * (α m - β m * t)) : hid → ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.single_apply]
      by_cases hjl : j = l
      · subst hjl; simp only [ite_true, hlm, ite_false]; ring
      · by_cases hjm : j = m
        · subst hjm; simp only [ite_true, hjl, ite_false]; ring
        · simp only [hjl, hjm, ite_false]; ring
    rw [e1, two_vecMul_b4, two_vecMul_b4] at e
    refine (mul_eq_zero.1 (?_ : _ * mn_b4 (a l) (a m) i k = 0)).resolve_right hD
    simp only [mn_b4, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    linarith
  have h3 : β = 0 := by
    funext l
    obtain ⟨m, i, k, hD⟩ := hind l
    have a1 := h2 l m i k hD 1 1
    have a2 := h2 l m i k hD 2 1
    show β l = 0
    linarith
  refine ⟨h3, ?_⟩
  have h4 : ∀ l m i k, mn_b4 (a l) (a m) i k ≠ 0 → α l = α m := by
    intro l m i k hD
    have a1 := h2 l m i k hD 1 1
    rw [h3] at a1
    simp only [Pi.zero_apply] at a1
    linarith
  intro j l
  by_cases hjl : ∃ i k, mn_b4 (a j) (a l) i k ≠ 0
  · obtain ⟨i, k, hD⟩ := hjl
    exact h4 j l i k hD
  · -- `a_j` and `a_l` are parallel: compare both with a third row
    push Not at hjl
    obtain ⟨m, i, k, hD⟩ := hind j
    rw [h4 j m i k hD]
    refine (h4 l m i k fun e => hD ?_).symm
    obtain ⟨o, ho⟩ := Function.ne_iff.1 (ha l)
    have ho' : a l o ≠ 0 := ho
    refine (mul_eq_zero.1 (?_ : mn_b4 (a j) (a m) i k * a l o = 0)).resolve_right ho'
    have b1 := hjl i o
    have b2 := hjl k o
    simp only [mn_b4] at e b1 b2 ⊢
    linear_combination a m k * b1 - a m i * b2 + a j o * e

omit [DecidableEq hid] in
/-- Helper: a fixed row that is a multiple of `u a` for all `u` in an open set is `0`, as `a` has
rank `d ≥ 2`. -/
private theorem np_b4 (hd : 2 ≤ Fintype.card d) {a : Matrix hid d ℝ} {a' : Matrix d hid ℝ}
    (haa : a' * a = 1) {Q : Set (hid → ℝ)} (hQ : IsOpen Q) (hQn : Q.Nonempty) {v : d → ℝ}
    (h : ∀ u ∈ Q, ∀ i k, mn_b4 v (u ᵥ* a) i k = 0) : v = 0 := by
  funext i
  have : Nontrivial d := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨k, hk⟩ := exists_ne i
  have e := ext_univ_b4 (g := fun u : hid → ℝ => mn_b4 v (u ᵥ* a) i k)
    (fun x => analyticAt_mn_b4 analyticAt_const (analyticAt_vecMul_b4 a x) i k) hQ hQn
    (fun u hu => h u hu i k) ((Pi.single k 1 : d → ℝ) ᵥ* a')
  simp only [mn_b4, Matrix.vecMul_vecMul, haa, Matrix.vecMul_one, Pi.single_apply, ite_true,
    hk.symm, ite_false] at e
  show v i = 0
  linarith

/-- Helper, (L2) of the note: if `u ω` depends, up to multiples of `u a`, only on `u a`, for all `u`
in an open set, then `ω = a Z'`. -/
private theorem l2_b4 (hd : 2 ≤ Fintype.card d) {a : Matrix hid d ℝ} {a' : Matrix d hid ℝ}
    (haa : a' * a = 1) {Q : Set (hid → ℝ)} (hQ : IsOpen Q) (hQn : Q.Nonempty)
    {ω : Matrix hid d ℝ} {F₀ : (d → ℝ) → d → ℝ}
    (h : ∀ u ∈ Q, ∀ i k, mn_b4 (u ᵥ* ω - F₀ (u ᵥ* a)) (u ᵥ* a) i k = 0) :
    a * (a' * ω) = ω := by
  -- a row `κ` with `κ a = 0` has `κ ω = 0`
  have h1 : ∀ κ : hid → ℝ, κ ᵥ* a = 0 → κ ᵥ* ω = 0 := by
    intro κ hκ
    obtain ⟨u₀, hu₀⟩ := hQn
    have hc : Continuous fun s : ℝ => u₀ + s • κ := by fun_prop
    have h0 : ∀ᶠ s : ℝ in 𝓝 0, u₀ + s • κ ∈ Q :=
      hc.continuousAt.eventually_mem (hQ.mem_nhds (by simpa using hu₀))
    obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, u₀ + s • κ ∈ Q ∧ s ≠ 0 :=
      ((h0.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    have hQ' : IsOpen (Q ∩ (fun u => u + s • κ) ⁻¹' Q) :=
      hQ.inter (hQ.preimage (continuous_id.add continuous_const))
    have e := np_b4 hd haa hQ' ⟨u₀, hu₀, hs⟩ (v := s • (κ ᵥ* ω)) fun u hu i k => by
      have e1 := h u hu.1 i k
      have e2 := h (u + s • κ) hu.2 i k
      rw [Matrix.add_vecMul, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hκ,
        smul_zero, add_zero] at e2
      simp only [mn_b4, Pi.add_apply, Pi.sub_apply] at e1 e2 ⊢
      linarith
    exact (smul_eq_zero.1 e).resolve_left hs0
  refine Matrix.ext_of_single_vecMul fun j => ?_
  have e := h1 (Pi.single j 1 - (Pi.single j 1 ᵥ* a) ᵥ* a') (by
    rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul _ a' a, haa, Matrix.vecMul_one, sub_self])
  rw [Matrix.sub_vecMul, sub_eq_zero] at e
  rw [e, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]

/-! ### From matrices to one row -/

/-- Helper: the matrix `M` with row `t₀` replaced by `r`. -/
private def up_b4 [DecidableEq T] {m : Type*} (M : Matrix T m ℝ) (t₀ : T) (r : m → ℝ) :
    Matrix T m ℝ := Function.update M t₀ r

omit [Fintype T] in
private theorem up_self_b4 [DecidableEq T] {m : Type*} (M : Matrix T m ℝ) (t₀ : T) (r : m → ℝ) :
    up_b4 M t₀ r t₀ = r := Function.update_self _ _ _

omit [Fintype T] in
private theorem up_ne_b4 [DecidableEq T] {m : Type*} (M : Matrix T m ℝ) {t₀ t : T} (ht : t ≠ t₀)
    (r : m → ℝ) : up_b4 M t₀ r t = M t := Function.update_of_ne ht _ _

omit [Fintype T] in
private theorem up_eq_self_b4 [DecidableEq T] {m : Type*} (M : Matrix T m ℝ) (t₀ : T) :
    up_b4 M t₀ (M t₀) = M := Function.update_eq_self _ _

omit [Fintype T] in
private theorem continuous_up_b4 [DecidableEq T] {m : Type*} (M : Matrix T m ℝ) (t₀ : T) :
    Continuous fun r : m → ℝ => up_b4 M t₀ r :=
  Continuous.update (A := fun _ : T => m → ℝ) continuous_const t₀ continuous_id

omit [Fintype T] [DecidableEq d] in
/-- Helper: vary only row `t₀` of the hidden state and of the free variables. The hypothesis on `F`
then says that row `t₀` of the derivative of the output depends, up to multiples of row `t₀` of the
output, only on that row of the output. -/
private theorem row_red_b4 [DecidableEq T] {R Y : Type*} [TopologicalSpace R] [TopologicalSpace Y]
    {z : Bool} {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) {W : Set Y}
    (hW : IsOpen W) {U : Set (Matrix T d ℝ)} (hU : IsOpen U) {F : Matrix T d ℝ → Matrix T d ℝ}
    {out dotp : Matrix T d ℝ × Y → Matrix T d ℝ}
    (H : ∀ h ∈ B, ∀ y ∈ W, out (chi0 z h, y) ∈ U →
      Rad0 z (out (chi0 z h, y)) (dotp (chi0 z h, y) - F (out (chi0 z h, y))))
    {h₁ : Matrix T d ℝ} (hh₁ : h₁ ∈ B) {y₁ : Y} (hy₁ : y₁ ∈ W) (hU₁ : out (chi0 z h₁, y₁) ∈ U)
    (t₀ : T) (up : R → Y) (hup : Continuous up) (r₁ : R) (hr₁ : up r₁ = y₁)
    (o dr : (d → ℝ) → R → d → ℝ)
    (ho : ∀ x r, out (chi0 z (up_b4 h₁ t₀ x), up r)
      = up_b4 (out (chi0 z h₁, y₁)) t₀ (o (nu_b4 z x) r))
    (hoc : Continuous fun q : (d → ℝ) × R => o q.1 q.2)
    (hdr : ∀ x r, dotp (chi0 z (up_b4 h₁ t₀ x), up r) t₀ = dr (nu_b4 z x) r) :
    ∃ (A : Set (d → ℝ)) (Q : Set R) (F₀ : (d → ℝ) → d → ℝ), IsOpen A ∧ h₁ t₀ ∈ A ∧
      (∀ x ∈ A, x ≠ 0) ∧ IsOpen Q ∧ r₁ ∈ Q ∧ ∀ x ∈ A, ∀ r ∈ Q,
        Par_b4 z (dr (nu_b4 z x) r - F₀ (o (nu_b4 z x) r)) (o (nu_b4 z x) r) := by
  have hx₁ : h₁ t₀ ≠ 0 := hB0 h₁ hh₁ t₀
  -- the three conditions hold near row `t₀` of `h₁` and `r₁`
  have e1 : ∀ᶠ q : (d → ℝ) × R in 𝓝 (h₁ t₀, r₁), up_b4 h₁ t₀ q.1 ∈ B := by
    have hc : Continuous fun q : (d → ℝ) × R => up_b4 h₁ t₀ q.1 :=
      (continuous_up_b4 h₁ t₀).comp continuous_fst
    refine hc.continuousAt.eventually_mem (hB.mem_nhds ?_)
    show up_b4 h₁ t₀ (h₁ t₀) ∈ B
    rwa [up_eq_self_b4]
  have e2 : ∀ᶠ q : (d → ℝ) × R in 𝓝 (h₁ t₀, r₁), up q.2 ∈ W :=
    (hup.comp continuous_snd).continuousAt.eventually_mem (hW.mem_nhds (by
      show up r₁ ∈ W; rwa [hr₁]))
  have e3 : ∀ᶠ q : (d → ℝ) × R in 𝓝 (h₁ t₀, r₁),
      up_b4 (out (chi0 z h₁, y₁)) t₀ (o (nu_b4 z q.1) q.2) ∈ U := by
    have hn0 : ContinuousAt (nu_b4 z) (h₁ t₀) := (analyticAt_nu_b4 z hx₁).continuousAt
    have hn1 : Tendsto (fun q : (d → ℝ) × R => nu_b4 z q.1) (𝓝 (h₁ t₀, r₁))
        (𝓝 (nu_b4 z (h₁ t₀))) :=
      Tendsto.comp hn0 (continuous_fst.tendsto (h₁ t₀, r₁))
    have hn : Tendsto (fun q : (d → ℝ) × R => (nu_b4 z q.1, q.2)) (𝓝 (h₁ t₀, r₁))
        (𝓝 (nu_b4 z (h₁ t₀), r₁)) :=
      hn1.prodMk_nhds (continuous_snd.tendsto (h₁ t₀, r₁))
    have hc1 : Tendsto (fun q : (d → ℝ) × R => o (nu_b4 z q.1) q.2) (𝓝 (h₁ t₀, r₁))
        (𝓝 (o (nu_b4 z (h₁ t₀)) r₁)) :=
      Tendsto.comp (hoc.tendsto (nu_b4 z (h₁ t₀), r₁)) hn
    have hc2 : Tendsto (fun q : (d → ℝ) × R =>
        up_b4 (out (chi0 z h₁, y₁)) t₀ (o (nu_b4 z q.1) q.2)) (𝓝 (h₁ t₀, r₁))
        (𝓝 (up_b4 (out (chi0 z h₁, y₁)) t₀ (o (nu_b4 z (h₁ t₀)) r₁))) :=
      Tendsto.comp ((continuous_up_b4 (out (chi0 z h₁, y₁)) t₀).tendsto _) hc1
    refine hc2.eventually_mem (hU.mem_nhds ?_)
    have e := ho (h₁ t₀) r₁
    rw [up_eq_self_b4, hr₁] at e
    show up_b4 (out (chi0 z h₁, y₁)) t₀ (o (nu_b4 z (h₁ t₀)) r₁) ∈ U
    rw [← e]; exact hU₁
  obtain ⟨A, Q, hA, hA₁, hQ, hQ₁, hAQ⟩ := mem_nhds_prod_iff'.1 ((e1.and e2).and e3)
  refine ⟨A, Q, fun w => F (up_b4 (out (chi0 z h₁, y₁)) t₀ w) t₀, hA, hA₁, fun x hx => ?_,
    hQ, hQ₁, fun x hx r hr => ?_⟩
  · have h := hB0 _ (hAQ (Set.mk_mem_prod hx hQ₁)).1.1 t₀
    rwa [up_self_b4] at h
  · obtain ⟨⟨a1, a2⟩, a3⟩ := hAQ (Set.mk_mem_prod hx hr)
    have a4 : out (chi0 z (up_b4 h₁ t₀ x), up r) ∈ U := by rw [ho]; exact a3
    have h := H _ a1 _ a2 a4 t₀
    have b1 : out (chi0 z (up_b4 h₁ t₀ x), up r) t₀ = o (nu_b4 z x) r := by
      rw [ho]; exact up_self_b4 _ _ _
    have b2 : (dotp (chi0 z (up_b4 h₁ t₀ x), up r)
          - F (out (chi0 z (up_b4 h₁ t₀ x), up r))) t₀
        = dr (nu_b4 z x) r
          - F (up_b4 (out (chi0 z h₁, y₁)) t₀ (o (nu_b4 z x) r)) t₀ := by
      rw [← hdr, ← ho]; rfl
    rw [b1, b2] at h
    exact par_of_rad_b4 h

omit [Fintype T] [DecidableEq d] in
/-- Helper: the rows of `chi0 z` of a matrix with one row changed. -/
private theorem chi0_update_b4 [DecidableEq T] (z : Bool) (h : Matrix T d ℝ) (t₀ : T) (x : d → ℝ) :
    chi0 z (up_b4 h t₀ x) = up_b4 (chi0 z h) t₀ (nu_b4 z x) := by
  funext t
  rw [chi0_row_b4]
  by_cases ht : t = t₀
  · subst ht; rw [up_self_b4, up_self_b4]
  · rw [up_ne_b4 _ ht, up_ne_b4 _ ht, chi0_row_b4]

omit [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq hid] in
private theorem update_mul_b4 [DecidableEq T] (y : Matrix T hid ℝ) (a : Matrix hid d ℝ) (t₀ : T)
    (r : hid → ℝ) : up_b4 y t₀ r * a
      = up_b4 (y * a) t₀ (r ᵥ* a) := by
  funext t
  rw [Matrix.mul_apply_eq_vecMul]
  by_cases ht : t = t₀
  · subst ht; rw [up_self_b4, up_self_b4]
  · rw [up_ne_b4 _ ht, up_ne_b4 _ ht, Matrix.mul_apply_eq_vecMul]

omit [DecidableEq hid] in
/-- Helper: a left inverse of the write. -/
private theorem exists_left_inv_b4 {a : Matrix hid d ℝ} (har : a.rank = Fintype.card d) :
    ∃ a' : Matrix d hid ℝ, a' * a = 1 :=
  Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 har)

omit [Fintype T] [DecidableEq hid] in
/-- Helper: `y ↦ y a` is open: in every open set of `y` there is one with `y a ∈ U`, if one of
the `y a` is in the closure of `U`. -/
private theorem exists_mul_mem_b4 {a : Matrix hid d ℝ} {a' : Matrix d hid ℝ} (haa : a' * a = 1)
    {W : Set (Matrix T hid ℝ)} (hW : IsOpen W) {y₀ : Matrix T hid ℝ} (hy₀ : y₀ ∈ W)
    {U : Set (Matrix T d ℝ)} (hU : y₀ * a ∈ closure U) : ∃ y ∈ W, y * a ∈ U := by
  have hc : Continuous fun w : Matrix T d ℝ => y₀ + (w - y₀ * a) * a' := by fun_prop
  obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 hU _ (hW.preimage hc) (by
    show y₀ + (y₀ * a - y₀ * a) * a' ∈ W
    rwa [sub_self, Matrix.zero_mul, add_zero])
  refine ⟨_, hw, ?_⟩
  show (y₀ + (w - y₀ * a) * a') * a ∈ U
  rw [Matrix.add_mul, Matrix.mul_assoc, haa, Matrix.mul_one, add_sub_cancel]
  exact hwU

/-- Helper: the number `G_j(n) = λ ñ c_j + n ρ_j` of the note. -/
private noncomputable def gg_b4 (z : Bool) (lam : ℝ) (Z : Matrix d d ℝ) (c ρ : d → ℝ)
    (n : d → ℝ) : ℝ := lam * (tau_b4 z Z n ⬝ᵥ c) + n ⬝ᵥ ρ

omit [DecidableEq d] in
private theorem gg_neg_b4 (z : Bool) (lam : ℝ) (Z : Matrix d d ℝ) (c ρ n : d → ℝ) :
    gg_b4 z lam Z c ρ (-n) = -gg_b4 z lam Z c ρ n := by
  simp only [gg_b4, tau_neg_b4, neg_dotProduct]; ring

omit [DecidableEq d] in
private theorem analyticAt_gg_b4 (z : Bool) (lam : ℝ) (Z : Matrix d d ℝ) (c ρ x : d → ℝ) :
    AnalyticAt ℝ (gg_b4 z lam Z c ρ) x :=
  (analyticAt_const.fun_mul (analyticAt_dot_b4 (analyticAt_tau_b4 z Z x) analyticAt_const)).fun_add
    (analyticAt_dot_b4 analyticAt_id analyticAt_const)

omit [Fintype hid] [DecidableEq hid] in
/-- Helper: if all `G_j` vanish on the sphere, `Z` is a symmetry and `ρ = -λ (Z - c I) c`. -/
private theorem sym_of_gg_b4 [Nonempty hid] {z : Bool} {lam : ℝ} (hlam : lam ≠ 0)
    {Z : Matrix d d ℝ} {c ρ : Matrix d hid ℝ} (hc : ∀ j, (fun i => c i j) ≠ 0)
    (h : ∀ j n, Sph_b4 z n → gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) n = 0) :
    Z ∈ symLie_b4 z ∧ ρ = -(lam • (yy_b4 z Z * c)) := by
  refine ⟨(l3_b4 z (hc (Classical.arbitrary hid)) hlam (h _)).1, ?_⟩
  ext i j
  exact congrFun (l3_b4 z (hc j) hlam (h j)).2 i

omit [Fintype T] [Fintype hid] [DecidableEq hid] in
/-- Helper: for a symmetry `Z` and `ρ = -λ (Z - c I) c`, `λ ñ c + n ρ = 0` on the sphere. -/
private theorem gg_of_sym_b4 {z : Bool} {lam : ℝ} {Z : Matrix d d ℝ} (hZ : Z ∈ symLie_b4 z)
    {c ρ : Matrix d hid ℝ} (hρ : ρ = -(lam • (yy_b4 z Z * c))) {n : Matrix T d ℝ}
    (hn : ∀ t, Sph_b4 z (n t)) : lam • (tangent0 z Z n * c) + n * ρ = 0 := by
  have h1 : tangent0 z Z n = n * yy_b4 z Z := by
    funext t
    rw [tangent0_row_b4, tau_of_mem_b4 hZ (hn t)]; rfl
  rw [h1, hρ, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc, add_neg_cancel]

/-- The derivative of the output `y a` of a `tanh` block with the outputs `y` of its hidden units,
the read `λ c` and the write `a`, along `(u, ρ, ω)`. -/
noncomputable def dotTanh (c : Matrix d hid ℝ) (a : Matrix hid d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × Matrix T hid ℝ)
    (q : Matrix T d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) : Matrix T d ℝ :=
  (Matrix.of fun t j => (1 - p.2 t j ^ 2) * (q.1 * (lam • c) + p.1 * q.2.1) t j) * a + p.2 * q.2.2

/-- Helper: the count for one row of the output of a `tanh` block. -/
private theorem tanh_row_b4 (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty hid]
    {c ρ : Matrix d hid ℝ} {a ω : Matrix hid d ℝ} {a' : Matrix d hid ℝ} (haa : a' * a = 1)
    (hc : ∀ j, (fun i => c i j) ≠ 0) (hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) {Z : Matrix d d ℝ} {A : Set (d → ℝ)} {Q : Set (hid → ℝ)}
    {F₀ : (d → ℝ) → d → ℝ} (hA : IsOpen A) (hAn : A.Nonempty) (hA0 : ∀ x ∈ A, x ≠ 0)
    (hQ : IsOpen Q) (hQn : Q.Nonempty)
    (H : ∀ x ∈ A, ∀ r ∈ Q, Par_b4 z ((fun j => (1 - r j ^ 2)
      * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x)) ᵥ* a + r ᵥ* ω
        - F₀ (r ᵥ* a)) (r ᵥ* a)) :
    Z ∈ symLie_b4 z ∧ ρ = -(lam • (yy_b4 z Z * c)) ∧ a * (a' * ω) = ω := by
  obtain ⟨x₀, hx₀⟩ := hAn
  -- `G_j` is constant on `A`: compare two hidden states at the same `y`, and use (L1)
  have h1 : ∀ x ∈ A, ∀ j, gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x)
      = gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀) := by
    intro x hx j
    have e := l1_tanh_b4 hind hQ hQn (fun j =>
      gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x)
        - gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀)) fun r hr i k => by
      have e1 := ((H x hx r hr).sub (H x₀ hx₀ r hr)).1 i k
      rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← Matrix.sub_vecMul] at e1
      have e2 : (fun j => (1 - r j ^ 2)
            * (gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x)
              - gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀)))
          = (fun j => (1 - r j ^ 2)
              * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x))
            - fun j => (1 - r j ^ 2)
              * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀) := by
        funext j; simp only [Pi.sub_apply]; ring
      rw [e2]; exact e1
    exact sub_eq_zero.1 (congrFun e j)
  -- so it is constant on the sphere; it is odd, so it vanishes
  have h2 : ∀ j n, Sph_b4 z n → gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) n = 0 := by
    intro j n hn
    have e : ∀ m, Sph_b4 z m → gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) m
        - gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀) = 0 := fun m hm =>
      ext_sph_b4 z hd (g := fun m => gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) m
        - gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀))
        (fun x => (analyticAt_gg_b4 z lam Z _ _ x).fun_sub analyticAt_const) hA ⟨x₀, hx₀⟩ hA0
        (fun x hx => sub_eq_zero.2 (h1 x hx j)) hm
    have e1 := e n hn
    have e2 := e (-n) hn.neg
    rw [gg_neg_b4] at e2
    linarith
  obtain ⟨h3, h4⟩ := sym_of_gg_b4 hlam hc h2
  refine ⟨h3, h4, l2_b4 hd haa hQ hQn (F₀ := F₀) fun r hr i k => ?_⟩
  have e := (H x₀ hx₀ r hr).1 i k
  have e1 : (fun j => (1 - r j ^ 2)
      * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀)) = 0 := by
    funext j; rw [h2 j _ (nu_sph_b4 z (hA0 _ hx₀)), mul_zero]; rfl
  rw [e1, Matrix.zero_vecMul, zero_add] at e
  exact e

/-- **The count for a `tanh` block:** `FreeCount` holds with `N = g`. -/
theorem freeCount_tanh (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty T] (c : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (hc : ∀ j, (fun i => c i j) ≠ 0) (ha : ∀ j, a j ≠ 0)
    (har : a.rank = Fintype.card d) (lam : ℝ) (hlam : 0 < lam)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (W : Set (Matrix T hid ℝ)) (hW : IsOpen W) (hWn : W.Nonempty)
    (O : Set (Matrix T d ℝ)) (hO : ∀ y ∈ W, y * a ∈ O) :
    FreeCount z B W (fun p => p.2 * a) (dotTanh c a lam) O (symDim z d) := by
  classical
  obtain ⟨a', haa⟩ := exists_left_inv_b4 har
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hhn : Nonempty hid := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have h1 := Matrix.rank_le_card_height a
    have h2 : Fintype.card hid = 0 := Fintype.card_eq_zero
    omega
  have hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0 := fun j => exists_ind_b4 (har ▸ hd) (ha j)
  -- `Z' = a⁺ ω`; the directions with `Z' = 0` are determined by `Z`
  let Zp : (Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun p => a' * p.2.2
      map_add' := fun p q => Matrix.mul_add _ _ _
      map_smul' := fun s p => Matrix.mul_smul _ _ _ }
  let f : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ :=
    { toFun := fun Z => (Z, -(lam • (yy_b4 z Z * c)), 0)
      map_add' := fun Z Z' => by
        rw [map_add, Matrix.add_mul, smul_add, neg_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
      map_smul' := fun s Z => by
        rw [map_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply, Prod.smul_mk, Prod.smul_mk,
          smul_neg, smul_zero] }
  refine ⟨Zp, (symLie_b4 z).map f,
    (Submodule.finrank_map_le f _).trans (finrank_symLie_b4 z), fun p U F hU hOU _ H => ?_⟩
  obtain ⟨Z, ρ, ω⟩ := p
  -- a point where the output lies in `U`
  obtain ⟨h₁, hh₁⟩ := hBn
  obtain ⟨y₀, hy₀⟩ := hWn
  obtain ⟨y₁, hy₁, hU₁⟩ := exists_mul_mem_b4 haa hW hy₀ (hOU (hO y₀ hy₀))
  let t₀ : T := Classical.arbitrary T
  obtain ⟨A, Q, F₀, hA, hA₁, hA0, hQ, hQ₁, hrow⟩ := row_red_b4 (z := z) hB hB0 hW hU
    (out := fun p => p.2 * a) (dotp := fun p => dotTanh c a lam p (tangent0 z Z p.1, ρ, ω))
    H hh₁ hy₁ hU₁ t₀ (fun r => up_b4 y₁ t₀ r)
    (continuous_up_b4 y₁ t₀) (y₁ t₀)
    (up_eq_self_b4 _ _) (fun _ r => r ᵥ* a)
    (fun n r => (fun j => (1 - r j ^ 2)
      * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) n) ᵥ* a + r ᵥ* ω)
    (fun x r => update_mul_b4 _ _ _ _) (by fun_prop) (fun x r => by
      have e1 : chi0 z (up_b4 h₁ t₀ x) t₀ = nu_b4 z x := by
        rw [chi0_update_b4, up_self_b4]
      show (fun j => (1 - up_b4 y₁ t₀ r t₀ j ^ 2)
          * (tangent0 z Z (chi0 z (up_b4 h₁ t₀ x)) t₀ ⬝ᵥ (fun i => lam * c i j)
            + chi0 z (up_b4 h₁ t₀ x) t₀ ⬝ᵥ fun i => ρ i j)) ᵥ* a
        + up_b4 y₁ t₀ r t₀ ᵥ* ω = _
      rw [tangent0_row_b4, e1, up_self_b4]
      congr 2
      funext j
      have e2 : (fun i => lam * c i j) = lam • fun i => c i j := rfl
      rw [e2, dotProduct_smul, smul_eq_mul]; rfl)
  obtain ⟨hZ, hρ, hω⟩ := tanh_row_b4 z hd haa hc hind hlam.ne' hA ⟨_, hA₁⟩ hA0 hQ ⟨_, hQ₁⟩ hrow
  refine ⟨fun h hh y _ t => ⟨0, ?_, fun _ => rfl⟩, fun hp => ?_⟩
  · -- `G = 0`, so the derivative is `y ω = y a Z'`
    have e1 := gg_of_sym_b4 hZ hρ (n := chi0 z h) fun t => by
      rw [chi0_row_b4]; exact nu_sph_b4 z (hB0 h hh t)
    have e2 : tangent0 z Z (chi0 z h) * (lam • c) + chi0 z h * ρ = 0 := by
      rw [Matrix.mul_smul]; exact e1
    have e3 : dotTanh c a lam (chi0 z h, y) (tangent0 z Z (chi0 z h), ρ, ω)
        - y * a * (a' * ω) = 0 := by
      have e4 : (Matrix.of fun t j => (1 - y t j ^ 2)
          * (tangent0 z Z (chi0 z h) * (lam • c) + chi0 z h * ρ) t j) = 0 := by
        rw [e2]; ext t j; exact mul_zero _
      show (Matrix.of fun t j => (1 - y t j ^ 2)
          * (tangent0 z Z (chi0 z h) * (lam • c) + chi0 z h * ρ) t j) * a + y * ω
          - y * a * (a' * ω) = 0
      rw [e4, Matrix.zero_mul, zero_add, Matrix.mul_assoc, hω, sub_self]
    rw [zero_smul]
    exact congrFun e3 t
  · have hp' : a' * ω = 0 := hp
    rw [hp', Matrix.mul_zero] at hω
    exact ⟨Z, hZ, by rw [hρ, ← hω]; rfl⟩

/-- The entrywise product `z ⊙ P` with `z = n c`: the outputs of the activation of a GELU block
divided by `λ`, as `gelu(λ z) = λ z Φ(λ z)`, with `P` in the place of `Φ(λ z)`; and those of the
gates of a gated block, with `P` the sigmoid of `λ z` for SwiGLU. -/
def scaledUnits (c : Matrix d hid ℝ) (n : Matrix T d ℝ) (P : Matrix T hid ℝ) : Matrix T hid ℝ :=
  Matrix.of fun t j => (n * c) t j * P t j

/-- The derivative of the output `(z ⊙ P) a` of a GELU block with the read `λ c` and the write
`a / λ`, along `(u, ρ, ω)`: `((P + λ z ⊙ f) ⊙ (u c + n ρ / λ)) a + λ (z ⊙ P) ω`, with `P` and `f` in the
place of `Φ(λ z)` and `φ(λ z)`. -/
noncomputable def dotGelu (c : Matrix d hid ℝ) (a : Matrix hid d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ))
    (q : Matrix T d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) : Matrix T d ℝ :=
  (Matrix.of fun t j => (p.2.1 t j + lam * (p.1 * c) t j * p.2.2 t j)
      * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t j)) * a
    + lam • (scaledUnits c p.1 p.2.1 * q.2.2)

omit [DecidableEq d] in
/-- Helper: in every nonempty open set there is a hidden state whose rows are orthogonal to none of
finitely many columns that are not zero. -/
private theorem exists_nz_b4 {τ ι : Type*} [Fintype τ] [Finite ι] {cs : ι → d → ℝ}
    (hcs : ∀ j, cs j ≠ 0) {B : Set (τ → d → ℝ)} (hB : IsOpen B) (hBn : B.Nonempty) :
    ∃ h ∈ B, ∀ t j, h t ⬝ᵥ cs j ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  -- one condition after the other: each holds on an open dense set
  have key : ∀ s : Finset (τ × ι), ∃ B' ⊆ B, IsOpen B' ∧ B'.Nonempty ∧
      ∀ q ∈ s, ∀ h ∈ B', h q.1 ⬝ᵥ cs q.2 ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨B, subset_rfl, hB, hBn, by simp⟩
    | insert q s _ ih =>
      obtain ⟨B', hB', hBo, hBn', h1⟩ := ih
      have ha : ∀ x : τ → d → ℝ, AnalyticAt ℝ (fun h : τ → d → ℝ => h q.1 ⬝ᵥ cs q.2) x := fun x =>
        analyticAt_dot_b4 ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : τ => d → ℝ) q.1).analyticAt x) analyticAt_const
      have hc : Continuous fun h : τ → d → ℝ => h q.1 ⬝ᵥ cs q.2 :=
        continuous_iff_continuousAt.2 fun x => (ha x).continuousAt
      refine ⟨B' ∩ {h | h q.1 ⬝ᵥ cs q.2 ≠ 0}, Set.inter_subset_left.trans hB',
        hBo.inter (isOpen_ne.preimage hc), ?_, fun q' hq' h hh => ?_⟩
      · by_contra hcon
        rw [Set.not_nonempty_iff_eq_empty] at hcon
        have h2 := ext_univ_b4 ha hBo hBn' (fun h hh => by
          by_contra h3
          have : h ∈ B' ∩ {h | h q.1 ⬝ᵥ cs q.2 ≠ 0} := ⟨hh, h3⟩
          rw [hcon] at this
          exact this) (fun _ => cs q.2)
        exact (dot_self_pos_b4 (hcs q.2)).ne' h2
      · rcases Finset.mem_insert.1 hq' with rfl | h2
        · exact hh.2
        · exact h1 q' h2 h hh.1
  obtain ⟨B', hB', -, ⟨h, hh⟩, h1⟩ := key Finset.univ
  exact ⟨h, hB' hh, fun t j => h1 (t, j) (Finset.mem_univ _) h hh⟩

omit [DecidableEq d] in
/-- Helper: the same for a set of matrices. -/
private theorem exists_nz_mat_b4 {ι : Type*} [Finite ι] {cs : ι → d → ℝ}
    (hcs : ∀ j, cs j ≠ 0) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty) :
    ∃ h ∈ B, ∀ t j, h t ⬝ᵥ cs j ≠ 0 := exists_nz_b4 hcs hB hBn

omit [DecidableEq d] in
private theorem nu_dot_ne_b4 (z : Bool) {x c : d → ℝ} (hx : x ⬝ᵥ c ≠ 0) :
    nu_b4 z x ⬝ᵥ c ≠ 0 := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, zero_dotProduct])
  obtain ⟨s, hs, h1, -⟩ := nu_eq_b4 z hx0
  rw [h1, smul_dotProduct]
  exact smul_ne_zero hs.ne' hx

omit [DecidableEq d] in
/-- Helper: the rows that are orthogonal to none of the given columns form an open set. -/
private theorem isOpen_nz_b4 {ι : Type*} [Finite ι] (cs : ι → d → ℝ) :
    IsOpen {x : d → ℝ | ∀ j, x ⬝ᵥ cs j ≠ 0} := by
  have h : {x : d → ℝ | ∀ j, x ⬝ᵥ cs j ≠ 0} = ⋂ j, {x : d → ℝ | x ⬝ᵥ cs j ≠ 0} := by
    ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_ne.preimage
    (continuous_iff_continuousAt.2 fun x =>
      (analyticAt_dot_b4 analyticAt_id analyticAt_const).continuousAt)

/-- Helper: `f` does not occur in the output, so its coefficients in the derivative vanish. Here
`w_j P_j` are the outputs of the hidden units, at a fixed hidden state. -/
private theorem kill_f_b4 (z : Bool) (hd : 2 ≤ Fintype.card d) {a ω : Matrix hid d ℝ}
    {a' : Matrix d hid ℝ} (haa : a' * a = 1) (ha : ∀ j, a j ≠ 0) {lam : ℝ} (hlam : lam ≠ 0)
    {Q : Set ((hid → ℝ) × (hid → ℝ))} (hQ : IsOpen Q) (hQn : Q.Nonempty) {w s g m : hid → ℝ}
    (hw : ∀ j, w j ≠ 0) (hs : ∀ j, s j ≠ 0) {F₀ : (d → ℝ) → d → ℝ}
    (H : ∀ r ∈ Q, Par_b4 z ((fun j => (r.1 j + lam * s j * r.2 j) * g j + m j * r.1 j) ᵥ* a
      + lam • ((fun j => w j * r.1 j) ᵥ* ω) - F₀ ((fun j => w j * r.1 j) ᵥ* a))
        ((fun j => w j * r.1 j) ᵥ* a)) (j : hid) : g j = 0 := by
  obtain ⟨⟨P₁, f₁⟩, h₁⟩ := hQn
  obtain ⟨Q₁, Q₂, hQ₁, hP₁, hQ₂, hf₁, hQQ⟩ := mem_nhds_prod_iff'.1 (hQ.mem_nhds h₁)
  -- change only `f_j`
  have hc : Continuous fun ε : ℝ => f₁ + ε • (Pi.single j 1 : hid → ℝ) := by fun_prop
  have h0 : ∀ᶠ ε : ℝ in 𝓝 0, f₁ + ε • (Pi.single j 1 : hid → ℝ) ∈ Q₂ :=
    hc.continuousAt.eventually_mem (hQ₂.mem_nhds (by simpa using hf₁))
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, f₁ + ε • (Pi.single j 1 : hid → ℝ) ∈ Q₂ ∧ ε ≠ 0 :=
    ((h0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have hcu : Continuous fun u : hid → ℝ => fun l => u l / w l :=
    continuous_pi fun l => (continuous_apply l).div_const _
  have e := np_b4 hd haa (hQ₁.preimage hcu)
    ⟨fun l => w l * P₁ l, by
      show (fun l => w l * P₁ l / w l) ∈ Q₁
      have : (fun l => w l * P₁ l / w l) = P₁ := funext fun l => mul_div_cancel_left₀ _ (hw l)
      rwa [this]⟩ (v := (lam * s j * ε * g j) • a j) fun u hu i k => by
    have hu' : (fun l => w l * (u l / w l)) = u := funext fun l => mul_div_cancel₀ _ (hw l)
    have e1 := H (_, _) (hQQ (Set.mk_mem_prod hu hε))
    have e2 := H (_, _) (hQQ (Set.mk_mem_prod hu hf₁))
    dsimp only at e1 e2
    rw [hu'] at e1 e2
    have e3 := (e1.sub e2).1 i k
    rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← Matrix.sub_vecMul] at e3
    have e4 : (fun l => (u l / w l + lam * s l * (f₁ + ε • (Pi.single j 1 : hid → ℝ)) l) * g l
          + m l * (u l / w l)) - (fun l => (u l / w l + lam * s l * f₁ l) * g l + m l * (u l / w l))
        = Pi.single j (lam * s j * ε * g j) := by
      funext l
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hl : l = j
      · subst hl; simp only [ite_true]; ring
      · simp only [hl, ite_false]; ring
    rw [e4, Matrix.single_vecMul] at e3
    exact e3
  have e5 := (smul_eq_zero.1 e).resolve_right (ha j)
  exact (mul_eq_zero.1 e5).resolve_left (mul_ne_zero (mul_ne_zero hlam (hs j)) hε0)

/-- Helper: the count for one row of the output of a GELU block. -/
private theorem gelu_row_b4 (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty hid]
    {c ρ : Matrix d hid ℝ} {a ω : Matrix hid d ℝ} {a' : Matrix d hid ℝ} (haa : a' * a = 1)
    (hc : ∀ j, (fun i => c i j) ≠ 0) (ha : ∀ j, a j ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) {Z : Matrix d d ℝ} {A : Set (d → ℝ)} {Q : Set ((hid → ℝ) × (hid → ℝ))}
    {F₀ : (d → ℝ) → d → ℝ} (hA : IsOpen A) (hAn : A.Nonempty) (hA0 : ∀ x ∈ A, x ≠ 0)
    (hAc : ∀ x ∈ A, ∀ j, nu_b4 z x ⬝ᵥ (fun i => c i j) ≠ 0)
    (hQ : IsOpen Q) (hQn : Q.Nonempty)
    (H : ∀ x ∈ A, ∀ r ∈ Q, Par_b4 z ((fun j =>
      (r.1 j + lam * (nu_b4 z x ⬝ᵥ fun i => c i j) * r.2 j)
        * (lam⁻¹ * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x))) ᵥ* a
      + lam • ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j) ᵥ* ω)
        - F₀ ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j) ᵥ* a))
        ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j) ᵥ* a)) :
    Z ∈ symLie_b4 z ∧ ρ = -(lam • (yy_b4 z Z * c)) ∧ a * (a' * (lam • ω)) = lam • ω := by
  -- `G_j = 0` on `A`, hence on the sphere
  have h1 : ∀ x ∈ A, ∀ j, gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x) = 0 := by
    intro x hx j
    have e := kill_f_b4 z hd haa ha hlam hQ hQn (m := 0) (hAc x hx) (hAc x hx) (fun r hr => by
      have e1 := H x hx r hr
      simpa only [Pi.zero_apply, zero_mul, add_zero] using e1) j
    exact (mul_eq_zero.1 e).resolve_left (inv_ne_zero hlam)
  have h2 : ∀ j n, Sph_b4 z n → gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) n = 0 :=
    fun j n hn => ext_sph_b4 z hd (fun x => analyticAt_gg_b4 z lam Z _ _ x) hA hAn hA0
      (fun x hx => h1 x hx j) hn
  obtain ⟨h3, h4⟩ := sym_of_gg_b4 hlam hc h2
  refine ⟨h3, h4, ?_⟩
  -- (L2), with the outputs `u = z ⊙ P` of the hidden units at a fixed hidden state
  obtain ⟨x₀, hx₀⟩ := hAn
  obtain ⟨⟨P₁, f₁⟩, hr₁⟩ := hQn
  have hcu : Continuous fun u : hid → ℝ =>
      ((fun l => u l / (nu_b4 z x₀ ⬝ᵥ fun i => c i l), f₁) : (hid → ℝ) × (hid → ℝ)) :=
    (continuous_pi fun l => (continuous_apply l).div_const _).prodMk continuous_const
  refine l2_b4 hd haa (hQ.preimage hcu) ⟨fun l => (nu_b4 z x₀ ⬝ᵥ fun i => c i l) * P₁ l, ?_⟩
    (F₀ := F₀) fun u hu i k => ?_
  · show ((fun l => (nu_b4 z x₀ ⬝ᵥ fun i => c i l) * P₁ l / (nu_b4 z x₀ ⬝ᵥ fun i => c i l), f₁) :
      (hid → ℝ) × (hid → ℝ)) ∈ Q
    have : (fun l => (nu_b4 z x₀ ⬝ᵥ fun i => c i l) * P₁ l / (nu_b4 z x₀ ⬝ᵥ fun i => c i l)) = P₁ :=
      funext fun l => mul_div_cancel_left₀ _ (hAc x₀ hx₀ l)
    rwa [this]
  · have e := (H x₀ hx₀ _ hu).1 i k
    have hu' : (fun l => (nu_b4 z x₀ ⬝ᵥ fun i => c i l) * (u l / (nu_b4 z x₀ ⬝ᵥ fun i => c i l)))
        = u := funext fun l => mul_div_cancel₀ _ (hAc x₀ hx₀ l)
    dsimp only at e
    have e1 : (fun j => (u j / (nu_b4 z x₀ ⬝ᵥ fun i => c i j)
          + lam * (nu_b4 z x₀ ⬝ᵥ fun i => c i j) * f₁ j)
        * (lam⁻¹ * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) (nu_b4 z x₀))) = 0 := by
      funext j; rw [h1 x₀ hx₀ j, mul_zero, mul_zero]; rfl
    rw [hu', e1, Matrix.zero_vecMul, zero_add] at e
    rw [Matrix.vecMul_smul]
    exact e

omit [Fintype T] [DecidableEq d] [DecidableEq hid] in
private theorem card_hid_b4 {a : Matrix hid d ℝ} (hd : 2 ≤ Fintype.card d)
    (har : a.rank = Fintype.card d) : Nonempty hid := by
  by_contra hcon
  rw [not_nonempty_iff] at hcon
  have h1 := Matrix.rank_le_card_height a
  have h2 : Fintype.card hid = 0 := Fintype.card_eq_zero
  omega

omit [DecidableEq d] in
/-- Helper: `λ⁻¹ G_j` in the form of `dotGelu` and `dotGated`. -/
private theorem gg_inv_b4 (z : Bool) {lam : ℝ} (hlam : lam ≠ 0) (Z : Matrix d d ℝ)
    (c ρ n : d → ℝ) :
    tau_b4 z Z n ⬝ᵥ c + lam⁻¹ * (n ⬝ᵥ ρ) = lam⁻¹ * gg_b4 z lam Z c ρ n := by
  rw [gg_b4, mul_add, inv_mul_cancel_left₀ hlam]

/-- **The count for a GELU block:** `FreeCount` holds with `N = g`. -/
theorem freeCount_gelu (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty T] (c : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (hc : ∀ j, (fun i => c i j) ≠ 0) (ha : ∀ j, a j ≠ 0)
    (har : a.rank = Fintype.card d) (lam : ℝ) (hlam : 0 < lam)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (W : Set (Matrix T hid ℝ × Matrix T hid ℝ)) (hW : IsOpen W)
    (hWn : W.Nonempty) (O : Set (Matrix T d ℝ))
    (hO : ∀ h ∈ B, ∀ y ∈ W, scaledUnits c (chi0 z h) y.1 * a ∈ O) :
    FreeCount z B W (fun p => scaledUnits c p.1 p.2.1 * a) (dotGelu c a lam) O (symDim z d) := by
  classical
  obtain ⟨a', haa⟩ := exists_left_inv_b4 har
  have hhn : Nonempty hid := card_hid_b4 hd har
  -- `Z' = λ a⁺ ω`; the directions with `Z' = 0` are determined by `Z`
  let Zp : (Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun p => a' * (lam • p.2.2)
      map_add' := fun p q => by
        rw [Prod.snd_add, Prod.snd_add, smul_add, Matrix.mul_add]
      map_smul' := fun s p => by
        rw [Prod.smul_snd, Prod.smul_snd, smul_comm, Matrix.mul_smul]; rfl }
  let f : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ :=
    { toFun := fun Z => (Z, -(lam • (yy_b4 z Z * c)), 0)
      map_add' := fun Z Z' => by
        rw [map_add, Matrix.add_mul, smul_add, neg_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
      map_smul' := fun s Z => by
        rw [map_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply, Prod.smul_mk, Prod.smul_mk,
          smul_neg, smul_zero] }
  refine ⟨Zp, (symLie_b4 z).map f,
    (Submodule.finrank_map_le f _).trans (finrank_symLie_b4 z), fun p U F hU hOU _ H => ?_⟩
  obtain ⟨Z, ρ, ω⟩ := p
  -- a point where the output lies in `U` and no `z_j` vanishes
  obtain ⟨h₁, hh₁, hz₁⟩ :=
    exists_nz_mat_b4 (cs := fun j i => c i j) hc hB hBn
  have hz : ∀ t j, (chi0 z h₁ * c) t j ≠ 0 := fun t j => by
    show chi0 z h₁ t ⬝ᵥ (fun i => c i j) ≠ 0
    rw [chi0_row_b4]; exact nu_dot_ne_b4 z (hz₁ t j)
  obtain ⟨⟨P₀, f₀⟩, hy₀⟩ := hWn
  have hcu : Continuous fun u : Matrix T hid ℝ =>
      ((Matrix.of fun t j => u t j / (chi0 z h₁ * c) t j, f₀) : Matrix T hid ℝ × Matrix T hid ℝ) :=
    (continuous_matrix fun t j => (continuous_id.matrix_elem t j).div_const _).prodMk
      continuous_const
  have hdiv : ∀ P : Matrix T hid ℝ,
      (Matrix.of fun t j => scaledUnits c (chi0 z h₁) P t j / (chi0 z h₁ * c) t j) = P := by
    intro P
    ext t j; exact mul_div_cancel_left₀ _ (hz t j)
  have hmul : ∀ u : Matrix T hid ℝ,
      scaledUnits c (chi0 z h₁) (Matrix.of fun t j => u t j / (chi0 z h₁ * c) t j) = u := by
    intro u
    ext t j; exact mul_div_cancel₀ _ (hz t j)
  obtain ⟨u₁, hu₁, hU₁⟩ := exists_mul_mem_b4 haa (hW.preimage hcu)
    (y₀ := scaledUnits c (chi0 z h₁) P₀) (by
      show ((Matrix.of fun t j => scaledUnits c (chi0 z h₁) P₀ t j / (chi0 z h₁ * c) t j, f₀) :
        Matrix T hid ℝ × Matrix T hid ℝ) ∈ W
      rwa [hdiv]) (hOU (hO h₁ hh₁ _ hy₀))
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : Matrix T hid ℝ,
    P₁ = Matrix.of fun t j => u₁ t j / (chi0 z h₁ * c) t j := ⟨_, rfl⟩
  have hy₁ : (P₁, f₀) ∈ W := by rw [hP₁]; exact hu₁
  have hU₁' : scaledUnits c (chi0 z h₁) P₁ * a ∈ U := by rw [hP₁, hmul]; exact hU₁
  let t₀ : T := Classical.arbitrary T
  obtain ⟨A, Q, F₀, hA, hA₁, hA0, hQ, hQ₁, hrow⟩ := row_red_b4 (z := z) hB hB0 hW hU
    (out := fun p => scaledUnits c p.1 p.2.1 * a)
    (dotp := fun p => dotGelu c a lam p (tangent0 z Z p.1, ρ, ω))
    H hh₁ hy₁ hU₁' t₀
    (fun r : (hid → ℝ) × (hid → ℝ) => (up_b4 P₁ t₀ r.1, up_b4 f₀ t₀ r.2))
    (((continuous_up_b4 P₁ t₀).comp continuous_fst).prodMk
      ((continuous_up_b4 f₀ t₀).comp continuous_snd)) (P₁ t₀, f₀ t₀)
    (by rw [up_eq_self_b4, up_eq_self_b4])
    (fun n r => (fun j => (n ⬝ᵥ fun i => c i j) * r.1 j) ᵥ* a)
    (fun n r => (fun j => (r.1 j + lam * (n ⬝ᵥ fun i => c i j) * r.2 j)
        * (lam⁻¹ * gg_b4 z lam Z (fun i => c i j) (fun i => ρ i j) n)) ᵥ* a
      + lam • ((fun j => (n ⬝ᵥ fun i => c i j) * r.1 j) ᵥ* ω))
    (fun x r => by
      show scaledUnits c (chi0 z (up_b4 h₁ t₀ x)) (up_b4 P₁ t₀ r.1) * a = _
      rw [← update_mul_b4]
      congr 1
      funext t
      by_cases ht : t = t₀
      · subst ht
        rw [up_self_b4]
        funext j
        show (chi0 z (up_b4 h₁ t₀ x) t₀ ⬝ᵥ fun i => c i j) * up_b4 P₁ t₀ r.1 t₀ j = _
        rw [chi0_update_b4, up_self_b4, up_self_b4]
      · rw [up_ne_b4 _ ht]
        funext j
        show (chi0 z (up_b4 h₁ t₀ x) t ⬝ᵥ fun i => c i j) * up_b4 P₁ t₀ r.1 t j = _
        rw [chi0_update_b4, up_ne_b4 _ ht, up_ne_b4 _ ht]; rfl)
    (by unfold dotProduct; fun_prop) (fun x r => by
      have e1 : chi0 z (up_b4 h₁ t₀ x) t₀ = nu_b4 z x := by
        rw [chi0_update_b4, up_self_b4]
      show (fun j => (up_b4 P₁ t₀ r.1 t₀ j
            + lam * (chi0 z (up_b4 h₁ t₀ x) t₀ ⬝ᵥ fun i => c i j) * up_b4 f₀ t₀ r.2 t₀ j)
          * ((tangent0 z Z (chi0 z (up_b4 h₁ t₀ x)) t₀ ⬝ᵥ fun i => c i j)
            + lam⁻¹ * (chi0 z (up_b4 h₁ t₀ x) t₀ ⬝ᵥ fun i => ρ i j))) ᵥ* a
        + lam • ((fun j => (chi0 z (up_b4 h₁ t₀ x) t₀ ⬝ᵥ fun i => c i j)
            * up_b4 P₁ t₀ r.1 t₀ j) ᵥ* ω) = _
      simp only [tangent0_row_b4, e1, up_self_b4, gg_inv_b4 z hlam.ne'])
  -- keep only rows with `z_j ≠ 0`
  obtain ⟨hZ, hρ, hω⟩ := gelu_row_b4 z hd haa hc ha hlam.ne'
    (hA.inter (isOpen_nz_b4 fun j i => c i j)) ⟨_, hA₁, hz₁ t₀⟩ (fun x hx => hA0 x hx.1)
    (fun x hx j => nu_dot_ne_b4 z (hx.2 j)) hQ ⟨_, hQ₁⟩ (fun x hx => hrow x hx.1)
  refine ⟨fun h hh y _ t => ⟨0, ?_, fun _ => rfl⟩, fun hp => ?_⟩
  · -- `G = 0`, so the derivative is `λ (z ⊙ P) ω = (z ⊙ P) a Z'`
    have e1 := gg_of_sym_b4 hZ hρ (n := chi0 z h) fun t => by
      rw [chi0_row_b4]; exact nu_sph_b4 z (hB0 h hh t)
    have e2 : ∀ t j, (tangent0 z Z (chi0 z h) * c) t j + lam⁻¹ * (chi0 z h * ρ) t j = 0 := by
      intro t j
      have e := congrFun (congrFun e1 t) j
      have e' : lam * (tangent0 z Z (chi0 z h) * c) t j + (chi0 z h * ρ) t j = 0 := e
      have : (chi0 z h * ρ) t j = -(lam * (tangent0 z Z (chi0 z h) * c) t j) := by linarith
      rw [this]; field_simp; ring
    have e3 : dotGelu c a lam (chi0 z h, y) (tangent0 z Z (chi0 z h), ρ, ω)
        - scaledUnits c (chi0 z h) y.1 * a * (a' * (lam • ω)) = 0 := by
      have e4 : (Matrix.of fun t j => (y.1 t j + lam * (chi0 z h * c) t j * y.2 t j)
          * ((tangent0 z Z (chi0 z h) * c) t j + lam⁻¹ * (chi0 z h * ρ) t j)) = 0 := by
        ext t j; exact mul_eq_zero_of_right _ (e2 t j)
      show (Matrix.of fun t j => (y.1 t j + lam * (chi0 z h * c) t j * y.2 t j)
          * ((tangent0 z Z (chi0 z h) * c) t j + lam⁻¹ * (chi0 z h * ρ) t j)) * a
          + lam • (scaledUnits c (chi0 z h) y.1 * ω)
          - scaledUnits c (chi0 z h) y.1 * a * (a' * (lam • ω)) = 0
      rw [e4, Matrix.zero_mul, zero_add, Matrix.mul_assoc, hω, Matrix.mul_smul, sub_self]
    rw [zero_smul]
    exact congrFun e3 t
  · have hp' : a' * (lam • ω) = 0 := hp
    rw [hp', Matrix.mul_zero] at hω
    have hω0 : ω = 0 := (smul_eq_zero.1 hω.symm).resolve_left hlam.ne'
    exact ⟨Z, hZ, by rw [hρ, hω0]; rfl⟩

/-- The output `(z ⊙ P ⊙ x) a` of a gated block with the gate columns `λ c`, the value columns `e`
and the write `a / λ`, with `z = n c`, `x = n e`, and `P` in the place of `Φ(λ z)` (GeGLU) or of the
sigmoid of `λ z` (SwiGLU). -/
def outGated (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ) (n : Matrix T d ℝ) (P : Matrix T hid ℝ) :
    Matrix T d ℝ :=
  (Matrix.of fun t j => scaledUnits c n P t j * (n * e) t j) * a

/-- The derivative of the output of a gated block along `(u, ρ, ω)`, where `s` stands for the
derivative of the gate at `λ z`:
`((s ⊙ (u c + n ρ_g / λ) ⊙ x) + (z ⊙ P ⊙ (u e + n ρ_v))) a + λ (z ⊙ P ⊙ x) ω`. The columns of `ρ`
are those of the gates (`Sum.inl`), then those of the values (`Sum.inr`). -/
noncomputable def dotGated (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ) (lam : ℝ) (n : Matrix T d ℝ)
    (P s : Matrix T hid ℝ) (q : Matrix T d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) :
    Matrix T d ℝ :=
  (Matrix.of fun t j =>
      s t j * ((q.1 * c) t j + lam⁻¹ * (n * q.2.1) t (Sum.inl j)) * (n * e) t j
        + scaledUnits c n P t j * ((q.1 * e) t j + (n * q.2.1) t (Sum.inr j))) * a
    + lam • ((Matrix.of fun t j => scaledUnits c n P t j * (n * e) t j) * q.2.2)

/-- Helper: the numbers `ν_j` of the note, linear in the direction `(Z, ρ, ω)`: the component of
`(Z - c I) e_j + ρ_j` along the value column `e_j`. -/
private noncomputable def nuv_b4 (z : Bool) (e : Matrix d hid ℝ) :
    (Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) →ₗ[ℝ] (hid → ℝ) where
  toFun p j := ((fun i => e i j) ⬝ᵥ
      (yy_b4 z p.1 *ᵥ (fun i => e i j) + fun i => p.2.1 i (Sum.inr j)))
    / ((fun i => e i j) ⬝ᵥ fun i => e i j)
  map_add' p q := by
    funext j
    have h : (fun i => (p + q).2.1 i (Sum.inr j))
        = (fun i => p.2.1 i (Sum.inr j)) + fun i => q.2.1 i (Sum.inr j) := rfl
    rw [h, Prod.fst_add, map_add, Matrix.add_mulVec, Pi.add_apply, ← add_div, ← dotProduct_add]
    congr 2; abel
  map_smul' s p := by
    funext j
    have h : (fun i => (s • p).2.1 i (Sum.inr j)) = s • fun i => p.2.1 i (Sum.inr j) := rfl
    rw [h, Prod.smul_fst, map_smul, Matrix.smul_mulVec, ← smul_add, dotProduct_smul, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_div_assoc]; rfl

/-- Helper: the rows `ν_j a_j + λ ω_j` of the note. -/
private noncomputable def om_b4 (z : Bool) (lam : ℝ) (e : Matrix d hid ℝ) (a : Matrix hid d ℝ) :
    (Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix hid d ℝ where
  toFun p := Matrix.diagonal (nuv_b4 z e p) * a + lam • p.2.2
  map_add' p q := by
    have h : Matrix.diagonal (nuv_b4 z e p + nuv_b4 z e q)
        = Matrix.diagonal (nuv_b4 z e p) + Matrix.diagonal (nuv_b4 z e q) :=
      (Matrix.diagonal_add _ _).symm
    rw [map_add, h, Matrix.add_mul, Prod.snd_add, Prod.snd_add, smul_add]
    abel
  map_smul' s p := by
    rw [map_smul, Matrix.diagonal_smul, Matrix.smul_mul, Prod.smul_snd, Prod.smul_snd,
      smul_comm lam s, ← smul_add]; rfl

/-- Helper: what the identity with free variables says about a direction `(Z, ρ, ω)` of a gated
block: `Z` is a symmetry and determines the gate columns, the value column of unit `j` moves by
`ν_j` along itself, and the write is `λ⁻¹ (a Z' - ν a)`. -/
private def Conc_b4 (z : Bool) (lam : ℝ) (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ)
    (a' : Matrix d hid ℝ) (p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) : Prop :=
  p.1 ∈ symLie_b4 z ∧ (Matrix.of fun i j => p.2.1 i (Sum.inl j)) = -(lam • (yy_b4 z p.1 * c)) ∧
    (∀ j, (yy_b4 z p.1 *ᵥ (fun i => e i j) + fun i => p.2.1 i (Sum.inr j))
      = nuv_b4 z e p j • fun i => e i j) ∧ a * (a' * om_b4 z lam e a p) = om_b4 z lam e a p

omit [Fintype T] in
/-- Helper: the count for a gated block, once every direction satisfies `Conc_b4`. -/
private theorem gated_count_b4 {Y : Type*} (z : Bool) (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ)
    (a' : Matrix d hid ℝ) {lam : ℝ} (hlam : lam ≠ 0) (B : Set (Matrix T d ℝ))
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (W : Set Y) (O : Set (Matrix T d ℝ)) (P : Y → Matrix T hid ℝ)
    (s : Matrix T d ℝ × Y → Matrix T hid ℝ)
    (hconc : ∀ (p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) (U : Set (Matrix T d ℝ))
      (F : Matrix T d ℝ → Matrix T d ℝ), IsOpen U → O ⊆ closure U →
      (∀ h ∈ B, ∀ y ∈ W, outGated c e a (chi0 z h) (P y) ∈ U →
        Rad0 z (outGated c e a (chi0 z h) (P y))
          (dotGated c e a lam (chi0 z h) (P y) (s (chi0 z h, y))
              (tangent0 z p.1 (chi0 z h), p.2.1, p.2.2)
            - F (outGated c e a (chi0 z h) (P y)))) → Conc_b4 z lam c e a a' p) :
    FreeCount z B W (fun p => outGated c e a p.1 (P p.2))
      (fun p => dotGated c e a lam p.1 (P p.2) (s p)) O (symDim z d + Fintype.card hid) := by
  -- the directions with `Z' = 0` are determined by `Z` and by the numbers `ν_j`
  let f : (Matrix d d ℝ × (hid → ℝ)) →ₗ[ℝ]
      Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ :=
    { toFun := fun q => (q.1, (Matrix.of fun i => Sum.elim
          (fun j => -(lam * (yy_b4 z q.1 * c) i j)) fun j => q.2 j * e i j - (yy_b4 z q.1 * e) i j),
          -(lam⁻¹ • (Matrix.diagonal q.2 * a)))
      map_add' := fun q q' => by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext i j
          rcases j with j | j
          · show -(lam * (yy_b4 z (q.1 + q'.1) * c) i j)
              = -(lam * (yy_b4 z q.1 * c) i j) + -(lam * (yy_b4 z q'.1 * c) i j)
            rw [map_add, Matrix.add_mul, Matrix.add_apply]; ring
          · show (q.2 j + q'.2 j) * e i j - (yy_b4 z (q.1 + q'.1) * e) i j
              = (q.2 j * e i j - (yy_b4 z q.1 * e) i j) + (q'.2 j * e i j - (yy_b4 z q'.1 * e) i j)
            rw [map_add, Matrix.add_mul, Matrix.add_apply]; ring
        · show -(lam⁻¹ • (Matrix.diagonal (q.2 + q'.2) * a))
            = -(lam⁻¹ • (Matrix.diagonal q.2 * a)) + -(lam⁻¹ • (Matrix.diagonal q'.2 * a))
          have : Matrix.diagonal (q.2 + q'.2) = Matrix.diagonal q.2 + Matrix.diagonal q'.2 :=
            (Matrix.diagonal_add _ _).symm
          rw [this, Matrix.add_mul, smul_add, neg_add]
      map_smul' := fun r q => by
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · ext i j
          rcases j with j | j
          · show -(lam * (yy_b4 z (r • q.1) * c) i j) = r * -(lam * (yy_b4 z q.1 * c) i j)
            rw [map_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
          · show r * q.2 j * e i j - (yy_b4 z (r • q.1) * e) i j
              = r * (q.2 j * e i j - (yy_b4 z q.1 * e) i j)
            rw [map_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
        · show -(lam⁻¹ • (Matrix.diagonal (r • q.2) * a)) = r • -(lam⁻¹ • (Matrix.diagonal q.2 * a))
          rw [Matrix.diagonal_smul, Matrix.smul_mul, smul_comm, smul_neg] }
  let ι : (↥(symLie_b4 (d := d) z) × (hid → ℝ)) →ₗ[ℝ] Matrix d d ℝ × (hid → ℝ) :=
    (symLie_b4 z).subtype.prodMap LinearMap.id
  let Zp : (Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun p => a' * om_b4 z lam e a p
      map_add' := fun p q => by rw [map_add, Matrix.mul_add]
      map_smul' := fun r p => by rw [map_smul, Matrix.mul_smul]; rfl }
  refine ⟨Zp, LinearMap.range (f ∘ₗ ι), ?_, fun p U F hU hOU _ H => ?_⟩
  · refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    exact Nat.add_le_add_right (finrank_symLie_b4 z) _
  obtain ⟨hZ, hρ, hν, hω⟩ := hconc p U F hU hOU H
  refine ⟨fun h hh y _ t => ⟨0, ?_, fun _ => rfl⟩, fun hp => ?_⟩
  · have hsph : ∀ t, Sph_b4 z (chi0 z h t) := fun t => by
      rw [chi0_row_b4]; exact nu_sph_b4 z (hB0 h hh t)
    -- `G = 0`
    have e1 := gg_of_sym_b4 hZ hρ hsph
    have e2 : ∀ t j, (tangent0 z p.1 (chi0 z h) * c) t j
        + lam⁻¹ * (chi0 z h * p.2.1) t (Sum.inl j) = 0 := by
      intro t j
      have e' : lam * (tangent0 z p.1 (chi0 z h) * c) t j + (chi0 z h * p.2.1) t (Sum.inl j) = 0 :=
        congrFun (congrFun e1 t) j
      have : (chi0 z h * p.2.1) t (Sum.inl j)
        = -(lam * (tangent0 z p.1 (chi0 z h) * c) t j) := by linarith
      rw [this]; field_simp; ring
    -- `ẋ_j = ν_j x_j`
    have e3 : ∀ t j, (tangent0 z p.1 (chi0 z h) * e) t j + (chi0 z h * p.2.1) t (Sum.inr j)
        = nuv_b4 z e p j * (chi0 z h * e) t j := by
      intro t j
      have a1 : (tangent0 z p.1 (chi0 z h) * e) t j
          = chi0 z h t ⬝ᵥ (yy_b4 z p.1 *ᵥ fun i => e i j) := by
        show tangent0 z p.1 (chi0 z h) t ⬝ᵥ (fun i => e i j) = _
        rw [tangent0_row_b4, tau_of_mem_b4 hZ (hsph t), ← Matrix.dotProduct_mulVec]
      have a2 : (chi0 z h * p.2.1) t (Sum.inr j)
          = chi0 z h t ⬝ᵥ fun i => p.2.1 i (Sum.inr j) := rfl
      rw [a1, a2, ← dotProduct_add, hν j, dotProduct_smul]; rfl
    obtain ⟨S, hS⟩ : ∃ S : Matrix T hid ℝ,
      S = Matrix.of fun t j => scaledUnits c (chi0 z h) (P y) t j * (chi0 z h * e) t j := ⟨_, rfl⟩
    have e4 : (Matrix.of fun t j => s (chi0 z h, y) t j
          * ((tangent0 z p.1 (chi0 z h) * c) t j + lam⁻¹ * (chi0 z h * p.2.1) t (Sum.inl j))
            * (chi0 z h * e) t j
          + scaledUnits c (chi0 z h) (P y) t j
            * ((tangent0 z p.1 (chi0 z h) * e) t j + (chi0 z h * p.2.1) t (Sum.inr j)))
        = S * Matrix.diagonal (nuv_b4 z e p) := by
      ext t j
      rw [Matrix.mul_diagonal, hS]
      simp only [Matrix.of_apply, e2, e3]; ring
    have e5 : dotGated c e a lam (chi0 z h) (P y) (s (chi0 z h, y))
          (tangent0 z p.1 (chi0 z h), p.2.1, p.2.2)
        - outGated c e a (chi0 z h) (P y) * (a' * om_b4 z lam e a p) = 0 := by
      have b1 : dotGated c e a lam (chi0 z h) (P y) (s (chi0 z h, y))
          (tangent0 z p.1 (chi0 z h), p.2.1, p.2.2)
          = S * Matrix.diagonal (nuv_b4 z e p) * a + lam • (S * p.2.2) := by
        rw [← e4, hS]; rfl
      have b2 : outGated c e a (chi0 z h) (P y) = S * a := by rw [hS]; rfl
      have b3 : om_b4 z lam e a p = Matrix.diagonal (nuv_b4 z e p) * a + lam • p.2.2 := rfl
      rw [b1, b2, Matrix.mul_assoc S a, hω, b3, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc,
        sub_self]
    rw [zero_smul]
    exact congrFun e5 t
  · have hp' : a' * om_b4 z lam e a p = 0 := hp
    rw [hp', Matrix.mul_zero] at hω
    have b3 : Matrix.diagonal (nuv_b4 z e p) * a + lam • p.2.2 = 0 := hω.symm
    refine ⟨(⟨p.1, hZ⟩, nuv_b4 z e p), Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · ext i j
      rcases j with j | j
      · exact (congrFun (congrFun hρ i) j).symm
      · have b4 := congrFun (hν j) i
        have b5 : (yy_b4 z p.1 * e) i j + p.2.1 i (Sum.inr j) = nuv_b4 z e p j * e i j := b4
        show nuv_b4 z e p j * e i j - (yy_b4 z p.1 * e) i j = p.2.1 i (Sum.inr j)
        linarith
    · show -(lam⁻¹ • (Matrix.diagonal (nuv_b4 z e p) * a)) = p.2.2
      rw [eq_neg_of_add_eq_zero_left b3, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hlam,
        one_smul]

omit [DecidableEq d] in
/-- Helper: let `(x X) (x e') = (x e) (x X')` for all rows `x`, with `e` and `e'` independent. At
`x ⊥ e` the left side vanishes, so `X` is a multiple of `e`. -/
private theorem parallel_b4 {X X' e e' : d → ℝ} (hind : ∃ i k, mn_b4 e e' i k ≠ 0)
    (h : ∀ x : d → ℝ, (x ⬝ᵥ X) * (x ⬝ᵥ e') = (x ⬝ᵥ e) * (x ⬝ᵥ X')) :
    X = ((e ⬝ᵥ X) / (e ⬝ᵥ e)) • e := by
  obtain ⟨i, k, hD⟩ := hind
  have he : e ≠ 0 := fun h0 => hD (by simp [mn_b4, h0])
  have hee := dot_self_pos_b4 he
  -- the parts of `X` and `e'` that are orthogonal to `e`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X - ((e ⬝ᵥ X) / (e ⬝ᵥ e)) • e := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = e' - ((e ⬝ᵥ e') / (e ⬝ᵥ e)) • e := ⟨_, rfl⟩
  have hYe : Y ⬝ᵥ e = 0 := by
    rw [hY, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hee.ne',
      dotProduct_comm, sub_self]
  have hqe : q ⬝ᵥ e = 0 := by
    rw [hq, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hee.ne',
      dotProduct_comm, sub_self]
  have hq0 : q ≠ 0 := fun h0 => hD (by
    have h1 : e' = ((e ⬝ᵥ e') / (e ⬝ᵥ e)) • e := sub_eq_zero.1 (hq.symm.trans h0)
    rw [h1]; simp only [mn_b4, Pi.smul_apply, smul_eq_mul]; ring)
  have hqq := dot_self_pos_b4 hq0
  have h1 : ∀ x : d → ℝ, x ⬝ᵥ e = 0 → (x ⬝ᵥ Y) * (x ⬝ᵥ q) = 0 := by
    intro x hx
    have e1 := h x
    rw [hx, zero_mul] at e1
    rw [hY, hq, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hx, smul_zero,
      smul_zero, sub_zero, sub_zero]
    exact e1
  have h2 : q ⬝ᵥ Y = 0 := (mul_eq_zero.1 (h1 q hqe)).resolve_right hqq.ne'
  have h3 := h1 (Y + q) (by rw [add_dotProduct, hYe, hqe, add_zero])
  rw [add_dotProduct, add_dotProduct, h2, dotProduct_comm Y q, h2, add_zero, zero_add] at h3
  have h4 := dotProduct_self_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hqq.ne')
  exact sub_eq_zero.1 (hY.symm.trans h4)

/-- Helper: the second half of the count for one row of a gated block, after `G = 0`. Here `u_j` are
the outputs of the hidden units, and `ẋ_j / x_j` does not depend on the hidden state. -/
private theorem values_row_b4 (z : Bool) (hd : 2 ≤ Fintype.card d) {e : Matrix d hid ℝ}
    {a : Matrix hid d ℝ} {a' : Matrix d hid ℝ} (haa : a' * a = 1) (ha : ∀ j, a j ≠ 0)
    (hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0)
    (hinde : ∀ j, ∃ l i k, mn_b4 (fun i => e i j) (fun i => e i l) i k ≠ 0) {lam : ℝ}
    {p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ} (hZ : p.1 ∈ symLie_b4 z)
    {A : Set (d → ℝ)} {V : Set (hid → ℝ)} {F₀ : (d → ℝ) → d → ℝ} (hA : IsOpen A)
    (hAn : A.Nonempty) (hA0 : ∀ x ∈ A, x ≠ 0)
    (hAe : ∀ x ∈ A, ∀ j, nu_b4 z x ⬝ᵥ (fun i => e i j) ≠ 0) (hV : IsOpen V) (hVn : V.Nonempty)
    (H : ∀ x ∈ A, ∀ u ∈ V, Par_b4 z ((fun j => u j
      * (gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (nu_b4 z x)
        / (nu_b4 z x ⬝ᵥ fun i => e i j))) ᵥ* a + lam • (u ᵥ* p.2.2) - F₀ (u ᵥ* a)) (u ᵥ* a)) :
    (∀ j, (yy_b4 z p.1 *ᵥ (fun i => e i j) + fun i => p.2.1 i (Sum.inr j))
      = nuv_b4 z e p j • fun i => e i j) ∧ a * (a' * om_b4 z lam e a p) = om_b4 z lam e a p := by
  obtain ⟨x₀, hx₀⟩ := hAn
  -- `ẋ_j = n X_j` on the sphere
  obtain ⟨X, hX⟩ : ∃ X : hid → d → ℝ, ∀ j,
      X j = yy_b4 z p.1 *ᵥ (fun i => e i j) + fun i => p.2.1 i (Sum.inr j) := ⟨_, fun _ => rfl⟩
  have hdot : ∀ j n, Sph_b4 z n →
      gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) n = n ⬝ᵥ X j := by
    intro j n hn
    rw [gg_b4, one_mul, tau_of_mem_b4 hZ hn, hX, dotProduct_add, Matrix.dotProduct_mulVec]
  have H' : ∀ x ∈ A, ∀ u ∈ V, Par_b4 z ((fun j => u j * ((nu_b4 z x ⬝ᵥ X j)
      / (nu_b4 z x ⬝ᵥ fun i => e i j))) ᵥ* a + lam • (u ᵥ* p.2.2) - F₀ (u ᵥ* a)) (u ᵥ* a) := by
    intro x hx u hu
    have e1 := H x hx u hu
    simp only [hdot _ _ (nu_sph_b4 z (hA0 x hx))] at e1
    exact e1
  -- (L1): the change of `ẋ_j / x_j` between two hidden states is the same for all `j`
  have h1 : ∀ x ∈ A, ∀ j l,
      (nu_b4 z x ⬝ᵥ X j) / (nu_b4 z x ⬝ᵥ fun i => e i j)
        - (nu_b4 z x₀ ⬝ᵥ X j) / (nu_b4 z x₀ ⬝ᵥ fun i => e i j)
      = (nu_b4 z x ⬝ᵥ X l) / (nu_b4 z x ⬝ᵥ fun i => e i l)
        - (nu_b4 z x₀ ⬝ᵥ X l) / (nu_b4 z x₀ ⬝ᵥ fun i => e i l) := by
    intro x hx
    refine (l1_gated_b4 ha hind hV hVn (fun j =>
      (nu_b4 z x ⬝ᵥ X j) / (nu_b4 z x ⬝ᵥ fun i => e i j)
        - (nu_b4 z x₀ ⬝ᵥ X j) / (nu_b4 z x₀ ⬝ᵥ fun i => e i j)) 0 fun u hu i k => ?_).2
    have e1 := ((H' x hx u hu).sub (H' x₀ hx₀ u hu)).1 i k
    rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← Matrix.sub_vecMul] at e1
    have e2 : (fun j => u j * ((nu_b4 z x ⬝ᵥ X j) / (nu_b4 z x ⬝ᵥ fun i => e i j)
          - (nu_b4 z x₀ ⬝ᵥ X j) / (nu_b4 z x₀ ⬝ᵥ fun i => e i j) - (0 : hid → ℝ) j * u j))
        = (fun j => u j * ((nu_b4 z x ⬝ᵥ X j) / (nu_b4 z x ⬝ᵥ fun i => e i j)))
          - fun j => u j * ((nu_b4 z x₀ ⬝ᵥ X j) / (nu_b4 z x₀ ⬝ᵥ fun i => e i j)) := by
      funext j; simp only [Pi.sub_apply, Pi.zero_apply]; ring
    rw [e2]; exact e1
  -- so `X_j` is a multiple of `e_j`: use a unit `l` with `e_l` independent of `e_j`
  have h2 : ∀ j, X j = nuv_b4 z e p j • fun i => e i j := by
    intro j
    obtain ⟨l, hjl⟩ := hinde j
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (nu_b4 z x₀ ⬝ᵥ X j) / (nu_b4 z x₀ ⬝ᵥ fun i => e i j)
      - (nu_b4 z x₀ ⬝ᵥ X l) / (nu_b4 z x₀ ⬝ᵥ fun i => e i l) := ⟨_, rfl⟩
    have b1 : ∀ n, Sph_b4 z n → (n ⬝ᵥ X j) * (n ⬝ᵥ fun i => e i l)
        - (n ⬝ᵥ fun i => e i j) * (n ⬝ᵥ (X l + κ • fun i => e i l)) = 0 := by
      intro n hn
      refine ext_sph_b4 z hd (g := fun n => (n ⬝ᵥ X j) * (n ⬝ᵥ fun i => e i l)
        - (n ⬝ᵥ fun i => e i j) * (n ⬝ᵥ (X l + κ • fun i => e i l))) (fun x => ?_) hA ⟨x₀, hx₀⟩ hA0
        (fun x hx => ?_) hn
      · have hl : ∀ v : d → ℝ, AnalyticAt ℝ (fun n : d → ℝ => n ⬝ᵥ v) x := fun v =>
          analyticAt_dot_b4 analyticAt_id analyticAt_const
        exact ((hl _).fun_mul (hl _)).fun_sub ((hl _).fun_mul (hl _))
      · have c1 := h1 x hx j l
        have c2 := hAe x hx j
        have c3 := hAe x hx l
        have c4 : (nu_b4 z x ⬝ᵥ X j) / (nu_b4 z x ⬝ᵥ fun i => e i j)
            = (nu_b4 z x ⬝ᵥ X l) / (nu_b4 z x ⬝ᵥ fun i => e i l) + κ := by rw [hκ]; linarith
        rw [div_add' _ _ _ c3, div_eq_div_iff c2 c3] at c4
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, c4]; ring
    have b2 := parallel_b4 hjl (X := X j) (X' := X l + κ • fun i => e i l) fun x => by
      by_cases hx : x = 0
      · simp [hx]
      · obtain ⟨s, hs, d1, -⟩ := nu_eq_b4 z hx
        have d2 := b1 _ (nu_sph_b4 z hx)
        rw [d1] at d2
        simp only [smul_dotProduct, smul_eq_mul] at d2
        have d3 : s ^ 2 * ((x ⬝ᵥ X j) * (x ⬝ᵥ fun i => e i l)
          - (x ⬝ᵥ fun i => e i j) * (x ⬝ᵥ (X l + κ • fun i => e i l))) = 0 := by rw [← d2]; ring
        exact sub_eq_zero.1 ((mul_eq_zero.1 d3).resolve_left (pow_ne_zero 2 hs.ne'))
    have b3 : nuv_b4 z e p j
        = ((fun i => e i j) ⬝ᵥ X j) / ((fun i => e i j) ⬝ᵥ fun i => e i j) := by rw [hX]; rfl
    rw [b3]; exact b2
  refine ⟨fun j => by rw [← hX]; exact h2 j, l2_b4 hd haa hV hVn (F₀ := F₀) fun u hu i k => ?_⟩
  -- (L2), with the rows `ν_j a_j + λ ω_j`
  have e1 := (H' x₀ hx₀ u hu).1 i k
  have e2 : u ᵥ* om_b4 z lam e a p = (fun j => u j * ((nu_b4 z x₀ ⬝ᵥ X j)
      / (nu_b4 z x₀ ⬝ᵥ fun i => e i j))) ᵥ* a + lam • (u ᵥ* p.2.2) := by
    show u ᵥ* (Matrix.diagonal (nuv_b4 z e p) * a + lam • p.2.2) = _
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul]
    congr 2
    funext j
    rw [Matrix.vecMul_diagonal, h2 j, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (hAe x₀ hx₀ j)]
  rw [e2]; exact e1

omit [DecidableEq d] [Fintype hid] [DecidableEq hid] in
/-- Helper: near a hidden state `x₀` and the outputs `u₀ = w(x₀) r₀` of the hidden units, the free
variables `r = u / w(x)` stay in the open set `Q`: the same `u` occurs at different `x`. -/
private theorem reparam_b4 (z : Bool) {A : Set (d → ℝ)} (hA : IsOpen A) {x₀ : d → ℝ} (hx₀ : x₀ ∈ A)
    (hx₀' : x₀ ≠ 0) {Q : Set (hid → ℝ)} (hQ : IsOpen Q) {r₀ : hid → ℝ} (hr₀ : r₀ ∈ Q)
    (w : (d → ℝ) → hid → ℝ) (hw : ∀ j, Continuous fun n => w n j)
    (hw0 : ∀ j, w (nu_b4 z x₀) j ≠ 0) :
    ∃ (A' : Set (d → ℝ)) (V : Set (hid → ℝ)), IsOpen A' ∧ A'.Nonempty ∧ A' ⊆ A ∧ IsOpen V ∧
      V.Nonempty ∧ ∀ x ∈ A', ∀ u ∈ V, (fun j => u j / w (nu_b4 z x) j) ∈ Q := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : hid → ℝ, u₀ = fun j => r₀ j * w (nu_b4 z x₀) j := ⟨_, rfl⟩
  have hn0 : ContinuousAt (nu_b4 z) x₀ := (analyticAt_nu_b4 z hx₀').continuousAt
  have hn1 : Tendsto (fun q : (d → ℝ) × (hid → ℝ) => nu_b4 z q.1) (𝓝 (x₀, u₀))
      (𝓝 (nu_b4 z x₀)) := Tendsto.comp hn0 (continuous_fst.tendsto (x₀, u₀))
  have h1 : Tendsto (fun q : (d → ℝ) × (hid → ℝ) => fun j => q.2 j / w (nu_b4 z q.1) j)
      (𝓝 (x₀, u₀)) (𝓝 fun j => u₀ j / w (nu_b4 z x₀) j) := by
    refine tendsto_pi_nhds.2 fun j => Tendsto.div ?_ ?_ (hw0 j)
    · exact ((continuous_apply j).comp continuous_snd).tendsto (x₀, u₀)
    · exact Tendsto.comp ((hw j).tendsto _) hn1
  have h2 : (fun j => u₀ j / w (nu_b4 z x₀) j) = r₀ := by
    funext j; rw [hu₀]; exact mul_div_cancel_right₀ _ (hw0 j)
  rw [h2] at h1
  have h3 := h1.eventually_mem (hQ.mem_nhds hr₀)
  have h4 : ∀ᶠ q : (d → ℝ) × (hid → ℝ) in 𝓝 (x₀, u₀), q.1 ∈ A :=
    (continuous_fst.tendsto (x₀, u₀)).eventually_mem (hA.mem_nhds hx₀)
  obtain ⟨A', V, hA', hA₁, hV, hV₁, hAV⟩ := mem_nhds_prod_iff'.1 (h3.and h4)
  exact ⟨A', V, hA', ⟨_, hA₁⟩, fun x hx => (hAV (Set.mk_mem_prod hx hV₁)).2, hV, ⟨_, hV₁⟩,
    fun x hx u hu => (hAV (Set.mk_mem_prod hx hu)).1⟩

omit [Fintype T] [DecidableEq d] [DecidableEq hid] in
/-- Helper: the output of a gated block when one row of the hidden state and of `P` changes. -/
private theorem outGated_up_b4 [DecidableEq T] (z : Bool) (c e : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (h₁ : Matrix T d ℝ) (P₁ : Matrix T hid ℝ) (t₀ : T) (x : d → ℝ)
    (r : hid → ℝ) :
    outGated c e a (chi0 z (up_b4 h₁ t₀ x)) (up_b4 P₁ t₀ r)
      = up_b4 (outGated c e a (chi0 z h₁) P₁) t₀ ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r j
          * (nu_b4 z x ⬝ᵥ fun i => e i j)) ᵥ* a) := by
  unfold outGated
  rw [← update_mul_b4]
  congr 1
  funext t
  by_cases ht : t = t₀
  · subst ht
    rw [up_self_b4]
    funext j
    show (chi0 z (up_b4 h₁ t x) t ⬝ᵥ fun i => c i j) * up_b4 P₁ t r t j
      * (chi0 z (up_b4 h₁ t x) t ⬝ᵥ fun i => e i j) = _
    rw [chi0_update_b4, up_self_b4, up_self_b4]
  · rw [up_ne_b4 _ ht]
    funext j
    show (chi0 z (up_b4 h₁ t₀ x) t ⬝ᵥ fun i => c i j) * up_b4 P₁ t₀ r t j
      * (chi0 z (up_b4 h₁ t₀ x) t ⬝ᵥ fun i => e i j) = _
    rw [chi0_update_b4, up_ne_b4 _ ht, up_ne_b4 _ ht]; rfl

omit [Fintype T] [DecidableEq d] [DecidableEq hid] in
/-- Helper: one row of the derivative of the output of a gated block. -/
private theorem dotGated_row_b4 (z : Bool) (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (n : Matrix T d ℝ) (P s : Matrix T hid ℝ)
    (p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) (t : T) :
    dotGated c e a lam n P s (tangent0 z p.1 n, p.2.1, p.2.2) t
      = (fun j => s t j * (lam⁻¹ * gg_b4 z lam p.1 (fun i => c i j)
            (fun i => p.2.1 i (Sum.inl j)) (n t)) * (n t ⬝ᵥ fun i => e i j)
          + (n t ⬝ᵥ fun i => c i j) * P t j
            * gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (n t)) ᵥ* a
        + lam • ((fun j => (n t ⬝ᵥ fun i => c i j) * P t j * (n t ⬝ᵥ fun i => e i j))
          ᵥ* p.2.2) := by
  show (fun j => s t j * ((tangent0 z p.1 n t ⬝ᵥ fun i => c i j)
          + lam⁻¹ * (n t ⬝ᵥ fun i => p.2.1 i (Sum.inl j))) * (n t ⬝ᵥ fun i => e i j)
        + (n t ⬝ᵥ fun i => c i j) * P t j * ((tangent0 z p.1 n t ⬝ᵥ fun i => e i j)
          + n t ⬝ᵥ fun i => p.2.1 i (Sum.inr j))) ᵥ* a
      + lam • ((fun j => (n t ⬝ᵥ fun i => c i j) * P t j * (n t ⬝ᵥ fun i => e i j)) ᵥ* p.2.2) = _
  simp only [tangent0_row_b4, gg_inv_b4 z hlam]
  simp only [gg_b4, one_mul]

omit [DecidableEq hid] in
/-- Helper: a hidden state with `z_j ≠ 0` and `x_j ≠ 0` everywhere, and free variables `P` at which
the output of a gated block lies in `U`. -/
private theorem gated_point_b4 (z : Bool) {c e : Matrix d hid ℝ} {a : Matrix hid d ℝ}
    {a' : Matrix d hid ℝ} (haa : a' * a = 1) (hc : ∀ j, (fun i => c i j) ≠ 0)
    (he : ∀ j, (fun i => e i j) ≠ 0) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty)
    {W : Set (Matrix T hid ℝ)} (hW : IsOpen W) (hWn : W.Nonempty) {U : Set (Matrix T d ℝ)}
    (hU : ∀ h ∈ B, ∀ P ∈ W, outGated c e a (chi0 z h) P ∈ closure U) :
    ∃ h ∈ B, (∀ t j, h t ⬝ᵥ (fun i => c i j) ≠ 0) ∧ (∀ t j, h t ⬝ᵥ (fun i => e i j) ≠ 0) ∧
      ∃ P ∈ W, outGated c e a (chi0 z h) P ∈ U := by
  obtain ⟨h₁, hh₁, hz₁⟩ := exists_nz_mat_b4
    (cs := Sum.elim (fun j i => c i j) fun j i => e i j)
    (fun j => by rcases j with j | j; exacts [hc j, he j]) hB hBn
  have hzc : ∀ t j, h₁ t ⬝ᵥ (fun i => c i j) ≠ 0 := fun t j => hz₁ t (Sum.inl j)
  have hze : ∀ t j, h₁ t ⬝ᵥ (fun i => e i j) ≠ 0 := fun t j => hz₁ t (Sum.inr j)
  refine ⟨h₁, hh₁, hzc, hze, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : Matrix T hid ℝ,
    w = Matrix.of fun t j => (chi0 z h₁ * c) t j * (chi0 z h₁ * e) t j := ⟨_, rfl⟩
  have hw0 : ∀ t j, w t j ≠ 0 := fun t j => by
    rw [hw]
    show (chi0 z h₁ t ⬝ᵥ fun i => c i j) * (chi0 z h₁ t ⬝ᵥ fun i => e i j) ≠ 0
    rw [chi0_row_b4]
    exact mul_ne_zero (nu_dot_ne_b4 z (hzc t j)) (nu_dot_ne_b4 z (hze t j))
  have hout : ∀ P, outGated c e a (chi0 z h₁) P = (Matrix.of fun t j => w t j * P t j) * a := by
    intro P
    unfold outGated
    congr 1
    ext t j
    rw [hw]
    show (chi0 z h₁ * c) t j * P t j * (chi0 z h₁ * e) t j
      = (chi0 z h₁ * c) t j * (chi0 z h₁ * e) t j * P t j
    ring
  have hcu : Continuous fun u : Matrix T hid ℝ =>
      (Matrix.of fun t j => u t j / w t j : Matrix T hid ℝ) :=
    continuous_matrix fun t j => (continuous_id.matrix_elem t j).div_const _
  obtain ⟨P₀, hP₀⟩ := hWn
  obtain ⟨u, hu, huU⟩ := exists_mul_mem_b4 haa (hW.preimage hcu)
    (y₀ := Matrix.of fun t j => w t j * P₀ t j) (by
      show (Matrix.of fun t j => w t j * P₀ t j / w t j : Matrix T hid ℝ) ∈ W
      have : (Matrix.of fun t j => w t j * P₀ t j / w t j : Matrix T hid ℝ) = P₀ := by
        ext t j; exact mul_div_cancel_left₀ _ (hw0 t j)
      rwa [this]) (by rw [← hout]; exact hU h₁ hh₁ P₀ hP₀)
  refine ⟨_, hu, ?_⟩
  rw [hout]
  have : (Matrix.of fun t j => w t j * (Matrix.of fun t j => u t j / w t j : Matrix T hid ℝ) t j)
      = u := by ext t j; exact mul_div_cancel₀ _ (hw0 t j)
  rw [this]; exact huU

/-- Helper: the count for one row of the output of a SwiGLU block. -/
private theorem swiglu_row_b4 (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty hid]
    {c e : Matrix d hid ℝ} {a : Matrix hid d ℝ} {a' : Matrix d hid ℝ} (haa : a' * a = 1)
    (hc : ∀ j, (fun i => c i j) ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0)
    (hinde : ∀ j, ∃ l i k, mn_b4 (fun i => e i j) (fun i => e i l) i k ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) {p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ}
    {A : Set (d → ℝ)} {Q : Set (hid → ℝ)} {F₀ : (d → ℝ) → d → ℝ} (hA : IsOpen A)
    (hAn : A.Nonempty) (hA0 : ∀ x ∈ A, x ≠ 0)
    (hAc : ∀ x ∈ A, ∀ j, nu_b4 z x ⬝ᵥ (fun i => c i j) ≠ 0)
    (hAe : ∀ x ∈ A, ∀ j, nu_b4 z x ⬝ᵥ (fun i => e i j) ≠ 0) (hQ : IsOpen Q) (hQn : Q.Nonempty)
    (H : ∀ x ∈ A, ∀ r ∈ Q, Par_b4 z ((fun j =>
        (r j + lam * (nu_b4 z x ⬝ᵥ fun i => c i j) * r j * (1 - r j))
            * (lam⁻¹ * gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) (nu_b4 z x))
            * (nu_b4 z x ⬝ᵥ fun i => e i j)
          + (nu_b4 z x ⬝ᵥ fun i => c i j) * r j
            * gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (nu_b4 z x)) ᵥ* a
        + lam • ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r j * (nu_b4 z x ⬝ᵥ fun i => e i j))
          ᵥ* p.2.2)
        - F₀ ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r j * (nu_b4 z x ⬝ᵥ fun i => e i j)) ᵥ* a))
      ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r j * (nu_b4 z x ⬝ᵥ fun i => e i j)) ᵥ* a)) :
    Conc_b4 z lam c e a a' p := by
  obtain ⟨x₁, hx₁⟩ := hAn
  obtain ⟨r₁, hr₁⟩ := hQn
  have hdc : ∀ v : d → ℝ, Continuous fun n : d → ℝ => n ⬝ᵥ v := fun v => by
    unfold dotProduct; fun_prop
  -- the outputs `u` of the hidden units as the free variables
  obtain ⟨A', V, hA', ⟨x₀, hx₀⟩, hAA, hV, hVn, hAV⟩ := reparam_b4 z hA hx₁ (hA0 _ hx₁) hQ hr₁
    (fun n j => (n ⬝ᵥ fun i => c i j) * (n ⬝ᵥ fun i => e i j)) (fun j => (hdc _).mul (hdc _))
    (fun j => mul_ne_zero (hAc _ hx₁ j) (hAe _ hx₁ j))
  -- the numbers `β_j` and `α_j` of (L1), and `ẋ_j / x_j`
  obtain ⟨β, hβ⟩ : ∃ β : (d → ℝ) → hid → ℝ, ∀ n j, β n j
      = gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) n
        / ((n ⬝ᵥ fun i => c i j) * (n ⬝ᵥ fun i => e i j)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d → ℝ) → hid → ℝ, ∀ n j, ξ n j
      = gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) n
        / (n ⬝ᵥ fun i => e i j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : (d → ℝ) → hid → ℝ, ∀ n j, α n j
      = lam⁻¹ * gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) n
          / (n ⬝ᵥ fun i => c i j)
        + gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) n + ξ n j :=
    ⟨_, fun _ _ => rfl⟩
  have H' : ∀ x ∈ A', ∀ u ∈ V, Par_b4 z ((fun j => u j * (α (nu_b4 z x) j - β (nu_b4 z x) j * u j))
      ᵥ* a + lam • (u ᵥ* p.2.2) - F₀ (u ᵥ* a)) (u ᵥ* a) := by
    intro x hx u hu
    have e1 := H x (hAA hx) _ (hAV x hx u hu)
    have hcn := hAc x (hAA hx)
    have hen := hAe x (hAA hx)
    have e2 : (fun j => (nu_b4 z x ⬝ᵥ fun i => c i j)
        * (u j / ((nu_b4 z x ⬝ᵥ fun i => c i j) * (nu_b4 z x ⬝ᵥ fun i => e i j)))
        * (nu_b4 z x ⬝ᵥ fun i => e i j)) = u := by
      funext j
      have := hcn j
      have := hen j
      field_simp
    rw [e2] at e1
    convert e1 using 4
    funext j
    rw [hα, hβ, hξ]
    have h1 := hcn j
    have h2 := hen j
    generalize nu_b4 z x ⬝ᵥ (fun i => c i j) = zj at h1 ⊢
    generalize nu_b4 z x ⬝ᵥ (fun i => e i j) = xj at h2 ⊢
    generalize gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) (nu_b4 z x) = G
    generalize gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (nu_b4 z x) = X
    field_simp
    ring
  -- (L1): `β_j` is constant near `x₀`
  have h1 : ∀ x ∈ A', ∀ j, β (nu_b4 z x) j = β (nu_b4 z x₀) j := by
    intro x hx j
    have e := (l1_gated_b4 ha hind hV hVn (α (nu_b4 z x) - α (nu_b4 z x₀))
      (β (nu_b4 z x) - β (nu_b4 z x₀)) fun u hu i k => by
        have e1 := ((H' x hx u hu).sub (H' x₀ hx₀ u hu)).1 i k
        rw [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, ← Matrix.sub_vecMul] at e1
        have e2 : (fun j => u j * ((α (nu_b4 z x) - α (nu_b4 z x₀)) j
              - (β (nu_b4 z x) - β (nu_b4 z x₀)) j * u j))
            = (fun j => u j * (α (nu_b4 z x) j - β (nu_b4 z x) j * u j))
              - fun j => u j * (α (nu_b4 z x₀) j - β (nu_b4 z x₀) j * u j) := by
          funext j; simp only [Pi.sub_apply]; ring
        rw [e2]; exact e1).1
    exact sub_eq_zero.1 (congrFun e j)
  -- so `G_j = β_j z_j x_j` on the sphere; the left side is odd, the right side even
  have h2 : ∀ j n, Sph_b4 z n →
      gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) n = 0 := by
    intro j n hn
    have e1 : ∀ m, Sph_b4 z m → gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) m
        - β (nu_b4 z x₀) j * ((m ⬝ᵥ fun i => c i j) * (m ⬝ᵥ fun i => e i j)) = 0 := by
      intro m hm
      refine ext_sph_b4 z hd (g := fun m =>
        gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) m
          - β (nu_b4 z x₀) j * ((m ⬝ᵥ fun i => c i j) * (m ⬝ᵥ fun i => e i j)))
        (fun x => ?_) hA' ⟨x₀, hx₀⟩ (fun x hx => hA0 x (hAA hx)) (fun x hx => ?_) hm
      · have hl : ∀ v : d → ℝ, AnalyticAt ℝ (fun n : d → ℝ => n ⬝ᵥ v) x := fun v =>
          analyticAt_dot_b4 analyticAt_id analyticAt_const
        exact (analyticAt_gg_b4 z lam _ _ _ x).fun_sub
          (analyticAt_const.fun_mul ((hl _).fun_mul (hl _)))
      · rw [← h1 x hx j, hβ, div_mul_cancel₀ _
          (mul_ne_zero (hAc x (hAA hx) j) (hAe x (hAA hx) j)), sub_self]
    have e2 := e1 n hn
    have e3 := e1 (-n) hn.neg
    rw [gg_neg_b4, neg_dotProduct, neg_dotProduct, neg_mul_neg] at e3
    linarith
  obtain ⟨hZ, hρ⟩ := sym_of_gg_b4 (ρ := Matrix.of fun i j => p.2.1 i (Sum.inl j)) hlam hc h2
  -- the value columns and the write
  obtain ⟨hν, hω⟩ := values_row_b4 z hd haa ha hind hinde hZ (F₀ := F₀) (lam := lam) hA' ⟨x₀, hx₀⟩
    (fun x hx => hA0 x (hAA hx)) (fun x hx => hAe x (hAA hx)) hV hVn fun x hx u hu => by
      have e1 := H' x hx u hu
      have e2 : (fun j => u j * (α (nu_b4 z x) j - β (nu_b4 z x) j * u j))
          = fun j => u j * (gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j))
            (nu_b4 z x) / (nu_b4 z x ⬝ᵥ fun i => e i j)) := by
        funext j
        rw [hα, hβ, hξ, h2 j _ (nu_sph_b4 z (hA0 x (hAA hx)))]; ring
      rw [e2] at e1
      exact e1
  exact ⟨hZ, hρ, hν, hω⟩

/-- **The count for a SwiGLU block:** `FreeCount` holds with `N = g + d_hidden`, if the value
columns are not all parallel. (If they are, the values are a common factor of each output row, which
the case (0) does not see.) The derivative of SiLU
at `λ z` is `P + λ z P (1 - P)`, with `P` the sigmoid of `λ z`. -/
theorem freeCount_swiglu (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty T] (c e : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (hc : ∀ j, (fun i => c i j) ≠ 0) (he : ∀ j, (fun i => e i j) ≠ 0)
    (her : 2 ≤ e.rank)
    (ha : ∀ j, a j ≠ 0) (har : a.rank = Fintype.card d) (lam : ℝ) (hlam : 0 < lam)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (W : Set (Matrix T hid ℝ)) (hW : IsOpen W) (hWn : W.Nonempty)
    (O : Set (Matrix T d ℝ)) (hO : ∀ h ∈ B, ∀ y ∈ W, outGated c e a (chi0 z h) y ∈ O) :
    FreeCount z B W (fun p => outGated c e a p.1 p.2)
      (fun p => dotGated c e a lam p.1 p.2
        (Matrix.of fun t j => p.2 t j + lam * (p.1 * c) t j * p.2 t j * (1 - p.2 t j)))
      O (symDim z d + Fintype.card hid) := by
  classical
  obtain ⟨a', haa⟩ := exists_left_inv_b4 har
  have hhn : Nonempty hid := card_hid_b4 hd har
  have hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0 := fun j => exists_ind_b4 (har ▸ hd) (ha j)
  have hinde : ∀ j, ∃ l i k, mn_b4 (fun i => e i j) (fun i => e i l) i k ≠ 0 := fun j =>
    exists_ind_b4 (M := eᵀ) (by rw [Matrix.rank_transpose]; exact her) (he j)
  refine gated_count_b4 z c e a a' hlam.ne' B hB0 W O (fun y => y)
    (fun p => Matrix.of fun t j => p.2 t j + lam * (p.1 * c) t j * p.2 t j * (1 - p.2 t j))
    fun p U F hU hOU H => ?_
  -- a point where the output lies in `U`, and one row of the hidden state and of `P` near it
  obtain ⟨h₁, hh₁, hzc, hze, P₁, hP₁, hU₁⟩ := gated_point_b4 z haa hc he hB hBn hW hWn
    (U := U) fun h hh P hP => hOU (hO h hh P hP)
  let t₀ : T := Classical.arbitrary T
  obtain ⟨A, Q, F₀, hA, hA₁, hA0, hQ, hQ₁, hrow⟩ := row_red_b4 (z := z) hB hB0 hW hU
    (out := fun p => outGated c e a p.1 p.2)
    (dotp := fun q => dotGated c e a lam q.1 q.2
      (Matrix.of fun t j => q.2 t j + lam * (q.1 * c) t j * q.2 t j * (1 - q.2 t j))
      (tangent0 z p.1 q.1, p.2.1, p.2.2))
    H hh₁ hP₁ hU₁ t₀ (fun r => up_b4 P₁ t₀ r) (continuous_up_b4 P₁ t₀) (P₁ t₀) (up_eq_self_b4 _ _)
    (fun n r => (fun j => (n ⬝ᵥ fun i => c i j) * r j * (n ⬝ᵥ fun i => e i j)) ᵥ* a)
    (fun n r => (fun j => (r j + lam * (n ⬝ᵥ fun i => c i j) * r j * (1 - r j))
          * (lam⁻¹ * gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) n)
          * (n ⬝ᵥ fun i => e i j)
        + (n ⬝ᵥ fun i => c i j) * r j
          * gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) n) ᵥ* a
      + lam • ((fun j => (n ⬝ᵥ fun i => c i j) * r j * (n ⬝ᵥ fun i => e i j)) ᵥ* p.2.2))
    (fun x r => outGated_up_b4 z c e a h₁ P₁ t₀ x r) (by unfold dotProduct; fun_prop)
    (fun x r => by
      have e1 : chi0 z (up_b4 h₁ t₀ x) t₀ = nu_b4 z x := by
        rw [chi0_update_b4, up_self_b4]
      refine (dotGated_row_b4 z c e a hlam.ne' _ _ _ p t₀).trans ?_
      have e2 : ∀ j, (Matrix.of fun t j => up_b4 P₁ t₀ r t j
            + lam * (chi0 z (up_b4 h₁ t₀ x) * c) t j * up_b4 P₁ t₀ r t j
              * (1 - up_b4 P₁ t₀ r t j)) t₀ j
          = r j + lam * (nu_b4 z x ⬝ᵥ fun i => c i j) * r j * (1 - r j) := by
        intro j
        show up_b4 P₁ t₀ r t₀ j
            + lam * (chi0 z (up_b4 h₁ t₀ x) t₀ ⬝ᵥ fun i => c i j) * up_b4 P₁ t₀ r t₀ j
              * (1 - up_b4 P₁ t₀ r t₀ j) = _
        rw [e1, up_self_b4]
      simp only [e2, e1, up_self_b4])
  exact swiglu_row_b4 z hd haa hc ha hind hinde hlam.ne'
    ((hA.inter (isOpen_nz_b4 fun j i => c i j)).inter (isOpen_nz_b4 fun j i => e i j))
    ⟨_, ⟨hA₁, hzc t₀⟩, hze t₀⟩ (fun x hx => hA0 x hx.1.1)
    (fun x hx j => nu_dot_ne_b4 z (hx.1.2 j)) (fun x hx j => nu_dot_ne_b4 z (hx.2 j))
    hQ ⟨_, hQ₁⟩ (fun x hx => hrow x hx.1.1)

/-- Helper: the count for one row of the output of a GeGLU block. -/
private theorem geglu_row_b4 (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty hid]
    {c e : Matrix d hid ℝ} {a : Matrix hid d ℝ} {a' : Matrix d hid ℝ} (haa : a' * a = 1)
    (hc : ∀ j, (fun i => c i j) ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0)
    (hinde : ∀ j, ∃ l i k, mn_b4 (fun i => e i j) (fun i => e i l) i k ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) {p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ}
    {A : Set (d → ℝ)} {Q : Set ((hid → ℝ) × (hid → ℝ))} {F₀ : (d → ℝ) → d → ℝ} (hA : IsOpen A)
    (hAn : A.Nonempty) (hA0 : ∀ x ∈ A, x ≠ 0)
    (hAc : ∀ x ∈ A, ∀ j, nu_b4 z x ⬝ᵥ (fun i => c i j) ≠ 0)
    (hAe : ∀ x ∈ A, ∀ j, nu_b4 z x ⬝ᵥ (fun i => e i j) ≠ 0) (hQ : IsOpen Q) (hQn : Q.Nonempty)
    (H : ∀ x ∈ A, ∀ r ∈ Q, Par_b4 z ((fun j =>
        (r.1 j + lam * (nu_b4 z x ⬝ᵥ fun i => c i j) * r.2 j)
            * (lam⁻¹ * gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) (nu_b4 z x))
            * (nu_b4 z x ⬝ᵥ fun i => e i j)
          + (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j
            * gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (nu_b4 z x)) ᵥ* a
        + lam • ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j * (nu_b4 z x ⬝ᵥ fun i => e i j))
          ᵥ* p.2.2)
        - F₀ ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j
          * (nu_b4 z x ⬝ᵥ fun i => e i j)) ᵥ* a))
      ((fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j * (nu_b4 z x ⬝ᵥ fun i => e i j)) ᵥ* a)) :
    Conc_b4 z lam c e a a' p := by
  have hdc : ∀ v : d → ℝ, Continuous fun n : d → ℝ => n ⬝ᵥ v := fun v => by
    unfold dotProduct; fun_prop
  -- `f` does not occur in the output, so `G_j = 0` on `A`, hence on the sphere
  have h1 : ∀ x ∈ A, ∀ j,
      gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) (nu_b4 z x) = 0 := by
    intro x hx j
    have e := kill_f_b4 z hd haa ha hlam hQ hQn (ω := p.2.2) (F₀ := F₀)
      (w := fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * (nu_b4 z x ⬝ᵥ fun i => e i j))
      (s := fun j => nu_b4 z x ⬝ᵥ fun i => c i j)
      (g := fun j => lam⁻¹ * gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j))
        (nu_b4 z x) * (nu_b4 z x ⬝ᵥ fun i => e i j))
      (m := fun j => (nu_b4 z x ⬝ᵥ fun i => c i j)
        * gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (nu_b4 z x))
      (fun j => mul_ne_zero (hAc x hx j) (hAe x hx j)) (hAc x hx) (fun r hr => by
        have e1 := H x hx r hr
        have e2 : (fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * r.1 j * (nu_b4 z x ⬝ᵥ fun i => e i j))
            = fun j => (nu_b4 z x ⬝ᵥ fun i => c i j) * (nu_b4 z x ⬝ᵥ fun i => e i j) * r.1 j :=
          funext fun j => mul_right_comm _ _ _
        rw [e2] at e1
        convert e1 using 4
        funext j
        ring) j
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (hAe x hx j))).resolve_left
      (inv_ne_zero hlam)
  have h2 : ∀ j n, Sph_b4 z n →
      gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) n = 0 := fun j n hn =>
    ext_sph_b4 z hd (fun x => analyticAt_gg_b4 z lam _ _ _ x) hA hAn hA0 (fun x hx => h1 x hx j) hn
  obtain ⟨hZ, hρ⟩ := sym_of_gg_b4 (ρ := Matrix.of fun i j => p.2.1 i (Sum.inl j)) hlam hc h2
  -- fix `f`, and take the outputs `u` of the hidden units as the free variables
  obtain ⟨x₁, hx₁⟩ := hAn
  obtain ⟨⟨P₁, f₁⟩, hr₁⟩ := hQn
  have hQ' : IsOpen ((fun P : hid → ℝ => (P, f₁)) ⁻¹' Q) :=
    hQ.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨A', V, hA', hAn', hAA, hV, hVn, hAV⟩ := reparam_b4 z hA hx₁ (hA0 _ hx₁) hQ'
    (r₀ := P₁) hr₁ (fun n j => (n ⬝ᵥ fun i => c i j) * (n ⬝ᵥ fun i => e i j))
    (fun j => (hdc _).mul (hdc _)) (fun j => mul_ne_zero (hAc _ hx₁ j) (hAe _ hx₁ j))
  -- the value columns and the write
  obtain ⟨hν, hω⟩ := values_row_b4 z hd haa ha hind hinde hZ (F₀ := F₀) (lam := lam) hA' hAn'
    (fun x hx => hA0 x (hAA hx)) (fun x hx => hAe x (hAA hx)) hV hVn fun x hx u hu => by
      have e1 := H x (hAA hx) _ (hAV x hx u hu)
      have hcn := hAc x (hAA hx)
      have hen := hAe x (hAA hx)
      have e2 : (fun j => (nu_b4 z x ⬝ᵥ fun i => c i j)
          * (u j / ((nu_b4 z x ⬝ᵥ fun i => c i j) * (nu_b4 z x ⬝ᵥ fun i => e i j)))
          * (nu_b4 z x ⬝ᵥ fun i => e i j)) = u := by
        funext j
        have := hcn j
        have := hen j
        field_simp
      rw [e2] at e1
      convert e1 using 4
      funext j
      rw [h1 x (hAA hx) j]
      have h3 := hcn j
      have h4 := hen j
      field_simp
      ring
  exact ⟨hZ, hρ, hν, hω⟩

/-- **The count for a GeGLU block:** `FreeCount` holds with `N = g + d_hidden`, if the value columns
are not all parallel. The derivative of GELU
at `λ z` is `P + λ z f`, with `P` and `f` in the place of `Φ(λ z)` and `φ(λ z)`. -/
theorem freeCount_geglu (z : Bool) (hd : 2 ≤ Fintype.card d) [Nonempty T] (c e : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (hc : ∀ j, (fun i => c i j) ≠ 0) (he : ∀ j, (fun i => e i j) ≠ 0)
    (her : 2 ≤ e.rank)
    (ha : ∀ j, a j ≠ 0) (har : a.rank = Fintype.card d) (lam : ℝ) (hlam : 0 < lam)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (W : Set (Matrix T hid ℝ × Matrix T hid ℝ)) (hW : IsOpen W)
    (hWn : W.Nonempty) (O : Set (Matrix T d ℝ))
    (hO : ∀ h ∈ B, ∀ y ∈ W, outGated c e a (chi0 z h) y.1 ∈ O) :
    FreeCount z B W (fun p => outGated c e a p.1 p.2.1)
      (fun p => dotGated c e a lam p.1 p.2.1
        (Matrix.of fun t j => p.2.1 t j + lam * (p.1 * c) t j * p.2.2 t j))
      O (symDim z d + Fintype.card hid) := by
  classical
  obtain ⟨a', haa⟩ := exists_left_inv_b4 har
  have hhn : Nonempty hid := card_hid_b4 hd har
  have hind : ∀ j, ∃ l i k, mn_b4 (a j) (a l) i k ≠ 0 := fun j => exists_ind_b4 (har ▸ hd) (ha j)
  have hinde : ∀ j, ∃ l i k, mn_b4 (fun i => e i j) (fun i => e i l) i k ≠ 0 := fun j =>
    exists_ind_b4 (M := eᵀ) (by rw [Matrix.rank_transpose]; exact her) (he j)
  refine gated_count_b4 z c e a a' hlam.ne' B hB0 W O (fun y => y.1)
    (fun p => Matrix.of fun t j => p.2.1 t j + lam * (p.1 * c) t j * p.2.2 t j)
    fun p U F hU hOU H => ?_
  -- a point where the output lies in `U`, and one row of the hidden state and of `P`, `f` near it
  obtain ⟨⟨P₀, f₀⟩, hy₀⟩ := hWn
  have hW' : IsOpen ((fun P : Matrix T hid ℝ => (P, f₀)) ⁻¹' W) :=
    hW.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨h₁, hh₁, hzc, hze, P₁, hP₁, hU₁⟩ := gated_point_b4 z haa hc he hB hBn hW' ⟨P₀, hy₀⟩
    (U := U) fun h hh P hP => hOU (hO h hh (P, f₀) hP)
  let t₀ : T := Classical.arbitrary T
  obtain ⟨A, Q, F₀, hA, hA₁, hA0, hQ, hQ₁, hrow⟩ := row_red_b4 (z := z) hB hB0 hW hU
    (out := fun p => outGated c e a p.1 p.2.1)
    (dotp := fun q => dotGated c e a lam q.1 q.2.1
      (Matrix.of fun t j => q.2.1 t j + lam * (q.1 * c) t j * q.2.2 t j)
      (tangent0 z p.1 q.1, p.2.1, p.2.2))
    H hh₁ (y₁ := (P₁, f₀)) hP₁ hU₁ t₀
    (fun r : (hid → ℝ) × (hid → ℝ) => (up_b4 P₁ t₀ r.1, up_b4 f₀ t₀ r.2))
    (((continuous_up_b4 P₁ t₀).comp continuous_fst).prodMk
      ((continuous_up_b4 f₀ t₀).comp continuous_snd)) (P₁ t₀, f₀ t₀)
    (by rw [up_eq_self_b4, up_eq_self_b4])
    (fun n r => (fun j => (n ⬝ᵥ fun i => c i j) * r.1 j * (n ⬝ᵥ fun i => e i j)) ᵥ* a)
    (fun n r => (fun j => (r.1 j + lam * (n ⬝ᵥ fun i => c i j) * r.2 j)
          * (lam⁻¹ * gg_b4 z lam p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) n)
          * (n ⬝ᵥ fun i => e i j)
        + (n ⬝ᵥ fun i => c i j) * r.1 j
          * gg_b4 z 1 p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) n) ᵥ* a
      + lam • ((fun j => (n ⬝ᵥ fun i => c i j) * r.1 j * (n ⬝ᵥ fun i => e i j)) ᵥ* p.2.2))
    (fun x r => outGated_up_b4 z c e a h₁ P₁ t₀ x r.1) (by unfold dotProduct; fun_prop)
    (fun x r => by
      have e1 : chi0 z (up_b4 h₁ t₀ x) t₀ = nu_b4 z x := by
        rw [chi0_update_b4, up_self_b4]
      refine (dotGated_row_b4 z c e a hlam.ne' _ _ _ p t₀).trans ?_
      have e2 : ∀ j, (Matrix.of fun t j => up_b4 P₁ t₀ r.1 t j
            + lam * (chi0 z (up_b4 h₁ t₀ x) * c) t j * up_b4 f₀ t₀ r.2 t j) t₀ j
          = r.1 j + lam * (nu_b4 z x ⬝ᵥ fun i => c i j) * r.2 j := by
        intro j
        show up_b4 P₁ t₀ r.1 t₀ j
            + lam * (chi0 z (up_b4 h₁ t₀ x) t₀ ⬝ᵥ fun i => c i j) * up_b4 f₀ t₀ r.2 t₀ j = _
        rw [e1, up_self_b4, up_self_b4]
      simp only [e2, e1, up_self_b4])
  exact geglu_row_b4 z hd haa hc ha hind hinde hlam.ne'
    ((hA.inter (isOpen_nz_b4 fun j i => c i j)).inter (isOpen_nz_b4 fun j i => e i j))
    ⟨_, ⟨hA₁, hzc t₀⟩, hze t₀⟩ (fun x hx => hA0 x hx.1.1)
    (fun x hx j => nu_dot_ne_b4 z (hx.1.2 j)) (fun x hx j => nu_dot_ne_b4 z (hx.2 j))
    hQ ⟨_, hQ₁⟩ (fun x hx => hrow x hx.1.1)


end Skips
