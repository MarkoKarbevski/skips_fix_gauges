import SkipsLean.EqualRows.StepRMS
import SkipsLean.PositionDepth.FreeFamiliesRMS
import SkipsLean.EqualRows.CountMlp
import SkipsLean.EqualRows.DataMlp
import SkipsLean.OneBlock.Common

/-!
# The data of `tanh` and GELU blocks for the step with `ε > 0`

Paper (dimension paper), Appendix D, the step for an MLP block, the case (+). The twin of
`EqualRows/DataMlp.lean`, which has the cases without normalization and `ε = 0`. The read columns
are multiplied by `λ`, and at the row `v` before the block all of them are positive at `N_ε(v)`.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### The pre-activations, and the directions that do not move them -/

section Count

variable {hid : Type} [Fintype hid]

omit [DecidableEq d] [Fintype hid] in
/-- Helper: the derivative `ñ (λ c) + n ρ` of the pre-activations at `n = N_ε(h)` along the
direction `(Z, ρ)`. -/
private noncomputable def pre_dmr (ε lam : ℝ) (c : Matrix d hid ℝ) (Z : Matrix d d ℝ)
    (ρ : Matrix d hid ℝ) (h : Matrix T d ℝ) : Matrix T hid ℝ :=
  tangentRMS Z (rmsNorm ε h) * (lam • c) + rmsNorm ε h * ρ

omit [DecidableEq d] in
/-- Helper: it is an analytic function of `h`. -/
private theorem analyticOnNhd_pre_dmr {ε : ℝ} (hε : 0 < ε) (lam : ℝ) (c : Matrix d hid ℝ)
    (Z : Matrix d d ℝ) (ρ : Matrix d hid ℝ) :
    AnalyticOnNhd ℝ (pre_dmr (T := T) ε lam c Z ρ) Set.univ := by
  have hn := analyticOnNhd_rmsNorm (T := T) (d := d) hε
  have hnZ : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => rmsNorm ε h * Z) Set.univ :=
    analyticOnNhd_mul_b7 hn analyticOnNhd_const
  have ht : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => tangentRMS Z (rmsNorm ε h)) Set.univ := by
    refine analyticOnNhd_of_entry_b7 fun t i => ?_
    show AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => (rmsNorm ε h * Z) t i
      - ((∑ l, (rmsNorm ε h * Z) t l * rmsNorm ε h t l) / (Fintype.card d : ℝ))
        * rmsNorm ε h t i) Set.univ
    exact (analyticOnNhd_entry_b7 hnZ t i).sub (((Finset.analyticOnNhd_fun_sum _ fun l _ =>
      (analyticOnNhd_entry_b7 hnZ t l).mul (analyticOnNhd_entry_b7 hn t l)).div_const).mul
        (analyticOnNhd_entry_b7 hn t i))
  exact (analyticOnNhd_mul_b7 ht analyticOnNhd_const).add
    (analyticOnNhd_mul_b7 hn analyticOnNhd_const)

omit [DecidableEq d] in
/-- Helper: if it is constant for `h` in a nonempty open set, it vanishes for all `h`: it is
constant everywhere, and it vanishes at `h = 0`. -/
private theorem pre_eq_zero_dmr {ε : ℝ} (hε : 0 < ε) {lam : ℝ} {c : Matrix d hid ℝ}
    {Z : Matrix d d ℝ} {ρ : Matrix d hid ℝ} {A : Set (Matrix T d ℝ)} (hA : IsOpen A)
    {h₁ : Matrix T d ℝ} (hh₁ : h₁ ∈ A)
    (H : ∀ h ∈ A, pre_dmr ε lam c Z ρ h = pre_dmr ε lam c Z ρ h₁) (h : Matrix T d ℝ) :
    pre_dmr ε lam c Z ρ h = 0 := by
  have h1 : ∀ h : Matrix T d ℝ, pre_dmr ε lam c Z ρ h = pre_dmr ε lam c Z ρ h₁ := fun h =>
    (analyticOnNhd_pre_dmr hε lam c Z ρ).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := pre_dmr ε lam c Z ρ h₁)) isPreconnected_univ (Set.mem_univ h₁)
      (by filter_upwards [hA.mem_nhds hh₁] with x hx using H x hx) (Set.mem_univ h)
  have h2 : rmsNorm ε (0 : Matrix T d ℝ) = 0 := by
    funext t
    show (Real.sqrt _)⁻¹ • (0 : d → ℝ) = 0
    exact smul_zero _
  have h3 : pre_dmr ε lam c Z ρ (0 : Matrix T d ℝ) = 0 := by
    have h4 : tangentRMS Z (0 : Matrix T d ℝ) = 0 := by
      funext t
      show ((0 : Matrix T d ℝ) * Z) t - _ • (0 : d → ℝ) = 0
      rw [Matrix.zero_mul, smul_zero, sub_zero]
      rfl
    rw [pre_dmr, h2, h4, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  rw [h1 h, ← h1 0, h3]

/-- Helper (the private lemma of `Depth/StepTanhRMS.lean`): a matrix `Z` with `⟨x Z, x⟩ = 0` for
every row `x` is antisymmetric. -/
private theorem mem_antisymmetric_dmr {Z : Matrix d d ℝ}
    (hq : ∀ x : d → ℝ, (x ᵥ* Z) ⬝ᵥ x = 0) : Z ∈ antisymmetric d := by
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

omit [Fintype T] [DecidableEq d] [Fintype hid] in
/-- Helper: where the pre-activations do not move, the terms of different degree in the row `x` of
the hidden state vanish one by one: with `X = λ ⟨x Z, c_j⟩ + ⟨x, ρ_j⟩`, the row `N_ε(x)` gives
`(‖x‖² / d + ε) X = λ (⟨x Z, x⟩ / d) ⟨x, c_j⟩`, and the row `N_ε(2 x)` gives the same with `ε / 4`
in the place of `ε`. -/
private theorem degrees_dmr [Nonempty T] {ε : ℝ} (hε : 0 < ε) {lam : ℝ} {c : Matrix d hid ℝ}
    {Z : Matrix d d ℝ} {ρ : Matrix d hid ℝ}
    (H : ∀ h : Matrix T d ℝ, pre_dmr ε lam c Z ρ h = 0) (x : d → ℝ) (j : hid) :
    lam * ((x ᵥ* Z) ⬝ᵥ fun i => c i j) + x ⬝ᵥ (fun i => ρ i j) = 0 ∧
      lam * ((x ᵥ* Z ⬝ᵥ x) / (Fintype.card d : ℝ)) * (x ⬝ᵥ fun i => c i j) = 0 := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have key : ∀ x : d → ℝ, (x ⬝ᵥ x / (Fintype.card d : ℝ) + ε)
      * (lam * ((x ᵥ* Z) ⬝ᵥ fun i => c i j) + x ⬝ᵥ fun i => ρ i j)
        = lam * ((x ᵥ* Z ⬝ᵥ x) / (Fintype.card d : ℝ)) * (x ⬝ᵥ fun i => c i j) := fun x => by
    have h0 : 0 < x ⬝ᵥ x / (Fintype.card d : ℝ) + ε :=
      add_pos_of_nonneg_of_pos (div_nonneg
        (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Nat.cast_nonneg _)) hε
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = (Real.sqrt (x ⬝ᵥ x / (Fintype.card d : ℝ) + ε))⁻¹ := ⟨_, rfl⟩
    have hσ0 : σ ≠ 0 := hσ ▸ inv_ne_zero (Real.sqrt_pos.2 h0).ne'
    have hσ2 : σ ^ 2 * (x ⬝ᵥ x / (Fintype.card d : ℝ) + ε) = 1 := by
      rw [hσ, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    have e : ((σ • x) ᵥ* Z - (((σ • x) ᵥ* Z ⬝ᵥ (σ • x)) / (Fintype.card d : ℝ)) • (σ • x))
        ⬝ᵥ (lam • fun i => c i j) + (σ • x) ⬝ᵥ (fun i => ρ i j) = 0 := by
      rw [hσ]
      exact congrFun (congrFun (H (rowsEq T x)) t) j
    simp only [Matrix.smul_vecMul, sub_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at e
    refine mul_left_cancel₀ hσ0 ?_
    linear_combination (x ⬝ᵥ x / (Fintype.card d : ℝ) + ε) * e
      + σ * lam * ((x ᵥ* Z ⬝ᵥ x) / (Fintype.card d : ℝ)) * (x ⬝ᵥ fun i => c i j) * hσ2
  have e1 := key x
  have e2 := key ((2 : ℝ) • x)
  simp only [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e2
  have e3 : lam * ((x ᵥ* Z) ⬝ᵥ fun i => c i j) + x ⬝ᵥ (fun i => ρ i j) = 0 := by
    refine (mul_eq_zero.1 (?_ : (6 * ε) * _ = 0)).resolve_left (by positivity)
    linear_combination 8 * e1 - e2
  exact ⟨e3, by rw [← e1, e3, mul_zero]⟩

omit [Fintype T] [Fintype hid] in
/-- Helper: **if the pre-activations do not move, `Z` is antisymmetric and `ρ = -λ Z c`.** -/
private theorem antisymmetric_of_pre_dmr [Nonempty T] [Nonempty hid] {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ} (hlam : lam ≠ 0) {c : Matrix d hid ℝ} (hc : ∀ j, (fun i => c i j) ≠ 0)
    {Z : Matrix d d ℝ} {ρ : Matrix d hid ℝ}
    (H : ∀ h : Matrix T d ℝ, pre_dmr ε lam c Z ρ h = 0) :
    Z ∈ antisymmetric d ∧ ρ = -(lam • (Z * c)) := by
  constructor
  · let j : hid := Classical.arbitrary hid
    have hcd : (Fintype.card d : ℝ) ≠ 0 := by
      obtain ⟨i, -⟩ := Function.ne_iff.1 (hc j)
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨i⟩).ne'
    have hcc : (fun i => c i j) ⬝ᵥ (fun i => c i j) ≠ 0 := fun h =>
      hc j (dotProduct_self_eq_zero.1 h)
    -- `⟨x Z, x⟩ = 0` where `⟨x, c_j⟩ ≠ 0`, and with `x + c_j` and `x - c_j` everywhere
    have h1 : ∀ x : d → ℝ, x ⬝ᵥ (fun i => c i j) ≠ 0 → x ᵥ* Z ⬝ᵥ x = 0 := fun x hx => by
      have e := ((mul_eq_zero.1 (degrees_dmr hε H x j).2).resolve_right hx)
      exact (div_eq_zero_iff.1 ((mul_eq_zero.1 e).resolve_left hlam)).resolve_right hcd
    refine mem_antisymmetric_dmr fun x => ?_
    by_cases hx : x ⬝ᵥ (fun i => c i j) = 0
    · have e1 := h1 (x + fun i => c i j) (by rw [add_dotProduct, hx, zero_add]; exact hcc)
      have e2 := h1 (x - fun i => c i j) (by
        rw [sub_dotProduct, hx, zero_sub]; exact neg_ne_zero.2 hcc)
      have e3 := h1 _ hcc
      simp only [Matrix.add_vecMul, Matrix.sub_vecMul, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub] at e1 e2
      linarith
    · exact h1 x hx
  · ext i j
    have h1 := (degrees_dmr hε H (Pi.single i 1) j).1
    rw [Matrix.single_one_vecMul, single_one_dotProduct] at h1
    have h2 : ρ i j = -(lam * (Z.row i ⬝ᵥ fun i => c i j)) := by linarith
    exact h2

/-! ### The write rows -/

omit [DecidableEq d] in
/-- Helper: `β = 0` if `∑_j (1 - y_{tj}²) β_{tj} a_j = 0` for all `y` in an open set, for write rows
`a_j ≠ 0`: the sum is a polynomial in `y`, and `y_{tj} = 0` and `y_{tj} = 1` give
`β_{tj} a_j = 0`. -/
private theorem eq_zero_of_tanh_dmr {a : Matrix hid d ℝ} (ha : ∀ j, a j ≠ 0)
    {Q : Set (Matrix T hid ℝ)} (hQ : IsOpen Q) (hQn : Q.Nonempty) {β : Matrix T hid ℝ}
    (H : ∀ y ∈ Q, (Matrix.of fun t j => (1 - y t j ^ 2) * β t j) * a = 0) : β = 0 := by
  classical
  obtain ⟨y₀, hy₀⟩ := hQn
  have hid' : AnalyticOnNhd ℝ (fun y : Matrix T hid ℝ => y) Set.univ := analyticOnNhd_id
  have h1 : AnalyticOnNhd ℝ (fun y : Matrix T hid ℝ =>
      (Matrix.of fun t j => (1 - y t j ^ 2) * β t j) * a) Set.univ :=
    analyticOnNhd_mul_b7 (analyticOnNhd_of_entry_b7 fun t j => (analyticOnNhd_const.sub
      ((analyticOnNhd_entry_b7 hid' t j).pow 2)).mul analyticOnNhd_const) analyticOnNhd_const
  have h2 : ∀ y : Matrix T hid ℝ, (Matrix.of fun t j => (1 - y t j ^ 2) * β t j) * a = 0 :=
    fun y => h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ y₀) (by filter_upwards [hQ.mem_nhds hy₀] with x hx using H x hx)
      (Set.mem_univ y)
  ext t j
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ha j)
  have e0 : ∑ l, (1 - (0 : ℝ) ^ 2) * β t l * a l i = 0 :=
    congrFun (congrFun (h2 (Matrix.of fun _ _ => 0)) t) i
  have e1 : ∑ l, (1 - (if l = j then (1 : ℝ) else 0) ^ 2) * β t l * a l i = 0 :=
    congrFun (congrFun (h2 (Matrix.of fun _ l => if l = j then 1 else 0)) t) i
  have e2 : ∑ l, (1 - (0 : ℝ) ^ 2) * β t l * a l i
      - ∑ l, (1 - (if l = j then (1 : ℝ) else 0) ^ 2) * β t l * a l i = β t j * a j i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]; ring
    · intro l _ hl
      rw [ite_eq_right hl]; ring
    · exact fun hj => absurd (Finset.mem_univ j) hj
  rw [e0, e1, sub_zero] at e2
  exact (mul_eq_zero.1 e2.symm).resolve_right hi

/-- Helper: **if `u ω` depends only on `u a`, for `u` in an open set, then `ω = a Z'` with
`Z' = a' ω`,** for a left inverse `a'` of the write `a`. -/
private theorem write_eq_dmr [Nonempty T] {a : Matrix hid d ℝ} {a' : Matrix d hid ℝ}
    (haa : a' * a = 1) {Q : Set (Matrix T hid ℝ)} (hQ : IsOpen Q) (hQn : Q.Nonempty)
    {ω : Matrix hid d ℝ} {F : Matrix T d ℝ → Matrix T d ℝ} (H : ∀ u ∈ Q, u * ω = F (u * a)) :
    a * (a' * ω) = ω := by
  classical
  -- a matrix `κ` with `κ a = 0` has `κ ω = 0`
  have h1 : ∀ κ : Matrix T hid ℝ, κ * a = 0 → κ * ω = 0 := fun κ hκ => by
    obtain ⟨u₀, hu₀⟩ := hQn
    have hc : Continuous fun s : ℝ => u₀ + s • κ := by fun_prop
    have h0 : ∀ᶠ s : ℝ in 𝓝 0, u₀ + s • κ ∈ Q :=
      hc.continuousAt.eventually_mem (hQ.mem_nhds (by
        rw [zero_smul, add_zero]
        exact hu₀))
    obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, u₀ + s • κ ∈ Q ∧ s ≠ 0 :=
      ((h0.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    have e1 := H _ hs
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hκ, smul_zero, add_zero,
      ← H _ hu₀, add_eq_left] at e1
    exact (smul_eq_zero.1 e1).resolve_left hs0
  obtain ⟨t⟩ := ‹Nonempty T›
  ext j i
  -- every row of `κ` is row `j` of `1 - a a'`
  have h2 := h1 (rowsEq T ((1 - a * a' : Matrix hid hid ℝ) j)) (by
    have h3 : (1 - a * a' : Matrix hid hid ℝ) * a = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, haa, Matrix.mul_one, Matrix.one_mul, sub_self]
    ext s k
    exact congrFun (congrFun h3 j) k)
  have h4 : ((1 - a * a' : Matrix hid hid ℝ) * ω) j i = 0 := congrFun (congrFun h2 t) i
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.sub_apply] at h4
  linarith

omit [Fintype T] in
/-- Helper: a left inverse of the write. -/
private theorem exists_left_inv_dmr {a : Matrix hid d ℝ} (har : a.rank = Fintype.card d) :
    ∃ a' : Matrix d hid ℝ, a' * a = 1 := by
  classical
  exact Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 har)

omit [DecidableEq d] in
/-- Helper: a write of rank `d ≥ 2` has a row. -/
private theorem nonempty_hid_dmr {a : Matrix hid d ℝ} (hd : 2 ≤ Fintype.card d)
    (har : a.rank = Fintype.card d) : Nonempty hid := by
  by_contra hcon
  rw [not_nonempty_iff] at hcon
  have h1 := Matrix.rank_le_card_height a
  have h2 : Fintype.card hid = 0 := Fintype.card_eq_zero
  omega

/-- Helper: the directions `(Z, -λ Z c, 0)` with an antisymmetric `Z`. -/
private noncomputable def symDir_dmr (lam : ℝ) (c : Matrix d hid ℝ) :
    Submodule ℝ (Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) :=
  (antisymmetric d).map
    ({ toFun := fun Z => (Z, -(lam • (Z * c)), 0)
       map_add' := fun Z Z' => by
        rw [Matrix.add_mul, smul_add, neg_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
       map_smul' := fun s Z => by
        rw [Matrix.smul_mul, smul_comm, RingHom.id_apply, Prod.smul_mk, Prod.smul_mk, smul_neg,
          smul_zero] } : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ)

omit [Fintype hid] in
/-- Helper: they form a space of dimension at most `d (d - 1) / 2`. -/
private theorem finrank_symDir_dmr (lam : ℝ) (c : Matrix d hid ℝ) :
    Module.finrank ℝ (symDir_dmr lam c) ≤ Fintype.card d * (Fintype.card d - 1) / 2 :=
  (Submodule.finrank_map_le _ _).trans finrank_antisymmetric.le

/-! ### The count -/

/-- Helper: **the count for a `tanh` block,** with `N = d (d - 1) / 2`. -/
private theorem freeCountRMS_tanh_dmr [Nonempty T] {ε : ℝ} (hε : 0 < ε)
    (hd : 2 ≤ Fintype.card d) {c : Matrix d hid ℝ} {a : Matrix hid d ℝ}
    (hc : ∀ j, (fun i => c i j) ≠ 0) (ha : ∀ j, a j ≠ 0) (har : a.rank = Fintype.card d) {lam : ℝ}
    (hlam : 0 < lam) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty)
    {W : Set (Matrix T hid ℝ)} (hW : IsOpen W) (hWn : W.Nonempty) {O : Set (Matrix T d ℝ)}
    (hO : ∀ y ∈ W, y * a ∈ O) :
    FreeCountRMS ε B W (fun p => p.2 * a) (dotTanh c a lam) O
      (Fintype.card d * (Fintype.card d - 1) / 2) := by
  obtain ⟨a', haa⟩ := exists_left_inv_dmr har
  have hhn : Nonempty hid := nonempty_hid_dmr hd har
  -- `Z' = a' ω`
  let Zp : (Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun p => a' * p.2.2
      map_add' := fun p q => Matrix.mul_add _ _ _
      map_smul' := fun s p => Matrix.mul_smul _ _ _ }
  refine ⟨Zp, symDir_dmr lam c, finrank_symDir_dmr lam c, fun p U F hU hOU H => ?_⟩
  obtain ⟨Z, ρ, ω⟩ := p
  -- the outputs `y` of the hidden units with `y a ∈ U` form a nonempty open set
  have hop : IsOpenMap fun y : Matrix T hid ℝ => y * a := by
    have h1 := isOpenMap_had_mul_b7 har (Z := (Matrix.of fun _ _ => 1 : Matrix T hid ℝ))
      (fun _ _ => one_ne_zero)
    have h2 : (fun y : Matrix T hid ℝ => had_b7 (Matrix.of fun _ _ => 1) y * a)
        = fun y => y * a := funext fun y => by
      have h3 : had_b7 (Matrix.of fun _ _ => 1) y = y := by
        ext t j
        exact one_mul _
      rw [h3]
    rwa [h2] at h1
  have hQ : IsOpen (W ∩ (fun y : Matrix T hid ℝ => y * a) ⁻¹' U) :=
    hW.inter (hU.preimage (by fun_prop))
  have hQn : (W ∩ (fun y : Matrix T hid ℝ => y * a) ⁻¹' U).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hWn
    obtain ⟨_, ⟨y, hy, rfl⟩, hyU⟩ :=
      mem_closure_iff.1 (hOU (hO y₀ hy₀)) _ (hop W hW) ⟨y₀, hy₀, rfl⟩
    exact ⟨y, hy, hyU⟩
  obtain ⟨h₁, hh₁⟩ := hBn
  have hE : ∀ h ∈ B, ∀ y ∈ W ∩ (fun y : Matrix T hid ℝ => y * a) ⁻¹' U,
      (Matrix.of fun t j => (1 - y t j ^ 2) * pre_dmr ε lam c Z ρ h t j) * a + y * ω
        = F (y * a) := fun h hh y hy => H h hh y hy.1 hy.2
  -- compare two hidden states at the same `y`: the pre-activations do not move
  have hG : ∀ h : Matrix T d ℝ, pre_dmr ε lam c Z ρ h = 0 :=
    pre_eq_zero_dmr hε hB hh₁ fun h hh => sub_eq_zero.1 (eq_zero_of_tanh_dmr ha hQ hQn
      fun y hy => by
        have e := (hE h hh y hy).trans (hE h₁ hh₁ y hy).symm
        rw [add_left_inj, ← sub_eq_zero, ← Matrix.sub_mul] at e
        refine Eq.trans (congrArg (fun M : Matrix T hid ℝ => M * a) ?_) e
        ext t j
        exact mul_sub _ _ _)
  have hG' : ∀ (h : Matrix T d ℝ) (y : Matrix T hid ℝ),
      (Matrix.of fun t j => (1 - y t j ^ 2) * pre_dmr ε lam c Z ρ h t j) = 0 := fun h y => by
    rw [hG h]
    ext t j
    exact mul_zero _
  obtain ⟨hZ, hρ⟩ := antisymmetric_of_pre_dmr hε hlam.ne' hc hG
  have hω : a * (a' * ω) = ω := write_eq_dmr haa hQ hQn (F := F) fun y hy => by
    have e := hE h₁ hh₁ y hy
    rwa [hG', Matrix.zero_mul, zero_add] at e
  refine ⟨fun h _ y _ => ?_, fun hp => ?_⟩
  · show (Matrix.of fun t j => (1 - y t j ^ 2) * pre_dmr ε lam c Z ρ h t j) * a + y * ω
      = y * a * (a' * ω)
    rw [hG', Matrix.zero_mul, zero_add, Matrix.mul_assoc, hω]
  · have hp' : a' * ω = 0 := hp
    rw [hp', Matrix.mul_zero] at hω
    exact ⟨Z, hZ, by rw [hρ, ← hω]; rfl⟩

/-- Helper: **the count for a GELU block,** with `N = d (d - 1) / 2`, for hidden states at which no
hidden unit reads `0`. -/
private theorem freeCountRMS_gelu_dmr [Nonempty T] {ε : ℝ} (hε : 0 < ε)
    (hd : 2 ≤ Fintype.card d) {c : Matrix d hid ℝ} {a : Matrix hid d ℝ}
    (hc : ∀ j, (fun i => c i j) ≠ 0) (ha : ∀ j, a j ≠ 0) (har : a.rank = Fintype.card d) {lam : ℝ}
    (hlam : 0 < lam) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty)
    (hBz : ∀ h ∈ B, ∀ t j, (rmsNorm ε h * c) t j ≠ 0) {W : Set (Matrix T hid ℝ × Matrix T hid ℝ)}
    (hW : IsOpen W) (hWn : W.Nonempty) {O : Set (Matrix T d ℝ)}
    (hO : ∀ h ∈ B, ∀ y ∈ W, scaledUnits c (rmsNorm ε h) y.1 * a ∈ O) :
    FreeCountRMS ε B W (fun p => scaledUnits c p.1 p.2.1 * a) (dotGelu c a lam) O
      (Fintype.card d * (Fintype.card d - 1) / 2) := by
  classical
  obtain ⟨a', haa⟩ := exists_left_inv_dmr har
  have hhn : Nonempty hid := nonempty_hid_dmr hd har
  -- `Z' = λ a' ω`
  let Zp : (Matrix d d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun p => a' * (lam • p.2.2)
      map_add' := fun p q => by
        rw [Prod.snd_add, Prod.snd_add, smul_add, Matrix.mul_add]
      map_smul' := fun s p => by
        rw [Prod.smul_snd, Prod.smul_snd, smul_comm, Matrix.mul_smul]; rfl }
  refine ⟨Zp, symDir_dmr lam c, finrank_symDir_dmr lam c, fun p U F hU hOU H => ?_⟩
  obtain ⟨Z, ρ, ω⟩ := p
  -- the derivative of the output, with the derivative `G` of the pre-activations
  have hdot : ∀ (h : Matrix T d ℝ) (y : Matrix T hid ℝ × Matrix T hid ℝ),
      dotGelu c a lam (rmsNorm ε h, y) (tangentRMS Z (rmsNorm ε h), ρ, ω)
        = (Matrix.of fun t j => (y.1 t j + lam * (rmsNorm ε h * c) t j * y.2 t j)
            * (lam⁻¹ * pre_dmr ε lam c Z ρ h t j)) * a
          + scaledUnits c (rmsNorm ε h) y.1 * (lam • ω) := fun h y => by
    rw [Matrix.mul_smul]
    refine congrArg (fun M : Matrix T hid ℝ => M * a + lam • _) ?_
    ext t j
    show _ * ((tangentRMS Z (rmsNorm ε h) * c) t j + lam⁻¹ * (rmsNorm ε h * ρ) t j)
      = _ * (lam⁻¹ * ((tangentRMS Z (rmsNorm ε h) * (lam • c)) t j + (rmsNorm ε h * ρ) t j))
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_add lam⁻¹,
      inv_mul_cancel_left₀ hlam.ne']
  -- a point where the output lies in `U`
  obtain ⟨h₁, hh₁⟩ := hBn
  obtain ⟨P₁, f₁, hy₁, hU₁⟩ : ∃ P₁ f₁, (P₁, f₁) ∈ W ∧
      scaledUnits c (rmsNorm ε h₁) P₁ * a ∈ U := by
    obtain ⟨y₀, hy₀⟩ := hWn
    have hop := isOpenMap_had_mul_b7 har (hBz h₁ hh₁) _ (isOpenMap_fst W hW)
    obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hyU⟩ :=
      mem_closure_iff.1 (hOU (hO h₁ hh₁ y₀ hy₀)) _ hop ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
    exact ⟨y.1, y.2, hy, hyU⟩
  -- it lies in `U` for all `h` near `h₁`
  have hcont : Continuous fun h : Matrix T d ℝ => scaledUnits c (rmsNorm ε h) P₁ * a := by
    have h1 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => rmsNorm ε h * c) Set.univ :=
      analyticOnNhd_mul_b7 (analyticOnNhd_rmsNorm hε) analyticOnNhd_const
    have h2 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => scaledUnits c (rmsNorm ε h) P₁ * a)
        Set.univ := analyticOnNhd_mul_b7 (analyticOnNhd_had_b7 h1 analyticOnNhd_const)
      analyticOnNhd_const
    exact continuousOn_univ.1 h2.continuousOn
  -- `f` does not occur in the output, so its coefficient `z G` in the derivative vanishes
  have hG0 : ∀ h ∈ B ∩ (fun h : Matrix T d ℝ => scaledUnits c (rmsNorm ε h) P₁ * a) ⁻¹' U,
      pre_dmr ε lam c Z ρ h = 0 := fun h hh => by
    ext t j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ha j)
    have hcs : Continuous fun s : ℝ => (P₁, f₁ + s • Matrix.single t j (1 : ℝ)) := by fun_prop
    have h0 : ∀ᶠ s : ℝ in 𝓝 0, (P₁, f₁ + s • Matrix.single t j (1 : ℝ)) ∈ W :=
      hcs.continuousAt.eventually_mem (hW.mem_nhds (by
        rw [zero_smul, add_zero]
        exact hy₁))
    obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, (P₁, f₁ + s • Matrix.single t j (1 : ℝ)) ∈ W ∧ s ≠ 0 :=
      ((h0.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    have e := (H h hh.1 _ hs hh.2).trans (H h hh.1 _ hy₁ hh.2).symm
    rw [hdot, hdot, add_left_inj, ← sub_eq_zero] at e
    have e1 : ∑ l, (P₁ t l + lam * (rmsNorm ε h * c) t l
          * (f₁ t l + s * Matrix.single t j (1 : ℝ) t l))
            * (lam⁻¹ * pre_dmr ε lam c Z ρ h t l) * a l i
        - ∑ l, (P₁ t l + lam * (rmsNorm ε h * c) t l * f₁ t l)
          * (lam⁻¹ * pre_dmr ε lam c Z ρ h t l) * a l i = 0 := congrFun (congrFun e t) i
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j] at e1
    · rw [Matrix.single_apply_same] at e1
      have h2 := hBz h hh.1 t j
      have h3 : (rmsNorm ε h * c) t j * s * a j i * (lam * lam⁻¹)
          * pre_dmr ε lam c Z ρ h t j = 0 := by
        linear_combination e1
      rw [mul_inv_cancel₀ hlam.ne', mul_one] at h3
      exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (mul_ne_zero h2 hs0) hi)
    · intro l _ hl
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hl h.2.symm)]
      ring
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have hG : ∀ h : Matrix T d ℝ, pre_dmr ε lam c Z ρ h = 0 :=
    pre_eq_zero_dmr hε (hB.inter (hU.preimage hcont)) ⟨hh₁, hU₁⟩ fun h hh => by
      rw [hG0 h hh, hG0 h₁ ⟨hh₁, hU₁⟩]
  have hG' : ∀ (h : Matrix T d ℝ) (y : Matrix T hid ℝ × Matrix T hid ℝ),
      (Matrix.of fun t j => (y.1 t j + lam * (rmsNorm ε h * c) t j * y.2 t j)
        * (lam⁻¹ * pre_dmr ε lam c Z ρ h t j)) = 0 := fun h y => by
    rw [hG h]
    ext t j
    show _ * (lam⁻¹ * (0 : ℝ)) = 0
    rw [mul_zero, mul_zero]
  obtain ⟨hZ, hρ⟩ := antisymmetric_of_pre_dmr hε hlam.ne' hc hG
  -- the outputs `u = z ⊙ P` of the hidden units at `h₁` range over an open set
  have hω : a * (a' * (lam • ω)) = lam • ω := by
    have hdiv : ∀ u : Matrix T hid ℝ, scaledUnits c (rmsNorm ε h₁)
        (Matrix.of fun t j => u t j / (rmsNorm ε h₁ * c) t j) = u := fun u => by
      ext t j
      exact mul_div_cancel₀ _ (hBz h₁ hh₁ t j)
    have hcu : Continuous fun u : Matrix T hid ℝ =>
        ((Matrix.of fun t j => u t j / (rmsNorm ε h₁ * c) t j, f₁) :
          Matrix T hid ℝ × Matrix T hid ℝ) :=
      (continuous_matrix fun t j => (continuous_id.matrix_elem t j).div_const _).prodMk
        continuous_const
    refine write_eq_dmr haa (F := F) ((hW.preimage hcu).inter
      (hU.preimage (by fun_prop : Continuous fun u : Matrix T hid ℝ => u * a)))
      ⟨scaledUnits c (rmsNorm ε h₁) P₁, ?_, hU₁⟩ fun u hu => ?_
    · have h1 : (Matrix.of fun t j => scaledUnits c (rmsNorm ε h₁) P₁ t j
          / (rmsNorm ε h₁ * c) t j) = P₁ := by
        ext t j
        exact mul_div_cancel_left₀ _ (hBz h₁ hh₁ t j)
      show ((Matrix.of fun t j => scaledUnits c (rmsNorm ε h₁) P₁ t j
          / (rmsNorm ε h₁ * c) t j, f₁) : Matrix T hid ℝ × Matrix T hid ℝ) ∈ W
      rw [h1]
      exact hy₁
    · obtain ⟨P, hP⟩ : ∃ P : Matrix T hid ℝ,
        P = Matrix.of fun t j => u t j / (rmsNorm ε h₁ * c) t j := ⟨_, rfl⟩
      have hPu : scaledUnits c (rmsNorm ε h₁) P = u := hP ▸ hdiv u
      have hPW : (P, f₁) ∈ W := hP ▸ hu.1
      have hPU : scaledUnits c (rmsNorm ε h₁) P * a ∈ U := hPu.symm ▸ hu.2
      have e : dotGelu c a lam (rmsNorm ε h₁, P, f₁) (tangentRMS Z (rmsNorm ε h₁), ρ, ω)
          = F (scaledUnits c (rmsNorm ε h₁) P * a) := H h₁ hh₁ (P, f₁) hPW hPU
      rw [hdot, hG', Matrix.zero_mul, zero_add] at e
      exact hPu ▸ e
  refine ⟨fun h _ y _ => ?_, fun hp => ?_⟩
  · show _ = scaledUnits c (rmsNorm ε h) y.1 * a * (a' * (lam • ω))
    rw [hdot, hG', Matrix.zero_mul, zero_add, Matrix.mul_assoc, hω]
  · have hp' : a' * (lam • ω) = 0 := hp
    rw [hp', Matrix.mul_zero] at hω
    have hω0 : ω = 0 := (smul_eq_zero.1 hω.symm).resolve_left hlam.ne'
    exact ⟨Z, hZ, by rw [hρ, hω0]; rfl⟩

end Count

/-! ### The data of the step for a block with hidden units -/

omit [Fintype T] [DecidableEq d] in
/-- Helper: `FreeCountRMS` does not depend on the names of the columns of the read and of the rows
of the write. -/
private theorem freeCountRMS_reindex_dmr {ε : ℝ} {r w r' w' : Type} [Fintype r] [Fintype w]
    [Fintype r'] [Fintype w'] (er : r' ≃ r) (ew : w' ≃ w) {Y : Type*} {B : Set (Matrix T d ℝ)}
    {W : Set Y} {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ → Matrix T d ℝ}
    {O : Set (Matrix T d ℝ)} {N : ℕ} (h : FreeCountRMS ε B W out dotl O N) :
    FreeCountRMS ε B W out (fun p q => dotl p (reindex_b7 er ew q)) O N := by
  obtain ⟨Zp, K, hK, H⟩ := h
  refine ⟨Zp ∘ₗ reindex_b7 er ew, K.comap (reindex_b7 er ew), ?_,
    fun p U F hU hOU hF => H (reindex_b7 er ew p) U F hU hOU hF⟩
  let l : K.comap (reindex_b7 (T := d) (d := d) er ew) →ₗ[ℝ] K :=
    ((reindex_b7 er ew) ∘ₗ Submodule.subtype _).codRestrict K fun p => p.2
  refine (LinearMap.finrank_le_finrank_of_injective (f := l) fun p q e => ?_).trans hK
  exact Subtype.ext (reindex_injective_b7 er ew (congrArg Subtype.val e))

omit [DecidableEq d] in
/-- Helper: **the data of the step for a block with hidden units, for `ε > 0`,** in the names of the
hidden units (the twin of `nonempty_blockData_of_units_b7`): `v` is the row of the hidden state
before the block, `v₀ = N_ε(v)`, the read columns `c_j` have `v₀ c_j > 0`, and the free variables
tend to `y₀`, where the output is `1 v'`. -/
private theorem nonempty_blockDataRMS_of_units_dmr {A : Arch T d L} {k : Fin L} {ε : ℝ}
    (hε : 0 < ε) {hid r w : Type} [Fintype hid] [Fintype r] [Fintype w] (er : A.r k ≃ r)
    (ew : A.w k ≃ w) {f : Matrix T r ℝ → Matrix T w ℝ} (hfa : AnalyticOnNhd ℝ f Set.univ)
    (hf : ∀ M, A.f k M = (f (M.submatrix id er.symm)).submatrix id ew) {Y : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (y₀ : Y) {v v₀ v' : d → ℝ}
    (hv0 : v ≠ 0) (hv : rmsRow ε v = v₀) {c : Matrix d hid ℝ} (hc : ∀ j, 0 < (v₀ ᵥ* c) j)
    {O : Set (Matrix T d ℝ)} (hO : O ∈ 𝓝 (rowsEq T v')) {N : ℕ}
    (R : ℝ → Matrix d r ℝ) (V : ℝ → Matrix w d ℝ) (wf : ℝ → Matrix T d ℝ → Y)
    {out : Matrix T d ℝ × Y → Matrix T d ℝ} (hout : AnalyticOnNhd ℝ out Set.univ)
    (hout0 : out (rowsEq T v₀, y₀) = rowsEq T v') (S : Finset ℤ)
    (dot : ℤ → Matrix T d ℝ × Y →
      (Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ) →L[ℝ] Matrix T d ℝ)
    (hdot : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun p => dot a p q) Set.univ)
    (out_eq : ∀ lam : ℝ, 0 < lam → ∀ n, f (n * R lam) * V lam = out (n, wf lam n))
    (dot_eq : ∀ lam : ℝ, 0 < lam → ∀ n q t i, HasDerivAt (fun τ : ℝ =>
      (f ((n + τ • q.1) * (R lam + τ • q.2.1)) * (V lam + τ • q.2.2)) t i)
        ((∑ a ∈ S, lam ^ a • dot a (n, wf lam n)) q t i) 0)
    (hfree : ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) → ∀ δ : ℝ, 0 < δ →
      (∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * c) t j) → ∀ W : Set Y, IsOpen W → IsPreconnected W →
        y₀ ∈ W → FreeFamily B W fun lam h => wf lam (rmsNorm ε h))
    (hopen : ∀ W : Set Y, IsOpen W → IsOpen ((fun y => out (rowsEq T v₀, y)) '' W))
    (hinj : ∀ W : Set Y, IsOpen W → y₀ ∈ W → ∃ lam : ℝ, 0 < lam ∧ ∃ y ∈ W, ∀ X : Matrix T d ℝ,
      (∑ a ∈ S, lam ^ a • dot a (rowsEq T v₀, y)) (X, 0, 0) = 0 → X = 0)
    (hcount : ∀ (B : Set (Matrix T d ℝ)) (W : Set Y), IsOpen B → B.Nonempty →
      (∀ h ∈ B, ∀ t j, 0 < (rmsNorm ε h * c) t j) → IsOpen W → W.Nonempty →
      (∀ h ∈ B, ∀ y ∈ W, out (rmsNorm ε h, y) ∈ O) → ∃ lam : ℝ, 0 < lam ∧
        FreeCountRMS ε B W out (fun p q => (∑ a ∈ S, lam ^ a • dot a p) q) O N) :
    Nonempty (BlockDataRMS A k ε N O) := by
  classical
  have hχv : rmsNorm ε (rowsEq T v) = rowsEq T v₀ := by
    funext t
    exact hv
  have hχc : ContinuousAt (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) (rowsEq T v) :=
    (analyticOnNhd_rmsNorm hε _ (Set.mem_univ _)).continuousAt
  -- a lower bound `δ` of the numbers `v₀ c_j`
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ < (v₀ ᵥ* c) j := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < (v₀ ᵥ* c) j :=
      eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hc j))
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  -- near `1 v` no row vanishes, and the entries of `N_ε(h) c` are at least `δ`
  have hN1 : ∀ᶠ h in 𝓝 (rowsEq T v), ∀ t, h t ≠ 0 := eventually_all.2 fun t =>
    (continuous_apply t).continuousAt.eventually_ne (y := (0 : d → ℝ)) hv0
  have hN2 : ∀ᶠ h in 𝓝 (rowsEq T v), ∀ t j, δ ≤ (rmsNorm ε h * c) t j := by
    refine eventually_all.2 fun t => eventually_all.2 fun j => ?_
    have h1 : Continuous fun n : Matrix T d ℝ => (n * c) t j := by
      show Continuous fun n : Matrix T d ℝ => ∑ i, n t i * c i j
      fun_prop
    have h2 : ContinuousAt (fun h => (rmsNorm ε h * c) t j) (rowsEq T v) :=
      ContinuousAt.comp (f := rmsNorm ε) (g := fun n : Matrix T d ℝ => (n * c) t j)
        h1.continuousAt hχc
    have h3 : δ < (rmsNorm ε (rowsEq T v) * c) t j := by rw [hχv]; exact hδc j
    exact (h2.eventually (lt_mem_nhds h3)).mono fun h hh => hh.le
  -- the outputs lie in `O` near `(1 v, y₀)`
  have hN3 : ∀ᶠ p : Matrix T d ℝ × Y in 𝓝 (rowsEq T v) ×ˢ 𝓝 y₀,
      out (rmsNorm ε p.1, p.2) ∈ O := by
    have h1 : Tendsto (fun p : Matrix T d ℝ × Y => (rmsNorm ε p.1, p.2))
        (𝓝 (rowsEq T v) ×ˢ 𝓝 y₀) (𝓝 (rowsEq T v₀, y₀)) := by
      rw [nhds_prod_eq]
      have h2 := hχc.tendsto
      rw [hχv] at h2
      exact h2.prodMap tendsto_id
    have h3 := (hout (rowsEq T v₀, y₀) (Set.mem_univ _)).continuousAt.tendsto
    rw [hout0] at h3
    exact (h3.comp h1).eventually hO
  obtain ⟨P1, hP1, P2, hP2, hP⟩ := eventually_prod_iff.1 hN3
  obtain ⟨ρ₁, hρ₁, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((hN1.and hN2).and hP1)
  obtain ⟨ρ₂, hρ₂, hW⟩ := Metric.eventually_nhds_iff_ball.1 hP2
  have hBv : rowsEq T v ∈ Metric.ball (rowsEq T v) ρ₁ := Metric.mem_ball_self hρ₁
  have hWy : y₀ ∈ Metric.ball y₀ ρ₂ := Metric.mem_ball_self hρ₂
  have hBc : IsPreconnected (Metric.ball (rowsEq T v) ρ₁) := (convex_ball _ _).isPreconnected
  have hWc : IsPreconnected (Metric.ball y₀ ρ₂) := (convex_ball _ _).isPreconnected
  have hmem : ∀ h ∈ Metric.ball (rowsEq T v) ρ₁, ∀ y ∈ Metric.ball y₀ ρ₂,
      out (rmsNorm ε h, y) ∈ O := fun h hh y hy => hP (hB h hh).2 (hW y hy)
  -- the names of the columns of the read and of the rows of the write
  let e : (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ]
      Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ := LinearMap.toContinuousLinearMap
    (reindex_b7 er ew)
  have hmul : ∀ q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ,
      A.f k (q.1 * q.2.1) * q.2.2 = f ((e q).1 * (e q).2.1) * (e q).2.2 := fun q => by
    rw [hf]
    have h1 : q.2.2 = (e q).2.2.submatrix ew id := by
      ext j i
      show q.2.2 j i = q.2.2 (ew.symm (ew j)) i
      rw [Equiv.symm_apply_apply]
    rw [h1, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rfl
  have heR : ∀ (n : Matrix T d ℝ) lam, e (n, (R lam).submatrix id er, (V lam).submatrix ew id)
      = (n, R lam, V lam) := fun n lam => by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i j
      show R lam i (er (er.symm j)) = R lam i j
      rw [Equiv.apply_symm_apply]
    · ext j i
      show V lam (ew (ew.symm j)) i = V lam j i
      rw [Equiv.apply_symm_apply]
  have hsum : ∀ (lam : ℝ) p q, (∑ a ∈ S, lam ^ a • (dot a p).comp e) q
      = (∑ a ∈ S, lam ^ a • dot a p) (e q) := fun lam p q => by
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
  obtain ⟨lam₁, hlam₁, hcnt⟩ := hcount _ _ Metric.isOpen_ball ⟨_, hBv⟩
    (fun h hh t j => hδ.trans_le ((hB h hh).1.2 t j)) Metric.isOpen_ball ⟨_, hWy⟩ hmem
  obtain ⟨lam₂, hlam₂, y₂, hy₂, hinj₂⟩ := hinj _ Metric.isOpen_ball hWy
  exact ⟨{
    Y := Y
    v := v
    B := Metric.ball (rowsEq T v) ρ₁
    isOpen_B := Metric.isOpen_ball
    isPreconnected_B := hBc
    mem_B := hBv
    ne_zero_B := fun h hh => (hB h hh).1.1
    W := Metric.ball y₀ ρ₂
    isOpen_W := Metric.isOpen_ball
    isPreconnected_W := hWc
    nonempty_W := ⟨_, hWy⟩
    R := fun lam => (R lam).submatrix id er
    V := fun lam => (V lam).submatrix ew id
    wf := fun lam h => wf lam (rmsNorm ε h)
    isFree := hfree _ Metric.isOpen_ball (fun h hh => (hB h hh).1.1) δ hδ
      (fun h hh => (hB h hh).1.2) _ Metric.isOpen_ball hWc hWy
    out := out
    analytic_out := hout
    S := S
    dot := fun a p => (dot a p).comp e
    analytic_dot := fun a ha q => hdot a ha (e q)
    out_eq := by
      filter_upwards [eventually_gt_atTop 0] with lam hlam h _
      rw [← out_eq lam hlam]
      have h1 := hmul (rmsNorm ε h, (R lam).submatrix id er, (V lam).submatrix ew id)
      rw [heR] at h1
      exact h1
    dot_eq := by
      filter_upwards [eventually_gt_atTop 0] with lam hlam h _
      refine ContinuousLinearMap.ext fun q => ?_
      refine Eq.trans ?_ (hsum lam _ q).symm
      have h1 := fderiv_block_b7 hfa (rmsNorm ε h, R lam, V lam) (e q) _
        (dot_eq lam hlam (rmsNorm ε h) (e q))
      have h2 : DifferentiableAt ℝ (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ =>
          f (q.1 * q.2.1) * q.2.2)
          (e (rmsNorm ε h, (R lam).submatrix id er, (V lam).submatrix ew id)) := by
        rw [heR]
        exact h1.1
      have h3 := h2.hasFDerivAt.comp _ e.hasFDerivAt
      have h4 : (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
          A.f k (q.1 * q.2.1) * q.2.2) = (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ =>
          f (q.1 * q.2.1) * q.2.2) ∘ e := funext hmul
      rw [h4]
      refine (DFunLike.congr_fun h3.fderiv q).trans (Eq.trans ?_ h1.2)
      show fderiv ℝ _ (e _) (e q) = _
      rw [heR]
    out_mem := hmem
    out_open := by
      refine ((Set.Nonempty.image (fun y => out (rowsEq T v₀, y)) ⟨_, hWy⟩).mono
        (interior_maximal ?_ (hopen _ Metric.isOpen_ball)))
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hBv, y, hy, by rw [hχv]⟩
    injective := by
      -- the derivative of `N_ε` is injective for `ε > 0`
      refine ⟨lam₂, hlam₂, _, hBv, y₂, hy₂, fun u hu => ?_⟩
      rw [hsum, hχv] at hu
      exact (injective_iff_map_eq_zero _).1 (injective_fderiv_rmsNorm hε _) u (hinj₂ _ hu)
    count := by
      refine ⟨lam₁, hlam₁, ?_⟩
      have h1 := freeCountRMS_reindex_dmr er ew hcnt
      have h2 : (fun p q => (∑ a ∈ S, lam₁ ^ a • (dot a p).comp e) q)
          = fun p q => (∑ a ∈ S, lam₁ ^ a • dot a p) (reindex_b7 er ew q) :=
        funext fun p => funext fun q => hsum lam₁ p q
      rw [h2]
      exact h1 }⟩

/-! ### The two theorems -/

omit [DecidableEq d] in
/-- Helper: the row `v₀ = N_ε(1)` is a positive multiple of `1`. -/
private theorem exists_row_dmr [Nonempty d] {ε : ℝ} (hε : 0 < ε) :
    ∃ v₀ : d → ℝ, rmsRow ε 1 = v₀ ∧ ∀ i, 0 < v₀ i := by
  refine ⟨_, rfl, fun i => mul_pos (inv_pos.2 (Real.sqrt_pos.2 ?_)) one_pos⟩
  exact add_pos_of_nonneg_of_pos (div_nonneg
    (Finset.sum_nonneg fun i _ => mul_self_nonneg ((1 : d → ℝ) i)) (Nat.cast_nonneg _)) hε

omit [Fintype T] in
/-- Helper: the derivative of the block in the hidden state is injective: for numbers `p_j > 0`
and `q_j ≥ 0`, if `∑_j (p_j x_{π j} + q_j ∑ x) a_j = 0` for every row `x` of `X`, then `X = 0`. -/
private theorem eq_zero_of_mul_writeRow_dmr {hid : Type} [Fintype hid] {π : hid → d}
    (hπ : Function.Surjective π) (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) {ω p q : hid → ℝ}
    (hω : ∀ j, 0 < ω j) (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 ≤ q j) {X : Matrix T d ℝ}
    {M : Matrix T hid ℝ} (hM : ∀ t j, M t j = p j * X t (π j) + q j * ∑ i, X t i)
    (h : M * writeRow_b7 π A₀ ω = 0) : X = 0 := by
  funext t
  refine eq_zero_of_writeRow_b7 hπ A₀ (r := fun _ => 1) (s := 0) hω hp hq (fun _ => one_pos) ?_
    (Or.inr rfl)
  rw [zero_smul, ← funext (hM t)]
  exact congrFun h t

/-- **`tanh` blocks have `BlockDataRMS`,** for the number `d (d - 1) / 2`. -/
theorem nonempty_blockDataRMS_tanh [Nonempty T] {A : Arch T d L} {k : Fin L} {ε : ℝ} (hε : 0 < ε)
    (hid : Type) [Fintype hid] (hb : IsMlpBlock A k Real.tanh hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockDataRMS A k ε (Fintype.card d * (Fintype.card d - 1) / 2) O) := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights: `v = 1`, `v₀ = N_ε(v)`, `c_j = e_{π j} + μ_j 1`, and `a_j` with `∑ a_j = v'`
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hW
  obtain ⟨π, hπ⟩ : ∃ π : hid → d, Function.Surjective π :=
    ⟨_, Function.invFun_surjective ι.injective⟩
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu_b7 hid
  obtain ⟨A₀, hA₀⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (one_ne_zero : (1 : d → ℝ) ≠ 0) hv'
  obtain ⟨c, hcdef⟩ : ∃ c, c = readCol_b7 π μ := ⟨_, rfl⟩
  have hω : ∀ j : hid, (0 : ℝ) < (fun _ => 1) j := fun _ => one_pos
  obtain ⟨a, hadef⟩ : ∃ a, a = writeRow_b7 π A₀ (fun _ => 1) := ⟨_, rfl⟩
  have har : a.rank = Fintype.card d := hadef ▸ rank_writeRow_b7 hπ A₀ hω
  have ha0 : ∀ j, a j ≠ 0 := hadef ▸ writeRow_ne_zero_b7 π A₀ hω
  obtain ⟨v₀, hv₀, hv₀0⟩ := exists_row_dmr (d := d) hε
  have hc : ∀ j, 0 < (v₀ ᵥ* c) j := fun j => by
    rw [hcdef, vecMul_readCol_b7]
    exact add_pos (hv₀0 _) (mul_pos (hμ0 j) (Finset.sum_pos (fun i _ => hv₀0 i)
      Finset.univ_nonempty))
  have hc0 : ∀ j, (fun i => c i j) ≠ 0 := fun j h => by
    have h1 : (v₀ ᵥ* c) j = v₀ ⬝ᵥ fun i => c i j := rfl
    have h2 := hc j
    rw [h1, h, dotProduct_zero] at h2
    exact lt_irrefl _ h2
  -- the derivative of the output, `λ (1 - y²) (u c) a + ((1 - y²) (n ρ) a + y ω)`
  let M₁ : Matrix T d ℝ × Matrix T hid ℝ → Matrix T hid ℝ := fun p =>
    Matrix.of fun t j => 1 - p.2 t j ^ 2
  let dot : ℤ → Matrix T d ℝ × Matrix T hid ℝ →
      (Matrix T d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ := fun b p =>
    laurent_b7 0 (pieceR_b7 (M₁ p) p.1 id a + pieceW_b7 p.2) (pieceX_b7 (M₁ p) c a) b
  have hdotE : ∀ lam : ℝ, 0 < lam → ∀ p q, (∑ b ∈ ({-1, 0, 1} : Finset ℤ), lam ^ b • dot b p) q
      = dotTanh c a lam p q := fun lam _ p q => by
    refine (sum_laurent_b7 _ _ _ lam q).trans ?_
    ext t i
    show lam⁻¹ * 0 + ((∑ j, (1 - p.2 t j ^ 2) * (p.1 * q.2.1) t j * a j i) + (p.2 * q.2.2) t i)
      + lam * ∑ j, (1 - p.2 t j ^ 2) * (q.1 * c) t j * a j i
      = (∑ j, (1 - p.2 t j ^ 2) * ((q.1 * (lam • c)) t j + (p.1 * q.2.1) t j) * a j i)
        + (p.2 * q.2.2) t i
    have h1 : ∑ j, (1 - p.2 t j ^ 2) * ((q.1 * (lam • c)) t j + (p.1 * q.2.1) t j) * a j i
        = lam * (∑ j, (1 - p.2 t j ^ 2) * (q.1 * c) t j * a j i)
          + ∑ j, (1 - p.2 t j ^ 2) * (p.1 * q.2.1) t j * a j i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    ring
  have hfst : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Matrix T hid ℝ => p.1) Set.univ :=
    analyticOnNhd_fst
  have hsnd : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Matrix T hid ℝ => p.2) Set.univ :=
    analyticOnNhd_snd
  have hM₁ : AnalyticOnNhd ℝ M₁ Set.univ := analyticOnNhd_of_entry_b7 fun t j =>
    analyticOnNhd_const.sub ((analyticOnNhd_entry_b7 hsnd t j).pow 2)
  have hread : ∀ (n : Matrix T d ℝ) (lam : ℝ) t j, (n * (lam • c)) t j = lam * (n * c) t j :=
    fun n lam t j => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have hmap : ∀ (n : Matrix T d ℝ) (lam : ℝ), (n * (lam • c)).map Real.tanh
      = Matrix.of fun t j => Real.tanh (lam * (n * c) t j) := fun n lam => by
    ext t j
    exact congrArg Real.tanh (hread n lam t j)
  refine nonempty_blockDataRMS_of_units_dmr hε hb.er hb.ew (analyticOnNhd_map_b7 analyticOnNhd_tanh)
    (mlp_f_eq_b7 hb) (Matrix.of fun _ _ => (1 : ℝ) : Matrix T hid ℝ) one_ne_zero hv₀ hc hO
    (fun lam => lam • c) (fun _ => a)
    (fun lam n => Matrix.of fun t j => Real.tanh (lam * (n * c) t j))
    (out := fun p => p.2 * a) (analyticOnNhd_mul_b7 hsnd analyticOnNhd_const) ?_ {-1, 0, 1} dot
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the output at `y = 1`
    funext t
    show (fun _ : hid => (1 : ℝ)) ᵥ* a = v'
    have h1 := sum_mul_writeRow_b7 hπ A₀ hω 1
    rw [hA₀] at h1
    rw [hadef, ← h1]
    have h2 : (fun _ : hid => (1 : ℝ)) = fun j => (1 : ℝ) * (1 : d → ℝ) (π j) :=
      funext fun _ => (mul_one _).symm
    rw [h2]
  · intro b _ q
    refine analyticOnNhd_laurent_b7 analyticOnNhd_const ?_ (analyticOnNhd_pieceX_b7 hM₁ c a q) b
    exact (analyticOnNhd_pieceR_b7 hM₁ hfst id a q).add (analyticOnNhd_pieceW_b7 hsnd q)
  · intro lam _ n
    exact congrArg (fun y : Matrix T hid ℝ => y * a) (hmap n lam)
  · intro lam hlam n q t i
    have h1 := hasDerivAt_mlp_b7 hasDerivAt_tanh n q.1 (lam • c) q.2.1 a q.2.2 t i
    simp only [hread, hmap] at h1
    refine h1.congr_deriv (Eq.symm ?_)
    exact congrFun (congrFun (hdotE lam hlam (n, _) q) t) i
  · intro B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_tanh_rmsNorm hε hd c (hcdef ▸ linearIndependent_readCol_b7 π hμ) B hB hB0 δ hδ
      hBδ W hWo hWc hW1
  · -- `y ↦ y a` is open
    intro W hWo
    have h1 := isOpenMap_had_mul_b7 har (Z := (Matrix.of fun _ _ => 1 : Matrix T hid ℝ))
      (fun _ _ => one_ne_zero) W hWo
    have h2 : (fun y : Matrix T hid ℝ => had_b7 (Matrix.of fun _ _ => 1) y * a)
        = fun y => y * a := funext fun y => by
      have h3 : had_b7 (Matrix.of fun _ _ => 1) y = y := by
        ext t j
        exact one_mul _
      rw [h3]
    rw [h2] at h1
    exact h1
  · -- all `y_{tj}` equal to a number a little below `1`
    intro W hWo hW1
    obtain ⟨s, hs0, hs1, hsW⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        (Matrix.of fun _ _ => 1 - s : Matrix T hid ℝ) ∈ W := by
      have h1 : Continuous fun s : ℝ => (Matrix.of fun _ _ => 1 - s : Matrix T hid ℝ) :=
        continuous_pi fun _ => continuous_pi fun _ => continuous_const.sub continuous_id
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), (Matrix.of fun _ _ => 1 - s : Matrix T hid ℝ) ∈ W := by
        refine h1.continuousAt.eventually_mem (hWo.mem_nhds ?_)
        simpa only [sub_zero] using hW1
      obtain ⟨s, h3, h4⟩ := (((h2.and (gt_mem_nhds (zero_lt_one' ℝ))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      exact ⟨s, h4, h3.2, h3.1⟩
    refine ⟨1, one_pos, _, hsW, fun X h => ?_⟩
    rw [hdotE 1 one_pos] at h
    have h1 : dotTanh c a 1 (rowsEq T v₀, Matrix.of fun _ _ => 1 - s) (X, 0, 0)
        = (Matrix.of fun t j => (1 - (1 - s) ^ 2) * (X * c) t j) * a := by
      show (Matrix.of fun t j => (1 - (1 - s) ^ 2) * (X * ((1 : ℝ) • c)
        + rowsEq T v₀ * (0 : Matrix d hid ℝ) : Matrix T hid ℝ) t j) * a
        + _ * (0 : Matrix hid d ℝ) = _
      rw [Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero, one_smul]
    rw [h1, hadef] at h
    have h2 : 0 < 1 - (1 - s) ^ 2 := by nlinarith
    refine eq_zero_of_mul_writeRow_dmr hπ A₀ (p := fun _ => 1 - (1 - s) ^ 2)
      (q := fun j => (1 - (1 - s) ^ 2) * μ j) hω (fun _ => h2)
      (fun j => (mul_pos h2 (hμ0 j)).le) (fun t j => ?_) h
    show (1 - (1 - s) ^ 2) * (X t ᵥ* c) j = _
    rw [hcdef, vecMul_readCol_b7]
    ring
  · intro B W hBo hBn hBc hWo hWn hBW
    refine ⟨1, one_pos, ?_⟩
    have h1 : (fun p q => (∑ b ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) ^ b • dot b p) q)
        = dotTanh c a 1 := funext fun p => funext fun q => hdotE 1 one_pos p q
    rw [h1]
    obtain ⟨h, hh⟩ := hBn
    exact freeCountRMS_tanh_dmr hε hd hc0 ha0 har one_pos hBo ⟨h, hh⟩ hWo hWn
      fun y hy => hBW h hh y hy

omit [Fintype T] [DecidableEq d] in
/-- Helper: the derivative of the output of a GELU block in the input, at `P = 1`, `f = 0`,
`λ = 1`. -/
private theorem dotGelu_limit_dmr {hid : Type} [Fintype hid] (c : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (n X : Matrix T d ℝ) :
    dotGelu c a 1 (n, (Matrix.of fun _ _ => 1, 0)) (X, 0, 0) = (X * c) * a := by
  have e1 : n * (0 : Matrix d hid ℝ) = 0 := Matrix.mul_zero _
  have e2 : scaledUnits c n (Matrix.of fun _ _ => 1) * (0 : Matrix hid d ℝ) = 0 :=
    Matrix.mul_zero _
  ext t i
  show (∑ j, ((1 : ℝ) + 1 * (n * c) t j * 0)
      * ((X * c) t j + (1 : ℝ)⁻¹ * (n * (0 : Matrix d hid ℝ)) t j) * a j i)
    + 1 * (scaledUnits c n (Matrix.of fun _ _ => 1) * (0 : Matrix hid d ℝ)) t i
      = ∑ j, (X * c) t j * a j i
  rw [e1, e2]
  have e3 : ∀ j, (0 : Matrix T hid ℝ) t j = 0 := fun _ => rfl
  have e4 : (0 : Matrix T d ℝ) t i = 0 := rfl
  rw [e4, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e3]
  ring

/-- **GELU blocks have `BlockDataRMS`,** for the number `d (d - 1) / 2`. -/
theorem nonempty_blockDataRMS_gelu [Nonempty T] {A : Arch T d L} {k : Fin L} {ε : ℝ} (hε : 0 < ε)
    (hid : Type) [Fintype hid] (hb : IsMlpBlock A k gelu hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockDataRMS A k ε (Fintype.card d * (Fintype.card d - 1) / 2) O) := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights: `v = 1`, `v₀ = N_ε(v)`, `c_j = e_{π j} + μ_j 1`, and `a_j` with
  -- `∑ (v₀ c_j) a_j = v'`
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hW
  obtain ⟨π, hπ⟩ : ∃ π : hid → d, Function.Surjective π :=
    ⟨_, Function.invFun_surjective ι.injective⟩
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu_b7 hid
  obtain ⟨A₀, hA₀⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (one_ne_zero : (1 : d → ℝ) ≠ 0) hv'
  obtain ⟨c, hcdef⟩ : ∃ c, c = readCol_b7 π μ := ⟨_, rfl⟩
  obtain ⟨v₀, hv₀, hv₀0⟩ := exists_row_dmr (d := d) hε
  have hc : ∀ j, 0 < (v₀ ᵥ* c) j := fun j => by
    rw [hcdef, vecMul_readCol_b7]
    exact add_pos (hv₀0 _) (mul_pos (hμ0 j) (Finset.sum_pos (fun i _ => hv₀0 i)
      Finset.univ_nonempty))
  obtain ⟨a, hadef⟩ : ∃ a, a = writeRow_b7 π A₀ (v₀ ᵥ* c) := ⟨_, rfl⟩
  have har : a.rank = Fintype.card d := hadef ▸ rank_writeRow_b7 hπ A₀ hc
  have ha0 : ∀ j, a j ≠ 0 := hadef ▸ writeRow_ne_zero_b7 π A₀ hc
  have hc0 : ∀ j, (fun i => c i j) ≠ 0 := fun j h => by
    have h1 : (v₀ ᵥ* c) j = v₀ ⬝ᵥ fun i => c i j := rfl
    have h2 := hc j
    rw [h1, h, dotProduct_zero] at h2
    exact lt_irrefl _ h2
  -- the derivative of the output, by powers of `λ`, with `zP = z ⊙ P` and `zf = z ⊙ f`
  let zP : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) → Matrix T hid ℝ := fun p =>
    scaledUnits c p.1 p.2.1
  let zf : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) → Matrix T hid ℝ := fun p =>
    scaledUnits c p.1 p.2.2
  let dot : ℤ → Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) →
      (Matrix T d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ := fun b p =>
    laurent_b7 (pieceR_b7 p.2.1 p.1 id a) (pieceX_b7 p.2.1 c a + pieceR_b7 (zf p) p.1 id a)
      (pieceX_b7 (zf p) c a + pieceW_b7 (zP p)) b
  have hdotE : ∀ lam : ℝ, 0 < lam → ∀ p q, (∑ b ∈ ({-1, 0, 1} : Finset ℤ), lam ^ b • dot b p) q
      = dotGelu c a lam p q := fun lam hlam p q => by
    refine (sum_laurent_b7 _ _ _ lam q).trans ?_
    ext t i
    show lam⁻¹ * (∑ j, p.2.1 t j * (p.1 * q.2.1) t j * a j i)
      + ((∑ j, p.2.1 t j * (q.1 * c) t j * a j i)
        + ∑ j, (p.1 * c) t j * p.2.2 t j * (p.1 * q.2.1) t j * a j i)
      + lam * ((∑ j, (p.1 * c) t j * p.2.2 t j * (q.1 * c) t j * a j i) + (zP p * q.2.2) t i)
      = (∑ j, (p.2.1 t j + lam * (p.1 * c) t j * p.2.2 t j)
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t j) * a j i)
        + lam * (zP p * q.2.2) t i
    have h1 : ∑ j, (p.2.1 t j + lam * (p.1 * c) t j * p.2.2 t j)
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t j) * a j i
        = lam⁻¹ * (∑ j, p.2.1 t j * (p.1 * q.2.1) t j * a j i)
          + (∑ j, p.2.1 t j * (q.1 * c) t j * a j i)
          + (∑ j, (p.1 * c) t j * p.2.2 t j * (p.1 * q.2.1) t j * a j i)
          + lam * ∑ j, (p.1 * c) t j * p.2.2 t j * (q.1 * c) t j * a j i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
      linear_combination ((p.1 * c) t j * p.2.2 t j * (p.1 * q.2.1) t j * a j i) * h2
    rw [h1]
    ring
  have hfst : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.1)
      Set.univ := analyticOnNhd_fst
  have hP : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.2.1)
      Set.univ := analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hf : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.2.2)
      Set.univ := analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hz : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.1 * c)
      Set.univ := analyticOnNhd_mul_b7 hfst analyticOnNhd_const
  have hzP : AnalyticOnNhd ℝ zP Set.univ := analyticOnNhd_had_b7 hz hP
  have hzf : AnalyticOnNhd ℝ zf Set.univ := analyticOnNhd_had_b7 hz hf
  have hread : ∀ (n : Matrix T d ℝ) (lam : ℝ) t j, (n * (lam • c)) t j = lam * (n * c) t j :=
    fun n lam t j => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  -- `gelu(λ z) = λ z Φ(λ z)`
  have hmap : ∀ (n : Matrix T d ℝ) (lam : ℝ), (n * (lam • c)).map gelu
      = lam • scaledUnits c n (Matrix.of fun t j => gaussCdf (lam * (n * c) t j)) :=
    fun n lam => by
      ext t j
      show (n * (lam • c)) t j * gaussCdf ((n * (lam • c)) t j)
        = lam * ((n * c) t j * gaussCdf (lam * (n * c) t j))
      rw [hread, mul_assoc]
  refine nonempty_blockDataRMS_of_units_dmr hε hb.er hb.ew (analyticOnNhd_map_b7 analyticOnNhd_gelu)
    (mlp_f_eq_b7 hb)
    ((Matrix.of fun _ _ => (1 : ℝ), 0) : Matrix T hid ℝ × Matrix T hid ℝ) one_ne_zero hv₀ hc hO
    (fun lam => lam • c) (fun lam => lam⁻¹ • a)
    (fun lam n => (Matrix.of fun t j => gaussCdf (lam * (n * c) t j),
      Matrix.of fun t j => gaussPdf (lam * (n * c) t j)))
    (out := fun p => zP p * a) (analyticOnNhd_mul_b7 hzP analyticOnNhd_const) ?_ {-1, 0, 1} dot
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the output at `P = 1`
    funext t
    show (fun j : hid => (v₀ ᵥ* c) j * 1) ᵥ* a = v'
    rw [hadef]
    exact (sum_mul_writeRow_b7 hπ A₀ hc 1).trans hA₀
  · intro b _ q
    refine analyticOnNhd_laurent_b7 (analyticOnNhd_pieceR_b7 hP hfst id a q) ?_ ?_ b
    · exact (analyticOnNhd_pieceX_b7 hP c a q).add (analyticOnNhd_pieceR_b7 hzf hfst id a q)
    · exact (analyticOnNhd_pieceX_b7 hzf c a q).add (analyticOnNhd_pieceW_b7 hzP q)
  · intro lam hlam n
    refine (congrArg (fun y : Matrix T hid ℝ => y * (lam⁻¹ • a)) (hmap n lam)).trans ?_
    show (lam • scaledUnits c n _) * (lam⁻¹ • a) = scaledUnits c n _ * a
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  · intro lam hlam n q t i
    have h1 := hasDerivAt_mlp_b7 hasDerivAt_gelu n q.1 (lam • c) q.2.1 (lam⁻¹ • a) q.2.2 t i
    simp only [hread, hmap] at h1
    refine h1.congr_deriv (Eq.symm ?_)
    refine (congrFun (congrFun (hdotE lam hlam (n, _) q) t) i).trans ?_
    show (∑ j, (gaussCdf (lam * (n * c) t j) + lam * (n * c) t j * gaussPdf (lam * (n * c) t j))
          * ((q.1 * c) t j + lam⁻¹ * (n * q.2.1) t j) * a j i)
        + (lam • (scaledUnits c n _ * q.2.2)) t i
      = (∑ j, (gaussCdf (lam * (n * c) t j) + lam * (n * c) t j * gaussPdf (lam * (n * c) t j))
          * ((q.1 * (lam • c)) t j + (n * q.2.1) t j) * (lam⁻¹ * a j i))
        + ((lam • scaledUnits c n _) * q.2.2) t i
    rw [Matrix.smul_mul]
    refine congrArg (fun x : ℝ => x + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [hread]
    have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
    linear_combination (-(gaussCdf (lam * (n * c) t j)
      + lam * (n * c) t j * gaussPdf (lam * (n * c) t j)) * (q.1 * c) t j * a j i) * h2
  · intro B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_gauss_rmsNorm hε hd c (hcdef ▸ outer_readCol_b7 hd π hμ) B hB hB0 δ hδ hBδ W
      hWo hWc hW1
  · -- `P ↦ (z ⊙ P) a` is open
    intro W hWo
    have h1 := isOpenMap_had_mul_b7 har (Z := (rowsEq T v₀ * c : Matrix T hid ℝ))
      (fun _ j => (hc j).ne') _ (isOpenMap_fst W hWo)
    rw [Set.image_image] at h1
    exact h1
  · -- at `P = 1`, `f = 0`
    intro W hWo hW1
    refine ⟨1, one_pos, _, hW1, fun X h => ?_⟩
    rw [hdotE 1 one_pos] at h
    have h1 : dotGelu c a 1 (rowsEq T v₀, (Matrix.of fun _ _ => 1, 0)) (X, 0, 0) = (X * c) * a :=
      dotGelu_limit_dmr c a _ X
    rw [h1, hadef] at h
    refine eq_zero_of_mul_writeRow_dmr hπ A₀ (p := fun _ => 1) (q := μ) hc
      (fun _ => one_pos) (fun j => (hμ0 j).le) (fun t j => ?_) h
    show (X t ᵥ* c) j = _
    rw [hcdef, vecMul_readCol_b7, one_mul]
  · intro B W hBo hBn hBc hWo hWn hBW
    refine ⟨1, one_pos, ?_⟩
    have h1 : (fun p q => (∑ b ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) ^ b • dot b p) q)
        = dotGelu c a 1 := funext fun p => funext fun q => hdotE 1 one_pos p q
    rw [h1]
    exact freeCountRMS_gelu_dmr hε hd hc0 ha0 har one_pos hBo hBn
      (fun h hh t j => (hBc h hh t j).ne') hWo hWn hBW

end Skips
