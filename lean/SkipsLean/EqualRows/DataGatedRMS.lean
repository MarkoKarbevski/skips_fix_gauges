import SkipsLean.EqualRows.StepRMS
import SkipsLean.PositionDepth.FreeFamiliesRMS
import SkipsLean.EqualRows.CountMlp
import SkipsLean.EqualRows.DataMlp
import SkipsLean.OneBlock.Common

/-!
# The data of SwiGLU and GeGLU blocks for the step with `ε > 0`

Paper (dimension paper), Appendix D, the step for an MLP block, the case (+). The twin of
`EqualRows/DataGated.lean`, which has the cases without normalization and `ε = 0`. The gate columns
are multiplied by `λ`, and at the row `v` before the block all of them are positive at `N_ε(v)`.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

section Helpers

/-! ### Dimensions -/

/-- Helper: if a subspace `K` of `V₁ × V₂` contains a vector over every `z ∈ V₁`, then the part of
`K` over a subspace `S` of `V₁` has a dimension smaller by `dim V₁ - dim S`. -/
private theorem finrank_inf_comap_dgr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [FiniteDimensional ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (K : Submodule ℝ (V₁ × V₂)) (hK : ∀ z, ∃ w, (z, w) ∈ K) (S : Submodule ℝ V₁) :
    Module.finrank ℝ (K ⊓ S.comap (LinearMap.fst ℝ V₁ V₂) : Submodule ℝ (V₁ × V₂))
      + Module.finrank ℝ V₁ ≤ Module.finrank ℝ K + Module.finrank ℝ S := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (S.comap (LinearMap.fst ℝ V₁ V₂))
  have h2 : K ⊔ S.comap (LinearMap.fst ℝ V₁ V₂) = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨w, hw⟩ := hK q.1
    refine Submodule.mem_sup.2 ⟨_, hw, (0, q.2 - w), ?_, ?_⟩
    · show (0 : V₁) ∈ S
      exact S.zero_mem
    · exact Prod.ext (add_zero _) (add_sub_cancel _ _)
  have h3 : Module.finrank ℝ (S.comap (LinearMap.fst ℝ V₁ V₂))
      ≤ Module.finrank ℝ S + Module.finrank ℝ V₂ := by
    let l : S.comap (LinearMap.fst ℝ V₁ V₂) →ₗ[ℝ] S × V₂ :=
      ((LinearMap.fst ℝ V₁ V₂ ∘ₗ Submodule.subtype _).codRestrict S fun q => q.2).prod
        (LinearMap.snd ℝ V₁ V₂ ∘ₗ Submodule.subtype _)
    have hl : Function.Injective l := fun q q' h => by
      have e1 : (q : V₁ × V₂).1 = (q' : V₁ × V₂).1 :=
        congrArg (fun x : S × V₂ => (x.1 : V₁)) h
      have e2 : (q : V₁ × V₂).2 = (q' : V₁ × V₂).2 := congrArg (fun x : S × V₂ => x.2) h
      exact Subtype.ext (Prod.ext e1 e2)
    exact (LinearMap.finrank_le_finrank_of_injective hl).trans_eq Module.finrank_prod
  rw [h2, finrank_top, Module.finrank_prod] at h1
  omega

variable {T : Type u} {d : Type*} [Fintype T] [Fintype d]

/-! ### The normalization -/

/-- Helper: `N_ε` maps open sets to open sets, as its derivative is invertible everywhere. -/
private theorem isOpen_image_rmsNorm_dgr {ε : ℝ} (hε : 0 < ε) {B : Set (Matrix T d ℝ)}
    (hB : IsOpen B) : IsOpen ((rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) '' B) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨h, hh, rfl⟩
  classical
  have h1 := (analyticOnNhd_rmsNorm (T := T) (d := d) hε h (Set.mem_univ _)).hasStrictFDerivAt
  have h2 := LinearMap.injective_iff_surjective.1 (injective_fderiv_rmsNorm (T := T) hε h)
  have h3 := h1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 h2)
  exact h3.ge (image_mem_map (hB.mem_nhds hh))

omit [Fintype T] in
/-- Helper: `N_ε` maps no row that is not zero to zero. -/
private theorem rmsNorm_ne_zero_dgr {ε : ℝ} (hε : 0 < ε) {h : Matrix T d ℝ} {t : T}
    (hh : h t ≠ 0) : rmsNorm ε h t ≠ 0 := by
  have h1 : 0 ≤ (h t ⬝ᵥ h t) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (h t i)) (Nat.cast_nonneg _)
  show (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ) + ε))⁻¹ • h t ≠ 0
  exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by linarith)).ne') hh

omit [Fintype T] in
/-- Helper: `N_ε` maps the hidden state with the rows `√(ε/3) 1` to the one with the rows
`(1/2) 1`. -/
private theorem rmsNorm_rowsEq_dgr [Nonempty d] {ε : ℝ} (hε : 0 < ε) :
    rmsNorm ε (rowsEq T (Real.sqrt (ε / 3) • (1 : d → ℝ))) = rowsEq T ((1 / 2 : ℝ) • 1) := by
  funext t
  show (Real.sqrt (((Real.sqrt (ε / 3) • (1 : d → ℝ)) ⬝ᵥ (Real.sqrt (ε / 3) • 1))
    / (Fintype.card d : ℝ) + ε))⁻¹ • (Real.sqrt (ε / 3) • (1 : d → ℝ)) = (1 / 2 : ℝ) • 1
  have h0 : 0 < ε / 3 := by linarith
  have h1 : 0 < Real.sqrt (ε / 3) := Real.sqrt_pos.2 h0
  have h2 : ((Real.sqrt (ε / 3) • (1 : d → ℝ)) ⬝ᵥ (Real.sqrt (ε / 3) • 1))
      / (Fintype.card d : ℝ) + ε = (2 * Real.sqrt (ε / 3)) ^ 2 := by
    have hc : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h3 : (1 : d → ℝ) ⬝ᵥ 1 = Fintype.card d := by simp
    rw [smul_dotProduct, dotProduct_smul, h3, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_div_cancel_right₀ _ hc, mul_pow, Real.sq_sqrt h0.le, Real.mul_self_sqrt h0.le]
    ring
  rw [h2, Real.sqrt_sq (by positivity), smul_smul]
  congr 1
  field_simp

/-! ### The gate columns: `Z` is antisymmetric -/

/-- Helper: the number `ñ c_j + n ċ_j` for one row `x` of `n`, with the column `c_j` of the gate:
`x (Z c_j + ċ_j) - (⟨x Z, x⟩ / d) (x c_j)`. -/
private noncomputable def gate_dgr (Z : Matrix d d ℝ) (c p x : d → ℝ) : ℝ :=
  x ⬝ᵥ (Z *ᵥ c + p) - ((x ᵥ* Z) ⬝ᵥ x / (Fintype.card d : ℝ)) * (x ⬝ᵥ c)

omit [Fintype T] in
/-- Helper: an entry of `ñ c + n ρ`. -/
private theorem tangentRMS_mul_add_dgr {m : Type*} (Z : Matrix d d ℝ) (n : Matrix T d ℝ)
    (c : Matrix d m ℝ) (p : d → ℝ) (t : T) (j : m) :
    (tangentRMS Z n * c) t j + n t ⬝ᵥ p = gate_dgr Z (fun i => c i j) p (n t) := by
  show (n t ᵥ* Z - ((n t ᵥ* Z) ⬝ᵥ n t / (Fintype.card d : ℝ)) • n t) ⬝ᵥ (fun i => c i j)
    + n t ⬝ᵥ p = _
  rw [gate_dgr, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_add,
    Matrix.dotProduct_mulVec]
  ring

/-- Helper: `x ↦ ñ c_j + n ċ_j` is odd. -/
private theorem gate_neg_dgr (Z : Matrix d d ℝ) (c p x : d → ℝ) :
    gate_dgr Z c p (-x) = -gate_dgr Z c p x := by
  simp only [gate_dgr, Matrix.neg_vecMul, neg_dotProduct, dotProduct_neg]
  ring

/-- Helper: a row of `n` times a column is analytic in `n`. -/
private theorem analyticAt_dot_dgr (t : T) (v : d → ℝ) (n : Matrix T d ℝ) :
    AnalyticAt ℝ (fun n : Matrix T d ℝ => n t ⬝ᵥ v) n := by
  show AnalyticAt ℝ (fun n : Matrix T d ℝ => ∑ i, n t i * v i) n
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticOnNhd_matrix_entry t i n trivial).fun_mul analyticAt_const

/-- Helper: `ñ c_j + n ċ_j` is analytic in `n`. -/
private theorem analyticAt_gate_dgr (Z : Matrix d d ℝ) (c p : d → ℝ) (t : T) (n : Matrix T d ℝ) :
    AnalyticAt ℝ (fun n : Matrix T d ℝ => gate_dgr Z c p (n t)) n := by
  have h1 : AnalyticAt ℝ (fun n : Matrix T d ℝ => (n t ᵥ* Z) ⬝ᵥ n t) n := by
    show AnalyticAt ℝ (fun n : Matrix T d ℝ => ∑ i, (n t ⬝ᵥ fun i' => Z i' i) * n t i) n
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_dot_dgr t _ n).fun_mul (analyticOnNhd_matrix_entry t i n trivial)
  exact (analyticAt_dot_dgr t _ n).fun_sub
    (h1.div_const.fun_mul (analyticAt_dot_dgr t c n))

/-- Helper: if on an open set `ñ c_j + n ċ_j = β (n c_j) (n e_j)` in row `t`, then
`ñ c_j + n ċ_j = 0` for all rows: the left side is odd in `n`, the right side even. -/
private theorem gate_eq_zero_dgr {Z : Matrix d d ℝ} {c p e : d → ℝ} {β : ℝ} (t : T)
    {A : Set (Matrix T d ℝ)} (hA : IsOpen A) (hAn : A.Nonempty)
    (h : ∀ n ∈ A, gate_dgr Z c p (n t) = β * ((n t ⬝ᵥ c) * (n t ⬝ᵥ e))) (x : d → ℝ) :
    gate_dgr Z c p x = 0 := by
  obtain ⟨n₀, hn₀⟩ := hAn
  have h1 : ∀ n : Matrix T d ℝ,
      gate_dgr Z c p (n t) - β * ((n t ⬝ᵥ c) * (n t ⬝ᵥ e)) = 0 := fun n =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun n : Matrix T d ℝ => gate_dgr Z c p (n t) - β * ((n t ⬝ᵥ c) * (n t ⬝ᵥ e)))
      (fun n _ => (analyticAt_gate_dgr Z c p t n).fun_sub (analyticAt_const.fun_mul
        ((analyticAt_dot_dgr t c n).fun_mul (analyticAt_dot_dgr t e n))))
      isPreconnected_univ (Set.mem_univ n₀)
      (by filter_upwards [hA.mem_nhds hn₀] with n hn using sub_eq_zero.2 (h n hn))
      (Set.mem_univ n)
  have h2 : gate_dgr Z c p x - β * ((x ⬝ᵥ c) * (x ⬝ᵥ e)) = 0 := h1 (rowsEq T x)
  have h3 : gate_dgr Z c p (-x) - β * ((-x ⬝ᵥ c) * (-x ⬝ᵥ e)) = 0 := h1 (rowsEq T (-x))
  rw [gate_neg_dgr, neg_dotProduct, neg_dotProduct, neg_mul_neg] at h3
  linarith

/-- Helper: if `ñ c + n ċ = 0` for all rows, with a column `c ≠ 0`, then `Z` is antisymmetric: the
parts of degree 1 and 3 in `n` vanish, and the part of degree 3 is `(⟨n Z, n⟩ / d) (n c)`. -/
private theorem antisymm_of_gate_dgr [DecidableEq d] {Z : Matrix d d ℝ} {c p : d → ℝ} (hc : c ≠ 0)
    (h : ∀ x, gate_dgr Z c p x = 0) :
    Z ∈ antisymmetric d ∧ ∀ x : d → ℝ, (x ᵥ* Z) ⬝ᵥ x = 0 := by
  have : Nonempty d := (Function.ne_iff.1 hc).nonempty
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the part of degree 3, at `x` and `2 x`
  have h1 : ∀ x : d → ℝ, x ⬝ᵥ c ≠ 0 → (x ᵥ* Z) ⬝ᵥ x = 0 := fun x hx => by
    have e1 := h x
    have e2 := h ((2 : ℝ) • x)
    simp only [gate_dgr, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      at e1 e2
    have e3 : ((x ᵥ* Z) ⬝ᵥ x / (Fintype.card d : ℝ)) * (x ⬝ᵥ c) = 0 := by
      linear_combination (2 * e1 - e2) / 6
    exact (div_eq_zero_iff.1 ((mul_eq_zero.1 e3).resolve_right hx)).resolve_right hcard
  -- at `x` with `x c = 0`: use `x + c` and `x - c`
  have hcc : c ⬝ᵥ c ≠ 0 := fun h => hc (dotProduct_self_eq_zero.1 h)
  have hq : ∀ x : d → ℝ, (x ᵥ* Z) ⬝ᵥ x = 0 := fun x => by
    by_cases hx : x ⬝ᵥ c = 0
    · have e1 := h1 (x + c) (by rwa [add_dotProduct, hx, zero_add])
      have e2 := h1 (x - c) (by rw [sub_dotProduct, hx, zero_sub]; exact neg_ne_zero.2 hcc)
      have e3 := h1 c hcc
      simp only [Matrix.add_vecMul, Matrix.sub_vecMul, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub] at e1 e2
      linarith
    · exact h1 x hx
  refine ⟨?_, hq⟩
  have hd : ∀ i, Z i i = 0 := fun i => by
    simpa only [Matrix.single_one_vecMul, dotProduct_single, Matrix.row_apply, mul_one] using
      hq (Pi.single i 1)
  show Zᵀ = -Z
  ext i j
  have e := hq (Pi.single j 1 + Pi.single i 1)
  simp only [Matrix.add_vecMul, dotProduct_add, Matrix.single_one_vecMul, dotProduct_single,
    mul_one, Pi.add_apply, Matrix.row_apply, hd, zero_add, add_zero] at e
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

/-! ### The output of a gated block and its derivative -/

variable {hid : Type} [Fintype hid]

omit [Fintype T] in
/-- Helper: the output of a gated block is `(w ⊙ P) a` with `w = (n c) ⊙ (n e)`. -/
private theorem outGated_eq_dgr (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ) (n : Matrix T d ℝ)
    (P : Matrix T hid ℝ) :
    outGated c e a n P = had_b7 (had_b7 (n * c) (n * e)) P * a := by
  unfold outGated
  congr 1
  ext t j
  exact mul_right_comm _ _ _

omit [Fintype T] in
/-- Helper: the derivative of the output of a gated block along `h Z` and a direction of the read
and of the write, with the numbers `ñ c_j + n ċ_j` and `ñ e_j + n ė_j`. -/
private theorem dotGated_eq_dgr (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ) (n : Matrix T d ℝ)
    (P s : Matrix T hid ℝ) (p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) :
    dotGated c e a 1 n P s (tangentRMS p.1 n, p.2.1, p.2.2)
      = (Matrix.of fun t j =>
          s t j * gate_dgr p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) (n t) * (n * e) t j
          + (n * c) t j * P t j
            * gate_dgr p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (n t)) * a
        + had_b7 (had_b7 (n * c) (n * e)) P * p.2.2 := by
  unfold dotGated
  rw [one_smul]
  congr 1
  · congr 1
    ext t j
    rw [Matrix.of_apply, Matrix.of_apply, ← tangentRMS_mul_add_dgr, ← tangentRMS_mul_add_dgr,
      inv_one, one_mul]
    rfl
  · congr 1
    ext t j
    exact mul_right_comm _ _ _

omit [Fintype T] in
/-- Helper: with numbers `w_{tj} ≠ 0` and an open map `P`, the outputs of the block at a fixed `n`
form an open set. -/
private theorem isOpen_out_dgr [Finite T] [DecidableEq d] {c e : Matrix d hid ℝ}
    {a : Matrix hid d ℝ} (har : a.rank = Fintype.card d) {n : Matrix T d ℝ}
    (hc : ∀ t j, (n * c) t j ≠ 0) (he : ∀ t j, (n * e) t j ≠ 0) {Y : Type*} [TopologicalSpace Y]
    {P : Y → Matrix T hid ℝ} (hP : IsOpenMap P) {W : Set Y} (hW : IsOpen W) :
    IsOpen ((fun y => outGated c e a n (P y)) '' W) := by
  have := Fintype.ofFinite T
  have h1 := isOpenMap_had_mul_b7 har (Z := had_b7 (n * c) (n * e))
    (fun t j => mul_ne_zero (hc t j) (he t j)) _ (hP W hW)
  rw [Set.image_image] at h1
  simp only [outGated_eq_dgr]
  exact h1

/-- Helper: in every nonempty open set there is a matrix whose rows are orthogonal to none of
finitely many columns that are not zero. -/
private theorem exists_nz_dgr {ι : Type*} [Finite ι] {cs : ι → d → ℝ} (hcs : ∀ j, cs j ≠ 0)
    {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty) :
    ∃ n ∈ B, ∀ t j, n t ⬝ᵥ cs j ≠ 0 := by
  have : BaireSpace (Matrix T d ℝ) := inferInstanceAs (BaireSpace (T → d → ℝ))
  have h1 : Dense (⋂ q : T × ι, {n : Matrix T d ℝ | n q.1 ⬝ᵥ cs q.2 ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun q => ?_) fun q => ?_
    · exact isOpen_ne_fun (continuous_iff_continuousAt.2 fun n =>
        (analyticAt_dot_dgr q.1 (cs q.2) n).continuousAt) continuous_const
    · refine dense_iff_inter_open.2 fun V hV hVn => ?_
      by_contra hcon
      obtain ⟨n₀, hn₀⟩ := hVn
      have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun n _ => analyticAt_dot_dgr q.1 (cs q.2) n) isPreconnected_univ (Set.mem_univ n₀)
        (by
          filter_upwards [hV.mem_nhds hn₀] with n hn
          by_contra h3
          exact hcon ⟨n, hn, h3⟩) (Set.mem_univ (rowsEq T (cs q.2)))
      exact hcs q.2 (dotProduct_self_eq_zero.1 h2)
  obtain ⟨n, hn, h2⟩ := h1.inter_open_nonempty B hB hBn
  exact ⟨n, hn, fun t j => Set.mem_iInter.1 h2 (t, j)⟩

/-- Helper: a point `(n, y)` at which the output lies in the open set `U`, which is dense in `O`,
and at which no `n c_j` and no `n e_j` vanishes. -/
private theorem exists_point_dgr [DecidableEq d] {c e : Matrix d hid ℝ} {a : Matrix hid d ℝ}
    (hc : ∀ j, (fun i => c i j) ≠ 0) (he : ∀ j, (fun i => e i j) ≠ 0)
    (har : a.rank = Fintype.card d) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty)
    {Y : Type*} [TopologicalSpace Y] {P : Y → Matrix T hid ℝ} (hP : IsOpenMap P) {W : Set Y}
    (hW : IsOpen W) (hWn : W.Nonempty) {U : Set (Matrix T d ℝ)}
    (hU : ∀ n ∈ B, ∀ y ∈ W, outGated c e a n (P y) ∈ closure U) :
    ∃ n ∈ B, (∀ t j, (n * c) t j ≠ 0) ∧ (∀ t j, (n * e) t j ≠ 0) ∧
      ∃ y ∈ W, outGated c e a n (P y) ∈ U := by
  obtain ⟨n, hn, h1⟩ := exists_nz_dgr (cs := Sum.elim (fun j i => c i j) fun j i => e i j)
    (fun j => by rcases j with j | j; exacts [hc j, he j]) hB hBn
  have hzc : ∀ t j, (n * c) t j ≠ 0 := fun t j => h1 t (Sum.inl j)
  have hze : ∀ t j, (n * e) t j ≠ 0 := fun t j => h1 t (Sum.inr j)
  refine ⟨n, hn, hzc, hze, ?_⟩
  obtain ⟨y₀, hy₀⟩ := hWn
  obtain ⟨_, ⟨y, hy, rfl⟩, h2⟩ := mem_closure_iff.1 (hU n hn y₀ hy₀) _
    (isOpen_out_dgr har hzc hze hP hW) ⟨y₀, hy₀, rfl⟩
  exact ⟨y, hy, h2⟩

/-! ### The gates vanish -/

omit [Fintype T] [Fintype d] in
/-- Helper: a matrix with one entry `r` times `a` vanishes only for `r = 0`, if the row of `a` is
not zero. -/
private theorem single_mul_eq_zero_dgr [DecidableEq T] [DecidableEq hid] {a : Matrix hid d ℝ}
    {t : T} {j : hid} (ha : a j ≠ 0) {r : ℝ} (h : Matrix.single t j r * a = 0) : r = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h1 := congrFun (congrFun h t) i
  rw [Matrix.single_mul_apply_same] at h1
  exact (mul_eq_zero.1 h1).resolve_right hi

omit [Fintype T] [Fintype hid] in
/-- Helper: from a point of an open set one can move one entry by a small `± s ≠ 0`. -/
private theorem exists_move_dgr [DecidableEq T] [DecidableEq hid] {V : Set (Matrix T hid ℝ)}
    (hV : IsOpen V) {u : Matrix T hid ℝ} (hu : u ∈ V) (t : T) (j : hid) :
    ∃ s : ℝ, s ≠ 0 ∧ u + s • Matrix.single t j (1 : ℝ) ∈ V ∧
      u + (-s) • Matrix.single t j (1 : ℝ) ∈ V := by
  have hc : ∀ b : ℝ, Continuous fun s : ℝ => u + (b * s) • Matrix.single t j (1 : ℝ) := fun b =>
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  have h0 : ∀ b : ℝ, ∀ᶠ s : ℝ in 𝓝 0, u + (b * s) • Matrix.single t j (1 : ℝ) ∈ V := fun b =>
    (hc b).continuousAt.eventually_mem (hV.mem_nhds (by simpa using hu))
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := ((((h0 1).and (h0 (-1))).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  exact ⟨s, h3, by rwa [one_mul] at h1, by rwa [neg_one_mul] at h2⟩

omit [Fintype T] [Fintype d] in
/-- Helper: if `(u ⊙ (α - β ⊙ u)) a = 0` for all `u` in an open set, and no row of `a` vanishes,
then `β = 0`. -/
private theorem l1_dgr {a : Matrix hid d ℝ} (ha : ∀ j, a j ≠ 0) {V : Set (Matrix T hid ℝ)}
    (hV : IsOpen V) (hVn : V.Nonempty) {α β : Matrix T hid ℝ}
    (h : ∀ u ∈ V, (Matrix.of fun t j => u t j * (α t j - β t j * u t j) : Matrix T hid ℝ) * a = 0)
    (t : T) (j : hid) : β t j = 0 := by
  classical
  obtain ⟨u, hu⟩ := hVn
  obtain ⟨s, hs, h1, h2⟩ := exists_move_dgr hV hu t j
  -- the second difference in the entry `(t, j)`
  have h3 : Matrix.single t j (-2 * β t j * s ^ 2) * a = 0 := by
    have e : Matrix.single t j (-2 * β t j * s ^ 2)
        = (Matrix.of fun t' j' => (u + s • Matrix.single t j (1 : ℝ)) t' j'
            * (α t' j' - β t' j' * (u + s • Matrix.single t j (1 : ℝ)) t' j') : Matrix T hid ℝ)
          + (Matrix.of fun t' j' => (u + (-s) • Matrix.single t j (1 : ℝ)) t' j'
            * (α t' j' - β t' j' * (u + (-s) • Matrix.single t j (1 : ℝ)) t' j') : Matrix T hid ℝ)
          - (2 : ℝ) • (Matrix.of fun t' j' => u t' j' * (α t' j' - β t' j' * u t' j')) := by
      ext t' j'
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hj : t = t' ∧ j = j'
      · obtain ⟨rfl, rfl⟩ := hj
        simp only [and_self, ite_true]
        ring
      · simp only [hj, ite_false]
        ring
    rw [e, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, h _ h1, h _ h2, h _ hu, smul_zero,
      add_zero, sub_zero]
  have h4 := single_mul_eq_zero_dgr (ha j) h3
  have h5 : (-2 * s ^ 2) * β t j = 0 := by linarith
  exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))

omit [Fintype hid] in
/-- Helper: an entry of `n c` is continuous in `n`. -/
private theorem continuous_entry_dgr (c : Matrix d hid ℝ) (t : T) (j : hid) :
    Continuous fun n : Matrix T d ℝ => (n * c) t j :=
  continuous_iff_continuousAt.2 fun n =>
    (analyticAt_dot_dgr t (fun i => c i j) n).continuousAt

/-- Helper: **the gates of a SwiGLU block vanish.** With the outputs `u = w ⊙ P` of the hidden units
as the free variables, the derivative of the output is `(u ⊙ (α - β ⊙ u)) a + u ω` with
`β_{tj} = (ñ c_j + n ċ_j) / ((n c_j) (n e_j))`. It depends on `u a` alone, so `β` is constant near a
point. -/
private theorem gates_swiglu_dgr [Nonempty T] {c e : Matrix d hid ℝ} {a : Matrix hid d ℝ}
    (ha : ∀ j, a j ≠ 0) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) {W : Set (Matrix T hid ℝ)}
    (hW : IsOpen W) {U : Set (Matrix T d ℝ)} (hU : IsOpen U) {F : Matrix T d ℝ → Matrix T d ℝ}
    {p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ} {n₀ : Matrix T d ℝ}
    (hn₀ : n₀ ∈ B) (hc₀ : ∀ t j, (n₀ * c) t j ≠ 0) (he₀ : ∀ t j, (n₀ * e) t j ≠ 0)
    {P₀ : Matrix T hid ℝ} (hP₀ : P₀ ∈ W) (hout : outGated c e a n₀ P₀ ∈ U)
    (H : ∀ n ∈ B, ∀ P ∈ W, outGated c e a n P ∈ U →
      dotGated c e a 1 n P (Matrix.of fun t j => P t j + 1 * (n * c) t j * P t j * (1 - P t j))
        (tangentRMS p.1 n, p.2.1, p.2.2) = F (outGated c e a n P)) (j : hid) (x : d → ℝ) :
    gate_dgr p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) x = 0 := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = had_b7 (had_b7 (n₀ * c) (n₀ * e)) P₀ := ⟨_, rfl⟩
  -- near `(n₀, u₀)` the free variables `P = u / w` stay in `W`, and the output `u a` in `U`
  have h1 : ∀ᶠ q : Matrix T d ℝ × Matrix T hid ℝ in 𝓝 (n₀, u₀),
      (Matrix.of fun t j => q.2 t j / ((q.1 * c) t j * (q.1 * e) t j) : Matrix T hid ℝ) ∈ W := by
    have h2 : Tendsto (fun q : Matrix T d ℝ × Matrix T hid ℝ =>
        (Matrix.of fun t j => q.2 t j / ((q.1 * c) t j * (q.1 * e) t j) : Matrix T hid ℝ))
        (𝓝 (n₀, u₀)) (𝓝 P₀) := by
      refine tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
      have h3 : P₀ t j = u₀ t j / ((n₀ * c) t j * (n₀ * e) t j) := by
        rw [hu₀]
        exact (mul_div_cancel_left₀ _ (mul_ne_zero (hc₀ t j) (he₀ t j))).symm
      rw [h3]
      refine Tendsto.div ?_ ?_ (mul_ne_zero (hc₀ t j) (he₀ t j))
      · exact ((continuous_id.matrix_elem t j).comp continuous_snd).tendsto (n₀, u₀)
      · exact (((continuous_entry_dgr c t j).mul (continuous_entry_dgr e t j)).comp
          continuous_fst).tendsto (n₀, u₀)
    exact h2.eventually_mem (hW.mem_nhds hP₀)
  have h2 : ∀ᶠ q : Matrix T d ℝ × Matrix T hid ℝ in 𝓝 (n₀, u₀), q.1 ∈ B ∧
      (∀ t j, (q.1 * c) t j ≠ 0) ∧ ∀ t j, (q.1 * e) t j ≠ 0 := by
    have h3 : ∀ᶠ n in 𝓝 n₀, n ∈ B ∧ (∀ t j, (n * c) t j ≠ 0) ∧ ∀ t j, (n * e) t j ≠ 0 :=
      (hB.eventually_mem hn₀).and ((eventually_all.2 fun t => eventually_all.2 fun j =>
        (continuous_entry_dgr c t j).continuousAt.eventually_ne (hc₀ t j)).and
        (eventually_all.2 fun t => eventually_all.2 fun j =>
        (continuous_entry_dgr e t j).continuousAt.eventually_ne (he₀ t j)))
    exact (continuous_fst.tendsto (n₀, u₀)).eventually h3
  have h3 : ∀ᶠ q : Matrix T d ℝ × Matrix T hid ℝ in 𝓝 (n₀, u₀), q.2 * a ∈ U := by
    have hc : Continuous fun q : Matrix T d ℝ × Matrix T hid ℝ => q.2 * a :=
      continuous_snd.matrix_mul continuous_const
    refine hc.continuousAt.eventually_mem (hU.mem_nhds ?_)
    show u₀ * a ∈ U
    rw [hu₀, ← outGated_eq_dgr]
    exact hout
  obtain ⟨A, V, hA, hA₀, hV, hV₀, hAV⟩ := mem_nhds_prod_iff'.1 ((h1.and h2).and h3)
  -- the numbers `α` and `β`
  obtain ⟨G, hG⟩ : ∃ G : Matrix T d ℝ → Matrix T hid ℝ, ∀ n t j, G n t j
      = gate_dgr p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) (n t) :=
    ⟨fun n => Matrix.of fun t j => _, fun _ _ _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Matrix T d ℝ → Matrix T hid ℝ, ∀ n t j, X n t j
      = gate_dgr p.1 (fun i => e i j) (fun i => p.2.1 i (Sum.inr j)) (n t) :=
    ⟨fun n => Matrix.of fun t j => _, fun _ _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Matrix T d ℝ → Matrix T hid ℝ, ∀ n t j, α n t j
      = G n t j / (n * c) t j + G n t j + X n t j / (n * e) t j :=
    ⟨fun n => Matrix.of fun t j => _, fun _ _ _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Matrix T d ℝ → Matrix T hid ℝ, ∀ n t j, β n t j
      = G n t j / ((n * c) t j * (n * e) t j) :=
    ⟨fun n => Matrix.of fun t j => _, fun _ _ _ => rfl⟩
  have h4 : ∀ n ∈ A, ∀ u ∈ V,
      (Matrix.of fun t j => u t j * (α n t j - β n t j * u t j) : Matrix T hid ℝ) * a + u * p.2.2
        = F (u * a) := by
    intro n hn u hu
    obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hAV (Set.mk_mem_prod hn hu)
    dsimp only at a1 a2 a3 a4 a5
    have b1 : had_b7 (had_b7 (n * c) (n * e))
        (Matrix.of fun t j => u t j / ((n * c) t j * (n * e) t j)) = u := by
      ext t j
      exact mul_div_cancel₀ _ (mul_ne_zero (a3 t j) (a4 t j))
    have b2 := H n a2 _ a1 (by rw [outGated_eq_dgr, b1]; exact a5)
    rw [outGated_eq_dgr, dotGated_eq_dgr, b1] at b2
    rw [← b2]
    congr 2
    ext t j
    simp only [Matrix.of_apply]
    rw [hα, hβ, ← hG, ← hX]
    have := a3 t j
    have := a4 t j
    field_simp
    ring
  -- `F` cancels between `n` and `n₀` at the same `u`: `β` is constant on `A`
  obtain ⟨t⟩ := ‹Nonempty T›
  refine gate_eq_zero_dgr (β := β n₀ t j) (e := fun i => e i j) t hA ⟨n₀, hA₀⟩ (fun n hn => ?_) x
  have h5 : β n t j - β n₀ t j = 0 := by
    refine l1_dgr (α := α n - α n₀) (β := β n - β n₀) ha hV ⟨u₀, hV₀⟩ (fun u hu => ?_) t j
    have e1 := (h4 n hn u hu).trans (h4 n₀ hA₀ u hu).symm
    have e2 : (Matrix.of fun t j => u t j * ((α n - α n₀) t j - (β n - β n₀) t j * u t j)
          : Matrix T hid ℝ)
        = (Matrix.of fun t j => u t j * (α n t j - β n t j * u t j))
          - Matrix.of fun t j => u t j * (α n₀ t j - β n₀ t j * u t j) := by
      ext t j
      simp only [Matrix.sub_apply, Matrix.of_apply]
      ring
    rw [e2, Matrix.sub_mul, add_right_cancel e1, sub_self]
  obtain ⟨⟨-, -, a3, a4⟩, -⟩ := hAV (Set.mk_mem_prod hn hV₀)
  have h6 : G n t j = β n₀ t j * ((n * c) t j * (n * e) t j) := by
    rw [← sub_eq_zero.1 h5, hβ, div_mul_cancel₀ _ (mul_ne_zero (a3 t j) (a4 t j))]
  rw [hG] at h6
  exact h6

/-- Helper: **the gates of a GeGLU block vanish.** The density `f` does not occur in the output, so
its coefficients `(n c_j) (ñ c_j + n ċ_j) (n e_j)` in the derivative vanish. -/
private theorem gates_geglu_dgr [Nonempty T] {c e : Matrix d hid ℝ} {a : Matrix hid d ℝ}
    (ha : ∀ j, a j ≠ 0) {B : Set (Matrix T d ℝ)} (hB : IsOpen B)
    {W : Set (Matrix T hid ℝ × Matrix T hid ℝ)} (hW : IsOpen W) {U : Set (Matrix T d ℝ)}
    (hU : IsOpen U) {F : Matrix T d ℝ → Matrix T d ℝ}
    {p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ} {n₀ : Matrix T d ℝ}
    (hn₀ : n₀ ∈ B) (hc₀ : ∀ t j, (n₀ * c) t j ≠ 0) (he₀ : ∀ t j, (n₀ * e) t j ≠ 0)
    {y₀ : Matrix T hid ℝ × Matrix T hid ℝ} (hy₀ : y₀ ∈ W) (hout : outGated c e a n₀ y₀.1 ∈ U)
    (H : ∀ n ∈ B, ∀ y ∈ W, outGated c e a n y.1 ∈ U →
      dotGated c e a 1 n y.1 (Matrix.of fun t j => y.1 t j + 1 * (n * c) t j * y.2 t j)
        (tangentRMS p.1 n, p.2.1, p.2.2) = F (outGated c e a n y.1)) (j : hid) (x : d → ℝ) :
    gate_dgr p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) x = 0 := by
  classical
  obtain ⟨t⟩ := ‹Nonempty T›
  -- move one entry of `f`
  obtain ⟨s, hs, hsW, -⟩ := exists_move_dgr
    (V := (fun f : Matrix T hid ℝ => (y₀.1, f)) ⁻¹' W)
    (hW.preimage (continuous_const.prodMk continuous_id)) (u := y₀.2) hy₀ t j
  have h1 : ∀ᶠ n in 𝓝 n₀, (n ∈ B ∧ (n * c) t j ≠ 0 ∧ (n * e) t j ≠ 0) ∧
      outGated c e a n y₀.1 ∈ U := by
    refine ((hB.eventually_mem hn₀).and
      (((continuous_entry_dgr c t j).continuousAt.eventually_ne (hc₀ t j)).and
        ((continuous_entry_dgr e t j).continuousAt.eventually_ne (he₀ t j)))).and ?_
    have hc : Continuous fun n : Matrix T d ℝ =>
        (Matrix.of fun t j => (n * c) t j * y₀.1 t j * (n * e) t j : Matrix T hid ℝ) * a :=
      (continuous_matrix fun t j => ((continuous_entry_dgr c t j).mul continuous_const).mul
        (continuous_entry_dgr e t j)).matrix_mul continuous_const
    exact hc.continuousAt.eventually_mem (hU.mem_nhds hout)
  obtain ⟨A, hAs, hA, hA₀⟩ := eventually_nhds_iff.1 h1
  refine gate_eq_zero_dgr (β := 0) (e := fun i => e i j) t hA ⟨n₀, hA₀⟩ (fun n hn => ?_) x
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hAs n hn
  have e1 := (H n b1 _ hsW b4).trans (H n b1 y₀ hy₀ b4).symm
  rw [dotGated_eq_dgr, dotGated_eq_dgr] at e1
  have e2 := sub_eq_zero.2 (add_right_cancel e1)
  rw [← Matrix.sub_mul] at e2
  have e3 := single_mul_eq_zero_dgr (t := t) (r := (n * c) t j * s
    * gate_dgr p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) (n t) * (n * e) t j) (ha j) (by
      rw [← e2]
      congr 1
      ext t' j'
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hj : t = t' ∧ j = j'
      · obtain ⟨rfl, rfl⟩ := hj
        simp only [and_self, ite_true]
        ring
      · simp only [hj, ite_false]
        ring)
  rw [zero_mul]
  exact (mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right b3)).resolve_left (mul_ne_zero b2 hs)

/-! ### The count -/

omit [Fintype T] in
/-- Helper: for an antisymmetric `Z`, `ñ = n Z`. -/
private theorem tangentRMS_eq_mul_dgr {Z : Matrix d d ℝ} (hZ : ∀ x : d → ℝ, (x ᵥ* Z) ⬝ᵥ x = 0)
    (n : Matrix T d ℝ) : tangentRMS Z n = n * Z := by
  funext t
  show (n * Z) t - ((n t ᵥ* Z) ⬝ᵥ n t / (Fintype.card d : ℝ)) • n t = (n * Z) t
  rw [hZ, zero_div, zero_smul, sub_zero]

/-- Helper: a matrix `M` with `h M = 0` for all `h` in a nonempty open set is `0`. -/
private theorem eq_zero_of_mul_dgr [DecidableEq d] [Nonempty T] {M : Matrix d d ℝ}
    {I : Set (Matrix T d ℝ)} (hI : IsOpen I) (hIn : I.Nonempty) (h : ∀ x ∈ I, x * M = 0) :
    M = 0 := by
  obtain ⟨x₀, hx₀⟩ := hIn
  obtain ⟨t⟩ := ‹Nonempty T›
  refine Matrix.ext_of_single_vecMul fun i => ?_
  have hc : Continuous fun s : ℝ => x₀ + s • rowsEq T (Pi.single i (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : ∀ᶠ s : ℝ in 𝓝 0, x₀ + s • rowsEq T (Pi.single i (1 : ℝ)) ∈ I :=
    hc.continuousAt.eventually_mem (hI.mem_nhds (by simpa using hx₀))
  obtain ⟨s, hs, hs0⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have h1 := h _ hs
  rw [Matrix.add_mul, h _ hx₀, zero_add, Matrix.smul_mul] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left hs0
  rw [Matrix.vecMul_zero]
  exact congrFun h2 t

/-- Helper: **the count for a gated block with `ε > 0`,** from the count without normalization on
the open set `N_ε(B)`. Once the gates vanish, `Z` is antisymmetric and `ñ = n Z`, so the
hypothesis is the one without normalization; there the space `K` of the directions with `Z' = 0`
contains a direction over every matrix `Z`, so its part over the antisymmetric `Z` is smaller by
`d² - d (d - 1) / 2`. -/
private theorem freeCountRMS_gated_dgr [DecidableEq d] [Nonempty T] {ε : ℝ} (hε : 0 < ε)
    (hd : 2 ≤ Fintype.card d) {c e : Matrix d hid ℝ} {a : Matrix hid d ℝ}
    (hc : ∀ j, (fun i => c i j) ≠ 0) (he : ∀ j, (fun i => e i j) ≠ 0)
    (har : a.rank = Fintype.card d) {Y : Type*} [TopologicalSpace Y] {P : Y → Matrix T hid ℝ}
    (hP : IsOpenMap P) (S : Matrix T d ℝ × Y → Matrix T hid ℝ) {B : Set (Matrix T d ℝ)}
    (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0)
    {W : Set Y} (hW : IsOpen W) (hWn : W.Nonempty) {O : Set (Matrix T d ℝ)}
    (hO : ∀ h ∈ B, ∀ y ∈ W, outGated c e a (rmsNorm ε h) (P y) ∈ O)
    (hfc : ∀ B' : Set (Matrix T d ℝ), IsOpen B' → IsPreconnected B' → B'.Nonempty →
      (∀ n ∈ B', ∀ t, n t ≠ 0) → (∀ n ∈ B', ∀ y ∈ W, outGated c e a (chi0 false n) (P y) ∈ O) →
      FreeCount false B' W (fun p => outGated c e a p.1 (P p.2))
        (fun p => dotGated c e a 1 p.1 (P p.2) (S p)) O (symDim false d + Fintype.card hid))
    (hgate : ∀ (B' U : Set (Matrix T d ℝ)) (F : Matrix T d ℝ → Matrix T d ℝ)
      (p : Matrix d d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) (n₀ : Matrix T d ℝ) (y₀ : Y),
      IsOpen B' → IsOpen U → n₀ ∈ B' → (∀ t j, (n₀ * c) t j ≠ 0) → (∀ t j, (n₀ * e) t j ≠ 0) →
      y₀ ∈ W → outGated c e a n₀ (P y₀) ∈ U →
      (∀ n ∈ B', ∀ y ∈ W, outGated c e a n (P y) ∈ U →
        dotGated c e a 1 n (P y) (S (n, y)) (tangentRMS p.1 n, p.2.1, p.2.2)
          = F (outGated c e a n (P y))) →
      ∀ j x, gate_dgr p.1 (fun i => c i j) (fun i => p.2.1 i (Sum.inl j)) x = 0) :
    FreeCountRMS ε B W (fun p => outGated c e a p.1 (P p.2))
      (fun p => dotGated c e a 1 p.1 (P p.2) (S p)) O
      (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card hid) := by
  have hj : Nonempty hid := by
    have h1 := Matrix.rank_le_card_height a
    exact Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j₀⟩ := hj
  -- the open set `B' = N_ε(B)`
  obtain ⟨B', hB'⟩ : ∃ B', B' = (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) '' B := ⟨_, rfl⟩
  have hBo' : IsOpen B' := hB' ▸ isOpen_image_rmsNorm_dgr hε hB
  have hBc' : IsPreconnected B' := hB' ▸ hBc.image _
    ((analyticOnNhd_rmsNorm (T := T) (d := d) hε).continuousOn.mono (Set.subset_univ _))
  have hBn' : B'.Nonempty := hB' ▸ hBn.image _
  have hB0' : ∀ n ∈ B', ∀ t, n t ≠ 0 := by
    rw [hB']
    rintro _ ⟨h, hh, rfl⟩ t
    exact rmsNorm_ne_zero_dgr hε (hB0 h hh t)
  have hO' : ∀ n ∈ B', ∀ y ∈ W, outGated c e a n (P y) ∈ O := by
    rw [hB']
    rintro _ ⟨h, hh, rfl⟩ y hy
    exact hO h hh y hy
  have hmem : ∀ h ∈ B, rmsNorm ε h ∈ B' := fun h hh => hB' ▸ Set.mem_image_of_mem _ hh
  obtain ⟨Zp, K, hK, H⟩ := hfc B' hBo' hBc' hBn' hB0' hO'
  refine ⟨Zp, K ⊓ (antisymmetric d).comap (LinearMap.fst ℝ (Matrix d d ℝ)
    (Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ)), ?_, fun p U F hU hOU hF => ?_⟩
  · -- over every `Z` there is the direction with `ċ = -Z c`, `ė = -Z e`, `ȧ = 0`
    have hsurj : ∀ Z : Matrix d d ℝ, ∃ w, (Z, w) ∈ K := by
      intro Z
      obtain ⟨ρ, hρ⟩ : ∃ ρ : Matrix d (hid ⊕ hid) ℝ,
        ρ = Matrix.of fun i => Sum.elim (fun j => -(Z * c) i j) fun j => -(Z * e) i j := ⟨_, rfl⟩
      have h1 : ∀ (n : Matrix T d ℝ) t j, (n * ρ) t (Sum.inl j) = -((n * Z) * c) t j := by
        intro n t j
        rw [Matrix.mul_assoc, ← Matrix.neg_apply, ← Matrix.mul_neg, hρ]
        rfl
      have h2 : ∀ (n : Matrix T d ℝ) t j, (n * ρ) t (Sum.inr j) = -((n * Z) * e) t j := by
        intro n t j
        rw [Matrix.mul_assoc, ← Matrix.neg_apply, ← Matrix.mul_neg, hρ]
        rfl
      have h3 : ∀ n P s, dotGated c e a 1 n P s ((n * Z : Matrix T d ℝ), ρ, 0) = 0 := by
        intro n P s
        unfold dotGated
        have h4 : (Matrix.of fun t j => s t j * (((n * Z) * c) t j
              + (1 : ℝ)⁻¹ * (n * ρ) t (Sum.inl j)) * (n * e) t j
            + scaledUnits c n P t j * (((n * Z) * e) t j + (n * ρ) t (Sum.inr j))
              : Matrix T hid ℝ) = 0 := by
          ext t j
          rw [Matrix.of_apply, h1, h2, inv_one, one_mul, add_neg_cancel, add_neg_cancel, mul_zero,
            mul_zero, zero_mul, add_zero]
          rfl
        dsimp only
        rw [h4, Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero]
      obtain ⟨h5, h6⟩ := H (Z, ρ, 0) Set.univ (fun _ => 0) isOpen_univ
        (by rw [closure_univ]; exact Set.subset_univ _) (fun h => absurd h (by decide))
        fun n _ y _ _ t => ⟨0, by
          rw [zero_smul]
          exact congrFun ((congrArg (fun M : Matrix T d ℝ => M - 0) (h3 n (P y) (S (n, y)))).trans
            (sub_zero _)) t, fun _ => rfl⟩
      refine ⟨_, h6 ?_⟩
      -- the outputs at one `n` form an open set, so `Z' = 0`
      obtain ⟨n, hn, hzc, hze, y₀, hy₀, -⟩ := exists_point_dgr hc he har hBo' hBn' hP hW hWn
        (U := Set.univ) fun _ _ _ _ => by rw [closure_univ]; trivial
      refine eq_zero_of_mul_dgr (isOpen_out_dgr har hzc hze hP hW) ⟨_, y₀, hy₀, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      funext t
      obtain ⟨s, h7, h8⟩ := h5 n hn y hy t
      rw [h8 rfl, zero_smul] at h7
      have h9 : ((0 : Matrix T d ℝ) - outGated c e a n (P y) * Zp (Z, ρ, 0)) t = 0 := by
        rw [← h3 n (P y) (S (n, y))]
        exact h7
      rw [zero_sub] at h9
      exact neg_eq_zero.1 h9
    have h1 := finrank_inf_comap_dgr K hsurj (antisymmetric d)
    rw [finrank_antisymmetric, Module.finrank_matrix, Module.finrank_self, mul_one] at h1
    have h2 : Module.finrank ℝ K ≤ Fintype.card d * Fintype.card d + Fintype.card hid := by
      rw [← sq]
      exact hK
    omega
  · -- the gates vanish, so `Z` is antisymmetric
    have hF' : ∀ n ∈ B', ∀ y ∈ W, outGated c e a n (P y) ∈ U →
        dotGated c e a 1 n (P y) (S (n, y)) (tangentRMS p.1 n, p.2.1, p.2.2)
          = F (outGated c e a n (P y)) := by
      rw [hB']
      rintro _ ⟨h, hh, rfl⟩ y hy hy'
      exact hF h hh y hy hy'
    obtain ⟨n₀, hn₀, hc₀, he₀, y₀, hy₀, hU₀⟩ := exists_point_dgr hc he har hBo' hBn' hP hW hWn
      (U := U) fun n hn y hy => hOU (hO' n hn y hy)
    obtain ⟨hZ, hZ'⟩ := antisymm_of_gate_dgr (hc j₀)
      (hgate B' U F p n₀ y₀ hBo' hU hn₀ hc₀ he₀ hy₀ hU₀ hF' j₀)
    -- the count without normalization
    obtain ⟨h1, h2⟩ := H p U F hU hOU (fun h => absurd h (by decide))
      fun n hn y hy hy' t => ⟨0, by
        have h3 := hF' n hn y hy hy'
        rw [tangentRMS_eq_mul_dgr hZ'] at h3
        rw [zero_smul]
        exact congrFun (sub_eq_zero.2 h3) t, fun _ => rfl⟩
    refine ⟨fun h hh y hy => ?_, fun hp => ⟨h2 hp, hZ⟩⟩
    rw [tangentRMS_eq_mul_dgr hZ']
    funext t
    obtain ⟨s, h7, h8⟩ := h1 _ (hmem h hh) y hy t
    rw [h8 rfl, zero_smul] at h7
    exact sub_eq_zero.1 h7

/-! ### The data of the step for a block with hidden units -/

omit [Fintype T] in
/-- Helper: `FreeCountRMS` does not depend on the names of the columns of the read and of the rows
of the write. -/
private theorem freeCountRMS_reindex_dgr {ε : ℝ} {r w r' w' : Type} [Fintype r] [Fintype w]
    [Fintype r'] [Fintype w'] (er : r' ≃ r) (ew : w' ≃ w) {Y : Type*} {B : Set (Matrix T d ℝ)}
    {W : Set Y} {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ → Matrix T d ℝ}
    {O : Set (Matrix T d ℝ)} {N : ℕ} (h : FreeCountRMS ε B W out dotl O N) :
    FreeCountRMS ε B W out (fun p q => dotl p (reindex_b7 er ew q)) O N := by
  obtain ⟨Zp, K, hK, H⟩ := h
  refine ⟨Zp ∘ₗ reindex_b7 er ew, K.comap (reindex_b7 er ew), ?_,
    fun p U F hU hOU hp => H (reindex_b7 er ew p) U F hU hOU hp⟩
  let l : K.comap (reindex_b7 (T := d) (d := d) er ew) →ₗ[ℝ] K :=
    ((reindex_b7 er ew) ∘ₗ Submodule.subtype _).codRestrict K fun p => p.2
  refine (LinearMap.finrank_le_finrank_of_injective (f := l) fun p q e => ?_).trans hK
  exact Subtype.ext (reindex_injective_b7 er ew (congrArg Subtype.val e))

/-- Helper: **the data of the step for a block with hidden units and `ε > 0`**, in the names of the
hidden units: `v` is the row of the hidden state before the block, `v₀` that of `N_ε(1 v)`, the read
columns `c_j` have `v₀ c_j > 0`, and the free variables tend to `y₀`, where the output is `1 v'`. -/
private theorem nonempty_blockDataRMS_of_units_dgr {L : ℕ} [Nonempty T] {A : Arch T d L} {k : Fin L}
    {ε : ℝ} (hε : 0 < ε)
    {hid r w : Type} [Fintype hid] [Fintype r] [Fintype w] (er : A.r k ≃ r) (ew : A.w k ≃ w)
    {f : Matrix T r ℝ → Matrix T w ℝ} (hfa : AnalyticOnNhd ℝ f Set.univ)
    (hf : ∀ M, A.f k M = (f (M.submatrix id er.symm)).submatrix id ew) {Y : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (y₀ : Y) {v v₀ v' : d → ℝ}
    (hv0 : v ≠ 0) (hχv : rmsNorm ε (rowsEq T v) = rowsEq T v₀) {c : Matrix d hid ℝ}
    (hc : ∀ j, 0 < (v₀ ᵥ* c) j) {O : Set (Matrix T d ℝ)} (hO : O ∈ 𝓝 (rowsEq T v')) {N : ℕ}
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
    (hcount : ∀ (B : Set (Matrix T d ℝ)) (W : Set Y), IsOpen B → IsPreconnected B → B.Nonempty →
      (∀ h ∈ B, ∀ t, h t ≠ 0) → IsOpen W → W.Nonempty →
      (∀ h ∈ B, ∀ y ∈ W, out (rmsNorm ε h, y) ∈ O) → ∃ lam : ℝ, 0 < lam ∧
        FreeCountRMS ε B W out (fun p q => (∑ a ∈ S, lam ^ a • dot a p) q) O N) :
    Nonempty (BlockDataRMS A k ε N O) := by
  classical
  have hχc : ContinuousAt (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) (rowsEq T v) :=
    (analyticOnNhd_rmsNorm (T := T) (d := d) hε _ (Set.mem_univ _)).continuousAt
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
  -- the outputs lie in `O` near `(1 v₀, y₀)`
  have hN3 : ∀ᶠ p : Matrix T d ℝ × Y in 𝓝 (rowsEq T v) ×ˢ 𝓝 y₀, out (rmsNorm ε p.1, p.2) ∈ O := by
    have h1 : Tendsto (fun p : Matrix T d ℝ × Y => (rmsNorm ε p.1, p.2)) (𝓝 (rowsEq T v) ×ˢ 𝓝 y₀)
        (𝓝 (rowsEq T v₀, y₀)) := by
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
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply]
  obtain ⟨lam₁, hlam₁, hcnt⟩ := hcount _ _ Metric.isOpen_ball hBc ⟨_, hBv⟩
    (fun h hh => (hB h hh).1.1) Metric.isOpen_ball ⟨_, hWy⟩ hmem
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
      refine ⟨lam₂, hlam₂, _, hBv, y₂, hy₂, fun u hu => ?_⟩
      rw [hsum, hχv] at hu
      exact (injective_iff_map_eq_zero _).1 (injective_fderiv_rmsNorm (T := T) hε (rowsEq T v)) u
        (hinj₂ _ hu)
    count := by
      refine ⟨lam₁, hlam₁, ?_⟩
      have h1 := freeCountRMS_reindex_dgr er ew hcnt
      have h2 : (fun p q => (∑ a ∈ S, lam₁ ^ a • (dot a p).comp e) q)
          = fun p q => (∑ a ∈ S, lam₁ ^ a • dot a p) (reindex_b7 er ew q) :=
        funext fun p => funext fun q => hsum lam₁ p q
      rw [h2]
      exact h1 }⟩

/-! ### Gated blocks -/

omit [Fintype T] [Fintype d] in
/-- Helper: the map of a gated block, in the names of the hidden units. -/
private theorem gated_f_eq_dgr {L : ℕ} {A : Arch T d L} {k : Fin L} {σ : ℝ → ℝ} {hid : Type}
    (hb : IsGatedBlock A k σ hid) (M : Matrix T (A.r k) ℝ) :
    A.f k M = ((fun M' : Matrix T (hid ⊕ hid) ℝ =>
      (Matrix.of fun t j => σ (M' t (Sum.inl j)) * M' t (Sum.inr j) : Matrix T hid ℝ))
        (M.submatrix id hb.er.symm)).submatrix id hb.ew := by
  ext t p
  rw [hb.f_eq]
  rfl

/-- Helper: the read of a gated block: the gates `λ c_j` and the values `e_j`. -/
private def gatedRead_dgr {hid : Type} (c e : Matrix d hid ℝ) (lam : ℝ) : Matrix d (hid ⊕ hid) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => lam * c i j) fun j => e i j

omit [Fintype T] in
/-- Helper: what the gates read. -/
private theorem mul_gatedRead_inl_dgr {hid : Type} (c e : Matrix d hid ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) (t : T) (j : hid) :
    (n * gatedRead_dgr c e lam) t (Sum.inl j) = lam * (n * c) t j := by
  show ∑ i, n t i * (lam * c i j) = lam * ∑ i, n t i * c i j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype T] in
/-- Helper: what the values read. -/
private theorem mul_gatedRead_inr_dgr {hid : Type} (c e : Matrix d hid ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) (t : T) (j : hid) :
    (n * gatedRead_dgr c e lam) t (Sum.inr j) = (n * e) t j := rfl

omit [Fintype T] in
/-- Helper: the derivative of the output of a gated block along a line. -/
private theorem hasDerivAt_gated_dgr {hid : Type} [Fintype hid] {σ σ' : ℝ → ℝ}
    (hσ : ∀ x, HasDerivAt σ (σ' x) x) (n x : Matrix T d ℝ) (R ρ : Matrix d (hid ⊕ hid) ℝ)
    (V ω : Matrix hid d ℝ) (t : T) (i : d) :
    HasDerivAt (fun τ : ℝ => ((Matrix.of fun t j =>
        σ (((n + τ • x) * (R + τ • ρ)) t (Sum.inl j)) * ((n + τ • x) * (R + τ • ρ)) t (Sum.inr j)
          : Matrix T hid ℝ) * (V + τ • ω)) t i)
      (((Matrix.of fun t j => σ' ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inl j)
            * (n * R) t (Sum.inr j)
          + σ ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inr j)) * V
        + (Matrix.of fun t j => σ ((n * R) t (Sum.inl j)) * (n * R) t (Sum.inr j)) * ω) t i) 0 := by
  have h0 : (n + (0 : ℝ) • x) * (R + (0 : ℝ) • ρ) = n * R := by
    rw [zero_smul, zero_smul, add_zero, add_zero]
  have h1 := hasDerivAt_mul_write_b7
    (F := fun τ : ℝ => (Matrix.of fun t j =>
        σ (((n + τ • x) * (R + τ • ρ)) t (Sum.inl j)) * ((n + τ • x) * (R + τ • ρ)) t (Sum.inr j)
          : Matrix T hid ℝ))
    (F' := Matrix.of fun t j => σ' ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inl j)
            * (n * R) t (Sum.inr j)
          + σ ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inr j)) (fun t j => by
      have h2 := hasDerivAt_mul_line_b7 n x R ρ t (Sum.inl j)
      have h3 := hasDerivAt_mul_line_b7 n x R ρ t (Sum.inr j)
      have h4 : HasDerivAt (fun τ : ℝ => σ (((n + τ • x) * (R + τ • ρ)) t (Sum.inl j)))
          (σ' ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inl j)) 0 :=
        HasDerivAt.comp_of_eq (0 : ℝ) (hσ _) h2 (by rw [h0])
      have h5 := h4.fun_mul h3
      simp only [h0] at h5
      exact h5) V ω t i
  simp only [h0] at h1
  exact h1

omit [Fintype T] in
/-- Helper: the derivative of the output of a gated block in the input, at `P = 1`, `s₁ = 0`,
`x = 1`, `λ = 1`. -/
private theorem dotGated_limit_dgr {hid : Type} [Fintype hid] (c e : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (n X : Matrix T d ℝ) :
    dotGated c e a 1 n (Matrix.of fun _ _ => 1)
        (Matrix.of fun t j => (Matrix.of fun _ _ => (1 : ℝ) : Matrix T hid ℝ) t j
          + 1 * ((n * c) t j * (0 : Matrix T hid ℝ) t j)) (X, 0, 0)
      = (Matrix.of fun t j => (X * c) t j * (n * e) t j + (n * c) t j * (X * e) t j) * a := by
  have e1 : n * (0 : Matrix d (hid ⊕ hid) ℝ) = 0 := Matrix.mul_zero _
  have e2 : (Matrix.of fun t j => scaledUnits c n (Matrix.of fun _ _ => 1) t j * (n * e) t j)
      * (0 : Matrix hid d ℝ) = 0 := Matrix.mul_zero _
  ext t i
  show (∑ j, (((1 : ℝ) + 1 * ((n * c) t j * 0))
      * ((X * c) t j + (1 : ℝ)⁻¹ * (n * (0 : Matrix d (hid ⊕ hid) ℝ)) t (Sum.inl j)) * (n * e) t j
      + (n * c) t j * 1 * ((X * e) t j + (n * (0 : Matrix d (hid ⊕ hid) ℝ)) t (Sum.inr j))) * a j i)
    + 1 * ((Matrix.of fun t j => scaledUnits c n (Matrix.of fun _ _ => 1) t j * (n * e) t j)
        * (0 : Matrix hid d ℝ)) t i
      = ∑ j, ((X * c) t j * (n * e) t j + (n * c) t j * (X * e) t j) * a j i
  rw [e1, e2]
  have e3 : ∀ j, (0 : Matrix T (hid ⊕ hid) ℝ) t j = 0 := fun _ => rfl
  have e4 : (0 : Matrix T d ℝ) t i = 0 := rfl
  rw [e4, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e3, e3]
  ring

/-- Helper: **the data of the step for a gated block with `ε > 0`**, when the gate is
`σ(λ m) = λ m P` with the derivative `P + λ m s₁`, where `P` and `s₁` are functions of a free family
`w_λ(m)` with the limit `y₀`, at which `P = 1` and `s₁ = 0`. -/
private theorem nonempty_blockDataRMS_gated_dgr [DecidableEq d] {L : ℕ} [Nonempty T]
    {A : Arch T d L} {k : Fin L} {ε : ℝ} (hε : 0 < ε) (hid : Type) [Fintype hid] {σ σ' : ℝ → ℝ}
    (hb : IsGatedBlock A k σ hid) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hσ : ∀ x, HasDerivAt σ (σ' x) x)
    (hd : 2 ≤ Fintype.card d) (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0)
    (O : Set (Matrix T d ℝ)) (hO : O ∈ 𝓝 (rowsEq T v')) {Y : Type u} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (y₀ : Y) {P s₁ : Y → Matrix T hid ℝ}
    (hPa : AnalyticOnNhd ℝ P Set.univ) (hsa : AnalyticOnNhd ℝ s₁ Set.univ)
    (hP0 : P y₀ = Matrix.of fun _ _ => 1) (hs0 : s₁ y₀ = 0) (hPo : IsOpenMap P)
    (wf : ℝ → Matrix T hid ℝ → Y)
    (hwf : ∀ lam : ℝ, 0 < lam → ∀ m t j, σ (lam * m t j) = lam * (m t j * P (wf lam m) t j))
    (hwf' : ∀ lam : ℝ, 0 < lam → ∀ m t j,
      σ' (lam * m t j) = P (wf lam m) t j + lam * (m t j * s₁ (wf lam m) t j))
    (hfree : ∀ (π : hid → d) (μ : hid → ℝ), (∀ (a : ℚ) (κ κ' : hid → ℚ),
        (a : ℝ) + ∑ j, (κ j : ℝ) * μ j + ∑ j, (κ' j : ℝ) * μ j ^ 2 = 0 → a = 0 ∧ κ = 0 ∧ κ' = 0) →
      ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) → ∀ δ : ℝ, 0 < δ →
      (∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * readCol_b7 π μ) t j) → ∀ W : Set Y, IsOpen W →
        IsPreconnected W → y₀ ∈ W →
          FreeFamily B W fun lam h => wf lam (rmsNorm ε h * readCol_b7 π μ))
    (hcount : ∀ (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ), (∀ j, (fun i => c i j) ≠ 0) →
      (∀ j, (fun i => e i j) ≠ 0) → 2 ≤ e.rank → (∀ j, a j ≠ 0) → a.rank = Fintype.card d →
      ∀ (B : Set (Matrix T d ℝ)) (W : Set Y), IsOpen B → IsPreconnected B → B.Nonempty →
      (∀ h ∈ B, ∀ t, h t ≠ 0) → IsOpen W → W.Nonempty →
      (∀ h ∈ B, ∀ y ∈ W, outGated c e a (rmsNorm ε h) (P y) ∈ O) →
        FreeCountRMS ε B W (fun p => outGated c e a p.1 (P p.2))
          (fun p => dotGated c e a 1 p.1 (P p.2)
            (Matrix.of fun t j => P p.2 t j + 1 * ((p.1 * c) t j * s₁ p.2 t j)))
          O (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card hid)) :
    Nonempty (BlockDataRMS A k ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card hid) O) := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights: `v₀ = (1/2) 1`, `c_j = e_{π j} + μ_j 1`, `e_j = e_{π j}`, and `a_j` with
  -- `∑ (v₀ c_j) (v₀ e_j) a_j = v'`, where `v₀ e_j = 1/2`
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hW
  obtain ⟨π, hπ⟩ : ∃ π : hid → d, Function.Surjective π :=
    ⟨_, Function.invFun_surjective ι.injective⟩
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu_b7 hid
  obtain ⟨v₀, hv₀1⟩ : ∃ v₀ : d → ℝ, v₀ = (1 / 2 : ℝ) • 1 := ⟨_, rfl⟩
  have hv₀i : ∀ i, v₀ i = 1 / 2 := fun i => by
    rw [hv₀1]
    exact mul_one _
  have hv₀ : v₀ ≠ 0 := fun h => by
    have h1 := hv₀i (Classical.arbitrary d)
    rw [h] at h1
    norm_num at h1
  obtain ⟨A₀, hA₀⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    hv₀ hv'
  obtain ⟨c, hcdef⟩ : ∃ c, c = readCol_b7 π μ := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : Matrix d hid ℝ, e = valCol_b7 π := ⟨_, rfl⟩
  have hc : ∀ j, 0 < (v₀ ᵥ* c) j := fun j => by
    rw [hcdef, vecMul_readCol_b7]
    have := hμ0 j
    simp only [hv₀i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    positivity
  have he : ∀ j, (v₀ ᵥ* e) j = 1 / 2 := fun j => by
    rw [hedef, vecMul_valCol_b7, hv₀i]
  obtain ⟨a, hadef⟩ : ∃ a, a = writeRow_b7 π A₀ (v₀ ᵥ* c) := ⟨_, rfl⟩
  have har : a.rank = Fintype.card d := hadef ▸ rank_writeRow_b7 hπ A₀ hc
  have ha0 : ∀ j, a j ≠ 0 := hadef ▸ writeRow_ne_zero_b7 π A₀ hc
  have hv0 : Real.sqrt (ε / 3) • (1 : d → ℝ) ≠ 0 :=
    smul_ne_zero (Real.sqrt_pos.2 (by linarith)).ne' one_ne_zero
  have hχv : rmsNorm ε (rowsEq T (Real.sqrt (ε / 3) • (1 : d → ℝ))) = rowsEq T v₀ := by
    rw [hv₀1]
    exact rmsNorm_rowsEq_dgr hε
  have hcol : ∀ (c : Matrix d hid ℝ) j, 0 < (v₀ ᵥ* c) j → (fun i => c i j) ≠ 0 :=
    fun c j h2 h => by
      have h1 : (v₀ ᵥ* c) j = v₀ ⬝ᵥ fun i => c i j := rfl
      rw [h1, h, dotProduct_zero] at h2
      exact lt_irrefl _ h2
  have hc0 := fun j => hcol c j (hc j)
  have he0 := fun j => hcol e j (by rw [he]; norm_num)
  have her : 2 ≤ e.rank := hedef ▸ hd.trans (rank_valCol_b7 hπ)
  -- the derivative of the output, by powers of `λ`: `Px = P ⊙ x`, `sx = z ⊙ s₁ ⊙ x`, `zP = z ⊙ P`,
  -- `u = z ⊙ P ⊙ x`
  let Px : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p => had_b7 (P p.2) (p.1 * e)
  let sx : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p =>
    had_b7 (had_b7 (p.1 * c) (s₁ p.2)) (p.1 * e)
  let zP : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p => scaledUnits c p.1 (P p.2)
  let u : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p => had_b7 (zP p) (p.1 * e)
  let dot : ℤ → Matrix T d ℝ × Y →
      (Matrix T d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ := fun b p =>
    laurent_b7 (pieceR_b7 (Px p) p.1 Sum.inl a)
      ((pieceX_b7 (Px p) c a + pieceR_b7 (sx p) p.1 Sum.inl a)
        + (pieceX_b7 (zP p) e a + pieceR_b7 (zP p) p.1 Sum.inr a))
      (pieceX_b7 (sx p) c a + pieceW_b7 (u p)) b
  have hdotE : ∀ lam : ℝ, 0 < lam → ∀ p q, (∑ b ∈ ({-1, 0, 1} : Finset ℤ), lam ^ b • dot b p) q
      = dotGated c e a lam p.1 (P p.2)
        (Matrix.of fun t j => P p.2 t j + lam * ((p.1 * c) t j * s₁ p.2 t j)) q :=
    fun lam hlam p q => by
    refine (sum_laurent_b7 _ _ _ lam q).trans ?_
    ext t i
    show lam⁻¹ * (∑ j, P p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
      + (((∑ j, P p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i)
        + ∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
        + ((∑ j, (p.1 * c) t j * P p.2 t j * (q.1 * e) t j * a j i)
          + ∑ j, (p.1 * c) t j * P p.2 t j * (p.1 * q.2.1) t (Sum.inr j) * a j i))
      + lam * ((∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i)
        + (u p * q.2.2) t i)
      = (∑ j, ((P p.2 t j + lam * ((p.1 * c) t j * s₁ p.2 t j))
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t (Sum.inl j)) * (p.1 * e) t j
          + (p.1 * c) t j * P p.2 t j * ((q.1 * e) t j + (p.1 * q.2.1) t (Sum.inr j))) * a j i)
        + lam * (u p * q.2.2) t i
    have h1 : ∑ j, ((P p.2 t j + lam * ((p.1 * c) t j * s₁ p.2 t j))
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t (Sum.inl j)) * (p.1 * e) t j
          + (p.1 * c) t j * P p.2 t j * ((q.1 * e) t j + (p.1 * q.2.1) t (Sum.inr j))) * a j i
        = lam⁻¹ * (∑ j, P p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
          + (∑ j, P p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i)
          + (∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
          + (∑ j, (p.1 * c) t j * P p.2 t j * (q.1 * e) t j * a j i)
          + (∑ j, (p.1 * c) t j * P p.2 t j * (p.1 * q.2.1) t (Sum.inr j) * a j i)
          + lam * ∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
      linear_combination
        ((p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i) * h2
    rw [h1]
    ring
  have hfst : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => p.1) Set.univ := analyticOnNhd_fst
  have hP : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => P p.2) Set.univ :=
    hPa.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hs : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => s₁ p.2) Set.univ :=
    hsa.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hz : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => p.1 * c) Set.univ :=
    analyticOnNhd_mul_b7 hfst analyticOnNhd_const
  have hx : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => p.1 * e) Set.univ :=
    analyticOnNhd_mul_b7 hfst analyticOnNhd_const
  have hPx : AnalyticOnNhd ℝ Px Set.univ := analyticOnNhd_had_b7 hP hx
  have hsx : AnalyticOnNhd ℝ sx Set.univ := analyticOnNhd_had_b7 (analyticOnNhd_had_b7 hz hs) hx
  have hzP : AnalyticOnNhd ℝ zP Set.univ := analyticOnNhd_had_b7 hz hP
  have hu : AnalyticOnNhd ℝ u Set.univ := analyticOnNhd_had_b7 hzP hx
  have hfa : AnalyticOnNhd ℝ (fun M' : Matrix T (hid ⊕ hid) ℝ =>
      (Matrix.of fun t j => σ (M' t (Sum.inl j)) * M' t (Sum.inr j) : Matrix T hid ℝ))
      Set.univ := analyticOnNhd_of_entry_b7 fun t j =>
    (hσa.comp (analyticOnNhd_entry_b7 analyticOnNhd_id t (Sum.inl j)) (Set.mapsTo_univ _ _)).mul
      (analyticOnNhd_entry_b7 analyticOnNhd_id t (Sum.inr j))
  -- the output of the hidden units is `λ u`
  have hmap : ∀ (n : Matrix T d ℝ) (lam : ℝ), 0 < lam → (Matrix.of fun t j =>
      σ ((n * gatedRead_dgr c e lam) t (Sum.inl j)) * (n * gatedRead_dgr c e lam) t (Sum.inr j)
        : Matrix T hid ℝ) = lam • u (n, wf lam (n * c)) := fun n lam hlam => by
    ext t j
    show σ ((n * gatedRead_dgr c e lam) t (Sum.inl j)) * (n * gatedRead_dgr c e lam) t (Sum.inr j)
      = lam * ((n * c) t j * P (wf lam (n * c)) t j * (n * e) t j)
    rw [mul_gatedRead_inl_dgr, mul_gatedRead_inr_dgr, hwf lam hlam, mul_assoc]
  refine nonempty_blockDataRMS_of_units_dgr hε hb.er hb.ew hfa (gated_f_eq_dgr hb) y₀ hv0 hχv hc hO
    (gatedRead_dgr c e) (fun lam => lam⁻¹ • a) (fun lam n => wf lam (n * c))
    (out := fun p => u p * a) (analyticOnNhd_mul_b7 hu analyticOnNhd_const) ?_ {-1, 0, 1} dot
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the output at `P = 1`
    funext t
    show (fun j : hid => (v₀ ᵥ* c) j * P y₀ t j * (v₀ ᵥ* e) j) ᵥ* a = v'
    have h1 : (fun j : hid => (v₀ ᵥ* c) j * P y₀ t j * (v₀ ᵥ* e) j)
        = fun j => (v₀ ᵥ* c) j * v₀ (π j) := funext fun j => by
      rw [he, hP0, hv₀i]
      exact congrArg (fun x : ℝ => x * (1 / 2)) (mul_one _)
    rw [h1, hadef]
    exact (sum_mul_writeRow_b7 hπ A₀ hc v₀).trans hA₀
  · intro b _ q
    refine analyticOnNhd_laurent_b7 (analyticOnNhd_pieceR_b7 hPx hfst Sum.inl a q) ?_ ?_ b
    · exact ((analyticOnNhd_pieceX_b7 hPx c a q).add
        (analyticOnNhd_pieceR_b7 hsx hfst Sum.inl a q)).add
          ((analyticOnNhd_pieceX_b7 hzP e a q).add
            (analyticOnNhd_pieceR_b7 hzP hfst Sum.inr a q))
    · exact (analyticOnNhd_pieceX_b7 hsx c a q).add (analyticOnNhd_pieceW_b7 hu q)
  · intro lam hlam n
    refine (congrArg (fun y : Matrix T hid ℝ => y * (lam⁻¹ • a)) (hmap n lam hlam)).trans ?_
    show (lam • u _) * (lam⁻¹ • a) = u _ * a
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  · intro lam hlam n q t i
    have h1 := hasDerivAt_gated_dgr hσ n q.1 (gatedRead_dgr c e lam) q.2.1 (lam⁻¹ • a) q.2.2 t i
    rw [hmap n lam hlam] at h1
    refine h1.congr_deriv (Eq.symm ?_)
    refine (congrFun (congrFun (hdotE lam hlam (n, _) q) t) i).trans ?_
    show (∑ j, ((P (wf lam (n * c)) t j + lam * ((n * c) t j * s₁ (wf lam (n * c)) t j))
          * ((q.1 * c) t j + lam⁻¹ * (n * q.2.1) t (Sum.inl j)) * (n * e) t j
          + (n * c) t j * P (wf lam (n * c)) t j * ((q.1 * e) t j + (n * q.2.1) t (Sum.inr j)))
            * a j i)
        + (lam • (u (n, wf lam (n * c)) * q.2.2)) t i
      = (∑ j, (σ' ((n * gatedRead_dgr c e lam) t (Sum.inl j))
          * ((q.1 * gatedRead_dgr c e lam) t (Sum.inl j) + (n * q.2.1) t (Sum.inl j))
            * (n * gatedRead_dgr c e lam) t (Sum.inr j)
          + σ ((n * gatedRead_dgr c e lam) t (Sum.inl j))
            * ((q.1 * gatedRead_dgr c e lam) t (Sum.inr j) + (n * q.2.1) t (Sum.inr j)))
            * (lam⁻¹ * a j i))
        + ((lam • u (n, wf lam (n * c))) * q.2.2) t i
    rw [Matrix.smul_mul]
    refine congrArg (fun x : ℝ => x + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_gatedRead_inl_dgr, mul_gatedRead_inl_dgr, mul_gatedRead_inr_dgr, mul_gatedRead_inr_dgr,
      hwf lam hlam, hwf' lam hlam]
    have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
    linear_combination (-((P (wf lam (n * c)) t j
        + lam * ((n * c) t j * s₁ (wf lam (n * c)) t j)) * (q.1 * c) t j * (n * e) t j
        + (n * c) t j * P (wf lam (n * c)) t j * ((q.1 * e) t j + (n * q.2.1) t (Sum.inr j)))
          * a j i) * h2
  · subst hcdef
    exact hfree π μ hμ
  · -- `P ↦ (z ⊙ P ⊙ x) a` is open
    intro W hWo
    have h1 := isOpenMap_had_mul_b7 har
      (Z := had_b7 (rowsEq T v₀ * c) (rowsEq T v₀ * e))
      (fun _ j => mul_ne_zero (hc j).ne' (by
        show (v₀ ᵥ* e) j ≠ 0
        rw [he]; norm_num)) _ (hPo W hWo)
    rw [Set.image_image] at h1
    have h2 : (fun y : Y => had_b7 (had_b7 (rowsEq T v₀ * c)
        (rowsEq T v₀ * e)) (P y) * a) = fun y => u (rowsEq T v₀, y) * a :=
      funext fun y => by
        have h3 : had_b7 (had_b7 (rowsEq T v₀ * c) (rowsEq T v₀ * e)) (P y)
            = u (rowsEq T v₀, y) := by
          ext t j
          exact mul_right_comm _ _ _
        rw [h3]
    rw [h2] at h1
    exact h1
  · -- at `P = 1`, `s₁ = 0`
    intro W _ hW1
    refine ⟨1, one_pos, _, hW1, fun X h => ?_⟩
    rw [hdotE 1 one_pos] at h
    have h1 : dotGated c e a 1 (rowsEq T v₀) (P y₀)
        (Matrix.of fun t j => P y₀ t j + 1 * ((rowsEq T v₀ * c : Matrix T hid ℝ) t j * s₁ y₀ t j))
        (X, 0, 0)
        = (Matrix.of fun t j => (X * c) t j * (v₀ ᵥ* e) j + (v₀ ᵥ* c) j * (X * e) t j) * a := by
      rw [hP0, hs0]
      exact dotGated_limit_dgr c e a (rowsEq T v₀) X
    have h2 := h
    rw [h1, hadef] at h2
    refine eq_zero_of_rad_b7 (z := false) hπ A₀ (p := fun j => 1 / 2 + (v₀ ᵥ* c) j)
      (q := fun j => μ j / 2) (r := fun _ => 1) hc (fun j => add_pos one_half_pos (hc j))
      (fun j => (half_pos (hμ0 j)).le) (fun _ => one_pos) (fun t j => ?_)
      (M' := Matrix.of fun _ _ => 1) (fun _ _ => rfl) (fun h => absurd h (by decide))
      (fun t => ⟨0, by rw [zero_smul]; exact congrFun h2 t, fun _ => rfl⟩)
    show (X t ᵥ* c) j * (v₀ ᵥ* e) j + (v₀ ᵥ* c) j * (X t ᵥ* e) j = _
    have h3 : (X t ᵥ* c) j = X t (π j) + μ j * ∑ i, X t i := by rw [hcdef, vecMul_readCol_b7]
    have h4 : (X t ᵥ* e) j = X t (π j) := by rw [hedef, vecMul_valCol_b7]
    rw [h3, h4, he]
    ring
  · intro B W hBo hBc hBn hB0 hWo hWn hBW
    refine ⟨1, one_pos, ?_⟩
    have h1 : (fun p q => (∑ b ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) ^ b • dot b p) q)
        = fun p => dotGated c e a 1 p.1 (P p.2)
            (Matrix.of fun t j => P p.2 t j + 1 * ((p.1 * c) t j * s₁ p.2 t j)) :=
      funext fun p => funext fun q => hdotE 1 one_pos p q
    rw [h1]
    exact hcount c e a hc0 he0 her ha0 har B W hBo hBc hBn hB0 hWo hWn hBW

end Helpers

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-- **SwiGLU blocks have `BlockDataRMS`,** for the number `d (d - 1) / 2` plus the number of hidden
units. -/
theorem nonempty_blockDataRMS_swiglu [Nonempty T] {A : Arch T d L} {k : Fin L} {ε : ℝ} (hε : 0 < ε)
    (hid : Type) [Fintype hid] (hb : IsGatedBlock A k silu hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockDataRMS A k ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card hid) O) := by
  classical
  -- the free variables are the sigmoids `y` of the gates: `P = y` and `s₁ = y (1 - y)`
  have hid' : AnalyticOnNhd ℝ (fun y : Matrix T hid ℝ => y) Set.univ := analyticOnNhd_id
  refine nonempty_blockDataRMS_gated_dgr hε hid hb analyticOnNhd_silu hasDerivAt_silu hd hW v' hv'
    O hO (Matrix.of fun _ _ => (1 : ℝ) : Matrix T hid ℝ) (P := fun y => y)
    (s₁ := fun y => Matrix.of fun t j => y t j * (1 - y t j)) hid'
    (analyticOnNhd_of_entry_b7 fun t j => (analyticOnNhd_entry_b7 hid' t j).mul
      (analyticOnNhd_const.sub (analyticOnNhd_entry_b7 hid' t j))) rfl ?_ IsOpenMap.id
    (fun lam m => Matrix.of fun t j => (1 + Real.exp (-(lam * m t j)))⁻¹) ?_ ?_ ?_ ?_
  · ext t j
    show (1 : ℝ) * (1 - 1) = 0
    ring
  · intro lam _ m t j
    show lam * m t j / (1 + Real.exp (-(lam * m t j)))
      = lam * (m t j * (1 + Real.exp (-(lam * m t j)))⁻¹)
    rw [div_eq_mul_inv, mul_assoc]
  · intro lam _ m t j
    show (1 + Real.exp (-(lam * m t j)) + lam * m t j * Real.exp (-(lam * m t j)))
        / (1 + Real.exp (-(lam * m t j))) ^ 2
      = (1 + Real.exp (-(lam * m t j)))⁻¹ + lam * (m t j * ((1 + Real.exp (-(lam * m t j)))⁻¹
        * (1 - (1 + Real.exp (-(lam * m t j)))⁻¹)))
    have h1 : 1 + Real.exp (-(lam * m t j)) ≠ 0 := by positivity
    generalize Real.exp (-(lam * m t j)) = x at h1 ⊢
    field_simp
    ring
  · have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
    intro π μ hμ B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_sigmoid_rmsNorm hε hd _ (linearIndependent_readCol_b7 π hμ) B hB hB0 δ hδ hBδ
      W hWo hWc hW1
  · intro c e a hc he her ha har B W hBo hBc hBn hB0 hWo hWn hBW
    have h1 := freeCountRMS_gated_dgr hε hd hc he har (P := fun y : Matrix T hid ℝ => y)
      IsOpenMap.id
      (fun p => Matrix.of fun t j => p.2 t j + 1 * (p.1 * c) t j * p.2 t j * (1 - p.2 t j))
      hBo hBc hBn hB0 hWo hWn hBW
      (fun B' h1 h2 h3 h4 h5 => freeCount_swiglu false hd c e a hc he her ha har 1 one_pos B' h1 h2
        h3 h4 W hWo hWn O h5)
      (fun B' U F p n₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 =>
        gates_swiglu_dgr ha h1 hWo h2 h3 h4 h5 h6 h7 h8)
    have h2 : ∀ p : Matrix T d ℝ × Matrix T hid ℝ,
        (Matrix.of fun t j => p.2 t j + 1 * (p.1 * c) t j * p.2 t j * (1 - p.2 t j)
          : Matrix T hid ℝ)
        = Matrix.of fun t j => p.2 t j + 1 * ((p.1 * c) t j * (p.2 t j * (1 - p.2 t j))) :=
      fun p => by
        ext t j
        show p.2 t j + 1 * (p.1 * c) t j * p.2 t j * (1 - p.2 t j)
          = p.2 t j + 1 * ((p.1 * c) t j * (p.2 t j * (1 - p.2 t j)))
        ring
    simp only [h2] at h1
    exact h1

/-- **GeGLU blocks have `BlockDataRMS`,** for the number `d (d - 1) / 2` plus the number of hidden
units. -/
theorem nonempty_blockDataRMS_geglu [Nonempty T] {A : Arch T d L} {k : Fin L} {ε : ℝ} (hε : 0 < ε)
    (hid : Type) [Fintype hid] (hb : IsGatedBlock A k gelu hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockDataRMS A k ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card hid) O) := by
  classical
  -- the free variables are `P = Φ` and `s₁ = φ` at the gates
  refine nonempty_blockDataRMS_gated_dgr hε hid hb analyticOnNhd_gelu hasDerivAt_gelu hd hW v' hv'
    O hO ((Matrix.of fun _ _ => (1 : ℝ), 0) : Matrix T hid ℝ × Matrix T hid ℝ) (P := fun y => y.1)
    (s₁ := fun y => y.2) analyticOnNhd_fst analyticOnNhd_snd rfl rfl isOpenMap_fst
    (fun lam m => (Matrix.of fun t j => gaussCdf (lam * m t j),
      Matrix.of fun t j => gaussPdf (lam * m t j))) ?_ ?_ ?_ ?_
  · intro lam _ m t j
    exact mul_assoc _ _ _
  · intro lam _ m t j
    exact congrArg (fun x : ℝ => gaussCdf (lam * m t j) + x) (mul_assoc _ _ _)
  · intro π μ hμ B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_gauss_rmsNorm hε hd _ (outer_readCol_b7 hd π hμ) B hB hB0 δ hδ hBδ W hWo hWc
      hW1
  · intro c e a hc he her ha har B W hBo hBc hBn hB0 hWo hWn hBW
    have h1 := freeCountRMS_gated_dgr hε hd hc he har
      (P := fun y : Matrix T hid ℝ × Matrix T hid ℝ => y.1) isOpenMap_fst
      (fun p => Matrix.of fun t j => p.2.1 t j + 1 * (p.1 * c) t j * p.2.2 t j)
      hBo hBc hBn hB0 hWo hWn hBW
      (fun B' h1 h2 h3 h4 h5 => freeCount_geglu false hd c e a hc he her ha har 1 one_pos B' h1 h2
        h3 h4 W hWo hWn O h5)
      (fun B' U F p n₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 =>
        gates_geglu_dgr ha h1 hWo h2 h3 h4 h5 h6 h7 h8)
    have h2 : ∀ p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ),
        (Matrix.of fun t j => p.2.1 t j + 1 * (p.1 * c) t j * p.2.2 t j : Matrix T hid ℝ)
        = Matrix.of fun t j => p.2.1 t j + 1 * ((p.1 * c) t j * p.2.2 t j) := fun p => by
      ext t j
      show p.2.1 t j + 1 * (p.1 * c) t j * p.2.2 t j
        = p.2.1 t j + 1 * ((p.1 * c) t j * p.2.2 t j)
      ring
    simp only [h2] at h1
    exact h1

end Skips
