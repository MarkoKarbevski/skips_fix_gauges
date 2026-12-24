import SkipsLean.EqualRows.StepRMS
import SkipsLean.PositionDepth.FreeFamiliesRMS
import SkipsLean.PositionDepth.CountAttention
import SkipsLean.PositionDepth.GenericWeights
import SkipsLean.OneBlock.Common
import SkipsLean.Network.AttentionAnalytic

/-!
# The data of an attention block for the step with `ε > 0`

Paper (dimension paper), Appendix D.4 "The step for an attention block", the case (+), with a
position kernel and a fixed bias on the scores. The twin of `PositionDepth/DataAttention.lean`,
which has the cases without normalization and `ε = 0`: the queries and keys are generic, the
queries are multiplied by `λ`, and the values and outputs of the heads are chosen such that `S = ∑
C_i` is invertible and `N_ε(v) S = v'`, with `S` large, because the rows of `N_ε(h)` lie in the
ball `‖n‖² < d`.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

/-! ### The chart `N_ε`, the row before the block and the space of the directions -/

section Chart

variable {T d : Type*} [Fintype d]

/-- Helper: the inverse of `N_ε`: the row `n_t` goes to `√(ε / (1 - ‖n_t‖² / d)) n_t`. -/
private noncomputable def invRMS_dar (ε : ℝ) (n : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t => Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t

/-- Helper: `‖c v‖² / d = c² ‖v‖² / d`. -/
private theorem dot_smul_div_dar (c : ℝ) (v : d → ℝ) :
    (c • v) ⬝ᵥ (c • v) / (Fintype.card d : ℝ) = c ^ 2 * (v ⬝ᵥ v / (Fintype.card d : ℝ)) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Helper: `‖v‖² / d ≥ 0`. -/
private theorem dot_div_nonneg_dar (v : d → ℝ) : 0 ≤ v ⬝ᵥ v / (Fintype.card d : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Nat.cast_nonneg _)

/-- Helper: every row of `N_ε(h)` has `‖n_t‖² / d < 1`, and `1 - ‖n_t‖² / d = ε / (‖h_t‖² / d + ε)`.
-/
private theorem one_sub_rmsNorm_dar {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) (t : T) :
    1 - rmsNorm ε h t ⬝ᵥ rmsNorm ε h t / (Fintype.card d : ℝ)
      = ε / (h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε) := by
  have h0 := dot_div_nonneg_dar (h t)
  have h1 : 0 < h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε := by linarith
  show 1 - rmsRow ε (h t) ⬝ᵥ rmsRow ε (h t) / (Fintype.card d : ℝ) = _
  unfold rmsRow
  rw [dot_smul_div_dar, inv_pow, Real.sq_sqrt h1.le, eq_div_iff h1.ne', sub_mul, mul_right_comm,
    inv_mul_cancel₀ h1.ne']
  ring

/-- Helper: `M (N_ε(h)) = h`. -/
private theorem invRMS_rmsNorm_dar {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) :
    invRMS_dar ε (rmsNorm ε h) = h := by
  funext t
  have h1 : 0 < h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε := by
    have := dot_div_nonneg_dar (h t); linarith
  show Real.sqrt (ε / (1 - rmsNorm ε h t ⬝ᵥ rmsNorm ε h t / (Fintype.card d : ℝ)))
    • rmsRow ε (h t) = h t
  rw [one_sub_rmsNorm_dar hε, div_div_cancel₀ hε.ne', rmsRow, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

/-- Helper: `N_ε(M(n)) = n`, if every row of `n` has `‖n_t‖² / d < 1`. -/
private theorem rmsNorm_invRMS_dar {ε : ℝ} (hε : 0 < ε) (n : Matrix T d ℝ)
    (hn : ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1) : rmsNorm ε (invRMS_dar ε n) = n := by
  funext t
  have h1 : 0 < 1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ) := by linarith [hn t]
  have h2 : 0 < ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) := div_pos hε h1
  show rmsRow ε (Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t) = n t
  -- the number under the root is the square of the factor
  have h3 : ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) * (n t ⬝ᵥ n t / (Fintype.card d : ℝ)) + ε
      = ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) := by
    generalize n t ⬝ᵥ n t / (Fintype.card d : ℝ) = a at h1
    field_simp
    ring
  rw [rmsRow, dot_smul_div_dar, Real.sq_sqrt h2.le, h3, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 h2).ne', one_smul]

variable [Fintype T]

/-- Helper: `n ↦ ‖n_t‖² / d` is a polynomial. -/
private theorem analyticOnNhd_dot_dar (t : T) : AnalyticOnNhd ℝ
    (fun n : Matrix T d ℝ => n t ⬝ᵥ n t / (Fintype.card d : ℝ)) Set.univ := by
  show AnalyticOnNhd ℝ
    (fun n : Matrix T d ℝ => (∑ i, n t i * n t i) / (Fintype.card d : ℝ)) Set.univ
  exact (Finset.analyticOnNhd_fun_sum _ fun i _ =>
    (analyticOnNhd_matrix_entry t i).mul (analyticOnNhd_matrix_entry t i)).div_const

/-- Helper (the private lemma of `Depth/SuffixRMS.lean`): `√` is analytic at a positive number. -/
private theorem analyticAt_sqrt_dar {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

/-- Helper: `M` is analytic where every row has `‖n_t‖² / d < 1`. -/
private theorem analyticOnNhd_invRMS_dar {ε : ℝ} (hε : 0 < ε) :
    AnalyticOnNhd ℝ (invRMS_dar (T := T) (d := d) ε)
      {n | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1} := by
  intro n hn
  show AnalyticAt ℝ (fun n : Matrix T d ℝ => fun t i =>
    Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) * n t i) n
  refine AnalyticAt.pi fun t => AnalyticAt.pi fun i => ?_
  have h1 : 0 < 1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ) := by linarith [hn t]
  have h2 : AnalyticAt ℝ
      (fun n : Matrix T d ℝ => ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) n :=
    analyticAt_const.fun_div (analyticAt_const.fun_sub (analyticOnNhd_dot_dar t n trivial)) h1.ne'
  have h3 := (analyticAt_sqrt_dar (div_pos hε h1)).comp (f := fun n : Matrix T d ℝ =>
    ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) h2
  exact h3.mul (analyticOnNhd_matrix_entry t i n trivial)

omit [Fintype T] in
/-- Helper: every row of `N_ε(h)` has `‖n_t‖² / d < 1`. -/
private theorem rmsNorm_lt_one_dar {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) (t : T) :
    rmsNorm ε h t ⬝ᵥ rmsNorm ε h t / (Fintype.card d : ℝ) < 1 := by
  have h1 := one_sub_rmsNorm_dar hε h t
  have h2 := dot_div_nonneg_dar (h t)
  have h3 : 0 < ε / (h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε) := div_pos hε (by linarith)
  linarith

/-- Helper: **`N_ε` maps an open set `B` onto an open set.** -/
private theorem isOpen_image_rmsNorm_dar {ε : ℝ} (hε : 0 < ε) {B : Set (Matrix T d ℝ)}
    (hB : IsOpen B) : IsOpen (rmsNorm ε '' B) := by
  have hopen : IsOpen {n : Matrix T d ℝ | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_lt (continuousOn_univ.1 (analyticOnNhd_dot_dar t).continuousOn) continuous_const
  have h1 := (analyticOnNhd_invRMS_dar (T := T) (d := d) hε).continuousOn.isOpen_inter_preimage
    hopen hB
  have h4 : rmsNorm ε '' B = {n : Matrix T d ℝ | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1}
      ∩ invRMS_dar ε ⁻¹' B := by
    refine Set.ext fun n => ?_
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨rmsNorm_lt_one_dar hε h, ?_⟩
      show invRMS_dar ε (rmsNorm ε h) ∈ B
      rw [invRMS_rmsNorm_dar hε]
      exact hh
    · rintro ⟨h2, h3⟩
      exact ⟨invRMS_dar ε n, h3, rmsNorm_invRMS_dar hε n h2⟩
  rw [h4]
  exact h1

/-- Helper: the derivative of `N_ε` is injective, since `N_ε` has a differentiable left inverse. -/
private theorem eq_zero_of_fderiv_rmsNorm_dar {ε : ℝ} (hε : 0 < ε) (h u : Matrix T d ℝ)
    (hu : fderiv ℝ (rmsNorm ε) h u = 0) : u = 0 := by
  classical
  have h1 := (analyticOnNhd_invRMS_dar (T := T) (d := d) hε (rmsNorm ε h)
    (rmsNorm_lt_one_dar hε h)).differentiableAt.hasFDerivAt
  have h2 := (differentiable_rmsNorm (T := T) (d := d) hε h).hasFDerivAt
  have h3 := HasFDerivAt.comp h h1 h2
  have h4 : invRMS_dar ε ∘ rmsNorm ε = (id : Matrix T d ℝ → Matrix T d ℝ) :=
    funext (invRMS_rmsNorm_dar hε)
  rw [h4] at h3
  have h5 := DFunLike.congr_fun (h3.unique (hasFDerivAt_id h)) u
  have h6 : fderiv ℝ (invRMS_dar ε) (rmsNorm ε h) (fderiv ℝ (rmsNorm ε) h u) = u := h5
  rw [← h6, hu, map_zero]

omit [Fintype T] in
/-- Helper: **the row before the block:** for `S = τ diag(s)` with `τ` large, the row `v₀` with
`v₀ S = v'` lies in the ball `‖v₀‖² < d`, so it is `N_ε(v)` for a row `v ≠ 0`. -/
private theorem exists_row_dar [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {s : d → ℝ}
    (hs : ∀ a, 0 < s a) {v' : d → ℝ} (hv' : v' ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ v v₀ : d → ℝ, v ≠ 0 ∧
      v₀ ᵥ* Matrix.diagonal (fun a => τ * s a) = v' ∧
      rmsNorm ε (rowsEq T v) = rowsEq T v₀ := by
  obtain ⟨w, hw⟩ : ∃ w : d → ℝ, ∀ a, w a = v' a / s a := ⟨fun a => v' a / s a, fun _ => rfl⟩
  have hw0 : w ≠ 0 := fun h0 => hv' (funext fun a => by
    have h1 := hw a
    rw [h0, Pi.zero_apply, eq_comm, div_eq_zero_iff] at h1
    exact h1.resolve_right (hs a).ne')
  -- `τ = ‖w‖² / d + 1`
  obtain ⟨q, hq⟩ : ∃ q, q = w ⬝ᵥ w / (Fintype.card d : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact dot_div_nonneg_dar w
  have hτ : 0 < q + 1 := by linarith
  have h1 : ((q + 1)⁻¹ • w) ⬝ᵥ ((q + 1)⁻¹ • w) / (Fintype.card d : ℝ) < 1 := by
    rw [dot_smul_div_dar, ← hq, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have h2 : 0 < 1 - ((q + 1)⁻¹ • w) ⬝ᵥ ((q + 1)⁻¹ • w) / (Fintype.card d : ℝ) := by linarith
  refine ⟨q + 1, hτ, Real.sqrt (ε / (1 - ((q + 1)⁻¹ • w) ⬝ᵥ ((q + 1)⁻¹ • w)
    / (Fintype.card d : ℝ))) • ((q + 1)⁻¹ • w), (q + 1)⁻¹ • w,
    smul_ne_zero (Real.sqrt_pos.2 (div_pos hε h2)).ne' (smul_ne_zero (inv_ne_zero hτ.ne') hw0),
    ?_, ?_⟩
  · funext a
    rw [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul, hw]
    have := (hs a).ne'
    field_simp
  · exact rmsNorm_invRMS_dar hε (rowsEq T ((q + 1)⁻¹ • w)) fun _ => h1

/-- Helper: a function of matrices that is analytic everywhere and vanishes on a nonempty open set
vanishes everywhere. -/
private theorem eq_zero_of_isOpen_dar {f : Matrix T d ℝ → Matrix T d ℝ}
    (hf : ∀ n, AnalyticAt ℝ f n) {G : Set (Matrix T d ℝ)} (hG : IsOpen G) {n₀ : Matrix T d ℝ}
    (hn₀ : n₀ ∈ G) (h : ∀ n ∈ G, f n = 0) (n : Matrix T d ℝ) : f n = 0 := by
  have h1 : AnalyticOnNhd ℝ f Set.univ := fun n _ => hf n
  have h2 : f =ᶠ[𝓝 n₀] 0 := by
    filter_upwards [hG.mem_nhds hn₀] with n hn
    exact h n hn
  have h3 : IsPreconnected (Set.univ : Set (Matrix T d ℝ)) :=
    (isPreconnected_univ : IsPreconnected (Set.univ : Set (T → d → ℝ)))
  exact h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero h3 (Set.mem_univ n₀) h2 (Set.mem_univ n)

omit [Fintype T] in
/-- Helper (the private lemma of `PositionDepth/CountAttention.lean`): a matrix `Z` with
`⟨ξ Z, ξ⟩ = 0` for every row `ξ` is antisymmetric. -/
private theorem mem_antisymmetric_dar [DecidableEq d] {Z : Matrix d d ℝ}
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

end Chart

/-- Helper: **the dimension:** if `K` has dimension at most `dim E + M` and every `e ∈ E` occurs as
the first component of a vector of `K`, then the vectors of `K` with the first component in `A` form
a space of dimension at most `dim A + M`. -/
private theorem finrank_inf_comap_le_dar {E X : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (K : Submodule ℝ (E × X)) (A : Submodule ℝ E) {M : ℕ}
    (hK : Module.finrank ℝ K ≤ Module.finrank ℝ E + M) (hs : ∀ e, ∃ x, (e, x) ∈ K) :
    Module.finrank ℝ ↥(K ⊓ A.comap (LinearMap.fst ℝ E X)) ≤ Module.finrank ℝ A + M := by
  -- the first component is onto on `K`, so its kernel has dimension at most `M`
  let g : K →ₗ[ℝ] E := LinearMap.fst ℝ E X ∘ₗ K.subtype
  have hg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 fun e => by
    obtain ⟨x, hx⟩ := hs e
    exact ⟨⟨(e, x), hx⟩, rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, finrank_top] at h1
  -- on the smaller space the first component lies in `A`, and its kernel lies in that of `g`
  let g' : ↥(K ⊓ A.comap (LinearMap.fst ℝ E X)) →ₗ[ℝ] A :=
    (LinearMap.fst ℝ E X ∘ₗ Submodule.subtype _).codRestrict A fun x => x.2.2
  have h2 := LinearMap.finrank_range_add_finrank_ker g'
  have h3 : Module.finrank ℝ (LinearMap.range g') ≤ Module.finrank ℝ A :=
    Submodule.finrank_le _
  have h4 : Module.finrank ℝ (LinearMap.ker g') ≤ Module.finrank ℝ (LinearMap.ker g) := by
    let j : LinearMap.ker g' →ₗ[ℝ] LinearMap.ker g :=
      ((Submodule.inclusion inf_le_left) ∘ₗ (LinearMap.ker g').subtype).codRestrict _ fun x =>
        congrArg Subtype.val x.2
    refine LinearMap.finrank_le_finrank_of_injective (f := j) fun x y hxy => ?_
    refine Subtype.ext (Subtype.ext ?_)
    exact congrArg (fun z : LinearMap.ker g => ((z : K) : E × X)) hxy
  omega

section Helpers

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### Generic queries and keys, and coordinates that cover `d` -/

section Generic

open MeasureTheory

/-- Helper: the queries and keys of the heads as one vector: `x (0, i, k, a)` and `x (1, i, k, a)`
are the entries of the query and key matrices of head `i`. -/
private abbrev QKVec_dar (H dh d : Type*) := (Fin 2 × H × dh × d) → ℝ

/-- Helper: the query matrix (`j = 0`) or the key matrix (`j = 1`) of head `i` in the vector `x`. -/
private def vecIn_dar {H dh : Type} (j : Fin 2) (x : QKVec_dar H dh d) (i : H) : Matrix d dh ℝ :=
  Matrix.of fun a k => x (j, i, k, a)

omit [DecidableEq d] in
/-- Helper: an entry of the vector of the queries and keys is analytic. -/
private theorem analytic_entry_dar {H dh : Type} [Fintype H] [Fintype dh]
    (p : Fin 2 × H × dh × d) : AnalyticOnNhd ℝ (fun x : QKVec_dar H dh d => x p) Set.univ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × H × dh × d => ℝ) p).analyticOnNhd _

omit [DecidableEq d] in
/-- Helper: for almost all weights the `dh × dh` minor of the matrix `j` of head `i` on the rows `ρ`
is not zero. -/
private theorem ae_minor_dar {H dh : Type} [Fintype H] [Fintype dh] [DecidableEq dh] (ρ : dh ↪ d)
    (j : Fin 2) (i : H) :
    ∀ᵐ x : QKVec_dar H dh d, (Matrix.of fun k k' : dh => x (j, i, k, ρ k')).det ≠ 0 := by
  classical
  refine ae_ne_zero_of_analytic volume ?_ ⟨fun p => if p.2.2.2 = ρ p.2.2.1 then 1 else 0, ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun k _ => analytic_entry_dar _)
  · have h1 : (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0) = 1 := by
      ext k k'
      simp [Matrix.one_apply, ρ.injective.eq_iff, eq_comm]
    show (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0).det ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero

/-- Helper: **generic queries and keys:** all of rank `d_h`, and for any two different tokens the
matrices `Γ_i(t, s)` and `Γ_i(s, t)^⊤` are linearly independent over `ℚ`. -/
private theorem exists_queries_keys_dar {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hd : 2 ≤ Fintype.card d) (hdh : Fintype.card dh ≤ Fintype.card d)
    (K : T → T → Matrix dh dh ℝ) (hK : ∀ t s, t ≠ s → K t s ≠ 0) :
    ∃ Q Km : H → Matrix d dh ℝ, (∀ i, (Q i).rank = Fintype.card dh) ∧
      (∀ i, (Km i).rank = Fintype.card dh) ∧ ∀ t s, t ≠ s → LinearIndependent ℚ
        (Sum.elim (fun i => kernelProd K (Q i) (Km i) t s)
          fun i => (kernelProd K (Q i) (Km i) s t)ᵀ) := by
  classical
  obtain ⟨ρ⟩ : Nonempty (dh ↪ d) := Function.Embedding.nonempty_of_card_le hdh
  have h1 : ∀ᵐ x : QKVec_dar H dh d, ∀ (j : Fin 2) (i : H),
      (Matrix.of fun k k' : dh => x (j, i, k, ρ k')).det ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => ae_minor_dar ρ j i
  obtain ⟨x, hx1, hx2⟩ := (h1.and (ae_linearIndependent_kernelProd (H := H) hd K hK)).exists
  -- an invertible minor gives the rank `d_h`
  have hr : ∀ j i, (vecIn_dar j x i).rank = Fintype.card dh := fun j i => by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    have h2 := Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hx1 j i)))
    have h3 : (Matrix.of fun k k' : dh => x (j, i, k, ρ k'))
        = ((1 : Matrix d d ℝ).submatrix ρ id * vecIn_dar j x i)ᵀ := by
      ext k k'
      simp [Matrix.mul_apply, Matrix.one_apply, vecIn_dar]
    rw [← h2, h3, Matrix.rank_transpose]
    exact Matrix.rank_mul_le_right _ _
  exact ⟨vecIn_dar 0 x, vecIn_dar 1 x, hr 0, hr 1, hx2⟩

end Generic

omit [DecidableEq d] in
/-- Helper: **coordinates that cover `d`:** head `i` takes the coordinates
`(i d_h + j) mod d`, `j < d_h`. -/
private theorem exists_cover_dar {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hdh : Fintype.card dh ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∃ J : H → dh ↪ d, ∀ a : d, ∃ i j, J i j = a := by
  classical
  have hm : 0 < Fintype.card dh := Fintype.card_pos
  have hn : 0 < Fintype.card d := hm.trans_le hdh
  let eH := Fintype.equivFin H
  let em := Fintype.equivFin dh
  let ed := Fintype.equivFin d
  refine ⟨fun i => ⟨fun j => ed.symm ⟨((eH i : ℕ) * Fintype.card dh + em j) % Fintype.card d,
    Nat.mod_lt _ hn⟩, fun j j' h => ?_⟩, fun a => ?_⟩
  · have h1 := congrArg Fin.val (ed.symm.injective h)
    have h2 : (em j : ℕ) ≡ em j' [MOD Fintype.card d] := Nat.ModEq.add_left_cancel' _ h1
    exact em.injective (Fin.ext (h2.eq_of_lt_of_lt ((em j).2.trans_le hdh)
      ((em j').2.trans_le hdh)))
  · have ha : (ed a : ℕ) / Fintype.card dh < Fintype.card H :=
      (Nat.div_lt_iff_lt_mul hm).2 ((ed a).2.trans_le hH)
    refine ⟨eH.symm ⟨_, ha⟩, em.symm ⟨_, Nat.mod_lt (ed a : ℕ) hm⟩, ?_⟩
    show ed.symm _ = a
    rw [Equiv.symm_apply_eq]
    refine Fin.ext ?_
    show ((eH (eH.symm _) : ℕ) * Fintype.card dh + em (em.symm _)) % Fintype.card d = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    show ((ed a : ℕ) / Fintype.card dh * Fintype.card dh + (ed a : ℕ) % Fintype.card dh)
      % Fintype.card d = _
    rw [Nat.div_add_mod', Nat.mod_eq_of_lt (ed a).2]

omit [Fintype d] in
/-- Helper: `C = coordValues J (c coordValues J^⊤)` is `c` times the projection on the coordinates
`J`. -/
private theorem coordValues_mul_dar {dh : Type} [Fintype dh] (J : dh ↪ d) (c : ℝ) :
    coordValues J * (c • (coordValues J)ᵀ)
      = Matrix.diagonal fun a => c * ∑ j, if a = J j then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.smul_apply, Matrix.transpose_apply, coordValues, Matrix.of_apply, smul_eq_mul]
  by_cases h : a = b
  · subst h
    rw [Matrix.diagonal_apply_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · rw [Matrix.diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : a = J j
    · have h2 : b ≠ J j := fun h2 => h (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

omit [Fintype d] in
/-- Helper: `∑_i C_i = τ diag(s)` with `s > 0`, when the coordinates of the heads cover `d`. -/
private theorem exists_sum_values_dar {H dh : Type} [Fintype H] [Fintype dh] (J : H → dh ↪ d)
    (hJ : ∀ a : d, ∃ i j, J i j = a) (e : H → ℕ) :
    ∃ s : d → ℝ, (∀ a, 0 < s a) ∧ ∀ τ : ℝ,
      ∑ i, coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)
        = Matrix.diagonal fun a => τ * s a := by
  refine ⟨fun a => ∑ i, (3 : ℝ) ^ e i * ∑ j, if a = J i j then 1 else 0, fun a => ?_, fun τ => ?_⟩
  · obtain ⟨i, j, hij⟩ := hJ a
    have h0 : ∀ i j, (0 : ℝ) ≤ if a = J i j then 1 else 0 := fun i j => by split_ifs <;> norm_num
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => h0 i j)) ⟨i, Finset.mem_univ i, mul_pos (by positivity) ?_⟩
    exact Finset.sum_pos' (fun j _ => h0 i j) ⟨j, Finset.mem_univ j, by simp [hij]⟩
  · simp only [coordValues_mul_dar]
    ext a b
    rw [Matrix.sum_apply]
    by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq, Finset.mul_sum, mul_assoc]
    · simp only [Matrix.diagonal_apply_ne _ h, Finset.sum_const_zero]

/-! ### The attention weights, written with their entries off the diagonal -/

section Weights

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type}

/-- Helper: the rows of `offWeights` sum to `1`. -/
private theorem offWeights_row_sum_dar (y : H → OffDiag sees → ℝ) (i : H) (t : T) :
    ∑ s, offWeights sees y i t s = 1 := by
  -- the entries off the diagonal in row `t`, as a sum over all pairs
  have h1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0)
      = ∑ s, if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0 := by
    let G : T × T → ℝ := fun q =>
      if h : q.1 ≠ q.2 ∧ sees q.1 q.2 then (if q.1 = t then y i ⟨q, h⟩ else 0) else 0
    have e1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) = ∑ p : OffDiag sees, G p.1 :=
      Finset.sum_congr rfl fun p _ => by
        show _ = dite _ _ _
        rw [dite_eq_left p.2]
    have e2 : ∑ p : OffDiag sees, G p.1
        = ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q :=
      (Finset.sum_subtype _ (fun q => by simp) G).symm
    have e3 : ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q
        = ∑ q, G q := by
      refine Finset.sum_filter_of_ne fun q _ hq => ?_
      by_contra h
      exact hq (dite_eq_right h)
    rw [e1, e2, e3, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [G, ite_true]
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [G, hr, ite_false, dite_eq_ite, ite_self]
    · exact fun h => absurd (Finset.mem_univ t) h
  have h2 : ∀ s, offWeights sees y i t s
      = (if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0)
        + if s = t then 1 - ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) else 0 := by
    intro s
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h : t = s
    · subst h
      simp
    · by_cases h' : sees t s
      · simp [h, h', Ne.symm h]
      · simp [h, h', Ne.symm h]
  simp only [h2]
  rw [Finset.sum_add_distrib, ← h1, Finset.sum_ite_eq' Finset.univ t]
  simp

/-- Helper: a matrix with row sums `1` that is `0` at the pairs that the mask excludes is
`offWeights` of its entries off the diagonal. -/
private theorem offWeights_eq_dar (P : H → Matrix T T ℝ) (h1 : ∀ i t, ∑ s, P i t s = 1)
    (h0 : ∀ i t s, ¬ sees t s → P i t s = 0) (i : H) :
    offWeights sees (fun i p => P i p.1.1 p.1.2) i = P i := by
  have hoff : ∀ t s, t ≠ s → offWeights sees (fun i p => P i p.1.1 p.1.2) i t s = P i t s := by
    intro t s h
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h' : sees t s
    · simp [h, h']
    · simp [h, h', h0 i t s h']
  ext t s
  by_cases h : t = s
  · subst h
    -- both rows sum to `1`, and they agree off the diagonal
    have e1 := offWeights_row_sum_dar (sees := sees) (fun i p => P i p.1.1 p.1.2) i t
    have e2 := h1 i t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at e1 e2
    rw [Finset.sum_congr rfl fun s hs => hoff t s (Finset.ne_of_mem_erase hs).symm] at e1
    linarith
  · exact hoff t s h

/-- Helper: at `y = 0` every token puts all its weight on itself. -/
private theorem offWeights_zero_dar (i : H) :
    offWeights sees (0 : H → OffDiag sees → ℝ) i = 1 := by
  ext t s
  unfold offWeights
  rw [Matrix.of_apply]
  by_cases h : t = s
  · subst h
    simp
  · by_cases h' : sees t s
    · simp [h, h', Matrix.one_apply_ne h]
    · simp [h, h', Matrix.one_apply_ne h]

/-- Helper: the attention weights of the scores `Z_i` are `offWeights` of their entries off the
diagonal. -/
private theorem attnWeights_eq_dar (hrefl : ∀ t, sees t t) (Z : H → Matrix T T ℝ) :
    offWeights sees (fun i p => attnWeights sees (Z i) p.1.1 p.1.2)
      = fun i => attnWeights sees (Z i) := by
  funext i
  refine offWeights_eq_dar (fun i => attnWeights sees (Z i)) (fun i t => ?_) (fun i t s h => ?_) i
  · have hpos : 0 < ∑ r, if sees t r then Real.exp (Z i t r) else 0 :=
      Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
        ⟨t, Finset.mem_univ t, by rw [ite_eq_left (hrefl t)]; positivity⟩
    refine Eq.trans ?_ (div_self hpos.ne')
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [attnWeights, Matrix.of_apply]
    split_ifs <;> simp
  · simp [attnWeights, h]

end Weights

/-! ### The derivative of the output: linear in the direction, of degree `1` in `λ` -/

section Dot

omit [DecidableEq d] in
/-- Helper: the derivative of the weights is additive in that of the scores. -/
private theorem weightDot_add_dar (P Q Q' : Matrix T T ℝ) :
    weightDot P (Q + Q') = weightDot P Q + weightDot P Q' := by
  ext t s
  show P t s * (Q t s + Q' t s - ∑ r, P t r * (Q t r + Q' t r))
    = P t s * (Q t s - ∑ r, P t r * Q t r) + P t s * (Q' t s - ∑ r, P t r * Q' t r)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- Helper: the derivative of the weights is homogeneous in that of the scores. -/
private theorem weightDot_smul_dar (c : ℝ) (P Q : Matrix T T ℝ) :
    weightDot P (c • Q) = c • weightDot P Q := by
  ext t s
  show P t s * (c * Q t s - ∑ r, P t r * (c * Q t r)) = c * (P t s * (Q t s - ∑ r, P t r * Q t r))
  have h : ∑ r, P t r * (c * Q t r) = c * ∑ r, P t r * Q t r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h]
  ring

variable {H : Type} [Fintype H]

omit [DecidableEq d] in
/-- Helper: `ẇ` is additive in the direction. -/
private theorem pairHeadsDot_add_dar (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd Γd' : H → T → T → Matrix d d ℝ) (Cd Cd' : H → Matrix d d ℝ) (π : H → Matrix T T ℝ)
    (nd nd' n : Matrix T d ℝ) :
    pairHeadsDot Γ C (fun i t s => Γd i t s + Γd' i t s) (fun i => Cd i + Cd' i) π (nd + nd') n
      = pairHeadsDot Γ C Γd Cd π nd n + pairHeadsDot Γ C Γd' Cd' π nd' n := by
  unfold pairHeadsDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pairScoreDot Γ (fun i t s => Γd i t s + Γd' i t s) (nd + nd') n i
      = pairScoreDot Γ Γd nd n i + pairScoreDot Γ Γd' nd' n i := by
    ext t s
    show ((nd t + nd' t) ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ (nd s + nd' s)
        + (n t ᵥ* (Γd i t s + Γd' i t s)) ⬝ᵥ n s
      = ((nd t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ nd s + (n t ᵥ* Γd i t s) ⬝ᵥ n s)
        + ((nd' t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ nd' s + (n t ᵥ* Γd' i t s) ⬝ᵥ n s)
    simp only [Matrix.add_vecMul, Matrix.vecMul_add, add_dotProduct, dotProduct_add]
    ring
  rw [h, weightDot_add_dar]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

omit [DecidableEq d] in
/-- Helper: `ẇ` is homogeneous in the direction. -/
private theorem pairHeadsDot_smul_dar (c : ℝ) (Γ : H → T → T → Matrix d d ℝ)
    (C : H → Matrix d d ℝ) (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (π : H → Matrix T T ℝ) (nd n : Matrix T d ℝ) :
    pairHeadsDot Γ C (fun i t s => c • Γd i t s) (fun i => c • Cd i) π (c • nd) n
      = c • pairHeadsDot Γ C Γd Cd π nd n := by
  unfold pairHeadsDot
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pairScoreDot Γ (fun i t s => c • Γd i t s) (c • nd) n i
      = c • pairScoreDot Γ Γd nd n i := by
    ext t s
    show ((c • nd t) ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ (c • nd s)
        + (n t ᵥ* (c • Γd i t s)) ⬝ᵥ n s
      = c * ((nd t ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ nd s + (n t ᵥ* Γd i t s) ⬝ᵥ n s)
    simp only [Matrix.smul_vecMul, Matrix.vecMul_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [h, weightDot_smul_dar]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add]

omit [DecidableEq d] in
/-- Helper: `ẇ` has degree `1` in `λ`, when `Γ = λ Γ₁` and `Γ̇ = Γ̇₀ + λ Γ̇₁`. -/
private theorem pairHeadsDot_affine_dar (lam : ℝ) (Γ₁ : H → T → T → Matrix d d ℝ)
    (C : H → Matrix d d ℝ) (D₀ D₁ : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (π : H → Matrix T T ℝ) (nd n : Matrix T d ℝ) :
    pairHeadsDot (fun i t s => lam • Γ₁ i t s) C (fun i t s => D₀ i t s + lam • D₁ i t s) Cd π nd n
      = pairHeadsDot (fun _ _ _ => 0) C D₀ Cd π nd n
        + lam • ∑ i, weightDot (π i) (pairScoreDot Γ₁ D₁ nd n i) * n * C i := by
  unfold pairHeadsDot
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pairScoreDot (fun i t s => lam • Γ₁ i t s) (fun i t s => D₀ i t s + lam • D₁ i t s)
        nd n i
      = pairScoreDot (fun _ _ _ => 0) D₀ nd n i + lam • pairScoreDot Γ₁ D₁ nd n i := by
    ext t s
    show (nd t ᵥ* (lam • Γ₁ i t s)) ⬝ᵥ n s + (n t ᵥ* (lam • Γ₁ i t s)) ⬝ᵥ nd s
        + (n t ᵥ* (D₀ i t s + lam • D₁ i t s)) ⬝ᵥ n s
      = ((nd t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ n s + (n t ᵥ* (0 : Matrix d d ℝ)) ⬝ᵥ nd s
          + (n t ᵥ* D₀ i t s) ⬝ᵥ n s)
        + lam * ((nd t ᵥ* Γ₁ i t s) ⬝ᵥ n s + (n t ᵥ* Γ₁ i t s) ⬝ᵥ nd s + (n t ᵥ* D₁ i t s) ⬝ᵥ n s)
    simp only [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_zero, add_dotProduct,
      smul_dotProduct, zero_dotProduct, smul_eq_mul]
    ring
  rw [h, weightDot_add_dar, weightDot_smul_dar]
  simp only [Matrix.add_mul, Matrix.smul_mul]
  abel

variable {dh : Type} [Fintype dh]

/-! The matrix `Γ(t, s)` is linear in the queries and in the keys. -/

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: `Γ(t, s)` is additive in the queries. -/
private theorem kernelProd_add_left_dar (K : T → T → Matrix dh dh ℝ) (X X' Y : Matrix d dh ℝ)
    (t s : T) : kernelProd K (X + X') Y t s = kernelProd K X Y t s + kernelProd K X' Y t s := by
  simp only [kernelProd, Matrix.add_mul, smul_add]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: `Γ(t, s)` is additive in the keys. -/
private theorem kernelProd_add_right_dar (K : T → T → Matrix dh dh ℝ) (X Y Y' : Matrix d dh ℝ)
    (t s : T) : kernelProd K X (Y + Y') t s = kernelProd K X Y t s + kernelProd K X Y' t s := by
  simp only [kernelProd, Matrix.transpose_add, Matrix.mul_add, smul_add]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: `Γ(t, s)` is homogeneous in the queries. -/
private theorem kernelProd_smul_left_dar (K : T → T → Matrix dh dh ℝ) (c : ℝ) (X Y : Matrix d dh ℝ)
    (t s : T) : kernelProd K (c • X) Y t s = c • kernelProd K X Y t s := by
  unfold kernelProd
  rw [Matrix.smul_mul, Matrix.smul_mul, smul_comm]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: `Γ(t, s)` is homogeneous in the keys. -/
private theorem kernelProd_smul_right_dar (K : T → T → Matrix dh dh ℝ) (c : ℝ)
    (X Y : Matrix d dh ℝ) (t s : T) :
    kernelProd K X (c • Y) t s = c • kernelProd K X Y t s := by
  unfold kernelProd
  rw [Matrix.transpose_smul, Matrix.mul_smul, smul_comm]

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees]

/-- Helper: the directions of `(n, R, V)`, with the columns of the read and the rows of the write
named by heads and coordinates. -/
private abbrev Dir_dar (T d : Type*) (H dh : Type) :=
  Matrix T d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ

omit [DecidableEq d] in
/-- Helper: `dotAttentionPos` with `Γ = λ Γ₁` and `Γ̇ = Γ̇₀ + λ Γ̇₁`. -/
private theorem dotAttentionPos_eq_dar (K : T → T → Matrix dh dh ℝ) (Q Km VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Dir_dar T d H dh) :
    dotAttentionPos sees K Q Km VV OO lam p q
      = pairHeadsDot (fun i t s => lam • kernelProd K (Q i) (Km i) t s) (fun i => VV i * OO i)
        (fun i t s => kernelProd K (headPart Sum.inl q.2.1 i) (Km i) t s
          + lam • kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) q.2.1 i) t s)
        (fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
        (offWeights sees p.2) q.1 p.1 := by
  unfold dotAttentionPos
  congr 1
  · funext i t s
    exact kernelProd_smul_left_dar K lam _ _ t s
  · funext i t s
    rw [kernelProd_smul_left_dar K lam]

/-- Helper: `dotAttentionPos` as a linear map of the direction. -/
private noncomputable def dotLin_dar (K : T → T → Matrix dh dh ℝ) (Q Km VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    Dir_dar T d H dh →ₗ[ℝ] Matrix T d ℝ where
  toFun q := dotAttentionPos sees K Q Km VV OO lam p q
  map_add' q q' := by
    unfold dotAttentionPos
    refine Eq.trans ?_ (pairHeadsDot_add_dar _ _ _ _ _ _ _ _ _ _)
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i, headPart f (q + q').2.1 i
        = headPart f q.2.1 i + headPart f q'.2.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (q + q').2.2 i = headOutPart q.2.2 i + headOutPart q'.2.2 i :=
      fun _ => rfl
    congr 1
    · funext i t s
      rw [h1, h1, kernelProd_add_left_dar, kernelProd_add_right_dar]
      abel
    · funext i
      rw [h1, h2, Matrix.add_mul, Matrix.mul_add]
      abel
  map_smul' c q := by
    unfold dotAttentionPos
    refine Eq.trans ?_ (pairHeadsDot_smul_dar c _ _ _ _ _ _ _)
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i, headPart f (c • q).2.1 i
        = c • headPart f q.2.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (c • q).2.2 i = c • headOutPart q.2.2 i := fun _ => rfl
    congr 1
    · funext i t s
      rw [h1, h1, kernelProd_smul_left_dar K c, kernelProd_smul_right_dar K c, smul_add]
    · funext i
      rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_add]

omit [DecidableEq d] in
/-- Helper: `dotAttentionPos` is a polynomial of degree at most `1` in `λ`. -/
private theorem dotAttentionPos_affine_dar (K : T → T → Matrix dh dh ℝ)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) (q : Dir_dar T d H dh) :
    dotAttentionPos sees K Q Km VV OO 0 p q + lam • (dotAttentionPos sees K Q Km VV OO 1 p q
      - dotAttentionPos sees K Q Km VV OO 0 p q) = dotAttentionPos sees K Q Km VV OO lam p q := by
  simp only [dotAttentionPos_eq_dar, pairHeadsDot_affine_dar]
  simp only [zero_smul, one_smul, add_zero, add_sub_cancel_left]

omit [DecidableEq d] in
/-- Helper: at `y = 0` and for a direction of the input alone, `ẇ = u S`. -/
private theorem dotAttentionPos_zero_dar (K : T → T → Matrix dh dh ℝ)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ) (n u : Matrix T d ℝ) :
    dotAttentionPos sees K Q Km VV OO lam (n, 0) (u, 0, 0) = u * ∑ i, VV i * OO i := by
  have hw : ∀ X : Matrix T T ℝ, weightDot (1 : Matrix T T ℝ) X = 0 := by
    intro X
    ext t s
    show (1 : Matrix T T ℝ) t s * (X t s - ∑ r, (1 : Matrix T T ℝ) t r * X t r) = 0
    by_cases h : t = s
    · subst h
      have e : ∑ r, (1 : Matrix T T ℝ) t r * X t r = X t t := by
        rw [Finset.sum_eq_single t, Matrix.one_apply_eq, one_mul]
        · intro r _ hr
          rw [Matrix.one_apply_ne (Ne.symm hr), zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [e, sub_self, mul_zero]
    · rw [Matrix.one_apply_ne h, zero_mul]
  have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) (i : H),
      headPart f (0 : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) i = 0 := fun _ _ => rfl
  have h2 : ∀ i : H, headOutPart (0 : Matrix (H × dh) d ℝ) i = 0 := fun _ => rfl
  unfold dotAttentionPos pairHeadsDot
  simp only [offWeights_zero_dar, hw, h1, h2, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
    zero_add, add_zero, Matrix.mul_sum]

end Dot

/-! ### Analytic functions with values in matrices -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- An entry of an analytic matrix-valued function is analytic. -/
private theorem anEntry_dar {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : AnalyticAt ℝ M p) (i : m) (j : n) : AnalyticAt ℝ (fun q => M q i j) p :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

/-- A matrix-valued function with analytic entries is analytic. -/
private theorem anMk_dar {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun q => M q i j) p) : AnalyticAt ℝ M p :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j

/-- A constant matrix is analytic. -/
private theorem anConst_dar {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    AnalyticAt ℝ (fun _ : P => M) p := analyticAt_const

/-- A product of analytic matrices is analytic. -/
private theorem anMul_dar {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {M : P → Matrix m n ℝ} {N : P → Matrix n o ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q * N q) p :=
  anMk_dar fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (anEntry_dar hM i k).fun_mul (anEntry_dar hN k j)

/-- The transpose of an analytic matrix is analytic. -/
private theorem anTranspose_dar {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => (M q)ᵀ) p :=
  anMk_dar fun i j => anEntry_dar hM j i

/-- A sum of two analytic matrices is analytic. -/
private theorem anAdd_dar {m n : Type*} [Fintype m] [Fintype n] {M N : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q + N q) p :=
  anMk_dar fun i j => (anEntry_dar hM i j).fun_add (anEntry_dar hN i j)

/-- An analytic number times an analytic matrix is analytic. -/
private theorem anSmul_dar {m n : Type*} [Fintype m] [Fintype n] {c : P → ℝ} {M : P → Matrix m n ℝ}
    (hc : AnalyticAt ℝ c p) (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => c q • M q) p :=
  anMk_dar fun i j => hc.fun_mul (anEntry_dar hM i j)

/-- A finite sum of analytic matrices is analytic. -/
private theorem anSum_dar {H m n : Type*} [Fintype H] [Fintype m] [Fintype n]
    {M : H → P → Matrix m n ℝ} (hM : ∀ i, AnalyticAt ℝ (M i) p) :
    AnalyticAt ℝ (fun q => ∑ i, M i q) p :=
  anMk_dar fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => anEntry_dar (hM k) i j

/-- The derivative of the weights is analytic, if the weights and that of the scores are. -/
private theorem anWeightDot_dar {M N : P → Matrix T T ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => weightDot (M q) (N q)) p :=
  anMk_dar fun t s => (anEntry_dar hM t s).fun_mul ((anEntry_dar hN t s).fun_sub
    (Finset.analyticAt_fun_sum _ fun r _ => (anEntry_dar hM t r).fun_mul (anEntry_dar hN t r)))

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

/-- Helper: `offWeights` is analytic (affine) in `y`. -/
private theorem anOffWeights_dar {y : P → H → OffDiag sees → ℝ} (hy : AnalyticAt ℝ y p) (i : H) :
    AnalyticAt ℝ (fun q => offWeights sees (y q) i) p := by
  have h1 : ∀ r, AnalyticAt ℝ (fun q => y q i r) p := fun r =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hy i) r
  refine anMk_dar fun t s => ?_
  simp only [offWeights, Matrix.of_apply]
  by_cases h : t ≠ s ∧ sees t s
  · simp only [dite_eq_left h]
    exact h1 _
  · simp only [dite_eq_right h]
    by_cases h' : t = s
    · simp only [ite_eq_left h']
      refine analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun r _ => ?_)
      by_cases h2 : r.1.1 = t
      · simp only [ite_eq_left h2]
        exact h1 r
      · simp only [ite_eq_right h2]
        exact analyticAt_const
    · simp only [ite_eq_right h']
      exact analyticAt_const

omit [DecidableEq d] in
/-- Helper: the output with free weights is analytic. -/
private theorem analyticOnNhd_out_dar (C : H → Matrix d d ℝ) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      headsOut C (offWeights sees x.2) x.1) Set.univ := fun _ _ =>
  anSum_dar fun i => anMul_dar (anMul_dar (anOffWeights_dar analyticAt_snd i) analyticAt_fst)
    (anConst_dar _)

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: `n_t G m_s^⊤` is analytic, if `n`, `G` and `m` are. -/
private theorem anBil_dar {n m : P → Matrix T d ℝ} {G : P → Matrix d d ℝ} (hn : AnalyticAt ℝ n p)
    (hG : AnalyticAt ℝ G p) (hm : AnalyticAt ℝ m p) (t s : T) :
    AnalyticAt ℝ (fun q => (n q t ᵥ* G q) ⬝ᵥ m q s) p :=
  anEntry_dar (anMul_dar (anMul_dar hn hG) (anTranspose_dar hm)) t s

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: `ẇ(n, π)` is analytic in a parameter, if `n`, its direction and the weights are. -/
private theorem anPairHeadsDot_dar (Γ Γd : H → T → T → Matrix d d ℝ) (C Cd : H → Matrix d d ℝ)
    {n nd : P → Matrix T d ℝ} {π : P → H → Matrix T T ℝ} (hn : AnalyticAt ℝ n p)
    (hnd : AnalyticAt ℝ nd p) (hπ : ∀ i, AnalyticAt ℝ (fun x => π x i) p) :
    AnalyticAt ℝ (fun x => pairHeadsDot Γ C Γd Cd (π x) (nd x) (n x)) p := by
  -- the scores move along a polynomial in the hidden state and its direction
  have hs : ∀ i, AnalyticAt ℝ (fun x => pairScoreDot Γ Γd (nd x) (n x) i) p := fun i =>
    anMk_dar fun t s => ((anBil_dar hnd (anConst_dar (Γ i t s)) hn t s).fun_add
      (anBil_dar hn (anConst_dar (Γ i t s)) hnd t s)).fun_add
      (anBil_dar hn (anConst_dar (Γd i t s)) hn t s)
  exact anSum_dar fun i => anAdd_dar (anAdd_dar
    (anMul_dar (anMul_dar (anWeightDot_dar (hπ i) (hs i)) hn) (anConst_dar _))
    (anMul_dar (anMul_dar (hπ i) hnd) (anConst_dar _)))
    (anMul_dar (anMul_dar (hπ i) hn) (anConst_dar _))

omit [DecidableEq d] in
/-- Helper: `ẇ` with free weights is analytic in a parameter, if the hidden state, its direction and
the weights are. -/
private theorem anDotAttentionPos_dar {dh : Type} [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ) {n nd : P → Matrix T d ℝ}
    {y : P → H → OffDiag sees → ℝ} (hn : AnalyticAt ℝ n p) (hnd : AnalyticAt ℝ nd p)
    (hy : AnalyticAt ℝ y p) (X : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (Y : Matrix (H × dh) d ℝ) :
    AnalyticAt ℝ (fun x => dotAttentionPos sees K Q Km VV OO lam (n x, y x) (nd x, X, Y)) p := by
  have h := anPairHeadsDot_dar (π := fun x => offWeights sees (y x))
    (fun i => kernelProd K (lam • Q i) (Km i))
    (fun i t s => kernelProd K (headPart Sum.inl X i) (Km i) t s
      + kernelProd K (lam • Q i) (headPart (Sum.inr ∘ Sum.inl) X i) t s)
    (fun i => VV i * OO i)
    (fun i => headPart (Sum.inr ∘ Sum.inr) X i * OO i + VV i * headOutPart Y i) hn hnd
    fun i => anOffWeights_dar hy i
  exact h

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: the derivative `ñ` of `N_ε`, written with `n = N_ε(h)`, is analytic in `n`. -/
private theorem anTangentRMS_dar (Z : Matrix d d ℝ) {n : P → Matrix T d ℝ}
    (hn : AnalyticAt ℝ n p) : AnalyticAt ℝ (fun x => tangentRMS Z (n x)) p := by
  have h1 : AnalyticAt ℝ (fun x => n x * Z) p := anMul_dar hn (anConst_dar Z)
  refine anMk_dar fun t j => ?_
  show AnalyticAt ℝ (fun x => (n x * Z) t j
    - ((∑ k, (n x * Z) t k * n x t k) / (Fintype.card d : ℝ)) * n x t j) p
  have h2 : AnalyticAt ℝ (fun x => ∑ k, (n x * Z) t k * n x t k) p :=
    Finset.analyticAt_fun_sum _ fun k _ => (anEntry_dar h1 t k).fun_mul (anEntry_dar hn t k)
  exact (anEntry_dar h1 t j).fun_sub ((h2.div_const).fun_mul (anEntry_dar hn t j))

omit [DecidableEq d] in
/-- Helper: `ẇ` with free weights is analytic in the hidden state and the weights. -/
private theorem analyticOnNhd_dotAttentionPos_dar {dh : Type} [Fintype dh]
    (K : T → T → Matrix dh dh ℝ) (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (q : Dir_dar T d H dh) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      dotAttentionPos sees K Q Km VV OO lam x q) Set.univ := fun x _ => by
  have h1 : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.1) x :=
    analyticAt_fst
  have h2 : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.2) x :=
    analyticAt_snd
  have h3 := anDotAttentionPos_dar K Q Km VV OO lam h1 (anConst_dar q.1) h2 q.2.1 q.2.2
  exact h3

end Analytic

/-! ### The block and its derivative -/

section Block

variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh] {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- Helper: the read and the write of the block, with their columns and rows named by heads and
coordinates; the first factor is left as it is. -/
private noncomputable def dirEquiv_dar (M : Type*) [AddCommGroup M] [Module ℝ M]
    (hb : IsAttentionPosBlock A k sees H dh K b) :
    (M × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) ≃ₗ[ℝ]
      (M × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) :=
  (LinearEquiv.refl ℝ M).prodCongr ((Matrix.reindexLinearEquiv ℝ ℝ (Equiv.refl d) hb.er).prodCongr
    (Matrix.reindexLinearEquiv ℝ ℝ hb.ew (Equiv.refl d)))

/-- Helper: an attention block with a kernel and a bias as a function of the hidden state, the read
and the write. -/
private noncomputable def attnMap_dar (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (q : Dir_dar T d H dh) : Matrix T d ℝ :=
  attentionPosBlock sees K b (headPart Sum.inl q.2.1) (headPart (Sum.inr ∘ Sum.inl) q.2.1)
    (headPart (Sum.inr ∘ Sum.inr) q.2.1) (headOutPart q.2.2) q.1

omit [DecidableEq d] in
/-- Helper: the block of `A` is the attention block of its heads. -/
private theorem block_eq_dar (hb : IsAttentionPosBlock A k sees H dh K b)
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    A.f k (q.1 * q.2.1) * q.2.2 = attnMap_dar sees K b (dirEquiv_dar (Matrix T d ℝ) hb q) := by
  have h1 := f_attentionPos_mul (T := T) (d := d) (L := 1) sees
    (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H) (fun _ => dh) (fun _ => K) (fun _ => b) 0 q.1
    (q.2.1.submatrix id hb.er.symm) (q.2.2.submatrix hb.ew.symm id)
  refine Eq.trans ?_ h1
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp hb.ew]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hb.f_eq]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq d] in
/-- Helper: the attention block, written with `pairWeights`. -/
private theorem attnMap_eq_dar (q : Dir_dar T d H dh) : attnMap_dar sees K b q
    = headsOut (fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * headOutPart q.2.2 i)
      (pairWeights sees (fun i => kernelProd K (headPart Sum.inl q.2.1 i)
        (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) b q.1) q.1 :=
  attentionPosBlock_eq_headsOut sees K b _ _ _ _ q.1

omit [DecidableEq d] in
/-- Helper: an attention block is analytic in the hidden state, the read and the write. -/
private theorem analyticAt_attnMap_dar (q : Dir_dar T d H dh) :
    AnalyticAt ℝ (attnMap_dar sees K b : Dir_dar T d H dh → Matrix T d ℝ) q := by
  have hn : AnalyticAt ℝ (fun q : Dir_dar T d H dh => q.1) q := analyticAt_fst
  have hR : AnalyticAt ℝ (fun q : Dir_dar T d H dh => q.2.1) q :=
    analyticAt_fst.comp analyticAt_snd
  have hW : AnalyticAt ℝ (fun q : Dir_dar T d H dh => q.2.2) q :=
    analyticAt_snd.comp analyticAt_snd
  have hp : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i,
      AnalyticAt ℝ (fun q : Dir_dar T d H dh => headPart f q.2.1 i) q := fun f i =>
    anMk_dar fun a m => anEntry_dar hR a (i, f m)
  have ho : ∀ i, AnalyticAt ℝ (fun q : Dir_dar T d H dh => headOutPart q.2.2 i) q := fun i =>
    anMk_dar fun m a => anEntry_dar hW (i, m) a
  -- the scores: a polynomial and the constant bias
  have hs : ∀ i, AnalyticAt ℝ (fun q : Dir_dar T d H dh =>
      pairScores (kernelProd K (headPart Sum.inl q.2.1 i)
        (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) (b i) q.1) q := fun i => anMk_dar fun t s =>
    (anBil_dar hn (anSmul_dar analyticAt_const (anMul_dar (anMul_dar (hp _ i)
      (anConst_dar (K t s))) (anTranspose_dar (hp _ i)))) hn t s).fun_add analyticAt_const
  have hw : ∀ i, AnalyticAt ℝ (fun q : Dir_dar T d H dh => attnWeights sees
      (pairScores (kernelProd K (headPart Sum.inl q.2.1 i)
        (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) (b i) q.1)) q := fun i => by
    have h := (analyticOnNhd_attnWeights (T := T) sees _ (Set.mem_univ _)).comp (hs i)
    exact h
  have e : (attnMap_dar sees K b : Dir_dar T d H dh → Matrix T d ℝ) = _ :=
    funext fun q => attnMap_eq_dar q
  rw [e]
  exact anSum_dar fun i => anMul_dar (anMul_dar (hw i) hn) (anMul_dar (hp _ i) (ho i))

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_dar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_dar {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the transpose of a curve of matrices. -/
private theorem hasDerivAt_transpose_dar {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {τ : ℝ} (hA : HasDerivAt A A' τ) :
    HasDerivAt (fun s => (A s)ᵀ) A'ᵀ τ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA j) i

omit [Fintype d] [DecidableEq d] in
/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights_dar {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
    (hZ : HasDerivAt Z Z' τ) :
    HasDerivAt (fun s => attnWeights sees (Z s)) (weightDot (attnWeights sees (Z τ)) Z') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  by_cases hts : sees t s
  swap
  · have h0 : ∀ y : Matrix T T ℝ, attnWeights sees y t s = 0 := fun y => by
      simp [attnWeights, hts]
    show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
      (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
    simp only [h0, zero_mul]
    exact hasDerivAt_const _ _
  -- numerator and denominator
  have hentry : ∀ r, HasDerivAt (fun σ => Z σ t r) (Z' t r) τ := fun r =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hZ t) r
  have hterm : ∀ r, HasDerivAt (fun σ => if sees t r then Real.exp (Z σ t r) else 0)
      (if sees t r then Real.exp (Z τ t r) * Z' t r else 0) τ := by
    intro r
    by_cases hr : sees t r
    · simp only [hr, ite_true]
      exact (hentry r).exp
    · simp only [hr, ite_false]
      exact hasDerivAt_const _ _
  have hS := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => hterm r
  have hpos : 0 < ∑ r, if sees t r then Real.exp (Z τ t r) else 0 :=
    Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
      ⟨s, Finset.mem_univ s, by rw [ite_eq_left hts]; positivity⟩
  have hq := (hentry s).exp.div hS hpos.ne'
  have hfun : (fun σ => attnWeights sees (Z σ) t s)
      = fun σ => Real.exp (Z σ t s) / ∑ r, if sees t r then Real.exp (Z σ t r) else 0 := by
    funext σ
    simp [attnWeights, hts]
  show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
    (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
  rw [hfun]
  refine hq.congr_deriv ?_
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ r, if sees t r then Real.exp (Z τ t r) else 0 := ⟨_, rfl⟩
  have hsum : ∑ r, attnWeights sees (Z τ) t r * Z' t r
      = (∑ r, if sees t r then Real.exp (Z τ t r) * Z' t r else 0) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : sees t r
    · simp only [attnWeights, Matrix.of_apply, hr, ite_true, ← hD]
      ring
    · simp [attnWeights, hr]
  have hP : attnWeights sees (Z τ) t s = Real.exp (Z τ t s) / D := by
    simp only [attnWeights, Matrix.of_apply, hts, ite_true, ← hD]
  rw [hsum, hP, ← hD]
  have hD0 : D ≠ 0 := by rw [hD]; exact hpos.ne'
  field_simp

omit [DecidableEq d] [Fintype H] in
/-- Helper: **the derivative of the scores** along curves of `n` and `Γ_i(t, s)`; the bias is
constant. -/
private theorem hasDerivAt_pairScores_dar {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {Γd : H → T → T → Matrix d d ℝ} {τ : ℝ}
    (hn : HasDerivAt n nd τ) (hΓ : ∀ i t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ) (i : H) :
    HasDerivAt (fun σ => pairScores (Γ σ i) (b i) (n σ)) (pairScoreDot (Γ τ) Γd nd (n τ) i) τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  have h := (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_matMul_dar
    (hasDerivAt_matMul_dar hn (hΓ i t s)) (hasDerivAt_transpose_dar hn)) t) s).add_const (b i t s)
  refine HasDerivAt.congr_deriv h ?_
  show ((nd * Γ τ i t s + n τ * Γd i t s) * (n τ)ᵀ + n τ * Γ τ i t s * ndᵀ) t s
    = (nd * Γ τ i t s * (n τ)ᵀ) t s + (n τ * Γ τ i t s * ndᵀ) t s
      + (n τ * Γd i t s * (n τ)ᵀ) t s
  rw [Matrix.add_mul, Matrix.add_apply, Matrix.add_apply]
  ring

omit [DecidableEq d] in
/-- Helper: **the derivative of the output of the heads** along curves of `n`, `Γ_i(t, s)` and `C_i`
is `pairHeadsDot`. -/
private theorem hasDerivAt_headsOut_dar {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {C : ℝ → H → Matrix d d ℝ}
    {Γd : H → T → T → Matrix d d ℝ} {Cd : H → Matrix d d ℝ} {τ : ℝ} (hn : HasDerivAt n nd τ)
    (hΓ : ∀ i t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ)
    (hC : ∀ i, HasDerivAt (fun s => C s i) (Cd i) τ) :
    HasDerivAt (fun s => headsOut (C s) (pairWeights sees (Γ s) b (n s)) (n s))
      (pairHeadsDot (Γ τ) (C τ) Γd Cd (pairWeights sees (Γ τ) b (n τ)) nd (n τ)) τ := by
  unfold headsOut pairHeadsDot
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hP := hasDerivAt_attnWeights_dar (sees := sees) (hasDerivAt_pairScores_dar (b := b) hn hΓ i)
  have h := hasDerivAt_matMul_dar (hasDerivAt_matMul_dar hP hn) (hC i)
  refine h.congr_deriv ?_
  rw [Matrix.add_mul]
  rfl

omit [DecidableEq d] in
/-- Helper: **the derivative of an attention block** in the hidden state, the read and the write,
for the queries `λ Q_i`, the keys `Km_i`, the values `VV_i` and the outputs `OO_i`, written with its
attention weights. -/
private theorem fderiv_attnMap_dar [DecidableEq T] (Q Km VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) (q₀ q : Dir_dar T d H dh)
    (hQ : headPart Sum.inl q₀.2.1 = fun i => lam • Q i)
    (hK : headPart (Sum.inr ∘ Sum.inl) q₀.2.1 = Km)
    (hV : headPart (Sum.inr ∘ Sum.inr) q₀.2.1 = VV) (hO : headOutPart q₀.2.2 = OO)
    (y : H → OffDiag sees → ℝ) (hy : offWeights sees y
      = pairWeights sees (fun i => kernelProd K (lam • Q i) (Km i)) b q₀.1) :
    fderiv ℝ (attnMap_dar sees K b : Dir_dar T d H dh → Matrix T d ℝ) q₀ q
      = dotAttentionPos sees K Q Km VV OO lam (q₀.1, y) q := by
  have h1 : HasDerivAt (fun τ : ℝ => attnMap_dar sees K b (q₀ + τ • q))
      (fderiv ℝ (attnMap_dar sees K b : Dir_dar T d H dh → Matrix T d ℝ) q₀ q) 0 :=
    (analyticAt_attnMap_dar q₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line_dar q₀ q) (by simp only [zero_smul, add_zero])
  have h2 := hasDerivAt_headsOut_dar (sees := sees) (b := b) (τ := 0)
    (n := fun τ : ℝ => q₀.1 + τ • q.1) (hasDerivAt_line_dar q₀.1 q.1)
    (Γ := fun τ i => kernelProd K (lam • Q i + τ • headPart Sum.inl q.2.1 i)
          (Km i + τ • headPart (Sum.inr ∘ Sum.inl) q.2.1 i))
    (C := fun τ i => (VV i + τ • headPart (Sum.inr ∘ Sum.inr) q.2.1 i)
          * (OO i + τ • headOutPart q.2.2 i))
    (Γd := fun i t s => kernelProd K (headPart Sum.inl q.2.1 i) (Km i) t s
        + kernelProd K (lam • Q i) (headPart (Sum.inr ∘ Sum.inl) q.2.1 i) t s)
    (Cd := fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
    (fun i t s => by
      have := (hasDerivAt_matMul_dar (hasDerivAt_matMul_dar (hasDerivAt_line_dar (lam • Q i)
        (headPart Sum.inl q.2.1 i)) (hasDerivAt_const (0 : ℝ) (K t s)))
        (hasDerivAt_transpose_dar (hasDerivAt_line_dar (Km i)
          (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)))).const_smul ((Real.sqrt (Fintype.card dh))⁻¹)
      simp only [zero_smul, add_zero, Matrix.mul_zero, smul_add] at this
      exact this)
    (fun i => by
      have := hasDerivAt_matMul_dar (hasDerivAt_line_dar (VV i)
        (headPart (Sum.inr ∘ Sum.inr) q.2.1 i)) (hasDerivAt_line_dar (OO i)
        (headOutPart q.2.2 i))
      simp only [zero_smul, add_zero] at this
      exact this)
  simp only [zero_smul, add_zero] at h2
  rw [← hy] at h2
  -- the two curves agree
  have hfun : (fun τ : ℝ => attnMap_dar sees K b (q₀ + τ • q))
      = fun τ : ℝ => headsOut (fun i => (VV i + τ • headPart (Sum.inr ∘ Sum.inr) q.2.1 i)
          * (OO i + τ • headOutPart q.2.2 i))
        (pairWeights sees (fun i => kernelProd K (lam • Q i + τ • headPart Sum.inl q.2.1 i)
          (Km i + τ • headPart (Sum.inr ∘ Sum.inl) q.2.1 i)) b (q₀.1 + τ • q.1))
        (q₀.1 + τ • q.1) := by
    funext τ
    have e : ∀ i, lam • Q i = headPart Sum.inl q₀.2.1 i := fun i => (congrFun hQ i).symm
    simp only [e]
    rw [← hK, ← hV, ← hO]
    exact attnMap_eq_dar (q₀ + τ • q)
  rw [hfun] at h1
  exact h1.unique h2

end Block

/-! ### The count: `Z` is antisymmetric -/

section Count

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

omit [DecidableEq d] in
/-- Helper: with all weights on the token itself, the output is `n S`. -/
private theorem headsOut_zero_dar (C : H → Matrix d d ℝ) (n : Matrix T d ℝ) :
    headsOut C (offWeights sees (0 : H → OffDiag sees → ℝ)) n = n * ∑ i, C i := by
  unfold headsOut
  simp only [offWeights_zero_dar, Matrix.one_mul, Matrix.mul_sum]

omit [DecidableEq d] in
/-- Helper: **equal rows stay equal**, for all weights with row sums `1`. -/
private theorem headsOut_rowsEq_dar (C : H → Matrix d d ℝ) (y : H → OffDiag sees → ℝ)
    (v : d → ℝ) : headsOut C (offWeights sees y) (rowsEq T v) = rowsEq T (v ᵥ* ∑ i, C i) := by
  have h1 : ∀ i, offWeights sees y i * rowsEq T v = rowsEq T v := fun i => by
    ext t a
    rw [Matrix.mul_apply]
    show ∑ s, offWeights sees y i t s * v a = v a
    rw [← Finset.sum_mul, offWeights_row_sum_dar, one_mul]
  unfold headsOut
  simp only [h1]
  rw [← Matrix.mul_sum]
  rfl

/-- Helper: the weights with which token `t` gives half of its weight to token `s`, and every other
token puts all its weight on itself. -/
private noncomputable def halfMat_dar (t s : T) : Matrix T T ℝ :=
  (1 : Matrix T T ℝ).updateRow t ((1 / 2 : ℝ) • (Pi.single t 1 + Pi.single s 1))

omit [Fintype d] [DecidableEq d] in
/-- Helper: row `t` of `π n` is the mean of `n_t` and `n_s`. -/
private theorem halfMat_mul_row_dar (t s : T) (n : Matrix T d ℝ) :
    (halfMat_dar t s * n) t = (1 / 2 : ℝ) • (n t + n s) := by
  rw [halfMat_dar, Matrix.updateRow_mul, Matrix.updateRow_self, Matrix.smul_vecMul,
    Matrix.add_vecMul, single_one_vecMul, single_one_vecMul]
  rfl

omit [Fintype d] [DecidableEq d] in
/-- Helper: the other rows of `π n` are those of `n`. -/
private theorem halfMat_mul_row_ne_dar (t s : T) (n : Matrix T d ℝ) {r : T} (hr : r ≠ t) :
    (halfMat_dar t s * n) r = n r := by
  rw [halfMat_dar, Matrix.updateRow_mul, Matrix.updateRow_ne hr, Matrix.one_mul]

omit [Fintype T] in
/-- Helper: these weights lie between `0` and `1`. -/
private theorem norm_halfMat_dar (t s r q : T) : ‖halfMat_dar t s r q‖ < 2 := by
  by_cases h : r = t
  · subst h
    rw [halfMat_dar, Matrix.updateRow_self]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> norm_num
  · rw [halfMat_dar, Matrix.updateRow_ne h, Matrix.one_apply]
    split_ifs <;> norm_num

/-- Helper: **the same weights `π` in all heads** are a choice of the free variables, if `t` sees
`s`. -/
private theorem exists_half_dar (H : Type) [Fintype H] (hrefl : ∀ t, sees t t) {t s : T}
    (hts : sees t s) : ∃ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      ∀ i, offWeights sees y i = halfMat_dar t s := by
  refine ⟨fun _ p => halfMat_dar t s p.1.1 p.1.2, ?_, fun i =>
    offWeights_eq_dar (fun _ => halfMat_dar t s) (fun _ r => ?_) (fun _ r q hrq => ?_) i⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff two_pos]
    exact fun i => (pi_norm_lt_iff two_pos).2 fun p => norm_halfMat_dar t s _ _
  · -- the rows sum to `1`
    have h1 : ∑ q, halfMat_dar t s r q
        = (halfMat_dar t s * (Matrix.of fun _ _ => 1 : Matrix T Unit ℝ)) r () := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun q _ => (mul_one _).symm
    rw [h1]
    by_cases h : r = t
    · subst h
      rw [halfMat_mul_row_dar]
      show (1 / 2 : ℝ) * (1 + 1) = 1
      norm_num
    · rw [halfMat_mul_row_ne_dar t s _ h]
      rfl
  · by_cases h : r = t
    · subst h
      have h1 : q ≠ r := fun h0 => hrq (h0 ▸ hrefl r)
      have h2 : q ≠ s := fun h0 => hrq (h0 ▸ hts)
      rw [halfMat_dar, Matrix.updateRow_self]
      simp [h1, h2]
    · have h1 : r ≠ q := fun h0 => hrq (h0 ▸ hrefl r)
      rw [halfMat_dar, Matrix.updateRow_ne h, Matrix.one_apply_ne h1]

/-- Helper: with all weights on the token itself the weights do not move. -/
private theorem weightDot_one_dar (Q : Matrix T T ℝ) : weightDot 1 Q = 0 := by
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

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: a row of `ñ`. -/
private theorem tangentRMS_row_dar (Z : Matrix d d ℝ) (n : Matrix T d ℝ) (t : T) :
    tangentRMS Z n t = n t ᵥ* Z - ((n t ᵥ* Z) ⬝ᵥ n t / (Fintype.card d : ℝ)) • n t := rfl

omit [DecidableEq d] in
/-- Helper: **a row `t` with `n_t = 0` and `u_t = 0`:** its weights do not move, so row `t` of `ẇ`
is that of `π u S + π n Ṡ`, when all heads have the weights `π`. -/
private theorem dotAttentionPos_row_dar {dh : Type} [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ) {n u : Matrix T d ℝ}
    {y : H → OffDiag sees → ℝ} {π : Matrix T T ℝ} (hy : ∀ i, offWeights sees y i = π)
    (X : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (Y : Matrix (H × dh) d ℝ) {t : T}
    (h : (n t = 0 ∧ u t = 0) ∨ π = 1) :
    dotAttentionPos sees K Q Km VV OO lam (n, y) (u, X, Y) t
      = (π * u * (∑ i, VV i * OO i) + π * n * ∑ i, (headPart (Sum.inr ∘ Sum.inr) X i * OO i
          + VV i * headOutPart Y i)) t := by
  -- row `t` of the derivative of the weights is `0`
  have hw : ∀ (Γ Γd : H → T → T → Matrix d d ℝ) i,
      weightDot π (pairScoreDot Γ Γd u n i) t = 0 := by
    intro Γ Γd i
    rcases h with ⟨h1, h2⟩ | h
    · have h3 : ∀ r, pairScoreDot Γ Γd u n i t r = 0 := fun r => by
        show (u t ᵥ* Γ i t r) ⬝ᵥ n r + (n t ᵥ* Γ i t r) ⬝ᵥ u r + (n t ᵥ* Γd i t r) ⬝ᵥ n r = 0
        simp only [h1, h2, Matrix.zero_vecMul, zero_dotProduct, add_zero]
      funext r
      show π t r * (pairScoreDot Γ Γd u n i t r - ∑ q, π t q * pairScoreDot Γ Γd u n i t q) = 0
      simp only [h3, mul_zero, Finset.sum_const_zero, sub_zero]
    · subst h
      funext r
      exact congrFun (congrFun (weightDot_one_dar _) t) r
  unfold dotAttentionPos pairHeadsDot
  simp only [hy]
  rw [Matrix.mul_sum, Matrix.mul_sum, ← Finset.sum_add_distrib]
  have hs : ∀ g : H → Matrix T d ℝ, (∑ i, g i) t = ∑ i, g i t := fun g => Finset.sum_apply _ _ _
  refine (hs _).trans (Eq.trans ?_ (hs _).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  show (weightDot π _ * n * (VV i * OO i)) t + (π * u * (VV i * OO i)) t + _ = _
  rw [Matrix.mul_apply_eq_vecMul (weightDot π _ * n), Matrix.mul_apply_eq_vecMul (weightDot π _),
    hw, Matrix.zero_vecMul, Matrix.zero_vecMul, zero_add]
  rfl

/-- Helper: **`c = 0`:** if the derivative of the output along `(Z, ρ, ω)` is a function `F` of the
output, then `⟨b Z, b⟩ = 0` for every row `b`. The output at `n` with the weights `π` in all heads
is `π n S`, which is the output at `π n` with all weights on the tokens themselves. So the
derivatives at these two points agree, first near `1 v₀` and then, both being polynomials in `n`,
for all `n`. In row `t`, with `n_t = 0` and `n_s = b`, they are `(b Z - c(b) b) S / 2 + b Ṡ / 2` and
`(b Z - c(b) b / 4) S / 2 + b Ṡ / 2`, where `c(b) = ⟨b Z, b⟩ / d`. -/
private theorem quad_eq_zero_dar {dh : Type} [Fintype dh] (hrefl : ∀ t, sees t t) {t s : T}
    (hst : s ≠ t) (hts : sees t s) (K : T → T → Matrix dh dh ℝ) (Q Km VV : H → Matrix d dh ℝ)
    (OO : H → Matrix dh d ℝ) (lam : ℝ) {S' : Matrix d d ℝ} (hS : (∑ i, VV i * OO i) * S' = 1)
    {B' O U : Set (Matrix T d ℝ)} (hB' : IsOpen B') {v₀ : d → ℝ} (hv₀ : rowsEq T v₀ ∈ B')
    (hO : ∀ n ∈ B', ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      headsOut (fun i => VV i * OO i) (offWeights sees y) n ∈ O)
    (hOU : O ⊆ closure U) {F : Matrix T d ℝ → Matrix T d ℝ} (Z : Matrix d d ℝ)
    (X : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (Y : Matrix (H × dh) d ℝ)
    (hF : ∀ n ∈ B', ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      headsOut (fun i => VV i * OO i) (offWeights sees y) n ∈ U →
      dotAttentionPos sees K Q Km VV OO lam (n, y) (tangentRMS Z n, X, Y)
        = F (headsOut (fun i => VV i * OO i) (offWeights sees y) n)) (b : d → ℝ) :
    (b ᵥ* Z) ⬝ᵥ b = 0 := by
  obtain ⟨y, hy, hπ⟩ := exists_half_dar H hrefl hts
  obtain ⟨S, hSd⟩ : ∃ S, S = ∑ i, VV i * OO i := ⟨_, rfl⟩
  obtain ⟨π, hπd⟩ : ∃ π, π = halfMat_dar t s := ⟨_, rfl⟩
  rw [← hSd] at hS
  simp only [← hπd] at hπ
  -- the outputs at the two points
  have hout : ∀ n, headsOut (fun i => VV i * OO i) (offWeights sees y) n = π * n * S := fun n => by
    unfold headsOut
    simp only [hπ]
    rw [hSd, Matrix.mul_sum]
  have hout0 : ∀ n, headsOut (fun i => VV i * OO i)
      (offWeights sees (0 : H → OffDiag sees → ℝ)) n = n * S := fun n => by
    rw [headsOut_zero_dar, hSd]
  -- the difference of the derivatives is analytic in `n`
  obtain ⟨f, hf⟩ : ∃ f : Matrix T d ℝ → Matrix T d ℝ, f = fun n =>
      dotAttentionPos sees K Q Km VV OO lam (n, y) (tangentRMS Z n, X, Y)
        - dotAttentionPos sees K Q Km VV OO lam (π * n, 0) (tangentRMS Z (π * n), X, Y) := ⟨_, rfl⟩
  have hfan : ∀ n, AnalyticAt ℝ f n := fun n => by
    have h0 : AnalyticAt ℝ (fun n : Matrix T d ℝ => n) n := analyticAt_id
    have h1 : AnalyticAt ℝ (fun n : Matrix T d ℝ => π * n) n := anMul_dar (anConst_dar π) h0
    have h2 := anDotAttentionPos_dar (sees := sees) K Q Km VV OO lam h0 (anTangentRMS_dar Z h0)
      (analyticAt_const (v := y)) X Y
    have h3 := anDotAttentionPos_dar (sees := sees) K Q Km VV OO lam h1 (anTangentRMS_dar Z h1)
      (analyticAt_const (v := 0)) X Y
    rw [hf]
    exact h2.fun_sub h3
  -- `n ↦ π n S` is an open map
  have hopen : IsOpenMap fun n : Matrix T d ℝ => π * n * S := by
    let L : Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ :=
      { toFun := fun n => π * n * S
        map_add' := fun n m => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c n => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    refine L.isOpenMap_of_finiteDimensional fun m => ?_
    refine ⟨(m * S').updateRow t ((2 : ℝ) • (m * S') t - (m * S') s), ?_⟩
    have h1 : π * (m * S').updateRow t ((2 : ℝ) • (m * S') t - (m * S') s) = m * S' := by
      rw [hπd]
      funext r
      by_cases hr : r = t
      · subst hr
        rw [halfMat_mul_row_dar, Matrix.updateRow_self, Matrix.updateRow_ne hst, sub_add_cancel,
          smul_smul]
        norm_num
      · rw [halfMat_mul_row_ne_dar t s _ hr, Matrix.updateRow_ne hr]
    show π * (m * S').updateRow t ((2 : ℝ) • (m * S') t - (m * S') s) * S = m
    rw [h1, Matrix.mul_assoc, mul_eq_one_comm.1 hS, Matrix.mul_one]
  -- the points where `n` and `π n` lie in `B'`
  have hG : IsOpen (B' ∩ (fun n : Matrix T d ℝ => π * n) ⁻¹' B') :=
    hB'.inter (hB'.preimage (Continuous.matrix_mul continuous_const continuous_id))
  have hGm : rowsEq T v₀ ∈ B' ∩ (fun n : Matrix T d ℝ => π * n) ⁻¹' B' := by
    refine ⟨hv₀, ?_⟩
    have h1 : π * rowsEq T v₀ = rowsEq T v₀ := by
      rw [hπd]
      funext r
      by_cases hr : r = t
      · subst hr
        rw [halfMat_mul_row_dar]
        show (1 / 2 : ℝ) • (v₀ + v₀) = v₀
        rw [← two_smul ℝ v₀, smul_smul]
        norm_num
      · rw [halfMat_mul_row_ne_dar t s _ hr]
    show π * rowsEq T v₀ ∈ B'
    rw [h1]
    exact hv₀
  have hzero : ∀ n ∈ B' ∩ (fun n : Matrix T d ℝ => π * n) ⁻¹' B', f n = 0 := by
    intro n hn
    by_contra hne
    -- an open set near `n` where `f ≠ 0` has a point with the output in `U`
    obtain ⟨V, hV, hVo, hnV⟩ := eventually_nhds_iff.1
      (((hfan n).continuousAt.eventually_ne hne).and (hG.mem_nhds hn))
    have h2 : π * n * S ∈ closure U := hOU (by rw [← hout]; exact hO n hn.1 y hy)
    obtain ⟨_, ⟨m, hm, rfl⟩, hmU⟩ := mem_closure_iff.1 h2 _ (hopen V hVo) ⟨n, hnV, rfl⟩
    refine (hV m hm).1 ?_
    have e1 := hF m (hV m hm).2.1 y hy (by rw [hout]; exact hmU)
    have e2 := hF (π * m) (hV m hm).2.2 0 (Metric.mem_ball_self two_pos) (by rw [hout0]; exact hmU)
    rw [hf]
    show dotAttentionPos sees K Q Km VV OO lam (m, y) (tangentRMS Z m, X, Y)
      - dotAttentionPos sees K Q Km VV OO lam (π * m, 0) (tangentRMS Z (π * m), X, Y) = 0
    rw [e1, e2, hout, hout0, sub_self]
  have hall := eq_zero_of_isOpen_dar hfan hG hGm hzero
  -- the hidden state with `n_t = 0` and `n_s = b`
  obtain ⟨n, hnt, hns⟩ : ∃ n : Matrix T d ℝ, n t = 0 ∧ n s = b :=
    ⟨fun r => if r = s then b else 0, ite_eq_right hst.symm, ite_eq_left rfl⟩
  have hut : tangentRMS Z n t = 0 := by
    rw [tangentRMS_row_dar, hnt, smul_zero, Matrix.zero_vecMul, sub_zero]
  have hus : tangentRMS Z n s = b ᵥ* Z - ((b ᵥ* Z) ⬝ᵥ b / (Fintype.card d : ℝ)) • b := by
    rw [tangentRMS_row_dar, hns]
  have h2 := dotAttentionPos_row_dar K Q Km VV OO lam hπ X Y (Or.inl ⟨hnt, hut⟩)
  have h3 := dotAttentionPos_row_dar (sees := sees) K Q Km VV OO lam offWeights_zero_dar X Y
    (n := π * n) (u := tangentRMS Z (π * n)) (t := t) (Or.inr rfl)
  have h1 : dotAttentionPos sees K Q Km VV OO lam (n, y) (tangentRMS Z n, X, Y) t
      - dotAttentionPos sees K Q Km VV OO lam (π * n, 0) (tangentRMS Z (π * n), X, Y) t = 0 := by
    have h0 := hall n
    rw [hf] at h0
    exact congrFun h0 t
  rw [h2, h3, Matrix.one_mul, Matrix.one_mul, ← hSd] at h1
  have h4 : ((π * tangentRMS Z n) t - tangentRMS Z (π * n) t) ᵥ* S = 0 := by
    refine Eq.trans ?_ h1
    rw [Matrix.sub_vecMul, ← Matrix.mul_apply_eq_vecMul, ← Matrix.mul_apply_eq_vecMul]
    exact (add_sub_add_right_eq_sub _ _ _).symm
  have h5 : (π * tangentRMS Z n) t - tangentRMS Z (π * n) t = 0 := by
    have h6 := congrArg (· ᵥ* S') h4
    simpa only [Matrix.vecMul_vecMul, hS, Matrix.vecMul_one, Matrix.zero_vecMul] using h6
  rw [tangentRMS_row_dar, hπd, halfMat_mul_row_dar, halfMat_mul_row_dar, hut, hus, hnt, hns,
    zero_add, zero_add] at h5
  by_cases hb0 : b = 0
  · rw [hb0, dotProduct_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb0
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨j⟩).ne'
  have h6 := congrFun h5 j
  simp only [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at h6
  have h7 : (b ᵥ* Z) ⬝ᵥ b / (Fintype.card d : ℝ) * b j = 0 := by linear_combination (-8 / 3) * h6
  exact (div_eq_zero_iff.1 ((mul_eq_zero.1 h7).resolve_right hj)).resolve_right hd0

/-- Helper: the read with the queries `λ Q_i`, the keys `Km_i` and the values `VV_i`. -/
private def readOf_dar {H dh : Type} (Q Km VV : H → Matrix d dh ℝ) (lam : ℝ) :
    Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ := Matrix.of fun a j =>
  Sum.elim (fun m => (lam • Q j.1) a m) (Sum.elim (fun m => Km j.1 a m) fun m => VV j.1 a m) j.2

omit [DecidableEq d] in
/-- Helper: **a change of basis of the hidden state,** which the read takes back, does not move the
output: `ẇ = 0` along `(n Z, -Z R, 0)`, `R` the read. -/
private theorem dotAttentionPos_gauge_dar {dh : Type} [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ) (n : Matrix T d ℝ)
    (y : H → OffDiag sees → ℝ) (Z : Matrix d d ℝ) :
    dotAttentionPos sees K Q Km VV OO lam (n, y) (n * Z, -(Z * readOf_dar Q Km VV lam), 0) = 0 := by
  have h1 : ∀ i, headPart Sum.inl (-(Z * readOf_dar Q Km VV lam)) i = -(Z * (lam • Q i)) :=
    fun _ => rfl
  have h2 : ∀ i, headPart (Sum.inr ∘ Sum.inl) (-(Z * readOf_dar Q Km VV lam)) i = -(Z * Km i) :=
    fun _ => rfl
  have h3 : ∀ i, headPart (Sum.inr ∘ Sum.inr) (-(Z * readOf_dar Q Km VV lam)) i = -(Z * VV i) :=
    fun _ => rfl
  have h4 : ∀ i : H, headOutPart (0 : Matrix (H × dh) d ℝ) i = 0 := fun _ => rfl
  have h5 : ∀ i t s, kernelProd K (-(Z * (lam • Q i))) (Km i) t s
        + kernelProd K (lam • Q i) (-(Z * Km i)) t s
      = -(Z * kernelProd K (lam • Q i) (Km i) t s + kernelProd K (lam • Q i) (Km i) t s * Zᵀ) := by
    intro i t s
    unfold kernelProd
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_neg, neg_add]
  -- the scores do not move
  have h6 : ∀ i, pairScoreDot (fun i => kernelProd K (lam • Q i) (Km i))
      (fun i t s => -(Z * kernelProd K (lam • Q i) (Km i) t s
        + kernelProd K (lam • Q i) (Km i) t s * Zᵀ)) (n * Z) n i = 0 := by
    intro i
    ext t s
    generalize hG : kernelProd K (lam • Q i) (Km i) t s = G
    show ((n t ᵥ* Z) ᵥ* kernelProd K (lam • Q i) (Km i) t s) ⬝ᵥ n s
      + (n t ᵥ* kernelProd K (lam • Q i) (Km i) t s) ⬝ᵥ (n s ᵥ* Z)
      + (n t ᵥ* -(Z * kernelProd K (lam • Q i) (Km i) t s
        + kernelProd K (lam • Q i) (Km i) t s * Zᵀ)) ⬝ᵥ n s = 0
    have h7 : (n t ᵥ* G) ⬝ᵥ (n s ᵥ* Z) = (n t ᵥ* (G * Zᵀ)) ⬝ᵥ n s := by
      rw [← vecMul_vecMul, vecMul_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    rw [hG, h7, Matrix.vecMul_neg, Matrix.vecMul_add, neg_dotProduct, add_dotProduct,
      Matrix.vecMul_vecMul]
    ring
  have h8 : ∀ i, weightDot (offWeights sees y i) 0 = 0 := fun i => by
    ext t s
    show offWeights sees y i t s * (0 - ∑ r, offWeights sees y i t r * 0) = 0
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]
  unfold dotAttentionPos pairHeadsDot
  simp only [h1, h2, h3, h4, h5, h6, h8]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc, add_neg_cancel]

/-- Helper: **the count for `ε > 0`:** the count without normalization holds on the open set
`N_ε(B)`, where `ñ = n Z` since `c = 0`; every matrix `Z` occurs in its space of directions, so the
directions with an antisymmetric `Z` form a space with `d²` replaced by `d (d - 1) / 2`. -/
private theorem freeCountRMS_dar {ε : ℝ} (hε : 0 < ε) (hd : 2 ≤ Fintype.card d)
    (hrefl : ∀ t, sees t t) [DecidableEq H] {dh : Type} [Fintype dh] [DecidableEq dh]
    (K : T → T → Matrix dh dh ℝ) (t s₁ s₂ : T) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (ht1 : sees t s₁) (ht2 : sees t s₂) (R : Matrix dh dh ℝ) (hR : IsUnit R.det)
    (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R) (Q Km : H → Matrix d dh ℝ)
    (hQ : ∀ i, (Q i).rank = Fintype.card dh) (hKm : ∀ i, (Km i).rank = Fintype.card dh)
    (J : H → dh ↪ d) (hJ : ∀ a : d, ∃ i j, J i j = a) (e : H → ℕ) (he : Function.Injective e)
    (τ : ℝ) (hτ : 0 < τ) (lam : ℝ) (hlam : 0 < lam) {S' : Matrix d d ℝ}
    (hS : (∑ i, coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)) * S' = 1)
    {v v₀ : d → ℝ} (hN : rmsNorm ε (rowsEq T v) = rowsEq T v₀)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hvB : rowsEq T v ∈ B)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : ∀ h ∈ B, ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
        (offWeights sees y) (rmsNorm ε h) ∈ O) :
    FreeCountRMS ε B (Metric.ball (0 : H → OffDiag sees → ℝ) 2)
      (fun p => headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
        (offWeights sees p.2) p.1)
      (dotAttentionPos sees K Q Km (fun i => coordValues (J i))
        (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) lam)
      O (Fintype.card d * (Fintype.card d - 1) / 2
        + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) := by
  -- the set `B' = N_ε(B)`
  obtain ⟨B', hB'd⟩ : ∃ B', B' = rmsNorm ε '' B := ⟨_, rfl⟩
  have hB' : IsOpen B' := by rw [hB'd]; exact isOpen_image_rmsNorm_dar hε hB
  have hv₀ : rowsEq T v₀ ∈ B' := by rw [hB'd, ← hN]; exact ⟨_, hvB, rfl⟩
  have hB'0 : ∀ n ∈ B', ∀ t, n t ≠ 0 := by
    rw [hB'd]
    rintro _ ⟨h, hh, rfl⟩ r h0
    refine hB0 h hh r ?_
    rw [← invRMS_rmsNorm_dar hε h]
    show Real.sqrt _ • rmsNorm ε h r = 0
    rw [h0, smul_zero]
  have hO' : ∀ n ∈ B', ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
        (offWeights sees y) n ∈ O := by
    rw [hB'd]
    rintro _ ⟨h, hh, rfl⟩ y hy
    exact hO h hh y hy
  obtain ⟨Zp, Ks, hKs, hcnt⟩ := freeCount_attentionPos false hd sees K t s₁ s₂ h1 h2 ht1 ht2 R hR
    hK1 hK2 Q Km hQ hKm J hJ e he τ hτ lam hlam v₀ B' hB' hv₀ hB'0 O hO'
  have hdE : Module.finrank ℝ (Matrix d d ℝ) = Fintype.card d ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  refine ⟨Zp, Ks ⊓ (antisymmetric d).comap (LinearMap.fst ℝ _ _),
    (finrank_inf_comap_le_dar Ks (antisymmetric d) (by rw [hdE]; exact hKs) fun Z => ?_).trans
      (le_of_eq (by rw [finrank_antisymmetric])), fun p U F hU hOU hF => ?_⟩
  · -- every `Z` occurs, with the read that takes the change of basis back
    refine ⟨(-(Z * readOf_dar Q Km (fun i => coordValues (J i)) lam), 0), ?_⟩
    have hz := fun n y => dotAttentionPos_gauge_dar (sees := sees) K Q Km
      (fun i => coordValues (J i)) (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) lam n y Z
    obtain ⟨h3, h4⟩ := hcnt (Z, -(Z * readOf_dar Q Km (fun i => coordValues (J i)) lam), 0)
      Set.univ (fun _ => 0) isOpen_univ (by rw [closure_univ]; exact Set.subset_univ _)
      (fun h0 => absurd h0 (by decide)) fun n _ y _ _ t => ⟨0, by
        have h5 := congrFun (hz n y) t
        rw [zero_smul]
        refine Eq.trans ?_ h5
        exact sub_zero _, fun _ => rfl⟩
    refine h4 ?_
    -- `n S Z' = 0` for all `n` in the open set `B'`
    obtain ⟨M, hM⟩ : ∃ M, M = (∑ i, coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
      * Zp (Z, -(Z * readOf_dar Q Km (fun i => coordValues (J i)) lam), 0) := ⟨_, rfl⟩
    have h5 : ∀ n ∈ B', n * M = 0 := fun n hn => by
      funext r
      obtain ⟨a, ha, ha0⟩ := h3 n hn 0 (Metric.mem_ball_self two_pos) r
      rw [ha0 rfl, zero_smul] at ha
      have h6 : (0 : Matrix T d ℝ) r - (n * M) r = 0 := by
        refine Eq.trans ?_ ha
        rw [hM, ← Matrix.mul_assoc, ← headsOut_zero_dar (sees := sees), ← hz n 0]
        rfl
      rw [sub_eq_zero] at h6
      exact h6.symm
    have h6 := eq_zero_of_isOpen_dar (f := fun n : Matrix T d ℝ => n * M)
      (fun n => anMul_dar (P := Matrix T d ℝ) (M := fun n => n) analyticAt_id (anConst_dar M))
      hB' hv₀ h5
    have h7 : M = 0 := by
      ext i j
      have h8 := congrFun (congrFun (h6 (Matrix.of fun _ => Pi.single i 1)) t) j
      rw [Matrix.mul_apply_eq_vecMul] at h8
      have h9 : (Pi.single i 1 ᵥ* M) j = 0 := h8
      rw [single_one_vecMul] at h9
      exact h9
    have h8 := congrArg (S' * ·) (hM.symm.trans h7)
    simpa only [← Matrix.mul_assoc, mul_eq_one_comm.1 hS, Matrix.one_mul, Matrix.mul_zero] using h8
  · -- `c = 0`, so `Z` is antisymmetric and `ñ = n Z`
    have hF' : ∀ n ∈ B', ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
          (offWeights sees y) n ∈ U →
        dotAttentionPos sees K Q Km (fun i => coordValues (J i))
          (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) lam (n, y)
          (tangentRMS p.1 n, p.2.1, p.2.2)
        = F (headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
          (offWeights sees y) n) := by
      rw [hB'd]
      rintro _ ⟨h, hh, rfl⟩ y hy hU
      exact hF h hh y hy hU
    have hq := quad_eq_zero_dar hrefl h1 ht1 K Q Km (fun i => coordValues (J i))
      (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) lam hS hB' hv₀ hO' hOU p.1 p.2.1 p.2.2 hF'
    have hT : ∀ n : Matrix T d ℝ, tangentRMS p.1 n = n * p.1 := fun n => by
      funext r
      rw [tangentRMS_row_dar, hq, zero_div, zero_smul, sub_zero]
      rfl
    simp only [hT] at hF' ⊢
    obtain ⟨h3, h4⟩ := hcnt p U F hU hOU (fun h0 => absurd h0 (by decide)) fun n hn y hy ho t =>
      ⟨0, by
        rw [zero_smul]
        exact congrFun (sub_eq_zero.2 (hF' n hn y hy ho)) t, fun _ => rfl⟩
    refine ⟨fun h hh y hy => ?_, fun h0 => ⟨h4 h0, mem_antisymmetric_dar hq⟩⟩
    have h5 := h3 (rmsNorm ε h) (by rw [hB'd]; exact ⟨h, hh, rfl⟩) y hy
    refine sub_eq_zero.1 (funext fun r => ?_)
    obtain ⟨a, ha, ha0⟩ := h5 r
    rw [ha0 rfl, zero_smul] at ha
    exact ha

end Count

/-! ### The output near equal rows -/

section Rows

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

omit [DecidableEq d] in
/-- Helper: **the ball of hidden states:** near `1 v` no row vanishes, and the outputs with all free
weights in the ball of radius `2` lie in the neighbourhood `O` of `1 v'`, as the closed ball is
compact and the output at `1 v` is `1 v'` for all weights. -/
private theorem exists_ball_dar {ε : ℝ} (hε : 0 < ε) (C : H → Matrix d d ℝ) {v v₀ v' : d → ℝ}
    (hv : v ≠ 0) (hvS : v₀ ᵥ* ∑ i, C i = v') (hN : rmsNorm ε (rowsEq T v) = rowsEq T v₀)
    {O : Set (Matrix T d ℝ)} (hO : O ∈ 𝓝 (rowsEq T v')) :
    ∃ r : ℝ, 0 < r ∧ ∀ h ∈ Metric.ball (rowsEq T v) r, (∀ t, h t ≠ 0) ∧
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        headsOut C (offWeights sees y) (rmsNorm ε h) ∈ O := by
  classical
  have hne : ∀ t, rowsEq T v t ≠ 0 := fun _ => hv
  have h1 : ∀ᶠ h : Matrix T d ℝ in 𝓝 (rowsEq T v), ∀ t, h t ≠ 0 :=
    eventually_all.2 fun t => (continuous_apply t).continuousAt.eventually_ne (hne t)
  have h2 : ∀ᶠ h : Matrix T d ℝ in 𝓝 (rowsEq T v),
      ∀ y ∈ Metric.closedBall (0 : H → OffDiag sees → ℝ) 2,
        headsOut C (offWeights sees y) (rmsNorm ε h) ∈ O := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : ContinuousAt (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        (rmsNorm ε x.1, x.2)) (rowsEq T v, y) :=
      (ContinuousAt.comp (g := rmsNorm ε)
        (f := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.1) (x := (rowsEq T v, y))
        (differentiable_rmsNorm (T := T) (d := d) hε _).continuousAt continuousAt_fst).prodMk
        continuousAt_snd
    have ho := (analyticOnNhd_out_dar (sees := sees) C (rmsNorm ε (rowsEq T v), y)
      (Set.mem_univ _)).continuousAt
    have hco := ContinuousAt.comp (f := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        (rmsNorm ε x.1, x.2)) (x := (rowsEq T v, y)) ho hc
    refine hco.eventually_mem ?_
    show O ∈ 𝓝 (headsOut C (offWeights sees y) (rmsNorm ε (rowsEq T v)))
    rw [hN, headsOut_rowsEq_dar, hvS]
    exact hO
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  exact ⟨r, hr, fun h hh => ⟨(h3 h hh).1,
    fun y hy => (h3 h hh).2 y (Metric.ball_subset_closedBall hy)⟩⟩

/-- Helper: **the outputs contain an open set:** at `y = 0` they are the `n S`, with `n` in the open
set `N_ε(B)`. -/
private theorem out_open_dar {ε : ℝ} (hε : 0 < ε) (C : H → Matrix d d ℝ) {S' : Matrix d d ℝ}
    (hS : (∑ i, C i) * S' = 1) {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hBn : B.Nonempty) :
    (interior {h' : Matrix T d ℝ | ∃ h ∈ B, ∃ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      h' = headsOut C (offWeights sees y) (rmsNorm ε h)}).Nonempty := by
  have hS2 : S' * ∑ i, C i = 1 := mul_eq_one_comm.1 hS
  obtain ⟨h₀, hh₀⟩ := hBn
  have hcont : Continuous fun h' : Matrix T d ℝ => h' * S' :=
    Continuous.matrix_mul continuous_id continuous_const
  refine ⟨rmsNorm ε h₀ * ∑ i, C i, interior_maximal (s := _)
    (t := (fun h' => h' * S') ⁻¹' (rmsNorm ε '' B)) ?_
    ((isOpen_image_rmsNorm_dar hε hB).preimage hcont) ?_⟩
  · rintro h' ⟨h, hh, hhh⟩
    have hhh' : rmsNorm ε h = h' * S' := hhh
    refine ⟨h, hh, 0, Metric.mem_ball_self two_pos, ?_⟩
    rw [headsOut_zero_dar, hhh', Matrix.mul_assoc, hS2, Matrix.mul_one]
  · refine ⟨h₀, hh₀, ?_⟩
    show rmsNorm ε h₀ = rmsNorm ε h₀ * (∑ i, C i) * S'
    rw [Matrix.mul_assoc, hS, Matrix.mul_one]

end Rows

/-! ### The data -/

section Data

variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh] {K : T → T → Matrix dh dh ℝ}
  {b : H → T → T → ℝ}

/-- Helper: the write with the outputs `OO_i`. -/
private def writeOf_dar (OO : H → Matrix dh d ℝ) : Matrix (H × dh) d ℝ :=
  Matrix.of fun p b => OO p.1 p.2 b

omit [Fintype d] [DecidableEq d] in
/-- Helper: the read and the write with their own names of the columns and rows. -/
private theorem dirEquiv_readOf_dar (hb : IsAttentionPosBlock A k sees H dh K b) (n : Matrix T d ℝ)
    (X : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (Y : Matrix (H × dh) d ℝ) :
    dirEquiv_dar (Matrix T d ℝ) hb (n, X.submatrix id hb.er, Y.submatrix hb.ew id) = (n, X, Y) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext a j
    show X a (hb.er (hb.er.symm j)) = X a j
    rw [Equiv.apply_symm_apply]
  · ext p b
    show Y (hb.ew (hb.ew.symm p)) b = Y p b
    rw [Equiv.apply_symm_apply]

omit [DecidableEq d] in
/-- Helper: the derivative of the block of `A` is that of the attention block of its heads. -/
private theorem fderiv_block_dar (hb : IsAttentionPosBlock A k sees H dh K b)
    (q₀ q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) q₀ q
      = fderiv ℝ (attnMap_dar sees K b : Dir_dar T d H dh → Matrix T d ℝ)
          (dirEquiv_dar (Matrix T d ℝ) hb q₀) (dirEquiv_dar (Matrix T d ℝ) hb q) := by
  have hf : (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
      A.f k (q.1 * q.2.1) * q.2.2)
      = fun q => attnMap_dar sees K b (dirEquiv_dar (Matrix T d ℝ) hb q) :=
    funext fun q => block_eq_dar hb q
  rw [hf]
  have hE := (LinearMap.toContinuousLinearMap
    (dirEquiv_dar (Matrix T d ℝ) hb).toLinearMap).hasFDerivAt (x := q₀)
  have hc := HasFDerivAt.comp q₀ (analyticAt_attnMap_dar (sees := sees) (K := K) (b := b)
    (dirEquiv_dar (Matrix T d ℝ) hb q₀)).differentiableAt.hasFDerivAt hE
  exact DFunLike.congr_fun hc.fderiv q

omit [DecidableEq d] in
/-- Helper: **`FreeCountRMS` does not depend on the names** of the columns of the read and of the
rows of the write. -/
private theorem freeCountRMS_transport_dar (hb : IsAttentionPosBlock A k sees H dh K b) {ε : ℝ}
    {Y : Type*} {B : Set (Matrix T d ℝ)} {W : Set Y} {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Dir_dar T d H dh → Matrix T d ℝ}
    {dotl' : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ →
      Matrix T d ℝ} {O : Set (Matrix T d ℝ)} {N : ℕ}
    (hdot : ∀ p q, dotl' p q = dotl p (dirEquiv_dar (Matrix T d ℝ) hb q))
    (h : FreeCountRMS ε B W out dotl O N) : FreeCountRMS ε B W out dotl' O N := by
  obtain ⟨Zp, V, hV, h1⟩ := h
  let E := dirEquiv_dar (Matrix d d ℝ) hb
  refine ⟨Zp ∘ₗ E.toLinearMap, V.comap E.toLinearMap, le_trans ?_ hV, fun p U F hU hOU hF => ?_⟩
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := E.toLinearMap.restrict (p := V.comap E.toLinearMap) (q := V) fun _ hx => hx) ?_
    intro x y hxy
    exact Subtype.ext (E.injective (congrArg Subtype.val hxy))
  · have h2 := h1 (E p) U F hU hOU fun h hh y hy ho => by
      have h3 := hF h hh y hy ho
      rw [hdot] at h3
      exact h3
    refine ⟨fun h hh y hy => ?_, h2.2⟩
    rw [hdot]
    exact h2.1 h hh y hy

variable [DecidableEq T]

/-- Helper: the coefficients of `λ^0` and `λ^1` in the derivative of the output. -/
private noncomputable def dotCoeff_dar (hb : IsAttentionPosBlock A k sees H dh K b)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (a : ℤ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap
    ((if a = 0 then dotLin_dar K Q Km VV OO 0 p
        else dotLin_dar K Q Km VV OO 1 p - dotLin_dar K Q Km VV OO 0 p)
      ∘ₗ (dirEquiv_dar (Matrix T d ℝ) hb).toLinearMap)

omit [DecidableEq d] in
/-- Helper: the derivative of the output for `λ` is the sum of its two coefficients. -/
private theorem sum_dotCoeff_dar (hb : IsAttentionPosBlock A k sees H dh K b)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • dotCoeff_dar hb Q Km VV OO a p) q
      = dotAttentionPos sees K Q Km VV OO lam p (dirEquiv_dar (Matrix T d ℝ) hb q) := by
  rw [Finset.sum_pair (by decide), zpow_zero, zpow_one, one_smul]
  exact dotAttentionPos_affine_dar K Q Km VV OO lam p _

omit [DecidableEq d] in
/-- Helper: the coefficients are analytic in the hidden state and the free weights. -/
private theorem analyticOnNhd_dotCoeff_dar (hb : IsAttentionPosBlock A k sees H dh K b)
    (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (a : ℤ)
    (q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) :
    AnalyticOnNhd ℝ (fun p => dotCoeff_dar hb Q Km VV OO a p q) Set.univ := by
  have h := fun lam => analyticOnNhd_dotAttentionPos_dar (sees := sees) K Q Km VV OO lam
    (dirEquiv_dar (Matrix T d ℝ) hb q)
  by_cases ha : a = 0
  · subst ha
    exact h 0
  · have e : (fun p => dotCoeff_dar hb Q Km VV OO a p q)
        = fun p => dotAttentionPos sees K Q Km VV OO 1 p (dirEquiv_dar (Matrix T d ℝ) hb q)
          - dotAttentionPos sees K Q Km VV OO 0 p (dirEquiv_dar (Matrix T d ℝ) hb q) := by
      funext p
      unfold dotCoeff_dar
      rw [ite_eq_right ha]
      rfl
    rw [e]
    exact (h 1).sub (h 0)

omit [DecidableEq d] [Fintype H] in
/-- Helper: the attention weights of the block with the queries `λ Q_i` at `n` are `offWeights` of
the free family. -/
private theorem offWeights_family_dar (hrefl : ∀ t, sees t t) (K : T → T → Matrix dh dh ℝ)
    (b : H → T → T → ℝ) (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (n : Matrix T d ℝ) :
    offWeights sees (fun i p => pairWeights sees
        (fun i t s => lam • kernelProd K (Q i) (Km i) t s) b n i p.1.1 p.1.2)
      = pairWeights sees (fun i => kernelProd K (lam • Q i) (Km i)) b n := by
  refine (attnWeights_eq_dar hrefl fun i =>
    pairScores (fun t s => lam • kernelProd K (Q i) (Km i) t s) (b i) n).trans ?_
  funext i
  have h : (fun t s => lam • kernelProd K (Q i) (Km i) t s) = kernelProd K (lam • Q i) (Km i) :=
    funext fun t => funext fun s => (kernelProd_smul_left_dar K lam (Q i) (Km i) t s).symm
  rw [h]
  rfl

omit [DecidableEq d] in
/-- Helper: the output of the block, written with the free family. -/
private theorem block_family_dar (hb : IsAttentionPosBlock A k sees H dh K b)
    (hrefl : ∀ t, sees t t) (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) :
    A.f k (n * (readOf_dar Q Km VV lam).submatrix id hb.er) * (writeOf_dar OO).submatrix hb.ew id
      = headsOut (fun i => VV i * OO i) (offWeights sees fun i p => pairWeights sees
        (fun i t s => lam • kernelProd K (Q i) (Km i) t s) b n i p.1.1 p.1.2) n := by
  refine (block_eq_dar hb (n, (readOf_dar Q Km VV lam).submatrix id hb.er,
    (writeOf_dar OO).submatrix hb.ew id)).trans ?_
  rw [dirEquiv_readOf_dar, offWeights_family_dar hrefl, attnMap_eq_dar]
  rfl

omit [DecidableEq d] in
/-- Helper: the derivative of the block, written with the free family. -/
private theorem fderiv_family_dar (hb : IsAttentionPosBlock A k sees H dh K b)
    (hrefl : ∀ t, sees t t) (Q Km VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) :
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) (n, (readOf_dar Q Km VV lam).submatrix id hb.er,
          (writeOf_dar OO).submatrix hb.ew id)
      = ∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • dotCoeff_dar hb Q Km VV OO a
        (n, fun i p => pairWeights sees
          (fun i t s => lam • kernelProd K (Q i) (Km i) t s) b n i p.1.1 p.1.2) := by
  refine ContinuousLinearMap.ext fun q => ?_
  refine (fderiv_block_dar hb _ q).trans
    (Eq.trans ?_ (sum_dotCoeff_dar hb Q Km VV OO lam _ q).symm)
  rw [dirEquiv_readOf_dar]
  exact fderiv_attnMap_dar Q Km VV OO lam (n, readOf_dar Q Km VV lam, writeOf_dar OO) _
    rfl rfl rfl rfl _ (offWeights_family_dar hrefl K b Q Km lam n)

end Data

end Helpers

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

/-- **Attention blocks have `BlockDataRMS`,** with a position kernel and a bias, for the number
`d (d - 1) / 2 + ∑ (dim commutant(R) + d_h²)`, the sum over the heads: `d (d - 1) / 2` plus the
dimension of the symmetries inside the heads for the kernels of the paper. -/
theorem nonempty_blockDataRMS_attentionPos {A : Arch T d L} {k : Fin L} {ε : ℝ} (hε : 0 < ε)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) (H dh : Type) [Fintype H]
    [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (hb : IsAttentionPosBlock A k sees H dh K b) (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (R : Matrix dh dh ℝ) (hR : IsUnit R.det)
    (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R) (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0)
    (hd : 2 ≤ Fintype.card d) (hdh : Fintype.card dh ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (v' : d → ℝ) (hv' : v' ≠ 0)
    (O : Set (Matrix T d ℝ)) (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockDataRMS A k ε (Fintype.card d * (Fintype.card d - 1) / 2
      + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) O) := by
  classical
  -- the heads have positive width, as `H d_h ≥ d ≥ 2`
  have hdhne : Nonempty dh := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Fintype.card_eq_zero (α := dh), mul_zero] at hH
    omega
  -- the weights: generic queries and keys, coordinates `J_i` that cover `d`, and `τ`, `v`, `v₀`
  obtain ⟨Q, Km, hQ, hKm, hΓ⟩ := exists_queries_keys_dar (H := H) hd hdh K hK0
  obtain ⟨J, hJ⟩ := exists_cover_dar (H := H) (dh := dh) hdh hH
  obtain ⟨e, he⟩ : ∃ e : H → ℕ, Function.Injective e :=
    ⟨fun i => Fintype.equivFin H i, fun i j h => (Fintype.equivFin H).injective (Fin.ext h)⟩
  obtain ⟨s, hs0, hsum⟩ := exists_sum_values_dar J hJ e
  obtain ⟨τ, hτ, v, v₀, hv, hvS, hN⟩ := exists_row_dar (T := T) hε hs0 hv'
  rw [← hsum τ] at hvS
  have hS : (∑ i, coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
      * Matrix.diagonal (fun a => (τ * s a)⁻¹) = 1 := by
    rw [hsum τ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun a => mul_inv_cancel₀ (mul_pos hτ (hs0 a)).ne')
  have hSi : ∀ w : Matrix T d ℝ,
      w * (∑ i, coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)) = 0 → w = 0 :=
    fun w hw => by rw [← Matrix.mul_one w, ← hS, ← Matrix.mul_assoc, hw, Matrix.zero_mul]
  -- the ball `B`
  obtain ⟨r, hr, hB⟩ := exists_ball_dar (sees := sees) hε
    (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)) hv hvS hN hO
  have hvB : rowsEq T v ∈ Metric.ball (rowsEq T v) r := Metric.mem_ball_self hr
  have hBc : IsPreconnected (Metric.ball (rowsEq T v) r) :=
    (convex_ball (rowsEq T v) r).isPreconnected
  have hcount := freeCountRMS_dar hε hd hrefl K t s₁ s₂ h1 h2 ht1 ht2 R hR hK1 hK2 Q Km
    hQ hKm J hJ e he τ hτ 1 one_pos hS hN (Metric.ball (rowsEq T v) r) Metric.isOpen_ball hvB
    (fun h hh => (hB h hh).1) O fun h hh => (hB h hh).2
  exact ⟨{
    Y := H → OffDiag sees → ℝ
    v := v
    B := Metric.ball (rowsEq T v) r
    isOpen_B := Metric.isOpen_ball
    isPreconnected_B := hBc
    mem_B := hvB
    ne_zero_B := fun h hh => (hB h hh).1
    W := Metric.ball 0 2
    isOpen_W := Metric.isOpen_ball
    isPreconnected_W := (convex_ball _ _).isPreconnected
    nonempty_W := ⟨0, Metric.mem_ball_self two_pos⟩
    R := fun lam => (readOf_dar Q Km (fun i => coordValues (J i)) lam).submatrix id hb.er
    V := fun _ => (writeOf_dar fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ).submatrix hb.ew id
    wf := _
    isFree := freeFamily_pairWeights_rmsNorm hε hd sees hrefl
      (fun i => kernelProd K (Q i) (Km i)) b hΓ _ Metric.isOpen_ball fun h hh => (hB h hh).1
    out := fun p => headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
      (offWeights sees p.2) p.1
    analytic_out := analyticOnNhd_out_dar _
    S := {0, 1}
    dot := dotCoeff_dar hb Q Km (fun i => coordValues (J i))
      fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ
    analytic_dot := fun a _ q => analyticOnNhd_dotCoeff_dar hb _ _ _ _ a q
    out_eq := Eventually.of_forall fun lam h _ =>
      block_family_dar hb hrefl Q Km _ _ lam (rmsNorm ε h)
    dot_eq := Eventually.of_forall fun lam h _ =>
      fderiv_family_dar hb hrefl Q Km _ _ lam (rmsNorm ε h)
    out_mem := fun h hh => (hB h hh).2
    out_open := out_open_dar hε _ hS Metric.isOpen_ball ⟨_, hvB⟩
    injective := by
      -- at `y = 0` every token puts all its weight on itself, and `ẇ = ñ S`
      refine ⟨1, one_pos, rowsEq T v, hvB, 0, Metric.mem_ball_self two_pos, fun u hu => ?_⟩
      rw [sum_dotCoeff_dar] at hu
      have h1 := dotAttentionPos_zero_dar (sees := sees) K Q Km (fun i => coordValues (J i))
        (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) 1 (rmsNorm ε (rowsEq T v))
        (fderiv ℝ (rmsNorm ε) (rowsEq T v) u)
      have h2 := h1.symm.trans hu
      exact eq_zero_of_fderiv_rmsNorm_dar hε _ u (hSi _ h2)
    count := ⟨1, one_pos, freeCountRMS_transport_dar hb
      (fun p q => sum_dotCoeff_dar hb Q Km _ _ 1 p q) hcount⟩ }⟩

end Skips
