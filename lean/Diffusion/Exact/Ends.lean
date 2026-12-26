import Diffusion.Basis.LayerNorm
import Diffusion.Design.Scores
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Theorem 5: the scales, the heads and the scores of the first layer

Paper, Appendix B.5, Step 4 of the proof of Theorem 5: what follows from one matrix `M` that moves
all rows that the first layer reads.

* `exists_rescaling`: "*The scale.*" `E P ([s_t'] - [s_t] M) = 0` for enough timesteps makes `M`
  diagonal, and `s_t` moves by the same rescaling.
* `exists_head_symmetry`: "*Values and outputs.*" The matrices `W_{V,i}` and `W_{O,i}` move by the
  rescalings of the scale and the gate and by a symmetry of the head.
* `scores_of_self`: "*Queries and keys.*" If the score of a token for another one moves as the score
  of the token for itself, none of the two moves, since the score is odd in the other token.
* `fderiv_qkScore_rescaled`: the derivative of a score along a direction that moves the two rows by
  `[λ]` is the one along another direction of the weights, for fixed rows.
-/

namespace Diffusion

open Matrix
open scoped Matrix.Norms.Elementwise

variable {d k : Type*} [Fintype d] [DecidableEq d] [Fintype k] [DecidableEq k]

omit [DecidableEq d] in
/-- If the vectors `v i` are pairwise linearly independent, there is a linear functional that
vanishes at `v j` and at no other `v i`. -/
private theorem exists_functional {V : Type*} [AddCommGroup V] [Module ℝ V] {v : d → V}
    (hv : ∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j]) (j : d) :
    ∃ φ : V →ₗ[ℝ] ℝ, φ (v j) = 0 ∧ ∀ i, i ≠ j → φ (v i) ≠ 0 := by
  -- the other vectors are not zero in the quotient by the line of `v j`
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : {i // i ≠ j} => (Submodule.span ℝ {v j}).mkQ (v i)) (fun i h0 => by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
      obtain ⟨c, hc⟩ := h0
      have h1 := LinearIndependent.pair_iff.1 (hv i j i.2) 1 (-c) (by
        rw [← hc, one_smul, neg_smul, add_neg_cancel])
      exact one_ne_zero h1.1)
  refine ⟨φ ∘ₗ (Submodule.span ℝ {v j}).mkQ, ?_, fun i hi => hφ ⟨i, hi⟩⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_span_singleton_self _), map_zero]

/-- **The scale:** let the columns of `Z` (in the proof `Z = E P`) be pairwise linearly independent,
and for every `j` let the rows `s_t` without the entry `j` span everything, for the timesteps `t`.
If `Z ([s_t'] - [s_t] M) = 0` for all `t`, then `M = [λ]` and `s_t' = λ ⊙ s_t`. -/
theorem exists_rescaling [Nontrivial d] {T n : Type*} {Z : Matrix n d ℝ} {s s' : T → d → ℝ}
    {M : Matrix d d ℝ} (hZ : ∀ i j, i ≠ j → LinearIndependent ℝ ![Zᵀ i, Zᵀ j])
    (hs : ∀ j (c : d → ℝ), c j = 0 → (∀ t, s t ⬝ᵥ c = 0) → c = 0)
    (h : ∀ t, Z * (diagonal (s' t) - diagonal (s t) * M) = 0) :
    ∃ l : d → ℝ, M = diagonal l ∧ ∀ t, s' t = l * s t := by
  -- the column `j` of the hypothesis
  have hcol : ∀ t j, ∑ k, (s t k * M k j) • Zᵀ k = s' t j • Zᵀ j := by
    intro t j
    funext i
    have h1 := congrFun (congrFun (h t) i) j
    rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.mul_apply, Matrix.zero_apply,
      sub_eq_zero] at h1
    simp only [Matrix.diagonal_mul] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    rw [mul_comm (s' t j), h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- `M` has no entries off the diagonal
  have hoff : ∀ k j, k ≠ j → M k j = 0 := by
    intro k j hkj
    obtain ⟨φ, hφj, hφ⟩ := exists_functional (v := fun i => Zᵀ i) hZ j
    have h1 := hs j (fun k => φ (Zᵀ k) * M k j) (by simp only [hφj, zero_mul]) fun t => by
      have h2 := congrArg φ (hcol t j)
      rw [map_sum, map_smul, hφj, smul_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      ring
    exact (mul_eq_zero.1 (congrFun h1 k)).resolve_left (hφ k hkj)
  refine ⟨fun j => M j j, ?_, fun t => funext fun j => ?_⟩
  · ext k j
    by_cases hkj : k = j
    · rw [hkj, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hkj, hoff k j hkj]
  · -- the diagonal entry: the column `j` of `Z` is not zero
    obtain ⟨i, hi⟩ := exists_ne j
    have h1 := hcol t j
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [hoff k j hk, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)] at h1
    have h2 : Zᵀ j ≠ 0 := (hZ j i hi.symm).ne_zero 0
    rw [Pi.mul_apply, mul_comm, smul_left_injective ℝ h2 h1]

/-- **Values and outputs:** if `(W_V W_O)' = -[λ] W_V W_O - W_V W_O [κ]`, with independent columns
of `W_V` and independent rows of `W_O`, then `W_V' = W_V X - [λ] W_V` and `W_O' = -X W_O - W_O [κ]`
with one matrix `X`: a symmetry of the head and two rescalings. -/
theorem exists_head_symmetry {WV WV' : Matrix d k ℝ}
    {WO WO' : Matrix k d ℝ} {l κ : d → ℝ} (hV : ∃ U : Matrix k d ℝ, U * WV = 1)
    (hO : ∃ R : Matrix d k ℝ, WO * R = 1)
    (h : WV' * WO + WV * WO' = -(diagonal l * (WV * WO)) - WV * WO * diagonal κ) :
    ∃ X : Matrix k k ℝ, WV' = WV * X - diagonal l * WV ∧ WO' = -(X * WO) - WO * diagonal κ := by
  obtain ⟨U, hU⟩ := hV
  obtain ⟨R, hR⟩ := hO
  -- both sides of the equation: `(W_V' + [λ] W_V) W_O = W_V (-(W_O' + W_O [κ]))`
  have h1 : (WV' + diagonal l * WV) * WO = WV * -(WO' + WO * diagonal κ) := by
    rw [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      ← Matrix.mul_assoc WV WO]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  -- multiply by the right inverse of `W_O`
  obtain ⟨X, h2⟩ : ∃ X : Matrix k k ℝ, WV' + diagonal l * WV = WV * X := by
    refine ⟨-(WO' + WO * diagonal κ) * R, ?_⟩
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, hR, Matrix.mul_one]
  refine ⟨X, eq_sub_of_add_eq h2, ?_⟩
  -- insert it, and multiply by the left inverse of `W_V`
  have h3 : X * WO = -(WO' + WO * diagonal κ) := by
    rw [h2] at h1
    have h4 := congrArg (fun A => U * A) h1
    simpa only [← Matrix.mul_assoc, hU, Matrix.one_mul] using h4
  rw [h3, neg_neg, add_sub_cancel_right]

omit [DecidableEq d] [DecidableEq k] in
/-- The score is analytic in the weights and the two rows together. -/
private theorem contDiff_score {ε : ℝ} (hε : 0 < ε) (R : Matrix k k ℝ) : ContDiff ℝ ⊤
    fun p : ScoreWts d k × (d → ℝ) × (d → ℝ) => qkScore ε R p.1 p.2.1 p.2.2 := by
  -- the entries of the two rows `a W_Q` and `b W_K`
  have hQ : ∀ x, ContDiff ℝ ⊤ fun p : ScoreWts d k × (d → ℝ) × (d → ℝ) =>
      (p.2.1 ᵥ* p.1.1.1) x := fun x => by
    refine ContDiff.sum fun i _ => ContDiff.mul (by fun_prop) ?_
    have h1 : ContDiff ℝ ⊤ fun p : ScoreWts d k × (d → ℝ) × (d → ℝ) => p.1.1.1 := by fun_prop
    exact contDiff_pi.1 (contDiff_pi.1 h1 i) x
  have hK : ∀ x, ContDiff ℝ ⊤ fun p : ScoreWts d k × (d → ℝ) × (d → ℝ) =>
      (p.2.2 ᵥ* p.1.1.2) x := fun x => by
    refine ContDiff.sum fun i _ => ContDiff.mul (by fun_prop) ?_
    have h1 : ContDiff ℝ ⊤ fun p : ScoreWts d k × (d → ℝ) × (d → ℝ) => p.1.1.2 := by fun_prop
    exact contDiff_pi.1 (contDiff_pi.1 h1 i) x
  -- their RMSNorm
  have hn : ∀ f : ScoreWts d k × (d → ℝ) × (d → ℝ) → k → ℝ, (∀ x, ContDiff ℝ ⊤ fun p => f p x) →
      ∀ x, ContDiff ℝ ⊤ fun p => Skips.rmsRow ε (f p) x := by
    intro f hf x
    have h0 : ∀ v : k → ℝ, 0 < (v ⬝ᵥ v) / (Fintype.card k : ℝ) + ε := fun v =>
      add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
        (Nat.cast_nonneg _)) hε
    have h1 : ContDiff ℝ ⊤ fun p => (f p ⬝ᵥ f p) / (Fintype.card k : ℝ) + ε :=
      ((ContDiff.sum fun i _ => (hf i).mul (hf i)).div_const _).add contDiff_const
    exact ((h1.sqrt fun p => (h0 _).ne').inv fun p => (Real.sqrt_pos.2 (h0 _)).ne').mul (hf x)
  refine ContDiff.sum fun y _ => ContDiff.mul ?_ ((hn _ hK y).mul (by fun_prop))
  exact ContDiff.sum fun x _ => ((hn _ hQ x).mul (by fun_prop)).mul contDiff_const

omit [DecidableEq d] [DecidableEq k] in
/-- The derivative in the weights is the derivative along a direction that keeps the rows. -/
private theorem fderiv_score_eq {ε : ℝ} (hε : 0 < ε) (R : Matrix k k ℝ) (w η : ScoreWts d k)
    (a b : d → ℝ) : fderiv ℝ (fun w => qkScore ε R w a b) w η
      = fderiv ℝ (fun p : ScoreWts d k × (d → ℝ) × (d → ℝ) => qkScore ε R p.1 p.2.1 p.2.2)
        (w, a, b) (η, 0, 0) := by
  have h1 := ((contDiff_score (d := d) hε R).differentiable (by simp) (w, a, b)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ScoreWts d k => (w, a, b))
      (ContinuousLinearMap.inl ℝ (ScoreWts d k) ((d → ℝ) × (d → ℝ))) w :=
    hasFDerivAt_prodMk_left w (a, b)
  have h3 := (h1.comp w h2).fderiv
  exact congrArg (fun f => f η) h3

/-- The partial derivative of an analytic function along a fixed vector is analytic. -/
private theorem contDiff_partial {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × F → ℝ} (hg : ContDiff ℝ ⊤ g) (w η : E) :
    ContDiff ℝ ⊤ fun q : F => fderiv ℝ (fun w => g (w, q)) w η := by
  have h0 : ∀ q, fderiv ℝ (fun w => g (w, q)) w η = fderiv ℝ g (w, q) (η, 0) := by
    intro q
    have h1 := (hg.differentiable (by simp) (w, q)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : E => (w, q)) (ContinuousLinearMap.inl ℝ E F) w :=
      hasFDerivAt_prodMk_left w q
    have h3 := (h1.comp w h2).fderiv
    exact congrArg (fun f => f η) h3
  simp only [h0]
  have h1 : ContDiff ℝ ⊤ (fderiv ℝ g) := hg.fderiv_right le_top
  exact (h1.comp (contDiff_prodMk_right w)).clm_apply contDiff_const

omit [DecidableEq d] [DecidableEq k] in
/-- The derivative of the score in the weights is analytic in the two rows. -/
private theorem contDiff_fderiv_score {ε : ℝ} (hε : 0 < ε) (R : Matrix k k ℝ)
    (w η : ScoreWts d k) : ContDiff ℝ ⊤
      fun q : (d → ℝ) × (d → ℝ) => fderiv ℝ (fun w => qkScore ε R w q.1 q.2) w η :=
  contDiff_partial (contDiff_score hε R) w η

omit [DecidableEq d] in
/-- An analytic function that is constant on a nonempty relatively open subset of a subspace is
constant on the subspace. -/
private theorem eq_of_eqOn_open {g : (d → ℝ) → ℝ} (hg : ContDiff ℝ ⊤ g)
    (B : Submodule ℝ (d → ℝ)) {O : Set B} (hO : IsOpen O) (hne : O.Nonempty) {c : ℝ}
    (h : ∀ b ∈ O, g b = c) : ∀ b ∈ B, g b = c := by
  intro b hb
  have h1 : AnalyticOnNhd ℝ (fun b : B => g b) Set.univ :=
    contDiff_omega_iff_analyticOnNhd.1 (hg.comp B.subtypeL.contDiff)
  obtain ⟨b₀, hb₀⟩ := hne
  have h2 := h1.eq_of_eventuallyEq (z₀ := b₀) (analyticOnNhd_const (v := c))
    (Filter.eventually_of_mem (hO.mem_nhds hb₀) h)
  exact congrFun h2 ⟨b, hb⟩

omit [DecidableEq d] in
/-- `scores_of_self` for any two analytic functions `G`, `G'` of two rows, if `G(a, 0) = 0`. -/
private theorem eq_zero_of_self {G G' : (d → ℝ) × (d → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G)
    (hG' : ContDiff ℝ ⊤ G') (hG0 : ∀ a, G (a, 0) = 0) (V B : Submodule ℝ (d → ℝ)) {r : ℝ}
    (hr : 0 < r) {O : Set B} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ a ∈ V, ‖a‖ < r → ∀ b ∈ O, G (a, b) = G' (a, a)) :
    (∀ a ∈ V, ∀ b ∈ B, G (a, b) = 0) ∧ ∀ a ∈ V, G' (a, a) = 0 := by
  -- for small `a` both numbers are zero: compare with the row `b = 0`
  have hsmall : ∀ a ∈ V, ‖a‖ < r → (∀ b ∈ B, G (a, b) = 0) ∧ G' (a, a) = 0 := by
    intro a ha har
    have h1 := eq_of_eqOn_open (hG.comp (contDiff_prodMk_right a)) B hO hne (h a ha har)
    have h2 : G' (a, a) = 0 := (h1 0 B.zero_mem).symm.trans (hG0 a)
    exact ⟨fun b hb => (h1 b hb).trans h2, h2⟩
  -- the ball in `V`
  have hball : IsOpen (Metric.ball (0 : V) r) := Metric.isOpen_ball
  have hball0 : (Metric.ball (0 : V) r).Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hnorm : ∀ a ∈ Metric.ball (0 : V) r, ‖(a : d → ℝ)‖ < r := fun a ha => by
    simpa using ha
  exact ⟨fun a ha b hb => eq_of_eqOn_open (hG.comp (contDiff_prodMk_left b)) V hball hball0
      (fun a ha => (hsmall a a.2 (hnorm a ha)).1 b hb) a ha,
    eq_of_eqOn_open (hG'.comp (contDiff_id.prodMk contDiff_id)) V hball hball0
      (fun a ha => (hsmall a a.2 (hnorm a ha)).2)⟩

/-- **The scores for another token and for the token itself:** for rows `a` in a ball of a subspace
`V` and `b` in a nonempty relatively open subset of a subspace `B`, let the score `σ_R(a, b)` move
as the score `σ_{R'}(a, a)` along the direction `η`. Then neither moves, for all `a ∈ V` and `b ∈
B`. -/
theorem scores_of_self {ε : ℝ} (hε : 0 < ε) (R R' : Matrix k k ℝ) (w η : ScoreWts d k)
    (V B : Submodule ℝ (d → ℝ)) {r : ℝ} (hr : 0 < r) {O : Set B} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ a ∈ V, ‖a‖ < r → ∀ b ∈ O, fderiv ℝ (fun w => qkScore ε R w a b) w η
      = fderiv ℝ (fun w => qkScore ε R' w a a) w η) :
    (∀ a ∈ V, ∀ b ∈ B, fderiv ℝ (fun w => qkScore ε R w a b) w η = 0)
      ∧ ∀ a ∈ V, fderiv ℝ (fun w => qkScore ε R' w a a) w η = 0 := by
  refine eq_zero_of_self (contDiff_fderiv_score hε R w η) (contDiff_fderiv_score hε R' w η)
    (fun a => ?_) V B hr hO hne h
  -- the score of a row for the row zero is zero for all weights
  have h1 : (fun w : ScoreWts d k => qkScore ε R w a (0 : d → ℝ)) = fun _ => 0 := by
    funext w
    simp [qkScore, Skips.rmsRow]
  show fderiv ℝ (fun w => qkScore ε R w a (0 : d → ℝ)) w η = 0
  rw [h1, fderiv_fun_const]
  rfl

/-- The derivative of a line. -/
private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x

/-- **Rows that move by a rescaling:** the derivative of the score of the rows `a` and `b` along the
direction `(η, a [λ], b [λ])` is the one for fixed rows along the direction
`(W_Q' + [λ] W_Q, W_K' + [λ] W_K, γ_Q', γ_K')`. -/
theorem fderiv_qkScore_rescaled {ε : ℝ} (hε : 0 < ε) (R : Matrix k k ℝ) (w η : ScoreWts d k)
    (a b l : d → ℝ) :
    fderiv ℝ (fun p : ScoreWts d k × (d → ℝ) × (d → ℝ) => qkScore ε R p.1 p.2.1 p.2.2) (w, a, b)
        (η, a * l, b * l)
      = fderiv ℝ (fun w => qkScore ε R w a b) w
        ((η.1.1 + diagonal l * w.1.1, η.1.2 + diagonal l * w.1.2), η.2) := by
  rw [fderiv_score_eq hε]
  have h0 := ((contDiff_score (d := d) hε R).differentiable (by simp) (w, a, b)).hasFDerivAt
  -- the line through `(w, a, b)`
  have h1 : HasDerivAt (fun s : ℝ => (w + s • η, a + s • (a * l), b + s • (b * l)))
      (η, a * l, b * l) 0 :=
    (hasDerivAt_line w η).prodMk ((hasDerivAt_line a _).prodMk (hasDerivAt_line b _))
  -- a curve in the weights: `[1 + s λ] (W + s W')`
  let c : Matrix d k ℝ → Matrix d k ℝ → ℝ → Matrix d k ℝ := fun W W' s =>
    diagonal (1 + s • l) * (W + s • W')
  have hc : ∀ W W', HasDerivAt (c W W') (W' + diagonal l * W) 0 := by
    intro W W'
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    have e1 : HasDerivAt (fun s : ℝ => 1 + s * l i) (l i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (l i)).const_add 1
    have e2 : HasDerivAt (fun s : ℝ => W i j + s * W' i j) (W' i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (W' i j)).const_add (W i j)
    have e3 := e1.fun_mul e2
    simp only [zero_mul, add_zero, one_mul] at e3
    rw [Matrix.add_apply, Matrix.diagonal_mul, add_comm]
    refine e3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [c, Matrix.diagonal_mul]
  have h2 : HasDerivAt (fun s : ℝ => (((c w.1.1 η.1.1 s, c w.1.2 η.1.2 s), w.2 + s • η.2), a, b))
      (((η.1.1 + diagonal l * w.1.1, η.1.2 + diagonal l * w.1.2), η.2), 0, 0) 0 := by
    exact (((hc _ _).prodMk (hc _ _)).prodMk (hasDerivAt_line w.2 η.2)).prodMk
      (hasDerivAt_const _ _)
  have hc0 : ∀ W W', c W W' 0 = W := fun W W' => by simp [c]
  -- the score is the same along both curves
  have h3 := h0.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h4 := h0.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp [hc0])
  refine h3.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  have e : ∀ (a : d → ℝ) (W W' : Matrix d k ℝ),
      (a + s • (a * l)) ᵥ* (W + s • W') = a ᵥ* c W W' s := by
    intro a W W'
    rw [← Matrix.vecMul_vecMul]
    congr 1
    funext i
    rw [Matrix.vecMul_diagonal]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul]
    ring
  simp only [Function.comp_apply, qkScore, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, e]

end Diffusion
