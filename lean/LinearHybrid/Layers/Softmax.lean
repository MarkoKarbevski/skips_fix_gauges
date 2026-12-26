import LinearHybrid.Layers.Core
import LinearHybrid.Layers.SoftmaxHead

/-!
# Softmax attention with an output gate, before the gate

Paper, Appendix A: "Softmax attention with an output gate, as in Qwen3-Next, normalizes queries and
keys, `q_t = γ^Q ⊙ N(v_t W_Q)` and `k_t = γ^K ⊙ N(v_t W_K)`, with gains of width `d_h` that all
heads share. Token `t` gives token `s ≤ t` the score `q_t 𝓡^{t-s} k_sᵀ / √d_h`, with a fixed
rotation `𝓡` of the first `d_R` channels, and `f_t = σ(v_t W_G) ⊙ ∑_s π_ts v_s W_V` with the softmax
`π_ts` of its scores. A group of heads shares its keys and values."

The core has the outputs `∑_s π_ts v_s W_V`. The output gate is added in
`LinearHybrid/Layers/Core.lean` (`gated`). The heads `H` form the groups `G`.

* `softmaxCore_analytic`: it is analytic.
* `softmaxCore_symmetric`: "Softmax attention with an output gate can rescale every column of `W_V`
  against the rows of `W_O` that belong to it, and `(γ^K, γ^Q) ↦ (γ^K M, γ^Q M⁻¹)` with a diagonal
  `M` as in (iv). With `G` groups of heads, the dimension is `G d_h + d_h - d_R/2`."
* `softmaxCore_rigid`: nothing else, the part "Softmax attention with an output gate" of the proof
  of Lemma 7.

The scores of one head are studied in `SoftmaxHead.lean`.
-/

namespace LinearHybrid

open Matrix HyperLatent SoftmaxHead
open scoped Matrix.Norms.Elementwise

/-- **The columns of gated softmax attention that act on the input:** those of `W_Q` for every head,
and those of `W_K` and `W_V` for every group of heads. -/
inductive SoftmaxCol (G H K V : Type)
  | q (h : H) (l : K)
  | k (g : G) (l : K)
  | v (g : G) (j : V)
  deriving DecidableEq, Fintype

variable {n : ℕ} {G H R U V : Type} [Fintype G] [Fintype H] [Fintype R] [Fintype U] [Fintype V]
  [DecidableEq G] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V]

/-- **The causal softmax:** token `t` gives the weight `exp(e_s) / ∑_{r ≤ t} exp(e_r)` to a token
`s ≤ t` with the score `e_s`, and the weight `0` to later tokens. -/
noncomputable def causalSoftmax (e : Fin n → ℝ) (t s : Fin n) : ℝ :=
  if s ≤ t then Real.exp (e s) / ∑ r with r ≤ t, Real.exp (e r) else 0

/-- **Softmax attention before its output gate** (see the header). `ϑ` are the angles of the
rotation `𝓡`, which turns the pairs `R` of channels and keeps the channels `U`. The other parameters
are the gains `(γ^Q, γ^K)`. `εq` and `εk` are the constants of the normalizations of the queries of
every head and of the keys of every group. -/
noncomputable def softmaxCore (n : ℕ) (R U V : Type) [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq R] [DecidableEq U] [DecidableEq V] (grp : H → G) (ϑ : R → ℝ) (εq : H → ℝ)
    (εk : G → ℝ) : Core (Fin n) (H × V) where
  C := SoftmaxCol G H (RotChan R U) V
  E := (RotChan R U → ℝ) × (RotChan R U → ℝ)
  p Z e := Matrix.of fun t hj =>
    let q : RotChan R U → ℝ := fun l => e.1 l * Skips.rmsRow (εq hj.1) (fun l => Z t (.q hj.1 l)) l
    let k : Fin n → RotChan R U → ℝ := fun s l =>
      e.2 l * Skips.rmsRow (εk (grp hj.1)) (fun l => Z s (.k (grp hj.1) l)) l
    let score : Fin n → ℝ := fun s =>
      ((q ᵥ* rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m) ⬝ᵥ k s) /
        Real.sqrt (Fintype.card (RotChan R U))
    ∑ s, causalSoftmax score t s * Z s (.v (grp hj.1) hj.2)

variable {grp : H → G} {ϑ : R → ℝ} {εq : H → ℝ} {εk : G → ℝ}

/-! ### The softmax -/

/-- The sum of the exponentials of the scores is positive. -/
private theorem sum_exp_pos (e : Fin n → ℝ) (t : Fin n) : 0 < ∑ r with r ≤ t, Real.exp (e r) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩

/-- The weights of the softmax are positive for the tokens `s ≤ t`. -/
private theorem causalSoftmax_pos (e : Fin n → ℝ) {t s : Fin n} (h : s ≤ t) :
    0 < causalSoftmax e t s := by
  rw [causalSoftmax, ite_eq_left h]
  exact div_pos (Real.exp_pos _) (sum_exp_pos e t)

/-- The weights of the softmax add up to `1`. -/
private theorem sum_causalSoftmax (e : Fin n → ℝ) (t : Fin n) : ∑ s, causalSoftmax e t s = 1 := by
  simp only [causalSoftmax]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (sum_exp_pos e t).ne'

/-- The weights of the softmax are analytic in the scores. -/
private theorem analyticAt_causalSoftmax {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x₀ : P} {e : P → Fin n → ℝ} (he : ∀ r, AnalyticAt ℝ (fun x => e x r) x₀) (t s : Fin n) :
    AnalyticAt ℝ (fun x => causalSoftmax (e x) t s) x₀ := by
  simp only [causalSoftmax]
  split_ifs
  · exact (he s).rexp.fun_div (Finset.analyticAt_fun_sum _ fun r _ => (he r).rexp)
      (sum_exp_pos _ t).ne'
  · exact analyticAt_const

/-- **The motion of the weights of the softmax** if the scores move. -/
private theorem hasDerivAt_causalSoftmax {e : ℝ → Fin n → ℝ} {e' : Fin n → ℝ}
    (he : ∀ r, HasDerivAt (fun x => e x r) (e' r) 0) {t s : Fin n} (h : s ≤ t) :
    HasDerivAt (fun x => causalSoftmax (e x) t s) (causalSoftmax (e 0) t s * (e' s
      - (∑ r with r ≤ t, Real.exp (e 0 r) * e' r) / ∑ r with r ≤ t, Real.exp (e 0 r))) 0 := by
  simp only [causalSoftmax, ite_eq_left h]
  have h1 := sum_exp_pos (e 0) t
  refine ((he s).exp.fun_div (HasDerivAt.fun_sum fun r _ => (he r).exp) h1.ne').congr_deriv ?_
  field_simp

/-- If the scores do not move, the weights of the softmax do not move. -/
private theorem hasDerivAt_causalSoftmax_zero {e : ℝ → Fin n → ℝ}
    (he : ∀ r, HasDerivAt (fun x => e x r) 0 0) (t s : Fin n) :
    HasDerivAt (fun x => causalSoftmax (e x) t s) 0 0 := by
  by_cases h : s ≤ t
  · refine (hasDerivAt_causalSoftmax he h).congr_deriv ?_
    simp only [mul_zero, Finset.sum_const_zero, zero_div, sub_zero]
  · simp only [causalSoftmax, ite_eq_right h]
    exact hasDerivAt_const _ _

/-- **If the weight of the token `s` does not move,** its score moves by the mean of the motions of
the other scores, with the exponentials of these scores as weights. -/
private theorem mul_sum_exp_eq {e : ℝ → Fin n → ℝ} {e' : Fin n → ℝ}
    (he : ∀ r, HasDerivAt (fun x => e x r) (e' r) 0) {t s : Fin n} (h : s ≤ t)
    (h0 : HasDerivAt (fun x => causalSoftmax (e x) t s) 0 0) :
    (∑ r with r ≤ t ∧ r ≠ s, Real.exp (e 0 r)) * e' s
      = ∑ r with r ≤ t ∧ r ≠ s, Real.exp (e 0 r) * e' r := by
  have h1 := (hasDerivAt_causalSoftmax he h).unique h0
  have h2 := (mul_eq_zero.1 h1).resolve_left (causalSoftmax_pos _ h).ne'
  have h3 : (∑ r with r ≤ t, Real.exp (e 0 r)) * e' s
      = ∑ r with r ≤ t, Real.exp (e 0 r) * e' r := by
    rw [sub_eq_zero.1 h2]
    exact mul_div_cancel₀ _ (sum_exp_pos _ t).ne'
  -- take away the term of `s` on both sides
  have h4 : ∀ f : Fin n → ℝ, ∑ r with r ≤ t, f r = f s + ∑ r with r ≤ t ∧ r ≠ s, f r := fun f => by
    rw [← Finset.add_sum_erase _ f (Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩)]
    congr 2
    ext r
    simp [and_comm]
  rw [h4, h4, add_mul] at h3
  exact add_left_cancel h3

/-! ### The core in terms of its scores -/

set_option linter.unusedSectionVars false in
/-- The outputs are analytic in the products `v W` and in the gains. -/
theorem softmaxCore_analytic (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g) :
    (softmaxCore n R U V grp ϑ εq εk).Analytic := by
  refine fun x _ => analyticAt_matrix fun t hj => ?_
  -- the entries of `Z` and the gains
  have hZ : ∀ s a, AnalyticAt ℝ (fun x : Matrix (Fin n) (SoftmaxCol G H (RotChan R U) V) ℝ
      × ((RotChan R U → ℝ) × (RotChan R U → ℝ)) => x.1 s a) x := fun s a =>
    analyticAt_entry analyticAt_fst s a
  have h1 : AnalyticAt ℝ (fun x : Matrix (Fin n) (SoftmaxCol G H (RotChan R U) V) ℝ
      × ((RotChan R U → ℝ) × (RotChan R U → ℝ)) => x.2) x := analyticAt_snd
  have hγQ : ∀ l, AnalyticAt ℝ (fun x : Matrix (Fin n) (SoftmaxCol G H (RotChan R U) V) ℝ
      × ((RotChan R U → ℝ) × (RotChan R U → ℝ)) => x.2.1 l) x :=
    analyticAt_pi_iff.1 (analyticAt_fst.comp h1)
  have hγK : ∀ l, AnalyticAt ℝ (fun x : Matrix (Fin n) (SoftmaxCol G H (RotChan R U) V) ℝ
      × ((RotChan R U → ℝ) × (RotChan R U → ℝ)) => x.2.2 l) x :=
    analyticAt_pi_iff.1 (analyticAt_snd.comp h1)
  show AnalyticAt ℝ (fun x : Matrix (Fin n) (SoftmaxCol G H (RotChan R U) V) ℝ
      × ((RotChan R U → ℝ) × (RotChan R U → ℝ)) => ∑ s, causalSoftmax (fun s =>
        (((fun l => x.2.1 l * Skips.rmsRow (εq hj.1) (fun l => x.1 t (.q hj.1 l)) l)
          ᵥ* rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m)
          ⬝ᵥ fun l => x.2.2 l * Skips.rmsRow (εk (grp hj.1)) (fun l => x.1 s (.k (grp hj.1) l)) l)
        / Real.sqrt (Fintype.card (RotChan R U))) t s * x.1 s (.v (grp hj.1) hj.2)) x
  refine Finset.analyticAt_fun_sum _ fun s _ => AnalyticAt.fun_mul ?_ (hZ s _)
  refine analyticAt_causalSoftmax (fun r => AnalyticAt.div_const ?_) t s
  refine Finset.analyticAt_fun_sum _ fun l _ => AnalyticAt.fun_mul ?_
    ((hγK l).fun_mul (analyticAt_rmsRow (hk _) (fun l => hZ r _) l))
  exact Finset.analyticAt_fun_sum _ fun l' _ =>
    ((hγQ l').fun_mul (analyticAt_rmsRow (hq _) (fun l => hZ t _) l')).fun_mul analyticAt_const

variable {d : Type} [Fintype d]

/-- The matrix `W_Q` of a head. -/
private def colsQ {K : Type} (W : Matrix d (SoftmaxCol G H K V) ℝ) (h : H) : Matrix d K ℝ :=
  Matrix.of fun i l => W i (.q h l)

/-- The matrix `W_K` of a group. -/
private def colsK {K : Type} (W : Matrix d (SoftmaxCol G H K V) ℝ) (g : G) : Matrix d K ℝ :=
  Matrix.of fun i l => W i (.k g l)

/-- **The scores** of the head `h` at the weights `θ` for the input `v`. -/
private noncomputable def scoreOf (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d) (h : H)
    (v : Matrix (Fin n) d ℝ) (t s : Fin n) : ℝ :=
  ((gainRow (εq h) θ.2.1 (colsQ θ.1 h) (v t) ᵥ* rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m)
    ⬝ᵥ gainRow (εk (grp h)) θ.2.2 (colsK θ.1 (grp h)) (v s))
      / Real.sqrt (Fintype.card (RotChan R U))

/-- **The motion of the scores** along the direction `η`, times `√d_h`, for the rows `x` and `x'`
and the difference `i` of their positions. -/
private noncomputable def dotOf (θ η : (softmaxCore n R U V grp ϑ εq εk).Wt d) (h : H) (i : ℝ)
    (x x' : d → ℝ) : ℝ :=
  scoreDot (rot fun m => i * ϑ m)
    (gainRow (εq h) θ.2.1 (colsQ θ.1 h) x)
    (gainDot (εq h) θ.2.1 η.2.1 (colsQ θ.1 h) (colsQ η.1 h) x)
    (gainRow (εk (grp h)) θ.2.2 (colsK θ.1 (grp h)) x')
    (gainDot (εk (grp h)) θ.2.2 η.2.2 (colsK θ.1 (grp h)) (colsK η.1 (grp h)) x')

/-- The column of a channel of the values of a group. -/
private def colV {K : Type} (W : Matrix d (SoftmaxCol G H K V) ℝ) (g : G) (j : V) : d → ℝ :=
  fun i => W i (.v g j)

omit [DecidableEq G] [DecidableEq H] in
/-- The outputs at the weights `θ`. -/
private theorem softmaxCore_val (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d)
    (v : Matrix (Fin n) d ℝ) (t : Fin n) (hj : H × V) :
    (softmaxCore n R U V grp ϑ εq εk).val θ v t hj
      = ∑ s, causalSoftmax (scoreOf θ hj.1 v t) t s * (v s ⬝ᵥ colV θ.1 (grp hj.1) hj.2) := rfl

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of the scores along a direction of the weights. -/
private theorem hasDerivAt_scoreOf (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g)
    (θ η : (softmaxCore n R U V grp ϑ εq εk).Wt d) (h : H) (v : Matrix (Fin n) d ℝ) (t s : Fin n) :
    HasDerivAt (fun r : ℝ => scoreOf (θ + r • η) h v t s)
      (dotOf θ η h ((t : ℝ) - (s : ℝ)) (v t) (v s) / Real.sqrt (Fintype.card (RotChan R U))) 0 := by
  have h1 := hasDerivAt_score (rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m)
    (hasDerivAt_gainRow (hq h) θ.2.1 η.2.1 (colsQ θ.1 h) (colsQ η.1 h) (v t))
    (hasDerivAt_gainRow (hk (grp h)) θ.2.2 η.2.2 (colsK θ.1 (grp h)) (colsK η.1 (grp h)) (v s))
  simp only [zero_smul, add_zero] at h1
  exact h1.div_const _

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of the products with a column of the values. -/
private theorem hasDerivAt_colV (θ η : (softmaxCore n R U V grp ϑ εq εk).Wt d) (g : G) (j : V)
    (x : d → ℝ) : HasDerivAt (fun r : ℝ => x ⬝ᵥ colV (θ + r • η).1 g j) (x ⬝ᵥ colV η.1 g j) 0 := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
  exact (((hasDerivAt_id (0 : ℝ)).mul_const (η.1 i (.v g j))).const_add _).congr_deriv (one_mul _)

/-! ### The symmetries -/

/-- One number for every rotated pair and every other channel, as numbers of the channels. -/
private def spread (μ : R ⊕ U → ℝ) : RotChan R U → ℝ := fun l => μ (l.map Prod.fst id)

/-- The direction that moves every column `w` of `W_V` by `c w`, the gains `γ^K` by `γ^K μ` and the
gains `γ^Q` by `-γ^Q μ`, with the numbers `ϑ = c`. -/
private noncomputable def symDir (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d) :
    (G × V → ℝ) × (R ⊕ U → ℝ) →ₗ[ℝ]
      (softmaxCore n R U V grp ϑ εq εk).Wt d × (H × V → ℝ) where
  toFun x := ((Matrix.of fun i a => match a with
      | .q _ _ => 0
      | .k _ _ => 0
      | .v g j => x.1 (g, j) * θ.1 i (.v g j),
    (fun l => θ.2.1 l * -spread x.2 l, fun l => θ.2.2 l * spread x.2 l)),
    fun hj => x.1 (grp hj.1, hj.2))
  map_add' x y := by
    refine Prod.ext (Prod.ext (Matrix.ext fun i a => ?_) (Prod.ext (funext fun l => ?_)
      (funext fun l => ?_))) rfl
    · rcases a with ⟨h, l⟩ | ⟨g, l⟩ | ⟨g, j⟩
      · exact (add_zero 0).symm
      · exact (add_zero 0).symm
      · exact add_mul _ _ _
    · show θ.2.1 l * -(spread x.2 l + spread y.2 l)
        = θ.2.1 l * -spread x.2 l + θ.2.1 l * -spread y.2 l
      ring
    · exact mul_add _ _ _
  map_smul' r x := by
    refine Prod.ext (Prod.ext (Matrix.ext fun i a => ?_) (Prod.ext (funext fun l => ?_)
      (funext fun l => ?_))) rfl
    · rcases a with ⟨h, l⟩ | ⟨g, l⟩ | ⟨g, j⟩
      · exact (mul_zero r).symm
      · exact (mul_zero r).symm
      · exact mul_assoc _ _ _
    · show θ.2.1 l * -(r * spread x.2 l) = r * (θ.2.1 l * -spread x.2 l)
      ring
    · exact mul_left_comm _ _ _

/-- Along `symDir` every output moves by a constant times itself. -/
private theorem symDir_mem (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g)
    (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d) (x : (G × V → ℝ) × (R ⊕ U → ℝ)) :
    symDir θ x ∈ (softmaxCore n R U V grp ϑ εq εk).constPairs θ := by
  intro v t hj
  have h00 : θ + (0 : ℝ) • (symDir θ x).1 = θ := by rw [zero_smul, add_zero]
  refine ((softmaxCore_analytic hq hk).hasDerivAt_line θ (symDir θ x).1 v t hj).unique ?_
  simp only [softmaxCore_val]
  -- the scores do not move
  have h1 : ∀ s, HasDerivAt (fun r : ℝ => scoreOf (θ + r • (symDir θ x).1) hj.1 v t s) 0 0 := by
    intro s
    refine (hasDerivAt_scoreOf hq hk θ (symDir θ x).1 hj.1 v t s).congr_deriv ?_
    rw [dotOf, scoreDot_eq_zero (μ := spread x.2), zero_div]
    · exact gainDot_gain (εq hj.1) θ.2.1 (fun l => -spread x.2 l) (colsQ θ.1 hj.1) (v t)
    · exact gainDot_gain (εk (grp hj.1)) θ.2.2 (spread x.2) (colsK θ.1 (grp hj.1)) (v s)
    · exact fun l l' h => rot_apply_eq_zero (fun _ => rfl) _ h
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun s _ => ?_
  refine ((hasDerivAt_causalSoftmax_zero h1 t s).fun_mul
    (hasDerivAt_colV θ (symDir θ x).1 (grp hj.1) hj.2 (v s))).congr_deriv ?_
  rw [h00, zero_mul, zero_add, mul_left_comm]
  refine congrArg _ ?_
  show ∑ i, v s i * (x.1 (grp hj.1, hj.2) * θ.1 i (.v (grp hj.1) hj.2)) = x.1 (grp hj.1, hj.2)
    * ∑ i, v s i * θ.1 i (.v (grp hj.1) hj.2)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- A linear function of the weights that is not zero everywhere does not vanish at generic
weights. -/
private theorem generically_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) (h : ∃ x, l x ≠ 0) : Generically fun x => l x ≠ 0 :=
  ⟨l, l.toContinuousLinearMap.analyticOnNhd _, h, fun _ h => h⟩

/-- **The symmetries of gated softmax attention:** the rescalings of the columns of `W_V`, and one
number for every rotated pair and every other channel, which rescales the gains `γ^K` against
`γ^Q`. -/
theorem softmaxCore_symmetric [Nonempty d] [Nonempty H] (hgrp : Function.Surjective grp)
    (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g) : (softmaxCore n R U V grp ϑ εq εk).Symmetric d
      (Fintype.card G * Fintype.card V + (Fintype.card R + Fintype.card U)) := by
  refine ⟨softmaxCore_analytic hq hk, ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty d›
  -- at generic weights no column of the values and no gain is zero
  have h1 : Generically fun θ : (softmaxCore n R U V grp ϑ εq εk).Wt d =>
      ∀ gj : G × V, θ.1 i₀ (.v gj.1 gj.2) ≠ 0 := Generically.all fun gj =>
    generically_ne (E := (softmaxCore n R U V grp ϑ εq εk).Wt d)
      { toFun := fun θ => θ.1 i₀ (.v gj.1 gj.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨((Matrix.of fun _ _ => 1 :
        Matrix d (SoftmaxCol G H (RotChan R U) V) ℝ), 0), one_ne_zero⟩
  have h2 : Generically fun θ : (softmaxCore n R U V grp ϑ εq εk).Wt d =>
      ∀ l, θ.2.2 l ≠ 0 := Generically.all fun l =>
    generically_ne (E := (softmaxCore n R U V grp ϑ εq εk).Wt d)
      { toFun := fun θ => θ.2.2 l
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨(0, (0, fun _ => 1)), one_ne_zero⟩
  refine (h1.and h2).mono fun θ hθ => ?_
  -- an injective linear map into the pairs
  let l : (G × V → ℝ) × (R ⊕ U → ℝ) →ₗ[ℝ] (softmaxCore n R U V grp ϑ εq εk).constPairs θ :=
    (symDir θ).codRestrict _ (symDir_mem hq hk θ)
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => ?_
    have h3 : symDir θ x = 0 := congrArg Subtype.val hx
    refine Prod.ext (funext fun gj => ?_) (funext fun a => ?_)
    · obtain ⟨h, hh⟩ := hgrp gj.1
      have h4 : x.1 (grp h, gj.2) = 0 := congrFun (congrArg Prod.snd h3) (h, gj.2)
      rwa [hh] at h4
    · have h4 : ∀ l, θ.2.2 l * spread x.2 l = 0 := congrFun (congrArg (fun y => y.1.2.2) h3)
      have h5 := fun l => (mul_eq_zero.1 (h4 l)).resolve_left (hθ.2 l)
      rcases a with m | u
      · exact h5 (.inl (m, 0))
      · exact h5 (.inr u)
  have h5 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_sum] at h5

/-! ### Step 1: all tokens have the same row -/

omit [DecidableEq G] [DecidableEq H] in
/-- If all tokens have the row `x`, the outputs are the products of `x` with the columns of the
values. -/
private theorem val_const (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d) (x : d → ℝ) (t : Fin n)
    (hj : H × V) : (softmaxCore n R U V grp ϑ εq εk).val θ (Matrix.of fun _ => x) t hj
      = x ⬝ᵥ colV θ.1 (grp hj.1) hj.2 := by
  rw [softmaxCore_val]
  show ∑ s, causalSoftmax _ t s * (x ⬝ᵥ _) = _
  rw [← Finset.sum_mul, sum_causalSoftmax, one_mul]

/-- **Step 1:** if `ȯ_tj = ϑ_tj o_tj` for all inputs, the columns of the values move by `ϑ_tj` times
themselves. -/
private theorem colV_eq (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g)
    {θ η : (softmaxCore n R U V grp ϑ εq εk).Wt d}
    {φ : Fin n → H × V → ℝ} (hE : (η, φ) ∈ (softmaxCore n R U V grp ϑ εq εk).pairs θ) (t : Fin n)
    (hj : H × V) (x : d → ℝ) :
    x ⬝ᵥ colV η.1 (grp hj.1) hj.2 = φ t hj * (x ⬝ᵥ colV θ.1 (grp hj.1) hj.2) := by
  have h1 := (softmaxCore_analytic hq hk).hasDerivAt_line θ η (Matrix.of fun _ => x) t hj
  rw [hE (Matrix.of fun _ => x) t hj] at h1
  simp only [val_const] at h1
  exact (hasDerivAt_colV θ η (grp hj.1) hj.2 x).unique h1

/-! ### Step 2: one token has another row -/

/-- The input with the row `x'` at the token `s` and the row `x` at all other tokens. -/
private def otherRow (s : Fin n) (x x' : d → ℝ) : Matrix (Fin n) d ℝ :=
  Matrix.of fun r => if r = s then x' else x

omit [Fintype d] in
/-- The row at the token `s`. -/
private theorem otherRow_self (s : Fin n) (x x' : d → ℝ) : otherRow s x x' s = x' := ite_eq_left rfl

omit [Fintype d] in
/-- The other rows. -/
private theorem otherRow_ne {s r : Fin n} (h : r ≠ s) (x x' : d → ℝ) : otherRow s x x' r = x :=
  ite_eq_right h

omit [DecidableEq G] [DecidableEq H] in
/-- The outputs for such an input. -/
private theorem val_otherRow (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d) (s : Fin n) (x x' : d → ℝ)
    (t : Fin n) (hj : H × V) : (softmaxCore n R U V grp ϑ εq εk).val θ (otherRow s x x') t hj
      = x ⬝ᵥ colV θ.1 (grp hj.1) hj.2 + causalSoftmax (scoreOf θ hj.1 (otherRow s x x') t) t s
        * ((x' - x) ⬝ᵥ colV θ.1 (grp hj.1) hj.2) := by
  rw [softmaxCore_val]
  have h1 : ∀ r, causalSoftmax (scoreOf θ hj.1 (otherRow s x x') t) t r
      * (otherRow s x x' r ⬝ᵥ colV θ.1 (grp hj.1) hj.2)
      = causalSoftmax (scoreOf θ hj.1 (otherRow s x x') t) t r * (x ⬝ᵥ colV θ.1 (grp hj.1) hj.2)
        + if r = s then causalSoftmax (scoreOf θ hj.1 (otherRow s x x') t) t s
          * ((x' - x) ⬝ᵥ colV θ.1 (grp hj.1) hj.2) else 0 := by
    intro r
    split_ifs with h
    · subst h
      rw [otherRow_self, sub_dotProduct]
      ring
    · rw [otherRow_ne h, add_zero]
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_causalSoftmax, one_mul, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ s)]

/-- The weight of the token `s` does not move, if the values of `x` and `x'` are different. -/
private theorem weight_still (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g)
    {θ η : (softmaxCore n R U V grp ϑ εq εk).Wt d} {φ : Fin n → H × V → ℝ}
    (hE : (η, φ) ∈ (softmaxCore n R U V grp ϑ εq εk).pairs θ) {s t : Fin n} (hst : s ≤ t)
    (hj : H × V) {x x' : d → ℝ} (hx : (x' - x) ⬝ᵥ colV θ.1 (grp hj.1) hj.2 ≠ 0) : HasDerivAt
      (fun r : ℝ => causalSoftmax (scoreOf (θ + r • η) hj.1 (otherRow s x x') t) t s) 0 0 := by
  have h00 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  have h1 := (softmaxCore_analytic hq hk).hasDerivAt_line θ η (otherRow s x x') t hj
  rw [hE (otherRow s x x') t hj] at h1
  simp only [val_otherRow] at h1
  have h2 := hasDerivAt_causalSoftmax
    (hasDerivAt_scoreOf hq hk θ η hj.1 (otherRow s x x') t) hst
  have h3 := ((hasDerivAt_colV θ η (grp hj.1) hj.2 x).fun_add
    (h2.fun_mul (hasDerivAt_colV θ η (grp hj.1) hj.2 (x' - x)))).unique h1
  rw [h00, colV_eq hq hk hE t hj, colV_eq hq hk hE t hj] at h3
  rw [h00] at h2
  refine h2.congr_deriv ((mul_eq_zero.1 ?_).resolve_right hx)
  linear_combination h3

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of the scores is odd in the row of the key. -/
private theorem dotOf_neg_right (θ η : (softmaxCore n R U V grp ϑ εq εk).Wt d) (h : H) (i : ℝ)
    (x x' : d → ℝ) : dotOf θ η h i x (-x') = -dotOf θ η h i x x' := by
  simp only [dotOf, scoreDot, gainRow_neg, gainDot_neg, dotProduct_neg, neg_add]

/-- **Step 2:** no score moves, except perhaps where the values of `x` and `x'` are both zero. -/
private theorem scores_still (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g)
    {θ η : (softmaxCore n R U V grp ϑ εq εk).Wt d} {φ : Fin n → H × V → ℝ}
    (hE : (η, φ) ∈ (softmaxCore n R U V grp ϑ εq εk).pairs θ) {s t : Fin n} (hst : s < t)
    (hj : H × V) (hw : ∃ y, y ⬝ᵥ colV θ.1 (grp hj.1) hj.2 = 1) {x x' : d → ℝ}
    (hx : ¬ (x ⬝ᵥ colV θ.1 (grp hj.1) hj.2 = 0 ∧ x' ⬝ᵥ colV θ.1 (grp hj.1) hj.2 = 0)) :
    dotOf θ η hj.1 ((t : ℝ) - (s : ℝ)) x x' = 0 := by
  have h00 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  set w := colV θ.1 (grp hj.1) hj.2 with hw'
  set D := dotOf θ η hj.1 ((t : ℝ) - (s : ℝ)) x with hD
  rcases isEmpty_or_nonempty (RotChan R U) with hc | hc
  · simp only [hD, dotOf, scoreDot, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have hc' : Real.sqrt (Fintype.card (RotChan R U)) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  -- the motion of the score of `x'` does not depend on `x'`
  obtain ⟨C, C', hC, key⟩ : ∃ C C' : ℝ, 0 < C ∧ ∀ y, (y - x) ⬝ᵥ w ≠ 0 → C * D y = C' := by
    refine ⟨∑ r with r ≤ t ∧ r ≠ s, Real.exp (scoreOf θ hj.1 (Matrix.of fun _ => x) t r),
      ∑ r with r ≤ t ∧ r ≠ s, Real.exp (scoreOf θ hj.1 (Matrix.of fun _ => x) t r)
        * dotOf θ η hj.1 ((t : ℝ) - (r : ℝ)) x x,
      Finset.sum_pos (fun _ _ => Real.exp_pos _)
        ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hst.ne'⟩⟩, fun y hy => ?_⟩
    have h1 := mul_sum_exp_eq (hasDerivAt_scoreOf hq hk θ η hj.1 (otherRow s x y) t) hst.le
      (weight_still hq hk hE hst.le hj hy)
    simp only [← mul_div_assoc] at h1
    rw [← Finset.sum_div, div_left_inj₀ hc', h00, otherRow_self, otherRow_ne hst.ne'] at h1
    have h2 : ∀ r, r ≠ s → scoreOf θ hj.1 (otherRow s x y) t r
        = scoreOf θ hj.1 (Matrix.of fun _ => x) t r := fun r hr => by
      rw [scoreOf, scoreOf, otherRow_ne hr, otherRow_ne hst.ne']
      rfl
    refine (congrArg (· * D y) (Finset.sum_congr rfl fun r hr => ?_)).trans
      (h1.trans (Finset.sum_congr rfl fun r hr => ?_))
    · rw [h2 r (Finset.mem_filter.1 hr).2.2]
    · rw [h2 r (Finset.mem_filter.1 hr).2.2, otherRow_ne (Finset.mem_filter.1 hr).2.2]
  have hodd : ∀ y, D (-y) = -D y := dotOf_neg_right θ η hj.1 _ x
  -- a row `y` for which `y` and `-y` have other values than `x`
  have hC' : C' = 0 := by
    obtain ⟨y, hy⟩ := hw
    have h1 := key ((|x ⬝ᵥ w| + 1) • y) (by
      rw [sub_dotProduct, smul_dotProduct, hy, smul_eq_mul, mul_one]
      have h : 0 < |x ⬝ᵥ w| + 1 - x ⬝ᵥ w := by linarith [le_abs_self (x ⬝ᵥ w)]
      exact h.ne')
    have h2 := key (-((|x ⬝ᵥ w| + 1) • y)) (by
      rw [sub_dotProduct, neg_dotProduct, smul_dotProduct, hy, smul_eq_mul, mul_one]
      have h : -(|x ⬝ᵥ w| + 1) - x ⬝ᵥ w < 0 := by linarith [neg_abs_le (x ⬝ᵥ w)]
      exact h.ne)
    rw [hodd] at h2
    linarith
  have h1 : ∀ y, (y - x) ⬝ᵥ w ≠ 0 → D y = 0 := fun y hy =>
    (mul_eq_zero.1 ((key y hy).trans hC')).resolve_left hC.ne'
  by_cases hy : (x' - x) ⬝ᵥ w = 0
  · -- then `-x'` has another value than `x`
    refine neg_eq_zero.1 ((hodd x').symm.trans (h1 _ fun h2 => hx ?_))
    rw [sub_dotProduct] at hy h2
    rw [neg_dotProduct] at h2
    constructor <;> linarith
  · exact h1 _ hy

/-! ### Special weights -/

/-- **The special weights:** the columns of all queries and keys are the same unit rows, the columns
of the values are `(1, …, 1)`, the gains `γ^Q` are `1`, and the gains `γ^K` are different positive
numbers. -/
private noncomputable def special [DecidableEq d] (n : ℕ) (grp : H → G) (ϑ : R → ℝ) (εq : H → ℝ)
    (εk : G → ℝ) (ι : RotChan R U → d) : (softmaxCore n R U V grp ϑ εq εk).Wt d :=
  (Matrix.of fun i a => match a with
    | .q _ l => unitCols ι i l
    | .k _ l => unitCols ι i l
    | .v _ _ => 1,
  (fun _ => 1, fun l => (Fintype.equivFin (RotChan R U) l : ℝ) + 1))

/-- **Gated softmax attention has no other symmetries:** with at least two tokens, or three if some
channels are rotated, by distinct angles in `(0, π)`. -/
theorem softmaxCore_rigid [Nonempty H] [Nonempty V] (hgrp : Function.Surjective grp) (hn : 2 ≤ n)
    (hnR : Nonempty R → 3 ≤ n) (hϑ : HyperLatent.Angles ϑ)
    (hd : 2 * Fintype.card R + Fintype.card U ≤ Fintype.card d) (hd1 : 1 ≤ Fintype.card d)
    (hq : ∀ h, 0 < εq h) (hk : ∀ g, 0 < εk g) : (softmaxCore n R U V grp ϑ εq εk).Rigid d
      (Fintype.card G * Fintype.card V + (Fintype.card R + Fintype.card U)) := by
  classical
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 hd1
  obtain ⟨ι⟩ : Nonempty (RotChan R U ↪ d) := Function.Embedding.nonempty_of_card_le (by
    rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm])
  have hv : ∀ (hj : H × V) (x : d → ℝ),
      x ⬝ᵥ colV (special (V := V) n grp ϑ εq εk ι).1 (grp hj.1) hj.2 = ∑ i, x i := fun hj x =>
    Finset.sum_congr rfl fun i _ => mul_one _
  have hone : ∀ i : d, ∑ i', (Pi.single i 1 : d → ℝ) i' = 1 := fun i => by simp
  refine ⟨special n grp ϑ εq εk ι, ?_, fun t hj => ⟨Matrix.of fun _ => Pi.single i₀ 1, by
    rw [val_const, hv, hone]
    exact one_ne_zero⟩⟩
  -- a pair is determined by one entry of the motion of every column of the values, and by the
  -- motions of the gains at one channel of every pair and at the other channels
  let l : (softmaxCore n R U V grp ϑ εq εk).pairs (special (d := d) n grp ϑ εq εk ι) →ₗ[ℝ]
      (G × V → ℝ) × (R ⊕ U → ℝ) :=
    { toFun := fun x => (fun gj => x.1.1.1 i₀ (.v gj.1 gj.2),
        Sum.elim (fun m => x.1.1.2.2 (.inl (m, 0))) fun u => x.1.1.2.2 (.inr u))
      map_add' := fun x y => Prod.ext rfl (funext fun a => by rcases a with m | u <;> rfl)
      map_smul' := fun r x => Prod.ext rfl (funext fun a => by rcases a with m | u <;> rfl) }
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => Subtype.ext ?_
    obtain ⟨⟨η, φ⟩, hE⟩ := x
    have hx1 : ∀ gj : G × V, η.1 i₀ (.v gj.1 gj.2) = 0 := congrFun (congrArg Prod.fst hx)
    have hx2 : ∀ a : R ⊕ U,
        Sum.elim (fun m => η.2.2 (.inl (m, 0))) (fun u => η.2.2 (.inr u)) a = 0 :=
      congrFun (congrArg Prod.snd hx)
    -- the columns of the values
    have h1 : ∀ t hj, φ t hj = 0 := fun t hj => by
      have h2 := colV_eq hq hk hE t hj (Pi.single i₀ 1)
      rw [hv, hone, mul_one, single_dotProduct, one_mul] at h2
      exact h2.symm.trans (hx1 (grp hj.1, hj.2))
    have t₀ : Fin n := ⟨0, by omega⟩
    have h2 : ∀ i (hj : H × V), η.1 i (.v (grp hj.1) hj.2) = 0 := fun i hj => by
      have h3 := colV_eq hq hk hE t₀ hj (Pi.single i 1)
      rw [h1, zero_mul, single_dotProduct, one_mul] at h3
      exact h3
    -- the scores
    obtain ⟨j₀⟩ := ‹Nonempty V›
    have h3 : ∀ h : H, colsQ η.1 h = 0 ∧ colsK η.1 (grp h) = 0 ∧ ∃ μ : RotChan R U → ℝ,
        (∀ m, μ (.inl (m, 0)) = μ (.inl (m, 1))) ∧
        (∀ l, η.2.2 l = ((Fintype.equivFin (RotChan R U) l : ℝ) + 1) * μ l) ∧
        ∀ l, η.2.1 l = -(1 * μ l) := by
      intro h
      refine scores_rigid hϑ (hq h) (hk (grp h)) ι.injective (fun _ => one_ne_zero)
        (fun l => (Nat.cast_add_one_pos _).ne') (fun l j hlj h4 => hlj ?_) fun i hi x x' hxx => ?_
      · rw [mul_one, mul_one, sq_eq_sq₀ (Nat.cast_add_one_pos _).le (Nat.cast_add_one_pos _).le,
          add_left_inj, Nat.cast_inj] at h4
        exact (Fintype.equivFin (RotChan R U)).injective (Fin.ext h4)
      · have hin : i < n ∧ 0 < i := by
          rcases hi with rfl | ⟨rfl, hR⟩
          · exact ⟨hn, one_pos⟩
          · exact ⟨hnR hR, two_pos⟩
        have h4 := scores_still hq hk hE (s := ⟨0, by omega⟩) (t := ⟨i, hin.1⟩)
          (Fin.lt_def.2 hin.2) (h, j₀) ⟨Pi.single i₀ 1, by rw [hv, hone]⟩ (x := x) (x' := x')
          (by rwa [hv, hv])
        simp only [Nat.cast_zero, sub_zero] at h4
        exact h4
    -- the gains
    obtain ⟨h₀⟩ := ‹Nonempty H›
    obtain ⟨-, -, μ, h4, h5, h6⟩ := h3 h₀
    have h7 : ∀ l, η.2.2 l = 0 → μ l = 0 := fun l h =>
      (mul_eq_zero.1 ((h5 l).symm.trans h)).resolve_left (Nat.cast_add_one_pos _).ne'
    have h8 : ∀ l, μ l = 0 := by
      rintro (⟨m, a⟩ | u)
      · have h9 := h7 _ (hx2 (.inl m))
        fin_cases a
        · exact h9
        · exact (h4 m).symm.trans h9
      · exact h7 _ (hx2 (.inr u))
    refine Prod.ext (Prod.ext (Matrix.ext fun i a => ?_) (Prod.ext (funext fun l => ?_)
      (funext fun l => ?_))) (funext fun t => funext fun hj => h1 t hj)
    · rcases a with ⟨h, l⟩ | ⟨g, l⟩ | ⟨g, j⟩
      · exact congrFun (congrFun (h3 h).1 i) l
      · obtain ⟨h, rfl⟩ := hgrp g
        exact congrFun (congrFun (h3 h).2.1 i) l
      · obtain ⟨h, rfl⟩ := hgrp g
        exact h2 i (h, j)
    · rw [h6, h8, mul_zero, neg_zero]
      rfl
    · rw [h5, h8, mul_zero]
      rfl
  have h6 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_sum] at h6

end LinearHybrid
