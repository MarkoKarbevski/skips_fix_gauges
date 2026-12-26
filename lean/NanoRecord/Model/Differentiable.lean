import NanoRecord.Model.Maps
import NanoRecord.Model.Space
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Step 10: the function of the model is differentiable in its parameters

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, Step 10,
the paragraph "Differentiability": "The maximum `max(‖v_{t,i}‖², 10⁻⁸)` in the layers 1 and 3 is
a locally Lipschitz function of `‖v_{t,i}‖²` and is at least `10⁻⁸`. All other operations in
Appendix A are continuously differentiable, because the square of ReLU is continuously
differentiable and `ε > 0` in RMSNorm. […] On `U_Z` the maximum is `‖v_{t,i}‖²`, so there
`F_θ(z)` is continuously differentiable for all `z ∈ Z`."

The parameters are read in a linear chart `e : E ≃ₗ[ℝ] Params` from a normed space `E` of finite
dimension, as in `Model/GenericAE.lean`.

* `differentiableAt_forward`: for `ε > 0` and a differentiable activation of the small nets
  (GELU in the record), `θ ↦ F_θ(z)` is differentiable at every `θ` at which every value of the
  layers 1 and 3 has `‖v‖² > 10⁻⁸` on `z`.
* `differentiableAt_forward_batch`: the same for finitely many sequences.
* `isOpen_valuesAbove`: these `θ` form an open set, the set `U_Z` of the paper ("The rows
  `v_{t,i}` are continuous functions of `θ`, and there are finitely many of them, so `U_Z` is
  open.").

Lean states that the derivative exists at each such `θ`; that it is continuous in `θ` is not
stated.
-/

namespace NanoRecord

open Matrix

/-! ### Entrywise differentiability of the operations of the model

In this section `Y` is a normed space and all functions of `y : Y` are read entry by entry. -/

section Operations

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y}

/-- A finite sum of differentiable functions. -/
private lemma d_sum {ι : Type*} {s : Finset ι} {f : Y → ι → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f y i) x :=
  DifferentiableAt.fun_sum fun i _ => hf i

/-- A quotient of differentiable functions with a denominator that is not zero at the point. -/
private lemma d_div {f g : Y → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (hg.fun_inv h)

/-- The product `f ⬝ᵥ g` of two rows with differentiable entries. -/
private lemma d_dot {ι : Type*} [Fintype ι] {f g : Y → ι → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x)
    (hg : ∀ i, DifferentiableAt ℝ (fun y => g y i) x) :
    DifferentiableAt ℝ (fun y => f y ⬝ᵥ g y) x := by
  simp only [dotProduct]
  exact d_sum fun i => (hf i).fun_mul (hg i)

/-- The entries of a row times a matrix. -/
private lemma d_vecMul {ι κ : Type*} [Fintype ι] {f : Y → ι → ℝ} {M : Y → Matrix ι κ ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (j : κ) :
    DifferentiableAt ℝ (fun y => (f y ᵥ* M y) j) x := by
  simp only [Matrix.vecMul]
  exact d_dot hf fun i => hM i j

/-- The entries of a row times a fixed matrix. -/
private lemma d_vecMul_const {ι κ : Type*} [Fintype ι] {f : Y → ι → ℝ} (M : Matrix ι κ ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x) (j : κ) :
    DifferentiableAt ℝ (fun y => (f y ᵥ* M) j) x :=
  d_vecMul (M := fun _ => M) hf (fun _ _ => differentiableAt_const _) j

/-- RMSNorm of a row with differentiable entries: the argument of the square root is at least
`ε > 0`. -/
private lemma d_rmsRow {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) {f : Y → ι → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x) (i : ι) :
    DifferentiableAt ℝ (fun y => Skips.rmsRow ε (f y) i) x := by
  have hpos : ∀ v : ι → ℝ, 0 < (v ⬝ᵥ v) / (Fintype.card ι : ℝ) + ε := by
    intro v
    have h1 : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
    have h2 : 0 ≤ (v ⬝ᵥ v) / (Fintype.card ι : ℝ) := div_nonneg h1 (Nat.cast_nonneg _)
    linarith
  have hsq : DifferentiableAt ℝ
      (fun y => Real.sqrt ((f y ⬝ᵥ f y) / (Fintype.card ι : ℝ) + ε)) x := by
    refine DifferentiableAt.sqrt ?_ (hpos (f x)).ne'
    simp only [div_eq_mul_inv]
    exact ((d_dot hf hf).mul_const _).add_const _
  simp only [Skips.rmsRow, Pi.smul_apply, smul_eq_mul]
  exact (hsq.fun_inv (Real.sqrt_pos.mpr (hpos (f x))).ne').fun_mul (hf i)

/-- The logistic function. -/
private lemma d_sig {g : Y → ℝ} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => sig (g y)) x := by
  simp only [sig]
  exact d_div (differentiableAt_const _) ((hg.fun_neg.exp).const_add 1) (by positivity)

/-- The function `cap`. -/
private lemma d_capLogit {g : Y → ℝ} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => capLogit (g y)) x := by
  have h1 : DifferentiableAt ℝ (fun y => (g y + 5) / 7.5) x :=
    d_div (hg.add_const 5) (differentiableAt_const _) (by norm_num)
  simp only [capLogit]
  exact (d_div (differentiableAt_const _) ((h1.fun_neg.exp).const_add 1)
    (by positivity)).const_mul 23

/-- The hyperbolic tangent. -/
private lemma d_tanh {g : Y → ℝ} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => Real.tanh (g y)) x := by
  simp only [Real.tanh_eq_sinh_div_cosh]
  exact d_div hg.sinh hg.cosh (Real.cosh_pos _).ne'

/-- The softmax of a row. -/
private lemma d_softmaxRow {ι : Type*} [Fintype ι] {f : Y → ι → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x) (i : ι) :
    DifferentiableAt ℝ (fun y => softmaxRow (f y) i) x := by
  simp only [softmaxRow]
  exact d_div (hf i).exp (d_sum fun l => (hf l).exp)
    (Finset.sum_pos (fun l _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'

/-- The square of ReLU is differentiable, with the derivative `2 ReLU`. -/
private lemma hasDerivAt_relu_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have hev : (fun s : ℝ => max s 0 ^ 2) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [max_eq_right (Set.mem_Iio.mp hs).le]
      norm_num
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Filter.Tendsto (fun s : ℝ => max s 0) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have h1 : Continuous fun s : ℝ => max s 0 := continuous_id.max continuous_const
      have h2 := h1.tendsto 0
      rw [max_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    rw [slope_def_field, max_self]
    rcases le_total s 0 with h | h
    · rw [max_eq_right h]
      norm_num
    · rw [max_eq_left h]
      field_simp
      ring
  · have hev : (fun s : ℝ => max s 0 ^ 2) =ᶠ[nhds t] fun s => s ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      rw [max_eq_left (Set.mem_Ioi.mp hs).le]
    rw [max_eq_left h.le]
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact h2.congr_of_eventuallyEq hev

/-- The square of ReLU of a differentiable function. -/
private lemma d_relu_sq {g : Y → ℝ} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => max (g y) 0 ^ 2) x :=
  (hasDerivAt_relu_sq (g x)).differentiableAt.comp x hg

/-- A differentiable activation of a differentiable function. -/
private lemma d_act {act : ℝ → ℝ} (hact : Differentiable ℝ act) {g : Y → ℝ}
    (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => act (g y)) x :=
  (hact (g x)).comp x hg

/-- The attention weights: the denominator is positive if the position is attended to. -/
private lemma d_attnWeight {ι : Type*} [Fintype ι] (sees : ι → ι → Prop) [DecidableRel sees]
    {sc : Y → ι → ι → ℝ} (hsc : ∀ t s, DifferentiableAt ℝ (fun y => sc y t s) x) (t s : ι) :
    DifferentiableAt ℝ (fun y => attnWeight sees (sc y) t s) x := by
  by_cases h : sees t s
  · simp only [attnWeight, ite_eq_left h]
    exact d_div (hsc t s).exp (d_sum fun l => (hsc t l).exp)
      (Finset.sum_pos (fun l _ => Real.exp_pos _)
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩⟩).ne'
  · simp only [attnWeight, ite_eq_right h]
    exact differentiableAt_const _

/-- The step with `α`, at a point where the squared norm of the value is above the bound of the
maximum. -/
private lemma d_projClamp {ι : Type*} [Fintype ι] {α : Y → ℝ} {f v : Y → ι → ℝ}
    (hα : DifferentiableAt ℝ α x) (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x)
    (hv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x) (hpos : (1e-8 : ℝ) < v x ⬝ᵥ v x) (i : ι) :
    DifferentiableAt ℝ (fun y => projClamp (α y) (f y) (v y) i) x := by
  have hvv : DifferentiableAt ℝ (fun y => v y ⬝ᵥ v y) x := d_dot hv hv
  have hmax : DifferentiableAt ℝ (fun y => max (v y ⬝ᵥ v y) (1e-8 : ℝ)) x := by
    refine hvv.congr_of_eventuallyEq ?_
    filter_upwards [hvv.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
    exact max_eq_left hy.le
  have hne : max (v x ⬝ᵥ v x) (1e-8 : ℝ) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  simp only [projClamp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact (hf i).fun_sub (((d_tanh hα).fun_mul (d_div (d_dot hf hv) hmax hne)).fun_mul (hv i))

end Operations

/-! ### The attention sublayers -/

section Sublayers

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y}

/-- The parameters of one attention layer have differentiable entries. -/
private structure DAttn {ch hd q v : Type*} (a : Y → AttnParams ch hd q v) (x : Y) : Prop where
  WQ : ∀ i r s, DifferentiableAt ℝ (fun y => (a y).WQ i r s) x
  WK : ∀ i r s, DifferentiableAt ℝ (fun y => (a y).WK i r s) x
  WV : ∀ i r s, DifferentiableAt ℝ (fun y => (a y).WV i r s) x
  WO : ∀ i r s, DifferentiableAt ℝ (fun y => (a y).WO i r s) x
  s0 : DifferentiableAt ℝ (fun y => (a y).s0) x
  s1 : DifferentiableAt ℝ (fun y => (a y).s1) x

section Layer

variable {ch hd q v : Type*} [Fintype ch] {n : ℕ} {a : Y → AttnParams ch hd q v}
  {nr : Y → Fin n → ch → ℝ}

private lemma d_qhat [Fintype q] [Fintype hd] (ha : DAttn a x) {ε : ℝ} (hε : 0 < ε)
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x) (t : Fin n) (i : hd) (s : q) :
    DifferentiableAt ℝ (fun y => (a y).qhat ε (nr y) t i s) x := by
  simp only [AttnParams.qhat]
  refine d_rmsRow hε (fun s => ?_) s
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ha.s0.fun_mul (d_vecMul (hnr t) (ha.WQ i) s)

private lemma d_khat [Fintype q] [Fintype hd] (ha : DAttn a x) {ε : ℝ} (hε : 0 < ε)
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x) (t : Fin n) (i : hd) (s : q) :
    DifferentiableAt ℝ (fun y => (a y).khat ε (nr y) t i s) x := by
  simp only [AttnParams.khat]
  refine d_rmsRow hε (fun s => ?_) s
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ha.s0.fun_mul (d_vecMul (hnr t) (ha.WK i) s)

private lemma d_val (ha : DAttn a x) {aux : Y → Fin n → hd → v → ℝ}
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x)
    (haux : ∀ t i s, DifferentiableAt ℝ (fun y => aux y t i s) x) (t : Fin n) (i : hd) (s : v) :
    DifferentiableAt ℝ (fun y => (a y).val (nr y) (aux y) t i s) x := by
  simp only [AttnParams.val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (ha.s0.fun_mul (d_vecMul (hnr t) (ha.WV i) s)).fun_add (haux t i s)

omit [Fintype ch] in
private lemma d_out [Fintype v] [Fintype hd] (ha : DAttn a x) {g : Y → ℝ}
    {f : Y → Fin n → hd → v → ℝ} (hg : DifferentiableAt ℝ g x)
    (hf : ∀ t i s, DifferentiableAt ℝ (fun y => f y t i s) x) (t : Fin n) (r : ch) :
    DifferentiableAt ℝ (fun y => (a y).out (g y) (f y) t r) x := by
  simp only [AttnParams.out, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact hg.fun_mul (d_sum fun i => d_vecMul (hf t i) (ha.WO i) r)

end Layer

section Scores

variable {n : ℕ} {pl : Type*} [Fintype pl] [DecidableEq pl]

private lemma d_scoreNarrow (ϑ : pl → ℝ) (σ : ℝ) {qh kh : Y → Fin n → Rot pl → ℝ}
    (hq : ∀ t r, DifferentiableAt ℝ (fun y => qh y t r) x)
    (hk : ∀ t r, DifferentiableAt ℝ (fun y => kh y t r) x) (t s : Fin n) :
    DifferentiableAt ℝ (fun y => scoreNarrow ϑ σ (qh y) (kh y) t s) x := by
  simp only [scoreNarrow]
  exact (d_dot (d_vecMul_const _ (hq t)) (d_vecMul_const _ (hk s))).const_mul σ

private lemma d_scoreWide (ϑ : pl → ℝ) (σ : ℝ) {qh kh : Y → Fin n → Wide pl → ℝ}
    (hq : ∀ t r, DifferentiableAt ℝ (fun y => qh y t r) x)
    (hk : ∀ t r, DifferentiableAt ℝ (fun y => kh y t r) x) (t s : Fin n) :
    DifferentiableAt ℝ (fun y => scoreWide ϑ σ (qh y) (kh y) t s) x := by
  simp only [scoreWide]
  exact ((d_dot (d_vecMul_const _ fun r => hq t (0, r))
    (d_vecMul_const _ fun r => hk s (0, r))).fun_add
      (d_dot (fun r => hq t (1, r)) fun r => hk (predFin s) (1, r))).const_mul σ

private lemma d_scorePaired (ϑ : pl → ℝ) (σ : ℝ) (ph : Fin n × Fin 2 → ℤ)
    {qh kh : Y → Fin n × Fin 2 → Rot pl → ℝ}
    (hq : ∀ t r, DifferentiableAt ℝ (fun y => qh y t r) x)
    (hk : ∀ t r, DifferentiableAt ℝ (fun y => kh y t r) x) (t s : Fin n × Fin 2) :
    DifferentiableAt ℝ (fun y => scorePaired ϑ σ ph (qh y) (kh y) t s) x := by
  simp only [scorePaired]
  exact (d_dot (d_vecMul_const _ (hq t)) (d_vecMul_const _ (hk s))).const_mul σ

end Scores

private lemma d_ybarSingle {n : ℕ} {hd v : Type*} (sees : Fin n → Fin n → Prop)
    [DecidableRel sees] {sc : Y → hd → Fin n → Fin n → ℝ} {vals : Y → Fin n → hd → v → ℝ}
    (hsc : ∀ i t s, DifferentiableAt ℝ (fun y => sc y i t s) x)
    (hv : ∀ t i r, DifferentiableAt ℝ (fun y => vals y t i r) x) (t : Fin n) (i : hd) (r : v) :
    DifferentiableAt ℝ (fun y => ybarSingle sees (sc y) (vals y) t i r) x := by
  simp only [ybarSingle, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact d_sum fun s => (d_attnWeight sees (hsc i) t s).fun_mul (hv s i r)

private lemma d_ybarPaired {n : ℕ} {P v : Type*} (sees : Fin n × Fin 2 → Fin n × Fin 2 → Prop)
    [DecidableRel sees] {sc : Y → P → Fin n × Fin 2 → Fin n × Fin 2 → ℝ}
    {vals : Y → Fin n → Head P → v → ℝ}
    (hsc : ∀ i t s, DifferentiableAt ℝ (fun y => sc y i t s) x)
    (hv : ∀ t i r, DifferentiableAt ℝ (fun y => vals y t i r) x) (t : Fin n) (i : Head P)
    (r : v) : DifferentiableAt ℝ (fun y => ybarPaired sees (sc y) (vals y) t i r) x := by
  simp only [ybarPaired, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact d_sum fun s => (d_attnWeight sees (hsc i.2) (t, i.1) s).fun_mul (hv s.1 (s.2, i.2) r)

variable {n : ℕ} {P pl V NB cs cg : Type*} [Fintype P] [Fintype pl] [DecidableEq pl]
  {c : Consts n P pl V NB cs cg}

/-- Layers 0, 2 and 5. -/
private lemma d_attnPaired (hε : 0 < c.ε)
    {a : Y → AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)} (ha : DAttn a x) {g : Y → ℝ}
    (hg : DifferentiableAt ℝ g x) {nr : Y → Stream n P pl}
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x)
    {aux : Y → Fin n → Head P → Wide pl → ℝ}
    (haux : ∀ t i s, DifferentiableAt ℝ (fun y => aux y t i s) x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => attnPaired c (a y) (g y) (nr y) (aux y) t r) x := by
  simp only [attnPaired]
  exact d_out ha hg (d_ybarPaired _
    (fun j => d_scorePaired _ _ _ (fun u => d_qhat ha hε hnr u.1 (u.2, j))
      fun u => d_khat ha hε hnr u.1 (u.2, j)) (d_val ha hnr haux)) t r

/-- Layer 8: narrow values, no step with `α`. -/
private lemma d_attnNarrow_none (hε : 0 < c.ε)
    {a : Y → AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)} (ha : DAttn a x) {g : Y → ℝ}
    (hg : DifferentiableAt ℝ g x) {nr : Y → Stream n P pl}
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x)
    {aux : Y → Fin n → Head P → Rot pl → ℝ}
    (haux : ∀ t i s, DifferentiableAt ℝ (fun y => aux y t i s) x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => attnNarrow c (a y) (g y) (nr y) (aux y) none t r) x := by
  simp only [attnNarrow]
  exact d_out ha hg (d_ybarSingle _
    (fun i => d_scoreNarrow _ _ (fun u => d_qhat ha hε hnr u i) fun u => d_khat ha hε hnr u i)
    (d_val ha hnr haux)) t r

/-- Layer 1: narrow values, with the step with `α`. -/
private lemma d_attnNarrow_some (hε : 0 < c.ε)
    {a : Y → AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)} (ha : DAttn a x) {g : Y → ℝ}
    (hg : DifferentiableAt ℝ g x) {nr : Y → Stream n P pl}
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x)
    {aux : Y → Fin n → Head P → Rot pl → ℝ}
    (haux : ∀ t i s, DifferentiableAt ℝ (fun y => aux y t i s) x)
    {al : Y → Fin n → Head P → ℝ} (hal : ∀ t i, DifferentiableAt ℝ (fun y => al y t i) x)
    (hpos : ∀ t i, (1e-8 : ℝ) <
      (a x).val (nr x) (aux x) t i ⬝ᵥ (a x).val (nr x) (aux x) t i)
    (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => attnNarrow c (a y) (g y) (nr y) (aux y) (some (al y)) t r) x := by
  simp only [attnNarrow]
  have hv := d_val ha hnr haux
  exact d_out ha hg (fun u i => d_projClamp (hal u i) (d_ybarSingle _
    (fun i => d_scoreNarrow _ _ (fun u => d_qhat ha hε hnr u i) fun u => d_khat ha hε hnr u i)
    hv u i) (hv u i) (hpos u i)) t r

/-- Layer 10: wide queries, keys and values, no step with `α`. -/
private lemma d_attnWide_none (hε : 0 < c.ε)
    {a : Y → AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)} (ha : DAttn a x) {g : Y → ℝ}
    (hg : DifferentiableAt ℝ g x) {nr : Y → Stream n P pl}
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x)
    {aux : Y → Fin n → Head P → Wide pl → ℝ}
    (haux : ∀ t i s, DifferentiableAt ℝ (fun y => aux y t i s) x)
    {b : Y → Fin n → Head P → ℝ} (hb : ∀ t i, DifferentiableAt ℝ (fun y => b y t i) x)
    (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => attnWide c (a y) (g y) (nr y) (aux y) none (b y) t r) x := by
  simp only [attnWide]
  refine d_out ha hg (fun u i s => ?_) t r
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (hb u i).fun_mul (d_ybarSingle _
    (fun i => d_scoreWide _ _ (fun u => d_qhat ha hε hnr u i) fun u => d_khat ha hε hnr u i)
    (d_val ha hnr haux) u i s)

/-- Layer 3: wide queries, keys and values, with the step with `α`. -/
private lemma d_attnWide_some (hε : 0 < c.ε)
    {a : Y → AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)} (ha : DAttn a x) {g : Y → ℝ}
    (hg : DifferentiableAt ℝ g x) {nr : Y → Stream n P pl}
    (hnr : ∀ t r, DifferentiableAt ℝ (fun y => nr y t r) x)
    {aux : Y → Fin n → Head P → Wide pl → ℝ}
    (haux : ∀ t i s, DifferentiableAt ℝ (fun y => aux y t i s) x)
    {al : Y → Fin n → Head P → ℝ} (hal : ∀ t i, DifferentiableAt ℝ (fun y => al y t i) x)
    {b : Y → Fin n → Head P → ℝ} (hb : ∀ t i, DifferentiableAt ℝ (fun y => b y t i) x)
    (hpos : ∀ t i, (1e-8 : ℝ) <
      (a x).val (nr x) (aux x) t i ⬝ᵥ (a x).val (nr x) (aux x) t i)
    (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ
      (fun y => attnWide c (a y) (g y) (nr y) (aux y) (some (al y)) (b y) t r) x := by
  simp only [attnWide]
  have hv := d_val ha hnr haux
  refine d_out ha hg (fun u i s => ?_) t r
  simp only [Pi.smul_apply, smul_eq_mul]
  exact (hb u i).fun_mul (d_projClamp (hal u i) (d_ybarSingle _
    (fun i => d_scoreWide _ _ (fun u => d_qhat ha hε hnr u i) fun u => d_khat ha hε hnr u i)
    hv u i) (hv u i) (hpos u i) s)

end Sublayers

/-! ### The quantities of the model, in the order of `Model/Defs.lean` -/

section Quantities

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y}

/-- The parameters of the model have differentiable entries. -/
private structure DParams {P pl hid V NB F cs cg : Type*}
    (θ : Y → Params P pl hid V NB F cs cg) (x : Y) : Prop where
  E : ∀ v r, DifferentiableAt ℝ (fun y => (θ y).E v r) x
  D : ∀ r v, DifferentiableAt ℝ (fun y => (θ y).D r v) x
  B : ∀ v r, DifferentiableAt ℝ (fun y => (θ y).B v r) x
  Ev1 : ∀ v r, DifferentiableAt ℝ (fun y => (θ y).Ev1 v r) x
  Ev2 : ∀ v r, DifferentiableAt ℝ (fun y => (θ y).Ev2 v r) x
  Ev8 : ∀ v r, DifferentiableAt ℝ (fun y => (θ y).Ev8 v r) x
  Ev10 : ∀ v r, DifferentiableAt ℝ (fun y => (θ y).Ev10 v r) x
  a0 : DAttn (fun y => (θ y).a0) x
  a1 : DAttn (fun y => (θ y).a1) x
  a2 : DAttn (fun y => (θ y).a2) x
  a3 : DAttn (fun y => (θ y).a3) x
  a5 : DAttn (fun y => (θ y).a5) x
  a8 : DAttn (fun y => (θ y).a8) x
  a10 : DAttn (fun y => (θ y).a10) x
  Wr : ∀ j r s, DifferentiableAt ℝ (fun y => (θ y).Wr j r s) x
  Ww : ∀ j r s, DifferentiableAt ℝ (fun y => (θ y).Ww j r s) x
  ra : ∀ j, DifferentiableAt ℝ (fun y => (θ y).ra j) x
  pa : ∀ j, DifferentiableAt ℝ (fun y => (θ y).pa j) x
  rm : ∀ j, DifferentiableAt ℝ (fun y => (θ y).rm j) x
  pm : ∀ j, DifferentiableAt ℝ (fun y => (θ y).pm j) x
  lamS : DifferentiableAt ℝ (fun y => (θ y).lamS) x
  lamK : DifferentiableAt ℝ (fun y => (θ y).lamK) x
  ws : ∀ k, DifferentiableAt ℝ (fun y => (θ y).ws k) x
  Γs : ∀ j r s, DifferentiableAt ℝ (fun y => (θ y).Γs j r s) x
  Γu : ∀ j r s, DifferentiableAt ℝ (fun y => (θ y).Γu j r s) x
  γ : DifferentiableAt ℝ (fun y => (θ y).γ) x
  Apre : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Apre r s) x
  Bpre : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Bpre r s) x
  bpre : ∀ s, DifferentiableAt ℝ (fun y => (θ y).bpre s) x
  Apost : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Apost r s) x
  Bpost : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Bpost r s) x
  bpost : ∀ s, DifferentiableAt ℝ (fun y => (θ y).bpost s) x
  Amu : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Amu r s) x
  Bmu : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Bmu r s) x
  bmu : ∀ s, DifferentiableAt ℝ (fun y => (θ y).bmu s) x
  Anu : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Anu r s) x
  Bnu : ∀ r s, DifferentiableAt ℝ (fun y => (θ y).Bnu r s) x
  bnu : ∀ s, DifferentiableAt ℝ (fun y => (θ y).bnu s) x
  Δ : ∀ f k g, DifferentiableAt ℝ (fun y => (θ y).Δ f k g) x

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [Fintype pl]

/-- The map `Mlp` on a differentiable row. -/
private lemma d_mlp [Fintype hid] {Wr : Y → Matrix (Chan P pl) hid ℝ}
    {Ww : Y → Matrix hid (Chan P pl) ℝ} {f : Y → Chan P pl → ℝ}
    (hr : ∀ r s, DifferentiableAt ℝ (fun y => Wr y r s) x)
    (hw : ∀ r s, DifferentiableAt ℝ (fun y => Ww y r s) x)
    (hf : ∀ r, DifferentiableAt ℝ (fun y => f y r) x) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => mlp (Wr y) (Ww y) (f y) r) x := by
  simp only [mlp]
  exact d_vecMul (fun k => d_relu_sq (d_vecMul hf hr k)) hw r

/-- The hidden features of a small net. -/
private lemma d_feats {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {A : Y → Matrix (Chan P pl) F ℝ} {f : Y → Chan P pl → ℝ}
    (hA : ∀ r s, DifferentiableAt ℝ (fun y => A y r s) x)
    (hf : ∀ r, DifferentiableAt ℝ (fun y => f y r) x) (k : F) :
    DifferentiableAt ℝ (fun y => feats act (A y) (f y) k) x := by
  simp only [feats]
  exact d_act hact (d_vecMul hf hA k)

/-- The outputs of a small net: a gain times (features times a matrix plus a row). -/
private lemma d_net [Fintype F] {O : Type*} {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {g : Y → ℝ} {A : Y → Matrix (Chan P pl) F ℝ} {B : Y → Matrix F O ℝ} {b : Y → O → ℝ}
    {f : Y → Chan P pl → ℝ} (hg : DifferentiableAt ℝ g x)
    (hA : ∀ r s, DifferentiableAt ℝ (fun y => A y r s) x)
    (hB : ∀ r s, DifferentiableAt ℝ (fun y => B y r s) x)
    (hb : ∀ s, DifferentiableAt ℝ (fun y => b y s) x)
    (hf : ∀ r, DifferentiableAt ℝ (fun y => f y r) x) (o : O) :
    DifferentiableAt ℝ (fun y => (g y • (feats act (A y) (f y) ᵥ* B y + b y)) o) x := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  exact hg.fun_mul ((d_vecMul (d_feats hact hA hf) hB o).fun_add (hb o))

variable {c : Consts n P pl V NB cs cg} {θ : Y → Params P pl hid V NB F cs cg} {z : Fin n → V}

private lemma d_normS (hε : 0 < c.ε) {X : Y → Stream n P pl}
    (hX : ∀ t r, DifferentiableAt ℝ (fun y => X y t r) x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => normS c (X y) t r) x := by
  simp only [normS]
  exact d_rmsRow hε (hX t) r

omit [Fintype P] [Fintype pl] in
private lemma d_ngram (hθ : DParams θ x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => ngram c (θ y) z t r) x := by
  simp only [ngram, Pi.add_apply, Pi.mul_apply]
  exact ((hθ.B _ r).mul_const _).fun_add ((hθ.B _ r).mul_const _)

private lemma d_gatedVE [Fintype cg] (hε : 0 < c.ε) {Gs Gu : Y → Matrix cg (Head P) ℝ}
    {X U : Y → Stream n P pl} (hs : ∀ r s, DifferentiableAt ℝ (fun y => Gs y r s) x)
    (hu : ∀ r s, DifferentiableAt ℝ (fun y => Gu y r s) x)
    (hX : ∀ t r, DifferentiableAt ℝ (fun y => X y t r) x)
    (hU : ∀ t r, DifferentiableAt ℝ (fun y => U y t r) x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => gatedVE c (Gs y) (Gu y) (X y) (U y) t r) x := by
  simp only [gatedVE]
  exact ((d_sig ((d_vecMul (fun k => d_rmsRow hε (hX t) (c.leadG k)) hs r.1).fun_add
    (d_vecMul (fun k => hU t (c.leadG k)) hu r.1))).const_mul 2).fun_mul (hU t r)

private lemma d_mlpStep [Fintype hid] (hθ : DParams θ x) (hε : 0 < c.ε) (j : Fin 11)
    {ρ p : Y → ℝ} (hρ : DifferentiableAt ℝ ρ x) (hp : DifferentiableAt ℝ p x)
    {X : Y → Stream n P pl} (hX : ∀ t r, DifferentiableAt ℝ (fun y => X y t r) x) (t : Fin n)
    (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => mlpStep c (θ y) j (ρ y) (p y) (X y) t r) x := by
  simp only [mlpStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (hρ.fun_mul (hX t r)).fun_add
    (hp.fun_mul (d_mlp (hθ.Wr j) (hθ.Ww j) (d_rmsRow hε (hX t)) r))

variable [Fintype cs]

private lemma d_x0 (hθ : DParams θ x) (hε : 0 < c.ε) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => x0 c (θ y) z t r) x := by
  simp only [x0]
  refine d_rmsRow hε (fun s => ?_) r
  by_cases h : (t : ℕ) = 0
  · simp only [ite_eq_left h]
    exact hθ.E _ s
  · simp only [ite_eq_right h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hθ.E _ s).fun_add ((hθ.lamS.fun_mul
      (d_sig (d_sum fun k => (hθ.E _ (c.leadS k)).fun_mul (hθ.ws k)))).fun_mul (hθ.E _ s))

variable [Fintype F]

private lemma d_gpre (hθ : DParams θ x) (hε : 0 < c.ε) (hact : Differentiable ℝ c.act)
    (t : Fin n) (o : OutPre P) : DifferentiableAt ℝ (fun y => gpre c (θ y) z t o) x := by
  simp only [gpre]
  exact d_net hact hθ.γ hθ.Apre hθ.Bpre hθ.bpre (d_x0 hθ hε t) o

private lemma d_c0 (hθ : DParams θ x) (hε : 0 < c.ε) (hact : Differentiable ℝ c.act)
    (t : Fin n) (r : Chan P pl) : DifferentiableAt ℝ (fun y => c0 c (θ y) z t r) x := by
  simp only [c0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (d_x0 hθ hε t r).fun_add ((d_gpre hθ hε hact t _).fun_mul (d_ngram hθ t r))

variable [DecidableEq pl]

private lemma d_hbar0 (hθ : DParams θ x) (hε : 0 < c.ε) (hact : Differentiable ℝ c.act)
    (t : Fin n) (r : Chan P pl) : DifferentiableAt ℝ (fun y => hbar0 c (θ y) z t r) x := by
  have hc0 := d_c0 (z := z) hθ hε hact
  simp only [hbar0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (((hθ.ra 0).fun_mul (hc0 t r)).fun_add
    (d_attnPaired hε hθ.a0 (hθ.a0.s1.fun_mul (hθ.pa 0)) (d_normS hε hc0)
      (fun _ _ _ => differentiableAt_const _) t r)).fun_add
    ((d_gpre hθ hε hact t _).fun_mul (d_x0 hθ hε t r))

variable [Fintype hid]

private lemma d_h0 (hθ : DParams θ x) (hε : 0 < c.ε) (hact : Differentiable ℝ c.act)
    (t : Fin n) (r : Chan P pl) : DifferentiableAt ℝ (fun y => h0 c (θ y) z t r) x := by
  simp only [h0]
  exact d_mlpStep hθ hε 0 (hθ.rm 0) (hθ.pm 0) (d_hbar0 hθ hε hact) t r

variable [Fintype cg]

private lemma d_hbar1 (hθ : DParams θ x) (hε : 0 < c.ε) (hact : Differentiable ℝ c.act)
    (hv1 : ValuesAbove1 c (θ x) z) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar1 c (θ y) z t r) x := by
  have hh0 := d_h0 (z := z) hθ hε hact
  have hg := d_gpre (z := z) hθ hε hact
  have haux : ∀ t i s, DifferentiableAt ℝ (fun y => auxNarrow (gatedVE c ((θ y).Γs 0)
      ((θ y).Γu 0) (h0 c (θ y) z) (rowsOf z (θ y).Ev1)) t i s) x := fun t i s =>
    d_gatedVE hε (hθ.Γs 0) (hθ.Γu 0) hh0 (fun t => hθ.Ev1 (z t)) t (i, (0, s))
  simp only [hbar1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((((hθ.ra 1).fun_mul (hh0 t r)).fun_add
    (d_attnNarrow_some hε hθ.a1 (hθ.a1.s1.fun_mul (hθ.pa 1)) (d_normS hε hh0) haux
      (fun t i => hg t _) hv1 t r)).fun_add
    ((hg t _).fun_mul (d_x0 hθ hε t r))).fun_add ((hg t _).fun_mul (d_ngram hθ t r))

/-- The hypotheses of `differentiableAt_forward`, for parameters that depend on `y`. -/
private structure Hyps (c : Consts n P pl V NB cs cg) (θ : Y → Params P pl hid V NB F cs cg)
    (z : Fin n → V) (x : Y) : Prop where
  par : DParams θ x
  eps : 0 < c.ε
  act : Differentiable ℝ c.act
  v1 : ValuesAbove1 c (θ x) z
  v3 : ValuesAbove3 c (θ x) z

private lemma d_h1 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => h1 c (θ y) z t r) x := by
  simp only [h1]
  exact d_mlpStep H.par H.eps 1 (H.par.rm 1) (H.par.pm 1) (d_hbar1 H.par H.eps H.act H.v1) t r

private lemma d_hbar2 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar2 c (θ y) z t r) x := by
  have hh1 := d_h1 H
  have haux : ∀ t i s, DifferentiableAt ℝ (fun y => auxWide (gatedVE c ((θ y).Γs 1)
      ((θ y).Γu 1) (h1 c (θ y) z) (rowsOf z (θ y).Ev2)) t i s) x := fun t i s =>
    d_gatedVE H.eps (H.par.Γs 1) (H.par.Γu 1) hh1 (fun t => H.par.Ev2 (z t)) t (i, s)
  simp only [hbar2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (((H.par.ra 2).fun_mul (hh1 t r)).fun_add
    (d_attnPaired H.eps H.par.a2 (H.par.a2.s1.fun_mul (H.par.pa 2)) (d_normS H.eps hh1) haux
      t r)).fun_add
    ((d_gpre H.par H.eps H.act t _).fun_mul (d_x0 H.par H.eps t r))

private lemma d_h2 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => h2 c (θ y) z t r) x := by
  simp only [h2]
  exact d_mlpStep H.par H.eps 2 (H.par.rm 2) (H.par.pm 2) (d_hbar2 H) t r

private lemma d_hbar3 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar3 c (θ y) z t r) x := by
  have hh2 := d_h2 H
  have hg := d_gpre (z := z) H.par H.eps H.act
  simp only [hbar3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((H.par.ra 3).fun_mul (hh2 t r)).fun_add
    (d_attnWide_some H.eps H.par.a3 (H.par.a3.s1.fun_mul (H.par.pa 3)) (d_normS H.eps hh2)
      (fun _ _ _ => differentiableAt_const _) (fun t i => hg t _) (fun t i => hg t _) H.v3 t r)

private lemma d_c3 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => c3 c (θ y) z t r) x := by
  simp only [c3]
  exact d_mlpStep H.par H.eps 3 (H.par.rm 3) (H.par.pm 3) (d_hbar3 H) t r

private lemma d_gpost (H : Hyps c θ z x) (t : Fin n) (o : OutPost P) :
    DifferentiableAt ℝ (fun y => gpost c (θ y) z t o) x := by
  simp only [gpost]
  exact d_net H.act H.par.γ H.par.Apost H.par.Bpost H.par.bpost (d_c3 H t) o

private lemma d_hbar4 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar4 c (θ y) z t r) x := by
  simp only [hbar4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (((H.par.ra 4).fun_mul (d_c3 H t r)).fun_add
    ((d_gpost H t _).fun_mul (d_x0 H.par H.eps t r))).fun_add
    ((d_gpost H t _).fun_mul (d_ngram H.par t r))

private lemma d_h4 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => h4 c (θ y) z t r) x := by
  simp only [h4]
  exact d_mlpStep H.par H.eps 4 (H.par.rm 4) (H.par.pm 4) (d_hbar4 H) t r

private lemma d_hbar5 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar5 c (θ y) z t r) x := by
  have hh4 := d_h4 H
  simp only [hbar5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((((H.par.ra 5).fun_mul (hh4 t r)).fun_add
    (d_attnPaired H.eps H.par.a5 (H.par.a5.s1.fun_mul (H.par.pa 5)) (d_normS H.eps hh4)
      (fun _ _ _ => differentiableAt_const _) t r)).fun_add
    ((d_gpost H t _).fun_mul (d_x0 H.par H.eps t r))).fun_add
    ((d_gpost H t _).fun_mul (d_ngram H.par t r))

private lemma d_h5 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => h5 c (θ y) z t r) x := by
  simp only [h5]
  exact d_mlpStep H.par H.eps 5 (H.par.rm 5) (H.par.pm 5) (d_hbar5 H) t r

private lemma d_hbar6 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar6 c (θ y) z t r) x := by
  simp only [hbar6, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (d_h5 H t r).fun_add
    (((d_sig H.par.lamK).fun_mul (d_gpost H t _)).fun_mul (d_c3 H t r))

private lemma d_h6 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => h6 c (θ y) z t r) x := by
  simp only [h6]
  exact d_mlpStep H.par H.eps 6 (H.par.rm 6) (H.par.pm 6) (d_hbar6 H) t r

private lemma d_hbar7 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar7 c (θ y) z t r) x := by
  simp only [hbar7, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((H.par.ra 7).fun_mul (d_h6 H t r)).fun_add
    ((d_gpost H t _).fun_mul (d_x0 H.par H.eps t r))

private lemma d_c7 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => c7 c (θ y) z t r) x := by
  simp only [c7, Pi.smul_apply, smul_eq_mul]
  exact (H.par.rm 7).fun_mul (d_hbar7 H t r)

private lemma d_hbar8 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar8 c (θ y) z t r) x := by
  have hc7 := d_c7 H
  have haux : ∀ t i s, DifferentiableAt ℝ (fun y => auxNarrow (gatedVE c ((θ y).Γs 2)
      ((θ y).Γu 2) (c7 c (θ y) z) (rowsOf z (θ y).Ev8)) t i s) x := fun t i s =>
    d_gatedVE H.eps (H.par.Γs 2) (H.par.Γu 2) hc7 (fun t => H.par.Ev8 (z t)) t (i, (0, s))
  simp only [hbar8, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((H.par.ra 8).fun_mul (hc7 t r)).fun_add
    (d_attnNarrow_none H.eps H.par.a8 (H.par.a8.s1.fun_mul (H.par.pa 8)) (d_normS H.eps hc7)
      haux t r)

private lemma d_h8 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => h8 c (θ y) z t r) x := by
  have hn := d_rmsRow H.eps (d_hbar8 H t)
  simp only [h8, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((H.par.rm 8).fun_mul (d_hbar8 H t r)).fun_add ((H.par.pm 8).fun_mul
    ((d_mlp (H.par.Wr 7) (H.par.Ww 7) hn r).fun_add (d_mlp (H.par.Wr 8) (H.par.Ww 8) hn r)))

private lemma d_hbar9 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => hbar9 c (θ y) z t r) x := by
  simp only [hbar9, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((H.par.ra 9).fun_mul (d_h8 H t r)).fun_add
    ((d_gpost H t _).fun_mul (d_ngram H.par t r))

private lemma d_c9 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => c9 c (θ y) z t r) x := by
  simp only [c9]
  exact d_mlpStep H.par H.eps 9 (H.par.rm 9) (H.par.pm 9) (d_hbar9 H) t r

private lemma d_muNet (H : Hyps c θ z x) (t : Fin n) (k : Fin 14) :
    DifferentiableAt ℝ (fun y => muNet c (θ y) z t k) x := by
  simp only [muNet]
  exact d_net H.act (differentiableAt_const _) H.par.Amu H.par.Bmu H.par.bmu (d_c9 H t) k

private lemma d_aux10 (H : Hyps c θ z x) (t : Fin n) (i : Head P) (s : Wide pl) :
    DifferentiableAt ℝ (fun y => aux10 c (θ y) z t i s) x := by
  have hm : DifferentiableAt ℝ
      (fun y => if i.1 = 0 then muNet c (θ y) z t 6 else muNet c (θ y) z t 7) x := by
    by_cases h : i.1 = 0
    · simp only [ite_eq_left h]
      exact d_muNet H t 6
    · simp only [ite_eq_right h]
      exact d_muNet H t 7
  simp only [aux10]
  exact (hm.fun_mul (H.par.Ev10 _ _)).fun_add
    ((((d_muNet H t 0).fun_mul (d_c0 H.par H.eps H.act t _)).fun_add
      ((d_muNet H t 1).fun_mul (d_c7 H t _))).fun_add ((d_muNet H t 2).fun_mul (d_c9 H t _)))

private lemma d_xPrime (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => xPrime c (θ y) z t r) x := by
  simp only [xPrime, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((((d_muNet H t 5).const_add 1).fun_mul (d_c9 H t r)).fun_add
    ((d_muNet H t 3).fun_mul (d_c0 H.par H.eps H.act t r))).fun_add
    ((d_muNet H t 4).fun_mul (d_c7 H t r))

private lemma d_xSecond (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => xSecond c (θ y) z t r) x := by
  simp only [xSecond, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((((d_muNet H t 8).fun_mul (d_xPrime H t r)).fun_add
    ((d_muNet H t 9).fun_mul (d_attnWide_none H.eps H.par.a10 H.par.a10.s1
      (d_normS H.eps (d_c7 H)) (d_aux10 H) (fun t i => d_gpost H t _) t r))).fun_add
    ((d_muNet H t 10).fun_mul (d_c0 H.par H.eps H.act t r))).fun_add
    ((d_muNet H t 11).fun_mul (d_ngram H.par t r))

private lemma d_n10 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => n10 c (θ y) z t r) x := by
  simp only [n10]
  exact d_normS H.eps (d_xSecond H) t r

private lemma d_h10 (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => h10 c (θ y) z t r) x := by
  simp only [h10, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((d_muNet H t 12).fun_mul (d_xSecond H t r)).fun_add
    ((d_muNet H t 13).fun_mul (d_mlp (H.par.Wr 10) (H.par.Ww 10) (d_n10 H t) r))

private lemma d_source (H : Hyps c θ z x) (k : Fin 10) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => source c (θ y) z k t r) x := by
  simp only [source]
  fin_cases k
  exacts [d_c0 H.par H.eps H.act t r, d_c7 H t r, d_c9 H t r, H.par.Ev1 (z t) r, d_c3 H t r,
    H.par.Ev2 (z t) r, H.par.Ev10 (z t) r, H.par.Ev8 (z t) r, d_n10 H t r,
    d_normS H.eps (d_c7 H) t r]

private lemma d_mixWeight (H : Hyps c θ z x) (t : Fin n) (k : Fin 10) (g : Head P × Fin 2) :
    DifferentiableAt ℝ (fun y => mixWeight c (θ y) z t k g) x := by
  simp only [mixWeight]
  exact ((d_dot (d_feats H.act H.par.Anu (d_h10 H t))
    fun f => (H.par.Bnu f k).fun_add (H.par.Δ f k g)).fun_add (H.par.bnu k)).const_mul 0.1

private lemma d_xFinal (H : Hyps c θ z x) (t : Fin n) (r : Chan P pl) :
    DifferentiableAt ℝ (fun y => xFinal c (θ y) z t r) x := by
  simp only [xFinal]
  exact (d_h10 H t r).fun_add
    (d_sum fun k => (d_mixWeight H t k _).fun_mul (d_source H k t r))

private lemma d_forward [Fintype V] (H : Hyps c θ z x) (t : Fin n) (o : V) :
    DifferentiableAt ℝ (fun y => forward c (θ y) z t o) x := by
  simp only [forward]
  exact d_softmaxRow
    (fun o => d_capLogit (d_vecMul (d_rmsRow H.eps (d_xFinal H t)) H.par.D o)) o

end Quantities

/-! ### The parameters in a linear chart -/

section Chart

variable {P pl hid V NB F cs cg : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A function of the parameters that is linear is differentiable in a linear chart of finite
dimension. -/
private lemma d_linear (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (f : Params P pl hid V NB F cs cg → ℝ) (hadd : ∀ θ θ', f (θ + θ') = f θ + f θ')
    (hsmul : ∀ (r : ℝ) θ, f (r • θ) = r • f θ) (x : E) :
    DifferentiableAt ℝ (fun y => f (e y)) x := by
  let g : E →ₗ[ℝ] ℝ :=
    { toFun := fun y => f (e y)
      map_add' := fun y y' => by rw [map_add, hadd]
      map_smul' := fun r y => by rw [map_smul, hsmul, RingHom.id_apply] }
  exact (LinearMap.toContinuousLinearMap g).differentiableAt

/-- The entries of the attention parameters of a layer are differentiable in the chart. -/
private lemma dAttn_chart {hd q v ch : Type*} (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (a : Params P pl hid V NB F cs cg → AttnParams ch hd q v)
    (hadd : ∀ θ θ', a (θ + θ') = a θ + a θ') (hsmul : ∀ (r : ℝ) θ, a (r • θ) = r • a θ) (x : E) :
    DAttn (fun y => a (e y)) x where
  WQ i r s := d_linear e (fun θ => (a θ).WQ i r s) (fun θ θ' => by rw [hadd]; rfl)
    (fun c θ => by rw [hsmul]; rfl) x
  WK i r s := d_linear e (fun θ => (a θ).WK i r s) (fun θ θ' => by rw [hadd]; rfl)
    (fun c θ => by rw [hsmul]; rfl) x
  WV i r s := d_linear e (fun θ => (a θ).WV i r s) (fun θ θ' => by rw [hadd]; rfl)
    (fun c θ => by rw [hsmul]; rfl) x
  WO i r s := d_linear e (fun θ => (a θ).WO i r s) (fun θ θ' => by rw [hadd]; rfl)
    (fun c θ => by rw [hsmul]; rfl) x
  s0 := d_linear e (fun θ => (a θ).s0) (fun θ θ' => by rw [hadd]; rfl)
    (fun c θ => by rw [hsmul]; rfl) x
  s1 := d_linear e (fun θ => (a θ).s1) (fun θ θ' => by rw [hadd]; rfl)
    (fun c θ => by rw [hsmul]; rfl) x

/-- The entries of the parameters are differentiable in the chart. -/
private lemma dParams_chart (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg) (x : E) :
    DParams (fun y => e y) x where
  E v r := d_linear e (fun θ => θ.E v r) (fun _ _ => rfl) (fun _ _ => rfl) x
  D r v := d_linear e (fun θ => θ.D r v) (fun _ _ => rfl) (fun _ _ => rfl) x
  B v r := d_linear e (fun θ => θ.B v r) (fun _ _ => rfl) (fun _ _ => rfl) x
  Ev1 v r := d_linear e (fun θ => θ.Ev1 v r) (fun _ _ => rfl) (fun _ _ => rfl) x
  Ev2 v r := d_linear e (fun θ => θ.Ev2 v r) (fun _ _ => rfl) (fun _ _ => rfl) x
  Ev8 v r := d_linear e (fun θ => θ.Ev8 v r) (fun _ _ => rfl) (fun _ _ => rfl) x
  Ev10 v r := d_linear e (fun θ => θ.Ev10 v r) (fun _ _ => rfl) (fun _ _ => rfl) x
  a0 := dAttn_chart e (fun θ => θ.a0) (fun _ _ => rfl) (fun _ _ => rfl) x
  a1 := dAttn_chart e (fun θ => θ.a1) (fun _ _ => rfl) (fun _ _ => rfl) x
  a2 := dAttn_chart e (fun θ => θ.a2) (fun _ _ => rfl) (fun _ _ => rfl) x
  a3 := dAttn_chart e (fun θ => θ.a3) (fun _ _ => rfl) (fun _ _ => rfl) x
  a5 := dAttn_chart e (fun θ => θ.a5) (fun _ _ => rfl) (fun _ _ => rfl) x
  a8 := dAttn_chart e (fun θ => θ.a8) (fun _ _ => rfl) (fun _ _ => rfl) x
  a10 := dAttn_chart e (fun θ => θ.a10) (fun _ _ => rfl) (fun _ _ => rfl) x
  Wr j r s := d_linear e (fun θ => θ.Wr j r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Ww j r s := d_linear e (fun θ => θ.Ww j r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  ra j := d_linear e (fun θ => θ.ra j) (fun _ _ => rfl) (fun _ _ => rfl) x
  pa j := d_linear e (fun θ => θ.pa j) (fun _ _ => rfl) (fun _ _ => rfl) x
  rm j := d_linear e (fun θ => θ.rm j) (fun _ _ => rfl) (fun _ _ => rfl) x
  pm j := d_linear e (fun θ => θ.pm j) (fun _ _ => rfl) (fun _ _ => rfl) x
  lamS := d_linear e (fun θ => θ.lamS) (fun _ _ => rfl) (fun _ _ => rfl) x
  lamK := d_linear e (fun θ => θ.lamK) (fun _ _ => rfl) (fun _ _ => rfl) x
  ws k := d_linear e (fun θ => θ.ws k) (fun _ _ => rfl) (fun _ _ => rfl) x
  Γs j r s := d_linear e (fun θ => θ.Γs j r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Γu j r s := d_linear e (fun θ => θ.Γu j r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  γ := d_linear e (fun θ => θ.γ) (fun _ _ => rfl) (fun _ _ => rfl) x
  Apre r s := d_linear e (fun θ => θ.Apre r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Bpre r s := d_linear e (fun θ => θ.Bpre r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  bpre s := d_linear e (fun θ => θ.bpre s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Apost r s := d_linear e (fun θ => θ.Apost r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Bpost r s := d_linear e (fun θ => θ.Bpost r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  bpost s := d_linear e (fun θ => θ.bpost s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Amu r s := d_linear e (fun θ => θ.Amu r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Bmu r s := d_linear e (fun θ => θ.Bmu r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  bmu s := d_linear e (fun θ => θ.bmu s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Anu r s := d_linear e (fun θ => θ.Anu r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Bnu r s := d_linear e (fun θ => θ.Bnu r s) (fun _ _ => rfl) (fun _ _ => rfl) x
  bnu s := d_linear e (fun θ => θ.bnu s) (fun _ _ => rfl) (fun _ _ => rfl) x
  Δ f k g := d_linear e (fun θ => θ.Δ f k g) (fun _ _ => rfl) (fun _ _ => rfl) x

end Chart

variable {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F] [Fintype cs] [Fintype cg]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq P] [Fintype NB] in
/-- **Step 10, "Differentiability".** Let `ε > 0`, let the activation of the small nets be
differentiable, and let every value of the layers 1 and 3 have `‖v‖² > 10⁻⁸` at `θ = e x` on
the sequence `z`. Then `θ ↦ F_θ(z)` is differentiable at `θ`. -/
theorem differentiableAt_forward (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg) {n : ℕ}
    (c : Consts n P pl V NB cs cg) (hε : 0 < c.ε) (hact : Differentiable ℝ c.act)
    (z : Fin n → V) (x : E) (hv1 : ValuesAbove1 c (e x) z) (hv3 : ValuesAbove3 c (e x) z) :
    DifferentiableAt ℝ (fun y : E => forward c (e y) z) x := by
  rw [differentiableAt_pi]
  intro t
  rw [differentiableAt_pi]
  intro o
  exact d_forward (θ := fun y => e y) ⟨dParams_chart e x, hε, hact, hv1, hv3⟩ t o

omit [DecidableEq P] [Fintype NB] in
/-- **Step 10, "Differentiability", for finitely many sequences.** -/
theorem differentiableAt_forward_batch (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (c : ∀ k, Consts (n k) P pl V NB cs cg)
    (hε : ∀ k, 0 < (c k).ε) (hact : ∀ k, Differentiable ℝ (c k).act)
    (z : ∀ k, Fin (n k) → V) (x : E)
    (hv1 : ∀ k, ValuesAbove1 (c k) (e x) (z k)) (hv3 : ∀ k, ValuesAbove3 (c k) (e x) (z k)) :
    DifferentiableAt ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) x := by
  rw [differentiableAt_pi]
  intro k
  exact differentiableAt_forward e (c k) (hε k) (hact k) (z k) x (hv1 k) (hv3 k)

/-- If the entries of a row are differentiable at `x` and its squared norm is above the bound of
the maximum at `x`, then it is above this bound near `x`. -/
private lemma eventually_above {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y}
    {ι : Type*} [Fintype ι] {f : Y → ι → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x) (h : (1e-8 : ℝ) < f x ⬝ᵥ f x) :
    ∀ᶠ y in nhds x, (1e-8 : ℝ) < f y ⬝ᵥ f y :=
  (d_dot hf hf).continuousAt.eventually (lt_mem_nhds h)

omit [DecidableEq P] [Fintype V] [Fintype NB] in
/-- **Step 10, the set `U_Z` is open.** Let `ε > 0` and let the activation of the small nets be
differentiable. For finitely many sequences `z_k`, the `θ = e x` at which every value of the
layers 1 and 3 has `‖v‖² > 10⁻⁸` on all `z_k` form an open set. -/
theorem isOpen_valuesAbove (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (c : ∀ k, Consts (n k) P pl V NB cs cg)
    (hε : ∀ k, 0 < (c k).ε) (hact : ∀ k, Differentiable ℝ (c k).act)
    (z : ∀ k, Fin (n k) → V) :
    IsOpen {x : E | ∀ k, ValuesAbove1 (c k) (e x) (z k) ∧ ValuesAbove3 (c k) (e x) (z k)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.eventually_all.mpr fun k => ?_
  have H : Hyps (c k) (fun y => e y) (z k) x :=
    ⟨dParams_chart e x, hε k, hact k, (hx k).1, (hx k).2⟩
  have hh0 := d_h0 (z := z k) H.par H.eps H.act
  refine Filter.Eventually.and ?_ ?_
  · refine Filter.eventually_all.mpr fun t => Filter.eventually_all.mpr fun i => ?_
    exact eventually_above (d_val H.par.a1 (d_normS H.eps hh0) (fun t i s =>
      d_gatedVE H.eps (H.par.Γs 0) (H.par.Γu 0) hh0 (fun t => H.par.Ev1 (z k t)) t
        (i, (0, s))) t i) (H.v1 t i)
  · refine Filter.eventually_all.mpr fun t => Filter.eventually_all.mpr fun i => ?_
    exact eventually_above (d_val H.par.a3 (d_normS H.eps (d_h2 H))
      (fun _ _ _ => differentiableAt_const _) t i) (H.v3 t i)

end NanoRecord
