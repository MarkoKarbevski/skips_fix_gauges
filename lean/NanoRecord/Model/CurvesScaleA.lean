import NanoRecord.Model.Velocity
import NanoRecord.Model.SymmetriesLocal
import NanoRecord.Model.SymmetriesTables
import NanoRecord.Model.SymmetriesLayer10
import NanoRecord.Model.SymmetriesStream

/-!
# The tangent directions of (S2)(c) to (e), (S3) and the lines 1 to 6 of (S5) are velocities

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, the proof of
Step 5. Families that multiply parameters by a number.

Each theorem says, for one formula of Step 5: there is a curve `σ` of parameters with `σ 0 = θ`
whose velocity at `0` is the vector of the formula (`Tan.*`, the summand of `tangentFun`), and
for all `s` near `0` the parameter `σ s` gives the same function as `θ`. Where a statement has a
condition (on the values of a layer, on `b_ν[3]`, on the leading channels that the gates read, or
on the parameter of the family), its docstring names it.
-/

namespace NanoRecord

open Matrix

variable {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]

section Tools

/-- A constant function has every derivative that is zero. -/
private lemma hd_const (a : ℝ) {y : ℝ} (hy : y = 0) : HasDerivAt (fun _ : ℝ => a) y 0 := by
  rw [hy]
  exact hasDerivAt_const _ _

/-- The factor `1 + s x` has the derivative `x` at `0`. -/
private lemma hd_fac (x : ℝ) : HasDerivAt (fun s : ℝ => 1 + s * x) x 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add 1

/-- The factor `(1 + s x)⁻¹` has the derivative `-x` at `0`. -/
private lemma hd_facInv (x : ℝ) : HasDerivAt (fun s : ℝ => (1 + s * x)⁻¹) (-x) 0 := by
  have h := (hd_fac x).fun_inv (by simp)
  simpa using h

private lemma hd_mul (x a : ℝ) {y : ℝ} (hy : y = x * a) :
    HasDerivAt (fun s : ℝ => (1 + s * x) * a) y 0 :=
  hy ▸ (hd_fac x).mul_const a

private lemma hd_mul' (x a : ℝ) {y : ℝ} (hy : y = x * a) :
    HasDerivAt (fun s : ℝ => a * (1 + s * x)) y 0 :=
  (hd_mul x a hy).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private lemma hd_inv (x a : ℝ) {y : ℝ} (hy : y = -x * a) :
    HasDerivAt (fun s : ℝ => (1 + s * x)⁻¹ * a) y 0 :=
  hy ▸ (hd_facInv x).mul_const a

private lemma hd_inv' (x a : ℝ) {y : ℝ} (hy : y = -x * a) :
    HasDerivAt (fun s : ℝ => a * (1 + s * x)⁻¹) y 0 :=
  (hd_inv x a hy).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private lemma ev_ne (x : ℝ) : ∀ᶠ s in nhds (0 : ℝ), 1 + s * x ≠ 0 :=
  (hd_fac x).continuousAt.eventually_ne (by simp)

private lemma ev_pos (x : ℝ) : ∀ᶠ s in nhds (0 : ℝ), 0 < 1 + s * x :=
  (hd_fac x).continuousAt.eventually_const_lt (by simp)

/-- A number that a factor changes if `p` holds, and that is kept if not. -/
private lemma hd_ite (p : Prop) [Decidable p] (x a : ℝ) {y : ℝ}
    (hy : y = (if p then x else 0) * a) :
    HasDerivAt (fun s : ℝ => a * if p then 1 + s * x else 1) y 0 := by
  subst hy
  by_cases hp : p
  · simpa only [ite_eq_left hp] using hd_mul' x a rfl
  · simpa only [ite_eq_right hp, zero_mul] using hasDerivAt_const (0 : ℝ) (a * 1)

private lemma ite_fac (p : Prop) [Decidable p] (x : ℝ) : (if p then 1 + 0 * x else 1) = 1 := by
  rw [zero_mul, add_zero, ite_self]

private lemma single_mul {n : ℕ} (i k : Fin n) (x a : ℝ) :
    (Pi.single i x : Fin n → ℝ) k * a = (if k = i then x else 0) * a := by
  rw [Pi.single_apply]

section Attn

variable {ch hd q v : Type*}

private lemma attn_ext {a b : AttnParams ch hd q v} (h1 : a.WQ = b.WQ) (h2 : a.WK = b.WK)
    (h3 : a.WV = b.WV) (h4 : a.WO = b.WO) (h5 : a.s0 = b.s0) (h6 : a.s1 = b.s1) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private lemma av_const (a : AttnParams ch hd q v) {w : AttnParams ch hd q v} (hw : w = 0) :
    AttnParams.HasVelocity (fun _ : ℝ => a) w := by
  subst hw
  constructor <;> intros <;> exact hasDerivAt_const _ _

private lemma av_scaleS0 (a : AttnParams ch hd q v) (x : ℝ) {w : AttnParams ch hd q v}
    (hw : w = a.dS0 x) :
    AttnParams.HasVelocity (fun s : ℝ => a.scaleS0 (1 + s * x)) w := by
  subst hw
  exact
    { WQ := fun i r t => hd_inv x (a.WQ i r t) rfl
      WK := fun i r t => hd_inv x (a.WK i r t) rfl
      WV := fun i r t => hd_inv x (a.WV i r t) rfl
      WO := fun _ _ _ => hasDerivAt_const _ _
      s0 := hd_mul x a.s0 rfl
      s1 := hasDerivAt_const _ _ }

private lemma av_scaleS1 (a : AttnParams ch hd q v) (x : ℝ) {w : AttnParams ch hd q v}
    (hw : w = a.dS1 x) :
    AttnParams.HasVelocity (fun s : ℝ => a.scaleS1 (1 + s * x)) w := by
  subst hw
  exact
    { WQ := fun _ _ _ => hasDerivAt_const _ _
      WK := fun _ _ _ => hasDerivAt_const _ _
      WV := fun _ _ _ => hasDerivAt_const _ _
      WO := fun i r t => hd_inv x (a.WO i r t) rfl
      s0 := hasDerivAt_const _ _
      s1 := hd_mul x a.s1 rfl }

private lemma av_scaleWO (a : AttnParams ch hd q v) (x : ℝ) {w : AttnParams ch hd q v}
    (hw : w = a.dWO fun _ => x) :
    AttnParams.HasVelocity (fun s : ℝ => a.scaleWO fun _ => 1 + s * x) w := by
  subst hw
  exact
    { WQ := fun _ _ _ => hasDerivAt_const _ _
      WK := fun _ _ _ => hasDerivAt_const _ _
      WV := fun _ _ _ => hasDerivAt_const _ _
      WO := fun i r t => hd_inv x (a.WO i r t) rfl
      s0 := hasDerivAt_const _ _
      s1 := hasDerivAt_const _ _ }

private lemma av_scaleVO [Fintype v] [DecidableEq v] (a : AttnParams ch hd q v) (x : ℝ)
    {w : AttnParams ch hd q v} (hw : w = a.dVO fun _ => x • (1 : Matrix v v ℝ)) :
    AttnParams.HasVelocity (fun s : ℝ => a.scaleVO (1 + s * x)) w := by
  subst hw
  exact
    { WQ := fun _ _ _ => hasDerivAt_const _ _
      WK := fun _ _ _ => hasDerivAt_const _ _
      WV := fun i r t => hd_mul x (a.WV i r t) (by
        change (a.WV i * x • (1 : Matrix v v ℝ)) r t = _
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul])
      WO := fun i r t => hd_inv x (a.WO i r t) (by
        change (-((x • (1 : Matrix v v ℝ)) * a.WO i)) r t = _
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          neg_mul])
      s0 := hasDerivAt_const _ _
      s1 := hasDerivAt_const _ _ }

private lemma scaleS0_one (a : AttnParams ch hd q v) (x : ℝ) :
    a.scaleS0 (1 + 0 * x) = a := by
  unfold AttnParams.scaleS0
  simp only [zero_mul, add_zero, inv_one, one_smul, one_mul]

private lemma scaleS1_one (a : AttnParams ch hd q v) (x : ℝ) :
    a.scaleS1 (1 + 0 * x) = a := by
  unfold AttnParams.scaleS1
  simp only [zero_mul, add_zero, inv_one, one_smul, one_mul]

private lemma scaleWO_one (a : AttnParams ch hd q v) (x : ℝ) :
    (a.scaleWO fun _ => 1 + 0 * x) = a := by
  unfold AttnParams.scaleWO
  simp only [zero_mul, add_zero, inv_one, one_smul]

private lemma scaleVO_one (a : AttnParams ch hd q v) (x : ℝ) :
    a.scaleVO (1 + 0 * x) = a := by
  unfold AttnParams.scaleVO
  simp only [zero_mul, add_zero, inv_one, one_smul]

private lemma scaleVO_one' (a : AttnParams ch hd q v) : a.scaleVO 1 = a := by
  unfold AttnParams.scaleVO
  simp only [inv_one, one_smul]

end Attn

variable {P pl hid V NB F cs cg : Type*}

private lemma params_ext {θ θ' : Params P pl hid V NB F cs cg}
    (hE : θ.E = θ'.E) (hD : θ.D = θ'.D) (hB : θ.B = θ'.B) (hEv1 : θ.Ev1 = θ'.Ev1)
    (hEv2 : θ.Ev2 = θ'.Ev2) (hEv8 : θ.Ev8 = θ'.Ev8) (hEv10 : θ.Ev10 = θ'.Ev10)
    (ha0 : θ.a0 = θ'.a0) (ha1 : θ.a1 = θ'.a1) (ha2 : θ.a2 = θ'.a2) (ha3 : θ.a3 = θ'.a3)
    (ha5 : θ.a5 = θ'.a5) (ha8 : θ.a8 = θ'.a8) (ha10 : θ.a10 = θ'.a10) (hWr : θ.Wr = θ'.Wr)
    (hWw : θ.Ww = θ'.Ww) (hra : θ.ra = θ'.ra) (hpa : θ.pa = θ'.pa) (hrm : θ.rm = θ'.rm)
    (hpm : θ.pm = θ'.pm) (hlamS : θ.lamS = θ'.lamS) (hlamK : θ.lamK = θ'.lamK)
    (hws : θ.ws = θ'.ws) (hΓs : θ.Γs = θ'.Γs) (hΓu : θ.Γu = θ'.Γu) (hγ : θ.γ = θ'.γ)
    (hApre : θ.Apre = θ'.Apre) (hBpre : θ.Bpre = θ'.Bpre) (hbpre : θ.bpre = θ'.bpre)
    (hApost : θ.Apost = θ'.Apost) (hBpost : θ.Bpost = θ'.Bpost) (hbpost : θ.bpost = θ'.bpost)
    (hAmu : θ.Amu = θ'.Amu) (hBmu : θ.Bmu = θ'.Bmu) (hbmu : θ.bmu = θ'.bmu)
    (hAnu : θ.Anu = θ'.Anu) (hBnu : θ.Bnu = θ'.Bnu) (hbnu : θ.bnu = θ'.bnu) (hΔ : θ.Δ = θ'.Δ) :
    θ = θ' := by
  cases θ; cases θ'
  congr

end Tools

/-- The fields of a curve that do not depend on `s`: their velocity is `0`, or `0 + 0`. -/
local macro "vel_const" : tactic => `(tactic| first
  | exact av_const _ rfl
  | exact av_const _ (add_zero _)
  | (intros; exact hd_const _ rfl)
  | (intros; exact hd_const _ (add_zero _)))

/-- The map (S2)(c) for all pairs at once, with the factor `t j` for the pair `j`. -/
private noncomputable def S2cAll (t : P → ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  { θ with
    a2 := { θ.a2 with
      WV := fun i => Matrix.of fun ch e =>
        if e.1 = 1 then t i.2 * θ.a2.WV i ch e else θ.a2.WV i ch e
      WO := fun i => Matrix.of fun e ch =>
        if e.1 = 1 then (t i.2)⁻¹ * θ.a2.WO i e ch else θ.a2.WO i e ch }
    Ev2 := fun v ch => if ch.2.1 = 1 then t ch.1.2 * θ.Ev2 v ch else θ.Ev2 v ch
    Ev1 := fun v ch =>
      if ch.2.1 = 1 then θ.Ev1 v ch + (1 - t ch.1.2) * θ.bnu 5 / θ.bnu 3 * θ.Ev2 v ch
      else θ.Ev1 v ch
    Δ := fun f k g =>
      if k = 5 ∧ g.2 = 1 then
        (θ.Bnu f 5 + θ.Δ f 5 g
          - (1 - t g.1.2) * θ.bnu 5 / θ.bnu 3 * (θ.Bnu f 3 + θ.Δ f 3 g)) / t g.1.2 - θ.Bnu f 5
      else θ.Δ f k g }

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
private lemma S2cAll_one (t : P → ℝ) (ht : ∀ j, t j = 1) (θ : Params P pl hid V NB F cs cg) :
    S2cAll t θ = θ := by
  apply params_ext
  case ha2 =>
    apply attn_ext
    case h3 =>
      funext i ch e
      simp only [S2cAll, ht, one_mul, ite_self, Matrix.of_apply]
    case h4 =>
      funext i e ch
      simp only [S2cAll, ht, inv_one, one_mul, ite_self, Matrix.of_apply]
    all_goals rfl
  case hEv2 =>
    funext v ch
    simp only [S2cAll, ht, one_mul, ite_self]
  case hEv1 =>
    funext v ch
    simp only [S2cAll, ht, sub_self, zero_mul, zero_div, add_zero, ite_self]
  case hΔ =>
    funext f k g
    simp only [S2cAll, ht, sub_self, zero_mul, zero_div, sub_zero, div_one, add_sub_cancel_left]
    split_ifs with h
    · rw [h.1]
    · rfl
  all_goals rfl

omit [Fintype P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
/-- To change one more pair is to apply the map of this pair. -/
private lemma S2cAll_update (t : P → ℝ) (j : P) (hj : t j = 1) (lam : ℝ)
    (θ : Params P pl hid V NB F cs cg) :
    S2cAll (Function.update t j lam) θ = (S2cAll t θ).S2c j lam := by
  apply params_ext
  case ha2 =>
    apply attn_ext
    case h3 =>
      funext i ch e
      simp only [S2cAll, Params.S2c, Matrix.of_apply]
      by_cases he : e.1 = 1 <;> by_cases hi : i.2 = j <;>
        simp [he, hi, hj]
    case h4 =>
      funext i e ch
      simp only [S2cAll, Params.S2c, Matrix.of_apply]
      by_cases he : e.1 = 1 <;> by_cases hi : i.2 = j <;>
        simp [he, hi, hj]
    all_goals rfl
  case hEv2 =>
    funext v ch
    simp only [S2cAll, Params.S2c]
    by_cases he : ch.2.1 = 1 <;> by_cases hi : ch.1.2 = j <;>
      simp [he, hi, hj]
  case hEv1 =>
    funext v ch
    simp only [S2cAll, Params.S2c]
    by_cases he : ch.2.1 = 1 <;> by_cases hi : ch.1.2 = j <;>
      simp [he, hi, hj]
  case hΔ =>
    funext f k g
    simp only [S2cAll, Params.S2c]
    by_cases hk : k = 5 <;> by_cases he : g.2 = 1 <;> by_cases hi : g.1.2 = j <;>
      simp [hk, he, hi, hj]
  all_goals rfl

omit [Fintype pl] in
/-- `blockdiag(0, I)` is a diagonal matrix. -/
private lemma block_diagonal :
    wideBlock (0 : Matrix (Rot pl) (Rot pl) ℝ) 1
      = Matrix.diagonal fun e : Wide pl => if e.1 = 1 then 1 else 0 := by
  ext x y
  obtain ⟨a, r⟩ := x
  obtain ⟨b, r'⟩ := y
  rw [Matrix.diagonal_apply]
  unfold wideBlock
  fin_cases a <;> fin_cases b <;> by_cases h : r = r' <;>
    simp [h, Matrix.one_apply]

/-- Keep the function: one pair after the other. -/
private lemma forward_S2cAll {n : ℕ} (c : Consts n P pl V NB cs cg) (z : Fin n → V)
    (hlead : ∀ k, (c.leadG k).2.1 = 0) (t : P → ℝ) (ht : ∀ j, t j ≠ 0)
    (θ : Params P pl hid V NB F cs cg) (hb : θ.bnu 3 ≠ 0) :
    forward c (S2cAll t θ) z = forward c θ z := by
  have h : ∀ S : Finset P,
      forward c (S2cAll (fun k => if k ∈ S then t k else 1) θ) z = forward c θ z := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [S2cAll_one _ (fun j => ite_eq_right (Finset.notMem_empty j)) θ]
    | insert j S hj ih =>
      have e : (fun k => if k ∈ insert j S then t k else 1)
          = Function.update (fun k => if k ∈ S then t k else 1) j (t j) := by
        funext k
        by_cases hk : k = j
        · subst hk
          rw [Function.update_self, ite_eq_left (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hk]
          simp only [Finset.mem_insert, hk, false_or]
      rw [e, S2cAll_update _ j (ite_eq_right hj)]
      exact (forward_S2c c (S2cAll (fun k => if k ∈ S then t k else 1) θ) z j (ht j) hb
        hlead).trans ih
  have h1 := h Finset.univ
  simpa only [Finset.mem_univ, ite_true] using h1

omit [Fintype P] [DecidableEq P] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs]
  [Fintype cg] in
private lemma S2cAll_vel (θ : Params P pl hid V NB F cs cg) (c2 : P → ℝ) :
    Params.HasVelocity (fun s : ℝ => S2cAll (fun j => 1 + s * c2 j) θ) (Tan.S2c θ c2) := by
  constructor
  case a2_vel =>
    refine
      { WQ := fun _ _ _ => hd_const _ rfl
        WK := fun _ _ _ => hd_const _ rfl
        WV := fun i ch e => ?_
        WO := fun i e ch => ?_
        s0 := hd_const _ rfl
        s1 := hd_const _ rfl }
    · change HasDerivAt (fun s : ℝ =>
          if e.1 = 1 then (1 + s * c2 i.2) * θ.a2.WV i ch e else θ.a2.WV i ch e)
        ((θ.a2.WV i * c2 i.2 • wideBlock (0 : Matrix (Rot pl) (Rot pl) ℝ) 1) ch e) 0
      rw [block_diagonal, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
      by_cases he : e.1 = 1
      · simp only [he, ite_true, mul_one]
        exact hd_mul _ _ rfl
      · simp only [he, ite_false, mul_zero]
        exact hd_const _ rfl
    · change HasDerivAt (fun s : ℝ =>
          if e.1 = 1 then (1 + s * c2 i.2)⁻¹ * θ.a2.WO i e ch else θ.a2.WO i e ch)
        ((-(c2 i.2 • wideBlock (0 : Matrix (Rot pl) (Rot pl) ℝ) 1 * θ.a2.WO i)) e ch) 0
      rw [block_diagonal, Matrix.neg_apply, Matrix.smul_mul, Matrix.smul_apply,
        Matrix.diagonal_mul, smul_eq_mul]
      by_cases he : e.1 = 1
      · simp only [he, ite_true, one_mul]
        exact hd_inv _ _ (neg_mul _ _).symm
      · simp only [he, ite_false, zero_mul, mul_zero, neg_zero]
        exact hd_const _ rfl
  case Ev2_vel =>
    intro v ch
    simp only [S2cAll, Tan.S2c]
    by_cases he : ch.2.1 = 1
    · simp only [he, ite_true]
      exact hd_mul _ _ rfl
    · simp only [he, ite_false]
      exact hd_const _ rfl
  case Ev1_vel =>
    intro v ch
    simp only [S2cAll, Tan.S2c]
    by_cases he : ch.2.1 = 1
    · simp only [he, ite_true]
      refine ((((((hd_fac (c2 ch.1.2)).const_sub 1).mul_const (θ.bnu 5)).div_const
        (θ.bnu 3)).mul_const (θ.Ev2 v ch)).const_add (θ.Ev1 v ch)).congr_deriv ?_
      ring
    · simp only [he, ite_false]
      exact hd_const _ rfl
  case Δ_vel =>
    intro f k g
    simp only [S2cAll, Tan.S2c]
    by_cases he : k = 5 ∧ g.2 = 1
    · simp only [he, and_self, ite_true]
      have h1 := (((((hd_fac (c2 g.1.2)).const_sub 1).mul_const (θ.bnu 5)).div_const
        (θ.bnu 3)).mul_const (θ.Bnu f 3 + θ.Δ f 3 g)).const_sub (θ.Bnu f 5 + θ.Δ f 5 g)
      refine ((h1.fun_div (hd_fac (c2 g.1.2)) (by simp)).sub_const (θ.Bnu f 5)).congr_deriv ?_
      simp only [zero_mul, add_zero, sub_self, zero_div, sub_zero, mul_one, one_pow, div_one]
      ring
    · simp only [he, ite_false]
      exact hd_const _ rfl
  all_goals vel_const

/-- **Step 5, (S2)(c), with `Π = blockdiag(0, I)` and `ρ = b_ν[5] / b_ν[3]`.** For `b_ν[3] ≠ 0`
the summand is the velocity of a curve of parameters through `θ` that keep the function, where the
gates read leading channels in first groups. -/
theorem velocity_S2c (θ : Params P pl hid V NB F cs cg)
    (c2 : P → ℝ)
    (hb : θ.bnu 3 ≠ 0) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S2c θ c2) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        (∀ k, (c.leadG k).2.1 = 0) →
          forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => S2cAll (fun j => 1 + s * c2 j) θ, ?_, ?_, ?_⟩
  · exact S2cAll_one _ (fun j => by rw [zero_mul, add_zero]) θ
  · exact S2cAll_vel θ c2
  · have h : ∀ᶠ s in nhds (0 : ℝ), ∀ j, 1 + s * c2 j ≠ 0 :=
      Filter.eventually_all.2 fun j => ev_ne (c2 j)
    filter_upwards [h] with s hs n c z hlead
    exact forward_S2cAll c z hlead _ hs θ hb

/-- (S2)(d) for the layer 1, as one map. -/
private noncomputable def step1 (κ : ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  Params.scaleNu
    { θ with
      Ev1 := fun v => κ • θ.Ev1 v
      Γu := Function.update θ.Γu 0 (κ⁻¹ • θ.Γu 0)
      a1 := θ.a1.scaleVO κ }
    fun k => if k = 3 then κ⁻¹ else 1

/-- (S2)(d) for the layer 2, as one map. -/
private noncomputable def step2 (κ : ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  Params.scaleNu
    { θ with
      Ev2 := fun v => κ • θ.Ev2 v
      Γu := Function.update θ.Γu 1 (κ⁻¹ • θ.Γu 1)
      a2 := θ.a2.scaleVO κ }
    fun k => if k = 5 then κ⁻¹ else 1

/-- (S2)(d) for the layer 8, as one map. -/
private noncomputable def step8 (κ : ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  Params.scaleNu
    { θ with
      Ev8 := fun v => κ • θ.Ev8 v
      Γu := Function.update θ.Γu 2 (κ⁻¹ • θ.Γu 2)
      a8 := θ.a8.scaleVO κ }
    fun k => if k = 7 then κ⁻¹ else 1

/-- (S2)(d) for the three layers at once, with the factors `t 0`, `t 1`, `t 2`. -/
private noncomputable def stepAll (t : Fin 3 → ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  { θ with
    Ev1 := fun v => t 0 • θ.Ev1 v
    Ev2 := fun v => t 1 • θ.Ev2 v
    Ev8 := fun v => t 2 • θ.Ev8 v
    Γu := fun r => (t r)⁻¹ • θ.Γu r
    a1 := θ.a1.scaleVO (t 0)
    a2 := θ.a2.scaleVO (t 1)
    a8 := θ.a8.scaleVO (t 2)
    Bnu := fun f k => θ.Bnu f k *
      if k = 3 then (t 0)⁻¹ else if k = 5 then (t 1)⁻¹ else if k = 7 then (t 2)⁻¹ else 1
    bnu := fun k => θ.bnu k *
      if k = 3 then (t 0)⁻¹ else if k = 5 then (t 1)⁻¹ else if k = 7 then (t 2)⁻¹ else 1
    Δ := fun f k g => θ.Δ f k g *
      if k = 3 then (t 0)⁻¹ else if k = 5 then (t 1)⁻¹ else if k = 7 then (t 2)⁻¹ else 1 }

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
private lemma stepAll_eq (t : Fin 3 → ℝ) (θ : Params P pl hid V NB F cs cg) :
    stepAll t θ = step8 (t 2) (step2 (t 1) (step1 (t 0) θ)) := by
  have hk : ∀ k : Fin 10,
      (if k = 3 then (t 0)⁻¹ else if k = 5 then (t 1)⁻¹ else if k = 7 then (t 2)⁻¹ else 1)
        = (if k = 3 then (t 0)⁻¹ else 1) * (if k = 5 then (t 1)⁻¹ else 1)
          * (if k = 7 then (t 2)⁻¹ else 1) := by
    intro k
    fin_cases k <;> simp
  apply params_ext
  case hΓu =>
    simp only [stepAll, step1, step2, step8, Params.scaleNu]
    funext r
    fin_cases r <;> simp [Function.update]
  case hBnu =>
    simp only [stepAll, step1, step2, step8, Params.scaleNu, hk]
    funext f k
    ring
  case hbnu =>
    simp only [stepAll, step1, step2, step8, Params.scaleNu, hk]
    funext k
    ring
  case hΔ =>
    simp only [stepAll, step1, step2, step8, Params.scaleNu, hk]
    funext f k g
    ring
  all_goals simp only [stepAll, step1, step2, step8, Params.scaleNu]

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
private lemma stepAll_one (d : Fin 3 → ℝ) (θ : Params P pl hid V NB F cs cg) :
    stepAll (fun r => 1 + 0 * d r) θ = θ := by
  apply params_ext <;>
    simp only [stepAll, zero_mul, add_zero, inv_one, one_smul, ite_self, mul_one]
  all_goals first
    | rfl
    | exact scaleVO_one' _

omit [Fintype P] [DecidableEq P] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
private lemma stepAll_vel (d : Fin 3 → ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params.HasVelocity (fun s : ℝ => stepAll (fun r => 1 + s * d r) θ) (Tan.S2d θ d) := by
  have hk : ∀ (k : Fin 10) (a : ℝ), HasDerivAt (fun s : ℝ => a *
      if k = 3 then (1 + s * d 0)⁻¹ else if k = 5 then (1 + s * d 1)⁻¹
        else if k = 7 then (1 + s * d 2)⁻¹ else 1)
      (0 + (if k = 3 then -(d 0) else if k = 5 then -(d 1)
        else if k = 7 then -(d 2) else 0) * a) 0 := by
    intro k a
    rw [zero_add]
    split_ifs
    · exact hd_inv' _ _ rfl
    · exact hd_inv' _ _ rfl
    · exact hd_inv' _ _ rfl
    · exact hd_const _ (zero_mul _)
  constructor
  case Ev1_vel => exact fun v ch => hd_mul (d 0) (θ.Ev1 v ch) (add_zero _)
  case Ev2_vel => exact fun v ch => hd_mul (d 1) (θ.Ev2 v ch) (add_zero _)
  case Ev8_vel => exact fun v ch => hd_mul (d 2) (θ.Ev8 v ch) (add_zero _)
  case Γu_vel => exact fun r k i => hd_inv (d r) (θ.Γu r k i) (add_zero _)
  case a1_vel => exact av_scaleVO _ _ (add_zero _)
  case a2_vel => exact av_scaleVO _ _ (add_zero _)
  case a8_vel => exact av_scaleVO _ _ (add_zero _)
  case Bnu_vel => exact fun f k => hk k (θ.Bnu f k)
  case bnu_vel => exact fun k => hk k (θ.bnu k)
  case Δ_vel => exact fun f k g => hk k (θ.Δ f k g)
  all_goals vel_const

omit [DecidableEq P] in
private lemma forward_step28 {n : ℕ} (c : Consts n P pl V NB cs cg) (z : Fin n → V)
    (t : Fin 3 → ℝ) (h1 : t 1 ≠ 0) (h2 : t 2 ≠ 0) (θ : Params P pl hid V NB F cs cg) :
    forward c (stepAll t θ) z = forward c (step1 (t 0) θ) z := by
  rw [stepAll_eq]
  exact (forward_S2d_layer8 c _ z h2).trans (forward_S2d_layer2 c _ z h1)

omit [DecidableEq P] [Fintype V] in
/-- The values of layer 1 at the image of `θ` under the map (S2)(d) of layer 1. -/
private lemma val_step1 {n : ℕ} (c : Consts n P pl V NB cs cg) (z : Fin n → V)
    {κ : ℝ} (hκ : κ ≠ 0) (θ : Params P pl hid V NB F cs cg) (t : Fin n) (i : Head P) :
    (step1 κ θ).a1.val (normS c (h0 c (step1 κ θ) z))
      (auxNarrow (gatedVE c ((step1 κ θ).Γs 0) ((step1 κ θ).Γu 0) (h0 c (step1 κ θ) z)
        (rowsOf z (step1 κ θ).Ev1))) t i
    = κ • θ.a1.val (normS c (h0 c θ z))
      (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1))) t i := by
  have hh : h0 c (step1 κ θ) z = h0 c θ z := by
    unfold h0 hbar0 mlpStep c0 gpre x0 ngram
    simp only [step1, Params.scaleNu]
  rw [hh]
  have hg : gatedVE c (θ.Γs 0) (κ⁻¹ • θ.Γu 0) (h0 c θ z) (rowsOf z fun v => κ • θ.Ev1 v)
      = fun t => κ • gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1) t :=
    funext fun t => gatedVE_smul c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1) hκ t
  simp only [step1, Params.scaleNu, Function.update_self]
  rw [hg]
  unfold AttnParams.val AttnParams.scaleVO
  dsimp only
  rw [Matrix.vecMul_smul, smul_add, smul_comm]
  rfl

omit [DecidableEq P] in
/-- **Step 5, (S2)(d), for the layers 1, 2, 8 with the sources 3, 5, 7.** The summand is the
velocity of a curve of parameters through `θ`, and on every sequence on which every value of
layer 1 has `‖v‖² > 10⁻⁸` at `θ`, the parameters of the curve near `θ` keep the function. The
curve is the same for all sequences; how near depends on the sequence. -/
theorem velocity_S2d (θ : Params P pl hid V NB F cs cg)
    (d : Fin 3 → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S2d θ d) ∧
      ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V), ValuesAbove1 c θ z →
        ∀ᶠ s in nhds (0 : ℝ), forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => stepAll (fun r => 1 + s * d r) θ, stepAll_one d θ, stepAll_vel d θ, ?_⟩
  intro n c z hv
  have hA : ∀ᶠ s in nhds (0 : ℝ), ValuesAbove1 c (step1 (1 + s * d 0) θ) z := by
    have h : ∀ᶠ s in nhds (0 : ℝ), ∀ t i, (1e-8 : ℝ) < (1 + s * d 0) * ((1 + s * d 0) *
        (θ.a1.val (normS c (h0 c θ z))
          (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1))) t i ⬝ᵥ
        θ.a1.val (normS c (h0 c θ z))
          (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1))) t i)) := by
      refine Filter.eventually_all.2 fun t => Filter.eventually_all.2 fun i => ?_
      have hf := (hd_fac (d 0)).continuousAt
      refine (hf.mul (hf.mul continuousAt_const)).eventually_const_lt ?_
      change (1e-8 : ℝ) < (1 + 0 * d 0) * ((1 + 0 * d 0) * _)
      rw [zero_mul, add_zero, one_mul, one_mul]
      exact hv t i
    filter_upwards [h, ev_ne (d 0)] with s hs hne t i
    rw [val_step1 c z hne, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact hs t i
  filter_upwards [ev_ne (d 0), ev_ne (d 1), ev_ne (d 2), hA] with s h0' h1 h2 hs
  exact (forward_step28 c z _ h1 h2 θ).trans (forward_S2d_layer1 c θ z h0' hv hs)

omit [DecidableEq P] in
/-- **Step 5, (S2)(d), for the layers 1, 2, 8 with the sources 3, 5, 7.** The summand is the
velocity of a curve of parameters through `θ` that keep the function, for the layers 2 and 8, with
no condition. -/
theorem velocity_S2d_layers28 (θ : Params P pl hid V NB F cs cg)
    (d : Fin 3 → ℝ)
    (h0 : d 0 = 0) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S2d θ d) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => stepAll (fun r => 1 + s * d r) θ, stepAll_one d θ, stepAll_vel d θ, ?_⟩
  filter_upwards [ev_ne (d 1), ev_ne (d 2)] with s h1 h2 n c z
  rw [forward_step28 c z _ h1 h2, h0]
  refine congrArg (fun θ' => forward c θ' z) ?_
  apply params_ext <;>
    simp only [step1, Params.scaleNu, mul_zero, add_zero, inv_one, one_smul, ite_self, mul_one,
      Function.update_eq_self]
  all_goals first
    | rfl
    | exact scaleVO_one' _

omit [DecidableEq P] in
/-- **Step 5, (S2)(e).** The summand is the velocity of a curve of parameters through `θ` that
keep the function. -/
theorem velocity_S2e (θ : Params P pl hid V NB F cs cg)
    (e : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S2e θ e) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  classical
  refine ⟨fun s => Params.scaleMu { θ with a10 := θ.a10.scaleVO (1 + s * e) }
    fun k => if k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)) then 1 + s * e else 1, ?_, ?_, ?_⟩
  · apply params_ext <;> first
      | rfl
      | exact scaleVO_one _ _
      | exact funext fun _ => by simp only [Params.scaleMu, ite_fac, mul_one]
  · constructor
    case a10_vel => exact av_scaleVO _ _ (add_zero _)
    case Bmu_vel => exact fun a k => hd_ite _ e (θ.Bmu a k) (zero_add _)
    case bmu_vel => exact fun k => hd_ite _ e (θ.bmu k) (zero_add _)
    all_goals vel_const
  · filter_upwards [ev_ne e] with s hs n c z
    exact forward_S2e c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S3).** The summand is the velocity of a curve of parameters through `θ` that keep
the function. -/
theorem velocity_S3 (θ : Params P pl hid V NB F cs cg)
    (u : Fin 11 → hid → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S3 θ u) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s =>
    { θ with
      Wr := fun j => Matrix.of fun ch i => θ.Wr j ch i * (1 + s * u j i)
      Ww := fun j => Matrix.of fun i ch => θ.Ww j i ch / (1 + s * u j i) ^ 2 }, ?_, ?_, ?_⟩
  · apply params_ext
    case hWr =>
      funext j ch i
      change θ.Wr j ch i * (1 + 0 * u j i) = θ.Wr j ch i
      rw [zero_mul, add_zero, mul_one]
    case hWw =>
      funext j i ch
      change θ.Ww j i ch / (1 + 0 * u j i) ^ 2 = θ.Ww j i ch
      rw [zero_mul, add_zero, one_pow, div_one]
    all_goals rfl
  · constructor
    case Wr_vel => exact fun j ch i => hd_mul' (u j i) (θ.Wr j ch i) rfl
    case Ww_vel =>
      intro j i ch
      have h := ((hd_fac (u j i)).fun_pow 2).fun_inv (by simp)
      refine ((h.const_mul (θ.Ww j i ch)).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => div_eq_mul_inv _ _)
      change _ = -2 * u j i * θ.Ww j i ch
      simp
      ring
    all_goals vel_const
  · have h : ∀ᶠ s in nhds (0 : ℝ), ∀ j i, 0 < 1 + s * u j i :=
      Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => ev_pos (u j i)
    filter_upwards [h] with s hs n c z
    exact forward_S3 c θ z (fun j i => 1 + s * u j i) hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 1.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L1 (θ : Params P pl hid V NB F cs cg)
    (g1 : AttLayer → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L1 θ g1) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s =>
    { θ with
      a0 := AttnParams.scaleS0 (1 + s * g1 .l0) θ.a0
      a1 := AttnParams.scaleS0 (1 + s * g1 .l1) θ.a1
      a2 := AttnParams.scaleS0 (1 + s * g1 .l2) θ.a2
      a3 := AttnParams.scaleS0 (1 + s * g1 .l3) θ.a3
      a5 := AttnParams.scaleS0 (1 + s * g1 .l5) θ.a5
      a8 := AttnParams.scaleS0 (1 + s * g1 .l8) θ.a8
      a10 := AttnParams.scaleS0 (1 + s * g1 .l10) θ.a10 }, ?_, ?_, ?_⟩
  · apply params_ext
    case ha0 => exact scaleS0_one _ _
    case ha1 => exact scaleS0_one _ _
    case ha2 => exact scaleS0_one _ _
    case ha3 => exact scaleS0_one _ _
    case ha5 => exact scaleS0_one _ _
    case ha8 => exact scaleS0_one _ _
    case ha10 => exact scaleS0_one _ _
    all_goals rfl
  · constructor
    case a0_vel => exact av_scaleS0 _ _ rfl
    case a1_vel => exact av_scaleS0 _ _ rfl
    case a2_vel => exact av_scaleS0 _ _ rfl
    case a3_vel => exact av_scaleS0 _ _ rfl
    case a5_vel => exact av_scaleS0 _ _ rfl
    case a8_vel => exact av_scaleS0 _ _ rfl
    case a10_vel => exact av_scaleS0 _ _ rfl
    all_goals vel_const
  · have h : ∀ᶠ s in nhds (0 : ℝ), ∀ ℓ, 1 + s * g1 ℓ ≠ 0 :=
      Filter.eventually_all.2 fun ℓ => ev_ne (g1 ℓ)
    filter_upwards [h] with s hs n c z
    have e : ∀ (t : AttLayer → ℝ),
        { θ with
          a0 := AttnParams.scaleS0 (t .l0) θ.a0
          a1 := AttnParams.scaleS0 (t .l1) θ.a1
          a2 := AttnParams.scaleS0 (t .l2) θ.a2
          a3 := AttnParams.scaleS0 (t .l3) θ.a3
          a5 := AttnParams.scaleS0 (t .l5) θ.a5
          a8 := AttnParams.scaleS0 (t .l8) θ.a8
          a10 := AttnParams.scaleS0 (t .l10) θ.a10 }
        = (((((((θ.mapAttn .l0 (AttnParams.scaleS0 (t .l0))).mapAttn
          .l1 (AttnParams.scaleS0 (t .l1))).mapAttn .l2 (AttnParams.scaleS0 (t .l2))).mapAttn
          .l3 (AttnParams.scaleS0 (t .l3))).mapAttn .l5 (AttnParams.scaleS0 (t .l5))).mapAttn
          .l8 (AttnParams.scaleS0 (t .l8))).mapAttn .l10 (AttnParams.scaleS0 (t .l10))) :=
      fun t => by simp only [Params.mapAttn]
    rw [e fun ℓ => 1 + s * g1 ℓ, forward_S5_line1 c _ z .l10 (hs _),
      forward_S5_line1 c _ z .l8 (hs _),
      forward_S5_line1 c _ z .l5 (hs _),
      forward_S5_line1 c _ z .l3 (hs _),
      forward_S5_line1 c _ z .l2 (hs _),
      forward_S5_line1 c _ z .l1 (hs _),
      forward_S5_line1 c _ z .l0 (hs _)]

omit [DecidableEq P] in
/-- **Step 5, (S5), line 2.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L2 (θ : Params P pl hid V NB F cs cg)
    (g2 : AttLayer → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L2 θ g2) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s =>
    { θ with
      a0 := AttnParams.scaleS1 (1 + s * g2 .l0) θ.a0
      a1 := AttnParams.scaleS1 (1 + s * g2 .l1) θ.a1
      a2 := AttnParams.scaleS1 (1 + s * g2 .l2) θ.a2
      a3 := AttnParams.scaleS1 (1 + s * g2 .l3) θ.a3
      a5 := AttnParams.scaleS1 (1 + s * g2 .l5) θ.a5
      a8 := AttnParams.scaleS1 (1 + s * g2 .l8) θ.a8
      a10 := AttnParams.scaleS1 (1 + s * g2 .l10) θ.a10 }, ?_, ?_, ?_⟩
  · apply params_ext
    case ha0 => exact scaleS1_one _ _
    case ha1 => exact scaleS1_one _ _
    case ha2 => exact scaleS1_one _ _
    case ha3 => exact scaleS1_one _ _
    case ha5 => exact scaleS1_one _ _
    case ha8 => exact scaleS1_one _ _
    case ha10 => exact scaleS1_one _ _
    all_goals rfl
  · constructor
    case a0_vel => exact av_scaleS1 _ _ rfl
    case a1_vel => exact av_scaleS1 _ _ rfl
    case a2_vel => exact av_scaleS1 _ _ rfl
    case a3_vel => exact av_scaleS1 _ _ rfl
    case a5_vel => exact av_scaleS1 _ _ rfl
    case a8_vel => exact av_scaleS1 _ _ rfl
    case a10_vel => exact av_scaleS1 _ _ rfl
    all_goals vel_const
  · have h : ∀ᶠ s in nhds (0 : ℝ), ∀ ℓ, 1 + s * g2 ℓ ≠ 0 :=
      Filter.eventually_all.2 fun ℓ => ev_ne (g2 ℓ)
    filter_upwards [h] with s hs n c z
    have e : ∀ (t : AttLayer → ℝ),
        { θ with
          a0 := AttnParams.scaleS1 (t .l0) θ.a0
          a1 := AttnParams.scaleS1 (t .l1) θ.a1
          a2 := AttnParams.scaleS1 (t .l2) θ.a2
          a3 := AttnParams.scaleS1 (t .l3) θ.a3
          a5 := AttnParams.scaleS1 (t .l5) θ.a5
          a8 := AttnParams.scaleS1 (t .l8) θ.a8
          a10 := AttnParams.scaleS1 (t .l10) θ.a10 }
        = (((((((θ.mapAttn .l0 (AttnParams.scaleS1 (t .l0))).mapAttn
          .l1 (AttnParams.scaleS1 (t .l1))).mapAttn .l2 (AttnParams.scaleS1 (t .l2))).mapAttn
          .l3 (AttnParams.scaleS1 (t .l3))).mapAttn .l5 (AttnParams.scaleS1 (t .l5))).mapAttn
          .l8 (AttnParams.scaleS1 (t .l8))).mapAttn .l10 (AttnParams.scaleS1 (t .l10))) :=
      fun t => by simp only [Params.mapAttn]
    rw [e fun ℓ => 1 + s * g2 ℓ, forward_S5_line2 c _ z .l10 (hs _),
      forward_S5_line2 c _ z .l8 (hs _),
      forward_S5_line2 c _ z .l5 (hs _),
      forward_S5_line2 c _ z .l3 (hs _),
      forward_S5_line2 c _ z .l2 (hs _),
      forward_S5_line2 c _ z .l1 (hs _),
      forward_S5_line2 c _ z .l0 (hs _)]

/-- Line 3 of (S5) for the layer `ℓ`, as one map. -/
private noncomputable def stepL3 (ℓ : AttLayer) (κ : ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  { θ.mapAttn ℓ (AttnParams.scaleWO fun _ => κ) with
    pa := Function.update θ.pa ℓ.idx (κ * θ.pa ℓ.idx) }

omit [DecidableEq P] in
/-- **Step 5, (S5), line 3.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L3 (θ : Params P pl hid V NB F cs cg)
    (g3 : {ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L3 θ g3) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  let c3 : Fin 11 → ℝ := fun ℓ =>
    if h : ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then g3 ⟨ℓ, h⟩ else 0
  have h0 : ∀ ℓ, ℓ ∉ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) → c3 ℓ = 0 :=
    fun ℓ hℓ => dite_eq_right hℓ
  refine ⟨fun s =>
    { θ with
      pa := fun ℓ => (1 + s * c3 ℓ) * θ.pa ℓ
      a0 := AttnParams.scaleWO (fun _ => 1 + s * c3 0) θ.a0
      a1 := AttnParams.scaleWO (fun _ => 1 + s * c3 1) θ.a1
      a2 := AttnParams.scaleWO (fun _ => 1 + s * c3 2) θ.a2
      a3 := AttnParams.scaleWO (fun _ => 1 + s * c3 3) θ.a3
      a5 := AttnParams.scaleWO (fun _ => 1 + s * c3 5) θ.a5
      a8 := AttnParams.scaleWO (fun _ => 1 + s * c3 8) θ.a8 }, ?_, ?_, ?_⟩
  · apply params_ext
    case hpa =>
      funext ℓ
      change (1 + 0 * c3 ℓ) * θ.pa ℓ = θ.pa ℓ
      rw [zero_mul, add_zero, one_mul]
    case ha0 => exact scaleWO_one _ _
    case ha1 => exact scaleWO_one _ _
    case ha2 => exact scaleWO_one _ _
    case ha3 => exact scaleWO_one _ _
    case ha5 => exact scaleWO_one _ _
    case ha8 => exact scaleWO_one _ _
    all_goals rfl
  · constructor
    case pa_vel => exact fun ℓ => hd_mul (c3 ℓ) (θ.pa ℓ) rfl
    case a0_vel => exact av_scaleWO _ _ rfl
    case a1_vel => exact av_scaleWO _ _ rfl
    case a2_vel => exact av_scaleWO _ _ rfl
    case a3_vel => exact av_scaleWO _ _ rfl
    case a5_vel => exact av_scaleWO _ _ rfl
    case a8_vel => exact av_scaleWO _ _ rfl
    all_goals vel_const
  · have h : ∀ᶠ s in nhds (0 : ℝ), ∀ ℓ, 1 + s * c3 ℓ ≠ 0 :=
      Filter.eventually_all.2 fun ℓ => ev_ne (c3 ℓ)
    filter_upwards [h] with s hs n c z
    have hstep : ∀ (θ' : Params P pl hid V NB F cs cg) (ℓ : AttLayer), ℓ ≠ .l10 →
        forward c (stepL3 ℓ (1 + s * c3 ℓ.idx) θ') z = forward c θ' z :=
      fun θ' ℓ hℓ => forward_S5_line3 c θ' z ℓ hℓ (hs _)
    have e : ∀ t : Fin 11 → ℝ, (∀ ℓ, ℓ ∉ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) → t ℓ = 1) →
        { θ with
          pa := fun ℓ => t ℓ * θ.pa ℓ
          a0 := AttnParams.scaleWO (fun _ => t 0) θ.a0
          a1 := AttnParams.scaleWO (fun _ => t 1) θ.a1
          a2 := AttnParams.scaleWO (fun _ => t 2) θ.a2
          a3 := AttnParams.scaleWO (fun _ => t 3) θ.a3
          a5 := AttnParams.scaleWO (fun _ => t 5) θ.a5
          a8 := AttnParams.scaleWO (fun _ => t 8) θ.a8 }
        = stepL3 .l8 (t 8) (stepL3 .l5 (t 5) (stepL3 .l3 (t 3) (stepL3 .l2 (t 2)
          (stepL3 .l1 (t 1) (stepL3 .l0 (t 0) θ))))) := by
      intro t ht
      have h4 := ht 4 (by decide)
      have h6 := ht 6 (by decide)
      have h7 := ht 7 (by decide)
      have h9 := ht 9 (by decide)
      have h10 := ht 10 (by decide)
      apply params_ext
      case hpa =>
        simp only [stepL3, Params.mapAttn, AttLayer.idx]
        funext ℓ
        fin_cases ℓ <;> simp [Function.update, h4, h6, h7, h9, h10]
      all_goals simp only [stepL3, Params.mapAttn]
    refine (congrArg (fun θ' => forward c θ' z) (e (fun ℓ => 1 + s * c3 ℓ) fun ℓ hℓ => ?_)).trans ?_
    · rw [h0 ℓ hℓ, mul_zero, add_zero]
    · exact (hstep _ .l8 (by decide)).trans <| (hstep _ .l5 (by decide)).trans <|
        (hstep _ .l3 (by decide)).trans <| (hstep _ .l2 (by decide)).trans <|
        (hstep _ .l1 (by decide)).trans <| hstep _ .l0 (by decide)

omit [DecidableEq P] in
/-- **Step 5, (S5), line 4.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L4 (θ : Params P pl hid V NB F cs cg)
    (g4 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L4 θ g4) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => Params.scaleMu
    { θ with a10 := AttnParams.scaleWO (fun _ => 1 + s * g4) θ.a10 }
    fun k => if k = 9 then 1 + s * g4 else 1, ?_, ?_, ?_⟩
  · apply params_ext <;> first
      | rfl
      | exact scaleWO_one _ _
      | exact funext fun _ => by simp only [Params.scaleMu, ite_fac, mul_one]
  · constructor
    case a10_vel => exact av_scaleWO _ _ (zero_add _)
    case Bmu_vel =>
      exact fun a k => hd_ite _ g4 (θ.Bmu a k) ((add_zero _).trans (single_mul _ _ _ _))
    case bmu_vel =>
      exact fun k => hd_ite _ g4 (θ.bmu k) ((add_zero _).trans (single_mul _ _ _ _))
    all_goals vel_const
  · filter_upwards [ev_ne g4] with s hs n c z
    exact forward_S5_line4 c θ z hs

/-- Line 5 of (S5) for one MLP with its own gain, as one map. -/
private noncomputable def stepL5 (ℓ : Fin 11) (κ : ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  { θ with
    pm := Function.update θ.pm ℓ (κ * θ.pm ℓ)
    Ww := Function.update θ.Ww ℓ (κ⁻¹ • θ.Ww ℓ) }

/-- Line 5 of (S5) for the layer 8, as one map. -/
private noncomputable def stepL5' (κ : ℝ) (θ : Params P pl hid V NB F cs cg) :
    Params P pl hid V NB F cs cg :=
  { θ with
    pm := Function.update θ.pm 8 (κ * θ.pm 8)
    Ww := Function.update (Function.update θ.Ww 7 (κ⁻¹ • θ.Ww 7)) 8 (κ⁻¹ • θ.Ww 8) }

omit [DecidableEq P] in
/-- **Step 5, (S5), line 5.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L5 (θ : Params P pl hid V NB F cs cg)
    (g5 : {ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L5 θ g5) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  let c5 : Fin 11 → ℝ := fun ℓ => if h : ℓ ≠ 7 ∧ ℓ ≠ 10 then g5 ⟨ℓ, h⟩ else 0
  have h7 : c5 7 = 0 := dite_eq_right (by decide)
  have h10 : c5 10 = 0 := dite_eq_right (by decide)
  refine ⟨fun s =>
    { θ with
      pm := fun ℓ => (1 + s * c5 ℓ) * θ.pm ℓ
      Ww := fun j => (1 + s * c5 (mlpLayer j))⁻¹ • θ.Ww j }, ?_, ?_, ?_⟩
  · apply params_ext
    case hpm =>
      funext ℓ
      change (1 + 0 * c5 ℓ) * θ.pm ℓ = θ.pm ℓ
      rw [zero_mul, add_zero, one_mul]
    case hWw =>
      funext j
      change (1 + 0 * c5 (mlpLayer j))⁻¹ • θ.Ww j = θ.Ww j
      rw [zero_mul, add_zero, inv_one, one_smul]
    all_goals rfl
  · constructor
    case pm_vel => exact fun ℓ => hd_mul (c5 ℓ) (θ.pm ℓ) rfl
    case Ww_vel => exact fun j i ch => hd_inv (c5 (mlpLayer j)) (θ.Ww j i ch) rfl
    all_goals vel_const
  · have h : ∀ᶠ s in nhds (0 : ℝ), ∀ ℓ, 1 + s * c5 ℓ ≠ 0 :=
      Filter.eventually_all.2 fun ℓ => ev_ne (c5 ℓ)
    filter_upwards [h] with s hs n c z
    have hstep : ∀ (θ' : Params P pl hid V NB F cs cg) (ℓ : Fin 11), (ℓ : ℕ) ≤ 6 →
        forward c (stepL5 ℓ (1 + s * c5 ℓ) θ') z = forward c θ' z :=
      fun θ' ℓ hℓ => forward_S5_line5 c θ' z ℓ hℓ (hs _)
    have h8 : ∀ θ' : Params P pl hid V NB F cs cg,
        forward c (stepL5' (1 + s * c5 8) θ') z = forward c θ' z :=
      fun θ' => forward_S5_line5_layer8 c θ' z (hs _)
    have h9 : ∀ θ' : Params P pl hid V NB F cs cg,
        forward c (stepL5 9 (1 + s * c5 9) θ') z = forward c θ' z :=
      fun θ' => forward_S5_line5_layer9 c θ' z (hs _)
    have e : ∀ t : Fin 11 → ℝ, t 7 = 1 → t 10 = 1 →
        { θ with
          pm := fun ℓ => t ℓ * θ.pm ℓ
          Ww := fun j => (t (mlpLayer j))⁻¹ • θ.Ww j }
        = stepL5 9 (t 9) (stepL5' (t 8) (stepL5 6 (t 6) (stepL5 5 (t 5) (stepL5 4 (t 4)
          (stepL5 3 (t 3) (stepL5 2 (t 2) (stepL5 1 (t 1) (stepL5 0 (t 0) θ)))))))) := by
      intro t t7 t10
      apply params_ext
      case hpm =>
        simp only [stepL5, stepL5']
        funext ℓ
        fin_cases ℓ <;> simp [Function.update, t7, t10]
      case hWw =>
        simp only [stepL5, stepL5']
        funext j
        fin_cases j <;> simp [Function.update, mlpLayer, t10]
      all_goals simp only [stepL5, stepL5']
    refine (congrArg (fun θ' => forward c θ' z) (e (fun ℓ => 1 + s * c5 ℓ) ?_ ?_)).trans ?_
    · rw [h7, mul_zero, add_zero]
    · rw [h10, mul_zero, add_zero]
    · exact (h9 _).trans <| (h8 _).trans <| (hstep _ 6 (by decide)).trans <|
        (hstep _ 5 (by decide)).trans <| (hstep _ 4 (by decide)).trans <|
        (hstep _ 3 (by decide)).trans <| (hstep _ 2 (by decide)).trans <|
        (hstep _ 1 (by decide)).trans <| hstep _ 0 (by decide)

omit [DecidableEq P] in
/-- **Step 5, (S5), line 6.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L6 (θ : Params P pl hid V NB F cs cg)
    (g6 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L6 θ g6) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => Params.scaleMu
    { θ with Ww := Function.update θ.Ww 10 ((1 + s * g6)⁻¹ • θ.Ww 10) }
    fun k => if k = 13 then 1 + s * g6 else 1, ?_, ?_, ?_⟩
  · apply params_ext
    case hWw =>
      change Function.update θ.Ww 10 ((1 + 0 * g6)⁻¹ • θ.Ww 10) = θ.Ww
      rw [zero_mul, add_zero, inv_one, one_smul, Function.update_eq_self]
    all_goals first
      | rfl
      | exact funext fun _ => by simp only [Params.scaleMu, ite_fac, mul_one]
  · constructor
    case Ww_vel =>
      intro j i ch
      change HasDerivAt
        (fun s : ℝ => Function.update θ.Ww 10 ((1 + s * g6)⁻¹ • θ.Ww 10) j i ch)
        (0 + (Pi.single 10 ((-g6) • θ.Ww 10) : Fin 11 → Matrix hid (Chan P pl) ℝ) j i ch) 0
      rw [zero_add]
      by_cases hj : j = 10
      · subst hj
        simp only [Function.update_self, Pi.single_eq_same]
        exact hd_inv g6 _ rfl
      · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
        exact hasDerivAt_const _ _
    case Bmu_vel =>
      exact fun a k => hd_ite _ g6 (θ.Bmu a k) ((add_zero _).trans (single_mul _ _ _ _))
    case bmu_vel =>
      exact fun k => hd_ite _ g6 (θ.bmu k) ((add_zero _).trans (single_mul _ _ _ _))
    all_goals vel_const
  · filter_upwards [ev_ne g6] with s hs n c z
    exact forward_S5_line6 c θ z hs

end NanoRecord
