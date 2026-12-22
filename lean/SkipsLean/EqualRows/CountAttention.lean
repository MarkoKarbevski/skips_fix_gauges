import SkipsLean.EqualRows.Step
import SkipsLean.DepthMixed.AttentionFree

/-!
# The count for an attention block

The note's "Proof of the step", "Attention". The free variables are the attention weights off the
diagonal, `y^i_{ts}` for `t ≠ s` where token `t` sees token `s`; the weight of a token on itself is
`1` minus their sum. The values and outputs of the heads are those of the note: head `i` has `d_h`
coordinates `J_i`, and `W_{V,i} W_{O,i} = τ 3^{e_i} diag(1_{J_i})`.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

/-- The pairs `(t, s)` of different tokens such that `t` sees `s`. -/
abbrev OffDiag (sees : T → T → Prop) : Type u := {p : T × T // p.1 ≠ p.2 ∧ sees p.1 p.2}

/-- The attention weights with the entries `y` off the diagonal and row sums `1`. -/
noncomputable def offWeights (sees : T → T → Prop) [DecidableRel sees] {H : Type}
    (y : H → OffDiag sees → ℝ) (i : H) : Matrix T T ℝ :=
  Matrix.of fun t s =>
    if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩
    else if t = s then 1 - ∑ p : OffDiag sees, if p.1.1 = t then y i p else 0 else 0

/-- The query matrices (`Sum.inl`), or for the other two places the key and the value matrices, of a
matrix `ρ` of the shape of the read of an attention block. -/
def headPart {H dh : Type} (f : dh → dh ⊕ (dh ⊕ dh)) (ρ : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    (i : H) : Matrix d dh ℝ :=
  ρ.submatrix id fun a => (i, f a)

/-- The output matrix of head `i`, of a matrix `ω` of the shape of the write. -/
def headOutPart {H dh : Type} (ω : Matrix (H × dh) d ℝ) (i : H) : Matrix dh d ℝ :=
  ω.submatrix (fun a => (i, a)) id

/-- The derivative of the output of an attention block with the weights `y`, in the input, the read
and the write along `(u, ρ, ω)`, when the queries are `λ Q_i`, the keys `K_i`, the values `VV_i` and
the outputs `OO_i`. -/
noncomputable def dotAttention (sees : T → T → Prop) [DecidableRel sees] {H dh : Type} [Fintype H]
    [Fintype dh] (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) (lam : ℝ)
    (p : Matrix T d ℝ × (H → OffDiag sees → ℝ))
    (q : Matrix T d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) :
    Matrix T d ℝ :=
  headsDot (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (lam • Q i * (K i)ᵀ))
    (fun i => VV i * OO i)
    (fun i => (Real.sqrt (Fintype.card dh))⁻¹ • (headPart Sum.inl q.2.1 i * (K i)ᵀ
      + lam • Q i * (headPart (Sum.inr ∘ Sum.inl) q.2.1 i)ᵀ))
    (fun i => headPart (Sum.inr ∘ Sum.inr) q.2.1 i * OO i + VV i * headOutPart q.2.2 i)
    (offWeights sees p.2) q.1 p.1

/-- The note's value matrix of a head with the coordinates `J`: `(e_{J(j)})_j`. -/
def coordValues {dh : Type} (J : dh ↪ d) : Matrix d dh ℝ :=
  Matrix.of fun a j => if a = J j then 1 else 0

/-! ### The identity in one row -/

/-- The number `c(v) = ⟨v Z, v⟩ / d`. -/
private noncomputable def quadB3 (Z : Matrix d d ℝ) (v : d → ℝ) : ℝ :=
  (v ᵥ* Z) ⬝ᵥ v / (Fintype.card d : ℝ)

/-- A row of `tangent0`: `v Z` in the case (n), `v Z - c(v) v` in the case (0). -/
private noncomputable def tanB3 (z : Bool) (Z : Matrix d d ℝ) (v : d → ℝ) : d → ℝ :=
  v ᵥ* Z - (if z then quadB3 Z v else 0) • v

/-- The note's `κ`: the derivative of the score of a token with the row `b`, minus that of the token
itself, at a token with the row `a`. -/
private noncomputable def scoreB3 (z : Bool) (Z Γ Γd : Matrix d d ℝ) (a b : d → ℝ) : ℝ :=
  (tanB3 z Z a ᵥ* Γ) ⬝ᵥ (b - a) + (a ᵥ* Γ) ⬝ᵥ (tanB3 z Z b - tanB3 z Z a) + (a ᵥ* Γd) ⬝ᵥ (b - a)

/-- One row of the output, when the token with the row `a` gives the weight `τ` to the row `b`. -/
private def outRowB3 (S C : Matrix d d ℝ) (a b : d → ℝ) (τ : ℝ) : d → ℝ :=
  a ᵥ* S + τ • ((b - a) ᵥ* C)

/-- The same row of `ẇ - out Z'`. -/
private noncomputable def errRowB3 (z : Bool) (Z Γ Γd C Cd S Sd Zp : Matrix d d ℝ) (a b : d → ℝ)
    (τ : ℝ) : d → ℝ :=
  tanB3 z Z a ᵥ* S + a ᵥ* Sd + τ • ((tanB3 z Z b - tanB3 z Z a) ᵥ* C + (b - a) ᵥ* Cd)
    + (τ * (1 - τ) * scoreB3 z Z Γ Γd a b) • ((b - a) ᵥ* C) - outRowB3 S C a b τ ᵥ* Zp

/-- Helper: a matrix `M` with `b M a = 0` for all rows `b` and `a` vanishes. -/
private theorem eq_zero_of_bilin_B3 {M : Matrix d d ℝ}
    (h : ∀ a b : d → ℝ, (b ᵥ* M) ⬝ᵥ a = 0) : M = 0 := by
  ext i j
  have e := h (Pi.single j 1) (Pi.single i 1)
  simp only [single_one_vecMul, dotProduct_single, Matrix.row_apply, mul_one] at e
  exact e

/-- Helper: a matrix `M` with `b M = 0` for every row `b` vanishes. -/
private theorem eq_zero_of_vecMul_B3 {M : Matrix d d ℝ} (h : ∀ b : d → ℝ, b ᵥ* M = 0) : M = 0 :=
  eq_zero_of_bilin_B3 fun a b => by rw [h b, zero_dotProduct]

/-- Helper: a continuous `f` with `f(s) (w + s v) = 0` for all `s` vanishes at `0` if `v ≠ 0`. -/
private theorem eq_zero_of_smul_line_B3 {m : Type*} {f : ℝ → ℝ} (hf : Continuous f) {w v : m → ℝ}
    (hv : v ≠ 0) (h : ∀ s, f s • (w + s • v) = 0) : f 0 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hv (funext hne)
  have h1 : ∀ s, f s * (w j + s * v j) = 0 := fun s => congrFun (h s) j
  by_cases hw : w j = 0
  · have h2 : Set.EqOn f (fun _ => 0) {0}ᶜ := fun s hs => by
      have h3 := h1 s
      rw [hw, zero_add] at h3
      exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero hs hj)
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf continuous_const h2) 0
  · have h3 := h1 0
    rw [zero_mul, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right hw

omit [DecidableEq d] in
/-- Helper: `⟨b Γ, x Z⟩ = ⟨b Γ Z^⊤, x⟩`. -/
private theorem dot_vecMul_B3 (Z Γ : Matrix d d ℝ) (b x : d → ℝ) :
    (b ᵥ* Γ) ⬝ᵥ (x ᵥ* Z) = (b ᵥ* (Γ * Zᵀ)) ⬝ᵥ x := by
  rw [← vecMul_vecMul, vecMul_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

omit [DecidableEq d] in
/-- `ẇ - out Z'` in one row, the note's (3): with `D = Z C + Ċ - C Z'` it is
`-c(a) a S + τ (Δ D - c(b) b C + c(a) a C) + τ (1 - τ) κ Δ C`. -/
private theorem errRow_eq_B3 (z : Bool) {Z C Cd S Sd Zp : Matrix d d ℝ} (Γ Γd : Matrix d d ℝ)
    (hZp : S * Zp = Z * S + Sd) (a b : d → ℝ) (τ : ℝ) :
    errRowB3 z Z Γ Γd C Cd S Sd Zp a b τ
      = -((if z then quadB3 Z a else 0) • (a ᵥ* S))
        + τ • ((b - a) ᵥ* (Z * C + Cd - C * Zp) - (if z then quadB3 Z b else 0) • (b ᵥ* C)
          + (if z then quadB3 Z a else 0) • (a ᵥ* C))
        + (τ * (1 - τ) * scoreB3 z Z Γ Γd a b) • ((b - a) ᵥ* C) := by
  have h1 := congrArg (a ᵥ* ·) hZp
  funext j
  have h2 := congrFun h1 j
  simp only [errRowB3, outRowB3, tanB3]
  generalize scoreB3 z Z Γ Γd a b = q
  generalize (if z then quadB3 Z a else 0) = ca
  generalize (if z then quadB3 Z b else 0) = cb
  simp only [add_vecMul, sub_vecMul, smul_vecMul, vecMul_vecMul, vecMul_add, vecMul_sub,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h2 ⊢
  linear_combination -h2

omit [DecidableEq d] in
/-- `κ` with `X = Z Γ + Γ Z^⊤ + Γ̇`. -/
private theorem score_eq_B3 (z : Bool) (Z Γ Γd : Matrix d d ℝ) (a b : d → ℝ) :
    scoreB3 z Z Γ Γd a b = (a ᵥ* (Z * Γ + Γ * Zᵀ + Γd)) ⬝ᵥ (b - a)
      - ((if z then quadB3 Z a else 0) + (if z then quadB3 Z b else 0)) * ((a ᵥ* Γ) ⬝ᵥ b)
      + 2 * (if z then quadB3 Z a else 0) * ((a ᵥ* Γ) ⬝ᵥ a) := by
  unfold scoreB3 tanB3
  generalize (if z then quadB3 Z a else 0) = ca
  generalize (if z then quadB3 Z b else 0) = cb
  simp only [sub_vecMul, smul_vecMul, vecMul_vecMul, vecMul_add, add_dotProduct,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dot_vecMul_B3]
  ring

/-- **Case (n), equation (7).** -/
private theorem products_n_B3 {Z Γ C Γd Cd S Sd Zp : Matrix d d ℝ} (hC : C ≠ 0)
    (hZp : S * Zp = Z * S + Sd)
    (h : ∀ (a b : d → ℝ) (τ : ℝ), errRowB3 false Z Γ Γd C Cd S Sd Zp a b τ = 0) :
    Γd = -(Z * Γ) - Γ * Zᵀ ∧ Cd = -(Z * C) + C * Zp := by
  have h' : ∀ (a b : d → ℝ) (τ : ℝ), τ • ((b - a) ᵥ* (Z * C + Cd - C * Zp))
      + (τ * (1 - τ) * scoreB3 false Z Γ Γd a b) • ((b - a) ᵥ* C) = 0 := fun a b τ => by
    have h1 := h a b τ
    rw [errRow_eq_B3 false Γ Γd hZp] at h1
    simpa using h1
  have hN : Z * C + Cd - C * Zp = 0 := eq_zero_of_vecMul_B3 fun b => by
    simpa using h' 0 b 1
  constructor
  · have hκ : ∀ a b : d → ℝ, scoreB3 false Z Γ Γd a b • ((b - a) ᵥ* C) = 0 := fun a b => by
      have h1 := h' a b 2
      rw [hN, vecMul_zero, smul_zero, zero_add] at h1
      have h2 : (-1 / 2 : ℝ) • ((2 * (1 - 2) * scoreB3 false Z Γ Γd a b) • ((b - a) ᵥ* C)) = 0 := by
        rw [h1, smul_zero]
      rw [smul_smul] at h2
      rw [← h2]
      congr 1
      ring
    obtain ⟨v, hv⟩ : ∃ v : d → ℝ, v ᵥ* C ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hC (eq_zero_of_vecMul_B3 hne)
    have hG : Z * Γ + Γ * Zᵀ + Γd = 0 := eq_zero_of_bilin_B3 fun x a => by
      have h1 := eq_zero_of_smul_line_B3
        (f := fun s : ℝ => (a ᵥ* (Z * Γ + Γ * Zᵀ + Γd)) ⬝ᵥ (x + s • v))
        (continuous_const.dotProduct (continuous_const.add (continuous_id.smul continuous_const)))
        (w := x ᵥ* C) hv fun s => by
          have h2 := hκ a (a + (x + s • v))
          rw [score_eq_B3, add_sub_cancel_left, add_vecMul, smul_vecMul] at h2
          simpa using h2
      simpa using h1
    rw [← sub_eq_zero, ← hG]
    abel
  · rw [← sub_eq_zero, ← hN]
    abel

omit [DecidableEq d] in
/-- **Case (0), the vector of the note's (5)** is parallel to `a S` and to `Δ C`. -/
private theorem star_minor_B3 {Z Γ C Γd Cd S Sd Zp : Matrix d d ℝ}
    (hZp : S * Zp = Z * S + Sd) {a b : d → ℝ}
    (h : ∀ (τ : ℝ) (i j : d), errRowB3 true Z Γ Γd C Cd S Sd Zp a b τ i * outRowB3 S C a b τ j
      = errRowB3 true Z Γ Γd C Cd S Sd Zp a b τ j * outRowB3 S C a b τ i) {w : d → ℝ}
    (hw : w = (b - a) ᵥ* (Z * C + Cd - C * Zp) - (quadB3 Z b - quadB3 Z a) • (b ᵥ* C)
      + scoreB3 true Z Γ Γd a b • (a ᵥ* S + (b - a) ᵥ* C)) (i j k : d) :
    w k * ((a ᵥ* S) i * ((b - a) ᵥ* C) j - (a ᵥ* S) j * ((b - a) ᵥ* C) i) = 0 := by
  -- `ẇ - out Z' = τ w - (c(a) + τ κ) out`
  have h1 : ∀ τ i, errRowB3 true Z Γ Γd C Cd S Sd Zp a b τ i
      = τ * w i - (quadB3 Z a + τ * scoreB3 true Z Γ Γd a b) * outRowB3 S C a b τ i := by
    intro τ i
    rw [errRow_eq_B3 true Γ Γd hZp, hw]
    simp only [outRowB3, ite_true]
    generalize scoreB3 true Z Γ Γd a b = q
    generalize quadB3 Z a = ca
    generalize quadB3 Z b = cb
    simp only [sub_vecMul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have h2 : ∀ τ i j, τ * (w i * outRowB3 S C a b τ j - w j * outRowB3 S C a b τ i) = 0 := by
    intro τ i j
    have := h τ i j
    rw [h1, h1] at this
    linear_combination this
  have h3 : ∀ i j, w i * (a ᵥ* S) j = w j * (a ᵥ* S) i := fun i j => by
    have e1 := h2 1 i j
    have e2 := h2 2 i j
    simp only [outRowB3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    linear_combination 2 * e1 - e2 / 2
  have h4 : ∀ i j, w i * ((b - a) ᵥ* C) j = w j * ((b - a) ᵥ* C) i := fun i j => by
    have e1 := h2 1 i j
    have e2 := h2 2 i j
    simp only [outRowB3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    linear_combination e2 / 2 - e1
  by_cases hk : w k = 0
  · rw [hk, zero_mul]
  · refine mul_eq_zero_of_right _ ?_
    have : w k * (w k * ((a ᵥ* S) i * ((b - a) ᵥ* C) j - (a ᵥ* S) j * ((b - a) ᵥ* C) i)) = 0 := by
      linear_combination (w k * ((b - a) ᵥ* C) j) * h3 k i + (w i * (a ᵥ* S) k) * h4 k j
        - (w k * ((b - a) ᵥ* C) i) * h3 k j - (w j * (a ᵥ* S) k) * h4 k i
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hk)).resolve_left hk

/-! ### Analytic functions of two rows on the sphere -/

section RowAnalytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

omit [DecidableEq d] in
private theorem anDot_B3 {f g : E → d → ℝ} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y ⬝ᵥ g y) x :=
  Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_pi_iff.1 hf j).fun_mul (analyticAt_pi_iff.1 hg j)

omit [DecidableEq d] in
private theorem anVecMul_B3 {f : E → d → ℝ} (hf : AnalyticAt ℝ f x) (M : Matrix d d ℝ) :
    AnalyticAt ℝ (fun y => f y ᵥ* M) x :=
  analyticAt_pi_iff.2 fun k => anDot_B3 (g := fun _ j => M j k) hf analyticAt_const

omit [DecidableEq d] in
private theorem anQuad_B3 {f : E → d → ℝ} (hf : AnalyticAt ℝ f x) (Z : Matrix d d ℝ) :
    AnalyticAt ℝ (fun y => quadB3 Z (f y)) x := by
  simp only [quadB3, div_eq_mul_inv]
  exact (anDot_B3 (anVecMul_B3 hf Z) hf).fun_mul analyticAt_const

omit [DecidableEq d] in
private theorem anScore_B3 {f g : E → d → ℝ} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (Z Γ Γd : Matrix d d ℝ) : AnalyticAt ℝ (fun y => scoreB3 true Z Γ Γd (f y) (g y)) x := by
  have ht : ∀ {h : E → d → ℝ}, AnalyticAt ℝ h x → AnalyticAt ℝ (fun y => tanB3 true Z (h y)) x := by
    intro h hh
    simp only [tanB3, ite_true]
    exact (anVecMul_B3 hh Z).fun_sub ((anQuad_B3 hh Z).fun_smul hh)
  simp only [scoreB3]
  exact ((anDot_B3 (anVecMul_B3 (ht hf) Γ) (hg.fun_sub hf)).fun_add
    (anDot_B3 (anVecMul_B3 hf Γ) ((ht hg).fun_sub (ht hf)))).fun_add
    (anDot_B3 (anVecMul_B3 hf Γd) (hg.fun_sub hf))

end RowAnalytic

omit [DecidableEq d] in
/-- Helper: RMSNorm with `ε = 0` fixes the rows on the sphere. -/
private theorem rmsRow_sphere_B3 (hd : 2 ≤ Fintype.card d) {a : d → ℝ}
    (ha : a ⬝ᵥ a = Fintype.card d) : rmsRow 0 a = a := by
  have : (Fintype.card d : ℝ) ≠ 0 := by positivity
  rw [rmsRow, ha, div_self this, add_zero, Real.sqrt_one, inv_one, one_smul]

omit [DecidableEq d] in
/-- **A product that vanishes on the sphere:** if `f g = 0` for all pairs of rows on the sphere,
`f` is analytic and `g` is continuous and not `0` at one pair, then `f = 0` on the sphere. -/
private theorem sphere_trick_B3 (hd : 2 ≤ Fintype.card d) {f g : (d → ℝ) → (d → ℝ) → ℝ}
    (hf : ∀ x : (d → ℝ) × (d → ℝ), AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => f x.1 x.2) x)
    (hg : Continuous fun x : (d → ℝ) × (d → ℝ) => g x.1 x.2)
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d → f a b * g a b = 0)
    {a₀ b₀ : d → ℝ} (ha₀ : a₀ ⬝ᵥ a₀ = Fintype.card d) (hb₀ : b₀ ⬝ᵥ b₀ = Fintype.card d)
    (hg₀ : g a₀ b₀ ≠ 0) {a b : d → ℝ} (ha : a ⬝ᵥ a = Fintype.card d)
    (hb : b ⬝ᵥ b = Fintype.card d) : f a b = 0 := by
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := by positivity
  have hne : ∀ {v : d → ℝ}, v ⬝ᵥ v = Fintype.card d → v ≠ 0 := fun hv h0 => by
    rw [h0, zero_dotProduct] at hv
    exact hd0 hv.symm
  have hNa : ∀ v : d → ℝ, v ≠ 0 → AnalyticAt ℝ (rmsRow 0 : (d → ℝ) → d → ℝ) v := fun v hv => by
    have h0 : AnalyticAt ℝ (fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ)) v :=
      analyticAt_pi_iff.2 fun _ => analyticAt_id
    have h1 : AnalyticAt ℝ
        (fun w : d → ℝ => rmsNorm 0 (Matrix.of fun _ => w : Matrix Unit d ℝ)) v :=
      AnalyticAt.comp (g := rmsNorm 0)
        (f := fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ))
        (analyticAt_rmsNorm_zero (T := Unit) (Matrix.of fun _ => v) fun _ => hv) h0
    exact analyticAt_pi_iff.1 h1 ()
  have hNs : ∀ v : d → ℝ, v ≠ 0 → rmsRow 0 v ⬝ᵥ rmsRow 0 v = Fintype.card d := fun v hv =>
    rmsNorm_zero_dotProduct_self (T := Unit) (fun _ => v) () hv
  obtain ⟨D, hD⟩ : ∃ D : Set ((d → ℝ) × (d → ℝ)),
      D = ({0}ᶜ : Set (d → ℝ)) ×ˢ ({0}ᶜ : Set (d → ℝ)) :=
    ⟨_, rfl⟩
  have hDc : IsPreconnected D := by
    have h1 : IsPreconnected ({0}ᶜ : Set (d → ℝ)) := by
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
      rw [rank_fun']
      exact_mod_cast hd
    rw [hD]
    exact h1.prod h1
  have hFa : AnalyticOnNhd ℝ (fun x : (d → ℝ) × (d → ℝ) => f (rmsRow 0 x.1) (rmsRow 0 x.2)) D := by
    intro x hx
    rw [hD] at hx
    have h1 : AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => rmsRow 0 x.1) x :=
      (hNa x.1 hx.1).comp analyticAt_fst
    have h2 : AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => rmsRow 0 x.2) x :=
      (hNa x.2 hx.2).comp analyticAt_snd
    exact (hf (rmsRow 0 x.1, rmsRow 0 x.2)).comp (f := fun x : (d → ℝ) × (d → ℝ) =>
      (rmsRow 0 x.1, rmsRow 0 x.2)) (h1.prod h2)
  have hx₀ : (a₀, b₀) ∈ D := by rw [hD]; exact ⟨hne ha₀, hne hb₀⟩
  -- near `(a₀, b₀)` the factor `g` is not `0`
  have hcont : ContinuousAt (fun x : (d → ℝ) × (d → ℝ) => g (rmsRow 0 x.1) (rmsRow 0 x.2))
      (a₀, b₀) := by
    have h1 : ContinuousAt (fun x : (d → ℝ) × (d → ℝ) => (rmsRow 0 x.1, rmsRow 0 x.2)) (a₀, b₀) :=
      ((hNa a₀ (hne ha₀)).comp (g := rmsRow 0) (f := Prod.fst) (x := (a₀, b₀))
        analyticAt_fst).continuousAt.prodMk
        ((hNa b₀ (hne hb₀)).comp (g := rmsRow 0) (f := Prod.snd) (x := (a₀, b₀))
          analyticAt_snd).continuousAt
    exact ContinuousAt.comp (g := fun x : (d → ℝ) × (d → ℝ) => g x.1 x.2) hg.continuousAt h1
  have hev : (fun x : (d → ℝ) × (d → ℝ) => f (rmsRow 0 x.1) (rmsRow 0 x.2)) =ᶠ[𝓝 (a₀, b₀)] 0 := by
    have h1 : ∀ᶠ x in 𝓝 (a₀, b₀), g (rmsRow 0 x.1) (rmsRow 0 x.2) ≠ 0 :=
      hcont.eventually_ne (by
        show g (rmsRow 0 a₀) (rmsRow 0 b₀) ≠ 0
        rwa [rmsRow_sphere_B3 hd ha₀, rmsRow_sphere_B3 hd hb₀])
    have h2 : ∀ᶠ x in 𝓝 (a₀, b₀), x ∈ D := by
      refine IsOpen.mem_nhds ?_ hx₀
      rw [hD]
      exact isOpen_compl_singleton.prod isOpen_compl_singleton
    filter_upwards [h1, h2] with x hx hxD
    rw [hD] at hxD
    exact (mul_eq_zero.1 (h _ _ (hNs _ hxD.1) (hNs _ hxD.2))).resolve_right hx
  have h3 := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hx₀ hev
    (show (a, b) ∈ D by rw [hD]; exact ⟨hne ha, hne hb⟩)
  simpa only [rmsRow_sphere_B3 hd ha, rmsRow_sphere_B3 hd hb, Pi.zero_apply] using h3

/-! ### Case (0): from one row to the products of one head -/

/-- The row `√d e_p`. -/
private noncomputable def axB3 (p : d) : d → ℝ := Real.sqrt (Fintype.card d) • Pi.single p 1

private theorem axB3_apply (p k : d) :
    axB3 p k = if k = p then Real.sqrt (Fintype.card d) else 0 := by
  simp [axB3, Pi.single_apply]

private theorem axB3_sphere (p : d) : axB3 p ⬝ᵥ axB3 p = Fintype.card d := by
  simp [axB3, Real.mul_self_sqrt]

private theorem axB3_vecMul (p k : d) (M : Matrix d d ℝ) :
    (axB3 p ᵥ* M) k = Real.sqrt (Fintype.card d) * M p k := by
  simp [axB3, smul_vecMul]

/-- **The note's (5)**, for `S = diag(s)` and `C = diag(c)`: from the row identity on the sphere. -/
private theorem star_B3 (hd : 2 ≤ Fintype.card d) {Z Γ Γd Cd Sd Zp : Matrix d d ℝ} {s c : d → ℝ}
    (hZp : diagonal s * Zp = Z * diagonal s + Sd) (hs : ∀ p, 0 < s p) (hc : ∃ p, c p ≠ 0)
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d → ∀ (τ : ℝ) (i j : d),
      errRowB3 true Z Γ Γd (diagonal c) Cd (diagonal s) Sd Zp a b τ i
          * outRowB3 (diagonal s) (diagonal c) a b τ j
        = errRowB3 true Z Γ Γd (diagonal c) Cd (diagonal s) Sd Zp a b τ j
          * outRowB3 (diagonal s) (diagonal c) a b τ i) {a b : d → ℝ}
    (ha : a ⬝ᵥ a = Fintype.card d) (hb : b ⬝ᵥ b = Fintype.card d) (k : d) :
    ((b - a) ᵥ* (Z * diagonal c + Cd - diagonal c * Zp)) k
      - (quadB3 Z b - quadB3 Z a) * (b k * c k)
      + scoreB3 true Z Γ Γd a b * (a k * s k + (b k - a k) * c k) = 0 := by
  obtain ⟨q, hq⟩ := hc
  obtain ⟨p, hpq⟩ : ∃ p, p ≠ q := Fintype.exists_ne_of_one_lt_card (by omega) q
  have hr : 0 < Real.sqrt (Fintype.card d) := Real.sqrt_pos.2 (by positivity)
  have h1 := sphere_trick_B3 hd
    (f := fun a b => ((b - a) ᵥ* (Z * diagonal c + Cd - diagonal c * Zp)
      - (quadB3 Z b - quadB3 Z a) • (b ᵥ* diagonal c)
      + scoreB3 true Z Γ Γd a b • (a ᵥ* diagonal s + (b - a) ᵥ* diagonal c)) k)
    (g := fun a b => (a ᵥ* diagonal s) p * ((b - a) ᵥ* diagonal c) q
      - (a ᵥ* diagonal s) q * ((b - a) ᵥ* diagonal c) p)
    (fun x => by
      have h1 : AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => x.1) x := analyticAt_fst
      have h2 : AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => x.2) x := analyticAt_snd
      have h3 : AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) =>
        ((x.2 - x.1) ᵥ* (Z * diagonal c + Cd - diagonal c * Zp)
          - (quadB3 Z x.2 - quadB3 Z x.1) • (x.2 ᵥ* diagonal c)
          + scoreB3 true Z Γ Γd x.1 x.2 • (x.1 ᵥ* diagonal s + (x.2 - x.1) ᵥ* diagonal c))) x :=
        ((anVecMul_B3 (h2.fun_sub h1) _).fun_sub
        (((anQuad_B3 h2 Z).fun_sub (anQuad_B3 h1 Z)).fun_smul (anVecMul_B3 h2 _))).fun_add
        ((anScore_B3 h1 h2 Z Γ Γd).fun_smul
          ((anVecMul_B3 h1 _).fun_add (anVecMul_B3 (h2.fun_sub h1) _)))
      exact analyticAt_pi_iff.1 h3 k)
    (by
      simp only [vecMul_diagonal, Pi.sub_apply]
      fun_prop)
    (fun a b ha hb => star_minor_B3 hZp (h a b ha hb) rfl p q k)
    (axB3_sphere p) (axB3_sphere q) (by
      simp only [vecMul_diagonal, Pi.sub_apply, axB3_apply, hpq, hpq.symm, ite_true, ite_false]
      have := mul_pos hr (hs p)
      simp [hq, hr.ne', (hs p).ne'])
    ha hb
  simpa only [vecMul_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h1

/-- Helper: a matrix `Z` with `⟨ξ Z, ξ⟩ = 0` for every row `ξ` is antisymmetric. -/
private theorem mem_antisymmetric_B3 {Z : Matrix d d ℝ}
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

omit [DecidableEq d] in
/-- **Case (0), "One head" and "Conclusion":** if `κ(a, b) = c(b) - c(a)` on the sphere, then `c` is
a constant, `Z = Y + c I` with `Y` antisymmetric, and `Γ̇ = -Y Γ - Γ Y^⊤`. -/
private theorem conclusion_B3 [DecidableEq d] (hd : 2 ≤ Fintype.card d) {Z Γ Γd : Matrix d d ℝ}
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
      scoreB3 true Z Γ Γd a b = quadB3 Z b - quadB3 Z a) {a₀ : d → ℝ}
    (ha₀ : a₀ ⬝ᵥ a₀ = Fintype.card d) :
    Z - quadB3 Z a₀ • 1 ∈ antisymmetric d ∧
      Γd = -((Z - quadB3 Z a₀ • 1) * Γ) - Γ * (Z - quadB3 Z a₀ • 1)ᵀ := by
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := by positivity
  have hneg : ∀ {b : d → ℝ}, b ⬝ᵥ b = Fintype.card d → (-b) ⬝ᵥ (-b) = Fintype.card d :=
    fun hb => by rw [neg_dotProduct_neg, hb]
  have hqneg : ∀ b, quadB3 Z (-b) = quadB3 Z b := fun b => by
    simp only [quadB3, neg_vecMul, neg_dotProduct_neg]
  -- the parts of `κ` that are even and odd in `b`
  have he : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
      quadB3 Z b - quadB3 Z a = -((a ᵥ* (Z * Γ + Γ * Zᵀ + Γd)) ⬝ᵥ a)
        + 2 * quadB3 Z a * ((a ᵥ* Γ) ⬝ᵥ a) := fun a b ha hb => by
    have h1 := h a b ha hb
    have h2 := h a (-b) ha (hneg hb)
    rw [score_eq_B3, hqneg] at h2
    rw [score_eq_B3] at h1
    simp only [ite_true, dotProduct_sub, dotProduct_neg] at h1 h2
    linear_combination -(h1 + h2) / 2
  have hconst : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
      quadB3 Z b = quadB3 Z a := fun a b ha hb => by
    have h1 := he a b ha hb
    have h2 := he a a ha ha
    linear_combination h1 - h2
  obtain ⟨q, hq⟩ : ∃ q, q = quadB3 Z a₀ := ⟨_, rfl⟩
  have hqa : ∀ a : d → ℝ, a ⬝ᵥ a = Fintype.card d → quadB3 Z a = q := fun a ha => by
    rw [hq]; exact hconst a₀ a ha₀ ha
  rw [← hq]
  constructor
  · refine mem_antisymmetric_B3 fun ξ => ?_
    by_cases hξ : ξ = 0
    · rw [hξ, zero_vecMul, zero_dotProduct]
    -- `ξ` is a multiple of a row on the sphere
    have h1 := hqa _ (rmsNorm_zero_dotProduct_self (T := Unit) (fun _ => ξ) () hξ)
    have h2 := rmsNorm_zero_dotProduct_self (T := Unit) (fun _ => ξ) () hξ
    obtain ⟨t, ht⟩ : ∃ t : ℝ, rmsNorm 0 (fun _ => ξ : Matrix Unit d ℝ) () = t • ξ := ⟨_, rfl⟩
    rw [ht] at h1 h2
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_dotProduct] at h2
      exact hd0 h2.symm
    rw [quadB3, div_eq_iff hd0, ← h2] at h1
    simp only [smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
    have h3 : t * t * ((ξ ᵥ* Z) ⬝ᵥ ξ - q * (ξ ⬝ᵥ ξ)) = 0 := by linear_combination h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero ht0 ht0)
    rw [vecMul_sub, sub_dotProduct, vecMul_smul, vecMul_one, smul_dotProduct, smul_eq_mul]
    exact h4
  · -- `a (X - 2 c Γ) b^⊤ = 0` on the sphere
    have h5 : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
        (a ᵥ* (Z * Γ + Γ * Zᵀ + Γd)) ⬝ᵥ b - 2 * q * ((a ᵥ* Γ) ⬝ᵥ b) = 0 := fun a b ha hb => by
      have h1 := h a b ha hb
      have h2 := h a (-b) ha (hneg hb)
      rw [score_eq_B3, hqneg] at h2
      rw [score_eq_B3] at h1
      simp only [ite_true, dotProduct_sub, dotProduct_neg, hqa _ ha, hqa _ hb] at h1 h2
      linear_combination (h1 - h2) / 2
    have h6 : Z * Γ + Γ * Zᵀ + Γd - (2 * q) • Γ = 0 := by
      ext i j
      have h7 := h5 (axB3 i) (axB3 j) (axB3_sphere i) (axB3_sphere j)
      simp only [axB3, smul_vecMul, dotProduct_smul, single_one_vecMul, Pi.smul_apply,
        dotProduct_single, mul_one, Matrix.row_apply, smul_eq_mul] at h7
      have h8 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card d))
      have h9 : (Fintype.card d : ℝ) * ((Z * Γ + Γ * Zᵀ + Γd) i j - 2 * q * Γ i j) = 0 := by
        rw [← h8]; linear_combination h7
      exact (mul_eq_zero.1 h9).resolve_left hd0
    rw [← sub_eq_zero, ← h6]
    simp only [Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, two_mul,
      add_smul]
    abel

/-- **Case (0), the note's (6)**, for `S = diag(s)`, `C = diag(c)`. The three cases are: one head;
at least two heads and `d_h < d`; at least two heads and `d_h = d`. -/
private theorem products_0_B3 (hd : 2 ≤ Fintype.card d) {Z Γ Γd Cd Sd Zp : Matrix d d ℝ}
    {s c : d → ℝ} (hZp : diagonal s * Zp = Z * diagonal s + Sd) (hs : ∀ p, 0 < s p)
    (hc : ∃ p, c p ≠ 0) (hT : ∀ p, s p - 2 * c p ≠ 0)
    (hcase : (c = s ∧ Z * diagonal c + Cd - diagonal c * Zp = 0) ∨ (∃ q, c q = 0) ∨
      ∃ x s₀ : ℝ, x < s₀ ∧ ∀ p, c p = x ∧ s p = s₀)
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d → ∀ (τ : ℝ) (i j : d),
      errRowB3 true Z Γ Γd (diagonal c) Cd (diagonal s) Sd Zp a b τ i
          * outRowB3 (diagonal s) (diagonal c) a b τ j
        = errRowB3 true Z Γ Γd (diagonal c) Cd (diagonal s) Sd Zp a b τ j
          * outRowB3 (diagonal s) (diagonal c) a b τ i) {a₀ : d → ℝ}
    (ha₀ : a₀ ⬝ᵥ a₀ = Fintype.card d) :
    Z - quadB3 Z a₀ • 1 ∈ antisymmetric d ∧
      Γd = -((Z - quadB3 Z a₀ • 1) * Γ) - Γ * (Z - quadB3 Z a₀ • 1)ᵀ ∧
      Cd = -(Z * diagonal c) + diagonal c * Zp := by
  have hstar := fun {a b : d → ℝ} (ha : a ⬝ᵥ a = Fintype.card d) (hb : b ⬝ᵥ b = Fintype.card d) k =>
    star_B3 hd hZp hs hc h ha hb k
  have hr : 0 < Real.sqrt (Fintype.card d) := Real.sqrt_pos.2 (by positivity)
  have hr0 := hr.ne'
  have hqneg : ∀ b, quadB3 Z (-b) = quadB3 Z b := fun b => by
    simp only [quadB3, neg_vecMul, neg_dotProduct_neg]
  obtain ⟨D, hD⟩ : ∃ D, D = Z * diagonal c + Cd - diagonal c * Zp := ⟨_, rfl⟩
  rw [← hD] at hstar hcase
  -- **`b = -a`:** every `a` is an eigenvector of `D (S - 2 C)⁻¹`
  have hanti : ∀ a : d → ℝ, a ⬝ᵥ a = Fintype.card d → ∃ κ : ℝ, ∀ k,
      2 * (a ᵥ* D) k = κ * (a k * (s k - 2 * c k)) := fun a ha => ⟨scoreB3 true Z Γ Γd a (-a),
    fun k => by
      have h1 := hstar ha (by rw [neg_dotProduct_neg, ha]) k
      rw [hqneg, sub_self, zero_mul] at h1
      have h2 : ((-a - a) ᵥ* D) k = -(2 * (a ᵥ* D) k) := by
        rw [sub_vecMul, neg_vecMul, Pi.sub_apply, Pi.neg_apply]; ring
      rw [h2, Pi.neg_apply] at h1
      linear_combination -h1⟩
  have hoff : ∀ p k, k ≠ p → D p k = 0 := fun p k hk => by
    obtain ⟨κ, hκ⟩ := hanti _ (axB3_sphere p)
    have h1 := hκ k
    rw [axB3_vecMul, axB3_apply, ite_eq_right hk, zero_mul, mul_zero] at h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left two_ne_zero)).resolve_left hr0
  have hdiag : ∀ p q, p ≠ q → D p p * (s q - 2 * c q) = D q q * (s p - 2 * c p) := fun p q hpq => by
    -- `a = √d (3/5 e_p + 4/5 e_q)`
    obtain ⟨κ, hκ⟩ := hanti ((3 / 5 : ℝ) • axB3 p + (4 / 5 : ℝ) • axB3 q) (by
      have h1 : axB3 p ⬝ᵥ axB3 q = 0 := by simp [axB3, hpq]
      have h2 : axB3 q ⬝ᵥ axB3 p = 0 := by rw [dotProduct_comm, h1]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        axB3_sphere, h1, h2]
      ring)
    have h1 := hκ p
    have h2 := hκ q
    simp only [add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axB3_vecMul,
      axB3_apply, hoff q p hpq, hoff p q hpq.symm, hpq, hpq.symm, ite_true, ite_false, mul_zero,
      add_zero, zero_add] at h1 h2
    have h3 : 2 * D p p = κ * (s p - 2 * c p) :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 / 5 : ℝ) ≠ 0) hr0) (by linear_combination h1)
    have h4 : 2 * D q q = κ * (s q - 2 * c q) :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 / 5 : ℝ) ≠ 0) hr0) (by linear_combination h2)
    linear_combination (s q - 2 * c q) / 2 * h3 - (s p - 2 * c p) / 2 * h4
  -- the entries `p` and `q` of (5) at `a = √d e_p`, `b = √d e_q`
  have hpp : ∀ p q, p ≠ q → -D p p + scoreB3 true Z Γ Γd (axB3 p) (axB3 q) * (s p - c p) = 0 :=
    fun p q hpq => by
      have h1 := hstar (axB3_sphere p) (axB3_sphere q) p
      simp only [sub_vecMul, Pi.sub_apply, axB3_vecMul, axB3_apply, hoff q p hpq, hpq, ite_true,
        ite_false] at h1
      exact (mul_eq_zero.1 (show Real.sqrt (Fintype.card d) * _ = 0 by
        linear_combination h1)).resolve_left hr0
  have hqq : ∀ p q, p ≠ q → D q q - (quadB3 Z (axB3 q) - quadB3 Z (axB3 p)) * c q
      + scoreB3 true Z Γ Γd (axB3 p) (axB3 q) * c q = 0 :=
    fun p q hpq => by
      have h1 := hstar (axB3_sphere p) (axB3_sphere q) q
      simp only [sub_vecMul, Pi.sub_apply, axB3_vecMul, axB3_apply, hoff p q hpq.symm, hpq.symm,
        ite_true, ite_false] at h1
      exact (mul_eq_zero.1 (show Real.sqrt (Fintype.card d) * _ = 0 by
        linear_combination h1)).resolve_left hr0
  -- one diagonal entry of `D` is `0`, so `D = 0`
  have hD0 : D = 0 := by
    have key : (∃ q, D q q = 0) → D = 0 := by
      rintro ⟨q, hq⟩
      ext p k
      by_cases hk : k = p
      · subst hk
        by_cases hkq : k = q
        · rw [hkq]; exact hq
        · have h1 := hdiag k q hkq
          rw [hq, zero_mul] at h1
          exact (mul_eq_zero.1 h1).resolve_right (hT q)
      · exact hoff p k hk
    rcases hcase with ⟨-, h0⟩ | ⟨q, hq⟩ | ⟨x, s₀, hx, hxs⟩
    · exact h0
    · obtain ⟨p, hpq⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card d) q
      refine key ⟨q, ?_⟩
      have h1 := hqq p q hpq
      rw [hq] at h1
      linear_combination h1
    · obtain ⟨q, -⟩ := hc
      obtain ⟨p, hpq⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card d) q
      refine key ⟨q, ?_⟩
      have h1 := hpp p q hpq
      have h2 := hqq p q hpq
      have h3 := hpp q p hpq.symm
      have h4 := hqq q p hpq.symm
      have h5 := hdiag p q hpq
      have h6 := hT q
      rw [(hxs p).1, (hxs p).2, (hxs q).1, (hxs q).2] at h5
      rw [(hxs q).1, (hxs q).2] at h6
      have h7 : D p p = D q q := mul_right_cancel₀ h6 h5
      rw [(hxs _).1, (hxs _).2] at h1 h3
      rw [(hxs _).1] at h2 h4
      rw [h7] at h1 h4
      have h8 := hs q
      rw [(hxs q).2] at h8
      have h9 : 2 * s₀ * D q q = 0 := by
        linear_combination (s₀ - x) * (h2 + h4) - x * (h1 + h3)
      exact (mul_eq_zero.1 h9).resolve_left (by positivity)
  -- **`κ = c(b) - c(a)` on the sphere**
  have hκ : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
      scoreB3 true Z Γ Γd a b = quadB3 Z b - quadB3 Z a := by
    have hst : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d → ∀ k,
        (scoreB3 true Z Γ Γd a b - (quadB3 Z b - quadB3 Z a)) * (b k * c k)
          + scoreB3 true Z Γ Γd a b * (a k * (s k - c k)) = 0 := fun a b ha hb k => by
      have h1 := hstar ha hb k
      rw [hD0, vecMul_zero, Pi.zero_apply] at h1
      linear_combination h1
    by_cases hex : ∃ q, s q - c q ≠ 0 ∧ ∃ p, p ≠ q ∧ c p ≠ 0
    · obtain ⟨q, hq, p, hpq, hp⟩ := hex
      intro a b ha hb
      refine sub_eq_zero.1 (sphere_trick_B3 hd
        (f := fun a b => scoreB3 true Z Γ Γd a b - (quadB3 Z b - quadB3 Z a))
        (g := fun a b => b p * c p * (a q * (s q - c q)) - b q * c q * (a p * (s p - c p)))
        (fun x => (anScore_B3 analyticAt_fst analyticAt_snd Z Γ Γd).fun_sub
          ((anQuad_B3 analyticAt_snd Z).fun_sub (anQuad_B3 analyticAt_fst Z)))
        (by fun_prop)
        (fun a b ha hb => by
          linear_combination (a q * (s q - c q)) * hst a b ha hb p
            - (a p * (s p - c p)) * hst a b ha hb q)
        (axB3_sphere q) (axB3_sphere p) (by
          simp only [axB3_apply, hpq, hpq.symm, ite_true, ite_false]
          simp [hr0, hp, hq]) ha hb)
    · -- one head
      have hcs : c = s := by
        rcases hcase with ⟨h0, -⟩ | ⟨q, hq⟩ | ⟨x, s₀, hx, hxs⟩
        · exact h0
        · obtain ⟨p, hp⟩ := hc
          exact absurd ⟨q, by rw [hq, sub_zero]; exact (hs q).ne', p,
            fun h0 => hp (by rw [h0, hq]), hp⟩ hex
        · obtain ⟨p, hp⟩ := hc
          obtain ⟨q, hpq⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card d) p
          exact absurd ⟨q, by rw [(hxs q).1, (hxs q).2]; exact (sub_pos.2 hx).ne', p, hpq.symm, hp⟩
            hex
      intro a b ha hb
      obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by
        by_contra hne
        push Not at hne
        rw [show b = 0 from funext hne, zero_dotProduct] at hb
        have : (Fintype.card d : ℝ) ≠ 0 := by positivity
        exact this hb.symm
      have h1 := hst a b ha hb k
      rw [hcs, sub_self, mul_zero, mul_zero, add_zero] at h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (mul_ne_zero hk (hs k).ne'))
  obtain ⟨h1, h2⟩ := conclusion_B3 hd hκ ha₀
  refine ⟨h1, h2, ?_⟩
  rw [← sub_eq_zero, ← hD0, hD]
  abel

/-! ### The weights that move in one row -/

/-- The weights that are `1` on the token itself, but for `σ` of the weight of token `t₂`, which
goes to token `t₁`. -/
private def moveB3 (t₁ t₂ : T) (σ : ℝ) : Matrix T T ℝ :=
  1 + σ • (Matrix.single t₂ t₁ 1 - Matrix.single t₂ t₂ 1)

omit [Fintype d] [DecidableEq d] in
/-- Row `t₂` of `π M` is `M_{t₂} + σ (M_{t₁} - M_{t₂})`. -/
private theorem moveB3_mul_row (t₁ t₂ : T) (σ : ℝ) {m : Type*} (M : Matrix T m ℝ) :
    (moveB3 t₁ t₂ σ * M) t₂ = M t₂ + σ • (M t₁ - M t₂) := by
  funext j
  show (moveB3 t₁ t₂ σ * M) t₂ j = M t₂ j + σ * (M t₁ j - M t₂ j)
  rw [moveB3, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.single_mul_apply_same, Matrix.single_mul_apply_same,
    one_mul, one_mul, smul_eq_mul]

omit [Fintype d] [DecidableEq d] in
/-- The other rows of `π M` are those of `M`. -/
private theorem moveB3_mul_row_ne (t₁ t₂ : T) (σ : ℝ) {m : Type*} (M : Matrix T m ℝ)
    {t : T} (ht : t ≠ t₂) : (moveB3 t₁ t₂ σ * M) t = M t := by
  funext j
  rw [moveB3, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.single_mul_apply_of_ne _ _ _ _ _ ht,
    Matrix.single_mul_apply_of_ne _ _ _ _ _ ht, sub_self, smul_zero, add_zero]

omit [Fintype d] [DecidableEq d] in
/-- Row `t₂` of the derivative of the weights, times `M`: `σ (1 - σ) (Q_{t₂t₁} - Q_{t₂t₂})` times
`M_{t₁} - M_{t₂}`. -/
private theorem weightDot_moveB3_mul_row (t₁ t₂ : T) (σ : ℝ) (Q : Matrix T T ℝ)
    {m : Type*} (M : Matrix T m ℝ) :
    (weightDot (moveB3 t₁ t₂ σ) Q * M) t₂
      = (σ * (1 - σ) * (Q t₂ t₁ - Q t₂ t₂)) • (M t₁ - M t₂) := by
  -- the mean of the row `t₂` of `Q`
  have hmean : ∑ r, moveB3 t₁ t₂ σ t₂ r * Q t₂ r = Q t₂ t₂ + σ * (Q t₂ t₁ - Q t₂ t₂) := by
    have h := congrFun (moveB3_mul_row t₁ t₂ σ Qᵀ) t₂
    rw [Matrix.mul_apply] at h
    exact h
  funext j
  have h := congrFun (moveB3_mul_row t₁ t₂ σ (Matrix.of fun s j =>
    (Q t₂ s - ∑ r, moveB3 t₁ t₂ σ t₂ r * Q t₂ r) * M s j)) j
  rw [Matrix.mul_apply] at h
  have e : (weightDot (moveB3 t₁ t₂ σ) Q * M) t₂ j
      = ∑ s, moveB3 t₁ t₂ σ t₂ s * (Matrix.of fun s j =>
          (Q t₂ s - ∑ r, moveB3 t₁ t₂ σ t₂ r * Q t₂ r) * M s j) s j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    show moveB3 t₁ t₂ σ t₂ s * (Q t₂ s - ∑ r, moveB3 t₁ t₂ σ t₂ r * Q t₂ r) * M s j
      = moveB3 t₁ t₂ σ t₂ s * ((Q t₂ s - ∑ r, moveB3 t₁ t₂ σ t₂ r * Q t₂ r) * M s j)
    ring
  rw [e, h, hmean]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- With all weights on the token itself the weights do not move. -/
private theorem weightDot_one_B3 (Q : Matrix T T ℝ) : weightDot 1 Q = 0 := by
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

/-- The weights of all heads: those of head `i₀` move, the others stay on the token itself. -/
private def movesB3 {H : Type*} [DecidableEq H] (t₁ t₂ : T) (i₀ : H) (τ : ℝ) :
    H → Matrix T T ℝ :=
  fun i => moveB3 t₁ t₂ (if i = i₀ then τ else 0)

omit [DecidableEq d] in
/-- Row `t₂` of the output of the heads. -/
private theorem headsOut_movesB3_row {H : Type*} [Fintype H] [DecidableEq H]
    (C : H → Matrix d d ℝ) (t₁ t₂ : T) (i₀ : H) (τ : ℝ) (n : Matrix T d ℝ) :
    headsOut C (movesB3 t₁ t₂ i₀ τ) n t₂
      = n t₂ ᵥ* (∑ i, C i) + τ • ((n t₁ - n t₂) ᵥ* C i₀) := by
  have h1 : headsOut C (movesB3 t₁ t₂ i₀ τ) n t₂
      = ∑ i, (movesB3 t₁ t₂ i₀ τ i * n * C i) t₂ := Finset.sum_apply _ _ _
  have h2 : ∀ i, (movesB3 t₁ t₂ i₀ τ i * n * C i) t₂
      = n t₂ ᵥ* C i + if i = i₀ then τ • ((n t₁ - n t₂) ᵥ* C i) else 0 := by
    intro i
    rw [Matrix.mul_apply_eq_vecMul, movesB3, moveB3_mul_row, add_vecMul, smul_vecMul]
    split_ifs
    · rfl
    · rw [zero_smul]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Matrix.vecMul_sum]
  simp only [Finset.mem_univ, ite_true]

omit [DecidableEq d] in
/-- Row `t₂` of the derivative of the output of the heads. -/
private theorem headsDot_movesB3_row {H : Type*} [Fintype H] [DecidableEq H]
    (Γ C Γd Cd : H → Matrix d d ℝ) (t₁ t₂ : T) (i₀ : H) (τ : ℝ) (nd n : Matrix T d ℝ) :
    headsDot Γ C Γd Cd (movesB3 t₁ t₂ i₀ τ) nd n t₂
      = nd t₂ ᵥ* (∑ i, C i) + n t₂ ᵥ* (∑ i, Cd i)
        + τ • ((nd t₁ - nd t₂) ᵥ* C i₀ + (n t₁ - n t₂) ᵥ* Cd i₀)
        + (τ * (1 - τ) * (scoreDot Γ Γd nd n i₀ t₂ t₁ - scoreDot Γ Γd nd n i₀ t₂ t₂))
          • ((n t₁ - n t₂) ᵥ* C i₀) := by
  have h1 : headsDot Γ C Γd Cd (movesB3 t₁ t₂ i₀ τ) nd n t₂
      = ∑ i, ((weightDot (movesB3 t₁ t₂ i₀ τ i) (scoreDot Γ Γd nd n i) * n * C i) t₂
        + (movesB3 t₁ t₂ i₀ τ i * nd * C i) t₂ + (movesB3 t₁ t₂ i₀ τ i * n * Cd i) t₂) :=
    Finset.sum_apply _ _ _
  have h2 : ∀ i, (weightDot (movesB3 t₁ t₂ i₀ τ i) (scoreDot Γ Γd nd n i) * n * C i) t₂
        + (movesB3 t₁ t₂ i₀ τ i * nd * C i) t₂ + (movesB3 t₁ t₂ i₀ τ i * n * Cd i) t₂
      = nd t₂ ᵥ* C i + n t₂ ᵥ* Cd i
        + if i = i₀ then τ • ((nd t₁ - nd t₂) ᵥ* C i + (n t₁ - n t₂) ᵥ* Cd i)
          + (τ * (1 - τ) * (scoreDot Γ Γd nd n i t₂ t₁ - scoreDot Γ Γd nd n i t₂ t₂))
            • ((n t₁ - n t₂) ᵥ* C i) else 0 := by
    intro i
    rw [Matrix.mul_apply_eq_vecMul (weightDot _ _ * n), Matrix.mul_apply_eq_vecMul (_ * nd),
      Matrix.mul_apply_eq_vecMul (movesB3 t₁ t₂ i₀ τ i * n), movesB3, moveB3_mul_row,
      moveB3_mul_row, weightDot_moveB3_mul_row, add_vecMul, add_vecMul, smul_vecMul, smul_vecMul,
      smul_vecMul]
    split_ifs
    · rw [smul_add]
      abel
    · simp only [zero_smul, zero_mul, add_zero, zero_add]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_add_distrib, Matrix.vecMul_sum, Matrix.vecMul_sum]
  simp only [Finset.mem_univ, ite_true]
  abel

/-- With `y = 0` every token has all its weight on itself. -/
private theorem offWeights_zero_B3 (sees : T → T → Prop) [DecidableRel sees] {H : Type} (i : H) :
    offWeights sees (0 : H → OffDiag sees → ℝ) i = 1 := by
  ext t s
  simp only [offWeights, Matrix.of_apply, Pi.zero_apply]
  by_cases h : t = s
  · subst h; simp
  · rw [Matrix.one_apply_ne h]; split_ifs <;> rfl

/-- The free variables with the one entry `τ`, for the weight of token `t₂` at token `t₁` in the
head `i₀`, are the weights `movesB3`. -/
private theorem offWeights_single_B3 (sees : T → T → Prop) [DecidableRel sees] {H : Type}
    [DecidableEq H] {t₁ t₂ : T} (h12 : t₂ ≠ t₁ ∧ sees t₂ t₁) (i₀ : H) (τ : ℝ) :
    offWeights sees (Pi.single i₀ (Pi.single (⟨(t₂, t₁), h12⟩ : OffDiag sees) τ))
      = movesB3 t₁ t₂ i₀ τ := by
  funext i
  ext t s
  have hy : ∀ p : OffDiag sees, (Pi.single i₀ (Pi.single (⟨(t₂, t₁), h12⟩ : OffDiag sees) τ) :
      H → OffDiag sees → ℝ) i p = if p = ⟨(t₂, t₁), h12⟩ then (if i = i₀ then τ else 0) else 0 := by
    intro p
    by_cases hi : i = i₀
    · subst hi; simp [Pi.single_apply]
    · simp [hi]
  have hsum : (∑ p : OffDiag sees, if p.1.1 = t then (if p = ⟨(t₂, t₁), h12⟩ then
      (if i = i₀ then τ else 0) else 0) else 0) =
      if t₂ = t then (if i = i₀ then τ else 0) else 0 := by
    rw [Finset.sum_eq_single (⟨(t₂, t₁), h12⟩ : OffDiag sees)]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  simp only [offWeights, Matrix.of_apply, hy, hsum, movesB3, moveB3, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply, smul_eq_mul]
  generalize (if i = i₀ then τ else 0) = σ
  have h21 := h12.1
  by_cases hts : t = s
  · subst hts
    by_cases h2 : t₂ = t
    · subst h2; simp [h21.symm]; ring
    · simp [h2]
  · by_cases h2 : t₂ = t
    · subst h2
      by_cases h1 : t₁ = s
      · subst h1; simp [h21, h12.2]
      · have h1' : ¬ s = t₁ := fun h => h1 h.symm
        simp [hts, h1, h1']
    · have h2' : ¬ t = t₂ := fun h => h2 h.symm
      simp [hts, h2, h2']

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- A row of the derivative of `chi0 z`. -/
private theorem tangent0_row_B3 (z : Bool) (Z : Matrix d d ℝ) (n : Matrix T d ℝ) (t : T) :
    tangent0 z Z n t = tanB3 z Z (n t) := by
  cases z
  · simp only [tangent0, tanB3, Bool.false_eq_true, ite_false, zero_smul, sub_zero]
    rfl
  · rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The derivative of the score of `t₁` minus that of `t₂` itself, at token `t₂`. -/
private theorem scoreDot_sub_B3 (z : Bool) {H : Type*} (Γ Γd : H → Matrix d d ℝ) (Z : Matrix d d ℝ)
    (n : Matrix T d ℝ) (i : H) (t₁ t₂ : T) :
    scoreDot Γ Γd (tangent0 z Z n) n i t₂ t₁ - scoreDot Γ Γd (tangent0 z Z n) n i t₂ t₂
      = scoreB3 z Z (Γ i) (Γd i) (n t₂) (n t₁) := by
  have e : ∀ s, scoreDot Γ Γd (tangent0 z Z n) n i t₂ s
      = (tanB3 z Z (n t₂) ᵥ* Γ i) ⬝ᵥ n s + (n t₂ ᵥ* Γ i) ⬝ᵥ tanB3 z Z (n s)
        + (n t₂ ᵥ* Γd i) ⬝ᵥ n s := fun s => by
    rw [← tangent0_row_B3, ← tangent0_row_B3]
    rfl
  rw [e, e, scoreB3]
  simp only [dotProduct_sub]
  ring

omit [DecidableEq d] in
/-- Row `t₂` of `ẇ - out Z'` with the weights `movesB3`. -/
private theorem headsDot_sub_row_B3 (z : Bool) {H : Type*} [Fintype H] [DecidableEq H]
    (Γ C Γd Cd : H → Matrix d d ℝ) (Z Zp : Matrix d d ℝ) (t₁ t₂ : T) (i₀ : H) (τ : ℝ)
    (n : Matrix T d ℝ) :
    (headsDot Γ C Γd Cd (movesB3 t₁ t₂ i₀ τ) (tangent0 z Z n) n
        - headsOut C (movesB3 t₁ t₂ i₀ τ) n * Zp) t₂
      = errRowB3 z Z (Γ i₀) (Γd i₀) (C i₀) (Cd i₀) (∑ i, C i) (∑ i, Cd i) Zp (n t₂) (n t₁) τ := by
  have h1 : ∀ M N : Matrix T d ℝ, (M - N) t₂ = M t₂ - N t₂ := fun _ _ => rfl
  rw [h1, headsDot_movesB3_row, Matrix.mul_apply_eq_vecMul, headsOut_movesB3_row, scoreDot_sub_B3,
    tangent0_row_B3, tangent0_row_B3]
  rfl

omit [DecidableEq T] in
/-- **The conclusion for all weights:** with the products of the heads as in the note's (4) or (6),
`ẇ - out Z'` is `-c out`, for all weights. -/
private theorem headsDot_eq_B3 (z : Bool) {H : Type*} [Fintype H]
    {Γ C Γd Cd : H → Matrix d d ℝ} {Z Zp : Matrix d d ℝ} {q : ℝ} (hq : z = false → q = 0)
    (hd0 : (Fintype.card d : ℝ) ≠ 0) (hY : z = true → Z - q • 1 ∈ antisymmetric d)
    (hΓ : ∀ i, Γd i = -((Z - q • 1) * Γ i) - Γ i * (Z - q • 1)ᵀ)
    (hC : ∀ i, Cd i = -(Z * C i) + C i * Zp) (π : H → Matrix T T ℝ) {n : Matrix T d ℝ}
    (hn : z = true → ∀ t, n t ⬝ᵥ n t = Fintype.card d) :
    headsDot Γ C Γd Cd π (tangent0 z Z n) n - headsOut C π n * Zp = -(q • headsOut C π n) := by
  have ht : tangent0 z Z n = n * (Z - q • 1) := by
    cases z
    · rw [hq rfl, zero_smul, sub_zero]; rfl
    · funext t
      rw [tangent0_row_B3, tanB3, Matrix.mul_apply_eq_vecMul, vecMul_sub, vecMul_smul, vecMul_one]
      simp only [ite_true]
      -- `⟨n Y, n⟩ = 0`
      have h1 : (n t ᵥ* (Z - q • 1)) ⬝ᵥ n t = 0 := by
        have h2 : (Z - q • 1)ᵀ = -(Z - q • 1) := hY rfl
        have h3 : (n t ᵥ* (Z - q • 1)) ⬝ᵥ n t = n t ⬝ᵥ (n t ᵥ* (Z - q • 1)ᵀ) := by
          rw [vecMul_transpose, ← dotProduct_mulVec]
        rw [h2, vecMul_neg, dotProduct_neg, dotProduct_comm (n t)] at h3
        linarith
      rw [vecMul_sub, sub_dotProduct, vecMul_smul, vecMul_one, smul_dotProduct, hn rfl t,
        smul_eq_mul, sub_eq_zero] at h1
      rw [quadB3, h1, mul_div_assoc, div_self hd0, mul_one]
  have hs : ∀ i, scoreDot Γ Γd (tangent0 z Z n) n i = 0 := fun i => by
    rw [scoreDot, ht, hΓ, Matrix.transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hw : ∀ P : Matrix T T ℝ, weightDot P 0 = 0 := fun P => by
    ext t s; simp [weightDot]
  simp only [headsDot, headsOut, hs, hw, Matrix.zero_mul, zero_add, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hC, ht]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-! ### The dimension -/

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: **the factorization of a product of two matrices of full rank.** If `P` has a left
inverse and `Q` a right inverse, then `p Q + P q = 0` only for `p = P G`, `q = -G Q`. -/
private theorem factor_B3 {dh : Type} [Fintype dh] [DecidableEq dh]
    {P p : Matrix d dh ℝ} {Q q : Matrix dh d ℝ} {P' : Matrix dh d ℝ} {Q' : Matrix d dh ℝ}
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (h : p * Q + P * q = 0) :
    ∃ G : Matrix dh dh ℝ, p = P * G ∧ q = -(G * Q) := by
  have h1 := congrArg (· * Q') h
  simp only [Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.zero_mul] at h1
  have h2 : p = -(P * (q * Q')) := eq_neg_of_add_eq_zero_left h1
  refine ⟨-(q * Q'), by rw [Matrix.mul_neg]; exact h2, ?_⟩
  rw [h2] at h
  have h3 := congrArg (P' * ·) h
  simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_zero] at h3
  rw [← Matrix.mul_assoc P', ← Matrix.mul_assoc P', ← Matrix.mul_assoc P', hP, Matrix.one_mul,
    Matrix.one_mul] at h3
  rw [Matrix.neg_mul, neg_neg]
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h3))

/-- The directions `(Z, ρ, ω)` with `Z' = 0`, as a linear map from `Z` (in the form of a space `E`
with the maps `e ↦ Y` and `e ↦ Z`) and from the changes of basis `(G_i, G'_i)` inside the heads. -/
private def dirMapB3 {E : Type*} [AddCommGroup E] [Module ℝ E] (Yl Zl : E →ₗ[ℝ] Matrix d d ℝ)
    {H dh : Type} [Fintype dh] (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) :
    (E × ((H → Matrix dh dh ℝ) × (H → Matrix dh dh ℝ))) →ₗ[ℝ]
      (Matrix d d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) where
  toFun x := (Zl x.1, Matrix.of fun a j =>
      Sum.elim (fun m => (-(Yl x.1 * Q j.1) + Q j.1 * x.2.1 j.1) a m)
        (Sum.elim (fun m => (-(Yl x.1 * K j.1) - K j.1 * (x.2.1 j.1)ᵀ) a m)
          (fun m => (-(Zl x.1 * VV j.1) + VV j.1 * x.2.2 j.1) a m)) j.2,
    Matrix.of fun p b => (-(x.2.2 p.1 * OO p.1)) p.2 b)
  map_add' x y := by
    refine Prod.ext (map_add Zl _ _) (Prod.ext ?_ ?_)
    · ext a j
      rcases j with ⟨i, m | m | m⟩ <;>
        simp only [Matrix.of_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply,
          Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add,
          map_add, Sum.elim_inl, Sum.elim_inr] <;> ring
    · ext p b
      simp only [Matrix.of_apply, Prod.snd_add, Pi.add_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.add_mul]
      ring
  map_smul' c x := by
    refine Prod.ext (map_smul Zl _ _) (Prod.ext ?_ ?_)
    · ext a j
      rcases j with ⟨i, m | m | m⟩ <;>
        simp only [Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.transpose_smul, map_smul, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
          RingHom.id_apply] <;> ring
    · ext p b
      simp only [Matrix.of_apply, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.smul_mul, smul_eq_mul, RingHom.id_apply]
      ring

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- At most `dim E + 2 H d_h²` dimensions. -/
private theorem finrank_dirMap_B3 {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (Yl Zl : E →ₗ[ℝ] Matrix d d ℝ) {H dh : Type} [Fintype H] [Fintype dh]
    (Q K VV : H → Matrix d dh ℝ) (OO : H → Matrix dh d ℝ) :
    Module.finrank ℝ (LinearMap.range (dirMapB3 Yl Zl Q K VV OO))
      ≤ Module.finrank ℝ E + 2 * (Fintype.card H * Fintype.card dh ^ 2) := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- A direction with the products (4) or (6) and `Z' = 0` lies in the range of `dirMapB3`. -/
private theorem mem_range_dirMap_B3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Yl Zl : E →ₗ[ℝ] Matrix d d ℝ) {H dh : Type} [Fintype dh] [DecidableEq dh]
    {Q K VV : H → Matrix d dh ℝ} {OO : H → Matrix dh d ℝ}
    (hQ : ∀ i, ∃ M : Matrix dh d ℝ, M * Q i = 1) (hK : ∀ i, ∃ M : Matrix dh d ℝ, M * K i = 1)
    (hV : ∀ i, ∃ M : Matrix dh d ℝ, M * VV i = 1) (hO : ∀ i, ∃ M : Matrix d dh ℝ, OO i * M = 1)
    {cs : ℝ} (hcs : cs ≠ 0) (eE : E)
    (p : Matrix d d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) (hZ : Zl eE = p.1)
    (hΓ : ∀ i, cs • (headPart Sum.inl p.2.1 i * (K i)ᵀ
        + Q i * (headPart (Sum.inr ∘ Sum.inl) p.2.1 i)ᵀ)
      = -(Yl eE * (cs • (Q i * (K i)ᵀ))) - (cs • (Q i * (K i)ᵀ)) * (Yl eE)ᵀ)
    (hC : ∀ i, headPart (Sum.inr ∘ Sum.inr) p.2.1 i * OO i + VV i * headOutPart p.2.2 i
      = -(p.1 * (VV i * OO i))) :
    p ∈ LinearMap.range (dirMapB3 Yl Zl Q K VV OO) := by
  have hG : ∀ i, ∃ G : Matrix dh dh ℝ,
      headPart Sum.inl p.2.1 i + Yl eE * Q i = Q i * G ∧
      (headPart (Sum.inr ∘ Sum.inl) p.2.1 i + Yl eE * K i)ᵀ = -(G * (K i)ᵀ) := fun i => by
    obtain ⟨P', hP'⟩ := hQ i
    obtain ⟨Q', hQ'⟩ := hK i
    refine factor_B3 (P' := P') (Q' := Q'ᵀ) hP'
      (by rw [← Matrix.transpose_mul, hQ', Matrix.transpose_one]) ?_
    have e := hΓ i
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← smul_sub] at e
    have e' := smul_right_injective _ hcs e
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.transpose_mul,
      add_add_add_comm, e', Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  have hG' : ∀ i, ∃ G : Matrix dh dh ℝ,
      headPart (Sum.inr ∘ Sum.inr) p.2.1 i + p.1 * VV i = VV i * G ∧
      headOutPart p.2.2 i = -(G * OO i) := fun i => by
    obtain ⟨P', hP'⟩ := hV i
    obtain ⟨Q', hQ'⟩ := hO i
    refine factor_B3 (P' := P') (Q' := Q') hP' hQ' ?_
    rw [Matrix.add_mul, add_right_comm, hC, Matrix.mul_assoc]
    abel
  choose G hGQ hGK using hG
  choose G' hGV hGO using hG'
  refine ⟨(eE, G, G'), Prod.ext hZ (Prod.ext ?_ ?_)⟩
  · ext a j
    rcases j with ⟨i, m | m | m⟩
    · show (-(Yl eE * Q i) + Q i * G i) a m = headPart Sum.inl p.2.1 i a m
      rw [← hGQ, neg_add_eq_sub, add_sub_cancel_right]
    · show (-(Yl eE * K i) - K i * (G i)ᵀ) a m = headPart (Sum.inr ∘ Sum.inl) p.2.1 i a m
      have h1 := congrArg Matrix.transpose (hGK i)
      rw [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
        Matrix.transpose_transpose] at h1
      rw [sub_eq_add_neg, ← h1, neg_add_eq_sub, add_sub_cancel_right]
    · show (-(Zl eE * VV i) + VV i * G' i) a m = headPart (Sum.inr ∘ Sum.inr) p.2.1 i a m
      rw [← hGV, hZ, neg_add_eq_sub, add_sub_cancel_right]
  · ext r b
    exact (congrFun (congrFun (hGO r.1) r.2) b).symm

omit [Fintype T] [DecidableEq T] in
/-- **"The dimension":** the directions with the products (4) or (6) and `Z' = 0` lie in a space of
dimension at most `g + 2 H d_h²`. -/
private theorem exists_dirSpace_B3 (z : Bool) {H dh : Type} [Fintype H] [Fintype dh]
    [DecidableEq dh] {Q K VV : H → Matrix d dh ℝ} {OO : H → Matrix dh d ℝ}
    (hQ : ∀ i, ∃ M : Matrix dh d ℝ, M * Q i = 1) (hK : ∀ i, ∃ M : Matrix dh d ℝ, M * K i = 1)
    (hV : ∀ i, ∃ M : Matrix dh d ℝ, M * VV i = 1) (hO : ∀ i, ∃ M : Matrix d dh ℝ, OO i * M = 1)
    {cs : ℝ} (hcs : cs ≠ 0) :
    ∃ Ks : Submodule ℝ (Matrix d d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ),
      Module.finrank ℝ Ks ≤ symDim z d + 2 * (Fintype.card H * Fintype.card dh ^ 2) ∧
      ∀ (p : Matrix d d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) (q : ℝ),
        (z = false → q = 0) → (z = true → p.1 - q • 1 ∈ antisymmetric d) →
        (∀ i, cs • (headPart Sum.inl p.2.1 i * (K i)ᵀ
            + Q i * (headPart (Sum.inr ∘ Sum.inl) p.2.1 i)ᵀ)
          = -((p.1 - q • 1) * (cs • (Q i * (K i)ᵀ))) - (cs • (Q i * (K i)ᵀ)) * (p.1 - q • 1)ᵀ) →
        (∀ i, headPart (Sum.inr ∘ Sum.inr) p.2.1 i * OO i + VV i * headOutPart p.2.2 i
          = -(p.1 * (VV i * OO i))) → p ∈ Ks := by
  cases z
  · -- case (n): `Z` is any matrix
    refine ⟨LinearMap.range (dirMapB3 (E := Matrix d d ℝ) LinearMap.id LinearMap.id Q K VV OO),
      (finrank_dirMap_B3 _ _ _ _ _ _).trans (le_of_eq ?_), fun p q hq _ hΓ hC => ?_⟩
    · rw [Module.finrank_matrix, Module.finrank_self, mul_one]; simp [symDim, sq]
    · rw [hq rfl, zero_smul, sub_zero] at hΓ
      exact mem_range_dirMap_B3 _ _ hQ hK hV hO hcs p.1 p rfl hΓ hC
  · -- case (0): `Z = Y + c I`
    let Yl : (antisymmetric d × ℝ) →ₗ[ℝ] Matrix d d ℝ :=
      (antisymmetric d).subtype ∘ₗ LinearMap.fst ℝ _ _
    let Zl : (antisymmetric d × ℝ) →ₗ[ℝ] Matrix d d ℝ :=
      Yl + (LinearMap.toSpanSingleton ℝ _ (1 : Matrix d d ℝ)) ∘ₗ LinearMap.snd ℝ _ _
    refine ⟨LinearMap.range (dirMapB3 Yl Zl Q K VV OO),
      (finrank_dirMap_B3 _ _ _ _ _ _).trans (le_of_eq ?_), fun p q _ hY hΓ hC => ?_⟩
    · rw [Module.finrank_prod, finrank_antisymmetric, Module.finrank_self]; rfl
    · refine mem_range_dirMap_B3 Yl Zl hQ hK hV hO hcs (⟨p.1 - q • 1, hY rfl⟩, q) p ?_ hΓ hC
      show p.1 - q • 1 + q • 1 = p.1
      abel

/-! ### The analytic part -/

section AnalyticHelpers

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- An entry of an analytic matrix-valued function is analytic. -/
private theorem anEntry_B3 {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : AnalyticAt ℝ M p) (i : m) (j : n) : AnalyticAt ℝ (fun q => M q i j) p :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- A matrix-valued function with analytic entries is analytic. -/
private theorem anMk_B3 {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun q => M q i j) p) : AnalyticAt ℝ M p :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem anConst_B3 {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    AnalyticAt ℝ (fun _ : P => M) p := analyticAt_const

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem anMul_B3 {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {M : P → Matrix m n ℝ} {N : P → Matrix n o ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q * N q) p :=
  anMk_B3 fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (anEntry_B3 hM i k).fun_mul (anEntry_B3 hN k j)

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem anTranspose_B3 {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => (M q)ᵀ) p :=
  anMk_B3 fun i j => anEntry_B3 hM j i

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem anAdd_B3 {m n : Type*} [Fintype m] [Fintype n] {M N : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q + N q) p :=
  anMk_B3 fun i j => (anEntry_B3 hM i j).fun_add (anEntry_B3 hN i j)

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem anSmul_B3 {m n : Type*} [Fintype m] [Fintype n] {c : P → ℝ} {M : P → Matrix m n ℝ}
    (hc : AnalyticAt ℝ c p) (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => c q • M q) p :=
  anMk_B3 fun i j => hc.fun_mul (anEntry_B3 hM i j)

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem anSum_B3 {H m n : Type*} [Fintype H] [Fintype m] [Fintype n]
    {M : H → P → Matrix m n ℝ} (hM : ∀ i, AnalyticAt ℝ (M i) p) :
    AnalyticAt ℝ (fun q => ∑ i, M i q) p :=
  anMk_B3 fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => anEntry_B3 (hM k) i j

omit [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem anWeightDot_B3 {M N : P → Matrix T T ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => weightDot (M q) (N q)) p :=
  anMk_B3 fun t s => (anEntry_B3 hM t s).fun_mul ((anEntry_B3 hN t s).fun_sub
    (Finset.analyticAt_fun_sum _ fun r _ => (anEntry_B3 hM t r).fun_mul (anEntry_B3 hN t r)))

omit [DecidableEq T] [DecidableEq d] in
private theorem anTangent_B3 (Z : Matrix d d ℝ) {n : P → Matrix T d ℝ} (hn : AnalyticAt ℝ n p) :
    AnalyticAt ℝ (fun q => tangentRMS Z (n q)) p := by
  have hZ := anMul_B3 hn (analyticAt_const (v := Z))
  refine anMk_B3 fun t j => ?_
  show AnalyticAt ℝ (fun q => (n q * Z) t j
    - (((n q * Z) t ⬝ᵥ n q t) / (Fintype.card d : ℝ)) * n q t j) p
  refine (anEntry_B3 hZ t j).fun_sub (AnalyticAt.fun_mul (AnalyticAt.fun_div ?_ analyticAt_const ?_)
    (anEntry_B3 hn t j))
  · exact Finset.analyticAt_fun_sum _ fun i _ => (anEntry_B3 hZ t i).fun_mul (anEntry_B3 hn t i)
  · have : Nonempty d := ⟨j⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

end AnalyticHelpers

/-- Helper: a map `Ψ(h, y)` whose derivative in `h` at a point is injective maps open sets near this
point to open sets (inverse function theorem for `(h, y) ↦ (Ψ(h, y), y)`). -/
private theorem exists_openMap_B3 {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {Ψ : E × Y → E} {A : E × Y →L[ℝ] E} {x₀ : E × Y} (hΨ : HasStrictFDerivAt Ψ A x₀)
    (hA : ∀ h, A (h, 0) = 0 → h = 0) :
    ∃ V : Set (E × Y), IsOpen V ∧ x₀ ∈ V ∧ ∀ V' ⊆ V, IsOpen V' → IsOpen (Ψ '' V') := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  let L : E × Y →L[ℝ] E × Y := A.prod (ContinuousLinearMap.snd ℝ E Y)
  have hL : Function.Injective (L : E × Y →ₗ[ℝ] E × Y) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h2 : x.2 = 0 := congrArg Prod.snd hx
    have h1 : A x = 0 := congrArg Prod.fst hx
    have h3 : x = (x.1, 0) := Prod.ext rfl h2
    rw [h3] at h1
    rw [h3, hA _ h1]
    rfl
  let e : (E × Y) ≃L[ℝ] (E × Y) := (LinearEquiv.ofInjectiveEndo _ hL).toContinuousLinearEquiv
  have hΦ : HasStrictFDerivAt (fun x : E × Y => (Ψ x, x.2)) (e : E × Y →L[ℝ] E × Y) x₀ := by
    have h1 : HasStrictFDerivAt (fun x : E × Y => (Ψ x, x.2)) L x₀ :=
      hΨ.prodMk hasStrictFDerivAt_snd
    refine h1.congr_fderiv ?_
    ext x <;> rfl
  refine ⟨(hΦ.toOpenPartialHomeomorph _).source, (hΦ.toOpenPartialHomeomorph _).open_source,
    hΦ.mem_toOpenPartialHomeomorph_source, fun V' hV' ho => ?_⟩
  have h1 := (hΦ.toOpenPartialHomeomorph _).isOpen_image_of_subset_source ho hV'
  have h2 : Ψ '' V' = Prod.fst '' ((fun x : E × Y => (Ψ x, x.2)) '' V') := by
    rw [Set.image_image]
  rw [h2]
  exact isOpenMap_fst _ h1

/-- The factor between a row and its normalization. -/
private noncomputable def scB3 (z : Bool) (v : d → ℝ) : ℝ :=
  if z then Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + 0) else 1

omit [DecidableEq d] in
private theorem scB3_pos (z : Bool) {v : d → ℝ} (hv : v ≠ 0) : 0 < scB3 z v := by
  cases z
  · simp [scB3]
  · obtain ⟨j, -⟩ := Function.ne_iff.1 hv
    have h1 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
      (fun h0 => hv (dotProduct_self_eq_zero.1 h0.symm))
    have h2 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
    simp only [scB3, ite_true, add_zero]
    exact Real.sqrt_pos.2 (div_pos h1 h2)

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
private theorem chi0_row_B3 (z : Bool) (h : Matrix T d ℝ) (t : T) :
    chi0 z h t = (scB3 z (h t))⁻¹ • h t := by
  cases z
  · simp [chi0, scB3]
  · rfl

/-- The output of the heads at `chi0 z h`, with the weights `y`. -/
private noncomputable def outB3 (z : Bool) (sees : T → T → Prop) [DecidableRel sees] {H : Type}
    [Fintype H] (C : H → Matrix d d ℝ) (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    Matrix T d ℝ := headsOut C (offWeights sees x.2) (chi0 z x.1)

/-- Its derivative, as in `dotAttention`. -/
private noncomputable def dotB3 (z : Bool) (sees : T → T → Prop) [DecidableRel sees] {H : Type}
    [Fintype H] (Γ C Γd Cd : H → Matrix d d ℝ) (Z : Matrix d d ℝ)
    (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) : Matrix T d ℝ :=
  headsDot Γ C Γd Cd (offWeights sees x.2) (tangent0 z Z (chi0 z x.1)) (chi0 z x.1)

/-- The hidden states on which `chi0 z` is analytic. -/
private def domB3 (z : Bool) (T d : Type*) : Set (Matrix T d ℝ) := {h | z = true → ∀ t, h t ≠ 0}

omit [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem isOpen_domB3 (z : Bool) : IsOpen (domB3 z T d) := by
  cases z
  · have : domB3 false T d = Set.univ := Set.eq_univ_of_forall fun h h0 => by simp at h0
    rw [this]; exact isOpen_univ
  · have : domB3 true T d = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) :=
      Set.ext fun h => ⟨fun hh t _ => hh rfl t, fun hh _ t => hh t (Set.mem_univ t)⟩
    rw [this]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_compl_singleton

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
private theorem isPreconnected_domB3 (z : Bool) (hd : 2 ≤ Fintype.card d) :
    IsPreconnected (domB3 z T d) := by
  cases z
  · have : domB3 false T d = Set.univ := Set.eq_univ_of_forall fun h h0 => by simp at h0
    rw [this]
    exact (isPreconnected_univ : IsPreconnected (Set.univ : Set (T → d → ℝ)))
  · have : domB3 true T d = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) :=
      Set.ext fun h => ⟨fun hh t _ => hh rfl t, fun hh _ t => hh t (Set.mem_univ t)⟩
    rw [this]
    refine isPreconnected_univ_pi fun _ =>
      (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
    rw [rank_fun']
    exact_mod_cast hd

section Analytic

variable {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]
  {x : Matrix T d ℝ × (H → OffDiag sees → ℝ)}

omit [DecidableEq d] in
private theorem anChi_B3 (z : Bool) (hx : x.1 ∈ domB3 z T d) :
    AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => chi0 z x.1) x := by
  cases z
  · exact analyticAt_fst
  · exact AnalyticAt.comp (g := rmsNorm 0)
      (f := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.1)
      (analyticAt_rmsNorm_zero x.1 (hx rfl)) analyticAt_fst

omit [DecidableEq d] in
private theorem anWeights_B3 (i : H) :
    AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => offWeights sees x.2 i) x := by
  have hp : ∀ p, AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.2 i p) x :=
    fun p => by
      have h1 : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.2) x :=
        analyticAt_snd
      exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 i) p
  refine anMk_B3 fun t s => ?_
  simp only [offWeights, Matrix.of_apply]
  split_ifs
  · exact hp _
  · refine analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun p _ => ?_)
    split_ifs
    · exact hp _
    · exact analyticAt_const
  · exact analyticAt_const

omit [DecidableEq d] in
private theorem anOut_B3 (z : Bool) (C : H → Matrix d d ℝ) (hx : x.1 ∈ domB3 z T d) :
    AnalyticAt ℝ (outB3 z sees C) x :=
  anSum_B3 fun i => anMul_B3 (anMul_B3 (anWeights_B3 i) (anChi_B3 z hx)) (anConst_B3 _)

omit [DecidableEq d] in
private theorem anDot0_B3 (z : Bool) (Γ C Γd Cd : H → Matrix d d ℝ) (Z : Matrix d d ℝ)
    (hx : x.1 ∈ domB3 z T d) : AnalyticAt ℝ (dotB3 z sees Γ C Γd Cd Z) x := by
  have hn := anChi_B3 (sees := sees) (H := H) z hx
  have ht : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      tangent0 z Z (chi0 z x.1)) x := by
    cases z
    · exact anMul_B3 hn (anConst_B3 _)
    · exact anTangent_B3 Z hn
  exact anSum_B3 fun i => anAdd_B3 (anAdd_B3 (anMul_B3 (anMul_B3 (anWeightDot_B3 (anWeights_B3 i)
    (anAdd_B3 (anAdd_B3 (anMul_B3 (anMul_B3 ht (anConst_B3 _)) (anTranspose_B3 hn))
      (anMul_B3 (anMul_B3 hn (anConst_B3 _)) (anTranspose_B3 ht)))
      (anMul_B3 (anMul_B3 hn (anConst_B3 _)) (anTranspose_B3 hn)))) hn) (anConst_B3 _))
    (anMul_B3 (anMul_B3 (anWeights_B3 i) ht) (anConst_B3 _)))
    (anMul_B3 (anMul_B3 (anWeights_B3 i) hn) (anConst_B3 _))

omit [DecidableEq d] in
private theorem anScaled_B3 (z : Bool) (C : H → Matrix d d ℝ) (hx : ∀ t, x.1 t ≠ 0) :
    AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      (Matrix.of fun t => scB3 z (x.1 t) • outB3 z sees C x t : Matrix T d ℝ)) x := by
  have ho := anOut_B3 (sees := sees) z C (x := x) fun _ => hx
  refine anMk_B3 fun t j => ?_
  have h1 : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => scB3 z (x.1 t)) x := by
    cases z
    · exact analyticAt_const
    · have hr : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => x.1 t) x :=
        analyticAt_pi_iff.1 analyticAt_fst t
      have h2 := scB3_pos true (hx t)
      simp only [scB3, ite_true, add_zero] at h2 ⊢
      have h3 : AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
          (x.1 t ⬝ᵥ x.1 t) / (Fintype.card d : ℝ)) x := by
        simp only [div_eq_mul_inv]
        exact (anDot_B3 hr hr).fun_mul analyticAt_const
      exact ((Real.contDiffAt_sqrt (n := ⊤) (Real.sqrt_pos.1 h2).ne').analyticAt).comp
        (f := fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
          (x.1 t ⬝ᵥ x.1 t) / (Fintype.card d : ℝ)) h3
  exact h1.fun_mul (anEntry_B3 ho t j)

end Analytic

section Near

variable {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

omit [DecidableEq d] in
/-- With `y = 0` the output is `chi0 z h * S`. -/
private theorem outB3_zero (z : Bool) (C : H → Matrix d d ℝ) (h : Matrix T d ℝ) :
    outB3 z sees C (h, 0) = chi0 z h * ∑ i, C i := by
  simp only [outB3, headsOut, offWeights_zero_B3, Matrix.one_mul, Matrix.mul_sum]

omit [DecidableEq d] in
/-- With `y = 0` the derivative is `out Z' - c out`, row by row. -/
private theorem dotB3_zero_row (z : Bool) (Γ C Γd Cd : H → Matrix d d ℝ) {Z Zp : Matrix d d ℝ}
    (hZp : (∑ i, C i) * Zp = Z * (∑ i, C i) + ∑ i, Cd i) (h : Matrix T d ℝ) (t : T) :
    dotB3 z sees Γ C Γd Cd Z (h, 0) t = outB3 z sees C (h, 0) t ᵥ* Zp
      - (if z then quadB3 Z (chi0 z h t) else 0) • outB3 z sees C (h, 0) t := by
  have h1 : dotB3 z sees Γ C Γd Cd Z (h, 0)
      = tangent0 z Z (chi0 z h) * (∑ i, C i) + chi0 z h * ∑ i, Cd i := by
    simp only [dotB3, headsDot, offWeights_zero_B3, weightDot_one_B3, Matrix.zero_mul, zero_add,
      Matrix.one_mul, Finset.sum_add_distrib, Matrix.mul_sum]
  rw [h1, outB3_zero]
  show (tangent0 z Z (chi0 z h) * (∑ i, C i)) t + (chi0 z h * ∑ i, Cd i) t = _
  simp only [Matrix.mul_apply_eq_vecMul, tangent0_row_B3, tanB3, vecMul_vecMul, hZp, vecMul_add,
    sub_vecMul, smul_vecMul]
  abel

/-- The output with every row `t` multiplied by the factor between `h_t` and `chi0 z h`. -/
private noncomputable def scaledB3 (z : Bool) (sees : T → T → Prop) [DecidableRel sees] {H : Type}
    [Fintype H] (C : H → Matrix d d ℝ) (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    Matrix T d ℝ := Matrix.of fun t => scB3 z (x.1 t) • outB3 z sees C x t

/-- **The scaled output is an open map near `(1 v, 0)`:** at `y = 0` it is `h ↦ h S`. -/
private theorem scaled_open_B3 (z : Bool) (C : H → Matrix d d ℝ) {R : Matrix d d ℝ}
    (hSR : (∑ i, C i) * R = 1) {h₀ : Matrix T d ℝ}
    {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hh₀ : h₀ ∈ B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) :
    ∃ V : Set (Matrix T d ℝ × (H → OffDiag sees → ℝ)), IsOpen V ∧ (h₀, 0) ∈ V ∧
      (∀ V' ⊆ V, IsOpen V' → IsOpen (scaledB3 z sees C '' V')) ∧
      ∀ x ∈ V, x.1 ∈ B ∧ x.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 ∧
        scaledB3 z sees C x * R ∈ B := by
  have hΨ0 : ∀ k : Matrix T d ℝ, (∀ t, k t ≠ 0) → scaledB3 z sees C (k, 0) = k * ∑ i, C i :=
    fun k hk => by
    funext t
    show scB3 z (k t) • outB3 z sees C (k, 0) t = _
    rw [outB3_zero, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, chi0_row_B3,
      smul_vecMul, smul_smul, mul_inv_cancel₀ (scB3_pos z (hk t)).ne', one_smul]
  have hΨan : AnalyticAt ℝ (scaledB3 z sees C) (h₀, 0) :=
    anScaled_B3 z C (x := (h₀, 0)) (hB0 h₀ hh₀)
  obtain ⟨A, hΨd⟩ : ∃ A, HasStrictFDerivAt (scaledB3 z sees C) A (h₀, 0) :=
    ⟨_, hΨan.hasStrictFDerivAt⟩
  have hBn : B ∈ 𝓝 h₀ := hB.mem_nhds hh₀
  have hAinj : ∀ k : Matrix T d ℝ, A (k, 0) = 0 → k = 0 := by
    intro k hk
    -- the derivative along `(k, 0)` is `k S`
    have h1 : HasDerivAt (fun s : ℝ => ((h₀ + s • k, 0) :
        Matrix T d ℝ × (H → OffDiag sees → ℝ))) (k, 0) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add h₀
      rw [one_smul] at h2
      exact h2.prodMk (hasDerivAt_const _ _)
    have h3 : HasDerivAt (fun s : ℝ => scaledB3 z sees C (h₀ + s • k, 0)) (A (k, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hΨd.hasFDerivAt h1 (by simp)
    have h4 : (fun s : ℝ => h₀ * (∑ i, C i) + s • (k * ∑ i, C i))
        =ᶠ[𝓝 0] fun s : ℝ => scaledB3 z sees C (h₀ + s • k, 0) := by
      have h5 : Tendsto (fun s : ℝ => h₀ + s • k) (𝓝 0) (𝓝 h₀) := by
        have h6 : ContinuousAt (fun s : ℝ => h₀ + s • k) 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const k).const_add h₀).continuousAt
        have h7 := h6.tendsto
        simp only [zero_smul, add_zero] at h7
        exact h7
      filter_upwards [h5 hBn] with s hs
      rw [hΨ0 _ (hB0 _ hs), Matrix.add_mul, Matrix.smul_mul]
    have h8 : HasDerivAt (fun s : ℝ => h₀ * (∑ i, C i) + s • (k * ∑ i, C i)) (k * ∑ i, C i) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (k * ∑ i, C i)).const_add (h₀ * (∑ i, C i))
      rw [one_smul] at h2
      exact h2
    have h9 := (h3.congr_of_eventuallyEq h4).unique h8
    rw [hk] at h9
    rw [← Matrix.mul_one k, ← hSR, ← Matrix.mul_assoc, ← h9, Matrix.zero_mul]
  obtain ⟨V₀, hV₀, hmem₀, hopen⟩ := exists_openMap_B3 hΨd hAinj
  -- the points near `(h₀, 0)` for which `Ψ R` lies in `B`
  have e1 : ∀ᶠ x : Matrix T d ℝ × (H → OffDiag sees → ℝ) in 𝓝 (h₀, 0), x.1 ∈ B :=
    (hB.preimage continuous_fst).mem_nhds hh₀
  have e2 : ∀ᶠ x : Matrix T d ℝ × (H → OffDiag sees → ℝ) in 𝓝 (h₀, 0),
      x.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 :=
    (Metric.isOpen_ball.preimage continuous_snd).mem_nhds
      (show (0 : H → OffDiag sees → ℝ) ∈ Metric.ball 0 2 from Metric.mem_ball_self two_pos)
  have e3 : ∀ᶠ x : Matrix T d ℝ × (H → OffDiag sees → ℝ) in 𝓝 (h₀, 0),
      scaledB3 z sees C x * R ∈ B := by
    have h1 : AnalyticAt ℝ (fun x => scaledB3 z sees C x * R) (h₀, 0) :=
      anMul_B3 hΨan (anConst_B3 _)
    have h2 : scaledB3 z sees C (h₀, 0) * R = h₀ := by
      rw [hΨ0 _ (hB0 _ hh₀), Matrix.mul_assoc, hSR, Matrix.mul_one]
    exact h1.continuousAt.preimage_mem_nhds (by rw [h2]; exact hBn)
  obtain ⟨V₁, hV₁, hV₁o, hmem₁⟩ := eventually_nhds_iff.1 (e1.and (e2.and e3))
  exact ⟨V₀ ∩ V₁, hV₀.inter hV₁o, ⟨hmem₀, hmem₁⟩,
    fun V' hV' ho => hopen V' (fun x hx => (hV' hx).1) ho, fun x hx => hV₁ x hx.2⟩

/-- **The identity near `1 v` and `y = 0`** (the note's comparison with `π = I`): in every open set
of `(h, y)` near `(1 v, 0)` there is a point with `ẇ - out Z' ∈ Rad(out)`. -/
private theorem exists_near_B3 (z : Bool) (Γ C Γd Cd : H → Matrix d d ℝ) {Z Zp R : Matrix d d ℝ}
    (hSR : (∑ i, C i) * R = 1) (hRS : R * (∑ i, C i) = 1)
    (hZp : (∑ i, C i) * Zp = Z * (∑ i, C i) + ∑ i, Cd i) {h₀ : Matrix T d ℝ}
    {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hh₀ : h₀ ∈ B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0)
    {O U : Set (Matrix T d ℝ)}
    (hO : ∀ h ∈ B, ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2, outB3 z sees C (h, y) ∈ O)
    {F : Matrix T d ℝ → Matrix T d ℝ} (hOU : O ⊆ closure U)
    (hF : z = true → ∀ h ∈ U, ∀ c : T → ℝ, (∀ t, 0 < c t) → Matrix.of (fun t => c t • h t) ∈ U ∧
        Rad0 z h (F (Matrix.of fun t => c t • h t) - Matrix.of fun t => c t • F h t))
    (h : ∀ h ∈ B, ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2, outB3 z sees C (h, y) ∈ U →
      Rad0 z (outB3 z sees C (h, y)) (dotB3 z sees Γ C Γd Cd Z (h, y)
        - F (outB3 z sees C (h, y)))) :
    ∃ V : Set (Matrix T d ℝ × (H → OffDiag sees → ℝ)), IsOpen V ∧ (h₀, 0) ∈ V ∧
      ∀ V' ⊆ V, IsOpen V' → V'.Nonempty → ∃ x ∈ V', Rad0 z (outB3 z sees C x)
        (dotB3 z sees Γ C Γd Cd Z x - outB3 z sees C x * Zp) := by
  -- the scalings of the rows that are allowed in the two cases
  have hF' : ∀ g ∈ U, ∀ c : T → ℝ, (∀ t, 0 < c t) → (z = false → ∀ t, c t = 1) →
      Matrix.of (fun t => c t • g t) ∈ U ∧
        Rad0 z g (F (Matrix.of fun t => c t • g t) - Matrix.of fun t => c t • F g t) := by
    intro g hg c hc hc1
    cases z
    · have e : ∀ M : Matrix T d ℝ, (Matrix.of fun t => c t • M t : Matrix T d ℝ) = M := fun M => by
        funext t
        show c t • M t = M t
        rw [hc1 rfl t, one_smul]
      rw [e, e, sub_self]
      exact ⟨hg, fun t => ⟨0, by rw [zero_smul]; rfl, fun _ => rfl⟩⟩
    · exact hF rfl g hg c hc
  have hcl : ∀ g ∈ closure U, ∀ c : T → ℝ, (∀ t, 0 < c t) → (z = false → ∀ t, c t = 1) →
      Matrix.of (fun t => c t • g t) ∈ closure U := by
    intro g hg c hc hc1
    have hcont : Continuous fun M : T → d → ℝ => fun t => c t • M t :=
      continuous_pi fun t => (continuous_apply t).const_smul (c t)
    have h1 := map_mem_closure (f := fun M : T → d → ℝ => fun t => c t • M t) (s := U) (t := U)
      hcont hg fun M hM => (hF' M hM c hc hc1).1
    exact h1
  have hsc1 : ∀ v : d → ℝ, z = false → scB3 z v = 1 := fun v hz => by rw [hz]; rfl
  -- the scaled output `Ψ`, with `Ψ(h, 0) = h S`
  obtain ⟨V, hV, hmem, hopen, hV₁⟩ := scaled_open_B3 (sees := sees) z C hSR hB hh₀ hB0
  refine ⟨V, hV, hmem, fun V' hV' ho hne => ?_⟩
  -- a point of `V'` with `Ψ ∈ U`
  obtain ⟨x, hx, hxU⟩ : ∃ x ∈ V', scaledB3 z sees C x ∈ U := by
    obtain ⟨x₁, hx₁⟩ := hne
    have h1 := hV₁ x₁ (hV' hx₁)
    have h2 : scaledB3 z sees C x₁ ∈ closure U := hcl _ (hOU (hO x₁.1 h1.1 x₁.2 h1.2.1)) _
      (fun t => scB3_pos z (hB0 _ h1.1 t)) fun hz t => hsc1 _ hz
    obtain ⟨_, ⟨x, hx, rfl⟩, hxU⟩ := mem_closure_iff.1 h2 _
      (hopen V' hV' ho) ⟨x₁, hx₁, rfl⟩
    exact ⟨x, hx, hxU⟩
  obtain ⟨hxB, hxy, hx₂⟩ := hV₁ x (hV' hx)
  refine ⟨x, hx, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = outB3 z sees C x := ⟨_, rfl⟩
  have hr : ∀ t, 0 < scB3 z (x.1 t) := fun t => scB3_pos z (hB0 _ hxB t)
  have hgU : g ∈ U := by
    have h1 := (hF' _ hxU (fun t => (scB3 z (x.1 t))⁻¹) (fun t => inv_pos.2 (hr t))
      fun hz t => by rw [hsc1 _ hz, inv_one]).1
    have h2 : (Matrix.of fun t => (scB3 z (x.1 t))⁻¹ • scaledB3 z sees C x t : Matrix T d ℝ)
        = g := by
      funext t
      show (scB3 z (x.1 t))⁻¹ • scB3 z (x.1 t) • outB3 z sees C x t = g t
      rw [smul_smul, inv_mul_cancel₀ (hr t).ne', one_smul, hg]
    rwa [h2] at h1
  -- the hidden state `h₂ = Ψ R` has, with `y = 0`, the output `g` up to positive factors
  obtain ⟨h₂, hh₂⟩ : ∃ h₂, h₂ = scaledB3 z sees C x * R := ⟨_, rfl⟩
  rw [← hh₂] at hx₂
  obtain ⟨c, hc⟩ : ∃ c : T → ℝ, ∀ t, c t = (scB3 z (h₂ t))⁻¹ * scB3 z (x.1 t) :=
    ⟨_, fun _ => rfl⟩
  have hc0 : ∀ t, 0 < c t := fun t => by
    rw [hc]; exact mul_pos (inv_pos.2 (scB3_pos z (hB0 _ hx₂ t))) (hr t)
  have hc1 : z = false → ∀ t, c t = 1 := fun hz t => by
    rw [hc, hsc1 _ hz, hsc1 _ hz, inv_one, one_mul]
  have hout₂ : outB3 z sees C (h₂, 0) = Matrix.of fun t => c t • g t := by
    funext t
    have h1 : h₂ * (∑ i, C i) = scaledB3 z sees C x := by
      rw [hh₂, Matrix.mul_assoc, hRS, Matrix.mul_one]
    have h2 : h₂ t ᵥ* (∑ i, C i) = scaledB3 z sees C x t := by rw [← Matrix.mul_apply_eq_vecMul, h1]
    rw [outB3_zero, Matrix.mul_apply_eq_vecMul, chi0_row_B3, smul_vecMul, h2]
    show (scB3 z (h₂ t))⁻¹ • scB3 z (x.1 t) • outB3 z sees C x t = c t • g t
    rw [smul_smul, ← hc, hg]
  obtain ⟨hcgU, hhom⟩ := hF' g hgU c hc0 hc1
  have e1 := h x.1 hxB x.2 hxy (by rw [Prod.mk.eta, ← hg]; exact hgU)
  have e2 := h h₂ hx₂ 0 (Metric.mem_ball_self (by norm_num)) (by rw [hout₂]; exact hcgU)
  rw [Prod.mk.eta, ← hg] at e1
  rw [hout₂] at e2
  rw [← hg]
  intro t
  obtain ⟨α, hα, hα0⟩ := e1 t
  obtain ⟨β, hβ, hβ0⟩ := e2 t
  obtain ⟨γ, hγ, hγ0⟩ := hhom t
  have e4 := dotB3_zero_row (sees := sees) z Γ C Γd Cd hZp h₂ t
  rw [hout₂] at e4
  obtain ⟨q, hq⟩ : ∃ q, q = if z then quadB3 Z (chi0 z h₂ t) else 0 := ⟨_, rfl⟩
  rw [← hq] at e4
  have hct := (hc0 t).ne'
  refine ⟨α - q - β - γ / c t, ?_, fun hz => ?_⟩
  · show dotB3 z sees Γ C Γd Cd Z x t - (g * Zp) t = _
    rw [Matrix.mul_apply_eq_vecMul]
    funext j
    have a1 : dotB3 z sees Γ C Γd Cd Z x t j - F g t j = α * g t j := congrFun hα j
    have a2 : dotB3 z sees Γ C Γd Cd Z (h₂, 0) t j - F (Matrix.of fun t => c t • g t) t j
        = β * (c t * g t j) := congrFun hβ j
    have a3 : F (Matrix.of fun t => c t • g t) t j - c t * F g t j = γ * g t j := congrFun hγ j
    have a4 : dotB3 z sees Γ C Γd Cd Z (h₂, 0) t j
        = ((c t • g t) ᵥ* Zp) j - q * (c t * g t j) := congrFun e4 j
    rw [smul_vecMul, Pi.smul_apply, smul_eq_mul] at a4
    show dotB3 z sees Γ C Γd Cd Z x t j - (g t ᵥ* Zp) j = (α - q - β - γ / c t) * g t j
    refine mul_left_cancel₀ hct ?_
    have e5 : c t * ((α - q - β - γ / c t) * g t j)
        = c t * (α - q - β) * g t j - γ * g t j := by field_simp
    rw [e5]
    linear_combination c t * a1 - a2 - a3 + a4
  · have hq0 : q = 0 := by rw [hq, hz]; rfl
    rw [hα0 hz, hβ0 hz, hγ0 hz, hq0]
    simp

omit [DecidableEq d] in
/-- **From near `(1 v, 0)` to all hidden states and all weights:** an analytic function of `(h, y)`
that vanishes wherever `ẇ - out Z' ∈ Rad(out)` vanishes everywhere. -/
private theorem eq_zero_of_near_B3 (z : Bool) (hd : 2 ≤ Fintype.card d)
    {P : Matrix T d ℝ × (H → OffDiag sees → ℝ) → Prop} {h₀ : Matrix T d ℝ} (hh₀ : ∀ t, h₀ t ≠ 0)
    (hP : ∃ V : Set (Matrix T d ℝ × (H → OffDiag sees → ℝ)), IsOpen V ∧ (h₀, 0) ∈ V ∧
      ∀ V' ⊆ V, IsOpen V' → V'.Nonempty → ∃ x ∈ V', P x)
    {f : Matrix T d ℝ × (H → OffDiag sees → ℝ) → ℝ}
    (hf : ∀ x, x.1 ∈ domB3 z T d → AnalyticAt ℝ f x) (hPf : ∀ x, P x → f x = 0)
    {x : Matrix T d ℝ × (H → OffDiag sees → ℝ)} (hx : x.1 ∈ domB3 z T d) : f x = 0 := by
  obtain ⟨V, hV, hmem, hVP⟩ := hP
  have hD : IsPreconnected (domB3 z T d ×ˢ (Set.univ : Set (H → OffDiag sees → ℝ))) :=
    (isPreconnected_domB3 z hd).prod isPreconnected_univ
  have hDo : IsOpen (domB3 z T d ×ˢ (Set.univ : Set (H → OffDiag sees → ℝ))) :=
    (isOpen_domB3 z).prod isOpen_univ
  have hx₀ : ((h₀, 0) : Matrix T d ℝ × (H → OffDiag sees → ℝ))
      ∈ domB3 z T d ×ˢ (Set.univ : Set (H → OffDiag sees → ℝ)) := ⟨fun _ => hh₀, Set.mem_univ _⟩
  have hfa : AnalyticOnNhd ℝ f (domB3 z T d ×ˢ (Set.univ : Set (H → OffDiag sees → ℝ))) :=
    fun x hx => hf x hx.1
  have hev : f =ᶠ[𝓝 (h₀, 0)] 0 := by
    filter_upwards [(hV.inter hDo).mem_nhds ⟨hmem, hx₀⟩] with x' hx'
    by_contra hne
    -- `f ≠ 0` on an open set near `x'`
    have h1 : ∀ᶠ w in 𝓝 x', f w ≠ 0 := (hf x' hx'.2.1).continuousAt.eventually_ne hne
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h1
    obtain ⟨w, hw, hPw⟩ := hVP (V ∩ W) Set.inter_subset_left (hV.inter hWo) ⟨x', hx'.1, hxW⟩
    exact hW w hw.2 (hPf w hPw)
  exact hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD hx₀ hev ⟨hx, Set.mem_univ _⟩

end Near

/-! ### The values and outputs of the note -/

/-- Helper: a power of `3` is not a sum of other powers of `3`. -/
private theorem sum_pow_three_ne_B3 {A : Finset ℕ} {n : ℕ} (hn : n ∉ A) :
    ∑ a ∈ A, 3 ^ a ≠ 3 ^ n := by
  by_cases h : ∃ a ∈ A, n < a
  · obtain ⟨a, ha, hna⟩ := h
    have h1 : 3 ^ a ≤ ∑ a ∈ A, 3 ^ a :=
      Finset.single_le_sum (f := fun a => 3 ^ a) (fun _ _ => Nat.zero_le _) ha
    have h2 : 3 ^ n < 3 ^ a := Nat.pow_lt_pow_right (by norm_num) hna
    omega
  · push Not at h
    have h1 : A ⊆ Finset.range n := fun a ha => Finset.mem_range.2
      (lt_of_le_of_ne (h a ha) fun e => hn (e ▸ ha))
    have h2 : ∑ a ∈ A, 3 ^ a ≤ ∑ a ∈ Finset.range n, 3 ^ a :=
      Finset.sum_le_sum_of_subset h1
    have h3 : ∀ m : ℕ, 2 * ∑ a ∈ Finset.range m, 3 ^ a + 1 = 3 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have h4 := h3 n
    omega

/-- The diagonal of `C_i`: `τ 3^{e_i}` on the coordinates `J_i`. -/
private noncomputable def diagB3 {H dh : Type} [Fintype dh] (J : H → dh ↪ d) (e : H → ℕ) (τ : ℝ)
    (i : H) (p : d) : ℝ := if ∃ j, J i j = p then τ * 3 ^ e i else 0

omit [Fintype d] in
private theorem coordValues_mul_B3 {H dh : Type} [Fintype dh] (J : H → dh ↪ d) (e : H → ℕ) (τ : ℝ)
    (i : H) : coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)
      = diagonal (diagB3 J e τ i) := by
  ext a b
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, diagonal_apply, smul_eq_mul]
  simp only [coordValues, Matrix.of_apply, Matrix.transpose_apply, diagB3]
  by_cases h : ∃ j, J i j = a
  · obtain ⟨j, rfl⟩ := h
    rw [Finset.sum_eq_single j (fun k _ hk => by
      rw [ite_eq_right (fun h => hk ((J i).injective h).symm), zero_mul]) (by simp)]
    by_cases hb : J i j = b
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · rw [Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (fun h' => h ⟨k, h'.symm⟩), zero_mul]]
    simp [h]

omit [Fintype d] in
private theorem diagB3_nonneg {H dh : Type} [Fintype dh] (J : H → dh ↪ d) (e : H → ℕ) {τ : ℝ}
    (hτ : 0 < τ) (i : H) (p : d) : 0 ≤ diagB3 J e τ i p := by
  unfold diagB3; split_ifs <;> positivity

omit [Fintype d] in
/-- `S = ∑ C_i` has a positive diagonal. -/
private theorem diagB3_sum_pos {H dh : Type} [Fintype H] [Fintype dh] (J : H → dh ↪ d)
    (hJ : ∀ a : d, ∃ i j, J i j = a) (e : H → ℕ) {τ : ℝ} (hτ : 0 < τ) (p : d) :
    0 < ∑ i, diagB3 J e τ i p := by
  obtain ⟨i, hi⟩ := hJ p
  refine Finset.sum_pos' (fun i _ => diagB3_nonneg J e hτ i p) ⟨i, Finset.mem_univ i, ?_⟩
  rw [diagB3, ite_eq_left hi]
  positivity

omit [Fintype d] in
/-- `S - 2 C_i` has no zero on the diagonal. -/
private theorem diagB3_sub_ne {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh]
    (J : H → dh ↪ d) (hJ : ∀ a : d, ∃ i j, J i j = a) (e : H → ℕ) (he : Function.Injective e)
    {τ : ℝ} (hτ : 0 < τ) (i : H) (p : d) :
    ∑ k, diagB3 J e τ k p - 2 * diagB3 J e τ i p ≠ 0 := by
  by_cases hi : ∃ j, J i j = p
  swap
  · have h1 : diagB3 J e τ i p = 0 := ite_eq_right hi
    rw [h1, mul_zero, sub_zero]
    exact (diagB3_sum_pos J hJ e hτ p).ne'
  intro h0
  obtain ⟨A, hA⟩ : ∃ A : Finset H, A = (Finset.univ.erase i).filter fun k => ∃ j, J k j = p :=
    ⟨_, rfl⟩
  have h1 : ∑ k, diagB3 J e τ k p = diagB3 J e τ i p + τ * ∑ k ∈ A, (3 : ℝ) ^ e k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hA, Finset.sum_filter, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diagB3, mul_ite, mul_zero]
  have h2 : diagB3 J e τ i p = τ * 3 ^ e i := ite_eq_left hi
  rw [h1, h2] at h0
  have h3 : τ * (∑ k ∈ A, (3 : ℝ) ^ e k - 3 ^ e i) = 0 := by linear_combination h0
  have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hτ.ne')
  have h5 : ∑ k ∈ A, 3 ^ e k = 3 ^ e i := by exact_mod_cast h4
  refine sum_pow_three_ne_B3 (A := A.image e) (n := e i) ?_ ?_
  · intro h
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 h
    rw [hA, Finset.mem_filter] at hk
    exact Finset.ne_of_mem_erase hk.1 (he hki)
  · rw [Finset.sum_image fun _ _ _ _ h => he h]
    exact h5

/-- The three cases of a head: it is the only one; it does not write to some coordinate; there are
at least two heads, all of them on all coordinates. -/
private theorem diagB3_cases {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh]
    (J : H → dh ↪ d) (e : H → ℕ) {τ : ℝ} (hτ : 0 < τ) (i : H) :
    (∀ k, k = i) ∨ (∃ q, diagB3 J e τ i q = 0) ∨
      ∃ x s₀ : ℝ, x < s₀ ∧ ∀ p, diagB3 J e τ i p = x ∧ ∑ k, diagB3 J e τ k p = s₀ := by
  by_cases h1 : ∀ k, k = i
  · exact Or.inl h1
  by_cases h2 : ∃ q, diagB3 J e τ i q = 0
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  have h3 : Function.Surjective (J i) := fun q => by
    by_contra h
    exact h2 q (ite_eq_right h)
  have hcard : Fintype.card dh = Fintype.card d :=
    Fintype.card_of_bijective ⟨(J i).injective, h3⟩
  have h4 : ∀ k p, diagB3 J e τ k p = τ * 3 ^ e k := fun k p => by
    have h5 := ((Fintype.bijective_iff_injective_and_card (J k)).2 ⟨(J k).injective, hcard⟩).2 p
    exact ite_eq_left h5
  obtain ⟨k, hk⟩ := h1
  refine ⟨τ * 3 ^ e i, ∑ k, τ * 3 ^ e k, ?_, fun p => ⟨h4 i p, Finset.sum_congr rfl fun k _ =>
    h4 k p⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  refine lt_add_of_pos_right _ (Finset.sum_pos (fun _ _ => by positivity) ⟨k, ?_⟩)
  exact Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩

omit [DecidableEq d] in
/-- Helper: a matrix with as many columns as its rank has a left inverse. -/
private theorem exists_left_inv_B3 {dh : Type} [Fintype dh] [DecidableEq dh] {M : Matrix d dh ℝ}
    (h : M.rank = Fintype.card dh) : ∃ M' : Matrix dh d ℝ, M' * M = 1 :=
  Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 h)

private theorem coordValues_transpose_mul_B3 {dh : Type} [Fintype dh] [DecidableEq dh]
    (J : dh ↪ d) : (coordValues J)ᵀ * coordValues J = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [coordValues, Matrix.transpose_apply, Matrix.of_apply]
  simp [J.injective.eq_iff, eq_comm]

/-- **The products of the heads** (the note's (4) and (6)), from the identity near `(1 v, 0)`. -/
private theorem products_B3 (z : Bool) (hd : 2 ≤ Fintype.card d) {sees : T → T → Prop}
    [DecidableRel sees] {t₁ t₂ : T} (h12 : t₂ ≠ t₁ ∧ sees t₂ t₁)
    {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh]
    (J : H → dh ↪ d) (hJ : ∀ a : d, ∃ i j, J i j = a) (e : H → ℕ) (he : Function.Injective e)
    {τ : ℝ} (hτ : 0 < τ) [Nonempty dh] (Γ Γd Cd : H → Matrix d d ℝ) {Z Zp : Matrix d d ℝ}
    (hZp : diagonal (fun p => ∑ i, diagB3 J e τ i p) * Zp
      = Z * diagonal (fun p => ∑ i, diagB3 J e τ i p) + ∑ i, Cd i)
    {h₀ : Matrix T d ℝ} (hh₀ : ∀ t, h₀ t ≠ 0)
    (hP : ∃ V : Set (Matrix T d ℝ × (H → OffDiag sees → ℝ)), IsOpen V ∧ (h₀, 0) ∈ V ∧
      ∀ V' ⊆ V, IsOpen V' → V'.Nonempty → ∃ x ∈ V',
        Rad0 z (outB3 z sees (fun i => diagonal (diagB3 J e τ i)) x)
          (dotB3 z sees Γ (fun i => diagonal (diagB3 J e τ i)) Γd Cd Z x
            - outB3 z sees (fun i => diagonal (diagB3 J e τ i)) x * Zp)) :
    ∃ q : ℝ, (z = false → q = 0) ∧ (z = true → Z - q • 1 ∈ antisymmetric d) ∧
      (∀ i, Γd i = -((Z - q • 1) * Γ i) - Γ i * (Z - q • 1)ᵀ) ∧
      ∀ i, Cd i = -(Z * diagonal (diagB3 J e τ i)) + diagonal (diagB3 J e τ i) * Zp := by
  obtain ⟨C, hC⟩ : ∃ C : H → Matrix d d ℝ, C = fun i => diagonal (diagB3 J e τ i) := ⟨_, rfl⟩
  have hCi : ∀ i, C i = diagonal (diagB3 J e τ i) := fun i => by rw [hC]
  have hS : ∑ i, C i = diagonal (fun p => ∑ i, diagB3 J e τ i p) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab; simp [hC]
    · simp [hC, hab]
  rw [← hC] at hP
  -- the error in entry `(t, j)` is analytic, and so is the output
  have hEan : ∀ x : Matrix T d ℝ × (H → OffDiag sees → ℝ), x.1 ∈ domB3 z T d → ∀ j,
      AnalyticAt ℝ (fun x => (dotB3 z sees Γ C Γd Cd Z x - outB3 z sees C x * Zp) t₂ j) x :=
    fun x hx j => (anEntry_B3 (anDot0_B3 z Γ C Γd Cd Z hx) t₂ j).fun_sub
      (anEntry_B3 (anMul_B3 (anOut_B3 z C hx) (anConst_B3 Zp)) t₂ j)
  have hGan : ∀ x : Matrix T d ℝ × (H → OffDiag sees → ℝ), x.1 ∈ domB3 z T d → ∀ j,
      AnalyticAt ℝ (fun x => outB3 z sees C x t₂ j) x :=
    fun x hx j => anEntry_B3 (anOut_B3 z C hx) t₂ j
  -- the point with the rows `a` at `t₂` and `b` at `t₁`, and the weight `σ` in head `i`
  have hpt : ∀ (i : H) (a b : d → ℝ) (σ : ℝ),
      (z = true → a ⬝ᵥ a = Fintype.card d ∧ b ⬝ᵥ b = Fintype.card d) →
      ∃ x : Matrix T d ℝ × (H → OffDiag sees → ℝ), x.1 ∈ domB3 z T d ∧
        (dotB3 z sees Γ C Γd Cd Z x - outB3 z sees C x * Zp) t₂
          = errRowB3 z Z (Γ i) (Γd i) (C i) (Cd i) (∑ i, C i) (∑ i, Cd i) Zp a b σ ∧
        outB3 z sees C x t₂ = outRowB3 (∑ i, C i) (C i) a b σ := by
    intro i a b σ hab
    obtain ⟨h, hh⟩ : ∃ h : Matrix T d ℝ, h = fun t => if t = t₂ then a else b := ⟨_, rfl⟩
    have ha : h t₂ = a := by rw [hh]; exact ite_eq_left rfl
    have hb : h t₁ = b := by rw [hh]; exact ite_eq_right h12.1.symm
    have hsph : z = true → ∀ t, h t ⬝ᵥ h t = Fintype.card d := fun hz t => by
      rw [hh]
      show (if t = t₂ then a else b) ⬝ᵥ (if t = t₂ then a else b) = _
      split_ifs
      exacts [(hab hz).1, (hab hz).2]
    have hdom : h ∈ domB3 z T d := fun hz t h0 => by
      have h1 := hsph hz t
      rw [h0, zero_dotProduct] at h1
      have : (Fintype.card d : ℝ) ≠ 0 := by positivity
      exact this h1.symm
    have hchi : chi0 z h = h := by
      cases z
      · rfl
      · funext t; exact rmsRow_sphere_B3 hd (hsph rfl t)
    refine ⟨(h, Pi.single i (Pi.single ⟨(t₂, t₁), h12⟩ σ)), hdom, ?_, ?_⟩
    · simp only [dotB3, outB3, hchi]
      rw [offWeights_single_B3 sees h12, headsDot_sub_row_B3, ha, hb]
    · simp only [outB3, hchi]
      rw [offWeights_single_B3 sees h12, headsOut_movesB3_row, ha, hb]
      rfl
  cases z
  · -- case (n)
    have hrow : ∀ i (a b : d → ℝ) (σ : ℝ),
        errRowB3 false Z (Γ i) (Γd i) (C i) (Cd i) (∑ i, C i) (∑ i, Cd i) Zp a b σ = 0 := by
      intro i a b σ
      obtain ⟨x, hx, h1, -⟩ := hpt i a b σ (by simp)
      rw [← h1]
      funext j
      exact eq_zero_of_near_B3 false hd hh₀ hP (fun x hx => hEan x hx j) (fun x hPx => by
        obtain ⟨α, hα, hα0⟩ := hPx t₂
        rw [hα0 rfl, zero_smul] at hα
        exact congrFun hα j) hx
    have hprod := fun i => products_n_B3 (Z := Z) (Γ := Γ i) (C := C i) (Γd := Γd i) (Cd := Cd i)
      (S := ∑ i, C i) (Sd := ∑ i, Cd i) (Zp := Zp) (by
        intro h0
        obtain ⟨j⟩ := ‹Nonempty dh›
        have h1 := congrFun (congrFun h0 (J i j)) (J i j)
        rw [hCi, diagonal_apply_eq, diagB3, ite_eq_left ⟨j, rfl⟩] at h1
        exact (by positivity : τ * 3 ^ e i ≠ 0) h1) (by rw [hS]; exact hZp) (hrow i)
    refine ⟨0, fun _ => rfl, by simp, fun i => ?_, fun i => ?_⟩
    · rw [zero_smul, sub_zero]; exact (hprod i).1
    · rw [← hCi]; exact (hprod i).2
  · -- case (0)
    have hrow : ∀ i (a b : d → ℝ), a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
        ∀ (σ : ℝ) (j k : d),
        errRowB3 true Z (Γ i) (Γd i) (C i) (Cd i) (∑ i, C i) (∑ i, Cd i) Zp a b σ j
            * outRowB3 (∑ i, C i) (C i) a b σ k
          = errRowB3 true Z (Γ i) (Γd i) (C i) (Cd i) (∑ i, C i) (∑ i, Cd i) Zp a b σ k
            * outRowB3 (∑ i, C i) (C i) a b σ j := by
      intro i a b ha hb σ j k
      obtain ⟨x, hx, h1, h2⟩ := hpt i a b σ fun _ => ⟨ha, hb⟩
      rw [← h1, ← h2, ← sub_eq_zero]
      exact eq_zero_of_near_B3 true hd hh₀ hP
        (f := fun x => (dotB3 true sees Γ C Γd Cd Z x - outB3 true sees C x * Zp) t₂ j
            * outB3 true sees C x t₂ k
          - (dotB3 true sees Γ C Γd Cd Z x - outB3 true sees C x * Zp) t₂ k
            * outB3 true sees C x t₂ j)
        (fun x hx => ((hEan x hx j).fun_mul (hGan x hx k)).fun_sub
          ((hEan x hx k).fun_mul (hGan x hx j))) (fun x hPx => by
        obtain ⟨α, hα, -⟩ := hPx t₂
        have e1 := congrFun hα j
        have e2 := congrFun hα k
        simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
        rw [e1, e2]
        ring) hx
    obtain ⟨p₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
    have hprod := fun i => products_0_B3 hd (Z := Z) (Γ := Γ i) (Γd := Γd i) (Cd := Cd i)
      (Sd := ∑ i, Cd i) (Zp := Zp) (s := fun p => ∑ i, diagB3 J e τ i p) (c := diagB3 J e τ i)
      hZp (diagB3_sum_pos J hJ e hτ) (by
        obtain ⟨j⟩ := ‹Nonempty dh›
        exact ⟨J i j, by rw [diagB3, ite_eq_left ⟨j, rfl⟩]; positivity⟩)
      (diagB3_sub_ne J hJ e he hτ i) (by
        rcases diagB3_cases J e hτ i with h1 | h1 | h1
        · -- one head: `D = 0` from the start
          have hu : (Finset.univ : Finset H) = {i} :=
            Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ i, fun k _ => h1 k⟩
          have h2 := hZp
          simp only [hu, Finset.sum_singleton] at h2 ⊢
          refine Or.inl ⟨trivial, ?_⟩
          show Z * diagonal (fun p => diagB3 J e τ i p) + Cd i - _ = 0
          rw [← h2, sub_self]
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1))
      (by rw [← hS, ← hCi]; exact hrow i) (axB3_sphere p₀)
    obtain ⟨i₀, -⟩ := hJ p₀
    exact ⟨_, by simp, fun _ => (hprod i₀).1, fun i => (hprod i).2.1, fun i => (hprod i).2.2⟩

/-- **The count for an attention block** (the note's equations (3) to (6), and "The
dimension"): let every token see itself and let token `t₂` see another token `t₁`; let `Q_i`, `K_i`
have rank `d_h`, and let the values and outputs be `coordValues J_i` and
`τ 3^{e_i} (coordValues J_i)^⊤` with `τ > 0`, different `e_i`, and coordinates `J_i` that cover all
of `d`. Then `FreeCount` holds with `N = g + 2 H d_h²`, for every `λ > 0`, around every row `v`
without `v = 0`. -/
theorem freeCount_attention (z : Bool) (hd : 2 ≤ Fintype.card d) (sees : T → T → Prop)
    [DecidableRel sees] (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁)
    {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
    (Q K : H → Matrix d dh ℝ)
    (hQ : ∀ i, (Q i).rank = Fintype.card dh) (hK : ∀ i, (K i).rank = Fintype.card dh)
    (J : H → dh ↪ d) (hJ : ∀ a : d, ∃ i j, J i j = a) (e : H → ℕ) (he : Function.Injective e)
    (τ : ℝ) (hτ : 0 < τ) (lam : ℝ) (hlam : 0 < lam) (v : d → ℝ) (hv : v ≠ 0)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hBc : IsPreconnected B) (hvB : rowsEq T v ∈ B)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : ∀ h ∈ B, ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
        (offWeights sees y) (chi0 z h) ∈ O) :
    FreeCount z B (Metric.ball (0 : H → OffDiag sees → ℝ) 2)
      (fun p => headsOut (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
        (offWeights sees p.2) p.1)
      (dotAttention sees Q K (fun i => coordValues (J i))
        (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) lam)
      O (symDim z d + 2 * (Fintype.card H * Fintype.card dh ^ 2)) := by
  classical
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := by positivity
  obtain ⟨p₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hdh : Nonempty dh := by
    obtain ⟨-, j, -⟩ := hJ p₀
    exact ⟨j⟩
  have hcs : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  -- `S = diag(s)` and its inverse `R`
  obtain ⟨s, hsd⟩ : ∃ s : d → ℝ, s = fun p => ∑ i, diagB3 J e τ i p := ⟨_, rfl⟩
  have hs0 : ∀ p, 0 < s p := fun p => by rw [hsd]; exact diagB3_sum_pos J hJ e hτ p
  have hSR : diagonal s * diagonal (fun p => (s p)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun p => mul_inv_cancel₀ (hs0 p).ne')
  have hRS : diagonal (fun p => (s p)⁻¹) * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun p => inv_mul_cancel₀ (hs0 p).ne')
  have hS : ∑ i, diagonal (diagB3 J e τ i) = diagonal s := by
    ext a b
    rw [Matrix.sum_apply, hsd]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  -- `Ċ_i`, linear in the direction
  obtain ⟨Cd, hCd⟩ : ∃ Cd : (Matrix d d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ ×
      Matrix (H × dh) d ℝ) → H → Matrix d d ℝ, ∀ p i, Cd p i
        = headPart (Sum.inr ∘ Sum.inr) p.2.1 i * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)
          + coordValues (J i) * headOutPart p.2.2 i := ⟨_, fun _ _ => rfl⟩
  have hCda : ∀ p q i, Cd (p + q) i = Cd p i + Cd q i := fun p q i => by
    have h1 : headPart (Sum.inr ∘ Sum.inr) (p + q).2.1 i = headPart (Sum.inr ∘ Sum.inr) p.2.1 i
      + headPart (Sum.inr ∘ Sum.inr) q.2.1 i := rfl
    have h2 : headOutPart (p + q).2.2 i = headOutPart p.2.2 i + headOutPart q.2.2 i := rfl
    rw [hCd, hCd, hCd, h1, h2, Matrix.add_mul, Matrix.mul_add]
    abel
  have hCds : ∀ (c : ℝ) p i, Cd (c • p) i = c • Cd p i := fun c p i => by
    have h1 : headPart (Sum.inr ∘ Sum.inr) (c • p).2.1 i
      = c • headPart (Sum.inr ∘ Sum.inr) p.2.1 i := rfl
    have h2 : headOutPart (c • p).2.2 i = c • headOutPart p.2.2 i := rfl
    rw [hCd, hCd, h1, h2, Matrix.smul_mul, Matrix.mul_smul (coordValues (J i)), smul_add]
  -- **`Z' = S⁻¹ (Z S + Ṡ)`**
  let Zp : (Matrix d d ℝ × Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) →ₗ[ℝ]
      Matrix d d ℝ :=
    { toFun := fun p => diagonal (fun p => (s p)⁻¹) * (p.1 * diagonal s + ∑ i, Cd p i)
      map_add' := fun p q => by
        simp only [hCda, Prod.fst_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.mul_add]
        abel
      map_smul' := fun c p => by
        simp only [hCds, Prod.smul_fst, Matrix.smul_mul, ← Finset.smul_sum, ← smul_add,
          Matrix.mul_smul, RingHom.id_apply] }
  have hZp : ∀ p, diagonal s * Zp p = p.1 * diagonal s + ∑ i, Cd p i := fun p => by
    show diagonal s * (diagonal (fun p => (s p)⁻¹) * (p.1 * diagonal s + ∑ i, Cd p i)) = _
    rw [← Matrix.mul_assoc, hSR, Matrix.one_mul]
  -- left and right inverses of the factors
  have hQ' : ∀ i, ∃ M : Matrix dh d ℝ, M * (lam • Q i) = 1 := fun i => by
    obtain ⟨M, hM⟩ := exists_left_inv_B3 (hQ i)
    exact ⟨lam⁻¹ • M, by
      rw [Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]⟩
  have hO' : ∀ i, ∃ M : Matrix d dh ℝ, ((τ * 3 ^ e i) • (coordValues (J i))ᵀ) * M = 1 := fun i =>
    ⟨(τ * 3 ^ e i)⁻¹ • coordValues (J i), by
      have : τ * 3 ^ e i ≠ 0 := by positivity
      rw [Matrix.smul_mul, Matrix.mul_smul, coordValues_transpose_mul_B3, smul_smul,
        mul_inv_cancel₀ this, one_smul]⟩
  obtain ⟨Ks, hKs, hmem⟩ := exists_dirSpace_B3 z (Q := fun i => lam • Q i) (K := K)
    (VV := fun i => coordValues (J i)) (OO := fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) hQ'
    (fun i => exists_left_inv_B3 (hK i)) (fun i => ⟨_, coordValues_transpose_mul_B3 (J i)⟩) hO' hcs
  refine ⟨Zp, Ks, hKs, fun p U F hU hOU hF h => ?_⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : H → Matrix d d ℝ, Γ = fun i =>
      (Real.sqrt (Fintype.card dh))⁻¹ • (lam • Q i * (K i)ᵀ) := ⟨_, rfl⟩
  obtain ⟨Γd, hΓd⟩ : ∃ Γd : H → Matrix d d ℝ, Γd = fun i =>
      (Real.sqrt (Fintype.card dh))⁻¹ • (headPart Sum.inl p.2.1 i * (K i)ᵀ
        + lam • Q i * (headPart (Sum.inr ∘ Sum.inl) p.2.1 i)ᵀ) := ⟨_, rfl⟩
  have hCfun : (fun i => coordValues (J i) * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ))
      = fun i => diagonal (diagB3 J e τ i) := funext fun i => coordValues_mul_B3 J e τ i
  have hdot : ∀ (h : Matrix T d ℝ) (y : H → OffDiag sees → ℝ),
      dotAttention sees Q K (fun i => coordValues (J i))
        (fun i => (τ * 3 ^ e i) • (coordValues (J i))ᵀ) lam (chi0 z h, y)
        (tangent0 z p.1 (chi0 z h), p.2.1, p.2.2)
      = dotB3 z sees Γ (fun i => diagonal (diagB3 J e τ i)) Γd (Cd p) p.1 (h, y) := fun h y => by
    rw [← hCfun, hΓ, hΓd, show Cd p = fun i =>
      headPart (Sum.inr ∘ Sum.inr) p.2.1 i * ((τ * 3 ^ e i) • (coordValues (J i))ᵀ)
          + coordValues (J i) * headOutPart p.2.2 i from funext (hCd p)]
    rfl
  simp only [hdot, hCfun] at h hO ⊢
  -- the identity near `(1 v, 0)`, and the products of the heads
  have hnear := exists_near_B3 z Γ (fun i => diagonal (diagB3 J e τ i)) Γd (Cd p) (Z := p.1)
    (Zp := Zp p) (by rw [hS]; exact hSR) (by rw [hS]; exact hRS) (by rw [hS]; exact hZp p) hB hvB
    hB0 hO hOU hF h
  obtain ⟨q, hq0, hY, hΓq, hCq⟩ := products_B3 z hd ⟨h12.symm, hs⟩ J hJ e he hτ Γ Γd (Cd p)
    (by rw [← hsd]; exact hZp p) (hB0 _ hvB) hnear
  constructor
  · -- `ẇ - out Z' = -c out`
    intro h hh y _ t
    have h1 := headsDot_eq_B3 z (Γ := Γ) (C := fun i => diagonal (diagB3 J e τ i)) hq0
      hd0 hY hΓq hCq (offWeights sees y) (n := chi0 z h) (fun hz t => by
        rw [hz]; exact rmsNorm_zero_dotProduct_self h t (hB0 h hh t))
    refine ⟨-q, ?_, fun hz => by rw [hq0 hz, neg_zero]⟩
    refine (congrFun h1 t).trans ?_
    rw [neg_smul]
    rfl
  · -- the dimension
    intro h0
    refine hmem p q hq0 hY (fun i => ?_) fun i => ?_
    · have h1 := hΓq i
      rw [hΓ, hΓd] at h1
      exact h1
    · have h1 := hCq i
      rw [h0, Matrix.mul_zero, add_zero, hCd, ← coordValues_mul_B3] at h1
      exact h1
end Skips
