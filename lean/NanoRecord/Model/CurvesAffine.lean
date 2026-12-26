import NanoRecord.Model.Velocity
import NanoRecord.Model.SymmetriesLocal
import NanoRecord.Model.SymmetriesTables
import NanoRecord.Model.SymmetriesLayer10
import NanoRecord.Model.SymmetriesStream

/-!
# The tangent directions of (S4), of line 9 and of the last map of (S5) are velocities

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, the proof of
Step 5. Families whose map is affine in its parameter, and line 9.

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


/-- A constant curve has the velocity `0`. -/
private lemma attn_hasVelocity_const {ch hd q v : Type*} (a : AttnParams ch hd q v) :
    AttnParams.HasVelocity (fun _ => a) (0 : AttnParams ch hd q v) where
  WQ i x y := hasDerivAt_const 0 (a.WQ i x y)
  WK i x y := hasDerivAt_const 0 (a.WK i x y)
  WV i x y := hasDerivAt_const 0 (a.WV i x y)
  WO i x y := hasDerivAt_const 0 (a.WO i x y)
  s0 := hasDerivAt_const 0 a.s0
  s1 := hasDerivAt_const 0 a.s1

section Const

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg]

/-- A constant curve has the velocity `0`. -/
private lemma hasVelocity_const (θ : Params P pl hid V NB F cs cg) :
    Params.HasVelocity (fun _ => θ) (0 : Params P pl hid V NB F cs cg) where
  E_vel a b := hasDerivAt_const 0 (θ.E a b)
  D_vel a b := hasDerivAt_const 0 (θ.D a b)
  B_vel a b := hasDerivAt_const 0 (θ.B a b)
  Ev1_vel a b := hasDerivAt_const 0 (θ.Ev1 a b)
  Ev2_vel a b := hasDerivAt_const 0 (θ.Ev2 a b)
  Ev8_vel a b := hasDerivAt_const 0 (θ.Ev8 a b)
  Ev10_vel a b := hasDerivAt_const 0 (θ.Ev10 a b)
  a0_vel := attn_hasVelocity_const θ.a0
  a1_vel := attn_hasVelocity_const θ.a1
  a2_vel := attn_hasVelocity_const θ.a2
  a3_vel := attn_hasVelocity_const θ.a3
  a5_vel := attn_hasVelocity_const θ.a5
  a8_vel := attn_hasVelocity_const θ.a8
  a10_vel := attn_hasVelocity_const θ.a10
  Wr_vel a b c := hasDerivAt_const 0 (θ.Wr a b c)
  Ww_vel a b c := hasDerivAt_const 0 (θ.Ww a b c)
  ra_vel a := hasDerivAt_const 0 (θ.ra a)
  pa_vel a := hasDerivAt_const 0 (θ.pa a)
  rm_vel a := hasDerivAt_const 0 (θ.rm a)
  pm_vel a := hasDerivAt_const 0 (θ.pm a)
  lamS_vel := hasDerivAt_const 0 θ.lamS
  lamK_vel := hasDerivAt_const 0 θ.lamK
  ws_vel a := hasDerivAt_const 0 (θ.ws a)
  Γs_vel a b c := hasDerivAt_const 0 (θ.Γs a b c)
  Γu_vel a b c := hasDerivAt_const 0 (θ.Γu a b c)
  γ_vel := hasDerivAt_const 0 θ.γ
  Apre_vel a b := hasDerivAt_const 0 (θ.Apre a b)
  Bpre_vel a b := hasDerivAt_const 0 (θ.Bpre a b)
  bpre_vel a := hasDerivAt_const 0 (θ.bpre a)
  Apost_vel a b := hasDerivAt_const 0 (θ.Apost a b)
  Bpost_vel a b := hasDerivAt_const 0 (θ.Bpost a b)
  bpost_vel a := hasDerivAt_const 0 (θ.bpost a)
  Amu_vel a b := hasDerivAt_const 0 (θ.Amu a b)
  Bmu_vel a b := hasDerivAt_const 0 (θ.Bmu a b)
  bmu_vel a := hasDerivAt_const 0 (θ.bmu a)
  Anu_vel a b := hasDerivAt_const 0 (θ.Anu a b)
  Bnu_vel a b := hasDerivAt_const 0 (θ.Bnu a b)
  bnu_vel a := hasDerivAt_const 0 (θ.bnu a)
  Δ_vel a b c := hasDerivAt_const 0 (θ.Δ a b c)

/-- The zero of the parameters, field by field. -/
private lemma params_zero' :
    (0 : Params P pl hid V NB F cs cg) =
      { E := 0, D := 0, B := 0, Ev1 := 0, Ev2 := 0, Ev8 := 0, Ev10 := 0, a0 := 0, a1 :=
        0, a2 := 0, a3 := 0, a5 := 0, a8 := 0, a10 := 0, Wr := 0, Ww := 0, ra := 0, pa
        := 0, rm := 0, pm := 0, lamS := 0, lamK := 0, ws := 0, Γs := 0, Γu := 0, γ := 0,
        Apre := 0, Bpre := 0, bpre := 0, Apost := 0, Bpost := 0, bpost := 0, Amu := 0,
        Bmu := 0, bmu := 0, Anu := 0, Bnu := 0, bnu := 0, Δ := 0 } :=
  rfl

/-- The sum of two parameters, field by field. -/
private lemma params_add' (a b : Params P pl hid V NB F cs cg) :
    a + b =
      { E := a.E + b.E, D := a.D + b.D, B := a.B + b.B, Ev1 := a.Ev1 + b.Ev1, Ev2 :=
        a.Ev2 + b.Ev2, Ev8 := a.Ev8 + b.Ev8, Ev10 := a.Ev10 + b.Ev10, a0 := a.a0 + b.a0,
        a1 := a.a1 + b.a1, a2 := a.a2 + b.a2, a3 := a.a3 + b.a3, a5 := a.a5 + b.a5, a8
        := a.a8 + b.a8, a10 := a.a10 + b.a10, Wr := a.Wr + b.Wr, Ww := a.Ww + b.Ww, ra
        := a.ra + b.ra, pa := a.pa + b.pa, rm := a.rm + b.rm, pm := a.pm + b.pm, lamS :=
        a.lamS + b.lamS, lamK := a.lamK + b.lamK, ws := a.ws + b.ws, Γs := a.Γs + b.Γs,
        Γu := a.Γu + b.Γu, γ := a.γ + b.γ, Apre := a.Apre + b.Apre, Bpre := a.Bpre +
        b.Bpre, bpre := a.bpre + b.bpre, Apost := a.Apost + b.Apost, Bpost := a.Bpost +
        b.Bpost, bpost := a.bpost + b.bpost, Amu := a.Amu + b.Amu, Bmu := a.Bmu + b.Bmu,
        bmu := a.bmu + b.bmu, Anu := a.Anu + b.Anu, Bnu := a.Bnu + b.Bnu, bnu := a.bnu +
        b.bnu, Δ := a.Δ + b.Δ } :=
  rfl

/-- The vector of line 9 of (S5) as one parameter. -/
private lemma add_lamK_post (g : ℝ) (b : Matrix F (OutPost P) ℝ) (b' : OutPost P → ℝ) :
    ({ (0 : Params P pl hid V NB F cs cg) with lamK := g } +
        { (0 : Params P pl hid V NB F cs cg) with Bpost := b, bpost := b' })
      = { (0 : Params P pl hid V NB F cs cg) with lamK := g, Bpost := b, bpost := b' } := by
  rw [params_zero', params_add']
  simp only [add_zero, zero_add]

end Const

/-- `s ↦ a + s * x` has the derivative `x`. -/
private lemma hasDerivAt_add_mul (a x t : ℝ) : HasDerivAt (fun s : ℝ => a + s * x) x t := by
  have h := ((hasDerivAt_id' t).mul_const x).const_add a
  rwa [one_mul] at h

/-- `s ↦ a - s * x` has the derivative `-x`. -/
private lemma hasDerivAt_sub_mul (a x t : ℝ) : HasDerivAt (fun s : ℝ => a - s * x) (-x) t := by
  have h := ((hasDerivAt_id' t).mul_const x).const_sub a
  rwa [one_mul] at h

/-- The logistic function is positive. -/
private lemma sig_pos' (x : ℝ) : 0 < sig x := by
  unfold sig
  positivity

/-- The derivative of `s ↦ sig l / sig (l + s x)` at `0`. -/
private lemma hasDerivAt_sig_ratio (l x : ℝ) :
    HasDerivAt (fun s : ℝ => sig l / sig (l + s * x)) (-((1 - sig l) * x)) 0 := by
  have h1 : (fun s : ℝ => sig l / sig (l + s * x))
      = fun s => sig l * (1 + Real.exp (-(l + s * x))) := by
    funext s
    rw [show sig (l + s * x) = 1 / (1 + Real.exp (-(l + s * x))) from rfl, div_div_eq_mul_div,
      div_one]
  have h2 : HasDerivAt (fun s : ℝ => sig l * (1 + Real.exp (-(l + s * x))))
      (sig l * (Real.exp (-(l + 0 * x)) * -x)) 0 :=
    (((hasDerivAt_add_mul l x 0).neg.exp).const_add 1).const_mul (sig l)
  rw [h1]
  convert h2 using 1
  have h3 : sig l * (1 + Real.exp (-l)) = 1 := by
    unfold sig
    exact one_div_mul_cancel (by positivity)
  rw [zero_mul, add_zero]
  linear_combination x * h3

omit [DecidableEq P] in
/-- **Step 5, (S4)(a).** The summand is the velocity of a curve of parameters through `θ` that
keep the function. -/
theorem velocity_S4a (θ : Params P pl hid V NB F cs cg)
    (m : Fin 10 → F → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S4a θ m) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
      Bnu := Matrix.of fun f k => θ.Bnu f k + s * m k f
      Δ := fun f k g => θ.Δ f k g - s * m k f }, ?_, ?_, ?_⟩
  · have h1 : (Matrix.of fun f k => θ.Bnu f k + 0 * m k f) = θ.Bnu := by
      ext f k; rw [Matrix.of_apply, zero_mul, add_zero]
    have h2 : (fun f k g => θ.Δ f k g - 0 * m k f) = θ.Δ := by
      funext f k g; rw [zero_mul, sub_zero]
    simp only [h1, h2]
  · exact { hasVelocity_const θ with
      Bnu_vel := fun f k => hasDerivAt_add_mul (θ.Bnu f k) (m k f) 0
      Δ_vel := fun f k g => hasDerivAt_sub_mul (θ.Δ f k g) (m k f) 0 }
  · exact Filter.Eventually.of_forall fun s n c z => forward_S4a c θ z fun k f => s * m k f

/-- The column `(p, 0, -q, 0)` of the matrices `Ṁ` of (S4)(b). -/
private def colS4b (p q : ℝ) : Fin 4 → ℝ := ![p, 0, -q, 0]

/-- The matrix `1 + s Ṁ` with `Ṁ = (p, 0, -q, 0)ᵀ t`. -/
private def matS4b (p q s : ℝ) (t : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => (1 : Matrix (Fin 4) (Fin 4) ℝ) a b + s * (colS4b p q a * t b)

/-- The inverse of `1 + s Ṁ`. -/
private noncomputable def invS4b (p q s : ℝ) (t : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  matS4b p q (-(s / (1 + s * (p * t 0 - q * t 2)))) t

private lemma matS4b_mul (p q s r : ℝ) (t : Fin 4 → ℝ) :
    matS4b p q s t * matS4b p q r t
      = matS4b p q (s + r + s * r * (p * t 0 - q * t 2)) t := by
  ext a b
  rw [Matrix.mul_apply]
  have h1 : ∀ x : Fin 4 → ℝ, ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) a j * x j = x a := by
    intro x
    exact congrFun (Matrix.one_mulVec x) a
  have h2 : ∀ x : Fin 4 → ℝ, ∑ j, x j * (1 : Matrix (Fin 4) (Fin 4) ℝ) j b = x b := by
    intro x
    exact congrFun (Matrix.vecMul_one x) b
  have h3 : ∑ j, t j * colS4b p q j = p * t 0 - q * t 2 := by
    rw [Fin.sum_univ_four]
    change t 0 * p + t 1 * 0 + t 2 * -q + t 3 * 0 = _
    ring
  have h4 : ∀ j, matS4b p q s t a j * matS4b p q r t j b
      = (1 : Matrix (Fin 4) (Fin 4) ℝ) a j * matS4b p q r t j b
        + (s * colS4b p q a) * (t j * (1 : Matrix (Fin 4) (Fin 4) ℝ) j b)
        + (s * r * colS4b p q a * t b) * (t j * colS4b p q j) := by
    intro j
    unfold matS4b
    simp only [Matrix.of_apply]
    ring
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h1 fun j => matS4b p q r t j b, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3]
  unfold matS4b
  simp only [Matrix.of_apply]
  ring

private lemma matS4b_zero (p q : ℝ) (t : Fin 4 → ℝ) : matS4b p q 0 t = 1 := by
  ext a b
  rw [matS4b, Matrix.of_apply, zero_mul, add_zero]

private lemma matS4b_mul_inv (p q s : ℝ) (t : Fin 4 → ℝ)
    (h : 1 + s * (p * t 0 - q * t 2) ≠ 0) : matS4b p q s t * invS4b p q s t = 1 := by
  rw [invS4b, matS4b_mul, ← matS4b_zero p q t]
  congr 1
  field_simp
  ring

section Heads

omit [Fintype P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs]
  [Fintype cg]

/-- `Params.S4b` for all heads of the set `S`, each head `i` with its matrix `M i`, whose inverse
is `N i`. -/
private noncomputable def onS4b (θ : Params P pl hid V NB F cs cg) (S : Finset (Head P))
    (M N : Head P → Matrix (Fin 4) (Fin 4) ℝ) : Params P pl hid V NB F cs cg :=
  let T : Fin 4 → V → Chan P pl → ℝ := ![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10]
  { θ with
    Ev1 := fun v ch =>
      if ch.1 ∈ S ∧ ch.2.1 = 1 then ∑ b, M ch.1 0 b * T b v ch else θ.Ev1 v ch
    Ev8 := fun v ch =>
      if ch.1 ∈ S ∧ ch.2.1 = 1 then ∑ b, M ch.1 2 b * T b v ch else θ.Ev8 v ch
    Δ := fun f k g =>
      if g.1 ∈ S ∧ g.2 = 1 then
        match tableOf k with
        | some a =>
          (∑ b, N g.1 b a * (θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) g)) - θ.Bnu f k
        | none => θ.Δ f k g
      else θ.Δ f k g }

private lemma onS4b_empty (θ : Params P pl hid V NB F cs cg)
    (M N : Head P → Matrix (Fin 4) (Fin 4) ℝ) : onS4b θ ∅ M N = θ := by
  unfold onS4b
  simp only [Finset.notMem_empty, false_and, ite_false]

private lemma onS4b_insert (θ : Params P pl hid V NB F cs cg) (S : Finset (Head P))
    (M N : Head P → Matrix (Fin 4) (Fin 4) ℝ) (i : Head P) (hi : i ∉ S) (hN : (M i)⁻¹ = N i) :
    onS4b θ (insert i S) M N = (onS4b θ S M N).S4b i (M i) := by
  have hT : ∀ (v : V) (ch : Chan P pl), ch.1 = i → ∀ b,
      (![(onS4b θ S M N).Ev1, (onS4b θ S M N).Ev2, (onS4b θ S M N).Ev8,
        (onS4b θ S M N).Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
      = (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch := by
    intro v ch hc b
    have hn : ¬ (ch.1 ∈ S ∧ ch.2.1 = 1) := fun h => hi (hc ▸ h.1)
    fin_cases b
    · exact ite_eq_right hn
    · rfl
    · exact ite_eq_right hn
    · rfl
  have hrow : ∀ (old : V → Chan P pl → ℝ) (r : Fin 4),
      (fun (v : V) (ch : Chan P pl) => if ch.1 ∈ insert i S ∧ ch.2.1 = 1 then
          ∑ b, M ch.1 r b *
            (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
        else old v ch)
      = fun v ch => if ch.1 = i ∧ ch.2.1 = 1 then
          ∑ b, M i r b * (![(onS4b θ S M N).Ev1, (onS4b θ S M N).Ev2, (onS4b θ S M N).Ev8,
            (onS4b θ S M N).Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
        else if ch.1 ∈ S ∧ ch.2.1 = 1 then
          ∑ b, M ch.1 r b *
            (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
        else old v ch := by
    intro old r
    funext v ch
    by_cases h1 : ch.2.1 = 1
    · by_cases h2 : ch.1 = i
      · rw [ite_eq_left ⟨by rw [h2]; exact Finset.mem_insert_self i S, h1⟩,
          ite_eq_left ⟨h2, h1⟩, h2]
        exact Finset.sum_congr rfl fun b _ => by rw [hT v ch h2 b]
      · simp only [Finset.mem_insert, h1, h2, and_true, false_or, ite_false]
    · simp only [h1, and_false, ite_false]
  have hΔ : (onS4b θ (insert i S) M N).Δ = ((onS4b θ S M N).S4b i (M i)).Δ := by
    funext f k g
    have hD : g = (i, 1) → ∀ k', (onS4b θ S M N).Δ f k' g = θ.Δ f k' g := by
      intro hg k'
      have hn : ¬ (g.1 ∈ S ∧ g.2 = 1) := fun h => hi (by rw [hg] at h; exact h.1)
      exact ite_eq_right hn
    change (if g.1 ∈ insert i S ∧ g.2 = 1 then
        match tableOf k with
        | some a =>
          (∑ b, N g.1 b a * (θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) g)) - θ.Bnu f k
        | none => θ.Δ f k g
      else θ.Δ f k g)
      = if g = (i, 1) then
        match tableOf k with
        | some a =>
          (∑ b, (M i)⁻¹ b a * (θ.Bnu f (sourceOf b) + (onS4b θ S M N).Δ f (sourceOf b) g))
            - θ.Bnu f k
        | none => (onS4b θ S M N).Δ f k g
      else (onS4b θ S M N).Δ f k g
    by_cases hg : g = (i, 1)
    · have hg1 : g.1 = i := by rw [hg]
      rw [ite_eq_left ⟨by rw [hg1]; exact Finset.mem_insert_self i S, by rw [hg]⟩,
        ite_eq_left hg, hN, hg1]
      simp only [hD hg]
    · rw [ite_eq_right hg]
      change _ = if g.1 ∈ S ∧ g.2 = 1 then _ else _
      by_cases h1 : g.2 = 1
      · have h2 : g.1 ≠ i := fun h => hg (Prod.ext h h1)
        simp only [Finset.mem_insert, h1, h2, and_true, false_or]
      · simp only [h1, and_false, ite_false]
  have h1 := hrow θ.Ev1 0
  have h8 := hrow θ.Ev8 2
  unfold onS4b at h1 h8 hΔ ⊢
  unfold Params.S4b at hΔ ⊢
  simp only at h1 h8 hΔ ⊢
  rw [h1, h8, hΔ]

end Heads

private lemma matS4b_row_sum (p q s : ℝ) (t x : Fin 4 → ℝ) (a : Fin 4) :
    ∑ b, matS4b p q s t a b * x b = x a + s * (colS4b p q a * ∑ b, t b * x b) := by
  have h4 : ∀ b, matS4b p q s t a b * x b
      = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b * x b + s * colS4b p q a * (t b * x b) := by
    intro b
    unfold matS4b
    rw [Matrix.of_apply]
    ring
  rw [Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∑ b, (1 : Matrix (Fin 4) (Fin 4) ℝ) a b * x b = x a from
      congrFun (Matrix.one_mulVec x) a, mul_assoc]

private lemma matS4b_col_sum (p q s : ℝ) (t x : Fin 4 → ℝ) (a : Fin 4) :
    ∑ b, matS4b p q s t b a * x b = x a + s * (t a * (p * x 0 - q * x 2)) := by
  have h4 : ∀ b, matS4b p q s t b a * x b
      = x b * (1 : Matrix (Fin 4) (Fin 4) ℝ) b a + s * t a * (colS4b p q b * x b) := by
    intro b
    unfold matS4b
    rw [Matrix.of_apply]
    ring
  have h3 : ∑ b, colS4b p q b * x b = p * x 0 - q * x 2 := by
    rw [Fin.sum_univ_four]
    change p * x 0 + 0 * x 1 + -q * x 2 + 0 * x 3 = _
    ring
  rw [Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_add_distrib, ← Finset.mul_sum, h3,
    show ∑ b, x b * (1 : Matrix (Fin 4) (Fin 4) ℝ) b a = x a from
      congrFun (Matrix.vecMul_one x) a, mul_assoc]

private lemma hasDerivAt_row (p q : ℝ) (t x : Fin 4 → ℝ) (a : Fin 4) :
    HasDerivAt (fun s : ℝ => ∑ b, matS4b p q s t a b * x b)
      (colS4b p q a * ∑ b, t b * x b) 0 := by
  simp only [matS4b_row_sum]
  exact hasDerivAt_add_mul _ _ _

private lemma hasDerivAt_col (p q w : ℝ) (t x : Fin 4 → ℝ) (a : Fin 4) :
    HasDerivAt (fun s : ℝ => (∑ b, invS4b p q s t b a * x b) - w)
      (-(t a * (p * x 0 - q * x 2))) 0 := by
  simp only [invS4b, matS4b_col_sum]
  have h1 : HasDerivAt (fun s : ℝ => s / (1 + s * (p * t 0 - q * t 2))) 1 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).div (hasDerivAt_add_mul 1 (p * t 0 - q * t 2) 0)
      (by rw [zero_mul, add_zero]; exact one_ne_zero)
    convert h using 1
    rw [zero_mul, add_zero, sub_zero, mul_one, one_pow, div_one]
  have h2 := ((h1.neg.mul_const (t a * (p * x 0 - q * x 2))).const_add (x a)).sub_const w
  rwa [neg_one_mul] at h2

private lemma sourceOf_tableOf : ∀ (k : Fin 10) (a : Fin 4), tableOf k = some a →
    sourceOf a = k := by
  decide

/-- The matrices `1 + s Ṁ` satisfy the condition of (S4)(b) on `b_ν`. -/
private lemma vecMul_matS4b (b : Fin 10 → ℝ) (s : ℝ) (t : Fin 4 → ℝ) :
    (fun a => b (sourceOf a)) ᵥ* matS4b (b 7) (b 3) s t = fun a => b (sourceOf a) := by
  funext a
  have h := matS4b_col_sum (b 7) (b 3) s t (fun a => b (sourceOf a)) a
  change ∑ j, b (sourceOf j) * matS4b (b 7) (b 3) s t j a = b (sourceOf a)
  rw [Finset.sum_congr rfl fun j _ => mul_comm _ _, h]
  change b (sourceOf a) + s * (t a * (b 7 * b 3 - b 3 * b 7)) = b (sourceOf a)
  ring

/-- (S4)(b) with the matrix `1 + s Ṁ` keeps the function. -/
private lemma forward_matS4b (θ : Params P pl hid V NB F cs cg) (i : Head P) (p q s : ℝ)
    (t : Fin 4 → ℝ) (hp : θ.bnu 7 = p) (hq : θ.bnu 3 = q)
    (h : 1 + s * (p * t 0 - q * t 2) ≠ 0) {n : ℕ} (c : Consts n P pl V NB cs cg)
    (z : Fin n → V) (hlead : ∀ k, (c.leadG k).2.1 = 0) :
    forward c (θ.S4b i (matS4b p q s t)) z = forward c θ z := by
  subst hp hq
  refine forward_S4b c θ z i _
    (Matrix.isUnit_det_of_right_inverse (matS4b_mul_inv (θ.bnu 7) (θ.bnu 3) s t h)) ?_ ?_
    (vecMul_matS4b θ.bnu s t) hlead
  · funext b
    change (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 b + s * (0 * t b) = _
    rw [zero_mul, mul_zero, add_zero, Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]
  · funext b
    change (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 b + s * (0 * t b) = _
    rw [zero_mul, mul_zero, add_zero, Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]

/-- The curve of (S4)(b): every head `i` with the matrix `1 + s Ṁ_i`. -/
private noncomputable def curveS4b (θ : Params P pl hid V NB F cs cg) (t : Head P → Fin 4 → ℝ)
    (s : ℝ) : Params P pl hid V NB F cs cg :=
  onS4b θ Finset.univ (fun i => matS4b (θ.bnu 7) (θ.bnu 3) s (t i))
    (fun i => invS4b (θ.bnu 7) (θ.bnu 3) s (t i))

omit [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs]
  [Fintype cg] in
private lemma curveS4b_zero (θ : Params P pl hid V NB F cs cg) (t : Head P → Fin 4 → ℝ) :
    curveS4b θ t 0 = θ := by
  have hinv : ∀ i, invS4b (θ.bnu 7) (θ.bnu 3) 0 (t i) = 1 := by
    intro i
    rw [invS4b, zero_div, neg_zero, matS4b_zero]
  have hone : ∀ (a : Fin 4) (x : Fin 4 → ℝ),
      ∑ b, (1 : Matrix (Fin 4) (Fin 4) ℝ) a b * x b = x a :=
    fun a x => congrFun (Matrix.one_mulVec x) a
  have hone' : ∀ (a : Fin 4) (x : Fin 4 → ℝ),
      ∑ b, (1 : Matrix (Fin 4) (Fin 4) ℝ) b a * x b = x a := by
    intro a x
    rw [Finset.sum_congr rfl fun j _ => mul_comm _ _]
    exact congrFun (Matrix.vecMul_one x) a
  unfold curveS4b
  simp only [hinv, matS4b_zero]
  have h1 : (onS4b θ Finset.univ (fun _ => 1) fun _ => 1).Ev1 = θ.Ev1 := by
    funext v ch
    change (if _ then _ else _) = _
    split_ifs
    · exact hone 0 fun b => (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
    · rfl
  have h8 : (onS4b θ Finset.univ (fun _ => 1) fun _ => 1).Ev8 = θ.Ev8 := by
    funext v ch
    change (if _ then _ else _) = _
    split_ifs
    · exact hone 2 fun b => (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
    · rfl
  have hΔ : (onS4b θ Finset.univ (fun _ => 1) fun _ => 1).Δ = θ.Δ := by
    funext f k g
    change (if _ then _ else _) = _
    split_ifs
    · cases hk : tableOf k with
      | none => rfl
      | some a =>
        change (∑ b, (1 : Matrix (Fin 4) (Fin 4) ℝ) b a
          * (θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) g)) - θ.Bnu f k = _
        rw [hone' a fun b => θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) g,
          sourceOf_tableOf k a hk, add_sub_cancel_left]
    · rfl
  calc onS4b θ Finset.univ (fun _ => 1) (fun _ => 1)
      = { θ with
          Ev1 := (onS4b θ Finset.univ (fun _ => 1) fun _ => 1).Ev1
          Ev8 := (onS4b θ Finset.univ (fun _ => 1) fun _ => 1).Ev8
          Δ := (onS4b θ Finset.univ (fun _ => 1) fun _ => 1).Δ } := rfl
    _ = θ := by rw [h1, h8, hΔ]

omit [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs]
  [Fintype cg] in
private lemma curveS4b_velocity (θ : Params P pl hid V NB F cs cg) (t : Head P → Fin 4 → ℝ) :
    Params.HasVelocity (curveS4b θ t) (Tan.S4b θ t) :=
  { hasVelocity_const θ with
    Ev1_vel := fun v ch => by
      change HasDerivAt (fun s : ℝ => if ch.1 ∈ Finset.univ ∧ ch.2.1 = 1 then
          ∑ b, matS4b (θ.bnu 7) (θ.bnu 3) s (t ch.1) 0 b *
            (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
          else θ.Ev1 v ch)
        (if ch.2.1 = 1 then θ.bnu 7 * ∑ a, t ch.1 a *
          (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) a v ch else 0) 0
      simp only [Finset.mem_univ, true_and]
      split_ifs
      · exact hasDerivAt_row (θ.bnu 7) (θ.bnu 3) (t ch.1) (fun b =>
          (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch) 0
      · exact hasDerivAt_const _ _
    Ev8_vel := fun v ch => by
      change HasDerivAt (fun s : ℝ => if ch.1 ∈ Finset.univ ∧ ch.2.1 = 1 then
          ∑ b, matS4b (θ.bnu 7) (θ.bnu 3) s (t ch.1) 2 b *
            (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch
          else θ.Ev8 v ch)
        (if ch.2.1 = 1 then -(θ.bnu 3 * ∑ a, t ch.1 a *
          (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) a v ch) else 0) 0
      simp only [Finset.mem_univ, true_and]
      split_ifs
      · rw [← neg_mul]
        exact hasDerivAt_row (θ.bnu 7) (θ.bnu 3) (t ch.1) (fun b =>
          (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch) 2
      · exact hasDerivAt_const _ _
    Δ_vel := fun f k g => by
      change HasDerivAt (fun s : ℝ => if g.1 ∈ Finset.univ ∧ g.2 = 1 then
          match tableOf k with
          | some a => (∑ b, invS4b (θ.bnu 7) (θ.bnu 3) s (t g.1) b a *
              (θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) g)) - θ.Bnu f k
          | none => θ.Δ f k g
          else θ.Δ f k g)
        (if g.2 = 1 then
          match tableOf k with
          | some a => -(t g.1 a * (θ.bnu 7 * (θ.Bnu f 3 + θ.Δ f 3 g)
              - θ.bnu 3 * (θ.Bnu f 7 + θ.Δ f 7 g)))
          | none => 0
        else 0) 0
      simp only [Finset.mem_univ, true_and]
      split_ifs
      · cases tableOf k with
        | none => exact hasDerivAt_const _ _
        | some a =>
          exact hasDerivAt_col (θ.bnu 7) (θ.bnu 3) (θ.Bnu f k) (t g.1)
            (fun b => θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) g) a
      · exact hasDerivAt_const _ _ }

private lemma curveS4b_forward (θ : Params P pl hid V NB F cs cg) (t : Head P → Fin 4 → ℝ) :
    ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
      (∀ k, (c.leadG k).2.1 = 0) →
        forward c (curveS4b θ t s) z = forward c θ z := by
  have hne : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      1 + s * (θ.bnu 7 * t i 0 - θ.bnu 3 * t i 2) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    refine (hasDerivAt_add_mul 1 _ 0).continuousAt.eventually_ne ?_
    rw [zero_mul, add_zero]
    exact one_ne_zero
  filter_upwards [hne] with s hs n c z hlead
  have key : ∀ S : Finset (Head P),
      forward c (onS4b θ S (fun i => matS4b (θ.bnu 7) (θ.bnu 3) s (t i))
        (fun i => invS4b (θ.bnu 7) (θ.bnu 3) s (t i))) z = forward c θ z := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [onS4b_empty]
    | insert i S hi ih =>
      have hN := Matrix.inv_eq_right_inv
        (matS4b_mul_inv (θ.bnu 7) (θ.bnu 3) s (t i) (hs i))
      rw [onS4b_insert θ S (fun i => matS4b (θ.bnu 7) (θ.bnu 3) s (t i))
        (fun i => invS4b (θ.bnu 7) (θ.bnu 3) s (t i)) i hi hN]
      exact (forward_matS4b (onS4b θ S (fun i => matS4b (θ.bnu 7) (θ.bnu 3) s (t i))
        (fun i => invS4b (θ.bnu 7) (θ.bnu 3) s (t i))) i (θ.bnu 7) (θ.bnu 3) s (t i) rfl rfl
        (hs i) c z hlead).trans ih
  exact key Finset.univ

/-- **Step 5, (S4)(b), with `ŵ^g = b_ν[7] w_3^g − b_ν[3] w_7^g`.** The summand is the velocity of
a curve of parameters through `θ` that keep the function, where the gates read leading channels in
first groups. -/
theorem velocity_S4b (θ : Params P pl hid V NB F cs cg)
    (t : Head P → Fin 4 → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S4b θ t) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        (∀ k, (c.leadG k).2.1 = 0) →
          forward c (σ s) z = forward c θ z := by
  exact ⟨curveS4b θ t, curveS4b_zero θ t, curveS4b_velocity θ t, curveS4b_forward θ t⟩

/-- **Step 5, (S5), line 9.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L9 (θ : Params P pl hid V NB F cs cg)
    (g9 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L9 θ g9) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  have hd : ∀ (a : ℝ) (o : OutPost P), HasDerivAt
      (fun s : ℝ => a * if o = OutPost.κ then sig θ.lamK / sig (θ.lamK + s * g9) else 1)
      ((Pi.single OutPost.κ (-((1 - sig θ.lamK) * g9)) : OutPost P → ℝ) o * a) 0 := by
    intro a o
    by_cases ho : o = OutPost.κ
    · subst ho
      rw [Pi.single_eq_same]
      simp only [ite_true]
      have h := (hasDerivAt_sig_ratio θ.lamK g9).const_mul a
      rwa [mul_comm a] at h
    · rw [Pi.single_eq_of_ne ho, zero_mul]
      simp only [ite_eq_right ho]
      exact hasDerivAt_const _ _
  refine ⟨fun s => Params.scalePost { θ with lamK := θ.lamK + s * g9 }
      fun o => if o = OutPost.κ then sig θ.lamK / sig (θ.lamK + s * g9) else 1, ?_, ?_, ?_⟩
  · have h0 : θ.lamK + 0 * g9 = θ.lamK := by rw [zero_mul, add_zero]
    have h1 : ∀ o : OutPost P,
        (if o = OutPost.κ then sig θ.lamK / sig θ.lamK else 1) = 1 := by
      intro o
      rw [div_self (sig_pos' θ.lamK).ne', ite_self]
    simp only [h0, h1, Params.scalePost, mul_one]
  · unfold Tan.L9 Params.wtPost
    rw [add_lamK_post]
    exact { hasVelocity_const θ with
      lamK_vel := hasDerivAt_add_mul _ _ _
      Bpost_vel := fun f o => hd (θ.Bpost f o) o
      bpost_vel := fun o => hd (θ.bpost o) o }
  · exact Filter.Eventually.of_forall fun s n c z =>
      forward_S5_line9 c θ z (θ.lamK + s * g9)

omit [DecidableEq P] in
/-- **Step 5, (S5), the last map (line 18).** The summand is the velocity of a curve of parameters
through `θ` that keep the function. -/
theorem velocity_L18 (θ : Params P pl hid V NB F cs cg)
    (g18 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L18 θ g18) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
      Bmu := Matrix.of fun f k =>
        if k = 10 then θ.Bmu f 10 - (s * g18) * θ.Bmu f 8 else θ.Bmu f k
      bmu := fun k =>
        if k = 3 then θ.bmu 3 + 10 * (s * g18)
        else if k = 10 then θ.bmu 10 - (s * g18) * θ.bmu 8 else θ.bmu k }, ?_, ?_, ?_⟩
  · have h1 : (Matrix.of fun f k =>
        if k = 10 then θ.Bmu f 10 - (0 * g18) * θ.Bmu f 8 else θ.Bmu f k) = θ.Bmu := by
      ext f k
      rw [Matrix.of_apply]
      split_ifs with h
      · rw [h, zero_mul, zero_mul, sub_zero]
      · rfl
    have h2 : (fun k => if k = 3 then θ.bmu 3 + 10 * (0 * g18)
        else if k = 10 then θ.bmu 10 - (0 * g18) * θ.bmu 8 else θ.bmu k) = θ.bmu := by
      funext k
      split_ifs with h h'
      · rw [h, zero_mul, mul_zero, add_zero]
      · rw [h', zero_mul, zero_mul, sub_zero]
      · rfl
    simp only [h1, h2]
  · have hd : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a - (s * g18) * b) (-(g18 * b)) 0 := by
      intro a b
      simp only [mul_assoc]
      exact hasDerivAt_sub_mul a (g18 * b) 0
    exact { hasVelocity_const θ with
      Bmu_vel := fun f k => by
        change HasDerivAt
          (fun s : ℝ => if k = 10 then θ.Bmu f 10 - (s * g18) * θ.Bmu f 8 else θ.Bmu f k)
          (if k = 10 then -(g18 * θ.Bmu f 8) else 0) 0
        split_ifs
        · exact hd _ _
        · exact hasDerivAt_const _ _
      bmu_vel := fun k => by
        change HasDerivAt (fun s : ℝ => if k = 3 then θ.bmu 3 + 10 * (s * g18)
            else if k = 10 then θ.bmu 10 - (s * g18) * θ.bmu 8 else θ.bmu k)
          (if k = 3 then 10 * g18 else if k = 10 then -(g18 * θ.bmu 8) else 0) 0
        split_ifs
        · simp only [mul_left_comm (10 : ℝ)]
          exact hasDerivAt_add_mul _ _ _
        · exact hd _ _
        · exact hasDerivAt_const _ _ }
  · exact Filter.Eventually.of_forall fun s n c z => forward_S5_last c θ z (s * g18)

end NanoRecord
