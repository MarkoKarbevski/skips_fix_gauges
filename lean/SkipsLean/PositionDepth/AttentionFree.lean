import SkipsLean.PositionDepth.Defs

/-!
# The weights of an attention block with a position kernel become free variables

The statement of `DepthMixed/AttentionFree.lean` for scores with one matrix `Γ_i(t, s)` for every
pair of tokens and a fixed bias `b_i(t, s)`. On a ray `n = x ξ`, `x → ∞`, the weight of token `t` on
token `s` in head `i` is `e^{b_i(t,s)} e^{-r x²}` times a common factor, with
`r = ξ_t Γ_i(t,w) ξ_w^⊤ - ξ_t Γ_i(t,s) ξ_s^⊤` for the token `w` with the largest score. In a
rational relation between these rates the pair `{t, s}` of two different tokens occurs through
`ξ_t (∑_i q_i Γ_i(t,s) + q'_i Γ_i(s,t)^⊤) ξ_s^⊤`, so for generic `ξ` the rates are linearly
independent over `ℚ` when the matrices `Γ_i(t,s)` and `Γ_i(s,t)^⊤` are. The matrices `Γ_i(t,t)` need
no condition, and the bias only multiplies the small terms by positive constants.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d : Type*} [Fintype T] [Fintype d]

/-! ### Analytic functions with values in matrices -/

section AnalyticHelpers

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- An entry of an analytic matrix-valued function is analytic. -/
private lemma anEntry_pf {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : AnalyticAt ℝ M p) (i : m) (j : n) : AnalyticAt ℝ (fun q => M q i j) p :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

/-- A matrix-valued function with analytic entries is analytic. -/
private lemma anMk_pf {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun q => M q i j) p) : AnalyticAt ℝ M p :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j

private lemma anConst_pf {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    AnalyticAt ℝ (fun _ : P => M) p := analyticAt_const

private lemma anMul_pf {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {M : P → Matrix m n ℝ} {N : P → Matrix n o ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q * N q) p :=
  anMk_pf fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (anEntry_pf hM i k).fun_mul (anEntry_pf hN k j)

private lemma anTranspose_pf {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => (M q)ᵀ) p :=
  anMk_pf fun i j => anEntry_pf hM j i

private lemma anAdd_pf {m n : Type*} [Fintype m] [Fintype n] {M N : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q + N q) p :=
  anMk_pf fun i j => (anEntry_pf hM i j).fun_add (anEntry_pf hN i j)

private lemma anSmul_pf {m n : Type*} [Fintype m] [Fintype n] {c : P → ℝ} {M : P → Matrix m n ℝ}
    (hc : AnalyticAt ℝ c p) (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => c q • M q) p :=
  anMk_pf fun i j => hc.fun_mul (anEntry_pf hM i j)

private lemma anSum_pf {H m n : Type*} [Fintype H] [Fintype m] [Fintype n]
    {M : H → P → Matrix m n ℝ} (hM : ∀ i, AnalyticAt ℝ (M i) p) :
    AnalyticAt ℝ (fun q => ∑ i, M i q) p :=
  anMk_pf fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => anEntry_pf (hM k) i j

private lemma anWeightDot_pf {M N : P → Matrix T T ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => weightDot (M q) (N q)) p :=
  anMk_pf fun t s => (anEntry_pf hM t s).fun_mul ((anEntry_pf hN t s).fun_sub
    (Finset.analyticAt_fun_sum _ fun r _ => (anEntry_pf hM t r).fun_mul (anEntry_pf hN t r)))

private lemma anTangent_pf (Z : Matrix d d ℝ) {n : P → Matrix T d ℝ} (hn : AnalyticAt ℝ n p) :
    AnalyticAt ℝ (fun q => tangentRMS Z (n q)) p := by
  have hZ := anMul_pf hn (analyticAt_const (v := Z))
  refine anMk_pf fun t j => ?_
  show AnalyticAt ℝ (fun q => (n q * Z) t j
    - (((n q * Z) t ⬝ᵥ n q t) / (Fintype.card d : ℝ)) * n q t j) p
  refine (anEntry_pf hZ t j).fun_sub (AnalyticAt.fun_mul (AnalyticAt.fun_div ?_ analyticAt_const ?_)
    (anEntry_pf hn t j))
  · exact Finset.analyticAt_fun_sum _ fun i _ => (anEntry_pf hZ t i).fun_mul (anEntry_pf hn t i)
  · have : Nonempty d := ⟨j⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The derivative of an analytic function, at a point and on a vector that move analytically. -/
private lemma anFderiv_pf {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x v : P → E}
    (hf : AnalyticAt ℝ f (x p)) (hx : AnalyticAt ℝ x p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun q => fderiv ℝ f (x q) (v q)) p :=
  -- the evaluation `(L, v) ↦ L v` is a continuous bilinear map
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (fderiv ℝ f (x p), v p)).comp₂
    (f := fun q => fderiv ℝ f (x q)) (hf.fderiv.comp hx) hv

/-- The derivative in the second variable, at a point and on a vector that move analytically. -/
private lemma anFderivSnd_pf {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {Ψ : E × F → G} {a : P → E} {b v : P → F}
    (hΨ : AnalyticAt ℝ Ψ (a p, b p)) (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun q => fderiv ℝ (fun y => Ψ (a q, y)) (b q) (v q)) p := by
  have h1 : AnalyticAt ℝ (fun q => fderiv ℝ Ψ (a q, b q) ((0 : E), v q)) p :=
    anFderiv_pf (x := fun q => (a q, b q)) hΨ (ha.prod hb) (analyticAt_const.prod hv)
  refine h1.congr ?_
  have hev : ∀ᶠ q in 𝓝 p, AnalyticAt ℝ Ψ (a q, b q) :=
    (ha.prod hb).continuousAt.preimage_mem_nhds ((isOpen_analyticAt ℝ Ψ).mem_nhds hΨ)
  filter_upwards [hev] with q hq
  have h2 := (hq.differentiableAt.hasFDerivAt.comp (b q)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (a q) (b q))).fderiv
  exact (DFunLike.congr_fun h2 (v q)).symm

/-- The derivative in the first variable at a fixed point, as a function of the second. -/
private lemma anFderivFst_pf {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {Ψ : E × F → G} {a η : E} {b : P → F}
    (hΨ : AnalyticAt ℝ Ψ (a, b p)) (hb : AnalyticAt ℝ b p) :
    AnalyticAt ℝ (fun q => fderiv ℝ (fun x => Ψ (x, b q)) a η) p := by
  have h1 : AnalyticAt ℝ (fun q => fderiv ℝ Ψ (a, b q) (η, (0 : F))) p :=
    anFderiv_pf (x := fun q => (a, b q)) hΨ (analyticAt_const.prod hb) analyticAt_const
  refine h1.congr ?_
  have hev : ∀ᶠ q in 𝓝 p, AnalyticAt ℝ Ψ (a, b q) :=
    (analyticAt_const.prod hb).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℝ Ψ).mem_nhds hΨ)
  filter_upwards [hev] with q hq
  have h2 := (hq.differentiableAt.hasFDerivAt.comp a
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) a (b q))).fderiv
  exact (DFunLike.congr_fun h2 η).symm

/-- The bilinear function `x_t G y_s^⊤` of two rows of analytic matrices is analytic. -/
private lemma anBilin_pf {M N : P → Matrix T d ℝ} (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p)
    (G : Matrix d d ℝ) (t s : T) : AnalyticAt ℝ (fun q => (M q t ᵥ* G) ⬝ᵥ N q s) p :=
  Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_mul
    (Finset.analyticAt_fun_sum _ fun a _ => (anEntry_pf hM t a).fun_mul analyticAt_const)
    (anEntry_pf hN s j)

end AnalyticHelpers

/-! ### The left side as an analytic function of the weights and of the hidden state -/

/-- `(π, n) ↦ pairHeadsLHS` is analytic. -/
private lemma analyticOnNhd_headsLHS_pf {L : ℕ} {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L} (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (Z : Matrix d d ℝ) :
    AnalyticOnNhd ℝ (fun x : (H → Matrix T T ℝ) × Matrix T d ℝ =>
      pairHeadsLHS A θ k η Γ C Γd Cd Z x.1 x.2) Set.univ := by
  intro x _
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact analyticOnNhd_rmsNorm hε
  have hn : AnalyticAt ℝ (fun x : (H → Matrix T T ℝ) × Matrix T d ℝ => x.2) x := analyticAt_snd
  have hπ : ∀ i, AnalyticAt ℝ (fun x : (H → Matrix T T ℝ) × Matrix T d ℝ => x.1 i) x := fun i =>
    analyticAt_pi_iff.1 analyticAt_fst i
  have hc : ∀ M : Matrix d d ℝ,
      AnalyticAt ℝ (fun _ : (H → Matrix T T ℝ) × Matrix T d ℝ => M) x := fun M => analyticAt_const
  have hout : AnalyticAt ℝ (fun x : (H → Matrix T T ℝ) × Matrix T d ℝ => headsOut C x.1 x.2) x :=
    anSum_pf fun i => anMul_pf (anMul_pf (hπ i) hn) (hc _)
  have ht := anTangent_pf Z hn
  have hQ : ∀ i, AnalyticAt ℝ (fun x : (H → Matrix T T ℝ) × Matrix T d ℝ =>
      pairScoreDot Γ Γd (tangentRMS Z x.2) x.2 i) x := fun i =>
    anMk_pf fun t s => ((anBilin_pf ht hn (Γ i t s) t s).fun_add
      (anBilin_pf hn ht (Γ i t s) t s)).fun_add (anBilin_pf hn hn (Γd i t s) t s)
  have hdot : AnalyticAt ℝ (fun x : (H → Matrix T T ℝ) × Matrix T d ℝ =>
      pairHeadsDot Γ C Γd Cd x.1 (tangentRMS Z x.2) x.2) x :=
    anSum_pf fun i => anAdd_pf (anAdd_pf
      (anMul_pf (anMul_pf (anWeightDot_pf (hπ i) (hQ i)) hn) (hc _))
      (anMul_pf (anMul_pf (hπ i) ht) (hc _))) (anMul_pf (anMul_pf (hπ i) hn) (hc _))
  have h1 := anFderiv_pf (f := fun h : Matrix T d ℝ => suffix A 0 θ k h)
    (analyticOnNhd_suffix_of_analytic A θ hχa hf k _ (Set.mem_univ _)) hout hdot
  have h2 := anFderivFst_pf (a := θ) (η := η)
    (Ψ := fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k p.2)
    (analyticOnNhd_suffix_prod_of_analytic (dIn := dIn) (dOut := dOut) A hχa hf k _
      (Set.mem_univ _)) hout
  exact anAdd_pf h1 h2

/-! ### The left side on a ray `n = t ξ`, in the variable `s = 1/t` -/

/-- `t^{-3}` times the tangent `n Z - ⟨n Z, n⟩ n / d` at `n = t ξ`, with `s = 1/t`. -/
private noncomputable def tangentS_pf (Z : Matrix d d ℝ) (ξ : Matrix T d ℝ) (s : ℝ) :
    Matrix T d ℝ :=
  s ^ 2 • (ξ * Z) + (-1 : ℝ) • Matrix.of fun t j =>
    (((ξ * Z) t ⬝ᵥ ξ t) / (Fintype.card d : ℝ)) * ξ t j

/-- `t^{-4}` times the derivative of the scores at `n = t ξ`, with `s = 1/t`. -/
private noncomputable def scoreS_pf {H : Type*} (Γ Γd : H → T → T → Matrix d d ℝ) (Z : Matrix d d ℝ)
    (ξ : Matrix T d ℝ) (s : ℝ) (i : H) : Matrix T T ℝ :=
  Matrix.of fun t r => (tangentS_pf Z ξ s t ᵥ* Γ i t r) ⬝ᵥ ξ r
    + (ξ t ᵥ* Γ i t r) ⬝ᵥ tangentS_pf Z ξ s r + s ^ 2 * ((ξ t ᵥ* Γd i t r) ⬝ᵥ ξ r)

/-- `t^{-5}` times the derivative of the output of the heads at `n = t ξ`, with `s = 1/t`. -/
private noncomputable def headsDotS_pf {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (Z : Matrix d d ℝ) (ξ : Matrix T d ℝ) (s : ℝ) (π : H → Matrix T T ℝ) : Matrix T d ℝ :=
  ∑ i, (weightDot (π i) (scoreS_pf Γ Γd Z ξ s i) * ξ * C i
    + s ^ 2 • (π i * tangentS_pf Z ξ s * C i) + s ^ 4 • (π i * ξ * Cd i))

omit [Fintype T] in
private lemma tangentRMS_smul_pf (Z : Matrix d d ℝ) (ξ : Matrix T d ℝ) {t : ℝ} (ht : t ≠ 0) :
    tangentRMS Z (t • ξ) = t ^ 3 • tangentS_pf Z ξ (1 / t) := by
  ext τ j
  have h1 : (t • ξ * Z) τ = t • (ξ * Z) τ := by rw [Matrix.smul_mul]; rfl
  have h2 : (t • ξ) τ = t • ξ τ := rfl
  show (t • ξ * Z) τ j - (((t • ξ * Z) τ ⬝ᵥ (t • ξ) τ) / (Fintype.card d : ℝ)) * (t • ξ) τ j
    = t ^ 3 * ((1 / t) ^ 2 * (ξ * Z) τ j
      + (-1 : ℝ) * ((((ξ * Z) τ ⬝ᵥ ξ τ) / (Fintype.card d : ℝ)) * ξ τ j))
  rw [h1, h2, smul_dotProduct, dotProduct_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h3 : t ^ 3 * (1 / t) ^ 2 = t := by field_simp
  linear_combination (-(ξ * Z) τ j) * h3

private lemma weightDot_smul_pf (P Q : Matrix T T ℝ) (c : ℝ) :
    weightDot P (c • Q) = c • weightDot P Q := by
  ext t s
  show P t s * (c * Q t s - ∑ r, P t r * (c * Q t r)) = c * (P t s * (Q t s - ∑ r, P t r * Q t r))
  have h : ∑ r, P t r * (c * Q t r) = c * ∑ r, P t r * Q t r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h]
  ring

omit [Fintype T] in
private lemma pairScoreDot_smul_pf {H : Type*} (Γ Γd : H → T → T → Matrix d d ℝ) (Z : Matrix d d ℝ)
    (ξ : Matrix T d ℝ) {t : ℝ} (ht : t ≠ 0) (i : H) :
    pairScoreDot Γ Γd (t ^ 3 • tangentS_pf Z ξ (1 / t)) (t • ξ) i
      = t ^ 4 • scoreS_pf Γ Γd Z ξ (1 / t) i := by
  ext τ r
  have h1 : (t • ξ) τ = t • ξ τ := rfl
  have h2 : (t • ξ) r = t • ξ r := rfl
  have h3 : ∀ a, (t ^ 3 • tangentS_pf Z ξ (1 / t)) a = t ^ 3 • tangentS_pf Z ξ (1 / t) a :=
    fun _ => rfl
  show ((t ^ 3 • tangentS_pf Z ξ (1 / t)) τ ᵥ* Γ i τ r) ⬝ᵥ (t • ξ) r
      + ((t • ξ) τ ᵥ* Γ i τ r) ⬝ᵥ (t ^ 3 • tangentS_pf Z ξ (1 / t)) r
      + ((t • ξ) τ ᵥ* Γd i τ r) ⬝ᵥ (t • ξ) r
    = t ^ 4 * ((tangentS_pf Z ξ (1 / t) τ ᵥ* Γ i τ r) ⬝ᵥ ξ r
      + (ξ τ ᵥ* Γ i τ r) ⬝ᵥ tangentS_pf Z ξ (1 / t) r
      + (1 / t) ^ 2 * ((ξ τ ᵥ* Γd i τ r) ⬝ᵥ ξ r))
  rw [h1, h2, h3, h3]
  simp only [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have h4 : t ^ 4 * (1 / t) ^ 2 = t ^ 2 := by field_simp
  linear_combination (-((ξ τ ᵥ* Γd i τ r) ⬝ᵥ ξ r)) * h4

private lemma pairHeadsDot_smul_pf {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (Z : Matrix d d ℝ) (ξ : Matrix T d ℝ) (π : H → Matrix T T ℝ) {t : ℝ} (ht : t ≠ 0) :
    pairHeadsDot Γ C Γd Cd π (tangentRMS Z (t • ξ)) (t • ξ)
      = t ^ 5 • headsDotS_pf Γ C Γd Cd Z ξ (1 / t) π := by
  rw [tangentRMS_smul_pf Z ξ ht]
  unfold pairHeadsDot headsDotS_pf
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairScoreDot_smul_pf Γ Γd Z ξ ht, weightDot_smul_pf]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · congr 1; ring
  · congr 1; field_simp
  · congr 1; field_simp

/-- The left side at `n = t ξ`, up to the factor `t^4`, as a function of `s = 1/t` and of the
weights `π`. -/
private noncomputable def lhsS_pf {L : ℕ} {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    [DecidableEq d] (ε : ℝ) (A : Arch T d L) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (Z : Matrix d d ℝ) (ξ : Matrix T d ℝ) (s : ℝ) (π : H → Matrix T T ℝ) : Matrix T dOut ℝ :=
  fderiv ℝ (fun h' : Matrix T d ℝ => scaledSuffix A ε 1 θ k (s, h')) (headsOut C π ξ)
      (headsDotS_pf Γ C Γd Cd Z ξ s π)
    + s ^ 4 • fderiv ℝ (fun θ' : Params A dIn dOut =>
        scaledSuffix A ε 1 θ' k (s, headsOut C π ξ)) θ η

private lemma pairHeadsLHS_smul_pf {L : ℕ} {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L} (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (Z : Matrix d d ℝ) (π : H → Matrix T T ℝ) (ξ : Matrix T d ℝ) {t : ℝ} (ht : 0 < t) :
    pairHeadsLHS A θ k η Γ C Γd Cd Z π (t • ξ)
      = t ^ 4 • lhsS_pf ε A θ k η Γ C Γd Cd Z ξ (1 / t) π := by
  have hout : headsOut C π (t • ξ) = t ^ 1 • headsOut C π ξ := by
    unfold headsOut
    rw [Finset.smul_sum, pow_one]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  have h1 := fderiv_suffix_pow_smul A hε hχ hf θ k ht 1 (headsOut C π ξ)
    (t ^ 5 • headsDotS_pf Γ C Γd Cd Z ξ (1 / t) π)
  have h2 := fderiv_params_suffix_pow_smul A hχ θ η k ht 1 (headsOut C π ξ)
  unfold pairHeadsLHS lhsS_pf
  rw [pairHeadsDot_smul_pf Γ C Γd Cd Z ξ π ht.ne', hout]
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  have h3 := map_smul (fderiv ℝ (fun h' : Matrix T d ℝ => scaledSuffix A ε 1 θ k (1 / t, h'))
    (headsOut C π ξ)) (t ^ 5) (headsDotS_pf Γ C Γd Cd Z ξ (1 / t) π)
  have e1 : (1 / t) ^ 1 * t ^ 5 = t ^ 4 := by field_simp
  have e2 : t ^ 4 * (1 / t) ^ 4 = 1 := by field_simp
  show (1 / t) ^ 1 • (fderiv ℝ (fun h' : Matrix T d ℝ => scaledSuffix A ε 1 θ k (1 / t, h'))
    (headsOut C π ξ)) (t ^ 5 • headsDotS_pf Γ C Γd Cd Z ξ (1 / t) π) + _ = _
  rw [smul_add, smul_smul, e2, one_smul]
  congr 1
  refine (congrArg ((1 / t) ^ 1 • ·) h3).trans ?_
  show (1 / t) ^ 1 • (t ^ 5 • _) = _
  rw [smul_smul, e1]

/-- Along weights that depend analytically on `q`, and with `s` analytic in `q`, the scaled left
side is analytic at a point where no row of the output of the heads vanishes, also at `s = 0`. -/
private lemma analyticAt_lhsS_pf {L : ℕ} {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L} (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ)
    (Z : Matrix d d ℝ) (ξ : Matrix T d ℝ) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {s : P → ℝ} {π : P → H → Matrix T T ℝ} (hs : AnalyticAt ℝ s p)
    (hπ : ∀ i, AnalyticAt ℝ (fun q => π q i) p) (hrow : ∀ t, headsOut C (π p) ξ t ≠ 0) :
    AnalyticAt ℝ (fun q => lhsS_pf ε A θ k η Γ C Γd Cd Z ξ (s q) (π q)) p := by
  have hout : AnalyticAt ℝ (fun q => headsOut C (π q) ξ) p :=
    anSum_pf fun i => anMul_pf (anMul_pf (hπ i) (anConst_pf _)) (anConst_pf _)
  have htan : AnalyticAt ℝ (fun q => tangentS_pf Z ξ (s q)) p :=
    anAdd_pf (anSmul_pf (hs.fun_pow 2) (anConst_pf _)) (anConst_pf _)
  have hQ : ∀ i, AnalyticAt ℝ (fun q => scoreS_pf Γ Γd Z ξ (s q) i) p := fun i =>
    anMk_pf fun t r => ((anBilin_pf htan (anConst_pf ξ) (Γ i t r) t r).fun_add
      (anBilin_pf (anConst_pf ξ) htan (Γ i t r) t r)).fun_add
      ((hs.fun_pow 2).fun_mul analyticAt_const)
  have hdot : AnalyticAt ℝ (fun q => headsDotS_pf Γ C Γd Cd Z ξ (s q) (π q)) p :=
    anSum_pf fun i => anAdd_pf (anAdd_pf
      (anMul_pf (anMul_pf (anWeightDot_pf (hπ i) (hQ i)) (anConst_pf _)) (anConst_pf _))
      (anSmul_pf (hs.fun_pow 2) (anMul_pf (anMul_pf (hπ i) htan) (anConst_pf _))))
      (anSmul_pf (hs.fun_pow 4) (anMul_pf (anMul_pf (hπ i) (anConst_pf _)) (anConst_pf _)))
  have hΨ := analyticAt_scaledSuffix A hε hχ hf 1 θ k (s p) (headsOut C (π p) ξ) hrow
  have hΨ' : AnalyticAt ℝ (fun z : ℝ × Matrix T d ℝ => scaledSuffix A ε 1 θ k z)
      (s p, headsOut C (π p) ξ) :=
    AnalyticAt.comp_of_eq (f := fun z : ℝ × Matrix T d ℝ => (θ, z)) hΨ
      (analyticAt_const.prod analyticAt_id) rfl
  have h1 := anFderivSnd_pf (Ψ := fun z : ℝ × Matrix T d ℝ => scaledSuffix A ε 1 θ k z)
    hΨ' hs hout hdot
  have h2 := anFderivFst_pf (a := θ) (η := η) (b := fun q => (s q, headsOut C (π q) ξ))
    (Ψ := fun x : Params A dIn dOut × ℝ × Matrix T d ℝ => scaledSuffix A ε 1 x.1 k x.2)
    hΨ (hs.prod hout)
  exact anAdd_pf h1 (anSmul_pf (hs.fun_pow 4) h2)

/-! ### Generic hidden states -/

/-- An analytic function that is not identically zero is not zero on a dense set. -/
private lemma dense_ne_zero_of_analytic_pf {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ x, f x ≠ 0) : Dense {x | f x ≠ 0} := by
  intro x
  by_contra hx
  obtain ⟨y, hy⟩ := hne
  -- near a point outside the closure, `f` is zero, so it is zero everywhere
  have h0 : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with z hz
    by_contra hz'
    exact hz (subset_closure hz')
  exact hy (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) h0 (Set.mem_univ y))

/-- The scores without the bias, `ξ_t Γ_i(t, s) ξ_s^⊤`. -/
private def scoreQ_pf {H : Type*} (Γ : H → T → T → Matrix d d ℝ) (ξ : Matrix T d ℝ) (i : H)
    (t s : T) : ℝ :=
  (ξ t ᵥ* Γ i t s) ⬝ᵥ ξ s

/-- A rational combination of the scores with row sums `0` is not the zero polynomial in `ξ`: its
part in the rows `t ≠ s` is `∑_i ξ_t (λ_{its} Γ_i(t,s) + λ_{ist} Γ_i(s,t)^⊤) ξ_s^⊤`. -/
private lemma exists_scores_ne_zero_pf {H : Type*} [Fintype H] (Γ : H → T → T → Matrix d d ℝ)
    (hΓ : ∀ t s, t ≠ s → LinearIndependent ℚ
      (Sum.elim (fun i => Γ i t s) fun i => (Γ i s t)ᵀ)) (lam : H → T → T → ℚ)
    (hne : lam ≠ 0) (hrow : ∀ i t, ∑ s, lam i t s = 0) :
    ∃ ξ : Matrix T d ℝ, ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * scoreQ_pf Γ ξ i t s ≠ 0 := by
  classical
  by_contra! h
  -- the bilinear form of the combination
  let B : (T → d → ℝ) → (T → d → ℝ) → ℝ := fun x y =>
    ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * ((x t ᵥ* Γ i t s) ⬝ᵥ y s)
  have hB : ∀ x, B x x = 0 := h
  have hBadd : ∀ x y, B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    intro x y
    simp only [B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.add_apply, Matrix.add_vecMul, add_dotProduct, dotProduct_add]
    ring
  have hpol : ∀ x y, B x y + B y x = 0 := fun x y => by
    have := hBadd x y
    rw [hB, hB, hB] at this
    linarith
  -- a coefficient `λ_{i t s} ≠ 0` with `s ≠ t`
  obtain ⟨i₀, t₀, s₀, hst, hne₀⟩ : ∃ i t s, s ≠ t ∧ lam i t s ≠ 0 := by
    by_contra! h0
    refine hne ?_
    funext i t s
    by_cases hs : s = t
    · subst hs
      have h1 := hrow i s
      rw [Finset.sum_eq_single s (fun s' _ hs' => h0 i s s' hs')
        (fun hs' => absurd (Finset.mem_univ s) hs')] at h1
      exact h1
    · exact h0 i t s hs
  -- the form on two rows
  have hsingle : ∀ (t s : T) (x y : d → ℝ),
      B (Pi.single t x) (Pi.single s y) = ∑ i, (lam i t s : ℝ) * ((x ᵥ* Γ i t s) ⬝ᵥ y) := by
    intro t s x y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single t, Finset.sum_eq_single s]
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · intro s' _ hs'
      rw [Pi.single_eq_of_ne hs', dotProduct_zero, mul_zero]
    · intro hs'; exact absurd (Finset.mem_univ s) hs'
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [Pi.single_eq_of_ne ht', Matrix.zero_vecMul, zero_dotProduct, mul_zero]
    · intro ht'; exact absurd (Finset.mem_univ t) ht'
  have hentry : ∀ (M : Matrix d d ℝ) (a b : d),
      (Pi.single a (1 : ℝ) ᵥ* M) ⬝ᵥ Pi.single b (1 : ℝ) = M a b := fun M a b => by
    rw [Matrix.single_one_vecMul, dotProduct_single, mul_one]
    rfl
  have h1 := (Fintype.linearIndependent_iff.1 (hΓ t₀ s₀ hst.symm))
    (Sum.elim (fun i => lam i t₀ s₀) fun i => lam i s₀ t₀) ?_ (Sum.inl i₀)
  · exact hne₀ h1
  · rw [Fintype.sum_sum_type]
    ext a b
    have h2 := hpol (Pi.single t₀ (Pi.single a 1)) (Pi.single s₀ (Pi.single b 1))
    rw [hsingle, hsingle] at h2
    simp only [hentry] at h2
    simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Rat.smul_def, Matrix.transpose_apply, Matrix.zero_apply] using h2

omit [Fintype T] in
/-- For a choice `c` of one token for every head, `∑_i ξ_{c i} C_i` is not zero for some `ξ`. -/
private lemma exists_rows_ne_zero_pf {H : Type*} [Fintype H] [Nonempty H] (C : H → Matrix d d ℝ)
    (hC : ∀ S : Finset H, S.Nonempty → ∑ i ∈ S, C i ≠ 0) (c : H → T) :
    ∃ ξ : Matrix T d ℝ, ∑ i, ξ (c i) ᵥ* C i ≠ 0 := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty H)
  let S : Finset H := Finset.univ.filter fun i => c i = c i₀
  have hS := hC S ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  by_contra! h
  refine hS ?_
  ext a b
  have h1 := congrFun (h (Pi.single (M := fun _ : T => d → ℝ) (c i₀) (Pi.single a 1))) b
  have h2 : ∀ i, (Pi.single (M := fun _ : T => d → ℝ) (c i₀) (Pi.single a 1) (c i)) ᵥ* C i
      = if c i = c i₀ then (C i) a else 0 := by
    intro i
    by_cases hi : c i = c i₀
    · rw [hi, Pi.single_eq_same, Matrix.single_one_vecMul]
      simp only [ite_true]
      rfl
    · rw [Pi.single_eq_of_ne (M := fun _ : T => d → ℝ) hi, Matrix.zero_vecMul]
      simp only [hi, ite_false]
  simp only [h2, Finset.sum_apply] at h1
  rw [Matrix.sum_apply, Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  split_ifs <;> rfl

/-- **Generic hidden states:** for a dense set of `ξ`, no rational combination of the scores with
row sums `0` vanishes unless it is trivial, and no `∑_i ξ_{c i} C_i` vanishes. -/
private lemma dense_generic_pf {H : Type*} [Fintype H] [Nonempty H]
    (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (hΓ : ∀ t s, t ≠ s → LinearIndependent ℚ
      (Sum.elim (fun i => Γ i t s) fun i => (Γ i s t)ᵀ))
    (hC : ∀ S : Finset H, S.Nonempty → ∑ i ∈ S, C i ≠ 0) :
    Dense {ξ : Matrix T d ℝ | (∀ lam : H → T → T → ℚ, lam ≠ 0 → (∀ i t, ∑ s, lam i t s = 0) →
        ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * scoreQ_pf Γ ξ i t s ≠ 0) ∧
      ∀ c : H → T, ∑ i, ξ (c i) ᵥ* C i ≠ 0} := by
  have : BaireSpace (Matrix T d ℝ) := inferInstanceAs (BaireSpace (T → d → ℝ))
  have hent : ∀ (ξ : Matrix T d ℝ) t j, AnalyticAt ℝ (fun ξ : Matrix T d ℝ => ξ t j) ξ :=
    fun ξ t j => anEntry_pf (M := fun ξ : Matrix T d ℝ => ξ) analyticAt_id t j
  -- the set is the intersection of countably many open dense sets
  let I := {lam : H → T → T → ℚ // lam ≠ 0 ∧ ∀ i t, ∑ s, lam i t s = 0} ⊕ (H → T)
  let U : I → Set (Matrix T d ℝ) := Sum.elim
    (fun lam => {ξ | ∑ i, ∑ t, ∑ s, (lam.1 i t s : ℝ) * scoreQ_pf Γ ξ i t s ≠ 0})
    (fun c => {ξ | ∑ i, ξ (c i) ᵥ* C i ≠ 0})
  have hset : {ξ : Matrix T d ℝ | (∀ lam : H → T → T → ℚ, lam ≠ 0 →
        (∀ i t, ∑ s, lam i t s = 0) →
        ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * scoreQ_pf Γ ξ i t s ≠ 0) ∧
      ∀ c : H → T, ∑ i, ξ (c i) ᵥ* C i ≠ 0} = ⋂ i, U i := by
    ext ξ
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ (⟨lam, h3, h4⟩ | c)
      · exact h1 lam h3 h4
      · exact h2 c
    · intro h
      exact ⟨fun lam h3 h4 => h (Sum.inl ⟨lam, h3, h4⟩), fun c => h (Sum.inr c)⟩
  rw [hset]
  have hana : ∀ lam : H → T → T → ℚ, AnalyticOnNhd ℝ (fun ξ : Matrix T d ℝ =>
      ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * scoreQ_pf Γ ξ i t s) Set.univ := fun lam ξ _ =>
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun t _ =>
      Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.fun_mul
        (anBilin_pf (M := fun ξ : Matrix T d ℝ => ξ) (N := fun ξ : Matrix T d ℝ => ξ)
          analyticAt_id analyticAt_id (Γ i t s) t s)
  have hana2 : ∀ c : H → T, AnalyticOnNhd ℝ (fun ξ : Matrix T d ℝ =>
      ∑ i, ξ (c i) ᵥ* C i) Set.univ := fun c ξ _ =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_pi_iff.2 fun j =>
      Finset.analyticAt_fun_sum _ fun a _ => (hent ξ (c i) a).fun_mul analyticAt_const
  refine dense_iInter_of_isOpen ?_ ?_
  · rintro (lam | c)
    · exact isOpen_ne_fun (continuousOn_univ.1 (hana lam.1).continuousOn) continuous_const
    · exact isOpen_ne_fun (continuousOn_univ.1 (hana2 c).continuousOn) continuous_const
  · rintro (lam | c)
    · exact dense_ne_zero_of_analytic_pf (hana lam.1)
        (exists_scores_ne_zero_pf Γ hΓ lam.1 lam.2.1 lam.2.2)
    · exact dense_ne_zero_of_analytic_pf (hana2 c) (exists_rows_ne_zero_pf C hC c)

/-! ### The winners of a generic hidden state, and the rates -/

/-- The indices of the small terms: a head `i`, a token `t`, and a token `s` that `t` sees and that
is not the winner `w i t`. -/
private abbrev SmallIdx_pf {H : Type*} (sees : T → T → Prop) (w : H → T → T) : Type _ :=
  {p : H × T × T // sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1}

/-- For scores `q` without nontrivial rational relations with row sums `0`, every token has, in
every head, one seen token with the largest score, and the differences to the other scores are
linearly independent over `ℚ`. -/
private lemma exists_winner_pf {H : Type*} [Fintype H] (sees : T → T → Prop) [DecidableRel sees]
    (hsees : ∀ t, ∃ s, sees t s) (q : H → T → T → ℝ)
    (hq : ∀ lam : H → T → T → ℚ, lam ≠ 0 → (∀ i t, ∑ s, lam i t s = 0) →
      ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * q i t s ≠ 0) :
    ∃ w : H → T → T, (∀ i t, sees t (w i t)) ∧
      (∀ i t s, sees t s → s ≠ w i t → q i t s < q i t (w i t)) ∧
      LinearIndependent ℚ (fun p : SmallIdx_pf sees w =>
        q p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) - q p.1.1 p.1.2.1 p.1.2.2) := by
  classical
  -- two scores of one row are different
  have hinj : ∀ i t s s', s ≠ s' → q i t s ≠ q i t s' := by
    intro i t s s' hs heq
    let lam : H → T → T → ℚ := fun i' t' r =>
      if i' = i ∧ t' = t then (if r = s then 1 else 0) - (if r = s' then 1 else 0) else 0
    refine hq lam ?_ ?_ ?_
    · intro h0
      have := congrFun (congrFun (congrFun h0 i) t) s
      simp [lam, hs] at this
    · intro i' t'
      by_cases h : i' = i ∧ t' = t
      · simp [lam, h]
      · simp [lam, h]
    · rw [Finset.sum_eq_single i, Finset.sum_eq_single t]
      · have h1 : ∀ r, ((lam i t r : ℚ) : ℝ) * q i t r
            = (if r = s then q i t r else 0) - (if r = s' then q i t r else 0) := by
          intro r
          simp only [lam, and_self, ite_true]
          split_ifs <;> simp
        simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [heq, sub_self]
      · intro t' _ ht'
        exact Finset.sum_eq_zero fun r _ => by simp [lam, ht']
      · intro h; exact absurd (Finset.mem_univ t) h
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun r _ => by simp [lam, hi']
      · intro h; exact absurd (Finset.mem_univ i) h
  -- the winner
  have hw : ∀ i t, ∃ w, sees t w ∧ ∀ s, sees t s → s ≠ w → q i t s < q i t w := by
    intro i t
    obtain ⟨s₀, hs₀⟩ := hsees t
    obtain ⟨w, hw1, hw2⟩ := (Finset.univ.filter fun s => sees t s).exists_max_image (q i t)
      ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩⟩
    refine ⟨w, (Finset.mem_filter.1 hw1).2, fun s hs hne => ?_⟩
    exact lt_of_le_of_ne (hw2 s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)) (hinj i t s w hne)
  choose w hw1 hw2 using hw
  refine ⟨w, hw1, hw2, ?_⟩
  -- a relation of the rates is a relation of the scores with row sums `0`
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let g' : H → T → T → ℚ := fun i t s =>
    if h : sees t s ∧ s ≠ w i t then g ⟨(i, t, s), h⟩ else 0
  let lam : H → T → T → ℚ := fun i t s => (if s = w i t then ∑ r, g' i t r else 0) - g' i t s
  have hlam : lam = 0 := by
    by_contra hne
    refine hq lam hne (fun i t => ?_) ?_
    · simp only [lam, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        sub_self]
    · have h1 : ∀ i t, ∑ s, ((lam i t s : ℚ) : ℝ) * q i t s
          = ∑ s, (g' i t s : ℝ) * (q i t (w i t) - q i t s) := by
        intro i t
        have h2 : ∀ s, ((lam i t s : ℚ) : ℝ) * q i t s
            = (if s = w i t then (∑ r, (g' i t r : ℝ)) * q i t s else 0)
              - (g' i t s : ℝ) * q i t s := by
          intro s
          simp only [lam]
          split_ifs
          · push_cast; ring
          · push_cast; ring
        simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          mul_sub, Finset.sum_mul]
      simp only [h1]
      have h3 : ∑ p : H × T × T, (g' p.1 p.2.1 p.2.2 : ℝ)
          * (q p.1 p.2.1 (w p.1 p.2.1) - q p.1 p.2.1 p.2.2) = 0 := by
        rw [← Finset.sum_filter_of_ne (p := fun p : H × T × T =>
          sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1) ?_]
        · rw [Finset.sum_subtype (p := fun p : H × T × T =>
            sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1) _ (fun x => by simp)]
          rw [← hg]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h4 : g' p.1.1 p.1.2.1 p.1.2.2 = g p := dite_eq_left p.2
          rw [h4, Rat.smul_def]
        · intro p _ hne'
          by_contra hp
          have h4 : g' p.1 p.2.1 p.2.2 = 0 := dite_eq_right hp
          exact hne' (by rw [h4, Rat.cast_zero, zero_mul])
      simp only [Fintype.sum_prod_type] at h3
      exact h3
  rintro ⟨⟨i, t, s⟩, hp⟩
  have h1 := congrFun (congrFun (congrFun hlam i) t) s
  have h2 : lam i t s = -g ⟨(i, t, s), hp⟩ := by
    simp only [lam, g']
    rw [ite_eq_right hp.2, dite_eq_left hp, zero_sub]
  rw [h2] at h1
  exact neg_eq_zero.1 h1

/-! ### The weights as functions of the small terms -/

section Weights

variable {H : Type*} {sees : T → T → Prop} {w : H → T → T}

open Classical in
/-- The weights before the division by their row sums: `1` at the winner, the small terms `ζ` at the
other seen tokens, `0` elsewhere. -/
private noncomputable def numW_pf (w : H → T → T) (ζ : SmallIdx_pf sees w → ℝ) (i : H) (t s : T) :
    ℝ :=
  if h : sees t s ∧ s ≠ w i t then ζ ⟨(i, t, s), h⟩ else if s = w i t then 1 else 0

/-- The weights `ζ_s / ∑_r ζ_r` (with `ζ = 1` at the winner). -/
private noncomputable def ofSmall_pf (w : H → T → T) (ζ : SmallIdx_pf sees w → ℝ) (i : H) :
    Matrix T T ℝ :=
  Matrix.of fun t s => numW_pf w ζ i t s / ∑ r, numW_pf w ζ i t r

omit [Fintype T] in
private lemma numW_winner_pf (ζ : SmallIdx_pf sees w → ℝ) (i : H) (t : T) :
    numW_pf w ζ i t (w i t) = 1 := by
  unfold numW_pf
  rw [dite_eq_right (fun h => h.2 rfl), ite_eq_left rfl]

omit [Fintype T] in
private lemma numW_small_pf (ζ : SmallIdx_pf sees w → ℝ) (i : H) (t s : T) (hs : sees t s)
    (hne : s ≠ w i t) : numW_pf w ζ i t s = ζ ⟨(i, t, s), hs, hne⟩ := by
  unfold numW_pf
  rw [dite_eq_left ⟨hs, hne⟩]

omit [Fintype T] in
private lemma numW_unseen_pf (ζ : SmallIdx_pf sees w → ℝ) (i : H) (t s : T) (hs : ¬ sees t s)
    (hne : s ≠ w i t) : numW_pf w ζ i t s = 0 := by
  unfold numW_pf
  rw [dite_eq_right (fun h => hs h.1), ite_eq_right hne]

open Classical in
omit [Fintype T] in
private lemma numW_zero_pf (i : H) (t s : T) :
    numW_pf w (0 : SmallIdx_pf sees w → ℝ) i t s = if s = w i t then 1 else 0 := by
  by_cases hne : s = w i t
  · rw [hne, numW_winner_pf, ite_eq_left rfl]
  · rw [ite_eq_right hne]
    by_cases hs : sees t s
    · rw [numW_small_pf _ _ _ _ hs hne]; rfl
    · exact numW_unseen_pf _ _ _ _ hs hne

private lemma sum_numW_zero_pf (i : H) (t : T) :
    ∑ r, numW_pf w (0 : SmallIdx_pf sees w → ℝ) i t r = 1 := by
  classical
  simp only [numW_zero_pf, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The weights are analytic in the small terms at `0`. -/
private lemma analyticAt_ofSmall_pf [Fintype (SmallIdx_pf sees w)] (i : H) :
    AnalyticAt ℝ (fun ζ : SmallIdx_pf sees w → ℝ => ofSmall_pf w ζ i) 0 := by
  have hnum : ∀ t s, AnalyticAt ℝ (fun ζ : SmallIdx_pf sees w → ℝ => numW_pf w ζ i t s) 0 := by
    intro t s
    by_cases h : sees t s ∧ s ≠ w i t
    · simp only [numW_small_pf _ i t s h.1 h.2]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SmallIdx_pf sees w => ℝ)
        ⟨(i, t, s), h.1, h.2⟩).analyticAt 0
    · unfold numW_pf
      simp only [h, dite_false]
      exact analyticAt_const
  refine anMk_pf fun t s => ?_
  have hne : ∑ r, numW_pf w (0 : SmallIdx_pf sees w → ℝ) i t r ≠ 0 := by
    rw [sum_numW_zero_pf]
    exact one_ne_zero
  exact (hnum t s).fun_div (Finset.analyticAt_fun_sum _ fun r _ => hnum t r) hne

open Classical in
/-- At `ζ = 0` every token attends to its winner. -/
private lemma ofSmall_zero_pf (i : H) (t s : T) :
    ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ) i t s = if s = w i t then 1 else 0 := by
  show numW_pf w _ i t s / ∑ r, numW_pf w _ i t r = _
  rw [sum_numW_zero_pf, div_one, numW_zero_pf]

/-- **The attention weights on the ray `n = t ξ`:** they are the weights with the small terms
`e^{b(t,s) - b(t,w)} exp(-r t²)`, where `r` is the difference of the largest score and the score at
`ξ`, without the bias. -/
private lemma pairWeights_ray_pf [DecidableRel sees] (hw : ∀ i t, sees t (w i t))
    (Γ : H → T → T → Matrix d d ℝ) (b : H → T → T → ℝ) (ξ : Matrix T d ℝ) (τ : ℝ) :
    pairWeights sees Γ b (τ • ξ) = ofSmall_pf w (fun p : SmallIdx_pf sees w =>
      Real.exp (b p.1.1 p.1.2.1 p.1.2.2 - b p.1.1 p.1.2.1 (w p.1.1 p.1.2.1))
        * Real.exp (-((scoreQ_pf Γ ξ p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)
          - scoreQ_pf Γ ξ p.1.1 p.1.2.1 p.1.2.2) * τ ^ 2))) := by
  funext i
  ext t s
  have hscale : ∀ s, pairScores (Γ i) (b i) (τ • ξ) t s
      = τ ^ 2 * scoreQ_pf Γ ξ i t s + b i t s := by
    intro s
    have h1 : ∀ a, (τ • ξ) a = τ • ξ a := fun _ => rfl
    show ((τ • ξ) t ᵥ* Γ i t s) ⬝ᵥ (τ • ξ) s + b i t s
      = τ ^ 2 * ((ξ t ᵥ* Γ i t s) ⬝ᵥ ξ s) + b i t s
    rw [h1, h1]
    simp only [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  -- every numerator is the largest exponential times `numW`
  set ζ : SmallIdx_pf sees w → ℝ := fun p =>
    Real.exp (b p.1.1 p.1.2.1 p.1.2.2 - b p.1.1 p.1.2.1 (w p.1.1 p.1.2.1))
      * Real.exp (-((scoreQ_pf Γ ξ p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)
        - scoreQ_pf Γ ξ p.1.1 p.1.2.1 p.1.2.2) * τ ^ 2)) with hζ
  have hnum : ∀ s, (if sees t s then Real.exp (pairScores (Γ i) (b i) (τ • ξ) t s) else 0)
      = Real.exp (τ ^ 2 * scoreQ_pf Γ ξ i t (w i t) + b i t (w i t)) * numW_pf w ζ i t s := by
    intro s
    by_cases hne : s = w i t
    · rw [hne, numW_winner_pf, mul_one, ite_eq_left (hw i t), hscale]
    · by_cases hs : sees t s
      · rw [ite_eq_left hs, numW_small_pf _ _ _ _ hs hne, hscale, hζ]
        dsimp only
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      · rw [ite_eq_right hs, numW_unseen_pf _ _ _ _ hs hne, mul_zero]
  show (if sees t s then Real.exp (pairScores (Γ i) (b i) (τ • ξ) t s)
      / ∑ s', (if sees t s' then Real.exp (pairScores (Γ i) (b i) (τ • ξ) t s') else 0) else 0)
    = numW_pf w ζ i t s / ∑ r, numW_pf w ζ i t r
  have h2 : (if sees t s then Real.exp (pairScores (Γ i) (b i) (τ • ξ) t s)
      / ∑ s', (if sees t s' then Real.exp (pairScores (Γ i) (b i) (τ • ξ) t s') else 0) else 0)
      = (if sees t s then Real.exp (pairScores (Γ i) (b i) (τ • ξ) t s) else 0)
      / ∑ s', (if sees t s' then Real.exp (pairScores (Γ i) (b i) (τ • ξ) t s') else 0) := by
    split_ifs
    · rfl
    · rw [zero_div]
  rw [h2]
  simp only [hnum]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **The segment from the winners to the weights `π`:** near its start its points are weights with
small terms, which tend to `0`. -/
private lemma eventually_segment_pf [Fintype H] [Fintype (SmallIdx_pf sees w)]
    (π : H → Matrix T T ℝ) (hsum : ∀ i t, ∑ s, π i t s = 1)
    (hmask : ∀ i t s, ¬ sees t s → π i t s = 0) {Q : (H → Matrix T T ℝ) → Prop}
    (hQ : ∀ᶠ ζ in 𝓝 (0 : SmallIdx_pf sees w → ℝ), Q (ofSmall_pf w ζ)) :
    ∀ᶠ u in 𝓝 (0 : ℝ), Q (ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)
      + u • (π - ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ))) := by
  classical
  -- the weight of the winner on the segment, and the small terms
  let D : ℝ → H → T → ℝ := fun u i t => 1 - u + u * π i t (w i t)
  let ζ : ℝ → SmallIdx_pf sees w → ℝ := fun u p => u * π p.1.1 p.1.2.1 p.1.2.2 / D u p.1.1 p.1.2.1
  have hDc : ∀ i t, Continuous fun u => D u i t := fun i t => by
    simp only [D]; fun_prop
  have hD0 : ∀ i t, D 0 i t ≠ 0 := fun i t => by simp [D]
  have hζ : Filter.Tendsto ζ (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt ζ 0 := continuousAt_pi.2 fun p =>
      (continuousAt_id.mul continuousAt_const).div (hDc _ _).continuousAt (hD0 _ _)
    have h2 : ζ 0 = 0 := by funext p; simp [ζ]
    rw [ContinuousAt, h2] at h1
    exact h1
  have hDne : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i t, D u i t ≠ 0 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun t =>
      (hDc i t).continuousAt.eventually_ne (hD0 i t)
  filter_upwards [hζ.eventually hQ, hDne] with u hu hD
  convert hu using 1
  funext i
  ext t s
  show ofSmall_pf w _ i t s + u * (π i t s - ofSmall_pf w _ i t s)
    = numW_pf w (ζ u) i t s / ∑ r, numW_pf w (ζ u) i t r
  rw [ofSmall_zero_pf]
  have hnum : ∀ s, numW_pf w (ζ u) i t s
      = ((1 - u) * (if s = w i t then 1 else 0) + u * π i t s) * (D u i t)⁻¹ := by
    intro s
    by_cases hne : s = w i t
    · rw [ite_eq_left hne, hne, numW_winner_pf, mul_one]
      exact (mul_inv_cancel₀ (hD i t)).symm
    · rw [ite_eq_right hne, mul_zero, zero_add]
      by_cases hs : sees t s
      · rw [numW_small_pf _ _ _ _ hs hne]
        exact div_eq_mul_inv _ _
      · rw [numW_unseen_pf _ _ _ _ hs hne, hmask i t s hs, mul_zero, zero_mul]
  have hS : ∑ r, numW_pf w (ζ u) i t r = (D u i t)⁻¹ := by
    simp only [hnum]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hS, hnum, mul_div_assoc, div_self (inv_ne_zero (hD i t)), mul_one]
  ring

end Weights

/-- **The identity on a generic ray.** -/
private lemma pairHeadsLHS_eq_zero_of_generic_pf {L : ℕ} {dIn dOut : Type*} [Fintype dIn]
    [Fintype dOut] [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L} (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) (sees : T → T → Prop) [DecidableRel sees]
    (hsees : ∀ t, ∃ s, sees t s) {H : Type*} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (b : H → T → T → ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ) (Z : Matrix d d ℝ) (ξ : Matrix T d ℝ)
    (hξ : ∀ lam : H → T → T → ℚ, lam ≠ 0 → (∀ i t, ∑ s, lam i t s = 0) →
        ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * scoreQ_pf Γ ξ i t s ≠ 0)
    (hξC : ∀ c : H → T, ∑ i, ξ (c i) ᵥ* C i ≠ 0)
    (h : ∀ n : Matrix T d ℝ,
      pairHeadsLHS A θ k η Γ C Γd Cd Z (pairWeights sees Γ b n) n = 0)
    (π : H → Matrix T T ℝ) (hsum : ∀ i t, ∑ s, π i t s = 1)
    (hmask : ∀ i t s, ¬ sees t s → π i t s = 0) :
    pairHeadsLHS A θ k η Γ C Γd Cd Z π ξ = 0 := by
  classical
  obtain ⟨w, hw, hlt, hli⟩ := exists_winner_pf sees hsees (scoreQ_pf Γ ξ) hξ
  -- the output of the heads for the winners' weights has no zero row
  have hrow : ∀ t, headsOut C (ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)) ξ t ≠ 0 := by
    intro t
    have h1 : headsOut C (ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)) ξ t
        = ∑ i, ξ (w i t) ᵥ* C i := by
      funext j
      show (∑ i, ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ) i * ξ * C i) t j = _
      rw [Matrix.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul]
      congr 2
      funext a
      show ∑ s, ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ) i t s * ξ s a = ξ (w i t) a
      simp only [ofSmall_zero_pf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [h1]
    exact hξC fun i => w i t
  -- the scaled left side as a function of `s = 1/t` and of the small terms
  -- (the constants `c p > 0` come from the bias)
  let c : SmallIdx_pf sees w → ℝ := fun p =>
    Real.exp (b p.1.1 p.1.2.1 p.1.2.2 - b p.1.1 p.1.2.1 (w p.1.1 p.1.2.1))
  have hc : ∀ p, c p ≠ 0 := fun p => (Real.exp_pos _).ne'
  have hG : AnalyticAt ℝ (fun p : ℝ × (SmallIdx_pf sees w → ℝ) =>
      lhsS_pf ε A θ k η Γ C Γd Cd Z ξ p.1 (ofSmall_pf w fun q => c q * p.2 q)) 0 := by
    have h0 : (fun q => c q * (0 : ℝ × (SmallIdx_pf sees w → ℝ)).2 q) = 0 :=
      funext fun q => mul_zero _
    refine analyticAt_lhsS_pf (s := fun p : ℝ × (SmallIdx_pf sees w → ℝ) => p.1)
      (π := fun p : ℝ × (SmallIdx_pf sees w → ℝ) => ofSmall_pf w fun q => c q * p.2 q)
      hε hχ hf θ k η Γ C Γd Cd Z ξ analyticAt_fst (fun i => ?_) (by
        intro t
        show headsOut C (ofSmall_pf w
          fun q => c q * (0 : ℝ × (SmallIdx_pf sees w → ℝ)).2 q) ξ t ≠ 0
        rw [h0]
        exact hrow t)
    refine AnalyticAt.comp_of_eq
      (f := fun (p : ℝ × (SmallIdx_pf sees w → ℝ)) (q : SmallIdx_pf sees w) => c q * p.2 q)
      (analyticAt_ofSmall_pf i) (analyticAt_pi_iff.2 fun q => ?_) h0
    exact analyticAt_const.fun_mul (analyticAt_pi_iff.1 analyticAt_snd q)
  -- on the ray it vanishes, so it vanishes near `0`
  have hG1 := eventually_eq_zero_of_exp_neg_sq_ray
    (fun p : SmallIdx_pf sees w => scoreQ_pf Γ ξ p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)
      - scoreQ_pf Γ ξ p.1.1 p.1.2.1 p.1.2.2)
    (fun p => sub_pos.2 (hlt _ _ _ p.2.1 p.2.2)) hli _ hG (by
      filter_upwards [Filter.eventually_gt_atTop 0] with τ hτ
      have h1 := h (τ • ξ)
      rw [pairWeights_ray_pf hw Γ b ξ τ, pairHeadsLHS_smul_pf hε hχ hf θ k η Γ C Γd Cd Z _ ξ hτ]
        at h1
      exact (smul_eq_zero.1 h1).resolve_left (pow_pos hτ 4).ne')
  -- divide the small terms by the constants
  have hG0 : ∀ᶠ p : ℝ × (SmallIdx_pf sees w → ℝ) in 𝓝 0,
      lhsS_pf ε A θ k η Γ C Γd Cd Z ξ p.1 (ofSmall_pf w p.2) = 0 := by
    have hdiv : Continuous fun p : ℝ × (SmallIdx_pf sees w → ℝ) =>
        (p.1, fun q => (c q)⁻¹ * p.2 q) := by fun_prop
    have h1 := hdiv.tendsto 0
    have h2 : ((0 : ℝ × (SmallIdx_pf sees w → ℝ)).1,
        fun q => (c q)⁻¹ * (0 : ℝ × (SmallIdx_pf sees w → ℝ)).2 q) = 0 :=
      Prod.ext rfl (funext fun q => mul_zero _)
    rw [h2] at h1
    filter_upwards [h1.eventually hG1] with p hp
    have h3 : (fun q => c q * ((c q)⁻¹ * p.2 q)) = p.2 :=
      funext fun q => mul_inv_cancel_left₀ (hc q) _
    rw [h3] at hp
    exact hp
  have hana := analyticOnNhd_headsLHS_pf (T := T) hε hχ hf θ k η Γ C Γd Cd Z
  -- so for all large `t` the identity holds for all weights `π`
  have hlarge : ∀ᶠ τ : ℝ in Filter.atTop, pairHeadsLHS A θ k η Γ C Γd Cd Z π (τ • ξ) = 0 := by
    have hinv : Filter.Tendsto (fun τ : ℝ => 1 / τ) Filter.atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h2 := hinv.eventually (Filter.Eventually.curry_nhds hG0)
    filter_upwards [h2, Filter.eventually_gt_atTop 0] with τ h3 hτ
    have h4 := eventually_segment_pf π hsum hmask
      (Q := fun π' => pairHeadsLHS A θ k η Γ C Γd Cd Z π' (τ • ξ) = 0) (by
        filter_upwards [h3] with ζ hζ
        rw [pairHeadsLHS_smul_pf hε hχ hf θ k η Γ C Γd Cd Z _ ξ hτ]
        exact (congrArg (τ ^ 4 • ·) hζ).trans (smul_zero _))
    -- analytic in the parameter of the segment
    have h5 : AnalyticOnNhd ℝ (fun u : ℝ => pairHeadsLHS A θ k η Γ C Γd Cd Z
        (ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)
          + u • (π - ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ))) (τ • ξ)) Set.univ := fun u _ =>
      AnalyticAt.comp (g := fun x : (H → Matrix T T ℝ) × Matrix T d ℝ =>
          pairHeadsLHS A θ k η Γ C Γd Cd Z x.1 x.2)
        (f := fun u : ℝ => (ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)
          + u • (π - ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)), τ • ξ))
        (hana _ (Set.mem_univ _))
        ((analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod analyticAt_const)
    have h6 := h5.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) h4 (Set.mem_univ (1 : ℝ))
    have h7 : ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)
        + (1 : ℝ) • (π - ofSmall_pf w (0 : SmallIdx_pf sees w → ℝ)) = π := by
      rw [one_smul, add_sub_cancel]
    simp only [h7] at h6
    exact h6
  -- analytic in `t`, so the identity holds at `t = 1`
  have h8 : AnalyticOnNhd ℝ (fun τ : ℝ => pairHeadsLHS A θ k η Γ C Γd Cd Z π (τ • ξ)) Set.univ :=
    fun τ _ => AnalyticAt.comp (g := fun x : (H → Matrix T T ℝ) × Matrix T d ℝ =>
        pairHeadsLHS A θ k η Γ C Γd Cd Z x.1 x.2) (f := fun τ : ℝ => (π, τ • ξ))
      (hana _ (Set.mem_univ _)) (analyticAt_const.prod (analyticAt_id.smul analyticAt_const))
  obtain ⟨τ₀, hτ₀⟩ := Filter.eventually_atTop.1 hlarge
  have h9 : (fun τ : ℝ => pairHeadsLHS A θ k η Γ C Γd Cd Z π (τ • ξ)) =ᶠ[𝓝 (τ₀ + 1)] 0 := by
    filter_upwards [lt_mem_nhds (lt_add_one τ₀)] with τ hτ using hτ₀ τ hτ.le
  have h10 := h8.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) h9 (Set.mem_univ (1 : ℝ))
  simp only [one_smul] at h10
  exact h10

/-- **The weights become free,** with one matrix for every pair of tokens and a bias, in a network
of analytic blocks under pre-RMSNorm with `ε > 0`. Let every token see a token, let for any two
different tokens `t`, `s` the matrices `Γ_i(t, s)` and `Γ_i(s, t)^⊤` be linearly independent over
`ℚ`, and let no sum of the `C_i` over a nonempty set of heads vanish. If the identity holds with the
attention weights of `n`, for every `n`, then it holds for every `n` and all numbers `π^i_{ts}` with
`∑_s π^i_{ts} = 1` that vanish where token `t` does not see token `s`. -/
theorem pairHeadsLHS_eq_zero_of_pairWeights {L : ℕ} {dIn dOut : Type*} [Fintype dIn]
    [Fintype dOut] [DecidableEq d] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L} (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) (sees : T → T → Prop) [DecidableRel sees]
    (hsees : ∀ t, ∃ s, sees t s) {H : Type*} [Fintype H] [Nonempty H]
    (Γ : H → T → T → Matrix d d ℝ) (b : H → T → T → ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ) (Z : Matrix d d ℝ)
    (hΓ : ∀ t s, t ≠ s → LinearIndependent ℚ
      (Sum.elim (fun i => Γ i t s) fun i => (Γ i s t)ᵀ))
    (hC : ∀ S : Finset H, S.Nonempty → ∑ i ∈ S, C i ≠ 0)
    (h : ∀ n : Matrix T d ℝ, pairHeadsLHS A θ k η Γ C Γd Cd Z (pairWeights sees Γ b n) n = 0)
    (n : Matrix T d ℝ) (π : H → Matrix T T ℝ) (hsum : ∀ i t, ∑ s, π i t s = 1)
    (hmask : ∀ i t s, ¬ sees t s → π i t s = 0) :
    pairHeadsLHS A θ k η Γ C Γd Cd Z π n = 0 := by
  -- the identity holds on a dense set of `n` (the generic rays), and its left side is continuous
  have hana := analyticOnNhd_headsLHS_pf (T := T) hε hχ hf θ k η Γ C Γd Cd Z
  have hcont : Continuous fun n : Matrix T d ℝ => pairHeadsLHS A θ k η Γ C Γd Cd Z π n := by
    refine continuous_iff_continuousAt.2 fun n₀ => ?_
    have h1 := (hana (π, n₀) (Set.mem_univ _)).continuousAt
    exact ContinuousAt.comp (f := fun n : Matrix T d ℝ => (π, n)) h1
      (continuousAt_const.prodMk continuousAt_id)
  have hclosed : IsClosed {n : Matrix T d ℝ | pairHeadsLHS A θ k η Γ C Γd Cd Z π n = 0} :=
    isClosed_eq hcont continuous_const
  have hD := dense_generic_pf (T := T) Γ C hΓ hC
  refine (closure_minimal ?_ hclosed) (hD n)
  rintro ξ ⟨h1, h2⟩
  exact pairHeadsLHS_eq_zero_of_generic_pf hε hχ hf θ k η sees hsees Γ b C Γd Cd Z ξ h1 h2 h
    π hsum hmask

end Skips
