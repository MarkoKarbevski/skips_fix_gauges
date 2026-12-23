import SkipsLean.PositionDepth.AttentionFree
import SkipsLean.PositionDepth.AttentionStep
import SkipsLean.PositionDepth.AttentionInvertible
import SkipsLean.PositionDepth.GenericWeights
import SkipsLean.Symmetry.AttentionPosHeads
import SkipsLean.OneBlock.Common
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# An attention block with a position kernel has a step

The statement of `DepthMixed/AttentionBlockStep.lean` with a kernel `K` and a bias `b`. A token `t`
sees itself and two other tokens `s₁`, `s₂` with `K(t, s₁) = R` and `K(t, s₂) = R²`: for rotary
embeddings the tokens one and two positions before it, with `R` the rotation; for the kernel `1` any
other token twice, with `R = 1`. The direction of the queries and keys of a head that keeps
`W_Q R W_K^⊤` and `W_Q R² W_K^⊤` is `(W_Q G, -W_K G'^⊤)` with `G R = R G' `, `G R² = R² G'`, so `G`
commutes with `R`. So a head has `dim {G : G R = R G} + d_h²` dimensions of symmetries.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]

section Generic

/-- Helper: the weights of the heads as one vector: `x (0, i, k, a)`, …, `x (3, i, k, a)` are the
entries of the query, key, value and output matrices of head `i`. -/
private abbrev HeadVec_bsp (H dh d : Type*) := (Fin 4 × H × dh × d) → ℝ

private def vecIn_bsp {H dh : Type} (j : Fin 4) (x : HeadVec_bsp H dh d) (i : H) : Matrix d dh ℝ :=
  Matrix.of fun a k => x (j, i, k, a)

private def vecOut_bsp {H dh : Type} (x : HeadVec_bsp H dh d) (i : H) : Matrix dh d ℝ :=
  Matrix.of fun k a => x (3, i, k, a)

omit [DecidableEq d] in
private theorem analytic_entry_bsp {H dh : Type} [Fintype H] [Fintype dh] (p : Fin 4 × H × dh × d) :
    AnalyticOnNhd ℝ (fun x : HeadVec_bsp H dh d => x p) Set.univ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × H × dh × d => ℝ) p).analyticOnNhd _

omit [DecidableEq d] in
/-- Helper: for almost all weights the `dh × dh` minor of the matrix `j` of head `i` on the rows `ρ`
is not zero. -/
private theorem ae_minor_bsp {H dh : Type} [Fintype H] [Fintype dh] [DecidableEq dh] (ρ : dh ↪ d)
    (j : Fin 4) (i : H) :
    ∀ᵐ x : HeadVec_bsp H dh d, (Matrix.of fun k k' : dh => x (j, i, k, ρ k')).det ≠ 0 := by
  classical
  refine ae_ne_zero_of_analytic volume ?_ ⟨fun p => if p.2.2.2 = ρ p.2.2.1 then 1 else 0, ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun k _ => analytic_entry_bsp _)
  · have h1 : (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0) = 1 := by
      ext k k'
      simp [Matrix.one_apply, ρ.injective.eq_iff, eq_comm]
    show (Matrix.of fun k k' : dh => if ρ k' = ρ k then (1 : ℝ) else 0).det ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero

omit [DecidableEq d] in
/-- Helper: a property of the queries and keys that holds at almost all of them holds at almost all
weights of the heads. -/
private theorem ae_queries_keys_bsp {H dh : Type} [Fintype H] [Fintype dh]
    {p : ((Fin 2 × H × dh × d) → ℝ) → Prop} (h : ∀ᵐ y, p y) :
    ∀ᵐ x : HeadVec_bsp H dh d, p fun q => x (Fin.castLE (by omega) q.1, q.2) := by
  classical
  let Φ : HeadVec_bsp H dh d →ₗ[ℝ] ((Fin 2 × H × dh × d) → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun q : Fin 2 × H × dh × d =>
      ((Fin.castLE (by omega) q.1, q.2) : Fin 4 × H × dh × d)
  have hinj : Function.Injective fun q : Fin 2 × H × dh × d =>
      ((Fin.castLE (by omega) q.1, q.2) : Fin 4 × H × dh × d) := by
    rintro ⟨i, u⟩ ⟨j, v⟩ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Fin.castLE_injective _ e.1) e.2
  have hΦ : Function.Surjective Φ := LinearMap.funLeft_surjective_of_injective ℝ ℝ _ hinj
  -- a measurable null set that contains the exceptions
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ y : (Fin 2 × H × dh × d) → ℝ, y ∈ Nᶜ := by
    rw [ae_iff]
    simpa using hN0
  have h2 := (ae_comp_linearMap_mem_iff Φ volume volume hΦ hNm.compl).2 h1
  filter_upwards [h2] with x hx
  by_contra hcon
  exact hx (hN hcon)

omit [DecidableEq d] in
/-- Helper: for almost all weights no sum of the products `C_i = W_{V,i} W_{O,i}` over a
nonempty set of heads vanishes. -/
private theorem ae_sum_values_bsp {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    [Nonempty d] :
    ∀ᵐ x : HeadVec_bsp H dh d, ∀ S : Finset H, S.Nonempty →
      ∑ i ∈ S, vecIn_bsp 2 x i * vecOut_bsp x i ≠ 0 := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty dh›
  obtain ⟨a₀⟩ := ‹Nonempty d›
  rw [ae_all_iff]
  intro S
  by_cases hS : S.Nonempty
  swap
  · exact Filter.Eventually.of_forall fun x h => absurd h hS
  have hentry : ∀ x : HeadVec_bsp H dh d, (∑ i ∈ S, vecIn_bsp 2 x i * vecOut_bsp x i) a₀ a₀
      = ∑ i ∈ S, ∑ k, x (2, i, k, a₀) * x (3, i, k, a₀) := by
    intro x
    rw [Matrix.sum_apply]
    rfl
  have := ae_ne_zero_of_analytic (volume : Measure (HeadVec_bsp H dh d))
    (g := fun x => ∑ i ∈ S, ∑ k, x (2, i, k, a₀) * x (3, i, k, a₀))
    (Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun k _ =>
      (analytic_entry_bsp _).mul (analytic_entry_bsp _))
    ⟨fun p => if p.2.2.1 = k₀ then 1 else 0, by
      have h1 : ∀ i ∈ S, ∑ k : dh, (if k = k₀ then (1 : ℝ) else 0) * (if k = k₀ then 1 else 0)
          = 1 := fun i _ => by simp
      show ∑ i ∈ S, ∑ k : dh, (if k = k₀ then (1 : ℝ) else 0) * (if k = k₀ then 1 else 0) ≠ 0
      rw [Finset.sum_congr rfl h1]
      simp [hS.ne_empty]⟩
  filter_upwards [this] with x hx _ h0
  exact hx (by rw [← hentry x, h0]; rfl)

/-- Helper: for almost all weights `∑_i W_{V,i} W_{O,i}` is invertible, if `d ≤ H d_h`. -/
private theorem ae_det_values_bsp {H dh : Type} [Fintype H] [Fintype dh]
    (hW : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∀ᵐ x : HeadVec_bsp H dh d, (∑ i, vecIn_bsp 2 x i * vecOut_bsp x i).det ≠ 0 := by
  classical
  obtain ⟨g⟩ : Nonempty (d ↪ H × dh) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod]; exact hW)
  have hentry : ∀ (x : HeadVec_bsp H dh d) a b, (∑ i, vecIn_bsp 2 x i * vecOut_bsp x i) a b
      = ∑ i, ∑ k, x (2, i, k, a) * x (3, i, k, b) := by
    intro x a b
    rw [Matrix.sum_apply]
    rfl
  refine ae_ne_zero_of_analytic volume ?_
    ⟨fun p => if g p.2.2.2 = (p.2.1, p.2.2.1) then 1 else 0, ?_⟩
  · simp only [Matrix.det_apply', hentry]
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun a _ => Finset.analyticOnNhd_fun_sum _ fun i _ =>
        Finset.analyticOnNhd_fun_sum _ fun k _ => (analytic_entry_bsp _).mul (analytic_entry_bsp _))
  · have h1 : (∑ i, vecIn_bsp 2 (fun p : Fin 4 × H × dh × d =>
          if g p.2.2.2 = (p.2.1, p.2.2.1) then (1 : ℝ) else 0) i * vecOut_bsp (fun p =>
          if g p.2.2.2 = (p.2.1, p.2.2.1) then (1 : ℝ) else 0) i) = 1 := by
      ext a b
      rw [hentry, ← Fintype.sum_prod_type' (f := fun i k =>
        (if g a = (i, k) then (1 : ℝ) else 0) * (if g b = (i, k) then (1 : ℝ) else 0))]
      simp only [Prod.mk.eta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, g.injective.eq_iff, Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [h1, Matrix.det_one]
    exact one_ne_zero

end Generic

section Translate

variable {A : Arch T d L} {k : Fin L} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [Fintype dh] {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The query, key, value and output matrices of head `i` in the read `R` and the write `W`. -/
private def attQ_bsp (hb : IsAttentionPosBlock A k sees H dh K b) (R : Matrix d (A.r k) ℝ) (i : H) :
    Matrix d dh ℝ := R.submatrix id fun j => hb.er.symm (i, Sum.inl j)
private def attK_bsp (hb : IsAttentionPosBlock A k sees H dh K b) (R : Matrix d (A.r k) ℝ) (i : H) :
    Matrix d dh ℝ := R.submatrix id fun j => hb.er.symm (i, Sum.inr (Sum.inl j))
private def attV_bsp (hb : IsAttentionPosBlock A k sees H dh K b) (R : Matrix d (A.r k) ℝ) (i : H) :
    Matrix d dh ℝ := R.submatrix id fun j => hb.er.symm (i, Sum.inr (Sum.inr j))
private def attO_bsp (hb : IsAttentionPosBlock A k sees H dh K b) (W : Matrix (A.w k) d ℝ) (i : H) :
    Matrix dh d ℝ := W.submatrix (fun j => hb.ew.symm (i, j)) id

omit [DecidableEq d] in
/-- Helper: the block of `A` is the attention block of its heads. -/
private theorem block_eq_attentionBlock_bsp (hb : IsAttentionPosBlock A k sees H dh K b)
    (R : Matrix d (A.r k) ℝ) (W : Matrix (A.w k) d ℝ) (h : Matrix T d ℝ) :
    A.f k (h * R) * W
      = attentionPosBlock sees K b (attQ_bsp hb R) (attK_bsp hb R) (attV_bsp hb R)
          (attO_bsp hb W) h := by
  have h1 := f_attentionPos_mul (L := 1) sees (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H)
    (fun _ => dh) (fun _ => K) (fun _ => b) 0 h (R.submatrix id hb.er.symm)
    (W.submatrix hb.ew.symm id)
  refine Eq.trans ?_ h1
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp hb.ew]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hb.f_eq]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply]
  rfl

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_bsp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_bsp {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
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
private theorem hasDerivAt_transpose_bsp {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {τ : ℝ} (hA : HasDerivAt A A' τ) :
    HasDerivAt (fun s => (A s)ᵀ) A'ᵀ τ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA j) i

omit [Fintype d] [DecidableEq d] in
/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights_bsp {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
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
/-- Helper: **the derivative of the scores** of a head along curves of `n` and `Γ_i`; the bias does
not enter it. -/
private theorem hasDerivAt_pairScores_bsp {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {Γd : H → T → T → Matrix d d ℝ} {τ : ℝ}
    (hn : HasDerivAt n nd τ) (i : H)
    (hΓ : ∀ t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ) :
    HasDerivAt (fun σ => pairScores (Γ σ i) (b i) (n σ)) (pairScoreDot (Γ τ) Γd nd (n τ) i) τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  have hentry : ∀ r a, HasDerivAt (fun σ => n σ r a) (nd r a) τ := fun r a =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hn r) a
  -- the row `n_t Γ(t, s)`, entry by entry
  have hrow : ∀ c, HasDerivAt (fun σ => (n σ t ᵥ* Γ σ i t s) c)
      ((nd t ᵥ* Γ τ i t s) c + (n τ t ᵥ* Γd i t s) c) τ := fun c => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      (hentry t a).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hΓ t s) a) c)
    simp only [Matrix.vecMul, dotProduct, ← Finset.sum_add_distrib]
    exact h
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
    (hrow c).fun_mul (hentry s c)).add_const (b i t s)
  refine h.congr_deriv ?_
  show _ = (nd t ᵥ* Γ τ i t s) ⬝ᵥ n τ s + (n τ t ᵥ* Γ τ i t s) ⬝ᵥ nd s
    + (n τ t ᵥ* Γd i t s) ⬝ᵥ n τ s
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

omit [DecidableEq d] in
/-- Helper: **the derivative of the output of the heads** along curves of `n`, `Γ_i` and `C_i` is
`pairHeadsDot`. -/
private theorem hasDerivAt_headsOut_bsp {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {C : ℝ → H → Matrix d d ℝ}
    {Γd : H → T → T → Matrix d d ℝ} {Cd : H → Matrix d d ℝ} {τ : ℝ} (hn : HasDerivAt n nd τ)
    (hΓ : ∀ i t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ)
    (hC : ∀ i, HasDerivAt (fun s => C s i) (Cd i) τ) :
    HasDerivAt (fun s => headsOut (C s) (pairWeights sees (Γ s) b (n s)) (n s))
      (pairHeadsDot (Γ τ) (C τ) Γd Cd (pairWeights sees (Γ τ) b (n τ)) nd (n τ)) τ := by
  unfold headsOut pairHeadsDot
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hP := hasDerivAt_attnWeights_bsp (sees := sees)
    (hasDerivAt_pairScores_bsp (b := b) hn i (hΓ i))
  have h := hasDerivAt_matMul_bsp (hasDerivAt_matMul_bsp hP hn) (hC i)
  refine h.congr_deriv ?_
  rw [Matrix.add_mul]
  rfl

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the derivative of `Γ(t, s)` along curves of the queries and the keys. -/
private theorem hasDerivAt_kernelProd_bsp {Q Q' Km Km' : Matrix d dh ℝ} [Fintype d] (t s : T) :
    HasDerivAt (fun τ : ℝ => kernelProd K (Q + τ • Q') (Km + τ • Km') t s)
      (kernelProd K Q' Km t s + kernelProd K Q Km' t s) 0 := by
  have h := (hasDerivAt_matMul_bsp (hasDerivAt_matMul_bsp (hasDerivAt_line_bsp Q Q')
    (hasDerivAt_const (0 : ℝ) (K t s))) (hasDerivAt_transpose_bsp
      (hasDerivAt_line_bsp Km Km'))).const_smul ((Real.sqrt (Fintype.card dh))⁻¹)
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, Matrix.mul_zero, smul_add, kernelProd]

/-- Helper: **the identity (16) before an attention block is the identity for its heads**, with the
attention weights of `n`. -/
private theorem headsLHS_of_suffixFlat_bsp {dIn dOut : Type*} [Fintype dIn] [Fintype dOut] {ε : ℝ}
    (hε : 0 < ε) (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hb : IsAttentionPosBlock A k sees H dh K b) (θ : Params A dIn dOut) (Z : Matrix d d ℝ)
    (η : Params A dIn dOut) (h : SuffixFlat A θ k.castSucc Z η) (n : Matrix T d ℝ) :
    pairHeadsLHS A θ k.succ η
      (fun i => kernelProd K (attQ_bsp hb (θ.read k) i) (attK_bsp hb (θ.read k) i))
      (fun i => attV_bsp hb (θ.read k) i * attO_bsp hb (θ.write k) i)
      (fun i t s => kernelProd K (attQ_bsp hb (η.read k) i) (attK_bsp hb (θ.read k) i) t s
        + kernelProd K (attQ_bsp hb (θ.read k) i) (attK_bsp hb (η.read k) i) t s)
      (fun i => attV_bsp hb (η.read k) i * attO_bsp hb (θ.write k) i
        + attV_bsp hb (θ.read k) i * attO_bsp hb (η.write k) i) Z
      (pairWeights sees
        (fun i => kernelProd K (attQ_bsp hb (θ.read k) i) (attK_bsp hb (θ.read k) i)) b n)
      n = 0 := by
  have e := (suffixFlat_castSucc_iff_block_rmsNorm hε hχ hf θ k Z η).1 h n
  -- the output of the block, and its derivative along the line, in the two forms
  have hv : A.f k (n * θ.read k) * θ.write k = _ :=
    (block_eq_attentionBlock_bsp hb (θ.read k) (θ.write k) n).trans
      (attentionPosBlock_eq_headsOut _ _ _ _ _ _ _ n)
  have h1 : HasDerivAt (fun τ : ℝ => A.f k ((n + τ • tangentRMS Z n) * (θ.read k + τ • η.read k))
        * (θ.write k + τ • η.write k))
      (fderiv ℝ (A.f k) (n * θ.read k) (tangentRMS Z n * θ.read k + n * η.read k) * θ.write k
        + A.f k (n * θ.read k) * η.write k) 0 := by
    have hin := hasDerivAt_matMul_bsp (hasDerivAt_line_bsp n (tangentRMS Z n))
      (hasDerivAt_line_bsp (θ.read k) (η.read k))
    have hin' := (hf k (n * θ.read k) (Set.mem_univ _)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hin (by simp only [zero_smul, add_zero])
    have hg := hasDerivAt_matMul_bsp hin' (hasDerivAt_line_bsp (θ.write k) (η.write k))
    simp only [Function.comp_apply, zero_smul, add_zero] at hg
    exact hg
  have h2 := hasDerivAt_headsOut_bsp (sees := sees) (b := b) (τ := 0)
    (n := fun τ : ℝ => n + τ • tangentRMS Z n) (hasDerivAt_line_bsp n (tangentRMS Z n))
    (Γ := fun τ i => kernelProd K (attQ_bsp hb (θ.read k) i + τ • attQ_bsp hb (η.read k) i)
      (attK_bsp hb (θ.read k) i + τ • attK_bsp hb (η.read k) i))
    (C := fun τ i => (attV_bsp hb (θ.read k) i + τ • attV_bsp hb (η.read k) i)
          * (attO_bsp hb (θ.write k) i + τ • attO_bsp hb (η.write k) i))
    (Γd := fun i t s => kernelProd K (attQ_bsp hb (η.read k) i) (attK_bsp hb (θ.read k) i) t s
        + kernelProd K (attQ_bsp hb (θ.read k) i) (attK_bsp hb (η.read k) i) t s)
    (Cd := fun i => attV_bsp hb (η.read k) i * attO_bsp hb (θ.write k) i
        + attV_bsp hb (θ.read k) i * attO_bsp hb (η.write k) i)
    (fun i t s => hasDerivAt_kernelProd_bsp t s)
    (fun i => by
      have := hasDerivAt_matMul_bsp (hasDerivAt_line_bsp (attV_bsp hb (θ.read k) i)
        (attV_bsp hb (η.read k) i)) (hasDerivAt_line_bsp (attO_bsp hb (θ.write k) i)
        (attO_bsp hb (η.write k) i))
      simp only [zero_smul, add_zero] at this
      exact this)
  simp only [zero_smul, add_zero] at h2
  have hfun : (fun τ : ℝ => A.f k ((n + τ • tangentRMS Z n) * (θ.read k + τ • η.read k))
        * (θ.write k + τ • η.write k))
      = fun τ : ℝ => headsOut (fun i => (attV_bsp hb (θ.read k) i + τ • attV_bsp hb (η.read k) i)
          * (attO_bsp hb (θ.write k) i + τ • attO_bsp hb (η.write k) i))
        (pairWeights sees (fun i => kernelProd K
          (attQ_bsp hb (θ.read k) i + τ • attQ_bsp hb (η.read k) i)
          (attK_bsp hb (θ.read k) i + τ • attK_bsp hb (η.read k) i)) b (n + τ • tangentRMS Z n))
        (n + τ • tangentRMS Z n) := by
    funext τ
    rw [block_eq_attentionBlock_bsp hb, attentionPosBlock_eq_headsOut]
    rfl
  rw [hfun] at h1
  have hdot := h1.unique h2
  unfold writeLHS at e
  rw [hdot, hv] at e
  exact e

omit [Fintype T] [DecidableEq d] in
/-- Helper: **the factorization of a product of two matrices of full rank.** If `P` has a left
inverse and `Q` a right inverse, then `p Q + P q = 0` only for `p = P G`, `q = -G Q`. -/
private theorem factor_of_mul_add_bsp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq dh]
    {P p : Matrix m dh ℝ} {Q q : Matrix dh n ℝ} {P' : Matrix dh m ℝ} {Q' : Matrix n dh ℝ}
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (h : p * Q + P * q = 0) :
    ∃ G : Matrix dh dh ℝ, p = P * G ∧ q = -(G * Q) := by
  refine ⟨-(q * Q'), ?_, ?_⟩
  · have h1 := congrArg (· * Q') h
    simp only [Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.zero_mul] at h1
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left h1
  · have h1 := congrArg (· * Q') h
    simp only [Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.zero_mul] at h1
    have h2 : p = -(P * (q * Q')) := eq_neg_of_add_eq_zero_left h1
    rw [h2] at h
    have h3 := congrArg (P' * ·) h
    simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_zero] at h3
    rw [← Matrix.mul_assoc P', ← Matrix.mul_assoc P', ← Matrix.mul_assoc P', hP, Matrix.one_mul,
      Matrix.one_mul] at h3
    rw [Matrix.neg_mul, neg_neg]
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h3))

omit [Fintype T] [DecidableEq d] in
/-- Helper: **the factorization with the kernels `R` and `R²`.** If `P` has a left inverse, `Q` a
right inverse and `R` is invertible, then `p R Q + P R q = 0` and `p R² Q + P R² q = 0` only for
`p = P G`, `q = -G Q` with a matrix `G` that commutes with `R`. -/
private theorem factor_commutant_bsp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq dh]
    {P p : Matrix m dh ℝ} {Q q : Matrix dh n ℝ} {P' : Matrix dh m ℝ} {Q' : Matrix n dh ℝ}
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hP : P' * P = 1) (hQ : Q * Q' = 1)
    (h1 : p * R * Q + P * R * q = 0) (h2 : p * (R * R) * Q + P * (R * R) * q = 0) :
    ∃ G : commutant R, p = P * (G : Matrix dh dh ℝ) ∧ q = -((G : Matrix dh dh ℝ) * Q) := by
  have hRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  have hiR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  -- the first pair: `p = P G` and `R q = -G R Q`
  obtain ⟨G, hG, hq⟩ := factor_of_mul_add_bsp (P := P) (p := p) (Q := R * Q) (q := R * q)
    (Q' := Q' * R⁻¹) hP
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, hRi])
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact h1)
  -- the second pair, after `P'` on the left and `Q'` on the right: `G R² = R G R`
  have h3 : G * (R * R) = R * (G * R) := by
    have e := congrArg (fun M => P' * M * Q') h2
    have e1 : P' * (p * (R * R) * Q + P * (R * R) * q) * Q'
        = (P' * P) * (G * (R * R)) * (Q * Q') + (P' * P) * (R * (R * q)) * Q' := by
      rw [hG]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have e2 : R * (R * q) * Q' = -(R * (G * R)) * (Q * Q') := by
      rw [hq]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e1, hP, hQ, Matrix.one_mul, Matrix.one_mul, e2, hQ, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul] at e
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact e)
  have hc : G * R = R * G := by
    have e := congrArg (· * R⁻¹) h3
    simp only [Matrix.mul_assoc, hRi, Matrix.mul_one] at e
    exact e
  refine ⟨⟨G, hc⟩, hG, ?_⟩
  have e := congrArg (R⁻¹ * ·) hq
  simp only [Matrix.mul_neg] at e
  rw [← Matrix.mul_assoc, hiR, Matrix.one_mul, ← Matrix.mul_assoc G, hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc, hiR, Matrix.one_mul] at e
  exact e

/-- Helper: the directions of the changes of basis inside the heads, as a linear map from the
families `(G_i, G'_i)`, `G_i` in the commutant of `K₁`:
`(W_{Q,i} G_i, -W_{K,i} G_i^⊤, W_{V,i} G'_i)` and `-G'_i W_{O,i}`. -/
private def headSpace_bsp (hb : IsAttentionPosBlock A k sees H dh K b) (R : Matrix d (A.r k) ℝ)
    (W : Matrix (A.w k) d ℝ) (K₁ : Matrix dh dh ℝ) :
    ((H → commutant K₁) × (H → Matrix dh dh ℝ)) →ₗ[ℝ]
      (Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) where
  toFun G := (Matrix.of fun a j => Sum.elim
        (fun m => (attQ_bsp hb R (hb.er j).1 * (G.1 (hb.er j).1 : Matrix dh dh ℝ)) a m)
        (Sum.elim
          (fun m => -(attK_bsp hb R (hb.er j).1 * (G.1 (hb.er j).1 : Matrix dh dh ℝ)ᵀ) a m)
          (fun m => (attV_bsp hb R (hb.er j).1 * G.2 (hb.er j).1) a m)) (hb.er j).2,
      Matrix.of fun p b => -(G.2 (hb.ew p).1 * attO_bsp hb W (hb.ew p).1) (hb.ew p).2 b)
  map_add' G G' := by
    refine Prod.ext ?_ ?_
    · ext a j
      simp only [Matrix.of_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add,
        Matrix.add_apply, Matrix.mul_add, Matrix.transpose_add]
      rcases (hb.er j).2 with m | m | m <;>
        simp only [Sum.elim_inl, Sum.elim_inr, neg_add]
    · ext p b
      simp only [Matrix.of_apply, Prod.snd_add, Pi.add_apply, Matrix.add_apply, Matrix.add_mul,
        neg_add]
  map_smul' c G := by
    refine Prod.ext ?_ ?_
    · ext a j
      simp only [Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul,
        Matrix.smul_apply, Matrix.mul_smul, Matrix.transpose_smul, RingHom.id_apply]
      rcases (hb.er j).2 with m | m | m <;>
        simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_neg]
    · ext p b
      simp only [Matrix.of_apply, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply, Matrix.smul_mul,
        RingHom.id_apply, smul_eq_mul, mul_neg]

omit [DecidableEq d] [Fintype d] in
/-- Helper: at most `H (c + d_h²)` dimensions, `c` the dimension of the commutant. -/
private theorem finrank_headSpace_le_bsp (hb : IsAttentionPosBlock A k sees H dh K b)
    (R : Matrix d (A.r k) ℝ) (W : Matrix (A.w k) d ℝ) (K₁ : Matrix dh dh ℝ) :
    Module.finrank ℝ (LinearMap.range (headSpace_bsp hb R W K₁))
      ≤ Fintype.card H * (Module.finrank ℝ (commutant K₁) + Fintype.card dh ^ 2) := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

end Translate

omit [Fintype T] [DecidableEq d] in
/-- Helper: a matrix with an invertible minor on the rows `ρ` has a left inverse. -/
private theorem exists_left_inv_of_minor_bsp {dh : Type} [Fintype dh] [DecidableEq dh] (ρ : dh ↪ d)
    (M : Matrix d dh ℝ) (h : (M.submatrix ρ id).det ≠ 0) : ∃ M' : Matrix dh d ℝ, M' * M = 1 := by
  classical
  refine ⟨(M.submatrix ρ id)⁻¹ * (1 : Matrix d d ℝ).submatrix ρ id, ?_⟩
  have h1 : (1 : Matrix d d ℝ).submatrix ρ id * M = M.submatrix ρ id := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [Matrix.mul_assoc, h1, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)]

/-- **An attention block with a position kernel and a position bias has a step under pre-RMSNorm
with `ε > 0`,** with `H (c + d_h²)` dimensions of symmetries inside it, `c` the dimension of the
matrices that commute with `R`: heads of width `d_h ≤ d` and total width `H d_h ≥ d ≥ 2`; every
token sees itself; the token `t` sees two other tokens `s₁`, `s₂` (possibly the same one) with
`K(t, s₁) = R` and `K(t, s₂) = R²`, `R` invertible; and the kernel does not vanish at any two
different tokens. -/
theorem hasBlockStep_attentionPos {ε : ℝ} (hε : 0 < ε) {A : Arch T d L}
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin L)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) (H dh : Type) [Fintype H]
    [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (hb : IsAttentionPosBlock A k sees H dh K b) (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (R : Matrix dh dh ℝ) (hR : IsUnit R.det)
    (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R) (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0)
    (hd : 2 ≤ Fintype.card d) (hdh : Fintype.card dh ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    HasBlockStep A dIn dOut k
      (Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) := by
  classical
  have hH : Nonempty H := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Fintype.card_eq_zero (α := H), zero_mul] at hW
    omega
  have hdhne : Nonempty dh := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Fintype.card_eq_zero (α := dh), mul_zero] at hW
    omega
  have hdne : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hT : Nonempty T := ⟨t⟩
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  obtain ⟨ρ⟩ : Nonempty (dh ↪ d) := Function.Embedding.nonempty_of_card_le hdh
  -- the read and the write of block `k` from the vector of the weights of the heads
  let Rd : HeadVec_bsp H dh d → Matrix d (A.r k) ℝ := fun x => Matrix.of fun a j =>
    Sum.elim (fun m => x (0, (hb.er j).1, m, a))
      (Sum.elim (fun m => x (1, (hb.er j).1, m, a)) fun m => x (2, (hb.er j).1, m, a)) (hb.er j).2
  let Wr : HeadVec_bsp H dh d → Matrix (A.w k) d ℝ := fun x => Matrix.of fun p a =>
    x (3, (hb.ew p).1, (hb.ew p).2, a)
  have hQ : ∀ x i, attQ_bsp hb (Rd x) i = vecIn_bsp 0 x i := fun x i => by
    ext a m; simp [Rd, attQ_bsp, vecIn_bsp]
  have hK : ∀ x i, attK_bsp hb (Rd x) i = vecIn_bsp 1 x i := fun x i => by
    ext a m; simp [Rd, attK_bsp, vecIn_bsp]
  have hV : ∀ x i, attV_bsp hb (Rd x) i = vecIn_bsp 2 x i := fun x i => by
    ext a m; simp [Rd, attV_bsp, vecIn_bsp]
  have hO : ∀ x i, attO_bsp hb (Wr x) i = vecOut_bsp x i := fun x i => by
    ext a m; simp [Wr, attO_bsp, vecOut_bsp]
  -- **an open condition:** the derivative of the block at `n₁` is injective
  obtain ⟨WQ, WK, WV, WO, n₁, hn₁⟩ := exists_injective_fderiv_attentionPosBlock (d := d) sees
    hrefl H dh K b hK0 hd hW
  let D : HeadVec_bsp H dh d → (Matrix T d ℝ →L[ℝ] Matrix T d ℝ) := fun x =>
    fderiv ℝ (fun n' : Matrix T d ℝ => A.f k (n' * Rd x) * Wr x) n₁
  let x₁ : HeadVec_bsp H dh d := fun p =>
    if p.1 = 0 then WQ p.2.1 p.2.2.2 p.2.2.1 else if p.1 = 1 then WK p.2.1 p.2.2.2 p.2.2.1
      else if p.1 = 2 then WV p.2.1 p.2.2.2 p.2.2.1 else WO p.2.1 p.2.2.1 p.2.2.2
  have hx₁ : Function.Injective (D x₁) := by
    have h1 : (fun n' : Matrix T d ℝ => A.f k (n' * Rd x₁) * Wr x₁)
        = attentionPosBlock sees K b WQ WK WV WO := by
      funext n'
      rw [block_eq_attentionBlock_bsp hb, funext (hQ x₁), funext (hK x₁), funext (hV x₁),
        funext (hO x₁)]
      congr 1
    show Function.Injective (fderiv ℝ (fun n' : Matrix T d ℝ => A.f k (n' * Rd x₁) * Wr x₁) n₁)
    rw [h1]
    exact hn₁
  have hDcont : Continuous D := by
    have hj : ContDiff ℝ 1 (fun p : HeadVec_bsp H dh d × Matrix T d ℝ =>
        A.f k (p.2 * Rd p.1) * Wr p.1) := by
      have hRd : ContDiff ℝ 1 (fun p : HeadVec_bsp H dh d × Matrix T d ℝ => p.2 * Rd p.1) := by
        refine contDiff_pi.2 fun t => contDiff_pi.2 fun j => ?_
        simp only [Matrix.mul_apply]
        refine ContDiff.sum fun a _ => ?_
        have h1 : ContDiff ℝ 1 fun p : HeadVec_bsp H dh d × Matrix T d ℝ => p.2 t a :=
          contDiff_pi.1 (contDiff_pi.1 contDiff_snd t) a
        refine h1.mul ?_
        show ContDiff ℝ 1 fun p : HeadVec_bsp H dh d × Matrix T d ℝ =>
          Sum.elim (fun m => p.1 (0, (hb.er j).1, m, a))
            (Sum.elim (fun m => p.1 (1, (hb.er j).1, m, a)) fun m => p.1 (2, (hb.er j).1, m, a))
            (hb.er j).2
        rcases (hb.er j).2 with m | m | m <;>
          exact contDiff_pi.1 contDiff_fst _
      have hfk : ContDiff ℝ 1 (A.f k) := (hf k).contDiff
      have hcomp := hfk.comp hRd
      refine contDiff_pi.2 fun t => contDiff_pi.2 fun a => ?_
      simp only [Matrix.mul_apply]
      refine ContDiff.sum fun p _ => ?_
      exact (contDiff_pi.1 (contDiff_pi.1 hcomp t) p).mul (contDiff_pi.1 contDiff_fst _)
    exact (ContDiff.fderiv (m := 1) (n := 0)
      (f := fun (x : HeadVec_bsp H dh d) (n' : Matrix T d ℝ) => A.f k (n' * Rd x) * Wr x)
      (g := fun _ => n₁) hj contDiff_const (by norm_num)).continuous
  have hopen : IsOpen {x | Function.Injective (D x)} :=
    ContinuousLinearMap.isOpen_injective.preimage hDcont
  -- **conditions that hold for almost all weights,** hence somewhere in this open set
  have hae : ∀ᵐ x : HeadVec_bsp H dh d,
      (∀ t' s' : T, t' ≠ s' → LinearIndependent ℚ (Sum.elim
        (fun i => kernelProd K (vecIn_bsp 0 x i) (vecIn_bsp 1 x i) t' s')
        fun i => (kernelProd K (vecIn_bsp 0 x i) (vecIn_bsp 1 x i) s' t')ᵀ))
      ∧ (∀ S : Finset H, S.Nonempty → ∑ i ∈ S, vecIn_bsp 2 x i * vecOut_bsp x i ≠ 0)
      ∧ (∑ i, vecIn_bsp 2 x i * vecOut_bsp x i).det ≠ 0
      ∧ ∀ (j : Fin 4) (i : H), (Matrix.of fun m m' : dh => x (j, i, m, ρ m')).det ≠ 0 := by
    filter_upwards [ae_queries_keys_bsp (ae_linearIndependent_kernelProd hd K hK0),
      ae_sum_values_bsp, ae_det_values_bsp hW,
      ae_all_iff.2 fun j => ae_all_iff.2 fun i => ae_minor_bsp ρ j i] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨x, hxD, hxΓ, hxS, hxdet, hxm⟩ := (Measure.dense_of_ae hae).inter_open_nonempty _ hopen
    ⟨x₁, hx₁⟩
  -- left and right inverses
  have hleft : ∀ (j : Fin 4) i, ∃ M' : Matrix dh d ℝ, M' * vecIn_bsp j x i = 1 := fun j i =>
    exists_left_inv_of_minor_bsp ρ _ (by
      have h1 : (vecIn_bsp j x i).submatrix ρ id
          = (Matrix.of fun m m' : dh => x (j, i, m, ρ m'))ᵀ := by
        ext m m'; rfl
      rw [h1, Matrix.det_transpose]
      exact hxm j i)
  have hright : ∀ i, ∃ M' : Matrix d dh ℝ, vecOut_bsp x i * M' = 1 := fun i => by
    obtain ⟨M', hM'⟩ := hleft 3 i
    refine ⟨M'ᵀ, ?_⟩
    have h1 : vecOut_bsp x i = (vecIn_bsp 3 x i)ᵀ := by ext m a; rfl
    rw [h1, ← Matrix.transpose_mul, hM', Matrix.transpose_one]
  refine ⟨Rd x, Wr x, ?_, ⟨n₁, hxD⟩, ?_⟩
  · -- the write has rank `d`, as `(∑ W_V W_O)` is invertible
    have h1 : (∑ i, vecIn_bsp 2 x i * vecOut_bsp x i)
        = (Matrix.of fun a p => vecIn_bsp 2 x (hb.ew p).1 a (hb.ew p).2 : Matrix d (A.w k) ℝ)
          * Wr x := by
      ext a b
      rw [Matrix.mul_apply, Matrix.sum_apply, ← Equiv.sum_comp hb.ew.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Wr, vecOut_bsp]
    have h2 : (∑ i, vecIn_bsp 2 x i * vecOut_bsp x i).rank = Fintype.card d :=
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hxdet))
    have h3 := Matrix.rank_mul_le_right
      (Matrix.of fun a p => vecIn_bsp 2 x (hb.ew p).1 a (hb.ew p).2 : Matrix d (A.w k) ℝ) (Wr x)
    rw [← h1, h2] at h3
    exact le_antisymm (Matrix.rank_le_card_width _) h3
  -- **the step**
  intro θ hRd hWk hθ
  refine ⟨LinearMap.range (headSpace_bsp hb (θ.read k) (θ.write k) R),
    finrank_headSpace_le_bsp hb _ _ _, ?_⟩
  intro Z η hflat
  have hfree := pairHeadsLHS_eq_zero_of_pairWeights hε hχ hf θ k.succ η sees
    (fun t => ⟨t, hrefl t⟩) _ b _ _ _ Z (by simpa only [hRd, hQ, hK] using hxΓ)
    (by simpa only [hRd, hWk, hV, hO] using hxS)
    (headsLHS_of_suffixFlat_bsp hε hχ hf hb θ Z η hflat)
  have hΓ0 : ∀ i t' s', t' ≠ s' → sees t' s' →
      kernelProd K (attQ_bsp hb (θ.read k) i) (attK_bsp hb (θ.read k) i) t' s' ≠ 0 := by
    intro i t' s' hne _
    have : kernelProd K (vecIn_bsp 0 x i) (vecIn_bsp 1 x i) t' s' ≠ 0 :=
      (hxΓ t' s' hne).ne_zero (Sum.inl i)
    simpa only [hRd, hQ, hK] using this
  have hC0 : ∀ i, attV_bsp hb (θ.read k) i * attO_bsp hb (θ.write k) i ≠ 0 := fun i => by
    have := hxS {i} (Finset.singleton_nonempty i)
    rw [Finset.sum_singleton] at this
    simpa only [hRd, hWk, hV, hO] using this
  obtain ⟨hZ, Z', hΓd, hCd, hflat'⟩ := pairHeadsStep_of_free hε hχ hf θ hθ k.succ η sees hrefl
    s₁ t h1 ht1 _ _ _ _ Z hΓ0 hC0
    (by simpa only [hRd, hWk, hV, hO] using isUnit_iff_ne_zero.2 hxdet) hfree
  refine ⟨hZ, Z', ?_, hflat'⟩
  -- the factorizations: `W_Q K(t, s) W_K^⊤` and `W_V W_O`
  have hG : ∀ i, ∃ G : commutant R,
      attQ_bsp hb (η.read k) i + Z * attQ_bsp hb (θ.read k) i
        = attQ_bsp hb (θ.read k) i * (G : Matrix dh dh ℝ) ∧
      (attK_bsp hb (η.read k) i + Z * attK_bsp hb (θ.read k) i)ᵀ
        = -((G : Matrix dh dh ℝ) * (attK_bsp hb (θ.read k) i)ᵀ) := by
    intro i
    obtain ⟨P', hP'⟩ := hleft 0 i
    obtain ⟨Q', hQ'⟩ := hleft 1 i
    -- the equation of a pair `(t, s)`, without the factor `1/√d_h`
    have hpair : ∀ s', t ≠ s' → sees t s' →
        (attQ_bsp hb (η.read k) i + Z * attQ_bsp hb (θ.read k) i) * K t s'
            * (attK_bsp hb (θ.read k) i)ᵀ
          + attQ_bsp hb (θ.read k) i * K t s'
            * (attK_bsp hb (η.read k) i + Z * attK_bsp hb (θ.read k) i)ᵀ = 0 := by
      intro s' hne hs'
      have e := hΓd i t s' hne hs'
      have e' : (Real.sqrt (Fintype.card dh))⁻¹ • ((attQ_bsp hb (η.read k) i
            + Z * attQ_bsp hb (θ.read k) i) * K t s' * (attK_bsp hb (θ.read k) i)ᵀ
          + attQ_bsp hb (θ.read k) i * K t s'
            * (attK_bsp hb (η.read k) i + Z * attK_bsp hb (θ.read k) i)ᵀ) = 0 := by
        simp only [kernelProd] at e
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add,
          Matrix.transpose_mul]
        have : ∀ a b c e : Matrix d d ℝ, a + b + (c + e) = (a + c) + b + e :=
          fun a b c e => by abel
        rw [this, smul_add, smul_add, smul_add, e, Matrix.mul_smul, Matrix.smul_mul,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        abel
      exact (smul_eq_zero.1 e').resolve_left hc
    refine factor_commutant_bsp (P' := P') (Q' := Q'ᵀ) hR (by rw [hRd, hQ]; exact hP')
      (by rw [hRd, hK, ← Matrix.transpose_mul, hQ', Matrix.transpose_one]) ?_ ?_
    · rw [← hK1]
      exact hpair s₁ h1.symm ht1
    · rw [← hK2]
      exact hpair s₂ h2.symm ht2
  have hG' : ∀ i, ∃ G : Matrix dh dh ℝ,
      attV_bsp hb (η.read k) i + Z * attV_bsp hb (θ.read k) i = attV_bsp hb (θ.read k) i * G ∧
      attO_bsp hb (η.write k) i - attO_bsp hb (θ.write k) i * Z'
        = -(G * attO_bsp hb (θ.write k) i) := by
    intro i
    obtain ⟨P', hP'⟩ := hleft 2 i
    obtain ⟨Q', hQ'⟩ := hright i
    refine factor_of_mul_add_bsp (P' := P') (Q' := Q') (by rw [hRd, hV]; exact hP')
      (by rw [hWk, hO]; exact hQ') ?_
    have e := hCd i
    rw [Matrix.add_mul, Matrix.mul_sub, ← Matrix.mul_assoc (attV_bsp hb (θ.read k) i),
      Matrix.mul_assoc Z]
    have : ∀ a b c e : Matrix d d ℝ, a + b + (c - e) = (a + c) + b - e := fun a b c e => by abel
    rw [this, e]
    abel
  choose G hGQ hGK using hG
  choose G' hGV hGO using hG'
  refine ⟨(G, G'), Prod.ext ?_ ?_⟩
  · ext a j
    obtain ⟨⟨i, m⟩, rfl⟩ := hb.er.symm.surjective j
    simp only [headSpace_bsp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Equiv.apply_symm_apply]
    rcases m with m | m | m
    · exact (congrFun (congrFun (hGQ i) a) m).symm
    · have h1 := congrFun (congrFun (hGK i) m) a
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply] at h1
      simp only [Sum.elim_inr, Sum.elim_inl, Matrix.mul_apply, Matrix.transpose_apply]
      refine Eq.trans ?_ h1.symm
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    · exact (congrFun (congrFun (hGV i) a) m).symm
  · ext p a
    obtain ⟨⟨i, m⟩, rfl⟩ := hb.ew.symm.surjective p
    simp only [headSpace_bsp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Equiv.apply_symm_apply]
    exact (congrFun (congrFun (hGO i) m) a).symm

end Skips
