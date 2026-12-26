import HyperLatent.Layers.HeadForm
import HyperLatent.Layers.Kinds
import SkipsLean.Symmetry.InsideBlocksAttentionPos

/-!
# Attention layers as layers of heads

Paper, Appendix A ("Layers"): for an attention head, `val_i(b) = b W_V,i W_O,i` and
`sc_i(a, b, δ) = a W_Q,i 𝓡^δ W_K,i^⊤ b^⊤ / √d_h`. In the step "Heads" of the proof of Theorem 2,
equation (10) says that these maps do not move. "For attention heads this leaves only their
symmetries (Karbevski and Mijoski, 2026, Appendix C.3)": `W_Q,i ↦ W_Q,i K`, `W_K,i ↦ W_K,i K^{-⊤}`
with `K` commuting with `𝓡`, and `W_V,i ↦ W_V,i K'`, `W_O,i ↦ K'⁻¹ W_O,i`.

* `exists_headForm_attention`: the head form of an attention layer; the scale `λ` multiplies
  `W_Q,i`.
* `exists_freeForm_attention`: good weights exist, so there is a free form. The matrix `B` of
  Lemma 10 is `[W_V,1 | … | W_V,H]`.
* `hasSymmetries_attention`: the symmetries. The scores and the values are even functions on the
  line `q + τ η` along a symmetry inside the heads, because `(1 + τ Γ) (1 - τ Γ) = 1 - τ² Γ²`; so
  the derivative vanishes.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Generic points, and derivatives along lines -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Countably many generic properties hold together at some point:** they hold almost everywhere
for a Haar measure. -/
private theorem exists_forall_of_countable_att [FiniteDimensional ℝ E] {ι : Type*} [Countable ι]
    {P : ι → E → Prop} (h : ∀ i, Generically (P i)) : ∃ x, ∀ i, P i x := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h1 : ∀ᵐ x ∂(MeasureTheory.Measure.addHaar : MeasureTheory.Measure E), ∀ i, P i x :=
    MeasureTheory.ae_all_iff.2 fun i => (h i).ae _
  exact h1.exists

/-- The derivative along `η` is the derivative of the function on the line `q + τ η`. -/
private theorem hasDerivAt_line_att {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E) :
    HasDerivAt (fun τ : ℝ => f (q + τ • η)) (fderiv ℝ f q η) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => q + τ • η) η 0 := by
    have e := ((hasDerivAt_id' (0 : ℝ)).smul_const η).const_add q
    rwa [one_smul] at e
  have h2 : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • η) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- If `f (q + τ η) = A + τ B + τ² C` for all `τ`, then `B` is the derivative along `η`. -/
private theorem fderiv_of_quadratic_att {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E)
    (A B C : F) (h : ∀ τ : ℝ, f (q + τ • η) = A + τ • B + (τ * τ) • C) : fderiv ℝ f q η = B := by
  have h1 := hasDerivAt_line_att hf η
  simp only [h] at h1
  have h2 : HasDerivAt (fun τ : ℝ => A + τ • B + (τ * τ) • C) B 0 := by
    have e1 : HasDerivAt (fun τ : ℝ => A + τ • B) ((1 : ℝ) • B) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
    have e2 : HasDerivAt (fun τ : ℝ => (τ * τ) • C) ((1 * 0 + 0 * 1 : ℝ) • C) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))).smul_const C
    have e3 := e1.fun_add e2
    rwa [one_smul, mul_zero, zero_mul, add_zero, zero_smul, add_zero] at e3
  exact h1.unique h2

/-- **A function that is even on a line** through `q` has derivative zero at `q` along it. -/
private theorem fderiv_eq_zero_of_even_att {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E)
    (h : ∀ τ : ℝ, f (q + (-τ) • η) = f (q + τ • η)) : fderiv ℝ f q η = 0 := by
  have h1 := hasDerivAt_line_att hf η
  -- `τ ↦ f (q - τ η)` is the same function, and its derivative is the opposite
  have h2 : HasDerivAt (fun τ : ℝ => f (q + (-τ) • η)) (-fderiv ℝ f q η) 0 := by
    have e1 := hasDerivAt_line_att hf (-η)
    rw [map_neg] at e1
    simpa only [smul_neg, neg_smul] using e1
  simp only [h] at h2
  have h3 : fderiv ℝ f q η = -fderiv ℝ f q η := h1.unique h2
  have h4 : (2 : ℝ) • fderiv ℝ f q η = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h3]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- **A function that is `1 + τ R` times an even function on a line** through `q`, to first order in
the linear map `R`: if `f - τ R f` is even in `τ` on the line `q + τ η`, then the derivative along
`η` is `R (f q)`. -/
private theorem fderiv_eq_of_even_mul_att {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E)
    (R : F →L[ℝ] F) (h : ∀ τ : ℝ, f (q + τ • η) - τ • R (f (q + τ • η))
      = f (q + (-τ) • η) - (-τ) • R (f (q + (-τ) • η))) : fderiv ℝ f q η = R (f q) := by
  have h0 : f (q + (0 : ℝ) • η) = f q := by rw [zero_smul, add_zero]
  -- the derivative of `f - τ R f`
  have h1 : ∀ η', HasDerivAt (fun τ : ℝ => f (q + τ • η') - τ • R (f (q + τ • η')))
      (fderiv ℝ f q η' - R (f q)) 0 := by
    intro η'
    have e1 := hasDerivAt_line_att hf η'
    have e2 : HasDerivAt (fun τ : ℝ => R (f (q + τ • η'))) (R (fderiv ℝ f q η')) 0 :=
      R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e1
    have e3 := e1.fun_sub ((hasDerivAt_id' (0 : ℝ)).fun_smul e2)
    rwa [zero_smul, one_smul, zero_add, zero_smul, add_zero] at e3
  -- the same for `-η` with `-τ R`
  have h2 : HasDerivAt (fun τ : ℝ => f (q + (-τ) • η) - (-τ) • R (f (q + (-τ) • η)))
      (-(fderiv ℝ f q η - R (f q))) 0 := by
    have e1 : HasDerivAt (fun τ : ℝ => f (q + τ • η) - τ • R (f (q + τ • η)))
        (fderiv ℝ f q η - R (f q)) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact h1 η
    have e2 := e1.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [neg_one_smul] at e2
    exact e2
  have h3 : HasDerivAt (fun τ : ℝ => f (q + τ • η) - τ • R (f (q + τ • η)))
      (-(fderiv ℝ f q η - R (f q))) 0 := by
    rw [funext h]
    exact h2
  have h4 : fderiv ℝ f q η - R (f q) = -(fderiv ℝ f q η - R (f q)) := (h1 η).unique h3
  have h5 : (2 : ℝ) • (fderiv ℝ f q η - R (f q)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h4]
    exact neg_add_cancel _
  exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_left two_ne_zero)

end General

/-! ### Analytic functions with values in matrices -/

section Analytic

variable {X l m n : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]
  [Fintype n]

omit [Fintype l] [Fintype m] [Fintype n] in
/-- The first component of an analytic pair is analytic. -/
private theorem analytic_fst_att {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y × Z} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).1) Set.univ :=
  analyticOnNhd_fst.comp hf (Set.mapsTo_univ _ _)

omit [Fintype l] [Fintype m] [Fintype n] in
/-- The second component of an analytic pair is analytic. -/
private theorem analytic_snd_att {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y × Z} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).2) Set.univ :=
  analyticOnNhd_snd.comp hf (Set.mapsTo_univ _ _)

/-- An entry of an analytic matrix is analytic. -/
private theorem analytic_entry_att {f : X → Matrix m n ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (a : m) (b : n) : AnalyticOnNhd ℝ (fun x => f x a b) Set.univ :=
  analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hf a) b

/-- A product of analytic matrices is analytic. -/
private theorem analytic_mul_att {f : X → Matrix l m ℝ} {g : X → Matrix m n ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun x => f x * g x) Set.univ := by
  refine AnalyticOnNhd.pi fun a => AnalyticOnNhd.pi fun b => ?_
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ =>
    (analytic_entry_att hf a k).mul (analytic_entry_att hg k b)

/-- A row times a matrix, both analytic, is analytic. -/
private theorem analytic_vecMul_att {f : X → m → ℝ} {g : X → Matrix m n ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun x => f x ᵥ* g x) Set.univ := by
  refine AnalyticOnNhd.pi fun b => ?_
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ =>
    (analyticOnNhd_pi_iff.1 hf k).mul (analytic_entry_att hg k b)

/-- The number `f A gᵀ` for analytic rows `f`, `g` and a fixed matrix `A` is analytic. -/
private theorem analytic_form_att {f : X → m → ℝ} {g : X → n → ℝ} (A : Matrix m n ℝ)
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun x => f x ⬝ᵥ (A *ᵥ g x)) Set.univ := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.analyticOnNhd_fun_sum _ fun a _ => (analyticOnNhd_pi_iff.1 hf a).mul
    (Finset.analyticOnNhd_fun_sum _ fun b _ =>
      analyticOnNhd_const.mul (analyticOnNhd_pi_iff.1 hg b))

/-- An analytic determinant. -/
private theorem analytic_det_att [DecidableEq n] {f : X → Matrix n n ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) : AnalyticOnNhd ℝ (fun x => (f x).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ => analytic_entry_att hf (σ i) i)

omit [Fintype l] in
/-- There are matrices with orthonormal columns, if there are at least as many rows as columns. -/
private theorem exists_orthonormal_att [DecidableEq n]
    (h : Fintype.card n ≤ Fintype.card m) : ∃ E : Matrix m n ℝ, Eᵀ * E = 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Matrix.of fun a k => if a = e k then 1 else 0, ?_⟩
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [Matrix.one_apply]
  · intro a _ ha
    simp [ha]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype l] in
/-- **An analytic matrix has a left inverse at generic points** if it has orthonormal columns at one
point: its Gram determinant is not zero there. -/
private theorem generic_left_inv_att [DecidableEq n] {f : X → Matrix m n ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) {x₀ : X} (h : (f x₀)ᵀ * f x₀ = 1) :
    Generically fun x => ∃ M : Matrix n m ℝ, M * f x = 1 := by
  have hT : AnalyticOnNhd ℝ (fun x => (f x)ᵀ) Set.univ :=
    AnalyticOnNhd.pi fun a => AnalyticOnNhd.pi fun b => analytic_entry_att hf b a
  refine ⟨fun x => ((f x)ᵀ * f x).det, analytic_det_att (analytic_mul_att hT hf),
    ⟨x₀, ?_⟩, fun x hx => ⟨((f x)ᵀ * f x)⁻¹ * (f x)ᵀ, ?_⟩⟩
  · show ((f x₀)ᵀ * f x₀).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx)]

omit [Fintype l] in
/-- The same for a right inverse and orthonormal rows. -/
private theorem generic_right_inv_att [DecidableEq m] {f : X → Matrix m n ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) {x₀ : X} (h : f x₀ * (f x₀)ᵀ = 1) :
    Generically fun x => ∃ M : Matrix n m ℝ, f x * M = 1 := by
  have hT : AnalyticOnNhd ℝ (fun x => (f x)ᵀ) Set.univ :=
    AnalyticOnNhd.pi fun a => AnalyticOnNhd.pi fun b => analytic_entry_att hf b a
  refine (generic_left_inv_att hT (x₀ := x₀) (by rw [Matrix.transpose_transpose, h])).mono ?_
  rintro x ⟨M, hM⟩
  exact ⟨Mᵀ, by rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
    Matrix.transpose_one]⟩

end Analytic

/-! ### The values and the scores of a head -/

section Heads

variable {T d H dh : Type} [Fintype d] [Fintype dh]

/-- The weights of an attention layer: `((W_Q, W_K, W_V), W)`. -/
private abbrev Wt_att (d H dh : Type) : Type :=
  ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ

/-- The values of head `i`: `val_i(x) = x W_V,i W_O,i`. -/
private def val_att (i : H) (q : Wt_att d H dh) (x : d → ℝ) : d → ℝ :=
  x ᵥ* (q.1.2.2 i * headWrite q.2 i)

/-- The scores of head `i` with the kernel `Kr` of the pair of tokens:
`sc_i(x, y) = x W_Q,i Kr W_K,i^⊤ y^⊤ / √d_h`. -/
private noncomputable def score_att (Kr : Matrix dh dh ℝ) (i : H) (q : Wt_att d H dh)
    (x y : d → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card dh))⁻¹ * ((x ᵥ* q.1.1 i) ⬝ᵥ (Kr *ᵥ (y ᵥ* q.1.2.1 i)))

variable [Fintype H] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The query matrix of head `i` is analytic in the weights. -/
private theorem analytic_WQ_att {q : X → Wt_att d H dh} (hq : AnalyticOnNhd ℝ q Set.univ) (i : H) :
    AnalyticOnNhd ℝ (fun x => (q x).1.1 i) Set.univ :=
  analyticOnNhd_pi_iff.1 (analytic_fst_att (analytic_fst_att hq)) i

/-- The key matrix of head `i` is analytic in the weights. -/
private theorem analytic_WK_att {q : X → Wt_att d H dh} (hq : AnalyticOnNhd ℝ q Set.univ) (i : H) :
    AnalyticOnNhd ℝ (fun x => (q x).1.2.1 i) Set.univ :=
  analyticOnNhd_pi_iff.1 (analytic_fst_att (analytic_snd_att (analytic_fst_att hq))) i

/-- The value matrix of head `i` is analytic in the weights. -/
private theorem analytic_WV_att {q : X → Wt_att d H dh} (hq : AnalyticOnNhd ℝ q Set.univ) (i : H) :
    AnalyticOnNhd ℝ (fun x => (q x).1.2.2 i) Set.univ :=
  analyticOnNhd_pi_iff.1 (analytic_snd_att (analytic_snd_att (analytic_fst_att hq))) i

/-- The write is analytic in the weights. -/
private theorem analytic_W_att {q : X → Wt_att d H dh} (hq : AnalyticOnNhd ℝ q Set.univ) :
    AnalyticOnNhd ℝ (fun x => (q x).2) Set.univ :=
  analytic_snd_att hq

/-- The write `W_O,i` of head `i` is analytic in the weights. -/
private theorem analytic_WO_att {q : X → Wt_att d H dh} (hq : AnalyticOnNhd ℝ q Set.univ) (i : H) :
    AnalyticOnNhd ℝ (fun x => headWrite (q x).2 i) Set.univ :=
  AnalyticOnNhd.pi fun k => AnalyticOnNhd.pi fun z =>
    analytic_entry_att (analytic_W_att hq) (i, k) z

/-- The values are analytic. -/
private theorem analytic_val_att {q : X → Wt_att d H dh} {f : X → d → ℝ}
    (hq : AnalyticOnNhd ℝ q Set.univ) (hf : AnalyticOnNhd ℝ f Set.univ) (i : H) :
    AnalyticOnNhd ℝ (fun x => val_att i (q x) (f x)) Set.univ :=
  analytic_vecMul_att hf (analytic_mul_att (analytic_WV_att hq i) (analytic_WO_att hq i))

/-- The scores are analytic. -/
private theorem analytic_score_att (Kr : Matrix dh dh ℝ) {q : X → Wt_att d H dh} {f g : X → d → ℝ}
    (hq : AnalyticOnNhd ℝ q Set.univ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hg : AnalyticOnNhd ℝ g Set.univ) (i : H) :
    AnalyticOnNhd ℝ (fun x => score_att Kr i (q x) (f x) (g x)) Set.univ :=
  analyticOnNhd_const.mul (analytic_form_att Kr (analytic_vecMul_att hf (analytic_WQ_att hq i))
    (analytic_vecMul_att hg (analytic_WK_att hq i)))

omit [Fintype H] in
/-- The scores of an attention layer are the scores of its heads and the bias. -/
private theorem posScores_eq_att (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (q : Wt_att d H dh) (v : Matrix T d ℝ) (i : H) :
    Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (v * q.1.1 i) (v * q.1.2.1 i)
      = Matrix.of fun r r' => score_att (K r r') i q (v r) (v r') + b i r r' := by
  ext r r'
  simp only [Skips.posScores, Matrix.of_apply, score_att, Matrix.mul_apply_eq_vecMul]

variable [Fintype T]

/-- **The output of an attention layer:** the sum over the heads and the tokens of the attention
weights times the values. -/
private theorem attention_out_att (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (q : Wt_att d H dh) (v : Matrix T d ℝ)
    (t : T) :
    (attentionLayer d sees H dh K b).out q v t = ∑ i, ∑ t', Skips.attnWeights sees
      (Matrix.of fun r r' => score_att (K r r') i q (v r) (v r') + b i r r') t t'
        • val_att i q (v t') := by
  funext z
  simp only [← posScores_eq_att]
  show (attentionMap sees K b q.1 v * q.2) t z = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the write of head `i` consists of the rows `(i, ·)`
  simp only [attentionMap, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, val_att,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.vecMul_vecMul]
  simp only [Matrix.vecMul, dotProduct, headWrite, Matrix.submatrix_apply, id, Matrix.mul_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- **An attention layer is analytic** in its weights and its input together. -/
private theorem analytic_out_att (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) :
    AnalyticOnNhd ℝ (fun p : Wt_att d H dh × Matrix T d ℝ =>
      (attentionLayer d sees H dh K b).out p.1 p.2) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : Wt_att d H dh × Matrix T d ℝ => p.1) Set.univ :=
    analyticOnNhd_fst
  have h2 : ∀ r, AnalyticOnNhd ℝ (fun p : Wt_att d H dh × Matrix T d ℝ => p.2 r) Set.univ :=
    fun r => analyticOnNhd_pi_iff.1 analyticOnNhd_snd r
  refine AnalyticOnNhd.pi fun t => ?_
  simp only [attention_out_att]
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun t' _ => ?_
  refine AnalyticOnNhd.smul ?_ (analytic_val_att h1 (h2 t') i)
  -- the softmax is analytic, and the scores are polynomials
  have h3 : AnalyticOnNhd ℝ (fun p : Wt_att d H dh × Matrix T d ℝ => (Matrix.of fun r r' =>
      score_att (K r r') i p.1 (p.2 r) (p.2 r') + b i r r' : Matrix T T ℝ)) Set.univ :=
    AnalyticOnNhd.pi fun r => AnalyticOnNhd.pi fun r' =>
      (analytic_score_att (K r r') h1 (h2 r) (h2 r') i).add analyticOnNhd_const
  exact analytic_entry_att ((Skips.analyticOnNhd_attnWeights (T := T) sees).comp h3
    (Set.mapsTo_univ _ _)) t t'

/-! ### The derivatives of the values and the scores -/

omit [Fintype H] in
/-- The scores as a bilinear form with the matrix `W_Q,i Kr W_K,i^⊤`. -/
private theorem score_eq_att (Kr : Matrix dh dh ℝ) (i : H) (q : Wt_att d H dh) (x y : d → ℝ) :
    score_att Kr i q x y
      = (Real.sqrt (Fintype.card dh))⁻¹ * (x ⬝ᵥ ((q.1.1 i * Kr * (q.1.2.1 i)ᵀ) *ᵥ y)) := by
  rw [score_att, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec x]

/-- The derivative of the values in the weights: `x (Ẇ_V W_O + W_V Ẇ_O)`. -/
private theorem fderiv_val_att (i : H) (q η : Wt_att d H dh) (x : d → ℝ) :
    fderiv ℝ (fun q' => val_att i q' x) q η
      = x ᵥ* (η.1.2.2 i * headWrite q.2 i + q.1.2.2 i * headWrite η.2 i) := by
  refine fderiv_of_quadratic_att
    (analytic_val_att analyticOnNhd_id analyticOnNhd_const i q (Set.mem_univ q)).differentiableAt η
    (val_att i q x) _ (x ᵥ* (η.1.2.2 i * headWrite η.2 i)) fun τ => ?_
  show x ᵥ* ((q.1.2.2 i + τ • η.1.2.2 i) * (headWrite q.2 i + τ • headWrite η.2 i)) = _
  simp only [val_att, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.vecMul_add, Matrix.vecMul_smul, smul_add, smul_smul]
  abel

/-- The derivative of the scores in the weights:
`x (Ẇ_Q Kr W_K^⊤ + W_Q Kr Ẇ_K^⊤) y^⊤ / √d_h`. -/
private theorem fderiv_score_att (Kr : Matrix dh dh ℝ) (i : H) (q η : Wt_att d H dh)
    (x y : d → ℝ) : fderiv ℝ (fun q' => score_att Kr i q' x y) q η
      = (Real.sqrt (Fintype.card dh))⁻¹ * (x ⬝ᵥ ((η.1.1 i * Kr * (q.1.2.1 i)ᵀ
          + q.1.1 i * Kr * (η.1.2.1 i)ᵀ) *ᵥ y)) := by
  refine fderiv_of_quadratic_att (analytic_score_att Kr analyticOnNhd_id analyticOnNhd_const
      analyticOnNhd_const i q (Set.mem_univ q)).differentiableAt η
    (score_att Kr i q x y) _ (score_att Kr i η x y) fun τ => ?_
  simp only [score_eq_att]
  show _ * (x ⬝ᵥ (((q.1.1 i + τ • η.1.1 i) * Kr * (q.1.2.1 i + τ • η.1.2.1 i)ᵀ) *ᵥ y)) = _
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  ring

/-- The derivative of the values in the row: they are linear in it. -/
private theorem fderiv_val_row_att (i : H) (q : Wt_att d H dh) (a p : d → ℝ) :
    fderiv ℝ (val_att i q) a p = val_att i q p := by
  refine fderiv_of_quadratic_att
    (analytic_val_att analyticOnNhd_const analyticOnNhd_id i a (Set.mem_univ a)).differentiableAt p
    (val_att i q a) _ 0 fun τ => ?_
  simp only [val_att, Matrix.add_vecMul, Matrix.smul_vecMul, smul_zero, add_zero]

/-! ### The symmetries inside the heads -/

omit [Fintype H] in
/-- **The directions of the symmetries inside the heads:** `(W_Q,i Γ_i, -W_K,i Γ_i^⊤)` with `Γ_i` in
the space of the matrices that commute with `𝓡`, and `(W_V,i Γ'_i, -Γ'_i W_O,i)`. -/
private def dir_att (Rot : Matrix dh dh ℝ) (q : Wt_att d H dh) :
    (H → Skips.commutant Rot × Matrix dh dh ℝ) →ₗ[ℝ] Wt_att d H dh where
  toFun g := ((fun i => q.1.1 i * ((g i).1 : Matrix dh dh ℝ),
    fun i => -(q.1.2.1 i * ((g i).1 : Matrix dh dh ℝ)ᵀ), fun i => q.1.2.2 i * (g i).2),
    Matrix.of fun p => (-((g p.1).2 * headWrite q.2 p.1)) p.2)
  map_add' g g' := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · exact funext fun i => Matrix.mul_add _ _ _
    · refine funext fun i => ?_
      show -(q.1.2.1 i * (((g i).1 : Matrix dh dh ℝ) + ((g' i).1 : Matrix dh dh ℝ))ᵀ)
        = -(q.1.2.1 i * ((g i).1 : Matrix dh dh ℝ)ᵀ) + -(q.1.2.1 i * ((g' i).1 : Matrix dh dh ℝ)ᵀ)
      rw [Matrix.transpose_add, Matrix.mul_add, neg_add]
    · exact funext fun i => Matrix.mul_add _ _ _
    · refine funext fun p => ?_
      show (-(((g p.1).2 + (g' p.1).2) * headWrite q.2 p.1)) p.2
        = (-((g p.1).2 * headWrite q.2 p.1) + -((g' p.1).2 * headWrite q.2 p.1)) p.2
      rw [Matrix.add_mul, neg_add]
  map_smul' c g := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · exact funext fun i => Matrix.mul_smul _ _ _
    · refine funext fun i => ?_
      show -(q.1.2.1 i * (c • ((g i).1 : Matrix dh dh ℝ))ᵀ)
        = c • -(q.1.2.1 i * ((g i).1 : Matrix dh dh ℝ)ᵀ)
      rw [Matrix.transpose_smul, Matrix.mul_smul, smul_neg]
    · exact funext fun i => Matrix.mul_smul _ _ _
    · refine funext fun p => ?_
      show (-((c • (g p.1).2) * headWrite q.2 p.1)) p.2
        = (c • -((g p.1).2 * headWrite q.2 p.1)) p.2
      rw [Matrix.smul_mul, smul_neg]

omit [Fintype d] in
/-- The dimension of the space of the symmetries inside the heads. -/
private theorem finrank_dirs_att (Rot : Matrix dh dh ℝ) :
    Module.finrank ℝ (H → Skips.commutant Rot × Matrix dh dh ℝ)
      = Fintype.card H * (Module.finrank ℝ (Skips.commutant Rot) + Fintype.card dh ^ 2) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

omit [Fintype H] in
/-- The symmetries inside the heads are independent if the `W_Q,i` and the `W_V,i` have left
inverses. -/
private theorem dir_injective_att [DecidableEq dh] (Rot : Matrix dh dh ℝ) (q : Wt_att d H dh)
    (hQ : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.1 i = 1)
    (hV : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.2.2 i = 1) : Function.Injective (dir_att Rot q) := by
  intro g g' h
  refine funext fun i => Prod.ext (Subtype.ext ?_) ?_
  · obtain ⟨M, hM⟩ := hQ i
    have h1 : q.1.1 i * ((g i).1 : Matrix dh dh ℝ) = q.1.1 i * ((g' i).1 : Matrix dh dh ℝ) :=
      congrFun (congrArg (fun x => x.1.1) h) i
    have h2 := congrArg (M * ·) h1
    simpa only [← Matrix.mul_assoc, hM, Matrix.one_mul] using h2
  · obtain ⟨M, hM⟩ := hV i
    have h1 : q.1.2.2 i * (g i).2 = q.1.2.2 i * (g' i).2 :=
      congrFun (congrArg (fun x => x.1.2.2) h) i
    have h2 := congrArg (M * ·) h1
    simpa only [← Matrix.mul_assoc, hM, Matrix.one_mul] using h2

/-- If `P` has a left inverse and `Q` a right inverse, then `p Q + P q = 0` only for `p = P G`,
`q = -G Q`. -/
private theorem factor_att [DecidableEq dh] {P p : Matrix d dh ℝ} {Q q : Matrix dh d ℝ}
    {P' : Matrix dh d ℝ} {Q' : Matrix d dh ℝ} (hP : P' * P = 1) (hQ : Q * Q' = 1)
    (h : p * Q + P * q = 0) : ∃ G : Matrix dh dh ℝ, p = P * G ∧ q = -(G * Q) := by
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
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h3)

/-- **The queries and the keys of one head:** if `A 𝓡 W_K^⊤ + W_Q 𝓡 B^⊤ = 0` and
`A 𝓡² W_K^⊤ + W_Q 𝓡² B^⊤ = 0`, with `W_Q`, `W_K` of full rank and `𝓡` invertible, then `A = W_Q G`
and `B^⊤ = -G W_K^⊤` for a matrix `G` that commutes with `𝓡`. -/
private theorem factor_commutant_att [DecidableEq dh] {R : Matrix dh dh ℝ} (hR : IsUnit R.det)
    {Q K A B : Matrix d dh ℝ} {Q' K' : Matrix dh d ℝ} (hQ : Q' * Q = 1) (hK : K' * K = 1)
    (h1 : A * R * Kᵀ + Q * R * Bᵀ = 0) (h2 : A * (R * R) * Kᵀ + Q * (R * R) * Bᵀ = 0) :
    ∃ G : Skips.commutant R, A = Q * (G : Matrix dh dh ℝ) ∧ Bᵀ = -((G : Matrix dh dh ℝ) * Kᵀ) := by
  have hKt : Kᵀ * K'ᵀ = 1 := by rw [← Matrix.transpose_mul, hK, Matrix.transpose_one]
  -- the first equation gives `A = W_Q G` and `𝓡 B^⊤ = -G 𝓡 W_K^⊤`
  obtain ⟨G, hA, hB⟩ := factor_att (P := Q) (p := A) (Q := R * Kᵀ) (q := R * Bᵀ) (P' := Q')
    (Q' := K'ᵀ * R⁻¹) hQ (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ, hKt, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hR])
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact h1)
  -- the second equation gives `G 𝓡² = 𝓡 G 𝓡`
  have h3 : G * (R * R) = R * (G * R) := by
    have e1 : Q * (G * (R * R) - R * (G * R)) * Kᵀ = 0 := by
      have e2 : Q * (R * R) * Bᵀ = Q * (R * (R * Bᵀ)) := by simp only [Matrix.mul_assoc]
      rw [e2, hB, hA] at h2
      rw [← h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    have e3 : Q' * (Q * (G * (R * R) - R * (G * R)) * Kᵀ) * K'ᵀ = 0 := by
      rw [e1, Matrix.mul_zero, Matrix.zero_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hKt,
      Matrix.mul_one] at e3
    exact sub_eq_zero.1 e3
  have hG : G * R = R * G := by
    have e1 := congrArg (· * R⁻¹) h3
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one] using e1
  refine ⟨⟨G, hG⟩, hA, ?_⟩
  have e2 := congrArg (R⁻¹ * ·) hB
  simp only [← Matrix.mul_assoc, hG] at e2
  simpa only [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
    using e2

omit [Fintype H] in
/-- **The step "For attention heads this leaves only their symmetries":** a direction along which
the products `W_V,i W_O,i` and `W_Q,i 𝓡^δ W_K,i^⊤`, `δ = 1, 2`, do not move is a direction of the
symmetries inside the heads. -/
private theorem mem_range_dir_att [DecidableEq dh] {Rot : Matrix dh dh ℝ} (hR : IsUnit Rot.det)
    {q : Wt_att d H dh} (hQ : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.1 i = 1)
    (hK : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.2.1 i = 1)
    (hV : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.2.2 i = 1)
    (hO : ∀ i, ∃ M : Matrix d dh ℝ, headWrite q.2 i * M = 1) (η : Wt_att d H dh)
    (h1 : ∀ i, η.1.2.2 i * headWrite q.2 i + q.1.2.2 i * headWrite η.2 i = 0)
    (h2 : ∀ i, η.1.1 i * Rot * (q.1.2.1 i)ᵀ + q.1.1 i * Rot * (η.1.2.1 i)ᵀ = 0)
    (h3 : ∀ i, η.1.1 i * (Rot * Rot) * (q.1.2.1 i)ᵀ + q.1.1 i * (Rot * Rot) * (η.1.2.1 i)ᵀ = 0) :
    η ∈ LinearMap.range (dir_att Rot q) := by
  -- one head after the other
  have key : ∀ i, ∃ g : Skips.commutant Rot × Matrix dh dh ℝ,
      η.1.1 i = q.1.1 i * (g.1 : Matrix dh dh ℝ)
        ∧ (η.1.2.1 i)ᵀ = -((g.1 : Matrix dh dh ℝ) * (q.1.2.1 i)ᵀ)
        ∧ η.1.2.2 i = q.1.2.2 i * g.2 ∧ headWrite η.2 i = -(g.2 * headWrite q.2 i) := by
    intro i
    obtain ⟨Q', hQ'⟩ := hQ i
    obtain ⟨K', hK'⟩ := hK i
    obtain ⟨V', hV'⟩ := hV i
    obtain ⟨O', hO'⟩ := hO i
    obtain ⟨G, hA, hB⟩ := factor_commutant_att hR hQ' hK' (h2 i) (h3 i)
    obtain ⟨G', hV2, hO2⟩ := factor_att hV' hO' (h1 i)
    exact ⟨(G, G'), hA, hB, hV2, hO2⟩
  choose g hg1 hg2 hg3 hg4 using key
  refine ⟨g, Prod.ext (Prod.ext (funext fun i => (hg1 i).symm)
    (Prod.ext (funext fun i => ?_) (funext fun i => (hg3 i).symm))) (funext fun p => ?_)⟩
  · have e := congrArg Matrix.transpose (hg2 i)
    rw [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose] at e
    exact e.symm
  · exact (congrFun (hg4 p.1) p.2).symm

/-! ### The output along the symmetries and along the change of basis -/

/-- **Two outputs agree** up to matrices `N`, `N'` on the right, if the scores agree at the pairs of
tokens that the mask allows and the values agree up to `N`, `N'`. -/
private theorem out_mul_congr_att (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) {q q' : Wt_att d H dh} {v v' : Matrix T d ℝ}
    {N N' : Matrix d d ℝ}
    (hs : ∀ i r r', sees r r' →
      score_att (K r r') i q (v r) (v r') = score_att (K r r') i q' (v' r) (v' r'))
    (hv : ∀ i r, val_att i q (v r) ᵥ* N = val_att i q' (v' r) ᵥ* N') :
    (attentionLayer d sees H dh K b).out q v * N
      = (attentionLayer d sees H dh K b).out q' v' * N' := by
  -- the softmax reads the scores only at the pairs that the mask allows
  have hA : ∀ i, Skips.attnWeights sees (Matrix.of fun r r' =>
        score_att (K r r') i q (v r) (v r') + b i r r')
      = Skips.attnWeights sees (Matrix.of fun r r' =>
        score_att (K r r') i q' (v' r) (v' r') + b i r r') := by
    intro i
    have hE : ∀ r r', (if sees r r' then
          Real.exp (score_att (K r r') i q (v r) (v r') + b i r r') else 0)
        = if sees r r' then
          Real.exp (score_att (K r r') i q' (v' r) (v' r') + b i r r') else 0 := by
      intro r r'
      split_ifs with h
      · rw [hs i r r' h]
      · rfl
    ext r r'
    simp only [Skips.attnWeights, Matrix.of_apply, hE]
    split_ifs with h
    · rw [hs i r r' h]
    · rfl
  refine funext fun t => ?_
  rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, attention_out_att, attention_out_att]
  simp only [Matrix.sum_vecMul, Matrix.smul_vecMul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by rw [hA i, hv i r]

omit [Fintype d] in
/-- **The part linear in `τ` cancels** in `(A + τ A') (B + τ B')`. -/
private theorem mul_line_att {l n : Type*} (A A' : Matrix l dh ℝ) (B B' : Matrix dh n ℝ)
    (h : A' * B + A * B' = 0) (τ : ℝ) :
    (A + τ • A') * (B + τ • B') = A * B + (τ * τ) • (A' * B') := by
  have e : (A + τ • A') * (B + τ • B')
      = A * B + τ • (A' * B + A * B') + (τ * τ) • (A' * B') := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul]
    abel
  rw [e, h, smul_zero, add_zero]

/-- **The symmetries inside the heads leave the layer unchanged,** to first order: along
`(W_Q Γ, -W_K Γ^⊤)` and `(W_V Γ', -Γ' W_O)` the scores and the values are even in `τ`, because
`(1 + τ Γ) (1 - τ Γ) = 1 - τ² Γ²`. -/
private theorem fderiv_out_dir_att [DecidableEq T] [DecidableEq d] [DecidableEq dh]
    (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (Rot : Matrix dh dh ℝ) (hK : CommutesWith sees K Rot) (q : Wt_att d H dh)
    (g : H → Skips.commutant Rot × Matrix dh dh ℝ) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' : Wt_att d H dh => (attentionLayer d sees H dh K b).out q' v) q
      (dir_att Rot q g) = 0 := by
  have hdiff : DifferentiableAt ℝ
      (fun q' : Wt_att d H dh => (attentionLayer d sees H dh K b).out q' v) q :=
    ((analytic_out_att sees K b).comp (analyticOnNhd_id.prod analyticOnNhd_const)
      (Set.mapsTo_univ _ _) q (Set.mem_univ q)).differentiableAt
  refine fderiv_eq_zero_of_even_att hdiff _ fun τ => ?_
  -- the scores at `τ`
  have hs : ∀ (τ : ℝ) i r r', sees r r' → ∀ x y, score_att (K r r') i (q + τ • dir_att Rot q g) x y
      = (Real.sqrt (Fintype.card dh))⁻¹ * (x ⬝ᵥ ((q.1.1 i * K r r' * (q.1.2.1 i)ᵀ + (τ * τ) •
        (q.1.1 i * ((g i).1 : Matrix dh dh ℝ) * K r r'
          * -(((g i).1 : Matrix dh dh ℝ) * (q.1.2.1 i)ᵀ))) *ᵥ y)) := by
    intro τ i r r' hrr x y
    have hc : ((g i).1 : Matrix dh dh ℝ) * K r r' = K r r' * ((g i).1 : Matrix dh dh ℝ) :=
      hK _ (g i).1.2 r r' hrr
    rw [score_eq_att, ← mul_line_att (q.1.1 i * K r r') _ (q.1.2.1 i)ᵀ _ ?_ τ]
    · show _ * (x ⬝ᵥ (((q.1.1 i + τ • (q.1.1 i * ((g i).1 : Matrix dh dh ℝ))) * K r r'
        * (q.1.2.1 i + τ • -(q.1.2.1 i * ((g i).1 : Matrix dh dh ℝ)ᵀ))ᵀ) *ᵥ y)) = _
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_neg,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.mul_assoc (q.1.1 i), hc]
      simp only [Matrix.mul_assoc]
      exact add_neg_cancel _
  -- the values at `τ`
  have hv : ∀ (τ : ℝ) i x, val_att i (q + τ • dir_att Rot q g) x
      = x ᵥ* (q.1.2.2 i * headWrite q.2 i
        + (τ * τ) • (q.1.2.2 i * (g i).2 * -((g i).2 * headWrite q.2 i))) := by
    intro τ i x
    rw [← mul_line_att (q.1.2.2 i) _ (headWrite q.2 i) _ ?_ τ]
    · rfl
    · rw [Matrix.mul_neg, Matrix.mul_assoc]
      exact add_neg_cancel _
  have h := out_mul_congr_att sees K b (q := q + (-τ) • dir_att Rot q g)
    (q' := q + τ • dir_att Rot q g) (v := v) (v' := v) (N := 1) (N' := 1)
    (fun i r r' hrr => by rw [hs _ i r r' hrr, hs _ i r r' hrr, neg_mul_neg])
    (fun i r => by rw [hv, hv, neg_mul_neg])
  rwa [Matrix.mul_one, Matrix.mul_one] at h

/-- **The direction of the change of basis (2):** the reads move along `-Y W_read`, the write along
`W Y`. -/
private def basisDir_att (q : Wt_att d H dh) : Matrix d d ℝ →ₗ[ℝ] Wt_att d H dh where
  toFun Y := ((fun i => -(Y * q.1.1 i), fun i => -(Y * q.1.2.1 i), fun i => -(Y * q.1.2.2 i)),
    q.2 * Y)
  map_add' Y Y' := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Matrix.mul_add _ _ _)
    all_goals
      exact funext fun i => (congrArg Neg.neg (Matrix.add_mul Y Y' _)).trans (neg_add _ _)
  map_smul' c Y := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Matrix.mul_smul _ _ _)
    all_goals
      exact funext fun i => (congrArg Neg.neg (Matrix.smul_mul c Y _)).trans (smul_neg _ _).symm

omit [Fintype H] [Fintype dh] in
/-- The row `x (1 + τ Y)` read through `(1 - τ Y) B` is even in `τ`. -/
private theorem vecMul_line_att (x : d → ℝ) (Y : Matrix d d ℝ) (B : Matrix d dh ℝ) (τ : ℝ) :
    (x + τ • (x ᵥ* Y)) ᵥ* (B + τ • -(Y * B)) = x ᵥ* B + (τ * τ) • -((x ᵥ* Y) ᵥ* (Y * B)) := by
  simp only [Matrix.vecMul_add, Matrix.add_vecMul, Matrix.vecMul_smul, Matrix.smul_vecMul,
    Matrix.vecMul_neg, Matrix.vecMul_vecMul, smul_neg, smul_add, smul_smul]
  abel

/-- **The change of basis (2) to first order** for an attention layer: on the line
`(q + τ ρ Y, v + τ v Y)` the scores are even in `τ` and the output is an even function times
`1 + τ Y`. -/
private theorem changeOfBasis_att [DecidableEq T] [DecidableEq d] [DecidableEq dh]
    (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (q : Wt_att d H dh) (Y : Matrix d d ℝ) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' : Wt_att d H dh => (attentionLayer d sees H dh K b).out q' v) q
        (basisDir_att q Y)
      + fderiv ℝ ((attentionLayer d sees H dh K b).out q) v (v * Y)
      = (attentionLayer d sees H dh K b).out q v * Y := by
  set Φ : Wt_att d H dh × Matrix T d ℝ → Matrix T d ℝ :=
    fun p => (attentionLayer d sees H dh K b).out p.1 p.2 with hΦ
  have hd : DifferentiableAt ℝ Φ (q, v) :=
    (analytic_out_att sees K b (q, v) (Set.mem_univ _)).differentiableAt
  -- the two derivatives are the parts of the derivative of the layer in both arguments
  have e1 : fderiv ℝ (fun q' : Wt_att d H dh => (attentionLayer d sees H dh K b).out q' v) q
      (basisDir_att q Y) = fderiv ℝ Φ (q, v) (basisDir_att q Y, 0) := by
    have h := hd.hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q v)
    exact DFunLike.congr_fun h.fderiv (basisDir_att q Y)
  have e2 : fderiv ℝ ((attentionLayer d sees H dh K b).out q) v (v * Y)
      = fderiv ℝ Φ (q, v) (0, v * Y) := by
    have h := hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) q v)
    exact DFunLike.congr_fun h.fderiv (v * Y)
  rw [e1, e2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  -- the layer on the line
  have hline : ∀ τ : ℝ, Φ ((q, v) + τ • (basisDir_att q Y, v * Y)) * (1 - τ • Y)
      = Φ ((q, v) + (-τ) • (basisDir_att q Y, v * Y)) * (1 - (-τ) • Y) := by
    intro τ
    refine out_mul_congr_att sees K b (fun i r r' _ => ?_) fun i r => ?_
    · -- the scores are even
      have hr : ∀ (τ : ℝ) r (B : Matrix d dh ℝ), (v + τ • (v * Y)) r ᵥ* (B + τ • -(Y * B))
          = v r ᵥ* B + (τ * τ) • -((v r ᵥ* Y) ᵥ* (Y * B)) :=
        fun τ r B => vecMul_line_att (v r) Y B τ
      show _ * (((v + τ • (v * Y)) r ᵥ* (q.1.1 i + τ • -(Y * q.1.1 i)))
          ⬝ᵥ (K r r' *ᵥ ((v + τ • (v * Y)) r' ᵥ* (q.1.2.1 i + τ • -(Y * q.1.2.1 i)))))
        = _ * (((v + (-τ) • (v * Y)) r ᵥ* (q.1.1 i + (-τ) • -(Y * q.1.1 i)))
          ⬝ᵥ (K r r' *ᵥ ((v + (-τ) • (v * Y)) r' ᵥ* (q.1.2.1 i + (-τ) • -(Y * q.1.2.1 i)))))
      rw [hr, hr, hr, hr, neg_mul_neg]
    · -- the values are an even function times `W_O,i (1 + τ Y)`
      have hr : ∀ τ : ℝ, val_att i (q + τ • basisDir_att q Y) ((v + τ • (v * Y)) r) ᵥ* (1 - τ • Y)
          = (v r ᵥ* q.1.2.2 i + (τ * τ) • -((v r ᵥ* Y) ᵥ* (Y * q.1.2.2 i)))
            ᵥ* (headWrite q.2 i - (τ * τ) • (headWrite q.2 i * Y * Y)) := by
        intro τ
        have h1 : val_att i (q + τ • basisDir_att q Y) ((v + τ • (v * Y)) r)
            = ((v r + τ • (v r ᵥ* Y)) ᵥ* (q.1.2.2 i + τ • -(Y * q.1.2.2 i)))
              ᵥ* (headWrite q.2 i + τ • (headWrite q.2 i * Y)) := (Matrix.vecMul_vecMul _ _ _).symm
        rw [h1, vecMul_line_att, Matrix.vecMul_vecMul]
        congr 1
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_smul]
        abel
      have h1 := hr (-τ)
      rw [neg_mul_neg] at h1
      exact (hr τ).trans h1.symm
  -- the multiplication by `Y` on the right
  let R : Matrix T d ℝ →L[ℝ] Matrix T d ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * Y
        map_add' := fun M N => Matrix.add_mul M N Y
        map_smul' := fun c M => Matrix.smul_mul c M Y }
  refine fderiv_eq_of_even_mul_att hd (basisDir_att q Y, v * Y) R fun τ => ?_
  have h := hline τ
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_smul] at h
  exact h

/-! ### Good weights -/

/-- The matrix `[W_V,1 | … | W_V,H]`, the matrix `B` of Lemma 10. -/
private def valueCols_att (q : Wt_att d H dh) : Matrix d (H × dh) ℝ :=
  Matrix.of fun z p => q.1.2.2 p.1 z p.2

/-- **The rank conditions on the weights of an attention layer:** every `W_Q,i`, `W_K,i`, `W_V,i`
has independent columns, every `W_O,i` independent rows, `[W_V,1 | … | W_V,H]` independent rows and
the write independent columns. -/
private structure Regular_att [DecidableEq d] [DecidableEq dh] (q : Wt_att d H dh) : Prop where
  inv_Q : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.1 i = 1
  inv_K : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.2.1 i = 1
  inv_V : ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.2.2 i = 1
  inv_O : ∀ i, ∃ M : Matrix d dh ℝ, headWrite q.2 i * M = 1
  inv_B : ∃ M : Matrix (H × dh) d ℝ, valueCols_att q * M = 1
  inv_W : ∃ M : Matrix d (H × dh) ℝ, M * q.2 = 1

omit [Fintype T] in
/-- The rank conditions on the reads of the heads hold for generic weights. -/
private theorem generic_reads_att [DecidableEq dh] (h1 : Fintype.card dh ≤ Fintype.card d) :
    Generically fun q : Wt_att d H dh => (∀ i, ∃ M : Matrix dh d ℝ, M * q.1.1 i = 1)
      ∧ (∀ i, ∃ M : Matrix dh d ℝ, M * q.1.2.1 i = 1)
      ∧ ∀ i, ∃ M : Matrix dh d ℝ, M * q.1.2.2 i = 1 := by
  obtain ⟨E, hE⟩ := exists_orthonormal_att h1
  have hid : AnalyticOnNhd ℝ (fun q : Wt_att d H dh => q) Set.univ := analyticOnNhd_id
  exact (Generically.all fun i => generic_left_inv_att (analytic_WQ_att hid i)
      (x₀ := ((fun _ => E, fun _ => E, fun _ => E), 0)) hE).and
    ((Generically.all fun i => generic_left_inv_att (analytic_WK_att hid i)
      (x₀ := ((fun _ => E, fun _ => E, fun _ => E), 0)) hE).and
    (Generically.all fun i => generic_left_inv_att (analytic_WV_att hid i)
      (x₀ := ((fun _ => E, fun _ => E, fun _ => E), 0)) hE))

omit [Fintype T] in
/-- **Generic weights satisfy the rank conditions,** in the scope `d_h ≤ d ≤ H d_h`. -/
private theorem generic_regular_att [DecidableEq d] [DecidableEq dh]
    (h1 : Fintype.card dh ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    Generically fun q : Wt_att d H dh => Regular_att q := by
  obtain ⟨E, hE⟩ := exists_orthonormal_att h1
  obtain ⟨F, hF⟩ := exists_orthonormal_att (m := H × dh) (n := d) (by rwa [Fintype.card_prod])
  have hid : AnalyticOnNhd ℝ (fun q : Wt_att d H dh => q) Set.univ := analyticOnNhd_id
  have hO : Generically fun q : Wt_att d H dh =>
      ∀ i, ∃ M : Matrix d dh ℝ, headWrite q.2 i * M = 1 :=
    Generically.all fun i => generic_right_inv_att (analytic_WO_att hid i)
      (x₀ := (0, Matrix.of fun p => Eᵀ p.2)) hE
  have hB : Generically fun q : Wt_att d H dh =>
      ∃ M : Matrix (H × dh) d ℝ, valueCols_att q * M = 1 := by
    have ha : AnalyticOnNhd ℝ (fun q : Wt_att d H dh => valueCols_att q) Set.univ :=
      AnalyticOnNhd.pi fun z => AnalyticOnNhd.pi fun p =>
        analytic_entry_att (analytic_WV_att hid p.1) z p.2
    exact generic_right_inv_att ha
      (x₀ := ((0, 0, fun i => Matrix.of fun z k => Fᵀ z (i, k)), 0)) hF
  have hW : Generically fun q : Wt_att d H dh => ∃ M : Matrix d (H × dh) ℝ, M * q.2 = 1 :=
    generic_left_inv_att (analytic_W_att hid) (x₀ := (0, F)) hF
  exact ((generic_reads_att h1).and (hO.and (hB.and hW))).mono fun q hq =>
    ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2.1, hq.2.2.1, hq.2.2.2⟩

/-- **No combination of the scores with integer coefficients vanishes for all inputs,** for generic
weights: for one combination `κ` that is not zero and has zero row sums. Some `κ_i(r, s) ≠ 0` with
`r ≠ s`. With `W_Q,i = e_p ⊗ e_j`, `W_K,i = e_p' ⊗ e_k` where `K(r, s)_jk ≠ 0`, `p ≠ p'`, zero for
the other heads, and the rows `e_p` at `r` and `e_p'` at `s`, only this term is left. -/
private theorem generic_indep_att [DecidableEq T] [DecidableEq d] [DecidableEq dh] [Nonempty dh]
    (K : T → T → Matrix dh dh ℝ) (hd : 2 ≤ Fintype.card d) (hK : ∀ r s, r ≠ s → K r s ≠ 0)
    (κ : H → T → T → ℤ) (hsum : ∀ i r, ∑ r', κ i r r' = 0) (hne : κ ≠ 0) :
    Generically fun q : Wt_att d H dh => ∃ v : Matrix T d ℝ,
      ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * score_att (K r r') i q (v r) (v r') ≠ 0 := by
  classical
  -- a coefficient that is not zero at two different tokens
  obtain ⟨i₀, r₀, s₀, hrs, hκ⟩ : ∃ i r s, r ≠ s ∧ κ i r s ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hne (funext fun i => funext fun r => funext fun s => ?_)
    by_cases hrs : r = s
    · have h := hsum i r
      rw [Finset.sum_eq_single r (fun r' _ h' => hall i r r' (Ne.symm h'))
        (fun h' => absurd (Finset.mem_univ r) h')] at h
      rw [← hrs]
      exact h
    · exact hall i r s hrs
  -- an entry of the kernel that is not zero, and two coordinates of the hidden states
  obtain ⟨j, k, hjk⟩ : ∃ j k, K r₀ s₀ j k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hK r₀ s₀ hrs (Matrix.ext hall)
  obtain ⟨p, p', hpp⟩ := Fintype.exists_pair_of_one_lt_card hd
  let q₀ : Wt_att d H dh := ((fun i => if i = i₀ then Matrix.single p j 1 else 0,
    fun i => if i = i₀ then Matrix.single p' k 1 else 0, 0), 0)
  let v₀ : Matrix T d ℝ := Matrix.of fun r z =>
    if (r = r₀ ∧ z = p) ∨ (r = s₀ ∧ z = p') then 1 else 0
  have hv1 : ∀ r, v₀ r p = if r = r₀ then 1 else 0 := by
    intro r
    simp only [v₀, Matrix.of_apply, hpp, and_true, and_false, or_false]
  have hv2 : ∀ r, v₀ r p' = if r = s₀ then 1 else 0 := by
    intro r
    simp only [v₀, Matrix.of_apply, hpp.symm, and_true, and_false, false_or]
  -- the scores at these weights
  have hsc : ∀ i r r', score_att (K r r') i q₀ (v₀ r) (v₀ r')
      = if i = i₀ then (Real.sqrt (Fintype.card dh))⁻¹
        * ((if r = r₀ then 1 else 0) * (K r r' j k * if r' = s₀ then 1 else 0)) else 0 := by
    intro i r r'
    rw [score_eq_att]
    by_cases hi : i = i₀
    · have e : q₀.1.1 i * K r r' * (q₀.1.2.1 i)ᵀ = Matrix.single p p' (K r r' j k) := by
        simp only [q₀, hi, ite_true, Matrix.transpose_single]
        rw [Matrix.single_mul_mul_single, one_mul, mul_one]
      rw [e, ite_eq_left hi, ← hv1, ← hv2]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
      rw [Finset.sum_eq_single p, Finset.sum_eq_single p']
      · simp
      · intro z _ hz
        simp [Ne.symm hz]
      · exact fun h => absurd (Finset.mem_univ _) h
      · intro z _ hz
        simp [Ne.symm hz]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have e : q₀.1.1 i * K r r' * (q₀.1.2.1 i)ᵀ = 0 := by
        simp only [q₀, hi, ite_false, Matrix.zero_mul]
      rw [e, ite_eq_right hi, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  refine ⟨fun q => ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * score_att (K r r') i q (v₀ r) (v₀ r'), ?_,
    ⟨q₀, ?_⟩, fun q hq => ⟨v₀, hq⟩⟩
  · exact Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun r _ =>
      Finset.analyticOnNhd_fun_sum _ fun r' _ => analyticOnNhd_const.mul
        (analytic_score_att (K r r') analyticOnNhd_id analyticOnNhd_const analyticOnNhd_const i)
  · -- only the term `(i₀, r₀, s₀)` is left
    simp only [hsc]
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single r₀, Finset.sum_eq_single s₀]
    · simp only [ite_true, one_mul, mul_one]
      exact mul_ne_zero (Int.cast_ne_zero.2 hκ) (mul_ne_zero hc hjk)
    · intro s _ hs
      simp only [hs, ite_false, mul_zero, ite_self]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro r _ hr
      simp only [hr, ite_false, zero_mul, mul_zero, ite_self, Finset.sum_const_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro i _ hi
      simp only [hi, ite_false, mul_zero, Finset.sum_const_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The conditions of `HeadForm.Good` -/

omit [Fintype H] in
/-- A matrix `M` with `x M y^⊤ = 0` for all `x` and `y` is zero. -/
private theorem eq_zero_of_form_att [DecidableEq d] {M : Matrix d d ℝ}
    (h : ∀ x y, x ⬝ᵥ (M *ᵥ y) = 0) : M = 0 := by
  ext a b
  have h1 := h (Pi.single a 1) (Pi.single b 1)
  rwa [Matrix.mulVec_single_one, single_one_dotProduct] at h1

omit [Fintype T] in
/-- **Equation (10) leaves only the symmetries inside the heads.** -/
private theorem finrank_flat_att [DecidableEq d] [DecidableEq dh] [Nonempty dh]
    {Rot : Matrix dh dh ℝ} (hR : IsUnit Rot.det) {q : Wt_att d H dh} (hq : Regular_att q)
    (V : Submodule ℝ (Wt_att d H dh))
    (hV : ∀ η ∈ V, (∀ i x, fderiv ℝ (fun q' => val_att i q' x) q η = 0)
      ∧ ∀ i x y, fderiv ℝ (fun q' => score_att Rot i q' x y) q η = 0
        ∧ fderiv ℝ (fun q' => score_att (Rot * Rot) i q' x y) q η = 0) :
    Module.finrank ℝ V
      ≤ Fintype.card H * (Module.finrank ℝ (Skips.commutant Rot) + Fintype.card dh ^ 2) := by
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  -- the space lies in the range of the linear map of the symmetries
  have hle : V ≤ LinearMap.range (dir_att Rot q) := by
    intro η hη
    obtain ⟨h1, h2⟩ := hV η hη
    refine mem_range_dir_att hR hq.inv_Q hq.inv_K hq.inv_V hq.inv_O η (fun i => ?_) (fun i => ?_)
      fun i => ?_
    · ext a z
      have h := h1 i (Pi.single a 1)
      rw [fderiv_val_att, Matrix.single_one_vecMul] at h
      exact congrFun h z
    · refine eq_zero_of_form_att fun x y => ?_
      have h := (h2 i x y).1
      rw [fderiv_score_att] at h
      exact (mul_eq_zero.1 h).resolve_left hc
    · refine eq_zero_of_form_att fun x y => ?_
      have h := (h2 i x y).2
      rw [fderiv_score_att] at h
      exact (mul_eq_zero.1 h).resolve_left hc
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le _).trans (finrank_dirs_att Rot).le)

omit [Fintype T] in
/-- Every head has values that are not zero. -/
private theorem val_ne_zero_att [DecidableEq d] [DecidableEq dh] [Nonempty dh] {q : Wt_att d H dh}
    (hq : Regular_att q) (i : H) : ∃ x, val_att i q x ≠ 0 := by
  obtain ⟨M, hM⟩ := hq.inv_V i
  obtain ⟨N, hN⟩ := hq.inv_O i
  obtain ⟨k⟩ := ‹Nonempty dh›
  refine ⟨Pi.single k 1 ᵥ* M, fun h => ?_⟩
  -- `e_k M W_V W_O N = e_k`
  have h1 := congrArg (· ᵥ* N) h
  simp only [val_att, Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hN, Matrix.mul_one, hM, Matrix.vecMul_one] at h1
  have h2 := congrFun h1 k
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

omit [Fintype T] in
/-- A row whose values vanish in all heads satisfies `p B = 0`. -/
private theorem val_sees_att [DecidableEq d] [DecidableEq dh] {q : Wt_att d H dh}
    (hq : Regular_att q) {p : d → ℝ} (h : ∀ i, val_att i q p = 0) : p ᵥ* valueCols_att q = 0 := by
  funext x
  obtain ⟨N, hN⟩ := hq.inv_O x.1
  have h1 := congrArg (· ᵥ* N) (h x.1)
  simp only [val_att, Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h1
  rw [Matrix.mul_assoc, hN, Matrix.mul_one] at h1
  exact congrFun h1 x.2

omit [Fintype T] in
/-- The values of all heads span `ℝ^d`. -/
private theorem span_val_att [DecidableEq d] [DecidableEq dh] {q : Wt_att d H dh}
    (hq : Regular_att q) :
    Submodule.span ℝ {r : d → ℝ | ∃ i x, r = val_att i q x} = ⊤ := by
  refine eq_top_iff.2 fun r _ => ?_
  obtain ⟨M, hM⟩ := hq.inv_W
  choose N hN using hq.inv_V
  -- `r = r M W`, a sum over the heads of combinations of the rows of `W_O,i`
  have h1 : r = ∑ i, val_att i q ((fun k => (r ᵥ* M) (i, k)) ᵥ* N i) := by
    have h2 : ∀ i, val_att i q ((fun k => (r ᵥ* M) (i, k)) ᵥ* N i)
        = (fun k => (r ᵥ* M) (i, k)) ᵥ* headWrite q.2 i := by
      intro i
      rw [val_att, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hN i, Matrix.one_mul]
    simp only [h2]
    calc r = (r ᵥ* M) ᵥ* q.2 := by rw [Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]
      _ = _ := by
        funext z
        rw [Finset.sum_apply]
        exact Fintype.sum_prod_type _
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, _, rfl⟩

omit [Fintype T] in
/-- **The step "All `ξ_k` vanish":** the parts of degree one and three in the row `x`, compared by
`x` and `2 x`. -/
private theorem radial_att [DecidableEq d] [DecidableEq dh] [Nonempty dh] [Nonempty H]
    {q : Wt_att d H dh} (hq : Regular_att q) (η : Wt_att d H dh) (ξ : ℝ)
    (h : ∀ i x, fderiv ℝ (fun q' => val_att i q' x) q η
      + ξ • fderiv ℝ (val_att i q) x ((1 - (x ⬝ᵥ x) / (Fintype.card d : ℝ)) • x) = 0) : ξ = 0 := by
  obtain ⟨i⟩ := ‹Nonempty H›
  obtain ⟨x, hx⟩ := val_ne_zero_att hq i
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (Matrix.zero_vecMul _)
  have hd : Nonempty d := by
    by_contra hd
    rw [not_nonempty_iff] at hd
    exact hx0 (Subsingleton.elim _ _)
  have h1 := h i x
  have h2 := h i ((2 : ℝ) • x)
  rw [fderiv_val_att, fderiv_val_row_att] at h1 h2
  have hs : ∀ (c : ℝ) y, val_att i q (c • y) = c • val_att i q y :=
    fun c y => Matrix.smul_vecMul _ _ _
  rw [hs] at h1
  rw [hs, hs, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul] at h2
  set A := x ᵥ* (η.1.2.2 i * headWrite q.2 i + q.1.2.2 i * headWrite η.2 i)
  set B := val_att i q x
  -- twice the first equation minus the second
  have h3 : (ξ * (6 * ((x ⬝ᵥ x) / (Fintype.card d : ℝ)))) • B = 0 := by
    have e : (ξ * (6 * ((x ⬝ᵥ x) / (Fintype.card d : ℝ)))) • B
        = (2 : ℝ) • (A + ξ • (1 - (x ⬝ᵥ x) / (Fintype.card d : ℝ)) • B)
          - ((2 : ℝ) • A + ξ • (1 - ((2 : ℝ) • (2 : ℝ) • (x ⬝ᵥ x)) / (Fintype.card d : ℝ))
            • (2 : ℝ) • B) := by
      simp only [smul_eq_mul]
      module
    rw [e, h1, h2, smul_zero, sub_zero]
  have h4 := (smul_eq_zero.1 h3).resolve_right hx
  refine (mul_eq_zero.1 h4).resolve_right (mul_ne_zero (by norm_num) (div_ne_zero ?_ ?_))
  · exact fun h => hx0 (dotProduct_self_eq_zero.1 h)
  · exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

end Heads

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

omit [DecidableEq T] [DecidableEq d] in
/-- **The head form of an attention layer:** `val_i(b) = b W_V,i W_O,i` and
`sc_i(a, b; r, r') = a W_Q,i K(r, r') W_K,i^⊤ b^⊤ / √d_h`. -/
theorem exists_headForm_attention (sees : T → T → Prop) [DecidableRel sees] (H dh : Type)
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) :
    ∃ F : HeadForm (attentionLayer d sees H dh K b) sees H,
      (∀ i q x, F.val i q x = x ᵥ* (q.1.2.2 i * headWrite q.2 i))
      ∧ ∀ i r r' q x y, F.sc i r r' q x y
          = (Real.sqrt (Fintype.card dh))⁻¹ * ((x ᵥ* q.1.1 i) ⬝ᵥ (K r r' *ᵥ (y ᵥ* q.1.2.1 i))) := by
  -- the scale `λ` multiplies the queries
  let scale : ℝ → Wt_att d H dh →ₗ[ℝ] Wt_att d H dh := fun lam =>
    { toFun := fun q => ((fun i => lam • q.1.1 i, q.1.2), q.2)
      map_add' := fun q q' => Prod.ext (Prod.ext (funext fun i => smul_add _ _ _) rfl) rfl
      map_smul' := fun c q =>
        Prod.ext (Prod.ext (funext fun i => smul_comm lam c (q.1.1 i)) rfl) rfl }
  refine ⟨{
    val := val_att
    sc := fun i r r' q x y => score_att (K r r') i q x y
    bias := b
    scale := scale
    out_eq := fun q v t => attention_out_att sees K b q v t
    scale_injective := ?_
    val_scale := fun lam i q x => rfl
    sc_scale := ?_
    analytic_val := fun i => analytic_val_att analyticOnNhd_fst analyticOnNhd_snd i
    analytic_sc := fun i r r' => analytic_score_att (K r r') analyticOnNhd_fst
      (analytic_fst_att analyticOnNhd_snd) (analytic_snd_att analyticOnNhd_snd) i
    val_neg := fun i q x => Matrix.neg_vecMul _ _
    sc_neg_left := ?_
    sc_neg_right := ?_ }, fun i q x => rfl, fun i r r' q x y => rfl⟩
  · intro lam hlam q q' h
    have e1 := congrArg (fun x : Wt_att d H dh => x.1.1) h
    have e2 := congrArg (fun x : Wt_att d H dh => x.1.2) h
    have e3 := congrArg (fun x : Wt_att d H dh => x.2) h
    exact Prod.ext
      (Prod.ext (funext fun i => smul_right_injective _ hlam.ne' (congrFun e1 i)) e2) e3
  · intro lam i r r' q x y
    show _ * ((x ᵥ* (lam • q.1.1 i)) ⬝ᵥ _) = lam * (_ * _)
    rw [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, mul_left_comm]
    rfl
  · intro i r r' q x y
    show _ * ((-x ᵥ* q.1.1 i) ⬝ᵥ _) = -(_ * _)
    rw [Matrix.neg_vecMul, neg_dotProduct, mul_neg]
  · intro i r r' q x y
    show _ * (_ ⬝ᵥ (K r r' *ᵥ (-y ᵥ* q.1.2.1 i))) = -(_ * _)
    rw [Matrix.neg_vecMul, Matrix.mulVec_neg, dotProduct_neg, mul_neg]

/-- **Attention layers have a free form at some weights,** in the scope of Appendix A. -/
theorem exists_freeForm_attention (sees : T → T → Prop) [DecidableRel sees] (H dh : Type)
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (Rot : Matrix dh dh ℝ) (hd : 2 ≤ Fintype.card d) (h1 : Fintype.card dh ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (t : T) (ht : TokenAt sees K Rot t)
    (hR : IsUnit Rot.det) (hK : ∀ r s, r ≠ s → K r s ≠ 0) (e₀ : d → ℝ) :
    ∃ q, Nonempty (FreeForm (attentionLayer d sees H dh K b) q t e₀
      (Fintype.card H * (Module.finrank ℝ (Skips.commutant Rot) + Fintype.card dh ^ 2))) := by
  obtain ⟨F, hval, hsc⟩ := exists_headForm_attention (d := d) sees H dh K b
  obtain ⟨s₁, s₂, hs1, hs2, hts1, hts2, hK1, hK2⟩ := ht.before
  -- there are heads, and coordinates in them
  have hHdh : 0 < Fintype.card H * Fintype.card dh := by omega
  have : Nonempty H := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_right hHdh)
  have : Nonempty dh := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left hHdh)
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- weights with the rank conditions at which no combination of the scores vanishes
  obtain ⟨q, hq⟩ := exists_forall_of_countable_att (E := Wt_att d H dh)
    (ι := Option (H → T → T → ℤ))
    (P := fun o q => o.elim (Regular_att q) fun κ => (∀ i r, ∑ r', κ i r r' = 0) → κ ≠ 0 →
      ∃ v : Matrix T d ℝ,
        ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * score_att (K r r') i q (v r) (v r') ≠ 0) (by
    rintro (_ | κ)
    · exact generic_regular_att h1 h2
    · by_cases hκ : (∀ i r, ∑ r', κ i r r' = 0) ∧ κ ≠ 0
      · exact (generic_indep_att K hd hK κ hκ.1 hκ.2).mono fun q hq _ _ => hq
      · exact Generically.of_forall fun q h3 h4 => absurd ⟨h3, h4⟩ hκ)
  have hreg : Regular_att q := hq none
  have hval' : ∀ i, F.val i = val_att i := fun i => funext fun q => funext fun x => hval i q x
  have hsc' : ∀ i r r', F.sc i r r' = score_att (K r r') i := fun i r r' =>
    funext fun q => funext fun x => funext fun y => hsc i r r' q x y
  -- these weights are good
  refine ⟨q, HeadForm.Good.exists_freeForm (F := F) (s₁ := s₁) (s₂ := s₂)
    { rB := H × dh
      B := valueCols_att q
      B_ne_zero := fun h3 => ?_
      val_ne_zero := fun i => ?_
      finrank_flat_le := fun V hV => ?_
      val_sees := fun a p h => ?_
      span_val := ?_
      radial := fun η ξ h => ?_
      indep := fun κ _ hsum hne => ?_ } ht.self hs1 hs2 hts1 hts2 e₀⟩
  · -- `B` has a right inverse
    obtain ⟨M, hM⟩ := hreg.inv_B
    rw [h3, Matrix.zero_mul] at hM
    exact zero_ne_one hM
  · rw [hval']
    exact val_ne_zero_att hreg i
  · refine finrank_flat_att hR hreg V fun η hη => ?_
    have h3 := hV η hη
    simp only [hval', hsc', hK1, hK2] at h3
    exact h3
  · refine val_sees_att hreg fun i => ?_
    have h3 := h i
    rw [hval'] at h3
    exact (fderiv_val_row_att i q a p).symm.trans h3
  · simp only [hval']
    exact span_val_att hreg
  · simp only [hval'] at h
    exact radial_att hreg η ξ h
  · simp only [hsc']
    exact hq (some κ) hsum hne

/-- **The symmetries of attention layers:** `r + d_h²` for every head, with `r` the dimension of the
space of the matrices that commute with `𝓡`, and the change of basis (2). -/
theorem hasSymmetries_attention (sees : T → T → Prop) [DecidableRel sees] (H dh : Type)
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (Rot : Matrix dh dh ℝ) (h1 : Fintype.card dh ≤ Fintype.card d) (hK : CommutesWith sees K Rot) :
    (attentionLayer d sees H dh K b).HasSymmetries
      (Fintype.card H * (Module.finrank ℝ (Skips.commutant Rot) + Fintype.card dh ^ 2)) where
  analytic := analytic_out_att sees K b
  generic_flat := by
    -- where the `W_Q,i` and the `W_V,i` have independent columns, the symmetries are independent
    refine (generic_reads_att (d := d) (H := H) h1).mono fun q hq =>
      ⟨LinearMap.range (dir_att Rot q), ?_, ?_⟩
    · exact ((LinearMap.finrank_range_of_inj (dir_injective_att Rot q hq.1 hq.2.2)).trans
        (finrank_dirs_att Rot)).ge
    · rintro η ⟨g, rfl⟩ v
      exact fderiv_out_dir_att sees K b Rot hK q g v
  changeOfBasis := fun q => ⟨basisDir_att q, fun Y v => changeOfBasis_att sees K b q Y v⟩

end HyperLatent
