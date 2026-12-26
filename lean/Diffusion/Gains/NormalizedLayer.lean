import Diffusion.Exact.Directions
import Diffusion.Gains.Symmetries
import Diffusion.Design.Scores
import HyperLatent.Layers.HeadForm

/-!
# Attention layers with normalized queries and keys, as layers of heads

Paper, Appendix B.2: "Under pre-RMSNorm, (F2) holds for networks in which queries and keys are
normalized". The proof is the one of `HyperLatent` for residual networks. It uses of a layer two
properties, `LayerSpec.HasSymmetries` for the upper bound and `FreeForm` for the lower bound, and
the second one follows for all layers of heads whose values and scores are analytic and odd in the
rows (`HyperLatent/Layers/HeadForm.lean`). Here are both properties for attention layers with
normalized queries and keys.

* `normalizedLayer`: the layer as a `LayerSpec`.
* `hasSymmetries_normalized`: its symmetries, from `Gains/Symmetries.lean`.
* `exists_good_normalized`: the layer as a layer of heads (`HyperLatent.HeadForm`) with good
  weights. That nothing but the symmetries of the layer keeps the scores is Lemma 8, `scores_kernel`
  of `Design/Scores.lean`. Networks without skips use it as well (`Gains/Skipless.lean`).
* `exists_freeForm_normalized`: the free form of the layer, for networks with skips.

The proofs. The row `val_i(x) = x W_V,i W_O,i` is what head `i` writes for a token with the row `x`,
and `sc_i(x, y) = ν(x W_Q,i) [γ_Q] K [γ_K] ν(y W_K,i)^⊤ / √d_h` is its score for a pair of tokens
with the rows `x`, `y`. For the symmetries: on the line `q + τ η` along a symmetry of the layer both
are even functions of `τ`, so the derivative of the output vanishes; on the line of the change of
basis `Y` the output is an even function times `1 + τ Y`. For the free form: at generic weights the
conditions `HeadForm.Good` hold. The scale of the scores multiplies the gains `γ_Q`.
-/

namespace Diffusion

open Matrix Skips
open HyperLatent (Generically LayerSpec FreeForm HeadForm)
open Qwen21.Design (contDiff_qkScore contDiff_vecMul_of)
open scoped Matrix.Norms.Elementwise

/-! ### Derivatives along lines, and inverses at generic points -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Countably many generic properties hold together at some point:** they hold almost everywhere
for a Haar measure. -/
private theorem exists_forall_of_countable_nl [FiniteDimensional ℝ E] {ι : Type*} [Countable ι]
    {P : ι → E → Prop} (h : ∀ i, Generically (P i)) : ∃ x, ∀ i, P i x := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h1 : ∀ᵐ x ∂(MeasureTheory.Measure.addHaar : MeasureTheory.Measure E), ∀ i, P i x :=
    MeasureTheory.ae_all_iff.2 fun i => (h i).ae _
  exact h1.exists

/-- The derivative along `η` is the derivative of the function on the line `q + τ η`. -/
private theorem hasDerivAt_line_nl {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E) :
    HasDerivAt (fun τ : ℝ => f (q + τ • η)) (fderiv ℝ f q η) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => q + τ • η) η 0 := by
    have e := ((hasDerivAt_id' (0 : ℝ)).smul_const η).const_add q
    rwa [one_smul] at e
  have h2 : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • η) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- If `f (q + τ η) = A + τ B + τ² C` for all `τ`, then `B` is the derivative along `η`. -/
private theorem fderiv_of_quadratic_nl {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E)
    (A B C : F) (h : ∀ τ : ℝ, f (q + τ • η) = A + τ • B + (τ * τ) • C) : fderiv ℝ f q η = B := by
  have h1 := hasDerivAt_line_nl hf η
  simp only [h] at h1
  have h2 : HasDerivAt (fun τ : ℝ => A + τ • B + (τ * τ) • C) B 0 := by
    have e1 : HasDerivAt (fun τ : ℝ => A + τ • B) ((1 : ℝ) • B) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
    have e2 : HasDerivAt (fun τ : ℝ => (τ * τ) • C) ((1 * 0 + 0 * 1 : ℝ) • C) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))).smul_const C
    have e3 := e1.fun_add e2
    rwa [one_smul, mul_zero, zero_mul, add_zero, zero_smul, add_zero] at e3
  exact h1.unique h2

/-- **A function that is `1 + τ R` times an even function on a line** through `q`, to first order in
the linear map `R`: if `f - τ R f` is even in `τ` on the line `q + τ η`, then the derivative along
`η` is `R (f q)`. -/
private theorem fderiv_eq_of_even_mul_nl {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E)
    (R : F →L[ℝ] F) (h : ∀ τ : ℝ, f (q + τ • η) - τ • R (f (q + τ • η))
      = f (q + (-τ) • η) - (-τ) • R (f (q + (-τ) • η))) : fderiv ℝ f q η = R (f q) := by
  have h0 : f (q + (0 : ℝ) • η) = f q := by rw [zero_smul, add_zero]
  -- the derivative of `f - τ R f`
  have h1 : HasDerivAt (fun τ : ℝ => f (q + τ • η) - τ • R (f (q + τ • η)))
      (fderiv ℝ f q η - R (f q)) 0 := by
    have e1 := hasDerivAt_line_nl hf η
    have e2 : HasDerivAt (fun τ : ℝ => R (f (q + τ • η))) (R (fderiv ℝ f q η)) 0 :=
      R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e1
    have e3 := e1.fun_sub ((hasDerivAt_id' (0 : ℝ)).fun_smul e2)
    rwa [zero_smul, one_smul, zero_add, h0] at e3
  -- the same function at `-τ`
  have h2 : HasDerivAt (fun τ : ℝ => f (q + (-τ) • η) - (-τ) • R (f (q + (-τ) • η)))
      (-(fderiv ℝ f q η - R (f q))) 0 := by
    have e1 : HasDerivAt (fun τ : ℝ => f (q + τ • η) - τ • R (f (q + τ • η)))
        (fderiv ℝ f q η - R (f q)) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact h1
    have e2 := e1.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [neg_one_smul] at e2
    exact e2
  rw [← funext h] at h2
  have h4 : fderiv ℝ f q η - R (f q) = -(fderiv ℝ f q η - R (f q)) := h1.unique h2
  have h5 : (2 : ℝ) • (fderiv ℝ f q η - R (f q)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h4]
    exact neg_add_cancel _
  exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_left two_ne_zero)

/-- **A function that is even on a line** through `q` has derivative zero at `q` along it. -/
private theorem fderiv_eq_zero_of_even_nl {f : E → F} {q : E} (hf : DifferentiableAt ℝ f q) (η : E)
    (h : ∀ τ : ℝ, f (q + τ • η) = f (q + (-τ) • η)) : fderiv ℝ f q η = 0 := by
  refine fderiv_eq_of_even_mul_nl hf η 0 fun τ => ?_
  simpa using h τ

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **A matrix that depends smoothly on a point has a left inverse at generic points** if it has one
at one point. -/
private theorem generic_left_inv_nl [DecidableEq n] {A : E → Matrix m n ℝ}
    (hA : ∀ i j, ContDiff ℝ ⊤ fun x => A x i j) {x₀ : E} {M : Matrix n m ℝ} (h : M * A x₀ = 1) :
    Generically fun x => ∃ M : Matrix n m ℝ, M * A x = 1 := by
  refine (generically_matrix hA x₀ fun v hv => ?_).mono fun x hx => exists_left_inverse hx
  rw [← Matrix.one_mulVec v, ← h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- The same for a right inverse. -/
private theorem generic_right_inv_nl [DecidableEq m] {A : E → Matrix m n ℝ}
    (hA : ∀ i j, ContDiff ℝ ⊤ fun x => A x i j) {x₀ : E} {M : Matrix n m ℝ} (h : A x₀ * M = 1) :
    Generically fun x => ∃ M : Matrix n m ℝ, A x * M = 1 := by
  refine (generic_left_inv_nl (A := fun x => (A x)ᵀ) (fun i j => hA j i) (x₀ := x₀) (M := Mᵀ)
    (by rw [← Matrix.transpose_mul, h, Matrix.transpose_one])).mono ?_
  rintro x ⟨M, hM⟩
  exact ⟨Mᵀ, by rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
    Matrix.transpose_one]⟩

/-- There are matrices with orthonormal columns, if there are at least as many rows as columns. -/
private theorem exists_orthonormal_nl [DecidableEq n]
    (h : Fintype.card n ≤ Fintype.card m) : ∃ A : Matrix m n ℝ, Aᵀ * A = 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Matrix.of fun a k => if a = e k then 1 else 0, ?_⟩
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [Matrix.one_apply]
  · intro a _ ha
    simp [ha]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- If `P` has a left inverse and `Q` a right inverse, then `p Q + P q = 0` only for `p = P G`,
`q = -G Q`. -/
private theorem factor_nl [DecidableEq n] {P p : Matrix m n ℝ} {Q q : Matrix n m ℝ}
    {P' : Matrix n m ℝ} {Q' : Matrix m n ℝ} (hP : P' * P = 1) (hQ : Q * Q' = 1)
    (h : p * Q + P * q = 0) : ∃ G : Matrix n n ℝ, p = P * G ∧ q = -(G * Q) := by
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

end General

/-! ### The values and the scores of a head -/

section Heads

variable {d H dh : Type} [Fintype d] [Fintype dh]

/-- The weights of the layer: `((W_read, γ), W_write)`. -/
private abbrev Wt_nl (d H dh : Type) : Type :=
  (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × (dh ⊕ dh → ℝ)) × Matrix (H × dh) d ℝ

omit [Fintype d] [Fintype dh] in
/-- The weights `((W_Q,i, W_K,i), (γ_Q, γ_K))` of the scores of head `i`. They are linear in the
weights of the layer. -/
private def scWts_nl (i : H) : Wt_nl d H dh →ₗ[ℝ] ScoreWts d dh where
  toFun q := ((Matrix.of fun a k => q.1.1 a (i, Sum.inl k),
    Matrix.of fun a k => q.1.1 a (i, Sum.inr (Sum.inl k))),
    (fun k => q.1.2 (Sum.inl k), fun k => q.1.2 (Sum.inr k)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value matrix `W_V,i` of head `i`. -/
private def valMat_nl (i : H) (q : Wt_nl d H dh) : Matrix d dh ℝ :=
  Matrix.of fun a k => q.1.1 a (i, Sum.inr (Sum.inr k))

/-- The write `W_O,i` of head `i`. -/
private def wrMat_nl (i : H) (q : Wt_nl d H dh) : Matrix dh d ℝ :=
  Matrix.of fun k a => q.2 (i, k) a

/-- The values of head `i`: `val_i(x) = x W_V,i W_O,i`. -/
private def val_nl (i : H) (q : Wt_nl d H dh) (x : d → ℝ) : d → ℝ :=
  x ᵥ* (valMat_nl i q * wrMat_nl i q)

/-- The scores of head `i` with the kernel `Kr` of the pair of tokens:
`sc_i(x, y) = ν(x W_Q,i) [γ_Q] Kr [γ_K] ν(y W_K,i)^⊤ / √d_h`. -/
private noncomputable def score_nl (ν : ℝ) (Kr : Matrix dh dh ℝ) (i : H) (q : Wt_nl d H dh)
    (x y : d → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card dh))⁻¹ * qkScore ν Kr (scWts_nl i q) x y

/-- A score reads the query, the key and the gains only. -/
private theorem qkScore_congr_nl {ν : ℝ} {Kr : Matrix dh dh ℝ} {w w' : ScoreWts d dh}
    {x x' y y' : d → ℝ} (h1 : x ᵥ* w.1.1 = x' ᵥ* w'.1.1) (h2 : y ᵥ* w.1.2 = y' ᵥ* w'.1.2)
    (h3 : w.2 = w'.2) : qkScore ν Kr w x y = qkScore ν Kr w' x' y' := by
  unfold qkScore
  rw [h1, h2, h3]

/-- RMSNorm is odd. -/
private theorem rmsRow_neg_nl {n : Type*} [Fintype n] (ν : ℝ) (v : n → ℝ) :
    rmsRow ν (-v) = -rmsRow ν v := by
  unfold rmsRow
  rw [neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]

/-- The scores are odd in the row of the query. -/
private theorem qkScore_neg_left_nl (ν : ℝ) (Kr : Matrix dh dh ℝ) (w : ScoreWts d dh)
    (x y : d → ℝ) : qkScore ν Kr w (-x) y = -qkScore ν Kr w x y := by
  unfold qkScore
  rw [neg_vecMul, rmsRow_neg_nl, neg_mul, neg_vecMul, neg_dotProduct]

/-- The scores are odd in the row of the key. -/
private theorem qkScore_neg_right_nl (ν : ℝ) (Kr : Matrix dh dh ℝ) (w : ScoreWts d dh)
    (x y : d → ℝ) : qkScore ν Kr w x (-y) = -qkScore ν Kr w x y := by
  unfold qkScore
  rw [neg_vecMul, rmsRow_neg_nl, neg_mul, dotProduct_neg]

variable [Fintype H] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The entries of `W_V,i` are smooth in the weights. -/
private theorem contDiff_valMat_nl (i : H) (a : d) (k : dh) :
    ContDiff ℝ ⊤ fun q : Wt_nl d H dh => valMat_nl i q a k :=
  contDiff_pi.1 (contDiff_pi.1 contDiff_fst.fst a) (i, Sum.inr (Sum.inr k))

/-- The entries of `W_O,i` are smooth in the weights. -/
private theorem contDiff_wrMat_nl (i : H) (k : dh) (a : d) :
    ContDiff ℝ ⊤ fun q : Wt_nl d H dh => wrMat_nl i q k a :=
  contDiff_pi.1 (contDiff_pi.1 contDiff_snd (i, k)) a

/-- The values are smooth in the weights and the row. -/
private theorem contDiff_val_nl {q : X → Wt_nl d H dh} {f : X → d → ℝ}
    (hq : ContDiff ℝ ⊤ q) (hf : ContDiff ℝ ⊤ f) (i : H) :
    ContDiff ℝ ⊤ fun x => val_nl i (q x) (f x) := by
  refine contDiff_vecMul_of hf fun a z => ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => ((contDiff_valMat_nl i a k).comp hq).mul
    ((contDiff_wrMat_nl i k z).comp hq)

/-- The weights of the scores are smooth in the weights. -/
private theorem contDiff_scWts_nl (i : H) :
    ContDiff ℝ ⊤ fun q : Wt_nl d H dh => scWts_nl i q := by
  have h : ∀ a p, ContDiff ℝ ⊤ fun q : Wt_nl d H dh => q.1.1 a p := fun a p =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_fst.fst a) p
  have h' : ∀ x, ContDiff ℝ ⊤ fun q : Wt_nl d H dh => q.1.2 x := fun x =>
    contDiff_pi.1 contDiff_fst.snd x
  exact ((contDiff_pi.2 fun a => contDiff_pi.2 fun k => h a _).prodMk
    (contDiff_pi.2 fun a => contDiff_pi.2 fun k => h a _)).prodMk
    ((contDiff_pi.2 fun k => h' _).prodMk (contDiff_pi.2 fun k => h' _))

/-- The scores are smooth in the weights and the rows. -/
private theorem contDiff_score_nl {ν : ℝ} (hν : 0 < ν) (Kr : Matrix dh dh ℝ)
    {q : X → Wt_nl d H dh} {f g : X → d → ℝ} (hq : ContDiff ℝ ⊤ q) (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (i : H) :
    ContDiff ℝ ⊤ fun x => score_nl ν Kr i (q x) (f x) (g x) := by
  have h1 : ContDiff ℝ ⊤ fun x => scWts_nl i (q x) := (contDiff_scWts_nl i).comp hq
  have h2 : ContDiff ℝ ⊤ fun x => qkScore ν Kr (scWts_nl i (q x)) (f x) (g x) :=
    ContDiff.comp (g := fun p : ScoreWts d dh × (d → ℝ) × (d → ℝ) => qkScore ν Kr p.1 p.2.1 p.2.2)
      (f := fun x => (scWts_nl i (q x), f x, g x)) (contDiff_qkScore hν Kr)
      (h1.prodMk (hf.prodMk hg))
  exact contDiff_const.mul h2

omit [Fintype H] in
/-- The derivative of the values in the weights: `x (Ẇ_V W_O + W_V Ẇ_O)`. -/
private theorem fderiv_val_nl [Finite H] (i : H) (q η : Wt_nl d H dh) (x : d → ℝ) :
    fderiv ℝ (fun q' => val_nl i q' x) q η
      = x ᵥ* (valMat_nl i η * wrMat_nl i q + valMat_nl i q * wrMat_nl i η) := by
  have := Fintype.ofFinite H
  have hd : ContDiff ℝ ⊤ fun q' : Wt_nl d H dh => val_nl i q' x :=
    contDiff_val_nl contDiff_id contDiff_const i
  refine fderiv_of_quadratic_nl (hd.differentiable (by simp) q) η
    (val_nl i q x) _ (x ᵥ* (valMat_nl i η * wrMat_nl i η)) fun τ => ?_
  show x ᵥ* ((valMat_nl i q + τ • valMat_nl i η) * (wrMat_nl i q + τ • wrMat_nl i η)) = _
  simp only [val_nl, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.vecMul_add, Matrix.vecMul_smul, smul_add, smul_smul]
  abel

omit [Fintype H] in
/-- The derivative of the values in the row: they are linear in it. -/
private theorem fderiv_val_row_nl [Finite H] (i : H) (q : Wt_nl d H dh) (a p : d → ℝ) :
    fderiv ℝ (val_nl i q) a p = val_nl i q p := by
  have := Fintype.ofFinite H
  have hd : ContDiff ℝ ⊤ (val_nl i q) := contDiff_val_nl contDiff_const contDiff_id i
  refine fderiv_of_quadratic_nl (hd.differentiable (by simp) a) p (val_nl i q a) _ 0 fun τ => ?_
  simp only [val_nl, Matrix.add_vecMul, Matrix.smul_vecMul, smul_zero, add_zero]

/-- The derivative of a score in the weights is the derivative of `qkScore` along the weights of
the head, up to the factor `1/√d_h`. -/
private theorem fderiv_score_nl {ν : ℝ} (hν : 0 < ν) (Kr : Matrix dh dh ℝ) (i : H)
    (q η : Wt_nl d H dh) (x y : d → ℝ) : fderiv ℝ (fun q' => score_nl ν Kr i q' x y) q η
      = (Real.sqrt (Fintype.card dh))⁻¹
        * fderiv ℝ (fun w => qkScore ν Kr w x y) (scWts_nl i q) (scWts_nl i η) := by
  have h1 : ContDiff ℝ ⊤ fun q' : Wt_nl d H dh => score_nl ν Kr i q' x y :=
    contDiff_score_nl hν Kr contDiff_id contDiff_const contDiff_const i
  have h2 : ContDiff ℝ ⊤ fun w : ScoreWts d dh => qkScore ν Kr w x y :=
    ContDiff.comp (g := fun p : ScoreWts d dh × (d → ℝ) × (d → ℝ) => qkScore ν Kr p.1 p.2.1 p.2.2)
      (f := fun w => (w, x, y)) (contDiff_qkScore hν Kr)
      (contDiff_id.prodMk contDiff_const)
  -- both are derivatives on the same line
  have h3 := hasDerivAt_line_nl (h1.differentiable (by simp) q) η
  have h4 := (hasDerivAt_line_nl (h2.differentiable (by simp) (scWts_nl i q))
    (scWts_nl i η)).const_mul (Real.sqrt (Fintype.card dh))⁻¹
  exact h3.unique h4

/-! ### The symmetries of the layer as directions -/

omit [Fintype H] in
/-- **The directions of the symmetries:** `(W_V,i Z_i, -Z_i W_O,i)` for a matrix `Z_i` per head, and
`(-α ⊙ γ_Q, α ⊙ γ_K)` for a row `α` that commutes with the kernel. -/
private def dir_nl [DecidableEq dh] (R : Matrix dh dh ℝ) (q : Wt_nl d H dh) :
    ((H → Matrix dh dh ℝ) × diagCommutant R) →ₗ[ℝ] Wt_nl d H dh where
  toFun g := ((Matrix.of fun a p => Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) fun k => (valMat_nl p.1 q * g.1 p.1) a k) p.2,
    gainScal dh g.2 * q.1.2), Matrix.of fun p z => (-(g.1 p.1 * wrMat_nl p.1 q)) p.2 z)
  map_add' g g' := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext a ⟨i, k | k | k⟩
      · exact (add_zero (0 : ℝ)).symm
      · exact (add_zero (0 : ℝ)).symm
      · exact congrFun (congrFun (Matrix.mul_add (valMat_nl i q) (g.1 i) (g'.1 i)) a) k
    · show gainScal dh ((g.2 : dh → ℝ) + (g'.2 : dh → ℝ)) * q.1.2 = _
      rw [map_add, add_mul]
      rfl
    · ext ⟨i, k⟩ z
      show (-((g.1 i + g'.1 i) * wrMat_nl i q)) k z
        = (-(g.1 i * wrMat_nl i q) + -(g'.1 i * wrMat_nl i q)) k z
      rw [Matrix.add_mul, neg_add]
  map_smul' c g := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext a ⟨i, k | k | k⟩
      · exact (mul_zero c).symm
      · exact (mul_zero c).symm
      · exact congrFun (congrFun (Matrix.mul_smul (valMat_nl i q) c (g.1 i)) a) k
    · show gainScal dh (c • (g.2 : dh → ℝ)) * q.1.2 = _
      rw [map_smul, smul_mul_assoc]
      rfl
    · ext ⟨i, k⟩ z
      show (-((c • g.1 i) * wrMat_nl i q)) k z = (c • -(g.1 i * wrMat_nl i q)) k z
      rw [Matrix.smul_mul, smul_neg]

omit [Fintype d] in
/-- The dimension of the space of the symmetries. -/
private theorem finrank_dirs_nl [DecidableEq dh] (R : Matrix dh dh ℝ) :
    Module.finrank ℝ ((H → Matrix dh dh ℝ) × diagCommutant R)
      = Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (diagCommutant R) := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

omit [Fintype H] in
/-- The symmetries are independent if the `W_V,i` have left inverses and no gain is zero. -/
private theorem dir_injective_nl [DecidableEq dh] (R : Matrix dh dh ℝ) (q : Wt_nl d H dh)
    (hV : ∀ i, ∃ M : Matrix dh d ℝ, M * valMat_nl i q = 1) (hγ : ∀ x, q.1.2 x ≠ 0) :
    Function.Injective (dir_nl R q) := by
  intro g g' h
  refine Prod.ext (funext fun i => ?_) (Subtype.ext (funext fun x => ?_))
  · obtain ⟨M, hM⟩ := hV i
    have h1 : valMat_nl i q * g.1 i = valMat_nl i q * g'.1 i := congrArg (valMat_nl i) h
    have h2 := congrArg (M * ·) h1
    simpa only [← Matrix.mul_assoc, hM, Matrix.one_mul] using h2
  · have h1 : (g.2 : dh → ℝ) x * q.1.2 (Sum.inr x) = (g'.2 : dh → ℝ) x * q.1.2 (Sum.inr x) :=
      congrFun (congrArg (fun w : Wt_nl d H dh => w.1.2) h) (Sum.inr x)
    exact mul_right_cancel₀ (hγ _) h1

/-- **The score along a scaling of the gains** by `-α` and `α`: if `diag(α)` commutes with the
kernel `Kr`, the score at `τ` differs from the score at `0` by a multiple of `τ²`. -/
private theorem qkScore_line_nl [DecidableEq dh] {Kr : Matrix dh dh ℝ} {α : dh → ℝ}
    (hα : diagonal α * Kr = Kr * diagonal α) (ν : ℝ) (w : ScoreWts d dh) (x y : d → ℝ) (τ : ℝ) :
    qkScore ν Kr (w.1, (fun k => w.2.1 k + τ * (-α k * w.2.1 k),
        fun k => w.2.2 k + τ * (α k * w.2.2 k))) x y
      = qkScore ν Kr w x y
        - (τ * τ) * qkScore ν Kr (w.1, (fun k => α k * w.2.1 k, fun k => α k * w.2.2 k)) x y := by
  have hα' : ∀ i j, α i * Kr i j = Kr i j * α j := fun i j => by
    have h1 := congrFun (congrFun hα i) j
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  unfold qkScore
  generalize rmsRow ν (x ᵥ* w.1.1) = u
  generalize rmsRow ν (y ᵥ* w.1.2) = v
  simp only [dotProduct, Matrix.vecMul, Pi.mul_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-τ * u i * w.2.1 i * v j * w.2.2 j) * hα' i j

omit [Fintype H] in
/-- The scores are even on the line along a symmetry, if the row `α` commutes with the kernel. -/
private theorem score_dir_nl [DecidableEq dh] {R Kr : Matrix dh dh ℝ} (ν : ℝ) (i : H)
    (q : Wt_nl d H dh) (g : (H → Matrix dh dh ℝ) × diagCommutant R)
    (hα : diagonal (g.2 : dh → ℝ) * Kr = Kr * diagonal (g.2 : dh → ℝ)) (x y : d → ℝ) (τ : ℝ) :
    score_nl ν Kr i (q + τ • dir_nl R q g) x y
      = score_nl ν Kr i (q + (-τ) • dir_nl R q g) x y := by
  have h : ∀ τ : ℝ, qkScore ν Kr (scWts_nl i (q + τ • dir_nl R q g)) x y
      = qkScore ν Kr (scWts_nl i q) x y - (τ * τ) * qkScore ν Kr ((scWts_nl i q).1,
        (fun k => (g.2 : dh → ℝ) k * (scWts_nl i q).2.1 k,
          fun k => (g.2 : dh → ℝ) k * (scWts_nl i q).2.2 k)) x y := by
    intro τ
    rw [← qkScore_line_nl hα]
    -- the queries and the keys do not move
    have h0 : ∀ M : Matrix d dh ℝ, M + τ • Matrix.of (fun _ _ => (0 : ℝ)) = M := fun M => by
      ext a k
      simp
    refine qkScore_congr_nl (congrArg (x ᵥ* ·) (h0 (scWts_nl i q).1.1))
      (congrArg (y ᵥ* ·) (h0 (scWts_nl i q).1.2)) rfl
  simp only [score_nl, h, neg_mul_neg]

omit [Fintype H] in
/-- The values are even on the line along a symmetry. -/
private theorem val_dir_nl [DecidableEq dh] (R : Matrix dh dh ℝ) (i : H) (q : Wt_nl d H dh)
    (g : (H → Matrix dh dh ℝ) × diagCommutant R) (x : d → ℝ) (τ : ℝ) :
    val_nl i (q + τ • dir_nl R q g) x = val_nl i (q + (-τ) • dir_nl R q g) x := by
  have h : ∀ τ : ℝ, val_nl i (q + τ • dir_nl R q g) x = x ᵥ* (valMat_nl i q * wrMat_nl i q
      + (τ * τ) • (valMat_nl i q * g.1 i * -(g.1 i * wrMat_nl i q))) := by
    intro τ
    show x ᵥ* ((valMat_nl i q + τ • (valMat_nl i q * g.1 i))
      * (wrMat_nl i q + τ • -(g.1 i * wrMat_nl i q))) = _
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
      Matrix.mul_assoc, smul_add, smul_neg, smul_smul]
    abel
  rw [h, h, neg_mul_neg]

omit [Fintype H] [Fintype dh] in
/-- **The direction of the change of basis:** the reads move along `-Y W_read`, the write along
`W_write Y`, and the gains do not move. -/
private def basisDir_nl (q : Wt_nl d H dh) : Matrix d d ℝ →ₗ[ℝ] Wt_nl d H dh where
  toFun Y := ((-(Y * q.1.1), 0), q.2 * Y)
  map_add' Y Y' := Prod.ext (Prod.ext
    ((congrArg Neg.neg (Matrix.add_mul Y Y' _)).trans (neg_add _ _)) (add_zero _).symm)
    (Matrix.mul_add _ _ _)
  map_smul' c Y := Prod.ext (Prod.ext
    ((congrArg Neg.neg (Matrix.smul_mul c Y _)).trans (smul_neg _ _).symm) (smul_zero _).symm)
    (Matrix.mul_smul _ _ _)

omit [Fintype H] [Fintype dh] in
/-- The row `x (1 + τ Y)` read through `(1 - τ Y) B` is even in `τ`. -/
private theorem vecMul_line_nl {n : Type*} (x : d → ℝ) (Y : Matrix d d ℝ) (B : Matrix d n ℝ)
    (τ : ℝ) :
    (x + τ • (x ᵥ* Y)) ᵥ* (B + τ • -(Y * B)) = x ᵥ* B + (τ * τ) • -((x ᵥ* Y) ᵥ* (Y * B)) := by
  simp only [Matrix.vecMul_add, Matrix.add_vecMul, Matrix.vecMul_smul, Matrix.smul_vecMul,
    Matrix.vecMul_neg, Matrix.vecMul_vecMul, smul_neg, smul_add, smul_smul]
  abel

omit [Fintype H] in
/-- **The scores are even on the line of the change of basis:** the queries and the keys are, and
the gains do not move. -/
private theorem score_basis_nl (ν : ℝ) (Kr : Matrix dh dh ℝ) (i : H) (q : Wt_nl d H dh)
    (Y : Matrix d d ℝ) (x y : d → ℝ) (τ : ℝ) :
    score_nl ν Kr i (q + τ • basisDir_nl q Y) (x + τ • (x ᵥ* Y)) (y + τ • (y ᵥ* Y))
      = score_nl ν Kr i (q + (-τ) • basisDir_nl q Y) (x + (-τ) • (x ᵥ* Y))
        (y + (-τ) • (y ᵥ* Y)) := by
  have h : scWts_nl i (basisDir_nl q Y)
      = ((-(Y * (scWts_nl i q).1.1), -(Y * (scWts_nl i q).1.2)), 0) := rfl
  unfold score_nl
  simp only [map_add, map_smul, h]
  generalize scWts_nl i q = w
  have hr : ∀ (x : d → ℝ) (B : Matrix d dh ℝ), (x + τ • (x ᵥ* Y)) ᵥ* (B + τ • -(Y * B))
      = (x + (-τ) • (x ᵥ* Y)) ᵥ* (B + (-τ) • -(Y * B)) := fun x B => by
    rw [vecMul_line_nl, vecMul_line_nl, neg_mul_neg]
  refine congrArg _ (qkScore_congr_nl (hr x w.1.1) (hr y w.1.2) ?_)
  show w.2 + τ • 0 = w.2 + (-τ) • 0
  rw [smul_zero, smul_zero]

end Heads

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

section Normalized

variable (d) (sees : T → T → Prop) [DecidableRel sees] (H dh : Type) [Fintype H] [Fintype dh]
  [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (R : Matrix dh dh ℝ) (ν : ℝ)

/-- **An attention layer with normalized queries and keys,** as a layer of `HyperLatent`: its inner
weights are the matrix `W_read` and the gains. -/
noncomputable def normalizedLayer : LayerSpec T d where
  In := Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × (dh ⊕ dh → ℝ)
  w := H × dh
  f q v := (GainKind.normalized sees H dh K b R ν).f q.2 (v * q.1)

variable {d sees H dh K b R ν}

/-! ### The output of the layer -/

omit [DecidableEq T] [DecidableEq d] in
/-- **The output of the layer:** the sum over the heads and the tokens of the attention weights
times the values. -/
private theorem out_nl (q : Wt_nl d H dh) (v : Matrix T d ℝ) (t : T) :
    (normalizedLayer d sees H dh K b R ν).out q v t = ∑ i, ∑ t', attnWeights sees
      (Matrix.of fun r r' => score_nl ν (K r r') i q (v r) (v r') + b i r r') t t'
        • val_nl i q (v t') := by
  funext z
  -- what the heads write, before `W_write`
  obtain ⟨N, hN⟩ : ∃ N : Matrix T (H × dh) ℝ,
    N = (GainKind.normalized sees H dh K b R ν).f q.1.2 (v * q.1.1) := ⟨_, rfl⟩
  have h0 : (normalizedLayer d sees H dh K b R ν).out q v t z = (N * q.2) t z := by
    rw [hN]
    rfl
  rw [h0, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the write of head `i` consists of the rows `(i, ·)`
  have h1 : ∀ k, N t (i, k) = ∑ s, attnWeights sees (Matrix.of fun r r' =>
      score_nl ν (K r r') i q (v r) (v r') + b i r r') t s * (v s ᵥ* valMat_nl i q) k := fun k => by
    rw [hN]
    rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Finset.sum_congr rfl fun k _ => congrArg (· * q.2 (i, k) z) (h1 k)).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [val_nl, ← Matrix.vecMul_vecMul]
  show _ = _ * ∑ k, (v s ᵥ* valMat_nl i q) k * q.2 (i, k) z
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

omit [DecidableEq T] [DecidableEq d] in
/-- **The layer is analytic** in its weights and its input together. -/
private theorem analytic_out_nl (hν : 0 < ν) :
    AnalyticOnNhd ℝ (fun p : Wt_nl d H dh × Matrix T d ℝ =>
      (normalizedLayer d sees H dh K b R ν).out p.1 p.2) Set.univ := by
  have h2 : ∀ r, ContDiff ℝ ⊤ fun p : Wt_nl d H dh × Matrix T d ℝ => p.2 r :=
    fun r => contDiff_pi.1 contDiff_snd r
  refine AnalyticOnNhd.pi fun t => ?_
  simp only [out_nl]
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun t' _ => ?_
  refine AnalyticOnNhd.smul ?_ (contDiff_val_nl contDiff_fst (h2 t') i).analyticOnNhd
  -- the softmax is analytic, and so are the scores
  have h3 : AnalyticOnNhd ℝ (fun p : Wt_nl d H dh × Matrix T d ℝ => (Matrix.of fun r r' =>
      score_nl ν (K r r') i p.1 (p.2 r) (p.2 r') + b i r r' : Matrix T T ℝ)) Set.univ :=
    AnalyticOnNhd.pi fun r => AnalyticOnNhd.pi fun r' =>
      ((contDiff_score_nl hν (K r r') contDiff_fst (h2 r) (h2 r') i).add
        contDiff_const).analyticOnNhd
  have h4 := (analyticOnNhd_attnWeights (T := T) sees).comp h3 (Set.mapsTo_univ _ _)
  exact analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 h4 t) t'

omit [DecidableEq T] [DecidableEq d] in
/-- **Two outputs agree** up to matrices `N`, `N'` on the right, if the scores agree at the pairs of
tokens that the mask allows and the values agree up to `N`, `N'`. -/
private theorem out_mul_congr_nl {q q' : Wt_nl d H dh} {v v' : Matrix T d ℝ} {N N' : Matrix d d ℝ}
    (hs : ∀ i r r', sees r r' →
      score_nl ν (K r r') i q (v r) (v r') = score_nl ν (K r r') i q' (v' r) (v' r'))
    (hv : ∀ i r, val_nl i q (v r) ᵥ* N = val_nl i q' (v' r) ᵥ* N') :
    (normalizedLayer d sees H dh K b R ν).out q v * N
      = (normalizedLayer d sees H dh K b R ν).out q' v' * N' := by
  -- the softmax reads the scores only at the pairs that the mask allows
  have hA : ∀ i, attnWeights sees (Matrix.of fun r r' =>
        score_nl ν (K r r') i q (v r) (v r') + b i r r')
      = attnWeights sees (Matrix.of fun r r' =>
        score_nl ν (K r r') i q' (v' r) (v' r') + b i r r') := by
    intro i
    have hE : ∀ r r', (if sees r r' then
          Real.exp (score_nl ν (K r r') i q (v r) (v r') + b i r r') else 0)
        = if sees r r' then
          Real.exp (score_nl ν (K r r') i q' (v' r) (v' r') + b i r r') else 0 := by
      intro r r'
      split_ifs with h
      · rw [hs i r r' h]
      · rfl
    ext r r'
    simp only [attnWeights, Matrix.of_apply, hE]
    split_ifs with h
    · rw [hs i r r' h]
    · rfl
  refine funext fun t => ?_
  rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, out_nl, out_nl]
  simp only [Matrix.sum_vecMul, Matrix.smul_vecMul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by rw [hA i, hv i r]

omit [DecidableEq T] in
/-- **The symmetries leave the layer unchanged,** to first order: along them the scores and the
values are even in `τ`. -/
private theorem fderiv_out_dir_nl (hν : 0 < ν)
    (hK : ∀ Γ : Matrix dh dh ℝ, Γ * R = R * Γ → ∀ r r', sees r r' → Γ * K r r' = K r r' * Γ)
    (q : Wt_nl d H dh) (g : (H → Matrix dh dh ℝ) × diagCommutant R) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' : Wt_nl d H dh => (normalizedLayer d sees H dh K b R ν).out q' v) q
      (dir_nl R q g) = 0 := by
  have hdiff : DifferentiableAt ℝ
      (fun q' : Wt_nl d H dh => (normalizedLayer d sees H dh K b R ν).out q' v) q :=
    ((analytic_out_nl hν).comp (analyticOnNhd_id.prod analyticOnNhd_const)
      (Set.mapsTo_univ _ _) q (Set.mem_univ q)).differentiableAt
  refine fderiv_eq_zero_of_even_nl hdiff _ fun τ => ?_
  have h := out_mul_congr_nl (sees := sees) (K := K) (b := b) (R := R) (ν := ν)
    (q := q + τ • dir_nl R q g) (q' := q + (-τ) • dir_nl R q g) (v := v) (v' := v)
    (N := 1) (N' := 1)
    (fun i r r' hrr => score_dir_nl ν i q g (hK _ g.2.2 r r' hrr) _ _ τ)
    (fun i r => by rw [val_dir_nl])
  rwa [Matrix.mul_one, Matrix.mul_one] at h

omit [DecidableEq T] in
/-- **The change of basis to first order:** on the line `(q + τ ρ Y, v + τ v Y)` the scores are even
in `τ`, and the output is an even function times `1 + τ Y`. -/
private theorem changeOfBasis_nl (hν : 0 < ν) (q : Wt_nl d H dh) (Y : Matrix d d ℝ)
    (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' : Wt_nl d H dh => (normalizedLayer d sees H dh K b R ν).out q' v) q
        (basisDir_nl q Y)
      + fderiv ℝ ((normalizedLayer d sees H dh K b R ν).out q) v (v * Y)
      = (normalizedLayer d sees H dh K b R ν).out q v * Y := by
  set Φ : Wt_nl d H dh × Matrix T d ℝ → Matrix T d ℝ :=
    fun p => (normalizedLayer d sees H dh K b R ν).out p.1 p.2 with hΦ
  have hd : DifferentiableAt ℝ Φ (q, v) :=
    (analytic_out_nl hν (q, v) (Set.mem_univ _)).differentiableAt
  -- the two derivatives are the parts of the derivative of the layer in both arguments
  have e1 : fderiv ℝ (fun q' : Wt_nl d H dh => (normalizedLayer d sees H dh K b R ν).out q' v) q
      (basisDir_nl q Y) = fderiv ℝ Φ (q, v) (basisDir_nl q Y, 0) := by
    have h := hd.hasFDerivAt.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q v)
    exact DFunLike.congr_fun h.fderiv (basisDir_nl q Y)
  have e2 : fderiv ℝ ((normalizedLayer d sees H dh K b R ν).out q) v (v * Y)
      = fderiv ℝ Φ (q, v) (0, v * Y) := by
    have h := hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) q v)
    exact DFunLike.congr_fun h.fderiv (v * Y)
  rw [e1, e2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  -- the layer on the line
  have hline : ∀ τ : ℝ, Φ ((q, v) + τ • (basisDir_nl q Y, v * Y)) * (1 - τ • Y)
      = Φ ((q, v) + (-τ) • (basisDir_nl q Y, v * Y)) * (1 - (-τ) • Y) := by
    intro τ
    refine out_mul_congr_nl (fun i r r' _ => ?_) fun i r => ?_
    · exact score_basis_nl ν (K r r') i q Y (v r) (v r') τ
    · -- the values are an even function times `W_O,i (1 + τ Y)`
      have hr : ∀ τ : ℝ, val_nl i (q + τ • basisDir_nl q Y) ((v + τ • (v * Y)) r) ᵥ* (1 - τ • Y)
          = (v r ᵥ* valMat_nl i q + (τ * τ) • -((v r ᵥ* Y) ᵥ* (Y * valMat_nl i q)))
            ᵥ* (wrMat_nl i q - (τ * τ) • (wrMat_nl i q * Y * Y)) := by
        intro τ
        have h1 : val_nl i (q + τ • basisDir_nl q Y) ((v + τ • (v * Y)) r)
            = ((v r + τ • (v r ᵥ* Y)) ᵥ* (valMat_nl i q + τ • -(Y * valMat_nl i q)))
              ᵥ* (wrMat_nl i q + τ • (wrMat_nl i q * Y)) := (Matrix.vecMul_vecMul _ _ _).symm
        rw [h1, vecMul_line_nl, Matrix.vecMul_vecMul]
        congr 1
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_smul]
        abel
      have h1 := hr (-τ)
      rw [neg_mul_neg] at h1
      exact (hr τ).trans h1.symm
  -- the multiplication by `Y` on the right
  let Q : Matrix T d ℝ →L[ℝ] Matrix T d ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M * Y
        map_add' := fun M N => Matrix.add_mul M N Y
        map_smul' := fun c M => Matrix.smul_mul c M Y }
  refine fderiv_eq_of_even_mul_nl hd (basisDir_nl q Y, v * Y) Q fun τ => ?_
  have h := hline τ
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_smul] at h
  exact h

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **Where the `W_V,i` have left inverses and no gain is zero** the symmetries are independent, and
this holds for generic weights. -/
private theorem generic_reads_nl (h1 : Fintype.card dh ≤ Fintype.card d) :
    Generically fun q : Wt_nl d H dh =>
      (∀ i, ∃ M : Matrix dh d ℝ, M * valMat_nl i q = 1) ∧ ∀ x, q.1.2 x ≠ 0 := by
  obtain ⟨E, hE⟩ := exists_orthonormal_nl h1
  refine (Generically.all fun i => ?_).and (Generically.all fun x => ?_)
  · exact generic_left_inv_nl (A := fun q : Wt_nl d H dh => valMat_nl i q) (contDiff_valMat_nl i)
      (x₀ := ((Matrix.of fun a p => Sum.elim (E a) (Sum.elim (E a) (E a)) p.2, 0), 0)) hE
  · exact generically_ne_zero (G := fun q : Wt_nl d H dh => q.1.2 x)
      (contDiff_pi.1 contDiff_fst.snd x) (x₀ := ((0, fun _ => 1), 0)) one_ne_zero

set_option linter.unusedSectionVars false in
/-- The symmetries of the layer, as the upper bound uses them. -/
theorem hasSymmetries_normalized {t : T} {skips : Bool}
    (hκ : (GainKind.normalized sees H dh K b R ν).Scope d t skips) :
    (normalizedLayer d sees H dh K b R ν).HasSymmetries
      (GainKind.normalized sees H dh K b R ν).sym := by
  obtain ⟨⟨h1, -⟩, ⟨-, -, s₁, s₂, hK⟩, hν⟩ := hκ
  refine ⟨analytic_out_nl hν, ?_, fun q =>
    ⟨basisDir_nl q, fun Y v => changeOfBasis_nl hν q Y v⟩⟩
  refine (generic_reads_nl (d := d) (H := H) h1).mono fun q hq =>
    ⟨LinearMap.range (dir_nl R q), ?_, ?_⟩
  · exact ((LinearMap.finrank_range_of_inj (dir_injective_nl R q hq.1 hq.2)).trans
      (finrank_dirs_nl R)).ge
  · rintro η ⟨g, rfl⟩ v
    exact fderiv_out_dir_nl hν (hK.comm 0) q g v

/-! ### Good weights -/

/-- The matrix `[W_V,1 | … | W_V,H]`, the matrix `B` of Lemma 10. -/
private def valueCols_nl (q : Wt_nl d H dh) : Matrix d (H × dh) ℝ :=
  Matrix.of fun a p => valMat_nl p.1 q a p.2

/-- **The conditions on the weights:** every `W_Q,i`, `W_K,i`, `W_V,i` has independent columns,
every `W_O,i` independent rows, `[W_V,1 | … | W_V,H]` independent rows and the write independent
columns, and `∑_i W_V,i W_O,i` is invertible; no gain is zero, and the squares of `γ_{Q,x} γ_{K,x}`
are pairwise different. -/
private structure Regular_nl (q : Wt_nl d H dh) : Prop where
  inv_Q : ∀ i, ∃ M : Matrix dh d ℝ, M * (scWts_nl i q).1.1 = 1
  inv_K : ∀ i, ∃ M : Matrix dh d ℝ, M * (scWts_nl i q).1.2 = 1
  inv_V : ∀ i, ∃ M : Matrix dh d ℝ, M * valMat_nl i q = 1
  inv_O : ∀ i, ∃ M : Matrix d dh ℝ, wrMat_nl i q * M = 1
  inv_B : ∃ M : Matrix (H × dh) d ℝ, valueCols_nl q * M = 1
  inv_W : ∃ M : Matrix d (H × dh) ℝ, M * q.2 = 1
  inv_S : ∃ M : Matrix d d ℝ, M * (∑ i, valMat_nl i q * wrMat_nl i q) = 1
  gain_ne : ∀ x, q.1.2 x ≠ 0
  sq_ne : ∀ x y, x ≠ y → (q.1.2 (Sum.inl x) * q.1.2 (Sum.inr x)) ^ 2
    ≠ (q.1.2 (Sum.inl y) * q.1.2 (Sum.inr y)) ^ 2

omit [Fintype T] [DecidableEq T] in
/-- **Generic weights satisfy the conditions,** in the scope `d_h ≤ d ≤ H d_h`. -/
private theorem generic_regular_nl (h1 : Fintype.card dh ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    Generically fun q : Wt_nl d H dh => Regular_nl q := by
  obtain ⟨E, hE⟩ := exists_orthonormal_nl h1
  obtain ⟨F, hF⟩ := exists_orthonormal_nl (m := H × dh) (n := d) (by rwa [Fintype.card_prod])
  -- weights at which all reads of all heads are `E`
  let q₀ : Wt_nl d H dh := ((Matrix.of fun a p => Sum.elim (E a) (Sum.elim (E a) (E a)) p.2, 0),
    Matrix.of fun p => Eᵀ p.2)
  have hW : ∀ a p, ContDiff ℝ ⊤ fun q : Wt_nl d H dh => q.1.1 a p := fun a p =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_fst.fst a) p
  have hγ : ∀ x, ContDiff ℝ ⊤ fun q : Wt_nl d H dh => q.1.2 x := fun x =>
    contDiff_pi.1 contDiff_fst.snd x
  have hQ : Generically fun q : Wt_nl d H dh =>
      ∀ i, ∃ M : Matrix dh d ℝ, M * (scWts_nl i q).1.1 = 1 :=
    Generically.all fun i => generic_left_inv_nl
      (A := fun q : Wt_nl d H dh => (scWts_nl i q).1.1) (fun a k => hW a _) (x₀ := q₀) hE
  have hK : Generically fun q : Wt_nl d H dh =>
      ∀ i, ∃ M : Matrix dh d ℝ, M * (scWts_nl i q).1.2 = 1 :=
    Generically.all fun i => generic_left_inv_nl
      (A := fun q : Wt_nl d H dh => (scWts_nl i q).1.2) (fun a k => hW a _) (x₀ := q₀) hE
  have hO : Generically fun q : Wt_nl d H dh => ∀ i, ∃ M : Matrix d dh ℝ, wrMat_nl i q * M = 1 :=
    Generically.all fun i => generic_right_inv_nl
      (A := fun q : Wt_nl d H dh => wrMat_nl i q) (contDiff_wrMat_nl i) (x₀ := q₀) hE
  have hB : Generically fun q : Wt_nl d H dh =>
      ∃ M : Matrix (H × dh) d ℝ, valueCols_nl q * M = 1 :=
    generic_right_inv_nl (A := fun q : Wt_nl d H dh => valueCols_nl q)
      (fun a p => contDiff_valMat_nl p.1 a p.2)
      (x₀ := ((Matrix.of fun a p => Sum.elim (fun _ => 0)
        (Sum.elim (fun _ => 0) fun k => Fᵀ a (p.1, k)) p.2, 0), 0)) hF
  have hU : Generically fun q : Wt_nl d H dh => ∃ M : Matrix d (H × dh) ℝ, M * q.2 = 1 :=
    generic_left_inv_nl (A := fun q : Wt_nl d H dh => q.2)
      (fun p a => contDiff_pi.1 (contDiff_pi.1 contDiff_snd p) a) (x₀ := (0, F)) hF
  -- the sum of the products is `[W_V,1 | … | W_V,H] W_write`
  have hM : Generically fun q : Wt_nl d H dh =>
      ∃ M : Matrix d d ℝ, M * (∑ i, valMat_nl i q * wrMat_nl i q) = 1 := by
    refine generic_left_inv_nl (A := fun q : Wt_nl d H dh => ∑ i, valMat_nl i q * wrMat_nl i q)
      (fun a z => ?_) (x₀ := ((Matrix.of fun a p => Sum.elim (fun _ => 0)
        (Sum.elim (fun _ => 0) fun k => Fᵀ a (p.1, k)) p.2, 0), F)) (M := 1) ?_
    · simp only [Matrix.sum_apply, Matrix.mul_apply]
      exact ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
        (contDiff_valMat_nl i a k).mul (contDiff_wrMat_nl i k z)
    · rw [Matrix.one_mul, ← hF]
      ext a z
      rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      rfl
  -- the squares: the gains `γ_Q = e_x`, `γ_K = 1` separate `x` from `y`
  have hS : Generically fun q : Wt_nl d H dh => ∀ x y, x ≠ y →
      (q.1.2 (Sum.inl x) * q.1.2 (Sum.inr x)) ^ 2
        ≠ (q.1.2 (Sum.inl y) * q.1.2 (Sum.inr y)) ^ 2 := by
    refine Generically.all fun x => Generically.all fun y => generically_imp fun hxy => ?_
    refine (generically_ne_zero (G := fun q : Wt_nl d H dh =>
      (q.1.2 (Sum.inl x) * q.1.2 (Sum.inr x)) ^ 2 - (q.1.2 (Sum.inl y) * q.1.2 (Sum.inr y)) ^ 2)
      ((((hγ _).mul (hγ _)).pow 2).sub (((hγ _).mul (hγ _)).pow 2))
      (x₀ := ((0, Sum.elim (Pi.single x 1) 1), 0)) ?_).mono fun q hq => sub_ne_zero.1 hq
    simp [Pi.single_eq_of_ne hxy.symm]
  have hV := generic_reads_nl (d := d) (H := H) h1
  exact (hQ.and (hK.and (hV.and (hO.and (hB.and (hU.and (hM.and hS))))))).mono fun q hq =>
    ⟨hq.1, hq.2.1, hq.2.2.1.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1,
      hq.2.2.1.2, hq.2.2.2.2.2.2.2⟩

omit [DecidableEq dh] in
/-- RMSNorm of a row with one number that is not zero. -/
private theorem rmsRow_ite_nl [Nonempty dh] [DecidableEq dh] (hν : 0 < ν) (j : dh) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ (p : Prop) [Decidable p],
      rmsRow ν (Pi.single j (if p then 1 else 0)) = Pi.single j (if p then ρ else 0) := by
  refine ⟨(Real.sqrt (((Pi.single j 1 : dh → ℝ) ⬝ᵥ Pi.single j 1) / (Fintype.card dh : ℝ)
    + ν))⁻¹, ?_, fun p _ => ?_⟩
  · refine inv_ne_zero (Real.sqrt_pos.2 ?_).ne'
    rw [single_dotProduct, Pi.single_eq_same, one_mul]
    positivity
  · unfold rmsRow
    by_cases hp : p
    · simp only [hp, ite_true]
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    · simp [hp]

omit [DecidableEq T] in
/-- **No combination of the scores with integer coefficients vanishes for all inputs,** for generic
weights: for one combination `κ` that is not zero and has zero row sums. Some `κ_i(r, s) ≠ 0` with
`r ≠ s`. With `W_Q,i = e_p ⊗ e_j`, `W_K,i = e_p' ⊗ e_k` where `K(r, s)_jk ≠ 0`, `p ≠ p'`, zero for
the other heads, the gains `1`, and the rows `e_p` at `r` and `e_p'` at `s`, only this term is
left. -/
private theorem generic_indep_nl [Nonempty dh] (hν : 0 < ν) (hd : 2 ≤ Fintype.card d)
    (hK : ∀ r s, r ≠ s → K r s ≠ 0) (κ : H → T → T → ℤ) (hsum : ∀ i r, ∑ r', κ i r r' = 0)
    (hne : κ ≠ 0) :
    Generically fun q : Wt_nl d H dh => ∃ v : Matrix T d ℝ,
      ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * score_nl ν (K r r') i q (v r) (v r') ≠ 0 := by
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
  let q₀ : Wt_nl d H dh := ((Matrix.of fun a x => if x.1 = i₀ then
    Sum.elim (Matrix.single p j (1 : ℝ) a) (Sum.elim (Matrix.single p' k (1 : ℝ) a) 0) x.2 else 0,
    fun _ => 1), 0)
  let v₀ : Matrix T d ℝ := Matrix.of fun r z =>
    if (r = r₀ ∧ z = p) ∨ (r = s₀ ∧ z = p') then 1 else 0
  have hv1 : ∀ r, v₀ r p = if r = r₀ then 1 else 0 := by
    intro r
    simp only [v₀, Matrix.of_apply, hpp, and_true, and_false, or_false]
  have hv2 : ∀ r, v₀ r p' = if r = s₀ then 1 else 0 := by
    intro r
    simp only [v₀, Matrix.of_apply, hpp.symm, and_true, and_false, false_or]
  -- the lengths that RMSNorm divides by
  obtain ⟨ρ, hρ, hrms⟩ := rmsRow_ite_nl (dh := dh) hν j
  obtain ⟨ρ', hρ', hrms'⟩ := rmsRow_ite_nl (dh := dh) hν k
  -- the weights of the heads
  have hw1 : (scWts_nl i₀ q₀).1 = (Matrix.single p j 1, Matrix.single p' k 1) := by
    refine Prod.ext (Matrix.ext fun a x => ?_) (Matrix.ext fun a x => ?_)
    · exact ite_eq_left (c := i₀ = i₀) rfl
    · exact ite_eq_left (c := i₀ = i₀) rfl
  have hw2 : ∀ i, i ≠ i₀ → (scWts_nl i q₀).1.1 = 0 := by
    intro i hi
    ext a x
    exact ite_eq_right (c := i = i₀) hi
  have hrow : ∀ (x : d → ℝ) (a : d) (l : dh), x ᵥ* Matrix.single a l (1 : ℝ)
      = Pi.single l (x a) := by
    intro x a l
    ext y
    simp only [Matrix.vecMul, dotProduct, Matrix.single_apply, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hy : y = l
      · simp [hy]
      · simp [hy, Ne.symm hy]
    · intro z _ hz
      simp [Ne.symm hz]
    · exact fun h => absurd (Finset.mem_univ _) h
  -- the scores at these weights
  have hsc : ∀ i r r', score_nl ν (K r r') i q₀ (v₀ r) (v₀ r')
      = if i = i₀ then (Real.sqrt (Fintype.card dh))⁻¹ * ((if r = r₀ then ρ else 0)
        * (K r r' j k * if r' = s₀ then ρ' else 0)) else 0 := by
    intro i r r'
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl, score_nl]
      congr 1
      have hγ1 : (scWts_nl i q₀).2.1 = 1 := rfl
      have hγ2 : (scWts_nl i q₀).2.2 = 1 := rfl
      rw [qkScore, hw1, hγ1, hγ2, mul_one, mul_one, hrow, hrow, hv1, hv2, hrms, hrms',
        dotProduct_single, single_vecMul]
      simp [mul_assoc]
    · have h0 : rmsRow ν (0 : dh → ℝ) = 0 := smul_zero _
      rw [ite_eq_right hi, score_nl, qkScore, hw2 i hi, Matrix.vecMul_zero, h0, zero_mul,
        Matrix.zero_vecMul, zero_dotProduct, mul_zero]
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  refine (generically_ne_zero (G := fun q : Wt_nl d H dh => ∑ i, ∑ r, ∑ r',
    (κ i r r' : ℝ) * score_nl ν (K r r') i q (v₀ r) (v₀ r')) ?_ (x₀ := q₀) ?_).mono
    fun q hq => ⟨v₀, hq⟩
  · exact ContDiff.sum fun i _ => ContDiff.sum fun r _ => ContDiff.sum fun r' _ =>
      contDiff_const.mul (contDiff_score_nl hν (K r r') contDiff_id contDiff_const
        contDiff_const i)
  · -- only the term `(i₀, r₀, s₀)` is left
    simp only [hsc]
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single r₀, Finset.sum_eq_single s₀]
    · simp only [ite_true]
      exact mul_ne_zero (Int.cast_ne_zero.2 hκ)
        (mul_ne_zero hc (mul_ne_zero hρ (mul_ne_zero hjk hρ')))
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

omit [Fintype T] [DecidableEq T] in
/-- **Only the symmetries of the layer keep the values and the scores:** Lemma 8 for the queries,
the keys and the gains, and the ranks of `W_V,i` and `W_O,i` for the values. -/
private theorem finrank_flat_nl [Nonempty dh] [Nonempty H] (hν : 0 < ν) (hR : IsUnit R.det)
    {q : Wt_nl d H dh} (hq : Regular_nl q) (V : Submodule ℝ (Wt_nl d H dh))
    (hV : ∀ η ∈ V, (∀ i x, fderiv ℝ (fun q' => val_nl i q' x) q η = 0)
      ∧ ∀ i x y, fderiv ℝ (fun q' => score_nl ν R i q' x y) q η = 0
        ∧ fderiv ℝ (fun q' => score_nl ν (R * R) i q' x y) q η = 0) :
    Module.finrank ℝ V
      ≤ Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (diagCommutant R) := by
  classical
  have hc : (Real.sqrt (Fintype.card dh))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  -- a matrix with a left inverse has full rank
  have hrank : ∀ A : Matrix d dh ℝ, (∃ M : Matrix dh d ℝ, M * A = 1) →
      A.rank = Fintype.card dh := by
    rintro A ⟨M, hM⟩
    refine le_antisymm (Matrix.rank_le_card_width A) ?_
    have h := Matrix.rank_mul_le_right M A
    rwa [hM, Matrix.rank_one] at h
  -- the space lies in the range of the linear map of the symmetries
  have hle : V ≤ LinearMap.range (dir_nl R q) := by
    intro η hη
    obtain ⟨h1, h2⟩ := hV η hη
    -- the values of every head
    have hval : ∀ i, ∃ G : Matrix dh dh ℝ, valMat_nl i η = valMat_nl i q * G
        ∧ wrMat_nl i η = -(G * wrMat_nl i q) := by
      intro i
      obtain ⟨V', hV'⟩ := hq.inv_V i
      obtain ⟨O', hO'⟩ := hq.inv_O i
      refine factor_nl hV' hO' (Matrix.ext fun a z => ?_)
      have h := h1 i (Pi.single a 1)
      rw [fderiv_val_nl, Matrix.single_one_vecMul] at h
      exact congrFun h z
    -- the scores of every head
    have hsc : ∀ i, (scWts_nl i η).1.1 = 0 ∧ (scWts_nl i η).1.2 = 0 ∧ ∃ α : dh → ℝ,
        diagonal α * R = R * diagonal α ∧ ∀ x,
          (scWts_nl i η).2.2 x = α x * (scWts_nl i q).2.2 x
            ∧ (scWts_nl i η).2.1 x = -(α x * (scWts_nl i q).2.1 x) := by
      intro i
      refine scores_kernel hν hR (scWts_nl i q) (scWts_nl i η) (fun x y => ?_) (fun x y => ?_)
        (hrank _ (hq.inv_Q i)) (hrank _ (hq.inv_K i)) (fun x => hq.gain_ne _)
        (fun x => hq.gain_ne _) fun x y hxy => hq.sq_ne x y hxy
      · have h := (h2 i x y).1
        rw [fderiv_score_nl hν] at h
        exact (mul_eq_zero.1 h).resolve_left hc
      · have h := (h2 i x y).2
        rw [fderiv_score_nl hν] at h
        exact (mul_eq_zero.1 h).resolve_left hc
    choose G hG1 hG2 using hval
    -- the row `α` of one head is the row of all heads, since the heads share the gains
    obtain ⟨-, -, α, hα, hγ⟩ := hsc (Classical.arbitrary H)
    refine ⟨(G, ⟨α, hα⟩), Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · ext a ⟨i, k | k | k⟩
      · exact (congrFun (congrFun (hsc i).1 a) k).symm
      · exact (congrFun (congrFun (hsc i).2.1 a) k).symm
      · exact (congrFun (congrFun (hG1 i) a) k).symm
    · funext x
      rcases x with x | x
      · exact (neg_mul _ _).trans (hγ x).2.symm
      · exact (hγ x).1.symm
    · ext ⟨i, k⟩ z
      exact (congrFun (congrFun (hG2 i) k) z).symm
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le _).trans (finrank_dirs_nl R).le)

omit [Fintype T] [DecidableEq T] in
/-- Every head has values that are not zero. -/
private theorem val_ne_zero_nl [Nonempty dh] {q : Wt_nl d H dh} (hq : Regular_nl q) (i : H) :
    ∃ x, val_nl i q x ≠ 0 := by
  obtain ⟨M, hM⟩ := hq.inv_V i
  obtain ⟨N, hN⟩ := hq.inv_O i
  obtain ⟨k⟩ := ‹Nonempty dh›
  refine ⟨Pi.single k 1 ᵥ* M, fun h => ?_⟩
  -- `e_k M W_V W_O N = e_k`
  have h1 := congrArg (· ᵥ* N) h
  simp only [val_nl, Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hN, Matrix.mul_one, hM, Matrix.vecMul_one] at h1
  have h2 := congrFun h1 k
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

omit [Fintype T] [DecidableEq T] in
/-- A row whose values vanish in all heads satisfies `p B = 0`. -/
private theorem val_sees_nl {q : Wt_nl d H dh} (hq : Regular_nl q) {p : d → ℝ}
    (h : ∀ i, val_nl i q p = 0) : p ᵥ* valueCols_nl q = 0 := by
  funext x
  obtain ⟨N, hN⟩ := hq.inv_O x.1
  have h1 := congrArg (· ᵥ* N) (h x.1)
  simp only [val_nl, Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h1
  rw [Matrix.mul_assoc, hN, Matrix.mul_one] at h1
  exact congrFun h1 x.2

omit [Fintype T] [DecidableEq T] in
/-- The values of all heads span `ℝ^d`. -/
private theorem span_val_nl {q : Wt_nl d H dh} (hq : Regular_nl q) :
    Submodule.span ℝ {r : d → ℝ | ∃ i x, r = val_nl i q x} = ⊤ := by
  refine eq_top_iff.2 fun r _ => ?_
  obtain ⟨M, hM⟩ := hq.inv_W
  choose N hN using hq.inv_V
  -- `r = r M W`, a sum over the heads of combinations of the rows of `W_O,i`
  have h1 : r = ∑ i, val_nl i q ((fun k => (r ᵥ* M) (i, k)) ᵥ* N i) := by
    have h2 : ∀ i, val_nl i q ((fun k => (r ᵥ* M) (i, k)) ᵥ* N i)
        = (fun k => (r ᵥ* M) (i, k)) ᵥ* wrMat_nl i q := by
      intro i
      rw [val_nl, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hN i, Matrix.one_mul]
    simp only [h2]
    calc r = (r ᵥ* M) ᵥ* q.2 := by rw [Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]
      _ = _ := by
        funext z
        rw [Finset.sum_apply]
        exact Fintype.sum_prod_type _
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, _, rfl⟩

omit [Fintype T] [DecidableEq T] in
/-- **The step "All `ξ_k` vanish":** the parts of degree one and three in the row `x`, compared by
`x` and `2 x`. -/
private theorem radial_nl [Nonempty dh] [Nonempty H] {q : Wt_nl d H dh} (hq : Regular_nl q)
    (η : Wt_nl d H dh) (ξ : ℝ) (h : ∀ i x, fderiv ℝ (fun q' => val_nl i q' x) q η
      + ξ • fderiv ℝ (val_nl i q) x ((1 - (x ⬝ᵥ x) / (Fintype.card d : ℝ)) • x) = 0) : ξ = 0 := by
  obtain ⟨i⟩ := ‹Nonempty H›
  obtain ⟨x, hx⟩ := val_ne_zero_nl hq i
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (Matrix.zero_vecMul _)
  have hd : Nonempty d := by
    by_contra hd
    rw [not_nonempty_iff] at hd
    exact hx0 (Subsingleton.elim _ _)
  have h1 := h i x
  have h2 := h i ((2 : ℝ) • x)
  rw [fderiv_val_nl, fderiv_val_row_nl] at h1 h2
  have hs : ∀ (c : ℝ) y, val_nl i q (c • y) = c • val_nl i q y :=
    fun c y => Matrix.smul_vecMul _ _ _
  rw [hs] at h1
  rw [hs, hs, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul] at h2
  set A := x ᵥ* (valMat_nl i η * wrMat_nl i q + valMat_nl i q * wrMat_nl i η)
  set B := val_nl i q x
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

omit [DecidableEq T] [DecidableEq d] in
/-- **The head form of the layer.** The scale `λ` multiplies the gains `γ_Q`. -/
private theorem exists_headForm_nl (hν : 0 < ν) :
    ∃ F : HeadForm (normalizedLayer d sees H dh K b R ν) sees H,
      (∀ i, F.val i = val_nl i) ∧ ∀ i r r', F.sc i r r' = score_nl ν (K r r') i := by
  let scale : ℝ → Wt_nl d H dh →ₗ[ℝ] Wt_nl d H dh := fun lam =>
    { toFun := fun q => ((q.1.1, Sum.elim (fun _ => lam) (fun _ => 1) * q.1.2), q.2)
      map_add' := fun q q' => Prod.ext (Prod.ext rfl (mul_add _ _ _)) rfl
      map_smul' := fun c q => Prod.ext (Prod.ext rfl (mul_smul_comm _ _ _)) rfl }
  refine ⟨{
    val := val_nl
    sc := fun i r r' => score_nl ν (K r r') i
    bias := b
    scale := scale
    out_eq := fun q v t => out_nl q v t
    scale_injective := ?_
    val_scale := fun lam i q x => rfl
    sc_scale := ?_
    analytic_val := fun i => (contDiff_val_nl contDiff_fst contDiff_snd i).analyticOnNhd
    analytic_sc := fun i r r' => (contDiff_score_nl hν (K r r') contDiff_fst contDiff_snd.fst
      contDiff_snd.snd i).analyticOnNhd
    val_neg := fun i q x => Matrix.neg_vecMul _ _
    sc_neg_left := ?_
    sc_neg_right := ?_ }, fun i => rfl, fun i r r' => rfl⟩
  · intro lam hlam q q' h
    have e1 := congrArg (fun x : Wt_nl d H dh => x.1.1) h
    have e2 := congrArg (fun x : Wt_nl d H dh => x.1.2) h
    have e3 := congrArg (fun x : Wt_nl d H dh => x.2) h
    refine Prod.ext (Prod.ext e1 (funext fun x => ?_)) e3
    rcases x with x | x
    · exact mul_left_cancel₀ hlam.ne' (congrFun e2 (Sum.inl x))
    · exact mul_left_cancel₀ one_ne_zero (congrFun e2 (Sum.inr x))
  · intro lam i r r' q x y
    -- the gains `γ_Q` get the factor `λ`, and the gains `γ_K` the factor `1`
    have h1 : (scWts_nl i (scale lam q)).2.1 = lam • (scWts_nl i q).2.1 := rfl
    have h2 : (scWts_nl i (scale lam q)).2.2 = (scWts_nl i q).2.2 := one_mul _
    have h3 : (scWts_nl i (scale lam q)).1 = (scWts_nl i q).1 := rfl
    show score_nl ν (K r r') i (scale lam q) x y = lam * score_nl ν (K r r') i q x y
    unfold score_nl qkScore
    rw [h1, h2, h3, mul_smul_comm, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul,
      mul_left_comm]
  · intro i r r' q x y
    exact (congrArg _ (qkScore_neg_left_nl ν (K r r') _ x y)).trans (mul_neg _ _)
  · intro i r r' q x y
    exact (congrArg _ (qkScore_neg_right_nl ν (K r r') _ x y)).trans (mul_neg _ _)

/-- The matrix `W_V,i W_O,i` of the values of the head `i`. -/
def normalizedValue (i : H) (q : (normalizedLayer d sees H dh K b R ν).Wt) : Matrix d d ℝ :=
  Matrix.of (fun a k => q.1.1 a (i, Sum.inr (Sum.inr k))) * Matrix.of fun k a => q.2 (i, k) a

omit [DecidableEq T] in
/-- **The layer is a layer of heads with good weights:** with the values `val_i(x) = x W_V,i W_O,i`
and at some weights `q`, the conditions `HeadForm.Good` hold for the tokens `t`, `s₁`, `s₂`, and
`∑_i W_V,i W_O,i` is invertible. -/
theorem exists_good_normalized {t s₁ s₂ : T} (hd : 2 ≤ Fintype.card d) (hν : 0 < ν)
    (h1 : Fintype.card dh ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card dh)
    (hK : KernelAt (dh := fun _ : Fin 1 => dh) sees (fun _ => K) (fun _ => R) t s₁ s₂) :
    ∃ (F : HeadForm (normalizedLayer d sees H dh K b R ν) sees H)
      (q : (normalizedLayer d sees H dh K b R ν).Wt),
      (∀ i q' x, F.val i q' x = x ᵥ* normalizedValue i q')
        ∧ Nonempty (F.Good q t s₁ s₂ (GainKind.normalized sees H dh K b R ν).sym)
        ∧ IsUnit (∑ i, normalizedValue i q) := by
  obtain ⟨F, hval, hsc⟩ := exists_headForm_nl (d := d) (sees := sees) (K := K) (b := b) (R := R) hν
  -- there are heads, and coordinates in them
  have hHdh : 0 < Fintype.card H * Fintype.card dh := by omega
  have : Nonempty H := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_right hHdh)
  have : Nonempty dh := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left hHdh)
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- weights with the conditions of `Regular_nl` at which no combination of the scores vanishes
  obtain ⟨q, hq⟩ := exists_forall_of_countable_nl (E := Wt_nl d H dh)
    (ι := Option (H → T → T → ℤ))
    (P := fun o q => o.elim (Regular_nl q) fun κ => (∀ i r, ∑ r', κ i r r' = 0) → κ ≠ 0 →
      ∃ v : Matrix T d ℝ,
        ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * score_nl ν (K r r') i q (v r) (v r') ≠ 0) (by
    rintro (_ | κ)
    · exact generic_regular_nl h1 h2
    · by_cases hκ : (∀ i r, ∑ r', κ i r r' = 0) ∧ κ ≠ 0
      · exact (generic_indep_nl hν hd (hK.ne_zero 0 ‹_›) κ hκ.1 hκ.2).mono fun q hq _ _ => hq
      · exact Generically.of_forall fun q h3 h4 => absurd ⟨h3, h4⟩ hκ)
  have hreg : Regular_nl q := hq none
  refine ⟨F, q, fun i q' x => by rw [hval]; rfl, ⟨?_⟩, ?_⟩
  · -- these weights are good
    exact
      { rB := H × dh
        B := valueCols_nl q
        B_ne_zero := fun h3 => by
          -- `B` has a right inverse
          obtain ⟨M, hM⟩ := hreg.inv_B
          rw [h3, Matrix.zero_mul] at hM
          exact zero_ne_one hM
        val_ne_zero := fun i => by
          rw [hval]
          exact val_ne_zero_nl hreg i
        finrank_flat_le := fun V hV => by
          refine finrank_flat_nl hν (hK.isUnit 0) hreg V fun η hη => ?_
          have h3 := hV η hη
          simp only [hval, hsc, hK.eq₁ 0, hK.eq₂ 0] at h3
          exact h3
        val_sees := fun a p h => by
          refine val_sees_nl hreg fun i => ?_
          have h3 := h i
          rw [hval] at h3
          exact (fderiv_val_row_nl i q a p).symm.trans h3
        span_val := by
          simp only [hval]
          exact span_val_nl hreg
        radial := fun η ξ h => by
          simp only [hval] at h
          exact radial_nl hreg η ξ h
        indep := fun κ _ hsum hne => by
          simp only [hsc]
          exact hq (some κ) hsum hne }
  · obtain ⟨M, hM⟩ := hreg.inv_S
    exact IsUnit.of_mul_eq_one M (mul_eq_one_comm.1 hM)

/-- **The layer has a free form at some weights:** its attention weights can be treated as
independent numbers, and then only its symmetries do not move its output. -/
theorem exists_freeForm_normalized {t : T} {skips : Bool} (hd : 2 ≤ Fintype.card d)
    (hκ : (GainKind.normalized sees H dh K b R ν).Scope d t skips) (e₀ : d → ℝ) :
    ∃ q, Nonempty (FreeForm (normalizedLayer d sees H dh K b R ν) q t e₀
      (GainKind.normalized sees H dh K b R ν).sym) := by
  obtain ⟨⟨h1, h2⟩, ⟨htt, -, s₁, s₂, hK⟩, hν⟩ := hκ
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨F, q, -, ⟨hq⟩, -⟩ := exists_good_normalized (b := b) hd hν h1 h2 hK
  exact ⟨q, hq.exists_freeForm htt hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂ e₀⟩

end Normalized

end Diffusion
