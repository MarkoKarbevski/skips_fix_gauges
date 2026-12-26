import HyperLatent.Layers.FreeForm
import HyperLatent.Layers.FreeSoftmax
import SkipsLean.Network.AttentionAnalytic

/-!
# Layers of heads

Paper, Appendix A ("Layers") and B.3 (the step "Heads"). "We describe a head `i` of an attention or
MLA layer by two maps. The row `val_i(b)` is what the head writes for a token whose row in `v` is
`b`, and the number `sc_i(a, b, δ)` is the score that a token with the row `a` gives to a token with
the row `b` that stands `δ` places before it." "Both maps are odd in `a` and in `b`." "Token `t`
receives `∑_i ∑_s π^i_ts val_i(v_s)`, where the attention weights `π^i_ts` are the softmax of its
scores over the tokens `s` that the mask allows."

* `HeadForm s sees H`: a layer `s` in this form, for all its weights. The scale `λ` multiplies the
  scores and leaves the values.
* `HeadForm.Good F q t s₁ s₂ sym`: the conditions on the weights `q` under which the layer has a
  free form for the token `t`, which attends to itself and to the tokens `s₁`, `s₂`.
* `HeadForm.Good.exists_freeForm`: the free form, that is, the step "Heads" of the proof of
  Theorem 2, and Lemmas 10 and 11 for layers of heads.

The proof. The numbers of a token `r` are its attention weights in all heads, without the weight of
one token `ref r`, which the sum `1` gives (`row_hf`). The derivative of the output along a
direction `(η, p)` of the weights and the input at the scale `λ` is `W₀ (η, p) + λ W₁ (η, p)` at the
numbers of the layer (`curve_hf`): `W₀` comes from the values, and `W₁`, from the scores, is a
covariance for the attention weights. In the step "Heads" the token `t` gives in one head the weight
`π` to `s₁` and `1 - π` to itself; if row `t` does not depend on `π`, the coefficients of `π` and
`π²` vanish (`core_hf`). Since the maps are odd, no value and no score moves (`values_hf`,
`scores_hf`).
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d]

/-- **A layer of heads:** the values `val i q b` and the scores `sc i r r' q a b` of token `r'` for
token `r`, at the weights `q`, with a fixed bias on the scores. -/
structure HeadForm (s : LayerSpec T d) (sees : T → T → Prop) [DecidableRel sees] (H : Type)
    [Fintype H] where
  val : H → s.Wt → (d → ℝ) → d → ℝ
  sc : H → T → T → s.Wt → (d → ℝ) → (d → ℝ) → ℝ
  bias : H → T → T → ℝ
  scale : ℝ → s.Wt →ₗ[ℝ] s.Wt
  out_eq : ∀ q v t, s.out q v t = ∑ i, ∑ t', Skips.attnWeights sees
    (Matrix.of fun r r' => sc i r r' q (v r) (v r') + bias i r r') t t' • val i q (v t')
  scale_injective : ∀ lam, 0 < lam → Function.Injective (scale lam)
  val_scale : ∀ lam i q b, val i (scale lam q) b = val i q b
  sc_scale : ∀ lam i r r' q a b, sc i r r' (scale lam q) a b = lam * sc i r r' q a b
  analytic_val : ∀ i, AnalyticOnNhd ℝ (fun p : s.Wt × (d → ℝ) => val i p.1 p.2) Set.univ
  analytic_sc : ∀ i r r', AnalyticOnNhd ℝ
    (fun p : s.Wt × (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2.1 p.2.2) Set.univ
  val_neg : ∀ i q b, val i q (-b) = -val i q b
  sc_neg_left : ∀ i r r' q a b, sc i r r' q (-a) b = -sc i r r' q a b
  sc_neg_right : ∀ i r r' q a b, sc i r r' q a (-b) = -sc i r r' q a b

/-- **Good weights of a layer of heads** for the token `t` and the tokens `s₁`, `s₂` to which it
attends. -/
structure HeadForm.Good {s : LayerSpec T d} {sees : T → T → Prop} [DecidableRel sees] {H : Type}
    [Fintype H] (F : HeadForm s sees H) (q : s.Wt) (t s₁ s₂ : T) (sym : ℕ) where
  /-- The columns of the matrix `B` of Lemma 10. -/
  rB : Type
  [fintypeB : Fintype rB]
  /-- The matrix `B` of Lemma 10. -/
  B : Matrix d rB ℝ
  B_ne_zero : B ≠ 0
  /-- Every head has values that are not zero. -/
  val_ne_zero : ∀ i, ∃ b, F.val i q b ≠ 0
  /-- **Equation (10) leaves only the symmetries of the layer:** the directions of the weights that
  move neither the values nor the scores of `s₁` and `s₂` for `t`, for any rows, form a space of
  dimension at most `sym`. -/
  finrank_flat_le : ∀ V : Submodule ℝ s.Wt,
    (∀ η ∈ V, (∀ i b, fderiv ℝ (fun q' => F.val i q' b) q η = 0)
      ∧ ∀ i a b, fderiv ℝ (fun q' => F.sc i t s₁ q' a b) q η = 0
        ∧ fderiv ℝ (fun q' => F.sc i t s₂ q' a b) q η = 0) → Module.finrank ℝ V ≤ sym
  /-- A direction `p` of a row that moves no value satisfies `p B = 0`. -/
  val_sees : ∀ a p : d → ℝ, (∀ i, fderiv ℝ (F.val i q) a p = 0) → p ᵥ* B = 0
  /-- The values of all heads span `ℝ^d`. -/
  span_val : Submodule.span ℝ {r : d → ℝ | ∃ i b, r = F.val i q b} = ⊤
  /-- The step "All `ξ_k` vanish" of the proof of Lemma 12. -/
  radial : ∀ (η : s.Wt) (ξ : ℝ), (∀ i b, fderiv ℝ (fun q' => F.val i q' b) q η
    + ξ • fderiv ℝ (F.val i q) b ((1 - (b ⬝ᵥ b) / (Fintype.card d : ℝ)) • b) = 0) → ξ = 0
  /-- No combination of the scores with integer coefficients as in `freeOn_softmax` vanishes for all
  inputs. -/
  indep : ∀ κ : H → T → T → ℤ, (∀ i r r', ¬ sees r r' → κ i r r' = 0) →
    (∀ i r, ∑ r', κ i r r' = 0) → κ ≠ 0 → ∃ v : Matrix T d ℝ,
      ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * F.sc i r r' q (v r) (v r') ≠ 0

attribute [instance] HeadForm.Good.fintypeB

/-! ### The attention weights of a token, but one weight per head -/

section Weights

variable {H : Type} (sees : T → T → Prop) [DecidableRel sees] (ref : T → T)

/-- Helper: **the numbers of the token `r`:** its attention weights in all heads for the tokens
`s ≠ ref r` that it attends to. -/
private abbrev Num_hf (H : Type) (r : T) : Type := H → {s : T // sees r s ∧ s ≠ ref r} → ℝ

/-- Helper: **the row of attention weights with the numbers `y`:** they add up to `1`, which gives
the weight of the token `ref r`. -/
private def row_hf (r : T) (y : Num_hf sees ref H r) (i : H) (s : T) : ℝ :=
  if h : sees r s ∧ s ≠ ref r then y i ⟨s, h⟩ else if sees r s then 1 - ∑ s', y i s' else 0

/-- Helper: the numbers with the weight `c` for the token `s₁` in the head `i`, and the weight `0`
for all other tokens `s ≠ ref r`. -/
private noncomputable def one_hf (r s₁ : T) (i : H) (c : ℝ) : Num_hf sees ref H r :=
  open Classical in fun j s => if j = i ∧ (s : T) = s₁ then c else 0

/-- Helper: the combination `∑_s w_s X_s`. -/
private def mean_hf {E : Type*} [AddCommGroup E] [Module ℝ E] (w : T → ℝ) (X : T → E) : E :=
  ∑ s, w s • X s

variable {sees ref}

/-- Helper: a sum over the tokens to which `r` attends, with the term of `ref r` in front. -/
private theorem sum_ref_hf (r : T) (f : T → ℝ) (hf : ∀ s, ¬ sees r s → f s = 0) :
    ∑ s, f s = f (ref r) + ∑ s : {s : T // sees r s ∧ s ≠ ref r}, f s := by
  have h1 : ∑ s : {s : T // sees r s ∧ s ≠ ref r}, f s
      = ∑ s ∈ Finset.univ.filter fun s => sees r s ∧ s ≠ ref r, f s :=
    (Finset.sum_subtype _ (fun s => by simp) f).symm
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (ref r))]
  refine congrArg (f (ref r) + ·) (Finset.sum_subset (fun s hs => ?_) fun s hs hs' => ?_).symm
  · exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hs).2.2, Finset.mem_univ s⟩
  · exact hf s fun h => hs' (Finset.mem_filter.2
      ⟨Finset.mem_univ s, h, (Finset.mem_erase.1 hs).1⟩)

omit [DecidableEq T] in
/-- Helper: the denominator of the softmax is positive for a token that attends to some token. -/
private theorem attn_den_pos_hf (Z : Matrix T T ℝ) (r : T) (hr : ∃ s, sees r s) :
    0 < ∑ s, if sees r s then Real.exp (Z r s) else 0 := by
  obtain ⟨s, hs⟩ := hr
  exact Finset.sum_pos' (fun s _ => by split_ifs <;> positivity)
    ⟨s, Finset.mem_univ s, by rw [ite_eq_left hs]; positivity⟩

omit [DecidableEq T] in
/-- Helper: the attention weights of a token that attends to some token add up to `1`. -/
private theorem attn_sum_hf (Z : Matrix T T ℝ) (r : T) (hr : ∃ s, sees r s) :
    ∑ s, Skips.attnWeights sees Z r s = 1 := by
  refine Eq.trans ?_ (div_self (attn_den_pos_hf Z r hr).ne')
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Skips.attnWeights, Matrix.of_apply]
  split_ifs <;> simp

/-- Helper: the attention weights are the row that belongs to their numbers. -/
private theorem row_attn_hf (Z : H → Matrix T T ℝ) (r : T) (i : H) (s : T) :
    row_hf sees ref r (fun i s => Skips.attnWeights sees (Z i) r s) i s
      = Skips.attnWeights sees (Z i) r s := by
  have h0 : ∀ s, ¬ sees r s → Skips.attnWeights sees (Z i) r s = 0 := fun s hs => by
    simp [Skips.attnWeights, hs]
  unfold row_hf
  by_cases h : sees r s ∧ s ≠ ref r
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    by_cases hs : sees r s
    · -- the token `s = ref r`: the weights add up to `1`
      have e : s = ref r := not_not.1 fun hne => h ⟨hs, hne⟩
      rw [ite_eq_left hs, e, ← attn_sum_hf (Z i) r ⟨s, hs⟩,
        sum_ref_hf (ref := ref) r (fun s => Skips.attnWeights sees (Z i) r s) h0,
        add_sub_cancel_right]
    · rw [ite_eq_right hs, h0 s hs]

/-- Helper: **the distribution of the attention in the step "Heads":** in the head `i` the token `t`
gives the weight `c` to `s₁` and `1 - c` to itself, in all other heads the weight `1` to itself. -/
private theorem mean_one_hf {E : Type*} [AddCommGroup E] [Module ℝ E] {t s₁ : T} (ht : sees t t)
    (hrt : ref t = t) (h1 : s₁ ≠ t) (hs1 : sees t s₁) (i j : H) [Decidable (j = i)] (c : ℝ)
    (X : T → E) :
    mean_hf (row_hf sees ref t (one_hf sees ref t s₁ i c) j) X
      = X t + (if j = i then c else 0) • (X s₁ - X t) := by
  classical
  obtain ⟨c', hc'⟩ : ∃ c', c' = if j = i then c else 0 := ⟨_, rfl⟩
  have hone : ∀ s, one_hf sees ref t s₁ i c j s = if (s : T) = s₁ then c' else 0 := fun s => by
    unfold one_hf
    rw [hc']
    by_cases h : j = i <;> simp [h]
  have hmem : sees t s₁ ∧ s₁ ≠ ref t := ⟨hs1, by rw [hrt]; exact h1⟩
  have hsum : ∑ s, one_hf sees ref t s₁ i c j s = c' := by
    rw [Finset.sum_eq_single ⟨s₁, hmem⟩, hone, ite_eq_left rfl]
    · intro s _ hs
      rw [hone, ite_eq_right fun e => hs (Subtype.ext e)]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hrow : ∀ s, row_hf sees ref t (one_hf sees ref t s₁ i c) j s
      = (if s = t then 1 - c' else 0) + if s = s₁ then c' else 0 := by
    intro s
    unfold row_hf
    by_cases hst : s = t
    · subst hst
      rw [dite_eq_right fun h => h.2 hrt.symm, ite_eq_left ht, hsum, ite_eq_left rfl,
        ite_eq_right h1.symm, add_zero]
    · rw [ite_eq_right hst, zero_add]
      by_cases hs : sees t s
      · rw [dite_eq_left ⟨hs, by rw [hrt]; exact hst⟩, hone]
      · rw [dite_eq_right fun h => hs h.1, ite_eq_right hs,
          ite_eq_right fun e : s = s₁ => hs (e ▸ hs1)]
  unfold mean_hf
  rw [← hc']
  simp only [hrow, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  module

/-- Helper: a row of attention weights is analytic in the numbers. -/
private theorem analytic_row_hf (r : T) (i : H) (s : T) [Fintype H] :
    AnalyticOnNhd ℝ (fun y : ∀ r, Num_hf sees ref H r => row_hf sees ref r (y r) i s)
      Set.univ := by
  have h1 : ∀ s' : {s : T // sees r s ∧ s ≠ ref r},
      AnalyticOnNhd ℝ (fun y : ∀ r, Num_hf sees ref H r => y r i s') Set.univ := fun s' =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) s').comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => _ → ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun r => Num_hf sees ref H r) r))).analyticOnNhd _
  unfold row_hf
  by_cases h : sees r s ∧ s ≠ ref r
  · simp only [dite_eq_left h]
    exact h1 _
  · by_cases hs : sees r s
    · simp only [dite_eq_right h, ite_eq_left hs]
      exact analyticOnNhd_const.fun_sub (Finset.analyticOnNhd_fun_sum _ fun s' _ => h1 s')
    · simp only [dite_eq_right h, ite_eq_right hs]
      exact analyticOnNhd_const

omit [DecidableEq T] in
/-- Helper: **the derivative of the attention weights** along a curve of scores: they move by
`π_rs (ṡ_rs - ∑_s' π_rs' ṡ_rs')`. (The proof is the one of `SkipsLean/OneHot/FirstBlock.lean`.) -/
private theorem hasDerivAt_attn_hf {Z : ℝ → Matrix T T ℝ} {Z' : T → ℝ} {τ : ℝ} (r : T)
    (hZ : ∀ s, HasDerivAt (fun σ => Z σ r s) (Z' s) τ) (s : T) :
    HasDerivAt (fun σ => Skips.attnWeights sees (Z σ) r s)
      (Skips.attnWeights sees (Z τ) r s
        * (Z' s - ∑ s', Skips.attnWeights sees (Z τ) r s' * Z' s')) τ := by
  by_cases hrs : sees r s
  swap
  · have h0 : ∀ y : Matrix T T ℝ, Skips.attnWeights sees y r s = 0 := fun y => by
      simp [Skips.attnWeights, hrs]
    simp only [h0, zero_mul]
    exact hasDerivAt_const _ _
  -- numerator and denominator
  have hterm : ∀ s', HasDerivAt (fun σ => if sees r s' then Real.exp (Z σ r s') else 0)
      (if sees r s' then Real.exp (Z τ r s') * Z' s' else 0) τ := by
    intro s'
    by_cases h : sees r s'
    · simp only [h, ite_true]
      exact (hZ s').exp
    · simp only [h, ite_false]
      exact hasDerivAt_const _ _
  have hS := HasDerivAt.fun_sum (u := Finset.univ) fun s' _ => hterm s'
  have hpos := attn_den_pos_hf (sees := sees) (Z τ) r ⟨s, hrs⟩
  have hq := (hZ s).exp.div hS hpos.ne'
  have hfun : (fun σ => Skips.attnWeights sees (Z σ) r s)
      = fun σ => Real.exp (Z σ r s) / ∑ s', if sees r s' then Real.exp (Z σ r s') else 0 := by
    funext σ
    simp [Skips.attnWeights, hrs]
  rw [hfun]
  refine hq.congr_deriv ?_
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ s', if sees r s' then Real.exp (Z τ r s') else 0 := ⟨_, rfl⟩
  have hsum : ∑ s', Skips.attnWeights sees (Z τ) r s' * Z' s'
      = (∑ s', if sees r s' then Real.exp (Z τ r s') * Z' s' else 0) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s' _ => ?_
    by_cases h : sees r s'
    · simp only [Skips.attnWeights, Matrix.of_apply, h, ite_true, ← hD]
      ring
    · simp [Skips.attnWeights, h]
  have hP : Skips.attnWeights sees (Z τ) r s = Real.exp (Z τ r s) / D := by
    simp only [Skips.attnWeights, Matrix.of_apply, hrs, ite_true, ← hD]
  rw [hsum, hP, ← hD]
  have hD0 : D ≠ 0 := by rw [hD]; exact hpos.ne'
  field_simp

omit [DecidableEq T] in
/-- Helper: **the derivative of what a head writes** along curves of scores and values. -/
private theorem hasDerivAt_mean_hf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ → Matrix T T ℝ} {Z' : T → ℝ} {X : ℝ → T → E} {X' : T → E} {τ : ℝ} (r : T)
    (hZ : ∀ s, HasDerivAt (fun σ => Z σ r s) (Z' s) τ)
    (hX : ∀ s, HasDerivAt (fun σ => X σ s) (X' s) τ) :
    HasDerivAt (fun σ => ∑ s, Skips.attnWeights sees (Z σ) r s • X σ s)
      (mean_hf (Skips.attnWeights sees (Z τ) r) X'
        + (mean_hf (Skips.attnWeights sees (Z τ) r) (fun s => Z' s • X τ s)
          - mean_hf (Skips.attnWeights sees (Z τ) r) Z'
            • mean_hf (Skips.attnWeights sees (Z τ) r) (X τ))) τ := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
    (hasDerivAt_attn_hf (sees := sees) r hZ s).fun_smul (hX s)
  refine h.congr_deriv ?_
  unfold mean_hf
  rw [Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun s _ => ?_)
  simp only [smul_eq_mul]
  module

end Weights

/-! ### The directions of a layer of heads

Here the weights are a point `q` of any normed space `E`, and a direction is a pair `(η, p)` of a
direction of the weights and one of the rows. -/

section Directions

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype H]

omit [Fintype H] in
/-- Helper: the derivative of a function along a line. -/
private theorem line_hf {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {x : F} (hf : AnalyticAt ℝ f x) (e : F) :
    HasDerivAt (fun τ : ℝ => f (x + τ • e)) (fderiv ℝ f x e) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => x + τ • e) e 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    rwa [one_smul] at h
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
    (by rw [zero_smul, add_zero])

omit [DecidableEq T] in
/-- Helper: `mean_hf` is additive. -/
private theorem mean_add_hf {F : Type*} [AddCommGroup F] [Module ℝ F] (w : T → ℝ) (X Y : T → F) :
    mean_hf w (fun s => X s + Y s) = mean_hf w X + mean_hf w Y := by
  simp only [mean_hf, smul_add, Finset.sum_add_distrib]

omit [DecidableEq T] in
/-- Helper: `mean_hf` is homogeneous. -/
private theorem mean_smul_hf {F : Type*} [AddCommGroup F] [Module ℝ F] (w : T → ℝ) (c : ℝ)
    (X : T → F) : mean_hf w (fun s => c • X s) = c • mean_hf w X := by
  simp only [mean_hf, Finset.smul_sum, smul_comm c]

/-- Helper: `∑_s w_s (S_s - ∑_r w_r S_r) V_s`, the covariance of `S` and `V` for the weights `w`:
what a head writes moves by it when the scores move by `S`. -/
private def cov_hf (w S : T → ℝ) (V : T → d → ℝ) : d → ℝ :=
  mean_hf w (fun s => S s • V s) - mean_hf w S • mean_hf w V

omit [DecidableEq T] [Fintype d] in
/-- Helper: `cov_hf` is homogeneous in `S`. -/
private theorem cov_smul_hf (w : T → ℝ) (c : ℝ) (S : T → ℝ) (V : T → d → ℝ) :
    cov_hf w (fun s => c * S s) V = c • cov_hf w S V := by
  have h1 : mean_hf w (fun s => c * S s) = c * mean_hf w S := mean_smul_hf w c S
  have h2 : mean_hf w (fun s => (c * S s) • V s) = c • mean_hf w (fun s => S s • V s) := by
    simp only [mul_smul, mean_smul_hf]
  unfold cov_hf
  rw [h1, h2, smul_sub, mul_smul]

omit [Fintype T] [DecidableEq T] [Fintype d] in
/-- Helper: a linear map at the direction `(η, ξ r)`. -/
private theorem split_hf {G M F : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup M]
    [Module ℝ M] [AddCommGroup F] [Module ℝ F] (A : G × M →ₗ[ℝ] F) (η : G) (ξ : ℝ) (r : M) :
    A (η, ξ • r) = A (η, 0) + ξ • A (0, r) := by
  rw [← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]

section Defs

variable (sees : T → T → Prop) [DecidableRel sees] (ref : T → T)
  (val : H → E → (d → ℝ) → d → ℝ) (sc : H → T → T → E → (d → ℝ) → (d → ℝ) → ℝ) (q : E)

/-- Helper: the derivative of the value of a row `b` in the weights and in `b`. -/
private noncomputable def dval_hf (i : H) (b : d → ℝ) : E × (d → ℝ) →L[ℝ] (d → ℝ) :=
  fderiv ℝ (fun x : E × (d → ℝ) => val i x.1 x.2) (q, b)

/-- Helper: the derivative of the score of a row `b` for a row `a` in the weights and the rows. -/
private noncomputable def dsc_hf (i : H) (r r' : T) (a b : d → ℝ) :
    E × (d → ℝ) × (d → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun x : E × (d → ℝ) × (d → ℝ) => sc i r r' x.1 x.2.1 x.2.2) (q, a, b)

/-- Helper: the output of the layer at free numbers. -/
private def out_hf (x : (T → d → ℝ) × ∀ r, Num_hf sees ref H r) : T → d → ℝ :=
  fun r => ∑ i, mean_hf (row_hf sees ref r (x.2 r) i) fun s => val i q (x.1 s)

/-- Helper: the part of the derivative that comes from the values. -/
private noncomputable def W₀_hf (x : (T → d → ℝ) × ∀ r, Num_hf sees ref H r) :
    E × (T → d → ℝ) →ₗ[ℝ] (T → d → ℝ) where
  toFun e r := ∑ i, mean_hf (row_hf sees ref r (x.2 r) i) fun s =>
    dval_hf val q i (x.1 s) (e.1, e.2 s)
  map_add' e e' := by
    have h : ∀ i s, dval_hf val q i (x.1 s) ((e + e').1, (e + e').2 s)
        = dval_hf val q i (x.1 s) (e.1, e.2 s) + dval_hf val q i (x.1 s) (e'.1, e'.2 s) :=
      fun i s => map_add _ (e.1, e.2 s) (e'.1, e'.2 s)
    funext r
    simp only [h, Pi.add_apply, mean_add_hf, Finset.sum_add_distrib]
  map_smul' c e := by
    have h : ∀ i s, dval_hf val q i (x.1 s) ((c • e).1, (c • e).2 s)
        = c • dval_hf val q i (x.1 s) (e.1, e.2 s) := fun i s => map_smul _ c (e.1, e.2 s)
    funext r
    simp only [h, Pi.smul_apply, mean_smul_hf, RingHom.id_apply, Finset.smul_sum]

/-- Helper: the part of the derivative that comes from the scores. -/
private noncomputable def W₁_hf (x : (T → d → ℝ) × ∀ r, Num_hf sees ref H r) :
    E × (T → d → ℝ) →ₗ[ℝ] (T → d → ℝ) where
  toFun e r := ∑ i, cov_hf (row_hf sees ref r (x.2 r) i)
    (fun s => dsc_hf sc q i r s (x.1 r) (x.1 s) (e.1, e.2 r, e.2 s)) fun s => val i q (x.1 s)
  map_add' e e' := by
    have h : ∀ i r s, dsc_hf sc q i r s (x.1 r) (x.1 s) ((e + e').1, (e + e').2 r, (e + e').2 s)
        = dsc_hf sc q i r s (x.1 r) (x.1 s) (e.1, e.2 r, e.2 s)
          + dsc_hf sc q i r s (x.1 r) (x.1 s) (e'.1, e'.2 r, e'.2 s) :=
      fun i r s => map_add _ (e.1, e.2 r, e.2 s) (e'.1, e'.2 r, e'.2 s)
    funext r
    simp only [h, Pi.add_apply, cov_hf, add_smul, mean_add_hf, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by abel
  map_smul' c e := by
    have h : ∀ i r s, dsc_hf sc q i r s (x.1 r) (x.1 s) ((c • e).1, (c • e).2 r, (c • e).2 s)
        = c • dsc_hf sc q i r s (x.1 r) (x.1 s) (e.1, e.2 r, e.2 s) :=
      fun i r s => map_smul _ c (e.1, e.2 r, e.2 s)
    funext r
    simp only [h, Pi.smul_apply, cov_hf, smul_assoc, mean_smul_hf, RingHom.id_apply,
      Finset.smul_sum, smul_sub]

omit [Fintype d] in
/-- Helper: a row of `W₀`. -/
private theorem W₀_apply_hf (x : (T → d → ℝ) × ∀ r, Num_hf sees ref H r) (e : E × (T → d → ℝ))
    (r : T) : W₀_hf sees ref val q x e r = ∑ i, mean_hf (row_hf sees ref r (x.2 r) i) fun s =>
      dval_hf val q i (x.1 s) (e.1, e.2 s) := rfl

omit [Fintype d] in
/-- Helper: a row of `W₁`. -/
private theorem W₁_apply_hf (x : (T → d → ℝ) × ∀ r, Num_hf sees ref H r) (e : E × (T → d → ℝ))
    (r : T) : W₁_hf sees ref val sc q x e r = ∑ i, cov_hf (row_hf sees ref r (x.2 r) i)
      (fun s => dsc_hf sc q i r s (x.1 r) (x.1 s) (e.1, e.2 r, e.2 s))
      fun s => val i q (x.1 s) := rfl

end Defs

variable {sees : T → T → Prop} [DecidableRel sees] {ref : T → T}
  {val : H → E → (d → ℝ) → d → ℝ} {sc : H → T → T → E → (d → ℝ) → (d → ℝ) → ℝ} {q : E}

omit [Fintype d] in
/-- Helper: the output and its derivatives at free numbers, summed with a number `ϑ`, at the
distribution of the attention of the step "Heads" (`mean_one_hf`): a polynomial of degree two in
the weight `c` of the token `s₁`. -/
private theorem row_one_hf {t s₁ : T} (ht : sees t t) (hrt : ref t = t) (h1 : s₁ ≠ t)
    (hs1 : sees t s₁) (v : T → d → ℝ) (e : E × (T → d → ℝ)) (ϑ : ℝ) (i : H) :
    ∃ K : d → ℝ, ∀ c : ℝ,
      W₀_hf sees ref val q (v, fun r => one_hf sees ref r s₁ i c) e t
        + W₁_hf sees ref val sc q (v, fun r => one_hf sees ref r s₁ i c) e t
        + ϑ • out_hf sees ref val q (v, fun r => one_hf sees ref r s₁ i c) t
      = K + (c • (dval_hf val q i (v s₁) (e.1, e.2 s₁) - dval_hf val q i (v t) (e.1, e.2 t)
            + ϑ • (val i q (v s₁) - val i q (v t)))
          + (c * (1 - c)) • (dsc_hf sc q i t s₁ (v t) (v s₁) (e.1, e.2 t, e.2 s₁)
              - dsc_hf sc q i t t (v t) (v t) (e.1, e.2 t, e.2 t))
            • (val i q (v s₁) - val i q (v t))) := by
  classical
  refine ⟨∑ j, (dval_hf val q j (v t) (e.1, e.2 t) + ϑ • val j q (v t)), fun c => ?_⟩
  -- the term of one head
  have h : ∀ j, mean_hf (row_hf sees ref t (one_hf sees ref t s₁ i c) j)
        (fun s => dval_hf val q j (v s) (e.1, e.2 s))
      + cov_hf (row_hf sees ref t (one_hf sees ref t s₁ i c) j)
        (fun s => dsc_hf sc q j t s (v t) (v s) (e.1, e.2 t, e.2 s)) (fun s => val j q (v s))
      + ϑ • mean_hf (row_hf sees ref t (one_hf sees ref t s₁ i c) j) (fun s => val j q (v s))
      = dval_hf val q j (v t) (e.1, e.2 t) + ϑ • val j q (v t)
        + if j = i then (c • (dval_hf val q i (v s₁) (e.1, e.2 s₁)
              - dval_hf val q i (v t) (e.1, e.2 t) + ϑ • (val i q (v s₁) - val i q (v t)))
            + (c * (1 - c)) • (dsc_hf sc q i t s₁ (v t) (v s₁) (e.1, e.2 t, e.2 s₁)
                - dsc_hf sc q i t t (v t) (v t) (e.1, e.2 t, e.2 t))
              • (val i q (v s₁) - val i q (v t))) else 0 := by
    intro j
    unfold cov_hf
    simp only [mean_one_hf ht hrt h1 hs1]
    by_cases hj : j = i
    · subst hj
      simp only [ite_true, smul_eq_mul]
      module
    · simp only [hj, ite_false, zero_smul, add_zero, sub_self]
  show (∑ j, _) + (∑ j, _) + ϑ • (∑ j, _) = _
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ i)]

omit [Fintype d] in
/-- Helper: **the step "Heads":** if row `t` does not depend on the free numbers, the coefficients
of `π` and of `π²` vanish. -/
private theorem core_hf {t s₁ : T} (ht : sees t t) (hrt : ref t = t) (h1 : s₁ ≠ t)
    (hs1 : sees t s₁) (v : T → d → ℝ) (e : E × (T → d → ℝ)) (ϑ : ℝ)
    (h : ∀ y y', W₀_hf sees ref val q (v, y) e t + W₁_hf sees ref val sc q (v, y) e t
        + ϑ • out_hf sees ref val q (v, y) t
      = W₀_hf sees ref val q (v, y') e t + W₁_hf sees ref val sc q (v, y') e t
        + ϑ • out_hf sees ref val q (v, y') t) (i : H) :
    dval_hf val q i (v s₁) (e.1, e.2 s₁) - dval_hf val q i (v t) (e.1, e.2 t)
        + ϑ • (val i q (v s₁) - val i q (v t)) = 0
      ∧ (dsc_hf sc q i t s₁ (v t) (v s₁) (e.1, e.2 t, e.2 s₁)
          - dsc_hf sc q i t t (v t) (v t) (e.1, e.2 t, e.2 t))
        • (val i q (v s₁) - val i q (v t)) = 0 := by
  obtain ⟨K, hK⟩ := row_one_hf (sc := sc) (val := val) (q := q) ht hrt h1 hs1 v e ϑ i
  -- the weight `1` for `s₁`, and the weight `1/2`, against the weight `0`
  have e1 := ((hK 1).symm.trans (h _ _)).trans (hK 0)
  have e2 := ((hK (1 / 2)).symm.trans (h _ _)).trans (hK 0)
  have e3 := add_left_cancel e1
  have e4 := add_left_cancel e2
  rw [sub_self, mul_zero, zero_smul, zero_smul, zero_mul, zero_smul, add_zero, add_zero,
    one_smul] at e3
  refine ⟨e3, ?_⟩
  rw [e3, smul_zero, smul_zero, zero_mul, zero_smul, zero_add, add_zero] at e4
  exact (smul_eq_zero.1 e4).resolve_left (by norm_num)

/-! ### The chain rule and oddness -/

section Chain

variable (hval : ∀ i, AnalyticOnNhd ℝ (fun p : E × (d → ℝ) => val i p.1 p.2) Set.univ)
  (hsc : ∀ i r r', AnalyticOnNhd ℝ
    (fun p : E × (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2.1 p.2.2) Set.univ)

include hval

omit [Fintype H] in
/-- Helper: `dval_hf` along a direction of the weights. -/
private theorem dval_left_hf (i : H) (b : d → ℝ) (η : E) :
    dval_hf val q i b (η, 0) = fderiv ℝ (fun q' => val i q' b) q η := by
  have h1 := line_hf (hval i (q, b) (Set.mem_univ _)) (η, 0)
  have h2 := line_hf (f := fun q' => val i q' b) (x := q)
    ((hval i (q, b) (Set.mem_univ _)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) η
  refine HasDerivAt.unique h1 (h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  show val i (q + τ • η) (b + τ • 0) = _
  rw [smul_zero, add_zero]

omit [Fintype H] in
/-- Helper: `dval_hf` along a direction of the row. -/
private theorem dval_right_hf (i : H) (b p : d → ℝ) :
    dval_hf val q i b (0, p) = fderiv ℝ (val i q) b p := by
  have h1 := line_hf (hval i (q, b) (Set.mem_univ _)) (0, p)
  have h2 := line_hf (f := val i q) (x := b)
    ((hval i (q, b) (Set.mem_univ _)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) p
  refine HasDerivAt.unique h1 (h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  show val i (q + τ • (0 : E)) (b + τ • p) = _
  rw [smul_zero, add_zero]

omit [Fintype H] in
/-- Helper: the values are odd in the row, so their derivatives along a direction of the weights
and an odd direction of the row are odd. -/
private theorem dval_neg_hf (hodd : ∀ i q b, val i q (-b) = -val i q b) (i : H) (b p : d → ℝ)
    (η : E) : dval_hf val q i (-b) (η, -p) = -dval_hf val q i b (η, p) := by
  have h1 := line_hf (hval i (q, -b) (Set.mem_univ _)) (η, -p)
  have h2 := (line_hf (hval i (q, b) (Set.mem_univ _)) (η, p)).fun_neg
  refine HasDerivAt.unique h1 (h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  show val i (q + τ • η) (-b + τ • -p) = -val i (q + τ • η) (b + τ • p)
  rw [← hodd, neg_add, smul_neg]

omit hval
include hsc

omit [Fintype T] [DecidableEq T] [Fintype H] in
/-- Helper: `dsc_hf` along a direction of the weights. -/
private theorem dsc_left_hf (i : H) (r r' : T) (a b : d → ℝ) (η : E) :
    dsc_hf sc q i r r' a b (η, 0, 0) = fderiv ℝ (fun q' => sc i r r' q' a b) q η := by
  have h1 := line_hf (hsc i r r' (q, a, b) (Set.mem_univ _)) (η, 0, 0)
  have h2 := line_hf (f := fun q' => sc i r r' q' a b) (x := q)
    ((hsc i r r' (q, a, b) (Set.mem_univ _)).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl) η
  refine HasDerivAt.unique h1 (h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  show sc i r r' (q + τ • η) (a + τ • 0) (b + τ • 0) = _
  rw [smul_zero, add_zero, add_zero]

omit [Fintype T] [DecidableEq T] [Fintype H] in
/-- Helper: the scores are odd in the row `b`. -/
private theorem dsc_neg_hf (hodd : ∀ i r r' q a b, sc i r r' q a (-b) = -sc i r r' q a b) (i : H)
    (r r' : T) (a b p p' : d → ℝ) (η : E) :
    dsc_hf sc q i r r' a (-b) (η, p, -p') = -dsc_hf sc q i r r' a b (η, p, p') := by
  have h1 := line_hf (hsc i r r' (q, a, -b) (Set.mem_univ _)) (η, p, -p')
  have h2 := (line_hf (hsc i r r' (q, a, b) (Set.mem_univ _)) (η, p, p')).fun_neg
  refine HasDerivAt.unique h1 (h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  show sc i r r' (q + τ • η) (a + τ • p) (-b + τ • -p')
    = -sc i r r' (q + τ • η) (a + τ • p) (b + τ • p')
  rw [← hodd, neg_add, smul_neg]

include hval

/-- Helper: **the derivative of the output at the scale `λ`** along a direction `(η, p)` of the
weights and the input is `W₀ (η, p) + λ W₁ (η, p)` at the numbers of the layer. -/
private theorem curve_hf (b : H → T → T → ℝ) (lam : ℝ) (v : T → d → ℝ) (e : E × (T → d → ℝ)) :
    HasDerivAt (fun τ : ℝ => fun r => ∑ i, ∑ s, Skips.attnWeights sees
        (Matrix.of fun r r' => lam * sc i r r' (q + τ • e.1) ((v + τ • e.2) r) ((v + τ • e.2) r')
          + b i r r') r s • val i (q + τ • e.1) ((v + τ • e.2) s))
      (W₀_hf sees ref val q (v, fun r i s => Skips.attnWeights sees
          (Matrix.of fun r r' => lam * sc i r r' q (v r) (v r') + b i r r') r s) e
        + lam • W₁_hf sees ref val sc q (v, fun r i s => Skips.attnWeights sees
          (Matrix.of fun r r' => lam * sc i r r' q (v r) (v r') + b i r r') r s) e) 0 := by
  refine hasDerivAt_pi.2 fun r => ?_
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset H)) fun i _ =>
    hasDerivAt_mean_hf (sees := sees) (τ := 0) (Z := fun τ => Matrix.of fun r r' =>
        lam * sc i r r' (q + τ • e.1) ((v + τ • e.2) r) ((v + τ • e.2) r') + b i r r')
      (Z' := fun s => lam * dsc_hf sc q i r s (v r) (v s) (e.1, e.2 r, e.2 s))
      (X := fun τ s => val i (q + τ • e.1) ((v + τ • e.2) s))
      (X' := fun s => dval_hf val q i (v s) (e.1, e.2 s)) r
      (fun s => ((line_hf (hsc i r s (q, v r, v s) (Set.mem_univ _))
        (e.1, e.2 r, e.2 s)).const_mul lam).add_const _)
      (fun s => line_hf (hval i (q, v s) (Set.mem_univ _)) (e.1, e.2 s))
  refine h.congr_deriv ?_
  -- the scores at `τ = 0`, and `λ` in front of the covariance
  simp only [zero_smul, add_zero]
  rw [Pi.add_apply, Pi.smul_apply, W₀_apply_hf, W₁_apply_hf, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow : row_hf sees ref r (fun i s => Skips.attnWeights sees
      (Matrix.of fun r r' => lam * sc i r r' q (v r) (v r') + b i r r') r s) i
      = Skips.attnWeights sees
        (Matrix.of fun r r' => lam * sc i r r' q (v r) (v r') + b i r r') r :=
    funext fun s => row_attn_hf (ref := ref) (fun i => Matrix.of fun r r' =>
      lam * sc i r r' q (v r) (v r') + b i r r') r i s
  rw [hrow, ← cov_smul_hf]
  rfl

end Chain

/-! ### Analyticity in the rows and the numbers -/

section Analytic

omit [DecidableEq T] in
/-- Helper: a combination `∑_s w_s X_s` of analytic functions is analytic. -/
private theorem analytic_mean_hf {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Z → T → ℝ} {X : Z → T → F}
    (hw : ∀ s, AnalyticOnNhd ℝ (fun z => w z s) Set.univ)
    (hX : ∀ s, AnalyticOnNhd ℝ (fun z => X z s) Set.univ) :
    AnalyticOnNhd ℝ (fun z => mean_hf (w z) (X z)) Set.univ :=
  Finset.analyticOnNhd_fun_sum _ fun s _ => (hw s).smul (hX s)

omit [DecidableEq T] in
/-- Helper: the covariance of analytic functions is analytic. -/
private theorem analytic_cov_hf {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {w S : Z → T → ℝ} {V : Z → T → d → ℝ}
    (hw : ∀ s, AnalyticOnNhd ℝ (fun z => w z s) Set.univ)
    (hS : ∀ s, AnalyticOnNhd ℝ (fun z => S z s) Set.univ)
    (hV : ∀ s, AnalyticOnNhd ℝ (fun z => V z s) Set.univ) :
    AnalyticOnNhd ℝ (fun z => cov_hf (w z) (S z) (V z)) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun z => mean_hf (w z) fun s => S z s • V z s) Set.univ :=
    analytic_mean_hf hw fun s => (hS s).smul (hV s)
  exact h1.sub ((analytic_mean_hf hw hS).smul (analytic_mean_hf hw hV))

/-- Helper: a row is analytic in the rows and the numbers. -/
private theorem analytic_fst_hf (r : T) : AnalyticOnNhd ℝ
    (fun x : (T → d → ℝ) × ∀ r, Num_hf sees ref H r => x.1 r) Set.univ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).comp
    (ContinuousLinearMap.fst ℝ (T → d → ℝ) (∀ r, Num_hf sees ref H r))).analyticOnNhd _

/-- Helper: an attention weight is analytic in the rows and the numbers. -/
private theorem analytic_snd_hf (r : T) (i : H) (s : T) : AnalyticOnNhd ℝ
    (fun x : (T → d → ℝ) × ∀ r, Num_hf sees ref H r => row_hf sees ref r (x.2 r) i s) Set.univ :=
  (analytic_row_hf (sees := sees) (ref := ref) (H := H) r i s).comp
    (analyticOnNhd_snd (E := T → d → ℝ) (F := ∀ r, Num_hf sees ref H r)) (Set.mapsTo_univ _ _)

variable (hval : ∀ i, AnalyticOnNhd ℝ (fun p : E × (d → ℝ) => val i p.1 p.2) Set.univ)
  (hsc : ∀ i r r', AnalyticOnNhd ℝ
    (fun p : E × (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2.1 p.2.2) Set.univ)

include hval

omit [Fintype H] in
/-- Helper: the values are analytic in the row. -/
private theorem analytic_val_hf (i : H) :
    AnalyticOnNhd ℝ (fun b : d → ℝ => val i q b) Set.univ :=
  (hval i).comp (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _)

omit [Fintype H] in
/-- Helper: the derivatives of the values are analytic in the row. -/
private theorem analytic_dval_hf (i : H) (e : E × (d → ℝ)) :
    AnalyticOnNhd ℝ (fun b : d → ℝ => dval_hf val q i b e) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun b : d → ℝ => ((q, b) : E × (d → ℝ))) Set.univ :=
    analyticOnNhd_const.prod analyticOnNhd_id
  have h2 := (hval i).fderiv.comp h1 (Set.mapsTo_univ _ _)
  exact ((ContinuousLinearMap.apply ℝ (d → ℝ) e).analyticOnNhd Set.univ).comp h2
    (Set.mapsTo_univ _ _)

/-- Helper: the output at free numbers is analytic. -/
private theorem analytic_out_hf : AnalyticOnNhd ℝ (out_hf sees ref val q) Set.univ :=
  analyticOnNhd_pi_iff.2 fun r => Finset.analyticOnNhd_fun_sum _ fun i _ =>
    analytic_mean_hf (analytic_snd_hf r i) fun s =>
      (analytic_val_hf hval i).comp (analytic_fst_hf s) (Set.mapsTo_univ _ _)

/-- Helper: the part `W₀` of the derivative is analytic. -/
private theorem analytic_W₀_hf (e : E × (T → d → ℝ)) :
    AnalyticOnNhd ℝ (fun x => W₀_hf sees ref val q x e) Set.univ :=
  analyticOnNhd_pi_iff.2 fun r => Finset.analyticOnNhd_fun_sum _ fun i _ =>
    analytic_mean_hf (analytic_snd_hf r i) fun s =>
      (analytic_dval_hf hval i (e.1, e.2 s)).comp (analytic_fst_hf s) (Set.mapsTo_univ _ _)

include hsc

omit hval [Fintype T] [DecidableEq T] [Fintype H] in
/-- Helper: the derivatives of the scores are analytic in the rows. -/
private theorem analytic_dsc_hf (i : H) (r r' : T) (e : E × (d → ℝ) × (d → ℝ)) :
    AnalyticOnNhd ℝ (fun x : (d → ℝ) × (d → ℝ) => dsc_hf sc q i r r' x.1 x.2 e) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun x : (d → ℝ) × (d → ℝ) => ((q, x) : E × (d → ℝ) × (d → ℝ)))
      Set.univ := analyticOnNhd_const.prod analyticOnNhd_id
  have h2 := (hsc i r r').fderiv.comp h1 (Set.mapsTo_univ _ _)
  exact ((ContinuousLinearMap.apply ℝ ℝ e).analyticOnNhd Set.univ).comp h2
    (Set.mapsTo_univ _ _)

/-- Helper: the part `W₁` of the derivative is analytic. -/
private theorem analytic_W₁_hf (e : E × (T → d → ℝ)) :
    AnalyticOnNhd ℝ (fun x => W₁_hf sees ref val sc q x e) Set.univ := by
  refine analyticOnNhd_pi_iff.2 fun r => ?_
  simp only [W₁_apply_hf]
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
  refine analytic_cov_hf (analytic_snd_hf r i) (fun s => ?_) fun s => ?_
  · have h := (analytic_dsc_hf (q := q) hsc i r s (e.1, e.2 r, e.2 s)).comp
      ((analytic_fst_hf (sees := sees) (ref := ref) (H := H) r).prod (analytic_fst_hf s))
      (Set.mapsTo_univ _ _)
    exact h
  · have h := (analytic_val_hf (q := q) hval i).comp
      (analytic_fst_hf (sees := sees) (ref := ref) (H := H) s) (Set.mapsTo_univ _ _)
    exact h

omit hval in
/-- Helper: the attention weights of the layer are analytic in the input. -/
private theorem analytic_num_hf (b : H → T → T → ℝ) (lam : ℝ) :
    AnalyticOnNhd ℝ (fun (v : T → d → ℝ) (r : T) (i : H) (s : {s : T // sees r s ∧ s ≠ ref r}) =>
      Skips.attnWeights sees (Matrix.of fun r r' => lam * sc i r r' q (v r) (v r') + b i r r') r s)
      Set.univ := by
  refine analyticOnNhd_pi_iff.2 fun r => analyticOnNhd_pi_iff.2 fun i =>
    analyticOnNhd_pi_iff.2 fun s => ?_
  have hrow : ∀ r : T, AnalyticOnNhd ℝ (fun v : T → d → ℝ => v r) Set.univ := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).analyticOnNhd _
  have hZ : AnalyticOnNhd ℝ (fun v : T → d → ℝ =>
      (Matrix.of fun r r' => lam * sc i r r' q (v r) (v r') + b i r r' : Matrix T T ℝ))
      Set.univ :=
    analyticOnNhd_pi_iff.2 fun r => analyticOnNhd_pi_iff.2 fun r' =>
      (analyticOnNhd_const.mul ((hsc i r r').comp
        (analyticOnNhd_const.prod ((hrow r).prod (hrow r'))) (Set.mapsTo_univ _ _))).fun_add
        analyticOnNhd_const
  have h := (Skips.analyticOnNhd_attnWeights (T := T) sees).comp hZ (Set.mapsTo_univ _ _)
  exact analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 h r) s

end Analytic

omit [DecidableEq T] in
/-- Helper: the output of the layer is analytic in the weights and the input. -/
private theorem analytic_layer_hf
    (hval : ∀ i, AnalyticOnNhd ℝ (fun p : E × (d → ℝ) => val i p.1 p.2) Set.univ)
    (hsc : ∀ i r r', AnalyticOnNhd ℝ
      (fun p : E × (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2.1 p.2.2) Set.univ)
    (b : H → T → T → ℝ) :
    AnalyticOnNhd ℝ (fun (x : E × (T → d → ℝ)) (r : T) => ∑ i, ∑ s, Skips.attnWeights sees
      (Matrix.of fun r r' => sc i r r' x.1 (x.2 r) (x.2 r') + b i r r') r s • val i x.1 (x.2 s))
      Set.univ := by
  have hrow : ∀ r : T, AnalyticOnNhd ℝ (fun x : E × (T → d → ℝ) => x.2 r) Set.univ := fun r =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).comp
      (ContinuousLinearMap.snd ℝ E (T → d → ℝ))).analyticOnNhd _
  have hq : AnalyticOnNhd ℝ (fun x : E × (T → d → ℝ) => x.1) Set.univ := analyticOnNhd_fst
  have hZ : ∀ i, AnalyticOnNhd ℝ (fun x : E × (T → d → ℝ) =>
      (Matrix.of fun r r' => sc i r r' x.1 (x.2 r) (x.2 r') + b i r r' : Matrix T T ℝ))
      Set.univ := fun i =>
    analyticOnNhd_pi_iff.2 fun r => analyticOnNhd_pi_iff.2 fun r' =>
      ((hsc i r r').comp (hq.prod ((hrow r).prod (hrow r'))) (Set.mapsTo_univ _ _)).fun_add
        analyticOnNhd_const
  refine analyticOnNhd_pi_iff.2 fun r => Finset.analyticOnNhd_fun_sum _ fun i _ =>
    Finset.analyticOnNhd_fun_sum _ fun s _ => ?_
  have h1 := (Skips.analyticOnNhd_attnWeights (T := T) sees).comp (hZ i) (Set.mapsTo_univ _ _)
  have h2 := (hval i).comp (hq.prod (hrow s)) (Set.mapsTo_univ _ _)
  exact (analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 h1 r) s).smul h2

/-! ### The consequences of the step "Heads" -/

omit [Fintype H] in
/-- Helper: "The left side is odd in `b` and the right side does not depend on `b`, so both
vanish." Where the odd analytic function `u`, which is not zero everywhere, differs from `w`, the
odd analytic function `f` is equal to the number `k`; so it is `0` everywhere. -/
private theorem eq_zero_of_odd_hf {f : (d → ℝ) → ℝ} {u : (d → ℝ) → d → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hfo : ∀ b, f (-b) = -f b)
    (hu : AnalyticOnNhd ℝ u Set.univ) (huo : ∀ b, u (-b) = -u b) (hu0 : ∃ b, u b ≠ 0) (k : ℝ)
    (w : d → ℝ) (h : ∀ b, (f b - k) • (u b - w) = 0) (b : d → ℝ) : f b = 0 := by
  have hk : ∀ b, f b = k := by
    by_contra hne
    obtain ⟨b₀, hb₀⟩ := not_forall.1 hne
    -- `u` is not constant, since it is odd and not zero everywhere
    obtain ⟨b₁, hb₁⟩ : ∃ b₁, u b₁ ≠ w := by
      by_contra hall
      push Not at hall
      obtain ⟨b₂, hb₂⟩ := hu0
      refine hb₂ (self_eq_neg.1 ?_)
      rw [← huo, hall, hall]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb₁
    have g1 : Generically fun b => f b - k ≠ 0 :=
      ⟨fun b => f b - k, hf.fun_sub analyticOnNhd_const, ⟨b₀, sub_ne_zero.2 hb₀⟩, fun _ hx => hx⟩
    have g2 : Generically fun b => u b j - w j ≠ 0 :=
      ⟨fun b => u b j - w j, (analyticOnNhd_pi_iff.1 hu j).fun_sub analyticOnNhd_const,
        ⟨b₁, sub_ne_zero.2 hj⟩, fun _ hx => hx⟩
    obtain ⟨x, hx1, hx2⟩ := (g1.and g2).exists_mem
    exact mul_ne_zero hx1 hx2 (congrFun (h x) j)
  refine self_eq_neg.1 ?_
  rw [← hfo, hk, hk]

section Consequences

variable (hval : ∀ i, AnalyticOnNhd ℝ (fun p : E × (d → ℝ) => val i p.1 p.2) Set.univ)
  (hsc : ∀ i r r', AnalyticOnNhd ℝ
    (fun p : E × (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2.1 p.2.2) Set.univ)
  {t s₁ : T} (ht : sees t t) (hrt : ref t = t) (h1 : s₁ ≠ t) (hs1 : sees t s₁)

include hval ht hrt h1 hs1

/-- Helper: if the output of token `t` moves by something that does not depend on the numbers along
a direction of the weights and the rows `ρ(v_s)` with an odd function `ρ`, no value moves. -/
private theorem values_hf (hodd : ∀ i q b, val i q (-b) = -val i q b) (η : E)
    (ρ : (d → ℝ) → d → ℝ) (hρ : ∀ b, ρ (-b) = -ρ b)
    (h : ∀ v y y', W₀_hf sees ref val q (v, y) (η, fun r => ρ (v r)) t
        + W₁_hf sees ref val sc q (v, y) (η, fun r => ρ (v r)) t
      = W₀_hf sees ref val q (v, y') (η, fun r => ρ (v r)) t
        + W₁_hf sees ref val sc q (v, y') (η, fun r => ρ (v r)) t) (i : H) (b : d → ℝ) :
    fderiv ℝ (fun q' => val i q' b) q η + fderiv ℝ (val i q) b (ρ b) = 0 := by
  -- the coefficient of `π`, for the rows `b` and `-b`
  have hc : ∀ a b, dval_hf val q i b (η, ρ b) = dval_hf val q i a (η, ρ a) := by
    intro a b
    have h2 := (core_hf ht hrt h1 hs1 (Function.update (fun _ => a) s₁ b)
      (η, fun r => ρ (Function.update (fun _ => a) s₁ b r)) 0
      (fun y y' => by simpa only [zero_smul, add_zero] using h _ y y') i).1
    simp only [Function.update_self, Function.update_of_ne h1.symm, zero_smul, add_zero] at h2
    exact sub_eq_zero.1 h2
  have h3 : dval_hf val q i b (η, ρ b) = 0 := by
    refine self_eq_neg.1 ?_
    rw [← dval_neg_hf hval hodd, ← hρ]
    exact hc _ _
  rw [← dval_left_hf hval, ← dval_right_hf hval, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h3

include hsc

/-- Helper: if the output of token `t` moves by something that does not depend on the numbers along
a direction of the weights, no score of `s₁` for `t` moves. -/
private theorem scores_hf (hodd : ∀ i q b, val i q (-b) = -val i q b)
    (hodd' : ∀ i r r' q a b, sc i r r' q a (-b) = -sc i r r' q a b)
    (hne : ∀ i, ∃ b, val i q b ≠ 0) (η : E)
    (h : ∀ v y y', W₀_hf sees ref val q (v, y) (η, 0) t + W₁_hf sees ref val sc q (v, y) (η, 0) t
      = W₀_hf sees ref val q (v, y') (η, 0) t + W₁_hf sees ref val sc q (v, y') (η, 0) t) (i : H)
    (a b : d → ℝ) : fderiv ℝ (fun q' => sc i t s₁ q' a b) q η = 0 := by
  rw [← dsc_left_hf hsc]
  have hf : AnalyticOnNhd ℝ (fun b => dsc_hf sc q i t s₁ a b (η, 0, 0)) Set.univ := by
    have h2 : AnalyticOnNhd ℝ (fun b : d → ℝ => (a, b)) Set.univ :=
      analyticOnNhd_const.prod analyticOnNhd_id
    have h3 := (analytic_dsc_hf (q := q) hsc i t s₁ (η, 0, 0)).comp h2 (Set.mapsTo_univ _ _)
    exact h3
  have hfo : ∀ b, dsc_hf sc q i t s₁ a (-b) (η, 0, 0) = -dsc_hf sc q i t s₁ a b (η, 0, 0) := by
    intro b
    have h2 := dsc_neg_hf (q := q) hsc hodd' i t s₁ a b 0 0 η
    rwa [neg_zero] at h2
  -- the coefficient of `π²`
  have hk : ∀ b, (dsc_hf sc q i t s₁ a b (η, 0, 0) - dsc_hf sc q i t t a a (η, 0, 0))
      • (val i q b - val i q a) = 0 := by
    intro b
    have h2 := (core_hf ht hrt h1 hs1 (Function.update (fun _ => a) s₁ b) (η, 0) 0
      (fun y y' => by simpa only [zero_smul, add_zero] using h _ y y') i).2
    simp only [Function.update_self, Function.update_of_ne h1.symm] at h2
    exact h2
  exact eq_zero_of_odd_hf hf hfo (analytic_val_hf (q := q) hval i) (hodd i q) (hne i) _ _ hk b

omit hsc in
/-- Helper: **Lemma 10 (What a layer sees)** for one head: the coefficient of `π`. -/
private theorem sees_hf (v p : T → d → ℝ) (hp : p s₁ = 0) (ϑ : ℝ)
    (h : ∀ y y', W₀_hf sees ref val q (v, y) (0, p) t + W₁_hf sees ref val sc q (v, y) (0, p) t
        + ϑ • out_hf sees ref val q (v, y) t
      = W₀_hf sees ref val q (v, y') (0, p) t + W₁_hf sees ref val sc q (v, y') (0, p) t
        + ϑ • out_hf sees ref val q (v, y') t) (i : H) :
    ϑ • (val i q (v s₁) - val i q (v t)) = fderiv ℝ (val i q) (v t) (p t) := by
  have h2 := (core_hf ht hrt h1 hs1 v (0, p) ϑ h i).1
  have h3 : dval_hf val q i (v s₁) ((0 : E), p s₁) = 0 := by
    rw [hp]
    exact map_zero _
  dsimp only at h2
  rw [h3, zero_sub, dval_right_hf hval, neg_add_eq_zero] at h2
  exact h2.symm

end Consequences

omit [DecidableEq T] in
/-- Helper: if no combination of the scores vanishes for all inputs, none is constant on an open
set: it is analytic, and it vanishes at `v = 0`. -/
private theorem indep_hf (hsc : ∀ i r r', AnalyticOnNhd ℝ
      (fun p : E × (d → ℝ) × (d → ℝ) => sc i r r' p.1 p.2.1 p.2.2) Set.univ)
    (hodd : ∀ i r r' q a b, sc i r r' q a (-b) = -sc i r r' q a b) (κ : H → T → T → ℤ)
    (hκ : ∃ v : T → d → ℝ, ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * sc i r r' q (v r) (v r') ≠ 0)
    {O : Set (T → d → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) (c : ℝ) :
    ∃ v ∈ O, ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * sc i r r' q (v r) (v r') ≠ c := by
  by_contra hall
  push Not at hall
  obtain ⟨v₀, hv₀⟩ := hne
  have hrow : ∀ r : T, AnalyticOnNhd ℝ (fun v : T → d → ℝ => v r) Set.univ := fun r =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).analyticOnNhd _
  have han : AnalyticOnNhd ℝ (fun v : T → d → ℝ =>
      ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * sc i r r' q (v r) (v r')) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun r _ =>
      Finset.analyticOnNhd_fun_sum _ fun r' _ => analyticOnNhd_const.mul ((hsc i r r').comp
        (analyticOnNhd_const.prod ((hrow r).prod (hrow r'))) (Set.mapsTo_univ _ _))
  -- the combination is `c` everywhere
  have heq := han.eq_of_eventuallyEq analyticOnNhd_const
    (z₀ := v₀) (Filter.eventually_of_mem (hO.mem_nhds hv₀) hall)
  have h0 : ∀ i r r', sc i r r' q (0 : d → ℝ) 0 = 0 := fun i r r' => by
    have h2 := hodd i r r' q 0 0
    rw [neg_zero] at h2
    exact self_eq_neg.1 h2
  have hc : (0 : ℝ) = c := by
    have h2 := congrFun heq 0
    simp only [Pi.zero_apply, h0, mul_zero, Finset.sum_const_zero] at h2
    exact h2
  obtain ⟨v, hv⟩ := hκ
  exact hv ((congrFun heq v).trans hc.symm)

omit [Fintype d] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Helper: **Lemma 11 (What a layer reaches):** the differences contain `val_i(b) - val_i(v_t)` for
all rows `b`, so their span contains `val_i(b) - val_i(-b) = 2 val_i(b)`. -/
private theorem reaches_hf (hodd : ∀ i q b, val i q (-b) = -val i q b) {t s₁ : T}
    (ht : sees t t) (hrt : ref t = t) (h1 : s₁ ≠ t) (hs1 : sees t s₁)
    (hspan : Submodule.span ℝ {r : d → ℝ | ∃ i b, r = val i q b} = ⊤) (v : T → d → ℝ) :
    Submodule.span ℝ {r : d → ℝ | ∃ v' : T → d → ℝ, v' t = v t ∧
      ∃ (y : ∀ r, Num_hf sees ref H r) (z : Num_hf sees ref H t),
        r = out_hf sees ref val q (v', Function.update y t z) t
          - out_hf sees ref val q (v', y) t} = ⊤ := by
  classical
  have key : ∀ i b, val i q b - val i q (v t) ∈ {r : d → ℝ | ∃ v' : T → d → ℝ, v' t = v t ∧
      ∃ (y : ∀ r, Num_hf sees ref H r) (z : Num_hf sees ref H t),
        r = out_hf sees ref val q (v', Function.update y t z) t
          - out_hf sees ref val q (v', y) t} := by
    intro i b
    refine ⟨Function.update v s₁ b, Function.update_of_ne h1.symm _ _,
      fun r => one_hf sees ref r s₁ i 0, one_hf sees ref t s₁ i 1, ?_⟩
    simp only [out_hf, Function.update_self, mean_one_hf ht hrt h1 hs1,
      Function.update_of_ne h1.symm, Finset.sum_add_distrib, ite_smul, zero_smul, one_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_self, add_zero, add_sub_cancel_left]
  refine top_le_iff.1 (hspan ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨i, b, rfl⟩
  -- `2 val_i(b)` is a difference of two of these rows
  have h2 := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.sub_mem _
    (Submodule.subset_span (key i b)) (Submodule.subset_span (key i (-b))))
  have h3 : (1 / 2 : ℝ) • (val i q b - val i q (v t) - (val i q (-b) - val i q (v t)))
      = val i q b := by
    rw [hodd]
    module
  rw [h3] at h2
  exact h2

end Directions

/-! ### The free form -/

/-- **The free form of a layer of heads** at good weights: the step "Heads" of the proof of
Theorem 2, and Lemmas 10 and 11 for attention and latent attention. The numbers of a token are its
attention weights in all heads, but one weight per head, since they add up to `1`. -/
theorem HeadForm.Good.exists_freeForm [Nonempty d] {s : LayerSpec T d} {sees : T → T → Prop}
    [DecidableRel sees] {H : Type} [Fintype H] {F : HeadForm s sees H} {q : s.Wt} {t s₁ s₂ : T}
    {sym : ℕ} (hq : F.Good q t s₁ s₂ sym) (ht : sees t t) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t)
    (hs1 : sees t s₁) (hs2 : sees t s₂) (e₀ : d → ℝ) : Nonempty (FreeForm s q t e₀ sym) := by
  classical
  -- a token to which each token attends; the token `t` attends to itself
  obtain ⟨ref, hrt, href⟩ : ∃ ref : T → T, ref t = t ∧ ∀ r, (∃ r', sees r r') → sees r (ref r) := by
    refine ⟨fun r => if r = t then t else if h : ∃ r', sees r r' then h.choose else r,
      ite_eq_left rfl, fun r hr => ?_⟩
    by_cases h : r = t
    · subst h
      simpa only [ite_true] using ht
    · simp only [h, ite_false, dite_eq_left hr]
      exact hr.choose_spec
  -- a head and a coordinate whose value is not zero everywhere
  obtain ⟨i₀, b₀, k₀, hb₀⟩ : ∃ i b k, F.val i q b k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (⊤ : Submodule ℝ (d → ℝ)) ≤ ⊥ := by
      rw [← hq.span_val]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, b, rfl⟩
      exact (Submodule.mem_bot ℝ).2 (funext fun k => hall i b k)
    have h1 := (Submodule.mem_bot ℝ).1 (h0 (Submodule.mem_top (x := fun _ : d => (1 : ℝ))))
    exact one_ne_zero (congrFun h1 (Classical.arbitrary d))
  have hval := F.analytic_val
  have hsc := F.analytic_sc
  -- the numbers of the layer at the scale `λ`
  let num : ℝ → (T → d → ℝ) → ∀ r, Num_hf sees ref H r := fun lam v r i r' =>
    Skips.attnWeights sees (Matrix.of fun r r' => lam * F.sc i r r' q (v r) (v r') + F.bias i r r')
      r r'
  -- the layer at the scale `λ`
  have hout : ∀ lam q' (v : Matrix T d ℝ), s.out (F.scale lam q') v
      = fun r => ∑ i, ∑ r', Skips.attnWeights sees (Matrix.of fun r r' =>
        lam * F.sc i r r' q' (v r) (v r') + F.bias i r r') r r' • F.val i q' (v r') := by
    intro lam q' v
    funext r
    rw [F.out_eq]
    simp only [F.sc_scale, F.val_scale]
  have han : AnalyticOnNhd ℝ (fun x : s.Wt × (T → d → ℝ) => (s.out x.1 x.2 : T → d → ℝ))
      Set.univ := by
    have h := analytic_layer_hf (sees := sees) hval hsc F.bias
    have e : (fun x : s.Wt × (T → d → ℝ) => (s.out x.1 x.2 : T → d → ℝ)) = _ :=
      funext fun x => funext fun r => F.out_eq x.1 x.2 r
    rw [e]
    exact h
  -- its derivatives, along lines
  have hdW : ∀ lam (v : Matrix T d ℝ) η, fderiv ℝ (fun q' => s.out q' v) (F.scale lam q)
      (F.scale lam η) = W₀_hf sees ref F.val q (v, num lam v) (η, 0)
        + lam • W₁_hf sees ref F.val F.sc q (v, num lam v) (η, 0) := by
    intro lam (v : T → d → ℝ) η
    have h1 := curve_hf (sees := sees) (ref := ref) (q := q) hval hsc F.bias lam v (η, 0)
    have h2 : HasDerivAt (fun τ : ℝ => (s.out (F.scale lam q + τ • F.scale lam η) v : T → d → ℝ))
        (fderiv ℝ (fun q' => s.out q' v) (F.scale lam q) (F.scale lam η)) 0 :=
      line_hf (f := fun q' => (s.out q' v : T → d → ℝ)) ((han (F.scale lam q, v)
        (Set.mem_univ _)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) _
    refine h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
    simp only [smul_zero, add_zero]
    rw [← map_smul, ← map_add]
    exact hout lam (q + τ • η) v
  have hdV : ∀ lam (v p : Matrix T d ℝ), fderiv ℝ (s.out (F.scale lam q)) v p
      = W₀_hf sees ref F.val q (v, num lam v) (0, p)
        + lam • W₁_hf sees ref F.val F.sc q (v, num lam v) (0, p) := by
    intro lam (v : T → d → ℝ) (p : T → d → ℝ)
    have h1 := curve_hf (sees := sees) (ref := ref) (q := q) hval hsc F.bias lam v (0, p)
    have h2 : HasDerivAt (fun τ : ℝ => (s.out (F.scale lam q) (v + τ • p) : T → d → ℝ))
        (fderiv ℝ (s.out (F.scale lam q)) v p) 0 :=
      line_hf (f := fun v : T → d → ℝ => (s.out (F.scale lam q) v : T → d → ℝ))
        ((han (F.scale lam q, v) (Set.mem_univ _)).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl) _
    refine h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
    simp only [smul_zero, add_zero]
    exact hout lam q (v + τ • p)
  refine ⟨{
    Y := fun r => Num_hf sees ref H r
    scale := F.scale
    num := num
    o := out_hf sees ref F.val q
    P₀ := fun x => (W₀_hf sees ref F.val q x) ∘ₗ LinearMap.inl ℝ s.Wt (T → d → ℝ)
    P₁ := fun x => (W₁_hf sees ref F.val F.sc q x) ∘ₗ LinearMap.inl ℝ s.Wt (T → d → ℝ)
    V₀ := fun x => (W₀_hf sees ref F.val q x) ∘ₗ LinearMap.inr ℝ s.Wt (T → d → ℝ)
    V₁ := fun x => (W₁_hf sees ref F.val F.sc q x) ∘ₗ LinearMap.inr ℝ s.Wt (T → d → ℝ)
    rB := hq.rB
    B := hq.B
    g := fun v => F.val i₀ q (v s₁) k₀
    scale_injective := F.scale_injective
    out_eq := ?_
    fderiv_weights := fun lam _ v η => hdW lam v η
    fderiv_input := fun lam _ v p => hdV lam v p
    analytic_num := fun lam _ => analytic_num_hf hsc F.bias lam
    analytic_o := analytic_out_hf hval
    analytic_P₀ := fun η => analytic_W₀_hf hval (η, 0)
    analytic_P₁ := fun η => analytic_W₁_hf hval hsc (η, 0)
    analytic_V₀ := fun p => analytic_W₀_hf hval (0, p)
    analytic_V₁ := fun p => analytic_W₁_hf hval hsc (0, p)
    free := ?_
    local_o := ?_
    finrank_flat_le := ?_
    B_ne_zero := hq.B_ne_zero
    analytic_g := ?_
    g_ne_zero := ⟨fun _ => b₀, hb₀⟩
    sees := ?_
    reaches := ?_
    radial := ?_ }⟩
  · -- the output at the scale `λ`
    intro lam _ v
    rw [hout]
    funext r
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r' _ => ?_
    exact congrArg (· • F.val i q (v r')) (row_attn_hf (ref := ref) (fun i => Matrix.of fun r r' =>
      lam * F.sc i r r' q (v r) (v r') + F.bias i r r') r i r').symm
  · -- the attention weights are free
    intro c _
    have : Nonempty T := ⟨t⟩
    have : Nontrivial (Matrix T d ℝ) := inferInstanceAs (Nontrivial (T → d → ℝ))
    refine ⟨Set.univ, Filter.univ_mem, freeOn_softmax sees ref href
      (fun i r r' (v : Matrix T d ℝ) => F.sc i r r' q (v r) (v r')) F.bias
      (fun i r r' => ?_) fun κ h1 h2 h3 O _ hO hne c => ?_⟩
    · have hrow : ∀ r : T, AnalyticOnNhd ℝ (fun v : T → d → ℝ => v r) Set.univ := fun r =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) r).analyticOnNhd _
      exact (hsc i r r').comp (analyticOnNhd_const.prod ((hrow r).prod (hrow r')))
        (Set.mapsTo_univ _ _)
    · exact indep_hf hsc F.sc_neg_right κ (hq.indep κ h1 h2 h3) hO hne c
  · -- the output of a token depends on its own numbers
    intro v y r z r' hr
    simp only [out_hf, Function.update_of_ne hr]
  · -- the step "Heads", for a direction of the weights
    intro V hV
    refine hq.finrank_flat_le V fun η hη => ?_
    have h : ∀ v y y', W₀_hf sees ref F.val q (v, y) (η, 0) t
          + W₁_hf sees ref F.val F.sc q (v, y) (η, 0) t
        = W₀_hf sees ref F.val q (v, y') (η, 0) t
          + W₁_hf sees ref F.val F.sc q (v, y') (η, 0) t :=
      fun v y y' => congrFun (hV η hη v y y') t
    refine ⟨fun i b => ?_, fun i a b => ⟨?_, ?_⟩⟩
    · have h2 := values_hf hval ht hrt h1 hs1 F.val_neg η (fun _ => 0) (fun _ => neg_zero.symm)
        h i b
      rwa [map_zero, add_zero] at h2
    · exact scores_hf hval hsc ht hrt h1 hs1 F.val_neg F.sc_neg_right hq.val_ne_zero η h i a b
    · exact scores_hf hval hsc ht hrt h2 hs2 F.val_neg F.sc_neg_right hq.val_ne_zero η h i a b
  · -- the function `g`
    exact (analyticOnNhd_pi_iff.1 (analytic_val_hf (q := q) hval i₀) k₀).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) s₁).analyticOnNhd _)
      (Set.mapsTo_univ _ _)
  · -- Lemma 10
    intro v _ p hp h
    refine hq.val_sees (v t) (p t) fun i => ?_
    have h' : ∀ y y', W₀_hf sees ref F.val q (v, y) (0, p) t
          + W₁_hf sees ref F.val F.sc q (v, y) (0, p) t
        = W₀_hf sees ref F.val q (v, y') (0, p) t
          + W₁_hf sees ref F.val F.sc q (v, y') (0, p) t := h
    have h2 := sees_hf (ref := ref) (sc := F.sc) (q := q) hval ht hrt h1 hs1 v p (hp s₁ h1) 0
      (fun y y' => by simpa only [zero_smul, add_zero] using h' y y') i
    rw [← h2, zero_smul]
  · -- Lemma 11
    intro v _
    exact reaches_hf F.val_neg ht hrt h1 hs1 hq.span_val v
  · -- "All `ξ_k` vanish": the step "Heads", with the direction `ξ (1 - ‖v_t‖²/d) v_t` of the rows
    intro η ξ h
    refine hq.radial η ξ fun i b => ?_
    have e : ∀ (v r : T → d → ℝ) y, W₀_hf sees ref F.val q (v, y) (η, ξ • r) t
          + W₁_hf sees ref F.val F.sc q (v, y) (η, ξ • r) t
        = (W₀_hf sees ref F.val q (v, y) (η, 0) t + W₁_hf sees ref F.val F.sc q (v, y) (η, 0) t)
          + ξ • (W₀_hf sees ref F.val q (v, y) (0, r) t
            + W₁_hf sees ref F.val F.sc q (v, y) (0, r) t) := by
      intro v r y
      rw [split_hf, split_hf (W₁_hf sees ref F.val F.sc q (v, y))]
      simp only [Pi.add_apply, Pi.smul_apply, smul_add]
      abel
    have h' : ∀ (v : T → d → ℝ) y y', W₀_hf sees ref F.val q (v, y) (η, ξ • radialDir v) t
          + W₁_hf sees ref F.val F.sc q (v, y) (η, ξ • radialDir v) t
        = W₀_hf sees ref F.val q (v, y') (η, ξ • radialDir v) t
          + W₁_hf sees ref F.val F.sc q (v, y') (η, ξ • radialDir v) t := fun v y y' =>
      (e v (radialDir v) y).trans
        ((congrFun (h v y y') t).trans (e v (radialDir v) y').symm)
    have h2 := values_hf hval ht hrt h1 hs1 F.val_neg η
      (fun b => ξ • (1 - (b ⬝ᵥ b) / (Fintype.card d : ℝ)) • b)
      (fun b => by rw [neg_dotProduct_neg, smul_neg, smul_neg]) h' i b
    rwa [map_smul] at h2

end HyperLatent
