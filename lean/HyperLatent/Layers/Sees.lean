import HyperLatent.Layers.FreeNumbers

/-!
# What a layer sees and reaches (Lemmas 10 and 11), for almost all weights

Paper, Appendix C.3. **Lemma 10** (What a layer sees): "Let `t` be a token, and the token of the
scope in an attention or MLA layer. For almost all weights of the layer and almost all `v` the
following holds. Let all rows of `p` but the row `p_t` be zero, and suppose that `D𝓛(v; w)[p]_t`
does not depend on the free numbers `w`. Then `p_t B = 0`." **Lemma 11** (What a layer reaches):
"Let `t` be as in Lemma 10. For almost all weights of the layer and almost every fixed row `v_t`,
the differences `𝓛(v; w)_t - 𝓛(v; w')_t` span `ℝ^{1 × d}`, where `w` and `w'` are free numbers that
differ at token `t` only and the other rows of `v` are arbitrary. So the rows `𝓛(v; w)_t` span
`ℝ^{1 × d}` as well."

`𝓛(v; w)`, `D𝓛(v; w)[p]` and `B` are written out in `HyperLatent/Layers/FreeNumbers.lean`.

* `LayerKind.out_eq_freeOut`, `LayerKind.fderiv_out_eq_freeDeriv`: at the numbers of the layer they
  are its output and its derivative in the input.
* `LayerKind.ae_rank_seesMatrix`: "For almost all weights `B` has rank `d` or, for MLA, `d_c`".
* `LayerKind.ae_sees`: Lemma 10; `LayerKind.ae_reaches`: Lemma 11.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

open LayerKind (attnVal attnScore)

/-! ### Layers of heads: a distribution of the attention of the token `t` -/

section Heads

variable {T d H : Type} [Fintype T] [DecidableEq T] [Fintype d] [Fintype H]

/-- Helper: attention weights in the step "Heads": in the head `i` the token `t` gives the weight
`c i` to the token `s₁` and `1 - c i` to itself; every other token gives the weight `1` to one of
the tokens that it attends to. -/
private noncomputable def wts_see (sees : T → T → Prop) (t s₁ : T) (c : H → ℝ) (i : H) (r s : T) :
    ℝ :=
  open Classical in
  if r = t then (if s = t then 1 - c i else 0) + (if s = s₁ then c i else 0)
  else if h : ∃ s', sees r s' then (if s = h.choose then 1 else 0) else 0

omit [Fintype H] in
/-- Helper: the row of the token `t` as a combination of any rows `X s`. -/
private theorem sum_wts_see {E : Type*} [AddCommGroup E] [Module ℝ E] (sees : T → T → Prop)
    (t s₁ : T) (c : H → ℝ) (i : H) (X : T → E) :
    ∑ s, wts_see sees t s₁ c i t s • X s = X t + c i • (X s₁ - X t) := by
  simp only [wts_see, ite_true, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ]
  module

omit [Fintype H] in
/-- Helper: they are values of free attention weights. -/
private theorem isWeights_wts_see {sees : T → T → Prop} {t s₁ : T} (ht : sees t t)
    (hs1 : sees t s₁) (c : H → ℝ) : IsWeights sees (wts_see sees t s₁ c) := by
  classical
  intro i r
  by_cases hr : r = t
  · subst hr
    refine ⟨fun s hs => ?_, fun _ => ?_⟩
    · have h1 : s ≠ r := fun e => hs (e ▸ ht)
      have h2 : s ≠ s₁ := fun e => hs (e ▸ hs1)
      simp only [wts_see, ite_true, h1, h2, ite_false, add_zero]
    · have h := sum_wts_see sees r s₁ c i fun _ => (1 : ℝ)
      simpa only [smul_eq_mul, mul_one, sub_self, mul_zero, add_zero] using h
  · refine ⟨fun s hs => ?_, fun h => ?_⟩
    · by_cases h : ∃ s', sees r s'
      · have h1 : s ≠ h.choose := fun e => hs (e ▸ h.choose_spec)
        simp only [wts_see, hr, ite_false, h, dite_true, h1]
      · simp only [wts_see, hr, ite_false, h, dite_false]
    · simp only [wts_see, hr, ite_false, h, dite_true, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]

omit [Fintype H] in
/-- Helper: two of them differ at the token `t` only. -/
private theorem wts_congr_see (sees : T → T → Prop) (t s₁ : T) (c c' : H → ℝ) (i : H) {r : T}
    (hr : r ≠ t) : wts_see sees t s₁ c i r = wts_see sees t s₁ c' i r := by
  funext s
  simp only [wts_see, hr, ite_false]

omit [Fintype d] in
/-- Helper: the row `t` of the output at these weights. -/
private theorem headsOut_wts_see (sees : T → T → Prop) (t s₁ : T) (c : H → ℝ)
    (val : H → (d → ℝ) → d → ℝ) (v : Matrix T d ℝ) :
    headsOut val v (wts_see sees t s₁ c) t
      = ∑ i, (val i (v t) + c i • (val i (v s₁) - val i (v t))) :=
  Finset.sum_congr rfl fun i _ => sum_wts_see sees t s₁ c i fun s => val i (v s)

omit [Fintype d] in
/-- Helper: **the row `t` of the derivative at these weights,** as in the proof of Lemma 10, for any
direction `p`: `D val_i(a) + π (D val_i(b) - D val_i(a)) + π (1 - π) ṡ (val_i(b) - val_i(a))`. -/
private theorem headsDeriv_wts_see (sees : T → T → Prop) (t s₁ : T) (c : H → ℝ)
    (val : H → (d → ℝ) → d → ℝ) (sc : H → T → T → (d → ℝ) → (d → ℝ) → ℝ) (v p : Matrix T d ℝ) :
    headsDeriv val sc v (wts_see sees t s₁ c) p t
      = ∑ i, (fderiv ℝ (val i) (v t) (p t)
        + c i • (fderiv ℝ (val i) (v s₁) (p s₁) - fderiv ℝ (val i) (v t) (p t))
        + (c i * (1 - c i) * (scoreDir sc v p i t s₁ - scoreDir sc v p i t t))
          • (val i (v s₁) - val i (v t))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the mean of the changes of the scores
  have h1 : ∑ s, wts_see sees t s₁ c i t s * scoreDir sc v p i t s
      = scoreDir sc v p i t t + c i * (scoreDir sc v p i t s₁ - scoreDir sc v p i t t) :=
    sum_wts_see sees t s₁ c i fun s => scoreDir sc v p i t s
  simp only [h1, mul_smul, Finset.sum_add_distrib]
  rw [sum_wts_see sees t s₁ c i fun s => fderiv ℝ (val i) (v s) (p s),
    sum_wts_see sees t s₁ c i fun s => (scoreDir sc v p i t s - (scoreDir sc v p i t t
      + c i * (scoreDir sc v p i t s₁ - scoreDir sc v p i t t))) • val i (v s)]
  module

omit [Fintype d] in
/-- Helper: **Lemma 10 (What a layer sees) for a layer of heads.** At `π = 1` in the head `i` and
`π = 0` in all other heads the term with `π (1 - π)` vanishes, so the derivative of `val_i` along
`p_t` is zero. -/
private theorem heads_sees_see {sees : T → T → Prop} {t s₁ : T} (ht : sees t t) (h1 : s₁ ≠ t)
    (hs1 : sees t s₁) (val : H → (d → ℝ) → d → ℝ) (sc : H → T → T → (d → ℝ) → (d → ℝ) → ℝ)
    (v p : Matrix T d ℝ) (hp : ∀ t', t' ≠ t → p t' = 0)
    (h : ∀ π π' : H → T → T → ℝ, IsWeights sees π → IsWeights sees π' →
      headsDeriv val sc v π p t = headsDeriv val sc v π' p t) (i : H) :
    fderiv ℝ (val i) (v t) (p t) = 0 := by
  classical
  have h2 := h _ _ (isWeights_wts_see ht hs1 (Pi.single i 1)) (isWeights_wts_see ht hs1 0)
  rw [headsDeriv_wts_see, headsDeriv_wts_see, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i] at h2
  · simp only [Pi.single_eq_same, Pi.zero_apply, hp s₁ h1, map_zero, sub_self, mul_zero, zero_mul,
      zero_smul, one_smul, add_zero, zero_sub, add_neg_cancel] at h2
    exact neg_eq_zero.1 h2
  · intro j _ hj
    simp only [Pi.single_eq_of_ne hj, Pi.zero_apply, sub_self]
  · exact fun hi => absurd (Finset.mem_univ i) hi

omit [Fintype d] in
/-- Helper: **Lemma 11 (What a layer reaches) for a layer of heads:** the differences contain
`val_i(b) - val_i(a)` for all rows `b`, so their span contains
`val_i(b) - val_i(-b) = 2 val_i(b)`. -/
private theorem heads_reaches_see {sees : T → T → Prop} {t s₁ : T} (ht : sees t t) (h1 : s₁ ≠ t)
    (hs1 : sees t s₁) (val : H → (d → ℝ) → d → ℝ) (hodd : ∀ i b, val i (-b) = -val i b)
    (hspan : Submodule.span ℝ {r : d → ℝ | ∃ i b, r = val i b} = ⊤) (a : d → ℝ) :
    Submodule.span ℝ {r : d → ℝ | ∃ (v : Matrix T d ℝ) (π π' : H → T → T → ℝ), v t = a
      ∧ IsWeights sees π ∧ IsWeights sees π' ∧ (∀ i r, r ≠ t → π i r = π' i r)
      ∧ r = headsOut val v π t - headsOut val v π' t} = ⊤ := by
  classical
  have key : ∀ i b, val i b - val i a ∈ {r : d → ℝ | ∃ (v : Matrix T d ℝ)
      (π π' : H → T → T → ℝ), v t = a ∧ IsWeights sees π ∧ IsWeights sees π'
        ∧ (∀ i r, r ≠ t → π i r = π' i r) ∧ r = headsOut val v π t - headsOut val v π' t} := by
    intro i b
    -- the token `s₁` has the row `b`; the token `t` attends to it in the head `i` only
    obtain ⟨v, e1, e2⟩ : ∃ v : Matrix T d ℝ, v s₁ = b ∧ v t = a :=
      ⟨fun s => if s = s₁ then b else a, ite_eq_left rfl, ite_eq_right h1.symm⟩
    refine ⟨v, _, _, e2,
      isWeights_wts_see ht hs1 (Pi.single i 1), isWeights_wts_see ht hs1 0,
      fun j r hr => wts_congr_see sees t s₁ _ _ j hr, ?_⟩
    rw [headsOut_wts_see, headsOut_wts_see, ← Finset.sum_sub_distrib, Finset.sum_eq_single i, e1,
      e2]
    · simp only [Pi.single_eq_same, Pi.zero_apply, one_smul, zero_smul, add_zero,
        add_sub_cancel_left]
    · intro j _ hj
      simp only [Pi.single_eq_of_ne hj, Pi.zero_apply, sub_self]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  refine top_le_iff.1 (hspan ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨i, b, rfl⟩
  -- `2 val_i(b)` is a difference of two of these rows
  have h2 := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.sub_mem _
    (Submodule.subset_span (key i b)) (Submodule.subset_span (key i (-b))))
  have h3 : (1 / 2 : ℝ) • (val i b - val i a - (val i (-b) - val i a)) = val i b := by
    rw [hodd]
    module
  rw [h3] at h2
  exact h2

omit [DecidableEq T] in
/-- Helper: **the derivative of the attention weights** along a curve of scores: they move by
`π_rs (ṡ_rs - ∑_s' π_rs' ṡ_rs')`. (The proof is the one of `HyperLatent/Layers/HeadForm.lean`.) -/
private theorem hasDerivAt_attn_see {sees : T → T → Prop} [DecidableRel sees]
    {Z : ℝ → Matrix T T ℝ} {Z' : T → ℝ} {τ : ℝ} (r : T)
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
  have hpos : 0 < ∑ s', if sees r s' then Real.exp (Z τ r s') else 0 :=
    Finset.sum_pos' (fun s _ => by split_ifs <;> positivity)
      ⟨s, Finset.mem_univ s, by rw [ite_eq_left hrs]; positivity⟩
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

omit [Fintype H] [DecidableEq T] [Fintype d] in
/-- Helper: the attention weights of a layer are values of free attention weights. -/
private theorem isWeights_attn_see {sees : T → T → Prop} [DecidableRel sees]
    (Z : H → Matrix T T ℝ) : IsWeights sees fun i => Skips.attnWeights sees (Z i) := by
  refine fun i r => ⟨fun s hs => by simp [Skips.attnWeights, hs], fun ⟨s, hs⟩ => ?_⟩
  -- the numerators add up to the denominator, which is positive
  have hpos : 0 < ∑ s', if sees r s' then Real.exp (Z i r s') else 0 :=
    Finset.sum_pos' (fun s _ => by split_ifs <;> positivity)
      ⟨s, Finset.mem_univ s, by rw [ite_eq_left hs]; positivity⟩
  refine Eq.trans ?_ (div_self hpos.ne')
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Skips.attnWeights, Matrix.of_apply]
  split_ifs <;> simp

omit [DecidableEq T] in
/-- Helper: **the derivative of a layer of heads in its input** is `headsDeriv` at the attention
weights of the layer: "If the scores move by `ṡ_ts`, the weights move by
`π_ts (ṡ_ts - ∑_r π_tr ṡ_tr)`". -/
private theorem fderiv_heads_see {sees : T → T → Prop} [DecidableRel sees]
    {val : H → (d → ℝ) → d → ℝ} {sc : H → T → T → (d → ℝ) → (d → ℝ) → ℝ}
    (hval : ∀ i, AnalyticOnNhd ℝ (val i) Set.univ)
    (hsc : ∀ i r s, AnalyticOnNhd ℝ (fun x : (d → ℝ) × (d → ℝ) => sc i r s x.1 x.2) Set.univ)
    (v p : Matrix T d ℝ) :
    fderiv ℝ (fun v' : Matrix T d ℝ => headsOut val v' fun i => Skips.attnWeights sees
        (Matrix.of fun r s => sc i r s (v' r) (v' s))) v p
      = headsDeriv val sc v (fun i => Skips.attnWeights sees
        (Matrix.of fun r s => sc i r s (v r) (v s))) p := by
  -- the layer is analytic, so its derivative is the one along the line `v + τ p`
  have hv : ∀ r, AnalyticOnNhd ℝ (fun v' : Matrix T d ℝ => v' r) Set.univ := fun r =>
    analyticOnNhd_pi_iff.1 analyticOnNhd_id r
  have hX : ∀ i s, AnalyticOnNhd ℝ (fun v' : Matrix T d ℝ => val i (v' s)) Set.univ := fun i s =>
    (hval i).comp (hv s) (Set.mapsTo_univ _ _)
  have hS : ∀ i r s, AnalyticOnNhd ℝ (fun v' : Matrix T d ℝ => sc i r s (v' r) (v' s))
      Set.univ := fun i r s => (hsc i r s).comp ((hv r).prod (hv s)) (Set.mapsTo_univ _ _)
  have ha : AnalyticOnNhd ℝ (fun v' : Matrix T d ℝ => headsOut val v' fun i =>
      Skips.attnWeights sees (Matrix.of fun r s => sc i r s (v' r) (v' s))) Set.univ := by
    refine AnalyticOnNhd.pi fun r => ?_
    refine Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun s _ => ?_
    refine AnalyticOnNhd.smul ?_ (hX i s)
    have hZ : AnalyticOnNhd ℝ (fun v' : Matrix T d ℝ =>
        (Matrix.of fun r s => sc i r s (v' r) (v' s) : Matrix T T ℝ)) Set.univ :=
      AnalyticOnNhd.pi fun r => AnalyticOnNhd.pi fun s => hS i r s
    have hA := (Skips.analyticOnNhd_attnWeights sees).comp hZ (Set.mapsTo_univ _ _)
    exact analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hA r) s
  refine fderiv_eq_of_line_mlh (ha v (Set.mem_univ v)).differentiableAt ?_
  -- the rows, the values and the scores along the line
  have hr : ∀ r, HasDerivAt (fun τ : ℝ => (v + τ • p) r) (p r) 0 := fun r =>
    hasDerivAt_line_mlh (v r) (p r)
  have h0 : ∀ r, (v + (0 : ℝ) • p) r = v r := fun r => by rw [zero_smul, add_zero]
  have h1 : ∀ i s, HasDerivAt (fun τ : ℝ => val i ((v + τ • p) s))
      (fderiv ℝ (val i) (v s) (p s)) 0 := fun i s =>
    (hval i (v s) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hr s) (h0 s).symm
  have h2 : ∀ i r s, HasDerivAt (fun τ : ℝ => sc i r s ((v + τ • p) r) ((v + τ • p) s))
      (scoreDir sc v p i r s) 0 := fun i r s =>
    (hsc i r s (v r, v s) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) ((hr r).prodMk (hr s)) (Prod.ext (h0 r).symm (h0 s).symm)
  refine hasDerivAt_pi.2 fun r => ?_
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun s _ => ?_
  refine ((hasDerivAt_attn_see (sees := sees) (Z := fun τ => Matrix.of fun r s =>
    sc i r s ((v + τ • p) r) ((v + τ • p) s)) r (h2 i r) s).fun_smul (h1 i s)).congr_deriv ?_
  simp only [h0]

end Heads

/-! ### Layers of hidden units -/

section Units

variable {T d hid : Type} [Fintype hid]

/-- Helper: the matrix of the numbers `x` of the unit `j` at the token `t` and `0` of all others. -/
private noncomputable def unit_see (t : T) (j : hid) (x : ℝ) : Matrix T hid ℝ :=
  open Classical in Matrix.of fun r j' => if r = t ∧ j' = j then x else 0

omit [Fintype hid] in
/-- Helper: its entry at the token `t` and the unit `j`. -/
private theorem unit_same_see (t : T) (j : hid) (x : ℝ) : unit_see t j x t j = x := by
  simp only [unit_see, Matrix.of_apply, and_self, ite_true]

omit [Fintype hid] in
/-- Helper: its entries at the other units. -/
private theorem unit_ne_see (t : T) {j j' : hid} (h : j' ≠ j) (x : ℝ) :
    unit_see t j x t j' = 0 := by
  simp only [unit_see, Matrix.of_apply, h, and_false, ite_false]

omit [Fintype hid] in
/-- Helper: two of them differ at the token `t` only. -/
private theorem unit_row_see (t : T) (j : hid) (x : ℝ) {r : T} (h : r ≠ t) :
    unit_see t j x r = (0 : Matrix T hid ℝ) r := by
  funext j'
  simp only [unit_see, Matrix.of_apply, h, false_and, ite_false, Matrix.zero_apply]

/-- Helper: a row of the output, `∑_j ρ_j z'_j ω_j`. -/
private theorem unitsOut_row_see (ρ z' : Matrix T hid ℝ) (W : Matrix hid d ℝ) (t : T) :
    unitsOut ρ z' W t = ∑ j, (ρ t j * z' t j) • W j := by
  rw [unitsOut, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_eq_sum]
  rfl

/-- Helper: a row of the derivative, `∑_j (ρ'_j ż_j z'_j + ρ_j ż'_j) ω_j`. -/
private theorem unitsDeriv_row_see (ρ ρ' z' dz dz' : Matrix T hid ℝ) (W : Matrix hid d ℝ) (t : T) :
    unitsDeriv ρ ρ' z' dz dz' W t
      = ∑ j, (ρ' t j * dz t j * z' t j + ρ t j * dz' t j) • W j := by
  rw [unitsDeriv, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_eq_sum]
  rfl

/-- Helper: the difference of two sums over the units whose coefficients differ at one unit. -/
private theorem sub_sum_see (W : Matrix hid d ℝ) {f f' : hid → ℝ} {j : hid}
    (h : ∀ j', j' ≠ j → f j' = f' j') :
    ∑ j', f j' • W j' - ∑ j', f' j' • W j' = (f j - f' j) • W j := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j, sub_smul]
  · intro j' _ hj
    rw [h j' hj, sub_self]
  · exact fun hj => absurd (Finset.mem_univ j) hj

/-- Helper: **a number of one unit is seen:** if the sums are equal, so are the coefficients of a
unit with `ω_j ≠ 0`. -/
private theorem coeff_eq_see {W : Matrix hid d ℝ} {f f' : hid → ℝ} {j : hid} (hW : W j ≠ 0)
    (h : ∀ j', j' ≠ j → f j' = f' j') (hs : ∑ j', f j' • W j' = ∑ j', f' j' • W j') :
    f j = f' j :=
  sub_eq_zero.1 ((smul_eq_zero.1 ((sub_sum_see W h).symm.trans (sub_eq_zero.2 hs))).resolve_right
    hW)

/-- Helper: **Lemma 11 for a layer of hidden units:** a set with a multiple of every row `ω_j` spans
`ℝ^{1 × d}`, if the write has rank `d`. -/
private theorem span_rows_see [Fintype d] {W : Matrix hid d ℝ} (hW : W.rank = Fintype.card d)
    {S : Set (d → ℝ)} (h : ∀ j, ∃ c : ℝ, c ≠ 0 ∧ c • W j ∈ S) : Submodule.span ℝ S = ⊤ := by
  have h1 : Submodule.span ℝ (Set.range W.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank_eq_finrank_span_row, hW, Module.finrank_fintype_fun_eq_card])
  rw [eq_top_iff, ← h1, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, hc, hj⟩ := h j
  have h2 : W.row j = c⁻¹ • c • W j := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hj)

/-- Helper: **the derivative of a layer of hidden units in its input,** for the activation `σ` with
the derivative `σ'` and the values `z'_j = c + v e_j`: `c = 1` and `e_j = 0` without gates, `c = 0`
for a gated layer. -/
private theorem fderiv_units_see [Fintype T] [Fintype d] {σ σ' : ℝ → ℝ}
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hσ : ∀ z, HasDerivAt σ (σ' z) z) (G E : Matrix d hid ℝ)
    (c : ℝ) (W : Matrix hid d ℝ) (v p : Matrix T d ℝ) :
    fderiv ℝ (fun v' : Matrix T d ℝ => (Matrix.of fun r j =>
        σ ((v' * G) r j) * (c + (v' * E) r j) : Matrix T hid ℝ) * W) v p
      = unitsDeriv (Matrix.of fun r j => σ ((v * G) r j)) (Matrix.of fun r j => σ' ((v * G) r j))
        (Matrix.of fun r j => c + (v * E) r j) (p * G) (p * E) W := by
  have hz : ∀ (M : Matrix d hid ℝ) r j,
      AnalyticOnNhd ℝ (fun v' : Matrix T d ℝ => (v' * M) r j) Set.univ := fun M r j =>
    analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1
      (analyticOnNhd_mul_mlh analyticOnNhd_id (analyticOnNhd_const (v := M))) r) j
  have ha : AnalyticOnNhd ℝ (fun v' : Matrix T d ℝ => (Matrix.of fun r j =>
      σ ((v' * G) r j) * (c + (v' * E) r j) : Matrix T hid ℝ) * W) Set.univ :=
    analyticOnNhd_mul_mlh (AnalyticOnNhd.pi fun r => AnalyticOnNhd.pi fun j =>
      (hσa.comp (hz G r j) (Set.mapsTo_univ _ _)).mul (analyticOnNhd_const.add (hz E r j)))
      analyticOnNhd_const
  refine fderiv_eq_of_line_mlh (ha v (Set.mem_univ v)).differentiableAt ?_
  -- what the units read along the line `v + τ p`
  have hl : ∀ (M : Matrix d hid ℝ) r j,
      HasDerivAt (fun τ : ℝ => ((v + τ • p) * M) r j) ((p * M) r j) 0 := fun M r j => by
    have h := hasDerivAt_line_mlh ((v * M) r j) ((p * M) r j)
    simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply] using h
  have h0 : ∀ M : Matrix d hid ℝ, (v + (0 : ℝ) • p) * M = v * M := fun M => by
    rw [zero_smul, add_zero]
  have h1 : HasDerivAt (fun τ : ℝ => (Matrix.of fun r j =>
      σ (((v + τ • p) * G) r j) * (c + ((v + τ • p) * E) r j) : Matrix T hid ℝ))
      (Matrix.of fun r j => σ' ((v * G) r j) * (p * G) r j * (c + (v * E) r j)
        + σ ((v * G) r j) * (p * E) r j) 0 := by
    refine hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun j => ?_
    have h2 := (hσ ((v * G) r j)).comp_of_eq (0 : ℝ) (hl G r j) (by rw [h0])
    refine (h2.fun_mul ((hl E r j).const_add c)).congr_deriv ?_
    simp only [Function.comp_apply, h0, Matrix.of_apply]
  refine (hasDerivAt_mul_mlh h1 (hasDerivAt_const (0 : ℝ) W)).congr_deriv ?_
  rw [Matrix.mul_zero, add_zero]
  rfl

end Units

/-! ### Almost all weights and almost all inputs -/

section Generic

/-- Helper: a generic property holds almost everywhere, with the instances as arguments. -/
private theorem ae_see {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] {P : E → Prop} (h : Generically P)
    (_hB : BorelSpace E) (μ : Measure E) (_hμ : μ.IsAddHaarMeasure) : ∀ᵐ x ∂μ, P x :=
  h.ae μ

/-- Helper: a linear function that is not zero everywhere is not zero at generic points. -/
private theorem generic_linear_see {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (h_add : ∀ x y, f (x + y) = f x + f y)
    (h_smul : ∀ (c : ℝ) x, f (c • x) = c • f x) (h : ∃ x, f x ≠ 0) :
    Generically fun x => f x ≠ 0 :=
  let l : E →ₗ[ℝ] ℝ := { toFun := f, map_add' := h_add, map_smul' := h_smul }
  ⟨f, (LinearMap.toContinuousLinearMap l).analyticOnNhd _, h, fun _ hx => hx⟩

variable {T d hid : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype hid]

omit [DecidableEq d] in
/-- Helper: at generic inputs no number `z_tj = v_t g_j` is zero, if no column `g_j` is. -/
private theorem generic_read_see (t : T) {G : Matrix d hid ℝ} (hG : ∀ j, Gᵀ j ≠ 0) :
    Generically fun v : Matrix T d ℝ => ∀ j, (v * G) t j ≠ 0 := by
  classical
  refine Generically.all fun j => generic_linear_see (fun v : Matrix T d ℝ => (v * G) t j)
    (fun x y => by simp only [Matrix.add_mul, Matrix.add_apply])
    (fun c x => by simp only [Matrix.smul_mul, Matrix.smul_apply]) ?_
  -- the row `g_j^⊤` gives `‖g_j‖²`
  refine ⟨Matrix.of fun _ => Gᵀ j, fun h => hG j (dotProduct_self_eq_zero.1 ?_)⟩
  exact h

omit [DecidableEq d] in
/-- Helper: the same for one row. -/
private theorem generic_row_see {G : Matrix d hid ℝ} (hG : ∀ j, Gᵀ j ≠ 0) :
    Generically fun a : d → ℝ => ∀ j, (a ᵥ* G) j ≠ 0 := by
  refine Generically.all fun j => generic_linear_see (fun a : d → ℝ => (a ᵥ* G) j)
    (fun x y => by simp only [Matrix.add_vecMul, Pi.add_apply])
    (fun c x => by simp only [Matrix.smul_vecMul, Pi.smul_apply]) ?_
  exact ⟨Gᵀ j, fun h => hG j (dotProduct_self_eq_zero.1 h)⟩

/-- Helper: **the conditions on the read and the write of a layer of hidden units:** both have
rank `d`, no column `g_j` and no row `ω_j` is zero. -/
private structure UnitsRegular_see (G : Matrix d hid ℝ) (W : Matrix hid d ℝ) : Prop where
  rank_read : G.rank = Fintype.card d
  rank_write : W.rank = Fintype.card d
  read_ne : ∀ j, Gᵀ j ≠ 0
  write_ne : ∀ j, W j ≠ 0

/-- Helper: they hold for generic weights of a layer without gates. -/
private theorem generic_units_see (hd : 2 ≤ Fintype.card d)
    (h : Fintype.card d ≤ Fintype.card hid) :
    Generically fun q : Matrix d hid ℝ × Matrix hid d ℝ => UnitsRegular_see q.1 q.2 := by
  classical
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have g1 : Generically fun q : Matrix d hid ℝ × Matrix hid d ℝ =>
      (q.1)ᵀ.rank = Fintype.card d :=
    generically_rank_linear_mlf (E := Matrix d hid ℝ × Matrix hid d ℝ) h (fun q => (q.1)ᵀ)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨(Mᵀ, 0), rfl⟩
  have g2 : Generically fun q : Matrix d hid ℝ × Matrix hid d ℝ => q.2.rank = Fintype.card d :=
    generically_rank_linear_mlf (E := Matrix d hid ℝ × Matrix hid d ℝ) h (fun q => q.2)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨(0, M), rfl⟩
  have g3 : ∀ j, Generically fun q : Matrix d hid ℝ × Matrix hid d ℝ => q.1 i₀ j ≠ 0 := fun j =>
    generic_linear_see (fun q : Matrix d hid ℝ × Matrix hid d ℝ => q.1 i₀ j) (fun _ _ => rfl)
      (fun _ _ => rfl) ⟨(Matrix.of fun _ _ => 1, 0), one_ne_zero⟩
  have g4 : ∀ j, Generically fun q : Matrix d hid ℝ × Matrix hid d ℝ => q.2 j i₀ ≠ 0 := fun j =>
    generic_linear_see (fun q : Matrix d hid ℝ × Matrix hid d ℝ => q.2 j i₀) (fun _ _ => rfl)
      (fun _ _ => rfl) ⟨(0, Matrix.of fun _ _ => 1), one_ne_zero⟩
  refine (g1.and (g2.and ((Generically.all g3).and (Generically.all g4)))).mono ?_
  rintro q ⟨e1, e2, e3, e4⟩
  exact ⟨by rw [← Matrix.rank_transpose]; exact e1, e2, fun j h0 => e3 j (congrFun h0 i₀),
    fun j h0 => e4 j (congrFun h0 i₀)⟩

/-- Helper: they hold for generic weights of a gated layer, for the gates `g_j` and for the
values `e_j`. -/
private theorem generic_gated_see (hd : 2 ≤ Fintype.card d)
    (h : Fintype.card d ≤ Fintype.card hid) :
    Generically fun q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ =>
      UnitsRegular_see q.1.1 q.2 ∧ UnitsRegular_see q.1.2 q.2 := by
  let P := Matrix d hid ℝ
  let l₁ : (P × P) × Matrix hid d ℝ →ₗ[ℝ] P × Matrix hid d ℝ :=
    { toFun := fun q => (q.1.1, q.2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let l₂ : (P × P) × Matrix hid d ℝ →ₗ[ℝ] P × Matrix hid d ℝ :=
    { toFun := fun q => (q.1.2, q.2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact ((generic_units_see hd h).comp_linearMap (LinearMap.toContinuousLinearMap l₁)
      fun x => ⟨((x.1, 0), x.2), rfl⟩).and
    ((generic_units_see hd h).comp_linearMap (LinearMap.toContinuousLinearMap l₂)
      fun x => ⟨((0, x.1), x.2), rfl⟩)

end Generic

/-! ### Attention layers -/

section Attention

variable {T d H dh : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype dh]

omit [Fintype T] [Fintype H] in
/-- Helper: the scores of an attention layer are the numbers `sc_i(v_t, v_s)`. -/
private theorem posScores_see (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    (v : Matrix T d ℝ) (i : H) :
    Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (v * q.1.1 i) (v * q.1.2.1 i)
      = Matrix.of fun r s => attnScore K b q i r s (v r) (v s) := by
  ext r s
  simp only [Skips.posScores, Matrix.of_apply, attnScore, Matrix.mul_apply_eq_vecMul]

/-- Helper: **the output of an attention layer:** "Token `t` receives
`∑_i ∑_s π^i_ts val_i(v_s)`". -/
private theorem attention_out_see (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    (v : Matrix T d ℝ) :
    (attentionLayer d sees H dh K b).out q v = headsOut (attnVal q) v fun i =>
      Skips.attnWeights sees (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i)
        (v * q.1.1 i) (v * q.1.2.1 i)) := by
  funext t z
  show (attentionMap sees K b q.1 v * q.2) t z
    = (∑ i, ∑ s, Skips.attnWeights sees _ t s • attnVal q i (v s)) z
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the write of head `i` consists of the rows `(i, ·)`
  simp only [attentionMap, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, attnVal,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.vecMul_vecMul]
  simp only [Matrix.vecMul, dotProduct, headWrite, Matrix.submatrix_apply, id, Matrix.mul_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

omit [Fintype H] in
/-- Helper: the values are linear in the row, so they are their own derivative. -/
private theorem fderiv_attnVal_see
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    (i : H) (a p : d → ℝ) : fderiv ℝ (attnVal q i) a p = attnVal q i p := by
  refine fderiv_eq_of_line_mlh (f := attnVal q i) (analyticOnNhd_vecMul_mlh analyticOnNhd_id
    (analyticOnNhd_const (v := q.1.2.2 i * headWrite q.2 i)) a
    (Set.mem_univ a)).differentiableAt ?_
  simp only [attnVal, Matrix.add_vecMul, Matrix.smul_vecMul]
  exact hasDerivAt_line_mlh _ _

/-- Helper: **the conditions on the weights of an attention layer:** every `W_V,i` has independent
columns, every `W_O,i` independent rows, `B = [W_V,1 | … | W_V,H]` and the write have rank `d`. -/
private structure HeadsRegular_see (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)
    × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ) : Prop where
  rank_V : ∀ i, (q.1.2.2 i).rank = Fintype.card dh
  rank_O : ∀ i, (headWrite q.2 i).rank = Fintype.card dh
  rank_B : (Matrix.of fun a (p : H × dh) => q.1.2.2 p.1 a p.2 : Matrix d (H × dh) ℝ).rank
    = Fintype.card d
  rank_W : q.2.rank = Fintype.card d

/-- Helper: they hold for generic weights, in the scope `d_h ≤ d ≤ H d_h`. -/
private theorem generic_heads_see (h1 : Fintype.card dh ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    Generically fun q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
      × Matrix (H × dh) d ℝ => HeadsRegular_see q := by
  classical
  let E := ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ
  have h3 : Fintype.card d ≤ Fintype.card (H × dh) := by rwa [Fintype.card_prod]
  have g1 : ∀ i, Generically fun q : E => (q.1.2.2 i).rank = Fintype.card dh := fun i =>
    generically_rank_linear_mlf (E := E) h1 (fun q => q.1.2.2 i) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, fun _ => M), 0), rfl⟩
  have g2 : ∀ i, Generically fun q : E => (headWrite q.2 i)ᵀ.rank = Fintype.card dh := fun i =>
    generically_rank_linear_mlf (E := E) h1 (fun q => (headWrite q.2 i)ᵀ) (fun _ _ => rfl)
      (fun _ _ => rfl) fun M => ⟨(0, Matrix.of fun p k => M k p.2), rfl⟩
  have g3 : Generically fun q : E =>
      (Matrix.of fun (p : H × dh) a => q.1.2.2 p.1 a p.2).rank = Fintype.card d :=
    generically_rank_linear_mlf (E := E) h3 (fun q => Matrix.of fun (p : H × dh) a =>
      q.1.2.2 p.1 a p.2) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨((0, 0, fun i => Matrix.of fun a k => M (i, k) a), 0), rfl⟩
  have g4 : Generically fun q : E => q.2.rank = Fintype.card d :=
    generically_rank_linear_mlf (E := E) h3 (fun q => q.2) (fun _ _ => rfl) (fun _ _ => rfl)
      fun M => ⟨(0, M), rfl⟩
  refine ((Generically.all g1).and ((Generically.all g2).and (g3.and g4))).mono ?_
  rintro q ⟨e1, e2, e3, e4⟩
  exact ⟨e1, fun i => by rw [← Matrix.rank_transpose]; exact e2 i,
    by rw [← Matrix.rank_transpose]; exact e3, e4⟩

/-- Helper: "`p_t W_V,i W_O,i = 0`, so `p_t W_V,i = 0`". -/
private theorem HeadsRegular_see.val_sees {q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)
    × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ} (hq : HeadsRegular_see q) {p : d → ℝ}
    (h : ∀ i, attnVal q i p = 0) :
    p ᵥ* (Matrix.of fun a (x : H × dh) => q.1.2.2 x.1 a x.2 : Matrix d (H × dh) ℝ) = 0 := by
  classical
  funext x
  obtain ⟨N, hN⟩ := exists_right_inverse_mlh (hq.rank_O x.1)
  have h1 := congrArg (· ᵥ* N) (h x.1)
  simp only [attnVal, Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h1
  rw [Matrix.mul_assoc, hN, Matrix.mul_one] at h1
  exact congrFun h1 x.2

/-- Helper: "For a head `i` these span the row space of `W_O,i`, and the row spaces of all heads
together span `ℝ^{1 × d}`". -/
private theorem HeadsRegular_see.span_val {q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)
    × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ} (hq : HeadsRegular_see q) :
    Submodule.span ℝ {r : d → ℝ | ∃ i b, r = attnVal q i b} = ⊤ := by
  classical
  refine span_rows_see hq.rank_W fun ⟨i, k⟩ => ⟨1, one_ne_zero, i, ?_⟩
  -- the row `b` with `b W_V,i = e_k`
  obtain ⟨L, hL⟩ := exists_left_inverse_mlh (hq.rank_V i)
  refine ⟨L k, ?_⟩
  rw [one_smul, attnVal, ← Matrix.mul_apply_eq_vecMul, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  rfl

end Attention

/-! ### The matrix `W_DKV` -/

/-- Helper: a matrix with a left inverse has independent columns. -/
private theorem rank_of_left_inverse_see {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {L : Matrix n m ℝ} (h : L * A = 1) : A.rank = Fintype.card n :=
  Matrix.vecMul_surjective_iff_rank_eq_card.1
    (Matrix.vecMul_surjective_iff_exists_left_inverse.2 ⟨L, h⟩)

/-! ### Layers of hidden units, Lemmas 10 and 11 -/

section UnitKinds

variable {T d hid : Type} [Fintype d] [Fintype hid]

omit [Fintype hid] in
/-- Helper: `p_t g_j = 0` for all units `j` gives `p_t G = 0`. -/
private theorem read_zero_see {p : Matrix T d ℝ} {t : T} {G : Matrix d hid ℝ}
    (h : ∀ j, (p * G) t j = 0) : p t ᵥ* G = 0 := by
  rw [← Matrix.mul_apply_eq_vecMul]
  exact funext h

/-- Helper: SiLU is `z σ(z)`. -/
private theorem silu_eq_see (z : ℝ) : Skips.silu z = z * Real.sigmoid z := by
  rw [Skips.silu, Real.sigmoid_def, div_eq_mul_inv]

/-- Helper: the derivative `ϰ + z ϰ (1 - ϰ)` of SiLU, with `ϰ = σ(z)`. -/
private theorem siluDeriv_eq_see (z : ℝ) :
    Skips.siluDeriv z = Real.sigmoid z + z * Real.sigmoid z * (1 - Real.sigmoid z) := by
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  rw [Skips.siluDeriv, Real.sigmoid_def]
  field_simp
  ring

/-- Helper: a layer without gates in the common form of `fderiv_units_see`. -/
private theorem mlp_out_see (σ : ℝ → ℝ) (q : Matrix d hid ℝ × Matrix hid d ℝ) :
    (mlpLayer T d σ hid).out q = fun v => (Matrix.of fun r j =>
      σ ((v * q.1) r j) * (1 + (v * (0 : Matrix d hid ℝ)) r j) : Matrix T hid ℝ) * q.2 := by
  funext v
  simp only [Matrix.mul_zero, Matrix.zero_apply, add_zero, mul_one]
  rfl

/-- Helper: a gated layer in the common form of `fderiv_units_see`. -/
private theorem gated_out_see (σ : ℝ → ℝ)
    (q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ) :
    (gatedLayer T d σ hid).out q = fun v => (Matrix.of fun r j =>
      σ ((v * q.1.1) r j) * (0 + (v * q.1.2) r j) : Matrix T hid ℝ) * q.2 := by
  funext v
  simp only [zero_add]
  rfl

/-- Helper: the derivative of a layer without gates in its input. -/
private theorem fderiv_mlp_see [Fintype T] {σ σ' : ℝ → ℝ} (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (q : Matrix d hid ℝ × Matrix hid d ℝ) (v p : Matrix T d ℝ) :
    fderiv ℝ ((mlpLayer T d σ hid).out q) v p
      = unitsDeriv (Matrix.of fun r j => σ ((v * q.1) r j))
        (Matrix.of fun r j => σ' ((v * q.1) r j)) (onesMat T hid) (p * q.1) 0 q.2 := by
  rw [mlp_out_see]
  refine (fderiv_units_see hσa hσ q.1 0 1 q.2 v p).trans ?_
  simp only [Matrix.mul_zero, Matrix.zero_apply, add_zero]
  rfl

/-- Helper: the derivative of a gated layer in its input. -/
private theorem fderiv_gated_see [Fintype T] {σ σ' : ℝ → ℝ} (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ)
    (v p : Matrix T d ℝ) : fderiv ℝ ((gatedLayer T d σ hid).out q) v p
      = unitsDeriv (Matrix.of fun r j => σ ((v * q.1.1) r j))
        (Matrix.of fun r j => σ' ((v * q.1.1) r j)) (v * q.1.2) (p * q.1.1) (p * q.1.2) q.2 := by
  rw [gated_out_see]
  refine (fderiv_units_see hσa hσ q.1.1 q.1.2 0 q.2 v p).trans ?_
  simp only [zero_add]
  rfl

/-- Helper: **Lemma 10 for `tanh` layers.** -/
private theorem tanh_sees_see {G : Matrix d hid ℝ} {W : Matrix hid d ℝ} (hW : ∀ j, W j ≠ 0)
    (p : Matrix T d ℝ) (t : T) (hw : ∀ w w' : Matrix T hid ℝ,
      unitsDeriv w (rhoTanh' w) (onesMat T hid) (p * G) 0 W t
        = unitsDeriv w' (rhoTanh' w') (onesMat T hid) (p * G) 0 W t) : p t ᵥ* G = 0 := by
  refine read_zero_see fun j => ?_
  -- `ϰ_j = 1` and `ϰ_j = 0`
  have h1 := hw (unit_see t j 1) 0
  rw [unitsDeriv_row_see, unitsDeriv_row_see] at h1
  have h2 := coeff_eq_see (hW j) (fun j' hj => by
    simp only [rhoTanh', Matrix.of_apply, unit_ne_see t hj, Matrix.zero_apply]) h1
  simp only [rhoTanh', onesMat, Matrix.of_apply, unit_same_see, Matrix.zero_apply] at h2
  linear_combination -h2

/-- Helper: **Lemma 10 for GELU layers.** -/
private theorem gelu_sees_see {G : Matrix d hid ℝ} {W : Matrix hid d ℝ} (hW : ∀ j, W j ≠ 0)
    (v p : Matrix T d ℝ) (t : T) (hw : ∀ w w' : Matrix T hid ℝ × Matrix T hid ℝ,
      unitsDeriv (rhoGate (v * G) w.1) (rhoGelu' (v * G) w.1 w.2) (onesMat T hid) (p * G) 0 W t
        = unitsDeriv (rhoGate (v * G) w'.1) (rhoGelu' (v * G) w'.1 w'.2) (onesMat T hid) (p * G) 0
          W t) : p t ᵥ* G = 0 := by
  refine read_zero_see fun j => ?_
  -- `ϰ_j = 1` and `ϰ_j = 0`, with `ϰ'_j = 0`
  have h1 := hw (unit_see t j 1, 0) (0, 0)
  rw [unitsDeriv_row_see, unitsDeriv_row_see] at h1
  have h2 := coeff_eq_see (hW j) (fun j' hj => by
    simp only [rhoGelu', rhoGate, Matrix.of_apply, unit_ne_see t hj, Matrix.zero_apply]) h1
  simp only [rhoGelu', rhoGate, onesMat, Matrix.of_apply, unit_same_see, Matrix.zero_apply] at h2
  linear_combination h2

/-- Helper: **Lemma 10 for SwiGLU layers,** where all `z_j` and `z'_j` are not zero. -/
private theorem swiglu_sees_see {G E : Matrix d hid ℝ} {W : Matrix hid d ℝ} (hW : ∀ j, W j ≠ 0)
    (v p : Matrix T d ℝ) (t : T) (hG : ∀ j, (v * G) t j ≠ 0) (hE : ∀ j, (v * E) t j ≠ 0)
    (hw : ∀ w w' : Matrix T hid ℝ,
      unitsDeriv (rhoGate (v * G) w) (rhoSilu' (v * G) w) (v * E) (p * G) (p * E) W t
        = unitsDeriv (rhoGate (v * G) w') (rhoSilu' (v * G) w') (v * E) (p * G) (p * E) W t) :
    p t ᵥ* G = 0 := by
  refine read_zero_see fun j => ?_
  -- `ϰ_j = x` and `ϰ_j = 0`
  have key : ∀ x : ℝ, (x + (v * G) t j * x * (1 - x)) * (p * G) t j * (v * E) t j
      + (v * G) t j * x * (p * E) t j = 0 := by
    intro x
    have h1 := hw (unit_see t j x) 0
    rw [unitsDeriv_row_see, unitsDeriv_row_see] at h1
    have h2 := coeff_eq_see (hW j) (fun j' hj => by
      simp only [rhoSilu', rhoGate, Matrix.of_apply, unit_ne_see t hj, Matrix.zero_apply]) h1
    simp only [rhoSilu', rhoGate, Matrix.of_apply, unit_same_see, Matrix.zero_apply] at h2
    linear_combination h2
  -- the numbers `1` and `-1`
  have h3 : (v * G) t j * (v * E) t j * (p * G) t j = 0 := by
    linear_combination -(1 / 2 : ℝ) * key 1 - (1 / 2 : ℝ) * key (-1)
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (hG j) (hE j))

/-- Helper: **Lemma 10 for GeGLU layers,** where all `z_j` and `z'_j` are not zero. -/
private theorem geglu_sees_see {G E : Matrix d hid ℝ} {W : Matrix hid d ℝ} (hW : ∀ j, W j ≠ 0)
    (v p : Matrix T d ℝ) (t : T) (hG : ∀ j, (v * G) t j ≠ 0) (hE : ∀ j, (v * E) t j ≠ 0)
    (hw : ∀ w w' : Matrix T hid ℝ × Matrix T hid ℝ,
      unitsDeriv (rhoGate (v * G) w.1) (rhoGelu' (v * G) w.1 w.2) (v * E) (p * G) (p * E) W t
        = unitsDeriv (rhoGate (v * G) w'.1) (rhoGelu' (v * G) w'.1 w'.2) (v * E) (p * G) (p * E)
          W t) : p t ᵥ* G = 0 := by
  refine read_zero_see fun j => ?_
  -- `ϰ'_j = 1` and `ϰ'_j = 0`, with `ϰ_j = 0`
  have h1 := hw (0, unit_see t j 1) (0, 0)
  rw [unitsDeriv_row_see, unitsDeriv_row_see] at h1
  have h2 := coeff_eq_see (hW j) (fun j' hj => by
    simp only [rhoGelu', rhoGate, Matrix.of_apply, unit_ne_see t hj, Matrix.zero_apply]) h1
  simp only [rhoGelu', rhoGate, Matrix.of_apply, unit_same_see, Matrix.zero_apply] at h2
  have h3 : (v * G) t j * (v * E) t j * (p * G) t j = 0 := by
    linear_combination h2
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (hG j) (hE j))

end UnitKinds

namespace LayerKind

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

section Forms

omit [DecidableEq T] in
/-- Helper: an attention layer in the form of `fderiv_heads_see`. -/
private theorem attention_eq_see {d H dh : Type} [Fintype d] [Fintype H] [Fintype dh]
    (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ) :
    (attentionLayer d sees H dh K b).out q = fun v => headsOut (attnVal q) v fun i =>
      Skips.attnWeights sees (Matrix.of fun r s => attnScore K b q i r s (v r) (v s)) := by
  funext v
  simp only [← posScores_see]
  exact attention_out_see sees K b q v

variable {d H dh dc dq dR : Type} [Fintype d] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq]
  [Fintype dR]

omit [DecidableEq T] [Fintype T] [Fintype H] in
/-- Helper: the scores of latent attention as a matrix. -/
private theorem mlaScores_see (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization)
    (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) (i : H) :
    mlaScores K ν ν' q.1 v i
      = Matrix.of fun r s => mlaScore ν ν' (K r s) i q (v r) (v s) := by
  ext r s
  exact mlaScores_apply K ν ν' q v i r s

omit [DecidableEq T] in
/-- Helper: a layer of latent attention in the form of `fderiv_heads_see`. -/
private theorem mla_eq_see (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν ν' : Normalization) (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) :
    (mlaSpec d sees H dh dc dq dR K ν ν').out q = fun v => headsOut (fun i => mlaVal ν i q) v
      fun i => Skips.attnWeights sees
        (Matrix.of fun r s => mlaScore ν ν' (K r s) i q (v r) (v s)) :=
  funext fun v => funext fun t => mlaLayer_apply sees K ν ν' q v t

omit [DecidableEq T] [Fintype T] [Fintype H] in
/-- Helper: the scores of latent attention without query compression as a matrix. -/
private theorem directScores_see (K : T → T → Matrix dR dR ℝ) (ν : Normalization)
    (q : DirectIn d H dh dc dR × Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) (i : H) :
    directScores K ν q.1 v i = Matrix.of fun r s => directScore ν (K r s) i q (v r) (v s) := by
  ext r s
  exact directScores_apply K ν q v i r s

omit [DecidableEq T] in
/-- Helper: a layer without query compression in the form of `fderiv_heads_see`. -/
private theorem direct_eq_see (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization)
    (q : DirectIn d H dh dc dR × Matrix (H × dh) d ℝ) :
    (directSpec d sees H dh dc dR K ν).out q = fun v => headsOut (fun i => directVal ν i q) v
      fun i => Skips.attnWeights sees
        (Matrix.of fun r s => directScore ν (K r s) i q (v r) (v s)) :=
  funext fun v => funext fun t => directSpec_out_apply sees K ν q v t

omit [DecidableEq T] in
/-- Helper: the derivative of an attention layer in its input. -/
private theorem fderiv_attention_see (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    (v p : Matrix T d ℝ) : fderiv ℝ ((attentionLayer d sees H dh K b).out q) v p
      = headsDeriv (attnVal q) (attnScore K b q) v (fun i => Skips.attnWeights sees
        (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (v * q.1.1 i)
          (v * q.1.2.1 i))) p := by
  simp only [posScores_see]
  rw [attention_eq_see]
  refine fderiv_heads_see (fun i => ?_) (fun i r s => ?_) v p
  · exact analyticOnNhd_vecMul_mlh analyticOnNhd_id analyticOnNhd_const
  · exact (analyticOnNhd_const.mul (analyticOnNhd_dotProduct_mlh
      (analyticOnNhd_vecMul_mlh analyticOnNhd_fst analyticOnNhd_const)
      (analyticOnNhd_mulVec_mlh analyticOnNhd_const
        (analyticOnNhd_vecMul_mlh analyticOnNhd_snd analyticOnNhd_const)))).add
      analyticOnNhd_const

omit [DecidableEq T] in
/-- Helper: the output of a layer of latent attention at its attention weights. -/
private theorem mla_out_see (sees : T → T → Prop) [DecidableRel sees] (K : T → T → Matrix dR dR ℝ)
    (ν ν' : Normalization) (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) :
    (mlaSpec d sees H dh dc dq dR K ν ν').out q v = headsOut (fun i => mlaVal ν i q) v
      fun i => Skips.attnWeights sees (mlaScores K ν ν' q.1 v i) := by
  simp only [mlaScores_see]
  exact congrFun (mla_eq_see sees K ν ν' q) v

omit [DecidableEq T] in
/-- Helper: the output of a layer without query compression at its attention weights. -/
private theorem direct_out_see (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν : Normalization)
    (q : DirectIn d H dh dc dR × Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) :
    (directSpec d sees H dh dc dR K ν).out q v = headsOut (fun i => directVal ν i q) v
      fun i => Skips.attnWeights sees (directScores K ν q.1 v i) := by
  simp only [directScores_see]
  exact congrFun (direct_eq_see sees K ν q) v

omit [DecidableEq T] in
/-- Helper: the derivative of a layer of latent attention in its input. -/
private theorem fderiv_mla_see (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos)
    (q : MlaIn d H dh dc dq dR × Matrix (H × dh) d ℝ) (v p : Matrix T d ℝ) :
    fderiv ℝ ((mlaSpec d sees H dh dc dq dR K ν ν').out q) v p
      = headsDeriv (fun i => mlaVal ν i q) (fun i r s => mlaScore ν ν' (K r s) i q) v
        (fun i => Skips.attnWeights sees (mlaScores K ν ν' q.1 v i)) p := by
  simp only [mlaScores_see]
  rw [mla_eq_see]
  exact fderiv_heads_see (fun i => analyticOnNhd_mlaVal hν i analyticOnNhd_const analyticOnNhd_id)
    (fun i r s => analyticOnNhd_mlaScore hν hν' (K r s) i analyticOnNhd_const analyticOnNhd_fst
      analyticOnNhd_snd) v p

omit [DecidableEq T] in
/-- Helper: the derivative of a layer without query compression in its input. -/
private theorem fderiv_direct_see (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {ν : Normalization} (hν : ν.Pos)
    (q : DirectIn d H dh dc dR × Matrix (H × dh) d ℝ) (v p : Matrix T d ℝ) :
    fderiv ℝ ((directSpec d sees H dh dc dR K ν).out q) v p
      = headsDeriv (fun i => directVal ν i q) (fun i r s => directScore ν (K r s) i q) v
        (fun i => Skips.attnWeights sees (directScores K ν q.1 v i)) p := by
  simp only [directScores_see]
  rw [direct_eq_see]
  exact fderiv_heads_see
    (fun i => analyticOnNhd_directVal hν i analyticOnNhd_const analyticOnNhd_id)
    (fun i r s => analyticOnNhd_directScore hν (K r s) i analyticOnNhd_const analyticOnNhd_fst
      analyticOnNhd_snd) v p

omit [Fintype T] [DecidableEq T] in
/-- Helper: the values of all heads of a layer without query compression span `ℝ^d`: they are those
of latent attention with `W_DQ = 1`. -/
private theorem direct_span_see [DecidableEq d] [DecidableEq dh] [DecidableEq dc] [DecidableEq dR]
    {ν : Normalization} (hν : ν.Pos) {q : DirectIn d H dh dc dR × Matrix (H × dh) d ℝ}
    (hq : MlaRegular (withDQ 1 q)) (hW : q.2.rank = Fintype.card d) :
    Submodule.span ℝ {r : d → ℝ | ∃ i b, r = directVal ν i q b} = ⊤ := by
  have h1 : ∀ i b, directVal ν i q b = mlaVal ν i (withDQ 1 q) b := fun _ _ => rfl
  simp only [h1]
  exact hq.span_val hν hW

end Forms

omit [DecidableEq T] in
/-- Helper: the rank of `B` at generic weights. -/
private theorem generic_rank_see (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T)
    (h : κ.Scope d t) :
    Generically fun q : (κ.spec d).Wt => (κ.seesMatrix d q).rank = κ.seesRank d := by
  cases κ with
  | attention sees H dh K b Rot =>
    obtain ⟨h1, h2, _⟩ := h
    exact (generic_heads_see h1 h2).mono fun q hq => hq.rank_B
  | tanh hid => exact (generic_units_see hd h).mono fun q hq => hq.rank_read
  | gelu hid => exact (generic_units_see hd h).mono fun q hq => hq.rank_read
  | swiglu hid => exact (generic_gated_see hd h).mono fun q hq => hq.1.rank_read
  | geglu hid => exact (generic_gated_see hd h).mono fun q hq => hq.1.rank_read
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h2, h3, _, h5, h6, h7, h8, _⟩ := h
    refine (generically_mlaRegular h2 h3 h5 h6 h7 h8).mono fun q hq => ?_
    obtain ⟨L, _, hL, _⟩ := hq.1.exists_left_inverses
    exact rank_of_left_inverse_see (A := q.1.DKV) hL
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h2, _, h7, h8, _⟩ := h
    refine (generically_directRegular h2 h7 h8).mono fun q hq => ?_
    obtain ⟨L, _, hL, _⟩ := hq.1.exists_left_inverses
    exact rank_of_left_inverse_see (A := q.1.DKV) hL

/-- Helper: **Lemma 10 at generic weights and generic inputs.** -/
private theorem generic_sees_see (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T)
    (h : κ.Scope d t) :
    Generically fun q : (κ.spec d).Wt => Generically fun v : Matrix T d ℝ =>
      ∀ p : Matrix T d ℝ, (∀ t', t' ≠ t → p t' = 0) →
        (∀ w w', κ.IsFree w → κ.IsFree w' →
          κ.freeDeriv d q v w p t = κ.freeDeriv d q v w' p t) → p t ᵥ* κ.seesMatrix d q = 0 := by
  cases κ with
  | attention sees H dh K b Rot =>
    obtain ⟨h1, h2, ⟨ht, s₁, _, hs1, _, hsees1, _⟩, _⟩ := h
    refine (generic_heads_see h1 h2).mono fun q hq => Generically.of_forall fun v p hp hw => ?_
    -- `D val_i(v_t)[p_t] = val_i(p_t) = 0` for all heads
    exact hq.val_sees fun i => (fderiv_attnVal_see q i (v t) (p t)).symm.trans
      (heads_sees_see ht hs1 hsees1 (attnVal q) (attnScore K b q) v p hp hw i)
  | tanh hid =>
    exact (generic_units_see hd h).mono fun q hq => Generically.of_forall fun v p _ hw =>
      tanh_sees_see hq.write_ne p t fun w w' => hw w w' trivial trivial
  | gelu hid =>
    exact (generic_units_see hd h).mono fun q hq => Generically.of_forall fun v p _ hw =>
      gelu_sees_see hq.write_ne v p t fun w w' => hw w w' trivial trivial
  | swiglu hid =>
    exact (generic_gated_see hd h).mono fun q hq =>
      ((generic_read_see t hq.1.read_ne).and (generic_read_see t hq.2.read_ne)).mono
        fun v hv p _ hw => swiglu_sees_see hq.1.write_ne v p t hv.1 hv.2
          fun w w' => hw w w' trivial trivial
  | geglu hid =>
    exact (generic_gated_see hd h).mono fun q hq =>
      ((generic_read_see t hq.1.read_ne).and (generic_read_see t hq.2.read_ne)).mono
        fun v hv p _ hw => geglu_sees_see hq.1.write_ne v p t hv.1 hv.2
          fun w w' => hw w w' trivial trivial
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h2, h3, _, h5, h6, h7, h8, hν, _, ⟨ht, s₁, _, hs1, _, hsees1, _⟩, _⟩ := h
    refine (generically_mlaRegular h2 h3 h5 h6 h7 h8).mono fun q hq =>
      Generically.of_forall fun v p hp hw => ?_
    -- `Dν(a P)[p_t P] V_i = 0` for all heads
    exact hq.1.val_sees hν (v t) (p t) fun i => heads_sees_see ht hs1 hsees1
      (fun i => mlaVal ν i q) (fun i r s => mlaScore ν ν' (K r s) i q) v p hp hw i
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h2, _, h7, h8, hν, ⟨ht, s₁, _, hs1, _, hsees1, _⟩, _⟩ := h
    refine (generically_directRegular h2 h7 h8).mono fun q hq =>
      Generically.of_forall fun v p hp hw => ?_
    exact hq.1.val_sees hν (v t) (p t) fun i => heads_sees_see ht hs1 hsees1
      (fun i => directVal ν i q) (fun i r s => directScore ν (K r s) i q) v p hp hw i

/-- Helper: **Lemma 11 at generic weights and generic rows `v_t`.** -/
private theorem generic_reaches_see (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T)
    (h : κ.Scope d t) :
    Generically fun q : (κ.spec d).Wt => Generically fun a : d → ℝ =>
      Submodule.span ℝ {r : d → ℝ | ∃ (v : Matrix T d ℝ) (w w' : κ.Num),
        v t = a ∧ κ.IsFree w ∧ κ.IsFree w' ∧ AgreeOff t κ w w'
          ∧ r = κ.freeOut d q v w t - κ.freeOut d q v w' t} = ⊤ := by
  cases κ with
  | attention sees H dh K b Rot =>
    obtain ⟨h1, h2, ⟨ht, s₁, _, hs1, _, hsees1, _⟩, _⟩ := h
    exact (generic_heads_see h1 h2).mono fun q hq => Generically.of_forall fun a =>
      heads_reaches_see ht hs1 hsees1 (attnVal q) (fun i b => Matrix.neg_vecMul _ _) hq.span_val a
  | tanh hid =>
    refine (generic_units_see hd h).mono fun q hq => Generically.of_forall fun a => ?_
    -- `ϰ_j = 1` and `ϰ_j = 0`
    refine span_rows_see hq.rank_write fun j => ⟨1, one_ne_zero, Matrix.of fun _ => a,
      unit_see t j 1, (0 : Matrix T hid ℝ), rfl, trivial, trivial,
      fun r hr => unit_row_see t j 1 hr, ?_⟩
    refine Eq.trans ?_ (congrArg₂ (· - ·) (unitsOut_row_see _ _ _ t)
      (unitsOut_row_see _ _ _ t)).symm
    refine Eq.trans ?_ (sub_sum_see q.2 (j := j) fun j' hj => ?_).symm
    · simp only [onesMat, Matrix.of_apply, unit_same_see, Matrix.zero_apply, mul_one, sub_zero]
    · simp only [unit_ne_see t hj, Matrix.zero_apply]
  | gelu hid =>
    refine (generic_units_see hd h).mono fun q hq => (generic_row_see hq.read_ne).mono
      fun a ha => ?_
    refine span_rows_see hq.rank_write fun j => ⟨(a ᵥ* q.1) j, ha j, Matrix.of fun _ => a,
      (unit_see t j 1, (0 : Matrix T hid ℝ)), ((0 : Matrix T hid ℝ), (0 : Matrix T hid ℝ)), rfl,
      trivial, trivial, fun r hr => ⟨unit_row_see t j 1 hr, rfl⟩, ?_⟩
    refine Eq.trans ?_ (congrArg₂ (· - ·) (unitsOut_row_see _ _ _ t)
      (unitsOut_row_see _ _ _ t)).symm
    refine Eq.trans ?_ (sub_sum_see q.2 (j := j) fun j' hj => ?_).symm
    · simp only [rhoGate, onesMat, Matrix.of_apply, unit_same_see, Matrix.zero_apply, mul_one,
        mul_zero, sub_zero]
      rfl
    · simp only [rhoGate, Matrix.of_apply, unit_ne_see t hj, Matrix.zero_apply]
  | swiglu hid =>
    refine (generic_gated_see hd h).mono fun q hq =>
      ((generic_row_see hq.1.read_ne).and (generic_row_see hq.2.read_ne)).mono fun a ha => ?_
    refine span_rows_see hq.1.rank_write fun j => ⟨(a ᵥ* q.1.1) j * (a ᵥ* q.1.2) j,
      mul_ne_zero (ha.1 j) (ha.2 j), Matrix.of fun _ => a, unit_see t j 1, (0 : Matrix T hid ℝ),
      rfl, trivial, trivial, fun r hr => unit_row_see t j 1 hr, ?_⟩
    refine Eq.trans ?_ (congrArg₂ (· - ·) (unitsOut_row_see _ _ _ t)
      (unitsOut_row_see _ _ _ t)).symm
    refine Eq.trans ?_ (sub_sum_see q.2 (j := j) fun j' hj => ?_).symm
    · simp only [rhoGate, Matrix.of_apply, unit_same_see, Matrix.zero_apply, mul_one, mul_zero,
        zero_mul, sub_zero]
      rfl
    · simp only [rhoGate, Matrix.of_apply, unit_ne_see t hj, Matrix.zero_apply]
  | geglu hid =>
    refine (generic_gated_see hd h).mono fun q hq =>
      ((generic_row_see hq.1.read_ne).and (generic_row_see hq.2.read_ne)).mono fun a ha => ?_
    refine span_rows_see hq.1.rank_write fun j => ⟨(a ᵥ* q.1.1) j * (a ᵥ* q.1.2) j,
      mul_ne_zero (ha.1 j) (ha.2 j), Matrix.of fun _ => a, (unit_see t j 1, (0 : Matrix T hid ℝ)),
      ((0 : Matrix T hid ℝ), (0 : Matrix T hid ℝ)), rfl, trivial, trivial,
      fun r hr => ⟨unit_row_see t j 1 hr, rfl⟩, ?_⟩
    refine Eq.trans ?_ (congrArg₂ (· - ·) (unitsOut_row_see _ _ _ t)
      (unitsOut_row_see _ _ _ t)).symm
    refine Eq.trans ?_ (sub_sum_see q.2 (j := j) fun j' hj => ?_).symm
    · simp only [rhoGate, Matrix.of_apply, unit_same_see, Matrix.zero_apply, mul_one, mul_zero,
        zero_mul, sub_zero]
      rfl
    · simp only [rhoGate, Matrix.of_apply, unit_ne_see t hj, Matrix.zero_apply]
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h2, h3, _, h5, h6, h7, h8, hν, _, ⟨ht, s₁, _, hs1, _, hsees1, _⟩, _⟩ := h
    exact (generically_mlaRegular h2 h3 h5 h6 h7 h8).mono fun q hq =>
      Generically.of_forall fun a => heads_reaches_see ht hs1 hsees1 (fun i => mlaVal ν i q)
        (fun i b => mlaVal_neg ν i q b) (hq.1.span_val hν hq.2) a
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h2, _, h7, h8, hν, ⟨ht, s₁, _, hs1, _, hsees1, _⟩, _⟩ := h
    exact (generically_directRegular h2 h7 h8).mono fun q hq =>
      Generically.of_forall fun a => heads_reaches_see ht hs1 hsees1 (fun i => directVal ν i q)
        (fun i b => directVal_neg ν i q b) (direct_span_see hν hq.1 hq.2) a

/-! ### The seven statements -/

omit [DecidableEq T] [DecidableEq d] in
/-- The numbers of the layer are values of the free numbers. -/
theorem isFree_num (κ : LayerKind T) (q : (κ.spec d).Wt) (v : Matrix T d ℝ) :
    κ.IsFree (κ.num d q v) := by
  cases κ with
  | attention sees H dh K b Rot => exact isWeights_attn_see _
  | tanh hid => trivial
  | gelu hid => trivial
  | swiglu hid => trivial
  | geglu hid => trivial
  | mla sees H dh dc dq dR K Rot ν ν' => exact isWeights_attn_see _
  | mlaDirect sees H dh dc dR K Rot ν => exact isWeights_attn_see _

omit [DecidableEq T] [DecidableEq d] in
/-- **`𝓛(v; w)` at the numbers of the layer is its output.** -/
theorem out_eq_freeOut (κ : LayerKind T) (q : (κ.spec d).Wt) (v : Matrix T d ℝ) :
    (κ.spec d).out q v = κ.freeOut d q v (κ.num d q v) := by
  cases κ with
  | attention sees H dh K b Rot => exact attention_out_see sees K b q v
  | tanh hid =>
    refine congrArg (· * q.2) (Matrix.ext fun r j => ?_)
    exact (mul_one _).symm
  | gelu hid =>
    refine congrArg (· * q.2) (Matrix.ext fun r j => ?_)
    exact (mul_one _).symm
  | swiglu hid =>
    refine congrArg (· * q.2) (Matrix.ext fun r j => ?_)
    exact congrArg (· * (v * q.1.2) r j) (silu_eq_see _)
  | geglu hid => rfl
  | mla sees H dh dc dq dR K Rot ν ν' => exact mla_out_see sees K ν ν' q v
  | mlaDirect sees H dh dc dR K Rot ν => exact direct_out_see sees K ν q v

omit [DecidableEq T] [DecidableEq d] in
/-- **`D𝓛(v; w)[p]` at the numbers of the layer is the derivative of the layer** in its input `v`
along `p`. -/
theorem fderiv_out_eq_freeDeriv (κ : LayerKind T) (t : T) (h : κ.Scope d t) (q : (κ.spec d).Wt)
    (v p : Matrix T d ℝ) :
    fderiv ℝ ((κ.spec d).out q) v p = κ.freeDeriv d q v (κ.num d q v) p := by
  cases κ with
  | attention sees H dh K b Rot => exact fderiv_attention_see sees K b q v p
  | tanh hid => exact fderiv_mlp_see Skips.analyticOnNhd_tanh Skips.hasDerivAt_tanh q v p
  | gelu hid => exact fderiv_mlp_see Skips.analyticOnNhd_gelu Skips.hasDerivAt_gelu q v p
  | swiglu hid =>
    refine (fderiv_gated_see Skips.analyticOnNhd_silu Skips.hasDerivAt_silu q v p).trans ?_
    simp only [silu_eq_see, siluDeriv_eq_see]
    rfl
  | geglu hid => exact fderiv_gated_see Skips.analyticOnNhd_gelu Skips.hasDerivAt_gelu q v p
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨_, _, _, _, _, _, _, hν, hν', _⟩ := h
    exact fderiv_mla_see sees K hν hν' q v p
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨_, _, _, _, hν, _⟩ := h
    exact fderiv_direct_see sees K hν q v p

omit [DecidableEq T] in
/-- **The rank of `B`:** "For almost all weights `B` has rank `d` or, for MLA, `d_c`". -/
theorem ae_rank_seesMatrix (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T) (h : κ.Scope d t)
    [MeasurableSpace (κ.spec d).Wt] [BorelSpace (κ.spec d).Wt] (μ : Measure (κ.spec d).Wt)
    [μ.IsAddHaarMeasure] : ∀ᵐ q ∂μ, (κ.seesMatrix d q).rank = κ.seesRank d := by
  exact ae_see (generic_rank_see κ hd t h) ‹_› μ ‹_›

/-- **Lemma 10 (What a layer sees).** -/
theorem ae_sees (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T) (h : κ.Scope d t)
    [MeasurableSpace (κ.spec d).Wt] [BorelSpace (κ.spec d).Wt] (μ : Measure (κ.spec d).Wt)
    [μ.IsAddHaarMeasure] (μ' : Measure (Matrix T d ℝ)) [μ'.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ, ∀ᵐ v ∂μ', ∀ p : Matrix T d ℝ, (∀ t', t' ≠ t → p t' = 0) →
      (∀ w w', κ.IsFree w → κ.IsFree w' → κ.freeDeriv d q v w p t = κ.freeDeriv d q v w' p t) →
        p t ᵥ* κ.seesMatrix d q = 0 := by
  exact (ae_see (generic_sees_see κ hd t h) ‹_› μ ‹_›).mono fun q hq =>
    ae_see hq (inferInstanceAs (BorelSpace (T → d → ℝ))) μ' ‹_›

/-- **Lemma 11 (What a layer reaches),** the differences. -/
theorem ae_reaches (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T) (h : κ.Scope d t)
    [MeasurableSpace (κ.spec d).Wt] [BorelSpace (κ.spec d).Wt] (μ : Measure (κ.spec d).Wt)
    [μ.IsAddHaarMeasure] (μ' : Measure (d → ℝ)) [μ'.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ, ∀ᵐ a ∂μ', Submodule.span ℝ {r : d → ℝ | ∃ (v : Matrix T d ℝ) (w w' : κ.Num),
      v t = a ∧ κ.IsFree w ∧ κ.IsFree w' ∧ AgreeOff t κ w w'
        ∧ r = κ.freeOut d q v w t - κ.freeOut d q v w' t} = ⊤ := by
  exact (ae_see (generic_reaches_see κ hd t h) ‹_› μ ‹_›).mono fun q hq =>
    ae_see hq inferInstance μ' ‹_›

/-- **Lemma 11, the last sentence:** "So the rows `𝓛(v; w)_t` span `ℝ^{1 × d}` as well." -/
theorem ae_reaches_rows (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T) (h : κ.Scope d t)
    [MeasurableSpace (κ.spec d).Wt] [BorelSpace (κ.spec d).Wt] (μ : Measure (κ.spec d).Wt)
    [μ.IsAddHaarMeasure] (μ' : Measure (d → ℝ)) [μ'.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ, ∀ᵐ a ∂μ', Submodule.span ℝ {r : d → ℝ | ∃ (v : Matrix T d ℝ) (w : κ.Num),
      v t = a ∧ κ.IsFree w ∧ r = κ.freeOut d q v w t} = ⊤ := by
  refine (ae_reaches κ hd t h μ μ').mono fun q hq => hq.mono fun a ha => ?_
  -- the differences are differences of these rows
  refine top_le_iff.1 (ha ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨v, w, w', hv, hw, hw', _, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨v, w, hv, hw, rfl⟩)
    (Submodule.subset_span ⟨v, w', hv, hw', rfl⟩)

end LayerKind

end HyperLatent
