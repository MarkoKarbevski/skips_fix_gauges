import SkipsLean.OneHot.Defs
import SkipsLean.Lossless.Theorem
import SkipsLean.Network.Attention
import SkipsLean.ResidualZero.Defs

/-!
# One-hot inputs: the remarks of the appendix

Paper (extended abstract): Appendix G.2, "One-hot inputs", the remarks around the theorem.

* "With identity skips one-hot inputs thus change nothing, and as the proof of [the proposition 'No
  lossless reduction goes further'] uses one batch only, the reductions of Appendix B are optimal
  for these networks as well." `noFurtherReduction_oneHot` is the proposition for functions on the
  sequences of words, with the functional dimension on one-hot inputs, and
  `noFurtherReduction_oneHot_zero` the one for RMSNorm with `ε = 0`.
* "MLP layers before the first attention layer act on each token alone. On one-hot inputs they only
  replace the table `E` by another table, which the first attention layer could read directly. So
  all their parameters are redundant." `exists_table_eq_suffix`.
* "Store the rows `χ(e)` in the table in the place of the word vectors `e`, and delete the
  normalization in front of the first layer. Then every invertible change of basis `G` between the
  table and the first read preserves the function, and `G = W_V` turns the value matrix of the first
  layer into the identity." `evalTable`, `eval_oneHot_eq_evalTable`, `evalTable_mul`,
  `ae_exists_evalTable_columns_eq_one`,
  `ae_exists_evalTable_value_eq_one`.
* "For `n_vocab ≥ d(d+1)/2` and almost all tables, only the orthogonal matrices solve them", "For
  `n_vocab < d(d+1)/2` and almost all tables, the solutions near the identity have dimension
  `d² - n_vocab`": the equations `‖χ(e) G‖ = ‖χ(e)‖` for all words. `ae_orthogonal_of_norm_eq`,
  `ae_surjective_normDeriv`.
* "With exactly `d_model` words, […] part (ii) can fail. With one head and without skips, every row
  of `h_1` is a weighted average of the same `d_model` rows, so for almost all weights all rows `h`
  of `h_1` satisfy `h w = 1` for one column `w`. For small `τ > 0`, every `M` with
  `M Mᵀ = I - τ w wᵀ` then satisfies the condition with `G = c M` and `c⁻² = 1 + τ/(d_model ε)`."
  `rmsRow_smul_vecMul_of_dotProduct_eq_one`, `ae_exists_dotProduct_eq_one`,
  `ae_exists_not_orthogonal`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### The reductions are optimal on one-hot inputs -/

section Optimal

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

/-- **Lossless parameter reduction on one-hot inputs:** for almost all weights `θ` some weights with
the values `c` at the entries in `I` compute the same function on all sequences of words. -/
def IsLosslessReductionOneHot (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A V dOut)) (I : Finset (Params.Entry A V dOut))
    (c : Params.Entry A V dOut → ℝ) : Prop :=
  ∀ᵐ θ ∂μ, ∃ θ' : Params A V dOut, (∀ e ∈ I, θ'.entry e = c e) ∧
    evalContexts A S θ' = evalContexts A S θ

/-- Helper: the argument of `Lossless/Theorem.lean` with the batch of all contexts. Functions of the
sequence of words that depend on fewer than `r` numbers in a locally Lipschitz way miss the
function of almost all weights. -/
private theorem ae_forall_ne_ohr (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, funDimOneHot A S θ = r) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (hB : Module.finrank ℝ B < r) (U : Set B)
    (G : B → (T → V) → Matrix T dOut ℝ) (hG : ∀ c, LocallyLipschitzOn U fun β => G β c) :
    ∀ᵐ θ ∂μ, ∀ β ∈ U, G β ≠ evalContexts A S θ := by
  refine ae_forall_ne_of_locallyLipschitzOn μ (evalContexts A S) G U hG ?_
  filter_upwards [hr] with θ hθ
  -- on the batch of all contexts the rank of the Jacobian is the functional dimension
  refine ⟨_, (Fintype.equivFin (T → V)).symm, ?_, ?_⟩
  · exact (AnalyticAt.pi fun i => analyticOnNhd_eval_params A S hf hχ (contextBatch T V i) θ
      (Set.mem_univ θ)).contDiffAt
  · rw [funDimOneHot_eq_jacobianRank] at hθ
    exact hB.trans_eq hθ.symm

omit [DecidableEq T] in
/-- Helper (the private `locallyLipschitz_eval_free_ll`): the output on a context depends on the
entries that are not fixed in a locally Lipschitz way. -/
private theorem locallyLipschitz_free_ohr (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    [DecidableEq (Params.Entry A V dOut)] (I : Finset (Params.Entry A V dOut))
    (c : Params.Entry A V dOut → ℝ) (x : T → V) :
    LocallyLipschitz fun β : {e // e ∉ I} → ℝ => evalContexts A S (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A V dOut) x := by
  -- the output is analytic in the weights, and the weights are affine in the free entries
  have h1 : ContDiff ℝ 1 (fun θ : Params A V dOut => eval A S θ (oneHot x)) :=
    contDiff_iff_contDiffAt.2 fun θ =>
      (analyticOnNhd_eval_params A S hf hχ (oneHot x) θ (Set.mem_univ θ)).contDiffAt
  have h2 : ContDiff ℝ 1 (fun β : {e // e ∉ I} → ℝ => (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A V dOut)) := by
    refine (LinearMap.toContinuousLinearMap
      (Params.entryEquiv (A := A) (dIn := V) (dOut := dOut)).symm.toLinearMap).contDiff.comp ?_
    refine contDiff_pi.2 fun e => ?_
    by_cases h : e ∉ I
    · simp only [h, not_false_eq_true, dite_true]
      exact contDiff_apply ℝ (fun _ => ℝ) _
    · simp only [h, dite_false]
      exact contDiff_const
  exact (h1.comp h2).locallyLipschitz

/-- Helper (the private `ae_forall_ne_of_fixed_ll`): fixing so many entries that fewer than `r` are
left misses the function of almost all weights on the sequences of words. -/
private theorem ae_forall_ne_of_fixed_ohr (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, funDimOneHot A S θ = r) (I : Finset (Params.Entry A V dOut))
    (c : Params.Entry A V dOut → ℝ) (hI : Module.finrank ℝ (Params A V dOut) < I.card + r) :
    ∀ᵐ θ ∂μ, ∀ θ' : Params A V dOut, (∀ e ∈ I, θ'.entry e = c e) →
      evalContexts A S θ' ≠ evalContexts A S θ := by
  classical
  have hB : Module.finrank ℝ ({e // e ∉ I} → ℝ) < r := by
    have h1 := Finset.card_le_univ I
    rw [Params.card_entry] at h1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
      Params.card_entry]
    omega
  have h := ae_forall_ne_ohr A S hf hχ μ hr hB Set.univ _
    fun x => (locallyLipschitz_free_ohr A S hf hχ I c x).locallyLipschitzOn
  filter_upwards [h] with θ hθ θ' hθ' heq
  -- `θ'` is the point of the family at its own free entries
  refine hθ (fun e => θ'.entry e) (Set.mem_univ _) ?_
  have h1 : (fun e => if h : e ∉ I then θ'.entry e else c e) = θ'.entry := by
    funext e
    by_cases h : e ∈ I
    · simp only [h, not_true_eq_false, dite_false, hθ' e h]
    · simp only [h, not_false_eq_true, dite_true]
  have h2 : (Params.entryEquiv.symm θ'.entry : Params A V dOut) = θ' :=
    Params.entryEquiv.symm_apply_apply θ'
  funext x
  show evalContexts A S
    (Params.entryEquiv.symm (fun e => if h : e ∉ I then θ'.entry e else c e)) x = _
  rw [h1, h2, heq]

/-- **The proposition "No lossless reduction goes further" on one-hot inputs,** with the functional
dimension `r` on one-hot inputs at almost all weights: (i) a lossless reduction on one-hot inputs
fixes at most `P - r` entries; (ii) functions of the sequence of words that depend on `q < r`
numbers in a locally Lipschitz way miss the function of almost all weights; (iii) for almost all
weights, all weights with the same function on the sequences of words have at least `r` nonzero
entries. -/
theorem noFurtherReduction_oneHot (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, funDimOneHot A S θ = r) :
    (∀ (I : Finset (Params.Entry A V dOut)) (c : Params.Entry A V dOut → ℝ),
        IsLosslessReductionOneHot A S μ I c →
        I.card + r ≤ Module.finrank ℝ (Params A V dOut)) ∧
      (∀ q < r, ∀ (B : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → (T → V) → Matrix T dOut ℝ),
        (∀ c, LocallyLipschitzOn B fun β => G β c) →
        ∀ᵐ θ ∂μ, ∀ β ∈ B, G β ≠ evalContexts A S θ) ∧
      ∀ᵐ θ ∂μ, ∀ θ' : Params A V dOut, evalContexts A S θ' = evalContexts A S θ →
        r ≤ Fintype.card {e : Params.Entry A V dOut // θ'.entry e ≠ 0} := by
  classical
  refine ⟨fun I c h => ?_, fun q hq B G hG => ?_, ?_⟩
  · -- (i): otherwise almost no weights have the function of weights with the fixed entries
    by_contra hlt
    have h1 := ae_forall_ne_of_fixed_ohr A S hf hχ μ hr I c (not_le.1 hlt)
    have h2 : ∀ᵐ _θ ∂μ, False := by
      filter_upwards [h, h1] with θ ⟨θ', hθ', heq⟩ hθ
      exact hθ θ' hθ' heq
    rw [ae_iff] at h2
    simp only [not_false_eq_true, Set.ofPred_true] at h2
    exact NeZero.ne (μ Set.univ) h2
  · -- (ii)
    exact ae_forall_ne_ohr A S hf hχ μ hr (by rwa [Module.finrank_fin_fun]) B G hG
  · -- (iii): one null set for each of the finitely many sets `I` of zeros that leaves fewer than
    -- `r` entries
    have h : ∀ᵐ θ ∂μ, ∀ I : Finset (Params.Entry A V dOut),
        Module.finrank ℝ (Params A V dOut) < I.card + r →
        ∀ θ' : Params A V dOut, (∀ e ∈ I, θ'.entry e = 0) →
          evalContexts A S θ' ≠ evalContexts A S θ := by
      refine ae_all_iff.2 fun I => ?_
      by_cases hI : Module.finrank ℝ (Params A V dOut) < I.card + r
      · filter_upwards [ae_forall_ne_of_fixed_ohr A S hf hχ μ hr I (fun _ => 0) hI] with θ hθ _
        exact hθ
      · exact Filter.Eventually.of_forall fun θ h => absurd h hI
    filter_upwards [h] with θ hθ θ' heq
    by_contra hlt
    -- the zeros of `θ'` form such a set
    refine hθ (Finset.univ.filter fun e => θ'.entry e = 0) ?_ θ'
      (fun e he => (Finset.mem_filter.1 he).2) heq
    have h1 := Fintype.card_subtype_compl fun e : Params.Entry A V dOut => θ'.entry e = 0
    have h2 := Fintype.card_subtype_le fun e : Params.Entry A V dOut => θ'.entry e = 0
    have h3 : (Finset.univ.filter fun e : Params.Entry A V dOut => θ'.entry e = 0).card
        = Fintype.card {e : Params.Entry A V dOut // θ'.entry e = 0} :=
      (Fintype.card_subtype _).symm
    have h4 : Fintype.card {e : Params.Entry A V dOut // θ'.entry e ≠ 0}
        = Fintype.card (Params.Entry A V dOut)
          - Fintype.card {e : Params.Entry A V dOut // θ'.entry e = 0} := by
      convert h1
    rw [h3, ← Params.card_entry]
    have h5 : ¬ r ≤ Fintype.card {e : Params.Entry A V dOut // θ'.entry e ≠ 0} := by
      convert hlt
    omega

/-! ### The same for RMSNorm with `ε = 0` -/

/-- **Lossless parameter reduction on one-hot inputs for `ε = 0`:** for almost all weights `θ` some
weights with the values `c` at the entries in `I` define a network without a zero row in a hidden
state on the sequences of words, with the same function on them. -/
def IsLosslessReductionOneHotZero [DecidableEq d] (A : Arch T d L)
    (μ : Measure (Params A V dOut)) (I : Finset (Params.Entry A V dOut))
    (c : Params.Entry A V dOut → ℝ) : Prop :=
  ∀ᵐ θ ∂μ, ∃ θ' : Params A V dOut, (∀ e ∈ I, θ'.entry e = c e) ∧
    NonzeroOn A (contextBatch T V) θ' ∧ evalContexts A 1 θ' = evalContexts A 1 θ

/-- Helper (`ae_forall_ne_ohr` for `ε = 0`): functions of the sequence of words that depend on fewer
than `r` numbers in a locally Lipschitz way miss the function of almost all weights. The outputs on
the batch of all contexts are analytic near weights with no zero row in a hidden state. -/
private theorem ae_forall_ne_ohz [DecidableEq d] (A : Arch T d L) (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, NonzeroOn A (contextBatch T V) θ ∧ funDimOneHot A 1 θ = r)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hB : Module.finrank ℝ B < r) (U : Set B) (G : B → (T → V) → Matrix T dOut ℝ)
    (hG : ∀ c, LocallyLipschitzOn U fun β => G β c) :
    ∀ᵐ θ ∂μ, ∀ β ∈ U, G β ≠ evalContexts A 1 θ := by
  refine ae_forall_ne_of_locallyLipschitzOn μ (evalContexts A 1) G U hG ?_
  filter_upwards [hr] with θ ⟨h0, hθ⟩
  -- on the batch of all contexts the rank of the Jacobian is the functional dimension
  refine ⟨_, (Fintype.equivFin (T → V)).symm, ?_, ?_⟩
  · exact (analyticOnNhd_evalBatch_nonzeroOn hA hf (contextBatch T V) θ h0).contDiffAt
  · rw [funDimOneHot_eq_jacobianRank] at hθ
    exact hB.trans_eq hθ.symm

/-- Helper (`locallyLipschitz_free_ohr` for `ε = 0`): the output on a context depends on the entries
that are not fixed in a locally Lipschitz way, on the set of the free entries for which no hidden
state of a sequence of words has a zero row. -/
private theorem locallyLipschitzOn_free_ohz [DecidableEq d] (A : Arch T d L)
    (hA : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    [DecidableEq (Params.Entry A V dOut)] (I : Finset (Params.Entry A V dOut))
    (c : Params.Entry A V dOut → ℝ) (x : T → V) :
    LocallyLipschitzOn {β : {e // e ∉ I} → ℝ | NonzeroOn A (contextBatch T V)
        (Params.entryEquiv.symm (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A V dOut)}
      fun β => evalContexts A 1 (Params.entryEquiv.symm
        (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A V dOut) x := by
  -- the weights are affine in the free entries
  have h2 : ContDiff ℝ 1 (fun β : {e // e ∉ I} → ℝ => (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A V dOut)) := by
    refine (LinearMap.toContinuousLinearMap
      (Params.entryEquiv (A := A) (dIn := V) (dOut := dOut)).symm.toLinearMap).contDiff.comp ?_
    refine contDiff_pi.2 fun e => ?_
    by_cases h : e ∉ I
    · simp only [h, not_false_eq_true, dite_true]
      exact contDiff_apply ℝ (fun _ => ℝ) _
    · simp only [h, dite_false]
      exact contDiff_const
  -- the output on `x` is one of the outputs on the batch of all contexts
  have h3 : ∀ θ : Params A V dOut, evalContexts A 1 θ x
      = evalBatch A 1 (contextBatch T V) θ (Fintype.equivFin (T → V) x) := fun θ =>
    congrArg (evalContexts A 1 θ) ((Fintype.equivFin (T → V)).symm_apply_apply x).symm
  intro β hβ
  -- these are analytic, hence `C¹`, near the weights of `β`
  have h1 : ContDiffAt ℝ 1 (fun θ : Params A V dOut => evalContexts A 1 θ x)
      (Params.entryEquiv.symm (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e)) := by
    simp only [h3]
    exact contDiffAt_pi.1
      (analyticOnNhd_evalBatch_nonzeroOn hA hf (contextBatch T V) _ hβ).contDiffAt _
  obtain ⟨K, t, ht, hK⟩ := (h1.comp β h2.contDiffAt).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- Helper (`ae_forall_ne_of_fixed_ohr` for `ε = 0`): fixing so many entries that fewer than `r` are
left misses the function of almost all weights on the sequences of words, among the weights with no
zero row in a hidden state. -/
private theorem ae_forall_ne_of_fixed_ohz [DecidableEq d] (A : Arch T d L) (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, NonzeroOn A (contextBatch T V) θ ∧ funDimOneHot A 1 θ = r)
    (I : Finset (Params.Entry A V dOut)) (c : Params.Entry A V dOut → ℝ)
    (hI : Module.finrank ℝ (Params A V dOut) < I.card + r) :
    ∀ᵐ θ ∂μ, ∀ θ' : Params A V dOut, (∀ e ∈ I, θ'.entry e = c e) →
      NonzeroOn A (contextBatch T V) θ' → evalContexts A 1 θ' ≠ evalContexts A 1 θ := by
  classical
  have hB : Module.finrank ℝ ({e // e ∉ I} → ℝ) < r := by
    have h1 := Finset.card_le_univ I
    rw [Params.card_entry] at h1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
      Params.card_entry]
    omega
  have h := ae_forall_ne_ohz A hA hf μ hr hB _ _
    fun x => locallyLipschitzOn_free_ohz A hA hf I c x
  filter_upwards [h] with θ hθ θ' hθ' h0 heq
  -- `θ'` is the point of the family at its own free entries
  have h1 : (fun e => if h : e ∉ I then θ'.entry e else c e) = θ'.entry := by
    funext e
    by_cases h : e ∈ I
    · simp only [h, not_true_eq_false, dite_false, hθ' e h]
    · simp only [h, not_false_eq_true, dite_true]
  have h2 : (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then θ'.entry e else c e) : Params A V dOut) = θ' := by
    rw [h1]
    exact Params.entryEquiv.symm_apply_apply θ'
  refine hθ (fun e => θ'.entry e) ?_ ?_
  · show NonzeroOn A (contextBatch T V)
      (Params.entryEquiv.symm (fun e => if h : e ∉ I then θ'.entry e else c e) : Params A V dOut)
    rw [h2]
    exact h0
  · funext x
    show evalContexts A 1
      (Params.entryEquiv.symm (fun e => if h : e ∉ I then θ'.entry e else c e)) x = _
    rw [h2, heq]

/-- **`noFurtherReduction_oneHot` for residual networks under pre-RMSNorm with `ε = 0`,** when for
almost all weights no hidden state of the sequences of words has a zero row, as in the theorem on
one-hot inputs. -/
theorem noFurtherReduction_oneHot_zero [DecidableEq d] (A : Arch T d L) (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, NonzeroOn A (contextBatch T V) θ ∧ funDimOneHot A 1 θ = r) :
    (∀ (I : Finset (Params.Entry A V dOut)) (c : Params.Entry A V dOut → ℝ),
        IsLosslessReductionOneHotZero A μ I c →
        I.card + r ≤ Module.finrank ℝ (Params A V dOut)) ∧
      (∀ q < r, ∀ (B : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → (T → V) → Matrix T dOut ℝ),
        (∀ c, LocallyLipschitzOn B fun β => G β c) →
        ∀ᵐ θ ∂μ, ∀ β ∈ B, G β ≠ evalContexts A 1 θ) ∧
      ∀ᵐ θ ∂μ, ∀ θ' : Params A V dOut, NonzeroOn A (contextBatch T V) θ' →
        evalContexts A 1 θ' = evalContexts A 1 θ →
        r ≤ Fintype.card {e : Params.Entry A V dOut // θ'.entry e ≠ 0} := by
  classical
  refine ⟨fun I c h => ?_, fun q hq B G hG => ?_, ?_⟩
  · -- (i): otherwise almost no weights have the function of weights with the fixed entries
    by_contra hlt
    have h1 := ae_forall_ne_of_fixed_ohz A hA hf μ hr I c (not_le.1 hlt)
    have h2 : ∀ᵐ _θ ∂μ, False := by
      filter_upwards [h, h1] with θ ⟨θ', hθ', h0, heq⟩ hθ
      exact hθ θ' hθ' h0 heq
    rw [ae_iff] at h2
    simp only [not_false_eq_true, Set.ofPred_true] at h2
    exact NeZero.ne (μ Set.univ) h2
  · -- (ii)
    exact ae_forall_ne_ohz A hA hf μ hr (by rwa [Module.finrank_fin_fun]) B G hG
  · -- (iii): one null set for each of the finitely many sets `I` of zeros that leaves fewer than
    -- `r` entries
    have h : ∀ᵐ θ ∂μ, ∀ I : Finset (Params.Entry A V dOut),
        Module.finrank ℝ (Params A V dOut) < I.card + r →
        ∀ θ' : Params A V dOut, (∀ e ∈ I, θ'.entry e = 0) →
          NonzeroOn A (contextBatch T V) θ' → evalContexts A 1 θ' ≠ evalContexts A 1 θ := by
      refine ae_all_iff.2 fun I => ?_
      by_cases hI : Module.finrank ℝ (Params A V dOut) < I.card + r
      · filter_upwards [ae_forall_ne_of_fixed_ohz A hA hf μ hr I (fun _ => 0) hI] with θ hθ _
        exact hθ
      · exact Filter.Eventually.of_forall fun θ h => absurd h hI
    filter_upwards [h] with θ hθ θ' h0 heq
    by_contra hlt
    -- the zeros of `θ'` form such a set
    refine hθ (Finset.univ.filter fun e => θ'.entry e = 0) ?_ θ'
      (fun e he => (Finset.mem_filter.1 he).2) h0 heq
    have h1 := Fintype.card_subtype_compl fun e : Params.Entry A V dOut => θ'.entry e = 0
    have h2 := Fintype.card_subtype_le fun e : Params.Entry A V dOut => θ'.entry e = 0
    have h3 : (Finset.univ.filter fun e : Params.Entry A V dOut => θ'.entry e = 0).card
        = Fintype.card {e : Params.Entry A V dOut // θ'.entry e = 0} :=
      (Fintype.card_subtype _).symm
    have h4 : Fintype.card {e : Params.Entry A V dOut // θ'.entry e ≠ 0}
        = Fintype.card (Params.Entry A V dOut)
          - Fintype.card {e : Params.Entry A V dOut // θ'.entry e = 0} := by
      convert h1
    rw [h3, ← Params.card_entry]
    have h5 : ¬ r ≤ Fintype.card {e : Params.Entry A V dOut // θ'.entry e ≠ 0} := by
      convert hlt
    omega

end Optimal

/-! ### Layers that act on each token alone, before the first attention layer -/

section RowWise

variable {T d dOut V : Type*} {L : ℕ} [Fintype d] [Fintype V] [DecidableEq V]

/-- A map of matrices that acts on every row alone, in the same way: an activation, a gate, or a
normalization. -/
def RowWise {m n : Type*} (f : Matrix T m ℝ → Matrix T n ℝ) : Prop :=
  ∃ g : (m → ℝ) → (n → ℝ), ∀ M t, f M t = g (M t)

omit [DecidableEq V] in
/-- Helper (`suffix_hidden` without the instances that this section does not have): the network
after `h_k`, at the hidden state `h_k` of the input `x`, is the output at `x`. -/
private theorem suffix_hidden_ohr (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Params A V dOut) (x : Matrix T V ℝ) (k : Fin (L + 1)) :
    suffix A S θ k (hidden A S θ x k) = eval A S θ x := by
  induction k using Fin.reverseInduction with
  | last => simp only [suffix, Fin.reverseInduction_last, eval]
  | cast ℓ ih =>
    rw [← ih, hidden_succ]
    simp only [suffix, Fin.reverseInduction_castSucc]

omit [Fintype d] in
/-- Helper: the rows of `x N` on a context are the rows of the table `N` at its words. -/
private theorem oneHot_mul_ohr (N : Matrix V d ℝ) (c : T → V) (t : T) :
    (oneHot c * N) t = N (c t) := by
  funext k
  simp [Matrix.mul_apply, oneHot]

/-- **Layers before the first attention layer only replace the table:** if the first `k` blocks and
the normalization act on every token alone, there is a table `E'` such that the network computes on
every sequence of words what its part from block `k + 1` on computes from the hidden state
`x E'`. -/
theorem exists_table_eq_suffix (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut)
    (hχ : RowWise A.χ) (k : Fin (L + 1)) (hf : ∀ ℓ : Fin L, ℓ.castSucc < k → RowWise (A.f ℓ)) :
    ∃ E' : Matrix V d ℝ, ∀ c : T → V, hidden A S θ (oneHot c) k = oneHot c * E' ∧
      eval A S θ (oneHot c) = suffix A S θ k (oneHot c * E') := by
  obtain ⟨gχ, hgχ⟩ := hχ
  -- the row of `h_j` at a token is a function of its word alone, for `j ≤ k`
  have key : ∀ j : Fin (L + 1), j ≤ k → ∃ N : Matrix V d ℝ, ∀ (c : T → V) (t : T),
      hidden A S θ (oneHot c) j t = N (c t) := by
    intro j
    induction j using Fin.induction with
    | zero => exact fun _ => ⟨θ.E, fun c t => by rw [hidden_zero, oneHot_mul_ohr]⟩
    | succ ℓ ih =>
      intro hℓ
      have hlt : ℓ.castSucc < k := (Fin.castSucc_lt_succ (i := ℓ)).trans_le hℓ
      obtain ⟨N, hN⟩ := ih hlt.le
      obtain ⟨gf, hgf⟩ := hf ℓ hlt
      refine ⟨Matrix.of fun v => N v ᵥ* S ℓ + gf (gχ (N v) ᵥ* θ.read ℓ) ᵥ* θ.write ℓ,
        fun c t => ?_⟩
      -- row `t` of the block is the block on row `t`
      have h1 : (A.f ℓ (A.χ (hidden A S θ (oneHot c) ℓ.castSucc) * θ.read ℓ)) t
          = gf (gχ (N (c t)) ᵥ* θ.read ℓ) := by
        rw [hgf, Matrix.mul_apply_eq_vecMul, hgχ, hN]
      rw [hidden_succ]
      show (hidden A S θ (oneHot c) ℓ.castSucc * S ℓ) t
        + (A.f ℓ (A.χ (hidden A S θ (oneHot c) ℓ.castSucc) * θ.read ℓ) * θ.write ℓ) t = _
      rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, h1, hN]
      rfl
  obtain ⟨E', hE'⟩ := key k le_rfl
  refine ⟨E', fun c => ?_⟩
  have h : hidden A S θ (oneHot c) k = oneHot c * E' :=
    funext fun t => (hE' c t).trans (oneHot_mul_ohr E' c t).symm
  exact ⟨h, by rw [← h, suffix_hidden_ohr]⟩

end RowWise

/-! ### The table of normalized rows -/

section Table

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype V]
  [DecidableEq V] [Fintype dOut]

/-- The function of a network without skips in which the first block reads the rows of the table `N`
directly, without a normalization, through the read `R`. The other weights are those of `θ`. -/
def evalTable (A : Arch T d (L + 1)) (θ : Params A V dOut) (N : Matrix V d ℝ)
    (R : Matrix d (A.r 0) ℝ) (x : Matrix T V ℝ) : Matrix T dOut ℝ :=
  suffix A 0 θ (Fin.succ 0) (A.f 0 (x * N * R) * θ.write 0)

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- On sequences of words the network is the one that reads the table of the normalized rows. -/
theorem eval_oneHot_eq_evalTable (A : Arch T d (L + 1)) (θ : Params A V dOut)
    {g : (d → ℝ) → d → ℝ} (hg : ∀ h t, A.χ h t = g (h t)) (c : T → V) :
    eval A 0 θ (oneHot c) = evalTable A θ (Matrix.of fun v => g (θ.E v)) (θ.read 0) (oneHot c) := by
  -- the normalization of the word vectors is the table of the normalized rows
  have h1 : A.χ (oneHot c * θ.E) = oneHot c * (Matrix.of fun v => g (θ.E v)) := by
    refine funext fun t => ?_
    rw [hg, oneHot_mul_ohr, oneHot_mul_ohr]
    rfl
  have h2 : hidden A 0 θ (oneHot c) (Fin.succ 0)
      = A.f 0 (oneHot c * (Matrix.of fun v => g (θ.E v)) * θ.read 0) * θ.write 0 := by
    rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add, Fin.castSucc_zero, hidden_zero, h1]
  rw [evalTable, ← h2, suffix_hidden_ohr]

omit [Fintype T] [Fintype dOut] [DecidableEq V] in
/-- Every invertible change of basis between the table and the first read preserves the function. -/
theorem evalTable_mul (A : Arch T d (L + 1)) (θ : Params A V dOut) (N : Matrix V d ℝ)
    (R : Matrix d (A.r 0) ℝ) {G : Matrix d d ℝ} (hG : IsUnit G.det) (x : Matrix T V ℝ) :
    evalTable A θ (N * G) (G⁻¹ * R) x = evalTable A θ N R x := by
  have h : x * (N * G) * (G⁻¹ * R) = x * N * R := by
    rw [← Matrix.mul_assoc x N G, Matrix.mul_assoc (x * N) G, ← Matrix.mul_assoc G,
      Matrix.mul_nonsing_inv G hG, Matrix.one_mul]
  rw [evalTable, h, evalTable]

/-- **The value matrix of the first layer becomes the identity, for any layers after it:** let `q`
be `d` columns of the first read, for example the value columns of a first attention layer with
heads of total width `d`. For any normalization that acts on every row alone and almost all
weights there are a table and a first read whose columns `q` are the identity matrix, with the
same function on all sequences of words. -/
theorem ae_exists_evalTable_columns_eq_one (A : Arch T d (L + 1)) (q : d ↪ A.r 0)
    {g : (d → ℝ) → d → ℝ} (hg : ∀ h t, A.χ h t = g (h t))
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ (N : Matrix V d ℝ) (R : Matrix d (A.r 0) ℝ),
      (∀ i j, R i (q j) = if i = j then 1 else 0) ∧
      ∀ c : T → V, evalTable A θ N R (oneHot c) = eval A 0 θ (oneHot c) := by
  classical
  filter_upwards [ae_isUnit_det_submatrix μ] with θ hθ
  -- `G`, the columns `q` of the first read, is invertible
  have hG : IsUnit ((θ.read 0).submatrix id q).det := hθ.1 0 q
  set G : Matrix d d ℝ := (θ.read 0).submatrix id q with hGdef
  refine ⟨(Matrix.of fun v => g (θ.E v)) * G, G⁻¹ * θ.read 0, fun i j => ?_, fun c => ?_⟩
  · -- the columns `q` of `G⁻¹ W_read` are `G⁻¹ G = 1`
    have h1 : (G⁻¹ * θ.read 0) i (q j) = (G⁻¹ * G) i j := rfl
    refine h1.trans ?_
    rw [Matrix.nonsing_inv_mul G hG, Matrix.one_apply]
  · exact (evalTable_mul A θ _ _ hG _).trans (eval_oneHot_eq_evalTable A θ hg c).symm

/-- **The value matrix of the first layer becomes the identity:** in a network of attention blocks
without skips, with heads of total width `d` in the first block (`e : d ≃ H 0 × dh 0`) and with any
normalization that acts on every row alone, for almost all weights there are a table and a first
read whose value matrix is the identity, with the same function on all sequences of words. -/
theorem ae_exists_evalTable_value_eq_one (sees : T → T → Prop) [DecidableRel sees]
    {χ : Matrix T d ℝ → Matrix T d ℝ} {H dh : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (e : d ≃ H 0 × dh 0) {g : (d → ℝ) → d → ℝ}
    (hg : ∀ h t, χ h t = g (h t))
    (μ : Measure (Params (Arch.attention (d := d) sees χ H dh) V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ (N : Matrix V d ℝ) (R : Matrix d (H 0 × (dh 0 ⊕ (dh 0 ⊕ dh 0))) ℝ),
      (∀ i j, R i ((e j).1, Sum.inr (Sum.inr (e j).2)) = if i = j then 1 else 0) ∧
      ∀ c : T → V, evalTable (Arch.attention sees χ H dh) θ N R (oneHot c)
        = eval (Arch.attention sees χ H dh) 0 θ (oneHot c) := by
  classical
  filter_upwards [ae_isUnit_det_submatrix μ] with θ hθ
  -- `G = W_V`, the value columns of the first read, is invertible
  let q : d ↪ H 0 × (dh 0 ⊕ (dh 0 ⊕ dh 0)) :=
    ⟨fun j => ((e j).1, Sum.inr (Sum.inr (e j).2)), fun i j h => e.injective
      (Prod.ext (Prod.mk.inj h).1 (Sum.inr_injective (Sum.inr_injective (Prod.mk.inj h).2)))⟩
  have hG : IsUnit ((θ.read 0).submatrix id q).det := hθ.1 0 q
  set G : Matrix d d ℝ := (θ.read 0).submatrix id q with hGdef
  refine ⟨(Matrix.of fun v => g (θ.E v)) * G, G⁻¹ * θ.read 0, fun i j => ?_, fun c => ?_⟩
  · -- the value columns of `G⁻¹ W_read` are `G⁻¹ G = 1`
    have h1 : (G⁻¹ * θ.read 0) i (q j) = (G⁻¹ * G) i j := rfl
    refine h1.trans ?_
    rw [Matrix.nonsing_inv_mul G hG, Matrix.one_apply]
  · exact (evalTable_mul (Arch.attention sees χ H dh) θ _ _ hG _).trans
      (eval_oneHot_eq_evalTable (Arch.attention sees χ H dh) θ hg c).symm

end Table

/-! ### Which changes of basis keep the norms of the word vectors -/

section Norms

variable {d V : Type*} [Fintype d] [DecidableEq d] [Fintype V]

omit [DecidableEq d] in
/-- Helper: `x Y xᵀ` is linear in the entries of `Y`, with the coefficients `x_a x_b`. -/
private theorem quad_eq_sum_ohr (x : d → ℝ) (Y : Matrix d d ℝ) :
    (x ᵥ* Y) ⬝ᵥ x = ∑ p : d × d, x p.1 * x p.2 * Y p.1 p.2 := by
  show ∑ b, (∑ a, x a * Y a b) * x b = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq d] in
/-- Helper: there are `d(d+1)/2` unordered pairs of coordinates. -/
private theorem card_sym2_ohr :
    Fintype.card (Sym2 d) = Fintype.card d * (Fintype.card d + 1) / 2 := by
  have h := Finset.card_sym2 (Finset.univ : Finset d)
  rw [Finset.sym2_univ, Finset.card_univ, Finset.card_univ, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm] at h
  exact h

/-- Helper: the row `e_a + e_b` of the unordered pair `{a, b}`. -/
private def pairRow_ohr : Sym2 d → d → ℝ :=
  Sym2.lift ⟨fun a b => Pi.single a 1 + Pi.single b 1, fun _ _ => add_comm _ _⟩

/-- Helper: any values `t z` are the values of one quadratic form at the rows `e_a + e_b`. -/
private theorem exists_quad_pairRow_ohr (t : Sym2 d → ℝ) :
    ∃ Y : Matrix d d ℝ, ∀ z, (pairRow_ohr z ᵥ* Y) ⬝ᵥ pairRow_ohr z = t z := by
  refine ⟨Matrix.of fun a b => if a = b then t s(a, a) / 4 else
    (t s(a, b) - t s(a, a) / 4 - t s(b, b) / 4) / 2, fun z => ?_⟩
  induction z using Sym2.ind with
  | _ a b =>
    have h : pairRow_ohr s(a, b) = Pi.single a (1 : ℝ) + Pi.single b 1 := rfl
    rw [h]
    simp only [Matrix.add_vecMul, single_one_vecMul, dotProduct_add, dotProduct_single,
      Matrix.row_apply, Pi.add_apply, mul_one, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      ring
    · simp only [hab, Ne.symm hab, ite_true, ite_false, Sym2.eq_swap (a := b) (b := a)]
      ring

/-- Helper: **the quadratic forms at the rows of a generic table.** For finitely many rows `ρ i` of
the table, not more than there are unordered pairs of coordinates, almost all tables `E` have a
quadratic form with any prescribed values at these rows. The matrix `A(E)` of the linear map
`Y ↦ (E_{ρ i} Y E_{ρ i}ᵀ)_i` has a right inverse `K` at the table with the rows `e_a + e_b`, and the
determinant of `A(E) K` is a polynomial in `E`. -/
private theorem ae_exists_quad_ohr {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι ↪ V)
    (σ : ι ↪ Sym2 d) (μ : Measure (V → d → ℝ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ E ∂μ, ∀ t : ι → ℝ, ∃ Y : Matrix d d ℝ, ∀ i, (E (ρ i) ᵥ* Y) ⬝ᵥ E (ρ i) = t i := by
  let A : (V → d → ℝ) → Matrix ι (d × d) ℝ := fun E =>
    Matrix.of fun i p => E (ρ i) p.1 * E (ρ i) p.2
  have hA : ∀ E (v : d × d → ℝ) i, (A E *ᵥ v) i
      = (E (ρ i) ᵥ* Matrix.of fun a b => v (a, b)) ⬝ᵥ E (ρ i) :=
    fun E v i => (quad_eq_sum_ohr (E (ρ i)) (Matrix.of fun a b => v (a, b))).symm
  -- the table with the rows `e_a + e_b`, and a right inverse there
  let E₀ : V → d → ℝ := Function.extend ρ (fun i => pairRow_ohr (σ i)) 0
  have hE₀ : ∀ i, E₀ (ρ i) = pairRow_ohr (σ i) := fun i => ρ.injective.extend_apply _ _ i
  have h₀ : ∀ j : ι, ∃ Y : Matrix d d ℝ, ∀ i, (E₀ (ρ i) ᵥ* Y) ⬝ᵥ E₀ (ρ i)
      = (1 : Matrix ι ι ℝ) i j := by
    intro j
    obtain ⟨Y, hY⟩ := exists_quad_pairRow_ohr
      (Function.extend σ (fun i => (1 : Matrix ι ι ℝ) i j) 0)
    exact ⟨Y, fun i => by rw [hE₀, hY, σ.injective.extend_apply]⟩
  choose Y₀ hY₀ using h₀
  let K : Matrix (d × d) ι ℝ := Matrix.of fun p j => Y₀ j p.1 p.2
  have hK : A E₀ * K = 1 := by
    ext i j
    exact (hA E₀ (fun p => K p j) i).trans (hY₀ j i)
  -- the determinant of `A(E) K` is a polynomial in `E` that is `1` at this table
  have hAa : ∀ i p, AnalyticOnNhd ℝ (fun E => A E i p) Set.univ := fun i p =>
    (analyticOnNhd_linear ((LinearMap.proj p.1).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : V => d → ℝ) (ρ i)))).mul
      (analyticOnNhd_linear ((LinearMap.proj p.2).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : V => d → ℝ) (ρ i))))
  have hφ : AnalyticOnNhd ℝ (fun E => (A E * K).det) Set.univ := by
    simp only [Matrix.det_apply', Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun π _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun p _ =>
        (hAa _ p).mul analyticOnNhd_const)
  filter_upwards [ae_ne_zero_of_analytic μ hφ
    ⟨E₀, by rw [hK, Matrix.det_one]; exact one_ne_zero⟩] with E hE t
  -- where it is not `0`, `K (A(E) K)⁻¹ t` are the entries of the form
  refine ⟨Matrix.of fun a b => (K *ᵥ ((A E * K)⁻¹ *ᵥ t)) (a, b), fun i => ?_⟩
  rw [← hA E (K *ᵥ ((A E * K)⁻¹ *ᵥ t)) i, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hE), Matrix.one_mulVec]

/-- Helper: with at least `d(d+1)/2` words, for almost all tables only `Q = 0` is a symmetric matrix
with `e Q eᵀ = 0` for all rows `e`. A symmetric matrix is a function of the unordered pairs, and a
linear map of a finite-dimensional space onto itself is injective. -/
private theorem ae_quadric_zero_ohr
    (hV : Fintype.card d * (Fintype.card d + 1) / 2 ≤ Fintype.card V)
    (μ : Measure (V → d → ℝ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ E ∂μ, ∀ Q : Matrix d d ℝ, Qᵀ = Q → (∀ v, (E v ᵥ* Q) ⬝ᵥ E v = 0) → Q = 0 := by
  obtain ⟨ρ⟩ : Nonempty (Sym2 d ↪ V) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [card_sym2_ohr]
    exact hV
  filter_upwards [ae_exists_quad_ohr ρ (Function.Embedding.refl _) μ] with E hE Q hQ hQE
  -- the values of the form of the function `q` of the unordered pairs
  let l : (Sym2 d → ℝ) →ₗ[ℝ] (Sym2 d → ℝ) :=
    { toFun := fun q z => ∑ p : d × d, E (ρ z) p.1 * E (ρ z) p.2 * q s(p.1, p.2)
      map_add' := fun q q' => by
        funext z
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a q => by
        funext z
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring }
  have hl : ∀ q z, l q z = (E (ρ z) ᵥ* Matrix.of fun a b => q s(a, b)) ⬝ᵥ E (ρ z) :=
    fun q z => (quad_eq_sum_ohr (E (ρ z)) (Matrix.of fun a b => q s(a, b))).symm
  -- it is onto: `Y` and its symmetric part have the same quadratic form
  have hsurj : Function.Surjective l := by
    intro t
    obtain ⟨Y, hY⟩ := hE t
    refine ⟨Sym2.lift ⟨fun a b => (Y a b + Y b a) / 2, fun a b => congrArg (· / 2) (add_comm _ _)⟩,
      funext fun z => ?_⟩
    have h1 : (E (ρ z) ᵥ* Yᵀ) ⬝ᵥ E (ρ z) = (E (ρ z) ᵥ* Y) ⬝ᵥ E (ρ z) := by
      rw [Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
    have h2 : (Matrix.of fun a b => Sym2.lift ⟨fun a b => (Y a b + Y b a) / 2,
        fun a b => congrArg (· / 2) (add_comm _ _)⟩ s(a, b)) = (2⁻¹ : ℝ) • (Y + Yᵀ) := by
      ext a b
      show (Y a b + Y b a) / 2 = 2⁻¹ * (Y a b + Y b a)
      ring
    rw [hl, h2, Matrix.vecMul_smul, Matrix.vecMul_add, smul_dotProduct, add_dotProduct, h1,
      ← hY z, smul_eq_mul]
    show 2⁻¹ * ((E (ρ z) ᵥ* Y) ⬝ᵥ E (ρ z) + (E (ρ z) ᵥ* Y) ⬝ᵥ E (ρ z))
      = (E (ρ z) ᵥ* Y) ⬝ᵥ E (ρ z)
    ring
  have hinj : Function.Injective l := LinearMap.injective_iff_surjective.2 hsurj
  -- `Q` as a function of the unordered pairs is in the kernel
  have hq : Sym2.lift ⟨fun a b => Q a b, fun a b => (congrFun (congrFun hQ b) a)⟩ = 0 := by
    refine hinj (funext fun z => ?_)
    rw [map_zero, hl]
    exact hQE (ρ z)
  ext a b
  exact congrFun hq s(a, b)

omit [DecidableEq d] in
/-- Helper: the values of a quadratic form at the normalized row, for `ε = 0`. -/
private theorem quad_rmsRow_zero_ohr (e : d → ℝ) (Y : Matrix d d ℝ) :
    (rmsRow 0 e ᵥ* Y) ⬝ᵥ rmsRow 0 e
      = ((Real.sqrt ((e ⬝ᵥ e) / (Fintype.card d : ℝ) + 0))⁻¹) ^ 2 * ((e ᵥ* Y) ⬝ᵥ e) := by
  unfold rmsRow
  rw [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq d] in
/-- Helper: the factor of the normalization is not `0` at a nonzero row. -/
private theorem rms_factor_ne_zero_ohr {e : d → ℝ} (he : e ≠ 0) :
    ((Real.sqrt ((e ⬝ᵥ e) / (Fintype.card d : ℝ) + 0))⁻¹) ^ 2 ≠ 0 := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 he
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have h1 : 0 < e ⬝ᵥ e := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (e i))
    fun h => he (dotProduct_self_eq_zero.1 h.symm)
  exact pow_ne_zero 2 (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')

/-- **At least `d(d+1)/2` words:** for almost all tables `E`, a matrix `G` that keeps the norm of
the normalized row of every word is orthogonal. -/
theorem ae_orthogonal_of_norm_eq (hV : Fintype.card d * (Fintype.card d + 1) / 2 ≤ Fintype.card V)
    (μ : Measure (Matrix V d ℝ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ E ∂μ, ∀ G : Matrix d d ℝ,
      (∀ v, (rmsRow 0 (E v) ᵥ* G) ⬝ᵥ (rmsRow 0 (E v) ᵥ* G) = rmsRow 0 (E v) ⬝ᵥ rmsRow 0 (E v)) →
      G ∈ Matrix.orthogonalGroup d ℝ := by
  let μ' : Measure (V → d → ℝ) := μ
  have hμ : μ'.IsAddHaarMeasure := ‹μ.IsAddHaarMeasure›
  filter_upwards [ae_quadric_zero_ohr hV μ'] with E hE G hG
  -- the symmetric matrix `G Gᵀ - 1` vanishes at the rows of `E`
  refine (Matrix.mem_orthogonalGroup_iff d ℝ).2 (sub_eq_zero.1 (hE (G * Gᵀ - 1) ?_ fun v => ?_))
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one]
  · by_cases hv : E v = 0
    · rw [hv, dotProduct_zero]
    -- `n G Gᵀ nᵀ = |n G|² = |n|²` at the normalized row `n`, a multiple of the row of `E`
    have h1 : (rmsRow 0 (E v) ᵥ* (G * Gᵀ - 1)) ⬝ᵥ rmsRow 0 (E v) = 0 := by
      rw [Matrix.vecMul_sub, sub_dotProduct, Matrix.vecMul_one, ← hG v, ← Matrix.vecMul_vecMul,
        Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, sub_self]
    rw [quad_rmsRow_zero_ohr] at h1
    exact (mul_eq_zero.1 h1).resolve_left (rms_factor_ne_zero_ohr hv)

/-- The derivative at `G = I`, along `Y`, of the squared norms of the rows `χ(e) G` for the words
`e` of the table `E`. -/
noncomputable def normDeriv (E : Matrix V d ℝ) : Matrix d d ℝ →ₗ[ℝ] (V → ℝ) where
  toFun Y v := 2 * ((rmsRow 0 (E v) ᵥ* Y) ⬝ᵥ rmsRow 0 (E v))
  map_add' Y Z := by
    funext v
    simp only [Matrix.vecMul_add, add_dotProduct, Pi.add_apply]
    ring
  map_smul' a Y := by
    funext v
    simp only [Matrix.vecMul_smul, smul_dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **At most `d(d+1)/2` words:** for almost all tables, the equations that keep the norms of the
normalized rows are independent at the identity, so their solutions near the identity form a
manifold of dimension `d² - n_vocab`, the dimension of the kernel. -/
theorem ae_surjective_normDeriv
    (hV : Fintype.card V ≤ Fintype.card d * (Fintype.card d + 1) / 2)
    (μ : Measure (Matrix V d ℝ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ E ∂μ, Function.Surjective (normDeriv E) ∧
      Module.finrank ℝ (LinearMap.ker (normDeriv E)) + Fintype.card V = Fintype.card d ^ 2 := by
  classical
  let μ' : Measure (V → d → ℝ) := μ
  have hμ : μ'.IsAddHaarMeasure := ‹μ.IsAddHaarMeasure›
  obtain ⟨σ⟩ : Nonempty (V ↪ Sym2 d) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [card_sym2_ohr]
    exact hV
  filter_upwards [ae_exists_quad_ohr (Function.Embedding.refl V) σ μ']
    with E hE
  -- no row is `0`: some quadratic form is `1` at it
  have hne : ∀ v, E v ≠ 0 := by
    intro v hv
    obtain ⟨Y, hY⟩ := hE fun _ => 1
    have h1 : (E v ᵥ* Y) ⬝ᵥ E v = 1 := hY v
    rw [hv, dotProduct_zero] at h1
    exact zero_ne_one h1
  have hsurj : Function.Surjective (normDeriv E) := by
    intro t
    -- divide the values by the factors of the normalization
    obtain ⟨Y, hY⟩ := hE fun v => t v / (2 *
      ((Real.sqrt ((E v ⬝ᵥ E v) / (Fintype.card d : ℝ) + 0))⁻¹) ^ 2)
    refine ⟨Y, funext fun v => ?_⟩
    have h1 : (E v ᵥ* Y) ⬝ᵥ E v = t v / (2 *
      ((Real.sqrt ((E v ⬝ᵥ E v) / (Fintype.card d : ℝ) + 0))⁻¹) ^ 2) := hY v
    show 2 * ((rmsRow 0 (E v) ᵥ* Y) ⬝ᵥ rmsRow 0 (E v)) = t v
    rw [quad_rmsRow_zero_ohr, h1, ← mul_assoc]
    exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (rms_factor_ne_zero_ohr (hne v)))
  refine ⟨hsurj, ?_⟩
  -- rank and nullity
  have h1 := LinearMap.finrank_range_add_finrank_ker (normDeriv E)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_matrix, Module.finrank_self, mul_one] at h1
  rw [sq, ← h1, add_comm]

end Norms

/-! ### Exactly `d` words -/

section ExactlyD

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype V]
  [DecidableEq V] [Fintype dOut]

omit [Fintype T] in
/-- **The identity of the example:** if `h w = 1`, `M Mᵀ = I - τ w wᵀ` and
`c⁻² = 1 + τ/(d ε)`, then `N_ε(h (c M)) = N_ε(h) M`. -/
theorem rmsRow_smul_vecMul_of_dotProduct_eq_one [Nonempty d] {ε τ c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hτ : 0 ≤ τ) (hcτ : (c ^ 2)⁻¹ = 1 + τ / (Fintype.card d * ε)) {M : Matrix d d ℝ} {w h : d → ℝ}
    (hM : M * Mᵀ = 1 - τ • Matrix.vecMulVec w w) (hw : h ⬝ᵥ w = 1) :
    rmsRow ε (h ᵥ* (c • M)) = rmsRow ε h ᵥ* M := by
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  -- `|h M|² = h M Mᵀ hᵀ = |h|² - τ (h w)² = |h|² - τ`
  have h1 : (h ᵥ* M) ⬝ᵥ (h ᵥ* M) = h ⬝ᵥ h - τ := by
    have h2 : (h ᵥ* M) ⬝ᵥ (h ᵥ* M) = (h ᵥ* (M * Mᵀ)) ⬝ᵥ h := by
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, dotProduct_comm (M *ᵥ (h ᵥ* M)),
        Matrix.dotProduct_mulVec]
    rw [h2, hM, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, hw, dotProduct_comm w, hw]
    simp only [smul_eq_mul, mul_one]
  -- so the number under the root for `c h M` is `c²` times the one for `h`
  have h3 : (c • (h ᵥ* M)) ⬝ᵥ (c • (h ᵥ* M)) / (Fintype.card d : ℝ) + ε
      = c ^ 2 * ((h ⬝ᵥ h) / (Fintype.card d : ℝ) + ε) := by
    have h4 : c ^ 2 * (1 + τ / (Fintype.card d * ε)) = 1 := by
      rw [← hcτ, mul_inv_cancel₀ (pow_pos hc 2).ne']
    have h5 : ε = c ^ 2 * (ε + τ / Fintype.card d) := by
      have h6 : ε * (1 + τ / (Fintype.card d * ε)) = ε + τ / Fintype.card d := by
        field_simp
      rw [← h6]
      linear_combination -ε * h4
    rw [smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul]
    linear_combination h5
  unfold rmsRow
  rw [Matrix.vecMul_smul, h3, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Matrix.smul_vecMul,
    smul_smul, mul_inv]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [Fintype T] [Fintype V] [DecidableEq V] [Fintype dOut] in
/-- Helper: a matrix with an invertible reindexing by `d` maps the columns onto the columns. -/
private theorem mulVec_surjective_ohr {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (ρ : d ≃ m)
    (κ : d ≃ n) (h : IsUnit (M.submatrix ρ κ).det) (b : m → ℝ) : ∃ x, M *ᵥ x = b := by
  refine ⟨((M.submatrix ρ κ)⁻¹ *ᵥ (b ∘ ρ)) ∘ κ.symm, funext fun i => ?_⟩
  have h1 := Matrix.submatrix_mulVec_equiv M ((M.submatrix ρ κ)⁻¹ *ᵥ (b ∘ ρ)) ρ κ
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec] at h1
  have h2 := congrFun h1 (ρ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
  exact h2.symm

omit [Fintype d] [DecidableEq d] [Fintype V] [DecidableEq V] [Fintype dOut] in
/-- Helper: the attention weights of a token that sees a token add up to `1`. -/
private theorem sum_attnWeights_ohr (sees : T → T → Prop) [DecidableRel sees] (Z : Matrix T T ℝ)
    {t : T} (ht : ∃ s, sees t s) : ∑ s, attnWeights sees Z t s = 1 := by
  obtain ⟨s₀, hs₀⟩ := ht
  have hpos : 0 < ∑ s, if sees t s then Real.exp (Z t s) else 0 := by
    refine Finset.sum_pos' (fun s _ => ?_) ⟨s₀, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · simp only [hs₀, ite_true]
      exact Real.exp_pos _
  have h : ∀ s, attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
      / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    intro s
    simp only [attnWeights, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [zero_div]
  rw [Finset.sum_congr rfl fun s _ => h s, ← Finset.sum_div, div_self hpos.ne']

omit [DecidableEq d] [Fintype V] [DecidableEq V] [Fintype dOut] in
/-- Helper: if every row of `n` has the product `1` with the column `C w`, so does every row of the
output of one head with the value–output product `C`. -/
private theorem attentionBlock_dotProduct_ohr (sees : T → T → Prop) [DecidableRel sees]
    (hsees : ∀ t, ∃ s, sees t s) {H dh : Type*} [Fintype H] [Fintype dh] {i₀ : H}
    (hi₀ : ∀ i, i = i₀) (WQ WK WV : H → Matrix d dh ℝ) (WO : H → Matrix dh d ℝ)
    (n : Matrix T d ℝ) (w : d → ℝ) (hn : ∀ s, n s ⬝ᵥ (WV i₀ *ᵥ (WO i₀ *ᵥ w)) = 1) (t : T) :
    attentionBlock sees WQ WK WV WO n t ⬝ᵥ w = 1 := by
  -- one head
  have h1 : attentionBlock sees WQ WK WV WO n
      = attnWeights sees (n * ((Real.sqrt (Fintype.card dh))⁻¹ • (WQ i₀ * (WK i₀)ᵀ)) * nᵀ) * n
        * (WV i₀ * WO i₀) := by
    unfold attentionBlock attnHeads
    exact Finset.sum_eq_single i₀ (fun i _ h => absurd (hi₀ i) h)
      (fun h => absurd (Finset.mem_univ _) h)
  -- its values have the product `1` with `w`
  have h2 : n *ᵥ ((WV i₀ * WO i₀) *ᵥ w) = fun _ => 1 := by
    rw [← Matrix.mulVec_mulVec]
    exact funext hn
  show (attentionBlock sees WQ WK WV WO n *ᵥ w) t = 1
  rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact sum_attnWeights_ohr sees _ (hsees t)

/-- **All rows of `h_1` lie on one hyperplane:** a network whose first block is attention with one
head, without skips, with exactly `d` words and `ε > 0`: for almost all weights there is a column
`w` with `h w = 1` for every row `h` of `h_1`, on all sequences of words. -/
theorem ae_exists_dotProduct_eq_one (sees : T → T → Prop) [DecidableRel sees]
    (hsees : ∀ t, ∃ s, sees t s) {ε : ℝ} (hε : 0 < ε) {H dh : Fin (L + 1) → Type}
    [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] (hH : Fintype.card (H 0) = 1)
    (hdh : Fintype.card (dh 0) = Fintype.card d) (hV : Fintype.card V = Fintype.card d)
    (μ : Measure (Params (Arch.attention (d := d) sees (rmsNorm ε) H dh) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ w : d → ℝ, ∀ (c : T → V) (t : T),
      hidden (Arch.attention sees (rmsNorm ε) H dh) 0 θ (oneHot c) (Fin.succ 0) t ⬝ᵥ w = 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hH
  -- reindexings of the words and of the coordinates of the head by `d`
  let ρ : d ≃ V := Fintype.equivOfCardEq hV.symm
  let κ : d ≃ dh 0 := Fintype.equivOfCardEq hdh.symm
  let q : d ↪ H 0 × (dh 0 ⊕ (dh 0 ⊕ dh 0)) := ⟨fun j => (i₀, Sum.inr (Sum.inr (κ j))),
    fun i j h => κ.injective (Sum.inr_injective (Sum.inr_injective (Prod.mk.inj h).2))⟩
  let p : d ↪ H 0 × dh 0 := ⟨fun j => (i₀, κ j), fun i j h => κ.injective (Prod.mk.inj h).2⟩
  filter_upwards [ae_isUnit_det_submatrix μ] with θ hθ
  have hE : IsUnit (θ.E.submatrix ρ (Equiv.refl d)).det := hθ.2.2.1 ρ.toEmbedding
  -- the value matrix and the output matrix of the head
  let WV : Matrix d (dh 0) ℝ := (θ.read 0).submatrix id fun k => (i₀, Sum.inr (Sum.inr k))
  let WO : Matrix (dh 0) d ℝ := (θ.write 0).submatrix (fun k => (i₀, k)) id
  have hWV : IsUnit (WV.submatrix (Equiv.refl d) κ).det := hθ.1 0 q
  have hWO : IsUnit (WO.submatrix κ (Equiv.refl d)).det := hθ.2.2.2 0 p
  -- a column `w` with `N W_V W_O w = 1` for the table `N` of the normalized rows
  obtain ⟨u, hu⟩ := mulVec_surjective_ohr θ.E ρ (Equiv.refl d) hE
    fun v => Real.sqrt ((θ.E v ⬝ᵥ θ.E v) / (Fintype.card d : ℝ) + ε)
  obtain ⟨y, hy⟩ := mulVec_surjective_ohr WV (Equiv.refl d) κ hWV u
  obtain ⟨w, hw⟩ := mulVec_surjective_ohr WO κ (Equiv.refl d) hWO y
  have hN : ∀ v, rmsRow ε (θ.E v) ⬝ᵥ (WV *ᵥ (WO *ᵥ w)) = 1 := by
    intro v
    have h1 : θ.E v ⬝ᵥ u = Real.sqrt ((θ.E v ⬝ᵥ θ.E v) / (Fintype.card d : ℝ) + ε) :=
      congrFun hu v
    have h2 : 0 ≤ θ.E v ⬝ᵥ θ.E v := Finset.sum_nonneg fun i _ => mul_self_nonneg (θ.E v i)
    unfold rmsRow
    rw [hw, hy, smul_dotProduct, h1, smul_eq_mul]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨w, fun c t => ?_⟩
  -- `h_1` is the attention block on the normalized word vectors
  have h1 : hidden (Arch.attention sees (rmsNorm ε) H dh) 0 θ (oneHot c) (Fin.succ 0)
      = attentionBlock sees
          (fun i => (θ.read 0).submatrix id fun k => (i, Sum.inl k))
          (fun i => (θ.read 0).submatrix id fun k => (i, Sum.inr (Sum.inl k)))
          (fun i => (θ.read 0).submatrix id fun k => (i, Sum.inr (Sum.inr k)))
          (fun i => (θ.write 0).submatrix (fun k => (i, k)) id) (rmsNorm ε (oneHot c * θ.E)) := by
    rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add, Fin.castSucc_zero, hidden_zero]
    exact f_attention_mul sees (rmsNorm ε) H dh 0 (rmsNorm ε (oneHot c * θ.E)) (θ.read 0)
      (θ.write 0)
  rw [h1]
  refine attentionBlock_dotProduct_ohr sees hsees hi₀ _ _ _ _ _ w (fun s => ?_) t
  have h2 : rmsNorm ε (oneHot c * θ.E) s = rmsRow ε (θ.E (c s)) := by
    rw [← oneHot_mul_ohr θ.E c s]
    rfl
  rw [h2]
  exact hN (c s)

/-- **Part (ii) of the proposition on the changes of basis after the first layer can fail with
exactly `d` words:** in the same networks, for almost all weights there are an invertible `G` that
is not orthogonal and a matrix `M` with `N_ε(h G) = N_ε(h) M` for every row `h` of `h_1`, on all
sequences of words. -/
theorem ae_exists_not_orthogonal [Nonempty T] [Nonempty d] (sees : T → T → Prop)
    [DecidableRel sees] (hsees : ∀ t, ∃ s, sees t s) {ε : ℝ} (hε : 0 < ε)
    {H dh : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
    (hH : Fintype.card (H 0) = 1) (hdh : Fintype.card (dh 0) = Fintype.card d)
    (hV : Fintype.card V = Fintype.card d)
    (μ : Measure (Params (Arch.attention (d := d) sees (rmsNorm ε) H dh) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ G M : Matrix d d ℝ, IsUnit G.det ∧ G ∉ Matrix.orthogonalGroup d ℝ ∧
      ∀ (c : T → V) (t : T),
        rmsRow ε (hidden (Arch.attention sees (rmsNorm ε) H dh) 0 θ (oneHot c) (Fin.succ 0) t ᵥ* G)
          = rmsRow ε (hidden (Arch.attention sees (rmsNorm ε) H dh) 0 θ (oneHot c) (Fin.succ 0) t)
              ᵥ* M := by
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  filter_upwards [ae_exists_dotProduct_eq_one sees hsees hε hH hdh hV μ] with θ ⟨w, hw⟩
  -- `w ≠ 0`, because some row `h` has `h w = 1`
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (hV ▸ Fintype.card_pos)
    obtain ⟨t⟩ := ‹Nonempty T›
    have h1 := hw (fun _ => v) t
    rw [dotProduct_zero] at h1
    exact zero_ne_one h1
  have hq : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
    fun h => hw0 (dotProduct_self_eq_zero.1 h.symm)
  set q : ℝ := w ⬝ᵥ w with hqdef
  set P : Matrix d d ℝ := Matrix.vecMulVec w w with hP
  have hPP : P * P = q • P := by
    rw [hP, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hPt : Pᵀ = P := Matrix.transpose_vecMulVec w w
  -- `M = 1 - w wᵀ / (2 q)` has `M Mᵀ = 1 - τ w wᵀ` with `τ = 3 / (4 q)`
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix d d ℝ, M = 1 - (1 / (2 * q)) • P := ⟨_, rfl⟩
  have hM : M * Mᵀ = 1 - (3 / (4 * q)) • P := by
    rw [hMdef, Matrix.transpose_sub, Matrix.transpose_smul, hPt, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hPP, smul_smul, smul_smul]
    have e : 1 / (2 * q) * (1 / (2 * q)) * q = 1 / (4 * q) := by field_simp; norm_num
    have e' : (3 / (4 * q) : ℝ) = 1 / (2 * q) + 1 / (2 * q) - 1 / (4 * q) := by field_simp; norm_num
    rw [e, e', sub_smul, add_smul]
    abel
  have hMi : M * (1 + (1 / q) • P) = 1 := by
    rw [hMdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hPP, smul_smul, smul_smul]
    have e : 1 / (2 * q) * (1 / q) * q = 1 / (2 * q) := by field_simp
    have e' : (1 / q : ℝ) = 1 / (2 * q) + 1 / (2 * q) := by field_simp; norm_num
    rw [e, e', add_smul]
    abel
  -- the number `c > 0` with `c⁻² = 1 + τ / (d ε)`
  have hτ : (0 : ℝ) ≤ 3 / (4 * q) := by positivity
  have hx : 0 < 1 + 3 / (4 * q) / (Fintype.card d * ε) := by positivity
  obtain ⟨c, hc, hcτ⟩ : ∃ c : ℝ, 0 < c ∧ (c ^ 2)⁻¹ = 1 + 3 / (4 * q) / (Fintype.card d * ε) :=
    ⟨(Real.sqrt (1 + 3 / (4 * q) / (Fintype.card d * ε)))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hx), by
      rw [inv_pow, inv_inv, Real.sq_sqrt hx.le]⟩
  refine ⟨c • M, M, ?_, fun hG => ?_, fun x t => ?_⟩
  · -- `c M` is invertible
    refine Matrix.isUnit_det_of_right_inverse (B := c⁻¹ • (1 + (1 / q) • P)) ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hMi, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · -- `w (c M) (c M)ᵀ wᵀ = c² q / 4 < q`
    have h1 := dotProduct_vecMul_orthogonal hG w
    have h2 : (w ᵥ* M) ⬝ᵥ (w ᵥ* M) = q / 4 := by
      have h3 : (w ᵥ* M) ⬝ᵥ (w ᵥ* M) = (w ᵥ* (M * Mᵀ)) ⬝ᵥ w := by
        rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, dotProduct_comm (M *ᵥ (w ᵥ* M)),
          Matrix.dotProduct_mulVec]
      rw [h3, hM, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, hP,
        Matrix.vecMul_vecMulVec, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← hqdef]
      simp only [smul_eq_mul]
      field_simp
      norm_num
    rw [Matrix.vecMul_smul, smul_dotProduct, dotProduct_smul, h2, ← hqdef, smul_eq_mul,
      smul_eq_mul] at h1
    have h4 : c ^ 2 = 4 := by
      have h5 : (c ^ 2 - 4) * q = 0 := by linear_combination 4 * h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hq.ne')
    have h6 : (0 : ℝ) ≤ 3 / (4 * q) / (Fintype.card d * ε) := by positivity
    rw [h4] at hcτ
    norm_num at hcτ
    linarith
  · exact rmsRow_smul_vecMul_of_dotProduct_eq_one hε hc hτ hcτ hM (hw x t)

end ExactlyD

end Skips
