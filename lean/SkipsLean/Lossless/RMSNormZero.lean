import SkipsLean.Lossless.Theorem
import SkipsLean.Depth.SuffixZero

/-!
# No lossless reduction goes further: pre-RMSNorm with `ε = 0`

Paper (extended abstract): the proposition "No lossless reduction goes further" for `ε = 0`, in the
appendix.

RMSNorm with `ε = 0` keeps the direction of a row, and a network is defined at the inputs at which
no row of a hidden state vanishes: `inputsDefined A S θ`. "The weights `θ'` compute the function of
`θ`" means here that at every input at which the network with the weights `θ` is defined, the
network with the weights `θ'` is defined and has the same output. This is weaker than equality of
the two functions with their domains, so the theorems also hold for that equality.

The hypothesis `hr` says that at almost every `θ` the Jacobian on some finite batch of inputs at
which the network is defined has rank at least `r`. It follows from the theorems on the functional
dimension for `ε = 0`, and `Lossless/RMSNormZeroKinds.lean` derives it for every kind of network of
the paper.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

omit [Fintype T] [Fintype dOut] in
/-- The inputs at which no row of a hidden state of the network vanishes: for `ε = 0`, the inputs at
which the network is defined. -/
def inputsDefined (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut) :
    Set (Matrix T dIn ℝ) :=
  {x | ∀ (j : Fin (L + 1)) (t : T), hidden A S θ x j t ≠ 0}

/-- **Lossless parameter reduction for `ε = 0`:** for almost all weights `θ` some weights with the
values `c` at the entries in `I` compute the same function, on the inputs at which the network with
the weights `θ` is defined. -/
def IsLosslessReductionZero (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) (I : Finset (Params.Entry A dIn dOut))
    (c : Params.Entry A dIn dOut → ℝ) : Prop :=
  ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = c e) ∧
    ∀ x ∈ inputsDefined A S θ, x ∈ inputsDefined A S θ' ∧ eval A S θ' x = eval A S θ x

/-! ### Analyticity at the weights at which the network is defined -/

omit [Fintype T] in
/-- A linear map of the weights is analytic. -/
private theorem analyticAt_params_linear_llz {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The product of two matrix-valued maps that are analytic at a point is analytic there. -/
private theorem analyticAt_matMul_llz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => f y * g y) y := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f y, g y)).comp₂ hf hg

omit [Fintype dIn] [Fintype dOut] in
/-- RMSNorm with `ε = 0` after a map that is analytic at a point, where its value has no zero row.
-/
private theorem analyticAt_rmsNorm_zero_comp_llz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → Matrix T d ℝ} {y : E} (hf : AnalyticAt ℝ f y)
    (h0 : ∀ t, f y t ≠ 0) : AnalyticAt ℝ (fun y => rmsNorm 0 (f y)) y :=
  (analyticAt_rmsNorm_zero (f y) h0).comp hf

variable {A : Arch T d L} {S : Fin L → Matrix d d ℝ}

/-- At weights at which the network is defined at `x`, the hidden states of `x` are analytic in the
weights. -/
private theorem analyticAt_hidden_llz (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : x ∈ inputsDefined A S θ) (j : Fin (L + 1)) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A S θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    simp only [hidden_zero]
    exact analyticAt_matMul_llz analyticAt_const (analyticAt_params_linear_llz
      (F := Matrix dIn d ℝ)
      { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ)
  | succ ℓ ih =>
    have hN : AnalyticAt ℝ (fun θ' => rmsNorm 0 (hidden A S θ' x ℓ.castSucc)) θ :=
      analyticAt_rmsNorm_zero_comp_llz ih (h ℓ.castSucc)
    simp only [hidden_succ, hA]
    exact (analyticAt_matMul_llz ih analyticAt_const).add (analyticAt_matMul_llz
      ((hf ℓ _ trivial).comp (analyticAt_matMul_llz hN (analyticAt_params_linear_llz
        (F := Matrix d (A.r ℓ) ℝ)
        { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ)))
      (analyticAt_params_linear_llz (F := Matrix (A.w ℓ) d ℝ)
        { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ))

/-- At such weights the output at `x` is analytic in the weights. -/
private theorem analyticAt_eval_llz (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : x ∈ inputsDefined A S θ) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ := by
  have hN : AnalyticAt ℝ (fun θ' => rmsNorm 0 (hidden A S θ' x (Fin.last L))) θ :=
    analyticAt_rmsNorm_zero_comp_llz (analyticAt_hidden_llz hA hf θ x h _) (h (Fin.last L))
  simp only [eval, hA]
  exact analyticAt_matMul_llz hN (analyticAt_params_linear_llz (F := Matrix d dOut ℝ)
    { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ)

/-- The network is defined at `x` for all weights near such weights. -/
private theorem eventually_mem_inputsDefined_llz (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : x ∈ inputsDefined A S θ) : ∀ᶠ θ' in 𝓝 θ, x ∈ inputsDefined A S θ' := by
  refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun t => ?_
  have h1 := analyticAt_pi_iff.1 (analyticAt_hidden_llz hA hf θ x h j) t
  exact h1.continuousAt.eventually_ne (h j t)

/-! ### The proposition -/

/-- **The proposition, part (ii), for `ε = 0`:** let `G β` be functions that depend on fewer than
`r` numbers `β`, where `V x` is the set of the `β` for which `G β` is defined at `x` and `β ↦ G β x`
is locally Lipschitz on it. For almost all weights `θ` no `β` has `G β = F_θ` at all inputs at which
`F_θ` is defined. -/
theorem ae_forall_exists_ne_eval_zero (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ inputsDefined A S θ) ∧
      r ≤ jacobianRank A S X θ)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hB : Module.finrank ℝ B < r) (V : Matrix T dIn ℝ → Set B)
    (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hG : ∀ x, LocallyLipschitzOn (V x) fun β => G β x) :
    ∀ᵐ θ ∂μ, ∀ β, ∃ x ∈ inputsDefined A S θ, β ∈ V x → G β x ≠ eval A S θ x := by
  refine ae_forall_exists_ne_of_locallyLipschitzOn μ (eval A S) (inputsDefined A S) G V hG ?_
  filter_upwards [hr] with θ ⟨n, X, hX, hrank⟩
  refine ⟨n, X, ?_, ?_, hB.trans_le hrank⟩
  · exact Filter.eventually_all.2 fun i => eventually_mem_inputsDefined_llz hA hf θ (X i) (hX i)
  · exact (AnalyticAt.pi fun i => analyticAt_eval_llz hA hf θ (X i) (hX i)).contDiffAt

/-- Fixing so many entries that fewer than `r` are left misses the function of almost all weights.
-/
private theorem ae_forall_exists_ne_of_fixed_llz (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ inputsDefined A S θ) ∧
      r ≤ jacobianRank A S X θ)
    (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ)
    (hI : Module.finrank ℝ (Params A dIn dOut) < I.card + r) :
    ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = c e) →
      ∃ x ∈ inputsDefined A S θ, x ∈ inputsDefined A S θ' → eval A S θ' x ≠ eval A S θ x := by
  classical
  have hB : Module.finrank ℝ ({e // e ∉ I} → ℝ) < r := by
    have h1 := Finset.card_le_univ I
    rw [Params.card_entry] at h1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
      Params.card_entry]
    omega
  -- the weights with the fixed entries, as a function of the free entries
  let w : ({e // e ∉ I} → ℝ) → Params A dIn dOut := fun β =>
    Params.entryEquiv.symm fun e => if h : e ∉ I then β ⟨e, h⟩ else c e
  have hw : ContDiff ℝ 1 w := by
    refine (LinearMap.toContinuousLinearMap
      (Params.entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).symm.toLinearMap).contDiff.comp ?_
    refine contDiff_pi.2 fun e => ?_
    by_cases h : e ∉ I
    · simp only [h, not_false_eq_true, dite_true]
      exact contDiff_apply ℝ (fun _ => ℝ) _
    · simp only [h, dite_false]
      exact contDiff_const
  have h := ae_forall_exists_ne_eval_zero hA hf μ hr hB
    (fun x => {β | x ∈ inputsDefined A S (w β)}) (fun β => eval A S (w β)) (fun x β hβ => by
      -- the output is `C¹` near weights at which the network is defined at `x`
      have h1 : ContDiffAt ℝ 1 (fun β => eval A S (w β) x) β :=
        (analyticAt_eval_llz hA hf (w β) x hβ).contDiffAt.comp β hw.contDiffAt
      obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩)
  filter_upwards [h] with θ hθ θ' hθ'
  have h1 : w (fun e => θ'.entry e) = θ' := by
    have h2 : (fun e => if h : e ∉ I then θ'.entry e else c e) = θ'.entry := by
      funext e
      by_cases h : e ∈ I
      · simp only [h, not_true_eq_false, dite_false, hθ' e h]
      · simp only [h, not_false_eq_true, dite_true]
    show Params.entryEquiv.symm (fun e => if h : e ∉ I then θ'.entry e else c e) = θ'
    rw [h2]
    exact Params.entryEquiv.symm_apply_apply θ'
  have h2 := hθ fun e => θ'.entry e
  simp only [h1] at h2
  exact h2

/-- **The proposition, part (i), for `ε = 0`:** a lossless parameter reduction fixes at most `P - r`
entries. -/
theorem IsLosslessReductionZero.card_add_le {μ : Measure (Params A dIn dOut)} [μ.IsAddHaarMeasure]
    {I : Finset (Params.Entry A dIn dOut)} {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReductionZero A S μ I c) (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ inputsDefined A S θ) ∧
      r ≤ jacobianRank A S X θ) :
    I.card + r ≤ Module.finrank ℝ (Params A dIn dOut) := by
  by_contra hlt
  have h1 := ae_forall_exists_ne_of_fixed_llz hA hf μ hr I c (not_le.1 hlt)
  have h2 : ∀ᵐ _θ ∂μ, False := by
    filter_upwards [h, h1] with θ ⟨θ', hθ', heq⟩ hθ
    obtain ⟨x, hx, hne⟩ := hθ θ' hθ'
    exact hne (heq x hx).1 (heq x hx).2
  rw [ae_iff] at h2
  simp only [not_false_eq_true, Set.ofPred_true] at h2
  exact NeZero.ne (μ Set.univ) h2

/-- **The proposition, part (iii), for `ε = 0`:** for almost all weights `θ`, all weights that
compute `F_θ` on the inputs at which it is defined have at least `r` nonzero entries. -/
theorem ae_forall_le_card_entry_ne_zero_zero (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ inputsDefined A S θ) ∧
      r ≤ jacobianRank A S X θ) :
    ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut,
      (∀ x ∈ inputsDefined A S θ, x ∈ inputsDefined A S θ' ∧ eval A S θ' x = eval A S θ x) →
      r ≤ Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0} := by
  classical
  have h : ∀ᵐ θ ∂μ, ∀ I : Finset (Params.Entry A dIn dOut),
      Module.finrank ℝ (Params A dIn dOut) < I.card + r →
      ∀ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = 0) →
        ∃ x ∈ inputsDefined A S θ, x ∈ inputsDefined A S θ' → eval A S θ' x ≠ eval A S θ x := by
    refine ae_all_iff.2 fun I => ?_
    by_cases hI : Module.finrank ℝ (Params A dIn dOut) < I.card + r
    · filter_upwards [ae_forall_exists_ne_of_fixed_llz hA hf μ hr I (fun _ => 0) hI] with θ hθ _
      exact hθ
    · exact Filter.Eventually.of_forall fun θ h => absurd h hI
  filter_upwards [h] with θ hθ θ' heq
  by_contra hlt
  have h1 := Fintype.card_subtype_compl fun e : Params.Entry A dIn dOut => θ'.entry e = 0
  have h2 := Fintype.card_subtype_le fun e : Params.Entry A dIn dOut => θ'.entry e = 0
  have h3 : (Finset.univ.filter fun e : Params.Entry A dIn dOut => θ'.entry e = 0).card
      = Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e = 0} :=
    (Fintype.card_subtype _).symm
  have h4 : Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0}
      = Fintype.card (Params.Entry A dIn dOut)
        - Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e = 0} := by
    convert h1
  obtain ⟨x, hx, hne⟩ := hθ (Finset.univ.filter fun e => θ'.entry e = 0)
    (by rw [h3, ← Params.card_entry]; omega) θ' (fun e he => (Finset.mem_filter.1 he).2)
  exact hne (heq x hx).1 (heq x hx).2

end Skips
