import SkipsLean.Lossless.Family
import SkipsLean.Lossless.Entries
import SkipsLean.Dimension.GenericRank

/-!
# No lossless reduction goes further

Paper (extended abstract): the proposition "No lossless reduction goes further".

A network with real-analytic blocks, with or without skips (any matrices `S ℓ` on the stream),
without normalization or under pre-RMSNorm with `ε > 0`, has the same functional dimension `r` at
almost all weights. In the theorems this is the hypothesis `funDim A S θ = r` for almost every `θ`,
the conclusion of the theorems on the functional dimension.

* `IsLosslessReduction A S μ I c`: a lossless parameter reduction. The entries in `I` are fixed to
  the values `c`, chosen in advance, and for almost all weights `θ` some weights with these entries
  compute the function `F_θ`.
* (i) `IsLosslessReduction.card_add_le`: it fixes at most `P - r` entries.
* (ii) `ae_forall_ne_eval`: functions that depend on fewer than `r` numbers in a locally Lipschitz
  way miss `F_θ` for almost all `θ`.
* (iii) `ae_forall_le_card_entry_ne_zero`: for almost all `θ`, all weights that compute `F_θ` have
  at least `r` nonzero entries.

Sard's theorem is not used.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- **Definition (Lossless parameter reduction).** Fixing the entries in `I` to the values `c` is
lossless if for almost all weights `θ` some weights with the values `c` at the entries in `I`
compute the same function. -/
def IsLosslessReduction (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) (I : Finset (Params.Entry A dIn dOut))
    (c : Params.Entry A dIn dOut → ℝ) : Prop :=
  ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = c e) ∧ eval A S θ' = eval A S θ

variable (A : Arch T d L) (S : Fin L → Matrix d d ℝ)

/-- **The proposition, part (ii):** let the functional dimension be `r` at almost all weights, and
let `G β`, `β ∈ V`, be functions of the input that depend on fewer than `r` numbers `β` in a locally
Lipschitz way. For almost all weights `θ` no `β` has `G β = F_θ`. -/
theorem ae_forall_ne_eval (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    {r : ℕ} (hr : ∀ᵐ θ ∂μ, funDim A S θ = r) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (hB : Module.finrank ℝ B < r) (V : Set B)
    (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval A S θ := by
  refine ae_forall_ne_of_locallyLipschitzOn μ (eval A S) G V hG ?_
  filter_upwards [hr] with θ hθ
  -- a batch on which the rank of the Jacobian is the functional dimension
  obtain ⟨n, X, hX⟩ := exists_jacobianRank_eq_funDim (S := S) θ
  refine ⟨n, X, ?_, ?_⟩
  · exact (AnalyticAt.pi fun i =>
      analyticOnNhd_eval_params A S hf hχ (X i) θ (Set.mem_univ θ)).contDiffAt
  · exact hB.trans_eq (hθ.symm.trans hX.symm)

/-- The output at an input depends on the entries that are not fixed in a locally Lipschitz way. -/
private theorem locallyLipschitz_eval_free_ll (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) [DecidableEq (Params.Entry A dIn dOut)]
    (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ) (x : Matrix T dIn ℝ) :
    LocallyLipschitz fun β : {e // e ∉ I} → ℝ => eval A S (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A dIn dOut) x := by
  -- the output is analytic in the weights, and the weights are affine in the free entries
  have h1 : ContDiff ℝ 1 (fun θ : Params A dIn dOut => eval A S θ x) :=
    contDiff_iff_contDiffAt.2 fun θ =>
      (analyticOnNhd_eval_params A S hf hχ x θ (Set.mem_univ θ)).contDiffAt
  have h2 : ContDiff ℝ 1 (fun β : {e // e ∉ I} → ℝ => (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A dIn dOut)) := by
    refine (LinearMap.toContinuousLinearMap
      (Params.entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).symm.toLinearMap).contDiff.comp ?_
    refine contDiff_pi.2 fun e => ?_
    by_cases h : e ∉ I
    · simp only [h, not_false_eq_true, dite_true]
      exact contDiff_apply ℝ (fun _ => ℝ) _
    · simp only [h, dite_false]
      exact contDiff_const
  exact (h1.comp h2).locallyLipschitz

/-- Fixing so many entries that fewer than `r` are left misses the function of almost all weights.
-/
private theorem ae_forall_ne_of_fixed_ll (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    {r : ℕ} (hr : ∀ᵐ θ ∂μ, funDim A S θ = r) (I : Finset (Params.Entry A dIn dOut))
    (c : Params.Entry A dIn dOut → ℝ)
    (hI : Module.finrank ℝ (Params A dIn dOut) < I.card + r) :
    ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = c e) → eval A S θ' ≠ eval A S θ := by
  classical
  have hB : Module.finrank ℝ ({e // e ∉ I} → ℝ) < r := by
    have h1 := Finset.card_le_univ I
    rw [Params.card_entry] at h1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
      Params.card_entry]
    omega
  have h := ae_forall_ne_eval A S hf hχ μ hr hB Set.univ _
    fun x => (locallyLipschitz_eval_free_ll A S hf hχ I c x).locallyLipschitzOn
  filter_upwards [h] with θ hθ θ' hθ' heq
  -- `θ'` is the point of the family at its own free entries
  refine hθ (fun e => θ'.entry e) (Set.mem_univ _) ?_
  have h1 : (fun e => if h : e ∉ I then θ'.entry e else c e) = θ'.entry := by
    funext e
    by_cases h : e ∈ I
    · simp only [h, not_true_eq_false, dite_false, hθ' e h]
    · simp only [h, not_false_eq_true, dite_true]
  have h2 : (Params.entryEquiv.symm θ'.entry : Params A dIn dOut) = θ' :=
    Params.entryEquiv.symm_apply_apply θ'
  show eval A S (Params.entryEquiv.symm (fun e => if h : e ∉ I then θ'.entry e else c e)) = _
  rw [h1, h2, heq]

variable {A S}

/-- **The proposition, part (i):** a lossless parameter reduction fixes at most `P - r` entries,
where `r` is the functional dimension at almost all weights. -/
theorem IsLosslessReduction.card_add_le {μ : Measure (Params A dIn dOut)} [μ.IsAddHaarMeasure]
    {I : Finset (Params.Entry A dIn dOut)} {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReduction A S μ I c) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {r : ℕ} (hr : ∀ᵐ θ ∂μ, funDim A S θ = r) :
    I.card + r ≤ Module.finrank ℝ (Params A dIn dOut) := by
  by_contra hlt
  -- otherwise almost no weights have the function of weights with the fixed entries
  have h1 := ae_forall_ne_of_fixed_ll A S hf hχ μ hr I c (not_le.1 hlt)
  have h2 : ∀ᵐ _θ ∂μ, False := by
    filter_upwards [h, h1] with θ ⟨θ', hθ', heq⟩ hθ
    exact hθ θ' hθ' heq
  rw [ae_iff] at h2
  simp only [not_false_eq_true, Set.ofPred_true] at h2
  exact NeZero.ne (μ Set.univ) h2

/-- **The proposition, part (i), with the number of symmetries:** if the functional dimension is
`P - K` at almost all weights, in the form of the theorems on the functional dimension, a lossless
parameter reduction fixes at most `K` entries. -/
theorem IsLosslessReduction.card_le {μ : Measure (Params A dIn dOut)} [μ.IsAddHaarMeasure]
    {I : Finset (Params.Entry A dIn dOut)} {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReduction A S μ I c) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {K : ℕ}
    (hK : ∀ᵐ θ ∂μ, funDim A S θ + K = Module.finrank ℝ (Params A dIn dOut)) : I.card ≤ K := by
  have h1 := h.card_add_le hf hχ (r := Module.finrank ℝ (Params A dIn dOut) - K)
    (hK.mono fun θ hθ => by omega)
  obtain ⟨θ, hθ⟩ := hK.exists
  omega

variable (A S)

/-- **The proposition, part (iii):** for almost all weights `θ`, all weights that compute `F_θ` have
at least `r` nonzero entries, where `r` is the functional dimension at almost all weights. -/
theorem ae_forall_le_card_entry_ne_zero (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    {r : ℕ} (hr : ∀ᵐ θ ∂μ, funDim A S θ = r) :
    ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut, eval A S θ' = eval A S θ →
      r ≤ Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0} := by
  classical
  -- one null set for each of the finitely many sets `I` of zeros that leaves fewer than `r` entries
  have h : ∀ᵐ θ ∂μ, ∀ I : Finset (Params.Entry A dIn dOut),
      Module.finrank ℝ (Params A dIn dOut) < I.card + r →
      ∀ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = 0) → eval A S θ' ≠ eval A S θ := by
    refine ae_all_iff.2 fun I => ?_
    by_cases hI : Module.finrank ℝ (Params A dIn dOut) < I.card + r
    · filter_upwards [ae_forall_ne_of_fixed_ll A S hf hχ μ hr I (fun _ => 0) hI] with θ hθ _
      exact hθ
    · exact Filter.Eventually.of_forall fun θ h => absurd h hI
  filter_upwards [h] with θ hθ θ' heq
  by_contra hlt
  -- the zeros of `θ'` form such a set
  refine hθ (Finset.univ.filter fun e => θ'.entry e = 0) ?_ θ'
    (fun e he => (Finset.mem_filter.1 he).2) heq
  have h1 := Fintype.card_subtype_compl fun e : Params.Entry A dIn dOut => θ'.entry e = 0
  have h2 := Fintype.card_subtype_le fun e : Params.Entry A dIn dOut => θ'.entry e = 0
  have h3 : (Finset.univ.filter fun e : Params.Entry A dIn dOut => θ'.entry e = 0).card
      = Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e = 0} :=
    (Fintype.card_subtype _).symm
  have h4 : Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0}
      = Fintype.card (Params.Entry A dIn dOut)
        - Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e = 0} := by
    convert h1
  rw [h3, ← Params.card_entry]
  omega

end Skips
