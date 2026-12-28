import LSTM.Consequences
import LSTM.MainWordsSkip

/-!
# Language models: no lossless reduction goes further

Paper, Section 6: "By [Proposition 7 of the companion paper], whose proof uses only that the outputs
are analytic in the weights, no reduction that keeps the function can fix more entries. A model with
fewer parameters than the functional dimension, whose outputs are locally Lipschitz in its
parameters, computes the function of the network only for a set of weights of measure zero."

`Consequences.lean` has this for the networks of Theorem 1 and Proposition 3. Here it is stated for
language models, with the counts of Proposition 8: with a softmax at the end, with and without a
bias in the readout, and without or with a skip at the first layer. The function of a language model
is its output on all sequences of words.

* `redundantWords`: the number of redundant parameters of Proposition 8, all parts together.
* `exists_funDimWords_languageModel`: Proposition 8 for language models in this form.
* `no_further_reduction_words`, `no_smaller_model_words`: the two sentences for language models.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d L T : ℕ}

open Classical in
/-- **The number of redundant parameters of a language model,** Proposition 8 (a), (b) and (c): the
segment `{h_0}` contributes `d² + d` in the place of `dim 𝔤` if the first layer has no skip, and
otherwise there are the `d` more of part (b); the softmax adds `d`, and one more with a bias. -/
noncomputable def redundantWords (d : ℕ) (bias : Bool) (χ : HiddenNorm (L + 1))
    (layers : Fin (L + 1) → Layer) (skips : Fin (L + 1) → Skip) : ℕ :=
  (if skips 0 = .none then (numFree layers skips - 1) * χ.dim d + (d ^ 2 + d)
    else numFree layers skips * χ.dim d + numShifts d bias χ skips)
    + ∑ ℓ, (layers ℓ).numSlstm d + (d + bias.toNat)

/-- **Proposition 8 for language models,** with and without a skip at the first layer, which is an
LSTM layer without peephole weights. -/
theorem exists_funDimWords_languageModel (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) (skips : Fin (L + 1) → Skip)
    {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ dOut ≥ d + 1, ∀ (bias : Bool)
      (μ : Measure (WordWeights d nV dOut bias χ layers skips)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (languageModel bias χ layers skips T) θ
          + redundantWords d bias χ layers skips
        = numWordParams d nV dOut bias layers skips := by
  by_cases hs : skips 0 = .none
  · obtain ⟨n₀, h⟩ := exists_funDimWords hd hT hl h0 hs hχ
    refine ⟨n₀, fun nV hV dOut hOut bias μ _ => ?_⟩
    filter_upwards [(h nV hV dOut bias μ).2 hOut] with θ h1
    rw [redundantWords, ite_eq_left hs]
    omega
  · obtain ⟨n₀, h⟩ := exists_funDimWords_skip hd hT hl h0 hs hχ
    refine ⟨n₀, fun nV hV dOut hOut bias μ _ => ?_⟩
    filter_upwards [(h nV hV dOut bias μ).2 hOut] with θ h1
    rw [redundantWords, ite_eq_right hs]
    omega

/-! ### The outputs as functions of the weights -/

/-- The softmax of the rows is a smooth function. -/
private theorem contDiff_softmaxRows {T dOut : Type} [Fintype T] [Fintype dOut] :
    ContDiff ℝ 1 (Skips.softmaxRows : Matrix T dOut ℝ → Matrix T dOut ℝ) := by
  have h1 : ∀ t j, ContDiff ℝ 1 fun Z : Matrix T dOut ℝ => Real.exp (Z t j) := fun t j =>
    Real.contDiff_exp.comp (contDiff_apply_apply ℝ t j)
  refine contDiff_pi.2 fun t => contDiff_pi.2 fun j => ?_
  refine (h1 t j).div (ContDiff.sum fun k _ => h1 t k) fun Z => ?_
  exact (Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne'

/-- The outputs of a language model are smooth functions of its weights. -/
private theorem contDiff_languageModel {nV dOut : ℕ} (bias : Bool) {χ : HiddenNorm L} (hχ : χ.Pos)
    (layers : Fin L → Layer) (skips : Fin L → Skip) (x : Matrix (Fin T) (Fin nV) ℝ) :
    ContDiff ℝ 1 fun θ : WordWeights d nV dOut bias χ layers skips =>
      languageModel bias χ layers skips T θ x := by
  have h1 := WordNetwork.analyticOnNhd_readFam (β := Fin bias.toNat) (dOut := Fin dOut)
    (fun ℓ => ((layers ℓ).block_hasSymmetries (d := d) (skips ℓ) (hχ ℓ.castSucc)).analytic)
    (hχ (Fin.last L)) T x
  exact contDiff_softmaxRows.comp (contDiff_iff_contDiffAt.2 fun θ =>
    (h1 θ (Set.mem_univ θ)).contDiffAt)

/-- The rank of the derivative does not change when a linear map with a linear left inverse
follows. -/
private theorem finrank_range_fderiv_comp_cw {P Y Y' : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] {f : P → Y} (A : Y →L[ℝ] Y') (B : Y' →L[ℝ] Y) (hBA : ∀ y, B (A y) = y)
    {θ : P} (hf : DifferentiableAt ℝ f θ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun q => A (f q)) θ).toLinearMap)
      = Module.finrank ℝ (LinearMap.range (fderiv ℝ f θ).toLinearMap) := by
  have hinj : Function.Injective A.toLinearMap := Function.LeftInverse.injective hBA
  have h : (fderiv ℝ (fun q => A (f q)) θ).toLinearMap
      = A.toLinearMap ∘ₗ (fderiv ℝ f θ).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (A.hasFDerivAt.comp θ hf.hasFDerivAt).fderiv
  rw [h, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- Helper: a model with fewer parameters than the functional dimension on words misses the function
of almost all weights on some sequence of words. -/
private theorem ae_exists_ne_words {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] {nV dOut : ℕ} (μ : Measure P)
    [μ.IsAddHaarMeasure] (F : P → Matrix (Fin T) (Fin nV) ℝ → Matrix (Fin T) (Fin dOut) ℝ)
    (hF : ∀ x, ContDiff ℝ 1 fun θ => F θ x)
    (M : B → (Fin T → Fin nV) → Matrix (Fin T) (Fin dOut) ℝ) (V : Set B)
    (hM : ∀ c, LocallyLipschitzOn V fun β => M β c)
    (hr : ∀ᵐ θ ∂μ, Module.finrank ℝ B < funDimWords F θ) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, ∃ c, M β c ≠ F θ (Skips.oneHot c) := by
  have h := Skips.ae_forall_ne_of_locallyLipschitzOn μ (fun θ c => F θ (Skips.oneHot c)) M V hM ?_
  · filter_upwards [h] with θ hθ β hβ
    by_contra hc
    push Not at hc
    exact hθ β hβ (funext hc)
  · filter_upwards [hr] with θ hθ
    -- all sequences of words, as one batch
    let e := Fintype.equivFin (Fin T → Fin nV)
    have h1 : ContDiff ℝ 1 (onWords F) := contDiff_pi.2 fun c => hF (Skips.oneHot c)
    have h2 := finrank_range_fderiv_comp_cw
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm i) :
        ((Fin T → Fin nV) → Matrix (Fin T) (Fin dOut) ℝ) →L[ℝ]
          (Fin (Fintype.card (Fin T → Fin nV)) → Matrix (Fin T) (Fin dOut) ℝ))
      (ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (e c))
      (fun g => funext fun c => congrArg g (e.symm_apply_apply c))
      ((h1.differentiable one_ne_zero) θ)
    refine ⟨Fintype.card (Fin T → Fin nV), e.symm,
      (contDiff_pi.2 fun i => hF (Skips.oneHot (e.symm i))).contDiffAt, ?_⟩
    exact hθ.trans_eq h2.symm

/-- **No reduction of a language model fixes more entries:** if a reduction leaves the weights
`p + j β` with fewer free numbers `β` than the functional dimension, then for almost all weights `θ`
none of them has the function of `θ` on all sequences of words. -/
theorem no_further_reduction_words (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) (skips : Fin (L + 1) → Skip)
    {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ dOut ≥ d + 1, ∀ (bias : Bool)
      (μ : Measure (WordWeights d nV dOut bias χ layers skips)) [μ.IsAddHaarMeasure]
      (p : WordWeights d nV dOut bias χ layers skips)
      (j : B →ₗ[ℝ] WordWeights d nV dOut bias χ layers skips),
      Module.finrank ℝ B + redundantWords d bias χ layers skips
        < numWordParams d nV dOut bias layers skips →
      ∀ᵐ θ ∂μ, ∀ β, ∃ c : Fin T → Fin nV,
        languageModel bias χ layers skips T (p + j β) (Skips.oneHot c)
          ≠ languageModel bias χ layers skips T θ (Skips.oneHot c) := by
  obtain ⟨n₀, h⟩ := exists_funDimWords_languageModel hd hT hl h0 skips hχ
  refine ⟨n₀, fun nV hV dOut hOut bias μ _ p j hB => ?_⟩
  have h1 := ae_exists_ne_words μ (languageModel bias χ layers skips T)
    (contDiff_languageModel bias hχ layers skips)
    (fun β c => languageModel bias χ layers skips T (p + j β) (Skips.oneHot c)) Set.univ
    (fun c => ?_) ?_
  · filter_upwards [h1] with θ hθ β
    exact hθ β trivial
  · -- the outputs are smooth in `β`, so they are locally Lipschitz
    have h2 : ContDiff ℝ 1 fun β : B =>
        languageModel bias χ layers skips T (p + j β) (Skips.oneHot c) :=
      (contDiff_languageModel bias hχ layers skips (Skips.oneHot c)).comp
        (contDiff_const.add (LinearMap.toContinuousLinearMap j).contDiff)
    exact h2.locallyLipschitz.locallyLipschitzOn
  · filter_upwards [h nV hV dOut hOut bias μ] with θ hθ
    omega

/-- **No smaller model:** if the outputs of another model `M` on all sequences of words are locally
Lipschitz in its parameters `β`, and `β` has fewer coordinates than the functional dimension, then
for almost all weights `θ` no parameters `β` give the model the function of `θ`. -/
theorem no_smaller_model_words (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) (skips : Fin (L + 1) → Skip)
    {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ dOut ≥ d + 1, ∀ (bias : Bool)
      (μ : Measure (WordWeights d nV dOut bias χ layers skips)) [μ.IsAddHaarMeasure]
      (M : B → (Fin T → Fin nV) → Matrix (Fin T) (Fin dOut) ℝ) (V : Set B),
      (∀ c, LocallyLipschitzOn V fun β => M β c) →
      Module.finrank ℝ B + redundantWords d bias χ layers skips
        < numWordParams d nV dOut bias layers skips →
      ∀ᵐ θ ∂μ, ∀ β ∈ V, ∃ c : Fin T → Fin nV,
        M β c ≠ languageModel bias χ layers skips T θ (Skips.oneHot c) := by
  obtain ⟨n₀, h⟩ := exists_funDimWords_languageModel hd hT hl h0 skips hχ
  refine ⟨n₀, fun nV hV dOut hOut bias μ _ M V hM hB => ?_⟩
  refine ae_exists_ne_words μ (languageModel bias χ layers skips T)
    (contDiff_languageModel bias hχ layers skips) M V hM ?_
  filter_upwards [h nV hV dOut hOut bias μ] with θ hθ
  omega

end LSTM
