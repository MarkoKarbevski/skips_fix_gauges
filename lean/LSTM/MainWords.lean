import LSTM.Main
import LSTM.Cells.Regular
import LSTM.Words.FirstLayer
import LSTM.Words.Network

/-!
# Language models: Proposition 8 (a) and (c), and Theorem 5

Paper, **Theorem 5** (Language models): "Let the layers be those of Proposition 3, and let the first
one be an LSTM layer without peephole weights and without a skip. Let the network read words and end
with a readout with a bias and a softmax, with `d_out ≥ d + 1`. If the vocabulary is large enough,
the number of redundant parameters is, for almost all weights,

  `(F - 1) d² + n_s + (d² + d) + (d + 1)`   and   `(F - 1) d (d - 1)/2 + n_s + (d² + d) + (d + 1)`,

without normalization and under pre-RMSNorm."

**Proposition 8** (Networks that read words) has the cases one by one: "(a) If the first layer has
no skip, the free segment `{h_0}` contributes `d² + d` in the place of `dim 𝔤`. […] (c) If the
network ends with a softmax and `d_out ≥ d + 1`, there are `d` more, and one more if the readout has
a bias."

The vocabulary has `nV` words. The functional dimension is `LinearHybrid.funDimWords`, the rank of
the Jacobian of the outputs on all sequences of `T` words.

* `WordWeights`: the weights of a network that reads words: the table, those of the layers and their
  skips, and the readout, which has one more row for a bias.
* `wordNetwork`, `languageModel`: the network without and with a softmax at the end.
* `exists_funDimWords`: **Proposition 8 (a) and (c),** with one bound on the vocabulary for all
  numbers of outputs, with and without a bias and a softmax.
* `funDimWords_languageModel_none`, `funDimWords_languageModel_rms`: **Theorem 5.**
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d L T : ℕ}

/-! ### The layers -/

/-- **An LSTM layer without peephole weights and without a skip** has the property that the theorem
on words needs of the first layer. -/
theorem Layer.block_readsWords (l : Layer) (hl : l.IsLstm) (hd : 1 ≤ d) (hs : l.InScope d)
    {χ : Normalization} (hχ : χ.Pos) : (l.block d χ .none).ReadsWords l.IsPlain χ := by
  have hK1 : ∀ n : ℕ, ∃ K' : Matrix (Fin n) (Fin n) ℝ, K' * (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    fun n => ⟨1, one_mul 1⟩
  cases l with
  | lstm p =>
    cases p with
    | true => exact hl.elim
    | false =>
      have h1 : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val 0 = 1 := Slot.val_fixed _ _
      refine lstm_readsWords (p₀ := (0 : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q)) (ι := id)
        rfl rfl analyticOnNhd_const ?_ (fun j h => ?_) (hK1 d) rfl rfl hχ fun _ => rfl
      · rw [h1]
        rfl
      · have h2 := congrFun h j
        rw [h1, Matrix.one_apply_eq] at h2
        exact one_ne_zero h2
  | projectedLstm n r p =>
    obtain ⟨P, hι, hP, hrow⟩ := exists_projection hd hs
    have h2 : (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).val P = P := Slot.val_trained P
    cases p with
    | true => exact hl.elim
    | false =>
      cases r with
      | true =>
        exact lstm_readsWords (p₀ := P) (ι := Fin.castLE hs) rfl rfl analyticOnNhd_id
          (h2.symm ▸ hι) (h2.symm ▸ hrow) (h2.symm ▸ hP) rfl rfl hχ fun h => h.elim
      | false =>
        exact lstm_readsWords (p₀ := P) (ι := Fin.castLE hs) rfl rfl analyticOnNhd_const
          (h2.symm ▸ hι) (h2.symm ▸ hrow) (hK1 n) rfl rfl hχ fun h => h.elim
  | gru => exact hl.elim
  | slstm => exact hl.elim
  | projectedSlstm n r => exact hl.elim

/-- **Every layer in the scope is regular everywhere at some weights.** -/
theorem Layer.block_everywhereRegular (l : Layer) (hs : l.InScope d) (s : Skip) {χ : Normalization}
    (hχ : χ.Pos) : (l.block d χ s).EverywhereRegular := by
  -- the projection picks the first `d` cells, all cells of a plain layer
  have h1 : ∃ p₀, (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val p₀ = pick id :=
    ⟨0, (Slot.val_fixed _ _).trans (Matrix.ext fun j k => Matrix.one_apply)⟩
  have h2 : ∀ {n : ℕ} (ι : Fin d → Fin n),
      ∃ p₀, (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).val p₀ = pick ι :=
    fun ι => ⟨pick ι, Slot.val_trained _⟩
  have h3 : ∃ a₀, (s.slot d).val a₀ = 0 ∨ IsUnit ((s.slot d).val a₀).det := by
    obtain ⟨a₀, h, -⟩ := exists_skip_value (d := d) s
    exact ⟨a₀, h.imp And.left id⟩
  have hpeep : ∀ n p, (peepholeSlot n p).base = 0 := fun n p => by cases p <;> rfl
  cases l with
  | lstm p =>
    have hC := lstm_symmetric (d := Fin d) (ρ := Fin d) (peepholeSlot d p)
    have h4 := lstm_canIgnore (d := Fin d) (ρ := Fin d) (hpeep d p)
    have h5 := lstm_canPass (d := Fin d) (ρ := Fin d) (hpeep d p) Function.injective_id
    exact cellBlock_everywhereRegular (read := fun _ => 1) (write := .fixed 1)
      (skip := s.slot d) (hC.analytic 2) h4 h5 h1 h3 hχ
  | projectedLstm n r p =>
    have hι := Fin.castLE_injective hs
    cases r with
    | true =>
      have hC := lstm_symmetric (d := Fin d) (ρ := Fin d) (peepholeSlot n p)
      have h4 := lstm_canIgnore (d := Fin d) (ρ := Fin d) (hpeep n p)
      have h5 := lstm_canPass (d := Fin d) (ρ := Fin d) (hpeep n p) hι
      exact cellBlock_everywhereRegular (read := id) (write := .trained)
        (skip := s.slot d) (hC.analytic 2) h4 h5 (h2 _) h3 hχ
    | false =>
      have hC := lstm_symmetric (d := Fin d) (ρ := Fin n) (peepholeSlot n p)
      have h4 := lstm_canIgnore (d := Fin d) (ρ := Fin n) (hpeep n p)
      have h5 := lstm_canPass (d := Fin d) (ρ := Fin n) (hpeep n p) hι
      exact cellBlock_everywhereRegular (read := fun _ => 1) (write := .trained)
        (skip := s.slot d) (hC.analytic 2) h4 h5 (h2 _) h3 hχ
  | gru =>
    have hC := gru_symmetric (d := Fin d) (n := Fin d)
    have h4 := gru_canIgnore (d := Fin d) (n := Fin d)
    exact cellBlock_everywhereRegular (read := fun _ => 1) (write := .fixed 1)
      (skip := s.slot d) (hC.analytic 2) h4 gru_canPass h1 h3 hχ
  | slstm =>
    have hC := slstm_symmetric (d := Fin d) (n := Fin d) (ρ := Fin d)
    have h4 := slstm_canIgnore (d := Fin d) (n := Fin d) (ρ := Fin d)
    have h5 := slstm_canPass (d := Fin d) (n := Fin d) (ρ := Fin d) Function.injective_id
    exact cellBlock_everywhereRegular (read := fun _ => 1) (write := .fixed 1)
      (skip := s.slot d) (hC.analytic 2) h4 h5 h1 h3 hχ
  | projectedSlstm n r =>
    have hι := Fin.castLE_injective hs
    cases r with
    | true =>
      have hC := slstm_symmetric (d := Fin d) (n := Fin n) (ρ := Fin d)
      have h4 := slstm_canIgnore (d := Fin d) (n := Fin n) (ρ := Fin d)
      have h5 := slstm_canPass (d := Fin d) (n := Fin n) (ρ := Fin d) hι
      exact cellBlock_everywhereRegular (read := id) (write := .trained)
        (skip := s.slot d) (hC.analytic 2) h4 h5 (h2 _) h3 hχ
    | false =>
      have hC := slstm_symmetric (d := Fin d) (n := Fin n) (ρ := Fin n)
      have h4 := slstm_canIgnore (d := Fin d) (n := Fin n) (ρ := Fin n)
      have h5 := slstm_canPass (d := Fin d) (n := Fin n) (ρ := Fin n) hι
      exact cellBlock_everywhereRegular (read := fun _ => 1) (write := .trained)
        (skip := s.slot d) (hC.analytic 2) h4 h5 (h2 _) h3 hχ

/-! ### The networks -/

/-- **The weights of a network that reads words:** the table of the word vectors and the weights of
the layers and their skips, and the readout, which has one more row for the bias if `bias` is
true. -/
abbrev WordWeights (d nV dOut : ℕ) (bias : Bool) (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) : Type :=
  ReadParams (Matrix (Fin nV) (Fin d) ℝ
      × BlockWts fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ))
    (Fin d ⊕ Fin bias.toNat) (Fin dOut)

/-- **The network of equation (2) that reads words,** with a readout with or without a bias. -/
noncomputable def wordNetwork {nV dOut : ℕ} (bias : Bool) (χ : HiddenNorm L)
    (layers : Fin L → Layer) (skips : Fin L → Skip) (T : ℕ)
    (θ : WordWeights d nV dOut bias χ layers skips) (x : Matrix (Fin T) (Fin nV) ℝ) :
    Matrix (Fin T) (Fin dOut) ℝ :=
  readFam (Fin bias.toNat) (wordRead (fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ))
    (χ (Fin.last L)) T) θ x

/-- **The same with a softmax at the end.** -/
noncomputable def languageModel {nV dOut : ℕ} (bias : Bool) (χ : HiddenNorm L)
    (layers : Fin L → Layer) (skips : Fin L → Skip) (T : ℕ)
    (θ : WordWeights d nV dOut bias χ layers skips) (x : Matrix (Fin T) (Fin nV) ℝ) :
    Matrix (Fin T) (Fin dOut) ℝ :=
  Skips.softmaxRows (wordNetwork bias χ layers skips T θ x)

/-- The number of parameters of a network that reads words. -/
def numWordParams (d nV dOut : ℕ) (bias : Bool) (layers : Fin L → Layer) (skips : Fin L → Skip) :
    ℕ :=
  nV * d + ∑ ℓ, ((layers ℓ).numParams d + (skips ℓ).numParams d) + (d + bias.toNat) * dOut

/-- **The number of parameters** is the dimension of the space of the weights. -/
theorem finrank_wordWeights {nV dOut : ℕ} (bias : Bool) (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) : Module.finrank ℝ (WordWeights d nV dOut bias χ layers skips)
      = numWordParams d nV dOut bias layers skips := by
  have h1 : ∀ m n : Type, [Fintype m] → [Fintype n] →
      Module.finrank ℝ (Matrix m n ℝ) = Fintype.card m * Fintype.card n := fun m n _ _ => by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
  rw [show Module.finrank ℝ (WordWeights d nV dOut bias χ layers skips)
    = Module.finrank ℝ ((Matrix (Fin nV) (Fin d) ℝ
      × (∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt))
        × Matrix (Fin d ⊕ Fin bias.toNat) (Fin dOut) ℝ) from rfl]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, h1, h1,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Finset.sum_congr rfl fun ℓ _ => (layers ℓ).finrank_block (skips ℓ) (χ ℓ.castSucc)]
  rfl

/-- **Proposition 8 (a) and (c).** Let the first layer be an LSTM layer without peephole weights and
without a skip. There is one bound `n₀` for all numbers of outputs, with and without a bias in the
readout and a softmax at the end, such that for at least `n₀` words and almost all weights the
functional dimension on all sequences of words is as claimed. -/
theorem exists_funDimWords (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) {skips : Fin (L + 1) → Skip}
    (hs : skips 0 = .none) {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ (dOut : ℕ) (bias : Bool)
      (μ : Measure (WordWeights d nV dOut bias χ layers skips)) [μ.IsAddHaarMeasure],
      (d ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (wordNetwork bias χ layers skips T) θ
          + ((numFree layers skips - 1) * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d))
        = numWordParams d nV dOut bias layers skips) ∧
      (d + 1 ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (languageModel bias χ layers skips T) θ
          + ((numFree layers skips - 1) * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d)
            + (d + bias.toNat))
        = numWordParams d nV dOut bias layers skips) := by
  classical
  -- the segment `{h_0}` is free, and the others are the later ones
  have ht : ¬ (links layers skips 0).tied := fun h => by
    have h1 : skips 0 = .identity := h
    rw [hs] at h1
    cases h1
  have hF : numFree layers skips - 1 = laterFree (links layers skips) := by
    rw [numFree, freeSegments_eq, ite_eq_left ((firstFree_succ _).2 fun h => absurd h ht),
      Nat.add_sub_cancel]
  have hsym : (layers 0).numSlstm d = 0 := by
    revert h0
    cases layers 0 with
    | slstm => exact fun h => h.elim
    | projectedSlstm n r => exact fun h => h.elim
    | _ => exact fun _ => rfl
  have h1 : ∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).HasSymmetries
      ((χ (Fin.last (L + 1))).lie (Fin d)) (links layers skips ℓ) ((layers ℓ).numSlstm d) :=
    fun ℓ => by
      rw [HiddenNorm.lie_get, ← HiddenNorm.lie_get (Fin d) χ ℓ.castSucc]
      exact (layers ℓ).block_hasSymmetries (skips ℓ) (hχ _)
  have h2 : ∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Passes
      ((χ (Fin.last (L + 1))).dim (Fintype.card (Fin d))) (links layers skips ℓ)
        ((layers ℓ).numSlstm d) := fun ℓ => by
    rw [Fintype.card_fin, HiddenNorm.dim_get, ← HiddenNorm.dim_get χ ℓ.castSucc]
    exact (layers ℓ).block_passes hd (hl ℓ) (skips ℓ) (hχ _)
  have h3 : ((layers 0).block d (χ (0 : Fin (L + 1)).castSucc) (skips 0)).ReadsWords
      (links layers skips 0).plain (χ (0 : Fin (L + 1)).castSucc) := by
    rw [hs]
    exact (layers 0).block_readsWords h0 hd (hl 0) (hχ _)
  -- one bound for a readout with and without a bias
  have key : ∀ bias : Bool, ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ (dOut : ℕ)
      (μ : Measure (WordWeights d nV dOut bias χ layers skips)) [μ.IsAddHaarMeasure],
      (d ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (wordNetwork bias χ layers skips T) θ
          + ((numFree layers skips - 1) * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d))
        = numWordParams d nV dOut bias layers skips) ∧
      (d + 1 ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (languageModel bias χ layers skips T) θ
          + ((numFree layers skips - 1) * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d)
            + (d + bias.toNat))
        = numWordParams d nV dOut bias layers skips) := fun bias => by
    have hβ : Subsingleton (Fin bias.toNat) := by
      cases bias
      · exact (inferInstance : Subsingleton (Fin 0))
      · exact (inferInstance : Subsingleton (Fin 1))
    obtain ⟨n₀, h4⟩ := exists_ae_funDimWords_wordRead (β := Fin bias.toNat)
      (b := fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)) (hχ (Fin.last (L + 1)))
        (hχ (0 : Fin (L + 1)).castSucc) hT h1 h2
          (fun ℓ => (layers ℓ.succ).block_everywhereRegular (hl _) (skips _) (hχ _)) h3 ht hsym
    refine ⟨n₀, fun nV hV dOut μ _ => ?_⟩
    obtain ⟨h5, h6⟩ := h4 (Fin nV) (by rwa [Fintype.card_fin]) (Fin dOut) μ
    have hN : Fintype.card (Fin d) ^ 2 + Fintype.card (Fin d) + (laterFree (links layers skips)
        * (χ (Fin.last (L + 1))).dim (Fintype.card (Fin d)) + ∑ ℓ, (layers ℓ).numSlstm d)
        = (numFree layers skips - 1) * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d) := by
      rw [hF, Fintype.card_fin, HiddenNorm.dim_get]
      ring
    constructor
    · intro hOut
      filter_upwards [h5 (by rwa [Fintype.card_fin, Fintype.card_fin])] with θ h7
      rw [hN] at h7
      exact h7.trans (finrank_wordWeights bias χ layers skips)
    · intro hOut
      filter_upwards [h6 (by rwa [Fintype.card_fin, Fintype.card_fin])] with θ h7
      rw [hN, Fintype.card_fin, Fintype.card_fin, add_comm (d + bias.toNat)] at h7
      exact h7.trans (finrank_wordWeights bias χ layers skips)
  obtain ⟨n₁, h4⟩ := key true
  obtain ⟨n₂, h5⟩ := key false
  refine ⟨max n₁ n₂, fun nV hV dOut bias μ _ => ?_⟩
  cases bias with
  | true => exact h4 nV ((le_max_left _ _).trans hV) dOut μ
  | false => exact h5 nV ((le_max_right _ _).trans hV) dOut μ

/-- **Theorem 5 without normalization.** -/
theorem funDimWords_languageModel_none (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) {skips : Fin (L + 1) → Skip}
    (hs : skips 0 = .none) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ dOut ≥ d + 1,
      ∀ (μ : Measure (WordWeights d nV dOut true .none layers skips)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (languageModel true .none layers skips T) θ
          + ((numFree layers skips - 1) * d ^ 2 + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d)
            + (d + 1))
        = numWordParams d nV dOut true layers skips := by
  obtain ⟨n₀, h⟩ := exists_funDimWords hd hT hl h0 hs (χ := .none) fun _ => trivial
  exact ⟨n₀, fun nV hV dOut hOut μ _ => (h nV hV dOut true μ).2 hOut⟩

/-- **Theorem 5 under pre-RMSNorm.** -/
theorem funDimWords_languageModel_rms (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) {skips : Fin (L + 1) → Skip}
    (hs : skips 0 = .none) {ε : Fin (L + 1 + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ dOut ≥ d + 1,
      ∀ (μ : Measure (WordWeights d nV dOut true (.rms ε) layers skips)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (languageModel true (.rms ε) layers skips T) θ
          + ((numFree layers skips - 1) * (d * (d - 1) / 2) + ∑ ℓ, (layers ℓ).numSlstm d
            + (d ^ 2 + d) + (d + 1))
        = numWordParams d nV dOut true layers skips := by
  obtain ⟨n₀, h⟩ := exists_funDimWords hd hT hl h0 hs (χ := .rms ε) hε
  exact ⟨n₀, fun nV hV dOut hOut μ _ => (h nV hV dOut true μ).2 hOut⟩

end LSTM
