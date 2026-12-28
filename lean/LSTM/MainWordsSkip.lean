import LSTM.Cells.Shifts
import LSTM.MainWords
import LSTM.Words.SkipLayer
import LSTM.Words.SkipNetwork

/-!
# Networks that read words, with a skip at the first layer: Proposition 8 (b) and (c)

Paper, **Proposition 8** (Networks that read words): "If the vocabulary is large enough, with a
bound that does not depend on `d_out`, then for almost all weights the number of redundant
parameters is `F dim 𝔤 + n_s` with the following changes. […] (b) If the first layer has a skip,
there are `d` more in the case (id), provided that a later layer has no skip or that the readout has
a bias. (c) If the network ends with a softmax and `d_out ≥ d + 1`, there are `d` more, and one more
if the readout has a bias."

Parts (a) and (c) for a first layer without a skip are in `MainWords.lean`.

* `Layer.block_readsWordsSkip`: an LSTM layer without peephole weights and with a skip has the
  property that the theorem on words needs of the first layer.
* `numShifts`: the number `d` or `0` of part (b).
* `exists_funDimWords_skip`: **Proposition 8 (b) and (c),** with one bound on the vocabulary for all
  numbers of outputs, with and without a bias and a softmax.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d L T : ℕ}

/-- **An LSTM layer without peephole weights and with a skip** has the property that the theorem on
words needs of the first layer. -/
theorem Layer.block_readsWordsSkip (l : Layer) (hl : l.IsLstm) (hd : 1 ≤ d) (hs : l.InScope d)
    {s : Skip} (h0 : s ≠ .none) {χ : Normalization} (hχ : χ.Pos) :
    (l.block d χ s).ReadsWordsSkip ⟨l.IsPlain, s = .identity⟩ χ := by
  have hK1 : ∀ n : ℕ, ∃ K' : Matrix (Fin n) (Fin n) ℝ, K' * (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    fun n => ⟨1, one_mul 1⟩
  -- the skip can be the identity
  have h3 : ∃ a₀, (s.slot d).val a₀ = 1 := by
    cases s with
    | none => exact absurd rfl h0
    | identity => exact ⟨0, Slot.val_fixed _ _⟩
    | learned => exact ⟨(1 : Matrix (Fin d) (Fin d) ℝ), Slot.val_trained _⟩
  obtain ⟨a₀, hA⟩ := h3
  have htied : s = .identity → (s.slot d).lin = 0 := fun h => by
    subst h
    rfl
  cases l with
  | lstm p =>
    cases p with
    | true => exact hl.elim
    | false =>
      have h1 : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val 0 = 1 := Slot.val_fixed _ _
      refine lstm_readsWordsSkip (p₀ := (0 : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q))
        (ι := id) rfl rfl analyticOnNhd_const ?_ (fun j h => ?_) (hK1 d) hA hχ (fun _ => rfl) htied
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
        exact lstm_readsWordsSkip (p₀ := P) (ι := Fin.castLE hs) rfl rfl analyticOnNhd_id
          (h2.symm ▸ hι) (h2.symm ▸ hrow) (h2.symm ▸ hP) hA hχ (fun h => h.elim) htied
      | false =>
        exact lstm_readsWordsSkip (p₀ := P) (ι := Fin.castLE hs) rfl rfl analyticOnNhd_const
          (h2.symm ▸ hι) (h2.symm ▸ hrow) (hK1 n) hA hχ (fun h => h.elim) htied
  | gru => exact hl.elim
  | slstm => exact hl.elim
  | projectedSlstm n r => exact hl.elim

open Classical in
/-- **The `d` more of part (b):** without normalization all word vectors can move by the same row
`a`, provided that a layer has no skip or that the readout has a bias. -/
noncomputable def numShifts (d : ℕ) (bias : Bool) (χ : HiddenNorm L) (skips : Fin L → Skip) : ℕ :=
  if χ = .none ∧ (bias = true ∨ ∃ ℓ, skips ℓ = .none) then d else 0

/-- **Proposition 8 (b) and (c).** Let the first layer be an LSTM layer without peephole weights and
with a skip. There is one bound `n₀` for all numbers of outputs, with and without a bias in the
readout and a softmax at the end, such that for at least `n₀` words and almost all weights the
functional dimension on all sequences of words is as claimed. -/
theorem exists_funDimWords_skip (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) {skips : Fin (L + 1) → Skip}
    (hs : skips 0 ≠ .none) {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ (dOut : ℕ) (bias : Bool)
      (μ : Measure (WordWeights d nV dOut bias χ layers skips)) [μ.IsAddHaarMeasure],
      (d ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (wordNetwork bias χ layers skips T) θ
          + (numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d
            + numShifts d bias χ skips)
        = numWordParams d nV dOut bias layers skips) ∧
      (d + 1 ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (languageModel bias χ layers skips T) θ
          + (numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d
            + numShifts d bias χ skips + (d + bias.toNat))
        = numWordParams d nV dOut bias layers skips) := by
  classical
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
  -- the shifts, without normalization
  have hA : χ (Fin.last (L + 1)) = .none →
      ∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).HasShifts
        ((layers ℓ).skipValue (χ ℓ.castSucc) (skips ℓ)) := fun h ℓ => by
    have h3 := (HiddenNorm.get_eq_none_iff χ _).1 h
    subst h3
    exact (layers ℓ).block_hasShifts (skips ℓ)
  -- one bound for a readout with and without a bias
  have key : ∀ bias : Bool, ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ (dOut : ℕ)
      (μ : Measure (WordWeights d nV dOut bias χ layers skips)) [μ.IsAddHaarMeasure],
      (d ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (wordNetwork bias χ layers skips T) θ
          + (numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d
            + numShifts d bias χ skips)
        = numWordParams d nV dOut bias layers skips) ∧
      (d + 1 ≤ dOut → ∀ᵐ θ ∂μ, funDimWords (languageModel bias χ layers skips T) θ
          + (numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d
            + numShifts d bias χ skips + (d + bias.toNat))
        = numWordParams d nV dOut bias layers skips) := fun bias => by
    have hβ : Subsingleton (Fin bias.toNat) := by
      cases bias
      · exact (inferInstance : Subsingleton (Fin 0))
      · exact (inferInstance : Subsingleton (Fin 1))
    -- a bias or a later layer without a skip absorbs the shift
    have h8 : (bias = true ∨ ∃ ℓ, skips ℓ = .none) → Nonempty (Fin bias.toNat)
        ∨ ∃ ℓ : Fin L, ∀ q,
          (layers ℓ.succ).skipValue (d := d) (χ ℓ.succ.castSucc) (skips ℓ.succ) q = 0 := by
      rintro (h | ⟨ℓ, hℓ⟩)
      · subst h
        exact Or.inl ⟨(0 : Fin 1)⟩
      · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 (show ℓ ≠ 0 from fun e => hs (e ▸ hℓ))
        refine Or.inr ⟨m, ?_⟩
        rw [hℓ]
        exact fun q => (layers m.succ).skipValue_none _ q
    -- otherwise there is no bias, and all layers have a skip
    have h9 : ¬ (bias = true ∨ ∃ ℓ, skips ℓ = .none) → IsEmpty (Fin bias.toNat)
        ∧ ∀ ℓ, Generically fun q =>
          IsUnit ((layers ℓ).skipValue (d := d) (χ ℓ.castSucc) (skips ℓ) q).det := by
      intro h
      rw [not_or, not_exists] at h
      refine ⟨?_, fun ℓ => (layers ℓ).generically_skipValue _ (h.2 ℓ)⟩
      rw [Bool.eq_false_of_not_eq_true h.1]
      exact (inferInstance : IsEmpty (Fin 0))
    obtain ⟨n₀, h4⟩ := exists_ae_funDimWords_wordRead_skip (β := Fin bias.toNat)
      (b := fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)) (hχ (Fin.last (L + 1)))
        (χ₀ := χ (0 : Fin (L + 1)).castSucc)
        ((HiddenNorm.get_eq_none_iff χ _).trans (HiddenNorm.get_eq_none_iff χ _).symm) hT h1 h2
          (fun ℓ => (layers ℓ.succ).block_everywhereRegular (hl _) (skips _) (hχ _))
          ((layers 0).block_readsWordsSkip h0 hd (hl 0) hs (hχ _)) hsym hA
          h8 h9
    refine ⟨n₀, fun nV hV dOut μ _ => ?_⟩
    obtain ⟨h5, h6⟩ := h4 (Fin nV) (by rwa [Fintype.card_fin]) (Fin dOut) μ
    have hN : ∀ _ : Decidable (χ (Fin.last (L + 1)) = .none
          ∧ (bias = true ∨ ∃ ℓ, skips ℓ = .none)), freeSegments (links layers skips)
          * (χ (Fin.last (L + 1))).dim (Fintype.card (Fin d)) + ∑ ℓ, (layers ℓ).numSlstm d
        + (if χ (Fin.last (L + 1)) = .none ∧ (bias = true ∨ ∃ ℓ, skips ℓ = .none)
            then Fintype.card (Fin d) else 0)
        = numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d
          + numShifts d bias χ skips := fun _ => by
      rw [Fintype.card_fin, HiddenNorm.dim_get, numShifts, numFree]
      congr 1
      exact ite_congr (by rw [HiddenNorm.get_eq_none_iff]) (fun _ => rfl) fun _ => rfl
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

end LSTM
