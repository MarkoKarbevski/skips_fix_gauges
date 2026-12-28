import LSTM.MainWordsSkip
import LSTM.Words.Tied

/-!
# Tied weights: Proposition 9

Paper, Appendix C.4: "In a language model with *tied weights* the readout is `D = Eᵀ`, so
`y = χ(h_L) Eᵀ`, or `y = χ(h_L) Eᵀ + b_D` with a bias, and the table is counted once."

**Proposition 9** (Tied weights): "Let a network of Proposition 8 have tied weights and end with a
softmax. If the vocabulary is large enough, then for almost all weights its flat directions are
those of Proposition 8 that satisfy `Ḋ = Ėᵀ`. If the readout has a bias, all layers are plain or all
are projected, and none is an sLSTM layer, the number of redundant parameters is

  |                 | no skips               | identity skips         |
  | plain, (id)     | `d + 1`                | `d + 1`                |
  | plain, (N)      | `1`                    | `1`                    |
  | projected, (id) | `L d² + d + 1`         | `d(d-1)/2 + d + 1`     |
  | projected, (N)  | `L d(d-1)/2 + 1`       | `d(d-1)/2 + 1`         |"

* `TiedWeights`, `tiedModel`, `numTiedParams`: the networks with tied weights and a softmax.
* `exists_funDimWords_tied`: the number of redundant parameters if the first layer has no skip, for
  any other layers and skips, with and without a bias.
* `exists_funDimWords_tied_identity`: the same if all layers have identity skips and the readout has
  a bias.
* `tiedCount`, `exists_funDimWords_tied_table`: **the table of Proposition 9.**
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d L T : ℕ}

/-! ### The networks -/

/-- **The weights of a network with tied weights:** the table of the word vectors and the weights of
the layers and their skips, and the bias of the readout if `bias` is true. -/
abbrev TiedWeights (d nV : ℕ) (bias : Bool) (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) : Type :=
  ReadParams (Matrix (Fin nV) (Fin d) ℝ
      × BlockWts fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ))
    (Fin bias.toNat) (Fin nV)

/-- **A language model with tied weights:** the network of equation (2) reads words, its readout is
the transpose of the table, with or without a bias, and a softmax follows. -/
noncomputable def tiedModel {nV : ℕ} (bias : Bool) (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) (T : ℕ) (θ : TiedWeights d nV bias χ layers skips)
    (x : Matrix (Fin T) (Fin nV) ℝ) : Matrix (Fin T) (Fin nV) ℝ :=
  tiedFam (Fin bias.toNat) (wordRead (fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ))
    (χ (Fin.last L)) T) θ x

/-- The readout of the tied model is `y = χ(h_L) Eᵀ + b_D`. -/
theorem tiedModel_eq {nV : ℕ} (bias : Bool) (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) (T : ℕ) (θ : TiedWeights d nV bias χ layers skips)
    (x : Matrix (Fin T) (Fin nV) ℝ) : tiedModel bias χ layers skips T θ x
      = Skips.softmaxRows ((χ (Fin.last L)).map (hidden
          (fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)) T θ.1.2 (x * θ.1.1) (Fin.last L))
        * θ.1.1ᵀ + Matrix.of fun _ j => ∑ k, θ.2 k j) := by
  refine congrArg Skips.softmaxRows (Matrix.ext fun t j => ?_)
  simp only [readFam, withOnes, tie, wordRead, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, one_mul, Matrix.add_apply]
  rfl

/-- The number of parameters of a network with tied weights; the table is counted once. -/
def numTiedParams (d nV : ℕ) (bias : Bool) (layers : Fin L → Layer) (skips : Fin L → Skip) : ℕ :=
  nV * d + ∑ ℓ, ((layers ℓ).numParams d + (skips ℓ).numParams d) + bias.toNat * nV

/-- **The number of parameters** is the dimension of the space of the weights. -/
theorem finrank_tiedWeights {nV : ℕ} (bias : Bool) (χ : HiddenNorm L) (layers : Fin L → Layer)
    (skips : Fin L → Skip) : Module.finrank ℝ (TiedWeights d nV bias χ layers skips)
      = numTiedParams d nV bias layers skips := by
  have h1 : ∀ m n : Type, [Fintype m] → [Fintype n] →
      Module.finrank ℝ (Matrix m n ℝ) = Fintype.card m * Fintype.card n := fun m n _ _ => by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
  rw [show Module.finrank ℝ (TiedWeights d nV bias χ layers skips)
    = Module.finrank ℝ ((Matrix (Fin nV) (Fin d) ℝ
      × (∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt))
        × Matrix (Fin bias.toNat) (Fin nV) ℝ) from rfl]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, h1, h1,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Finset.sum_congr rfl fun ℓ _ => (layers ℓ).finrank_block (skips ℓ) (χ ℓ.castSucc)]
  rfl

/-! ### The counts -/

open Classical in
/-- **Proposition 9, no skip at the first layer.** The first layer is an LSTM layer without peephole
weights. The changes of basis of all free segments besides `{h_0}` are redundant and determine the
one of `h_0`. Without normalization there is the shift of all word vectors in addition, and with a
bias in the readout the common number in it. -/
theorem exists_funDimWords_tied (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) {skips : Fin (L + 1) → Skip}
    (hs : skips 0 = .none) {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ (bias : Bool)
      (μ : Measure (TiedWeights d nV bias χ layers skips)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (tiedModel bias χ layers skips T) θ
          + ((numFree layers skips - 1) * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d
            + (if χ = .none then d else 0) + bias.toNat)
        = numTiedParams d nV bias layers skips := by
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
  have key : ∀ bias : Bool, ∃ n₀ : ℕ, ∀ nV ≥ n₀,
      ∀ (μ : Measure (TiedWeights d nV bias χ layers skips)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (tiedModel bias χ layers skips T) θ
          + ((numFree layers skips - 1) * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d
            + (if χ = .none then d else 0) + bias.toNat)
        = numTiedParams d nV bias layers skips := fun bias => by
    have hβ : Subsingleton (Fin bias.toNat) := by
      cases bias
      · exact (inferInstance : Subsingleton (Fin 0))
      · exact (inferInstance : Subsingleton (Fin 1))
    obtain ⟨n₀, h4⟩ := exists_ae_funDimWords_tied (β := Fin bias.toNat)
      (b := fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)) (hχ (Fin.last (L + 1)))
        (hχ (0 : Fin (L + 1)).castSucc)
        ((HiddenNorm.get_eq_none_iff χ _).trans (HiddenNorm.get_eq_none_iff χ _).symm) hT h1 h2
          (fun ℓ => (layers ℓ.succ).block_everywhereRegular (hl _) (skips _) (hχ _)) h3 ht hsym
    refine ⟨n₀, fun nV hV μ _ => ?_⟩
    filter_upwards [h4 (Fin nV) (by rwa [Fintype.card_fin]) μ] with θ h7
    simp only [Fintype.card_fin, HiddenNorm.dim_get, HiddenNorm.get_eq_none_iff, ← hF] at h7
    exact h7.trans (finrank_tiedWeights bias χ layers skips)
  obtain ⟨n₁, h4⟩ := key true
  obtain ⟨n₂, h5⟩ := key false
  refine ⟨max n₁ n₂, fun nV hV bias μ _ => ?_⟩
  cases bias with
  | true => exact h4 nV ((le_max_left _ _).trans hV) μ
  | false => exact h5 nV ((le_max_right _ _).trans hV) μ

open Classical in
/-- **Proposition 9, identity skips at all layers,** with a bias in the readout. The first layer is
an LSTM layer without peephole weights. If the one segment is free, its changes of basis are the
antisymmetric matrices. Without normalization there is the shift of all word vectors in addition,
and there is the common number in the bias. -/
theorem exists_funDimWords_tied_identity (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm) {χ : HiddenNorm (L + 1)}
    (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀,
      ∀ (μ : Measure (TiedWeights d nV true χ layers fun _ => .identity)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (tiedModel true χ layers (fun _ => .identity) T) θ
          + (numFree layers (fun _ => .identity) * (d * (d - 1) / 2)
            + ∑ ℓ, (layers ℓ).numSlstm d + (if χ = .none then d else 0) + 1)
        = numTiedParams d nV true layers fun _ => .identity := by
  have ht : ∀ ℓ, (links layers (fun _ => .identity) ℓ).tied := fun _ => rfl
  have hF : numFree layers (fun _ => .identity) * (d * (d - 1) / 2)
      = if firstFree (links layers fun _ => .identity) then d * (d - 1) / 2 else 0 := by
    by_cases h : ∃ ℓ, (layers ℓ).IsPlain
    · rw [numFree, freeSegments_of_tied_plain ht h, zero_mul, ite_eq_right fun h1 => ?_]
      obtain ⟨ℓ, hℓ⟩ := h
      exact h1 ℓ ⟨Fin.zero_le _, fun m _ _ => ht m⟩ hℓ
    · have h1 : ∀ ℓ, ¬ (links layers (fun _ => .identity) ℓ).plain := fun ℓ hℓ => h ⟨ℓ, hℓ⟩
      have h2 : firstFree (links layers fun _ => .identity) := fun ℓ _ => h1 ℓ
      rw [numFree, freeSegments_of_tied_projected ht h1, one_mul, ite_eq_left h2]
  have hsym : (layers 0).numSlstm d = 0 := by
    revert h0
    cases layers 0 with
    | slstm => exact fun h => h.elim
    | projectedSlstm n r => exact fun h => h.elim
    | _ => exact fun _ => rfl
  have h1 : ∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) .identity).HasSymmetries
      ((χ (Fin.last (L + 1))).lie (Fin d)) (links layers (fun _ => .identity) ℓ)
        ((layers ℓ).numSlstm d) := fun ℓ => by
      rw [HiddenNorm.lie_get, ← HiddenNorm.lie_get (Fin d) χ ℓ.castSucc]
      exact (layers ℓ).block_hasSymmetries .identity (hχ _)
  have h2 : ∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) .identity).Passes
      ((χ (Fin.last (L + 1))).dim (Fintype.card (Fin d))) (links layers (fun _ => .identity) ℓ)
        ((layers ℓ).numSlstm d) := fun ℓ => by
    rw [Fintype.card_fin, HiddenNorm.dim_get, ← HiddenNorm.dim_get χ ℓ.castSucc]
    exact (layers ℓ).block_passes hd (hl ℓ) .identity (hχ _)
  have hA : χ (Fin.last (L + 1)) = .none →
      ∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) .identity).HasShifts
        ((layers ℓ).skipValue (χ ℓ.castSucc) .identity) := fun h ℓ => by
    have h3 := (HiddenNorm.get_eq_none_iff χ _).1 h
    subst h3
    exact (layers ℓ).block_hasShifts .identity
  have hβ : Subsingleton (Fin true.toNat) := (inferInstance : Subsingleton (Fin 1))
  have hβ' : Nonempty (Fin true.toNat) := (inferInstance : Nonempty (Fin 1))
  obtain ⟨n₀, h4⟩ := exists_ae_funDimWords_tied_identity (β := Fin true.toNat)
    (b := fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) .identity) (hχ (Fin.last (L + 1)))
      (χ₀ := χ (0 : Fin (L + 1)).castSucc)
      ((HiddenNorm.get_eq_none_iff χ _).trans (HiddenNorm.get_eq_none_iff χ _).symm) hT h1 h2
        (fun ℓ => (layers ℓ.succ).block_everywhereRegular (hl _) .identity (hχ _))
        ((layers 0).block_readsWordsSkip h0 hd (hl 0) (fun h => by cases h) (hχ _)) ht hsym hA
  refine ⟨n₀, fun nV hV μ _ => ?_⟩
  filter_upwards [h4 (Fin nV) (by rwa [Fintype.card_fin]) μ] with θ h7
  simp only [Fintype.card_fin, HiddenNorm.get_eq_none_iff] at h7
  rw [hF]
  exact h7.trans (finrank_tiedWeights true χ layers fun _ => .identity)

/-! ### The table -/

/-- Whether the network has pre-RMSNorm. -/
def _root_.HyperLatent.HiddenNorm.isRms : HiddenNorm L → Bool
  | .none => false
  | .rms _ => true

/-- **The table of Proposition 9** for `L` layers of width `d`: plain or projected layers, without
normalization or with pre-RMSNorm, and without skips or with identity skips. -/
def tiedCount (L d : ℕ) (projected rms identity : Bool) : ℕ :=
  match projected, rms, identity with
  | false, false, false => d + 1
  | false, false, true => d + 1
  | false, true, false => 1
  | false, true, true => 1
  | true, false, false => L * d ^ 2 + d + 1
  | true, false, true => d * (d - 1) / 2 + d + 1
  | true, true, false => L * (d * (d - 1) / 2) + 1
  | true, true, true => d * (d - 1) / 2 + 1

/-- **The table of Proposition 9.** The first layer is an LSTM layer without peephole weights, no
layer is an sLSTM layer, all are plain or all are projected, and the readout has a bias. -/
theorem exists_funDimWords_tied_table (hd : 1 ≤ d) (hT : 2 ≤ T) {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm)
    (hs : ∀ ℓ, (layers ℓ).numSlstm d = 0) {projected : Bool}
    (hp : ∀ ℓ, (layers ℓ).IsPlain ↔ projected = false) (identity : Bool)
    {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀,
      ∀ (μ : Measure (TiedWeights d nV true χ layers
        fun _ => if identity then .identity else .none)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (tiedModel true χ layers
          (fun _ => if identity then .identity else .none) T) θ
          + tiedCount (L + 1) d projected χ.isRms identity
        = numTiedParams d nV true layers fun _ => if identity then .identity else .none := by
  have h1 : ∑ ℓ, (layers ℓ).numSlstm d = 0 := Finset.sum_eq_zero fun ℓ _ => hs ℓ
  have hpl : projected = false → ∀ ℓ, (layers ℓ).IsPlain := fun h ℓ => (hp ℓ).2 h
  have hpr : projected = true → ∀ ℓ, ¬ (layers ℓ).IsPlain := fun h ℓ h2 => by
    rw [(hp ℓ).1 h2] at h
    cases h
  cases identity with
  | false =>
    obtain ⟨n₀, h2⟩ := exists_funDimWords_tied hd hT hl h0 (skips := fun _ => .none) rfl hχ
    refine ⟨n₀, fun nV hV μ _ => ?_⟩
    filter_upwards [h2 nV hV true μ] with θ h3
    refine Eq.trans (congrArg _ ?_) h3
    have ht : ∀ ℓ, ¬ (links layers (fun _ => .none) ℓ).tied := fun ℓ h => by cases h
    cases projected with
    | false =>
      have h4 : numFree layers (fun _ => .none) = 1 := freeSegments_of_plain (hpl rfl) ht
      rw [h4, h1]
      cases χ with
      | none => simp [tiedCount, HiddenNorm.isRms]
      | rms ε => simp [tiedCount, HiddenNorm.isRms]
    | true =>
      have h4 : numFree layers (fun _ => .none) = L + 1 + 1 :=
        freeSegments_of_projected (hpr rfl) ht
      rw [h4, h1]
      cases χ with
      | none => simp [tiedCount, HiddenNorm.isRms, HiddenNorm.dim]
      | rms ε => simp [tiedCount, HiddenNorm.isRms, HiddenNorm.dim]
  | true =>
    obtain ⟨n₀, h2⟩ := exists_funDimWords_tied_identity hd hT hl h0 hχ
    refine ⟨n₀, fun nV hV μ _ => ?_⟩
    filter_upwards [h2 nV hV μ] with θ h3
    refine Eq.trans (congrArg _ ?_) h3
    have ht : ∀ ℓ, (links layers (fun _ => .identity) ℓ).tied := fun ℓ => rfl
    cases projected with
    | false =>
      have h4 : numFree layers (fun _ => .identity) = 0 :=
        freeSegments_of_tied_plain ht ⟨0, hpl rfl 0⟩
      rw [h4, h1]
      cases χ with
      | none => simp [tiedCount, HiddenNorm.isRms]
      | rms ε => simp [tiedCount, HiddenNorm.isRms]
    | true =>
      have h4 : numFree layers (fun _ => .identity) = 1 :=
        freeSegments_of_tied_projected ht (hpr rfl)
      rw [h4, h1]
      cases χ with
      | none => simp [tiedCount, HiddenNorm.isRms]
      | rms ε => simp [tiedCount, HiddenNorm.isRms]

end LSTM
