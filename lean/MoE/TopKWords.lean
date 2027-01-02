import MoE.Gain
import SkipsLean.OneHot.Defs

/-!
# Top-`k` routing on one-hot inputs: the upper bound

The sequences of words are particular inputs, so the functional dimension over the sequences without
ties is at most the one over all inputs without ties.

* `funDimOn_mono`: fewer inputs, no larger functional dimension.
* `ae_funDimOn_words_moe_le`: with skips, on sequences of words it is at most
  `Params - dim 𝔤 - layer symmetries`.
* `ae_funDimOn_words_moe_skipless_le_of_wide`: without skips it is at most
  `Params - (L + 1) dim 𝔤 - layer symmetries`, if every mixture has at least `d` hidden units.
* `ae_funDimOn_words_moe_skipless_le`: the same for connected selections.

That the bound with skips is attained on words is proved for networks in which every token uses all
experts (`WordsDense.lean`), and is not proved for top-`k` routing.
-/

namespace MoE

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

/-- **Fewer inputs, no larger functional dimension.** -/
theorem funDimOn_mono {P T dIn dOut : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) [Fintype T] [Fintype dOut]
    {D D' : Set (Matrix T dIn ℝ)} (h : D ⊆ D') (p : P) : funDimOn F D p ≤ funDimOn F D' p := by
  refine csSup_le ⟨_, 0, fun i => i.elim0, fun i => i.elim0, rfl⟩ ?_
  rintro _ ⟨n, X, hX, rfl⟩
  refine le_csSup ⟨Module.finrank ℝ P, ?_⟩ ⟨n, X, fun i => h (hX i), rfl⟩
  rintro _ ⟨n, X, -, rfl⟩
  exact LinearMap.finrank_range_le _

variable {T d V dOut : Type} [Fintype T] [Fintype d] [Fintype V] [DecidableEq V] [Fintype dOut]
  {L : ℕ}

/-- **With skips,** on sequences of words. -/
theorem ae_funDimOn_words_moe_le (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card V)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d V dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimOn (routedFam true (moeLayers d κ) χ)
          ({x | Admissible true (moeLayers d κ) χ θ x} ∩ Set.range Skips.oneHot) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
      ≤ Module.finrank ℝ (NetParams d V dOut (RoutedWts (moeLayers d κ))) := by
  have : Nonempty T := ⟨t⟩
  filter_upwards [ae_funDimOn_moe_le κ χ hχ hd hIn hOut t hκ μ] with θ h
  exact (Nat.add_le_add_right (funDimOn_mono _ Set.inter_subset_left θ) _).trans h

/-- **Without skips,** on sequences of words, whatever the tokens select. -/
theorem ae_funDimOn_words_moe_skipless_le_of_wide (κ : Fin L → MoEKind T) (χ : HiddenNorm L)
    (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card V) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t) (hw : ∀ ℓ, (κ ℓ).WideExperts d)
    (μ : Measure (NetParams d V dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimOn (routedFam false (moeLayers d κ) χ)
          ({x | Admissible false (moeLayers d κ) χ θ x} ∩ Set.range Skips.oneHot) θ
        + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
      ≤ Module.finrank ℝ (NetParams d V dOut (RoutedWts (moeLayers d κ))) := by
  have : Nonempty T := ⟨t⟩
  filter_upwards [ae_funDimOn_moe_skipless_le κ χ hχ hd hIn t hκ hw μ] with θ h
  exact (Nat.add_le_add_right (funDimOn_mono _ Set.inter_subset_left θ) _).trans h

/-- **Without skips,** on sequences of words, for connected selections that cover the experts. -/
theorem ae_funDimOn_words_moe_skipless_le (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card V)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t)
    (μ : Measure (NetParams d V dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (∀ ℓ, (κ ℓ).Linked d (seen false (moeLayers d κ) χ θ ℓ)
        ∧ (κ ℓ).Covers d (seen false (moeLayers d κ) χ θ ℓ)) →
      funDimOn (routedFam false (moeLayers d κ) χ)
          ({x | Admissible false (moeLayers d κ) χ θ x} ∩ Set.range Skips.oneHot) θ
        + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
      ≤ Module.finrank ℝ (NetParams d V dOut (RoutedWts (moeLayers d κ))) := by
  have : Nonempty T := ⟨t⟩
  filter_upwards [ae_funDimOn_moe_skipless_of_covers κ χ hχ hd hIn hOut t hκ μ] with θ h hc
  exact (Nat.add_le_add_right (funDimOn_mono _ Set.inter_subset_left θ) _).trans (h hc).le

end MoE
