import GraphNets.General.AlmostAll
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The volume on the weights of a network

The weights of a network are a product of spaces of numbers, rows and matrices. "For almost all
weights" refers to the volume on this product, which is a Haar measure. Lean does not find this by
itself for nested products, so `HaarVolume` collects what the lemmas of
`GraphNets/General/AlmostAll.lean` need, with an instance for numbers, products and functions.

* `HaarVolume E`: the volume on `E` is a Haar measure, and `E` has the usual measurable sets.
* `ae_volume_apply_ne_zero`, `ae_volume_det_ne_zero`: the lemmas for the volume.
-/

namespace GraphNets

open MeasureTheory

/-- The volume on a space of weights is a Haar measure, with the usual measurable sets. -/
class HaarVolume (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] : Prop where
  borel : BorelSpace E
  countable : SecondCountableTopology E
  finite : SigmaFinite (volume : Measure E)
  haar : (volume : Measure E).IsAddHaarMeasure

/-- The volume on the numbers is the length. -/
instance : HaarVolume ℝ := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The volume on a product of two spaces of weights. -/
instance haarVolume_prod {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E] [HaarVolume E]
    [NormedAddCommGroup F] [MeasureSpace F] [HaarVolume F] : HaarVolume (E × F) := by
  obtain ⟨_, _, _, _⟩ := ‹HaarVolume E›
  obtain ⟨_, _, _, _⟩ := ‹HaarVolume F›
  exact ⟨Prod.borelSpace, inferInstance, Measure.prod.instSigmaFinite,
    Measure.prod.instIsAddHaarMeasure volume volume⟩

/-- The volume on rows and matrices of weights. -/
instance haarVolume_pi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [MeasureSpace E]
    [HaarVolume E] : HaarVolume (ι → E) := by
  obtain ⟨_, _, _, _⟩ := ‹HaarVolume E›
  exact ⟨Pi.borelSpace, inferInstance, Measure.pi.sigmaFinite _, Measure.pi.isAddHaarMeasure _⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasureSpace P] [hP : HaarVolume P]

/-- A linear function of the weights, such as an entry, is not zero at almost all weights, unless
it is zero everywhere. -/
theorem ae_volume_apply_ne_zero (l : P →ₗ[ℝ] ℝ) {p₀ : P} (h : l p₀ ≠ 0) : ∀ᵐ θ : P, l θ ≠ 0 :=
  have := hP.borel
  have := hP.haar
  ae_apply_ne_zero volume l h

/-- A square block of the weights is invertible at almost all weights, if it is for some weights. -/
theorem ae_volume_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m] (L : P →ₗ[ℝ] Matrix m m ℝ)
    {p₀ : P} (h : (L p₀).det ≠ 0) : ∀ᵐ θ : P, (L θ).det ≠ 0 :=
  have := hP.borel
  have := hP.haar
  ae_det_ne_zero volume L h

end GraphNets
