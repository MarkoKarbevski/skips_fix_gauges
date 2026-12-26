import NanoRecord.Model.Count
import NanoRecord.Model.GenericAE

/-!
# Proposition 1, second sentence

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Proposition 1: "For
almost all `θ` the tangent directions of the maps at `θ` are linearly independent, of total
dimension `𝒩 = 25,248 + 147,085 + 30,976 + 664 + 54 = 204,027`."

* `finrank_range_tangent`: for `θ` in the set `𝒢` the tangent directions at `θ` of all families
  span a space of dimension `𝒩`.
* `ae_tangent_injective`: the sentence of the proposition, for the vectors of Step 5
  (`tangent`, `Model/Tangent.lean`) and for the total `𝒩`.

That each of these vectors is the derivative at `θ` of a curve of parameters that give the
function of `θ` (the proof of Step 5) is `Model/Velocity.lean` with the four files
`Model/Curves*.lean`.

The third sentence of the proposition, the bound on the functional dimension (Step 10), is
`Model/Bound.lean`.

Not stated in Lean: that the tangent directions of each of the five items (S1) to (S5) alone
span a space of the dimension of its term (the last claim of Step 8; the five terms themselves
are `symCountItems` in `Model/Count.lean`).
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {P pl hid V NB F cs cg : Type*} [DecidableEq P] [Fintype pl] [DecidableEq pl]

/-- For `θ` in `𝒢` the tangent directions at `θ` of all families span a space of dimension
`𝒩`. -/
theorem finrank_range_tangent [Fintype P] [Fintype hid] [Fintype F]
    (θ : Params P pl hid V NB F cs cg) (hθ : Generic θ) :
    Module.finrank ℝ (LinearMap.range (tangent (F := F) (hid := hid) θ))
      = symCount (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) := by
  rw [LinearMap.finrank_range_of_inj (tangent_injective θ hθ), finrank_dirs]

/-- **Proposition 1, second sentence,** for the vectors of Step 5: for almost all `θ` the
tangent directions at `θ` are linearly independent, and they span a space of dimension `𝒩`. -/
theorem ae_tangent_injective [Fintype P] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F]
    [Fintype cs] [Fintype cg] [Nonempty P] [Nonempty pl] [Nonempty V] [Nonempty F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, Function.Injective (tangent (F := F) (hid := hid) (e x))
      ∧ Module.finrank ℝ (LinearMap.range (tangent (F := F) (hid := hid) (e x)))
        = symCount (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) := by
  filter_upwards [ae_generic e μ] with x hx
  exact ⟨tangent_injective (e x) hx, finrank_range_tangent (e x) hx⟩

end NanoRecord
