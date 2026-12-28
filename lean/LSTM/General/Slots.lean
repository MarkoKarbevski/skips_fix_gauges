import SkipsLean.Imports

/-!
# Trained and fixed parts of a layer

Paper, Section 2: "A *plain* layer writes its cell outputs `m_t` into the next hidden state […]. A
*projected* layer writes `m_t P` with a trained matrix `P`", and "The skip `A_ℓ` is zero (no skip),
the identity (identity skip) or a trained matrix (learned skip)." Appendix A: "We write `P = I` and
`Ṗ = 0` for a plain layer, which has no such matrix to train".

So the same place of a layer can hold a trained matrix or a fixed one. A `Slot` describes both: its
values are `base + lin q`, where `q` runs over the trained numbers in it, and `lin` is linear and
injective.

* `Slot.fixed e`: the fixed value `e`, with no trained numbers.
* `Slot.trained`: any value, all of its numbers trained.
-/

namespace LSTM

open scoped Matrix.Norms.Elementwise

/-- **A place in a layer whose value is fixed or trained** (see the header of this file). -/
structure Slot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Q : Type
  [normedQ : NormedAddCommGroup Q]
  [spaceQ : NormedSpace ℝ Q]
  [finiteQ : FiniteDimensional ℝ Q]
  base : E
  lin : Q →ₗ[ℝ] E
  lin_injective : Function.Injective lin

attribute [instance] Slot.normedQ Slot.spaceQ Slot.finiteQ

namespace Slot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The value of a slot at the trained numbers `q`. -/
def val (s : Slot E) (q : s.Q) : E := s.base + s.lin q

/-- **A fixed value:** no trained numbers. -/
noncomputable def fixed (e : E) : Slot E where
  Q := Fin 0 → ℝ
  base := e
  lin := 0
  lin_injective := fun _ _ _ => Subsingleton.elim _ _

/-- **A trained value.** -/
noncomputable def trained [FiniteDimensional ℝ E] : Slot E where
  Q := E
  base := 0
  lin := LinearMap.id
  lin_injective := Function.injective_id

@[simp] theorem val_fixed (e : E) (q : (fixed e).Q) : (fixed e).val q = e :=
  add_zero e

@[simp] theorem val_trained [FiniteDimensional ℝ E] (q : E) : (trained (E := E)).val q = q :=
  zero_add q

/-- Along a direction `q'` of the trained numbers the value moves by `lin q'`. -/
theorem val_add_smul (s : Slot E) (q q' : s.Q) (c : ℝ) :
    s.val (q + c • q') = s.val q + c • s.lin q' := by
  unfold val
  rw [map_add, map_smul, add_assoc]

/-- The value is analytic in the trained numbers. -/
theorem analyticOnNhd_val (s : Slot E) : AnalyticOnNhd ℝ s.val Set.univ :=
  analyticOnNhd_const.add ((LinearMap.toContinuousLinearMap s.lin).analyticOnNhd _)

theorem finrank_fixed (e : E) : Module.finrank ℝ (fixed e).Q = 0 :=
  Module.finrank_fin_fun ℝ

theorem finrank_trained [FiniteDimensional ℝ E] :
    Module.finrank ℝ (trained (E := E)).Q = Module.finrank ℝ E := rfl

end Slot

end LSTM
