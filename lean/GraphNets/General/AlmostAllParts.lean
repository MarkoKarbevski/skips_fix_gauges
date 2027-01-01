import GraphNets.General.Volume

/-!
# Almost all weights, part by part

The weights of a network are a product of parts. If a statement holds for almost all weights of each
part, then all these statements hold for almost all weights of the network.

* `ae_fst`, `ae_snd`, `ae_prod`, `ae_pi`: this for one or both parts of a pair, and for a family.
-/

namespace GraphNets

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E] [hE : HaarVolume E]
  [NormedAddCommGroup F] [MeasureSpace F] [hF : HaarVolume F]

omit [NormedAddCommGroup E] hE in
/-- A statement on the first part of a pair. -/
theorem ae_fst {p : E → Prop} (h : ∀ᵐ x, p x) : ∀ᵐ z : E × F, p z.1 :=
  have := hF.finite
  Measure.quasiMeasurePreserving_fst.ae h

/-- A statement on the second part of a pair. -/
theorem ae_snd {p : F → Prop} (h : ∀ᵐ y, p y) : ∀ᵐ z : E × F, p z.2 :=
  have := hE.finite
  have := hF.finite
  Measure.quasiMeasurePreserving_snd.ae h

/-- Statements on both parts of a pair. -/
theorem ae_prod {p : E → Prop} {q : F → Prop} (hp : ∀ᵐ x, p x) (hq : ∀ᵐ y, q y) :
    ∀ᵐ z : E × F, p z.1 ∧ q z.2 := (ae_fst hp).and (ae_snd hq)

/-- The same statement on every member of a family. -/
theorem ae_pi {ι : Type*} [Fintype ι] {p : E → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ z : ι → E, ∀ i, p (z i) :=
  have := hE.finite
  ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ => volume) i).ae h

end GraphNets
