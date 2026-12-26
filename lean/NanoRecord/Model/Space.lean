import NanoRecord.Model.Defs

/-!
# The space of the parameters

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, "The tangent
directions are independent": the tangent directions "are vectors in `ℝ^Par`".

The parameters of the model are a structure, `Params`. This file makes it a real vector space,
entry by entry: `AttnParams.equivProd` and `Params.equivProd` send a parameter to the tuple of
its fields, and the sum, the zero and the multiples of parameters are those of these tuples. So
`(θ + θ').E = θ.E + θ'.E`, `(c • θ).a0.WQ = c • θ.a0.WQ` and so on for every field, by
definition.
-/

namespace NanoRecord

open Matrix

namespace AttnParams

variable {ch hd q v : Type*}

/-- The parameters of one attention layer as the tuple of their fields. -/
def equivProd : AttnParams ch hd q v ≃
    (hd → Matrix ch q ℝ) × (hd → Matrix ch q ℝ) × (hd → Matrix ch v ℝ) × (hd → Matrix v ch ℝ)
      × ℝ × ℝ where
  toFun a := (a.WQ, a.WK, a.WV, a.WO, a.s0, a.s1)
  invFun := fun ⟨WQ, WK, WV, WO, s0, s1⟩ => ⟨WQ, WK, WV, WO, s0, s1⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (AttnParams ch hd q v) := equivProd.addCommGroup

noncomputable instance : Module ℝ (AttnParams ch hd q v) := AddEquiv.module ℝ equivProd.addEquiv

end AttnParams

namespace Params

variable {P pl hid V NB F cs cg : Type*}

/-- The parameters of the model as the tuple of their fields, in the order of `Params`. -/
def equivProd : Params P pl hid V NB F cs cg ≃
    (V → Chan P pl → ℝ) × Matrix (Chan P pl) V ℝ × (NB → Chan P pl → ℝ)
      × (V → Chan P pl → ℝ) × (V → Chan P pl → ℝ) × (V → Chan P pl → ℝ) × (V → Chan P pl → ℝ)
      × AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)
      × AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)
      × AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)
      × AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)
      × AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)
      × AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)
      × AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)
      × (Fin 11 → Matrix (Chan P pl) hid ℝ) × (Fin 11 → Matrix hid (Chan P pl) ℝ)
      × (Fin 11 → ℝ) × (Fin 11 → ℝ) × (Fin 11 → ℝ) × (Fin 11 → ℝ) × ℝ × ℝ × (cs → ℝ)
      × (Fin 3 → Matrix cg (Head P) ℝ) × (Fin 3 → Matrix cg (Head P) ℝ) × ℝ
      × Matrix (Chan P pl) F ℝ × Matrix F (OutPre P) ℝ × (OutPre P → ℝ)
      × Matrix (Chan P pl) F ℝ × Matrix F (OutPost P) ℝ × (OutPost P → ℝ)
      × Matrix (Chan P pl) F ℝ × Matrix F (Fin 14) ℝ × (Fin 14 → ℝ)
      × Matrix (Chan P pl) F ℝ × Matrix F (Fin 10) ℝ × (Fin 10 → ℝ)
      × (F → Fin 10 → Head P × Fin 2 → ℝ) where
  toFun θ := (θ.E, θ.D, θ.B, θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10, θ.a0, θ.a1, θ.a2, θ.a3, θ.a5, θ.a8,
    θ.a10, θ.Wr, θ.Ww, θ.ra, θ.pa, θ.rm, θ.pm, θ.lamS, θ.lamK, θ.ws, θ.Γs, θ.Γu, θ.γ, θ.Apre,
    θ.Bpre, θ.bpre, θ.Apost, θ.Bpost, θ.bpost, θ.Amu, θ.Bmu, θ.bmu, θ.Anu, θ.Bnu, θ.bnu, θ.Δ)
  invFun := fun ⟨E, D, B, Ev1, Ev2, Ev8, Ev10, a0, a1, a2, a3, a5, a8, a10, Wr, Ww, ra, pa, rm,
      pm, lamS, lamK, ws, Γs, Γu, γ, Apre, Bpre, bpre, Apost, Bpost, bpost, Amu, Bmu, bmu, Anu,
      Bnu, bnu, Δ⟩ =>
    ⟨E, D, B, Ev1, Ev2, Ev8, Ev10, a0, a1, a2, a3, a5, a8, a10, Wr, Ww, ra, pa, rm, pm, lamS,
      lamK, ws, Γs, Γu, γ, Apre, Bpre, bpre, Apost, Bpost, bpost, Amu, Bmu, bmu, Anu, Bnu, bnu, Δ⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
instance : AddCommGroup (Params P pl hid V NB F cs cg) := equivProd.addCommGroup

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
noncomputable instance : Module ℝ (Params P pl hid V NB F cs cg) :=
  AddEquiv.module ℝ equivProd.addEquiv

/-- The sum of two parameters is taken field by field (here for one field of each kind). -/
example (θ θ' : Params P pl hid V NB F cs cg) (c : ℝ) :
    (θ + θ').E = θ.E + θ'.E ∧ (θ + θ').a3.WQ = θ.a3.WQ + θ'.a3.WQ ∧ (θ + θ').γ = θ.γ + θ'.γ
      ∧ (c • θ).Δ = c • θ.Δ ∧ (c • θ).a10.s1 = c * θ.a10.s1
      ∧ (0 : Params P pl hid V NB F cs cg).Bnu = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Params

end NanoRecord
