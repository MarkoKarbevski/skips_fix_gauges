import NanoRecord.Model.Tangent

/-!
# The tangent directions as velocities

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, "The tangent
directions are independent": "The tangent directions of a family at `θ` are the derivatives, at
the base point, of the image of `θ` along the differentiable curves of parameters through the
base point. They are vectors in `ℝ^Par`."

* `AttnParams.HasVelocity`, `Params.HasVelocity`: a curve `σ : ℝ → Params` has the velocity `w`
  at `0`: every entry of `σ s` is differentiable in `s` at `0`, with the derivative that `w` has
  at this entry.
* `Tan.S1`, …, `Tan.L18`: the 28 summands of `tangentFun` (`Model/Tangent.lean`), each as a
  function of the parameters of its own families. Step 5 displays 30 formulas: `Tan.S1` holds the
  two of (S1), `Tan.L5` the two of line 5, and the two of line 7 are `Tan.L7a` and `Tan.L7b`.
  Their text is copied from `tangentFun`. `tangentFun_eq_sum`: `tangentFun θ f` is their sum.
-/

namespace NanoRecord

open Matrix

namespace AttnParams

variable {ch hd q v : Type*}

/-- The curve `σ` of parameters of one attention layer has the velocity `w` at `0`, entry by
entry. -/
structure HasVelocity (σ : ℝ → AttnParams ch hd q v) (w : AttnParams ch hd q v) : Prop where
  /-- the entries of `W_Q` -/
  WQ : ∀ i a b, HasDerivAt (fun s => (σ s).WQ i a b) (w.WQ i a b) 0
  /-- the entries of `W_K` -/
  WK : ∀ i a b, HasDerivAt (fun s => (σ s).WK i a b) (w.WK i a b) 0
  /-- the entries of `W_V` -/
  WV : ∀ i a b, HasDerivAt (fun s => (σ s).WV i a b) (w.WV i a b) 0
  /-- the entries of `W_O` -/
  WO : ∀ i a b, HasDerivAt (fun s => (σ s).WO i a b) (w.WO i a b) 0
  /-- `s₀` -/
  s0 : HasDerivAt (fun s => (σ s).s0) w.s0 0
  /-- `s₁` -/
  s1 : HasDerivAt (fun s => (σ s).s1) w.s1 0

end AttnParams

namespace Params

variable {P pl hid V NB F cs cg : Type*}

/-- The curve `σ` of parameters has the velocity `w` at `0`, entry by entry. -/
structure HasVelocity (σ : ℝ → Params P pl hid V NB F cs cg)
    (w : Params P pl hid V NB F cs cg) : Prop where
  /-- the field `E` -/
  E_vel : ∀ a b, HasDerivAt (fun s => (σ s).E a b) (w.E a b) 0
  /-- the field `D` -/
  D_vel : ∀ a b, HasDerivAt (fun s => (σ s).D a b) (w.D a b) 0
  /-- the field `B` -/
  B_vel : ∀ a b, HasDerivAt (fun s => (σ s).B a b) (w.B a b) 0
  /-- the field `Ev1` -/
  Ev1_vel : ∀ a b, HasDerivAt (fun s => (σ s).Ev1 a b) (w.Ev1 a b) 0
  /-- the field `Ev2` -/
  Ev2_vel : ∀ a b, HasDerivAt (fun s => (σ s).Ev2 a b) (w.Ev2 a b) 0
  /-- the field `Ev8` -/
  Ev8_vel : ∀ a b, HasDerivAt (fun s => (σ s).Ev8 a b) (w.Ev8 a b) 0
  /-- the field `Ev10` -/
  Ev10_vel : ∀ a b, HasDerivAt (fun s => (σ s).Ev10 a b) (w.Ev10 a b) 0
  /-- the field `a0` -/
  a0_vel : AttnParams.HasVelocity (fun s => (σ s).a0) w.a0
  /-- the field `a1` -/
  a1_vel : AttnParams.HasVelocity (fun s => (σ s).a1) w.a1
  /-- the field `a2` -/
  a2_vel : AttnParams.HasVelocity (fun s => (σ s).a2) w.a2
  /-- the field `a3` -/
  a3_vel : AttnParams.HasVelocity (fun s => (σ s).a3) w.a3
  /-- the field `a5` -/
  a5_vel : AttnParams.HasVelocity (fun s => (σ s).a5) w.a5
  /-- the field `a8` -/
  a8_vel : AttnParams.HasVelocity (fun s => (σ s).a8) w.a8
  /-- the field `a10` -/
  a10_vel : AttnParams.HasVelocity (fun s => (σ s).a10) w.a10
  /-- the field `Wr` -/
  Wr_vel : ∀ a b c, HasDerivAt (fun s => (σ s).Wr a b c) (w.Wr a b c) 0
  /-- the field `Ww` -/
  Ww_vel : ∀ a b c, HasDerivAt (fun s => (σ s).Ww a b c) (w.Ww a b c) 0
  /-- the field `ra` -/
  ra_vel : ∀ a, HasDerivAt (fun s => (σ s).ra a) (w.ra a) 0
  /-- the field `pa` -/
  pa_vel : ∀ a, HasDerivAt (fun s => (σ s).pa a) (w.pa a) 0
  /-- the field `rm` -/
  rm_vel : ∀ a, HasDerivAt (fun s => (σ s).rm a) (w.rm a) 0
  /-- the field `pm` -/
  pm_vel : ∀ a, HasDerivAt (fun s => (σ s).pm a) (w.pm a) 0
  /-- the field `lamS` -/
  lamS_vel : HasDerivAt (fun s => (σ s).lamS) w.lamS 0
  /-- the field `lamK` -/
  lamK_vel : HasDerivAt (fun s => (σ s).lamK) w.lamK 0
  /-- the field `ws` -/
  ws_vel : ∀ a, HasDerivAt (fun s => (σ s).ws a) (w.ws a) 0
  /-- the field `Γs` -/
  Γs_vel : ∀ a b c, HasDerivAt (fun s => (σ s).Γs a b c) (w.Γs a b c) 0
  /-- the field `Γu` -/
  Γu_vel : ∀ a b c, HasDerivAt (fun s => (σ s).Γu a b c) (w.Γu a b c) 0
  /-- the field `γ` -/
  γ_vel : HasDerivAt (fun s => (σ s).γ) w.γ 0
  /-- the field `Apre` -/
  Apre_vel : ∀ a b, HasDerivAt (fun s => (σ s).Apre a b) (w.Apre a b) 0
  /-- the field `Bpre` -/
  Bpre_vel : ∀ a b, HasDerivAt (fun s => (σ s).Bpre a b) (w.Bpre a b) 0
  /-- the field `bpre` -/
  bpre_vel : ∀ a, HasDerivAt (fun s => (σ s).bpre a) (w.bpre a) 0
  /-- the field `Apost` -/
  Apost_vel : ∀ a b, HasDerivAt (fun s => (σ s).Apost a b) (w.Apost a b) 0
  /-- the field `Bpost` -/
  Bpost_vel : ∀ a b, HasDerivAt (fun s => (σ s).Bpost a b) (w.Bpost a b) 0
  /-- the field `bpost` -/
  bpost_vel : ∀ a, HasDerivAt (fun s => (σ s).bpost a) (w.bpost a) 0
  /-- the field `Amu` -/
  Amu_vel : ∀ a b, HasDerivAt (fun s => (σ s).Amu a b) (w.Amu a b) 0
  /-- the field `Bmu` -/
  Bmu_vel : ∀ a b, HasDerivAt (fun s => (σ s).Bmu a b) (w.Bmu a b) 0
  /-- the field `bmu` -/
  bmu_vel : ∀ a, HasDerivAt (fun s => (σ s).bmu a) (w.bmu a) 0
  /-- the field `Anu` -/
  Anu_vel : ∀ a b, HasDerivAt (fun s => (σ s).Anu a b) (w.Anu a b) 0
  /-- the field `Bnu` -/
  Bnu_vel : ∀ a b, HasDerivAt (fun s => (σ s).Bnu a b) (w.Bnu a b) 0
  /-- the field `bnu` -/
  bnu_vel : ∀ a, HasDerivAt (fun s => (σ s).bnu a) (w.bnu a) 0
  /-- the field `Δ` -/
  Δ_vel : ∀ a b c, HasDerivAt (fun s => (σ s).Δ a b c) (w.Δ a b c) 0

end Params

section Summands

variable {P pl hid V NB F cs cg : Type*} [DecidableEq P] [Fintype pl] [DecidableEq pl]

/-- The summand of `tangentFun` for (S1). -/
noncomputable def Tan.S1 (θ : Params P pl hid V NB F cs cg)
    (q1 : Head P → pl → ℝ)
    (q8 : Head P → pl → ℝ)
    (q3 : Head P → (pl → ℝ) × skewMat (Rot pl))
    (q10 : Head P → (pl → ℝ) × skewMat (Rot pl))
    (q0 : P → pl → ℝ)
    (q2 : P → pl → ℝ)
    (q5 : P → pl → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
    a1 := θ.a1.dQK fun i => rotDeriv (q1 i)
    a8 := θ.a8.dQK fun i => rotDeriv (q8 i)
    a3 := θ.a3.dQK fun i => wideBlock (rotDeriv (q3 i).1) (q3 i).2
    a10 := θ.a10.dQK fun i => wideBlock (rotDeriv (q10 i).1) (q10 i).2
    a0 := θ.a0.dQK fun i => rotDeriv (q0 i.2)
    a2 := θ.a2.dQK fun i => rotDeriv (q2 i.2)
    a5 := θ.a5.dQK fun i => rotDeriv (q5 i.2) }

/-- The summand of `tangentFun` for (S2)(a). -/
noncomputable def Tan.S2a (θ : Params P pl hid V NB F cs cg)
    (v0 : P → Matrix (Wide pl) (Wide pl) ℝ)
    (v5 : P → Matrix (Wide pl) (Wide pl) ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      a0 := θ.a0.dVO fun i => v0 i.2
      a5 := θ.a5.dVO fun i => v5 i.2 }

/-- The summand of `tangentFun` for (S2)(b). -/
noncomputable def Tan.S2b (θ : Params P pl hid V NB F cs cg)
    (v3 : Head P → ℝ × skewMat (Wide pl)) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with a3 := θ.a3.dVO fun i => (v3 i).1 • (1 : Matrix (Wide pl) (Wide pl) ℝ) + (v3 i).2 }

/-- The summand of `tangentFun` for (S2)(c), with `Π = blockdiag(0, I)` and `ρ = b_ν[5] / b_ν[3]`.
-/
noncomputable def Tan.S2c (θ : Params P pl hid V NB F cs cg)
    (c2 : P → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  let ρ : ℝ := θ.bnu 5 / θ.bnu 3
  { Z with
      a2 := θ.a2.dVO fun i => c2 i.2 • wideBlock (0 : Matrix (Rot pl) (Rot pl) ℝ) 1
      Ev2 := fun v ch => if ch.2.1 = 1 then c2 ch.1.2 * θ.Ev2 v ch else 0
      Ev1 := fun v ch => if ch.2.1 = 1 then -(c2 ch.1.2 * ρ * θ.Ev2 v ch) else 0
      Δ := fun φ k g =>
        if k = 5 ∧ g.2 = 1 then
          c2 g.1.2 * (ρ * (θ.Bnu φ 3 + θ.Δ φ 3 g) - (θ.Bnu φ 5 + θ.Δ φ 5 g))
        else 0 }

/-- The summand of `tangentFun` for (S2)(d), for the layers 1, 2, 8 with the sources 3, 5, 7. -/
noncomputable def Tan.S2d (θ : Params P pl hid V NB F cs cg)
    (d : Fin 3 → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with
      Ev1 := d 0 • θ.Ev1
      Ev2 := d 1 • θ.Ev2
      Ev8 := d 2 • θ.Ev8
      Γu := fun r => (-(d r)) • θ.Γu r
      a1 := θ.a1.dVO fun _ => d 0 • (1 : Matrix (Rot pl) (Rot pl) ℝ)
      a2 := θ.a2.dVO fun _ => d 1 • (1 : Matrix (Wide pl) (Wide pl) ℝ)
      a8 := θ.a8.dVO fun _ => d 2 • (1 : Matrix (Rot pl) (Rot pl) ℝ) }
    + θ.wtNu fun k => if k = 3 then -(d 0) else if k = 5 then -(d 1)
        else if k = 7 then -(d 2) else 0)

/-- The summand of `tangentFun` for (S2)(e). -/
noncomputable def Tan.S2e (θ : Params P pl hid V NB F cs cg)
    (e : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with a10 := θ.a10.dVO fun _ => e • (1 : Matrix (Wide pl) (Wide pl) ℝ) }
    + θ.wtMu fun k => if k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)) then e else 0)

/-- The summand of `tangentFun` for (S3). -/
noncomputable def Tan.S3 (θ : Params P pl hid V NB F cs cg)
    (u : Fin 11 → hid → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      Wr := fun j => Matrix.of fun ch i => u j i * θ.Wr j ch i
      Ww := fun j => Matrix.of fun i ch => -2 * u j i * θ.Ww j i ch }

/-- The summand of `tangentFun` for (S4)(a). -/
noncomputable def Tan.S4a (_θ : Params P pl hid V NB F cs cg)
    (m : Fin 10 → F → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      Bnu := Matrix.of fun φ k => m k φ
      Δ := fun φ k _ => -(m k φ) }

/-- The summand of `tangentFun` for (S4)(b), with `ŵ^g = b_ν[7] w_3^g − b_ν[3] w_7^g`. -/
noncomputable def Tan.S4b (θ : Params P pl hid V NB F cs cg)
    (t : Head P → Fin 4 → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  let T : Fin 4 → V → Chan P pl → ℝ := ![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10]
  { Z with
      Ev1 := fun v ch => if ch.2.1 = 1 then θ.bnu 7 * ∑ a, t ch.1 a * T a v ch else 0
      Ev8 := fun v ch => if ch.2.1 = 1 then -(θ.bnu 3 * ∑ a, t ch.1 a * T a v ch) else 0
      Δ := fun φ k g =>
        if g.2 = 1 then
          match tableOf k with
          | some a => -(t g.1 a * (θ.bnu 7 * (θ.Bnu φ 3 + θ.Δ φ 3 g)
              - θ.bnu 3 * (θ.Bnu φ 7 + θ.Δ φ 7 g)))
          | none => 0
        else 0 }

/-- The summand of `tangentFun` for (S5), line 1. -/
noncomputable def Tan.L1 (θ : Params P pl hid V NB F cs cg)
    (g1 : AttLayer → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      a0 := θ.a0.dS0 (g1 .l0)
      a1 := θ.a1.dS0 (g1 .l1)
      a2 := θ.a2.dS0 (g1 .l2)
      a3 := θ.a3.dS0 (g1 .l3)
      a5 := θ.a5.dS0 (g1 .l5)
      a8 := θ.a8.dS0 (g1 .l8)
      a10 := θ.a10.dS0 (g1 .l10) }

/-- The summand of `tangentFun` for (S5), line 2. -/
noncomputable def Tan.L2 (θ : Params P pl hid V NB F cs cg)
    (g2 : AttLayer → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      a0 := θ.a0.dS1 (g2 .l0)
      a1 := θ.a1.dS1 (g2 .l1)
      a2 := θ.a2.dS1 (g2 .l2)
      a3 := θ.a3.dS1 (g2 .l3)
      a5 := θ.a5.dS1 (g2 .l5)
      a8 := θ.a8.dS1 (g2 .l8)
      a10 := θ.a10.dS1 (g2 .l10) }

/-- The summand of `tangentFun` for (S5), line 3. -/
noncomputable def Tan.L3 (θ : Params P pl hid V NB F cs cg)
    (g3 : {ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  let c3 : Fin 11 → ℝ := fun ℓ =>
    if h : ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then g3 ⟨ℓ, h⟩ else 0
  { Z with
      pa := fun ℓ => c3 ℓ * θ.pa ℓ
      a0 := θ.a0.dWO fun _ => c3 0
      a1 := θ.a1.dWO fun _ => c3 1
      a2 := θ.a2.dWO fun _ => c3 2
      a3 := θ.a3.dWO fun _ => c3 3
      a5 := θ.a5.dWO fun _ => c3 5
      a8 := θ.a8.dWO fun _ => c3 8 }

/-- The summand of `tangentFun` for (S5), line 4. -/
noncomputable def Tan.L4 (θ : Params P pl hid V NB F cs cg)
    (g4 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  (θ.wtMu (Pi.single 9 g4) + { Z with a10 := θ.a10.dWO fun _ => g4 })

/-- The summand of `tangentFun` for (S5), line 5. -/
noncomputable def Tan.L5 (θ : Params P pl hid V NB F cs cg)
    (g5 : {ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  let c5 : Fin 11 → ℝ := fun ℓ => if h : ℓ ≠ 7 ∧ ℓ ≠ 10 then g5 ⟨ℓ, h⟩ else 0
  { Z with
      pm := fun ℓ => c5 ℓ * θ.pm ℓ
      Ww := fun j => (-(c5 (mlpLayer j))) • θ.Ww j }

/-- The summand of `tangentFun` for (S5), line 6. -/
noncomputable def Tan.L6 (θ : Params P pl hid V NB F cs cg)
    (g6 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  (θ.wtMu (Pi.single 13 g6) + { Z with Ww := Pi.single 10 ((-g6) • θ.Ww 10) })

/-- The summand of `tangentFun` for (S5), line 7, layer 3. -/
noncomputable def Tan.L7a (θ : Params P pl hid V NB F cs cg)
    (g7a : Head P → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  (θ.wtPre (Sum.elim (fun p => if p.1 = 2 then g7a p.2 else 0) fun _ => 0)
    + { Z with a3 := θ.a3.dWO g7a })

/-- The summand of `tangentFun` for (S5), line 7, layer 10. -/
noncomputable def Tan.L7b (θ : Params P pl hid V NB F cs cg)
    (g7b : Head P → ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  (θ.wtPost (Sum.elim g7b fun _ => 0) + { Z with a10 := θ.a10.dWO g7b })

/-- The summand of `tangentFun` for (S5), line 8. -/
noncomputable def Tan.L8 (θ : Params P pl hid V NB F cs cg)
    (g8 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      γ := g8 * θ.γ
      Bpre := (-g8) • θ.Bpre
      bpre := (-g8) • θ.bpre
      Bpost := (-g8) • θ.Bpost
      bpost := (-g8) • θ.bpost }

/-- The summand of `tangentFun` for (S5), line 9. -/
noncomputable def Tan.L9 (θ : Params P pl hid V NB F cs cg)
    (g9 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with lamK := g9 } + θ.wtPost (Pi.single OutPost.κ (-((1 - sig θ.lamK) * g9))))

/-- The summand of `tangentFun` for (S5), line 10. -/
noncomputable def Tan.L10 (θ : Params P pl hid V NB F cs cg)
    (g10 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with
      rm := Pi.single 7 (g10 * θ.rm 7)
      ra := Pi.single 7 (-(g10 * θ.ra 7)) }
    + θ.wtPost (Pi.single OutPost.ξ7 (-g10)))

/-- The summand of `tangentFun` for (S5), line 11. -/
noncomputable def Tan.L11 (θ : Params P pl hid V NB F cs cg)
    (g11 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  (θ.wtMu (fun k => if k = 8 then g11 else if k = 3 ∨ k = 4 ∨ k = 5 then -g11 else 0)
    + { Z with bmu := Pi.single 5 (-(10 * g11)) })

/-- The summand of `tangentFun` for (S5), line 12. -/
noncomputable def Tan.L12 (θ : Params P pl hid V NB F cs cg)
    (g12 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with B := (-g12) • θ.B }
    + θ.wtPre (fun o => if o = OutPre.η0 ∨ o = OutPre.η1 then g12 else 0)
    + θ.wtPost (fun o => if o = OutPost.η4 ∨ o = OutPost.η5 ∨ o = OutPost.η9 then g12 else 0)
    + θ.wtMu (Pi.single 11 g12))

/-- The summand of `tangentFun` for (S5), line 13. -/
noncomputable def Tan.L13 (θ : Params P pl hid V NB F cs cg)
    (g13 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with Ev10 := (-g13) • θ.Ev10 }
    + θ.wtMu (fun k => if k = 6 ∨ k = 7 then g13 else 0) + θ.wtNu (Pi.single 6 g13))

/-- The summand of `tangentFun` for (S5), line 14. -/
noncomputable def Tan.L14 (θ : Params P pl hid V NB F cs cg)
    (g14 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with
      rm := Pi.single 3 (g14 * θ.rm 3)
      pm := Pi.single 3 (g14 * θ.pm 3)
      Apost := (-g14) • θ.Apost
      ra := Pi.single 4 (-(g14 * θ.ra 4)) }
    + θ.wtPost (Pi.single OutPost.κ (-g14)) + θ.wtNu (Pi.single 4 (-g14)))

/-- The summand of `tangentFun` for (S5), line 15. -/
noncomputable def Tan.L15 (θ : Params P pl hid V NB F cs cg)
    (g15 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      rm := Pi.single 6 (g15 * θ.rm 6)
      pm := Pi.single 6 (g15 * θ.pm 6)
      ra := Pi.single 7 (-(g15 * θ.ra 7)) }

/-- The summand of `tangentFun` for (S5), line 16. -/
noncomputable def Tan.L16 (θ : Params P pl hid V NB F cs cg)
    (g16 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      rm := Pi.single 8 (g16 * θ.rm 8)
      pm := Pi.single 8 (g16 * θ.pm 8)
      ra := Pi.single 9 (-(g16 * θ.ra 9)) }

/-- The summand of `tangentFun` for (S5), line 17. -/
noncomputable def Tan.L17 (θ : Params P pl hid V NB F cs cg)
    (g17 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  ({ Z with
      rm := Pi.single 9 (g17 * θ.rm 9)
      pm := Pi.single 9 (g17 * θ.pm 9)
      Amu := (-g17) • θ.Amu
      bmu := Pi.single 5 (-(10 * g17)) }
    + θ.wtMu (fun k => if k = 2 ∨ k = 5 then -g17 else 0) + θ.wtNu (Pi.single 2 (-g17)))

/-- The summand of `tangentFun` for (S5), the last map (line 18). -/
noncomputable def Tan.L18 (θ : Params P pl hid V NB F cs cg)
    (g18 : ℝ) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  { Z with
      bmu := fun k => if k = 3 then 10 * g18 else if k = 10 then -(g18 * θ.bmu 8) else 0
      Bmu := Matrix.of fun φ k => if k = 10 then -(g18 * θ.Bmu φ 8) else 0 }

/-- Two sums are equal when their terms are. -/
private theorem add_congr2 {M : Type*} [Add M] {a a' b b' : M} (h : a = a') (h' : b = b') :
    a + b = a' + b' := by
  rw [h, h']

/-- `Λ_θ f` is the sum of the summands of Step 5, each with the parameters that `f` gives its
families. -/
theorem tangentFun_eq_sum (θ : Params P pl hid V NB F cs cg) (f : Dirs P pl hid F) :
    tangentFun θ f =
      Tan.S1 θ f.q1 f.q8 f.q3 f.q10 f.q0 f.q2 f.q5 +
      Tan.S2a θ f.v0 f.v5 +
      Tan.S2b θ f.v3 +
      Tan.S2c θ f.c2 +
      Tan.S2d θ f.d +
      Tan.S2e θ f.e +
      Tan.S3 θ f.u +
      Tan.S4a θ f.m +
      Tan.S4b θ f.t +
      Tan.L1 θ f.g1 +
      Tan.L2 θ f.g2 +
      Tan.L3 θ f.g3 +
      Tan.L4 θ f.g4 +
      Tan.L5 θ f.g5 +
      Tan.L6 θ f.g6 +
      Tan.L7a θ f.g7a +
      Tan.L7b θ f.g7b +
      Tan.L8 θ f.g8 +
      Tan.L9 θ f.g9 +
      Tan.L10 θ f.g10 +
      Tan.L11 θ f.g11 +
      Tan.L12 θ f.g12 +
      Tan.L13 θ f.g13 +
      Tan.L14 θ f.g14 +
      Tan.L15 θ f.g15 +
      Tan.L16 θ f.g16 +
      Tan.L17 θ f.g17 +
      Tan.L18 θ f.g18 := by
  unfold tangentFun
  extract_lets Z T ρ c3 c5
  iterate 27 with_reducible refine add_congr2 ?_ ?_
  all_goals first
    | unfold Tan.S1 | unfold Tan.S2a | unfold Tan.S2b | unfold Tan.S2c | unfold Tan.S2d
    | unfold Tan.S2e | unfold Tan.S3 | unfold Tan.S4a | unfold Tan.S4b | unfold Tan.L1
    | unfold Tan.L2 | unfold Tan.L3 | unfold Tan.L4 | unfold Tan.L5 | unfold Tan.L6
    | unfold Tan.L7a | unfold Tan.L7b | unfold Tan.L8 | unfold Tan.L9 | unfold Tan.L10
    | unfold Tan.L11 | unfold Tan.L12 | unfold Tan.L13 | unfold Tan.L14 | unfold Tan.L15
    | unfold Tan.L16 | unfold Tan.L17 | unfold Tan.L18
  all_goals with_reducible_and_instances rfl

end Summands

end NanoRecord
