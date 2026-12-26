import NanoRecord.Model.Space
import NanoRecord.Model.Maps

/-!
# The tangent directions of the maps (S1) to (S5)

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, "The tangent
directions are independent", the paragraphs "Families", "Blocks", "Matrices" and Step 5.

* `Dirs`: the product `V` of the parameter spaces of all families, one field for each formula
  of Step 5. Its dimension is the number `𝒩` of the paper (`finrank_dirs`, `Model/Count.lean`).
* `tangent θ : Dirs →ₗ[ℝ] Params`: the sum `Λ_θ` of the tangent directions of Step 5. The vector
  `[P : Q]` of the paper, with the entries of `Q` in the block `P` and zero elsewhere, is
  `{ (0 : Params …) with P := Q }`, and `[P]` is `[P : P]` with the value of the block at `θ`.

The parameter of a family (S1) of narrow queries and keys is a row `φ̇ : pl → ℝ`, and its matrix
is `K̇ = blockdiag(φ̇_1 Ω, …)` (`rotDeriv`); for wide ones it is a pair of such a row and an
antisymmetric matrix `K̇'` on the stationary entries. The parameter of (S2)(b) is a pair of a
number `ċ` and an antisymmetric matrix `Ȯ`, with `K̇ = ċ I + Ȯ`.

That each of these vectors is the derivative at `θ` of a curve of parameters that give the
function of `θ` (the proof of Step 5) is stated in `Model/Velocity.lean` and proved in
`Model/CurvesMatrix.lean`, `Model/CurvesScaleA.lean`, `Model/CurvesScaleB.lean` and
`Model/CurvesAffine.lean`.
-/

namespace NanoRecord

open Matrix

/-- The antisymmetric `n × n` matrices, `𝔰𝔬(n)`. -/
def skewMat (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {A | Aᵀ = -A}
  add_mem' := by
    intro a b ha hb
    change (a + b)ᵀ = -(a + b)
    rw [Matrix.transpose_add, show aᵀ = -a from ha, show bᵀ = -b from hb, neg_add]
  zero_mem' := by
    change (0 : Matrix n n ℝ)ᵀ = -0
    rw [Matrix.transpose_zero, neg_zero]
  smul_mem' := by
    intro c a ha
    change (c • a)ᵀ = -(c • a)
    rw [Matrix.transpose_smul, show aᵀ = -a from ha, smul_neg]

/-- `blockdiag(φ̇_1 Ω, φ̇_2 Ω, …)` with `Ω` the matrix with the rows `(0, 1)` and `(−1, 0)`: the
derivative of `rotPlanes φ 1` in the angles, at the angles `0`, in the direction `φ̇`. -/
def rotDeriv {pl : Type*} [DecidableEq pl] (φ : pl → ℝ) : Matrix (Rot pl) (Rot pl) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (if x.2 = y.2 then 0 else if x.2 = 0 then φ x.1 else -φ x.1) else 0

/-- The numbers of the layers of the eleven MLPs `0, …, 6, 8, 8', 9, 10`. -/
def mlpLayer : Fin 11 → Fin 11 := ![0, 1, 2, 3, 4, 5, 6, 8, 8, 9, 10]

instance : Fintype AttLayer where
  elems := {.l0, .l1, .l2, .l3, .l5, .l8, .l10}
  complete := by intro x; cases x <;> decide

namespace AttnParams

variable {ch hd q v : Type*} [Fintype q] [Fintype v]

/-- `[W_Q : W_Q K̇] + [W_K : W_K K̇]` for every head. -/
def dQK (a : AttnParams ch hd q v) (K : hd → Matrix q q ℝ) : AttnParams ch hd q v :=
  { WQ := fun i => a.WQ i * K i, WK := fun i => a.WK i * K i, WV := 0, WO := 0, s0 := 0,
    s1 := 0 }

/-- `[W_V : W_V K̇] − [W_O : K̇ W_O]` for every head. -/
def dVO (a : AttnParams ch hd q v) (K : hd → Matrix v v ℝ) : AttnParams ch hd q v :=
  { WQ := 0, WK := 0, WV := fun i => a.WV i * K i, WO := fun i => -(K i * a.WO i), s0 := 0,
    s1 := 0 }

omit [Fintype q] [Fintype v] in
/-- `c ([s₀] − Σ_i ([W_Q] + [W_K] + [W_V]))`. -/
def dS0 (a : AttnParams ch hd q v) (c : ℝ) : AttnParams ch hd q v :=
  { WQ := (-c) • a.WQ, WK := (-c) • a.WK, WV := (-c) • a.WV, WO := 0, s0 := c * a.s0, s1 := 0 }

omit [Fintype q] [Fintype v] in
/-- `c ([s₁] − Σ_i [W_O])`. -/
def dS1 (a : AttnParams ch hd q v) (c : ℝ) : AttnParams ch hd q v :=
  { WQ := 0, WK := 0, WV := 0, WO := (-c) • a.WO, s0 := 0, s1 := c * a.s1 }

omit [Fintype q] [Fintype v] in
/-- `− Σ_i c_i [W_{O,i}]`. -/
def dWO (a : AttnParams ch hd q v) (c : hd → ℝ) : AttnParams ch hd q v :=
  { WQ := 0, WK := 0, WV := 0, WO := fun i => (-(c i)) • a.WO i, s0 := 0, s1 := 0 }

end AttnParams

/-- The parameter spaces of the families of Step 5: the space `V`. -/
structure Dirs (P pl hid F : Type*) where
  /-- (S1), layer 1: `φ̇` for every head -/
  q1 : Head P → pl → ℝ
  /-- (S1), layer 8 -/
  q8 : Head P → pl → ℝ
  /-- (S1), layer 3: `φ̇` and `K̇'` for every head -/
  q3 : Head P → (pl → ℝ) × skewMat (Rot pl)
  /-- (S1), layer 10 -/
  q10 : Head P → (pl → ℝ) × skewMat (Rot pl)
  /-- (S1), layer 0: `φ̇` for every pair -/
  q0 : P → pl → ℝ
  /-- (S1), layer 2 -/
  q2 : P → pl → ℝ
  /-- (S1), layer 5 -/
  q5 : P → pl → ℝ
  /-- (S2)(a), layer 0: `K̇` for every pair -/
  v0 : P → Matrix (Wide pl) (Wide pl) ℝ
  /-- (S2)(a), layer 5 -/
  v5 : P → Matrix (Wide pl) (Wide pl) ℝ
  /-- (S2)(b): `ċ` and `Ȯ` for every head, with `K̇ = ċ I + Ȯ` -/
  v3 : Head P → ℝ × skewMat (Wide pl)
  /-- (S2)(c): a number for every pair -/
  c2 : P → ℝ
  /-- (S2)(d): a number for each of the layers 1, 2, 8 -/
  d : Fin 3 → ℝ
  /-- (S2)(e) -/
  e : ℝ
  /-- (S3): a number for every hidden unit of every MLP -/
  u : Fin 11 → hid → ℝ
  /-- (S4)(a): a column `ι` for every source -/
  m : Fin 10 → F → ℝ
  /-- (S4)(b): a row `ṁ ∈ ℝ⁴` for the second group of the slice of every head -/
  t : Head P → Fin 4 → ℝ
  /-- (S5), line 1: a number for every attention layer -/
  g1 : AttLayer → ℝ
  /-- (S5), line 2 -/
  g2 : AttLayer → ℝ
  /-- (S5), line 3: a number for each of the layers 0, 1, 2, 3, 5, 8 -/
  g3 : {ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} → ℝ
  /-- (S5), line 4 -/
  g4 : ℝ
  /-- (S5), line 5: a number for each of the layers 0, …, 6, 8, 9 -/
  g5 : {ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} → ℝ
  /-- (S5), line 6 -/
  g6 : ℝ
  /-- (S5), line 7, layer 3: a number for every head -/
  g7a : Head P → ℝ
  /-- (S5), line 7, layer 10 -/
  g7b : Head P → ℝ
  /-- (S5), line 8 -/
  g8 : ℝ
  /-- (S5), line 9 -/
  g9 : ℝ
  /-- (S5), line 10 -/
  g10 : ℝ
  /-- (S5), line 11 -/
  g11 : ℝ
  /-- (S5), line 12 -/
  g12 : ℝ
  /-- (S5), line 13 -/
  g13 : ℝ
  /-- (S5), line 14 -/
  g14 : ℝ
  /-- (S5), line 15 -/
  g15 : ℝ
  /-- (S5), line 16 -/
  g16 : ℝ
  /-- (S5), line 17 -/
  g17 : ℝ
  /-- (S5), the last map (line 18): `ι` -/
  g18 : ℝ

namespace Dirs

variable {P pl hid F : Type*}

/-- The parameters of all families as the tuple of their fields. -/
def equivProd : Dirs P pl hid F ≃
    (Head P → pl → ℝ) × (Head P → pl → ℝ) × (Head P → (pl → ℝ) × skewMat (Rot pl))
      × (Head P → (pl → ℝ) × skewMat (Rot pl)) × (P → pl → ℝ) × (P → pl → ℝ) × (P → pl → ℝ)
      × (P → Matrix (Wide pl) (Wide pl) ℝ) × (P → Matrix (Wide pl) (Wide pl) ℝ)
      × (Head P → ℝ × skewMat (Wide pl)) × (P → ℝ) × (Fin 3 → ℝ) × ℝ × (Fin 11 → hid → ℝ)
      × (Fin 10 → F → ℝ) × (Head P → Fin 4 → ℝ) × (AttLayer → ℝ) × (AttLayer → ℝ)
      × ({ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} → ℝ) × ℝ
      × ({ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} → ℝ) × ℝ × (Head P → ℝ) × (Head P → ℝ)
      × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun f := (f.q1, f.q8, f.q3, f.q10, f.q0, f.q2, f.q5, f.v0, f.v5, f.v3, f.c2, f.d, f.e, f.u,
    f.m, f.t, f.g1, f.g2, f.g3, f.g4, f.g5, f.g6, f.g7a, f.g7b, f.g8, f.g9, f.g10, f.g11, f.g12,
    f.g13, f.g14, f.g15, f.g16, f.g17, f.g18)
  invFun := fun ⟨q1, q8, q3, q10, q0, q2, q5, v0, v5, v3, c2, d, e, u, m, t, g1, g2, g3, g4, g5,
      g6, g7a, g7b, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ =>
    ⟨q1, q8, q3, q10, q0, q2, q5, v0, v5, v3, c2, d, e, u, m, t, g1, g2, g3, g4, g5, g6, g7a,
      g7b, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
instance : AddCommGroup (Dirs P pl hid F) := equivProd.addCommGroup

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
noncomputable instance : Module ℝ (Dirs P pl hid F) := AddEquiv.module ℝ equivProd.addEquiv

end Dirs

namespace Params

variable {P pl hid V NB F cs cg : Type*}

/-- `Σ_o s_o [wt(o)]` over the outputs `o` of `g_pre`. -/
def wtPre (θ : Params P pl hid V NB F cs cg) (s : OutPre P → ℝ) : Params P pl hid V NB F cs cg :=
  { (0 : Params P pl hid V NB F cs cg) with
    Bpre := Matrix.of fun f o => s o * θ.Bpre f o
    bpre := fun o => s o * θ.bpre o }

/-- `Σ_o s_o [wt(o)]` over the outputs `o` of `g_post`. -/
def wtPost (θ : Params P pl hid V NB F cs cg) (s : OutPost P → ℝ) :
    Params P pl hid V NB F cs cg :=
  { (0 : Params P pl hid V NB F cs cg) with
    Bpost := Matrix.of fun f o => s o * θ.Bpost f o
    bpost := fun o => s o * θ.bpost o }

/-- `Σ_k s_k [wt(μ_k)]`. -/
def wtMu (θ : Params P pl hid V NB F cs cg) (s : Fin 14 → ℝ) : Params P pl hid V NB F cs cg :=
  { (0 : Params P pl hid V NB F cs cg) with
    Bmu := Matrix.of fun f k => s k * θ.Bmu f k
    bmu := fun k => s k * θ.bmu k }

/-- `Σ_k s_k [wt(ν_k)]`: the columns of `B_ν`, the entries of `b_ν` and the columns of `Δ` for
all groups. -/
def wtNu (θ : Params P pl hid V NB F cs cg) (s : Fin 10 → ℝ) : Params P pl hid V NB F cs cg :=
  { (0 : Params P pl hid V NB F cs cg) with
    Bnu := Matrix.of fun f k => s k * θ.Bnu f k
    bnu := fun k => s k * θ.bnu k
    Δ := fun f k g => s k * θ.Δ f k g }

end Params

section Tangent

variable {P pl hid V NB F cs cg : Type*} [DecidableEq P] [Fintype pl] [DecidableEq pl]

/-- The function `Λ_θ`: the sum, over all families, of the tangent direction of Step 5 with the
parameter that `f` gives the family. Each summand is named after its formula in Step 5. -/
noncomputable def tangentFun (θ : Params P pl hid V NB F cs cg) (f : Dirs P pl hid F) :
    Params P pl hid V NB F cs cg :=
  let Z : Params P pl hid V NB F cs cg := 0
  let T : Fin 4 → V → Chan P pl → ℝ := ![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10]
  let ρ : ℝ := θ.bnu 5 / θ.bnu 3
  let c3 : Fin 11 → ℝ := fun ℓ =>
    if h : ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨ℓ, h⟩ else 0
  let c5 : Fin 11 → ℝ := fun ℓ => if h : ℓ ≠ 7 ∧ ℓ ≠ 10 then f.g5 ⟨ℓ, h⟩ else 0
  -- (S1)
  { Z with
    a1 := θ.a1.dQK fun i => rotDeriv (f.q1 i)
    a8 := θ.a8.dQK fun i => rotDeriv (f.q8 i)
    a3 := θ.a3.dQK fun i => wideBlock (rotDeriv (f.q3 i).1) (f.q3 i).2
    a10 := θ.a10.dQK fun i => wideBlock (rotDeriv (f.q10 i).1) (f.q10 i).2
    a0 := θ.a0.dQK fun i => rotDeriv (f.q0 i.2)
    a2 := θ.a2.dQK fun i => rotDeriv (f.q2 i.2)
    a5 := θ.a5.dQK fun i => rotDeriv (f.q5 i.2) }
  -- (S2)(a)
  + { Z with
      a0 := θ.a0.dVO fun i => f.v0 i.2
      a5 := θ.a5.dVO fun i => f.v5 i.2 }
  -- (S2)(b)
  + { Z with a3 := θ.a3.dVO fun i => (f.v3 i).1 • (1 : Matrix (Wide pl) (Wide pl) ℝ) + (f.v3 i).2 }
  -- (S2)(c), with `Π = blockdiag(0, I)` and `ρ = b_ν[5] / b_ν[3]`
  + { Z with
      a2 := θ.a2.dVO fun i => f.c2 i.2 • wideBlock (0 : Matrix (Rot pl) (Rot pl) ℝ) 1
      Ev2 := fun v ch => if ch.2.1 = 1 then f.c2 ch.1.2 * θ.Ev2 v ch else 0
      Ev1 := fun v ch => if ch.2.1 = 1 then -(f.c2 ch.1.2 * ρ * θ.Ev2 v ch) else 0
      Δ := fun φ k g =>
        if k = 5 ∧ g.2 = 1 then
          f.c2 g.1.2 * (ρ * (θ.Bnu φ 3 + θ.Δ φ 3 g) - (θ.Bnu φ 5 + θ.Δ φ 5 g))
        else 0 }
  -- (S2)(d), for the layers 1, 2, 8 with the sources 3, 5, 7
  + ({ Z with
      Ev1 := f.d 0 • θ.Ev1
      Ev2 := f.d 1 • θ.Ev2
      Ev8 := f.d 2 • θ.Ev8
      Γu := fun r => (-(f.d r)) • θ.Γu r
      a1 := θ.a1.dVO fun _ => f.d 0 • (1 : Matrix (Rot pl) (Rot pl) ℝ)
      a2 := θ.a2.dVO fun _ => f.d 1 • (1 : Matrix (Wide pl) (Wide pl) ℝ)
      a8 := θ.a8.dVO fun _ => f.d 2 • (1 : Matrix (Rot pl) (Rot pl) ℝ) }
    + θ.wtNu fun k => if k = 3 then -(f.d 0) else if k = 5 then -(f.d 1)
        else if k = 7 then -(f.d 2) else 0)
  -- (S2)(e)
  + ({ Z with a10 := θ.a10.dVO fun _ => f.e • (1 : Matrix (Wide pl) (Wide pl) ℝ) }
    + θ.wtMu fun k => if k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)) then f.e else 0)
  -- (S3)
  + { Z with
      Wr := fun j => Matrix.of fun ch i => f.u j i * θ.Wr j ch i
      Ww := fun j => Matrix.of fun i ch => -2 * f.u j i * θ.Ww j i ch }
  -- (S4)(a)
  + { Z with
      Bnu := Matrix.of fun φ k => f.m k φ
      Δ := fun φ k _ => -(f.m k φ) }
  -- (S4)(b), with `ŵ^g = b_ν[7] w_3^g − b_ν[3] w_7^g`
  + { Z with
      Ev1 := fun v ch => if ch.2.1 = 1 then θ.bnu 7 * ∑ a, f.t ch.1 a * T a v ch else 0
      Ev8 := fun v ch => if ch.2.1 = 1 then -(θ.bnu 3 * ∑ a, f.t ch.1 a * T a v ch) else 0
      Δ := fun φ k g =>
        if g.2 = 1 then
          match tableOf k with
          | some a => -(f.t g.1 a * (θ.bnu 7 * (θ.Bnu φ 3 + θ.Δ φ 3 g)
              - θ.bnu 3 * (θ.Bnu φ 7 + θ.Δ φ 7 g)))
          | none => 0
        else 0 }
  -- (S5), line 1
  + { Z with
      a0 := θ.a0.dS0 (f.g1 .l0)
      a1 := θ.a1.dS0 (f.g1 .l1)
      a2 := θ.a2.dS0 (f.g1 .l2)
      a3 := θ.a3.dS0 (f.g1 .l3)
      a5 := θ.a5.dS0 (f.g1 .l5)
      a8 := θ.a8.dS0 (f.g1 .l8)
      a10 := θ.a10.dS0 (f.g1 .l10) }
  -- (S5), line 2
  + { Z with
      a0 := θ.a0.dS1 (f.g2 .l0)
      a1 := θ.a1.dS1 (f.g2 .l1)
      a2 := θ.a2.dS1 (f.g2 .l2)
      a3 := θ.a3.dS1 (f.g2 .l3)
      a5 := θ.a5.dS1 (f.g2 .l5)
      a8 := θ.a8.dS1 (f.g2 .l8)
      a10 := θ.a10.dS1 (f.g2 .l10) }
  -- (S5), line 3
  + { Z with
      pa := fun ℓ => c3 ℓ * θ.pa ℓ
      a0 := θ.a0.dWO fun _ => c3 0
      a1 := θ.a1.dWO fun _ => c3 1
      a2 := θ.a2.dWO fun _ => c3 2
      a3 := θ.a3.dWO fun _ => c3 3
      a5 := θ.a5.dWO fun _ => c3 5
      a8 := θ.a8.dWO fun _ => c3 8 }
  -- (S5), line 4
  + (θ.wtMu (Pi.single 9 f.g4) + { Z with a10 := θ.a10.dWO fun _ => f.g4 })
  -- (S5), line 5
  + { Z with
      pm := fun ℓ => c5 ℓ * θ.pm ℓ
      Ww := fun j => (-(c5 (mlpLayer j))) • θ.Ww j }
  -- (S5), line 6
  + (θ.wtMu (Pi.single 13 f.g6) + { Z with Ww := Pi.single 10 ((-f.g6) • θ.Ww 10) })
  -- (S5), line 7, layer 3
  + (θ.wtPre (Sum.elim (fun p => if p.1 = 2 then f.g7a p.2 else 0) fun _ => 0)
    + { Z with a3 := θ.a3.dWO f.g7a })
  -- (S5), line 7, layer 10
  + (θ.wtPost (Sum.elim f.g7b fun _ => 0) + { Z with a10 := θ.a10.dWO f.g7b })
  -- (S5), line 8
  + { Z with
      γ := f.g8 * θ.γ
      Bpre := (-f.g8) • θ.Bpre
      bpre := (-f.g8) • θ.bpre
      Bpost := (-f.g8) • θ.Bpost
      bpost := (-f.g8) • θ.bpost }
  -- (S5), line 9
  + ({ Z with lamK := f.g9 } + θ.wtPost (Pi.single OutPost.κ (-((1 - sig θ.lamK) * f.g9))))
  -- (S5), line 10
  + ({ Z with
      rm := Pi.single 7 (f.g10 * θ.rm 7)
      ra := Pi.single 7 (-(f.g10 * θ.ra 7)) }
    + θ.wtPost (Pi.single OutPost.ξ7 (-f.g10)))
  -- (S5), line 11
  + (θ.wtMu (fun k => if k = 8 then f.g11 else if k = 3 ∨ k = 4 ∨ k = 5 then -f.g11 else 0)
    + { Z with bmu := Pi.single 5 (-(10 * f.g11)) })
  -- (S5), line 12
  + ({ Z with B := (-f.g12) • θ.B }
    + θ.wtPre (fun o => if o = OutPre.η0 ∨ o = OutPre.η1 then f.g12 else 0)
    + θ.wtPost (fun o => if o = OutPost.η4 ∨ o = OutPost.η5 ∨ o = OutPost.η9 then f.g12 else 0)
    + θ.wtMu (Pi.single 11 f.g12))
  -- (S5), line 13
  + ({ Z with Ev10 := (-f.g13) • θ.Ev10 }
    + θ.wtMu (fun k => if k = 6 ∨ k = 7 then f.g13 else 0) + θ.wtNu (Pi.single 6 f.g13))
  -- (S5), line 14
  + ({ Z with
      rm := Pi.single 3 (f.g14 * θ.rm 3)
      pm := Pi.single 3 (f.g14 * θ.pm 3)
      Apost := (-f.g14) • θ.Apost
      ra := Pi.single 4 (-(f.g14 * θ.ra 4)) }
    + θ.wtPost (Pi.single OutPost.κ (-f.g14)) + θ.wtNu (Pi.single 4 (-f.g14)))
  -- (S5), line 15
  + { Z with
      rm := Pi.single 6 (f.g15 * θ.rm 6)
      pm := Pi.single 6 (f.g15 * θ.pm 6)
      ra := Pi.single 7 (-(f.g15 * θ.ra 7)) }
  -- (S5), line 16
  + { Z with
      rm := Pi.single 8 (f.g16 * θ.rm 8)
      pm := Pi.single 8 (f.g16 * θ.pm 8)
      ra := Pi.single 9 (-(f.g16 * θ.ra 9)) }
  -- (S5), line 17
  + ({ Z with
      rm := Pi.single 9 (f.g17 * θ.rm 9)
      pm := Pi.single 9 (f.g17 * θ.pm 9)
      Amu := (-f.g17) • θ.Amu
      bmu := Pi.single 5 (-(10 * f.g17)) }
    + θ.wtMu (fun k => if k = 2 ∨ k = 5 then -f.g17 else 0) + θ.wtNu (Pi.single 2 (-f.g17)))
  -- (S5), the last map (line 18)
  + { Z with
      bmu := fun k => if k = 3 then 10 * f.g18 else if k = 10 then -(f.g18 * θ.bmu 8) else 0
      Bmu := Matrix.of fun φ k => if k = 10 then -(f.g18 * θ.Bmu φ 8) else 0 }

section Linear

variable {D : Type*} {_ : AddCommMonoid D} {_ : Module ℝ D}

private lemma isLin_zero {M : Type*} {_ : AddCommMonoid M} {_ : Module ℝ M} :
    IsLinearMap ℝ fun _ : D => (0 : M) :=
  ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩

private lemma isLin_add {M : Type*} {_ : AddCommMonoid M} {_ : Module ℝ M} {g h : D → M}
    (hg : IsLinearMap ℝ g) (hh : IsLinearMap ℝ h) : IsLinearMap ℝ fun f => g f + h f :=
  ⟨fun x y => by rw [hg.map_add, hh.map_add, add_add_add_comm],
    fun c x => by rw [hg.map_smul, hh.map_smul, smul_add]⟩

private lemma isLin_neg {M : Type*} {_ : AddCommGroup M} {_ : Module ℝ M} {g : D → M}
    (hg : IsLinearMap ℝ g) : IsLinearMap ℝ fun f => -g f :=
  ⟨fun x y => by rw [hg.map_add, neg_add], fun c x => by rw [hg.map_smul, smul_neg]⟩

private lemma isLin_const_mul {g : D → ℝ} (a : ℝ) (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ fun f => a * g f :=
  ⟨fun x y => by rw [hg.map_add, mul_add], fun c x => by
    rw [hg.map_smul, smul_eq_mul, smul_eq_mul]; ring⟩

private lemma isLin_mul_const {g : D → ℝ} (a : ℝ) (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ fun f => g f * a :=
  ⟨fun x y => by rw [hg.map_add, add_mul], fun c x => by
    rw [hg.map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩

private lemma isLin_smul_const {M : Type*} {_ : AddCommMonoid M} {_ : Module ℝ M}
    {g : D → ℝ} (a : M) (hg : IsLinearMap ℝ g) : IsLinearMap ℝ fun f => g f • a :=
  ⟨fun x y => by rw [hg.map_add, add_smul], fun c x => by
    rw [hg.map_smul, smul_eq_mul, mul_smul]⟩

private lemma isLin_sum {ι : Type*} [Fintype ι] {g : D → ι → ℝ}
    (hg : ∀ i, IsLinearMap ℝ fun f => g f i) : IsLinearMap ℝ fun f => ∑ i, g f i :=
  ⟨fun x y => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hg i).map_add x y,
    fun c x => by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => (hg i).map_smul c x⟩

private lemma isLin_ite {M : Type*} {_ : AddCommMonoid M} {_ : Module ℝ M} {g h : D → M}
    (p : Prop) {_ : Decidable p} (hg : IsLinearMap ℝ g) (hh : IsLinearMap ℝ h) :
    IsLinearMap ℝ fun f => if p then g f else h f := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using hg
  · simpa only [ite_eq_right hp] using hh

private lemma isLin_dite {p : Prop} {_ : Decidable p} {g : D → p → ℝ}
    (hg : ∀ hp, IsLinearMap ℝ fun f => g f hp) :
    IsLinearMap ℝ fun f => if hp : p then g f hp else 0 := by
  by_cases hp : p
  · simpa only [dite_eq_left hp] using hg hp
  · simpa only [dite_eq_right hp] using isLin_zero

private lemma isLin_pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module ℝ (M i)] {g : D → ∀ i, M i} (hg : ∀ i, IsLinearMap ℝ fun f => g f i) :
    IsLinearMap ℝ g :=
  ⟨fun x y => funext fun i => (hg i).map_add x y, fun c x => funext fun i => (hg i).map_smul c x⟩

private lemma isLin_matrix {m n : Type*} {g : D → Matrix m n ℝ}
    (hg : ∀ i j, IsLinearMap ℝ fun f => g f i j) : IsLinearMap ℝ g :=
  ⟨fun x y => Matrix.ext fun i j => (hg i j).map_add x y,
    fun c x => Matrix.ext fun i j => (hg i j).map_smul c x⟩

private lemma isLin_single {ι : Type*} [DecidableEq ι] {M : Type*} {_ : AddCommMonoid M}
    {_ : Module ℝ M} {g : D → M} (i : ι) (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ fun f => (Pi.single i (g f) : ι → M) :=
  ⟨fun x y => by rw [hg.map_add, Pi.single_add], fun c x => by rw [hg.map_smul, Pi.single_smul]⟩

private lemma isLin_single_apply {ι : Type*} [DecidableEq ι] {g : D → ℝ} (i j : ι)
    (hg : IsLinearMap ℝ g) : IsLinearMap ℝ fun f => (Pi.single i (g f) : ι → ℝ) j :=
  ⟨fun x y => congrFun ((isLin_single i hg).map_add x y) j,
    fun c x => congrFun ((isLin_single i hg).map_smul c x) j⟩

private lemma isLin_sumElim {α β : Type*} {g : D → α → ℝ}
    (hg : ∀ i, IsLinearMap ℝ fun f => g f i) (o : α ⊕ β) :
    IsLinearMap ℝ fun f => Sum.elim (g f) (fun _ => 0) o := by
  rcases o with i | i
  · exact hg i
  · exact isLin_zero

private lemma isLin_of {m n : Type*} {g : D → m → n → ℝ}
    (hg : ∀ i j, IsLinearMap ℝ fun f => g f i j) : IsLinearMap ℝ fun f => Matrix.of (g f) :=
  isLin_matrix hg

private lemma isLin_rotDeriv {pl : Type*} [DecidableEq pl] {g : D → pl → ℝ}
    (hg : IsLinearMap ℝ g) : IsLinearMap ℝ fun f => rotDeriv (g f) := by
  have h : ∀ i, IsLinearMap ℝ fun f => g f i := fun i =>
    ⟨fun x y => congrFun (hg.map_add x y) i, fun c x => congrFun (hg.map_smul c x) i⟩
  exact isLin_matrix fun i j => isLin_ite _ (isLin_ite _ isLin_zero
    (isLin_ite _ (h _) (isLin_neg (h _)))) isLin_zero

private lemma isLin_wideBlock {pl : Type*} {g h : D → Matrix (Rot pl) (Rot pl) ℝ}
    (hg : IsLinearMap ℝ g) (hh : IsLinearMap ℝ h) :
    IsLinearMap ℝ fun f => wideBlock (g f) (h f) :=
  isLin_matrix fun _ _ => isLin_ite _ (isLin_ite _
    ⟨fun x y => congrFun (congrFun (hg.map_add x y) _) _,
      fun c x => congrFun (congrFun (hg.map_smul c x) _) _⟩
    ⟨fun x y => congrFun (congrFun (hh.map_add x y) _) _,
      fun c x => congrFun (congrFun (hh.map_smul c x) _) _⟩) isLin_zero

private lemma isLin_matMul {l m n : Type*} [Fintype m] (A : Matrix l m ℝ)
    {g : D → Matrix m n ℝ} (hg : IsLinearMap ℝ g) : IsLinearMap ℝ fun f => A * g f :=
  ⟨fun x y => by rw [hg.map_add, Matrix.mul_add], fun c x => by
    rw [hg.map_smul, Matrix.mul_smul]⟩

private lemma isLin_mulMat {l m n : Type*} [Fintype m] (A : Matrix m n ℝ)
    {g : D → Matrix l m ℝ} (hg : IsLinearMap ℝ g) : IsLinearMap ℝ fun f => g f * A :=
  ⟨fun x y => by rw [hg.map_add, Matrix.add_mul], fun c x => by
    rw [hg.map_smul, Matrix.smul_mul]⟩

section Attn

variable {ch hd q v : Type*}

private lemma attn_ext {a b : AttnParams ch hd q v} (h1 : a.WQ = b.WQ) (h2 : a.WK = b.WK)
    (h3 : a.WV = b.WV) (h4 : a.WO = b.WO) (h5 : a.s0 = b.s0) (h6 : a.s1 = b.s1) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private lemma isLin_attn {g : D → AttnParams ch hd q v}
    (h1 : IsLinearMap ℝ fun f => (g f).WQ) (h2 : IsLinearMap ℝ fun f => (g f).WK)
    (h3 : IsLinearMap ℝ fun f => (g f).WV) (h4 : IsLinearMap ℝ fun f => (g f).WO)
    (h5 : IsLinearMap ℝ fun f => (g f).s0) (h6 : IsLinearMap ℝ fun f => (g f).s1) :
    IsLinearMap ℝ g :=
  ⟨fun x y => attn_ext (h1.map_add x y) (h2.map_add x y) (h3.map_add x y) (h4.map_add x y)
      (h5.map_add x y) (h6.map_add x y),
    fun c x => attn_ext (h1.map_smul c x) (h2.map_smul c x) (h3.map_smul c x) (h4.map_smul c x)
      (h5.map_smul c x) (h6.map_smul c x)⟩

private lemma isLin_dQK [Fintype q] (a : AttnParams ch hd q v) {K : D → hd → Matrix q q ℝ}
    (hK : ∀ i, IsLinearMap ℝ fun f => K f i) : IsLinearMap ℝ fun f => a.dQK (K f) :=
  isLin_attn (isLin_pi fun i => isLin_matMul _ (hK i)) (isLin_pi fun i => isLin_matMul _ (hK i))
    isLin_zero isLin_zero isLin_zero isLin_zero

private lemma isLin_dVO [Fintype v] (a : AttnParams ch hd q v) {K : D → hd → Matrix v v ℝ}
    (hK : ∀ i, IsLinearMap ℝ fun f => K f i) : IsLinearMap ℝ fun f => a.dVO (K f) :=
  isLin_attn isLin_zero isLin_zero (isLin_pi fun i => isLin_matMul _ (hK i))
    (isLin_pi fun i => isLin_neg (isLin_mulMat _ (hK i))) isLin_zero isLin_zero

private lemma isLin_dS0 (a : AttnParams ch hd q v) {c : D → ℝ} (hc : IsLinearMap ℝ c) :
    IsLinearMap ℝ fun f => a.dS0 (c f) :=
  isLin_attn (isLin_smul_const _ (isLin_neg hc)) (isLin_smul_const _ (isLin_neg hc))
    (isLin_smul_const _ (isLin_neg hc)) isLin_zero (isLin_mul_const _ hc) isLin_zero

private lemma isLin_dS1 (a : AttnParams ch hd q v) {c : D → ℝ} (hc : IsLinearMap ℝ c) :
    IsLinearMap ℝ fun f => a.dS1 (c f) :=
  isLin_attn isLin_zero isLin_zero isLin_zero (isLin_smul_const _ (isLin_neg hc)) isLin_zero
    (isLin_mul_const _ hc)

private lemma isLin_dWO (a : AttnParams ch hd q v) {c : D → hd → ℝ}
    (hc : ∀ i, IsLinearMap ℝ fun f => c f i) : IsLinearMap ℝ fun f => a.dWO (c f) :=
  isLin_attn isLin_zero isLin_zero isLin_zero
    (isLin_pi fun i => isLin_smul_const _ (isLin_neg (hc i))) isLin_zero isLin_zero

end Attn

section Params

variable {P pl hid V NB F cs cg : Type*}

private lemma params_ext {θ θ' : Params P pl hid V NB F cs cg}
    (hE : θ.E = θ'.E) (hD : θ.D = θ'.D) (hB : θ.B = θ'.B) (hEv1 : θ.Ev1 = θ'.Ev1)
    (hEv2 : θ.Ev2 = θ'.Ev2) (hEv8 : θ.Ev8 = θ'.Ev8) (hEv10 : θ.Ev10 = θ'.Ev10)
    (ha0 : θ.a0 = θ'.a0) (ha1 : θ.a1 = θ'.a1) (ha2 : θ.a2 = θ'.a2) (ha3 : θ.a3 = θ'.a3)
    (ha5 : θ.a5 = θ'.a5) (ha8 : θ.a8 = θ'.a8) (ha10 : θ.a10 = θ'.a10) (hWr : θ.Wr = θ'.Wr)
    (hWw : θ.Ww = θ'.Ww) (hra : θ.ra = θ'.ra) (hpa : θ.pa = θ'.pa) (hrm : θ.rm = θ'.rm)
    (hpm : θ.pm = θ'.pm) (hlamS : θ.lamS = θ'.lamS) (hlamK : θ.lamK = θ'.lamK)
    (hws : θ.ws = θ'.ws) (hΓs : θ.Γs = θ'.Γs) (hΓu : θ.Γu = θ'.Γu) (hγ : θ.γ = θ'.γ)
    (hApre : θ.Apre = θ'.Apre) (hBpre : θ.Bpre = θ'.Bpre) (hbpre : θ.bpre = θ'.bpre)
    (hApost : θ.Apost = θ'.Apost) (hBpost : θ.Bpost = θ'.Bpost) (hbpost : θ.bpost = θ'.bpost)
    (hAmu : θ.Amu = θ'.Amu) (hBmu : θ.Bmu = θ'.Bmu) (hbmu : θ.bmu = θ'.bmu)
    (hAnu : θ.Anu = θ'.Anu) (hBnu : θ.Bnu = θ'.Bnu) (hbnu : θ.bnu = θ'.bnu) (hΔ : θ.Δ = θ'.Δ) :
    θ = θ' := by
  cases θ; cases θ'
  congr

private lemma isLin_params {g : D → Params P pl hid V NB F cs cg}
    (hE : IsLinearMap ℝ fun d => (g d).E)
    (hD : IsLinearMap ℝ fun d => (g d).D)
    (hB : IsLinearMap ℝ fun d => (g d).B)
    (hEv1 : IsLinearMap ℝ fun d => (g d).Ev1)
    (hEv2 : IsLinearMap ℝ fun d => (g d).Ev2)
    (hEv8 : IsLinearMap ℝ fun d => (g d).Ev8)
    (hEv10 : IsLinearMap ℝ fun d => (g d).Ev10)
    (ha0 : IsLinearMap ℝ fun d => (g d).a0)
    (ha1 : IsLinearMap ℝ fun d => (g d).a1)
    (ha2 : IsLinearMap ℝ fun d => (g d).a2)
    (ha3 : IsLinearMap ℝ fun d => (g d).a3)
    (ha5 : IsLinearMap ℝ fun d => (g d).a5)
    (ha8 : IsLinearMap ℝ fun d => (g d).a8)
    (ha10 : IsLinearMap ℝ fun d => (g d).a10)
    (hWr : IsLinearMap ℝ fun d => (g d).Wr)
    (hWw : IsLinearMap ℝ fun d => (g d).Ww)
    (hra : IsLinearMap ℝ fun d => (g d).ra)
    (hpa : IsLinearMap ℝ fun d => (g d).pa)
    (hrm : IsLinearMap ℝ fun d => (g d).rm)
    (hpm : IsLinearMap ℝ fun d => (g d).pm)
    (hlamS : IsLinearMap ℝ fun d => (g d).lamS)
    (hlamK : IsLinearMap ℝ fun d => (g d).lamK)
    (hws : IsLinearMap ℝ fun d => (g d).ws)
    (hΓs : IsLinearMap ℝ fun d => (g d).Γs)
    (hΓu : IsLinearMap ℝ fun d => (g d).Γu)
    (hγ : IsLinearMap ℝ fun d => (g d).γ)
    (hApre : IsLinearMap ℝ fun d => (g d).Apre)
    (hBpre : IsLinearMap ℝ fun d => (g d).Bpre)
    (hbpre : IsLinearMap ℝ fun d => (g d).bpre)
    (hApost : IsLinearMap ℝ fun d => (g d).Apost)
    (hBpost : IsLinearMap ℝ fun d => (g d).Bpost)
    (hbpost : IsLinearMap ℝ fun d => (g d).bpost)
    (hAmu : IsLinearMap ℝ fun d => (g d).Amu)
    (hBmu : IsLinearMap ℝ fun d => (g d).Bmu)
    (hbmu : IsLinearMap ℝ fun d => (g d).bmu)
    (hAnu : IsLinearMap ℝ fun d => (g d).Anu)
    (hBnu : IsLinearMap ℝ fun d => (g d).Bnu)
    (hbnu : IsLinearMap ℝ fun d => (g d).bnu)
    (hΔ : IsLinearMap ℝ fun d => (g d).Δ) :
    IsLinearMap ℝ g :=
  ⟨fun x y => params_ext
      (hE.map_add x y) (hD.map_add x y) (hB.map_add x y) (hEv1.map_add x y) (hEv2.map_add x y)
      (hEv8.map_add x y) (hEv10.map_add x y) (ha0.map_add x y) (ha1.map_add x y)
      (ha2.map_add x y) (ha3.map_add x y) (ha5.map_add x y) (ha8.map_add x y) (ha10.map_add x y)
      (hWr.map_add x y) (hWw.map_add x y) (hra.map_add x y) (hpa.map_add x y) (hrm.map_add x y)
      (hpm.map_add x y) (hlamS.map_add x y) (hlamK.map_add x y) (hws.map_add x y)
      (hΓs.map_add x y) (hΓu.map_add x y) (hγ.map_add x y) (hApre.map_add x y)
      (hBpre.map_add x y) (hbpre.map_add x y) (hApost.map_add x y) (hBpost.map_add x y)
      (hbpost.map_add x y) (hAmu.map_add x y) (hBmu.map_add x y) (hbmu.map_add x y)
      (hAnu.map_add x y) (hBnu.map_add x y) (hbnu.map_add x y) (hΔ.map_add x y),
    fun c x => params_ext
      (hE.map_smul c x) (hD.map_smul c x) (hB.map_smul c x) (hEv1.map_smul c x)
      (hEv2.map_smul c x) (hEv8.map_smul c x) (hEv10.map_smul c x) (ha0.map_smul c x)
      (ha1.map_smul c x) (ha2.map_smul c x) (ha3.map_smul c x) (ha5.map_smul c x)
      (ha8.map_smul c x) (ha10.map_smul c x) (hWr.map_smul c x) (hWw.map_smul c x)
      (hra.map_smul c x) (hpa.map_smul c x) (hrm.map_smul c x) (hpm.map_smul c x)
      (hlamS.map_smul c x) (hlamK.map_smul c x) (hws.map_smul c x) (hΓs.map_smul c x)
      (hΓu.map_smul c x) (hγ.map_smul c x) (hApre.map_smul c x) (hBpre.map_smul c x)
      (hbpre.map_smul c x) (hApost.map_smul c x) (hBpost.map_smul c x) (hbpost.map_smul c x)
      (hAmu.map_smul c x) (hBmu.map_smul c x) (hbmu.map_smul c x) (hAnu.map_smul c x)
      (hBnu.map_smul c x) (hbnu.map_smul c x) (hΔ.map_smul c x)⟩

/-- The fields of the zero of the parameters. -/
private lemma params_zero :
    (0 : Params P pl hid V NB F cs cg).E = 0 ∧ (0 : Params P pl hid V NB F cs cg).D = 0
    ∧ (0 : Params P pl hid V NB F cs cg).B = 0 ∧ (0 : Params P pl hid V NB F cs cg).Ev1 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Ev2 = 0 ∧ (0 : Params P pl hid V NB F cs cg).Ev8 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Ev10 = 0 ∧ (0 : Params P pl hid V NB F cs cg).a0 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).a1 = 0 ∧ (0 : Params P pl hid V NB F cs cg).a2 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).a3 = 0 ∧ (0 : Params P pl hid V NB F cs cg).a5 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).a8 = 0 ∧ (0 : Params P pl hid V NB F cs cg).a10 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Wr = 0 ∧ (0 : Params P pl hid V NB F cs cg).Ww = 0
    ∧ (0 : Params P pl hid V NB F cs cg).ra = 0 ∧ (0 : Params P pl hid V NB F cs cg).pa = 0
    ∧ (0 : Params P pl hid V NB F cs cg).rm = 0 ∧ (0 : Params P pl hid V NB F cs cg).pm = 0
    ∧ (0 : Params P pl hid V NB F cs cg).lamS = 0 ∧ (0 : Params P pl hid V NB F cs cg).lamK = 0
    ∧ (0 : Params P pl hid V NB F cs cg).ws = 0 ∧ (0 : Params P pl hid V NB F cs cg).Γs = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Γu = 0 ∧ (0 : Params P pl hid V NB F cs cg).γ = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Apre = 0 ∧ (0 : Params P pl hid V NB F cs cg).Bpre = 0
    ∧ (0 : Params P pl hid V NB F cs cg).bpre = 0 ∧ (0 : Params P pl hid V NB F cs cg).Apost = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Bpost = 0 ∧ (0 : Params P pl hid V NB F cs cg).bpost = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Amu = 0 ∧ (0 : Params P pl hid V NB F cs cg).Bmu = 0
    ∧ (0 : Params P pl hid V NB F cs cg).bmu = 0 ∧ (0 : Params P pl hid V NB F cs cg).Anu = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Bnu = 0 ∧ (0 : Params P pl hid V NB F cs cg).bnu = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Δ = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

end Params

end Linear

/-- One step of the proof that a function of the parameters of the families is linear. -/
local macro "lin_step" : tactic => `(tactic| first
  | with_reducible exact isLin_zero
  | with_reducible refine isLin_dQK _ fun _ => ?_
  | with_reducible refine isLin_dVO _ fun _ => ?_
  | with_reducible refine isLin_dS0 _ ?_
  | with_reducible refine isLin_dS1 _ ?_
  | with_reducible refine isLin_dWO _ fun _ => ?_
  | with_reducible refine isLin_wideBlock ?_ ?_
  | with_reducible refine isLin_rotDeriv ?_
  | with_reducible refine isLin_ite _ ?_ ?_
  | with_reducible refine isLin_dite fun _ => ?_
  | with_reducible refine isLin_add ?_ ?_
  | with_reducible refine isLin_neg ?_
  | with_reducible refine isLin_const_mul _ ?_
  | with_reducible refine isLin_mul_const _ ?_
  | with_reducible refine isLin_smul_const _ ?_
  | with_reducible refine isLin_sum fun _ => ?_
  | with_reducible refine isLin_single _ ?_
  | with_reducible refine isLin_sumElim (fun _ => ?_) _
  | with_reducible refine isLin_single_apply _ _ ?_
  | with_reducible refine isLin_of fun _ _ => ?_
  | with_reducible refine isLin_matrix fun _ _ => ?_
  | with_reducible refine isLin_pi fun _ => ?_
  | exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | (generalize tableOf _ = o; cases o <;> dsimp only))

section Params

variable {D : Type*} {_ : AddCommMonoid D} {_ : Module ℝ D} {P pl hid V NB F cs cg : Type*}

private lemma isLin_wtPre (θ : Params P pl hid V NB F cs cg) {s : D → OutPre P → ℝ}
    (hs : ∀ o, IsLinearMap ℝ fun f => s f o) : IsLinearMap ℝ fun f => θ.wtPre (s f) := by
  simp only [Params.wtPre, params_zero]
  apply isLin_params <;> first
    | with_reducible exact isLin_zero
    | exact isLin_matrix fun _ o => isLin_mul_const _ (hs o)
    | exact isLin_pi fun o => isLin_mul_const _ (hs o)

private lemma isLin_wtPost (θ : Params P pl hid V NB F cs cg) {s : D → OutPost P → ℝ}
    (hs : ∀ o, IsLinearMap ℝ fun f => s f o) : IsLinearMap ℝ fun f => θ.wtPost (s f) := by
  simp only [Params.wtPost, params_zero]
  apply isLin_params <;> first
    | with_reducible exact isLin_zero
    | exact isLin_matrix fun _ o => isLin_mul_const _ (hs o)
    | exact isLin_pi fun o => isLin_mul_const _ (hs o)

private lemma isLin_wtMu (θ : Params P pl hid V NB F cs cg) {s : D → Fin 14 → ℝ}
    (hs : ∀ o, IsLinearMap ℝ fun f => s f o) : IsLinearMap ℝ fun f => θ.wtMu (s f) := by
  simp only [Params.wtMu, params_zero]
  apply isLin_params <;> first
    | with_reducible exact isLin_zero
    | exact isLin_matrix fun _ o => isLin_mul_const _ (hs o)
    | exact isLin_pi fun o => isLin_mul_const _ (hs o)

private lemma isLin_wtNu (θ : Params P pl hid V NB F cs cg) {s : D → Fin 10 → ℝ}
    (hs : ∀ o, IsLinearMap ℝ fun f => s f o) : IsLinearMap ℝ fun f => θ.wtNu (s f) := by
  simp only [Params.wtNu, params_zero]
  apply isLin_params <;> first
    | with_reducible exact isLin_zero
    | exact isLin_matrix fun _ o => isLin_mul_const _ (hs o)
    | exact isLin_pi fun o => isLin_mul_const _ (hs o)
    | exact isLin_pi fun _ => isLin_pi fun o => isLin_pi fun _ => isLin_mul_const _ (hs o)

end Params

set_option maxHeartbeats 400000 in
/-- `Λ_θ` is linear in the parameters of the families. -/
theorem isLinearMap_tangentFun (θ : Params P pl hid V NB F cs cg) :
    IsLinearMap ℝ (tangentFun (F := F) (hid := hid) θ) := by
  unfold tangentFun
  simp only [params_zero]
  repeat' with_reducible refine isLin_add ?_ ?_
  all_goals first
    | with_reducible refine isLin_wtPre _ fun _ => ?_
    | with_reducible refine isLin_wtPost _ fun _ => ?_
    | with_reducible refine isLin_wtMu _ fun _ => ?_
    | with_reducible refine isLin_wtNu _ fun _ => ?_
    | apply isLin_params
  all_goals try with_reducible exact isLin_zero
  all_goals repeat' lin_step

/-- **The map `Λ_θ`** of Step 8: it sends the parameters of all families to the sum of their
tangent directions at `θ`. -/
noncomputable def tangent (θ : Params P pl hid V NB F cs cg) :
    Dirs P pl hid F →ₗ[ℝ] Params P pl hid V NB F cs cg :=
  (isLinearMap_tangentFun θ).mk' _

end Tangent

end NanoRecord
