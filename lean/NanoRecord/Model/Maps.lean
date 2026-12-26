import NanoRecord.Model.Defs

/-!
# The maps (S1) to (S5) on the parameters

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B, "The
symmetries of the record model": the list of the maps of Proposition 1. This file only defines the
maps; that they keep the function `forward` is stated in `NanoRecord/Model/Symmetries*.lean`.

"To multiply an output of a net by `c` means to multiply its column of `B_κ`, `B_μ` or `B_ν` and
its entry of `b_κ`, `b_μ` or `b_ν` by `c` and, for an output `ν_k`, also `Δ_{·,k,g}` for all `g`.
For the output `1 + μ_5` it means `B_μ[·, 5] ↦ c B_μ[·, 5]` and
`b_μ[5] ↦ c b_μ[5] + 10 (c − 1)`."

* `AttnParams.mulQK`, `mulVO`, `scaleVO`, `scaleS0`, `scaleS1`, `scaleWO`: changes of one
  attention layer.
* `wideBlock A B`: the matrix `blockdiag(A, B)` on the `d_h` entries of a wide row.
* `AttLayer`, `Params.mapAttn`: one change applied to the attention parameters of one of the
  seven attention layers.
* `Params.scalePre`, `scalePost`, `scaleMu`, `scaleNu`: the outputs of the four nets multiplied
  by factors, one factor for each output; `Params.scaleMu5` for the output `1 + μ_5`.
* `OutPre.*`, `OutPost.*`: the names of the outputs of the two gate nets.
* `ValuesAbove1`, `ValuesAbove3`: the condition `‖v‖² > 10⁻⁸` on the values of the layers 1
  and 3.
* `Params.S2c`, `Params.S4b`: the maps (S2)(c) and (S4)(b).
-/

namespace NanoRecord

open Matrix Skips

namespace AttnParams

variable {ch hd q v : Type*} [Fintype q] [Fintype v]

/-- `W_{Q,i} ↦ W_{Q,i} K_i`, `W_{K,i} ↦ W_{K,i} K_i`. -/
def mulQK (θ : AttnParams ch hd q v) (K : hd → Matrix q q ℝ) : AttnParams ch hd q v :=
  { θ with WQ := fun i => θ.WQ i * K i, WK := fun i => θ.WK i * K i }

/-- `W_{V,i} ↦ W_{V,i} K_i`, `W_{O,i} ↦ K'_i W_{O,i}`; the maps of the paper have
`K'_i = K_i⁻¹`. -/
def mulVO (θ : AttnParams ch hd q v) (K K' : hd → Matrix v v ℝ) : AttnParams ch hd q v :=
  { θ with WV := fun i => θ.WV i * K i, WO := fun i => K' i * θ.WO i }

omit [Fintype q] [Fintype v] in
/-- `W_{V,i} ↦ c W_{V,i}`, `W_{O,i} ↦ W_{O,i} / c` for all heads. -/
noncomputable def scaleVO (θ : AttnParams ch hd q v) (c : ℝ) : AttnParams ch hd q v :=
  { θ with WV := fun i => c • θ.WV i, WO := fun i => c⁻¹ • θ.WO i }

omit [Fintype q] [Fintype v] in
/-- Line 1 of (S5): `s₀ ↦ c s₀`, and `W_Q`, `W_K`, `W_V` divided by `c` for all heads. -/
noncomputable def scaleS0 (c : ℝ) (θ : AttnParams ch hd q v) : AttnParams ch hd q v :=
  { θ with s0 := c * θ.s0, WQ := fun i => c⁻¹ • θ.WQ i, WK := fun i => c⁻¹ • θ.WK i,
           WV := fun i => c⁻¹ • θ.WV i }

omit [Fintype q] [Fintype v] in
/-- Line 2 of (S5): `s₁ ↦ c s₁`, and `W_O` divided by `c` for all heads. -/
noncomputable def scaleS1 (c : ℝ) (θ : AttnParams ch hd q v) : AttnParams ch hd q v :=
  { θ with s1 := c * θ.s1, WO := fun i => c⁻¹ • θ.WO i }

omit [Fintype q] [Fintype v] in
/-- `W_{O,i}` divided by `c i`, for every head `i`. -/
noncomputable def scaleWO (c : hd → ℝ) (θ : AttnParams ch hd q v) : AttnParams ch hd q v :=
  { θ with WO := fun i => (c i)⁻¹ • θ.WO i }

end AttnParams

/-- `blockdiag(A, B)` on the entries of a wide row: `A` on the first `d_R` entries and `B` on the
last `d_R`. -/
def wideBlock {pl : Type*} (A B : Matrix (Rot pl) (Rot pl) ℝ) : Matrix (Wide pl) (Wide pl) ℝ :=
  fun x y => if x.1 = y.1 then (if x.1 = 0 then A x.2 y.2 else B x.2 y.2) else 0

/-- The seven attention layers. -/
inductive AttLayer
  | l0 | l1 | l2 | l3 | l5 | l8 | l10
  deriving DecidableEq

namespace OutPre

variable {P : Type*}

/-- the output `α¹_i` of `g_pre` -/
def α1 (i : Head P) : OutPre P := Sum.inl (0, i)
/-- the output `α³_i` of `g_pre` -/
def α3 (i : Head P) : OutPre P := Sum.inl (1, i)
/-- the output `a³_i` of `g_pre` -/
def a3 (i : Head P) : OutPre P := Sum.inl (2, i)
/-- the output `ξ⁰` of `g_pre` -/
def ξ0 : OutPre P := Sum.inr 0
/-- the output `ξ¹` of `g_pre` -/
def ξ1 : OutPre P := Sum.inr 1
/-- the output `ξ²` of `g_pre` -/
def ξ2 : OutPre P := Sum.inr 2
/-- the output `η⁰` of `g_pre` -/
def η0 : OutPre P := Sum.inr 3
/-- the output `η¹` of `g_pre` -/
def η1 : OutPre P := Sum.inr 4

end OutPre

namespace OutPost

variable {P : Type*}

/-- the output `a¹⁰_i` of `g_post` -/
def a10 (i : Head P) : OutPost P := Sum.inl i
/-- the output `ξ⁴` of `g_post` -/
def ξ4 : OutPost P := Sum.inr 0
/-- the output `ξ⁵` of `g_post` -/
def ξ5 : OutPost P := Sum.inr 1
/-- the output `ξ⁷` of `g_post` -/
def ξ7 : OutPost P := Sum.inr 2
/-- the output `η⁴` of `g_post` -/
def η4 : OutPost P := Sum.inr 3
/-- the output `η⁵` of `g_post` -/
def η5 : OutPost P := Sum.inr 4
/-- the output `η⁹` of `g_post` -/
def η9 : OutPost P := Sum.inr 5
/-- the output `κ` of `g_post` -/
def κ : OutPost P := Sum.inr 6

end OutPost

namespace Params

variable {P pl hid V NB F cs cg : Type*}

/-- One change, of any attention layer, applied to the attention parameters of the layer `ℓ`. -/
def mapAttn (θ : Params P pl hid V NB F cs cg) (ℓ : AttLayer)
    (f : ∀ {q v : Type _},
      AttnParams (Chan P pl) (Head P) q v → AttnParams (Chan P pl) (Head P) q v) :
    Params P pl hid V NB F cs cg :=
  match ℓ with
  | .l0 => { θ with a0 := f θ.a0 }
  | .l1 => { θ with a1 := f θ.a1 }
  | .l2 => { θ with a2 := f θ.a2 }
  | .l3 => { θ with a3 := f θ.a3 }
  | .l5 => { θ with a5 := f θ.a5 }
  | .l8 => { θ with a8 := f θ.a8 }
  | .l10 => { θ with a10 := f θ.a10 }

/-- The outputs of `g_pre` multiplied by the factors `s`. -/
def scalePre (θ : Params P pl hid V NB F cs cg) (s : OutPre P → ℝ) : Params P pl hid V NB F cs cg :=
  { θ with Bpre := fun f o => θ.Bpre f o * s o, bpre := fun o => θ.bpre o * s o }

/-- The outputs of `g_post` multiplied by the factors `s`. -/
def scalePost (θ : Params P pl hid V NB F cs cg) (s : OutPost P → ℝ) :
    Params P pl hid V NB F cs cg :=
  { θ with Bpost := fun f o => θ.Bpost f o * s o, bpost := fun o => θ.bpost o * s o }

/-- The outputs `μ_k` multiplied by the factors `s`. -/
def scaleMu (θ : Params P pl hid V NB F cs cg) (s : Fin 14 → ℝ) : Params P pl hid V NB F cs cg :=
  { θ with Bmu := fun f k => θ.Bmu f k * s k, bmu := fun k => θ.bmu k * s k }

/-- The output `1 + μ_5` multiplied by `c`: `B_μ[·, 5] ↦ c B_μ[·, 5]` and
`b_μ[5] ↦ c b_μ[5] + 10 (c − 1)`. -/
def scaleMu5 (θ : Params P pl hid V NB F cs cg) (c : ℝ) : Params P pl hid V NB F cs cg :=
  { θ with Bmu := fun f k => if k = 5 then c * θ.Bmu f k else θ.Bmu f k,
           bmu := fun k => if k = 5 then c * θ.bmu k + 10 * (c - 1) else θ.bmu k }

/-- The outputs `ν_k` multiplied by the factors `s`: the columns of `B_ν`, the entries of `b_ν`
and the columns `Δ_{·,k,g}` for all groups `g`. -/
def scaleNu (θ : Params P pl hid V NB F cs cg) (s : Fin 10 → ℝ) : Params P pl hid V NB F cs cg :=
  { θ with Bnu := fun f k => θ.Bnu f k * s k, bnu := fun k => θ.bnu k * s k,
           Δ := fun f k g => θ.Δ f k g * s k }

end Params

/-- The number of an attention layer among the eleven layers. -/
def AttLayer.idx : AttLayer → Fin 11
  | .l0 => 0 | .l1 => 1 | .l2 => 2 | .l3 => 3 | .l5 => 5 | .l8 => 8 | .l10 => 10

section Conditions

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]

/-- Every value `v_{t,i}` of layer 1 has `‖v_{t,i}‖² > 10⁻⁸`: the condition after (S2) of the
paper, for the layer 1. -/
def ValuesAbove1 (c : Consts n P pl V NB cs cg) (θ : Params P pl hid V NB F cs cg)
    (z : Fin n → V) : Prop :=
  ∀ t i, (1e-8 : ℝ) <
    θ.a1.val (normS c (h0 c θ z))
        (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1))) t i ⬝ᵥ
      θ.a1.val (normS c (h0 c θ z))
        (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1))) t i

/-- Every value `v_{t,i}` of layer 3 has `‖v_{t,i}‖² > 10⁻⁸`: the condition after (S2) of the
paper, for the layer 3. -/
def ValuesAbove3 (c : Consts n P pl V NB cs cg) (θ : Params P pl hid V NB F cs cg)
    (z : Fin n → V) : Prop :=
  ∀ t i, (1e-8 : ℝ) <
    θ.a3.val (normS c (h2 c θ z)) 0 t i ⬝ᵥ θ.a3.val (normS c (h2 c θ z)) 0 t i

end Conditions

/-- The four value embeddings `E^(1), E^(2), E^(8), E^(10)`, in the order of (S4)(b), are the
sources `3, 5, 7, 6` of the final mix. -/
def sourceOf : Fin 4 → Fin 10 := ![3, 5, 7, 6]

/-- The number of a source among the four value embeddings of (S4)(b), if it is one. -/
def tableOf (k : Fin 10) : Option (Fin 4) :=
  if k = 3 then some 0 else if k = 5 then some 1 else if k = 7 then some 2
  else if k = 6 then some 3 else none

namespace Params

variable {P pl hid V NB F cs cg : Type*} [DecidableEq P]

/-- **The map (S2)(c)** for the pair `j` and the number `λ`. For both heads `i` of the pair and
the second group `g` of their slices: the last `d_R` columns of `W_{V,i}` of layer 2 and the
channels `g` of `E^(2)` are multiplied by `λ`, the last `d_R` rows of `W_{O,i}` by `1/λ`, and with
`τ = (1 − λ) b_ν[5] / b_ν[3]`, `E^(1)⟨g⟩ ↦ E^(1)⟨g⟩ + τ E^(2)⟨g⟩` and
`w_5^g ↦ (w_5^g − τ w_3^g) / λ`, the last change made in `Δ_{·,5,g}`. -/
noncomputable def S2c (θ : Params P pl hid V NB F cs cg) (j : P) (lam : ℝ) :
    Params P pl hid V NB F cs cg :=
  let τ := (1 - lam) * θ.bnu 5 / θ.bnu 3
  { θ with
    a2 := { θ.a2 with
      WV := fun i => Matrix.of fun ch e =>
        if i.2 = j ∧ e.1 = 1 then lam * θ.a2.WV i ch e else θ.a2.WV i ch e
      WO := fun i => Matrix.of fun e ch =>
        if i.2 = j ∧ e.1 = 1 then lam⁻¹ * θ.a2.WO i e ch else θ.a2.WO i e ch }
    Ev2 := fun v ch => if ch.1.2 = j ∧ ch.2.1 = 1 then lam * θ.Ev2 v ch else θ.Ev2 v ch
    Ev1 := fun v ch =>
      if ch.1.2 = j ∧ ch.2.1 = 1 then θ.Ev1 v ch + τ * θ.Ev2 v ch else θ.Ev1 v ch
    Δ := fun f k g =>
      if k = 5 ∧ g.1.2 = j ∧ g.2 = 1 then
        (θ.Bnu f 5 + θ.Δ f 5 g - τ * (θ.Bnu f 3 + θ.Δ f 3 g)) / lam - θ.Bnu f 5
      else θ.Δ f k g }

/-- **The map (S4)(b)** for the second group `g` of the slice of the head `i` and a `4 × 4`
matrix `M`: `𝒯 ↦ M 𝒯` for the stack `𝒯` of the four tables
`E^(1)⟨g⟩, E^(2)⟨g⟩, E^(8)⟨g⟩, E^(10)⟨g⟩`, of which only the first and the third are changed,
and `𝒲 ↦ M^{−⊤} 𝒲` for their weights `w_3^g, w_5^g, w_7^g, w_6^g`, made in `Δ_{·,k,g}`. -/
noncomputable def S4b (θ : Params P pl hid V NB F cs cg) (i : Head P)
    (M : Matrix (Fin 4) (Fin 4) ℝ) : Params P pl hid V NB F cs cg :=
  let T : Fin 4 → V → Chan P pl → ℝ := ![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10]
  { θ with
    Ev1 := fun v ch => if ch.1 = i ∧ ch.2.1 = 1 then ∑ b, M 0 b * T b v ch else θ.Ev1 v ch
    Ev8 := fun v ch => if ch.1 = i ∧ ch.2.1 = 1 then ∑ b, M 2 b * T b v ch else θ.Ev8 v ch
    Δ := fun f k g =>
      if g = (i, 1) then
        match tableOf k with
        | some a =>
          (∑ b, M⁻¹ b a * (θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) g)) - θ.Bnu f k
        | none => θ.Δ f k g
      else θ.Δ f k g }

end Params

end NanoRecord
