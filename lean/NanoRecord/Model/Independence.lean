import NanoRecord.Model.Tangent

/-!
# The tangent directions are independent on the set `𝒢`

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1,
Steps 6 to 8.

* `Generic`: the set `𝒢` of Step 7, the parameters `θ` with `b_ν[3] ≠ 0` that satisfy the
  conditions of the two tables of pivots, with one condition weaker than in the paper (row 18,
  below), so `Generic` holds on a set that contains `𝒢`.
* `tangent_injective`: Step 8, with Steps 6 and 7. For `θ` in `𝒢` the map `Λ_θ` (`tangent θ`) is
  injective.

In the conditions, "the rank of `P` is the number of its columns" is written as the injectivity
of `x ↦ P x`. The block `E^(ℓ)⟨0⟩` of the row 18 of the tables, the group `0`, is replaced by the
channels of the first groups of all slices, and the condition asks for a nonzero entry among
them; the families (S2)(c) and (S4)(b) move no such channel.
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {P pl hid V NB F cs cg : Type*} [DecidableEq P] [Fintype pl] [DecidableEq pl]

/-- The set `𝒢` of Step 7: `b_ν[3] ≠ 0` and the conditions of the two tables of pivots. The
number in a docstring is the row of the tables. -/
structure Generic (θ : Params P pl hid V NB F cs cg) : Prop where
  /-- `b_ν[3] ≠ 0` -/
  bnu3 : θ.bnu 3 ≠ 0
  /-- 1: the gains `s₀` -/
  s0 : θ.a0.s0 ≠ 0 ∧ θ.a1.s0 ≠ 0 ∧ θ.a2.s0 ≠ 0 ∧ θ.a3.s0 ≠ 0 ∧ θ.a5.s0 ≠ 0 ∧ θ.a8.s0 ≠ 0
    ∧ θ.a10.s0 ≠ 0
  /-- 2: the gains `s₁` -/
  s1 : θ.a0.s1 ≠ 0 ∧ θ.a1.s1 ≠ 0 ∧ θ.a2.s1 ≠ 0 ∧ θ.a3.s1 ≠ 0 ∧ θ.a5.s1 ≠ 0 ∧ θ.a8.s1 ≠ 0
    ∧ θ.a10.s1 ≠ 0
  /-- 3: the gains `p_a` -/
  pa : ∀ ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)), θ.pa ℓ ≠ 0
  /-- 4: `γ` -/
  γ : θ.γ ≠ 0
  /-- 6 to 10: the gains `r_m` of the layers 7, 3, 6, 8, 9 -/
  rm : ∀ ℓ ∈ ({3, 6, 7, 8, 9} : Finset (Fin 11)), θ.rm ℓ ≠ 0
  /-- 11 to 16: the weights of the outputs `μ_9, μ_13, μ_8, μ_11, μ_0` -/
  mu : ∀ k ∈ ({0, 8, 9, 11, 13} : Finset (Fin 14)), ((fun f => θ.Bmu f k), θ.bmu k) ≠ 0
  /-- 17: `E^(10)` -/
  Ev10 : θ.Ev10 ≠ 0
  /-- 18: the first groups of `E^(1)`, `E^(2)`, `E^(8)` -/
  Ev : (∃ v ch, ch.2.1 = 0 ∧ θ.Ev1 v ch ≠ 0) ∧ (∃ v ch, ch.2.1 = 0 ∧ θ.Ev2 v ch ≠ 0)
    ∧ (∃ v ch, ch.2.1 = 0 ∧ θ.Ev8 v ch ≠ 0)
  /-- 19: the columns of `W_read` -/
  Wr : ∀ j i, (fun ch => θ.Wr j ch i) ≠ 0
  /-- 20: the gains `p_m` -/
  pm : ∀ ℓ : Fin 11, ℓ ≠ 7 ∧ ℓ ≠ 10 → θ.pm ℓ ≠ 0
  /-- 21: the weights of the outputs `a³_i` -/
  a3w : ∀ i, ((fun f => θ.Bpre f (OutPre.a3 i)), θ.bpre (OutPre.a3 i)) ≠ 0
  /-- 22: the weights of the outputs `a¹⁰_i` -/
  a10w : ∀ i, ((fun f => θ.Bpost f (OutPost.a10 i)), θ.bpost (OutPost.a10 i)) ≠ 0
  /-- 23: `W_Q` of the layers 1, 8, 3, 10 has full column rank, for every head -/
  WQ : ∀ i, Function.Injective (θ.a1.WQ i).mulVec ∧ Function.Injective (θ.a8.WQ i).mulVec
    ∧ Function.Injective (θ.a3.WQ i).mulVec ∧ Function.Injective (θ.a10.WQ i).mulVec
  /-- 24: `W_Q` of the first head of every pair, in the layers 0, 2, 5 -/
  WQp : ∀ j : P, Function.Injective (θ.a0.WQ (0, j)).mulVec
    ∧ Function.Injective (θ.a2.WQ (0, j)).mulVec ∧ Function.Injective (θ.a5.WQ (0, j)).mulVec
  /-- 25: `W_V` of the first head of every pair, in the layers 0 and 5 -/
  WVp : ∀ j : P, Function.Injective (θ.a0.WV (0, j)).mulVec
    ∧ Function.Injective (θ.a5.WV (0, j)).mulVec
  /-- 26: `W_V` of every head of layer 3 -/
  WV3 : ∀ i, Function.Injective (θ.a3.WV i).mulVec
  /-- 27: the last `d_R` columns of `W_V` of the first head of every pair, in layer 2 -/
  WV2 : ∀ j : P, ∃ ch r, θ.a2.WV (0, j) ch (1, r) ≠ 0
  /-- 29: `ŵ^g = b_ν[7] w_3^g − b_ν[3] w_7^g ≠ 0` for the second group `g` of every slice -/
  what : ∀ i : Head P, ∃ f, θ.bnu 7 * (θ.Bnu f 3 + θ.Δ f 3 (i, 1))
    - θ.bnu 3 * (θ.Bnu f 7 + θ.Δ f 7 (i, 1)) ≠ 0

omit [DecidableEq P] [Fintype pl] [DecidableEq pl] in
private theorem params_add (x y : Params P pl hid V NB F cs cg) :
    (x + y).Ev1 = x.Ev1 + y.Ev1 ∧ (x + y).Ev2 = x.Ev2 + y.Ev2 ∧ (x + y).Ev8 = x.Ev8 + y.Ev8
    ∧ (x + y).Ev10 = x.Ev10 + y.Ev10 ∧ (x + y).a0 = x.a0 + y.a0 ∧ (x + y).a1 = x.a1 + y.a1
    ∧ (x + y).a2 = x.a2 + y.a2 ∧ (x + y).a3 = x.a3 + y.a3 ∧ (x + y).a5 = x.a5 + y.a5
    ∧ (x + y).a8 = x.a8 + y.a8 ∧ (x + y).a10 = x.a10 + y.a10 ∧ (x + y).Wr = x.Wr + y.Wr
    ∧ (x + y).pa = x.pa + y.pa ∧ (x + y).rm = x.rm + y.rm ∧ (x + y).pm = x.pm + y.pm
    ∧ (x + y).lamK = x.lamK + y.lamK ∧ (x + y).γ = x.γ + y.γ ∧ (x + y).Bpre = x.Bpre + y.Bpre
    ∧ (x + y).bpre = x.bpre + y.bpre ∧ (x + y).Bpost = x.Bpost + y.Bpost
    ∧ (x + y).bpost = x.bpost + y.bpost ∧ (x + y).Bmu = x.Bmu + y.Bmu
    ∧ (x + y).bmu = x.bmu + y.bmu ∧ (x + y).Bnu = x.Bnu + y.Bnu ∧ (x + y).Δ = x.Δ + y.Δ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq P] [Fintype pl] [DecidableEq pl] in
private theorem params_zero :
    (0 : Params P pl hid V NB F cs cg).Ev1 = 0 ∧ (0 : Params P pl hid V NB F cs cg).Ev2 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Ev8 = 0 ∧ (0 : Params P pl hid V NB F cs cg).Ev10 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).a0 = 0 ∧ (0 : Params P pl hid V NB F cs cg).a1 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).a2 = 0 ∧ (0 : Params P pl hid V NB F cs cg).a3 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).a5 = 0 ∧ (0 : Params P pl hid V NB F cs cg).a8 = 0
    ∧ (0 : Params P pl hid V NB F cs cg).a10 = 0 ∧ (0 : Params P pl hid V NB F cs cg).Wr = 0
    ∧ (0 : Params P pl hid V NB F cs cg).pa = 0 ∧ (0 : Params P pl hid V NB F cs cg).rm = 0
    ∧ (0 : Params P pl hid V NB F cs cg).pm = 0 ∧ (0 : Params P pl hid V NB F cs cg).lamK = 0
    ∧ (0 : Params P pl hid V NB F cs cg).γ = 0 ∧ (0 : Params P pl hid V NB F cs cg).Bpre = 0
    ∧ (0 : Params P pl hid V NB F cs cg).bpre = 0 ∧ (0 : Params P pl hid V NB F cs cg).Bpost = 0
    ∧ (0 : Params P pl hid V NB F cs cg).bpost = 0 ∧ (0 : Params P pl hid V NB F cs cg).Bmu = 0
    ∧ (0 : Params P pl hid V NB F cs cg).bmu = 0 ∧ (0 : Params P pl hid V NB F cs cg).Bnu = 0
    ∧ (0 : Params P pl hid V NB F cs cg).Δ = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem attn_add {ch hd q v : Type*} (x y : AttnParams ch hd q v) :
    (x + y).WQ = x.WQ + y.WQ ∧ (x + y).WV = x.WV + y.WV ∧ (x + y).s0 = x.s0 + y.s0
    ∧ (x + y).s1 = x.s1 + y.s1 := ⟨rfl, rfl, rfl, rfl⟩

private theorem attn_zero {ch hd q v : Type*} :
    (0 : AttnParams ch hd q v).WQ = 0 ∧ (0 : AttnParams ch hd q v).WV = 0
    ∧ (0 : AttnParams ch hd q v).s0 = 0 ∧ (0 : AttnParams ch hd q v).s1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Reduces a field of `tangentFun θ f` to the sum of the summands that move it. -/
local macro "tangent_field" : tactic =>
  `(tactic| (unfold tangentFun; simp only [params_add, params_zero, Params.wtPre, Params.wtPost,
    Params.wtMu, Params.wtNu, add_zero, zero_add]))

section Fields

variable (θ : Params P pl hid V NB F cs cg) (f : Dirs P pl hid F)

private theorem tf_a0 : (tangentFun θ f).a0 =
    θ.a0.dQK (fun i => rotDeriv (f.q0 i.2)) + θ.a0.dVO (fun i => f.v0 i.2)
      + θ.a0.dS0 (f.g1 .l0) + θ.a0.dS1 (f.g2 .l0) + θ.a0.dWO (fun _ =>
        if h : (0 : Fin 11) ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨0, h⟩ else 0) := by
  tangent_field

private theorem tf_a1 : (tangentFun θ f).a1 =
    θ.a1.dQK (fun i => rotDeriv (f.q1 i)) + θ.a1.dVO (fun _ => f.d 0 • 1)
      + θ.a1.dS0 (f.g1 .l1) + θ.a1.dS1 (f.g2 .l1) + θ.a1.dWO (fun _ =>
        if h : (1 : Fin 11) ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨1, h⟩ else 0) := by
  tangent_field

private theorem tf_a2 : (tangentFun θ f).a2 =
    θ.a2.dQK (fun i => rotDeriv (f.q2 i.2)) + θ.a2.dVO (fun i => f.c2 i.2 • wideBlock 0 1)
      + θ.a2.dVO (fun _ => f.d 1 • 1)
      + θ.a2.dS0 (f.g1 .l2) + θ.a2.dS1 (f.g2 .l2) + θ.a2.dWO (fun _ =>
        if h : (2 : Fin 11) ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨2, h⟩ else 0) := by
  tangent_field

private theorem tf_a3 : (tangentFun θ f).a3 =
    θ.a3.dQK (fun i => wideBlock (rotDeriv (f.q3 i).1) (f.q3 i).2)
      + θ.a3.dVO (fun i => (f.v3 i).1 • 1 + (f.v3 i).2)
      + θ.a3.dS0 (f.g1 .l3) + θ.a3.dS1 (f.g2 .l3) + θ.a3.dWO (fun _ =>
        if h : (3 : Fin 11) ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨3, h⟩ else 0)
      + θ.a3.dWO f.g7a := by
  tangent_field

private theorem tf_a5 : (tangentFun θ f).a5 =
    θ.a5.dQK (fun i => rotDeriv (f.q5 i.2)) + θ.a5.dVO (fun i => f.v5 i.2)
      + θ.a5.dS0 (f.g1 .l5) + θ.a5.dS1 (f.g2 .l5) + θ.a5.dWO (fun _ =>
        if h : (5 : Fin 11) ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨5, h⟩ else 0) := by
  tangent_field

private theorem tf_a8 : (tangentFun θ f).a8 =
    θ.a8.dQK (fun i => rotDeriv (f.q8 i)) + θ.a8.dVO (fun _ => f.d 2 • 1)
      + θ.a8.dS0 (f.g1 .l8) + θ.a8.dS1 (f.g2 .l8) + θ.a8.dWO (fun _ =>
        if h : (8 : Fin 11) ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨8, h⟩ else 0) := by
  tangent_field

private theorem tf_a10 : (tangentFun θ f).a10 =
    θ.a10.dQK (fun i => wideBlock (rotDeriv (f.q10 i).1) (f.q10 i).2)
      + θ.a10.dVO (fun _ => f.e • 1)
      + θ.a10.dS0 (f.g1 .l10) + θ.a10.dS1 (f.g2 .l10) + θ.a10.dWO (fun _ => f.g4)
      + θ.a10.dWO f.g7b := by
  tangent_field

private theorem tf_pa : (tangentFun θ f).pa = fun ℓ =>
    (if h : ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨ℓ, h⟩ else 0) * θ.pa ℓ := by
  tangent_field

private theorem tf_rm : (tangentFun θ f).rm =
    Pi.single 7 (f.g10 * θ.rm 7) + Pi.single 3 (f.g14 * θ.rm 3) + Pi.single 6 (f.g15 * θ.rm 6)
      + Pi.single 8 (f.g16 * θ.rm 8) + Pi.single 9 (f.g17 * θ.rm 9) := by
  tangent_field

private theorem tf_pm : (tangentFun θ f).pm =
    (fun ℓ => (if h : ℓ ≠ 7 ∧ ℓ ≠ 10 then f.g5 ⟨ℓ, h⟩ else 0) * θ.pm ℓ)
      + Pi.single 3 (f.g14 * θ.pm 3) + Pi.single 6 (f.g15 * θ.pm 6)
      + Pi.single 8 (f.g16 * θ.pm 8) + Pi.single 9 (f.g17 * θ.pm 9) := by
  tangent_field

private theorem tf_γ : (tangentFun θ f).γ = f.g8 * θ.γ := by
  tangent_field

private theorem tf_lamK : (tangentFun θ f).lamK = f.g9 := by
  tangent_field

private theorem tf_Wr : (tangentFun θ f).Wr =
    fun j => Matrix.of fun ch i => f.u j i * θ.Wr j ch i := by
  tangent_field

private theorem tf_Ev10 : (tangentFun θ f).Ev10 = (-f.g13) • θ.Ev10 := by
  tangent_field

private theorem tf_Ev1 (v : V) (ch : Chan P pl) (hc : ch.2.1 = 0) :
    (tangentFun θ f).Ev1 v ch = f.d 0 * θ.Ev1 v ch := by
  tangent_field
  simp [hc]

private theorem tf_Ev2 (v : V) (ch : Chan P pl) (hc : ch.2.1 = 0) :
    (tangentFun θ f).Ev2 v ch = f.d 1 * θ.Ev2 v ch := by
  tangent_field
  simp [hc]

private theorem tf_Ev8 (v : V) (ch : Chan P pl) (hc : ch.2.1 = 0) :
    (tangentFun θ f).Ev8 v ch = f.d 2 * θ.Ev8 v ch := by
  tangent_field
  simp [hc]

/-- The factor of `wt(μ_k)` in `tangentFun θ f`, without the terms of `b_μ[5]` and of line 18. -/
private noncomputable def muFac (f : Dirs P pl hid F) (k : Fin 14) : ℝ :=
  (if k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)) then f.e else 0)
    + (Pi.single 9 f.g4 : Fin 14 → ℝ) k + (Pi.single 13 f.g6 : Fin 14 → ℝ) k
    + (if k = 8 then f.g11 else if k = 3 ∨ k = 4 ∨ k = 5 then -f.g11 else 0)
    + (Pi.single 11 f.g12 : Fin 14 → ℝ) k
    + (if k = 6 ∨ k = 7 then f.g13 else 0) + (if k = 2 ∨ k = 5 then -f.g17 else 0)

private theorem tf_Bmu (φ : F) (k : Fin 14) : (tangentFun θ f).Bmu φ k =
    muFac f k * θ.Bmu φ k + (if k = 10 then -(f.g18 * θ.Bmu φ 8) else 0) := by
  tangent_field
  simp only [Matrix.add_apply, Matrix.of_apply, muFac]
  ring

private theorem tf_bmu (k : Fin 14) (hk : k ≠ 5) (hk' : k ≠ 3) : (tangentFun θ f).bmu k =
    muFac f k * θ.bmu k + (if k = 10 then -(f.g18 * θ.bmu 8) else 0) := by
  tangent_field
  simp only [Pi.add_apply, muFac, Pi.single_eq_of_ne hk, hk', ite_false]
  ring

private theorem tf_Bpre (φ : F) (i : Head P) : (tangentFun θ f).Bpre φ (OutPre.a3 i) =
    f.g7a i * θ.Bpre φ (OutPre.a3 i) - f.g8 * θ.Bpre φ (OutPre.a3 i) := by
  tangent_field
  simp [OutPre.a3, OutPre.η0, OutPre.η1]
  ring

private theorem tf_bpre (i : Head P) : (tangentFun θ f).bpre (OutPre.a3 i) =
    f.g7a i * θ.bpre (OutPre.a3 i) - f.g8 * θ.bpre (OutPre.a3 i) := by
  tangent_field
  simp [OutPre.a3, OutPre.η0, OutPre.η1]
  ring

private theorem tf_Bpost (φ : F) (i : Head P) : (tangentFun θ f).Bpost φ (OutPost.a10 i) =
    f.g7b i * θ.Bpost φ (OutPost.a10 i) - f.g8 * θ.Bpost φ (OutPost.a10 i) := by
  tangent_field
  simp [OutPost.a10, OutPost.η4, OutPost.η5, OutPost.η9, OutPost.κ, OutPost.ξ7]
  ring

private theorem tf_bpost (i : Head P) : (tangentFun θ f).bpost (OutPost.a10 i) =
    f.g7b i * θ.bpost (OutPost.a10 i) - f.g8 * θ.bpost (OutPost.a10 i) := by
  tangent_field
  simp [OutPost.a10, OutPost.η4, OutPost.η5, OutPost.η9, OutPost.κ, OutPost.ξ7]
  ring

/-- The factor of `wt(ν_k)` in `tangentFun θ f`. -/
private noncomputable def nuFac (f : Dirs P pl hid F) (k : Fin 10) : ℝ :=
  (if k = 3 then -(f.d 0) else if k = 5 then -(f.d 1) else if k = 7 then -(f.d 2) else 0)
    + (Pi.single 6 f.g13 : Fin 10 → ℝ) k + (Pi.single 4 (-f.g14) : Fin 10 → ℝ) k
    + (Pi.single 2 (-f.g17) : Fin 10 → ℝ) k

private theorem tf_Bnu (φ : F) (k : Fin 10) : (tangentFun θ f).Bnu φ k =
    nuFac f k * θ.Bnu φ k + f.m k φ := by
  tangent_field
  simp only [Matrix.add_apply, Matrix.of_apply, nuFac]
  ring

private theorem tf_Δ (φ : F) (k : Fin 10) (i : Head P) : (tangentFun θ f).Δ φ k (i, 1) =
    nuFac f k * θ.Δ φ k (i, 1) - f.m k φ
      + (if k = 5 then f.c2 i.2 * (θ.bnu 5 / θ.bnu 3 * (θ.Bnu φ 3 + θ.Δ φ 3 (i, 1))
          - (θ.Bnu φ 5 + θ.Δ φ 5 (i, 1))) else 0)
      + (match tableOf k with
          | some a => -(f.t i a * (θ.bnu 7 * (θ.Bnu φ 3 + θ.Δ φ 3 (i, 1))
              - θ.bnu 3 * (θ.Bnu φ 7 + θ.Δ φ 7 (i, 1))))
          | none => 0) := by
  tangent_field
  simp only [Pi.add_apply, nuFac, and_true, ite_true]
  rcases tableOf k with _ | a <;> dsimp only <;> ring

end Fields

omit [DecidableEq P] [Fintype pl] [DecidableEq pl] in
/-- A multiple of the weights of an output is zero only if the factor is zero. -/
private theorem factor_eq_zero {c b : ℝ} {B : F → ℝ} (h : (B, b) ≠ 0) (h1 : ∀ φ, c * B φ = 0)
    (h2 : c * b = 0) : c = 0 := by
  by_contra hc
  refine h (Prod.ext (funext fun φ => ?_) ?_)
  · exact (mul_eq_zero.1 (h1 φ)).resolve_left hc
  · exact (mul_eq_zero.1 h2).resolve_left hc

omit [DecidableEq pl] in
/-- `W K = 0` with injective `x ↦ W x` gives `K = 0`. -/
private theorem right_eq_zero {m n k : Type*} [Fintype n] {W : Matrix m n ℝ}
    (hW : Function.Injective W.mulVec) {K : Matrix n k ℝ} (h : W * K = 0) : K = 0 := by
  ext a b
  have h1 : W.mulVec (fun a => K a b) = W.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext x
    exact congrFun (congrFun h x) b
  exact congrFun (hW h1) a

omit [Fintype pl] in
private theorem rotDeriv_eq_zero {φ : pl → ℝ} (h : rotDeriv φ = 0) : φ = 0 := by
  funext j
  have h0 := congrFun (congrFun h (j, 0)) (j, 1)
  simpa [rotDeriv] using h0

omit [Fintype pl] [DecidableEq pl] in
private theorem wideBlock_eq_zero {A B : Matrix (Rot pl) (Rot pl) ℝ} (h : wideBlock A B = 0) :
    A = 0 ∧ B = 0 := by
  constructor
  · ext r s
    simpa [wideBlock] using congrFun (congrFun h (0, r)) (0, s)
  · ext r s
    simpa [wideBlock] using congrFun (congrFun h (1, r)) (1, s)

omit [Fintype pl] in
private theorem pair_eq_zero {x : (pl → ℝ) × skewMat (Rot pl)}
    (h : wideBlock (rotDeriv x.1) x.2 = 0) : x = 0 := by
  obtain ⟨h1, h2⟩ := wideBlock_eq_zero h
  exact Prod.ext (rotDeriv_eq_zero h1) (Subtype.ext h2)

/-- `c I + O = 0` with `O` antisymmetric gives `c = 0` and `O = 0`. -/
private theorem scalar_skew_eq_zero {n : Type*} [DecidableEq n] [Nonempty n]
    {x : ℝ × skewMat n} (h : x.1 • (1 : Matrix n n ℝ) + x.2 = 0) : x = 0 := by
  obtain ⟨a⟩ := ‹Nonempty n›
  have hs : (x.2 : Matrix n n ℝ) a a = 0 := by
    have h1 : (x.2 : Matrix n n ℝ)ᵀ = -(x.2 : Matrix n n ℝ) := x.2.2
    have h2 := congrFun (congrFun h1 a) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h2
    linarith
  have hc : x.1 = 0 := by
    have h2 := congrFun (congrFun h a) a
    simpa [hs] using h2
  rw [hc, zero_smul, zero_add] at h
  exact Prod.ext hc (Subtype.ext h)

omit [DecidableEq P] in
/-- The last `d_R` columns of `W Π` are those of `W`. -/
private theorem mul_wideBlock_zero_one {m : Type*} (W : Matrix m (Wide pl) ℝ) (x : m)
    (r : Rot pl) : (W * wideBlock 0 1 : Matrix m (Wide pl) ℝ) x (1, r) = W x (1, r) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (1, r)]
  · simp [wideBlock]
  · rintro ⟨b, s⟩ - hb
    by_cases h1 : b = 1
    · subst h1
      have hs : s ≠ r := fun hs => hb (by rw [hs])
      simp [wideBlock, Matrix.one_apply_ne hs]
    · simp [wideBlock, h1]
  · exact fun hr => absurd (Finset.mem_univ _) hr

section Elimination

variable {θ : Params P pl hid V NB F cs cg} {f : Dirs P pl hid F}

/-- Rows 1, 2: the lines 1 and 2 of (S5). -/
private theorem elim_s0 (hθ : Generic θ) (h : tangentFun θ f = 0) : f.g1 = 0 := by
  obtain ⟨n0, n1, n2, n3, n5, n8, n10⟩ := hθ.s0
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a0.s0) h
  have h1 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a1.s0) h
  have h2 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a2.s0) h
  have h3 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a3.s0) h
  have h5 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a5.s0) h
  have h8 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a8.s0) h
  have h10 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a10.s0) h
  simp only [tf_a0, tf_a1, tf_a2, tf_a3, tf_a5, tf_a8, tf_a10, attn_add, params_zero, attn_zero,
    AttnParams.dQK, AttnParams.dVO, AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, add_zero,
    zero_add, mul_eq_zero, n0, n1, n2, n3, n5, n8, n10, or_false] at h0 h1 h2 h3 h5 h8 h10
  funext ℓ
  cases ℓ <;> assumption

private theorem elim_s1 (hθ : Generic θ) (h : tangentFun θ f = 0) : f.g2 = 0 := by
  obtain ⟨n0, n1, n2, n3, n5, n8, n10⟩ := hθ.s1
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a0.s1) h
  have h1 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a1.s1) h
  have h2 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a2.s1) h
  have h3 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a3.s1) h
  have h5 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a5.s1) h
  have h8 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a8.s1) h
  have h10 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a10.s1) h
  simp only [tf_a0, tf_a1, tf_a2, tf_a3, tf_a5, tf_a8, tf_a10, attn_add, params_zero, attn_zero,
    AttnParams.dQK, AttnParams.dVO, AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, add_zero,
    zero_add, mul_eq_zero, n0, n1, n2, n3, n5, n8, n10, or_false] at h0 h1 h2 h3 h5 h8 h10
  funext ℓ
  cases ℓ <;> assumption

/-- Row 3: line 3 of (S5). -/
private theorem elim_pa (hθ : Generic θ) (h : tangentFun θ f = 0) : f.g3 = 0 := by
  funext ⟨ℓ, hℓ⟩
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.pa ℓ) h
  simp only [tf_pa, params_zero, Pi.zero_apply, dite_eq_left hℓ] at h0
  exact (mul_eq_zero.1 h0).resolve_right (hθ.pa ℓ hℓ)

/-- Row 4: line 8 of (S5). -/
private theorem elim_γ (hθ : Generic θ) (h : tangentFun θ f = 0) : f.g8 = 0 := by
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.γ) h
  simp only [tf_γ, params_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_right hθ.γ

/-- Row 5: line 9 of (S5). -/
private theorem elim_lamK (h : tangentFun θ f = 0) : f.g9 = 0 := by
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.lamK) h
  simpa only [tf_lamK, params_zero] using h0

/-- Rows 6 to 10: the lines 10, 14, 15, 16, 17 of (S5). -/
private theorem elim_rm (hθ : Generic θ) (h : tangentFun θ f = 0) :
    f.g10 = 0 ∧ f.g14 = 0 ∧ f.g15 = 0 ∧ f.g16 = 0 ∧ f.g17 = 0 := by
  have h0 := fun ℓ => congrArg (fun x : Params P pl hid V NB F cs cg => x.rm ℓ) h
  simp only [tf_rm, params_zero, Pi.zero_apply, Pi.add_apply] at h0
  have h7 := h0 7
  have h3 := h0 3
  have h6 := h0 6
  have h8 := h0 8
  have h9 := h0 9
  simp [hθ.rm] at h7 h3 h6 h8 h9
  exact ⟨h7, h3, h6, h8, h9⟩

/-- Rows 11 to 16: the lines 4, 6, 11, 12, 18 of (S5) and the family (S2)(e). -/
private theorem elim_mu (hθ : Generic θ) (h : tangentFun θ f = 0) :
    f.g4 = 0 ∧ f.g6 = 0 ∧ f.g11 = 0 ∧ f.g12 = 0 ∧ f.g18 = 0 ∧ f.e = 0 := by
  have hB := fun φ k => congrArg (fun x : Params P pl hid V NB F cs cg => x.Bmu φ k) h
  have hb := fun k => congrArg (fun x : Params P pl hid V NB F cs cg => x.bmu k) h
  simp only [tf_Bmu, params_zero, Matrix.zero_apply] at hB
  simp only [params_zero, Pi.zero_apply] at hb
  have key : ∀ k : Fin 14, k ∈ ({0, 8, 9, 11, 13} : Finset (Fin 14)) → k ≠ 5 → k ≠ 3 → k ≠ 10 →
      muFac f k = 0 := by
    intro k hk h5 h3 h10
    refine factor_eq_zero (hθ.mu k hk) (fun φ => ?_) ?_
    · simpa [h10] using hB φ k
    · have := hb k
      rw [tf_bmu θ f k h5 h3] at this
      simpa [h10] using this
  have h9 : muFac f 9 = 0 := key 9 (by decide) (by decide) (by decide) (by decide)
  have h13 : muFac f 13 = 0 := key 13 (by decide) (by decide) (by decide) (by decide)
  have h8 : muFac f 8 = 0 := key 8 (by decide) (by decide) (by decide) (by decide)
  have h11 : muFac f 11 = 0 := key 11 (by decide) (by decide) (by decide) (by decide)
  have h0 : muFac f 0 = 0 := key 0 (by decide) (by decide) (by decide) (by decide)
  have f10 : muFac f 10 = 0 := by simp [muFac]
  have h18 : f.g18 = 0 := by
    refine factor_eq_zero (hθ.mu 8 (by decide)) (fun φ => ?_) ?_
    · have := hB φ 10
      rw [f10] at this
      simpa using this
    · have := hb 10
      rw [tf_bmu θ f 10 (by decide) (by decide), f10] at this
      simpa using this
  simp [muFac] at h9 h13 h8 h11 h0
  exact ⟨h9, h13, h8, h11, h18, h0⟩

/-- Row 17: line 13 of (S5). -/
private theorem elim_Ev10 (hθ : Generic θ) (h : tangentFun θ f = 0) : f.g13 = 0 := by
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.Ev10) h
  simp only [tf_Ev10, params_zero] at h0
  exact neg_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hθ.Ev10)

/-- Row 18: the family (S2)(d). -/
private theorem elim_Ev (hθ : Generic θ) (h : tangentFun θ f = 0) : f.d = 0 := by
  obtain ⟨⟨v1, c1, z1, n1⟩, ⟨v2, c2, z2, n2⟩, ⟨v8, c8, z8, n8⟩⟩ := hθ.Ev
  have h1 := congrArg (fun x : Params P pl hid V NB F cs cg => x.Ev1 v1 c1) h
  have h2 := congrArg (fun x : Params P pl hid V NB F cs cg => x.Ev2 v2 c2) h
  have h8 := congrArg (fun x : Params P pl hid V NB F cs cg => x.Ev8 v8 c8) h
  simp only [tf_Ev1 θ f v1 c1 z1, params_zero, Pi.zero_apply] at h1
  simp only [tf_Ev2 θ f v2 c2 z2, params_zero, Pi.zero_apply] at h2
  simp only [tf_Ev8 θ f v8 c8 z8, params_zero, Pi.zero_apply] at h8
  funext r
  fin_cases r
  · exact (mul_eq_zero.1 h1).resolve_right n1
  · exact (mul_eq_zero.1 h2).resolve_right n2
  · exact (mul_eq_zero.1 h8).resolve_right n8

/-- Row 19: the family (S3). -/
private theorem elim_Wr (hθ : Generic θ) (h : tangentFun θ f = 0) : f.u = 0 := by
  funext j i
  obtain ⟨ch, hc⟩ := Function.ne_iff.1 (hθ.Wr j i)
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.Wr j ch i) h
  simp only [tf_Wr, params_zero, Pi.zero_apply, Matrix.of_apply, Matrix.zero_apply] at h0
  exact (mul_eq_zero.1 h0).resolve_right hc

/-- Row 20: line 5 of (S5). -/
private theorem elim_pm (hθ : Generic θ) (h : tangentFun θ f = 0) : f.g5 = 0 := by
  obtain ⟨-, h14, h15, h16, h17⟩ := elim_rm hθ h
  funext ⟨ℓ, hℓ⟩
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.pm ℓ) h
  simp only [tf_pm, params_zero, Pi.zero_apply, Pi.add_apply, dite_eq_left hℓ, h14, h15, h16, h17,
    zero_mul, Pi.single_zero, add_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_right (hθ.pm ℓ hℓ)

/-- Rows 21, 22: line 7 of (S5). -/
private theorem elim_a (hθ : Generic θ) (h : tangentFun θ f = 0) : f.g7a = 0 ∧ f.g7b = 0 := by
  have h8 := elim_γ hθ h
  constructor
  · funext i
    refine factor_eq_zero (hθ.a3w i) (fun φ => ?_) ?_
    · have h0 := congrArg
        (fun x : Params P pl hid V NB F cs cg => x.Bpre φ (OutPre.a3 i)) h
      simpa only [tf_Bpre, h8, zero_mul, sub_zero, params_zero, Matrix.zero_apply] using h0
    · have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.bpre (OutPre.a3 i)) h
      simpa only [tf_bpre, h8, zero_mul, sub_zero, params_zero, Pi.zero_apply] using h0
  · funext i
    refine factor_eq_zero (hθ.a10w i) (fun φ => ?_) ?_
    · have h0 := congrArg
        (fun x : Params P pl hid V NB F cs cg => x.Bpost φ (OutPost.a10 i)) h
      simpa only [tf_Bpost, h8, zero_mul, sub_zero, params_zero, Matrix.zero_apply] using h0
    · have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.bpost (OutPost.a10 i)) h
      simpa only [tf_bpost, h8, zero_mul, sub_zero, params_zero, Pi.zero_apply] using h0

/-- Row 23: the family (S1) of the layers 1, 8, 3, 10. -/
private theorem elim_WQ (hθ : Generic θ) (h : tangentFun θ f = 0) :
    f.q1 = 0 ∧ f.q8 = 0 ∧ f.q3 = 0 ∧ f.q10 = 0 := by
  have hg := elim_s0 hθ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a1.WQ i) h
    simp only [tf_a1, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero] at h0
    exact rotDeriv_eq_zero (right_eq_zero (hθ.WQ i).1 h0)
  · funext i
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a8.WQ i) h
    simp only [tf_a8, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero] at h0
    exact rotDeriv_eq_zero (right_eq_zero (hθ.WQ i).2.1 h0)
  · funext i
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a3.WQ i) h
    simp only [tf_a3, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero] at h0
    exact pair_eq_zero (right_eq_zero (hθ.WQ i).2.2.1 h0)
  · funext i
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a10.WQ i) h
    simp only [tf_a10, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero] at h0
    exact pair_eq_zero (right_eq_zero (hθ.WQ i).2.2.2 h0)

/-- Row 24: the family (S1) of the layers 0, 2, 5. -/
private theorem elim_WQp (hθ : Generic θ) (h : tangentFun θ f = 0) :
    f.q0 = 0 ∧ f.q2 = 0 ∧ f.q5 = 0 := by
  have hg := elim_s0 hθ h
  refine ⟨?_, ?_, ?_⟩
  · funext j
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a0.WQ (0, j)) h
    simp only [tf_a0, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero] at h0
    exact rotDeriv_eq_zero (right_eq_zero (hθ.WQp j).1 h0)
  · funext j
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a2.WQ (0, j)) h
    simp only [tf_a2, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero] at h0
    exact rotDeriv_eq_zero (right_eq_zero (hθ.WQp j).2.1 h0)
  · funext j
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a5.WQ (0, j)) h
    simp only [tf_a5, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero] at h0
    exact rotDeriv_eq_zero (right_eq_zero (hθ.WQp j).2.2 h0)

/-- Row 25: the family (S2)(a). -/
private theorem elim_WVp (hθ : Generic θ) (h : tangentFun θ f = 0) : f.v0 = 0 ∧ f.v5 = 0 := by
  have hg := elim_s0 hθ h
  refine ⟨?_, ?_⟩
  · funext j
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a0.WV (0, j)) h
    simp only [tf_a0, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero, zero_add] at h0
    exact right_eq_zero (hθ.WVp j).1 h0
  · funext j
    have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a5.WV (0, j)) h
    simp only [tf_a5, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
      AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
      add_zero, zero_add] at h0
    exact right_eq_zero (hθ.WVp j).2 h0

/-- Row 26: the family (S2)(b). -/
private theorem elim_WV3 (hθ : Generic θ) (h : tangentFun θ f = 0) : f.v3 = 0 := by
  have hg := elim_s0 hθ h
  funext i
  obtain ⟨-, r, -⟩ := hθ.WV2 i.2
  have : Nonempty (Wide pl) := ⟨(1, r)⟩
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a3.WV i) h
  simp only [tf_a3, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
    AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, Pi.zero_apply, neg_zero, zero_smul,
    add_zero, zero_add] at h0
  exact scalar_skew_eq_zero (right_eq_zero (hθ.WV3 i) h0)

/-- Row 27: the family (S2)(c). -/
private theorem elim_WV2 (hθ : Generic θ) (h : tangentFun θ f = 0) : f.c2 = 0 := by
  have hg := elim_s0 hθ h
  have hd := elim_Ev hθ h
  funext j
  obtain ⟨ch, r, hr⟩ := hθ.WV2 j
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.a2.WV (0, j) ch (1, r)) h
  simp only [tf_a2, attn_add, params_zero, attn_zero, AttnParams.dQK, AttnParams.dVO,
    AttnParams.dS0, AttnParams.dS1, AttnParams.dWO, hg, hd, Pi.zero_apply, neg_zero, zero_smul,
    add_zero, zero_add, Matrix.mul_zero, Matrix.mul_smul, Matrix.smul_apply, Matrix.zero_apply,
    Pi.add_apply, smul_eq_mul, mul_wideBlock_zero_one] at h0
  exact (mul_eq_zero.1 h0).resolve_right hr

/-- The weights of the outputs `ν_k` are not scaled. -/
private theorem nuFac_eq_zero (hθ : Generic θ) (h : tangentFun θ f = 0) (k : Fin 10) :
    nuFac f k = 0 := by
  obtain ⟨-, h14, -, -, h17⟩ := elim_rm hθ h
  simp [nuFac, elim_Ev hθ h, elim_Ev10 hθ h, h14, h17]

/-- Row 28: the family (S4)(a). -/
private theorem elim_Bnu (hθ : Generic θ) (h : tangentFun θ f = 0) : f.m = 0 := by
  funext k φ
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.Bnu φ k) h
  simpa only [tf_Bnu, nuFac_eq_zero hθ h, zero_mul, zero_add, params_zero, Pi.zero_apply,
    Matrix.zero_apply] using h0

/-- Row 29: the family (S4)(b). -/
private theorem elim_Δ (hθ : Generic θ) (h : tangentFun θ f = 0) : f.t = 0 := by
  funext i a
  obtain ⟨φ, hφ⟩ := hθ.what i
  have h0 := congrArg (fun x : Params P pl hid V NB F cs cg => x.Δ φ (sourceOf a) (i, 1)) h
  have ha : tableOf (sourceOf a) = some a := by
    fin_cases a <;> rfl
  simp only [tf_Δ, nuFac_eq_zero hθ h, elim_Bnu hθ h, elim_WV2 hθ h, ha, params_zero,
    Pi.zero_apply, zero_mul, sub_zero, zero_add, ite_self, neg_eq_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_right hφ

end Elimination

/-- **Step 8 (with Steps 6 and 7).** For `θ` in `𝒢` the map `Λ_θ` is injective: a sum of one
tangent direction from each family is zero only if the parameter of each of them is zero. -/
theorem tangent_injective (θ : Params P pl hid V NB F cs cg) (hθ : Generic θ) :
    Function.Injective (tangent (F := F) (hid := hid) θ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h : tangentFun θ f = 0 := hf
  obtain ⟨h10, h14, h15, h16, h17⟩ := elim_rm hθ h
  obtain ⟨h4, h6, h11, h12, h18, he⟩ := elim_mu hθ h
  obtain ⟨h7a, h7b⟩ := elim_a hθ h
  obtain ⟨hq1, hq8, hq3, hq10⟩ := elim_WQ hθ h
  obtain ⟨hq0, hq2, hq5⟩ := elim_WQp hθ h
  obtain ⟨hv0, hv5⟩ := elim_WVp hθ h
  have hv3 := elim_WV3 hθ h
  have hc2 := elim_WV2 hθ h
  have hd := elim_Ev hθ h
  have hu := elim_Wr hθ h
  have hm := elim_Bnu hθ h
  have ht := elim_Δ hθ h
  have h1 := elim_s0 hθ h
  have h2 := elim_s1 hθ h
  have h3 := elim_pa hθ h
  have h5 := elim_pm hθ h
  have h8 := elim_γ hθ h
  have h9 := elim_lamK h
  have h13 := elim_Ev10 hθ h
  clear h hf
  cases f
  dsimp only at *
  subst_vars
  rfl

end NanoRecord
