import Diffusion.Gains.Admissible
import SkipsLean.PositionDepth.Rotary
import SkipsLean.PositionDepth.Bias
import SkipsLean.Dimension.ParameterCount

/-!
# Theorem 2, Corollary 3, Theorem 4 and Proposition 11 with the widths and counts of the paper

The theorems of `Diffusion/Gains/` are for any position kernel, for index types in the place of
widths, and for layers that differ in kind and in their widths. Here are the same theorems for the
networks of the paper: all widths are numbers, the tokens are `0, …, T - 1`, and the scope, the
layer symmetries and the numbers of parameters are written out. To read the statements it is enough
to know the definitions of this file, `GainArch`, `gainEval`, `gainFam` and `GainKind.f`
(`Diffusion/Gains/Defs.lean`), `Sharing` (`Diffusion/Modulated/Defs.lean`), `funDimOn`
(`Diffusion/General/FunDim.lean`), and for Theorem 4 `pathway` (`Diffusion/Pathway/Defs.lean`),
`adaMod` and `qwenMod` (`Diffusion/Pathway/Theorem.lean`).

* `Design`: a transformer of Theorem 2, with plain or with normalized queries and keys;
  `Design.InScope`: the scope of Appendix A.
* `Design.sym`: the *layer symmetries*; `Design.params`: the number of weights; `Design.K`.
* `theorem2`: Theorem 2 at two or more timesteps; `theorem2_one`: at one timestep.
* `corollary3_one`, `corollary3_two`, `corollary3_second`: Corollary 3.
* `theorem4_one`, `theorem4_one_qwen`: Theorem 4 (i), for the modulation (4) and in the form of
  Qwen-Image-2.1; `theorem4_two`, `theorem4_two_qwen`: Theorem 4 (ii).
* `proposition11`: Proposition 11, free modulation under LayerNorm.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- **The kinds of MLP layers.** "All MLP layers of a network are of one kind […]". -/
inductive MlpKind
  | tanh | gelu | swiglu | geglu

/-- **The heads:** heads of width `d_h` without position encoding, or heads of width `d_h = 2 p`
with rotary embeddings at the standard angles. -/
inductive Heads
  | plain (dh : ℕ)
  | rotary (p : ℕ)

namespace Heads

/-- The width `d_h` of a head. -/
def width : Heads → ℕ
  | plain dh => dh
  | rotary p => 2 * p

/-- The layer symmetries of a head: "`2 d_h²` for an attention head of width `d_h`, or `d_h² + d_h`
with rotary embeddings". -/
def sym (h : Heads) : ℕ :=
  match h with
  | plain _ => 2 * h.width ^ 2
  | rotary _ => h.width ^ 2 + h.width

/-- The symmetries of the gains of a layer with normalized queries and keys: one number for each
coordinate, and with rotary embeddings one for each rotation plane (Lemma 8). -/
def gainSym : Heads → ℕ
  | plain dh => dh
  | rotary p => p

/-- The indices of the coordinates of a head; with rotary embeddings they come in `p` pairs. -/
def Idx : Heads → Type
  | plain dh => Fin dh
  | rotary p => Fin p × Fin 2

instance : (h : Heads) → Fintype h.Idx
  | plain dh => inferInstanceAs (Fintype (Fin dh))
  | rotary p => inferInstanceAs (Fintype (Fin p × Fin 2))

instance : (h : Heads) → DecidableEq h.Idx
  | plain dh => inferInstanceAs (DecidableEq (Fin dh))
  | rotary p => inferInstanceAs (DecidableEq (Fin p × Fin 2))

theorem card_idx (h : Heads) : Fintype.card h.Idx = h.width := by
  cases h with
  | plain dh => exact Fintype.card_fin dh
  | rotary p =>
    show Fintype.card (Fin p × Fin 2) = 2 * p
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- The rotation `𝓡` by one position, or the identity. -/
noncomputable def rot : (h : Heads) → Matrix h.Idx h.Idx ℝ
  | plain _ => (1 : Matrix (Fin _) (Fin _) ℝ)
  | rotary p => rotaryPow (standardAngle p) 1

/-- **The position kernel** in the score `v_r W_Q 𝓡_{r,q} W_K^⊤ v_q^⊤ / √d_h`: "`𝓡_{r,q}` is the
identity or, with rotary embeddings, a rotation that depends on the difference of the positions."
The rotation is `𝓡^r (𝓡^q)^⊤`, where `𝓡` turns the `j`-th pair of coordinates by the angle
`10000^{-2j/d_h}`. -/
noncomputable def kernel {T : ℕ} : (h : Heads) → Fin T → Fin T → Matrix h.Idx h.Idx ℝ
  | plain _ => fun _ _ => (1 : Matrix (Fin _) (Fin _) ℝ)
  | rotary p => rotKernel (rotaryPow (standardAngle p) 1) fun t => (t : ℕ)

/-- **The condition on a token `t`** besides `t` attending to itself: it attends to another token,
or "with rotary embeddings, at the standard angles, […] to the two tokens before it". -/
def SeesBefore {T : ℕ} (sees : Fin T → Fin T → Prop) (t : Fin T) : Heads → Prop
  | plain _ => ∃ s, s ≠ t ∧ sees t s
  | rotary _ => (∃ s : Fin T, (s : ℕ) + 1 = t ∧ sees t s) ∧ ∃ s : Fin T, (s : ℕ) + 2 = t ∧ sees t s

end Heads

/-- **A transformer of Theorem 2,** with `L` layers in any order. Layer `ℓ` is an attention layer
with `H` heads if `attn ℓ` is true, and an MLP layer with `dhid` hidden units otherwise. With `qk =
none` the scores are `v_r W_Q 𝓡_{r,q} W_K^⊤ v_q^⊤ / √d_h`. With `qk = some ν` queries and keys are
normalized: they pass through an RMSNorm with the constant `ν` and are multiplied by gains, which
the heads of a layer share. `T` is the number of tokens, `sees` the mask, and `ε` the constant of
the RMSNorm (or LayerNorm) of the hidden states. -/
structure Design (L : ℕ) where
  attn : Fin L → Bool
  heads : Heads
  qk : Option ℝ
  mlp : MlpKind
  T : ℕ
  d : ℕ
  H : ℕ
  dhid : ℕ
  dIn : ℕ
  dOut : ℕ
  ε : ℝ
  sees : Fin T → Fin T → Prop
  [dec : DecidableRel sees]

namespace Design

variable {L : ℕ} (N : Design L)

instance : DecidableRel N.sees := N.dec

/-- The attention layers of the network, without a bias on the scores. -/
noncomputable def attnKind : GainKind (Fin N.T) :=
  match N.qk with
  | none => .plain (.attention N.sees (Fin N.H) N.heads.Idx N.heads.kernel (fun _ _ _ => 0)
      N.heads.rot)
  | some ν => .normalized N.sees (Fin N.H) N.heads.Idx N.heads.kernel (fun _ _ _ => 0) N.heads.rot ν

/-- The MLP layers of the network: `f(z) = σ(z)` with `σ = tanh` or GELU, or `f(z, w) = σ(z) w` with
`σ` SiLU (SwiGLU) or GELU (GeGLU). -/
def mlpKind : GainKind (Fin N.T) :=
  match N.mlp with
  | .tanh => .plain (.tanh (Fin N.dhid))
  | .gelu => .plain (.gelu (Fin N.dhid))
  | .swiglu => .plain (.swiglu (Fin N.dhid))
  | .geglu => .plain (.geglu (Fin N.dhid))

/-- **The layer `ℓ`.** -/
noncomputable def kind (ℓ : Fin L) : GainKind (Fin N.T) :=
  if N.attn ℓ then N.attnKind else N.mlpKind

/-- **The network without conditioning,** pre-RMSNorm. Its weights are the matrices `E`, `W_read`,
`W_write` and `D` and the gains; layers with plain scores and MLP layers have no gains. -/
noncomputable abbrev arch : GainArch (Fin N.T) (Fin N.d) L := .ofKinds (rmsNorm N.ε) N.kind

/-- **The network (2) at `S` timesteps** with free modulations, as a family of functions of its
parameters; `skips` says whether it has skip connections, and `c` which layers share a scale or a
gate. -/
noncomputable def fam (skips : Bool) {I G : Type*} (c : Sharing L I G) {S : ℕ}
    (p : GainModParams N.arch I G S (Fin N.dIn) (Fin N.dOut)) :
    Fin S × Matrix (Fin N.T) (Fin N.dIn) ℝ → Matrix (Fin N.T) (Fin N.dOut) ℝ :=
  gainFam N.arch (stream L (Fin N.d) skips) c p

/-- **The scope of Appendix A.** "All MLP layers […] have `d_hidden ≥ d` hidden units"; all
attention layers have `H` heads of width `d_h`, where the paper has `H d_h = d` and it is enough
that `d_h ≤ d ≤ H d_h`; "let `d ≥ 2` and `d_in, d_out ≥ d`"; `ε > 0`, for the RMSNorm of queries and
keys as well; "some token attends to itself and to another token. With rotary embeddings, at the
standard angles, some token attends to itself and to the two tokens before it. Without skips, every
token attends to itself." -/
structure InScope (skips : Bool) : Prop where
  two_le : 2 ≤ N.d
  le_dIn : N.d ≤ N.dIn
  le_dOut : N.d ≤ N.dOut
  eps_pos : 0 < N.ε
  qk_pos : ∀ ν, N.qk = some ν → 0 < ν
  width_le : N.heads.width ≤ N.d
  le_width : N.d ≤ N.H * N.heads.width
  le_units : N.d ≤ N.dhid
  token : ∃ t, N.sees t t ∧ N.heads.SeesBefore N.sees t
  all_tokens : skips = false → ∀ t, N.sees t t

/-- **The number `K` of entries of the modulation of one timestep:** `d` for each of the scales,
numbered by `I`, and of the gates, numbered by `G`. -/
def K (I G : Type*) [Fintype I] [Fintype G] : ℕ := N.d * (Fintype.card I + Fintype.card G)

/-- **The layer symmetries** of an attention layer: those of its heads, or with normalized queries
and keys "`H d_h² + d_h/2` for an attention layer with rotary embeddings, and `H d_h² + d_h`
without". -/
def attnSym : ℕ :=
  match N.qk with
  | none => N.H * N.heads.sym
  | some _ => N.H * N.heads.width ^ 2 + N.heads.gainSym

/-- The layer symmetries of an MLP layer: "`1` for a hidden unit of a SwiGLU or GeGLU layer". -/
def mlpSym : ℕ :=
  match N.mlp with
  | .tanh => 0
  | .gelu => 0
  | .swiglu => N.dhid
  | .geglu => N.dhid

/-- **The layer symmetries** of the network. -/
def sym : ℕ := ∑ ℓ, if N.attn ℓ then N.attnSym else N.mlpSym

/-- The weights of an attention layer: the matrices `W_Q`, `W_K`, `W_V` and `W_O` of `H` heads, and
with normalized queries and keys the gains `γ_Q` and `γ_K`. -/
def attnParams : ℕ :=
  4 * (N.H * (N.d * N.heads.width)) + match N.qk with
    | none => 0
    | some _ => 2 * N.heads.width

/-- The weights of an MLP layer: two or three rows of `d` numbers for each hidden unit. -/
def mlpParams : ℕ :=
  match N.mlp with
  | .tanh => 2 * (N.d * N.dhid)
  | .gelu => 2 * (N.d * N.dhid)
  | .swiglu => 3 * (N.d * N.dhid)
  | .geglu => 3 * (N.d * N.dhid)

/-- **The number of weights:** `E`, the weights of the layers, and `D`. -/
def params : ℕ :=
  N.dIn * N.d + (∑ ℓ, if N.attn ℓ then N.attnParams else N.mlpParams) + N.d * N.dOut

end Design

/-! ### The general theorems apply -/

namespace Heads

/-- The position kernels satisfy the conditions of the general theorems. -/
theorem exists_kernelAt {L T : ℕ} (h : Heads) {sees : Fin T → Fin T → Prop} {t : Fin T}
    (ht : h.SeesBefore sees t) : ∃ s₁ s₂, KernelAt (dh := fun _ : Fin L => h.Idx) sees
      (fun _ => h.kernel) (fun _ => h.rot) t s₁ s₂ := by
  cases h with
  | plain dh =>
    obtain ⟨s, h1, h2⟩ := ht
    exact ⟨s, s, kernelAt_one (dh := fun _ : Fin L => Fin dh) h1 h2⟩
  | rotary p =>
    obtain ⟨⟨s₁, h1, h2⟩, s₂, h3, h4⟩ := ht
    exact ⟨s₁, s₂, kernelAt_rotary (fun _ : Fin L => p) (pos := fun t : Fin T => (t : ℕ))
      h1.symm h3.symm h2 h4⟩

/-- The symmetries of a head: the matrices that commute with the rotation, and all matrices between
the values and the output. -/
theorem finrank_commutant_rot (h : Heads) :
    Module.finrank ℝ (commutant h.rot) + Fintype.card h.Idx ^ 2 = h.sym := by
  rw [h.card_idx]
  cases h with
  | plain dh =>
    have h1 : Module.finrank ℝ (commutant (plain dh).rot) = dh ^ 2 := by
      have h2 := Skips.finrank_commutant_one (Fin dh)
      rw [Fintype.card_fin] at h2
      exact h2
    rw [h1]
    show dh ^ 2 + dh ^ 2 = 2 * dh ^ 2
    ring
  | rotary p =>
    have h1 : Module.finrank ℝ (commutant (rotary p).rot) = 2 * p :=
      finrank_commutant_rotaryPow_standard p
    rw [h1]
    show 2 * p + (2 * p) ^ 2 = (2 * p) ^ 2 + 2 * p
    ring

/-- The symmetries of the gains: the diagonal matrices that commute with the rotation. -/
theorem finrank_diagCommutant_rot (h : Heads) :
    Module.finrank ℝ (diagCommutant h.rot) = h.gainSym := by
  cases h with
  | plain dh => exact (finrank_diagCommutant_one (Fin dh)).trans (Fintype.card_fin dh)
  | rotary p => exact finrank_diagCommutant_rotaryPow p

end Heads

/-! ### The numbers of parameters -/

section Counts

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype d] [Fintype dIn] [Fintype dOut]

/-- **The number of weights of a network with gains.** -/
theorem finrank_gainParams (A : GainArch T d L) : Module.finrank ℝ (GainParams A dIn dOut)
    = Fintype.card dIn * Fintype.card d
      + (∑ ℓ, (Fintype.card d * Fintype.card (A.r ℓ) + Fintype.card (A.w ℓ) * Fintype.card d
        + Fintype.card (A.Γ ℓ))) + Fintype.card d * Fintype.card dOut := by
  have h1 : Module.finrank ℝ (∀ ℓ, A.Γ ℓ → ℝ) = ∑ ℓ, Fintype.card (A.Γ ℓ) :=
    (Module.finrank_pi_fintype ℝ).trans
      (Finset.sum_congr rfl fun ℓ _ => Module.finrank_fintype_fun_eq_card ℝ)
  rw [Module.finrank_prod, Skips.finrank_params, h1]
  simp only [Finset.sum_add_distrib]
  ring

/-- **The number of parameters at `S` timesteps:** the weights, and `K` numbers for each timestep.
-/
theorem finrank_gainModParams {I G : Type*} [Fintype I] [Fintype G] (A : GainArch T d L) (S : ℕ) :
    Module.finrank ℝ (GainModParams A I G S dIn dOut) = Module.finrank ℝ (GainParams A dIn dOut)
      + S * (Fintype.card d * (Fintype.card I + Fintype.card G)) := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, finrank_modulation, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Counts

namespace Design

variable {L : ℕ} (N : Design L) {skips : Bool}

/-- The layers of the network are in the scope of the general theorems. -/
private theorem InScope.exists_scope {N : Design L} (h : N.InScope skips) :
    ∃ t, ∀ ℓ, (N.kind ℓ).Scope (Fin N.d) t skips := by
  obtain ⟨t, ht, hb⟩ := h.token
  obtain ⟨s₁, s₂, hker⟩ := N.heads.exists_kernelAt (L := 1) hb
  refine ⟨t, fun ℓ => ?_⟩
  have hw : Fintype.card N.heads.Idx ≤ Fintype.card (Fin N.d)
      ∧ Fintype.card (Fin N.d) ≤ Fintype.card (Fin N.H) * Fintype.card N.heads.Idx := by
    rw [N.heads.card_idx, Fintype.card_fin, Fintype.card_fin]
    exact ⟨h.width_le, h.le_width⟩
  have hu : Fintype.card (Fin N.d) ≤ Fintype.card (Fin N.dhid) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact h.le_units
  have hT : GainKind.TokenScope N.sees N.heads.kernel N.heads.rot t skips :=
    ⟨ht, h.all_tokens, s₁, s₂, hker⟩
  rw [kind]
  cases N.attn ℓ with
  | true =>
    rw [ite_eq_left rfl, attnKind]
    cases hqk : N.qk with
    | none => exact ⟨hw, hT⟩
    | some ν => exact ⟨hw, hT, h.qk_pos ν hqk⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true, mlpKind]
    cases N.mlp <;> exact hu

/-- The layer symmetries of the general theorems. -/
private theorem sym_kind (ℓ : Fin L) :
    (N.kind ℓ).sym = if N.attn ℓ then N.attnSym else N.mlpSym := by
  rw [kind]
  cases N.attn ℓ with
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, attnKind, attnSym]
    cases N.qk with
    | none =>
      show Fintype.card (Fin N.H) * (Module.finrank ℝ (commutant N.heads.rot)
        + Fintype.card N.heads.Idx ^ 2) = _
      rw [N.heads.finrank_commutant_rot, Fintype.card_fin]
    | some ν =>
      show Fintype.card (Fin N.H) * Fintype.card N.heads.Idx ^ 2
        + Module.finrank ℝ (diagCommutant N.heads.rot) = _
      rw [N.heads.finrank_diagCommutant_rot, N.heads.card_idx, Fintype.card_fin]
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, mlpKind, mlpSym]
    cases N.mlp <;> first | rfl | exact Fintype.card_fin _

/-- The weights of a layer in the general theorems. -/
private theorem params_kind (ℓ : Fin L) :
    Fintype.card (Fin N.d) * Fintype.card (N.kind ℓ).r
        + Fintype.card (N.kind ℓ).w * Fintype.card (Fin N.d) + Fintype.card (N.kind ℓ).Γ
      = if N.attn ℓ then N.attnParams else N.mlpParams := by
  have hidx := N.heads.card_idx
  rw [kind]
  cases N.attn ℓ with
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl, attnKind, attnParams]
    cases N.qk with
    | none =>
      show Fintype.card (Fin N.d)
          * Fintype.card (Fin N.H × (N.heads.Idx ⊕ (N.heads.Idx ⊕ N.heads.Idx)))
        + Fintype.card (Fin N.H × N.heads.Idx) * Fintype.card (Fin N.d) + Fintype.card Empty = _
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, hidx]
      ring
    | some ν =>
      show Fintype.card (Fin N.d)
          * Fintype.card (Fin N.H × (N.heads.Idx ⊕ (N.heads.Idx ⊕ N.heads.Idx)))
        + Fintype.card (Fin N.H × N.heads.Idx) * Fintype.card (Fin N.d)
        + Fintype.card (N.heads.Idx ⊕ N.heads.Idx) = _
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hidx]
      ring
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, mlpKind, mlpParams]
    cases N.mlp with
    | tanh =>
      show Fintype.card (Fin N.d) * Fintype.card (Fin N.dhid)
        + Fintype.card (Fin N.dhid) * Fintype.card (Fin N.d) + Fintype.card Empty = _
      simp only [Fintype.card_fin, Fintype.card_empty]
      ring
    | gelu =>
      show Fintype.card (Fin N.d) * Fintype.card (Fin N.dhid)
        + Fintype.card (Fin N.dhid) * Fintype.card (Fin N.d) + Fintype.card Empty = _
      simp only [Fintype.card_fin, Fintype.card_empty]
      ring
    | swiglu =>
      show Fintype.card (Fin N.d) * Fintype.card (Fin N.dhid ⊕ Fin N.dhid)
        + Fintype.card (Fin N.dhid) * Fintype.card (Fin N.d) + Fintype.card Empty = _
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      ring
    | geglu =>
      show Fintype.card (Fin N.d) * Fintype.card (Fin N.dhid ⊕ Fin N.dhid)
        + Fintype.card (Fin N.dhid) * Fintype.card (Fin N.d) + Fintype.card Empty = _
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      ring

/-- **The number of weights** of the network without conditioning. -/
theorem finrank_params :
    Module.finrank ℝ (GainParams N.arch (Fin N.dIn) (Fin N.dOut)) = N.params := by
  rw [finrank_gainParams, Finset.sum_congr rfl fun ℓ _ => N.params_kind ℓ, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, params]

/-- **The number of parameters at `S` timesteps:** "`Params` then counts the weights and `S · K`
further numbers." -/
theorem finrank_modParams {I G : Type*} [Fintype I] [Fintype G] (S : ℕ) :
    Module.finrank ℝ (GainModParams N.arch I G S (Fin N.dIn) (Fin N.dOut))
      = N.params + S * N.K I G := by
  rw [finrank_gainModParams, N.finrank_params, Fintype.card_fin, K]

/-- **The networks in the scope are admissible** for the general theorems, with the layer symmetries
of the paper. -/
theorem exists_admissible (hN : N.InScope skips) :
    ∃ D : GainAdmissible N.arch (Fin N.dIn) (Fin N.dOut) skips, D.syms.count = N.sym := by
  obtain ⟨t, ht⟩ := hN.exists_scope
  obtain ⟨D, hD⟩ := exists_gainAdmissible (dIn := Fin N.dIn) (dOut := Fin N.dOut) hN.eps_pos N.kind
    ht (by rw [Fintype.card_fin]; exact hN.two_le)
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact hN.le_dIn)
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact hN.le_dOut)
  exact ⟨D, hD.trans (Finset.sum_congr rfl fun ℓ _ => N.sym_kind ℓ)⟩

/-- `K` as in the general theorems. -/
theorem K_eq (I G : Type*) [Fintype I] [Fintype G] :
    Fintype.card (Fin N.d) * (Fintype.card I + Fintype.card G) = N.K I G := by
  rw [Fintype.card_fin]; rfl

/-! ### Theorem 2 -/

/-- **Theorem 2 (Functional dimension of modulated transformers), at two or more timesteps.** "For
almost all parameters the functional dimension at two or more timesteps is `Params - K - layer
symmetries`, with and without skips." Here `Params = params + S K`. -/
theorem theorem2 (hN : N.InScope skips) {I G : Type*} [Fintype I] [Fintype G] (c : Sharing L I G)
    (hc : c.Enough skips) {S : ℕ} (hS : 2 ≤ S)
    (μ : Measure (GainModParams N.arch I G S (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.fam skips c) p + (N.K I G + N.sym) = N.params + S * N.K I G := by
  obtain ⟨D, hD⟩ := N.exists_admissible hN
  rw [← hD, ← N.K_eq I G]
  have h := D.ae_funDimOn c hc hS μ
  rw [N.finrank_modParams, ← N.K_eq I G] at h
  exact h

/-- **Theorem 2, at one timestep:** "At one timestep, `d (d - 1)/2` further parameters are redundant
with skips, and `(L + 1) d (d - 1)/2` without." Any sharing of the scales and gates is allowed. -/
theorem theorem2_one (hN : N.InScope skips) {I G : Type*} [Fintype I] [Fintype G]
    (c : Sharing L I G)
    (μ : Measure (GainModParams N.arch I G 1 (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.fam skips c) p + (N.K I G + N.sym
        + (if skips then 1 else L + 1) * (N.d * (N.d - 1) / 2)) = N.params + N.K I G := by
  obtain ⟨D, hD⟩ := N.exists_admissible hN
  have h := D.ae_funDimOn_one c μ
  rw [N.finrank_modParams, N.K_eq I G, hD, one_mul] at h
  filter_upwards [h] with p hp
  rw [Fintype.card_fin, basisDim] at hp
  rw [← hp]
  show funDimOn (gainFam N.arch (stream L (Fin N.d) skips) c) p + _ = _
  ring

/-! ### Corollary 3 -/

/-- The scope without skips contains the one with skips. -/
theorem InScope.residual {N : Design L} (h : N.InScope false) : N.InScope true :=
  { h with all_tokens := fun h' => absurd h' (by decide) }

/-- **Corollary 3 (What the skips add), one timestep:** "skips raise the functional dimension by
`L d (d - 1)/2` at one timestep". The two networks have the same parameters. -/
theorem corollary3_one (hN : N.InScope false) {I G : Type*} [Fintype I] [Fintype G]
    (c : Sharing L I G)
    (μ : Measure (GainModParams N.arch I G 1 (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.fam true c) p
      = funDimOn (N.fam false c) p + L * (N.d * (N.d - 1) / 2) := by
  filter_upwards [N.theorem2_one hN c μ, N.theorem2_one hN.residual c μ] with p h0 h1
  simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, add_one_mul] at h0 h1
  omega

/-- **Corollary 3, two or more timesteps:** skips "leave it unchanged at two or more". -/
theorem corollary3_two (hN : N.InScope false) {I G : Type*} [Fintype I] [Fintype G]
    (c : Sharing L I G) (hc : c.Enough false) {S : ℕ} (hS : 2 ≤ S)
    (μ : Measure (GainModParams N.arch I G S (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.fam true c) p = funDimOn (N.fam false c) p := by
  -- every layer has a scale, so at least one scale is free
  have hc' : c.Enough true := by
    obtain ⟨i, -⟩ := hc.1 0
    exact ⟨Sum.inl i⟩
  filter_upwards [N.theorem2 hN c hc hS μ, N.theorem2 hN.residual c hc' hS μ] with p h0 h1
  omega

/-- **Corollary 3, the second timestep** "adds `K + d (d - 1)/2` with skips and `K + (L + 1) d (d -
1)/2` without": the functional dimensions of the network at two timesteps and at one timestep, for
almost all parameters of both. -/
theorem corollary3_second (hN : N.InScope skips) {I G : Type*} [Fintype I] [Fintype G]
    (c : Sharing L I G) (hc : c.Enough skips)
    (μ₂ : Measure (GainModParams N.arch I G 2 (Fin N.dIn) (Fin N.dOut))) [μ₂.IsAddHaarMeasure]
    (μ₁ : Measure (GainModParams N.arch I G 1 (Fin N.dIn) (Fin N.dOut))) [μ₁.IsAddHaarMeasure] :
    ∀ᵐ p₂ ∂μ₂, ∀ᵐ p₁ ∂μ₁, funDimOn (N.fam skips c) p₂ = funDimOn (N.fam skips c) p₁
      + (N.K I G + (if skips then 1 else L + 1) * (N.d * (N.d - 1) / 2)) := by
  filter_upwards [N.theorem2 hN c hc le_rfl μ₂] with p₂ h2
  filter_upwards [N.theorem2_one hN c μ₁] with p₁ h1
  omega

/-! ### Theorem 4 -/

/-- **The network (2) with a computed modulation:** at the timestep `t ∈ Z` the modulation is `mod w
t`, for weights `w`. An input is a pair of a timestep and a matrix. -/
noncomputable def computedFam (skips : Bool) {I G W Z : Type*} (c : Sharing L I G)
    (mod : W → Z → Modulation I G (Fin N.d))
    (p : GainParams N.arch (Fin N.dIn) (Fin N.dOut) × W) :
    Z × Matrix (Fin N.T) (Fin N.dIn) ℝ → Matrix (Fin N.T) (Fin N.dOut) ℝ :=
  gainCompFam N.arch (stream L (Fin N.d) skips) c mod p

/-- **The number of weights of the timestep pathway (4):** with `R` frequencies in `τ`, `m` hidden
numbers and `d_c` outputs, `A` has `2 R m` entries, `a` has `m`, `B` has `m d_c`, `b` has `d_c`, `M`
has `d_c K` and `m` has `K`. -/
def _root_.Diffusion.pathwayParams (R m dc K : ℕ) : ℕ :=
  (2 * R * m + m) + (m * dc + dc) + (dc * K + K)

/-- The same without biases, for `A`, `B` and the matrices `M` and `M'`. -/
def _root_.Diffusion.pathwayParamsQwen (R m dc K : ℕ) : ℕ := (2 * R * m + m * dc) + dc * K

variable {I G : Type*} [Fintype I] [Fintype G] {R m dc : ℕ}

/-- The number of parameters of the network with the modulation (4). -/
theorem finrank_adaWts : Module.finrank ℝ (GainParams N.arch (Fin N.dIn) (Fin N.dOut)
    × AdaWts (Fin R) (Fin m) (Fin dc) I G (Fin N.d))
      = N.params + pathwayParams R m dc (N.K I G) := by
  have h1 : Module.finrank ℝ (Modulation I G (Fin N.d)) = N.K I G := by
    rw [finrank_modulation, Fintype.card_fin, K]
  have h2 : Module.finrank ℝ (Fin dc → Modulation I G (Fin N.d)) = dc * N.K I G := by
    rw [Module.finrank_pi_fintype, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [Module.finrank_prod, N.finrank_params, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, h1, h2]
  simp only [Module.finrank_matrix, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_fin, mul_one, pathwayParams]
  ring

/-- The number of parameters of the network in the form of Qwen-Image-2.1. -/
theorem finrank_qwenWts : Module.finrank ℝ (GainParams N.arch (Fin N.dIn) (Fin N.dOut)
    × QwenWts (Fin R) (Fin m) (Fin dc) I G (Fin N.d))
      = N.params + pathwayParamsQwen R m dc (N.K I G) := by
  have h1 : Module.finrank ℝ (Modulation I G (Fin N.d)) = N.K I G := by
    rw [finrank_modulation, Fintype.card_fin, K]
  rw [Module.finrank_prod, N.finrank_params, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, h1]
  simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, pathwayParamsQwen]
  ring

/-- **Theorem 4 (Computed modulation), (i), for the modulation (4).** "Let the modulation in
Theorem 2 be computed by (4) with `2 ≤ d_c ≤ K`, and let `Params` count the weights of the pathway
in its place. At all timesteps of an interval, with and without skips and for almost all weights,
the functional dimension is `Params - K - layer symmetries`." The timesteps are those of any set `J`
that contains an interval. The frequencies `ω` are positive and different. -/
theorem theorem4_one (hN : N.InScope skips) (c : Sharing L I G) (hc : c.Enough skips) (hR : 0 < R)
    (hm : 0 < m) {ω : Fin R → ℝ} (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω) (h2 : 2 ≤ dc)
    (hdc : dc ≤ N.K I G) {J : Set ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hJ : Set.Ioo t₀ t₁ ⊆ J)
    (μ : Measure (GainParams N.arch (Fin N.dIn) (Fin N.dOut)
      × AdaWts (Fin R) (Fin m) (Fin dc) I G (Fin N.d))) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.computedFam skips c fun w (t : J) => adaMod ω w t) p
        + (N.K I G + N.sym) = N.params + pathwayParams R m dc (N.K I G) := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨D, hD⟩ := N.exists_admissible hN
  have h := D.ae_funDimOn_ada (hμ := hμ) hω hinj (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, N.K_eq I G]) ht hJ c hc μ
  rw [N.finrank_adaWts, N.K_eq I G, hD] at h
  exact h

/-- **Theorem 4 (i), in the form of Qwen-Image-2.1:** "In the form of Qwen-Image-2.1, with scales of
at least `d_c` entries in total, it is `Params - layer symmetries`." -/
theorem theorem4_one_qwen (hN : N.InScope skips) (c : Sharing L I G) (hc : c.Enough skips)
    (hR : 0 < R) (hm : 0 < m) {ω : Fin R → ℝ} (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω)
    (h2 : 2 ≤ dc) (hdc : dc ≤ Fintype.card I * N.d) {J : Set ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hJ : Set.Ioo t₀ t₁ ⊆ J) (μ : Measure (GainParams N.arch (Fin N.dIn) (Fin N.dOut)
      × QwenWts (Fin R) (Fin m) (Fin dc) I G (Fin N.d))) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.computedFam skips c fun w (t : J) => qwenMod ω w t) p + N.sym
      = N.params + pathwayParamsQwen R m dc (N.K I G) := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨D, hD⟩ := N.exists_admissible hN
  have h := D.ae_funDimOn_qwen (hμ := hμ) hω hinj (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, Fintype.card_fin]) ht hJ c hc μ
  rw [N.finrank_qwenWts, hD] at h
  exact h

/-- **Theorem 4 (ii), for the modulation (4).** "At `S` given timesteps with different `τ(t)`, `2 ≤
S ≤ d_c`, it is that of Theorem 2 for free modulations: of all the weights of the pathway, `(S - 1)
K` count." -/
theorem theorem4_two (hN : N.InScope skips) (c : Sharing L I G) (hc : c.Enough skips) (hR : 0 < R)
    (hm : 0 < m) (ω : Fin R → ℝ) {S : ℕ} (hS : 2 ≤ S) (hSdc : S ≤ dc) {t : Fin S → ℝ}
    (ht : Function.Injective fun j => timeEmb ω (t j))
    (μ : Measure (GainParams N.arch (Fin N.dIn) (Fin N.dOut)
      × AdaWts (Fin R) (Fin m) (Fin dc) I G (Fin N.d))) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.computedFam skips c fun w j => adaMod ω w (t j)) p + N.sym
      = N.params + (S - 1) * N.K I G := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨D, hD⟩ := N.exists_admissible hN
  have h := D.ae_funDimOn_ada_times (hμ := hμ) ω hS (by rwa [Fintype.card_fin]) ht c hc μ
  rw [N.finrank_modParams, N.K_eq I G, hD] at h
  filter_upwards [h] with p hp
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  rw [add_tsub_cancel_right]
  rw [add_one_mul] at hp
  have h1 : funDimOn (N.computedFam skips c fun w j => adaMod ω w (t j)) p + (N.K I G + N.sym)
      = N.params + (S * N.K I G + N.K I G) := hp
  omega

/-- **Theorem 4 (ii), in the form of Qwen-Image-2.1.** -/
theorem theorem4_two_qwen (hN : N.InScope skips) (c : Sharing L I G) (hc : c.Enough skips)
    (hR : 0 < R) (hm : 0 < m) (ω : Fin R → ℝ) {S : ℕ} (hS : 2 ≤ S) (hSdc : S ≤ dc)
    {t : Fin S → ℝ} (ht : Function.Injective fun j => timeEmb ω (t j))
    (μ : Measure (GainParams N.arch (Fin N.dIn) (Fin N.dOut)
      × QwenWts (Fin R) (Fin m) (Fin dc) I G (Fin N.d))) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.computedFam skips c fun w j => qwenMod ω w (t j)) p + N.sym
      = N.params + (S - 1) * N.K I G := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨D, hD⟩ := N.exists_admissible hN
  have h := D.ae_funDimOn_qwen_times (hμ := hμ) ω hS (by rwa [Fintype.card_fin]) ht c hc μ
  rw [N.finrank_modParams, N.K_eq I G, hD] at h
  filter_upwards [h] with p hp
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  rw [add_tsub_cancel_right]
  rw [add_one_mul] at hp
  have h1 : funDimOn (N.computedFam skips c fun w j => qwenMod ω w (t j)) p + (N.K I G + N.sym)
      = N.params + (S * N.K I G + N.K I G) := hp
  omega

/-! ### Proposition 11 -/

/-- **The same network with LayerNorm** in the place of the RMSNorm of the hidden states, `N(h) =
RMSNorm(h P)` with `P = I - 𝟏𝟏^⊤/d`. -/
noncomputable abbrev archLN : GainArch (Fin N.T) (Fin N.d) L := .ofKinds (lnNorm N.ε) N.kind

/-- **The scope of Proposition 11.** "MLP layers as in Theorem 2 and attention layers with `H ≥ 2`
heads and normalized queries and keys, with LayerNorm in the place of `N` and `d ≥ 4`"; here `H d_h
= d`. The network has skips. -/
structure InScopeLN : Prop where
  four_le : 4 ≤ N.d
  le_dIn : N.d ≤ N.dIn
  le_dOut : N.d ≤ N.dOut
  eps_pos : 0 < N.ε
  two_le_heads : 2 ≤ N.H
  width : N.H * N.heads.width = N.d
  normalized : ∃ ν, N.qk = some ν ∧ 0 < ν
  le_units : N.d ≤ N.dhid
  token : ∃ t, N.sees t t ∧ N.heads.SeesBefore N.sees t

/-- **Proposition 11 (Free modulation under LayerNorm).** "Let every layer have a free scale and a
free gate, of its own or shared, and the readout a free scale. At three or more timesteps and for
almost all parameters, the functional dimension is `Params - K - layer symmetries - d_in`." Here
`Params = params + S K`. -/
theorem proposition11 (hN : N.InScopeLN) (c : Sharing L I G) (hc : c.Enough false) {S : ℕ}
    (hS : 3 ≤ S) (μ : Measure (GainModParams N.archLN I G S (Fin N.dIn) (Fin N.dOut)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainFam N.archLN 1 c) p + (N.K I G + N.sym + N.dIn)
      = N.params + S * N.K I G := by
  obtain ⟨t, ht, hb⟩ := hN.token
  obtain ⟨s₁, s₂, hker⟩ := N.heads.exists_kernelAt (L := 1) hb
  obtain ⟨ν, hqk, hν⟩ := hN.normalized
  -- the layers are those of the general proposition; `2 d_h ≤ H d_h = d` gives `d_h + 2 ≤ d`
  have hkind : ∀ ℓ, (N.kind ℓ).LayerNormScope (Fin N.d) t := by
    intro ℓ
    rw [kind]
    cases N.attn ℓ with
    | true =>
      rw [ite_eq_left rfl, attnKind, hqk]
      have h1 := Nat.mul_le_mul_right N.heads.width hN.two_le_heads
      have h2 := hN.width
      have h3 := hN.four_le
      refine ⟨⟨?_, ?_⟩, ⟨ht, fun h => absurd h (by decide), s₁, s₂, hker⟩, hν⟩
      · rw [N.heads.card_idx, Fintype.card_fin]
        omega
      · rw [N.heads.card_idx, Fintype.card_fin, Fintype.card_fin]
        exact h2.ge
    | false =>
      have hu : Fintype.card (Fin N.d) ≤ Fintype.card (Fin N.dhid) := by
        rw [Fintype.card_fin, Fintype.card_fin]
        exact hN.le_units
      rw [ite_eq_right Bool.false_ne_true, mlpKind]
      cases N.mlp <;> exact hu
  have h := ae_funDimOn_layerNorm (dIn := Fin N.dIn) (dOut := Fin N.dOut) hN.eps_pos t hkind
    (by rw [Fintype.card_fin]; exact hN.four_le)
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact hN.le_dIn)
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact hN.le_dOut) c hc hS μ
  -- the numbers
  have h1 : Module.finrank ℝ (GainModParams N.archLN I G S (Fin N.dIn) (Fin N.dOut))
      = N.params + S * N.K I G := by
    rw [← N.finrank_modParams, finrank_gainModParams, finrank_gainModParams, finrank_gainParams,
      finrank_gainParams]
  rw [h1, N.K_eq I G, Finset.sum_congr rfl fun ℓ _ => N.sym_kind ℓ, Fintype.card_fin] at h
  exact h

end Design

end Diffusion
