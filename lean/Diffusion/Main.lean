import Diffusion.Pathway.Theorem
import SkipsLean.PositionDepth.Rotary
import SkipsLean.PositionDepth.Bias
import SkipsLean.Dimension.ParameterCount

/-!
# Theorem 2, Corollary 3 and Theorem 4 with the widths and counts of the paper

The theorems of `Diffusion/Modulated/Transformer.lean` and `Diffusion/Pathway/Theorem.lean` are for
any position kernel, for index types in the place of widths, and for widths that differ between the
layers. Here are the same theorems for the networks of the paper: all widths are numbers, the tokens
are `0, …, T - 1`, and the scope, the layer symmetries and the numbers of parameters are written
out. To read the statements it is enough to know the definitions of this file, `modEval` and
`modFam` (`Diffusion/Modulated/Defs.lean`), `funDimOn` (`Diffusion/General/FunDim.lean`), and for
Theorem 4 `pathway` (`Diffusion/Pathway/Defs.lean`), `adaMod` and `qwenMod`
(`Diffusion/Pathway/Theorem.lean`).

* `Design`: a transformer of Theorem 2; `Design.InScope`: the scope of Appendix A.
* `Design.sym`: the *layer symmetries*; `Design.params`: the number of weights; `Design.K`.
* `theorem2`: Theorem 2 at two or more timesteps; `theorem2_one`: at one timestep.
* `corollary3_one`, `corollary3_two`, `corollary3_second`: Corollary 3.
* `theorem4_one`, `theorem4_one_qwen`: Theorem 4 (i), for the modulation (12) and in the form of
  Qwen-Image-2.1; `theorem4_two`, `theorem4_two_qwen`: Theorem 4 (ii).

Layers with normalized queries and keys, which the paper also allows, are not among these.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- **The kinds of MLP layers.** "All MLP layers of a network are of one kind." -/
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

/-- **The position kernel** in the score `v_t W_Q 𝓡_{t,s} W_K^⊤ v_s^⊤ / √d_h`: "`𝓡_{t,s}` is the
identity or, with rotary embeddings, a rotation that depends on the difference of the positions."
The rotation is `𝓡^t (𝓡^s)^⊤`, where `𝓡` turns the `j`-th pair of coordinates by the angle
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
with `H` heads if `attn ℓ` is true, and an MLP layer with `dhid` hidden units otherwise. `T` is the
number of tokens, `sees` the mask, and `ε` the constant of the RMSNorm. -/
structure Design (L : ℕ) where
  attn : Fin L → Bool
  heads : Heads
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

/-- The number of heads of layer `ℓ`; an MLP layer has none. -/
def headsAt (ℓ : Fin L) : ℕ := if N.attn ℓ then N.H else 0

/-- The number of hidden units of layer `ℓ`; an attention layer has none. -/
def unitsAt (ℓ : Fin L) : ℕ := if N.attn ℓ then 0 else N.dhid

/-- **The layers of the network:** attention layers and layers `f(z) = σ(z)` with `σ = tanh` or
GELU, or `f(z, w) = σ(z) w` with `σ` SiLU (SwiGLU) or GELU (GeGLU), behind an RMSNorm. -/
noncomputable abbrev arch : Arch (Fin N.T) (Fin N.d) L :=
  match N.mlp with
  | .tanh => Arch.attentionPosMlp N.sees Real.tanh (rmsNorm N.ε) (fun ℓ => Fin (N.headsAt ℓ))
      (fun _ => N.heads.Idx) (fun ℓ => Fin (N.unitsAt ℓ)) (fun _ => N.heads.kernel) fun _ _ _ _ => 0
  | .gelu => Arch.attentionPosMlp N.sees gelu (rmsNorm N.ε) (fun ℓ => Fin (N.headsAt ℓ))
      (fun _ => N.heads.Idx) (fun ℓ => Fin (N.unitsAt ℓ)) (fun _ => N.heads.kernel) fun _ _ _ _ => 0
  | .swiglu => Arch.attentionPosGated N.sees silu (rmsNorm N.ε) (fun ℓ => Fin (N.headsAt ℓ))
      (fun _ => N.heads.Idx) (fun ℓ => Fin (N.unitsAt ℓ)) (fun _ => N.heads.kernel) fun _ _ _ _ => 0
  | .geglu => Arch.attentionPosGated N.sees gelu (rmsNorm N.ε) (fun ℓ => Fin (N.headsAt ℓ))
      (fun _ => N.heads.Idx) (fun ℓ => Fin (N.unitsAt ℓ)) (fun _ => N.heads.kernel) fun _ _ _ _ => 0

/-- **The network (2) at `S` timesteps** with free modulations, as a family of functions of its
parameters; `skips` says whether it has skip connections, and `c` which layers share a scale or a
gate. -/
noncomputable def fam (skips : Bool) {I G : Type*} (c : Sharing L I G) {S : ℕ}
    (p : ModParams N.arch I G S (Fin N.dIn) (Fin N.dOut)) :
    Fin S × Matrix (Fin N.T) (Fin N.dIn) ℝ → Matrix (Fin N.T) (Fin N.dOut) ℝ :=
  modFam N.arch (stream L (Fin N.d) skips) c p

/-- **The scope of Appendix A.** "All MLP layers […] have `d_hidden ≥ d` hidden units"; all
attention layers have `H` heads of width `d_h`, where the paper has `H d_h = d` and it is enough
that `d_h ≤ d ≤ H d_h`; "let `d ≥ 2` and `d_in, d_out ≥ d`"; `ε > 0`; "some token attends to itself
and to another token. With rotary embeddings, at the standard angles, some token attends to itself
and to the two tokens before it. Without skips, every token attends to itself." -/
structure InScope (skips : Bool) : Prop where
  two_le : 2 ≤ N.d
  le_dIn : N.d ≤ N.dIn
  le_dOut : N.d ≤ N.dOut
  eps_pos : 0 < N.ε
  width_le : N.heads.width ≤ N.d
  le_width : N.d ≤ N.H * N.heads.width
  le_units : N.d ≤ N.dhid
  token : ∃ t, N.sees t t ∧ N.heads.SeesBefore N.sees t
  all_tokens : skips = false → ∀ t, N.sees t t

/-- **The number `K` of entries of the modulation of one timestep:** `d` for each of the scales,
numbered by `I`, and of the gates, numbered by `G`. -/
def K (I G : Type*) [Fintype I] [Fintype G] : ℕ := N.d * (Fintype.card I + Fintype.card G)

/-- **The layer symmetries:** those of the heads, "and `1` for a hidden unit of a SwiGLU or GeGLU
layer". -/
def sym : ℕ :=
  ∑ ℓ, if N.attn ℓ then N.H * N.heads.sym
    else match N.mlp with
      | .tanh => 0
      | .gelu => 0
      | .swiglu => N.dhid
      | .geglu => N.dhid

/-- **The number of weights:** `E`, for an attention layer the matrices `W_Q`, `W_K`, `W_V` and
`W_O` of `H` heads, for an MLP layer two or three rows of `d` numbers for each hidden unit, and `D`.
-/
def params : ℕ :=
  N.dIn * N.d + (∑ ℓ, if N.attn ℓ then 4 * (N.H * (N.d * N.heads.width))
    else match N.mlp with
      | .tanh => 2 * (N.d * N.dhid)
      | .gelu => 2 * (N.d * N.dhid)
      | .swiglu => 3 * (N.d * N.dhid)
      | .geglu => 3 * (N.d * N.dhid)) + N.d * N.dOut

end Design

/-! ### The general theorems apply -/

namespace Heads

/-- The rotation `𝓡` by one position, or the identity. -/
noncomputable def rot : (h : Heads) → Matrix h.Idx h.Idx ℝ
  | plain _ => (1 : Matrix (Fin _) (Fin _) ℝ)
  | rotary p => rotaryPow (standardAngle p) 1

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

end Heads

namespace Design

variable {L : ℕ} (N : Design L) {skips : Bool}

/-- Every layer has heads or hidden units, and enough of them. -/
private theorem InScope.kinds {N : Design L} (h : N.InScope skips) :
    AttentionOrMlp (Fin N.d) (fun ℓ => Fin (N.headsAt ℓ)) (fun _ => N.heads.Idx)
      fun ℓ => Fin (N.unitsAt ℓ) where
  width_head _ := by
    rw [N.heads.card_idx, Fintype.card_fin]
    exact h.width_le
  kind ℓ := by
    cases hℓ : N.attn ℓ with
    | true =>
      refine Or.inl ⟨?_, ?_⟩
      · rw [unitsAt, hℓ]
        exact Fin.isEmpty
      · rw [N.heads.card_idx, Fintype.card_fin, Fintype.card_fin, headsAt, hℓ]
        exact h.le_width
    | false =>
      refine Or.inr ⟨?_, ?_⟩
      · rw [headsAt, hℓ]
        exact Fin.isEmpty
      · rw [Fintype.card_fin, Fintype.card_fin, unitsAt, hℓ]
        exact h.le_units

/-- The heads have a positive width. -/
private theorem InScope.width_pos {N : Design L} (h : N.InScope skips) :
    0 < Fintype.card N.heads.Idx := by
  rw [N.heads.card_idx]
  by_contra h0
  have h1 := h.le_width
  have h2 := h.two_le
  have h3 : N.heads.width = 0 := by omega
  rw [h3, mul_zero] at h1
  omega

/-- The symmetries of all heads. -/
private theorem sum_heads : ∑ ℓ, Fintype.card (Fin (N.headsAt ℓ))
      * (Module.finrank ℝ (commutant N.heads.rot) + Fintype.card N.heads.Idx ^ 2)
    = ∑ ℓ, if N.attn ℓ then N.H * N.heads.sym else 0 := by
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [N.heads.finrank_commutant_rot, Fintype.card_fin, headsAt]
  split_ifs
  · rfl
  · exact Nat.zero_mul _

/-- The hidden units of all layers. -/
private theorem sum_units : ∑ ℓ, Fintype.card (Fin (N.unitsAt ℓ))
    = ∑ ℓ, if N.attn ℓ then 0 else N.dhid :=
  Finset.sum_congr rfl fun _ _ => Fintype.card_fin _

/-- **The number of weights** of the network without conditioning. -/
theorem finrank_params :
    Module.finrank ℝ (Params N.arch (Fin N.dIn) (Fin N.dOut)) = N.params := by
  obtain ⟨attn, heads, mlp, T, d, H, dhid, dIn, dOut, ε, sees⟩ := N
  have hidx := heads.card_idx
  -- the read and the write of layer `ℓ`, for a layer with `k` columns per hidden unit
  have key : ∀ k ℓ, d * (Fintype.card (Fin (if attn ℓ then H else 0))
        * (Fintype.card heads.Idx + (Fintype.card heads.Idx + Fintype.card heads.Idx))
          + k * Fintype.card (Fin (if attn ℓ then 0 else dhid)))
      + (Fintype.card (Fin (if attn ℓ then H else 0)) * Fintype.card heads.Idx
          + Fintype.card (Fin (if attn ℓ then 0 else dhid))) * d
      = if attn ℓ then 4 * (H * (d * heads.width)) else (k + 1) * (d * dhid) := by
    intro k ℓ
    rw [hidx, Fintype.card_fin, Fintype.card_fin]
    cases attn ℓ
    · simp only [Bool.false_eq_true, ite_false]
      ring
    · simp only [ite_true]
      ring
  rw [Skips.finrank_params, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, params]
  rw [add_assoc (dIn * d), ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  cases mlp with
  | tanh =>
    refine Eq.trans ?_ (key 1 ℓ)
    show d * Fintype.card ((Fin _ × (heads.Idx ⊕ (heads.Idx ⊕ heads.Idx))) ⊕ Fin _)
      + Fintype.card ((Fin _ × heads.Idx) ⊕ Fin _) * d = _
    simp only [Fintype.card_sum, Fintype.card_prod, one_mul]
    rfl
  | gelu =>
    refine Eq.trans ?_ (key 1 ℓ)
    show d * Fintype.card ((Fin _ × (heads.Idx ⊕ (heads.Idx ⊕ heads.Idx))) ⊕ Fin _)
      + Fintype.card ((Fin _ × heads.Idx) ⊕ Fin _) * d = _
    simp only [Fintype.card_sum, Fintype.card_prod, one_mul]
    rfl
  | swiglu =>
    refine Eq.trans ?_ (key 2 ℓ)
    show d * Fintype.card ((Fin _ × (heads.Idx ⊕ (heads.Idx ⊕ heads.Idx))) ⊕ (Fin _ ⊕ Fin _))
      + Fintype.card ((Fin _ × heads.Idx) ⊕ Fin _) * d = _
    simp only [Fintype.card_sum, Fintype.card_prod, two_mul]
    rfl
  | geglu =>
    refine Eq.trans ?_ (key 2 ℓ)
    show d * Fintype.card ((Fin _ × (heads.Idx ⊕ (heads.Idx ⊕ heads.Idx))) ⊕ (Fin _ ⊕ Fin _))
      + Fintype.card ((Fin _ × heads.Idx) ⊕ Fin _) * d = _
    simp only [Fintype.card_sum, Fintype.card_prod, two_mul]
    rfl

/-- **The number of parameters at `S` timesteps:** "`Params` then counts the weights and `S · K`
further numbers." -/
theorem finrank_modParams {I G : Type*} [Fintype I] [Fintype G] (S : ℕ) :
    Module.finrank ℝ (ModParams N.arch I G S (Fin N.dIn) (Fin N.dOut))
      = N.params + S * N.K I G := by
  rw [Diffusion.finrank_modParams, N.finrank_params, Fintype.card_fin, K]

/-- The layer symmetries of the general theorems, for layers without gates. -/
private theorem sym_mlp (h : N.mlp = .tanh ∨ N.mlp = .gelu) :
    ∑ ℓ, Fintype.card (Fin (N.headsAt ℓ))
      * (Module.finrank ℝ (commutant N.heads.rot) + Fintype.card N.heads.Idx ^ 2) = N.sym := by
  rw [sum_heads, sym]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rcases h with h | h <;> rw [h]

/-- The layer symmetries of the general theorems, for gated layers. -/
private theorem sym_gated (h : N.mlp = .swiglu ∨ N.mlp = .geglu) :
    ∑ ℓ, Fintype.card (Fin (N.headsAt ℓ))
        * (Module.finrank ℝ (commutant N.heads.rot) + Fintype.card N.heads.Idx ^ 2)
      + ∑ ℓ, Fintype.card (Fin (N.unitsAt ℓ)) = N.sym := by
  rw [sum_heads, sum_units, sym, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rcases h with h | h <;> rw [h] <;> cases N.attn ℓ <;> simp

/-- **The networks in the scope are admissible** for the general theorems, with the layer symmetries
of the paper. -/
theorem exists_admissible (hN : N.InScope skips) :
    ∃ D : Admissible N.arch (Fin N.dIn) (Fin N.dOut) skips, D.symCount = N.sym := by
  have hd : 2 ≤ Fintype.card (Fin N.d) := by rw [Fintype.card_fin]; exact hN.two_le
  have hIn : Fintype.card (Fin N.d) ≤ Fintype.card (Fin N.dIn) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hN.le_dIn
  have hOut : Fintype.card (Fin N.d) ≤ Fintype.card (Fin N.dOut) := by
    rw [Fintype.card_fin, Fintype.card_fin]; exact hN.le_dOut
  obtain ⟨t, ht, hb⟩ := hN.token
  obtain ⟨s₁, s₂, hker⟩ := N.heads.exists_kernelAt (L := L) hb
  have hk := hN.kinds
  have hw := hN.width_pos
  have he := hN.eps_pos
  have ha := hN.all_tokens
  have h1 := N.sym_mlp
  have h2 := N.sym_gated
  clear hN
  obtain ⟨attn, heads, mlp, T, d, H, dhid, dIn, dOut, ε, sees⟩ := N
  cases mlp with
  | tanh =>
    exact ⟨Admissible.mlp _ he (Or.inl rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker,
      (symCount_mlp _ he (Or.inl rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker).trans
        (h1 (Or.inl rfl))⟩
  | gelu =>
    exact ⟨Admissible.mlp _ he (Or.inr rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker,
      (symCount_mlp _ he (Or.inr rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker).trans
        (h1 (Or.inr rfl))⟩
  | swiglu =>
    exact ⟨Admissible.gated _ he (Or.inl rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker,
      (symCount_gated _ he (Or.inl rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker).trans
        (h2 (Or.inl rfl))⟩
  | geglu =>
    exact ⟨Admissible.gated _ he (Or.inr rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker,
      (symCount_gated _ he (Or.inr rfl) skips hd hIn hOut hk (fun _ => hw) ht ha hker).trans
        (h2 (Or.inr rfl))⟩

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
    (μ : Measure (ModParams N.arch I G S (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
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
    (μ : Measure (ModParams N.arch I G 1 (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.fam skips c) p + (N.K I G + N.sym
        + (if skips then 1 else L + 1) * (N.d * (N.d - 1) / 2)) = N.params + N.K I G := by
  obtain ⟨D, hD⟩ := N.exists_admissible hN
  have h := D.ae_funDimOn_one c μ
  rw [N.finrank_modParams, N.K_eq I G, hD, one_mul] at h
  filter_upwards [h] with p hp
  rw [Fintype.card_fin, basisDim] at hp
  rw [← hp]
  show funDimOn (modFam N.arch (stream L (Fin N.d) skips) c) p + _ = _
  ring

/-! ### Corollary 3 -/

/-- The scope without skips contains the one with skips. -/
theorem InScope.residual {N : Design L} (h : N.InScope false) : N.InScope true :=
  { h with all_tokens := fun h' => absurd h' (by decide) }

/-- **Corollary 3 (What the skips add), one timestep:** "skips raise the functional dimension by
`L d (d - 1)/2` at one timestep". The two networks have the same parameters. -/
theorem corollary3_one (hN : N.InScope false) {I G : Type*} [Fintype I] [Fintype G]
    (c : Sharing L I G)
    (μ : Measure (ModParams N.arch I G 1 (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (N.fam true c) p
      = funDimOn (N.fam false c) p + L * (N.d * (N.d - 1) / 2) := by
  filter_upwards [N.theorem2_one hN c μ, N.theorem2_one hN.residual c μ] with p h0 h1
  simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, add_one_mul] at h0 h1
  omega

/-- **Corollary 3, two or more timesteps:** skips "leave it unchanged at two or more". -/
theorem corollary3_two (hN : N.InScope false) {I G : Type*} [Fintype I] [Fintype G]
    (c : Sharing L I G) (hc : c.Enough false) {S : ℕ} (hS : 2 ≤ S)
    (μ : Measure (ModParams N.arch I G S (Fin N.dIn) (Fin N.dOut))) [μ.IsAddHaarMeasure] :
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
    (μ₂ : Measure (ModParams N.arch I G 2 (Fin N.dIn) (Fin N.dOut))) [μ₂.IsAddHaarMeasure]
    (μ₁ : Measure (ModParams N.arch I G 1 (Fin N.dIn) (Fin N.dOut))) [μ₁.IsAddHaarMeasure] :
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
    (p : Params N.arch (Fin N.dIn) (Fin N.dOut) × W) :
    Z × Matrix (Fin N.T) (Fin N.dIn) ℝ → Matrix (Fin N.T) (Fin N.dOut) ℝ :=
  compFam N.arch (stream L (Fin N.d) skips) c mod p

/-- **The number of weights of the timestep pathway (12):** with `R` frequencies in `τ`, `m` hidden
numbers and `d_c` outputs, `A` has `2 R m` entries, `a` has `m`, `B` has `m d_c`, `b` has `d_c`, `M`
has `d_c K` and `m` has `K`. -/
def _root_.Diffusion.pathwayParams (R m dc K : ℕ) : ℕ :=
  (2 * R * m + m) + (m * dc + dc) + (dc * K + K)

/-- The same without biases, for `A`, `B` and the matrices `M` and `M'`. -/
def _root_.Diffusion.pathwayParamsQwen (R m dc K : ℕ) : ℕ := (2 * R * m + m * dc) + dc * K

variable {I G : Type*} [Fintype I] [Fintype G] {R m dc : ℕ}

/-- The number of parameters of the network with the modulation (12). -/
theorem finrank_adaWts : Module.finrank ℝ (Params N.arch (Fin N.dIn) (Fin N.dOut)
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
theorem finrank_qwenWts : Module.finrank ℝ (Params N.arch (Fin N.dIn) (Fin N.dOut)
    × QwenWts (Fin R) (Fin m) (Fin dc) I G (Fin N.d))
      = N.params + pathwayParamsQwen R m dc (N.K I G) := by
  have h1 : Module.finrank ℝ (Modulation I G (Fin N.d)) = N.K I G := by
    rw [finrank_modulation, Fintype.card_fin, K]
  rw [Module.finrank_prod, N.finrank_params, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, h1]
  simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, pathwayParamsQwen]
  ring

/-- **Theorem 4 (Computed modulation), (i), for the modulation (12).** "Let the modulation in
Theorem 2 be computed by (12) with `2 ≤ d_c ≤ K`, and let `Params` count the weights of the pathway
in its place. At all timesteps of an interval, with and without skips and for almost all weights,
the functional dimension is `Params - K - layer symmetries`." The timesteps are those of any set `J`
that contains an interval. The frequencies `ω` are positive and different. -/
theorem theorem4_one (hN : N.InScope skips) (c : Sharing L I G) (hc : c.Enough skips) (hR : 0 < R)
    (hm : 0 < m) {ω : Fin R → ℝ} (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω) (h2 : 2 ≤ dc)
    (hdc : dc ≤ N.K I G) {J : Set ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hJ : Set.Ioo t₀ t₁ ⊆ J)
    (μ : Measure (Params N.arch (Fin N.dIn) (Fin N.dOut)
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
    (hJ : Set.Ioo t₀ t₁ ⊆ J) (μ : Measure (Params N.arch (Fin N.dIn) (Fin N.dOut)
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

/-- **Theorem 4 (ii), for the modulation (12).** "At `S` given timesteps with different `τ(t)`, `2 ≤
S ≤ d_c`, it is that of Theorem 2 for free modulations: of all the weights of the pathway, `(S - 1)
K` count." -/
theorem theorem4_two (hN : N.InScope skips) (c : Sharing L I G) (hc : c.Enough skips) (hR : 0 < R)
    (hm : 0 < m) (ω : Fin R → ℝ) {S : ℕ} (hS : 2 ≤ S) (hSdc : S ≤ dc) {t : Fin S → ℝ}
    (ht : Function.Injective fun j => timeEmb ω (t j))
    (μ : Measure (Params N.arch (Fin N.dIn) (Fin N.dOut)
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
    (μ : Measure (Params N.arch (Fin N.dIn) (Fin N.dOut)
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

end Design

end Diffusion
