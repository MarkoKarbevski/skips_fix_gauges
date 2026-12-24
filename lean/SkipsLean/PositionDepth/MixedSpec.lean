import SkipsLean.PositionDepth.Theorem

/-!
# Networks that mix all kinds of block, with masks, position biases and rotary embeddings

Paper (dimension paper), Appendix D, "Attention blocks": "We include position biases and rotary
embeddings. Token `t` attends to the tokens that a fixed mask allows. At the input `n` of the block,
head `i` gives token `s` the score `(n_t W_{Q,i} 𝓡^{t-s} W_{K,i}^⊤ n_s^⊤) / √d_h + b_i(t, s)`, with
fixed numbers `b_i(t, s)` and a fixed invertible `d_h × d_h` matrix `𝓡`." And Theorem D.1 (Any
depth, in general): "networks without bias vectors whose blocks are, in any order, `tanh`, GELU,
SwiGLU and GeGLU blocks with at least `d_model` hidden units, and attention blocks with heads of
width `d_h ≤ d_model` and total width `H d_h ≥ d_model`. In every attention block let every token
attend to itself, and let some token attend to another one, or to the two tokens before it if
`𝓡 ≠ I`."

This file has the definitions: a network is given by a list of block specifications
(`PosBlockSpec`, `Arch.ofPosBlocks`). Every attention block has its own mask, its own kernel
`K(t, s)` in the place of `𝓡^{t-s}`, and its own bias; `EqualRows/MixedKinds.lean` has the networks
with one mask, the kernel `1` and no bias. `kernelAt_zpow` shows that the kernel `𝓡^{t-s}` of the
paper satisfies the conditions, for every invertible `𝓡`. The upper bounds are in
`PositionDepth/MixedUpper.lean`, the values in `PositionDepth/MixedTheorem.lean`.
-/

namespace Skips

open Matrix

universe u

/-- The kind of a block and its widths: an attention block with the mask `sees`, `H` heads of width
`d_h`, the position kernel `K`, the position bias `b` and the matrix `R` (`K(t, s)` is `R^{t-s}` in
the paper), or hidden units. -/
inductive PosBlockSpec (T : Type u) : Type (max u 1)
  | attention (sees : T → T → Prop) [DecidableRel sees] (H dh : Type) [Fintype H] [Fintype dh]
      [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (R : Matrix dh dh ℝ) :
      PosBlockSpec T
  | tanh (hid : Type) [Fintype hid] : PosBlockSpec T
  | gelu (hid : Type) [Fintype hid] : PosBlockSpec T
  | swiglu (hid : Type) [Fintype hid] : PosBlockSpec T
  | geglu (hid : Type) [Fintype hid] : PosBlockSpec T

namespace PosBlockSpec

variable {T : Type u}

/-- The columns of the read. -/
def r : PosBlockSpec T → Type
  | attention _ H dh _ _ _ => H × (dh ⊕ (dh ⊕ dh))
  | tanh hid => hid
  | gelu hid => hid
  | swiglu hid => hid ⊕ hid
  | geglu hid => hid ⊕ hid

/-- The rows of the write. -/
def w : PosBlockSpec T → Type
  | attention _ H dh _ _ _ => H × dh
  | tanh hid => hid
  | gelu hid => hid
  | swiglu hid => hid
  | geglu hid => hid

instance : (s : PosBlockSpec T) → Fintype s.r
  | attention _ H dh _ _ _ => inferInstanceAs (Fintype (H × (dh ⊕ (dh ⊕ dh))))
  | tanh hid => inferInstanceAs (Fintype hid)
  | gelu hid => inferInstanceAs (Fintype hid)
  | swiglu hid => inferInstanceAs (Fintype (hid ⊕ hid))
  | geglu hid => inferInstanceAs (Fintype (hid ⊕ hid))

instance : (s : PosBlockSpec T) → Fintype s.w
  | attention _ H dh _ _ _ => inferInstanceAs (Fintype (H × dh))
  | tanh hid => inferInstanceAs (Fintype hid)
  | gelu hid => inferInstanceAs (Fintype hid)
  | swiglu hid => inferInstanceAs (Fintype hid)
  | geglu hid => inferInstanceAs (Fintype hid)

/-- The fixed map of the block, as in `Arch.attentionPos`, `Arch.mlp` and `Arch.gated`. -/
noncomputable def f [Fintype T] : (s : PosBlockSpec T) → Matrix T s.r ℝ → Matrix T s.w ℝ
  | attention sees H dh K b _, M => Matrix.of fun t (p : H × dh) =>
      ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
          * (∑ j, ∑ j', M t' (p.1, Sum.inl j) * K t' s' j j' * M s' (p.1, Sum.inr (Sum.inl j')))
          + b p.1 t' s') t s
        * M s (p.1, Sum.inr (Sum.inr p.2))
  | tanh hid, M => Matrix.of fun t (i : hid) => Real.tanh (M t i)
  | gelu hid, M => Matrix.of fun t (i : hid) => Skips.gelu (M t i)
  | swiglu hid, M => Matrix.of fun t (i : hid) => silu (M t (Sum.inl i)) * M t (Sum.inr i)
  | geglu hid, M => Matrix.of fun t (i : hid) => Skips.gelu (M t (Sum.inl i)) * M t (Sum.inr i)

/-- The dimension of the symmetries inside the block: `r_R + d_h²` for each head, with `r_R` the
dimension of the matrices that commute with `R`; one for each hidden unit of a gated block. -/
noncomputable def sym : PosBlockSpec T → ℕ
  | attention _ H dh _ _ R =>
      Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)
  | tanh _ => 0
  | gelu _ => 0
  | swiglu hid => Fintype.card hid
  | geglu hid => Fintype.card hid

/-- The block is wide enough: heads of width at most `d` and of total width at least `d`, or at
least `d` hidden units. -/
def Wide (d : Type*) [Fintype d] : PosBlockSpec T → Prop
  | attention _ H dh _ _ _ => Fintype.card dh ≤ Fintype.card d ∧
      Fintype.card d ≤ Fintype.card H * Fintype.card dh
  | tanh hid => Fintype.card d ≤ Fintype.card hid
  | gelu hid => Fintype.card d ≤ Fintype.card hid
  | swiglu hid => Fintype.card d ≤ Fintype.card hid
  | geglu hid => Fintype.card d ≤ Fintype.card hid

/-- The matrices that commute with `R` commute with the kernel at every pair of tokens that the mask
allows, so that they are symmetries of the scores. No condition on an MLP block. -/
def Commutes : PosBlockSpec T → Prop
  | attention sees _ dh K _ R => ∀ Γ : Matrix dh dh ℝ, Γ * R = R * Γ →
      ∀ t s, sees t s → Γ * K t s = K t s * Γ
  | _ => True

/-- **The conditions on the tokens of an attention block:** every token attends to itself, and some
token `t` attends to two other tokens `s₁`, `s₂`, possibly the same one, at which the kernel is `R`
and `R²` (`KernelAt`). For `R = 1` some token attends to another one; for `K(t, s) = R^{t-s}` some
token attends to the two tokens before it (`kernelAt_zpow`). No condition on an MLP block, so
networks of MLP blocks are allowed on one token. -/
def Tokens : PosBlockSpec T → Prop
  | attention sees _ dh K _ R => (∀ t, sees t t) ∧
      ∃ t s₁ s₂, KernelAt (dh := fun _ : Fin 1 => dh) sees (fun _ => K) (fun _ => R) t s₁ s₂
  | _ => True

end PosBlockSpec

/-- **A network with the blocks `κ 0, …, κ (L - 1)`,** of any kinds and widths, each attention block
with its own mask, position kernel and position bias. -/
noncomputable abbrev Arch.ofPosBlocks {T : Type u} {d : Type*} {L : ℕ} [Fintype T]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (κ : Fin L → PosBlockSpec T) : Arch T d L where
  r ℓ := (κ ℓ).r
  w ℓ := (κ ℓ).w
  f ℓ := (κ ℓ).f
  χ := χ

/-- The conditions on the tokens contain the one of the upper bound. -/
theorem PosBlockSpec.Tokens.commutes {T : Type u} {s : PosBlockSpec T} (h : s.Tokens) :
    s.Commutes := by
  cases s with
  | attention sees H dh K b R =>
    obtain ⟨-, t, s₁, s₂, hK⟩ := h
    exact fun Γ hΓ t' s' hs => hK.comm 0 Γ hΓ t' s' hs
  | _ => trivial

/-- **The kernel of the paper satisfies the conditions:** `K(t, s) = R^{pos t - pos s}` with an
invertible matrix `R` and the positions `pos` of the tokens, at a token `t` that attends to the two
tokens `s₁`, `s₂` before it. For `R = 1` see `kernelAt_one`. -/
theorem kernelAt_zpow {T : Type u} {dh : Type} [Fintype dh] [DecidableEq dh]
    {sees : T → T → Prop} (R : Matrix dh dh ℝ) (hR : IsUnit R.det) (pos : T → ℤ) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    KernelAt (dh := fun _ : Fin 1 => dh) sees (fun _ t s => R ^ (pos t - pos s)) (fun _ => R)
      t s₁ s₂ where
  ne₁ := fun h => by rw [h] at h1; omega
  ne₂ := fun h => by rw [h] at h2; omega
  sees₁ := ht1
  sees₂ := ht2
  isUnit := fun _ => hR
  eq₁ := fun _ => by
    show R ^ (pos t - pos s₁) = R
    rw [show pos t - pos s₁ = 1 by omega, zpow_one]
  eq₂ := fun _ => by
    show R ^ (pos t - pos s₂) = R * R
    rw [show pos t - pos s₂ = ((2 : ℕ) : ℤ) by push_cast; omega, zpow_natCast, pow_two]
  ne_zero := by
    intro _ hne t' s' _ h0
    have : Nonempty dh := hne
    have h := hR.det_zpow (pos t' - pos s')
    have h0' : R ^ (pos t' - pos s') = 0 := h0
    rw [h0', Matrix.det_zero] at h
    exact not_isUnit_zero h
  comm := fun _ Γ hΓ t' s' _ => (Matrix.Commute.zpow_right hΓ (pos t' - pos s')).eq

end Skips
