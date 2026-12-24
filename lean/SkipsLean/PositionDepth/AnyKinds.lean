import SkipsLean.PositionDepth.MixedSpec
import SkipsLean.Activations.ReLU
import Mathlib.Algebra.Order.Positive.Field

/-!
# Networks that mix every kind of block of the dimension paper, and the symmetries inside a block

Paper (dimension paper), Table 1: "'Analytic' blocks are attention, `tanh`, GELU, SwiGLU and GeGLU
blocks. 'Any' block is one of these, or a ReLU, ReLU² or ReGLU block." `PosBlockSpec`
(`PositionDepth/MixedSpec.lean`) has the analytic blocks; `AnyBlockSpec` has all kinds, and
`Arch.ofAnyBlocks` is the network with a given list of blocks, of any kinds and widths in any order.

Appendix B, "The symmetries inside the blocks": with the read column `c_i` of hidden unit `i`, or
its gate column in a gated block, its value column `e_i` and its write row `a_i`,

* ReLU: `(c_i, a_i) ↦ (λ c_i, a_i / λ)`, `λ > 0`; ReLU²: `(λ c_i, a_i / λ²)`, `λ > 0`;
* SwiGLU, GeGLU, ReGLU: `(e_i, a_i) ↦ (e_i / λ, λ a_i)`, `λ ≠ 0`; ReGLU in addition:
  `(c_i, a_i) ↦ (λ c_i, a_i / λ)`, `λ > 0`;
* attention: `(W_{Q,i}, W_{K,i}) ↦ (W_{Q,i} K, W_{K,i} K^{-⊤})` and
  `(W_{V,i}, W_{O,i}) ↦ (W_{V,i} K', K'^{-1} W_{O,i})`, `K, K' ∈ GL(d_h)`.

`AnyBlockSpec.Inside` is this group for one block, with what its elements do to the read
(`Inside.read`) and to the write (`Inside.write`). With a position kernel it holds every `K ∈
GL(d_h)`, and those that commute with the matrix `R` of the kernel preserve the scores
(`Inside.Allowed`, under `Commutes`); without a kernel `R = 1`, and this is no condition.
`Params.act` applies changes of basis at the hidden states and symmetries inside the blocks
together. The upper bound of Theorem 4.3 for these networks is in
`PositionDepth/AnyKindsUpper.lean`, Lemma B.1 in `PositionDepth/AnyKindsFree.lean`; that these maps
preserve the function is in `PositionDepth/AnyKindsAction.lean`.
-/

namespace Skips

open Matrix

universe u

/-! ### Blocks of any kind -/

/-- The kind of a block and its widths: an attention, `tanh`, GELU, SwiGLU or GeGLU block, or
hidden units with ReLU, ReLU² or ReGLU. -/
inductive AnyBlockSpec (T : Type u) : Type (max u 1)
  | analytic (s : PosBlockSpec T) : AnyBlockSpec T
  | relu (hid : Type) [Fintype hid] : AnyBlockSpec T
  | reluSq (hid : Type) [Fintype hid] : AnyBlockSpec T
  | reglu (hid : Type) [Fintype hid] : AnyBlockSpec T

namespace AnyBlockSpec

variable {T : Type u}

/-- The columns of the read. -/
def r : AnyBlockSpec T → Type
  | analytic s => s.r
  | relu hid => hid
  | reluSq hid => hid
  | reglu hid => hid ⊕ hid

/-- The rows of the write. -/
def w : AnyBlockSpec T → Type
  | analytic s => s.w
  | relu hid => hid
  | reluSq hid => hid
  | reglu hid => hid

instance : (s : AnyBlockSpec T) → Fintype s.r
  | analytic s => inferInstanceAs (Fintype s.r)
  | relu hid => inferInstanceAs (Fintype hid)
  | reluSq hid => inferInstanceAs (Fintype hid)
  | reglu hid => inferInstanceAs (Fintype (hid ⊕ hid))

instance : (s : AnyBlockSpec T) → Fintype s.w
  | analytic s => inferInstanceAs (Fintype s.w)
  | relu hid => inferInstanceAs (Fintype hid)
  | reluSq hid => inferInstanceAs (Fintype hid)
  | reglu hid => inferInstanceAs (Fintype hid)

/-- The fixed map of the block. -/
noncomputable def f [Fintype T] : (s : AnyBlockSpec T) → Matrix T s.r ℝ → Matrix T s.w ℝ
  | analytic s, M => s.f M
  | relu hid, M => Matrix.of fun t (i : hid) => Skips.relu (M t i)
  | reluSq hid, M => Matrix.of fun t (i : hid) => Skips.reluSq (M t i)
  | reglu hid, M => Matrix.of fun t (i : hid) => Skips.relu (M t (Sum.inl i)) * M t (Sum.inr i)

/-- The dimension of the symmetries inside the block, `s` in the paper: `d_hidden` for ReLU, ReLU²,
SwiGLU and GeGLU, `2 d_hidden` for ReGLU, `2 H d_h²` for attention without a position kernel (`r_R
+ d_h²` for each head in general, with `r_R` the dimension of the space of the matrices that
commute with `R`), `0` for `tanh` and GELU. -/
noncomputable def sym : AnyBlockSpec T → ℕ
  | analytic s => s.sym
  | relu hid => Fintype.card hid
  | reluSq hid => Fintype.card hid
  | reglu hid => 2 * Fintype.card hid

/-- The block is wide enough: heads of width at most `d` and of total width at least `d`, or at
least `d` hidden units. -/
def Wide (d : Type*) [Fintype d] : AnyBlockSpec T → Prop
  | analytic s => s.Wide d
  | relu hid => Fintype.card d ≤ Fintype.card hid
  | reluSq hid => Fintype.card d ≤ Fintype.card hid
  | reglu hid => Fintype.card d ≤ Fintype.card hid

/-- The condition on the position kernel of an attention block: every matrix that commutes with `R`
commutes with the kernel `K(t, s)` at every pair of tokens that the mask allows, so that it
preserves the scores. No condition on an MLP block, nor on an attention block without a kernel. -/
def Commutes : AnyBlockSpec T → Prop
  | analytic s => s.Commutes
  | _ => True

end AnyBlockSpec

/-- **A network with the blocks `κ 0, …, κ (L - 1)`,** of any kinds and widths. -/
noncomputable abbrev Arch.ofAnyBlocks {T : Type u} {d : Type*} {L : ℕ} [Fintype T]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (κ : Fin L → AnyBlockSpec T) : Arch T d L where
  r ℓ := (κ ℓ).r
  w ℓ := (κ ℓ).w
  f ℓ := (κ ℓ).f
  χ := χ

/-! ### The symmetries inside a block -/

/-- The symmetries inside an analytic block: the matrices `K_i`, `K'_i` of the heads, the numbers
`λ_i ≠ 0` of the hidden units of a gated block; none but the identity for `tanh` and GELU. -/
def PosBlockSpec.Inside {T : Type u} : PosBlockSpec T → Type
  | @attention _ _ _ H dh _ _ _ _ _ _ => (H → GL dh ℝ) × (H → GL dh ℝ)
  | tanh _ => Unit
  | gelu _ => Unit
  | swiglu hid => hid → ℝˣ
  | geglu hid => hid → ℝˣ

/-- **The group of the symmetries inside a block:** for ReLU and ReLU² the numbers `λ_i > 0`, for
ReGLU the numbers `μ_i ≠ 0` of the values and `λ_i > 0` of the gates. For an attention block with a
position kernel the symmetries are the elements with `Allowed`. -/
def AnyBlockSpec.Inside {T : Type u} : AnyBlockSpec T → Type
  | analytic s => s.Inside
  | relu hid => hid → {c : ℝ // 0 < c}
  | reluSq hid => hid → {c : ℝ // 0 < c}
  | reglu hid => (hid → ℝˣ) × (hid → {c : ℝ // 0 < c})

noncomputable instance {T : Type u} : (s : PosBlockSpec T) → Group s.Inside
  | @PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ _ =>
      inferInstanceAs (Group ((H → GL dh ℝ) × (H → GL dh ℝ)))
  | PosBlockSpec.tanh _ => inferInstanceAs (Group Unit)
  | PosBlockSpec.gelu _ => inferInstanceAs (Group Unit)
  | PosBlockSpec.swiglu hid => inferInstanceAs (Group (hid → ℝˣ))
  | PosBlockSpec.geglu hid => inferInstanceAs (Group (hid → ℝˣ))

noncomputable instance {T : Type u} : (s : AnyBlockSpec T) → Group s.Inside
  | AnyBlockSpec.analytic s => inferInstanceAs (Group s.Inside)
  | AnyBlockSpec.relu hid => inferInstanceAs (Group (hid → {c : ℝ // 0 < c}))
  | AnyBlockSpec.reluSq hid => inferInstanceAs (Group (hid → {c : ℝ // 0 < c}))
  | AnyBlockSpec.reglu hid => inferInstanceAs (Group ((hid → ℝˣ) × (hid → {c : ℝ // 0 < c})))

/-- What a symmetry inside an analytic block does to the read: `W_{Q,i} K_i`, `W_{K,i} K_i^{-⊤}`,
`W_{V,i} K'_i` for head `i`; `e_i / λ_i` for the value column of a gated block. -/
noncomputable def PosBlockSpec.Inside.read {T : Type u} {d : Type*} :
    {s : PosBlockSpec T} → s.Inside → Matrix d s.r ℝ → Matrix d s.r ℝ
  | @PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ _, g, R =>
      Matrix.of fun a (p : H × (dh ⊕ (dh ⊕ dh))) =>
        match p.2 with
        | Sum.inl k => ∑ k', R a (p.1, Sum.inl k') * (g.1 p.1 : Matrix dh dh ℝ) k' k
        | Sum.inr (Sum.inl k) => ∑ k', R a (p.1, Sum.inr (Sum.inl k'))
            * (((g.1 p.1)⁻¹ : GL dh ℝ) : Matrix dh dh ℝ) k k'
        | Sum.inr (Sum.inr k) => ∑ k', R a (p.1, Sum.inr (Sum.inr k'))
            * (g.2 p.1 : Matrix dh dh ℝ) k' k
  | PosBlockSpec.tanh _, _, R => R
  | PosBlockSpec.gelu _, _, R => R
  | PosBlockSpec.swiglu hid, g, R => Matrix.of fun a (j : hid ⊕ hid) =>
      Sum.elim (fun i => R a (Sum.inl i)) (fun i => R a (Sum.inr i) / (g i : ℝ)) j
  | PosBlockSpec.geglu hid, g, R => Matrix.of fun a (j : hid ⊕ hid) =>
      Sum.elim (fun i => R a (Sum.inl i)) (fun i => R a (Sum.inr i) / (g i : ℝ)) j

/-- What a symmetry inside an analytic block does to the write: `K'_i^{-1} W_{O,i}` for head `i`,
`λ_i a_i` for hidden unit `i` of a gated block. -/
noncomputable def PosBlockSpec.Inside.write {T : Type u} {d : Type*} :
    {s : PosBlockSpec T} → s.Inside → Matrix s.w d ℝ → Matrix s.w d ℝ
  | @PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ _, g, W => Matrix.of fun (p : H × dh) a =>
      ∑ k', (((g.2 p.1)⁻¹ : GL dh ℝ) : Matrix dh dh ℝ) p.2 k' * W (p.1, k') a
  | PosBlockSpec.tanh _, _, W => W
  | PosBlockSpec.gelu _, _, W => W
  | PosBlockSpec.swiglu hid, g, W => Matrix.of fun (i : hid) a => (g i : ℝ) * W i a
  | PosBlockSpec.geglu hid, g, W => Matrix.of fun (i : hid) a => (g i : ℝ) * W i a

/-- What a symmetry inside a block does to the read: `λ_i c_i` for hidden unit `i` of a ReLU or
ReLU² block, `λ_i c_i` for the gate and `e_i / μ_i` for the value of a ReGLU block. -/
noncomputable def AnyBlockSpec.Inside.read {T : Type u} {d : Type*} :
    {s : AnyBlockSpec T} → s.Inside → Matrix d s.r ℝ → Matrix d s.r ℝ
  | AnyBlockSpec.analytic _, g, R => PosBlockSpec.Inside.read g R
  | AnyBlockSpec.relu hid, g, R => Matrix.of fun a (i : hid) => (g i : ℝ) * R a i
  | AnyBlockSpec.reluSq hid, g, R => Matrix.of fun a (i : hid) => (g i : ℝ) * R a i
  | AnyBlockSpec.reglu hid, g, R => Matrix.of fun a (j : hid ⊕ hid) =>
      Sum.elim (fun i => (g.2 i : ℝ) * R a (Sum.inl i)) (fun i => R a (Sum.inr i) / (g.1 i : ℝ)) j

/-- What a symmetry inside a block does to the write: `a_i / λ_i` for ReLU, `a_i / λ_i²` for ReLU²,
`μ_i a_i / λ_i` for ReGLU. -/
noncomputable def AnyBlockSpec.Inside.write {T : Type u} {d : Type*} :
    {s : AnyBlockSpec T} → s.Inside → Matrix s.w d ℝ → Matrix s.w d ℝ
  | AnyBlockSpec.analytic _, g, W => PosBlockSpec.Inside.write g W
  | AnyBlockSpec.relu hid, g, W => Matrix.of fun (i : hid) a => W i a / (g i : ℝ)
  | AnyBlockSpec.reluSq hid, g, W => Matrix.of fun (i : hid) a => W i a / (g i : ℝ) ^ 2
  | AnyBlockSpec.reglu hid, g, W => Matrix.of fun (i : hid) a =>
      (g.1 i : ℝ) * W i a / (g.2 i : ℝ)

/-- In an attention block the matrices `K_i` commute with the matrix `R` of the position kernel. No
condition without a kernel, where `R = 1`, and none on an MLP block. -/
def AnyBlockSpec.Inside.Allowed {T : Type u} : {s : AnyBlockSpec T} → s.Inside → Prop
  | AnyBlockSpec.analytic (@PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ R), g =>
      ∀ i : H, ((g : (H → GL dh ℝ) × (H → GL dh ℝ)).1 i : Matrix dh dh ℝ) * R
        = R * ((g : (H → GL dh ℝ) × (H → GL dh ℝ)).1 i : Matrix dh dh ℝ)
  | _, _ => True

/-- **Changes of basis at the hidden states and symmetries inside the blocks together:** the
embedding becomes `E G_0`, the read of block `ℓ` becomes `K_{ℓ-1}⁻¹ (g_ℓ · W_read)`, the write
`(g_ℓ · W_write) G_ℓ`, and the readout `K_L⁻¹ D`. Without normalization `K = G`, and under
pre-RMSNorm with `ε > 0` `K = G` is orthogonal; for `ε = 0`, `G_ℓ = c_ℓ K_ℓ` with `c_ℓ > 0` and
`K_ℓ` orthogonal. -/
noncomputable def Params.act {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d]
    [DecidableEq d] {χ : Matrix T d ℝ → Matrix T d ℝ} {κ : Fin L → AnyBlockSpec T}
    (θ : Params (Arch.ofAnyBlocks χ κ) dIn dOut) (G K : Fin (L + 1) → GL d ℝ)
    (g : ∀ ℓ, (κ ℓ).Inside) : Params (Arch.ofAnyBlocks χ κ) dIn dOut where
  E := θ.E * (G 0 : Matrix d d ℝ)
  read ℓ := (↑(K ℓ.castSucc)⁻¹ : Matrix d d ℝ) * (g ℓ).read (θ.read ℓ)
  write ℓ := (g ℓ).write (θ.write ℓ) * (G ℓ.succ : Matrix d d ℝ)
  D := (↑(K (Fin.last L))⁻¹ : Matrix d d ℝ) * θ.D

end Skips
