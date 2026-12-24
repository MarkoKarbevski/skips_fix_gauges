import SkipsLean.EqualRows.Theorem
import SkipsLean.Dimension.AdmissibleInputsZero

/-!
# Skipless networks that mix all kinds of block

Paper (dimension paper), Theorem 5.2: "Let `d_in, d_out ≥ d_model ≥ 2`, and consider networks
without biases whose blocks are attention, tanh, GELU, SwiGLU and GeGLU blocks, in any order, the
MLP blocks with at least `d_model` hidden units. Without normalization, and under pre-RMSNorm with
`ε > 0` and with `ε = 0`, the functional dimension at generic parameters is `P − (L + 1) dim G −
s`". "Here `s` is the number of hidden units of the SwiGLU and GeGLU blocks plus `2 d_h²` for each
attention head."

`EqualRows/Theorem.lean` and `DepthMixed/Theorem.lean` have the theorem for networks whose MLP
blocks are all of one kind. Here every block has its own kind and its own widths: a network is given
by a list of block specifications (`BlockSpec`, `Arch.ofBlocks`). The steps of the proof are stated
block by block in the library (`IsAttentionBlock`, `IsMlpBlock`, `IsGatedBlock`, with `BlockData`
for the cases without normalization and `ε = 0`, and `HasBlockStep` for `ε > 0`), so they apply to
these networks.

* `ae_funDim_add_le_ofBlocks`, `…_rmsNorm`, `…_rmsNorm_zero`: the upper bounds.
* `ae_funDim_ofBlocks`, `…_rmsNorm`, `…_rmsNorm_zero`: the equality, when every token sees itself
  and some token sees another one. `PositionDepth/MixedTheorem.lean` has them with these conditions
  asked of attention blocks only, and with masks, position kernels and biases of their own.
* `ae_funDimAdm_ofBlocks_rmsNorm_zero`: for `ε = 0` the same value with the inputs at which the
  network is defined, the paper's functional dimension in this case.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

/-- The kind of a block and its widths: `H` heads of width `d_h`, or hidden units. -/
inductive BlockSpec : Type 1
  | attention (H dh : Type) [Fintype H] [Fintype dh] : BlockSpec
  | tanh (hid : Type) [Fintype hid] : BlockSpec
  | gelu (hid : Type) [Fintype hid] : BlockSpec
  | swiglu (hid : Type) [Fintype hid] : BlockSpec
  | geglu (hid : Type) [Fintype hid] : BlockSpec

namespace BlockSpec

/-- The columns of the read. -/
def r : BlockSpec → Type
  | attention H dh => H × (dh ⊕ (dh ⊕ dh))
  | tanh hid => hid
  | gelu hid => hid
  | swiglu hid => hid ⊕ hid
  | geglu hid => hid ⊕ hid

/-- The rows of the write. -/
def w : BlockSpec → Type
  | attention H dh => H × dh
  | tanh hid => hid
  | gelu hid => hid
  | swiglu hid => hid
  | geglu hid => hid

instance : (s : BlockSpec) → Fintype s.r
  | attention H dh => inferInstanceAs (Fintype (H × (dh ⊕ (dh ⊕ dh))))
  | tanh hid => inferInstanceAs (Fintype hid)
  | gelu hid => inferInstanceAs (Fintype hid)
  | swiglu hid => inferInstanceAs (Fintype (hid ⊕ hid))
  | geglu hid => inferInstanceAs (Fintype (hid ⊕ hid))

instance : (s : BlockSpec) → Fintype s.w
  | attention H dh => inferInstanceAs (Fintype (H × dh))
  | tanh hid => inferInstanceAs (Fintype hid)
  | gelu hid => inferInstanceAs (Fintype hid)
  | swiglu hid => inferInstanceAs (Fintype hid)
  | geglu hid => inferInstanceAs (Fintype hid)

/-- The fixed map of the block, as in `Arch.attention`, `Arch.mlp` and `Arch.gated`. -/
noncomputable def f {T : Type*} [Fintype T] (sees : T → T → Prop) [DecidableRel sees] :
    (s : BlockSpec) → Matrix T s.r ℝ → Matrix T s.w ℝ
  | attention H dh, M => Matrix.of fun t (p : H × dh) =>
      ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
          * ∑ k, M t' (p.1, Sum.inl k) * M s' (p.1, Sum.inr (Sum.inl k))) t s
        * M s (p.1, Sum.inr (Sum.inr p.2))
  | tanh hid, M => Matrix.of fun t (i : hid) => Real.tanh (M t i)
  | gelu hid, M => Matrix.of fun t (i : hid) => Skips.gelu (M t i)
  | swiglu hid, M => Matrix.of fun t (i : hid) => silu (M t (Sum.inl i)) * M t (Sum.inr i)
  | geglu hid, M => Matrix.of fun t (i : hid) => Skips.gelu (M t (Sum.inl i)) * M t (Sum.inr i)

/-- The dimension of the symmetries inside the block: `2 d_h²` for each head, one for each hidden
unit of a gated block. -/
def sym : BlockSpec → ℕ
  | attention H dh => 2 * (Fintype.card H * Fintype.card dh ^ 2)
  | tanh _ => 0
  | gelu _ => 0
  | swiglu hid => Fintype.card hid
  | geglu hid => Fintype.card hid

/-- The block is wide enough: heads of width at most `d` and of total width at least `d`, or at
least `d` hidden units. -/
def Wide (d : Type*) [Fintype d] : BlockSpec → Prop
  | attention H dh => Fintype.card dh ≤ Fintype.card d ∧
      Fintype.card d ≤ Fintype.card H * Fintype.card dh
  | tanh hid => Fintype.card d ≤ Fintype.card hid
  | gelu hid => Fintype.card d ≤ Fintype.card hid
  | swiglu hid => Fintype.card d ≤ Fintype.card hid
  | geglu hid => Fintype.card d ≤ Fintype.card hid

end BlockSpec

/-- **A network with the blocks `κ 0, …, κ (L - 1)`,** of any kinds and widths. -/
noncomputable abbrev Arch.ofBlocks {T d : Type*} {L : ℕ} [Fintype T] (sees : T → T → Prop)
    [DecidableRel sees] (χ : Matrix T d ℝ → Matrix T d ℝ) (κ : Fin L → BlockSpec) : Arch T d L where
  r ℓ := (κ ℓ).r
  w ℓ := (κ ℓ).w
  f ℓ := (κ ℓ).f sees
  χ := χ

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {κ : Fin L → BlockSpec}

/-! ### Helpers: the blocks of `Arch.ofBlocks`, kind by kind -/

/-- Helper: a wide block has a write with at least `d` rows. -/
private theorem card_le_w_mxk {d : Type*} [Fintype d] (s : BlockSpec) (h : s.Wide d) :
    Fintype.card d ≤ Fintype.card s.w := by
  cases s with
  | attention H dh =>
    have h1 : Fintype.card (BlockSpec.attention H dh).w = Fintype.card H * Fintype.card dh :=
      Fintype.card_prod H dh
    rw [h1]
    exact h.2
  | tanh hid => exact h
  | gelu hid => exact h
  | swiglu hid => exact h
  | geglu hid => exact h

/-- Helper: the map of every kind of block is real-analytic. -/
private theorem analyticOnNhd_f_mxk {T : Type*} [Fintype T] (sees : T → T → Prop)
    [DecidableRel sees] (s : BlockSpec) : AnalyticOnNhd ℝ (s.f sees) Set.univ := by
  -- the named architectures with one block, and with `d = Unit` (not used by the map of a block)
  cases s with
  | attention H dh =>
    exact analyticOnNhd_f_attention (d := Unit) sees id (fun _ : Fin 1 => H) (fun _ => dh) 0
  | tanh hid =>
    exact analyticOnNhd_f_mlp (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_tanh 0
  | gelu hid =>
    exact analyticOnNhd_f_mlp (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_gelu 0
  | swiglu hid =>
    exact analyticOnNhd_f_gated (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_silu 0
  | geglu hid =>
    exact analyticOnNhd_f_gated (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_gelu 0

/-- Helper: **the case distinction for the proof without normalization and for `ε = 0`:** a block of
any architecture that has the map of the specification `s` has a `BlockData` with `s.sym`
dimensions of symmetries. -/
private theorem nonempty_blockData_mxk [Nonempty T] (A : Arch T d L) (k : Fin L) (s : BlockSpec)
    (er : A.r k ≃ s.r) (ew : A.w k ≃ s.w)
    (hf : ∀ M t p, A.f k M t p = s.f sees (M.submatrix id er.symm) t (ew p))
    (z : Bool) (hs : s.Wide d) (hd : 2 ≤ Fintype.card d)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (h21 : sees t₂ t₁)
    (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ)) (hO : O ∈ nhds (rowsEq T v')) :
    Nonempty (BlockData A k z (symDim z d + s.sym) O) := by
  cases s with
  | attention H dh =>
    exact nonempty_blockData_attention z sees hrefl t₁ t₂ h12 h21 H dh ⟨er, ew, hf⟩ hd hs.1 hs.2
      v' hv' O hO
  | tanh hid => exact nonempty_blockData_tanh z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | gelu hid => exact nonempty_blockData_gelu z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | swiglu hid => exact nonempty_blockData_swiglu z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | geglu hid => exact nonempty_blockData_geglu z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO

/-- Helper: **the case distinction for the proof for `ε > 0`:** a block of any architecture that has
the map of the specification `s` has a step with `s.sym` dimensions of symmetries. -/
private theorem hasBlockStep_mxk [Nonempty T] (hε : 0 < ε) (A : Arch T d L)
    (hχ : A.χ = rmsNorm ε) (hfa : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin L)
    (s : BlockSpec) (er : A.r k ≃ s.r) (ew : A.w k ≃ s.w)
    (hf : ∀ M t p, A.f k M t p = s.f sees (M.submatrix id er.symm) t (ew p))
    (hs : s.Wide d) (hd : 2 ≤ Fintype.card d)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (h21 : sees t₂ t₁) :
    HasBlockStep A dIn dOut k s.sym := by
  cases s with
  | attention H dh =>
    exact hasBlockStep_attention hε hχ hfa k sees hrefl t₁ t₂ h12 h21 H dh ⟨er, ew, hf⟩ hd hs.1
      hs.2
  | tanh hid => exact hasBlockStep_tanh hε hχ hfa k hid ⟨er, ew, hf⟩ hd hs
  | gelu hid => exact hasBlockStep_gelu hε hχ hfa k hid ⟨er, ew, hf⟩ hd hs
  | swiglu hid => exact hasBlockStep_swiglu hε hχ hfa k hid ⟨er, ew, hf⟩ hd hs
  | geglu hid => exact hasBlockStep_geglu hε hχ hfa k hid ⟨er, ew, hf⟩ hd hs

/-! ### Helpers: the blocks keep equal rows -/

/-- Helper: `tanh` vanishes only at `0`. -/
private theorem tanh_zero_mxk (z : ℝ) (h : Real.tanh z = 0) : z = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h
  exact h.resolve_right (Real.cosh_pos z).ne'

/-- Helper: GELU vanishes only at `0`. -/
private theorem gelu_zero_mxk (z : ℝ) (h : gelu z = 0) : z = 0 :=
  (mul_eq_zero.1 h).resolve_right (gaussCdf_pos z).ne'

/-- Helper: SiLU vanishes only at `0`. -/
private theorem silu_zero_mxk (z : ℝ) (h : silu z = 0) : z = 0 :=
  (div_eq_zero_iff.1 h).resolve_right (by positivity)

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: whether a block keeps equal rows depends only on its map, up to the names of the columns
of the read and the rows of the write. -/
private theorem keepsEqualRows_transfer_mxk {A : Arch T d L} {k : Fin L} {L' : ℕ}
    {B : Arch T d L'} {j : Fin L'} (er : A.r k ≃ B.r j) (ew : A.w k ≃ B.w j)
    (hf : ∀ M t p, A.f k M t p = B.f j (M.submatrix id er.symm) t (ew p))
    (h : KeepsEqualRows B j) : KeepsEqualRows A k := by
  obtain ⟨φ, hφ, m, l, hl, h0⟩ := h
  refine ⟨fun a p => φ (a ∘ er.symm) (ew p), fun a => ?_, m,
    fun i => (l i).comp (LinearMap.funLeft ℝ ℝ er.symm), fun i => ?_, fun a ha => ?_⟩
  · ext t p
    rw [hf]
    exact congrFun (congrFun (hφ (a ∘ er.symm)) t) (ew p)
  · exact (hl i).comp (LinearMap.funLeft_surjective_of_injective ℝ ℝ _ er.symm.injective)
  · refine h0 (a ∘ er.symm) (funext fun q => ?_)
    have := congrFun ha (ew.symm q)
    simpa using this

omit [DecidableEq d] in
/-- Helper: every wide block keeps equal rows, if every token sees itself. -/
private theorem keepsEqualRows_mxk (hd : 2 ≤ Fintype.card d) (hrefl : ∀ t, sees t t)
    (A : Arch T d L) (k : Fin L) (s : BlockSpec) (er : A.r k ≃ s.r) (ew : A.w k ≃ s.w)
    (hf : ∀ M t p, A.f k M t p = s.f sees (M.submatrix id er.symm) t (ew p))
    (hs : s.Wide d) : KeepsEqualRows A k := by
  -- `s` as the one block of a network of attention and MLP (or gated) blocks, one part empty
  have hk : ∀ hid : Type, ∀ [Fintype hid], Fintype.card d ≤ Fintype.card hid →
      AttentionOrMlp d (fun _ : Fin 1 => Empty) (fun _ => Empty) (fun _ => hid) := fun hid _ h =>
    ⟨fun _ => by simp, fun _ => Or.inr ⟨inferInstance, h⟩⟩
  cases s with
  | attention H dh =>
    exact keepsEqualRows_transfer_mxk (j := 0)
      (B := Arch.attentionMlp sees Real.tanh id (fun _ : Fin 1 => H) (fun _ => dh) fun _ => Empty)
      (er.trans (Equiv.sumEmpty (H × (dh ⊕ (dh ⊕ dh))) Empty).symm)
      (ew.trans (Equiv.sumEmpty (H × dh) Empty).symm) hf
      (keepsEqualRows_attentionMlp tanh_zero_mxk id hd
        ⟨fun _ => hs.1, fun _ => Or.inl ⟨inferInstance, hs.2⟩⟩ hrefl 0)
  | tanh hid =>
    exact keepsEqualRows_transfer_mxk (j := 0)
      (B := Arch.attentionMlp sees Real.tanh id (fun _ : Fin 1 => Empty) (fun _ => Empty)
        fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) hid).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionMlp tanh_zero_mxk id hd (hk hid hs) hrefl 0)
  | gelu hid =>
    exact keepsEqualRows_transfer_mxk (j := 0)
      (B := Arch.attentionMlp sees gelu id (fun _ : Fin 1 => Empty) (fun _ => Empty)
        fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) hid).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionMlp gelu_zero_mxk id hd (hk hid hs) hrefl 0)
  | swiglu hid =>
    exact keepsEqualRows_transfer_mxk (j := 0)
      (B := Arch.attentionGated sees silu id (fun _ : Fin 1 => Empty) (fun _ => Empty)
        fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) (hid ⊕ hid)).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionGated silu_zero_mxk id hd (hk hid hs) hrefl 0)
  | geglu hid =>
    exact keepsEqualRows_transfer_mxk (j := 0)
      (B := Arch.attentionGated sees gelu id (fun _ : Fin 1 => Empty) (fun _ => Empty)
        fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) (hid ⊕ hid)).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionGated gelu_zero_mxk id hd (hk hid hs) hrefl 0)

/-! ### Helpers: the symmetries inside one block -/

/-- Helper: the network with the single block `s` and no input and output coordinates; its
parameters are the read and the write of the block. -/
private noncomputable abbrev oneBlock_mxk {T : Type*} (d : Type*) [Fintype T] (sees : T → T → Prop)
    [DecidableRel sees] (s : BlockSpec) : Arch T d 1 :=
  Arch.ofBlocks sees id fun _ => s

/-- Helper: the read has the ranks that make the symmetries of the block independent (Lemma B.1):
the query and the value matrix of every head have rank `d_h`, no value column of a gated block
vanishes. -/
private def GoodRead_mxk {d : Type*} : (s : BlockSpec) → Matrix d s.r ℝ → Prop
  | @BlockSpec.attention H dh _iH _idh, R =>
      (∀ i : H, (R.submatrix id fun k : dh => ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank
        = Fintype.card dh) ∧
      ∀ i : H, (R.submatrix id
        fun k : dh => ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh
  | @BlockSpec.tanh _ _i, _ => True
  | @BlockSpec.gelu _ _i, _ => True
  | @BlockSpec.swiglu hid _i, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0
  | @BlockSpec.geglu hid _i, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0

omit [DecidableEq d] in
/-- Helper: the directions of the symmetries inside one block, at a read with the ranks of
Lemma B.1, form a space of dimension `s.sym`, in which a direction with read `0` has write `0`. -/
private theorem exists_space_oneBlock_mxk (s : BlockSpec)
    (θ : Params (oneBlock_mxk d sees s) (Fin 0) (Fin 0)) (hθ : GoodRead_mxk s (θ.read 0)) :
    ∃ V : Submodule ℝ (Params (oneBlock_mxk d sees s) (Fin 0) (Fin 0)),
      V ≤ Submodule.span ℝ {η | InsideBlocks (oneBlock_mxk d sees s) θ η} ∧
      (∀ η ∈ V, η.read 0 = 0 → η.write 0 = 0) ∧ Module.finrank ℝ V = s.sym := by
  cases s with
  | attention H dh =>
    -- the changes of basis inside the heads
    obtain ⟨V, h1, h2, h3⟩ := attn_part_ubt (T := T) (d := d) (sees := sees) (χ := id)
      (H := fun _ : Fin 1 => H) (dh := fun _ => dh) (dIn := Fin 0) (dOut := Fin 0) θ
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ.1)
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ.2)
    refine ⟨V, h1, fun η hη => h2 η hη 0, h3.trans ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  | tanh hid => exact ⟨⊥, bot_le, fun η hη _ => by rw [(Submodule.mem_bot ℝ).1 hη]; rfl,
      finrank_bot ℝ _⟩
  | gelu hid => exact ⟨⊥, bot_le, fun η hη _ => by rw [(Submodule.mem_bot ℝ).1 hη]; rfl,
      finrank_bot ℝ _⟩
  | swiglu hid =>
    -- the rescalings of the values
    obtain ⟨V, h1, h2, h3⟩ := gated_part_ubt (T := T) (d := d) (σ := silu) (χ := id)
      (hid := fun _ : Fin 1 => hid) (dIn := Fin 0) (dOut := Fin 0) θ
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ)
    refine ⟨V, h1, fun η hη => h2 η hη 0, h3.trans ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  | geglu hid =>
    obtain ⟨V, h1, h2, h3⟩ := gated_part_ubt (T := T) (d := d) (σ := gelu) (χ := id)
      (hid := fun _ : Fin 1 => hid) (dIn := Fin 0) (dOut := Fin 0) θ
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ)
    refine ⟨V, h1, fun η hη => h2 η hη 0, h3.trans ?_⟩
    rw [Fin.sum_univ_one]
    rfl

/-! ### Helpers: the symmetries inside all blocks -/

/-- Helper: the read and the write of block `ℓ` as the parameters of a network of one block. -/
private def blockParams_mxk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.ofBlocks sees χ κ) dIn dOut) (ℓ : Fin L) :
    Params (oneBlock_mxk d sees (κ ℓ)) (Fin 0) (Fin 0) :=
  ⟨0, fun _ => θ.read ℓ, fun _ => θ.write ℓ, 0⟩

/-- Helper: a direction in one block as a direction of the network, `0` in the other blocks. -/
private noncomputable def blockDir_mxk {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L) :
    Params (oneBlock_mxk d sees (κ ℓ)) (Fin 0) (Fin 0) →ₗ[ℝ]
      Params (Arch.ofBlocks sees χ κ) dIn dOut where
  toFun η := ⟨0, Pi.single (M := fun ℓ => Matrix d (κ ℓ).r ℝ) ℓ (η.read 0),
    Pi.single (M := fun ℓ => Matrix (κ ℓ).w d ℝ) ℓ (η.write 0), 0⟩
  map_add' _ _ := Params.ext' (add_zero 0).symm
    (fun j => congrFun (Pi.single_add (f := fun ℓ => Matrix d (κ ℓ).r ℝ) ℓ _ _) j)
    (fun j => congrFun (Pi.single_add (f := fun ℓ => Matrix (κ ℓ).w d ℝ) ℓ _ _) j)
    (add_zero 0).symm
  map_smul' c _ := Params.ext' (smul_zero c).symm
    (fun j => congrFun (Pi.single_smul (f := fun ℓ => Matrix d (κ ℓ).r ℝ) ℓ c _) j)
    (fun j => congrFun (Pi.single_smul (f := fun ℓ => Matrix (κ ℓ).w d ℝ) ℓ c _) j)
    (smul_zero c).symm

omit [DecidableEq d] in
/-- Helper: a symmetry inside one block, with the other blocks fixed, is a symmetry inside the
blocks of the network. -/
private theorem insideBlocks_blockDir_mxk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.ofBlocks sees χ κ) dIn dOut) (ℓ : Fin L)
    {η : Params (oneBlock_mxk d sees (κ ℓ)) (Fin 0) (Fin 0)}
    (h : InsideBlocks (oneBlock_mxk d sees (κ ℓ)) (blockParams_mxk θ ℓ) η) :
    InsideBlocks (Arch.ofBlocks sees χ κ) θ (blockDir_mxk ℓ η) := by
  obtain ⟨γ, h0, hd, hev⟩ := h
  -- the curve `θ + ι (γ τ - γ 0)`, with `ι` the inclusion of block `ℓ`
  obtain ⟨ι, hι⟩ : ∃ ι : Params (oneBlock_mxk d sees (κ ℓ)) (Fin 0) (Fin 0) →L[ℝ]
      Params (Arch.ofBlocks sees χ κ) dIn dOut, ∀ x, ι x = blockDir_mxk ℓ x :=
    ⟨LinearMap.toContinuousLinearMap (blockDir_mxk ℓ), fun _ => rfl⟩
  refine ⟨fun τ => θ + ι (γ τ - γ 0), ?_, ?_, ?_⟩
  · show θ + ι (γ 0 - γ 0) = θ
    rw [sub_self, map_zero, add_zero]
  · have h1 := (ι.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd.sub_const (γ 0))).const_add θ
    rw [← hι]
    exact h1
  · filter_upwards [hev] with τ hτ
    rw [hι]
    refine ⟨add_zero θ.E, add_zero θ.D, fun j n => ?_⟩
    by_cases hj : j = ℓ
    · -- block `ℓ`: its read and write are those of `γ τ`
      subst hj
      have hr : (θ + blockDir_mxk j (γ τ - γ 0)).read j = (γ τ).read 0 := by
        show θ.read j + Pi.single (M := fun ℓ => Matrix d (κ ℓ).r ℝ) j
          ((γ τ).read 0 - (γ 0).read 0) j = _
        rw [Pi.single_eq_same, h0]
        exact add_sub_cancel (θ.read j) _
      have hw : (θ + blockDir_mxk j (γ τ - γ 0)).write j = (γ τ).write 0 := by
        show θ.write j + Pi.single (M := fun ℓ => Matrix (κ ℓ).w d ℝ) j
          ((γ τ).write 0 - (γ 0).write 0) j = _
        rw [Pi.single_eq_same, h0]
        exact add_sub_cancel (θ.write j) _
      rw [hr, hw]
      exact hτ.2.2 0 n
    · -- the other blocks do not move
      have hr : (θ + blockDir_mxk ℓ (γ τ - γ 0)).read j = θ.read j := by
        show θ.read j + Pi.single (M := fun ℓ => Matrix d (κ ℓ).r ℝ) ℓ _ j = _
        rw [Pi.single_eq_of_ne (M := fun ℓ => Matrix d (κ ℓ).r ℝ) hj, add_zero]
      have hw : (θ + blockDir_mxk ℓ (γ τ - γ 0)).write j = θ.write j := by
        show θ.write j + Pi.single (M := fun ℓ => Matrix (κ ℓ).w d ℝ) ℓ _ j = _
        rw [Pi.single_eq_of_ne (M := fun ℓ => Matrix (κ ℓ).w d ℝ) hj, add_zero]
      rw [hr, hw]

omit [DecidableEq d] in
/-- Helper: the directions of the symmetries inside the blocks, one summand for each block, form a
space of dimension `∑_ℓ s_ℓ`, in which a direction whose read of a block is `0` has the write of
that block `0`. -/
private theorem exists_space_mxk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.ofBlocks sees χ κ) dIn dOut) (hθ : ∀ ℓ, GoodRead_mxk (κ ℓ) (θ.read ℓ)) :
    ∃ V : Submodule ℝ (Params (Arch.ofBlocks sees χ κ) dIn dOut),
      V ≤ Submodule.span ℝ {η | InsideBlocks (Arch.ofBlocks sees χ κ) θ η} ∧
      (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
      Module.finrank ℝ V = ∑ ℓ, (κ ℓ).sym := by
  choose V h1 h2 h3 using fun ℓ => exists_space_oneBlock_mxk (sees := sees) (κ ℓ)
    (blockParams_mxk θ ℓ) (hθ ℓ)
  -- the sum over the blocks of the inclusions
  let F : (∀ ℓ, V ℓ) → Params (Arch.ofBlocks sees χ κ) dIn dOut := fun v =>
    ⟨0, fun ℓ => (v ℓ : Params (oneBlock_mxk d sees (κ ℓ)) (Fin 0) (Fin 0)).read 0,
      fun ℓ => (v ℓ : Params (oneBlock_mxk d sees (κ ℓ)) (Fin 0) (Fin 0)).write 0, 0⟩
  let Ψ : (∀ ℓ, V ℓ) →ₗ[ℝ] Params (Arch.ofBlocks sees χ κ) dIn dOut :=
    { toFun := F
      map_add' := fun v v' => Params.ext' (θ := F (v + v')) (η := F v + F v') (add_zero 0).symm
        (fun _ => rfl) (fun _ => rfl) (add_zero 0).symm
      map_smul' := fun c v => Params.ext' (θ := F (c • v)) (η := c • F v) (smul_zero c).symm
        (fun _ => rfl) (fun _ => rfl) (smul_zero c).symm }
  have hsum : ∀ v, Ψ v = ∑ ℓ, blockDir_mxk ℓ (v ℓ : Params (oneBlock_mxk d sees (κ ℓ)) _ _) := by
    intro v
    -- `v` is the sum of its components, and `Ψ` is linear
    have h : ∀ ℓ, Ψ (Pi.single ℓ (v ℓ))
        = blockDir_mxk ℓ (v ℓ : Params (oneBlock_mxk d sees (κ ℓ)) _ _) := by
      intro ℓ
      refine Params.ext' rfl (fun j => ?_) (fun j => ?_) rfl
      · show ((Pi.single (M := fun ℓ => V ℓ) ℓ (v ℓ) j : V j) :
            Params (oneBlock_mxk d sees (κ j)) (Fin 0) (Fin 0)).read 0
          = Pi.single (M := fun ℓ => Matrix d (κ ℓ).r ℝ) ℓ _ j
        by_cases hj : j = ℓ
        · subst hj
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
          rfl
      · show ((Pi.single (M := fun ℓ => V ℓ) ℓ (v ℓ) j : V j) :
            Params (oneBlock_mxk d sees (κ j)) (Fin 0) (Fin 0)).write 0
          = Pi.single (M := fun ℓ => Matrix (κ ℓ).w d ℝ) ℓ _ j
        by_cases hj : j = ℓ
        · subst hj
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
          rfl
    calc Ψ v = Ψ (∑ ℓ, Pi.single ℓ (v ℓ)) := by rw [Finset.univ_sum_single]
      _ = ∑ ℓ, blockDir_mxk ℓ (v ℓ : Params (oneBlock_mxk d sees (κ ℓ)) _ _) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun ℓ _ => h ℓ
  have hinj : Function.Injective Ψ := by
    intro v v' h
    funext ℓ
    refine Subtype.ext (Params.ext' (Subsingleton.elim _ _) (fun j => ?_) (fun j => ?_)
      (by ext _ j; exact j.elim0))
    · rw [Subsingleton.elim j 0]
      exact congrArg (fun η : Params (Arch.ofBlocks sees χ κ) dIn dOut => η.read ℓ) h
    · rw [Subsingleton.elim j 0]
      exact congrArg (fun η : Params (Arch.ofBlocks sees χ κ) dIn dOut => η.write ℓ) h
  refine ⟨LinearMap.range Ψ, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [hsum]
    refine Submodule.sum_mem _ fun ℓ _ => ?_
    -- the inclusion of block `ℓ` maps the span of its symmetries into the span
    have h : Submodule.map (blockDir_mxk ℓ) (Submodule.span ℝ
        {η | InsideBlocks (oneBlock_mxk d sees (κ ℓ)) (blockParams_mxk θ ℓ) η})
        ≤ Submodule.span ℝ {η | InsideBlocks (Arch.ofBlocks sees χ κ) θ η} := by
      rw [Submodule.map_span_le]
      exact fun η hη => Submodule.subset_span (insideBlocks_blockDir_mxk θ ℓ hη)
    exact h (Submodule.mem_map_of_mem (h1 ℓ (v ℓ).2))
  · rintro _ ⟨v, rfl⟩ ℓ h0
    exact h2 ℓ _ (v ℓ).2 h0
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun ℓ _ => h3 ℓ

/-! ### Helpers: generic parameters -/

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `ae_rank_read_cols_ubt` of `Dimension/UpperBoundTransformer.lean`): at
generic parameters, `n ≤ d` distinct columns `c` of the read of block `ℓ` have rank `n`. -/
private theorem ae_rank_read_cols_mxk {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) {n : Type*} [Fintype n] {c : n → A.r ℓ}
    (hc : Function.Injective c) (hn : Fintype.card n ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, ((θ.read ℓ).submatrix id c).rank = Fintype.card n := by
  classical
  -- `n` rows `ρ`, and the square submatrix of the read on the rows `ρ` and the columns `c`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨M, hM⟩ : ∃ M : Matrix d (A.r ℓ) ℝ, M.submatrix ρ c = 1 := by
    refine ⟨Matrix.of fun a b => if ∃ x, ρ x = a ∧ c x = b then 1 else 0, ?_⟩
    ext x y
    simp [Matrix.one_apply, hc.eq_iff]
  let Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun θ => ((θ.read ℓ).submatrix id c).submatrix ρ id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- its determinant is analytic, and `1` at the parameter whose read `ℓ` is `M`
  have han : AnalyticOnNhd ℝ (fun θ => (Φ θ).det) Set.univ := by
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ =>
        analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp Φ))
  have hne : ∃ θ, (Φ θ).det ≠ 0 := by
    refine ⟨⟨0, Pi.single ℓ M, 0, 0⟩, ?_⟩
    show ((Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ M ℓ).submatrix ρ c).det ≠ 0
    rw [Pi.single_eq_same, hM, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [ae_ne_zero_of_analytic μ han hne] with θ hθ
  -- an invertible `n × n` submatrix gives rank `≥ n`, and the rank is at most the width `n`
  have h1 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank = Fintype.card n :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hθ))
  have h2 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank
      ≤ ((θ.read ℓ).submatrix id c).rank :=
    Matrix.rank_submatrix_le _ ρ id
  have h3 := Matrix.rank_le_card_width ((θ.read ℓ).submatrix id c)
  omega

omit [Fintype T] [DecidableEq d] in
/-- Helper: at generic parameters no column of the read of block `ℓ` vanishes. -/
private theorem ae_col_ne_zero_mxk [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (c : A.r ℓ) : ∀ᵐ θ ∂μ, (fun k => θ.read ℓ k c) ≠ 0 := by
  filter_upwards [ae_rank_read_cols_mxk μ ℓ (n := Unit) (c := fun _ => c)
    (Function.injective_of_subsingleton _) (Fintype.card_pos (α := d))] with θ hθ h0
  have h : (θ.read ℓ).submatrix id (fun _ : Unit => c) = 0 := by
    ext k _
    exact congrFun h0 k
  rw [h, Matrix.rank_zero, Fintype.card_unit] at hθ
  exact zero_ne_one hθ

omit [Fintype T] [DecidableEq d] in
/-- Helper: at generic parameters the read of a wide block has the ranks of Lemma B.1. -/
private theorem ae_goodRead_mxk [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (s : BlockSpec) (er : s.r ≃ A.r ℓ) (hs : s.Wide d) :
    ∀ᵐ θ ∂μ, GoodRead_mxk s ((θ.read ℓ).submatrix id er) := by
  cases s with
  | attention H dh =>
    have h1 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_mxk μ ℓ
        (er.injective.comp fun _ _ h => Sum.inl_injective (Prod.mk.inj h).2) hs.1
    have h2 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank
          = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_mxk μ ℓ
        (er.injective.comp fun _ _ h =>
          Sum.inr_injective (Sum.inr_injective (Prod.mk.inj h).2)) hs.1
    filter_upwards [h1, h2] with θ h1 h2
    exact ⟨h1, h2⟩
  | tanh hid => exact Filter.Eventually.of_forall fun _ => trivial
  | gelu hid => exact Filter.Eventually.of_forall fun _ => trivial
  | swiglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_mxk μ ℓ _
    exact h
  | geglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_mxk μ ℓ _
    exact h

/-- Helper: **the conditions of the upper bounds at generic parameters:** `E` and the writes have
rank `d`, and there is a space of directions of symmetries inside the blocks as in Lemma B.1, of
dimension `∑_ℓ s_ℓ`. -/
private theorem ae_exists_space_mxk [Nonempty d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hκ : ∀ ℓ, (κ ℓ).Wide d) (μ : Measure (Params (Arch.ofBlocks (d := d) sees χ κ) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, θ.E.rank = Fintype.card d ∧ (∀ ℓ, (θ.write ℓ).rank = Fintype.card d) ∧
      ∃ V : Submodule ℝ (Params (Arch.ofBlocks (d := d) sees χ κ) dIn dOut),
        V ≤ Submodule.span ℝ {η | InsideBlocks (Arch.ofBlocks sees χ κ) θ η} ∧
        (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
        Module.finrank ℝ V = ∑ ℓ, (κ ℓ).sym := by
  have h2 : ∀ᵐ θ ∂μ, ∀ ℓ, GoodRead_mxk (κ ℓ) (θ.read ℓ) :=
    ae_all_iff.2 fun ℓ => ae_goodRead_mxk μ ℓ (κ ℓ) (Equiv.refl _) (hκ ℓ)
  filter_upwards [ae_rank_E_write μ hdIn fun ℓ => card_le_w_mxk (κ ℓ) (hκ ℓ), h2] with θ h1 h2
  exact ⟨h1.1, h1.2, exists_space_mxk θ h2⟩

/-! ### The upper bounds -/

/-- Without normalization, for any mask. -/
theorem ae_funDim_add_le_ofBlocks (hd : 1 ≤ Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees id κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofBlocks sees id κ) 0 θ
        + ((L + 1) * Fintype.card d ^ 2 + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees id κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_mxk hκ μ hdIn] with θ ⟨hE, hw, V, hV, hrw, hdim⟩
  rw [← hdim]
  exact funDim_add_le_skipless_of_insideBlocks θ rfl V hV hrw hE hw

/-- Under pre-RMSNorm, for any real `ε` and any mask. -/
theorem ae_funDim_add_le_ofBlocks_rmsNorm (hd : 1 ≤ Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofBlocks sees (rmsNorm ε) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_mxk hκ μ hdIn] with θ ⟨hE, hw, V, hV, hrw, hdim⟩
  rw [← hdim]
  exact funDim_add_le_skipless_of_insideBlocks_rmsNorm θ ε rfl V hV hrw hE hw

/-- Under pre-RMSNorm with `ε = 0`, for any mask. -/
theorem ae_funDim_add_le_ofBlocks_rmsNorm_zero (hd : 2 ≤ Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofBlocks sees (rmsNorm 0) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_mxk hκ μ hdIn] with θ ⟨hE, hw, V, hV, hrw, hdim⟩
  rw [← hdim]
  exact funDim_add_le_skipless_of_insideBlocks_rmsNorm_zero θ rfl V hV hrw hE hw

/-! ### The values -/

/-- Helper: **one good parameter,** without normalization (`z = false`) and for `ε = 0`
(`z = true`), from the data of the blocks. -/
private theorem exists_good_mxk (z : Bool) (hκ : ∀ ℓ, (κ ℓ).Wide d) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ (θ : Params (Arch.ofBlocks (d := d) sees (chi0 z) κ) dIn dOut) (v : d → ℝ),
      GoodAt (Arch.ofBlocks sees (chi0 z) κ) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (κ ℓ).sym) := by
  have : Nonempty T := ⟨t₁⟩
  exact exists_goodAt_zero (Arch.ofBlocks (d := d) sees (chi0 z) κ) z rfl
    (fun ℓ => analyticOnNhd_f_mxk sees (κ ℓ)) hd hdOut (fun ℓ => (κ ℓ).sym) fun k v' hv' O hO =>
      nonempty_blockData_mxk _ k (κ k) (Equiv.refl _) (Equiv.refl _) (fun _ _ _ => rfl) z (hκ k)
        hd hrefl t₁ t₂ h12 hs v' hv' O hO

/-- **Theorem 5.2 without normalization,** for any order and any mixture of the kinds of block. -/
theorem ae_funDim_ofBlocks (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees id κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofBlocks sees id κ) 0 θ
        + ((L + 1) * Fintype.card d ^ 2 + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees id κ) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mxk (dIn := dIn) false hκ hd hdOut hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt (Arch.ofBlocks (d := d) sees id κ) rfl
    (fun ℓ => analyticOnNhd_f_mxk sees (κ ℓ)) hd hdIn θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_ofBlocks (by omega) hκ μ hdIn] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Theorem 5.2 under pre-RMSNorm with `ε > 0`.** -/
theorem ae_funDim_ofBlocks_rmsNorm (hε : 0 < ε) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofBlocks sees (rmsNorm ε) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.ofBlocks (d := d) sees (rmsNorm ε) κ).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_mxk sees (κ ℓ)
  -- the lower bound, from the steps of the blocks
  have h1 := ae_finrank_le_funDim_of_hasBlockStep hε (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ)
    rfl hf hdIn hdOut (fun ℓ => (κ ℓ).sym) (fun ℓ => hasBlockStep_mxk hε _ rfl hf ℓ (κ ℓ)
      (Equiv.refl _) (Equiv.refl _) (fun _ _ _ => rfl) (hκ ℓ) hd hrefl t₁ t₂ h12 hs) μ
  filter_upwards [h1, ae_funDim_add_le_ofBlocks_rmsNorm (by omega) hκ μ hdIn] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Theorem 5.2 under pre-RMSNorm with `ε = 0`.** -/
theorem ae_funDim_ofBlocks_rmsNorm_zero (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofBlocks sees (rmsNorm 0) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mxk (dIn := dIn) true hκ hd hdOut hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt_zero (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) rfl
    (fun ℓ => analyticOnNhd_f_mxk sees (κ ℓ)) hd hdIn
    (fun ℓ => keepsEqualRows_mxk hd hrefl _ ℓ (κ ℓ) (Equiv.refl _) (Equiv.refl _)
      (fun _ _ _ => rfl) (hκ ℓ)) θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_ofBlocks_rmsNorm_zero hd hκ μ hdIn] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Theorem 5.2 under pre-RMSNorm with `ε = 0`, with the inputs at which the network is defined:**
the functional dimension over the batches of these inputs has the same value. -/
theorem ae_funDimAdm_ofBlocks_rmsNorm_zero (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.ofBlocks sees (rmsNorm 0) κ) 0
          (inputsDefined (Arch.ofBlocks sees (rmsNorm 0) κ) 0) θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.ofBlocks (d := d) sees (rmsNorm 0) κ).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_mxk sees (κ ℓ)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mxk (dIn := dIn) true hκ hd hdOut hrefl t₁ t₂ h12 hs
  -- batches near an input with equal rows at which the network is defined
  obtain ⟨ξ, -, hae⟩ := exists_ae_exists_batch_of_goodAt_zero
    (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) rfl hf hd hdIn
    (fun ℓ => keepsEqualRows_mxk hd hrefl _ ℓ (κ ℓ) (Equiv.refl _) (Equiv.refl _)
      (fun _ _ _ => rfl) (hκ ℓ)) θ₀ v _ hgood μ
  filter_upwards [hae, ae_funDim_ofBlocks_rmsNorm_zero hκ μ hd hdIn hdOut hrefl t₁ t₂ h12 hs]
    with θ h1 h2
  have hN : inputsDefined (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) 0 θ ∈ nhds (rowsEq T ξ) :=
    (isOpen_inputsDefined (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) 0 rfl hf θ).mem_nhds h1.1
  obtain ⟨n, X, hX, hr⟩ := h1.2 _ hN
  have hr' : Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees (rmsNorm 0) κ) dIn dOut)
      ≤ jacobianRank (Arch.ofBlocks sees (rmsNorm 0) κ) 0 X θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym) := hr
  rw [funDimAdm_eq_funDim_of_batch X hX (by omega)]
  exact h2

end Skips
