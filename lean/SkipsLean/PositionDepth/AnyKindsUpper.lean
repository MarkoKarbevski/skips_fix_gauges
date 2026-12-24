import SkipsLean.PositionDepth.AnyKinds
import SkipsLean.PositionDepth.MixedUpper

/-!
# The upper bound of Theorem 4.3 for networks that mix every kind of block

Paper (dimension paper), Theorem 4.3 (Upper bound): "Without normalization or under pre-RMSNorm, at
generic parameters, the functional dimension of a network of `L` blocks is at most `P − (L + 1) dim
G − s`", with `s` "the total dimension of the symmetries inside the blocks, summed over the
blocks", and, after the theorem, "For `ε = 0` the same bound holds, with `G = CO(d_model)`, for the
blocks of the main result". Here the three bounds are for networks of attention, `tanh`, GELU,
SwiGLU, GeGLU, ReLU, ReLU² and ReGLU blocks in any order (`Arch.ofAnyBlocks`), each block with its
own width, and each attention block with its own mask, position kernel and position bias.
`PositionDepth/MixedUpper.lean` has the networks without ReLU, ReLU² and ReGLU blocks. For `ε = 0`
this is more than the paper states, and for networks of ReLU blocks the bound is then not attained
(`Dimension/UpperBoundHomogeneousRMSNormZero.lean`).

The hypotheses: `d_in ≥ d ≥ 1` and the widths of Lemma B.1 (`Wide`), nothing on `d_out` or on the
tokens; `Commutes` is no condition without a position kernel. The functional dimension is `funDim`,
the largest rank over all finite batches. A batch on which the outputs are not differentiable in
`θ` has the derivative `0` of Mathlib, so the rank `0`. So `funDim` is at least the functional
dimension of the paper, which takes the inputs at which no hidden unit sits at its kink and, for `ε
= 0`, no row of a hidden state vanishes, and the bounds hold for it.

With identity skips the bound is `P − dim G − s` (skips paper, Theorem 4.2).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {ε : ℝ} {κ : Fin L → AnyBlockSpec T}

/-! ### Helpers: the symmetries inside one analytic block -/

/-- Helper: a wide analytic block has a write with at least `d` rows. -/
private theorem card_le_w_pos_aku {T : Type u} {d : Type*} [Fintype d] (s : PosBlockSpec T)
    (h : s.Wide d) :
    Fintype.card d ≤ Fintype.card s.w := by
  cases s with
  | attention sees H dh K b R =>
    have h1 : Fintype.card (PosBlockSpec.attention sees H dh K b R).w
        = Fintype.card H * Fintype.card dh :=
      Fintype.card_prod H dh
    rw [h1]
    exact h.2
  | tanh hid => exact h
  | gelu hid => exact h
  | swiglu hid => exact h
  | geglu hid => exact h

/-- Helper: the network with the single analytic block `s` and no input and output coordinates; its
parameters are the read and the write of the block. -/
private noncomputable abbrev oneBlock_pos_aku {T : Type u} (d : Type*) [Fintype T]
    (s : PosBlockSpec T) : Arch T d 1 :=
  Arch.ofPosBlocks id fun _ => s

/-- Helper: the read has the ranks that make the symmetries of the block independent (Lemma B.1):
the query and the value matrix of every head have rank `d_h`, no value column of a gated block
vanishes. -/
private def GoodRead_pos_aku {T : Type u} {d : Type*} : (s : PosBlockSpec T) → Matrix d s.r ℝ → Prop
  | @PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ _, R =>
      (∀ i : H, (R.submatrix id fun k : dh => ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank
        = Fintype.card dh) ∧
      ∀ i : H, (R.submatrix id
        fun k : dh => ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh
  | @PosBlockSpec.tanh _ _ _, _ => True
  | @PosBlockSpec.gelu _ _ _, _ => True
  | @PosBlockSpec.swiglu _ hid _, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0
  | @PosBlockSpec.geglu _ hid _, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0

omit [DecidableEq d] in
/-- Helper: `attnPos_part` for a network with a single attention block: the changes of basis inside
the heads, those between queries and keys commuting with `R`, form a space of dimension
`H (r_R + d_h²)`. -/
private theorem attnPos_part_aku (sees : T → T → Prop) [DecidableRel sees] {H dh : Type}
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (R : Matrix dh dh ℝ)
    (hc : ∀ Γ : Matrix dh dh ℝ, Γ * R = R * Γ → ∀ t s, sees t s → Γ * K t s = K t s * Γ)
    (θ : Params (Arch.attentionPos (T := T) (d := d) sees id (fun _ : Fin 1 => H) (fun _ => dh)
      (fun _ => K) fun _ => b) (Fin 0) (Fin 0))
    (hQ : ∀ i : H, ((θ.read 0).submatrix id fun k : dh => (i, Sum.inl k)).rank = Fintype.card dh)
    (hV : ∀ i : H, ((θ.read 0).submatrix id fun k : dh => (i, Sum.inr (Sum.inr k))).rank
      = Fintype.card dh) :
    ∃ V : Submodule ℝ (Params (Arch.attentionPos (T := T) (d := d) sees id
        (fun _ : Fin 1 => H) (fun _ => dh) (fun _ => K) fun _ => b) (Fin 0) (Fin 0)),
      V ≤ Submodule.span ℝ {η | InsideBlocks (Arch.attentionPos sees id
        (fun _ : Fin 1 => H) (fun _ => dh) (fun _ => K) fun _ => b) θ η} ∧
      (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
      Module.finrank ℝ V
        = Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) := by
  have h := attnPos_part (fun _ : Fin 1 => K) (fun _ => b) (fun _ => R) (fun _ => hc) θ.ofPos
    (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hQ)
    (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hV)
  -- `θ.ofPos` read with the kernel is `θ`
  rwa [Params.toPos_ofPos, Fin.sum_univ_one] at h

omit [DecidableEq d] in
/-- Helper: the directions of the symmetries inside one analytic block, at a read with the ranks of
Lemma B.1, form a space of dimension `s.sym`, in which a direction with read `0` has write `0`. -/
private theorem exists_space_oneBlock_pos_aku (s : PosBlockSpec T) (hc : s.Commutes)
    (θ : Params (oneBlock_pos_aku d s) (Fin 0) (Fin 0)) (hθ : GoodRead_pos_aku s (θ.read 0)) :
    ∃ V : Submodule ℝ (Params (oneBlock_pos_aku d s) (Fin 0) (Fin 0)),
      V ≤ Submodule.span ℝ {η | InsideBlocks (oneBlock_pos_aku d s) θ η} ∧
      (∀ η ∈ V, η.read 0 = 0 → η.write 0 = 0) ∧ Module.finrank ℝ V = s.sym := by
  cases s with
  | attention sees H dh K b R =>
    -- the changes of basis inside the heads
    have h : ∃ V : Submodule ℝ (Params (Arch.attentionPos (T := T) (d := d) sees id
          (fun _ : Fin 1 => H) (fun _ => dh) (fun _ => K) fun _ => b) (Fin 0) (Fin 0)),
        V ≤ Submodule.span ℝ {η | InsideBlocks (Arch.attentionPos sees id
          (fun _ : Fin 1 => H) (fun _ => dh) (fun _ => K) fun _ => b) θ η} ∧
        (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
        Module.finrank ℝ V
          = Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) :=
      attnPos_part_aku sees K b R hc θ hθ.1 hθ.2
    obtain ⟨V, h1, h2, h3⟩ := h
    exact ⟨V, h1, fun η hη => h2 η hη 0, h3⟩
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

/-! ### Helpers: the symmetries inside one block of any kind -/

/-- Helper: a wide block has a write with at least `d` rows. -/
private theorem card_le_w_aku {T : Type u} {d : Type*} [Fintype d] (s : AnyBlockSpec T)
    (h : s.Wide d) :
    Fintype.card d ≤ Fintype.card s.w := by
  cases s with
  | analytic s => exact card_le_w_pos_aku s h
  | relu hid => exact h
  | reluSq hid => exact h
  | reglu hid => exact h

/-- Helper: the network with the single block `s` and no input and output coordinates; its
parameters are the read and the write of the block. -/
private noncomputable abbrev oneBlock_aku {T : Type u} (d : Type*) [Fintype T]
    (s : AnyBlockSpec T) : Arch T d 1 :=
  Arch.ofAnyBlocks id fun _ => s

/-- Helper: the read makes the symmetries of the block independent (Lemma B.1): for an analytic
block as in `GoodRead_pos_aku`, for ReLU and ReLU² no read column vanishes, for ReGLU no gate column
and no value column. -/
private def GoodRead_aku {T : Type u} {d : Type*} : (s : AnyBlockSpec T) → Matrix d s.r ℝ → Prop
  | AnyBlockSpec.analytic s, R => GoodRead_pos_aku s R
  | @AnyBlockSpec.relu _ hid _, R => ∀ i : hid, (fun k => R k i) ≠ 0
  | @AnyBlockSpec.reluSq _ hid _, R => ∀ i : hid, (fun k => R k i) ≠ 0
  | @AnyBlockSpec.reglu _ hid _, R =>
      (∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0) ∧
      ∀ i : hid, (fun k => R k (Sum.inl i : hid ⊕ hid)) ≠ 0

omit [DecidableEq d] in
/-- Helper: the directions of the symmetries inside one block of any kind, at a good read, form a
space of dimension `s.sym`, in which a direction with read `0` has write `0`. -/
private theorem exists_space_oneBlock_aku (s : AnyBlockSpec T) (hc : s.Commutes)
    (θ : Params (oneBlock_aku d s) (Fin 0) (Fin 0)) (hθ : GoodRead_aku s (θ.read 0)) :
    ∃ V : Submodule ℝ (Params (oneBlock_aku d s) (Fin 0) (Fin 0)),
      V ≤ Submodule.span ℝ {η | InsideBlocks (oneBlock_aku d s) θ η} ∧
      (∀ η ∈ V, η.read 0 = 0 → η.write 0 = 0) ∧ Module.finrank ℝ V = s.sym := by
  cases s with
  | analytic s => exact exists_space_oneBlock_pos_aku s hc θ hθ
  | relu hid =>
    -- the rescalings of the hidden units, of degree `1`
    obtain ⟨V, h1, h2, h3⟩ := mlp_part_ubr (T := T) (d := d) (χ := id)
      (hid := fun _ : Fin 1 => hid) (dIn := Fin 0) (dOut := Fin 0) relu_homogeneous θ
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ)
    refine ⟨V, h1, fun η hη => h2 η hη 0, h3.trans ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  | reluSq hid =>
    -- the rescalings of the hidden units, of degree `2`
    obtain ⟨V, h1, h2, h3⟩ := mlp_part_ubr (T := T) (d := d) (χ := id)
      (hid := fun _ : Fin 1 => hid) (dIn := Fin 0) (dOut := Fin 0) reluSq_homogeneous θ
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ)
    refine ⟨V, h1, fun η hη => h2 η hη 0, h3.trans ?_⟩
    rw [Fin.sum_univ_one]
    rfl
  | reglu hid =>
    -- the rescalings of the values and those of the gates
    obtain ⟨V, h1, h2, h3⟩ := gate_part_ubr (T := T) (d := d) (χ := id)
      (hid := fun _ : Fin 1 => hid) (dIn := Fin 0) (dOut := Fin 0) relu_homogeneous θ
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ.1)
      (fun ℓ => by rw [Subsingleton.elim ℓ 0]; exact hθ.2)
    refine ⟨V, h1, fun η hη => h2 η hη 0, h3.trans ?_⟩
    rw [Fin.sum_univ_one]
    rfl

/-! ### Helpers: the symmetries inside all blocks -/

/-- Helper: the read and the write of block `ℓ` as the parameters of a network of one block. -/
private def blockParams_aku {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.ofAnyBlocks χ κ) dIn dOut) (ℓ : Fin L) :
    Params (oneBlock_aku d (κ ℓ)) (Fin 0) (Fin 0) :=
  ⟨0, fun _ => θ.read ℓ, fun _ => θ.write ℓ, 0⟩

/-- Helper: a direction in one block as a direction of the network, `0` in the other blocks. -/
private noncomputable def blockDir_aku {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L) :
    Params (oneBlock_aku d (κ ℓ)) (Fin 0) (Fin 0) →ₗ[ℝ]
      Params (Arch.ofAnyBlocks χ κ) dIn dOut where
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
private theorem insideBlocks_blockDir_aku {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.ofAnyBlocks χ κ) dIn dOut) (ℓ : Fin L)
    {η : Params (oneBlock_aku d (κ ℓ)) (Fin 0) (Fin 0)}
    (h : InsideBlocks (oneBlock_aku d (κ ℓ)) (blockParams_aku θ ℓ) η) :
    InsideBlocks (Arch.ofAnyBlocks χ κ) θ (blockDir_aku ℓ η) := by
  obtain ⟨γ, h0, hd, hev⟩ := h
  -- the curve `θ + ι (γ τ - γ 0)`, with `ι` the inclusion of block `ℓ`
  obtain ⟨ι, hι⟩ : ∃ ι : Params (oneBlock_aku d (κ ℓ)) (Fin 0) (Fin 0) →L[ℝ]
      Params (Arch.ofAnyBlocks χ κ) dIn dOut, ∀ x, ι x = blockDir_aku ℓ x :=
    ⟨LinearMap.toContinuousLinearMap (blockDir_aku ℓ), fun _ => rfl⟩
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
      have hr : (θ + blockDir_aku j (γ τ - γ 0)).read j = (γ τ).read 0 := by
        show θ.read j + Pi.single (M := fun ℓ => Matrix d (κ ℓ).r ℝ) j
          ((γ τ).read 0 - (γ 0).read 0) j = _
        rw [Pi.single_eq_same, h0]
        exact add_sub_cancel (θ.read j) _
      have hw : (θ + blockDir_aku j (γ τ - γ 0)).write j = (γ τ).write 0 := by
        show θ.write j + Pi.single (M := fun ℓ => Matrix (κ ℓ).w d ℝ) j
          ((γ τ).write 0 - (γ 0).write 0) j = _
        rw [Pi.single_eq_same, h0]
        exact add_sub_cancel (θ.write j) _
      rw [hr, hw]
      exact hτ.2.2 0 n
    · -- the other blocks do not move
      have hr : (θ + blockDir_aku ℓ (γ τ - γ 0)).read j = θ.read j := by
        show θ.read j + Pi.single (M := fun ℓ => Matrix d (κ ℓ).r ℝ) ℓ _ j = _
        rw [Pi.single_eq_of_ne (M := fun ℓ => Matrix d (κ ℓ).r ℝ) hj, add_zero]
      have hw : (θ + blockDir_aku ℓ (γ τ - γ 0)).write j = θ.write j := by
        show θ.write j + Pi.single (M := fun ℓ => Matrix (κ ℓ).w d ℝ) ℓ _ j = _
        rw [Pi.single_eq_of_ne (M := fun ℓ => Matrix (κ ℓ).w d ℝ) hj, add_zero]
      rw [hr, hw]

omit [DecidableEq d] in
/-- Helper: the directions of the symmetries inside the blocks, one summand for each block, form a
space of dimension `∑_ℓ s_ℓ`, in which a direction whose read of a block is `0` has the write of
that block `0`. -/
private theorem exists_space_aku {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hc : ∀ ℓ, (κ ℓ).Commutes)
    (θ : Params (Arch.ofAnyBlocks χ κ) dIn dOut) (hθ : ∀ ℓ, GoodRead_aku (κ ℓ) (θ.read ℓ)) :
    ∃ V : Submodule ℝ (Params (Arch.ofAnyBlocks χ κ) dIn dOut),
      V ≤ Submodule.span ℝ {η | InsideBlocks (Arch.ofAnyBlocks χ κ) θ η} ∧
      (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
      Module.finrank ℝ V = ∑ ℓ, (κ ℓ).sym := by
  choose V h1 h2 h3 using fun ℓ => exists_space_oneBlock_aku (κ ℓ) (hc ℓ)
    (blockParams_aku θ ℓ) (hθ ℓ)
  -- the sum over the blocks of the inclusions
  let F : (∀ ℓ, V ℓ) → Params (Arch.ofAnyBlocks χ κ) dIn dOut := fun v =>
    ⟨0, fun ℓ => (v ℓ : Params (oneBlock_aku d (κ ℓ)) (Fin 0) (Fin 0)).read 0,
      fun ℓ => (v ℓ : Params (oneBlock_aku d (κ ℓ)) (Fin 0) (Fin 0)).write 0, 0⟩
  let Ψ : (∀ ℓ, V ℓ) →ₗ[ℝ] Params (Arch.ofAnyBlocks χ κ) dIn dOut :=
    { toFun := F
      map_add' := fun v v' => Params.ext' (θ := F (v + v')) (η := F v + F v') (add_zero 0).symm
        (fun _ => rfl) (fun _ => rfl) (add_zero 0).symm
      map_smul' := fun c v => Params.ext' (θ := F (c • v)) (η := c • F v) (smul_zero c).symm
        (fun _ => rfl) (fun _ => rfl) (smul_zero c).symm }
  have hsum : ∀ v, Ψ v = ∑ ℓ, blockDir_aku ℓ (v ℓ : Params (oneBlock_aku d (κ ℓ)) _ _) := by
    intro v
    -- `v` is the sum of its components, and `Ψ` is linear
    have h : ∀ ℓ, Ψ (Pi.single ℓ (v ℓ))
        = blockDir_aku ℓ (v ℓ : Params (oneBlock_aku d (κ ℓ)) _ _) := by
      intro ℓ
      refine Params.ext' rfl (fun j => ?_) (fun j => ?_) rfl
      · show ((Pi.single (M := fun ℓ => V ℓ) ℓ (v ℓ) j : V j) :
            Params (oneBlock_aku d (κ j)) (Fin 0) (Fin 0)).read 0
          = Pi.single (M := fun ℓ => Matrix d (κ ℓ).r ℝ) ℓ _ j
        by_cases hj : j = ℓ
        · subst hj
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
          rfl
      · show ((Pi.single (M := fun ℓ => V ℓ) ℓ (v ℓ) j : V j) :
            Params (oneBlock_aku d (κ j)) (Fin 0) (Fin 0)).write 0
          = Pi.single (M := fun ℓ => Matrix (κ ℓ).w d ℝ) ℓ _ j
        by_cases hj : j = ℓ
        · subst hj
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
          rfl
    calc Ψ v = Ψ (∑ ℓ, Pi.single ℓ (v ℓ)) := by rw [Finset.univ_sum_single]
      _ = ∑ ℓ, blockDir_aku ℓ (v ℓ : Params (oneBlock_aku d (κ ℓ)) _ _) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun ℓ _ => h ℓ
  have hinj : Function.Injective Ψ := by
    intro v v' h
    funext ℓ
    refine Subtype.ext (Params.ext' (Subsingleton.elim _ _) (fun j => ?_) (fun j => ?_)
      (by ext _ j; exact j.elim0))
    · rw [Subsingleton.elim j 0]
      exact congrArg (fun η : Params (Arch.ofAnyBlocks χ κ) dIn dOut => η.read ℓ) h
    · rw [Subsingleton.elim j 0]
      exact congrArg (fun η : Params (Arch.ofAnyBlocks χ κ) dIn dOut => η.write ℓ) h
  refine ⟨LinearMap.range Ψ, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [hsum]
    refine Submodule.sum_mem _ fun ℓ _ => ?_
    -- the inclusion of block `ℓ` maps the span of its symmetries into the span
    have h : Submodule.map (blockDir_aku ℓ) (Submodule.span ℝ
        {η | InsideBlocks (oneBlock_aku d (κ ℓ)) (blockParams_aku θ ℓ) η})
        ≤ Submodule.span ℝ {η | InsideBlocks (Arch.ofAnyBlocks χ κ) θ η} := by
      rw [Submodule.map_span_le]
      exact fun η hη => Submodule.subset_span (insideBlocks_blockDir_aku θ ℓ hη)
    exact h (Submodule.mem_map_of_mem (h1 ℓ (v ℓ).2))
  · rintro _ ⟨v, rfl⟩ ℓ h0
    exact h2 ℓ _ (v ℓ).2 h0
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun ℓ _ => h3 ℓ

/-! ### Helpers: generic parameters -/

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `ae_rank_read_cols_ubt` of `Dimension/UpperBoundTransformer.lean`): at
generic parameters, `n ≤ d` distinct columns `c` of the read of block `ℓ` have rank `n`. -/
private theorem ae_rank_read_cols_aku {A : Arch T d L} (μ : Measure (Params A dIn dOut))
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
private theorem ae_col_ne_zero_aku [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (c : A.r ℓ) : ∀ᵐ θ ∂μ, (fun k => θ.read ℓ k c) ≠ 0 := by
  filter_upwards [ae_rank_read_cols_aku μ ℓ (n := Unit) (c := fun _ => c)
    (Function.injective_of_subsingleton _) (Fintype.card_pos (α := d))] with θ hθ h0
  have h : (θ.read ℓ).submatrix id (fun _ : Unit => c) = 0 := by
    ext k _
    exact congrFun h0 k
  rw [h, Matrix.rank_zero, Fintype.card_unit] at hθ
  exact zero_ne_one hθ

omit [Fintype T] [DecidableEq d] in
/-- Helper: at generic parameters the read of a wide analytic
block has the ranks of Lemma B.1. -/
private theorem ae_goodRead_pos_aku [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (s : PosBlockSpec T) (er : s.r ≃ A.r ℓ) (hs : s.Wide d) :
    ∀ᵐ θ ∂μ, GoodRead_pos_aku s ((θ.read ℓ).submatrix id er) := by
  cases s with
  | attention sees H dh K b R =>
    have h1 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_aku μ ℓ
        (er.injective.comp fun _ _ h => Sum.inl_injective (Prod.mk.inj h).2) hs.1
    have h2 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank
          = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_aku μ ℓ
        (er.injective.comp fun _ _ h =>
          Sum.inr_injective (Sum.inr_injective (Prod.mk.inj h).2)) hs.1
    filter_upwards [h1, h2] with θ h1 h2
    exact ⟨h1, h2⟩
  | tanh hid => exact Filter.Eventually.of_forall fun _ => trivial
  | gelu hid => exact Filter.Eventually.of_forall fun _ => trivial
  | swiglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_aku μ ℓ _
    exact h
  | geglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_aku μ ℓ _
    exact h

omit [Fintype T] [DecidableEq d] in
/-- Helper: at generic parameters the read of a wide block of any kind is good. -/
private theorem ae_goodRead_aku [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (s : AnyBlockSpec T) (er : s.r ≃ A.r ℓ) (hs : s.Wide d) :
    ∀ᵐ θ ∂μ, GoodRead_aku s ((θ.read ℓ).submatrix id er) := by
  cases s with
  | analytic s => exact ae_goodRead_pos_aku μ ℓ s er hs
  | relu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er i)) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_aku μ ℓ _
    exact h
  | reluSq hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er i)) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_aku μ ℓ _
    exact h
  | reglu hid =>
    have h1 : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_aku μ ℓ _
    have h2 : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inl i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_aku μ ℓ _
    filter_upwards [h1, h2] with θ h1 h2
    exact ⟨h1, h2⟩

/-- Helper: **the conditions of the upper bounds at generic parameters:** `E` and the writes have
rank `d`, and there is a space of directions of symmetries inside the blocks as in Lemma B.1, of
dimension `∑_ℓ s_ℓ`. -/
private theorem ae_exists_space_aku [Nonempty d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hκ : ∀ ℓ, (κ ℓ).Wide d) (hc : ∀ ℓ, (κ ℓ).Commutes)
    (μ : Measure (Params (Arch.ofAnyBlocks (d := d) χ κ) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, θ.E.rank = Fintype.card d ∧ (∀ ℓ, (θ.write ℓ).rank = Fintype.card d) ∧
      ∃ V : Submodule ℝ (Params (Arch.ofAnyBlocks (d := d) χ κ) dIn dOut),
        V ≤ Submodule.span ℝ {η | InsideBlocks (Arch.ofAnyBlocks χ κ) θ η} ∧
        (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
        Module.finrank ℝ V = ∑ ℓ, (κ ℓ).sym := by
  have h2 : ∀ᵐ θ ∂μ, ∀ ℓ, GoodRead_aku (κ ℓ) (θ.read ℓ) :=
    ae_all_iff.2 fun ℓ => ae_goodRead_aku μ ℓ (κ ℓ) (Equiv.refl _) (hκ ℓ)
  filter_upwards [ae_rank_E_write μ hdIn fun ℓ => card_le_w_aku (κ ℓ) (hκ ℓ), h2] with θ h1 h2
  exact ⟨h1.1, h1.2, exists_space_aku hc θ h2⟩

/-! ### The upper bounds -/

/-- **Theorem 4.3 without normalization.** -/
theorem ae_funDim_add_le_ofAnyBlocks (hd : 1 ≤ Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (hc : ∀ ℓ, (κ ℓ).Commutes)
    (μ : Measure (Params (Arch.ofAnyBlocks (d := d) id κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofAnyBlocks id κ) 0 θ
        + ((L + 1) * Fintype.card d ^ 2 + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofAnyBlocks (d := d) id κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_aku hκ hc μ hdIn] with θ ⟨hE, hw, V, hV, hrw, hdim⟩
  rw [← hdim]
  exact funDim_add_le_skipless_of_insideBlocks θ rfl V hV hrw hE hw

/-- **Theorem 4.3 under pre-RMSNorm,** for any real `ε`. For `ε = 0` this counts the orthogonal
matrices only; the next statement counts `CO(d)`. -/
theorem ae_funDim_add_le_ofAnyBlocks_rmsNorm (hd : 1 ≤ Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (hc : ∀ ℓ, (κ ℓ).Commutes)
    (μ : Measure (Params (Arch.ofAnyBlocks (d := d) (rmsNorm ε) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofAnyBlocks (rmsNorm ε) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofAnyBlocks (d := d) (rmsNorm ε) κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_aku hκ hc μ hdIn] with θ ⟨hE, hw, V, hV, hrw, hdim⟩
  rw [← hdim]
  exact funDim_add_le_skipless_of_insideBlocks_rmsNorm θ ε rfl V hV hrw hE hw

/-- **The sentence after Theorem 4.3, for `ε = 0`,** with `G = CO(d)`: one more dimension for each
hidden state. The paper states it for the analytic kinds of block, here it is for all eight. -/
theorem ae_funDim_add_le_ofAnyBlocks_rmsNorm_zero (hd : 1 ≤ Fintype.card d)
    (hκ : ∀ ℓ, (κ ℓ).Wide d) (hc : ∀ ℓ, (κ ℓ).Commutes)
    (μ : Measure (Params (Arch.ofAnyBlocks (d := d) (rmsNorm 0) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofAnyBlocks (rmsNorm 0) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofAnyBlocks (d := d) (rmsNorm 0) κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_aku hκ hc μ hdIn] with θ ⟨hE, hw, V, hV, hrw, hdim⟩
  rw [← hdim]
  exact funDim_add_le_skipless_of_insideBlocks_rmsNorm_zero θ rfl V hV hrw hE hw

/-- **With identity skips** (skips paper, Theorem 4.2), without normalization. -/
theorem ae_funDim_add_le_residual_ofAnyBlocks (hd : 1 ≤ Fintype.card d)
    (hκ : ∀ ℓ, (κ ℓ).Wide d) (hc : ∀ ℓ, (κ ℓ).Commutes)
    (μ : Measure (Params (Arch.ofAnyBlocks (d := d) id κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofAnyBlocks id κ) 1 θ + (Fintype.card d ^ 2 + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofAnyBlocks (d := d) id κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_aku hκ hc μ hdIn] with θ ⟨hE, _, V, hV, _, hdim⟩
  rw [← hdim]
  exact funDim_add_le_residual_of_insideBlocks θ rfl V hV hE

/-- **With identity skips** (skips paper, Theorem 4.2), under pre-RMSNorm, for any real `ε`. -/
theorem ae_funDim_add_le_residual_ofAnyBlocks_rmsNorm (hd : 1 ≤ Fintype.card d)
    (hκ : ∀ ℓ, (κ ℓ).Wide d) (hc : ∀ ℓ, (κ ℓ).Commutes)
    (μ : Measure (Params (Arch.ofAnyBlocks (d := d) (rmsNorm ε) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofAnyBlocks (rmsNorm ε) κ) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofAnyBlocks (d := d) (rmsNorm ε) κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_aku hκ hc μ hdIn] with θ ⟨hE, _, V, hV, _, hdim⟩
  rw [← hdim]
  exact funDim_add_le_residual_of_insideBlocks_rmsNorm θ ε rfl V hV hE

/-- **With identity skips** (skips paper, Theorem 4.2), under pre-RMSNorm with `ε = 0`. -/
theorem ae_funDim_add_le_residual_ofAnyBlocks_rmsNorm_zero (hd : 1 ≤ Fintype.card d)
    (hκ : ∀ ℓ, (κ ℓ).Wide d) (hc : ∀ ℓ, (κ ℓ).Commutes)
    (μ : Measure (Params (Arch.ofAnyBlocks (d := d) (rmsNorm 0) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofAnyBlocks (rmsNorm 0) κ) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1 + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (Params (Arch.ofAnyBlocks (d := d) (rmsNorm 0) κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_exists_space_aku hκ hc μ hdIn] with θ ⟨hE, _, V, hV, _, hdim⟩
  rw [← hdim]
  exact funDim_add_le_residual_of_insideBlocks_rmsNorm_zero θ rfl V hV hE

end Skips
