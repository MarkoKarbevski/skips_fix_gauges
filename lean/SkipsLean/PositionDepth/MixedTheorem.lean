import SkipsLean.PositionDepth.MixedUpper
import SkipsLean.EqualRows.TheoremRMS

/-!
# Theorem D.1: any depth, all kinds of block, masks, position biases and rotary embeddings

Paper (dimension paper), Theorem D.1 (Any depth, in general): "Let `d_in, d_out ≥ d_model ≥ 2`, and
consider networks without bias vectors whose blocks are, in any order, `tanh`, GELU, SwiGLU and
GeGLU blocks with at least `d_model` hidden units, and attention blocks with heads of width `d_h ≤
d_model` and total width `H d_h ≥ d_model`. In every attention block let every token attend to
itself, and let some token attend to another one, or to the two tokens before it if `𝓡 ≠ I`. In the
cases (n), (+) and (0), the functional dimension at generic parameters is `P − (L+1) dim G − s`."

The networks are those of `PositionDepth/MixedSpec.lean`: every attention block has its own mask,
position kernel, matrix `𝓡` and position bias, and the conditions on the tokens (`Tokens`) are asked
of attention blocks only, so networks of MLP blocks are allowed on one token. The proof for `ε > 0`
is the one of the paper, near equal rows, as in the other two cases.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Nonempty T] [Fintype d]
  [DecidableEq d] [Fintype dIn] [Fintype dOut]
variable {ε : ℝ} {κ : Fin L → PosBlockSpec T}

/-! ### Helpers: the blocks of `Arch.ofPosBlocks`, kind by kind -/

/-- Helper: the map of every kind of block is real-analytic. -/
private theorem analyticOnNhd_f_mxt {T : Type u} [Fintype T] (s : PosBlockSpec T) :
    AnalyticOnNhd ℝ s.f Set.univ := by
  -- the named architectures with one block, and with `d = Unit` (not used by the map of a block)
  cases s with
  | attention sees H dh K b R =>
    exact analyticOnNhd_f_attentionPos (d := Unit) sees id (fun _ : Fin 1 => H) (fun _ => dh)
      (fun _ => K) (fun _ => b) 0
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

omit [DecidableEq d] in
/-- Helper: the heads of an attention block of total width at least `d ≥ 2` have positive width. -/
private theorem nonempty_width_mxt {H p : Type} [Fintype H] [Fintype p]
    (hd : 2 ≤ Fintype.card d) (hW : Fintype.card d ≤ Fintype.card H * Fintype.card p) :
    Nonempty p := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [Fintype.card_eq_zero (α := p), mul_zero] at hW
  omega

/-- Helper: **the case distinction for the proof without normalization and for `ε = 0`:** a block of
any architecture that has the map of the specification `s` has a `BlockData` with `s.sym`
dimensions of symmetries. -/
private theorem nonempty_blockData_mxt (A : Arch T d L) (k : Fin L) (s : PosBlockSpec T)
    (er : A.r k ≃ s.r) (ew : A.w k ≃ s.w)
    (hf : ∀ M t p, A.f k M t p = s.f (M.submatrix id er.symm) t (ew p))
    (z : Bool) (hs : s.Wide d) (ht : s.Tokens) (hd : 2 ≤ Fintype.card d)
    (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ)) (hO : O ∈ nhds (rowsEq T v')) :
    Nonempty (BlockData A k z (symDim z d + s.sym) O) := by
  classical
  cases s with
  | attention sees H dh K b R =>
    obtain ⟨hrefl, t, s₁, s₂, hK⟩ := ht
    exact nonempty_blockData_attentionPos z sees hrefl H dh K b ⟨er, ew, hf⟩ t s₁ s₂ hK.ne₁ hK.ne₂
      hK.sees₁ hK.sees₂ R (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0)
      (hK.ne_zero 0 (nonempty_width_mxt hd hs.2)) hd hs.1 hs.2 v' hv' O hO
  | tanh hid => exact nonempty_blockData_tanh z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | gelu hid => exact nonempty_blockData_gelu z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | swiglu hid => exact nonempty_blockData_swiglu z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | geglu hid => exact nonempty_blockData_geglu z hid ⟨er, ew, hf⟩ hd hs v' hv' O hO

/-- Helper: **the case distinction for `ε > 0`:** a block of any architecture that has the map of
the specification `s` has a `BlockDataRMS` with `s.sym` dimensions of symmetries. -/
private theorem nonempty_blockDataRMS_mxt (hε : 0 < ε) (A : Arch T d L) (k : Fin L)
    (s : PosBlockSpec T) (er : A.r k ≃ s.r) (ew : A.w k ≃ s.w)
    (hf : ∀ M t p, A.f k M t p = s.f (M.submatrix id er.symm) t (ew p))
    (hs : s.Wide d) (ht : s.Tokens) (hd : 2 ≤ Fintype.card d)
    (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ)) (hO : O ∈ nhds (rowsEq T v')) :
    Nonempty (BlockDataRMS A k ε (Fintype.card d * (Fintype.card d - 1) / 2 + s.sym) O) := by
  classical
  cases s with
  | attention sees H dh K b R =>
    obtain ⟨hrefl, t, s₁, s₂, hK⟩ := ht
    exact nonempty_blockDataRMS_attentionPos hε sees hrefl H dh K b ⟨er, ew, hf⟩ t s₁ s₂ hK.ne₁
      hK.ne₂ hK.sees₁ hK.sees₂ R (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0)
      (hK.ne_zero 0 (nonempty_width_mxt hd hs.2)) hd hs.1 hs.2 v' hv' O hO
  | tanh hid => exact nonempty_blockDataRMS_tanh hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | gelu hid => exact nonempty_blockDataRMS_gelu hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | swiglu hid => exact nonempty_blockDataRMS_swiglu hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | geglu hid => exact nonempty_blockDataRMS_geglu hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO

/-! ### Helpers: the blocks keep equal rows -/

/-- Helper: `tanh` vanishes only at `0`. -/
private theorem tanh_zero_mxt (z : ℝ) (h : Real.tanh z = 0) : z = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h
  exact h.resolve_right (Real.cosh_pos z).ne'

/-- Helper: GELU vanishes only at `0`. -/
private theorem gelu_zero_mxt (z : ℝ) (h : gelu z = 0) : z = 0 :=
  (mul_eq_zero.1 h).resolve_right (gaussCdf_pos z).ne'

/-- Helper: SiLU vanishes only at `0`. -/
private theorem silu_zero_mxt (z : ℝ) (h : silu z = 0) : z = 0 :=
  (div_eq_zero_iff.1 h).resolve_right (by positivity)

omit [Fintype T] [Nonempty T] [Fintype d] [DecidableEq d] in
/-- Helper: whether a block keeps equal rows depends only on its map, up to the names of the columns
of the read and the rows of the write. -/
private theorem keepsEqualRows_transfer_mxt {A : Arch T d L} {k : Fin L} {L' : ℕ}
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

omit [Nonempty T] [DecidableEq d] in
/-- Helper: every wide block with the conditions on the tokens keeps equal rows. -/
private theorem keepsEqualRows_mxt (hd : 2 ≤ Fintype.card d) (A : Arch T d L) (k : Fin L)
    (s : PosBlockSpec T) (er : A.r k ≃ s.r) (ew : A.w k ≃ s.w)
    (hf : ∀ M t p, A.f k M t p = s.f (M.submatrix id er.symm) t (ew p))
    (hs : s.Wide d) (ht : s.Tokens) : KeepsEqualRows A k := by
  classical
  -- `s` as the one block of a network of attention and MLP (or gated) blocks, one part empty; the
  -- networks with an MLP block get the mask by which every token attends only to itself
  have hk : ∀ hid : Type, ∀ [Fintype hid], Fintype.card d ≤ Fintype.card hid →
      AttentionOrMlp d (fun _ : Fin 1 => Empty) (fun _ => Empty) (fun _ => hid) := fun hid _ h =>
    ⟨fun _ => by simp, fun _ => Or.inr ⟨inferInstance, h⟩⟩
  cases s with
  | attention sees H dh K b R =>
    exact keepsEqualRows_transfer_mxt (j := 0)
      (B := Arch.attentionPosMlp sees Real.tanh id (fun _ : Fin 1 => H) (fun _ => dh)
        (fun _ => Empty) (fun _ => K) fun _ => b)
      (er.trans (Equiv.sumEmpty (H × (dh ⊕ (dh ⊕ dh))) Empty).symm)
      (ew.trans (Equiv.sumEmpty (H × dh) Empty).symm) hf
      (keepsEqualRows_attentionPosMlp tanh_zero_mxt id hd
        ⟨fun _ => hs.1, fun _ => Or.inl ⟨inferInstance, hs.2⟩⟩ ht.1 0)
  | tanh hid =>
    exact keepsEqualRows_transfer_mxt (j := 0)
      (B := Arch.attentionMlp (fun t t' : T => t = t') Real.tanh id (fun _ : Fin 1 => Empty)
        (fun _ => Empty) fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) hid).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionMlp tanh_zero_mxt id hd (hk hid hs) (fun _ => rfl) 0)
  | gelu hid =>
    exact keepsEqualRows_transfer_mxt (j := 0)
      (B := Arch.attentionMlp (fun t t' : T => t = t') gelu id (fun _ : Fin 1 => Empty)
        (fun _ => Empty) fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) hid).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionMlp gelu_zero_mxt id hd (hk hid hs) (fun _ => rfl) 0)
  | swiglu hid =>
    exact keepsEqualRows_transfer_mxt (j := 0)
      (B := Arch.attentionGated (fun t t' : T => t = t') silu id (fun _ : Fin 1 => Empty)
        (fun _ => Empty) fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) (hid ⊕ hid)).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionGated silu_zero_mxt id hd (hk hid hs) (fun _ => rfl) 0)
  | geglu hid =>
    exact keepsEqualRows_transfer_mxt (j := 0)
      (B := Arch.attentionGated (fun t t' : T => t = t') gelu id (fun _ : Fin 1 => Empty)
        (fun _ => Empty) fun _ => hid)
      (er.trans (Equiv.emptySum (Empty × (Empty ⊕ (Empty ⊕ Empty))) (hid ⊕ hid)).symm)
      (ew.trans (Equiv.emptySum (Empty × Empty) hid).symm) hf
      (keepsEqualRows_attentionGated gelu_zero_mxt id hd (hk hid hs) (fun _ => rfl) 0)

/-! ### The values -/

/-- Helper: **one good parameter,** without normalization (`z = false`) and for `ε = 0`
(`z = true`), from the data of the blocks. -/
private theorem exists_good_mxt (z : Bool) (hκ : ∀ ℓ, (κ ℓ).Wide d) (ht : ∀ ℓ, (κ ℓ).Tokens)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ (θ : Params (Arch.ofPosBlocks (d := d) (chi0 z) κ) dIn dOut) (v : d → ℝ),
      GoodAt (Arch.ofPosBlocks (chi0 z) κ) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (κ ℓ).sym) :=
  exists_goodAt_zero (Arch.ofPosBlocks (d := d) (chi0 z) κ) z rfl
    (fun ℓ => analyticOnNhd_f_mxt (κ ℓ)) hd hdOut (fun ℓ => (κ ℓ).sym) fun k v' hv' O hO =>
      nonempty_blockData_mxt _ k (κ k) (Equiv.refl _) (Equiv.refl _) (fun _ _ _ => rfl) z (hκ k)
        (ht k) hd v' hv' O hO

/-- **Theorem D.1 without normalization.** -/
theorem ae_funDim_ofPosBlocks (hκ : ∀ ℓ, (κ ℓ).Wide d) (ht : ∀ ℓ, (κ ℓ).Tokens)
    (μ : Measure (Params (Arch.ofPosBlocks (d := d) id κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofPosBlocks id κ) 0 θ
        + ((L + 1) * Fintype.card d ^ 2 + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofPosBlocks (d := d) id κ) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mxt (dIn := dIn) false hκ ht hd hdOut
  have h1 := ae_finrank_le_funDim_of_goodAt (Arch.ofPosBlocks (d := d) id κ) rfl
    (fun ℓ => analyticOnNhd_f_mxt (κ ℓ)) hd hdIn θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_ofPosBlocks (by omega) hκ (fun ℓ => (ht ℓ).commutes) μ hdIn]
    with θ h1 h2
  exact le_antisymm h2 h1

/-- **Theorem D.1 under pre-RMSNorm with `ε > 0`.** -/
theorem ae_funDim_ofPosBlocks_rmsNorm (hε : 0 < ε) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (ht : ∀ ℓ, (κ ℓ).Tokens)
    (μ : Measure (Params (Arch.ofPosBlocks (d := d) (rmsNorm ε) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofPosBlocks (rmsNorm ε) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofPosBlocks (d := d) (rmsNorm ε) κ) dIn dOut) := by
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.ofPosBlocks (d := d) (rmsNorm ε) κ).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_mxt (κ ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_goodAt_zero_rmsNorm (dIn := dIn) (dOut := dOut)
    (Arch.ofPosBlocks (d := d) (rmsNorm ε) κ) hε rfl hf hd hdOut (fun ℓ => (κ ℓ).sym)
    fun k v' hv' O hO => nonempty_blockDataRMS_mxt hε _ k (κ k) (Equiv.refl _) (Equiv.refl _)
      (fun _ _ _ => rfl) (hκ k) (ht k) hd v' hv' O hO
  have h1 := ae_finrank_le_funDim_of_goodAt_rmsNorm (Arch.ofPosBlocks (d := d) (rmsNorm ε) κ) hε
    rfl hf hd hdIn θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_ofPosBlocks_rmsNorm (by omega) hκ
    (fun ℓ => (ht ℓ).commutes) μ hdIn] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Theorem D.1 under pre-RMSNorm with `ε = 0`.** -/
theorem ae_funDim_ofPosBlocks_rmsNorm_zero (hκ : ∀ ℓ, (κ ℓ).Wide d) (ht : ∀ ℓ, (κ ℓ).Tokens)
    (μ : Measure (Params (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofPosBlocks (rmsNorm 0) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) dIn dOut) := by
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mxt (dIn := dIn) true hκ ht hd hdOut
  have h1 := ae_finrank_le_funDim_of_goodAt_zero (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) rfl
    (fun ℓ => analyticOnNhd_f_mxt (κ ℓ)) hd hdIn
    (fun ℓ => keepsEqualRows_mxt hd _ ℓ (κ ℓ) (Equiv.refl _) (Equiv.refl _)
      (fun _ _ _ => rfl) (hκ ℓ) (ht ℓ)) θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_ofPosBlocks_rmsNorm_zero hd hκ
    (fun ℓ => (ht ℓ).commutes) μ hdIn] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Theorem D.1 under pre-RMSNorm with `ε = 0`, with the inputs at which the network is defined:**
the functional dimension over the batches of these inputs, the paper's functional dimension in this
case, has the same value. -/
theorem ae_funDimAdm_ofPosBlocks_rmsNorm_zero (hκ : ∀ ℓ, (κ ℓ).Wide d) (ht : ∀ ℓ, (κ ℓ).Tokens)
    (μ : Measure (Params (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDimAdm (Arch.ofPosBlocks (rmsNorm 0) κ) 0
          (inputsDefined (Arch.ofPosBlocks (rmsNorm 0) κ) 0) θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) dIn dOut) := by
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.ofPosBlocks (d := d) (rmsNorm 0) κ).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_mxt (κ ℓ)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mxt (dIn := dIn) true hκ ht hd hdOut
  -- batches near an input with equal rows at which the network is defined
  obtain ⟨ξ, -, hae⟩ := exists_ae_exists_batch_of_goodAt_zero
    (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) rfl hf hd hdIn
    (fun ℓ => keepsEqualRows_mxt hd _ ℓ (κ ℓ) (Equiv.refl _) (Equiv.refl _)
      (fun _ _ _ => rfl) (hκ ℓ) (ht ℓ)) θ₀ v _ hgood μ
  filter_upwards [hae, ae_funDim_ofPosBlocks_rmsNorm_zero hκ ht μ hd hdIn hdOut] with θ h1 h2
  have hN : inputsDefined (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) 0 θ ∈ nhds (rowsEq T ξ) :=
    (isOpen_inputsDefined (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) 0 rfl hf θ).mem_nhds h1.1
  obtain ⟨n, X, hX, hr⟩ := h1.2 _ hN
  have hr' : Module.finrank ℝ (Params (Arch.ofPosBlocks (d := d) (rmsNorm 0) κ) dIn dOut)
      ≤ jacobianRank (Arch.ofPosBlocks (rmsNorm 0) κ) 0 X θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, (κ ℓ).sym) := hr
  rw [funDimAdm_eq_funDim_of_batch X hX (by omega)]
  exact h2

end Skips
