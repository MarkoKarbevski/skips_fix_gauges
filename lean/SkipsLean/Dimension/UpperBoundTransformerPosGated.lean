import SkipsLean.Dimension.UpperBoundTransformerPos

/-!
# The upper bounds for networks of attention blocks with a position kernel and gated blocks

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2 and Section 6, for the gated MLP blocks (SwiGLU, GeGLU) among "the
MLP blocks allowed there".

Here, for `Arch.attentionPosGated sees σ χ H dh hid K b` (`Network/TransformerPos.lean`), any
gate activation `σ`, any mask, any position bias, and a position kernel `K` such that, in every
block `ℓ`, every matrix that commutes with a given `d_h × d_h` matrix `R ℓ` commutes with
`K ℓ t s` whenever `t` sees `s`: the bounds of `Dimension/UpperBoundTransformer.lean` for
attention blocks and gated blocks, with
`s = ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ` (the changes of basis inside the heads and the
rescalings of the values of the gated units), at one parameter under the rank conditions and at
almost every parameter, without normalization and under pre-RMSNorm (any `ε`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ : ℝ → ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
variable (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)

omit [Fintype T] [DecidableEq d] in
/-- Helper (copy of the private `analyticOnNhd_det_utp`): the determinant of a square matrix
that depends linearly on the parameters is an analytic function of the parameters. -/
private theorem analyticOnNhd_det_upg {A : Arch T d L} {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ) :
    AnalyticOnNhd ℝ (fun θ => (Φ θ).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ =>
      analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp Φ))

/-- Helper (copy of the private `exists_submatrix_eq_one_utp`): a matrix whose submatrix on the
rows `r` and the columns `c` (both injective) is the identity. -/
private theorem exists_submatrix_eq_one_upg {m p n : Type*} [DecidableEq n] {r : n → m}
    (hr : Function.Injective r) {c : n → p} (hc : Function.Injective c) :
    ∃ M : Matrix m p ℝ, M.submatrix r c = 1 := by
  classical
  refine ⟨Matrix.of fun a b => if ∃ x, r x = a ∧ c x = b then 1 else 0, ?_⟩
  ext x y
  simp [Matrix.one_apply, hr.eq_iff, hc.eq_iff]

omit [Fintype T] [DecidableEq d] in
/-- Helper (copy of the private `ae_rank_read_cols_utp`): at generic parameters, `n ≤ d`
distinct columns `c` of the read of block `ℓ` form a matrix of rank `n`. -/
private theorem ae_rank_read_cols_upg {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) {n : Type*} [Fintype n] [DecidableEq n] {c : n → A.r ℓ}
    (hc : Function.Injective c) (hn : Fintype.card n ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, ((θ.read ℓ).submatrix id c).rank = Fintype.card n := by
  -- `n` rows `ρ`, and the square submatrix of the read on the rows `ρ` and the columns `c`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨M, hM⟩ := exists_submatrix_eq_one_upg ρ.injective hc
  let Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun θ => ((θ.read ℓ).submatrix id c).submatrix ρ id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- it is the identity at the parameter whose read `ℓ` is `M`, so its determinant is not
  -- identically zero, and it is nonzero almost everywhere
  have hne : ∃ θ, (Φ θ).det ≠ 0 := by
    refine ⟨⟨0, Pi.single ℓ M, 0, 0⟩, ?_⟩
    show ((Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ M ℓ).submatrix ρ c).det ≠ 0
    rw [Pi.single_eq_same, hM, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [ae_ne_zero_of_analytic μ (analyticOnNhd_det_upg Φ) hne] with θ hθ
  -- an invertible `n × n` submatrix gives rank `≥ n`, and the rank is at most the width `n`
  have h1 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank = Fintype.card n :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hθ))
  have h2 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank
      ≤ ((θ.read ℓ).submatrix id c).rank :=
    Matrix.rank_submatrix_le _ ρ id
  have h3 := Matrix.rank_le_card_width ((θ.read ℓ).submatrix id c)
  omega

omit [DecidableEq d] in
/-- Helper (copy of the private `ae_rank_QV_utp`): at generic parameters the query matrix and
the value matrix of every head of the first part have rank `d_h`, when `d_h ≤ d`. -/
private theorem ae_rank_QV_upg {B : Arch T d L} {χ : Matrix T d ℝ → Matrix T d ℝ}
    (μ : Measure
      (Params ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).sum B) dIn dOut))
    [μ.IsAddHaarMeasure] (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, (∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ)) ∧
      ∀ ℓ (i : H ℓ),
        ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
          = Fintype.card (dh ℓ) := by
  classical
  -- finitely many conditions, two for each head of each block
  refine (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_).and
    (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_)
  · exact ae_rank_read_cols_upg μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inl k))
      (fun _ _ h => Sum.inl_injective (Prod.mk.inj (Sum.inl_injective h)).2) (hdh ℓ)
  · exact ae_rank_read_cols_upg μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inr (Sum.inr k)))
      (fun _ _ h => Sum.inr_injective (Sum.inr_injective (Prod.mk.inj (Sum.inl_injective h)).2))
      (hdh ℓ)

omit [DecidableEq d] in
/-- Helper (copy of the private `attnPos_part_sum_utp`): `attnPos_part` for the first part
`θ.sumFst` of the parameters of a sum, with the rank conditions read on `θ.sumFst`. -/
private theorem attnPos_part_sum_upg {B : Arch T d L} {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).sum B) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    ∃ V : Submodule ℝ (Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut),
      V ≤ Submodule.span ℝ
        {η | InsideBlocks (Arch.attentionPos sees χ H dh K b) θ.sumFst η} ∧
      (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
      Module.finrank ℝ V
        = ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- the reads of `θ.sumFst.ofPos` are those of `θ.sumFst`
  have h := attnPos_part K b R hcomm (Params.ofPos (K := K) (b := b) θ.sumFst)
    (fun ℓ i => by rw [Params.ofPos_read]; exact hQ ℓ i)
    (fun ℓ i => by rw [Params.ofPos_read]; exact hV ℓ i)
  -- and `θ.sumFst.ofPos` read with the kernel is `θ.sumFst`
  rwa [Params.toPos_ofPos] at h

/-- **The upper bound without skips, without normalization, under the rank conditions:**
`fd + ((L + 1) d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ) ≤ P`. -/
theorem funDim_add_le_skipless_attentionPosGated
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0) :
    funDim (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
            dIn dOut) := by
  -- `V_A`: the changes of basis inside the heads; `V_B`: the rescalings of the values
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_upg K b R hcomm θ hQ hV
  obtain ⟨VB, hVB, hrwB, hdimB⟩ := gated_part_ubt θ.sumSnd hv
  have h := funDim_add_le_skipless_sum_of_insideBlocks θ rfl VA VB hVA hVB hrwA hrwB hE hw
  rwa [hdimA, hdimB] at h

/-- **The upper bound without skips under pre-RMSNorm, under the rank conditions:**
`fd + ((L + 1) d (d − 1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ) ≤ P`, for every `ε`. -/
theorem funDim_add_le_skipless_attentionPosGated_rmsNorm (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0) :
    funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  -- `V_A`: the changes of basis inside the heads; `V_B`: the rescalings of the values
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_upg K b R hcomm θ hQ hV
  obtain ⟨VB, hVB, hrwB, hdimB⟩ := gated_part_ubt θ.sumSnd hv
  have h := funDim_add_le_skipless_sum_of_insideBlocks_rmsNorm θ ε rfl VA VB hVA hVB hrwA hrwB
    hE hw
  rwa [hdimA, hdimB] at h

/-- **The upper bound with identity skips, without normalization, under the rank conditions:**
`fd + (d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ) ≤ P`. -/
theorem funDim_add_le_residual_attentionPosGated
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0) :
    funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
            dIn dOut) := by
  -- `V_A`: the changes of basis inside the heads; `V_B`: the rescalings of the values
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_upg K b R hcomm θ hQ hV
  obtain ⟨VB, hVB, hrwB, hdimB⟩ := gated_part_ubt θ.sumSnd hv
  have h := funDim_add_le_residual_sum_of_insideBlocks θ rfl VA VB hVA hVB hE
  rwa [hdimA, hdimB] at h

/-- **The upper bound with identity skips under pre-RMSNorm, under the rank conditions:**
`fd + (d (d − 1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ) ≤ P`, for every `ε`. -/
theorem funDim_add_le_residual_attentionPosGated_rmsNorm (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0) :
    funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  -- `V_A`: the changes of basis inside the heads; `V_B`: the rescalings of the values
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_upg K b R hcomm θ hQ hV
  obtain ⟨VB, hVB, hrwB, hdimB⟩ := gated_part_ubt θ.sumSnd hv
  have h := funDim_add_le_residual_sum_of_insideBlocks_rmsNorm θ ε rfl VA VB hVA hVB hE
  rwa [hdimA, hdimB] at h

/-- **The upper bound without skips, without normalization, at almost every parameter:** for
`d_in ≥ d`, heads of width `d_h ≤ d` and blocks of total width `H d_h + d_hidden ≥ d`. -/
theorem ae_funDim_add_le_skipless_attentionPosGated [Nonempty d]
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
            dIn dOut) := by
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b).w ℓ) := fun ℓ => by
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hW ℓ
  -- the pointwise bound holds wherever the rank conditions hold
  filter_upwards [ae_rank_E_write μ hdIn hw, ae_rank_QV_upg K b μ hdh, ae_value_ne_zero_ubt μ]
    with θ h1 h2 h3
  exact funDim_add_le_skipless_attentionPosGated K b R hcomm θ h1.1 h1.2 h2.1 h2.2 h3

/-- **The upper bound without skips under pre-RMSNorm, at almost every parameter.** -/
theorem ae_funDim_add_le_skipless_attentionPosGated_rmsNorm [Nonempty d] (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b).w ℓ) :=
    fun ℓ => by
      show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
      rw [Fintype.card_sum, Fintype.card_prod]
      exact hW ℓ
  -- the pointwise bound holds wherever the rank conditions hold
  filter_upwards [ae_rank_E_write μ hdIn hw, ae_rank_QV_upg K b μ hdh, ae_value_ne_zero_ubt μ]
    with θ h1 h2 h3
  exact funDim_add_le_skipless_attentionPosGated_rmsNorm K b R ε hcomm θ h1.1 h1.2 h2.1 h2.2 h3

/-- **The upper bound with identity skips, without normalization, at almost every parameter:**
for `d_in ≥ d` and heads of width `d_h ≤ d`. -/
theorem ae_funDim_add_le_residual_attentionPosGated [Nonempty d]
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
            dIn dOut) := by
  -- the pointwise bound holds wherever the rank conditions hold
  filter_upwards [ae_rank_E_ubt μ hdIn, ae_rank_QV_upg K b μ hdh, ae_value_ne_zero_ubt μ]
    with θ h1 h2 h3
  exact funDim_add_le_residual_attentionPosGated K b R hcomm θ h1 h2.1 h2.2 h3

/-- **The upper bound with identity skips under pre-RMSNorm, at almost every parameter.** -/
theorem ae_funDim_add_le_residual_attentionPosGated_rmsNorm [Nonempty d] (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  -- the pointwise bound holds wherever the rank conditions hold
  filter_upwards [ae_rank_E_ubt μ hdIn, ae_rank_QV_upg K b μ hdh, ae_value_ne_zero_ubt μ]
    with θ h1 h2 h3
  exact funDim_add_le_residual_attentionPosGated_rmsNorm K b R ε hcomm θ h1 h2.1 h2.2 h3

end Skips
