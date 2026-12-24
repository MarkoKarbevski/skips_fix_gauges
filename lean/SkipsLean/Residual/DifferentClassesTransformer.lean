import SkipsLean.Tame.Networks
import SkipsLean.Residual.SkiplessEndsTransformer
import SkipsLean.Residual.DifferentClassesCriterion
import SkipsLean.Residual.DepthTransformer
import SkipsLean.Residual.DepthTransformerGated
import SkipsLean.Residual.DepthTransformerRMS
import SkipsLean.Residual.DepthTransformerGatedRMS

/-!
# Residual and skipless transformers: different function classes

Paper (skips paper): Theorem 4.11 (Different function classes), part (i): "For analytic blocks,
with or without pre-RMSNorm, a residual network at generic parameters equals no skipless network
of the same widths, and is not a pointwise limit of such networks." Theorem A.28 (ii): "With an
embedding and a readout, the same holds for networks of analytic blocks of any depth `L ≥ 1`, also
under pre-RMSNorm with `ε > 0`." Theorem A.28 (iv): "almost every choice of weights of the
residual network `F` has a finite set `X` of inputs and a `δ > 0` such that every such skipless
network `G` has `‖G(x) − F(x)‖ ≥ δ` at some `x ∈ X`."

Here for the networks of `Network/Transformer.lean`: `L ≥ 1` blocks that are attention blocks and
MLP blocks (`Arch.attentionMlp`), or attention blocks and gated blocks (`Arch.attentionGated`), in
any order, heads of width `1 ≤ d_h ≤ d`, blocks of any widths, `d_in, d_out ≥ d ≥ 2`, a mask with a
token that sees itself and another token; for every activation with the conclusion of Lemma B.3,
and named for tanh, GELU, SwiGLU and GeGLU blocks. The skipless network has the same architecture;
its parameters `η` are any. The twins: `Residual/DifferentClasses.lean`, `DifferentClassesRMS.lean`
(MLP and gated blocks), `Residual/DifferentClassesAttention.lean` (attention blocks). Sard's
theorem is `Tame/Sard.lean`. The property of definable sets, `ClosureNullOfNull`, is proved for the
named blocks in `Tame/Networks.lean`; the theorems on a general activation take it as a hypothesis.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)] {σ σ' : ℝ → ℝ} {ε : ℝ}


/-! ### Attention blocks and MLP blocks -/

omit [Fintype d] [DecidableEq d] in
/-- The blocks of a network of attention blocks and MLP blocks are real-analytic. -/
private theorem analyticOnNhd_f_attentionMlp_dct (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid).f ℓ) Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attention sees χ H dh ℓ) (analyticOnNhd_f_mlp hσa ℓ)

/-- The two ingredients of Lemma A.26 for attention blocks and MLP blocks without normalization
(proof of Theorem A.28 (ii)): a bound `r₀ = P − 2 d² − s` on the rank of the Jacobian of the
skipless network at every parameter and on every batch, and one residual parameter `θ₀` whose
functional dimension `P − d² − s` exceeds it (as `d ≥ 2`). -/
private theorem exists_rank_gap_attentionMlp_dct (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ r₀ : ℕ, (∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
        (η : Params (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut),
        jacobianRank (Arch.attentionMlp sees σ id H dh hid) 0 X η ≤ r₀) ∧
      ∃ θ₀ : Params (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut,
        r₀ < funDim (Arch.attentionMlp sees σ id H dh hid) 1 θ₀ := by
  classical
  -- one residual parameter `θ₀` of the functional dimension of Theorem 4.7
  obtain ⟨θ₀, hθ₀⟩ := (ae_funDim_attentionMlp_residual hσ hσa hU μ hd hdIn hdOut hdh
    hdh0 t₁ t₂ h12 hs2 hs1).exists
  -- the bound on the rank of the skipless network at every parameter, on every batch
  have hbound := fun (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
      (η : Params (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut) =>
    jacobianRank_add_le_skipless_ends_attentionMlp hσa hL hdIn hdOut hdh η X
  have h0 := hbound 0 (fun i => i.elim0) θ₀
  -- `k = d² ≥ 1`, so `P − 2 k − s < P − k − s`
  have hk : 1 ≤ Fintype.card d ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨Module.finrank ℝ (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut)
    - (2 * Fintype.card d ^ 2
      + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2),
    fun n X η => ?_, θ₀, ?_⟩
  · have := hbound n X η
    omega
  · generalize Fintype.card d ^ 2 = k at hθ₀ h0 hk ⊢
    omega

/-- The two ingredients of Lemma A.26 for attention blocks and MLP blocks under pre-RMSNorm with
`ε > 0` (proof of Theorem A.28 (ii)): a bound `r₀ = P − d (d − 1) − s` on the rank of the Jacobian
of the skipless network at every parameter and on every batch, and one residual parameter `θ₀` whose
functional dimension `P − d (d − 1) / 2 − s` exceeds it (as `d ≥ 2`). -/
private theorem exists_rank_gap_attentionMlp_rmsNorm_dct (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ r₀ : ℕ, (∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
        (η : Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut),
        jacobianRank (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 0 X η ≤ r₀) ∧
      ∃ θ₀ : Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut,
        r₀ < funDim (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1 θ₀ := by
  classical
  -- one residual parameter `θ₀` of the functional dimension of Theorem 4.7
  obtain ⟨θ₀, hθ₀⟩ := (ae_funDim_attentionMlp_residual_rmsNorm hε hσ hσa hU μ hd hdIn hdOut hdh
    hdh0 t₁ t₂ h12 hs2 hs1).exists
  -- the bound on the rank of the skipless network at every parameter, on every batch
  have hbound := fun (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
      (η : Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut) =>
    jacobianRank_add_le_skipless_ends_attentionMlp_rmsNorm hε hσa hL hdIn hdOut hdh η X
  have h0 := hbound 0 (fun i => i.elim0) θ₀
  -- `k = d (d − 1) ≥ 2`, so `k / 2 < k`
  have hk : 2 ≤ Fintype.card d * (Fintype.card d - 1) :=
    le_trans (by norm_num) (Nat.mul_le_mul hd (by omega : 1 ≤ Fintype.card d - 1))
  refine ⟨Module.finrank ℝ (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut)
    - (Fintype.card d * (Fintype.card d - 1)
      + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2),
    fun n X η => ?_, θ₀, ?_⟩
  · have := hbound n X η
    omega
  · generalize Fintype.card d * (Fintype.card d - 1) = k at hθ₀ h0 hk ⊢
    omega

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and MLP blocks, without normalization** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attentionMlp
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut,
      eval (Arch.attentionMlp sees σ id H dh hid) 1 θ
        ≠ eval (Arch.attentionMlp sees σ id H dh hid) 0 η := by
  -- Lemma A.26 (i) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionMlp_dct hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_forall_eval_ne_of_jacobianRank_lt
    (Arch.attentionMlp sees σ id H dh hid) 1
    (Arch.attentionMlp sees σ id H dh hid) 0
    (analyticOnNhd_f_attentionMlp_dct hσa id) analyticOnNhd_id
    (analyticOnNhd_f_attentionMlp_dct hσa id) analyticOnNhd_id
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and MLP blocks, without
normalization, given the property of definable sets:** there is a finite batch `X` such that for
almost every `θ` some `δ > 0` has, for every skipless network `η` of the same widths,
`‖F_θ(x) − G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionMlp
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params
          (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionMlp sees σ id H dh hid) 1 θ (X i)
          - eval (Arch.attentionMlp sees σ id H dh hid) 0 η (X i)‖ := by
  -- Lemma A.26 (ii) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionMlp_dct hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact exists_batch_ae_exists_pos_le_norm_sub_of_jacobianRank_lt
    (Arch.attentionMlp sees σ id H dh hid) 1
    (Arch.attentionMlp sees σ id H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionMlp_dct hσa id) analyticOnNhd_id
    (analyticOnNhd_f_attentionMlp_dct hσa id) analyticOnNhd_id
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and MLP blocks, without normalization, given the property of definable sets**
(Theorem A.28 (iv), Definition A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attentionMlp
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) 0 :
        Params (Arch.attentionMlp (T := T) (d := d) sees σ id H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionMlp sees σ id H dh hid) 1 θ) := by
  -- Theorem A.28 (iv) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionMlp_dct hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_not_isPointwiseLimit_of_jacobianRank_lt
    (Arch.attentionMlp sees σ id H dh hid) 1
    (Arch.attentionMlp sees σ id H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionMlp_dct hσa id) analyticOnNhd_id
    (analyticOnNhd_f_attentionMlp_dct hσa id) analyticOnNhd_id
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and MLP blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attentionMlp_rmsNorm (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut,
      eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1 θ
        ≠ eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 0 η := by
  -- Lemma A.26 (i) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionMlp_rmsNorm_dct hε hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_forall_eval_ne_of_jacobianRank_lt
    (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1
    (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 0
    (analyticOnNhd_f_attentionMlp_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    (analyticOnNhd_f_attentionMlp_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and MLP blocks, under pre-RMSNorm
with `ε > 0`, given the property of definable sets:** there is a finite batch `X` such that for
almost every `θ` some `δ > 0` has, for every skipless network `η` of the same widths,
`‖F_θ(x) − G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionMlp_rmsNorm (hε : 0 < ε)
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params
          (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1 θ (X i)
          - eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 0 η (X i)‖ := by
  -- Lemma A.26 (ii) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionMlp_rmsNorm_dct hε hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact exists_batch_ae_exists_pos_le_norm_sub_of_jacobianRank_lt
    (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1
    (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionMlp_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    (analyticOnNhd_f_attentionMlp_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and MLP blocks, under pre-RMSNorm with `ε > 0`, given the property of definable
sets** (Theorem A.28 (iv), Definition A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attentionMlp_rmsNorm (hε : 0 < ε)
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : UnitsRigid σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) 0 :
        Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1 θ) := by
  -- Theorem A.28 (iv) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionMlp_rmsNorm_dct hε hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_not_isPointwiseLimit_of_jacobianRank_lt
    (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1
    (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionMlp_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    (analyticOnNhd_f_attentionMlp_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and tanh blocks, without normalization** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_tanh
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut,
      eval (Arch.attentionMlp sees Real.tanh id H dh hid) 1 θ
        ≠ eval (Arch.attentionMlp sees Real.tanh id H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionMlp
    hasDerivAt_tanh analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and tanh blocks, without normalization** (Theorem A.28 (iv), Definition A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attention_tanh
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) 0 :
        Params (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionMlp sees Real.tanh id H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionMlp (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_tanh ℓ)) preservesPfaffian_id X)
    hasDerivAt_tanh analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and tanh blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_tanh_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut,
      eval (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 1 θ
        ≠ eval (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionMlp_rmsNorm hε
    hasDerivAt_tanh analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and tanh blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (iv), Definition
A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attention_tanh_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) 0 :
        Params (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm ε) H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionMlp sees Real.tanh (rmsNorm ε) H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionMlp_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_tanh ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_tanh analyticOnNhd_tanh (tanh_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and GELU blocks, without normalization** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_gelu
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut,
      eval (Arch.attentionMlp sees gelu id H dh hid) 1 θ
        ≠ eval (Arch.attentionMlp sees gelu id H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionMlp
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and GELU blocks, without normalization** (Theorem A.28 (iv), Definition A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attention_gelu
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) 0 :
        Params (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionMlp sees gelu id H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionMlp (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_gelu ℓ)) preservesPfaffian_id X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and GELU blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_gelu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut,
      eval (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 1 θ
        ≠ eval (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionMlp_rmsNorm hε
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and GELU blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (iv), Definition
A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attention_gelu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) 0 :
        Params (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionMlp sees gelu (rmsNorm ε) H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionMlp_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_mlp isPfaffianOne_gelu ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_unitsRigid _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1


/-! ### Attention blocks and gated blocks -/

omit [Fintype d] [DecidableEq d] in
/-- The blocks of a network of attention blocks and gated blocks are real-analytic. -/
private theorem analyticOnNhd_f_attentionGated_dct (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid).f ℓ) Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attention sees χ H dh ℓ) (analyticOnNhd_f_gated hσa ℓ)

/-- The two ingredients of Lemma A.26 for attention blocks and gated blocks without normalization
(proof of Theorem A.28 (ii)): a bound `r₀ = P − 2 d² − s` on the rank of the Jacobian of the
skipless network at every parameter and on every batch, and one residual parameter `θ₀` whose
functional dimension `P − d² − s` exceeds it (as `d ≥ 2`). -/
private theorem exists_rank_gap_attentionGated_dct (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ r₀ : ℕ, (∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
        (η : Params (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut),
        jacobianRank (Arch.attentionGated sees σ id H dh hid) 0 X η ≤ r₀) ∧
      ∃ θ₀ : Params (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut,
        r₀ < funDim (Arch.attentionGated sees σ id H dh hid) 1 θ₀ := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- one residual parameter `θ₀` of the functional dimension of Theorem 4.7
  obtain ⟨θ₀, hθ₀⟩ := (ae_funDim_attentionGated_residual hσ hσa hU μ hd hdIn hdOut hdh
    hdh0 t₁ t₂ h12 hs2 hs1).exists
  -- the bound on the rank of the skipless network at every parameter, on every batch
  have hbound := fun (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
      (η : Params (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut) =>
    jacobianRank_add_le_skipless_ends_attentionGated hσa hL hdIn hdOut hdh η X
  have h0 := hbound 0 (fun i => i.elim0) θ₀
  -- `k = d² ≥ 1`, so `P − 2 k − s < P − k − s`
  have hk : 1 ≤ Fintype.card d ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨Module.finrank ℝ (Params
      (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut)
    - (2 * Fintype.card d ^ 2
      + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ))),
    fun n X η => ?_, θ₀, ?_⟩
  · have := hbound n X η
    omega
  · generalize Fintype.card d ^ 2 = k at hθ₀ h0 hk ⊢
    omega

/-- The two ingredients of Lemma A.26 for attention blocks and gated blocks under pre-RMSNorm with
`ε > 0` (proof of Theorem A.28 (ii)): a bound `r₀ = P − d (d − 1) − s` on the rank of the Jacobian
of the skipless network at every parameter and on every batch, and one residual parameter `θ₀` whose
functional dimension `P − d (d − 1) / 2 − s` exceeds it (as `d ≥ 2`). -/
private theorem exists_rank_gap_attentionGated_rmsNorm_dct (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ r₀ : ℕ, (∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
        (η : Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut),
        jacobianRank (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 0 X η ≤ r₀) ∧
      ∃ θ₀ : Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut,
        r₀ < funDim (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1 θ₀ := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.mp (by omega)
  -- one residual parameter `θ₀` of the functional dimension of Theorem 4.7
  obtain ⟨θ₀, hθ₀⟩ := (ae_funDim_attentionGated_residual_rmsNorm hε hσ hσa hU μ hd hdIn hdOut hdh
    hdh0 t₁ t₂ h12 hs2 hs1).exists
  -- the bound on the rank of the skipless network at every parameter, on every batch
  have hbound := fun (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
      (η : Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut) =>
    jacobianRank_add_le_skipless_ends_attentionGated_rmsNorm hε hσa hL hdIn hdOut hdh η X
  have h0 := hbound 0 (fun i => i.elim0) θ₀
  -- `k = d (d − 1) ≥ 2`, so `k / 2 < k`
  have hk : 2 ≤ Fintype.card d * (Fintype.card d - 1) :=
    le_trans (by norm_num) (Nat.mul_le_mul hd (by omega : 1 ≤ Fintype.card d - 1))
  refine ⟨Module.finrank ℝ (Params
      (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut)
    - (Fintype.card d * (Fintype.card d - 1)
      + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ))),
    fun n X η => ?_, θ₀, ?_⟩
  · have := hbound n X η
    omega
  · generalize Fintype.card d * (Fintype.card d - 1) = k at hθ₀ h0 hk ⊢
    omega

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and gated blocks, without normalization** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attentionGated
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut,
      eval (Arch.attentionGated sees σ id H dh hid) 1 θ
        ≠ eval (Arch.attentionGated sees σ id H dh hid) 0 η := by
  -- Lemma A.26 (i) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionGated_dct hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_forall_eval_ne_of_jacobianRank_lt
    (Arch.attentionGated sees σ id H dh hid) 1
    (Arch.attentionGated sees σ id H dh hid) 0
    (analyticOnNhd_f_attentionGated_dct hσa id) analyticOnNhd_id
    (analyticOnNhd_f_attentionGated_dct hσa id) analyticOnNhd_id
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and gated blocks, without
normalization, given the property of definable sets:** there is a finite batch `X` such that for
almost every `θ` some `δ > 0` has, for every skipless network `η` of the same widths,
`‖F_θ(x) − G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionGated
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params
          (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionGated sees σ id H dh hid) 1 θ (X i)
          - eval (Arch.attentionGated sees σ id H dh hid) 0 η (X i)‖ := by
  -- Lemma A.26 (ii) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionGated_dct hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact exists_batch_ae_exists_pos_le_norm_sub_of_jacobianRank_lt
    (Arch.attentionGated sees σ id H dh hid) 1
    (Arch.attentionGated sees σ id H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionGated_dct hσa id) analyticOnNhd_id
    (analyticOnNhd_f_attentionGated_dct hσa id) analyticOnNhd_id
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and gated blocks, without normalization, given the property of definable sets**
(Theorem A.28 (iv), Definition A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attentionGated
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) 0 :
        Params (Arch.attentionGated (T := T) (d := d) sees σ id H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionGated sees σ id H dh hid) 1 θ) := by
  -- Theorem A.28 (iv) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionGated_dct hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_not_isPointwiseLimit_of_jacobianRank_lt
    (Arch.attentionGated sees σ id H dh hid) 1
    (Arch.attentionGated sees σ id H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionGated_dct hσa id) analyticOnNhd_id
    (analyticOnNhd_f_attentionGated_dct hσa id) analyticOnNhd_id
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and gated blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (ii)): at
generic parameters the residual network computes a function that no skipless network of the same
widths computes. -/
theorem ae_forall_eval_residual_ne_skipless_attentionGated_rmsNorm (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut,
      eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1 θ
        ≠ eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 0 η := by
  -- Lemma A.26 (i) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionGated_rmsNorm_dct hε hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_forall_eval_ne_of_jacobianRank_lt
    (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1
    (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 0
    (analyticOnNhd_f_attentionGated_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    (analyticOnNhd_f_attentionGated_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem A.28 (iv) of the skips paper for attention blocks and gated blocks, under
pre-RMSNorm with `ε > 0`, given the property of definable sets:** there is a finite batch `X` such
that for almost every `θ` some `δ > 0` has, for every skipless network `η` of the same widths,
`‖F_θ(x) − G_η(x)‖ ≥ δ` at some `x ∈ X`. -/
theorem exists_batch_ae_exists_pos_le_norm_sub_skipless_attentionGated_rmsNorm (hε : 0 < ε)
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), ∀ᵐ θ ∂μ, ∃ δ : ℝ, 0 < δ ∧
      ∀ η : Params
          (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut,
        ∃ i, δ ≤ ‖eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1 θ (X i)
          - eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 0 η (X i)‖ := by
  -- Lemma A.26 (ii) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionGated_rmsNorm_dct hε hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact exists_batch_ae_exists_pos_le_norm_sub_of_jacobianRank_lt
    (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1
    (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionGated_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    (analyticOnNhd_f_attentionGated_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and gated blocks, under pre-RMSNorm with `ε > 0`, given the property of definable
sets** (Theorem A.28 (iv), Definition A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attentionGated_rmsNorm (hε : 0 < ε)
    (hOmin : ∀ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ClosureNullOfNull (Set.range (evalBatch (dOut := dOut)
        (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) 0 X)))
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) 0 :
        Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1 θ) := by
  -- Theorem A.28 (iv) with `F` the residual and `G` the skipless networks of the same widths
  obtain ⟨r₀, hr₀, θ₀, hθ₀⟩ := exists_rank_gap_attentionGated_rmsNorm_dct hε hσ hσa hU μ
    hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1
  exact ae_not_isPointwiseLimit_of_jacobianRank_lt
    (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1
    (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 0 hOmin
    (analyticOnNhd_f_attentionGated_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    (analyticOnNhd_f_attentionGated_dct hσa (rmsNorm ε)) (analyticOnNhd_rmsNorm hε)
    r₀ hr₀ θ₀ hθ₀ μ

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and SwiGLU blocks, without normalization** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_swiglu
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut,
      eval (Arch.attentionGated sees silu id H dh hid) 1 θ
        ≠ eval (Arch.attentionGated sees silu id H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionGated
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and SwiGLU blocks, without normalization** (Theorem A.28 (iv), Definition A.29).
-/
theorem ae_not_isPointwiseLimit_skipless_attention_swiglu
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) 0 :
        Params (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionGated sees silu id H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionGated (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_silu ℓ)) preservesPfaffian_id X)
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and SwiGLU blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (ii)): at
generic parameters the residual network computes a function that no skipless network of the same
widths computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_swiglu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut,
      eval (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 1 θ
        ≠ eval (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionGated_rmsNorm hε
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and SwiGLU blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (iv),
Definition A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attention_swiglu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) 0 :
        Params (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionGated sees silu (rmsNorm ε) H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionGated_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_silu ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_silu analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and GeGLU blocks, without normalization** (Theorem A.28 (ii)): at generic
parameters the residual network computes a function that no skipless network of the same widths
computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_geglu
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut,
      eval (Arch.attentionGated sees gelu id H dh hid) 1 θ
        ≠ eval (Arch.attentionGated sees gelu id H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionGated
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and GeGLU blocks, without normalization** (Theorem A.28 (iv), Definition A.29).
-/
theorem ae_not_isPointwiseLimit_skipless_attention_geglu
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) 0 :
        Params (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionGated sees gelu id H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionGated (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_gelu ℓ)) preservesPfaffian_id X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "equals no skipless network of the same widths", for
attention blocks and GeGLU blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (ii)): at
generic parameters the residual network computes a function that no skipless network of the same
widths computes. -/
theorem ae_forall_eval_residual_ne_skipless_attention_geglu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ∀ η : Params
        (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut,
      eval (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 1 θ
        ≠ eval (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 0 η := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_forall_eval_residual_ne_skipless_attentionGated_rmsNorm hε
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

/-- **Theorem 4.11 (i) of the skips paper, "is not a pointwise limit of such networks", for
attention blocks and GeGLU blocks, under pre-RMSNorm with `ε > 0`** (Theorem A.28 (iv), Definition
A.29). -/
theorem ae_not_isPointwiseLimit_skipless_attention_geglu_rmsNorm (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hL : 0 < L) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, ¬ IsPointwiseLimit
      (Set.range (eval (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) 0 :
        Params (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid) dIn dOut →
          Matrix T dIn ℝ → Matrix T dOut ℝ))
      (eval (Arch.attentionGated sees gelu (rmsNorm ε) H dh hid) 1 θ) := by
  -- the general theorem with the facts on the activation (Lemma B.3)
  exact ae_not_isPointwiseLimit_skipless_attentionGated_rmsNorm hε (fun _ X =>
    closureNullOfNull_range_evalBatch _ _
      (fun ℓ => preservesPfaffian_f_sum (preservesPfaffian_f_attention sees ℓ)
        (preservesPfaffian_f_gated isPfaffianOne_gelu ℓ)) (preservesPfaffian_rmsNorm hε) X)
    hasDerivAt_gelu analyticOnNhd_gelu (gelu_gatedUnitsRescale _ _ _)
    μ hd hdIn hdOut hdh hdh0 hL t₁ t₂ h12 hs2 hs1

end Skips
