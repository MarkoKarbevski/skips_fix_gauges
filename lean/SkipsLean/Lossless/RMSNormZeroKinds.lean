import SkipsLean.Lossless.RMSNormZero
import SkipsLean.ResidualZero.Attention
import SkipsLean.ResidualZero.Mlp
import SkipsLean.ResidualZero.Rotary
import SkipsLean.EqualRows.Theorem
import SkipsLean.Depth.TanhZeroBatch
import SkipsLean.Depth.GeluZeroBatch

/-!
# No lossless reduction goes further, `ε = 0`: the networks of the paper

Paper (extended abstract): the proposition "No lossless reduction goes further" for `ε = 0`, for the
residual networks of Theorem 4 and for the skipless networks in the cases of equality of Theorem 5.

`NoFurtherReductionZero A S μ r` holds the three parts of the proposition for a network and a number
`r`. The theorems below give it with `r` the functional dimension of the network, in the form
`r + (dimension of the symmetries) = P`. Each applies `Lossless/RMSNormZero.lean` to the theorem on
the functional dimension that its docstring names.
-/

universe u

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

section General

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- The three parts of the proposition "No lossless reduction goes further" for `ε = 0`, with the
number `r`. Two networks are compared at the inputs at which the network with the weights `θ` is
defined. -/
structure NoFurtherReductionZero (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) (r : ℕ) : Prop where
  /-- Part (i): a lossless parameter reduction fixes at most `P - r` entries. -/
  fixed_entries : ∀ (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ),
    IsLosslessReductionZero A S μ I c → I.card + r ≤ Module.finrank ℝ (Params A dIn dOut)
  /-- Part (ii): functions `G β` that depend on fewer than `r` numbers in a locally Lipschitz way,
  where `V x` is the set of the `β` for which `G β` is defined at `x`. -/
  family : ∀ q < r, ∀ (V : Matrix T dIn ℝ → Set (Fin q → ℝ))
    (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ),
    (∀ x, LocallyLipschitzOn (V x) fun β => G β x) →
    ∀ᵐ θ ∂μ, ∀ β, ∃ x ∈ inputsDefined A S θ, β ∈ V x → G β x ≠ eval A S θ x
  /-- Part (iii): weights that compute `F_θ` have at least `r` nonzero entries. -/
  pruning : ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut,
    (∀ x ∈ inputsDefined A S θ, x ∈ inputsDefined A S θ' ∧ eval A S θ' x = eval A S θ x) →
    r ≤ Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0}

/-- **The proposition for `ε = 0` from the value of the rank:** if at almost all weights the
Jacobian on some finite batch of inputs at which the network is defined has the rank `P - K`, the
three parts hold with `r = P - K`. -/
theorem noFurtherReductionZero_of_batch {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    (hA : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] {K : ℕ}
    (h : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ inputsDefined A S θ) ∧
      jacobianRank A S X θ + K = Module.finrank ℝ (Params A dIn dOut)) :
    ∃ r, r + K = Module.finrank ℝ (Params A dIn dOut) ∧ NoFurtherReductionZero A S μ r := by
  obtain ⟨θ₀, n₀, X₀, -, h₀⟩ := h.exists
  have hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ inputsDefined A S θ) ∧
      jacobianRank A S X₀ θ₀ ≤ jacobianRank A S X θ := by
    filter_upwards [h] with θ ⟨n, X, hX, hK⟩
    exact ⟨n, X, hX, by omega⟩
  refine ⟨_, h₀, fun I c hI => hI.card_add_le hA hf hr, fun q hq V G hG => ?_,
    ae_forall_le_card_entry_ne_zero_zero hA hf μ hr⟩
  exact ae_forall_exists_ne_eval_zero hA hf μ hr (by rwa [Module.finrank_fin_fun]) V G hG

end General

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} {m : Fin L → ℕ} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ} {pos : T → ℕ}

/-! ### The blocks are real-analytic -/

omit [Fintype d] [DecidableEq d] in
private theorem analytic_mlp_zk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hσ : σ = Real.tanh ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ) Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
  · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ

omit [Fintype d] [DecidableEq d] in
private theorem analytic_gated_zk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hσ : σ = silu ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.gated (T := T) (d := d) σ χ hid).f ℓ) Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
  · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analytic_attentionMlp_zk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hσ : σ = Real.tanh ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid).f ℓ) Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attention sees χ H dh ℓ) (analytic_mlp_zk hσ ℓ)

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analytic_attentionGated_zk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hσ : σ = silu ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid).f ℓ) Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attention sees χ H dh ℓ) (analytic_gated_zk hσ ℓ)

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analytic_attentionPosMlp_zk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hσ : σ = Real.tanh ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) (analytic_mlp_zk hσ ℓ)

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analytic_attentionPosGated_zk {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hσ : σ = silu ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) (analytic_gated_zk hσ ℓ)

/-! ### Residual networks -/

/-- **Residual networks of attention blocks and `tanh` or GELU blocks, `ε = 0`:** the three parts of
the proposition, with the functional dimension `r` of these networks
(`exists_batch_ae_attentionMlp_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionMlp_residual (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn
      dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + 2 * ∑ ℓ, Fintype.card (H ℓ) *
        Fintype.card (dh ℓ) ^ 2)
        = Module.finrank ℝ (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid)
          dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionMlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of attention blocks and SwiGLU or GeGLU blocks, `ε = 0`:** the three parts
of the proposition, with the functional dimension `r` of these networks
(`exists_batch_ae_attentionGated_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionGated_residual (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn
      dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (2 * ∑ ℓ, Fintype.card (H ℓ) *
        Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionGated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of `tanh` or GELU blocks, `ε = 0`:** the three parts of the proposition,
with the functional dimension `r` of these networks (`exists_batch_ae_mlp_residual_rmsNorm_zero`).
-/
theorem noFurtherReductionZero_mlp_residual [Nonempty T] (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ r, r + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.mlp σ (rmsNorm 0) hid) 1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_mlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut
  refine noFurtherReductionZero_of_batch rfl (analytic_mlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of SwiGLU or GeGLU blocks, `ε = 0`:** the three parts of the proposition,
with the functional dimension `r` of these networks (`exists_batch_ae_gated_residual_rmsNorm_zero`).
-/
theorem noFurtherReductionZero_gated_residual [Nonempty T] (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (hid ℓ))
        = Module.finrank ℝ (Params (Arch.gated (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.gated σ (rmsNorm 0) hid) 1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_gated_residual_rmsNorm_zero hσ μ hd hdIn hdOut
  refine noFurtherReductionZero_of_batch rfl (analytic_gated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of attention blocks with a position kernel and a bias on the scores, and
`tanh` or GELU blocks, `ε = 0`:** the three parts of the proposition, with the functional dimension
`r` of these networks (`exists_batch_ae_attentionPosMlp_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionPosMlp_residual (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (H ℓ) *
        (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid K b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosMlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of attention blocks with a position kernel and a bias on the scores, and
SwiGLU or GeGLU blocks, `ε = 0`:** the three parts of the proposition, with the functional dimension
`r` of these networks (`exists_batch_ae_attentionPosGated_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionPosGated_residual (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (∑ ℓ, Fintype.card (H ℓ) *
        (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid K b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh htt hK
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosGated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of attention blocks with a bias on the scores, and `tanh` or GELU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_batch_ae_attentionBiasMlp_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionBiasMlp_residual (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _
      _ _ => 1) b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + 2 * ∑ ℓ, Fintype.card (H ℓ) *
        Fintype.card (dh ℓ) ^ 2)
        = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid (fun _ _ _ => 1) b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1
        μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionBiasMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosMlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of attention blocks with a bias on the scores, and SwiGLU or GeGLU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_batch_ae_attentionBiasGated_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionBiasGated_residual (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun
      _ _ _ => 1) b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂)
    (hs : sees t₂ t₁) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (2 * ∑ ℓ, Fintype.card (H ℓ) *
        Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid (fun _ _ _ => 1) b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
        1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionBiasGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hdh h12 htt hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosGated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of attention blocks with rotary embeddings, and `tanh` or GELU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_batch_ae_attentionRotaryMlp_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionRotaryMlp_residual (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos
      b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1)
    (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ +
        (2 * m ℓ) ^ 2))
        = Module.finrank ℝ (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m
          hid pos b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 1 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionRotaryMlp_residual_rmsNorm_zero hσ μ hd hdIn hdOut hm h1 h2 htt ht1 ht2
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosMlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-- **Residual networks of attention blocks with rotary embeddings, and SwiGLU or GeGLU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_batch_ae_attentionRotaryGated_residual_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionRotaryGated_residual (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos
      b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hm : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d) {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1)
    (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ r, r + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ
        + (2 * m ℓ) ^ 2) + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H
          m hid pos b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 1 μ r :=
        by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_attentionRotaryGated_residual_rmsNorm_zero hσ μ hd hdIn hdOut hm h1 h2 htt ht1
      ht2
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosGated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j t, h.2⟩

/-! ### Skipless networks -/

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **Skipless networks of attention blocks and `tanh` blocks, `ε = 0`:** the three parts of the
proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attention_tanh_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attention_tanh_skipless (μ : Measure (Params (Arch.attentionMlp (T :=
      T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + 2 * ∑ ℓ, Fintype.card (H
        ℓ) * Fintype.card (dh ℓ) ^ 2)
        = Module.finrank ℝ (Params (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H
          dh hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionMlp sees Real.tanh (rmsNorm 0) H dh hid) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attention_tanh_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl t₁ t₂ h12
      hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionMlp_zk (Or.inl rfl)) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **Skipless networks of attention blocks and GELU blocks, `ε = 0`:** the three parts of the
proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attention_gelu_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attention_gelu_skipless (μ : Measure (Params (Arch.attentionMlp (T :=
      T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + 2 * ∑ ℓ, Fintype.card (H
        ℓ) * Fintype.card (dh ℓ) ^ 2)
        = Module.finrank ℝ (Params (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh
          hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionMlp sees gelu (rmsNorm 0) H dh hid) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attention_gelu_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl t₁ t₂ h12
      hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionMlp_zk (Or.inr rfl)) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **Skipless networks of attention blocks and SwiGLU blocks, `ε = 0`:** the three parts of the
proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attention_swiglu_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attention_swiglu_skipless (μ : Measure (Params (Arch.attentionGated
      (T := T) (d := d) sees silu (rmsNorm 0) H dh hid) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (2 * ∑ ℓ, Fintype.card (H
        ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh
          hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionGated sees silu (rmsNorm 0) H dh hid) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attention_swiglu_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl t₁ t₂ h12
      hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionGated_zk (Or.inl rfl)) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **Skipless networks of attention blocks and GeGLU blocks, `ε = 0`:** the three parts of the
proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attention_geglu_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attention_geglu_skipless (μ : Measure (Params (Arch.attentionGated (T
      := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (2 * ∑ ℓ, Fintype.card (H
        ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh
          hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionGated sees gelu (rmsNorm 0) H dh hid) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attention_geglu_skipless_rmsNorm_zero μ hd hdIn hdOut hk hrefl t₁ t₂ h12
      hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionGated_zk (Or.inr rfl)) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of `tanh` blocks, `ε = 0`:** the three parts of the proposition, with the
functional dimension `r` of these networks (`exists_batch_ae_jacobianRank_tanh_rmsNorm_zero`). -/
theorem noFurtherReductionZero_tanh_skipless [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) Real.tanh (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∃ r, r + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) Real.tanh (rmsNorm 0) hid) dIn dOut)
          ∧
      NoFurtherReductionZero (Arch.mlp Real.tanh (rmsNorm 0) hid) 0 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_jacobianRank_tanh_rmsNorm_zero μ hd hdIn hdOut hhid
  refine noFurtherReductionZero_of_batch rfl (analytic_mlp_zk (Or.inl rfl)) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j (Fin.le_last j) t, h.2⟩

/-- **Skipless networks of GELU blocks, `ε = 0`:** the three parts of the proposition, with the
functional dimension `r` of these networks (`exists_batch_ae_jacobianRank_gelu_rmsNorm_zero`). -/
theorem noFurtherReductionZero_gelu_skipless [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∃ r, r + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.mlp gelu (rmsNorm 0) hid) 0 μ r := by
  obtain ⟨n, X, -, hX⟩ :=
    exists_batch_ae_jacobianRank_gelu_rmsNorm_zero μ hd hdIn hdOut hhid
  refine noFurtherReductionZero_of_batch rfl (analytic_mlp_zk (Or.inr rfl)) μ ?_
  filter_upwards [hX] with θ h
  exact ⟨n, X, fun i j t => h.1 i j (Fin.le_last j) t, h.2⟩

/-- **Skipless networks of SwiGLU blocks, `ε = 0`:** the three parts of the proposition, with the
functional dimension `r` of these networks (`exists_ae_exists_batch_swiglu_skipless_rmsNorm_zero`).
-/
theorem noFurtherReductionZero_swiglu_skipless [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (hid ℓ))
        = Module.finrank ℝ (Params (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.gated silu (rmsNorm 0) hid) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_swiglu_skipless_rmsNorm_zero μ hd hdIn hdOut hW
  refine noFurtherReductionZero_of_batch rfl (analytic_gated_zk (Or.inl rfl)) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of GeGLU blocks, `ε = 0`:** the three parts of the proposition, with the
functional dimension `r` of these networks (`exists_ae_exists_batch_geglu_skipless_rmsNorm_zero`).
-/
theorem noFurtherReductionZero_geglu_skipless [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (hid ℓ))
        = Module.finrank ℝ (Params (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) ∧
      NoFurtherReductionZero (Arch.gated gelu (rmsNorm 0) hid) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_geglu_skipless_rmsNorm_zero μ hd hdIn hdOut hW
  refine noFurtherReductionZero_of_batch rfl (analytic_gated_zk (Or.inr rfl)) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of attention blocks with a position kernel and a bias on the scores, and
`tanh` or GELU blocks, `ε = 0`:** the three parts of the proposition, with the functional dimension
`r` of these networks (`exists_ae_exists_batch_attentionPosMlp_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionPosMlp_skipless (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (H ℓ) *
        (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid K b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attentionPosMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl hK
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosMlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of attention blocks with a position kernel and a bias on the scores, and
SwiGLU or GeGLU blocks, `ε = 0`:** the three parts of the proposition, with the functional dimension
`r` of these networks (`exists_ae_exists_batch_attentionPosGated_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionPosGated_skipless (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (∑ ℓ, Fintype.card (H ℓ) *
        (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid K b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attentionPosGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl hK
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosGated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of attention blocks with a bias on the scores, and `tanh` or GELU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attentionBiasMlp_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionBiasMlp_skipless (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun _
      _ _ => 1) b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + 2 * ∑ ℓ, Fintype.card (H
        ℓ) * Fintype.card (dh ℓ) ^ 2)
        = Module.finrank ℝ (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid (fun _ _ _ => 1) b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0
        μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attentionBiasMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl h12 hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosMlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of attention blocks with a bias on the scores, and SwiGLU or GeGLU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attentionBiasGated_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionBiasGated_skipless (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid (fun
      _ _ _ => 1) b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t₁ t₂ : T} (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (2 * ∑ ℓ, Fintype.card (H
        ℓ) * Fintype.card (dh ℓ) ^ 2 + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
          hid (fun _ _ _ => 1) b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b)
        0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attentionBiasGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl h12
      hs
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosGated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of attention blocks with rotary embeddings, and `tanh` or GELU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attentionRotaryMlp_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionRotaryMlp_skipless (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos
      b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (H ℓ) *
        (2 * m ℓ + (2 * m ℓ) ^ 2))
        = Module.finrank ℝ (Params (Arch.attentionRotaryMlp (T := T) (d := d) sees σ (rmsNorm 0) H m
          hid pos b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 0 μ r := by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attentionRotaryMlp_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl h1
      h2 ht1 ht2
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosMlp_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

/-- **Skipless networks of attention blocks with rotary embeddings, and SwiGLU or GeGLU blocks,
`ε = 0`:** the three parts of the proposition, with the functional dimension `r` of these networks
(`exists_ae_exists_batch_attentionRotaryGated_skipless_rmsNorm_zero`). -/
theorem noFurtherReductionZero_attentionRotaryGated_skipless (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H m hid pos
      b) dIn dOut)) [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ∃ r, r + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (∑ ℓ, Fintype.card (H ℓ) *
        (2 * m ℓ + (2 * m ℓ) ^ 2) + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ (Params (Arch.attentionRotaryGated (T := T) (d := d) sees σ (rmsNorm 0) H
          m hid pos b) dIn dOut) ∧
      NoFurtherReductionZero (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 0 μ r :=
        by
  obtain ⟨ξ, -, hX⟩ :=
    exists_ae_exists_batch_attentionRotaryGated_skipless_rmsNorm_zero hσ μ hd hdIn hdOut hk hrefl h1
      h2 ht1 ht2
  refine noFurtherReductionZero_of_batch rfl (analytic_attentionPosGated_zk hσ) μ ?_
  filter_upwards [hX] with θ h
  obtain ⟨n, X, -, h1, h2⟩ := h Set.univ Filter.univ_mem
  exact ⟨n, X, fun i j t => h1 i j t, h2⟩

end Skips
