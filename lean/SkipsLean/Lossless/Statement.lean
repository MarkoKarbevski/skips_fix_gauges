import SkipsLean.Lossless.Theorem
import SkipsLean.Network.TransformerPos
import SkipsLean.Activations.Analytic
import SkipsLean.Depth.SuffixRMS

/-!
# No lossless reduction goes further: the statement for the networks of the paper

Paper (extended abstract): the proposition "No lossless reduction goes further", with its three
parts in one statement, for networks of attention, `tanh`, GELU, SwiGLU and GeGLU blocks, with or
without skips (any matrices `S ℓ` on the stream: `S = 1` is the residual network, `S = 0` the
skipless one), without normalization or under pre-RMSNorm with `ε > 0`. The attention blocks may
have any mask, a fixed bias on the scores (ALiBi) and rotary embeddings.

`r` is the functional dimension at almost all weights. It exists for every such network
(`exists_ae_funDim_eq`), and the theorems on the functional dimension give its value.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- The functional dimension of a network with real-analytic blocks is the same number at almost all
weights: its largest value. -/
theorem exists_ae_funDim_eq (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] : ∃ r, ∀ᵐ θ ∂μ, funDim A S θ = r := by
  -- the values are at most `P`, so one of them is the largest
  have hb : BddAbove (Set.range fun θ : Params A dIn dOut => funDim A S θ) := by
    refine ⟨Module.finrank ℝ (Params A dIn dOut), ?_⟩
    rintro _ ⟨θ, rfl⟩
    obtain ⟨n, X, hX⟩ := exists_jacobianRank_eq_funDim (S := S) θ
    show funDim A S θ ≤ _
    rw [← hX]
    exact jacobianRank_le_finrank θ X
  obtain ⟨θ₀, hθ₀⟩ := Nat.sSup_mem (Set.range_nonempty _) hb
  refine ⟨_, (ae_funDim_ge A S hf hχ μ θ₀).mono fun θ hθ => le_antisymm ?_ hθ⟩
  have h : funDim A S θ ≤ _ := le_csSup hb ⟨θ, rfl⟩
  exact h.trans hθ₀.ge

/-- **The proposition "No lossless reduction goes further",** for a network with real-analytic
blocks: let `r` be its functional dimension at almost all weights.
(i) A lossless parameter reduction fixes at most `P - r` entries.
(ii) Functions `G β` that depend on `q < r` numbers `β ∈ V` in a locally Lipschitz way: for almost
all weights `θ` no `β` has `G β = F_θ`.
(iii) For almost all weights `θ`, all weights that compute `F_θ` have at least `r` nonzero entries.
-/
theorem noFurtherReduction (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim A S θ = r) ∧
      (∀ (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ),
        IsLosslessReduction A S μ I c → I.card + r ≤ Module.finrank ℝ (Params A dIn dOut)) ∧
      (∀ q < r, ∀ (V : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ),
        (∀ x, LocallyLipschitzOn V fun β => G β x) → ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval A S θ) ∧
      ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut, eval A S θ' = eval A S θ →
        r ≤ Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0} := by
  obtain ⟨r, hr⟩ := exists_ae_funDim_eq A S hf hχ μ
  refine ⟨r, hr, fun I c h => h.card_add_le hf hχ hr, fun q hq V G hG => ?_,
    ae_forall_le_card_entry_ne_zero A S hf hχ μ hr⟩
  exact ae_forall_ne_eval A S hf hχ μ hr (by rwa [Module.finrank_fin_fun]) V G hG

/-! ### The kinds of block of the paper -/

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)] {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
  {χ : Matrix T d ℝ → Matrix T d ℝ}

/-- No normalization, or RMSNorm with `ε > 0`, is real-analytic. -/
private theorem analyticOnNhd_chi_ll (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) :
    AnalyticOnNhd ℝ χ Set.univ := by
  rcases hχ with rfl | ⟨ε, hε, rfl⟩
  · exact analyticOnNhd_id
  · exact analyticOnNhd_rmsNorm hε

/-- **The proposition for networks of attention blocks and `tanh` or GELU blocks, in any order,**
with any matrices `S ℓ` on the stream. -/
theorem noFurtherReduction_attentionMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees σ χ H dh hid) S θ = r) ∧
      (∀ I c, IsLosslessReduction (Arch.attentionMlp sees σ χ H dh hid) S μ I c →
        I.card + r ≤ Module.finrank ℝ
          (Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut)) ∧
      (∀ q < r, ∀ (V : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ),
        (∀ x, LocallyLipschitzOn V fun β => G β x) →
        ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval (Arch.attentionMlp sees σ χ H dh hid) S θ) ∧
      ∀ᵐ θ ∂μ, ∀ θ' : Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut,
        eval (Arch.attentionMlp sees σ χ H dh hid) S θ'
          = eval (Arch.attentionMlp sees σ χ H dh hid) S θ →
        r ≤ Fintype.card {e // θ'.entry e ≠ 0} := by
  refine noFurtherReduction _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attention sees χ H dh ℓ) ?_) (analyticOnNhd_chi_ll hχ) μ
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
  · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ

/-- **The proposition for networks of attention blocks and SwiGLU or GeGLU blocks, in any order,**
with any matrices `S ℓ` on the stream. -/
theorem noFurtherReduction_attentionGated (hσ : σ = silu ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees σ χ H dh hid) S θ = r) ∧
      (∀ I c, IsLosslessReduction (Arch.attentionGated sees σ χ H dh hid) S μ I c →
        I.card + r ≤ Module.finrank ℝ
          (Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut)) ∧
      (∀ q < r, ∀ (V : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ),
        (∀ x, LocallyLipschitzOn V fun β => G β x) →
        ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval (Arch.attentionGated sees σ χ H dh hid) S θ) ∧
      ∀ᵐ θ ∂μ, ∀ θ' : Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut,
        eval (Arch.attentionGated sees σ χ H dh hid) S θ'
          = eval (Arch.attentionGated sees σ χ H dh hid) S θ →
        r ≤ Fintype.card {e // θ'.entry e ≠ 0} := by
  refine noFurtherReduction _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attention sees χ H dh ℓ) ?_) (analyticOnNhd_chi_ll hχ) μ
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
  · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ

/-- **The proposition for networks of attention blocks with a position encoding and `tanh` or GELU
blocks, in any order,** with any matrices `S ℓ` on the stream, with a position kernel `K` (rotary
embeddings) and a bias `b` on the scores. -/
theorem noFurtherReduction_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ χ H dh hid K b) S θ = r) ∧
      (∀ I c, IsLosslessReduction (Arch.attentionPosMlp sees σ χ H dh hid K b) S μ I c →
        I.card + r ≤ Module.finrank ℝ
          (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut)) ∧
      (∀ q < r, ∀ (V : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ),
        (∀ x, LocallyLipschitzOn V fun β => G β x) →
        ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval (Arch.attentionPosMlp sees σ χ H dh hid K b) S θ) ∧
      ∀ᵐ θ ∂μ, ∀ θ' : Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut,
        eval (Arch.attentionPosMlp sees σ χ H dh hid K b) S θ'
          = eval (Arch.attentionPosMlp sees σ χ H dh hid K b) S θ →
        r ≤ Fintype.card {e // θ'.entry e ≠ 0} := by
  refine noFurtherReduction _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) ?_) (analyticOnNhd_chi_ll hχ) μ
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
  · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ

/-- **The proposition for networks of attention blocks with a position encoding and SwiGLU or GeGLU
blocks, in any order,** with any matrices `S ℓ` on the stream, with a position kernel `K` (rotary
embeddings) and a bias `b` on the scores. -/
theorem noFurtherReduction_attentionPosGated (hσ : σ = silu ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ χ H dh hid K b) S θ = r) ∧
      (∀ I c, IsLosslessReduction (Arch.attentionPosGated sees σ χ H dh hid K b) S μ I c →
        I.card + r ≤ Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut)) ∧
      (∀ q < r, ∀ (V : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ),
        (∀ x, LocallyLipschitzOn V fun β => G β x) →
        ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval (Arch.attentionPosGated sees σ χ H dh hid K b) S θ) ∧
      ∀ᵐ θ ∂μ, ∀ θ' : Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut,
        eval (Arch.attentionPosGated sees σ χ H dh hid K b) S θ'
          = eval (Arch.attentionPosGated sees σ χ H dh hid K b) S θ →
        r ≤ Fintype.card {e // θ'.entry e ≠ 0} := by
  refine noFurtherReduction _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) ?_) (analyticOnNhd_chi_ll hχ) μ
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
  · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ

end Skips
