import HyperLatent.Deployed.PaperForms
import HyperLatent.Deployed.Reduction
import HyperLatent.General.Lossless

/-!
# mHC as deployed: no lossless reduction goes further

Paper, Section 5 ("No lossless reduction goes further"), for the networks of Theorem 14: "no
reduction that keeps the function can fix more entries. Nor can any other model with fewer
parameters than the functional dimension compute the same functions, if its outputs are locally
Lipschitz in its parameters." `HyperLatent/Consequences.lean` has the same for Theorems 2, 4 and 5.

* `functionalDimension_mhcEnd`: Theorem 14 with gates at the end, for both kinds of mixing matrices.
* `no_smaller_model_mhc_steps`, `no_further_reduction_mhc_steps`: finitely many Sinkhorn steps and
  the sum of the streams at the end.
* `no_smaller_model_mhcEnd`, `no_further_reduction_mhcEnd`: gates at the end, with the doubly
  stochastic matrix (`s = none`) or with finitely many steps (`s = some K`).

In words: for almost all weights `θ`, no `β` gives the function of `θ`.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {t : T} {κ : Fin L → LayerKind T} {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
  {εe : ℝ}

/-- **Theorem 14 with gates at the end,** for the doubly stochastic matrix and for finitely many
Sinkhorn steps. -/
theorem functionalDimension_mhcEnd (s : Option ℕ) (κ : Fin L → LayerKind T) (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + (connRedundant (redundantLogits n s) n (Fintype.card d) L + 1))
      = Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)) := by
  cases s with
  | none => exact functionalDimension_mhc_end κ hε hεg hεe hd hIn hOut t hκ hn hL μ
  | some K =>
    exact functionalDimension_mhc_deployed κ hε hεg hεe hd hIn hOut t hκ hn hL (Nat.succ_pos K) μ

/-- The mixing map of `s` is one of the two maps for which the count is proved. -/
private theorem exists_mixMap_dq (n : ℕ) (s : Option ℕ) : ∃ M : MixMap n, M.S = mixingMap s := by
  cases s with
  | none => exact ⟨exactMix n, rfl⟩
  | some K => exact ⟨stepMix n K, rfl⟩

/-- The network with the sum of the streams at the end is analytic in its parameters. -/
theorem analytic_mhcSteps_dq {K : ℕ} (hK : 1 ≤ K) (hd : 2 ≤ Fintype.card d)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) =>
        mhcFamWith (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ x) Set.univ := by
  obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  exact analyticOnNhd_mhcFamWith (stepMix n K) _
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) (χ := .rms ε) hε hεg x

/-- The network with gates at the end is analytic in its parameters. -/
theorem analytic_mhcEnd_dq (s : Option ℕ) (hd : 2 ≤ Fintype.card d)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe)
    (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d) =>
        mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ x) Set.univ := by
  obtain ⟨M, hM⟩ := exists_mixMap_dq n s
  rw [← hM]
  exact analyticOnNhd_mhcEndFam M _
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) (χ := .rms ε) hε hεg hεe x

/-- **Finitely many Sinkhorn steps: no smaller model.** -/
theorem no_smaller_model_mhc_steps (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure]
    (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ) (V : Set B)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x)
    (hB : Module.finrank ℝ B + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + connRedundant n n (Fintype.card d) L)
      < Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V,
      G β ≠ mhcFamWith (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ := by
  refine ae_forall_ne_of_finrank_lt μ _ (analytic_mhcSteps_dq hK hd hκ hε hεg) G V hG ?_
  filter_upwards [functionalDimension_mhc_steps κ hε hεg hd hIn hOut t hκ hn hL hK μ] with θ hθ
  omega

/-- **Finitely many Sinkhorn steps: no reduction fixes more entries.** -/
theorem no_further_reduction_mhc_steps (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure]
    (p : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))
    (j : B →ₗ[ℝ] NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))
    (hB : Module.finrank ℝ B + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + connRedundant n n (Fintype.card d) L)
      < Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) :
    ∀ᵐ θ ∂μ, ∀ β, mhcFamWith (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg (p + j β)
      ≠ mhcFamWith (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ := by
  refine ae_forall_ne_of_affine μ _ (analytic_mhcSteps_dq hK hd hκ hε hεg) p j ?_
  filter_upwards [functionalDimension_mhc_steps κ hε hεg hd hIn hOut t hκ hn hL hK μ] with θ hθ
  omega

/-- **Gates at the end: no smaller model.** -/
theorem no_smaller_model_mhcEnd (s : Option ℕ) (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hεe : 0 < εe) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ) (V : Set B)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x)
    (hB : Module.finrank ℝ B + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + (connRedundant (redundantLogits n s) n (Fintype.card d) L + 1))
      < Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d))) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V,
      G β ≠ mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ := by
  refine ae_forall_ne_of_finrank_lt μ _ (analytic_mhcEnd_dq s hd hκ hε hεg hεe) G V hG ?_
  filter_upwards [functionalDimension_mhcEnd s κ hε hεg hεe hd hIn hOut t hκ hn hL μ] with θ hθ
  omega

/-- **Gates at the end: no reduction fixes more entries.** -/
theorem no_further_reduction_mhcEnd (s : Option ℕ) (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hεe : 0 < εe) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure]
    (p : NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d))
    (j : B →ₗ[ℝ] NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d))
    (hB : Module.finrank ℝ B + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + (connRedundant (redundantLogits n s) n (Fintype.card d) L + 1))
      < Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d))) :
    ∀ᵐ θ ∂μ, ∀ β, mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe (p + j β)
      ≠ mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ := by
  refine ae_forall_ne_of_affine μ _ (analytic_mhcEnd_dq s hd hκ hε hεg hεe) p j ?_
  filter_upwards [functionalDimension_mhcEnd s κ hε hεg hεe hd hIn hOut t hκ hn hL μ] with θ hθ
  omega

end HyperLatent
