import HyperLatent.Main
import HyperLatent.General.Lossless

/-!
# No lossless reduction goes further

Paper, Section 5: "By Karbevski and Mijoski (2026, Proposition 7), whose proof uses only that the
outputs are analytic in the weights, no reduction that keeps the function can fix more entries. Nor
can any other model with fewer parameters than the functional dimension compute the same functions,
if its outputs are locally Lipschitz in its parameters."

`HyperLatent/General/Lossless.lean` has both sentences for any analytic family. Here they are
applied to the three designs, for the layers of the paper.

* `no_smaller_model_residual`, `no_smaller_model_static`, `no_smaller_model_mhc`: any other model
  `G` whose parameters `β` have fewer coordinates than the functional dimension.
* `no_further_reduction_residual`, `no_further_reduction_static`, `no_further_reduction_mhc`: the
  weights `p + j β` that a reduction leaves when it fixes entries, or any affine subspace of the
  weights, with fewer free numbers than the functional dimension.

In words: for almost all weights `θ`, no `β` gives the function of `θ`.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {t : T}

section Residual

variable {κ : Fin L → LayerKind T} {χ : HiddenNorm L}

/-- **Residual networks: no smaller model.** -/
theorem no_smaller_model_residual (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) [μ.IsAddHaarMeasure]
    (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ) (V : Set B)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x)
    (hB : Module.finrank ℝ B + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym)
      < Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ residualFam (fun ℓ => (κ ℓ).spec d) χ θ := by
  refine ae_forall_ne_of_finrank_lt μ _ (fun x => analyticOnNhd_residualFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) hχ x) G V hG ?_
  filter_upwards [functionalDimension_residual κ χ hχ hd hIn hOut t hκ μ] with θ hθ
  omega

/-- **Residual networks: no reduction fixes more entries.** -/
theorem no_further_reduction_residual (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) [μ.IsAddHaarMeasure]
    (p : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
    (j : B →ₗ[ℝ] NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
    (hB : Module.finrank ℝ B + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym)
      < Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) :
    ∀ᵐ θ ∂μ, ∀ β, residualFam (fun ℓ => (κ ℓ).spec d) χ (p + j β)
      ≠ residualFam (fun ℓ => (κ ℓ).spec d) χ θ := by
  refine ae_forall_ne_of_affine μ _ (fun x => analyticOnNhd_residualFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) hχ x) p j ?_
  filter_upwards [functionalDimension_residual κ χ hχ hd hIn hOut t hκ μ] with θ hθ
  omega

end Residual

section Static

variable {κ : Fin L → LayerKind T} {χ : HiddenNorm L}

/-- **Static hyper-connections: no smaller model.** -/
theorem no_smaller_model_static (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)))
    [μ.IsAddHaarMeasure] (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ) (V : Set B)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x)
    (hB : Module.finrank ℝ B + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym)
      < Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
        + staticRise χ n) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ staticFam (fun ℓ => (κ ℓ).spec d) χ n θ := by
  refine ae_forall_ne_of_finrank_lt μ _ (fun x => analyticOnNhd_staticFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) hχ x) G V hG ?_
  filter_upwards [functionalDimension_static κ χ hχ hd hIn hOut t hκ hn hL μ] with θ hθ
  omega

/-- **Static hyper-connections: no reduction fixes more entries.** -/
theorem no_further_reduction_static (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)))
    [μ.IsAddHaarMeasure]
    (p : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L))
    (j : B →ₗ[ℝ] NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L))
    (hB : Module.finrank ℝ B + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym)
      < Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
        + staticRise χ n) :
    ∀ᵐ θ ∂μ, ∀ β, staticFam (fun ℓ => (κ ℓ).spec d) χ n (p + j β)
      ≠ staticFam (fun ℓ => (κ ℓ).spec d) χ n θ := by
  refine ae_forall_ne_of_affine μ _ (fun x => analyticOnNhd_staticFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) hχ x) p j ?_
  filter_upwards [functionalDimension_static κ χ hχ hd hIn hOut t hκ hn hL μ] with θ hθ
  omega

end Static

section Manifold

variable {κ : Fin L → LayerKind T} {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}

/-- **mHC: no smaller model.** -/
theorem no_smaller_model_mhc (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure]
    (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ) (V : Set B)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x)
    (hB : Module.finrank ℝ B + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + mhcRedundant n (Fintype.card d) L)
      < Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n θ := by
  refine ae_forall_ne_of_finrank_lt μ _ (fun x => analyticOnNhd_mhcFam _
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) (χ := .rms ε) hε hεg n x) G V hG ?_
  filter_upwards [functionalDimension_mhc κ hε hεg hd hIn hOut t hκ hn hL μ] with θ hθ
  omega

/-- **mHC: no reduction fixes more entries.** -/
theorem no_further_reduction_mhc (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure]
    (p : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))
    (j : B →ₗ[ℝ] NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))
    (hB : Module.finrank ℝ B + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + mhcRedundant n (Fintype.card d) L)
      < Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) :
    ∀ᵐ θ ∂μ, ∀ β, mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n (p + j β)
      ≠ mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n θ := by
  refine ae_forall_ne_of_affine μ _ (fun x => analyticOnNhd_mhcFam _
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) (χ := .rms ε) hε hεg n x) p j ?_
  filter_upwards [functionalDimension_mhc κ hε hεg hd hIn hOut t hκ hn hL μ] with θ hθ
  omega

end Manifold

end HyperLatent
