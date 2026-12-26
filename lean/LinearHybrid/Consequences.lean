import HyperLatent.General.Lossless
import LinearHybrid.MainReductions

/-!
# No lossless reduction goes further

Paper, Section 6: "The maps (2) and those of Proposition 2 can be applied together, and fix as many
entries as the theorems call redundant (Appendix C). By [Proposition 7 of the companion paper],
whose proof uses only that the outputs are analytic in the weights, no reduction that keeps the
function can fix more entries. A model with fewer parameters than the functional dimension, whose
outputs are locally Lipschitz in its parameters, computes the function of the network only for a set
of weights of measure zero."

The first sentence is `LinearHybrid/MainReductions.lean`. `HyperLatent/General/Lossless.lean` has
the other two for any analytic family. Here they are applied to residual hybrids and to hybrids
without skips. The numbers `Params - d² - layer symmetries` and so on are those of Theorems 3 and 4.

* `no_smaller_model_hybrid`, `no_smaller_model_hybrid_skipless`: any other model `M` whose
  parameters `β` have fewer coordinates than the functional dimension.
* `no_further_reduction_hybrid`, `no_further_reduction_hybrid_skipless`: the weights `p + j β` that
  a reduction leaves when it fixes entries, or any affine subspace of the weights, with fewer free
  numbers than the functional dimension.
* `funDim_eq_add_of_params_eq`: "At the same number of parameters, two networks with the same `d`
  lose the same change of basis […]. So their functional dimensions differ by the layer symmetries."
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer} {χ : HiddenNorm L} {B : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- **Residual hybrids: no smaller model.** For almost all weights `θ`, no weights `β` of the other
model give it the function of `θ`. -/
theorem no_smaller_model_hybrid (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] (M : B → Matrix (Fin T) (Fin dIn) ℝ → Matrix (Fin T) (Fin dOut) ℝ)
    (V : Set B) (hM : ∀ x, LocallyLipschitzOn V fun β => M β x)
    (hB : Module.finrank ℝ B + (χ.dim d + ∑ ℓ, (κ ℓ).sym)
      < dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, M β ≠ residualFam (hybridSpec κ T d) χ θ := by
  refine ae_forall_ne_of_finrank_lt μ _ (fun x => analyticOnNhd_residualFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) hχ x) M V hM ?_
  filter_upwards [funDim_hybrid χ hχ hT hd hIn hOut hκ μ] with θ hθ
  show _ < Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ
  omega

/-- **Residual hybrids: no reduction fixes more entries.** -/
theorem no_further_reduction_hybrid (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] (p : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d)))
    (j : B →ₗ[ℝ] NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d)))
    (hB : Module.finrank ℝ B + (χ.dim d + ∑ ℓ, (κ ℓ).sym)
      < dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut) :
    ∀ᵐ θ ∂μ, ∀ β, residualFam (hybridSpec κ T d) χ (p + j β)
      ≠ residualFam (hybridSpec κ T d) χ θ := by
  refine ae_forall_ne_of_affine μ _ (fun x => analyticOnNhd_residualFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) hχ x) p j ?_
  filter_upwards [funDim_hybrid χ hχ hT hd hIn hOut hκ μ] with θ hθ
  show _ < Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ
  omega

/-- **Hybrids without skips: no smaller model.** For almost all weights `θ`, no weights `β` of the
other model give it the function of `θ`. -/
theorem no_smaller_model_hybrid_skipless (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] (M : B → Matrix (Fin T) (Fin dIn) ℝ → Matrix (Fin T) (Fin dOut) ℝ)
    (V : Set B) (hM : ∀ x, LocallyLipschitzOn V fun β => M β x)
    (hB : Module.finrank ℝ B + ((L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym)
      < dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, M β ≠ skiplessFam (hybridSpec κ T d) χ θ := by
  refine ae_forall_ne_of_finrank_lt μ _ (fun x => analyticOnNhd_skiplessFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) hχ x) M V hM ?_
  filter_upwards [funDim_skipless χ hχ hT hd hIn hOut hκ hw μ] with θ hθ
  show _ < Skips.funDimOf (skiplessFam (hybridSpec κ T d) χ) θ
  omega

/-- **Hybrids without skips: no reduction fixes more entries.** -/
theorem no_further_reduction_hybrid_skipless (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] (p : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d)))
    (j : B →ₗ[ℝ] NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d)))
    (hB : Module.finrank ℝ B + ((L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym)
      < dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut) :
    ∀ᵐ θ ∂μ, ∀ β, skiplessFam (hybridSpec κ T d) χ (p + j β)
      ≠ skiplessFam (hybridSpec κ T d) χ θ := by
  refine ae_forall_ne_of_affine μ _ (fun x => analyticOnNhd_skiplessFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) hχ x) p j ?_
  filter_upwards [funDim_skipless χ hχ hT hd hIn hOut hκ hw μ] with θ hθ
  show _ < Skips.funDimOf (skiplessFam (hybridSpec κ T d) χ) θ
  omega

/-- **Two networks with the same number of parameters:** at almost all weights `θ` and `θ'` of two
residual networks with the same `d` and with as many parameters, the functional dimensions differ by
the layer symmetries. The numbers of layers and the layers may be different. -/
theorem funDim_eq_add_of_params_eq {L' : ℕ} {κ' : Fin L' → HybridLayer} {χ' : HiddenNorm L'}
    (hχ : χ.Pos) (hχ' : χ'.Pos) (hdim : χ.dim d = χ'.dim d) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hκ' : ∀ ℓ, (κ' ℓ).InScope T d)
    (hp : ∑ ℓ, (κ ℓ).params d = ∑ ℓ, (κ' ℓ).params d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ' T d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ', Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ + ∑ ℓ, (κ ℓ).sym
      = Skips.funDimOf (residualFam (hybridSpec κ' T d) χ') θ' + ∑ ℓ, (κ' ℓ).sym := by
  filter_upwards [funDim_hybrid χ hχ hT hd hIn hOut hκ μ] with θ h1
  filter_upwards [funDim_hybrid χ' hχ' hT hd hIn hOut hκ' μ'] with θ' h2
  omega

end LinearHybrid
