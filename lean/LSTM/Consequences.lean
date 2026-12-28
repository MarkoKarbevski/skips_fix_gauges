import HyperLatent.General.Lossless
import LSTM.Main

/-!
# No lossless reduction goes further

Paper, Section 6: "By [Proposition 7 of the companion paper], whose proof uses only that the outputs
are analytic in the weights, no reduction that keeps the function can fix more entries. A model with
fewer parameters than the functional dimension, whose outputs are locally Lipschitz in its
parameters, computes the function of the network only for a set of weights of measure zero."

`HyperLatent/General/Lossless.lean` has both statements for any analytic family of functions. Here
they are applied to the networks of Theorem 1 and Proposition 3. Their functional dimension is
`Params - F dim 𝔤 - n_s`, with `dim 𝔤 = d²` without normalization and `d (d - 1)/2` under
pre-RMSNorm.

* `no_further_reduction`: the weights `p + j β` that a reduction leaves when it fixes entries, or
  any affine subspace of the weights, with fewer free numbers `β` than the functional dimension.
* `no_smaller_model`: any other model `M` whose parameters `β` have fewer coordinates than the
  functional dimension.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d dIn dOut L T : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B]

/-- The outputs of a network are analytic in its weights, for every input. -/
theorem analyticOnNhd_network {χ : HiddenNorm L} (hχ : χ.Pos) (layers : Fin L → Layer)
    (skips : Fin L → Skip) (x : Matrix (Fin T) (Fin dIn) ℝ) :
    AnalyticOnNhd ℝ (fun θ : Weights d dIn dOut χ layers skips => network χ layers skips T θ x)
      Set.univ :=
  analyticOnNhd_chainFam
    (fun ℓ => ((layers ℓ).block_hasSymmetries (skips ℓ) (hχ ℓ.castSucc)).analytic)
    (hχ (Fin.last L)) T x

/-- **No reduction fixes more entries:** if a reduction leaves the weights `p + j β` with fewer free
numbers `β` than `Params - F dim 𝔤 - n_s`, then for almost all weights `θ` none of them has the
function of `θ`. -/
theorem no_further_reduction (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (skips : Fin L → Skip)
    {χ : HiddenNorm L} (hχ : χ.Pos) (μ : Measure (Weights d dIn dOut χ layers skips))
    [μ.IsAddHaarMeasure] (p : Weights d dIn dOut χ layers skips)
    (j : B →ₗ[ℝ] Weights d dIn dOut χ layers skips)
    (hB : Module.finrank ℝ B + (numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d)
      < numParams d dIn dOut layers skips) :
    ∀ᵐ θ ∂μ, ∀ β, network χ layers skips T (p + j β) ≠ network χ layers skips T θ := by
  refine ae_forall_ne_of_affine μ (network χ layers skips T)
    (analyticOnNhd_network hχ layers skips) p j ?_
  filter_upwards [funDim_recurrent hd hIn hOut hT hl skips hχ μ] with θ hθ
  omega

/-- **No smaller model:** if the outputs of another model `M` are locally Lipschitz in its
parameters `β`, and `β` has fewer coordinates than `Params - F dim 𝔤 - n_s`, then for almost all
weights `θ` no parameters `β` give the model the function of `θ`. -/
theorem no_smaller_model (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (skips : Fin L → Skip)
    {χ : HiddenNorm L} (hχ : χ.Pos) (μ : Measure (Weights d dIn dOut χ layers skips))
    [μ.IsAddHaarMeasure] (M : B → Matrix (Fin T) (Fin dIn) ℝ → Matrix (Fin T) (Fin dOut) ℝ)
    (V : Set B) (hM : ∀ x, LocallyLipschitzOn V fun β => M β x)
    (hB : Module.finrank ℝ B + (numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d)
      < numParams d dIn dOut layers skips) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, M β ≠ network χ layers skips T θ := by
  refine ae_forall_ne_of_finrank_lt μ (network χ layers skips T)
    (analyticOnNhd_network hχ layers skips) M V hM ?_
  filter_upwards [funDim_recurrent hd hIn hOut hT hl skips hχ μ] with θ hθ
  omega

end LSTM
