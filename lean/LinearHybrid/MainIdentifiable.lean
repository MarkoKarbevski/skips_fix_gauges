import LinearHybrid.MainMaps
import LinearHybrid.MainSkipless
import LinearHybrid.Networks.Identifiable

/-!
# Local identifiability of hybrids

Paper, Section 6: "The networks are locally identifiable at almost all weights: nearby weights with
the same function differ only by these changes (Appendix C)." These changes are "the maps (2) and
those of Proposition 2", `HybridNamed` and `HybridSkiplessNamed` (`LinearHybrid/MainMaps.lean`).

* `ae_identifiable_hybrid`, `ae_identifiable_hybrid_skipless`: for almost all weights `θ`, the
  weights near `θ` with the function of `θ` are exactly the images of `θ` under these changes.
-/

namespace LinearHybrid

open Matrix MeasureTheory Filter Topology HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer}

/-- **Residual hybrids are locally identifiable:** for almost all weights `θ`, the weights near `θ`
with the function of `θ` are the images of `θ` under the changes that the paper names. -/
theorem ae_identifiable_hybrid (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      residualFam (hybridSpec κ T d) χ θ' = residualFam (hybridSpec κ T d) χ θ
        ↔ HybridNamed κ T χ θ θ' := by
  refine ae_identifiable_residual (fun ℓ => (κ ℓ).maps (by omega) (hκ ℓ)) χ hχ (card_fin_le hIn)
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) μ ?_
  filter_upwards [funDim_hybrid χ hχ hT hd hIn hOut hκ μ] with θ h
  rw [Fintype.card_fin, finrank_hybridParams]
  exact h

/-- **Skipless hybrids are locally identifiable:** for almost all weights `θ`, the weights near `θ`
with the function of `θ` are the images of `θ` under the changes that the paper names. -/
theorem ae_identifiable_hybrid_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      skiplessFam (hybridSpec κ T d) χ θ' = skiplessFam (hybridSpec κ T d) χ θ
        ↔ HybridSkiplessNamed κ T χ θ θ' := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have han := fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic
  refine ae_identifiable_skipless (fun ℓ => (κ ℓ).maps (by omega) (hκ ℓ)) χ hχ (card_fin_le hIn)
    han (fun ℓ => generically_out_mul_eq_zero (han ℓ) ((κ ℓ).chained hd hT (hκ ℓ) (hw ℓ))) μ ?_
  filter_upwards [funDim_skipless χ hχ hT hd hIn hOut hκ hw μ] with θ h
  rw [Fintype.card_fin, finrank_hybridParams]
  exact h

end LinearHybrid
