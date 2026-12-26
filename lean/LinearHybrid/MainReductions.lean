import LinearHybrid.Layers.Reduced
import LinearHybrid.MainMaps
import LinearHybrid.MainSkipless

/-!
# The exact reductions of hybrids

Paper, Appendix C (Reductions that reach the bound): "The maps of this paper can be applied
together, and they fix as many entries as the theorems call redundant."

* `hybridEntries`, `hybridSkiplessEntries`: the entries of the weights of a residual or a skipless
  network that become fixed: `HybridLayer.entries` in every layer, and those that the changes of
  basis of the hidden states fix. `count_hybridEntries`, `count_hybridSkiplessEntries`: their
  number. `distinct_hybridEntries`, `distinct_hybridSkiplessEntries`: they are linearly independent.
* `ae_exists_reduced_hybrid`, `ae_exists_reduced_hybrid_skipless`: **Appendix C.** For almost all
  weights the maps of the paper together (`HybridNamed`, `HybridSkiplessNamed`) lead to weights with
  the same function and with the fixed values at all these entries.
* `funDim_add_count_hybrid`, `funDim_add_count_hybrid_skipless`: at almost all weights the number of
  the entries is the number of parameters minus the functional dimension.
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

/-! ### The reduction of a network -/

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer}

/-- **The entries of a residual network that the reduction fixes:** the first `d` columns of the
readout `D` are the identity, or a lower triangular matrix under pre-RMSNorm, and in every layer the
entries `HybridLayer.entries` have their fixed values. -/
noncomputable def hybridEntries (κ : Fin L → HybridLayer) (T : ℕ) (χ : HiddenNorm L)
    (hOut : d ≤ dOut) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))) :=
  residualEntries (hybridSpec κ T d) (fun ℓ => (κ ℓ).entries T d) χ hOut

/-- **The entries of a skipless network that the reduction fixes:** the first `d` rows of the
embedding `E` and of the write of every layer are the identity, or lower triangular matrices under
pre-RMSNorm, and in every layer the entries `HybridLayer.entries` have their fixed values. -/
noncomputable def hybridSkiplessEntries (κ : Fin L → HybridLayer) (T : ℕ) (χ : HiddenNorm L)
    (hIn : d ≤ dIn) (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))) :=
  skiplessEntries (hybridSpec κ T d) (fun ℓ => (κ ℓ).entries T d) χ hIn
    fun ℓ => HybridLayer.firstRow (T := T) (hr ℓ)

/-- **The number of the fixed entries of a residual network** is `d²`, or `d (d - 1)/2` under
pre-RMSNorm, plus the layer symmetries. -/
theorem count_hybridEntries (χ : HiddenNorm L) (hd : 0 < d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) :
    (hybridEntries (dIn := dIn) κ T χ hOut).count = χ.dim d + ∑ ℓ, (κ ℓ).sym :=
  (count_residualEntries _ χ hOut).trans (congrArg _
    (Finset.sum_congr rfl fun ℓ _ => (κ ℓ).count_entries hd (hκ ℓ)))

/-- **The number of the fixed entries of a skipless network** is `(L + 1) d²`, or `(L + 1) d (d -
1)/2` under pre-RMSNorm, plus the layer symmetries. -/
theorem count_hybridSkiplessEntries (χ : HiddenNorm L) (hd : 0 < d) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    (hybridSkiplessEntries (dOut := dOut) κ T χ hIn hr).count
      = (L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym :=
  (count_skiplessEntries _ χ hIn _).trans (congrArg _
    (Finset.sum_congr rfl fun ℓ _ => (κ ℓ).count_entries hd (hκ ℓ)))

/-- The fixed entries of a residual network are linearly independent. -/
theorem distinct_hybridEntries (χ : HiddenNorm L) (hOut : d ≤ dOut) :
    (hybridEntries (dIn := dIn) κ T χ hOut).Distinct :=
  distinct_residualEntries (fun ℓ => (κ ℓ).distinct_entries) χ hOut

/-- The fixed entries of a skipless network are linearly independent. -/
theorem distinct_hybridSkiplessEntries (χ : HiddenNorm L) (hIn : d ≤ dIn)
    (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    (hybridSkiplessEntries (dOut := dOut) κ T χ hIn hr).Distinct :=
  distinct_skiplessEntries (fun ℓ => (κ ℓ).distinct_entries) χ hIn fun ℓ =>
    ((κ ℓ).rowNum T d).symm.injective.comp (Fin.castLE_injective (hr ℓ))

/-- **Appendix C, residual networks.** For almost all weights `θ` the maps of the paper together
lead to weights `θ'` that have the same function and the fixed values at all entries of
`hybridEntries`. -/
theorem ae_exists_reduced_hybrid (χ : HiddenNorm L) (hd : 0 < d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', HybridNamed κ T χ θ θ'
      ∧ residualFam (hybridSpec κ T d) χ θ' = residualFam (hybridSpec κ T d) χ θ
      ∧ (hybridEntries κ T χ hOut).Fixed θ' := by
  filter_upwards [ae_exists_reduced_residual (fun ℓ => (κ ℓ).maps hd (hκ ℓ))
    (fun ℓ => (κ ℓ).reducible hd (hκ ℓ)) χ hOut μ] with θ ⟨θ', h1, h2⟩
  exact ⟨θ', h1, h1.residualFam_eq, h2⟩

/-- **Appendix C, skipless networks.** For almost all weights `θ` the maps of the paper together
lead to weights `θ'` that have the same function and the fixed values at all entries of
`hybridSkiplessEntries`. -/
theorem ae_exists_reduced_hybrid_skipless (χ : HiddenNorm L) (hd : 0 < d) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, d ≤ (κ ℓ).rows)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', HybridSkiplessNamed κ T χ θ θ'
      ∧ skiplessFam (hybridSpec κ T d) χ θ' = skiplessFam (hybridSpec κ T d) χ θ
      ∧ (hybridSkiplessEntries κ T χ hIn hr).Fixed θ' := by
  filter_upwards [ae_exists_reduced_skipless (fun ℓ => (κ ℓ).maps hd (hκ ℓ))
    (fun ℓ => (κ ℓ).reducible hd (hκ ℓ)) (fun ℓ => ((κ ℓ).rowNum T d).injective) χ hIn
      (fun ℓ i => by
        show (((κ ℓ).rowNum T d ((κ ℓ).rowNum T d |>.symm (Fin.castLE (hr ℓ) i)) : Fin _) : ℕ) = i
        rw [Equiv.apply_symm_apply]
        rfl) μ] with θ ⟨θ', h1, h2⟩
  exact ⟨θ', h1, h1.skiplessFam_eq, h2⟩

/-- **"They fix as many entries as the theorems call redundant",** for residual networks: at almost
all weights the functional dimension and the number of the fixed entries add up to the number of
parameters. -/
theorem funDim_add_count_hybrid (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ
        + (hybridEntries (dIn := dIn) κ T χ hOut).count
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [count_hybridEntries χ (by omega) hOut hκ]
  exact funDim_hybrid χ hχ hT hd hIn hOut hκ μ

/-- **"They fix as many entries as the theorems call redundant",** for skipless networks. -/
theorem funDim_add_count_hybrid_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (hybridSpec κ T d) χ) θ
        + (hybridSkiplessEntries (dOut := dOut) κ T χ hIn
          fun ℓ => HybridLayer.le_rows (hκ ℓ) (hw ℓ)).count
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [count_hybridSkiplessEntries χ (by omega) hIn hκ]
  exact funDim_skipless χ hχ hT hd hIn hOut hκ hw μ

end LinearHybrid
