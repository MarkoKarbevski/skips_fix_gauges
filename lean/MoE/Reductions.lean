import LinearHybrid.MainIdentifiable
import LinearHybrid.MainReductions
import LinearHybrid.Consequences
import MoE.Dense
import MoE.Maps

/-!
# Exact reductions of networks with mixtures of experts

The networks are those of `MoE/Dense.lean`: every token uses all experts.

* `ae_exists_reduced_moe`: **with skips.** For almost all weights `θ` there are weights `θ'` with
  the same function for which the first `d` columns of the readout are the identity (a lower
  triangular matrix under pre-RMSNorm), and in every mixture of experts the first column of the
  router is `0` (for a softmax) and the first entry of every value column is `1`.
* `ae_exists_reduced_moe_skipless`: **without skips** the first `d` rows of the embedding and of the
  write of every layer are the identity, or lower triangular.
* `funDim_add_count_moe`, `funDim_add_count_moe_skipless`: **the number of fixed entries is the
  number of redundant parameters:** together with the functional dimension it gives the number of
  parameters.
* `no_further_reduction_moe`, `no_further_reduction_moe_skipless`: **no reduction fixes more.**
* `ae_identifiable_moe`, `ae_identifiable_moe_skipless`: **local identifiability:** for almost all
  weights, the weights near them with the same function differ from them only by these maps and the
  changes of basis of the hidden states.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### The layers -/

namespace MixLayer

variable {T d : ℕ}

/-- **The maps of a layer** that keep its function. -/
noncomputable def maps (κ : MixLayer) (hd : 0 < d) (h : κ.InScope T d) :
    LayerMaps (κ.spec T d) (κ.sym d) :=
  match κ, h with
  | hybrid κ, h => κ.maps hd h
  | experts ρ _ _, h => moeMaps hd h.1 ρ fun _ => Finset.univ

/-- **The fixed entries of a layer.** -/
noncomputable def entries (T d : ℕ) (κ : MixLayer) (h : κ.InScope T d) :
    Entries (κ.spec T d).In :=
  match κ, h with
  | hybrid κ, _ => κ.entries T d
  | experts ρ _ m, h => moeEntries d h.1 ρ m

/-- The number of rows of the write. -/
def rows : MixLayer → ℕ
  | hybrid κ => κ.rows
  | experts _ E m => E * m

/-- The rows of the write in their order. -/
def rowNum (T d : ℕ) : (κ : MixLayer) → (κ.spec T d).w ≃ Fin κ.rows
  | hybrid κ => κ.rowNum T d
  | experts _ E m => (finProdFinEquiv : Fin E × Fin m ≃ Fin (E * m))

theorem le_rows {κ : MixLayer} (h : κ.InScope T d) (hw : κ.Wide d) : d ≤ κ.rows := by
  cases κ with
  | hybrid κ => exact HybridLayer.le_rows h hw
  | experts ρ E m => exact hw

/-- The first `d` rows of the write. -/
def firstRow {κ : MixLayer} (h : d ≤ κ.rows) (i : Fin d) : (κ.spec T d).w :=
  (κ.rowNum T d).symm (Fin.castLE h i)

theorem count_entries (κ : MixLayer) (hd : 0 < d) (h : κ.InScope T d) :
    (κ.entries T d h).count = κ.sym d := by
  cases κ with
  | hybrid κ => exact κ.count_entries hd h
  | experts ρ E m => exact count_moeEntries hd h.1 ρ

theorem distinct_entries (κ : MixLayer) (h : κ.InScope T d) : (κ.entries T d h).Distinct := by
  cases κ with
  | hybrid κ => exact κ.distinct_entries
  | experts ρ E m => exact distinct_moeEntries h.1 ρ

theorem reducible (κ : MixLayer) (hd : 0 < d) (h : κ.InScope T d) :
    (κ.maps hd h).Reducible (κ.entries T d h) (κ.rowNum T d) := by
  cases κ with
  | hybrid κ => exact κ.reducible hd h
  | experts ρ E m => exact moe_reducible hd h.1 ρ (fun _ => Finset.univ) _

end MixLayer

/-! ### The networks -/

variable {T d dIn dOut L : ℕ} {κ : Fin L → MixLayer}

/-- **The fixed entries of a network with skips.** -/
noncomputable def mixEntries (χ : HiddenNorm L) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))) :=
  residualEntries (mixSpec κ T d) (fun ℓ => (κ ℓ).entries T d (hκ ℓ)) χ hOut

/-- **The fixed entries of a network without skips.** -/
noncomputable def mixSkiplessEntries (χ : HiddenNorm L) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))) :=
  skiplessEntries (mixSpec κ T d) (fun ℓ => (κ ℓ).entries T d (hκ ℓ)) χ hIn
    fun ℓ => MixLayer.firstRow (T := T) (hr ℓ)

/-- **Their number with skips:** `dim 𝔤` and the layer symmetries. -/
theorem count_mixEntries (χ : HiddenNorm L) (hd : 0 < d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) :
    (mixEntries (dIn := dIn) χ hOut hκ).count = χ.dim d + ∑ ℓ, (κ ℓ).sym d :=
  (count_residualEntries _ χ hOut).trans (congrArg _
    (Finset.sum_congr rfl fun ℓ _ => (κ ℓ).count_entries hd (hκ ℓ)))

/-- **Their number without skips:** `(L + 1) dim 𝔤` and the layer symmetries. -/
theorem count_mixSkiplessEntries (χ : HiddenNorm L) (hd : 0 < d) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    (mixSkiplessEntries (dOut := dOut) χ hIn hκ hr).count
      = (L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym d :=
  (count_skiplessEntries _ χ hIn _).trans (congrArg _
    (Finset.sum_congr rfl fun ℓ _ => (κ ℓ).count_entries hd (hκ ℓ)))

/-- **The exact reduction with skips** (see the header). -/
theorem ae_exists_reduced_moe (χ : HiddenNorm L) (hd : 0 < d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', residualFam (mixSpec κ T d) χ θ' = residualFam (mixSpec κ T d) χ θ
      ∧ (mixEntries χ hOut hκ).Fixed θ' := by
  filter_upwards [ae_exists_reduced_residual (fun ℓ => (κ ℓ).maps hd (hκ ℓ))
    (fun ℓ => (κ ℓ).reducible hd (hκ ℓ)) χ hOut μ] with θ ⟨θ', h1, h2⟩
  exact ⟨θ', h1.residualFam_eq, h2⟩

/-- **The exact reduction without skips** (see the header). -/
theorem ae_exists_reduced_moe_skipless (χ : HiddenNorm L) (hd : 0 < d) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, d ≤ (κ ℓ).rows)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', skiplessFam (mixSpec κ T d) χ θ' = skiplessFam (mixSpec κ T d) χ θ
      ∧ (mixSkiplessEntries χ hIn hκ hr).Fixed θ' := by
  filter_upwards [ae_exists_reduced_skipless (fun ℓ => (κ ℓ).maps hd (hκ ℓ))
    (fun ℓ => (κ ℓ).reducible hd (hκ ℓ)) (fun ℓ => ((κ ℓ).rowNum T d).injective) χ hIn
      (fun ℓ i => by
        show (((κ ℓ).rowNum T d ((κ ℓ).rowNum T d |>.symm (Fin.castLE (hr ℓ) i)) : Fin _) : ℕ) = i
        rw [Equiv.apply_symm_apply]
        rfl) μ] with θ ⟨θ', h1, h2⟩
  exact ⟨θ', h1.skiplessFam_eq, h2⟩

/-- **With skips the reduction removes all redundant parameters.** -/
theorem funDim_add_count_moe (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (mixSpec κ T d) χ) θ
        + (mixEntries (dIn := dIn) χ hOut hκ).count
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [count_mixEntries χ (by omega) hOut hκ]
  exact funDim_residual_moe χ hχ hT hd hIn hOut hκ μ

/-- **Without skips the reduction removes all redundant parameters.** -/
theorem funDim_add_count_moe_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (mixSpec κ T d) χ) θ
        + (mixSkiplessEntries (dOut := dOut) χ hIn hκ
          fun ℓ => MixLayer.le_rows (hκ ℓ) (hw ℓ)).count
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [count_mixSkiplessEntries χ (by omega) hIn hκ]
  exact funDim_skipless_moe χ hχ hT hd hIn hOut hκ hw μ

/-! ### No reduction fixes more -/

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- **With skips no reduction fixes more entries:** let `p + j β` be the weights that a reduction
can produce, such as all weights with fixed values at some entries. If these are more than
`dim 𝔤 + layer symmetries` entries, then for almost all `θ` none of these weights has the function
of `θ`. -/
theorem no_further_reduction_moe (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] (p : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d)))
    (j : B →ₗ[ℝ] NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d)))
    (hB : Module.finrank ℝ B + (χ.dim d + ∑ ℓ, (κ ℓ).sym d)
      < dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut) :
    ∀ᵐ θ ∂μ, ∀ β, residualFam (mixSpec κ T d) χ (p + j β) ≠ residualFam (mixSpec κ T d) χ θ := by
  refine ae_forall_ne_of_affine μ _ (fun x => analyticOnNhd_residualFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) hχ x) p j ?_
  filter_upwards [funDim_residual_moe χ hχ hT hd hIn hOut hκ μ] with θ hθ
  show _ < Skips.funDimOf (residualFam (mixSpec κ T d) χ) θ
  omega

/-- **Without skips no reduction fixes more entries.** -/
theorem no_further_reduction_moe_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] (p : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d)))
    (j : B →ₗ[ℝ] NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d)))
    (hB : Module.finrank ℝ B + ((L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym d)
      < dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut) :
    ∀ᵐ θ ∂μ, ∀ β, skiplessFam (mixSpec κ T d) χ (p + j β) ≠ skiplessFam (mixSpec κ T d) χ θ := by
  refine ae_forall_ne_of_affine μ _ (fun x => analyticOnNhd_skiplessFam
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) hχ x) p j ?_
  filter_upwards [funDim_skipless_moe χ hχ hT hd hIn hOut hκ hw μ] with θ hθ
  show _ < Skips.funDimOf (skiplessFam (mixSpec κ T d) χ) θ
  omega

/-! ### Local identifiability -/

/-- **Networks with skips are locally identifiable:** for almost all weights `θ`, the weights near
`θ` with the function of `θ` are its images under the maps inside the layers and one change of basis
of the hidden states. -/
theorem ae_identifiable_moe (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      residualFam (mixSpec κ T d) χ θ' = residualFam (mixSpec κ T d) χ θ
        ↔ ResidualNamed (fun ℓ => (κ ℓ).maps (by omega) (hκ ℓ)) χ θ θ' := by
  refine ae_identifiable_residual (fun ℓ => (κ ℓ).maps (by omega) (hκ ℓ)) χ hχ (card_fin_le hIn)
    (fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic) μ ?_
  filter_upwards [funDim_residual_moe χ hχ hT hd hIn hOut hκ μ] with θ h
  rw [Fintype.card_fin, finrank_mixParams]
  exact h

/-- **Networks without skips are locally identifiable,** with one change of basis for every hidden
state. -/
theorem ae_identifiable_moe_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      skiplessFam (mixSpec κ T d) χ θ' = skiplessFam (mixSpec κ T d) χ θ
        ↔ SkiplessNamed (fun ℓ => (κ ℓ).maps (by omega) (hκ ℓ)) χ θ θ' := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  have han := fun ℓ => ((κ ℓ).hasSymmetries hd hT (hκ ℓ)).analytic
  refine ae_identifiable_skipless (fun ℓ => (κ ℓ).maps (by omega) (hκ ℓ)) χ hχ (card_fin_le hIn)
    han (fun ℓ => generically_out_mul_eq_zero (han ℓ) ((κ ℓ).chained hd hT (hκ ℓ) (hw ℓ))) μ ?_
  filter_upwards [funDim_skipless_moe χ hχ hT hd hIn hOut hκ hw μ] with θ h
  rw [Fintype.card_fin, finrank_mixParams]
  exact h

end MoE
