import HyperLatent.PaperForms
import HyperLatent.GainNetworks

/-!
# Layers whose latents have gains, with the widths and the counts of the paper

Paper, Appendix B.1: "If the RMSNorms of the latents have trainable gains, these `d_c + d_c'`
numbers can be moved into the matrices that read the latents. They are then redundant as well, and
we count them as layer symmetries." Section 5: "For MLA we count the gains of the RMSNorms on the
latents".

The theorems of `HyperLatent/GainNetworks.lean` for the layers of `HyperLatent/PaperForms.lean`:

* `PaperLayer.gains`: the number of the gains of a layer.
* `PaperLayer.finrank_gainWt`: a layer has `params + gains` parameters.
* `funDim_residual_rms_gains`, `funDim_mhc_gains`: Theorem 2 under pre-RMSNorm and Theorem 5.
  `sym + gains` parameters of a layer are redundant.

So for an MLA layer `params + gains` and `sym + gains` are the columns "Parameters" and "Redundant"
of Table 2 (`HyperLatent/Numbers.lean`).
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut n L : ℕ} {sees : Fin T → Fin T → Prop} [DecidableRel sees]
  {κ : Fin L → PaperLayer} {t : Fin T}

namespace PaperLayer

/-- **The number of the gains of a layer:** `d_c + d_c'` for MLA, and `d_c` without query
compression. The other layers have none. -/
def gains : PaperLayer → ℕ
  | mla _ _ dc dc' _ _ _ _ => dc + dc'
  | mlaDirect _ _ dc _ _ _ => dc
  | _ => 0

/-- It is the number of the gains in `HyperLatent/GainNetworks.lean`. -/
theorem gains_kind (sees : Fin T → Fin T → Prop) [DecidableRel sees] (κ : PaperLayer) :
    (κ.kind sees).gains = κ.gains := by
  cases κ with
  | mla H dh dc dc' p ϑ ν ν' =>
    exact congrArg₂ (· + ·) (Fintype.card_fin dc) (Fintype.card_fin dc')
  | mlaDirect H dh dc p ϑ ν => exact Fintype.card_fin dc
  | _ => rfl

/-- **A layer with gains has `params + gains` parameters.** -/
theorem finrank_gainWt (κ : PaperLayer) (d : ℕ) :
    Module.finrank ℝ ((κ.kind sees).gainSpec (Fin d)).Wt = κ.params d + κ.gains := by
  rw [LayerKind.finrank_gainSpec, finrank_wt, gains_kind]

end PaperLayer

/-- The layers of a network of width `d` on `T` tokens with the mask `sees`, with gains. -/
noncomputable abbrev paperGainSpec (sees : Fin T → Fin T → Prop) [DecidableRel sees]
    (κ : Fin L → PaperLayer) (d : ℕ) : Fin L → LayerSpec (Fin T) (Fin d) :=
  fun ℓ => ((κ ℓ).kind sees).gainSpec (Fin d)

/-- Helper: the weights of the layers. -/
private theorem finrank_gainWts_gf : Module.finrank ℝ (LayerWts (paperGainSpec sees κ d))
    = ∑ ℓ, ((κ ℓ).params d + (κ ℓ).gains) := by
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun ℓ _ => (κ ℓ).finrank_gainWt d

/-- Helper: the redundant parameters of the layers. -/
private theorem sum_sym_gains_gf (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) :
    ∑ ℓ, (((κ ℓ).kind sees).sym + ((κ ℓ).kind sees).gains) = ∑ ℓ, ((κ ℓ).sym + (κ ℓ).gains) :=
  Finset.sum_congr rfl fun ℓ _ => by rw [(hκ ℓ).sym_kind, PaperLayer.gains_kind]

/-- Helper: a comparison of widths as one of the numbers of indices. -/
private theorem card_fin_le_gf {k m : ℕ} (h : k ≤ m) :
    Fintype.card (Fin k) ≤ Fintype.card (Fin m) := by
  rwa [Fintype.card_fin, Fintype.card_fin]

/-- **Theorem 2 under pre-RMSNorm for layers whose latents have gains.** The right side is `Params`:
a layer has `params + gains` parameters, and `sym + gains` of them are redundant. -/
theorem funDim_residual_rms_gains {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope d sees t)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperGainSpec sees κ d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (paperGainSpec sees κ d) (.rms ε)) θ + d * (d - 1) / 2
        + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).gains)
      = dIn * d + ∑ ℓ, ((κ ℓ).params d + (κ ℓ).gains) + d * dOut := by
  filter_upwards [ae_funDimOf_residual_gains (fun ℓ => (κ ℓ).kind sees) (.rms ε) hε
    (by rwa [Fintype.card_fin]) (card_fin_le_gf hIn) (card_fin_le_gf hOut) t
    (fun ℓ => (hκ ℓ).scope hd) μ] with θ h
  have h1 : Skips.funDimOf (residualFam (paperGainSpec sees κ d) (.rms ε)) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2
        + ∑ ℓ, (((κ ℓ).kind sees).sym + ((κ ℓ).kind sees).gains))
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperGainSpec sees κ d))) := h
  rw [finrank_netParams, finrank_gainWts_gf, sum_sym_gains_gf hκ, Fintype.card_fin] at h1
  omega

/-- **Theorem 5 for layers whose latents have gains.** The right side is `Params`: every layer has
its `params + gains` weights and `(n² + 2n)(n d + 1) + 3` connection parameters, and `R` is
`mhcRedundant n d L`. -/
theorem funDim_mhc_gains {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperGainSpec sees κ d) × (Fin L → GateIn n (Fin d))))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam (paperGainSpec sees κ d) (.rms ε) εg n) θ + d * (d - 1) / 2
        + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).gains) + mhcRedundant n d L
      = dIn * d + (∑ ℓ, ((κ ℓ).params d + (κ ℓ).gains)
          + L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3)) + d * dOut := by
  filter_upwards [ae_funDimOf_mhc_gains (fun ℓ => (κ ℓ).kind sees) hε hεg
    (by rwa [Fintype.card_fin]) (card_fin_le_gf hIn) (card_fin_le_gf hOut) t
    (fun ℓ => (hκ ℓ).scope hd) hn hL μ] with θ h
  have h1 : Skips.funDimOf (mhcFam (paperGainSpec sees κ d) (.rms ε) εg n) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2
        + ∑ ℓ, (((κ ℓ).kind sees).sym + ((κ ℓ).kind sees).gains)
        + mhcRedundant n (Fintype.card (Fin d)) L)
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperGainSpec sees κ d) × (Fin L → GateIn n (Fin d)))) := h
  have h2 : Module.finrank ℝ (Fin L → GateIn n (Fin d))
      = L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3) := by
    rw [Module.finrank_pi_fintype]
    simp only [finrank_gateIn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [finrank_netParams, Module.finrank_prod, finrank_gainWts_gf, h2, sum_sym_gains_gf hκ,
    Fintype.card_fin] at h1
  omega

end HyperLatent
