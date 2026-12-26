import HyperLatent.Deployed.FunDim
import HyperLatent.PaperForms

/-!
# Theorem 14 in the form of the paper: mHC as deployed

Paper, Appendix D.2. The deployed models compute the mixing matrices with `K` steps of the Sinkhorn
iteration, `sinkhornIter K`, and DeepSeek-V4 reads the streams at the end through gates
`a_{L+1} = σ(α ĥ_L φ + β)` (`mhcEndFam`). Theorem 14 gives the functional dimension with one or both
of these changes.

* `functionalDimension_mhc_steps`, `functionalDimension_mhc_end`,
  `functionalDimension_mhc_deployed`: the three cases for the kinds of layers of
  `HyperLatent/Layers/Kinds.lean`.
* `funDim_mhc_steps`, `funDim_mhc_end`, `funDim_mhc_deployed`: the same with all widths and counts
  written out as natural numbers, as in `HyperLatent/PaperForms.lean`.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

section Kinds

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **Theorem 14, finitely many Sinkhorn steps** and the sum of the streams at the end. -/
theorem functionalDimension_mhc_steps (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFamWith (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + connRedundant n n (Fintype.card d) L)
      = Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) := by
  obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨φ, hφ⟩ := exists_detects_steps (d := d) n K hd hεg
  exact ae_funDimOf_mhcFamWith (stepMix n K) _ (fun ℓ => (κ ℓ).sym) hε hεg hn hL (by omega) hIn
    hOut (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t
    (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ)) hφ μ

/-- **Theorem 14, gates at the end** with the doubly stochastic map `𝒮`. -/
theorem functionalDimension_mhc_end (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe)
    (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcEndFam sinkhorn (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + (connRedundant (2 * n - 1) n (Fintype.card d) L + 1))
      = Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)) := by
  obtain ⟨φ, hφ⟩ := exists_detects_exact (d := d) n (by omega) hεg
  exact ae_funDimOf_mhcEndFam (exactMix n) _ (fun ℓ => (κ ℓ).sym) hε hεg hεe hn hL hd hIn hOut
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ))
    (Set.mem_univ _) hφ μ

/-- **Theorem 14, finitely many Sinkhorn steps and gates at the end,** as in DeepSeek-V4. -/
theorem functionalDimension_mhc_deployed (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe)
    (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf
        (mhcEndFam (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + (connRedundant n n (Fintype.card d) L + 1))
      = Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)) := by
  obtain ⟨K, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨φ, hφ⟩ := exists_detects_steps (d := d) n K hd hεg
  exact ae_funDimOf_mhcEndFam (stepMix n K) _ (fun ℓ => (κ ℓ).sym) hε hεg hεe hn hL hd hIn hOut
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ))
    (Set.mem_singleton _) hφ μ

end Kinds

/-! ### The same with natural numbers -/

section Numbers

variable {T d dIn dOut n L : ℕ} {sees : Fin T → Fin T → Prop} [DecidableRel sees]
  {κ : Fin L → PaperLayer} {t : Fin T}

/-- The gates at the end have `n (nd + 1) + 1` parameters. -/
theorem finrank_endIn : Module.finrank ℝ (EndIn n (Fin d)) = n * (n * d + 1) + 1 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
    Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

private theorem card_fin_dp {k m : ℕ} (h : k ≤ m) : k ≤ Fintype.card (Fin m) := by
  rwa [Fintype.card_fin]

private theorem card_fin_dp' {k m : ℕ} (h : k ≤ m) :
    Fintype.card (Fin k) ≤ Fintype.card (Fin m) := by
  rwa [Fintype.card_fin, Fintype.card_fin]

private theorem sum_sym_kind_dp (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) :
    ∑ ℓ, ((κ ℓ).kind sees).sym = ∑ ℓ, (κ ℓ).sym :=
  Finset.sum_congr rfl fun ℓ _ => (hκ ℓ).sym_kind

private theorem finrank_conn_dp :
    Module.finrank ℝ (Fin L → GateIn n (Fin d)) = L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3) := by
  rw [Module.finrank_pi_fintype, Finset.sum_congr rfl fun _ _ => finrank_gateIn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem finiteDimensional_mid_dp : FiniteDimensional ℝ
    ((LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d)) := by
  have h1 : FiniteDimensional ℝ
      (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) := inferInstance
  have h2 : FiniteDimensional ℝ (EndIn n (Fin d)) := inferInstance
  exact Module.Finite.prod

/-- **Theorem 14 (mHC as deployed), finitely many Sinkhorn steps.** Let the layers be those of
Theorem 2, under pre-RMSNorm, with the connections (7) and the matrix after `K ≥ 1` steps of the
Sinkhorn iteration in the place of `𝒮`. For almost all weights, the functional dimension is
`Params - d (d - 1)/2 - layer symmetries - R'`, where `R'` is `n² (nd + 1) + 2n (n - 1) d + 3` for
the first layer and `n (nd + 1) + 3` for each of the layers `2, …, L`. The right side is
`Params`. -/
theorem funDim_mhc_steps {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFamWith (sinkhornIter K) (paperSpec sees κ d) (.rms ε) εg) θ
        + d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
        + (n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3 + (L - 1) * (n * (n * d + 1) + 3))
      = dIn * d + (∑ ℓ, (κ ℓ).params d + L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3)) + d * dOut := by
  filter_upwards [functionalDimension_mhc_steps (fun ℓ => (κ ℓ).kind sees) hε hεg (card_fin_dp hd)
    (card_fin_dp' hIn) (card_fin_dp' hOut) t (fun ℓ => (hκ ℓ).scope hd) hn hL hK μ] with θ h
  have h1 : Skips.funDimOf (mhcFamWith (sinkhornIter K) (paperSpec sees κ d) (.rms ε) εg) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2 + ∑ ℓ, ((κ ℓ).kind sees).sym
        + connRedundant n n (Fintype.card (Fin d)) L)
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d)))) := h
  rw [finrank_netParams, Module.finrank_prod, finrank_layerWts, finrank_conn_dp, Fintype.card_fin,
    sum_sym_kind_dp hκ, connRedundant] at h1
  omega

/-- **Theorem 14 (mHC as deployed), gates at the end:** the doubly stochastic map `𝒮`, and gates
`a_{L+1} = σ(α ĥ_L φ + β)` in the place of the sum of the streams at the end. Here `R'` is
`n² (nd + 1) + 2n (n - 1) d + 3` for the first layer, `(2n - 1)(nd + 1) + 3` for each of the layers
`2, …, L`, and `1` for the scale `α` of the gates at the end. -/
theorem funDim_mhc_end {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      ((LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcEndFam sinkhorn (paperSpec sees κ d) (.rms ε) εg εe) θ
        + d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
        + (n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3
          + (L - 1) * ((2 * n - 1) * (n * d + 1) + 3) + 1)
      = dIn * d + (∑ ℓ, (κ ℓ).params d + L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3)
          + (n * (n * d + 1) + 1)) + d * dOut := by
  filter_upwards [functionalDimension_mhc_end (fun ℓ => (κ ℓ).kind sees) hε hεg hεe
    (card_fin_dp hd) (card_fin_dp' hIn) (card_fin_dp' hOut) t (fun ℓ => (hκ ℓ).scope hd) hn hL μ]
    with θ h
  have h1 : Skips.funDimOf (mhcEndFam sinkhorn (paperSpec sees κ d) (.rms ε) εg εe) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2 + ∑ ℓ, ((κ ℓ).kind sees).sym
        + (connRedundant (2 * n - 1) n (Fintype.card (Fin d)) L + 1))
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        ((LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d))) := h
  have := finiteDimensional_mid_dp (sees := sees) (κ := κ) (n := n) (d := d)
  rw [finrank_netParams, Module.finrank_prod, Module.finrank_prod, finrank_layerWts,
    finrank_conn_dp, finrank_endIn, Fintype.card_fin, sum_sym_kind_dp hκ, connRedundant] at h1
  omega

/-- **Theorem 14 (mHC as deployed), both changes,** as in DeepSeek-V4: `K ≥ 1` steps of the Sinkhorn
iteration in the place of `𝒮`, and gates at the end. Here `R'` is `n² (nd + 1) + 2n (n - 1) d + 3`
for the first layer, `n (nd + 1) + 3` for each of the layers `2, …, L`, and `1` for the scale `α` of
the gates at the end. -/
theorem funDim_mhc_deployed {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      ((LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcEndFam (sinkhornIter K) (paperSpec sees κ d) (.rms ε) εg εe) θ
        + d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
        + (n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3 + (L - 1) * (n * (n * d + 1) + 3) + 1)
      = dIn * d + (∑ ℓ, (κ ℓ).params d + L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3)
          + (n * (n * d + 1) + 1)) + d * dOut := by
  filter_upwards [functionalDimension_mhc_deployed (fun ℓ => (κ ℓ).kind sees) hε hεg hεe
    (card_fin_dp hd) (card_fin_dp' hIn) (card_fin_dp' hOut) t (fun ℓ => (hκ ℓ).scope hd) hn hL hK
    μ] with θ h
  have h1 : Skips.funDimOf (mhcEndFam (sinkhornIter K) (paperSpec sees κ d) (.rms ε) εg εe) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2 + ∑ ℓ, ((κ ℓ).kind sees).sym
        + (connRedundant n n (Fintype.card (Fin d)) L + 1))
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        ((LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d))) := h
  have := finiteDimensional_mid_dp (sees := sees) (κ := κ) (n := n) (d := d)
  rw [finrank_netParams, Module.finrank_prod, Module.finrank_prod, finrank_layerWts,
    finrank_conn_dp, finrank_endIn, Fintype.card_fin, sum_sym_kind_dp hκ, connRedundant] at h1
  omega

end Numbers

end HyperLatent
