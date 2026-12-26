import HyperLatent.PaperForms

/-!
# The same number of parameters in a standard transformer

Paper, Section 5: "At the same number of parameters, a standard transformer has a larger functional
dimension […]. With GELU layers, pre-RMSNorm and the same `d`, heads and number of parameters, its
functional dimension exceeds that of mHC by `R`, that of static hyper-connections by `n² + 1` per
layer at large depth, and that of MLA by the difference of the layer symmetries."

The standard transformer is a residual network with the layers `κ'` (attention with rotary
embeddings and GELU layers in the paper), with its own depth and its own numbers of inputs and
outputs; the other network has the layers `κ`. The hypotheses say that both have the same number of
parameters and, for hyper-connections, the same layer symmetries: those of the heads, since a hidden
unit of a GELU layer has none.

* `funDim_standard_mla`: two residual networks, one of them with MLA. `funDim_mla_lt_standard`: the
  standard transformer has the larger functional dimension if its layers have fewer symmetries. With
  the same heads they do: `sym_attention_lt_mla`, `sym_attention_lt_mlaDirect`, and with rotary
  embeddings `sym_rotary_le_attention`.
* `funDim_standard_static`: `L (n² + 1) + (n - 1) (2n - 1)` for static hyper-connections with
  `2n ≤ L + 1`.
* `funDim_standard_mhc`: `R` for mHC.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut dIn' dOut' n L L' : ℕ} {sees : Fin T → Fin T → Prop} [DecidableRel sees]
  {κ : Fin L → PaperLayer} {κ' : Fin L' → PaperLayer} {t : Fin T}

/-- An MLA layer has more layer symmetries than an attention layer with the same heads. -/
theorem sym_attention_lt_mla (H dh dc dc' : ℕ) {p : ℕ} (hp : 0 < p) (ϑ : Fin p → ℝ)
    (ν ν' : Normalization) :
    (PaperLayer.attention H dh).sym < (PaperLayer.mla H dh dc dc' p ϑ ν ν').sym := by
  simp only [PaperLayer.sym, ← Nat.mul_assoc, Nat.mul_comm H 2]
  omega

/-- The same without query compression. -/
theorem sym_attention_lt_mlaDirect (H dh dc : ℕ) {p : ℕ} (hp : 0 < p) (ϑ : Fin p → ℝ)
    (ν : Normalization) :
    (PaperLayer.attention H dh).sym < (PaperLayer.mlaDirect H dh dc p ϑ ν).sym := by
  simp only [PaperLayer.sym, ← Nat.mul_assoc, Nat.mul_comm H 2]
  omega

/-- Rotary embeddings leave a head `d_h² + d_h` symmetries in the place of `2 d_h²`, which are not
more. -/
theorem sym_rotary_le_attention (H p : ℕ) (ϑ : Fin p → ℝ) :
    (PaperLayer.rotary H p ϑ).sym ≤ (PaperLayer.attention H (2 * p)).sym := by
  simp only [PaperLayer.sym]
  exact Nat.mul_le_mul_left H (by nlinarith [Nat.le_self_pow (two_ne_zero) (2 * p)])

/-- **Two residual networks with the same number of parameters** under pre-RMSNorm: their functional
dimensions differ by the difference of the layer symmetries. -/
theorem funDim_standard_mla {ε : Fin (L + 1) → ℝ} {ε' : Fin (L' + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hε' : ∀ ℓ, 0 < ε' ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hIn' : d ≤ dIn')
    (hOut' : d ≤ dOut') (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hκ' : ∀ ℓ, (κ' ℓ).InScope d sees t)
    (hP : dIn' * d + ∑ ℓ, (κ' ℓ).params d + d * dOut' = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn') (Fin dOut') (LayerWts (paperSpec sees κ' d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ',
      Skips.funDimOf (residualFam (paperSpec sees κ' d) (.rms ε')) θ' + ∑ ℓ, (κ' ℓ).sym
        = Skips.funDimOf (residualFam (paperSpec sees κ d) (.rms ε)) θ + ∑ ℓ, (κ ℓ).sym := by
  filter_upwards [funDim_residual_rms hε hd hIn hOut hκ μ] with θ h
  filter_upwards [funDim_residual_rms hε' hd hIn' hOut' hκ' μ'] with θ' h'
  omega

/-- **At the same number of parameters, a standard transformer has a larger functional dimension
than a network with MLA,** if its layers have fewer symmetries in total. -/
theorem funDim_mla_lt_standard {ε : Fin (L + 1) → ℝ} {ε' : Fin (L' + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hε' : ∀ ℓ, 0 < ε' ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hIn' : d ≤ dIn')
    (hOut' : d ≤ dOut') (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hκ' : ∀ ℓ, (κ' ℓ).InScope d sees t)
    (hsym : ∑ ℓ, (κ' ℓ).sym < ∑ ℓ, (κ ℓ).sym)
    (hP : dIn' * d + ∑ ℓ, (κ' ℓ).params d + d * dOut' = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn') (Fin dOut') (LayerWts (paperSpec sees κ' d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ',
      Skips.funDimOf (residualFam (paperSpec sees κ d) (.rms ε)) θ
        < Skips.funDimOf (residualFam (paperSpec sees κ' d) (.rms ε')) θ' := by
  filter_upwards [funDim_standard_mla hε hε' hd hIn hOut hIn' hOut' hκ hκ' hP μ μ'] with θ h
  filter_upwards [h] with θ' h'
  omega

/-- **Static hyper-connections and a standard transformer** with the same number of parameters under
pre-RMSNorm, for `2n ≤ L + 1`: "`n² + 1` per layer at large depth". -/
theorem funDim_standard_static {ε : Fin (L + 1) → ℝ} {ε' : Fin (L' + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hε' : ∀ ℓ, 0 < ε' ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hIn' : d ≤ dIn')
    (hOut' : d ≤ dOut') (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hκ' : ∀ ℓ, (κ' ℓ).InScope d sees t)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hnL : 2 * n ≤ L + 1) (hsym : ∑ ℓ, (κ' ℓ).sym = ∑ ℓ, (κ ℓ).sym)
    (hP : dIn' * d + ∑ ℓ, (κ' ℓ).params d + d * dOut'
      = dIn * d + (∑ ℓ, (κ ℓ).params d + L * (n ^ 2 + 2 * n)) + d * dOut)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × StaticConn n L))) [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn') (Fin dOut') (LayerWts (paperSpec sees κ' d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ', Skips.funDimOf (residualFam (paperSpec sees κ' d) (.rms ε')) θ'
      = Skips.funDimOf (staticFam (paperSpec sees κ d) (.rms ε) n) θ
        + (L * (n ^ 2 + 1) + (n - 1) * (2 * n - 1)) := by
  -- the residual network with the layers `κ`
  let μ₀ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))) :=
    Measure.addHaar
  filter_upwards [funDim_static_rms hε hd hIn hOut hκ hn hL μ μ₀] with θ h
  obtain ⟨θ₀, h1, h2⟩ := (h.and (funDim_residual_rms hε hd hIn hOut hκ μ₀)).exists
  filter_upwards [funDim_residual_rms hε' hd hIn' hOut' hκ' μ'] with θ' h'
  rw [ite_eq_left hnL] at h1
  -- the count of the connections: `L (n² + 2n) = e(n, L) + L + L (n² + 1) + (n - 1)(2n - 1)`
  have h3 : L * (n ^ 2 + 2 * n)
      = (n - 1) * (2 * L - 2 * n + 1) + L + (L * (n ^ 2 + 1) + (n - 1) * (2 * n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, L = 2 * m + 1 + k := ⟨L - (2 * m + 1), by omega⟩
    have e1 : 2 * (2 * m + 1 + k) - 2 * (m + 1) + 1 = 2 * m + 2 * k + 1 := by omega
    have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [e1, e2, Nat.add_sub_cancel]
    ring
  omega

/-- **mHC and a standard transformer** with the same number of parameters under pre-RMSNorm: the
functional dimension of the standard transformer is larger by `R`. -/
theorem funDim_standard_mhc {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {ε' : Fin (L' + 1) → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hε' : ∀ ℓ, 0 < ε' ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hIn' : d ≤ dIn') (hOut' : d ≤ dOut') (hκ : ∀ ℓ, (κ ℓ).InScope d sees t)
    (hκ' : ∀ ℓ, (κ' ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (hsym : ∑ ℓ, (κ' ℓ).sym = ∑ ℓ, (κ ℓ).sym)
    (hP : dIn' * d + ∑ ℓ, (κ' ℓ).params d + d * dOut'
      = dIn * d + (∑ ℓ, (κ ℓ).params d + L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3)) + d * dOut)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))))) [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn') (Fin dOut') (LayerWts (paperSpec sees κ' d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ', Skips.funDimOf (residualFam (paperSpec sees κ' d) (.rms ε')) θ'
      = Skips.funDimOf (mhcFam (paperSpec sees κ d) (.rms ε) εg n) θ
        + ((L - 2) * ((2 * n - 1) * (n * d + 1) + 3)
          + (n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3) + (n ^ 2 * (n * d + 1) + 3)) := by
  filter_upwards [funDim_mhc hε hεg hd hIn hOut hκ hn hL μ] with θ h
  filter_upwards [funDim_residual_rms hε' hd hIn' hOut' hκ' μ'] with θ' h'
  omega

end HyperLatent
