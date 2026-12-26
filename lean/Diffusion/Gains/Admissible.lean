import Diffusion.Gains.Computed
import Diffusion.Gains.LayerNorm
import Diffusion.Gains.Residual
import Diffusion.Gains.Skipless

/-!
# The networks of the paper, with all kinds of layers

Here the parts come together. (F2) for networks of any mixture of the kinds of layers in the scope
of Appendix A, attention layers with normalized queries and keys among them, is proved in
`Gains/Residual.lean` with skips and in `Gains/Skipless.lean` without. So these networks have all
that Theorems 2 and 4 use (`GainAdmissible`, `Gains/Theorem.lean`, `Gains/Computed.lean`), and the
hypothesis of Proposition 16 (`Gains/LayerNorm.lean`) holds. `Diffusion/Main.lean` states the
theorems with the widths and counts of the paper.

* `exists_gainAdmissible`: the networks are admissible, with and without skips.
* `ae_funDimOn_layerNorm`: Proposition 16.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]

/-- **Every network with layers of the scope is admissible** for the general theorems, with the
layer symmetries of the paper. -/
theorem exists_gainAdmissible {ε : ℝ} (hε : 0 < ε) (κ : Fin L → GainKind T) {t : T} {skips : Bool}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t skips) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ N : GainAdmissible (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut skips,
      N.syms.count = ∑ ℓ, (κ ℓ).sym := by
  have hd0 : 0 < Fintype.card d := by omega
  have hcount := count_gainRegular hε hκ hd0 hdIn hdOut
  refine ⟨{ gainRegular hε hκ hd0 hdIn hdOut with plain := fun ν _ => ?_ }, hcount⟩
  cases skips with
  | true =>
    filter_upwards [ae_funDimOn_ofKinds_residual hε κ t hκ hd hdIn hdOut ν] with θ hθ
    rw [hcount, basisDim, ite_eq_left rfl, one_mul]
    exact hθ
  | false =>
    filter_upwards [ae_funDimOn_ofKinds_skipless hε κ t hκ hd hdIn hdOut ν] with θ hθ
    rw [hcount, basisDim, ite_eq_right Bool.false_ne_true]
    exact hθ

/-- **Proposition 16 (Free modulation under LayerNorm).** "Let every layer have a free scale and a
free gate, of its own or shared, and the readout a free scale. At three or more timesteps and for
almost all parameters, the functional dimension is `Params - K - layer symmetries - d_in`", for the
residual network (2) under LayerNorm, whose layers are MLP layers and attention layers with
normalized queries and keys. -/
theorem ae_funDimOn_layerNorm {κ : Fin L → GainKind T} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}
    {ε : ℝ} (hε : 0 < ε) (t : T) (hκ : ∀ ℓ, (κ ℓ).LayerNormScope d t) (hd : 4 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (c : Sharing L I G) (hc : c.Enough false) (hS : 3 ≤ S)
    (μ : Measure (GainModParams (GainArch.ofKinds (d := d) (lnNorm ε) κ) I G S dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainFam (GainArch.ofKinds (d := d) (lnNorm ε) κ) 1 c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + ∑ ℓ, (κ ℓ).sym + Fintype.card dIn)
      = Module.finrank ℝ
        (GainModParams (GainArch.ofKinds (d := d) (lnNorm ε) κ) I G S dIn dOut) := by
  -- (F2) for the residual network of width `d - 1` with the same layers
  have hm : Fintype.card (Fin (Fintype.card d - 1)) = Fintype.card d - 1 := Fintype.card_fin _
  refine ae_funDimOn_layerNorm_of_residualF2 hε t hκ hd hdIn hdOut (fun ε' hε' ν _ => ?_) c hc hS μ
  exact ae_funDimOn_ofKinds_residual hε' κ t (skips := true)
    (fun ℓ => (hκ ℓ).scope (by omega) (by omega)) (by omega) (by omega) (by omega) ν

end Diffusion
