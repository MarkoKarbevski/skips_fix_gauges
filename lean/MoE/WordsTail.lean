import HyperLatent.General.Submersion
import LinearHybrid.MainWords
import MoE.ReadForm
import MoE.WordsBound
import SkipsLean.OneHot.Tail
import Batteries.Tactic.OpenPrivate

/-!
# One-hot inputs: the network after the first layer

The proof for one-hot inputs uses the theorem on real inputs for the network after the first layer
(`Skips.TailGood`). Here it is for the networks of this library, whatever their layers are.

* `ae_funDim_toParams`: the value of the functional dimension on real inputs in the form of
  `SkipsLean`.
* `exists_tailGood_residual`, `exists_tailGood_skipless`: weights that are good for the theorem on
  one-hot inputs, from the properties `Isolated` and `Chained` of the layers.
-/

namespace MoE

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

open private exists_tailRest tailEval from LinearHybrid.Networks.Skipless
open private generically_injective_nwk tailEval_nwk from LinearHybrid.Words.Network

variable {T d dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dOut] {L : ℕ}
  {κ : Fin L → LayerSpec T d} {φ : ∀ ℓ, ReadForm (κ ℓ)} {ν : Normalization}

/-- **The functional dimension on real inputs in the two forms.** -/
theorem ae_funDim_toParams {dIn : Type} [Fintype dIn]
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hν : ν.Pos) (b : Bool) {r : ℕ}
    (h : ∀ (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
      Skips.funDimOf (netFam b κ (constNorm L ν)) θ + r
        = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)))
    (μ : Measure (Skips.Params (arch κ φ ν) dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDim (arch κ φ ν) (stream d L b) θ + r
      = Module.finrank ℝ (Skips.Params (arch κ φ ν) dIn dOut) := by
  let Φ := (toParams κ φ ν dIn dOut).symm.toContinuousLinearEquiv
  have : ProperSpace (NetParams d dIn dOut (LayerWts κ)) := FiniteDimensional.proper ℝ _
  have h1 := ae_funDimOf_comp (Measure.addHaar : Measure (NetParams d dIn dOut (LayerWts κ))) μ
    (netFam b κ (constNorm L ν)) (fun x => analyticOnNhd_netFam hκ (constNorm_pos hν) x)
    (M := Φ) (Φ.toContinuousLinearMap.analyticOnNhd _) (Filter.Eventually.of_forall fun q => by
      have e : fderiv ℝ Φ q = (Φ : _ →L[ℝ] _) := Φ.fderiv
      rw [e]
      exact Φ.surjective) (h _)
  filter_upwards [h1] with θ hθ
  rw [(toParams κ φ ν dIn dOut).finrank_eq] at hθ
  rw [← hθ, Skips.funDim_eq_funDimOf]
  congr 2
  funext q x
  exact ((congrArg (fun q => Skips.eval (arch κ φ ν) (stream d L b) q x)
    ((toParams κ φ ν dIn dOut).apply_symm_apply q)).symm.trans (eval_toParams b _ x))

/-- The network after the first hidden state is the network with the embedding `1`. -/
theorem suffix_toParams (b : Bool) (p : LayerWts κ × Matrix d dOut ℝ) (h : Matrix T d ℝ) :
    Skips.suffix (arch κ φ ν) (stream d L b) (toParams κ φ ν d dOut (1, p.1, p.2)) 0 h
      = netFam b κ (constNorm L ν) ((1, p.1, p.2) : NetParams d d dOut (LayerWts κ)) h := by
  have h1 := eval_toParams (φ := φ) (ν := ν) b
    ((1, p.1, p.2) : NetParams d d dOut (LayerWts κ)) h
  rw [Skips.eval_eq_suffix_zero] at h1
  refine Eq.trans (congrArg _ (Matrix.mul_one h).symm) h1

/-- **With skips:** good weights for the network after the first layer. -/
theorem exists_tailGood_residual [Nonempty T] (hν : ν.Pos) (sym : Fin L → ℕ)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ))
    (hOut : Fintype.card d ≤ Fintype.card dOut) {dIn : Type} [Fintype dIn] :
    ∃ θ : Skips.Params (arch κ φ ν) dIn dOut,
      Skips.TailGood (arch κ φ ν) 1 θ (ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  refine Skips.exists_tailGood_of_ae (arch κ φ ν) 1 (fun ℓ => (φ ℓ).analytic)
    (Normalization.analyticOnNhd_map hν) (fun μ _ => ?_) ?_
  · refine ae_funDim_toParams hκ hν true (fun μ _ => ?_) μ
    have h1 := ae_funDimOf_residualFam_of_isolated (dOut := dOut) κ sym (constNorm L ν)
      (constNorm_pos hν) (dIn := d) le_rfl hOut hsym hiso μ
    rw [constNorm_dim] at h1
    rw [netFam_true]
    exact h1
  · obtain ⟨p, hp⟩ := (generically_injective_nwk (dOut := dOut) hκ
      (χ := (constNorm L ν).get) (constNorm_pos hν) hOut 0).exists_mem
    refine ⟨toParams κ φ ν d dOut (1, p.1, p.2), 0, ?_⟩
    have e : (fun h' : Matrix T d ℝ => Skips.suffix (arch κ φ ν) 1
        (toParams κ φ ν d dOut (1, p.1, p.2)) 0 h') = tailEval_nwk κ (constNorm L ν).get p := by
      funext h
      refine (suffix_toParams true p h).trans ?_
      rw [netFam_true]
      show residualEval _ _ (1 : Matrix d d ℝ) p.2 h = _
      unfold residualEval
      rw [Matrix.mul_one]
      rfl
    rw [e]
    exact hp

/-- **Without skips:** good weights for the network after the first layer. -/
theorem exists_tailGood_skipless [Nonempty T] (hν : ν.Pos) (sym : Fin L → ℕ)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hch : ∀ ℓ, Chained (κ ℓ) (sym ℓ))
    (hOut : Fintype.card d ≤ Fintype.card dOut) {dIn : Type} [Fintype dIn] :
    ∃ θ : Skips.Params (arch κ φ ν) dIn dOut,
      Skips.TailGood (arch κ φ ν) 0 θ
        ((L + 1) * ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  refine Skips.exists_tailGood_of_ae (arch κ φ ν) 0 (fun ℓ => (φ ℓ).analytic)
    (Normalization.analyticOnNhd_map hν) (fun μ _ => ?_) ?_
  · refine ae_funDim_toParams hκ hν false (fun μ _ => ?_) μ
    have h1 := ae_funDimOf_skiplessFam_of_chained (dOut := dOut) κ sym (constNorm L ν)
      (constNorm_pos hν) (dIn := d) le_rfl hOut hsym hch μ
    rw [constNorm_dim] at h1
    rw [netFam_false]
    exact h1
  · obtain ⟨p, ⟨h₀, hp⟩, -⟩ := exists_tailRest (dOut := dOut) κ sym (constNorm L ν).get
      (constNorm_pos hν) hOut hκ hch
    refine ⟨toParams κ φ ν d dOut (1, p.1, p.2), h₀, ?_⟩
    have e : (fun h' : Matrix T d ℝ => Skips.suffix (arch κ φ ν) 0
        (toParams κ φ ν d dOut (1, p.1, p.2)) 0 h') = tailEval κ (constNorm L ν).get p := by
      funext h
      refine (suffix_toParams false p h).trans ?_
      rw [netFam_false]
      show skiplessEval _ _ (1 : Matrix d d ℝ) p.2 h = _
      unfold skiplessEval
      rw [Matrix.mul_one]
      rfl
    rw [e]
    exact hp

end MoE
