import LinearHybrid.Layers.Inside
import LinearHybrid.Main

/-!
# The changes of the weights of a hybrid that the paper names

Paper, Section 6: "The maps (2) and those of Proposition 2 can be applied together, and fix as many
entries as the theorems call redundant (Appendix C). […] nearby weights with the same function
differ only by these changes (Appendix C)."

* `HybridNamed θ θ'`: the weights `θ'` of a residual network are the image of the weights `θ` under
  maps inside the layers (`HybridLayer.Inside`: Proposition 2 and Appendix A) and a change of basis
  (2) with one matrix `G`.
* `HybridSkiplessNamed θ θ'`: the same without skips, with a matrix `G_ℓ` for every hidden state.
* `HybridNamed.residualFam_eq`, `HybridSkiplessNamed.skiplessFam_eq`: these changes keep the
  function.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer}

/-- **The changes of the weights of a residual hybrid that the paper names:** maps inside the
layers, which turn the weights of the layer `ℓ` into `w ℓ`, and then the change of basis (2) with a
matrix `G`, which is invertible, or orthogonal under pre-RMSNorm. -/
def HybridNamed (κ : Fin L → HybridLayer) (T : ℕ) (χ : HiddenNorm L)
    (θ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))) : Prop :=
  ∃ (G : Matrix (Fin d) (Fin d) ℝ) (w : LayerWts (hybridSpec κ T d)), χ.Passes G
    ∧ (∀ ℓ, (κ ℓ).Inside T d (θ.2.1 ℓ) (w ℓ))
    ∧ θ' = (θ.1 * G, fun ℓ => ((κ ℓ).changeReads T d G⁻¹ (w ℓ).1, (w ℓ).2 * G), G⁻¹ * θ.2.2)

/-- **The changes of the weights of a skipless hybrid that the paper names:** maps inside the
layers, which turn the weights of the layer `ℓ` into `w ℓ`, and then a change of basis `G ℓ` of
every hidden state. -/
def HybridSkiplessNamed (κ : Fin L → HybridLayer) (T : ℕ) (χ : HiddenNorm L)
    (θ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))) : Prop :=
  ∃ (G : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ) (w : LayerWts (hybridSpec κ T d)),
    (∀ k, χ.Passes (G k)) ∧ (∀ ℓ, (κ ℓ).Inside T d (θ.2.1 ℓ) (w ℓ))
    ∧ θ' = (θ.1 * G 0,
        fun ℓ => ((κ ℓ).changeReads T d (G ℓ.castSucc)⁻¹ (w ℓ).1, (w ℓ).2 * G ℓ.succ),
        (G (Fin.last L))⁻¹ * θ.2.2)

/-- The changes that the paper names keep the function of a residual hybrid. -/
theorem HybridNamed.residualFam_eq {χ : HiddenNorm L} (hd : 0 < d) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    {θ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))}
    (h : HybridNamed κ T χ θ θ') :
    residualFam (hybridSpec κ T d) χ θ' = residualFam (hybridSpec κ T d) χ θ :=
  ResidualNamed.residualFam_eq (m := fun ℓ => (κ ℓ).maps hd (hκ ℓ)) h

/-- The changes that the paper names keep the function of a skipless hybrid. -/
theorem HybridSkiplessNamed.skiplessFam_eq {χ : HiddenNorm L} (hd : 0 < d)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    {θ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))}
    (h : HybridSkiplessNamed κ T χ θ θ') :
    skiplessFam (hybridSpec κ T d) χ θ' = skiplessFam (hybridSpec κ T d) χ θ :=
  SkiplessNamed.skiplessFam_eq (m := fun ℓ => (κ ℓ).maps hd (hκ ℓ)) h

end LinearHybrid
