import HyperLatent.Networks.ChangeOfBasis
import LinearHybrid.General.Surface
import LinearHybrid.Networks.Skipless

/-!
# The changes of the weights that the paper names

Paper, Section 6: "The maps (2) and those of Proposition 2 can be applied together, and fix as many
entries as the theorems call redundant (Appendix C). […] nearby weights with the same function
differ only by these changes (Appendix C)."

Here the layers are any layers that come with maps of their weights that keep the function
(`LayerMaps`): the maps inside the layer, which give a surface of dimension `sym` through almost all
weights, and the change of basis of the hidden states. For the layers of the paper these maps are
`HybridLayer.maps` (`LinearHybrid/Layers/Inside.lean`).

* `LayerMaps`: these maps.
* `ResidualNamed`, `SkiplessNamed`: "these changes" for a network, a change of basis (2) with one
  matrix `G`, or with one matrix `G_ℓ` for every hidden state without skips, and maps inside the
  layers.
* `ResidualNamed.residualFam_eq`, `SkiplessNamed.skiplessFam_eq`: they keep the function.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **The maps of the weights of a layer that keep its function.** -/
structure LayerMaps (s : LayerSpec T d) (sym : ℕ) where
  /-- `inside q q'`: the weights `q'` are the image of `q` under the maps inside the layer. -/
  inside : s.Wt → s.Wt → Prop
  /-- All matrices and columns that act on the input, multiplied by `A` from the left. -/
  changeReads : Matrix d d ℝ → s.In → s.In
  /-- The maps inside the layer keep its function. -/
  out_eq : ∀ {q q'}, inside q q' → ∀ v, s.out q' v = s.out q v
  /-- The layer sees `A` as a factor of its input. -/
  f_changeReads : ∀ A R v, s.f (changeReads A R) v = s.f R (v * A)
  changeReads_one : ∀ R, changeReads 1 R = R
  changeReads_mul : ∀ A B R, changeReads A (changeReads B R) = changeReads (A * B) R
  /-- The maps inside the layer act on the columns, so they commute with a factor of the reads. -/
  inside_changeReads : ∀ {q q'}, inside q q' → ∀ A,
    inside (changeReads A q.1, q.2) (changeReads A q'.1, q'.2)
  analytic_changeReads :
    AnalyticOnNhd ℝ (fun p : Matrix d d ℝ × s.In => changeReads p.1 p.2) Set.univ
  /-- At almost all weights the maps inside the layer give a surface of dimension `sym`. -/
  surface : Generically fun q : s.Wt => Surface (inside q) sym q

variable {κ : Fin L → LayerSpec T d} {sym : Fin L → ℕ}

/-- **The changes of the weights of a residual network that the paper names:** maps inside the
layers, which turn the weights of the layer `ℓ` into `w ℓ`, and then the change of basis (2) with a
matrix `G`. -/
def ResidualNamed (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) (χ : HiddenNorm L)
    (θ θ' : NetParams d dIn dOut (LayerWts κ)) : Prop :=
  ∃ (G : Matrix d d ℝ) (w : LayerWts κ), χ.Passes G ∧ (∀ ℓ, (m ℓ).inside (θ.2.1 ℓ) (w ℓ))
    ∧ θ' = (θ.1 * G, fun ℓ => ((m ℓ).changeReads G⁻¹ (w ℓ).1, (w ℓ).2 * G), G⁻¹ * θ.2.2)

/-- **The changes of the weights of a skipless network that the paper names:** maps inside the
layers, which turn the weights of the layer `ℓ` into `w ℓ`, and then a change of basis `G ℓ` of
every hidden state. -/
def SkiplessNamed (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) (χ : HiddenNorm L)
    (θ θ' : NetParams d dIn dOut (LayerWts κ)) : Prop :=
  ∃ (G : Fin (L + 1) → Matrix d d ℝ) (w : LayerWts κ), (∀ k, χ.Passes (G k))
    ∧ (∀ ℓ, (m ℓ).inside (θ.2.1 ℓ) (w ℓ))
    ∧ θ' = (θ.1 * G 0,
        fun ℓ => ((m ℓ).changeReads (G ℓ.castSucc)⁻¹ (w ℓ).1, (w ℓ).2 * G ℓ.succ),
        (G (Fin.last L))⁻¹ * θ.2.2)

/-! ### The named changes keep the function -/

omit [Fintype T] in
/-- A layer in the new bases: with its input `v G` and the weights changed by `G` and `G'`, its
output is `𝓛(v) G'`. -/
private theorem out_change_net {s : LayerSpec T d} {n : ℕ} (m : LayerMaps s n) {q w : s.Wt}
    (hw : m.inside q w) {G : Matrix d d ℝ} (hG : IsUnit G.det) (G' : Matrix d d ℝ)
    (v : Matrix T d ℝ) :
    s.out (m.changeReads G⁻¹ w.1, w.2 * G') (v * G) = s.out q v * G' := by
  rw [← m.out_eq hw v]
  show s.f (m.changeReads G⁻¹ w.1) (v * G) * (w.2 * G') = s.f w.1 v * w.2 * G'
  rw [m.f_changeReads, Matrix.mul_nonsing_inv_cancel_right G v hG, Matrix.mul_assoc]

omit [Fintype T] in
/-- The normalizations of the hidden states in the new basis: `χ(h G) = χ(h) G`. -/
private theorem map_mul_net {χ : HiddenNorm L} {G : Matrix d d ℝ} (hG : χ.Passes G)
    (ℓ : Fin (L + 1)) (h : Matrix T d ℝ) : χ.map ℓ (h * G) = χ.map ℓ h * G :=
  Normalization.map_mul (hG.get ℓ) h

/-- A change of basis of a network is invertible. -/
private theorem isUnit_det_net {χ : HiddenNorm L} {G : Matrix d d ℝ} (hG : χ.Passes G) :
    IsUnit G.det :=
  (hG.get 0).isUnit_det

set_option linter.unusedSectionVars false in
/-- The named changes keep the function of a residual network. -/
theorem ResidualNamed.residualFam_eq {m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)} {χ : HiddenNorm L}
    {θ θ' : NetParams d dIn dOut (LayerWts κ)} (h : ResidualNamed m χ θ θ') :
    residualFam κ χ θ' = residualFam κ χ θ := by
  obtain ⟨G, w, hG, hw, rfl⟩ := h
  have hdet := isUnit_det_net hG
  funext x
  -- the hidden states get the factor `G`
  have hh : ∀ k, residualHidden
      (lyr κ fun ℓ => ((m ℓ).changeReads G⁻¹ (w ℓ).1, (w ℓ).2 * G)) χ.map (x * θ.1 * G) k
      = residualHidden (lyr κ θ.2.1) χ.map (x * θ.1) k * G := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ ℓ ih =>
      rw [residualHidden_succ, residualHidden_succ, ih, map_mul_net hG, Matrix.add_mul]
      exact congrArg _ (out_change_net (m ℓ) (hw ℓ) hdet G _)
  -- which cancels in the readout
  show χ.map (Fin.last L) (residualHidden _ χ.map (x * (θ.1 * G)) (Fin.last L)) * (G⁻¹ * θ.2.2)
    = χ.map (Fin.last L) (residualHidden (lyr κ θ.2.1) χ.map (x * θ.1) (Fin.last L)) * θ.2.2
  rw [← Matrix.mul_assoc x, hh, map_mul_net hG, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left G _ hdet]

set_option linter.unusedSectionVars false in
/-- The named changes keep the function of a skipless network. -/
theorem SkiplessNamed.skiplessFam_eq {m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)} {χ : HiddenNorm L}
    {θ θ' : NetParams d dIn dOut (LayerWts κ)} (h : SkiplessNamed m χ θ θ') :
    skiplessFam κ χ θ' = skiplessFam κ χ θ := by
  obtain ⟨G, w, hG, hw, rfl⟩ := h
  have hdet := fun k => isUnit_det_net (hG k)
  funext x
  -- the hidden state `k` gets the factor `G k`
  have hh : ∀ k, skiplessHidden
      (lyr κ fun ℓ => ((m ℓ).changeReads (G ℓ.castSucc)⁻¹ (w ℓ).1, (w ℓ).2 * G ℓ.succ)) χ.map
        (x * θ.1 * G 0) k = skiplessHidden (lyr κ θ.2.1) χ.map (x * θ.1) k * G k := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ ℓ ih =>
      simp only [skiplessHidden, Fin.induction_succ] at ih ⊢
      rw [ih, map_mul_net (hG _)]
      exact out_change_net (m ℓ) (hw ℓ) (hdet _) (G ℓ.succ) _
  -- and the last factor cancels in the readout
  show χ.map (Fin.last L) (skiplessHidden _ χ.map (x * (θ.1 * G 0)) (Fin.last L))
      * ((G (Fin.last L))⁻¹ * θ.2.2)
    = χ.map (Fin.last L) (skiplessHidden (lyr κ θ.2.1) χ.map (x * θ.1) (Fin.last L)) * θ.2.2
  rw [← Matrix.mul_assoc x, hh, map_mul_net (hG _), Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (hdet _)]

end LinearHybrid
