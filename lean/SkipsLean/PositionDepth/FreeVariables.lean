import SkipsLean.PositionDepth.FreeFamiliesMask
import SkipsLean.PositionDepth.GenericWeights
import SkipsLean.EqualRows.GenericUnits

/-!
# The lemma "Free variables", part (i), for almost all reads

Paper (extended abstract), Appendix C.3, the lemma "Free variables", and Lemma D.4 of the dimension
paper: for almost all reads of the layer, the outputs `w_λ(h)` of the hidden units, or the attention
weights, of the layer with the read `λ W` satisfy no polynomial relation in `λ` and `1/λ` with
analytic coefficients, on any open set `B` of hidden states as in the lemma. One statement per kind
of layer, without normalization (`chi0 false`), for `ε = 0` (`chi0 true`) and for `ε > 0`. The
families are free under conditions on the read (`EqualRows/FreeUnits.lean`,
`PositionDepth/FreeFamiliesRMS.lean`, `PositionDepth/FreeFamiliesMask.lean`), and these conditions
hold for almost all reads (`EqualRows/GenericUnits.lean`, `PositionDepth/GenericWeights.lean`). Part
(ii) is `FreeFamily.exists_finrank_iInf_ker_le`.
-/

namespace Skips

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

/-! ### MLP layers -/

section Units

variable {T d : Type*} [Fintype T] [Fintype d] [DecidableEq d] {hid : Type} [Fintype hid] {ε : ℝ}

/-- **`tanh` layers,** without normalization and for `ε = 0`. -/
theorem ae_freeFamily_tanh (z : Bool) (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      ∀ δ : ℝ, 0 < δ → (∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * Matrix.of c) t j) →
      ∀ W : Set (Matrix T hid ℝ), IsOpen W → IsPreconnected W → (Matrix.of fun _ _ => 1) ∈ W →
      FreeFamily B W fun lam h => Matrix.of fun t j =>
        Real.tanh (lam * (chi0 z h * Matrix.of c) t j) := by
  filter_upwards [ae_linearIndependent_columns (d := d) (hid := hid) (by omega)] with c hc
  intro B hB hB0 δ hδ hBδ W hW hWc hW1
  exact freeFamily_tanh z hd (Matrix.of c) hc B hB hB0 δ hδ hBδ W hW hWc hW1

/-- **`tanh` layers,** for `ε > 0`. -/
theorem ae_freeFamily_tanh_rmsNorm (hε : 0 < ε) (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      ∀ δ : ℝ, 0 < δ → (∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * Matrix.of c) t j) →
      ∀ W : Set (Matrix T hid ℝ), IsOpen W → IsPreconnected W → (Matrix.of fun _ _ => 1) ∈ W →
      FreeFamily B W fun lam h => Matrix.of fun t j =>
        Real.tanh (lam * (rmsNorm ε h * Matrix.of c) t j) := by
  filter_upwards [ae_linearIndependent_columns (d := d) (hid := hid) (by omega)] with c hc
  intro B hB hB0 δ hδ hBδ W hW hWc hW1
  exact freeFamily_tanh_rmsNorm hε hd (Matrix.of c) hc B hB hB0 δ hδ hBδ W hW hWc hW1

/-- **SwiGLU layers,** the gates `1 / (1 + e^{-λ z})`, without normalization and for `ε = 0`. -/
theorem ae_freeFamily_sigmoid (z : Bool) (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      ∀ δ : ℝ, 0 < δ → (∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * Matrix.of c) t j) →
      ∀ W : Set (Matrix T hid ℝ), IsOpen W → IsPreconnected W → (Matrix.of fun _ _ => 1) ∈ W →
      FreeFamily B W fun lam h => Matrix.of fun t j =>
        (1 + Real.exp (-(lam * (chi0 z h * Matrix.of c) t j)))⁻¹ := by
  filter_upwards [ae_linearIndependent_columns (d := d) (hid := hid) (by omega)] with c hc
  intro B hB hB0 δ hδ hBδ W hW hWc hW1
  exact freeFamily_sigmoid z hd (Matrix.of c) hc B hB hB0 δ hδ hBδ W hW hWc hW1

/-- **SwiGLU layers,** for `ε > 0`. -/
theorem ae_freeFamily_sigmoid_rmsNorm (hε : 0 < ε) (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      ∀ δ : ℝ, 0 < δ → (∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * Matrix.of c) t j) →
      ∀ W : Set (Matrix T hid ℝ), IsOpen W → IsPreconnected W → (Matrix.of fun _ _ => 1) ∈ W →
      FreeFamily B W fun lam h => Matrix.of fun t j =>
        (1 + Real.exp (-(lam * (rmsNorm ε h * Matrix.of c) t j)))⁻¹ := by
  filter_upwards [ae_linearIndependent_columns (d := d) (hid := hid) (by omega)] with c hc
  intro B hB hB0 δ hδ hBδ W hW hWc hW1
  exact freeFamily_sigmoid_rmsNorm hε hd (Matrix.of c) hc B hB hB0 δ hδ hBδ W hW hWc hW1

/-- **GELU and GeGLU layers,** the numbers `(Φ(λz), φ(λz))`, without normalization and for
`ε = 0`. -/
theorem ae_freeFamily_gauss (z : Bool) (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      ∀ δ : ℝ, 0 < δ → (∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * Matrix.of c) t j) →
      ∀ W : Set (Matrix T hid ℝ × Matrix T hid ℝ), IsOpen W → IsPreconnected W →
      (Matrix.of fun _ _ => 1, 0) ∈ W →
      FreeFamily B W fun lam h =>
        (Matrix.of fun t j => gaussCdf (lam * (chi0 z h * Matrix.of c) t j),
         Matrix.of fun t j => gaussPdf (lam * (chi0 z h * Matrix.of c) t j)) := by
  filter_upwards [ae_no_combination_vecMulVec (d := d) (hid := hid) hd] with c hc
  intro B hB hB0 δ hδ hBδ W hW hWc hW1
  exact freeFamily_gauss z hd (Matrix.of c) hc B hB hB0 δ hδ hBδ W hW hWc hW1

/-- **GELU and GeGLU layers,** for `ε > 0`. -/
theorem ae_freeFamily_gauss_rmsNorm (hε : 0 < ε) (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) →
      ∀ δ : ℝ, 0 < δ → (∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * Matrix.of c) t j) →
      ∀ W : Set (Matrix T hid ℝ × Matrix T hid ℝ), IsOpen W → IsPreconnected W →
      (Matrix.of fun _ _ => 1, 0) ∈ W →
      FreeFamily B W fun lam h =>
        (Matrix.of fun t j => gaussCdf (lam * (rmsNorm ε h * Matrix.of c) t j),
         Matrix.of fun t j => gaussPdf (lam * (rmsNorm ε h * Matrix.of c) t j)) := by
  filter_upwards [ae_no_combination_vecMulVec (d := d) (hid := hid) hd] with c hc
  intro B hB hB0 δ hδ hBδ W hW hWc hW1
  exact freeFamily_gauss_rmsNorm hε hd (Matrix.of c) hc B hB hB0 δ hδ hBδ W hW hWc hW1

end Units

/-! ### Attention layers -/

section Heads

universe u

variable {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] {ε : ℝ}
variable {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]

/-- **Attention layers with any mask,** a kernel that does not vanish at two different tokens (the
kernel `1`, or the powers of an invertible matrix) and any bias, without normalization and for
`ε = 0`: for almost all queries and keys the attention weights are free. `x (0, i, k, a)` and
`x (1, i, k, a)` are the entries `(a, k)` of the query and the key matrix of head `i`. -/
theorem ae_freeFamily_pairWeights (z : Bool) (hd : 2 ≤ Fintype.card d) (sees : T → T → Prop)
    [DecidableRel sees] (ref : T → T) (href : ∀ t, (∃ s, sees t s) → sees t (ref t))
    (K : T → T → Matrix dh dh ℝ) (hK : ∀ t s, t ≠ s → K t s ≠ 0) (b : H → T → T → ℝ) :
    ∀ᵐ x : (Fin 2 × H × dh × d) → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B →
      (∀ h ∈ B, ∀ t, h t ≠ 0) →
      FreeFamily B (Metric.ball (0 : H → RefPairs sees ref → ℝ) 2)
        fun lam h i p => pairWeights sees (fun i t s => lam • kernelProd K
          (Matrix.of fun a k => x (0, i, k, a)) (Matrix.of fun a k => x (1, i, k, a)) t s) b
          (chi0 z h) i p.1.1 p.1.2 := by
  filter_upwards [ae_linearIndependent_kernelProd (H := H) hd K hK] with x hx
  exact fun B hB hB0 => freeFamily_pairWeights_ref z hd sees ref href _ b hx B hB hB0

/-- **Attention layers with any mask,** for `ε > 0`. -/
theorem ae_freeFamily_pairWeights_rmsNorm (hε : 0 < ε) (hd : 2 ≤ Fintype.card d)
    (sees : T → T → Prop) [DecidableRel sees] (ref : T → T)
    (href : ∀ t, (∃ s, sees t s) → sees t (ref t)) (K : T → T → Matrix dh dh ℝ)
    (hK : ∀ t s, t ≠ s → K t s ≠ 0) (b : H → T → T → ℝ) :
    ∀ᵐ x : (Fin 2 × H × dh × d) → ℝ, ∀ B : Set (Matrix T d ℝ), IsOpen B →
      (∀ h ∈ B, ∀ t, h t ≠ 0) →
      FreeFamily B (Metric.ball (0 : H → RefPairs sees ref → ℝ) 2)
        fun lam h i p => pairWeights sees (fun i t s => lam • kernelProd K
          (Matrix.of fun a k => x (0, i, k, a)) (Matrix.of fun a k => x (1, i, k, a)) t s) b
          (rmsNorm ε h) i p.1.1 p.1.2 := by
  filter_upwards [ae_linearIndependent_kernelProd (H := H) hd K hK] with x hx
  exact fun B hB hB0 => freeFamily_pairWeights_ref_rmsNorm hε hd sees ref href _ b hx B hB hB0

end Heads

end Skips
