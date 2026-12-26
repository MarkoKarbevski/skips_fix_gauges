import Diffusion.General.FunDim
import HyperLatent.Networks.Families
import SkipsLean.EqualRows.StepRMS

/-!
# Networks without skips: good weights, and what the lower bound uses of a layer

Paper, (F2) in Section 2, without skip connections, and Appendix B.2 for layers with normalized
queries and keys. The network is `h_0 = x E`, `h_ℓ = 𝓛_ℓ(N(h_{ℓ-1}))` and `y = N(h_L) D`, with the
RMSNorm `N` with a constant `ε > 0`. Its layers are any layers in the sense of
`HyperLatent.LayerSpec`: maps `𝓛(v) = f(R, v) W` of the input `v` and of the weights `(R, W)`.

The proof of the lower bound on the functional dimension is that of the companion paper (Appendix D;
`SkipsLean/EqualRows/StepRMS.lean` and `TheoremRMS.lean`): it takes the layers one after the other,
from the last one to the first one, and chooses for every layer good weights. In that library the
weights of a layer are a matrix that reads and a matrix that writes. Here they are a point of any
space of finite dimension, so that layers with gains are allowed as well. For `ε > 0` the network is
analytic at all hidden states, so no base point is needed.

* `rest`: the network after a hidden state, as a function `G` of the later weights `p` and of the
  hidden state `h`. `prepend s ε G`: the same with the layer `s` in front.
* `flatAfter G p`: the pairs `(Z, η)` of a matrix and a direction of the weights along which `G`
  does not move when the hidden state moves along `h Z`, for all hidden states `h`.
* `Good G p r`: at some hidden state the derivative of `G` in the hidden state is one-to-one, and
  `flatAfter G p` has dimension at most `r`.
* `FreeCount`, `LayerData`: what the step from one layer to the one before it uses of a layer.
-/

namespace Diffusion

open Matrix Skips Filter
open HyperLatent (LayerSpec LayerWts NetParams)
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-! ### The network -/

/-- **The hidden states of a network without skips,** from the first one, `h`, on:
`h_ℓ = 𝓛_ℓ(N(h_{ℓ-1}))`. -/
noncomputable def skiplessHidden (κ : Fin L → LayerSpec T d) (ε : ℝ) (w : LayerWts κ)
    (h : Matrix T d ℝ) : Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction (motive := fun _ => Matrix T d ℝ) h
    (fun ℓ h' => (κ ℓ).out (w ℓ) (rmsNorm ε h'))

/-- **The network after its first hidden state** `h`: `N(h_L) D`, as a function of the weights of
the layers, the readout `D` and `h`. -/
noncomputable def rest (κ : Fin L → LayerSpec T d) (ε : ℝ)
    (z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ) : Matrix T dOut ℝ :=
  rmsNorm ε (skiplessHidden κ ε z.1.1 z.2 (Fin.last L)) * z.1.2

/-- **The network without skips** as a family of functions of its parameters `(E, w, D)`. -/
noncomputable def skiplessFam (κ : Fin L → LayerSpec T d) (ε : ℝ)
    (θ : NetParams d dIn dOut (LayerWts κ)) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  rest κ ε (θ.2, x * θ.1)

omit [Fintype T] in
@[simp] theorem skiplessHidden_zero (κ : Fin L → LayerSpec T d) (ε : ℝ) (w : LayerWts κ)
    (h : Matrix T d ℝ) : skiplessHidden κ ε w h 0 = h := by
  simp [skiplessHidden]

omit [Fintype T] in
@[simp] theorem skiplessHidden_succ (κ : Fin L → LayerSpec T d) (ε : ℝ) (w : LayerWts κ)
    (h : Matrix T d ℝ) (ℓ : Fin L) : skiplessHidden κ ε w h ℓ.succ
      = (κ ℓ).out (w ℓ) (rmsNorm ε (skiplessHidden κ ε w h ℓ.castSucc)) := by
  simp [skiplessHidden]

/-! ### Good weights -/

section Good

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **The layer `s` in front of the network `G`:** the first hidden state goes through RMSNorm and
`s`, and the output of `s` is the first hidden state of `G`. -/
noncomputable def prepend (s : LayerSpec T d) (ε : ℝ) (G : Q × Matrix T d ℝ → Matrix T dOut ℝ)
    (z : (s.Wt × Q) × Matrix T d ℝ) : Matrix T dOut ℝ :=
  G (z.1.2, s.out z.1.1 (rmsNorm ε z.2))

/-- **The changes of basis of the first hidden state that the weights of `G` can undo,** to first
order: the pairs `(Z, η)` of a matrix `Z` and a direction `η` of the weights such that `G` does not
move when the weights move along `η` and the hidden state `h` along `h Z`, for every `h`. -/
noncomputable def flatAfter (G : Q × Matrix T d ℝ → Matrix T dOut ℝ) (p : Q) :
    Submodule ℝ (Matrix d d ℝ × Q) where
  carrier := {z | ∀ h : Matrix T d ℝ, fderiv ℝ G (p, h) (z.2, h * z.1) = 0}
  zero_mem' h := by
    show fderiv ℝ G (p, h) (0, h * 0) = 0
    rw [Matrix.mul_zero]
    exact map_zero _
  add_mem' := by
    intro z z' h1 h2 h
    have e : ((z + z').2, h * (z + z').1)
        = ((z.2, h * z.1) + (z'.2, h * z'.1) : Q × Matrix T d ℝ) :=
      Prod.ext rfl (Matrix.mul_add _ _ _)
    rw [e, map_add, h1 h, h2 h, add_zero]
  smul_mem' := by
    intro c z h1 h
    have e : ((c • z).2, h * (c • z).1) = (c • (z.2, h * z.1) : Q × Matrix T d ℝ) :=
      Prod.ext rfl (Matrix.mul_smul _ _ _)
    rw [e, map_smul, h1 h, smul_zero]

/-- **Good weights** `p` of the network `G` after a hidden state, with the number `r`: at some
hidden state `h` the derivative of `G(p, ·)` is one-to-one, and `flatAfter G p` has dimension at
most `r`.
-/
structure Good (G : Q × Matrix T d ℝ → Matrix T dOut ℝ) (p : Q) (r : ℕ) : Prop where
  exists_injective : ∃ h : Matrix T d ℝ, ∀ u : Matrix T d ℝ, fderiv ℝ G (p, h) (0, u) = 0 → u = 0
  finrank_le : Module.finrank ℝ (flatAfter G p) ≤ r

end Good

/-! ### What the step uses of a layer -/

/-- **The count of a layer, without the network after it.** Let `p = (Z, η)` be a matrix `Z` and a
direction `η` of the weights of the layer. If the derivative of its output along `p` is a function
`F` of the output alone, where the output lies in an open and dense set `U`, then it is `out Z'`
everywhere, with a matrix `Z' = Zp p` that is linear in `p`, and the `p` with `Zp p = 0` lie in a
space `K` of dimension at most `N`. Here `out (n, y)` is the output at the input `n` and the free
numbers `y`, and `dotl (n, y)` its derivative in the input and in the weights; the input moves along
the derivative of RMSNorm at `h` along `h Z`, which is `tangentRMS Z n` for `n = N(h)`. -/
def FreeCount (s : LayerSpec T d) (ε : ℝ) {Y : Type} (B : Set (Matrix T d ℝ)) (W : Set Y)
    (out : Matrix T d ℝ × Y → Matrix T d ℝ)
    (dotl : Matrix T d ℝ × Y → Matrix T d ℝ × s.Wt → Matrix T d ℝ) (N : ℕ) : Prop :=
  ∃ (Zp : (Matrix d d ℝ × s.Wt) →ₗ[ℝ] Matrix d d ℝ) (K : Submodule ℝ (Matrix d d ℝ × s.Wt)),
    Module.finrank ℝ K ≤ N ∧
    ∀ (p : Matrix d d ℝ × s.Wt) (U : Set (Matrix T d ℝ)) (F : Matrix T d ℝ → Matrix T d ℝ),
      IsOpen U → Dense U →
      (∀ h ∈ B, ∀ y ∈ W, out (rmsNorm ε h, y) ∈ U →
        dotl (rmsNorm ε h, y) (tangentRMS p.1 (rmsNorm ε h), p.2) = F (out (rmsNorm ε h, y))) →
      (∀ h ∈ B, ∀ y ∈ W,
        dotl (rmsNorm ε h, y) (tangentRMS p.1 (rmsNorm ε h), p.2) = out (rmsNorm ε h, y) * Zp p) ∧
      (Zp p = 0 → p ∈ K)

/-- **What the step uses of the layer `s`,** for the constant `ε` of the RMSNorm before it and with
the number `N` of dimensions (`Skips.BlockDataRMS` for a block with a read and a write).

The weights `q λ` depend on a scale `λ`. On a set `B` of hidden states the output and its derivative
are Laurent polynomials in `λ` whose coefficients are analytic in the input and in the numbers
`y = w_λ(h)`, such as the attention weights; and these numbers are free on `B × W`
(`Skips.FreeFamily`), so an identity that holds for all hidden states and large `λ` holds with
independent numbers in their place. The directions of the weights are written `scale λ η`. -/
structure LayerData (s : LayerSpec T d) (ε : ℝ) (N : ℕ) where
  /-- the space of the free numbers -/
  Y : Type
  [normedY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [finiteY : FiniteDimensional ℝ Y]
  B : Set (Matrix T d ℝ)
  isOpen_B : IsOpen B
  isPreconnected_B : IsPreconnected B
  W : Set Y
  isOpen_W : IsOpen W
  isPreconnected_W : IsPreconnected W
  /-- the weights at the scale `λ` -/
  q : ℝ → s.Wt
  /-- the directions of the weights at the scale `λ` -/
  scale : ℝ → s.Wt →ₗ[ℝ] s.Wt
  scale_injective : ∀ lam, 0 < lam → Function.Injective (scale lam)
  /-- the free numbers as functions of the hidden state -/
  wf : ℝ → Matrix T d ℝ → Y
  isFree : FreeFamily B W wf
  /-- the output, written with the free numbers -/
  out : Matrix T d ℝ × Y → Matrix T d ℝ
  analytic_out : AnalyticOnNhd ℝ out Set.univ
  /-- the powers of `λ` in the derivative of the output -/
  S : Finset ℤ
  /-- the coefficients of the derivative of the output, written with the free numbers -/
  dot : ℤ → Matrix T d ℝ × Y → (Matrix T d ℝ × s.Wt) →L[ℝ] Matrix T d ℝ
  analytic_dot : ∀ a ∈ S, ∀ u, AnalyticOnNhd ℝ (fun p => dot a p u) Set.univ
  out_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B, s.out (q lam) (rmsNorm ε h) = out (rmsNorm ε h, wf lam h)
  dot_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B, ∀ (u : Matrix T d ℝ) (η : s.Wt),
    fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (rmsNorm ε h, q lam) (u, scale lam η)
      = (∑ a ∈ S, lam ^ a • dot a (rmsNorm ε h, wf lam h)) (u, η)
  out_open : (interior {h' : Matrix T d ℝ | ∃ h ∈ B, ∃ y ∈ W, h' = out (rmsNorm ε h, y)}).Nonempty
  injective : ∃ lam : ℝ, 0 < lam ∧ ∃ h ∈ B, ∃ y ∈ W, ∀ u : Matrix T d ℝ,
    (∑ a ∈ S, lam ^ a • dot a (rmsNorm ε h, y)) (fderiv ℝ (rmsNorm ε) h u, 0) = 0 → u = 0
  count : ∃ lam : ℝ, 0 < lam ∧
    FreeCount s ε B W out (fun p u => (∑ a ∈ S, lam ^ a • dot a p) u) N

attribute [instance] LayerData.normedY LayerData.spaceY LayerData.finiteY

end Diffusion
