import HyperLatent.General.Generic
import SkipsLean.Imports

/-!
# Layers

Paper, Section 2: "A layer of a transformer, an attention layer or an MLP layer, reads a matrix `v`
with one row for every token through a matrix `W_read`, applies a nonlinear map `f`, and writes
through a matrix `W_write`: it is the map `𝓛(v) = f(v W_read) W_write`." A layer of latent attention
has more matrices inside. So a layer is given here by a map `f` of its *inner weights* `R`, a point
of a finite-dimensional space, and of its input `v`, and by a write `W`: `𝓛(v) = f(R, v) W`
(`LayerSpec`, `LayerSpec.out`). For the layers of Section 2, `R` is the read and `f(R, v) = f(v R)`.

`LayerSpec.HasSymmetries sym` collects what the upper bounds on the functional dimension use of a
layer. Paper, Appendix B.3 ("Upper bound"): "The change of basis (2), the maps of Proposition 1 and
the symmetries inside the other layers preserve the function, so their directions are flat. For
almost all weights they are independent."
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

/-- **A layer** on `T` tokens with hidden states of width `d`: the space `In` of its inner weights,
the rows `w` of its write, and the map `f` from the inner weights and the input to the numbers that
it writes. -/
structure LayerSpec (T d : Type) where
  In : Type
  w : Type
  [normedIn : NormedAddCommGroup In]
  [spaceIn : NormedSpace ℝ In]
  [finiteIn : FiniteDimensional ℝ In]
  [fintypeW : Fintype w]
  f : In → Matrix T d ℝ → Matrix T w ℝ

attribute [instance] LayerSpec.normedIn LayerSpec.spaceIn LayerSpec.finiteIn LayerSpec.fintypeW

namespace LayerSpec

variable {T d : Type}

/-- **The weights of a layer:** its inner weights and its write. -/
abbrev Wt (s : LayerSpec T d) : Type := s.In × Matrix s.w d ℝ

/-- **The map of a layer:** `𝓛(v) = f(R, v) W`. -/
def out (s : LayerSpec T d) (q : s.Wt) (v : Matrix T d ℝ) : Matrix T d ℝ := s.f q.1 v * q.2

/-- **The symmetries of a layer,** as the upper bounds use them: the layer is analytic in its
weights and its input together; at generic weights its map does not move, to first order, along the
directions of a space of dimension at least `sym` (the symmetries inside the layer); and a change of
basis `Y` of the hidden states can be undone by the weights, `D_q 𝓛(v)[ρ Y] + D𝓛(v)[v Y] = 𝓛(v) Y`
for all inputs `v`, with a direction `ρ Y` of the weights that is linear in `Y`: the reads move
along `-Y W_read` and the write along `W_write Y`, equation (2) to first order. -/
structure HasSymmetries [Fintype T] [Fintype d] (s : LayerSpec T d) (sym : ℕ) : Prop where
  analytic : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ
  generic_flat : Generically fun q : s.Wt => ∃ V : Submodule ℝ s.Wt, sym ≤ Module.finrank ℝ V
    ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => s.out q' v) q η = 0
  changeOfBasis : ∀ q : s.Wt, ∃ ρ : Matrix d d ℝ →ₗ[ℝ] s.Wt,
    ∀ (Y : Matrix d d ℝ) (v : Matrix T d ℝ),
    fderiv ℝ (fun q' => s.out q' v) q (ρ Y) + fderiv ℝ (s.out q) v (v * Y) = s.out q v * Y

end LayerSpec

end HyperLatent
