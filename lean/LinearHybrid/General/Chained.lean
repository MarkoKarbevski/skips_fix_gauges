import LinearHybrid.General.Isolated

/-!
# Layers in a network without skips

Paper, Appendix B.6, proof of Theorem 4: "We follow the induction […] from the last hidden state to
the first. Let `𝓑_k(h)` be the output of the network when its hidden state `h_k` is set to `h`. Let
`𝓕_k` be the space of the pairs of a `d × d` matrix `Z` and a direction `η` of the weights after
`h_k` with

  `D𝓑_k(h)[h Z] + 𝓑̇_k(h) = 0`   for all `h`,   (13)

where `𝓑̇_k(h)` is the motion of `𝓑_k(h)` along `η` at fixed `h`. The weights after `h_k` are *good
at `k`* if (G1) the derivative `D𝓑_k(h)` is injective for almost all `h`; (G2) `dim 𝓕_k ≤ (L - k +
1) dim 𝔤` plus the layer symmetries of the layers after `h_k`."

* `Rest T d`: the part of a network after a hidden state, `𝓑_k` with its motion.
* `Rest.Regular`: (G1). As `𝓑_k` is analytic, it is enough that the derivative is injective
  somewhere.
* `Rest.pairs`: the space `𝓕_k` of equation (13).
* `Rest.before`: the part of the network that starts one layer earlier.
* `Chained s sym`: what the step of the induction needs of the layer `s`, for any later part of the
  network.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **The part of a network after a hidden state** (see the header): its output `B h`, a point of
`Y`, for the hidden state `h`, and the motion `R h u` of the output along a direction `u : U` of the
later weights, at fixed `h`. -/
structure Rest (T d : Type) where
  Y : Type
  U : Type
  [normedY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [finiteY : FiniteDimensional ℝ Y]
  [normedU : NormedAddCommGroup U]
  [spaceU : NormedSpace ℝ U]
  [finiteU : FiniteDimensional ℝ U]
  B : Matrix T d ℝ → Y
  R : Matrix T d ℝ → U →ₗ[ℝ] Y

attribute [instance] Rest.normedY Rest.spaceY Rest.finiteY Rest.normedU Rest.spaceU Rest.finiteU

namespace Rest

variable {T d : Type} [Fintype T] [Fintype d] (r : Rest T d)

/-- The output and its motions are analytic in the hidden state. -/
structure Analytic : Prop where
  output : AnalyticOnNhd ℝ r.B Set.univ
  motion : ∀ u, AnalyticOnNhd ℝ (fun h => r.R h u) Set.univ

/-- **(G1):** the derivative of the output in the hidden state is injective somewhere. -/
def Regular : Prop := ∃ h, Function.Injective (fderiv ℝ r.B h)

/-- **The pairs `(Z, u)` of equation (13):** a motion `h Z` of the hidden state and a direction `u`
of the later weights that together do not move the output, for any hidden state `h`. -/
noncomputable def pairs : Submodule ℝ (Matrix d d ℝ × r.U) where
  carrier := {p | ∀ h, fderiv ℝ r.B h (h * p.1) + r.R h p.2 = 0}
  zero_mem' := fun h => by
    show fderiv ℝ r.B h (h * 0) + r.R h 0 = 0
    rw [Matrix.mul_zero, map_zero, map_zero, add_zero]
  add_mem' := fun {p q} hp hq h => by
    show fderiv ℝ r.B h (h * (p.1 + q.1)) + r.R h (p.2 + q.2) = 0
    rw [Matrix.mul_add, map_add, map_add, add_add_add_comm, hp h, hq h, add_zero]
  smul_mem' := fun c p hp h => by
    show fderiv ℝ r.B h (h * (c • p.1)) + r.R h (c • p.2) = 0
    rw [Matrix.mul_smul, map_smul, map_smul, ← smul_add, hp h, smul_zero]

/-- **The part of the network that starts one layer earlier,** before a layer `s` with the weights
`q` that reads the hidden state through `χ`. The later weights are now those of the layer and those
after it. -/
noncomputable def before (s : LayerSpec T d) (χ : Normalization) (q : s.Wt) : Rest T d where
  Y := r.Y
  U := s.Wt × r.U
  B h := r.B (s.out q (χ.map h))
  R h := ((fderiv ℝ r.B (s.out q (χ.map h))).toLinearMap.comp (motion s χ q h)).coprod
    (r.R (s.out q (χ.map h)))

/-- **The end of the network,** `h ↦ χ(h) D`, with the readout `D` as its only weights. -/
noncomputable def readout {dOut : Type} [Fintype dOut] (χ : Normalization) (D : Matrix d dOut ℝ) :
    Rest T d where
  Y := Matrix T dOut ℝ
  U := Matrix d dOut ℝ
  B h := χ.map h * D
  R h := { toFun := fun D' => χ.map h * D'
           map_add' := fun _ _ => Matrix.mul_add _ _ _
           map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }

end Rest

variable {T d : Type} [Fintype T] [Fintype d]

/-- **What the step of the induction needs of a layer.** Whatever comes after the layer, there are
weights of the layer with which (G1) passes to the hidden state before it, and with which the space
of equation (13) grows by at most `dim 𝔤` and the symmetries `sym` of the layer, (G2). -/
def Chained (s : LayerSpec T d) (sym : ℕ) : Prop :=
  ∀ χ : Normalization, χ.Pos → ∀ r : Rest T d, r.Analytic → r.Regular → ∃ q : s.Wt,
    (r.before s χ q).Regular ∧ Module.finrank ℝ (r.before s χ q).pairs
      ≤ χ.dim (Fintype.card d) + sym + Module.finrank ℝ r.pairs

end LinearHybrid
