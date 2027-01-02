import MoE.Gating
import HyperLatent.Layers.Kinds

/-!
# Mixture-of-experts layers

The experts are MLPs, and their hidden units `j ∈ J` are numbered together: the unit `j` belongs to
the expert `ex j`. The layer adds, at the token `t` with the input row `v_t`,

  `𝓛(v)_t = ∑_x p_x(v_t) E_x(v_t)`,   `p(v_t) = p_{σ t}(v_t R)`,

with the router `R ∈ ℝ^{d × X}`, the selected experts `σ t`, and the experts
`E_x(v_t) = ∑_{j : ex j = x} u_j(v_t) ω_j`. So it is the MLP layer with all hidden units, where the
unit `j` is multiplied by the gate of its expert, `∑_j p_{ex j}(v_t) u_j(v_t) ω_j`.

* `mixture s g σ ex`: the mixture-of-experts layer with the hidden units of the layer `s`, such as
  `gatedLayer T d SiLU J` (SwiGLU experts) or `mlpLayer T d GELU J`.
* `mixture_out`: it is the sum over the experts.

Here the selection `σ` is fixed. It may depend on the token. For a layer that uses all experts it is
`σ t = X`. The top-`k` selection of the router is treated in `MoE/TopK.lean`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {T d X : Type} [Fintype X]

/-- **A mixture-of-experts layer with a fixed selection** (see the header). The weights are the
router `R`, the inner weights of the experts, and their writes. -/
noncomputable def mixture [Fintype d] (s : LayerSpec T d) (g : Gating X) (σ : T → Finset X)
    (ex : s.w → X) : LayerSpec T d where
  In := Matrix d X ℝ × s.In
  w := s.w
  f R v := Matrix.of fun t j => g.p (σ t) ((v * R.1) t) (ex j) * s.f R.2 v t j

/-- **The expert `x`:** the layer `s` with the hidden units of `x` only. -/
noncomputable def expert [Fintype d] [DecidableEq X] (s : LayerSpec T d) (ex : s.w → X) (x : X)
    (q : s.Wt) (v : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t i => ∑ j with ex j = x, s.f q.1 v t j * q.2 j i

/-- **The layer is the sum of its experts, weighted by the gates.** -/
theorem mixture_out [Fintype d] [DecidableEq X] (s : LayerSpec T d) (g : Gating X)
    (σ : T → Finset X) (ex : s.w → X) (q : (mixture s g σ ex).Wt) (v : Matrix T d ℝ) (t : T)
    (i : d) : (mixture s g σ ex).out q v t i
      = ∑ x, g.p (σ t) ((v * q.1.1) t) x * expert s ex x (q.1.2, q.2) v t i := by
  show ∑ j : s.w, g.p (σ t) ((v * q.1.1) t) (ex j) * s.f q.1.2 v t j * q.2 j i = _
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := ex)
    fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [expert, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2, mul_assoc]

end MoE
