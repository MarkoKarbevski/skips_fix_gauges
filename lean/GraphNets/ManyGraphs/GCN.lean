import GraphNets.General.Graphs
import GraphNets.OneGraph.Definitions
import GraphNets.General.Moves
import GraphNets.General.Volume

/-!
# Theorem 1 for GCN

Paper, Appendix A: "This is (1). *Softmax* on `W₁` gives `h` zeros, and there are `h` *units*."

* `GcnInput`: a graph as the matrix `S` of its weights, with its features and one of its nodes.
* `gcnNode`: the class probabilities of this node.
* `ae_funDim_gcnNode`: for almost all weights at least `2 h` parameters are redundant, on any
  graphs.
* `gcn_cora`: the numbers for Cora, `32` of `23,040`.
-/

namespace GraphNets

open Matrix MeasureTheory

variable {φ η κ : Type} [Fintype φ] [Fintype η] [Fintype κ]

/-- **An input of a GCN:** the matrix `S` that takes weighted sums over the neighbors of every node,
the features of all nodes, and the node whose class is asked for. The theorem holds for every `S`.
-/
structure GcnInput (φ : Type) where
  n : ℕ
  S : Matrix (Fin n) (Fin n) ℝ
  x : Matrix (Fin n) φ ℝ
  node : Fin n

/-- **The graph convolutional network on many graphs.** -/
noncomputable def gcnNode (θ : (φ → η → ℝ) × (η → κ → ℝ)) (G : GcnInput φ) : κ → ℝ :=
  gcn G.S G.x θ G.node

/-- A curve of weights. It multiplies what the units `u` read by `exp (t a_u)` and what they write
by `exp (-t a_u)`, and it adds `t b_u` to row `u` of `W₁`, the same number for all classes. -/
private noncomputable def gcnCurve (θ : (φ → η → ℝ) × (η → κ → ℝ)) (a b : η → ℝ) (t : ℝ) :
    (φ → η → ℝ) × (η → κ → ℝ) :=
  (fun i u => Real.exp (t * a u) * θ.1 i u, fun u k => Real.exp (-(t * a u)) * θ.2 u k + t * b u)

/-- The curve keeps the outputs: the scores of a node change by the same number for all classes. -/
private theorem gcnNode_gcnCurve (θ : (φ → η → ℝ) × (η → κ → ℝ)) (a b : η → ℝ) (t : ℝ)
    (G : GcnInput φ) : gcnNode (gcnCurve θ a b t) G = gcnNode θ G := by
  have h1 : ∀ w u, relu (G.S * G.x * of (gcnCurve θ a b t).1) w u
      = Real.exp (t * a u) * relu (G.S * G.x * of θ.1) w u := fun w u => by
    rw [relu, relu, mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
    congr 1
    simp only [Matrix.mul_apply, of_apply, gcnCurve, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ w u, (G.S * relu (G.S * G.x * of (gcnCurve θ a b t).1)) w u
      = Real.exp (t * a u) * (G.S * relu (G.S * G.x * of θ.1)) w u := fun w u => by
    simp only [Matrix.mul_apply (M := G.S), h1, Finset.mul_sum, mul_left_comm]
  have h3 : gcnScores G.S G.x (of (gcnCurve θ a b t).1) (of (gcnCurve θ a b t).2)
      = fun w k => gcnScores G.S G.x (of θ.1) (of θ.2) w k
        + ∑ u, Real.exp (t * a u) * (G.S * relu (G.S * G.x * of θ.1)) w u * (t * b u) := by
    funext w k
    rw [gcnScores, gcnScores, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h4 : Real.exp (t * a u) * Real.exp (-(t * a u)) = 1 := by rw [← Real.exp_add]; simp
    rw [h2]
    simp only [of_apply, gcnCurve]
    linear_combination (G.S * relu (G.S * G.x * of θ.1)) w u * θ.2 u k * h4
  rw [gcnNode, gcnNode, gcn, gcn, h3]
  exact congrFun (softmax_add_const _ _) G.node

/-- The velocity of this curve, as a linear map of `(a, b)`. -/
private def gcnVelocity (θ : (φ → η → ℝ) × (η → κ → ℝ)) :
    (η → ℝ) × (η → ℝ) →ₗ[ℝ] (φ → η → ℝ) × (η → κ → ℝ) where
  toFun v := (fun i u => v.1 u * θ.1 i u, fun u k => -v.1 u * θ.2 u k + v.2 u)
  map_add' v w := by
    ext <;> simp <;> ring
  map_smul' c v := by
    ext <;> simp <;> ring

/-- The velocities are invisible. -/
private theorem gcnVelocity_mem (θ : (φ → η → ℝ) × (η → κ → ℝ)) (v : (η → ℝ) × (η → ℝ)) :
    gcnVelocity θ v ∈ invisible (gcnNode (φ := φ)) θ := by
  refine mem_invisible_of_curve (gcnCurve θ v.1 v.2) (by simp [gcnCurve]) ?_
    (.of_forall fun t G => gcnNode_gcnCurve θ v.1 v.2 t G)
  refine .prodMk
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun u => (hasDerivAt_exp_mul _).mul_const _)
    (hasDerivAt_pi.2 fun u => hasDerivAt_pi.2 fun k => ?_)
  simpa [← mul_neg] using ((hasDerivAt_exp_mul (-v.1 u)).mul_const (θ.2 u k)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 u))

/-- **Theorem 1 for GCN:** for almost all weights at least `2 h` parameters are redundant. -/
theorem ae_funDim_gcnNode [Nonempty φ] [Nonempty κ] :
    ∀ᵐ θ : (φ → η → ℝ) × (η → κ → ℝ), funDim (gcnNode (φ := φ)) θ + 2 * Fintype.card η
      ≤ Module.finrank ℝ ((φ → η → ℝ) × (η → κ → ℝ)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty φ›
  obtain ⟨k⟩ := ‹Nonempty κ›
  -- at almost all weights no unit has the weight zero for the feature `i`
  have h : ∀ᵐ θ : (φ → η → ℝ) × (η → κ → ℝ), ∀ u, θ.1 i u ≠ 0 := ae_all_iff.2 fun u =>
    ae_volume_apply_ne_zero (p₀ := (fun _ _ => 1, 0))
      (LinearMap.proj u ∘ₗ LinearMap.proj i ∘ₗ LinearMap.fst ℝ (φ → η → ℝ) (η → κ → ℝ))
      one_ne_zero
  filter_upwards [h] with θ hθ
  have h1 := funDim_add_le_of_injective (F := gcnNode (φ := φ)) (gcnVelocity θ) ?_
    (gcnVelocity_mem θ)
  · rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← two_mul] at h1
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 : ∀ u, v.1 u = 0 := fun u =>
    (mul_eq_zero.1 (congrFun (congrFun (congrArg Prod.fst hv) i) u)).resolve_right (hθ u)
  have h3 : ∀ u, v.2 u = 0 := fun u => by
    simpa [gcnVelocity, h2 u] using congrFun (congrFun (congrArg Prod.snd hv) u) k
  exact Prod.ext (funext h2) (funext h3)

/-- The GCN for Cora has `23,040` parameters, and at least `32` of them are redundant. -/
theorem gcn_cora : Module.finrank ℝ ((Fin 1433 → Fin 16 → ℝ) × (Fin 16 → Fin 7 → ℝ)) = 23040 ∧
    ∀ᵐ θ : (Fin 1433 → Fin 16 → ℝ) × (Fin 16 → Fin 7 → ℝ), 32 ≤ redundant gcnNode θ := by
  have h : Module.finrank ℝ ((Fin 1433 → Fin 16 → ℝ) × (Fin 16 → Fin 7 → ℝ)) = 23040 := by
    simp [Module.finrank_pi_fintype]
  refine ⟨h, ae_funDim_gcnNode.mono fun θ hθ => ?_⟩
  rw [h, Fintype.card_fin] at hθ
  rw [redundant, h]
  omega

/-- The GCN for Bitcoin of Theorem 2 has `16,800` parameters, and at least `200` of them are
redundant. -/
theorem gcn_bitcoin : Module.finrank ℝ ((Fin 166 → Fin 100 → ℝ) × (Fin 100 → Fin 2 → ℝ)) = 16800 ∧
    ∀ᵐ θ : (Fin 166 → Fin 100 → ℝ) × (Fin 100 → Fin 2 → ℝ), 200 ≤ redundant gcnNode θ := by
  have h : Module.finrank ℝ ((Fin 166 → Fin 100 → ℝ) × (Fin 100 → Fin 2 → ℝ)) = 16800 := by
    simp [Module.finrank_pi_fintype]
  refine ⟨h, ae_funDim_gcnNode.mono fun θ hθ => ?_⟩
  rw [h, Fintype.card_fin] at hθ
  rw [redundant, h]
  omega

end GraphNets
