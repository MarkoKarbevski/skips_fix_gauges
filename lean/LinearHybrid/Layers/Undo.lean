import LinearHybrid.General.Tangent
import LinearHybrid.Layers.OutputGates

/-!
# The directions that undo a change of basis, inside a layer

Paper, proof of Lemma 7: "Subtract the direction with the same `Z` along which every matrix and
column `W` that acts on `v` moves by `-Z W`. It moves no product `v W`."

* `Gate.dotCol_mul`: the columns of the gates move by `Y c` when the matrix that acts on `v` moves
  by `Y W`.
* `Core.Analytic.fderiv_val_mul`: the numbers of a core move in the same way when `v` moves by `v Y`
  and when the matrix that acts on `v` moves by `Y W`.
* `Gate.mem_still_add`, `Core.mem_pairs_add`: what is left of a direction after the subtraction.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-- The columns of the gates move by `Y c` when the matrix that acts on `v` moves by `Y W`. -/
theorem Gate.dotCol_mul {G : Gate J} (hG : AnalyticOnNhd ℝ G.up Set.univ) (φ : G.Wt d)
    (Y : Matrix d d ℝ) : G.dotCol φ ((Y * φ.1, 0) : G.Wt d) = Y * G.col φ := by
  refine Matrix.ext fun i j => ?_
  have h1 := Gate.hasDerivAt_col hG φ ((Y * φ.1, 0) : G.Wt d) i j
  have h2 : ∀ r : ℝ, G.col (φ + r • ((Y * φ.1, 0) : G.Wt d)) i j
      = G.col φ i j + r * (Y * G.col φ) i j := by
    intro r
    have h3 : G.col (φ + r • ((Y * φ.1, 0) : G.Wt d)) = G.col φ + r • (Y * G.col φ) := by
      show (φ.1 + r • (Y * φ.1)) * G.up (φ.2 + r • 0) = φ.1 * G.up φ.2 + r • (Y * (φ.1 * G.up φ.2))
      rw [smul_zero, add_zero, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [h3]
    rfl
  have h4 : HasDerivAt (fun r : ℝ => G.col φ i j + r * (Y * G.col φ) i j)
      ((Y * G.col φ) i j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((Y * G.col φ) i j)).const_add (G.col φ i j)
  exact h1.unique (h4.congr_of_eventuallyEq (Eventually.of_forall h2))

/-- **What is left of a direction of the gates** whose columns move by `-Z c`: a direction along
which they do not move. -/
theorem Gate.mem_still_add {G : Gate J} (hG : AnalyticOnNhd ℝ G.up Set.univ) {φ φ' : G.Wt d}
    {Z : Matrix d d ℝ} (h : G.dotCol φ φ' = -(Z * G.col φ)) :
    φ' + ((Z * φ.1, 0) : G.Wt d) ∈ G.still φ := by
  rw [G.mem_still, map_add, h, Gate.dotCol_mul hG, neg_add_cancel]

/-- The numbers of a core move in the same way when `v` moves by `v Y` and when the matrix that acts
on `v` moves by `Y W`. -/
theorem Core.Analytic.fderiv_val_mul {K : Core T J} (hK : K.Analytic) (θ : K.Wt d)
    (v : Matrix T d ℝ) (Y : Matrix d d ℝ) :
    fderiv ℝ (K.val θ) v (v * Y) = K.dot θ v ((Y * θ.1, 0) : K.Wt d) := by
  -- the derivative in both variables, along a change of basis that is undone
  have h0 := (hK.val (θ, v) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h1 : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (x y : P),
      HasDerivAt (fun r : ℝ => x + r • y) y 0 := by
    intro P _ _ x y
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    rwa [one_smul] at h2
  have h2 := h0.comp_hasDerivAt_of_eq (0 : ℝ)
    ((h1 θ ((-(Y * θ.1), 0) : K.Wt d)).prodMk (h1 v (v * Y)))
      (by rw [zero_smul, add_zero, zero_smul, add_zero])
  have h3 : fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (θ, v)
      (((-(Y * θ.1), 0) : K.Wt d), v * Y) = 0 := funext fun t => funext fun j =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) j).unique (hK.hasDerivAt_moved θ v Y t j)
  have e1 : K.dot θ v ((-(Y * θ.1), 0) : K.Wt d)
      = fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (θ, v)
        (((-(Y * θ.1), 0) : K.Wt d), 0) :=
    DFunLike.congr_fun (h0.comp (f := fun θ' : K.Wt d => (θ', v)) θ
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ v)).fderiv _
  have e2 : fderiv ℝ (K.val θ) v (v * Y)
      = fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (θ, v) (0, v * Y) :=
    DFunLike.congr_fun (h0.comp (f := fun v' : Matrix T d ℝ => (θ, v')) v
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ v)).fderiv _
  have h4 : K.dot θ v ((-(Y * θ.1), 0) : K.Wt d) + fderiv ℝ (K.val θ) v (v * Y) = 0 := by
    rw [e1, e2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact h3
  have h5 : ((-(Y * θ.1), 0) : K.Wt d) = -((Y * θ.1, 0) : K.Wt d) := Prod.ext rfl neg_zero.symm
  rw [h5, map_neg, neg_add_eq_zero] at h4
  exact h4.symm

/-- **What is left of a direction of a core** for which the numbers move by `ξ p` when `v` moves by
`v Z` as well: a pair of equation (8). -/
theorem Core.mem_pairs_add {K : Core T J} (hK : K.Analytic) {θ θ' : K.Wt d} {Z : Matrix d d ℝ}
    {ξ : T → J → ℝ}
    (h : ∀ v t j, (fderiv ℝ (K.val θ) v (v * Z) + K.dot θ v θ') t j = ξ t j * K.val θ v t j) :
    ((θ' + ((Z * θ.1, 0) : K.Wt d), ξ) : K.Wt d × (T → J → ℝ)) ∈ K.pairs θ := by
  intro v t j
  rw [← h v t j, hK.fderiv_val_mul, map_add, add_comm]

end LinearHybrid
