import SkipsLean.Dimension.ExpOrbit

/-!
# Curves of changes of basis

A move of the paper: "If only matrices write and read a state, multiply those that write it by an
invertible matrix `G` from the right, and those that read it by `G⁻¹` from the left."

* `exists_basis_curve`: for every matrix `K` there is a curve `G` of invertible matrices through `1`
  with the velocity `K`, and the velocity of its inverses is `-K`.
* `hasDerivAt_mul_left`, `hasDerivAt_mul_right`, `hasDerivAt_vecMul`: the velocities of `A G` and
  `G A` for a matrix `A`, and of `v G` for a row `v`.
* `foldl_hom`: if every layer of a network carries a map `S` of the states along, the whole network
  does.

All derivatives are derivatives of entries, so they do not depend on a norm for matrices.
-/

namespace GraphNets

open Matrix

/-- **Curves of changes of basis:** `G t = exp (t K)` and its inverse `G' t = exp (-t K)`. -/
theorem exists_basis_curve {d : Type*} [Fintype d] [DecidableEq d] (K : Matrix d d ℝ) :
    ∃ G G' : ℝ → Matrix d d ℝ, G 0 = 1 ∧ G' 0 = 1 ∧ (∀ t, G t * G' t = 1) ∧
      (∀ i j, HasDerivAt (fun t => G t i j) (K i j) 0) ∧
        ∀ i j, HasDerivAt (fun t => G' t i j) ((-K) i j) 0 := by
  open scoped Matrix.Norms.Elementwise in
  have h : ∀ K : Matrix d d ℝ, ∀ i j,
      HasDerivAt (fun t : ℝ => NormedSpace.exp (t • K) i j) (K i j) 0 := fun K i j => by
    have h1 : HasDerivAt (fun t : ℝ => t • K) K 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const K).congr_deriv (one_smul ℝ K)
    have h2 := Skips.hasStrictFDerivAt_matrix_exp_zero (d := d).hasFDerivAt
    rw [← zero_smul ℝ K] at h2
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (h2.comp_hasDerivAt (0 : ℝ) h1) i) j
  refine ⟨fun t => NormedSpace.exp (t • K), fun t => NormedSpace.exp (t • -K), by simp, by simp,
    fun t => ?_, h K, h (-K)⟩
  change NormedSpace.exp (t • K) * NormedSpace.exp (t • -K) = 1
  rw [smul_neg]
  exact (Skips.expGL (t • K)).val_inv

/-- **Layer by layer:** if `S` carries the states of one network to those of another network, in
every layer, it does for the whole network. -/
theorem foldl_hom {α β : Type*} {n : ℕ} {f : α → Fin n → α} {g : β → Fin n → β} (S : α → β)
    (h : ∀ x s, g (S x) s = S (f x s)) (x : α) : Fin.foldl n g (S x) = S (Fin.foldl n f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, h]
    exact ih (fun x s => h x s.succ) _

section

variable {ι κ μ : Type*} [Fintype κ] {G : ℝ → Matrix κ μ ℝ} {K : Matrix κ μ ℝ} {t₀ : ℝ}

/-- The velocity of `v G` is `v K`. -/
theorem hasDerivAt_vecMul (h : ∀ i j, HasDerivAt (fun t => G t i j) (K i j) t₀) (v : κ → ℝ)
    (j : μ) : HasDerivAt (fun t => (v ᵥ* G t) j) ((v ᵥ* K) j) t₀ := by
  simp only [Matrix.vecMul, dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (h i j).const_mul (v i)

/-- The velocity of `A G` is `A K`. -/
theorem hasDerivAt_mul_right (h : ∀ i j, HasDerivAt (fun t => G t i j) (K i j) t₀)
    (A : Matrix ι κ ℝ) (i : ι) (j : μ) :
    HasDerivAt (fun t => (A * G t) i j) ((A * K) i j) t₀ := hasDerivAt_vecMul h (A i) j

/-- The velocity of `G A` is `K A`. -/
theorem hasDerivAt_mul_left {G : ℝ → Matrix ι κ ℝ} {K : Matrix ι κ ℝ}
    (h : ∀ i j, HasDerivAt (fun t => G t i j) (K i j) t₀) (A : Matrix κ μ ℝ) (i : ι) (j : μ) :
    HasDerivAt (fun t => (G t * A) i j) ((K * A) i j) t₀ := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (h i l).mul_const (A l j)

end

end GraphNets
