import GraphNets.General.Blocks
import GraphNets.General.LayerNorm
import GraphNets.General.Skew

/-!
# Rotations that pass through a layer normalization

Paper, Appendix B: "Let `G` be an orthogonal matrix that keeps the row of ones. Then
`LN(y G) = LN(y) G`. […] These matrices `G` have `(d - 1) (d - 2) / 2` degrees of freedom."

* `sum_layerNorm`: the entries of `LN(y)` add up to `0`.
* `centeredSkew d`: the skew matrices whose rows add up to `0`. They are the velocities of these
  rotations.
* `le_finrank_centeredSkew`: the dimension of this space is at least `(d - 1) (d - 2) / 2`.
* `rot K t`: the rotation `exp (t K)`, with `basisCurve_rot` and `layerNorm_vecMul_rot`.
-/

namespace GraphNets

open Matrix

/-- The entries of a normalized row add up to `0`. -/
theorem sum_layerNorm {b : Type} [Fintype b] (δ : ℝ) (y : b → ℝ) : ∑ i, layerNorm δ y i = 0 := by
  rcases isEmpty_or_nonempty b with h | h
  · simp
  have hb : (Fintype.card b : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [layerNorm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel_left₀ hb, sub_self, zero_div]

variable {d : Type} [Fintype d]

/-- A matrix `G` that keeps the length of every row, and the row and the column of ones, passes
through the layer normalization. -/
theorem layerNorm_vecMul (δ : ℝ) {G : Matrix d d ℝ} (h1 : G *ᵥ 1 = 1) (h2 : 1 ᵥ* G = 1)
    (h3 : ∀ s : d → ℝ, ∑ i, (s ᵥ* G) i ^ 2 = ∑ i, s i ^ 2) (y : d → ℝ) :
    layerNorm δ (y ᵥ* G) = layerNorm δ y ᵥ* G := by
  have hm : ∑ i, (y ᵥ* G) i = ∑ i, y i := by
    rw [← dotProduct_one, ← dotProduct_mulVec, h1, dotProduct_one]
  have hs : ∀ m : ℝ, (fun i => (y ᵥ* G) i - m) = (fun i => y i - m) ᵥ* G := fun m => by
    have h : (fun i => y i - m) = y - m • (1 : d → ℝ) := by
      funext i
      simp
    rw [h, sub_vecMul, smul_vecMul, h2]
    funext i
    simp
  simp only [layerNorm, hm]
  generalize (Fintype.card d : ℝ)⁻¹ * ∑ i, y i = m
  have hv : ∑ j, ((y ᵥ* G) j - m) ^ 2 = ∑ j, (y j - m) ^ 2 := by
    rw [← h3 fun i => y i - m, ← hs]
  rw [hv]
  funext i
  refine (congrArg (· / _) (congrFun (hs m) i)).trans ?_
  simp only [vecMul, dotProduct, div_mul_eq_mul_div, Finset.sum_div]

/-- **The skew matrices whose rows add up to `0`.** -/
def centeredSkew (d : Type) [Fintype d] : Submodule ℝ (Matrix d d ℝ) :=
  Skips.antisymmetric d ⊓ LinearMap.ker ((mulVecBilin ℝ ℝ).flip (1 : d → ℝ))

variable [DecidableEq d]

/-- The dimension of this space is at least `(d - 1) (d - 2) / 2`. -/
theorem le_finrank_centeredSkew [Nonempty d] : (Fintype.card d - 1) * (Fintype.card d - 2) / 2
    ≤ Module.finrank ℝ (centeredSkew d) := by
  -- the sums of the rows of a skew matrix add up to `0`
  let f : Skips.antisymmetric d →ₗ[ℝ] d → ℝ :=
    (mulVecBilin ℝ ℝ).flip (1 : d → ℝ) ∘ₗ (Skips.antisymmetric d).subtype
  let g : (d → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hg : ∀ u, g u = ∑ i, u i := fun u => by simp [g]
  have hf : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨K, rfl⟩
    have h1 : g (f K) = 1 ⬝ᵥ K.1 *ᵥ 1 := by
      rw [hg, one_dotProduct]
      rfl
    have h2 : (1 : d → ℝ) ⬝ᵥ K.1 *ᵥ 1 = -(1 ⬝ᵥ K.1 *ᵥ 1) := by
      nth_rewrite 1 [dotProduct_mulVec, ← mulVec_transpose, show K.1ᵀ = -K.1 from K.2]
      rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
    rw [LinearMap.mem_ker, h1]
    linarith
  have h1 : Module.finrank ℝ (LinearMap.ker g) + 1 = Fintype.card d := by
    have h := g.finrank_range_add_finrank_ker
    have hr : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨Pi.single (Classical.arbitrary d) c, by simp [hg]⟩
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
    omega
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono hf
  have h4 : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (centeredSkew d) := by
    refine (Submodule.equivSubtypeMap (Skips.antisymmetric d) (LinearMap.ker f)).finrank_eq.trans ?_
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
    rfl
  have h5 := two_mul_finrank_skew_add (d := d)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card d = n + 1 := ⟨_, h1.symm⟩
  rw [hn] at h1 h5 ⊢
  rcases n with - | n
  · simp
  refine Nat.div_le_of_le_mul ?_
  have h6 : n + 1 + 1 - 2 = n := rfl
  rw [Nat.add_sub_cancel, h6]
  nlinarith

/-- **The rotation `exp (t K)`.** -/
noncomputable def rot (K : Matrix d d ℝ) (t : ℝ) : Matrix d d ℝ := NormedSpace.exp (t • K)

/-- There is no rotation for `K = 0`. -/
theorem rot_zero (t : ℝ) : rot (0 : Matrix d d ℝ) t = 1 := by simp [rot]

-- As in Mathlib's `MatrixExponential.lean`: without this option the instances of the operator
-- norm (e.g. `CompleteSpace`) are not found.
set_option backward.isDefEq.respectTransparency false in
/-- If `K v = 0`, then `exp (t K) v = v`. -/
private theorem rot_mulVec {K : Matrix d d ℝ} {v : d → ℝ} (h : K *ᵥ v = 0) (t : ℝ) :
    rot K t *ᵥ v = v := by
  let _ : NormedRing (Matrix d d ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.linftyOpNormedAlgebra
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • K)).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  have h2 := hasSum_single (f := fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t • K) ^ n) *ᵥ v) 0
    fun n hn => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ, smul_mulVec, ← mulVec_mulVec, smul_mulVec, h, smul_zero, mulVec_zero, smul_zero]
  exact (h1.unique h2).trans (by simp)

/-- The matrices `exp (t K)` are a curve of changes of basis. -/
theorem basisCurve_rot (K : Matrix d d ℝ) : BasisCurve (rot K) (rot (-K)) K := by
  open scoped Matrix.Norms.Elementwise in
  have h : ∀ (K : Matrix d d ℝ) i j, HasDerivAt (fun t => rot K t i j) (K i j) 0 := fun K i j => by
    have h1 : HasDerivAt (fun t : ℝ => t • K) K 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const K).congr_deriv (one_smul ℝ K)
    have h2 := Skips.hasStrictFDerivAt_matrix_exp_zero (d := d).hasFDerivAt
    rw [← zero_smul ℝ K] at h2
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (h2.comp_hasDerivAt (0 : ℝ) h1) i) j
  refine ⟨by simp [rot], by simp [rot], fun t => ?_, h K, h (-K)⟩
  rw [rot, rot, smul_neg]
  exact (Skips.expGL (t • K)).val_inv

/-- These rotations pass through the layer normalization. -/
theorem layerNorm_vecMul_rot (δ : ℝ) {K : Matrix d d ℝ} (hK : K ∈ centeredSkew d) (t : ℝ)
    (y : d → ℝ) : layerNorm δ (y ᵥ* rot K t) = layerNorm δ y ᵥ* rot K t := by
  have hK1 : Kᵀ = -K := hK.1
  have hK2 : K *ᵥ 1 = 0 := hK.2
  have hG : (rot K t)ᵀ = rot (-K) t := by rw [rot, ← exp_transpose, transpose_smul, hK1, rot]
  have hG' : rot K t * (rot K t)ᵀ = 1 := by rw [hG, (basisCurve_rot K).mul_eq_one]
  refine layerNorm_vecMul δ (rot_mulVec hK2 t) ?_ (fun s => ?_) y
  · rw [← mulVec_transpose, hG, rot_mulVec (by rw [neg_mulVec, hK2, neg_zero])]
  · have h : ∀ v : d → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v => by simp only [dotProduct, pow_two]
    rw [h, h]
    nth_rewrite 2 [← mulVec_transpose]
    rw [dotProduct_mulVec, vecMul_vecMul, hG', vecMul_one]

end GraphNets
