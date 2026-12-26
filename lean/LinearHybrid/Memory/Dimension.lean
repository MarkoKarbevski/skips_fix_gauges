import LinearHybrid.Memory.Rotation
import SkipsLean.Dimension.ExpOrbit

/-!
# The table of Proposition 1, with the dimensions

Paper, **Proposition 1** (Changes of basis of the memory): "Let `A'_t` be the transition with the
new key and the old gates. The matrices `K` that satisfy (4) for all values of the gates are the
following", where (4) is `K A'_t K⁻¹ = A_t` "for all `t ≥ 2` and all keys":

| Transition `A_t` | Matrices `K` | Dimension |
| --- | --- | --- |
| `α_t I` | all invertible ones | `d_k²` |
| `α_t 𝓡_t` | those that commute with all `𝓡_t` | `(d_k - d_R)² + d_R` |
| `Diag(α_t)` | diagonal | `d_k` |
| `α_t (I - β_t k_tᵀ k_t)` | orthogonal | `d_k (d_k - 1)/2` |
| `(I - β_t k_tᵀ k_t) Diag(α_t)` | diagonal with entries `±1` | `0` |

* `basisChanges Γ A`: the invertible matrices that satisfy (4) for all keys and all values of the
  gates in `Γ`, for a transition `A` that depends on the gates and on the key.
* `groupDim S`: the dimension of a group `S` of invertible matrices, that is, of the space of the
  matrices `X` with `exp (s X) ∈ S` for all `s` (its Lie algebra).
* `basisChanges_scalar`, `basisChanges_rotation`, `basisChanges_diagonal`, `basisChanges_delta`,
  `basisChanges_delta_diagonal`: the third column. `groupDim_scalar`, …: the last column.
-/

namespace LinearHybrid

open Matrix
open scoped Matrix.Norms.Elementwise

section Defs

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **The matrices of Proposition 1:** the invertible matrices `G` (`K` in the paper) that satisfy
(4) for all keys `k` and all values `γ ∈ Γ` of the gates. `A γ k` is the transition, and the
transition after the change of basis has the new key `k G^{-⊤}` and the old gates. -/
def basisChanges {P : Type*} (Γ : Set P) (A : P → (K → ℝ) → Matrix K K ℝ) : Set (Matrix K K ℝ) :=
  {G | IsUnit G.det ∧ ∀ γ ∈ Γ, ∀ k : K → ℝ, G * A γ (k ᵥ* (G⁻¹)ᵀ) * G⁻¹ = A γ k}

/-- **The dimension of a group of invertible matrices:** the dimension of its Lie algebra, the space
of the matrices `X` for which `exp (s X)` is in the group for all `s`. -/
noncomputable def groupDim (S : Set (Matrix K K ℝ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {X : Matrix K K ℝ | ∀ s : ℝ, NormedSpace.exp (s • X) ∈ S})

end Defs

/-! ### Exponentials -/

section Exp

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The exponential of a matrix is invertible. -/
private theorem isUnit_det_exp (X : Matrix K K ℝ) : IsUnit (NormedSpace.exp X).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp X)

/-- The curve `s ↦ exp (s X)` passes through the identity with the velocity `X`. -/
private theorem hasDerivAt_exp_smul (X : Matrix K K ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
  have h1 : HasFDerivAt (fun Y : Matrix K K ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix K K ℝ)) ((0 : ℝ) • X) := by
    rw [zero_smul]
    exact Skips.hasStrictFDerivAt_matrix_exp_zero.hasFDerivAt
  have h2 := (hasDerivAt_id (0 : ℝ)).smul_const X
  rw [one_smul] at h2
  exact h1.comp_hasDerivAt (0 : ℝ) h2

/-- If `exp (s X)` is the identity for all `s`, then `X = 0`. -/
private theorem eq_zero_of_exp {X : Matrix K K ℝ}
    (h : ∀ s : ℝ, NormedSpace.exp (s • X) = 1) : X = 0 := by
  have h1 := hasDerivAt_exp_smul X
  simp only [h] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- `exp (s X)` commutes with `M` for all `s` if and only if `X` does. -/
private theorem exp_commute_iff (X M : Matrix K K ℝ) :
    (∀ s : ℝ, NormedSpace.exp (s • X) * M = M * NormedSpace.exp (s • X)) ↔ X * M = M * X := by
  constructor
  · intro h
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * M - M * NormedSpace.exp (s • X))
        (X * M - M * X) 0 := by
      have hL : HasFDerivAt (fun Y : Matrix K K ℝ => Y * M - M * Y)
          (LinearMap.toContinuousLinearMap
            (LinearMap.mulRight ℝ M - LinearMap.mulLeft ℝ M : Matrix K K ℝ →ₗ[ℝ] Matrix K K ℝ))
          (NormedSpace.exp ((0 : ℝ) • X)) :=
        (LinearMap.toContinuousLinearMap
          (LinearMap.mulRight ℝ M - LinearMap.mulLeft ℝ M)).hasFDerivAt
      exact hL.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul X)
    simp only [h, sub_self] at h1
    exact sub_eq_zero.1 (h1.unique (hasDerivAt_const _ _))
  · intro h s
    exact ((show Commute X M from h).smul_left s).exp_left

/-- `exp (s X)` is orthogonal for all `s` if and only if `X` is antisymmetric. -/
private theorem exp_orthogonal_iff (X : Matrix K K ℝ) :
    (∀ s : ℝ, NormedSpace.exp (s • X) * (NormedSpace.exp (s • X))ᵀ = 1) ↔ Xᵀ = -X := by
  constructor
  · intro h
    -- the inverse of `exp (s X)` is `exp (- s X)`, so `exp (s Xᵀ) = exp (s (-X))`
    have h1 : ∀ s : ℝ, NormedSpace.exp (s • Xᵀ) = NormedSpace.exp (s • (-X)) := fun s => by
      rw [← transpose_smul, Matrix.exp_transpose, smul_neg, Matrix.exp_neg]
      exact (Matrix.inv_eq_right_inv (h s)).symm
    have h2 := hasDerivAt_exp_smul Xᵀ
    simp only [h1] at h2
    exact h2.unique (hasDerivAt_exp_smul (-X))
  · intro h s
    rw [← Matrix.exp_transpose, transpose_smul, h, smul_neg, Matrix.exp_neg,
      Matrix.mul_nonsing_inv _ (isUnit_det_exp _)]

/-- The dimension of a group whose Lie algebra is the space `V`. -/
private theorem groupDim_eq {S : Set (Matrix K K ℝ)} (V : Submodule ℝ (Matrix K K ℝ))
    (h : ∀ X, (∀ s : ℝ, NormedSpace.exp (s • X) ∈ S) ↔ X ∈ V) :
    groupDim S = Module.finrank ℝ V := by
  have h1 : {X : Matrix K K ℝ | ∀ s : ℝ, NormedSpace.exp (s • X) ∈ S} = V :=
    Set.ext fun X => h X
  rw [groupDim, h1, Submodule.span_eq]

end Exp

/-! ### The five rows -/

section Rows

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **`α_t I`** (Mamba-2): all invertible matrices. -/
theorem basisChanges_scalar :
    basisChanges (Set.Ioo (0 : ℝ) 1) (fun α (_ : K → ℝ) => α • (1 : Matrix K K ℝ))
      = {G | IsUnit G.det} :=
  Set.ext fun _ => ⟨fun h => h.1, fun hG => ⟨hG, fun α _ _ => follows_scalar hG α⟩⟩

/-- **`α_t I`:** dimension `d_k²`. -/
theorem groupDim_scalar : groupDim
    (basisChanges (Set.Ioo (0 : ℝ) 1) (fun α (_ : K → ℝ) => α • (1 : Matrix K K ℝ)))
      = Fintype.card K ^ 2 := by
  rw [basisChanges_scalar, groupDim_eq ⊤ fun X => ⟨fun _ => trivial, fun _ s => isUnit_det_exp _⟩,
    finrank_top, Module.finrank_matrix, Module.finrank_self]
  ring

/-- **`Diag(α_t)`** (gated linear attention): the diagonal matrices. -/
theorem basisChanges_diagonal :
    basisChanges {α : K → ℝ | ∀ l, α l ∈ Set.Ioo (0 : ℝ) 1} (fun α (_ : K → ℝ) => diagonal α)
      = {G | IsUnit G.det ∧ ∃ g : K → ℝ, G = diagonal g} := by
  ext G
  refine and_congr_right fun hG => Iff.trans ?_ (follows_diagonal_iff hG)
  exact ⟨fun h α hα => h α hα 0, fun h α hα _ => h α hα⟩

/-- A matrix is diagonal if it commutes with all diagonal matrices. -/
private theorem diagonal_iff_commute (G : Matrix K K ℝ) :
    (∃ g : K → ℝ, G = diagonal g) ↔ ∀ α : K → ℝ, G * diagonal α = diagonal α * G := by
  constructor
  · rintro ⟨g, rfl⟩ α
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun l => mul_comm _ _)
  · intro h
    refine ⟨fun i => G i i, ?_⟩
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
    have h1 := congrFun (congrFun (h (Pi.single i 1)) i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hij.symm, mul_zero, one_mul] at h1
    rw [diagonal_apply_ne _ hij, ← h1]

/-- **`Diag(α_t)`:** dimension `d_k`. -/
theorem groupDim_diagonal : groupDim
    (basisChanges {α : K → ℝ | ∀ l, α l ∈ Set.Ioo (0 : ℝ) 1} (fun α (_ : K → ℝ) => diagonal α))
      = Fintype.card K := by
  rw [basisChanges_diagonal, groupDim_eq (LinearMap.range (diagonalLinearMap K ℝ ℝ)) fun X => ?_,
    LinearMap.finrank_range_of_inj diagonal_injective, Module.finrank_fintype_fun_eq_card]
  have h1 : X ∈ LinearMap.range (diagonalLinearMap K ℝ ℝ) ↔ ∃ g : K → ℝ, X = diagonal g :=
    ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
  rw [h1, diagonal_iff_commute]
  refine Iff.trans ?_ (forall_congr' fun α => exp_commute_iff X (diagonal α))
  rw [forall_comm]
  exact forall_congr' fun s => ⟨fun h => (diagonal_iff_commute _).1 h.2,
    fun h => ⟨isUnit_det_exp _, (diagonal_iff_commute _).2 h⟩⟩

/-- An orthogonal matrix is invertible. -/
private theorem isUnit_det_of_orthogonal {G : Matrix K K ℝ} (h : G * Gᵀ = 1) : IsUnit G.det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h)

/-- **`α_t (I - β_t k_tᵀ k_t)`** (Gated DeltaNet): the orthogonal matrices. The gates are `(α, β)`.
-/
theorem basisChanges_delta : basisChanges (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (fun γ (k : K → ℝ) => γ.1 • deltaRule γ.2 k) = {G | G * Gᵀ = 1} := by
  ext G
  constructor
  · rintro ⟨hG, h⟩
    exact (follows_delta_iff hG).1 fun α hα β hβ k => h (α, β) ⟨hα, hβ⟩ k
  · intro h
    have hG := isUnit_det_of_orthogonal h
    exact ⟨hG, fun γ hγ k => (follows_delta_iff hG).2 h γ.1 hγ.1 γ.2 hγ.2 k⟩

/-- **`α_t (I - β_t k_tᵀ k_t)`:** dimension `d_k (d_k - 1)/2`. -/
theorem groupDim_delta : groupDim (basisChanges (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    (fun γ (k : K → ℝ) => γ.1 • deltaRule γ.2 k)) = Fintype.card K * (Fintype.card K - 1) / 2 := by
  rw [basisChanges_delta, groupDim_eq (Skips.antisymmetric K) fun X => exp_orthogonal_iff X,
    Skips.finrank_antisymmetric]

/-- **`(I - β_t k_tᵀ k_t) Diag(α_t)`** (Kimi Delta Attention): the diagonal matrices with entries
`±1`. The gates are `(α, β)`. -/
theorem basisChanges_delta_diagonal :
    basisChanges ({α : K → ℝ | ∀ l, α l ∈ Set.Ioo (0 : ℝ) 1} ×ˢ Set.Ioo (0 : ℝ) 1)
        (fun γ (k : K → ℝ) => deltaRule γ.2 k * diagonal γ.1)
      = {G | ∃ g : K → ℝ, (∀ l, g l = 1 ∨ g l = -1) ∧ G = diagonal g} := by
  ext G
  constructor
  · rintro ⟨hG, h⟩
    exact (follows_delta_diagonal_iff hG).1 fun α hα β hβ k => h (α, β) ⟨hα, hβ⟩ k
  · intro h
    have hG : IsUnit G.det := by
      obtain ⟨g, hg, rfl⟩ := h
      rw [det_diagonal]
      refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
      rcases hg l with h | h <;> rw [h] <;> norm_num
    exact ⟨hG, fun γ hγ k => (follows_delta_diagonal_iff hG).2 h γ.1 hγ.1 γ.2 hγ.2 k⟩

/-- **`(I - β_t k_tᵀ k_t) Diag(α_t)`:** dimension `0`. -/
theorem groupDim_delta_diagonal :
    groupDim (basisChanges ({α : K → ℝ | ∀ l, α l ∈ Set.Ioo (0 : ℝ) 1} ×ˢ Set.Ioo (0 : ℝ) 1)
      (fun γ (k : K → ℝ) => deltaRule γ.2 k * diagonal γ.1)) = 0 := by
  rw [basisChanges_delta_diagonal, groupDim_eq ⊥ fun X => ?_, finrank_bot]
  rw [Submodule.mem_bot]
  constructor
  · intro h
    -- `exp (s X)` is the square of `exp ((s / 2) X)`, so it is the identity
    refine eq_zero_of_exp fun s => ?_
    obtain ⟨g, hg, h1⟩ := h (s / 2)
    have h2 : s • X = (2 : ℕ) • ((s / 2) • X) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      ring
    rw [h2, Matrix.exp_nsmul, h1, sq, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun l => by rcases hg l with h | h <;> rw [h] <;> norm_num)
  · rintro rfl s
    refine ⟨1, fun _ => Or.inl rfl, ?_⟩
    rw [smul_zero, NormedSpace.exp_zero]
    exact diagonal_one.symm

end Rows

section RotationRow

variable {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

/-- **`α_t 𝓡_t`** (Mamba-3): the invertible matrices that commute with all rotations. The gates are
`(α, φ)`, where `φ` are the angles. -/
theorem basisChanges_rotation : basisChanges (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (R → ℝ)))
    (fun γ (_ : RotChan R U → ℝ) => γ.1 • rot γ.2)
      = {G | IsUnit G.det ∧ ∀ φ : R → ℝ, G * rot φ = rot φ * G} := by
  ext G
  refine and_congr_right fun hG => Iff.trans ?_ (follows_rotation_iff hG).1
  exact ⟨fun h α hα φ => h (α, φ) ⟨hα, trivial⟩ 0, fun h γ hγ _ => h γ.1 hγ.1 γ.2⟩

/-- **`α_t 𝓡_t`:** dimension `(d_k - d_R)² + d_R`, where `d_R = 2 |R|` channels are rotated and
`d_k - d_R = |U|` are not. -/
theorem groupDim_rotation : groupDim (basisChanges (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (R → ℝ)))
    (fun γ (_ : RotChan R U → ℝ) => γ.1 • rot γ.2)) = Fintype.card U ^ 2 + 2 * Fintype.card R := by
  rw [basisChanges_rotation, groupDim_eq (⨅ φ : R → ℝ, Skips.commutant (rot φ)) fun X => ?_,
    finrank_commute_rot]
  rw [Submodule.mem_iInf]
  refine Iff.trans ?_ (forall_congr' fun φ => exp_commute_iff X (rot φ))
  rw [forall_comm]
  exact forall_congr' fun s => ⟨fun h => h.2, fun h => ⟨isUnit_det_exp _, h⟩⟩

end RotationRow

end LinearHybrid
