import LinearHybrid.Memory.ChangeOfBasis
import HyperLatent.Layers.Rotary

/-!
# Rotations of pairs of channels

Paper, Section 3: "Mamba-3 multiplies the memory by a rotation `𝓡_t`, which turns `d_R/2` pairs of
channels by angles computed from the token." Appendix B.1: "the matrix `J_m` […] turns pair `m` by a
right angle and is zero on the other channels".

The channels are `RotChan R U`: a pair of channels `(m, 0), (m, 1)` for every `m : R`, which is
rotated, and the other channels `U`. So `d_R = 2 |R|` and `d_k = 2 |R| + |U|`.

* `rot φ`: the rotation by the angles `φ_m`; `turn m`: the matrix `J_m`.
* `rotation_eq_sum`, `turn_eq_rotation`: the rotations in terms of the `J_m`, and conversely.
* `follows_rotation_iff`: Proposition 1 for `A_t = α_t 𝓡_t`.
* `commute_rotation_iff`: the matrices that commute with one rotation have two diagonal blocks.
* `finrank_commute_rot`, `finrank_commute_rot_fixed`: the matrices that commute with all rotations,
  or with one rotation by distinct angles in `(0, π)`, form a space of dimension
  `(d_k - d_R)² + d_R`.
-/

namespace LinearHybrid

open Matrix

variable {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

/-- **The channels of the queries and keys:** the pairs `R` that are rotated, and the others `U`. -/
abbrev RotChan (R U : Type) : Type := (R × Fin 2) ⊕ U

/-- **The rotation** that turns the pair `m` by the angle `φ m` and keeps the other channels. -/
noncomputable def rot (φ : R → ℝ) : Matrix (RotChan R U) (RotChan R U) ℝ :=
  Matrix.fromBlocks (Matrix.of fun x y => if x.1 = y.1 then
    !![Real.cos (φ x.1), -Real.sin (φ x.1); Real.sin (φ x.1), Real.cos (φ x.1)] x.2 y.2 else 0) 0 0 1

/-- **The matrix `J_m`:** it turns the pair `m` by a right angle and is zero on the other
channels. -/
def turn (m : R) : Matrix (RotChan R U) (RotChan R U) ℝ :=
  Matrix.fromBlocks (Matrix.of fun x y => if x.1 = m ∧ y.1 = m then
    !![0, -1; 1, 0] x.2 y.2 else 0) 0 0 0

/-! ### Matrices that turn and scale the pairs -/

/-- The matrix that multiplies the pair `m` by the complex number `a m + b m * i` and the other
channels by the matrix `D`, linear in `(a, b, D)`. -/
private def scaledTurn :
    ((R → ℝ) × (R → ℝ) × Matrix U U ℝ) →ₗ[ℝ] Matrix (RotChan R U) (RotChan R U) ℝ where
  toFun p := Matrix.fromBlocks (Matrix.of fun x y => if x.1 = y.1 then
    !![p.1 x.1, -p.2.1 x.1; p.2.1 x.1, p.1 x.1] x.2 y.2 else 0) 0 0 p.2.2
  map_add' p q := by
    rw [fromBlocks_add, add_zero, add_zero]
    congr 1
    ext ⟨m, a⟩ ⟨m', b⟩
    by_cases h : m = m'
    · fin_cases a <;> fin_cases b <;> simp [h, add_comm]
    · simp [h]
  map_smul' r p := by
    rw [RingHom.id_apply, fromBlocks_smul, smul_zero, smul_zero]
    congr 1
    ext ⟨m, a⟩ ⟨m', b⟩
    by_cases h : m = m'
    · fin_cases a <;> fin_cases b <;> simp [h]
    · simp [h]

omit [Fintype R] [Fintype U] [DecidableEq U] in
/-- The numbers `a m`, `b m` and the matrix `D` are entries of the matrix. -/
private theorem scaledTurn_injective : Function.Injective (scaledTurn (R := R) (U := U)) := by
  intro p q h
  obtain ⟨h1, -, -, h2⟩ := fromBlocks_inj.1 h
  refine Prod.ext (funext fun m => ?_) (Prod.ext (funext fun m => ?_) h2)
  · simpa using congrFun (congrFun h1 (m, 0)) (m, 0)
  · simpa using congrFun (congrFun h1 (m, 1)) (m, 0)

omit [DecidableEq U] in
/-- The product multiplies the complex numbers. -/
private theorem scaledTurn_mul (p q : (R → ℝ) × (R → ℝ) × Matrix U U ℝ) :
    scaledTurn p * scaledTurn q = scaledTurn
      (p.1 * q.1 - p.2.1 * q.2.1, p.1 * q.2.1 + p.2.1 * q.1, p.2.2 * q.2.2) := by
  simp only [scaledTurn, LinearMap.coe_mk, AddHom.coe_mk]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  ext ⟨m, a⟩ ⟨m', b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · by_cases h : m = m'
    · subst h
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> ring
    · simp [h]
  · intro m₁ _ h
    exact Finset.sum_eq_zero fun b _ => by simp [h.symm]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype R] [Fintype U] in
/-- A rotation multiplies the pair `m` by `cos (φ m) + sin (φ m) * i`. -/
private theorem rot_eq_scaledTurn (φ : R → ℝ) : (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ)
    = scaledTurn (fun m => Real.cos (φ m), fun m => Real.sin (φ m), 1) := rfl

omit [Fintype R] [Fintype U] [DecidableEq U] in
/-- `J_m` multiplies the pair `m` by `i` and the other channels by `0`. -/
private theorem turn_eq_scaledTurn (m : R) : (turn m : Matrix (RotChan R U) (RotChan R U) ℝ)
    = scaledTurn (0, Pi.single m 1, 0) := by
  simp only [turn, scaledTurn, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ext ⟨m₁, a⟩ ⟨m₂, b⟩
  by_cases h : m₁ = m₂
  · subst h
    by_cases h1 : m₁ = m
    · subst h1
      fin_cases a <;> fin_cases b <;> simp
    · fin_cases a <;> fin_cases b <;> simp [h1]
  · have h1 : ¬ (m₁ = m ∧ m₂ = m) := fun h1 => h (h1.1.trans h1.2.symm)
    simp [h, h1]

omit [Fintype R] [Fintype U] in
/-- The identity multiplies every pair by `1`. -/
private theorem one_eq_scaledTurn : (1 : Matrix (RotChan R U) (RotChan R U) ℝ)
    = scaledTurn (1, 0, 1) := by
  simp only [scaledTurn, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← fromBlocks_one]
  congr 1
  ext ⟨m, a⟩ ⟨m', b⟩
  by_cases h : m = m'
  · subst h
    fin_cases a <;> fin_cases b <;> simp
  · simp [h]

/-! ### The rotations and the matrices `J_m` -/

/-- **A rotation in terms of the `J_m`:**
`𝓡 = I + ∑ (sin φ_m J_m + (1 - cos φ_m) J_m²)`. -/
theorem rotation_eq_sum (φ : R → ℝ) : (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ)
    = 1 + ∑ m, (Real.sin (φ m) • turn m + (1 - Real.cos (φ m)) • (turn m * turn m)) := by
  simp only [turn_eq_scaledTurn, scaledTurn_mul, ← map_smul, ← map_add, ← map_sum]
  rw [one_eq_scaledTurn, ← map_add, rot_eq_scaledTurn]
  congr 1
  refine Prod.ext (funext fun m => ?_) (Prod.ext (funext fun m => ?_) ?_)
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum]

omit [Fintype R] [Fintype U] in
/-- **`J_m` in terms of two rotations** of the pair `m`, by a right angle and by two right angles:
`J_m = 𝓡(π/2) - (𝓡(π) + I)/2`. -/
theorem turn_eq_rotation (m : R) : (turn m : Matrix (RotChan R U) (RotChan R U) ℝ)
    = rot (Pi.single m (Real.pi / 2)) - (1 / 2 : ℝ) • (rot (Pi.single m Real.pi) + 1) := by
  rw [turn_eq_scaledTurn, one_eq_scaledTurn, rot_eq_scaledTurn, rot_eq_scaledTurn, ← map_add,
    ← map_smul, ← map_sub]
  congr 1
  refine Prod.ext (funext fun m' => ?_) (Prod.ext (funext fun m' => ?_) ?_)
  · rcases eq_or_ne m' m with rfl | h
    · simp
    · simp [h]; norm_num
  · rcases eq_or_ne m' m with rfl | h
    · simp
    · simp [h]
  · ext i j
    simp; ring

/-- `G M G⁻¹ = M` says that `G M = M G`. -/
private theorem conj_eq_self_iff {K : Type*} [Fintype K] [DecidableEq K] {G M : Matrix K K ℝ}
    (hG : IsUnit G.det) : G * M * G⁻¹ = M ↔ G * M = M * G := by
  constructor
  · intro h
    rw [← congrArg (· * G) h, Matrix.mul_assoc _ G⁻¹, Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.mul_one]

/-- **`A_t = α_t 𝓡_t`** (Mamba-3): exactly the matrices that commute with all `𝓡_t` satisfy (4) for
all values of the forget gate in `(0, 1)` and all angles; they are those that commute with every
`J_m`. -/
theorem follows_rotation_iff {G : Matrix (RotChan R U) (RotChan R U) ℝ} (hG : IsUnit G.det) :
    ((∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ φ : R → ℝ, G * (α • rot φ) * G⁻¹ = α • rot φ)
      ↔ ∀ φ : R → ℝ, G * rot φ = rot φ * G) ∧
    ((∀ φ : R → ℝ, G * rot φ = rot φ * G) ↔ ∀ m : R, G * turn m = turn m * G) := by
  refine ⟨⟨fun h φ => ?_, fun h α _ φ => ?_⟩, fun h m => ?_, fun h φ => ?_⟩
  · have h1 := (conj_eq_self_iff hG).1 (h (1 / 2) ⟨by norm_num, by norm_num⟩ φ)
    rwa [Matrix.mul_smul, Matrix.smul_mul,
      (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)).eq_iff] at h1
  · rw [conj_eq_self_iff hG, Matrix.mul_smul, Matrix.smul_mul, h φ]
  · rw [turn_eq_rotation, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, h, h, Matrix.mul_one, Matrix.one_mul]
  · rw [rotation_eq_sum]
    refine Commute.add_right (Commute.one_right G) (Commute.sum_right _ _ _ fun m _ => ?_)
    have h1 : Commute G (turn m) := h m
    exact (h1.smul_right _).add_right ((h1.mul_right h1).smul_right _)

/-! ### The dimension -/

omit [Fintype U] [Fintype R] in
/-- The rotated channels carry the rotation of rotary embeddings. -/
theorem rotation_eq_fromBlocks (ϑ : R → ℝ) : (rot ϑ : Matrix (RotChan R U) (RotChan R U) ℝ)
    = Matrix.fromBlocks (Skips.rotaryPow ϑ 1) 0 0 1 := by
  rw [rot]
  congr 1
  ext ⟨m, a⟩ ⟨m', b⟩
  by_cases h : m = m'
  · subst h
    fin_cases a <;> fin_cases b <;> simp [Skips.rotaryPow]
  · simp [Skips.rotaryPow, h]

/-- A matrix commutes with a rotation by distinct angles in `(0, π)` if and only if it has two
diagonal blocks, and the block of the rotated channels commutes with the rotation. -/
theorem commute_rotation_iff {ϑ : R → ℝ} (hϑ : HyperLatent.Angles ϑ)
    (A : Matrix (R × Fin 2) (R × Fin 2) ℝ) (B : Matrix (R × Fin 2) U ℝ)
    (C : Matrix U (R × Fin 2) ℝ) (D : Matrix U U ℝ) :
    Matrix.fromBlocks A B C D * rot ϑ = rot ϑ * Matrix.fromBlocks A B C D
      ↔ A * Skips.rotaryPow ϑ 1 = Skips.rotaryPow ϑ 1 * A ∧ B = 0 ∧ C = 0 := by
  have hu := HyperLatent.isUnit_rotary_sub_one hϑ
  rw [rotation_eq_fromBlocks, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    and_true]
  refine and_congr_right fun _ => and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · -- `(𝓡 - I) B = 0`
    have h1 : (Skips.rotaryPow ϑ 1 - 1) * B = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← h, sub_self]
    rw [← Matrix.one_mul B, ← Matrix.nonsing_inv_mul _ hu, Matrix.mul_assoc, h1, Matrix.mul_zero]
  · rw [h, Matrix.mul_zero]
  · -- `C (𝓡 - I) = 0`
    have h1 : C * (Skips.rotaryPow ϑ 1 - 1) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, h, sub_self]
    rw [← Matrix.mul_one C, ← Matrix.mul_nonsing_inv _ hu, ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  · rw [h, Matrix.zero_mul]

/-- The dimension for one rotation by distinct angles in `(0, π)`. -/
private theorem finrank_fixed {ϑ : R → ℝ} (hϑ : HyperLatent.Angles ϑ) : Module.finrank ℝ
    (Skips.commutant (rot ϑ : Matrix (RotChan R U) (RotChan R U) ℝ))
      = Fintype.card U ^ 2 + 2 * Fintype.card R := by
  -- the space is the range of the injective map `(A, D) ↦ Diag(A, D)`
  let f : (Skips.commutant (Skips.rotaryPow ϑ 1) × Matrix U U ℝ)
      →ₗ[ℝ] Matrix (RotChan R U) (RotChan R U) ℝ :=
    { toFun := fun p => Matrix.fromBlocks p.1 0 0 p.2
      map_add' := fun p q => by simp [fromBlocks_add]
      map_smul' := fun r p => by simp [fromBlocks_smul] }
  have hf : Function.Injective f := fun p q h => by
    obtain ⟨h1, -, -, h2⟩ := fromBlocks_inj.1 h
    exact Prod.ext (Subtype.ext h1) h2
  have hr : LinearMap.range f = Skips.commutant (rot ϑ) := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      exact (commute_rotation_iff hϑ _ _ _ _).2 ⟨p.1.2, rfl, rfl⟩
    · intro G hG
      rw [Skips.mem_commutant, ← fromBlocks_toBlocks G, commute_rotation_iff hϑ] at hG
      refine ⟨(⟨G.toBlocks₁₁, hG.1⟩, G.toBlocks₂₂), ?_⟩
      show Matrix.fromBlocks G.toBlocks₁₁ 0 0 G.toBlocks₂₂ = G
      rw [← hG.2.1, ← hG.2.2, fromBlocks_toBlocks]
  rw [← hr, LinearMap.finrank_range_of_inj hf, Module.finrank_prod,
    HyperLatent.finrank_commutant_rotary hϑ, Module.finrank_matrix, Module.finrank_self]
  ring

/-- For every finite number of pairs there are distinct angles in `(0, π)`. -/
theorem exists_angles (R : Type) [Fintype R] : ∃ ϑ : R → ℝ, HyperLatent.Angles ϑ := by
  have hc : (0 : ℝ) < Fintype.card R + 1 := by positivity
  refine ⟨fun m => Real.pi * (((Fintype.equivFin R m : ℕ) + 1 : ℝ) / (Fintype.card R + 1)),
    fun m m' h => ?_, fun m => ⟨by positivity, ?_⟩⟩
  · have h1 := (div_left_inj₀ hc.ne').1 (mul_left_cancel₀ Real.pi_ne_zero h)
    exact (Fintype.equivFin R).injective (Fin.ext (by exact_mod_cast add_right_cancel h1))
  · refine mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hc).2 ?_)
    have h1 : ((Fintype.equivFin R m : ℕ) : ℝ) < Fintype.card R := by
      exact_mod_cast (Fintype.equivFin R m).2
    linarith

/-- **The dimension in Proposition 1 for Mamba-3:** the matrices that commute with all rotations
form a space of dimension `(d_k - d_R)² + d_R`. -/
theorem finrank_commute_rot : Module.finrank ℝ
    (⨅ φ : R → ℝ, Skips.commutant (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ) : Submodule ℝ _)
      = Fintype.card U ^ 2 + 2 * Fintype.card R := by
  obtain ⟨ϑ, hϑ⟩ := exists_angles R
  apply le_antisymm
  · rw [← finrank_fixed hϑ]
    exact Submodule.finrank_mono (iInf_le _ ϑ)
  · -- the matrices `scaledTurn p` commute with all rotations
    have h1 : LinearMap.range (scaledTurn (R := R) (U := U))
        ≤ ⨅ φ : R → ℝ, Skips.commutant (rot φ) := by
      rintro _ ⟨p, rfl⟩
      refine (Submodule.mem_iInf _).2 fun φ => ?_
      rw [Skips.mem_commutant, rot_eq_scaledTurn, scaledTurn_mul, scaledTurn_mul]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [mul_comm]
      · simp only [mul_comm, add_comm]
      · simp only [Matrix.mul_one, Matrix.one_mul]
    refine le_of_eq_of_le ?_ (Submodule.finrank_mono h1)
    rw [LinearMap.finrank_range_of_inj scaledTurn_injective, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_matrix,
      Module.finrank_self]
    ring

/-- The same dimension for one rotation by distinct angles in `(0, π)`, as in rotary embeddings. -/
theorem finrank_commute_rot_fixed {ϑ : R → ℝ} (hϑ : HyperLatent.Angles ϑ) : Module.finrank ℝ
    (Skips.commutant (rot ϑ : Matrix (RotChan R U) (RotChan R U) ℝ))
      = Fintype.card U ^ 2 + 2 * Fintype.card R :=
  finrank_fixed hϑ

end LinearHybrid
