import SkipsLean.Symmetry.AttentionPosHeads
import SkipsLean.Absorb.RotaryBiases

/-!
# The rotary matrix: its kernel and its commutant

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 2. "Rotary embeddings. Fix an orthogonal matrix `R ∈ ℝ^{d_h × d_h}`.
It is not a parameter. In the standard choice `d_h` is even and `R` rotates plane `j` by the angle
`ϑ_j = 10000^{−2(j−1)/d_h}`, `j = 1, …, d_h/2` (Su et al., 2021)." "The commutant. Let
`C(R) = {Γ ∈ ℝ^{d_h × d_h} : Γ R = R Γ}` and `c_R = dim C(R)`. If `R` rotates `d_h/2` planes by
pairwise distinct angles in `(0, π)`, it has `d_h` distinct complex eigenvalues `e^{± i ϑ_j}`, so
`C(R)` consists of the polynomials in `R`: the block-diagonal matrices with blocks `a_j I + b_j J`,
`J = (0 1; −1 0)`, and `c_R = d_h`. The standard angles are distinct and lie in `(0, 1]`."

Here the rotary matrix is `rotaryPow ϑ 1` of `Absorb/RotaryBiases.lean`: the coordinate planes are
an index type `pl`, the head dimension is `pl × Fin 2` (`d_h = 2 |pl|`), and `rotaryPow ϑ k`
rotates the plane `c` by the angle `k ϑ_c`. "Pairwise distinct angles in `(0, π)`" is stated by
what the argument uses: `sin ϑ_c ≠ 0` for every plane, and `cos ϑ_c ≠ cos ϑ_{c'}` for two
different planes (on `(0, π)` the cosine is injective and the sine is positive).

* `rotaryPow_one_mul_transpose`: the rotary matrix is orthogonal.
* `rotaryPow_one_pow`: its `n`-th power rotates by `n ϑ`.
* `rotKernel_rotaryPow`: the kernel `rotKernel` of `Network/AttentionPos.lean` for the rotary
  matrix is `rotaryPow ϑ (pos t − pos s)`, the matrix in the scores of the block
  `attentionBlockRotaryB` of the absorb paper.
* `finrank_commutant_rotaryPow`: the commutant of the rotary matrix has dimension `d_h = 2 |pl|`.
* `standardAngle`, `sin_standardAngle_ne_zero`, `cos_standardAngle_ne`,
  `finrank_commutant_rotaryPow_standard`: the standard angles `10000^{−2j/d_h}`, `j = 0, …,
  d_h/2 − 1`, satisfy the two conditions.
-/

namespace Skips

open Matrix

variable {pl : Type*} [Fintype pl] [DecidableEq pl]

omit [Fintype pl] in
/-- `rotaryPow` vanishes off the diagonal blocks. -/
private theorem rotaryPow_ne_c1 (ϑ : pl → ℝ) (k : ℤ) {x y : pl × Fin 2} (h : x.1 ≠ y.1) :
    rotaryPow ϑ k x y = 0 := by
  simp [rotaryPow, h]

omit [DecidableEq pl] in
/-- A product whose right factor vanishes off the diagonal blocks: a sum over the block of `y`. -/
private theorem mul_apply_right_c1 (M N : Matrix (pl × Fin 2) (pl × Fin 2) ℝ)
    (hN : ∀ z y : pl × Fin 2, z.1 ≠ y.1 → N z y = 0) (x y : pl × Fin 2) :
    (M * N) x y = ∑ k : Fin 2, M x (y.1, k) * N (y.1, k) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_single y.1 (fun c _ hc => ?_) (by simp)
  exact Finset.sum_eq_zero fun k _ => by rw [hN (c, k) y hc, mul_zero]

omit [DecidableEq pl] in
/-- A product whose left factor vanishes off the diagonal blocks: a sum over the block of `x`. -/
private theorem mul_apply_left_c1 (M N : Matrix (pl × Fin 2) (pl × Fin 2) ℝ)
    (hM : ∀ x z : pl × Fin 2, x.1 ≠ z.1 → M x z = 0) (x y : pl × Fin 2) :
    (M * N) x y = ∑ k : Fin 2, M x (x.1, k) * N (x.1, k) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_single x.1 (fun c _ hc => ?_) (by simp)
  exact Finset.sum_eq_zero fun k _ => by rw [hM x (c, k) (Ne.symm hc), zero_mul]

/-- **The product rule:** `R^a R^b = R^{a+b}` (angle addition). -/
private theorem rotaryPow_mul_c1 (ϑ : pl → ℝ) (a b : ℤ) :
    rotaryPow ϑ a * rotaryPow ϑ b = rotaryPow ϑ (a + b) := by
  ext ⟨c, i⟩ ⟨c', j⟩
  rw [mul_apply_right_c1 _ _ (fun _ _ h => rotaryPow_ne_c1 ϑ b h)]
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;>
      simp [rotaryPow, Fin.sum_univ_two, add_mul, Real.cos_add, Real.sin_add] <;> ring
  · rw [rotaryPow_ne_c1 ϑ _ hc]
    simp [rotaryPow, hc]

omit [Fintype pl] in
/-- `R^0 = 1`. -/
private theorem rotaryPow_zero_c1 (ϑ : pl → ℝ) : rotaryPow ϑ 0 = 1 := by
  ext ⟨c, i⟩ ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [rotaryPow]
  · simp [rotaryPow, hc]

omit [Fintype pl] in
/-- `(R^k)ᵀ = R^{-k}` (cosine even, sine odd). -/
private theorem rotaryPow_transpose_c1 (ϑ : pl → ℝ) (k : ℤ) :
    (rotaryPow ϑ k)ᵀ = rotaryPow ϑ (-k) := by
  ext ⟨c, i⟩ ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [rotaryPow, neg_mul, Real.cos_neg, Real.sin_neg]
  · simp [rotaryPow, hc, Ne.symm hc]

/-- **The rotary matrix is orthogonal:** `R Rᵀ = 1`. -/
theorem rotaryPow_one_mul_transpose (ϑ : pl → ℝ) :
    rotaryPow ϑ 1 * (rotaryPow ϑ 1)ᵀ = 1 := by
  -- `R Rᵀ = R^1 R^{-1} = R^0 = 1`
  rw [rotaryPow_transpose_c1, rotaryPow_mul_c1, add_neg_cancel, rotaryPow_zero_c1]

/-- **The `n`-th power of the rotary matrix rotates every plane by `n` times its angle.** -/
theorem rotaryPow_one_pow (ϑ : pl → ℝ) (n : ℕ) :
    rotaryPow ϑ 1 ^ n = rotaryPow ϑ (n : ℤ) := by
  -- induction on `n` with the product rule `R^n R^1 = R^{n+1}`
  induction n with
  | zero => simp [rotaryPow_zero_c1]
  | succ n ih => rw [pow_succ, ih, rotaryPow_mul_c1]; push_cast; rfl

/-- **The kernel of rotary embeddings is the rotation by the difference of the positions:**
`R^{pos t} (R^{pos s})ᵀ = rotaryPow ϑ (pos t − pos s)`. -/
theorem rotKernel_rotaryPow {T : Type*} (ϑ : pl → ℝ) (pos : T → ℕ) (t s : T) :
    rotKernel (rotaryPow ϑ 1) pos t s = rotaryPow ϑ ((pos t : ℤ) - (pos s : ℤ)) := by
  -- `R^{pos t} (R^{pos s})ᵀ = R^{pos t} R^{-pos s} = R^{pos t - pos s}`
  unfold rotKernel
  rw [rotaryPow_one_pow, rotaryPow_one_pow, rotaryPow_transpose_c1, rotaryPow_mul_c1,
    sub_eq_add_neg]

/-- **The block-diagonal matrices with blocks `α_c I + β_c J`**, linear in `(α, β)`: entry `α c` on
the diagonal of block `c`, `-β c` at `((c,0),(c,1))`, `β c` at `((c,1),(c,0))`. -/
private noncomputable def blkL_c1 :
    ((pl → ℝ) × (pl → ℝ)) →ₗ[ℝ] Matrix (pl × Fin 2) (pl × Fin 2) ℝ where
  toFun p := Matrix.of fun x y =>
    if x.1 = y.1 then (if x.2 = y.2 then p.1 x.1 else if x.2 = 0 then -p.2 x.1 else p.2 x.1)
    else 0
  map_add' p q := by
    ext x y
    simp only [of_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' r p := by
    ext x y
    simp only [of_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Matrix.smul_apply]
    split_ifs <;> ring

omit [Fintype pl] in
private theorem blkL_ne_c1 (p : (pl → ℝ) × (pl → ℝ)) {x y : pl × Fin 2} (h : x.1 ≠ y.1) :
    blkL_c1 p x y = 0 := by
  simp [blkL_c1, h]

omit [Fintype pl] in
/-- `(α, β) ↦ Γ` is injective: `α c`, `β c` are entries of `Γ`. -/
private theorem blkL_injective_c1 : Function.Injective (blkL_c1 (pl := pl)) := by
  intro p q h
  have h0 := fun c => congrFun (congrFun h (c, 0)) (c, 0)
  have h1 := fun c => congrFun (congrFun h (c, 1)) (c, 0)
  simp [blkL_c1] at h0 h1
  exact Prod.ext (funext h0) (funext h1)

/-- **Every block-diagonal matrix with blocks `α_c I + β_c J` commutes with the rotary matrix.** -/
private theorem blkL_mem_c1 (ϑ : pl → ℝ) (p : (pl → ℝ) × (pl → ℝ)) :
    blkL_c1 p ∈ commutant (rotaryPow ϑ 1) := by
  rw [mem_commutant]
  ext ⟨c, i⟩ ⟨c', j⟩
  rw [mul_apply_right_c1 _ _ (fun _ _ h => rotaryPow_ne_c1 ϑ 1 h),
    mul_apply_right_c1 _ _ (fun _ _ h => blkL_ne_c1 p h)]
  by_cases hc : c = c'
  · -- on a diagonal block: two 2 × 2 rotation-like matrices commute
    subst hc
    fin_cases i <;> fin_cases j <;> simp [blkL_c1, rotaryPow, Fin.sum_univ_two] <;> ring
  · -- off the diagonal blocks both sides vanish
    simp [blkL_c1, rotaryPow, hc]

/-- **A matrix that commutes with the rotary matrix is block-diagonal with blocks `α_c I + β_c J`**
(under distinct cosines and nonzero sines). -/
private theorem eq_blkL_c1 (ϑ : pl → ℝ) (hsin : ∀ c, Real.sin (ϑ c) ≠ 0)
    (hcos : ∀ c c', c ≠ c' → Real.cos (ϑ c) ≠ Real.cos (ϑ c'))
    (Γ : Matrix (pl × Fin 2) (pl × Fin 2) ℝ) (hΓ : Γ * rotaryPow ϑ 1 = rotaryPow ϑ 1 * Γ) :
    Γ = blkL_c1 (fun c => Γ (c, 0) (c, 0), fun c => Γ (c, 1) (c, 0)) := by
  set R := rotaryPow ϑ 1 with hR
  -- `Rᵀ` is the inverse of `R`, so `Γ` commutes with `Rᵀ`
  have h1 : Rᵀ * R = 1 := by
    rw [hR, rotaryPow_transpose_c1, rotaryPow_mul_c1, neg_add_cancel, rotaryPow_zero_c1]
  have h2 : R * Rᵀ = 1 := by
    rw [hR, rotaryPow_transpose_c1, rotaryPow_mul_c1, add_neg_cancel, rotaryPow_zero_c1]
  have hT : Γ * Rᵀ = Rᵀ * Γ := by
    calc Γ * Rᵀ = Rᵀ * R * Γ * Rᵀ := by rw [h1, Matrix.one_mul]
      _ = Rᵀ * (Γ * R) * Rᵀ := by rw [hΓ]; simp only [Matrix.mul_assoc]
      _ = Rᵀ * Γ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  -- `R + Rᵀ` is the diagonal matrix `2 cos ϑ_c`
  have hD : R + Rᵀ = diagonal fun x => 2 * Real.cos (ϑ x.1) := by
    rw [hR, rotaryPow_transpose_c1]
    ext ⟨c, i⟩ ⟨c', j⟩
    by_cases hc : c = c'
    · subst hc
      fin_cases i <;> fin_cases j <;> simp [rotaryPow, diagonal] <;> ring
    · simp [rotaryPow, diagonal, hc]
  have hΓD : Γ * (R + Rᵀ) = (R + Rᵀ) * Γ := by
    rw [Matrix.mul_add, Matrix.add_mul, hΓ, hT]
  -- (i) off the diagonal blocks `Γ` vanishes, as the cosines differ
  have hoff : ∀ x y : pl × Fin 2, x.1 ≠ y.1 → Γ x y = 0 := by
    intro x y hxy
    have e := congrFun (congrFun hΓD x) y
    rw [hD, mul_diagonal, diagonal_mul] at e
    have e' : (Real.cos (ϑ y.1) - Real.cos (ϑ x.1)) * Γ x y = 0 := by linear_combination e / 2
    exact (mul_eq_zero.1 e').resolve_left (sub_ne_zero.2 (hcos _ _ (Ne.symm hxy)))
  -- (ii) on the block `c`, the entries of `Γ R = R Γ` at `(c0, c0)` and `(c0, c1)`
  have hblk : ∀ c, Γ (c, 0) (c, 1) = -Γ (c, 1) (c, 0) ∧ Γ (c, 1) (c, 1) = Γ (c, 0) (c, 0) := by
    intro c
    have e0 := congrFun (congrFun hΓ (c, 0)) (c, 0)
    have e1 := congrFun (congrFun hΓ (c, 0)) (c, 1)
    rw [mul_apply_right_c1 _ _ (fun _ _ h => rotaryPow_ne_c1 ϑ 1 h),
      mul_apply_left_c1 _ _ (fun _ _ h => rotaryPow_ne_c1 ϑ 1 h)] at e0 e1
    simp [rotaryPow, Fin.sum_univ_two] at e0 e1
    constructor
    · have e : Real.sin (ϑ c) * (Γ (c, 0) (c, 1) + Γ (c, 1) (c, 0)) = 0 := by
        linear_combination e0
      have := (mul_eq_zero.1 e).resolve_left (hsin c)
      linarith
    · have e : Real.sin (ϑ c) * (Γ (c, 1) (c, 1) - Γ (c, 0) (c, 0)) = 0 := by
        linear_combination e1
      have := (mul_eq_zero.1 e).resolve_left (hsin c)
      linarith
  -- (iii) so `Γ` is the block-diagonal matrix of its entries `α c = Γ_{c0,c0}`, `β c = Γ_{c1,c0}`
  ext ⟨c, i⟩ ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    obtain ⟨hb1, hb2⟩ := hblk c
    fin_cases i <;> fin_cases j <;> simp [blkL_c1, hb1, hb2]
  · rw [hoff (c, i) (c', j) hc, blkL_ne_c1 _ hc]

/-- **The commutant of the rotary matrix has dimension `d_h`:** if `sin ϑ_c ≠ 0` for every plane
and `cos ϑ_c ≠ cos ϑ_{c'}` for two different planes, the matrices that commute with
`rotaryPow ϑ 1` form a space of dimension `2 |pl|`. -/
theorem finrank_commutant_rotaryPow (ϑ : pl → ℝ) (hsin : ∀ c, Real.sin (ϑ c) ≠ 0)
    (hcos : ∀ c c', c ≠ c' → Real.cos (ϑ c) ≠ Real.cos (ϑ c')) :
    Module.finrank ℝ (commutant (rotaryPow ϑ 1)) = 2 * Fintype.card pl := by
  -- the commutant is the range of the injective linear map `(α, β) ↦ Γ`
  have hrange : LinearMap.range blkL_c1 = commutant (rotaryPow ϑ 1) := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      exact blkL_mem_c1 ϑ p
    · intro Γ hΓ
      exact ⟨_, (eq_blkL_c1 ϑ hsin hcos Γ hΓ).symm⟩
  rw [← hrange, LinearMap.finrank_range_of_inj blkL_injective_c1, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, two_mul]

/-- **The standard angles of rotary embeddings** (Su et al., 2021, with `d = 2 m` and the planes
numbered from `0`): `ϑ_j = 10000^{−2j/(2m)}`, `j = 0, …, m − 1`. -/
noncomputable def standardAngle (m : ℕ) (j : Fin m) : ℝ :=
  (10000 : ℝ) ^ (-(2 * (j : ℝ)) / (2 * (m : ℝ)))

/-- A standard angle lies in `(0, 1]`. -/
private theorem standardAngle_mem_c1 (m : ℕ) (j : Fin m) :
    0 < standardAngle m j ∧ standardAngle m j ≤ 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity))⟩

/-- The sine of a standard angle is not zero (the angle lies in `(0, 1]`). -/
theorem sin_standardAngle_ne_zero (m : ℕ) (j : Fin m) : Real.sin (standardAngle m j) ≠ 0 := by
  -- `0 < ϑ ≤ 1 < π`, so `sin ϑ > 0`
  obtain ⟨h0, h1⟩ := standardAngle_mem_c1 m j
  exact (Real.sin_pos_of_pos_of_lt_pi h0 (lt_of_le_of_lt h1 (by linarith [Real.pi_gt_three]))).ne'

/-- Two different standard angles have different cosines (they are different and lie in
`(0, 1]`). -/
theorem cos_standardAngle_ne (m : ℕ) (j j' : Fin m) (h : j ≠ j') :
    Real.cos (standardAngle m j) ≠ Real.cos (standardAngle m j') := by
  intro heq
  obtain ⟨h0, h1⟩ := standardAngle_mem_c1 m j
  obtain ⟨h0', h1'⟩ := standardAngle_mem_c1 m j'
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  -- the cosine is injective on `[0, π]`, so the angles are equal
  have hang : standardAngle m j = standardAngle m j' :=
    Real.injOn_cos ⟨h0.le, h1.trans hpi⟩ ⟨h0'.le, h1'.trans hpi⟩ heq
  -- but the exponents differ
  have hm : (0 : ℝ) < 2 * (m : ℝ) := by
    have := Fin.pos j
    positivity
  have hjj : (j : ℝ) ≠ (j' : ℝ) := fun h' => h (Fin.ext (by exact_mod_cast h'))
  have hexp : -(2 * (j : ℝ)) / (2 * (m : ℝ)) ≠ -(2 * (j' : ℝ)) / (2 * (m : ℝ)) := by
    intro he
    have := (div_left_inj₀ hm.ne').1 he
    exact hjj (by linarith)
  -- and `x ↦ 10000 ^ x` is strictly increasing
  unfold standardAngle at hang
  rcases lt_or_gt_of_ne hexp with hlt | hlt
  · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt).ne hang
  · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt).ne' hang

/-- **For the standard angles the commutant of the rotary matrix has dimension `d_h = 2 m`.** -/
theorem finrank_commutant_rotaryPow_standard (m : ℕ) :
    Module.finrank ℝ (commutant (rotaryPow (standardAngle m) 1)) = 2 * m := by
  rw [finrank_commutant_rotaryPow (standardAngle m) (sin_standardAngle_ne_zero m)
    (cos_standardAngle_ne m), Fintype.card_fin]

end Skips
