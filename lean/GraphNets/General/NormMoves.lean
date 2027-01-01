import GraphNets.General.Moves
import GraphNets.General.NormRotation

/-!
# Moves of a state behind a layer normalization

A block ends with `LN(h W' + b') ∘ γ + β`, and other layers read this row `x`, or a sum of such
rows. Paper, Appendix B, steps 1 to 5: gains, rotations, a common shift, offsets and first readers.

* `frame γ g t`: the change of basis of the state for the scales `exp (t s)` and the rotation
  `exp (t K)`, where `g = (s, K)`. The gains `γ` of the block are taken into account.
* `writeMove`, `normOut_writeMove`: the new weights of the block, for which its output becomes
  `x A + t c` with `A = frame γ g t`.
* `partMove`, `vecMul_partMove`: a matrix that reads the state takes this up, apart from a row that
  goes into the bias. It can also change by `γ⁻¹ ρ`, because `x γ⁻¹` is always the same number.
* `sumMove`, `sum_vecMul_sumMove`: for a good row `ρ` there is no such row, as is needed if the
  matrix reads a sum over a varying number of rows `x`.
* `writeVel`, `partVel`, `sumVel`: the velocities.
-/

namespace GraphNets

open Matrix Filter Topology

variable {d : Type} [Fintype d] [DecidableEq d]

/-! ### Changes of basis of a state -/

/-- The scales `s` and the skew matrix `K` for a change of basis of a state. -/
abbrev StateMove (d : Type) [Fintype d] : Type := (d → ℝ) × centeredSkew d

/-- **The change of basis** of a state behind a block with the gains `γ`: first the rotation of the
normalized row, then the scales. -/
noncomputable def frame (γ : d → ℝ) (g : StateMove d) (t : ℝ) : Matrix d d ℝ :=
  diagonal γ⁻¹ * rot g.2.1 t * diagonal fun i => γ i * Real.exp (t * g.1 i)

/-- The inverse of `frame γ g t`. -/
noncomputable def frameInv (γ : d → ℝ) (g : StateMove d) (t : ℝ) : Matrix d d ℝ :=
  diagonal (fun i => Real.exp (t * -g.1 i) * (γ i)⁻¹) * rot (-g.2.1) t * diagonal γ

/-- The velocity of `frame γ g`. -/
noncomputable def frameVel (γ : d → ℝ) : StateMove d →ₗ[ℝ] Matrix d d ℝ where
  toFun g := diagonal γ⁻¹ * g.2.1 * diagonal γ + diagonal g.1
  map_add' g g' := by
    have h : diagonal (g + g').1 = diagonal g.1 + diagonal g'.1 := (diagonal_add _ _).symm
    rw [h, Prod.snd_add, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c g := by
    simp [← diagonal_smul]

/-- The frames are a curve of changes of basis. -/
theorem basisCurve_frame {γ : d → ℝ} (hγ : ∀ i, γ i ≠ 0) (g : StateMove d) :
    BasisCurve (frame γ g) (frameInv γ g) (frameVel γ g) := by
  have hr := basisCurve_rot g.2.1
  have hγ' : ∀ i, (γ i)⁻¹ * γ i = 1 := fun i => inv_mul_cancel₀ (hγ i)
  refine ⟨?_, ?_, fun t => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp [frame, hr.zero, diagonal_mul_diagonal, hγ']
  · simp [frameInv, hr.zero', diagonal_mul_diagonal, hγ']
  · have h1 : (diagonal fun i => γ i * Real.exp (t * g.1 i))
        * diagonal (fun i => Real.exp (t * -g.1 i) * (γ i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      have := hγ i
      rw [mul_neg, Real.exp_neg]
      field_simp
    have h2 : diagonal γ⁻¹ * diagonal γ = 1 := by simp [diagonal_mul_diagonal, hγ']
    calc frame γ g t * frameInv γ g t = diagonal γ⁻¹ * (rot g.2.1 t
          * ((diagonal fun i => γ i * Real.exp (t * g.1 i))
            * diagonal (fun i => Real.exp (t * -g.1 i) * (γ i)⁻¹)) * rot (-g.2.1) t)
              * diagonal γ := by simp only [frame, frameInv, Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hr.mul_eq_one, Matrix.mul_one, h2]
  · have h := ((hr.hasDerivAt i j).const_mul (γ i)⁻¹).mul
      (((hasDerivAt_exp_mul (g.1 j))).const_mul (γ j))
    simp only [frame, mul_diagonal, diagonal_mul, Pi.inv_apply]
    refine h.congr_deriv ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [frameVel, hr.zero, inv_mul_cancel_left₀ (hγ i)]
    · simp [frameVel, hr.zero, hij]
  · have h := ((((hasDerivAt_exp_mul (-g.1 i))).mul_const (γ i)⁻¹).mul
      (hr.hasDerivAt' i j)).mul_const (γ j)
    simp only [frameInv, mul_diagonal, diagonal_mul]
    refine h.congr_deriv ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [frameVel, hr.zero']
      have := hγ i
      field_simp
    · simp [frameVel, hr.zero', hij]

/-- Without a rotation the gains do not matter. -/
theorem frame_congr {γ γ' : d → ℝ} (hγ : ∀ i, γ i ≠ 0) (hγ' : ∀ i, γ' i ≠ 0) (s : d → ℝ) (t : ℝ) :
    frame γ (s, 0) t = frame γ' (s, 0) t := by
  have h : ∀ {γ : d → ℝ}, (∀ i, γ i ≠ 0) →
      frame γ (s, 0) t = diagonal fun i => Real.exp (t * s i) := fun {γ} hγ => by
    simp only [frame, ZeroMemClass.coe_zero, rot_zero, Matrix.mul_one, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [inv_mul_cancel_left₀ (hγ i)]
  rw [h hγ, h hγ']

/-! ### The block that writes the state -/

/-- **The end of a block:** `LN(y) ∘ γ + β`, where `q = (γ, β)`. -/
noncomputable def normOut (δ : ℝ) (q : (d → ℝ) × (d → ℝ)) (y : d → ℝ) : d → ℝ :=
  fun i => layerNorm δ y i * q.1 i + q.2 i

omit [DecidableEq d] in
/-- All outputs `x` have the same number `x γ⁻¹`. -/
theorem normOut_dotProduct_inv (δ : ℝ) {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (y : d → ℝ) :
    normOut δ q y ⬝ᵥ q.1⁻¹ = q.2 ⬝ᵥ q.1⁻¹ := by
  have h : ∀ i, normOut δ q y i * q.1⁻¹ i = layerNorm δ y i + q.2 i * q.1⁻¹ i := fun i => by
    rw [normOut, add_mul, mul_assoc, Pi.inv_apply, mul_inv_cancel₀ (hγ i), mul_one]
  simp only [dotProduct, h, Finset.sum_add_distrib, sum_layerNorm, zero_add]

/-- The weights `(W', b')` and `(γ, β)` at the end of a block. -/
abbrev WriteParams (d : Type) : Type := ((d → d → ℝ) × (d → ℝ)) × ((d → ℝ) × (d → ℝ))

/-- The moves of these weights: a change of basis of the output, a number for every row of `W'` and
one for `b'`, and an offset of the output. -/
abbrev WriteMove (d : Type) [Fintype d] : Type := StateMove d × ((d → ℝ) × ℝ) × (d → ℝ)

/-- **The new weights at the end of a block.** -/
noncomputable def writeMove (p : WriteParams d) (w : WriteMove d) (t : ℝ) : WriteParams d :=
  ((fun i j => (of p.1.1 * rot w.1.2.1 t) i j + t * w.2.1.1 i,
      fun j => (p.1.2 ᵥ* rot w.1.2.1 t) j + t * w.2.1.2),
    (fun i => p.2.1 i * Real.exp (t * w.1.1 i), p.2.2 ᵥ* frame p.2.1 w.1 t + t • w.2.2))

/-- **The output in the new basis** is `x A + t c`. -/
theorem normOut_writeMove (δ : ℝ) {p : WriteParams d} (hγ : ∀ i, p.2.1 i ≠ 0) (w : WriteMove d)
    (t : ℝ) (h : d → ℝ) : normOut δ (writeMove p w t).2
      (h ᵥ* of (writeMove p w t).1.1 + (writeMove p w t).1.2)
        = normOut δ p.2 (h ᵥ* of p.1.1 + p.1.2) ᵥ* frame p.2.1 w.1 t + t • w.2.2 := by
  have h1 : h ᵥ* of (writeMove p w t).1.1 + (writeMove p w t).1.2
      = fun j => ((h ᵥ* of p.1.1 + p.1.2) ᵥ* rot w.1.2.1 t) j
        + (∑ i, h i * (t * w.2.1.1 i) + t * w.2.1.2) := by
    funext j
    rw [add_vecMul, vecMul_vecMul]
    simp only [writeMove, Pi.add_apply, vecMul, dotProduct, of_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h2 : ∀ (q : (d → ℝ) × (d → ℝ)) y, normOut δ q y = layerNorm δ y ᵥ* diagonal q.1 + q.2 :=
    fun q y => by
      funext i
      simp [normOut, vecMul_diagonal]
  have h3 : diagonal p.2.1 * frame p.2.1 w.1 t
      = rot w.1.2.1 t * diagonal fun i => p.2.1 i * Real.exp (t * w.1.1 i) := by
    have h4 : diagonal p.2.1 * diagonal p.2.1⁻¹ = 1 := by
      simp [diagonal_mul_diagonal, hγ]
    rw [frame, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul]
  rw [h1, h2, h2, layerNorm_add_const, layerNorm_vecMul_rot δ w.1.2.2, add_vecMul, vecMul_vecMul,
    vecMul_vecMul, h3, add_assoc]
  rfl

/-- The velocity of the weights at the end of a block. -/
noncomputable def writeVel (p : WriteParams d) : WriteMove d →ₗ[ℝ] WriteParams d where
  toFun w := ((fun i j => (of p.1.1 * w.1.2.1) i j + w.2.1.1 i,
      fun j => (p.1.2 ᵥ* w.1.2.1) j + w.2.1.2),
    (fun i => p.2.1 i * w.1.1 i, p.2.2 ᵥ* frameVel p.2.1 w.1 + w.2.2))
  map_add' w w' := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext <;>
      simp [Matrix.mul_add, vecMul_add] <;> ring
  map_smul' c w := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext <;>
      simp [vecMul_smul] <;> ring

/-- The velocity of `writeMove p w`. -/
theorem hasDerivAt_writeMove {p : WriteParams d} (hγ : ∀ i, p.2.1 i ≠ 0) (w : WriteMove d) :
    HasDerivAt (writeMove p w) (writeVel p w) 0 := by
  have hl : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t * y) y 0 := fun y => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const y
  have hr := basisCurve_rot w.1.2.1
  refine .prodMk (.prodMk ?_ ?_) (.prodMk ?_ ?_)
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
      (hasDerivAt_mul_right hr.hasDerivAt (of p.1.1) i j).add (hl _)
  · exact hasDerivAt_pi.2 fun j => (hasDerivAt_vecMul hr.hasDerivAt p.1.2 j).add (hl _)
  · exact hasDerivAt_pi.2 fun i => (hasDerivAt_exp_mul (w.1.1 i)).const_mul (p.2.1 i)
  · refine ((basisCurve_frame hγ w.1).hasDerivAt_bias p.2.2).add ?_
    exact hasDerivAt_pi.2 fun i => hl _

/-- The moves start at the weights. -/
theorem writeMove_zero {p : WriteParams d} (hγ : ∀ i, p.2.1 i ≠ 0) (w : WriteMove d) :
    writeMove p w 0 = p := by
  have h1 := (basisCurve_rot w.1.2.1).zero
  have h2 := (basisCurve_frame hγ w.1).zero
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext <;> simp [writeMove, h1, h2]

/-- If `W'` is invertible and no gain is `0`, different moves have different velocities. -/
theorem eq_zero_of_writeVel [Nonempty d] {p : WriteParams d} (hγ : ∀ i, p.2.1 i ≠ 0)
    (hW : (of p.1.1).det ≠ 0) {w : WriteMove d} (h : writeVel p w = 0) : w = 0 := by
  simp only [writeVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff,
    Pi.zero_apply] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hs : w.1.1 = 0 := funext fun i => (mul_eq_zero.1 (h3 i)).resolve_left (hγ i)
  -- the rows of `W' K` add up to `0`
  have hv : w.2.1.1 = 0 := funext fun i => by
    have h5 : ∑ j, (of p.1.1 * w.1.2.1) i j = ((of p.1.1 * w.1.2.1) *ᵥ 1) i := by
      simp [mulVec, dotProduct]
    have h6 : w.1.2.1 *ᵥ 1 = 0 := w.1.2.2.2
    have h7 : ∑ j, ((of p.1.1 * w.1.2.1) i j + w.2.1.1 i) = 0 :=
      Finset.sum_eq_zero fun j _ => h1 i j
    rw [Finset.sum_add_distrib, h5, ← mulVec_mulVec, h6, mulVec_zero, Pi.zero_apply, zero_add,
      Finset.sum_const, Finset.card_univ, smul_eq_zero] at h7
    exact h7.resolve_left Fintype.card_ne_zero
  have hK : w.1.2.1 = 0 := by
    have h5 : of p.1.1 * w.1.2.1 = 0 := by
      ext i j
      simpa [hv] using h1 i j
    rw [← nonsing_inv_mul_cancel_left (A := of p.1.1) w.1.2.1 (isUnit_iff_ne_zero.2 hW), h5,
      Matrix.mul_zero]
  have hg : w.1 = 0 := Prod.ext hs (Subtype.ext hK)
  have hc : w.2.2 = 0 := funext fun i => by simpa [hg] using h4 i
  have hb : w.2.1.2 = 0 := by simpa [hK] using h2 (Classical.arbitrary d)
  exact Prod.ext hg (Prod.ext (Prod.ext hv hb) hc)

/-! ### The matrix that reads the state -/

/-- The moves of a matrix that reads a state: a change of basis and an offset of the state, and a
row `ρ`. -/
abbrev PartMove (d : Type) [Fintype d] : Type := StateMove d × (d → ℝ) × (d → ℝ)

/-- **The new matrix** in place of `R`, which reads the state behind the block with the gains and
offsets `q = (γ, β)`, and the row that it adds. -/
noncomputable def partMove (q : (d → ℝ) × (d → ℝ)) (R : d → d → ℝ) (r : PartMove d) (t : ℝ) :
    (d → d → ℝ) × (d → ℝ) :=
  let R' : d → d → ℝ := fun i j =>
    (frameInv q.1 r.1 t * of R) i j + t * ((frameInv q.1 r.1 t *ᵥ q.1⁻¹) i * r.2.2 j)
  (R', t • ((q.2 ⬝ᵥ q.1⁻¹) • r.2.2 + r.2.1 ᵥ* of R'))

/-- The new matrix as a sum. -/
private theorem of_partMove (q : (d → ℝ) × (d → ℝ)) (R : d → d → ℝ) (r : PartMove d) (t : ℝ) :
    of (partMove q R r t).1 = frameInv q.1 r.1 t * of R
      + t • vecMulVec (frameInv q.1 r.1 t *ᵥ q.1⁻¹) r.2.2 := by
  ext i j
  simp [partMove, vecMulVec_apply]

/-- **The new matrix reads the state in the new basis** as before, apart from a row that does not
depend on the state. -/
theorem vecMul_partMove {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (R : d → d → ℝ)
    (r : PartMove d) (t : ℝ) {x : d → ℝ} (hx : r.2.2 = 0 ∨ x ⬝ᵥ q.1⁻¹ = q.2 ⬝ᵥ q.1⁻¹) :
    (x ᵥ* frame q.1 r.1 t + t • r.2.1) ᵥ* of (partMove q R r t).1
      = x ᵥ* of R + (partMove q R r t).2 := by
  have hA := (basisCurve_frame hγ r.1).mul_eq_one t
  have h2 : (x ᵥ* frame q.1 r.1 t) ᵥ* of (partMove q R r t).1
      = x ᵥ* of R + t • ((q.2 ⬝ᵥ q.1⁻¹) • r.2.2) := by
    rw [of_partMove, vecMul_vecMul, Matrix.mul_add, ← Matrix.mul_assoc, hA, Matrix.one_mul,
      Matrix.mul_smul, mul_vecMulVec, mulVec_mulVec, hA, one_mulVec, vecMul_add, vecMul_smul,
      vecMul_vecMulVec]
    rcases hx with hx | hx
    · simp [hx]
    · rw [hx]
  rw [add_vecMul, h2, smul_vecMul, add_assoc, ← smul_add]
  rfl

/-- The velocity of `partMove q R`. -/
noncomputable def partVel (q : (d → ℝ) × (d → ℝ)) (R : d → d → ℝ) :
    PartMove d →ₗ[ℝ] (d → d → ℝ) × (d → ℝ) where
  toFun r := (fun i j => (-frameVel q.1 r.1 * of R) i j + q.1⁻¹ i * r.2.2 j,
    (q.2 ⬝ᵥ q.1⁻¹) • r.2.2 + r.2.1 ᵥ* of R)
  map_add' r r' := by
    refine Prod.ext ?_ ?_ <;> funext <;> simp [Matrix.add_mul, add_vecMul] <;> ring
  map_smul' c r := by
    refine Prod.ext ?_ ?_ <;> funext <;> simp [smul_vecMul] <;> ring

/-- The function `t ↦ t f(t)` has the velocity `f 0`. -/
private theorem hasDerivAt_mul_self {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t => t * f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  simp [ht]

/-- The inverse of a frame is continuous at `0`. -/
private theorem continuousAt_frameInv {γ : d → ℝ} (hγ : ∀ i, γ i ≠ 0) (g : StateMove d) :
    ContinuousAt (frameInv γ g) 0 :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    ((basisCurve_frame hγ g).hasDerivAt' i j).continuousAt

/-- The velocity of `partMove`, where the row `ρ` can depend on `t`. -/
theorem hasDerivAt_partMove {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (R : d → d → ℝ)
    (g : StateMove d) (c : d → ℝ) {ρ : ℝ → d → ℝ} (hρ : ContinuousAt ρ 0) :
    HasDerivAt (fun t => partMove q R (g, c, ρ t) t) (partVel q R (g, c, ρ 0)) 0 := by
  have hF := continuousAt_frameInv hγ g
  have hρ' : ∀ j, ContinuousAt (fun t => ρ t j) 0 := continuousAt_pi.1 hρ
  have hu : ∀ i, ContinuousAt (fun t => (frameInv q.1 g t *ᵥ q.1⁻¹) i) 0 := continuousAt_pi.1
    ((continuous_id.matrix_mulVec continuous_const).continuousAt.comp hF)
  have h0 := (basisCurve_frame hγ g).zero'
  have h1 : HasDerivAt (fun t => (partMove q R (g, c, ρ t) t).1)
      (partVel q R (g, c, ρ 0)).1 0 := by
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    have h2 := (hasDerivAt_mul_self ((hu i).mul (hρ' j))).congr_deriv
      (g' := q.1⁻¹ i * ρ 0 j) (by simp [h0])
    exact (hasDerivAt_mul_left (basisCurve_frame hγ g).hasDerivAt' (of R) i j).add h2
  refine h1.prodMk (hasDerivAt_pi.2 fun j => ?_)
  have h3 : ContinuousAt (fun t => c ᵥ* of (partMove q R (g, c, ρ t) t).1) 0 :=
    (continuous_const.matrix_vecMul continuous_id).continuousAt.comp h1.continuousAt
  have h4 := hasDerivAt_mul_self ((hρ' j).const_mul (q.2 ⬝ᵥ q.1⁻¹) |>.add
    (continuousAt_pi.1 h3 j))
  refine h4.congr_deriv ?_
  have h5 : (partMove q R (g, c, ρ 0) 0).1 = R := by
    funext i j
    simp [partMove, h0]
  simp [h5]

/-- The moves start at the matrix `R`, and add nothing to what it reads. -/
theorem partMove_zero {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (R : d → d → ℝ)
    (r : PartMove d) : partMove q R r 0 = (R, 0) := by
  have h0 := (basisCurve_frame hγ r.1).zero'
  refine Prod.ext ?_ ?_
  · funext i j
    simp [partMove, h0]
  · simp [partMove]

/-! ### A matrix that reads a sum -/

/-- The row `ρ` for which the offset `t c` of every summand changes nothing. -/
noncomputable def sumRow (q : (d → ℝ) × (d → ℝ)) (R : d → d → ℝ) (r : StateMove d × (d → ℝ))
    (t : ℝ) : d → ℝ :=
  -(q.2 ⬝ᵥ q.1⁻¹ + t * ((r.2 ᵥ* frameInv q.1 r.1 t) ⬝ᵥ q.1⁻¹))⁻¹ •
    (r.2 ᵥ* (frameInv q.1 r.1 t * of R))

/-- The number in the denominator is continuous, and not `0` for small `t`. -/
private theorem continuousAt_sumRow_denominator {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0)
    (r : StateMove d × (d → ℝ)) : ContinuousAt (fun t : ℝ => q.2 ⬝ᵥ q.1⁻¹
      + t * ((r.2 ᵥ* frameInv q.1 r.1 t) ⬝ᵥ q.1⁻¹)) 0 :=
  continuousAt_const.add (continuousAt_id.mul (((continuous_const.matrix_vecMul
    continuous_id).dotProduct continuous_const).continuousAt.comp (continuousAt_frameInv hγ r.1)))

/-- **With this row the new matrix adds nothing** to what it reads, for small `t`. -/
theorem partMove_sumRow {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (hq : q.2 ⬝ᵥ q.1⁻¹ ≠ 0)
    (R : d → d → ℝ) (r : StateMove d × (d → ℝ)) :
    ∀ᶠ t in 𝓝 0, (partMove q R (r.1, r.2, sumRow q R r t) t).2 = 0 := by
  filter_upwards [(continuousAt_sumRow_denominator hγ r).eventually_ne (y := 0) (by simpa using hq)]
    with t ht
  change t • ((q.2 ⬝ᵥ q.1⁻¹) • sumRow q R r t + r.2 ᵥ* of (partMove q R (r.1, r.2, _) t).1) = 0
  have h1 : (q.2 ⬝ᵥ q.1⁻¹ + t * ((r.2 ᵥ* frameInv q.1 r.1 t) ⬝ᵥ q.1⁻¹)) • sumRow q R r t
      = -(r.2 ᵥ* (frameInv q.1 r.1 t * of R)) := by
    rw [sumRow, neg_smul, smul_neg, smul_inv_smul₀ ht]
  rw [of_partMove, vecMul_add, vecMul_smul, vecMul_vecMulVec, dotProduct_mulVec, smul_smul,
    add_left_comm, ← add_smul, h1, add_neg_cancel, smul_zero]

/-- The row `ρ` is continuous at `0`. -/
theorem continuousAt_sumRow {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (hq : q.2 ⬝ᵥ q.1⁻¹ ≠ 0)
    (R : d → d → ℝ) (r : StateMove d × (d → ℝ)) : ContinuousAt (sumRow q R r) 0 :=
  ((continuousAt_sumRow_denominator hγ r).inv₀ (by simpa using hq)).neg.smul
    ((continuous_const.matrix_vecMul (continuous_id.matrix_mul continuous_const)).continuousAt.comp
      (continuousAt_frameInv hγ r.1))

/-- **The new matrix** in place of `R`, if it reads sums over a varying number of rows. -/
noncomputable def sumMove (q : (d → ℝ) × (d → ℝ)) (R : d → d → ℝ) (r : StateMove d × (d → ℝ))
    (t : ℝ) : (d → d → ℝ) × (d → ℝ) := partMove q R (r.1, r.2, sumRow q R r t) t

/-- **The new matrix reads a sum of states in the new basis** as before, for small `t`. -/
theorem sum_vecMul_sumMove {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (R : d → d → ℝ)
    (r : StateMove d × (d → ℝ)) {t : ℝ} (ht : (sumMove q R r t).2 = 0) {ι : Type*} (N : Finset ι)
    {x : ι → d → ℝ} (hx : ∀ i, x i ⬝ᵥ q.1⁻¹ = q.2 ⬝ᵥ q.1⁻¹) :
    (∑ i ∈ N, (x i ᵥ* frame q.1 r.1 t + t • r.2)) ᵥ* of (sumMove q R r t).1
      = (∑ i ∈ N, x i) ᵥ* of R := by
  rw [sum_vecMul, sum_vecMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := vecMul_partMove hγ R (r.1, r.2, sumRow q R r t) t (.inr (hx i))
  rw [sumMove] at ht ⊢
  rwa [ht, add_zero] at h

/-- The velocity of `sumMove q R`. -/
noncomputable def sumVel (q : (d → ℝ) × (d → ℝ)) (R : d → d → ℝ) :
    StateMove d × (d → ℝ) →ₗ[ℝ] (d → d → ℝ) × (d → ℝ) :=
  partVel q R ∘ₗ .prod (.fst ℝ _ _) (.prod (.snd ℝ _ _)
    (-(q.2 ⬝ᵥ q.1⁻¹)⁻¹ • (of R).vecMulLinear ∘ₗ .snd ℝ _ _))

/-- The velocity of `sumMove`. -/
theorem hasDerivAt_sumMove {q : (d → ℝ) × (d → ℝ)} (hγ : ∀ i, q.1 i ≠ 0) (hq : q.2 ⬝ᵥ q.1⁻¹ ≠ 0)
    (R : d → d → ℝ) (r : StateMove d × (d → ℝ)) :
    HasDerivAt (sumMove q R r) (sumVel q R r) 0 := by
  refine (hasDerivAt_partMove hγ R r.1 r.2 (continuousAt_sumRow hγ hq R r)).congr_deriv ?_
  have h : sumRow q R r 0 = -(q.2 ⬝ᵥ q.1⁻¹)⁻¹ • (r.2 ᵥ* of R) := by
    simp [sumRow, (basisCurve_frame hγ r.1).zero']
  rw [h]
  rfl

end GraphNets
