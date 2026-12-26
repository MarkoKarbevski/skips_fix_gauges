import HyperLatent.Networks.Families
import SkipsLean.Generic.AnalyticZeroSet

/-!
# The connections of static hyper-connections as a map to connection matrices

Paper, Appendix C.4, proof of Theorem 4: "By Theorem 3, almost all `𝔭` give a family
`C_kj = a'_k b'_j` with `b'_0 = κ 𝟏`, `κ ≠ 0`, and `a'_{L+1} = 𝟏^⊤`. All these families occur […].
By Sard's theorem and analyticity, the image of `DC(𝔭)` is therefore the tangent space of `𝒞_n` for
almost all `𝔭`." "Now let every
`A_ℓ` be doubly stochastic […]. So by Lemma 8 the image of the derivative of `C` is, at almost all
parameters, the tangent space of `𝒞_n ∩ {C_{L+1,0} = n}`, of dimension `dim 𝒞_n - 1`." The
rescalings `C_kj ↦ λ_j C_kj / λ'_k` are "tangent to `𝒞_n`, since rescaling the rows and columns
keeps the rank."

* `ae_rank_staticConnFamily`: the rank of the derivative of `𝔭 ↦ C` is `dim 𝒞_n`, and its range
  contains the directions of the rescalings.
* `DSConn n L`: the connections with mixing matrices `A_ℓ = 𝟏𝟏^⊤/n + X_ℓ`, where the rows and the
  columns of `X_ℓ` add up to zero. They contain all doubly stochastic matrices `A_ℓ`; those with
  positive entries, `a_ℓ ∈ (0, 1)^n` and `b_ℓ ∈ (0, 2)^n` are an open subset.
* `ae_rank_dsConnFamily`: the same for them; the rank is smaller by one.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {n L : ℕ}

/-- The direction `Ċ_kj = (μ_j - μ'_k) C_kj` of the rescalings of the family `C`: column `j` grows
at the rate `μ_j`, row `k` shrinks at the rate `μ'_k`. -/
def rescaleDir (C : ConnIdx L → ℝ) (μ μ' : Fin (L + 1) → ℝ) : ConnIdx L → ℝ :=
  fun q => (μ q.1.2 - μ' q.1.1) * C q

/-- The products of the mixing matrices, one factor at a time. -/
private theorem mixing_succ_srk (A : Fin L → Matrix (Fin n) (Fin n) ℝ) {j : Fin (L + 1)}
    {ℓ : Fin L} (h : j ≤ ℓ.castSucc) : mixing A j ℓ.succ = A ℓ * mixing A j ℓ.castSucc := by
  simp only [mixing, Fin.induction_succ, ite_eq_left h]

/-- The empty products are `1`. -/
private theorem mixing_of_le_srk (A : Fin L → Matrix (Fin n) (Fin n) ℝ) {j k : Fin (L + 1)}
    (h : k ≤ j) : mixing A j k = 1 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    simp only [mixing, Fin.induction_succ,
      ite_eq_right (not_le.2 (lt_of_lt_of_le ℓ.castSucc_lt_succ h))]

/-- Two products in a row: `(A_k ⋯ A_{j+1}) (A_j ⋯ A_1) = A_k ⋯ A_1`. -/
private theorem mixing_mul_srk (A : Fin L → Matrix (Fin n) (Fin n) ℝ) {j k : Fin (L + 1)}
    (h : j ≤ k) : mixing A j k * mixing A 0 j = mixing A 0 k := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl : j = 0 := Fin.le_zero_iff.1 h
    exact Matrix.one_mul _
  | succ ℓ ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [mixing_of_le_srk A le_rfl, Matrix.one_mul]
    · have h' : j ≤ ℓ.castSucc := Fin.le_castSucc_iff.2 h
      rw [mixing_succ_srk A h', mixing_succ_srk A (Fin.zero_le _), Matrix.mul_assoc, ih h']

/-- The products of invertible matrices are invertible. -/
private theorem isUnit_mixing_srk {A : Fin L → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ ℓ, IsUnit (A ℓ).det) (k : Fin (L + 1)) : IsUnit (mixing A 0 k).det := by
  induction k using Fin.induction with
  | zero =>
    show IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det
    rw [Matrix.det_one]
    exact isUnit_one
  | succ ℓ ih =>
    rw [mixing_succ_srk A (Fin.zero_le _), Matrix.det_mul]
    exact (hA ℓ).mul ih

/-- The entries of the products are polynomials in the entries of the mixing matrices. -/
private theorem contDiff_mixing_srk (j k : Fin (L + 1)) (r s : Fin n) :
    ContDiff ℝ ⊤ fun A : Fin L → Fin n → Fin n → ℝ =>
      mixing (fun ℓ => Matrix.of (A ℓ)) j k r s := by
  induction k using Fin.induction generalizing r with
  | zero => exact contDiff_const
  | succ ℓ ih =>
    by_cases h : j ≤ ℓ.castSucc
    · simp only [mixing_succ_srk _ h, Matrix.mul_apply, Matrix.of_apply]
      fun_prop
    · simp only [mixing_of_le_srk _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))]
      exact contDiff_const

/-- The connection family is a polynomial in the connections. -/
private theorem contDiff_staticConnFamily_srk :
    ContDiff ℝ ⊤ (staticConnFamily (n := n) (L := L)) := by
  refine contDiff_pi.2 fun q => ?_
  have h : ∀ r s, ContDiff ℝ ⊤ fun c : StaticConn n L => mixing c.2.1 q.1.2 q.1.1 r s :=
    fun r s => (contDiff_mixing_srk q.1.2 q.1.1 r s).comp (contDiff_fst.comp contDiff_snd)
  have ha : ∀ r, ContDiff ℝ ⊤ fun c : StaticConn n L => readRows c.1 q.1.1 r := by
    intro r
    refine Fin.lastCases ?_ (fun ℓ => ?_) q.1.1
    · simp only [readRows, Fin.snoc_last]
      exact contDiff_const
    · simp only [readRows, Fin.snoc_castSucc]
      fun_prop
  have hb : ∀ s, ContDiff ℝ ⊤ fun c : StaticConn n L => writeCols c.2.2 q.1.2 s := by
    intro s
    refine Fin.cases ?_ (fun ℓ => ?_) q.1.2
    · simp only [writeCols, Fin.cons_zero]
      exact contDiff_const
    · simp only [writeCols, Fin.cons_succ]
      fun_prop
  show ContDiff ℝ ⊤ fun c : StaticConn n L =>
    ∑ r, readRows c.1 q.1.1 r * ∑ s, mixing c.2.1 q.1.2 q.1.1 r s * writeCols c.2.2 q.1.2 s
  exact ContDiff.sum fun r _ => (ha r).mul (ContDiff.sum fun s _ => (h r s).mul (hb s))

/-- The connection family is analytic in the connections. -/
theorem analyticOnNhd_staticConnFamily :
    AnalyticOnNhd ℝ (staticConnFamily (n := n) (L := L)) Set.univ :=
  contDiff_staticConnFamily_srk.analyticOnNhd

/-- The entries of the inverse of an analytic family of invertible matrices are differentiable. -/
private theorem differentiableAt_inv_srk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ r s, ContDiff ℝ ⊤ fun x => M x r s) {x : X}
    (hx : IsUnit (M x).det) (r s : Fin n) : DifferentiableAt ℝ (fun y => (M y)⁻¹ r s) x := by
  have hdet : ∀ N : X → Matrix (Fin n) (Fin n) ℝ, (∀ r s, ContDiff ℝ ⊤ fun x => N x r s) →
      ContDiff ℝ ⊤ fun x => (N x).det := by
    intro N hN
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hN _ _)
  have hadj : ContDiff ℝ ⊤ fun y => (M y).adjugate r s := by
    simp only [Matrix.adjugate_apply]
    refine hdet _ fun i j => ?_
    by_cases hi : i = s
    · subst hi
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simp only [Matrix.updateRow_ne hi]
      exact hM i j
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (((hdet M hM).differentiable (by simp)).differentiableAt.fun_inv hx.ne_zero).fun_mul
    ((hadj.differentiable (by simp)).differentiableAt)

/-- The rows `a_k A_{k-1} ⋯ A_1` and the columns `(A_{j-1} ⋯ A_1)⁻¹ b_j`: the hidden state `ℓ` in
the basis of the first one, as in Theorem 3. -/
private noncomputable def gauge_srk (c : StaticConn n L) :
    (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ) :=
  (fun k => readRows c.1 k ᵥ* mixing c.2.1 0 k,
    fun j => (mixing c.2.1 0 j)⁻¹ *ᵥ writeCols c.2.2 j)

/-- **Theorem 3 for the families:** with invertible mixing matrices, `C_kj = a'_k b'_j`. -/
private theorem staticConnFamily_eq_srk {c : StaticConn n L} (hc : ∀ ℓ, IsUnit (c.2.1 ℓ).det) :
    staticConnFamily c = connFamily (gauge_srk c) := by
  funext q
  show readRows c.1 q.1.1 ⬝ᵥ (mixing c.2.1 q.1.2 q.1.1 *ᵥ writeCols c.2.2 q.1.2)
    = (readRows c.1 q.1.1 ᵥ* mixing c.2.1 0 q.1.1)
      ⬝ᵥ ((mixing c.2.1 0 q.1.2)⁻¹ *ᵥ writeCols c.2.2 q.1.2)
  rw [← mixing_mul_srk c.2.1 q.2, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_mixing_srk hc _), Matrix.mul_one]

/-- The rows and columns depend differentiably on the connections. -/
private theorem differentiableAt_gauge_srk {c : StaticConn n L} (hc : ∀ ℓ, IsUnit (c.2.1 ℓ).det) :
    DifferentiableAt ℝ gauge_srk c := by
  have hmix : ∀ k r s, ContDiff ℝ ⊤ fun c : StaticConn n L => mixing c.2.1 0 k r s :=
    fun k r s => (contDiff_mixing_srk 0 k r s).comp (contDiff_fst.comp contDiff_snd)
  refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun k => differentiableAt_pi.2 fun s => ?_)
    (differentiableAt_pi.2 fun j => differentiableAt_pi.2 fun r => ?_)
  · have ha : ∀ r, Differentiable ℝ fun c : StaticConn n L => readRows c.1 k r := by
      intro r
      refine Fin.lastCases ?_ (fun ℓ => ?_) k
      · simp only [readRows, Fin.snoc_last]
        exact differentiable_const _
      · simp only [readRows, Fin.snoc_castSucc]
        fun_prop
    show DifferentiableAt ℝ (fun c : StaticConn n L =>
      ∑ r, readRows c.1 k r * mixing c.2.1 0 k r s) c
    exact DifferentiableAt.fun_sum fun r _ => (ha r).differentiableAt.fun_mul
      ((hmix k r s).differentiable (by simp)).differentiableAt
  · have hb : ∀ s, Differentiable ℝ fun c : StaticConn n L => writeCols c.2.2 j s := by
      intro s
      refine Fin.cases ?_ (fun ℓ => ?_) j
      · simp only [writeCols, Fin.cons_zero]
        exact differentiable_const _
      · simp only [writeCols, Fin.cons_succ]
        fun_prop
    show DifferentiableAt ℝ (fun c : StaticConn n L =>
      ∑ s, (mixing c.2.1 0 j)⁻¹ r s * writeCols c.2.2 j s) c
    exact DifferentiableAt.fun_sum fun s _ =>
      (differentiableAt_inv_srk (hmix j) (isUnit_mixing_srk hc j) r s).fun_mul
        (hb s).differentiableAt

/-- Near connections with invertible mixing matrices, the mixing matrices are invertible. -/
private theorem eventually_isUnit_srk {c : StaticConn n L} (hc : ∀ ℓ, IsUnit (c.2.1 ℓ).det) :
    ∀ᶠ c' in nhds c, ∀ ℓ, IsUnit (c'.2.1 ℓ).det := by
  refine Filter.eventually_all.2 fun ℓ => ?_
  have h : Continuous fun c' : StaticConn n L => (c'.2.1 ℓ).det :=
    Continuous.matrix_det (by fun_prop)
  exact (h.continuousAt.eventually_ne (hc ℓ).ne_zero).mono fun c' h => isUnit_iff_ne_zero.2 h

/-- With invertible mixing matrices, the range of the derivative of `𝔭 ↦ C` lies in that of
`(a, b) ↦ C` at the rows and columns of Theorem 3. -/
private theorem range_static_le_srk {c : StaticConn n L} (hc : ∀ ℓ, IsUnit (c.2.1 ℓ).det) :
    LinearMap.range (fderiv ℝ staticConnFamily c).toLinearMap
      ≤ LinearMap.range (fderiv ℝ connFamily (gauge_srk c)).toLinearMap := by
  have h1 : staticConnFamily =ᶠ[nhds c] connFamily ∘ gauge_srk :=
    (eventually_isUnit_srk hc).mono fun c' h => staticConnFamily_eq_srk h
  have h2 : Differentiable ℝ (connFamily (n := n) (L := L)) := by
    unfold connFamily dotProduct
    fun_prop
  have h3 := ((h2 (gauge_srk c)).hasFDerivAt.comp c
    (differentiableAt_gauge_srk hc).hasFDerivAt).congr_of_eventuallyEq h1
  rintro _ ⟨v, rfl⟩
  exact ⟨fderiv ℝ gauge_srk c v, (DFunLike.congr_fun h3.fderiv v).symm⟩

/-! ### The good point `A_ℓ = 1` -/

/-- With `A_ℓ = r I` the products are powers of `r`. -/
private theorem mixing_smul_one_srk (r : ℝ) (k : Fin (L + 1)) :
    mixing (fun _ : Fin L => r • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 k = r ^ k.val • 1 := by
  induction k using Fin.induction with
  | zero => rw [Fin.val_zero, pow_zero, one_smul]; rfl
  | succ ℓ ih =>
    rw [mixing_succ_srk _ (Fin.zero_le _), ih, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      Fin.val_succ, Fin.val_castSucc, pow_succ']

/-- With `A_ℓ = 1` all products are `1`. -/
private theorem mixing_one_srk (j k : Fin (L + 1)) :
    mixing (fun _ : Fin L => (1 : Matrix (Fin n) (Fin n) ℝ)) j k = 1 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    by_cases h : j ≤ ℓ.castSucc
    · rw [mixing_succ_srk _ h, ih, Matrix.one_mul]
    · exact mixing_of_le_srk _ (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))

/-- With `A_ℓ = 1` the family is `C_kj = a_k b_j`. -/
theorem staticConnFamily_one (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    staticConnFamily ((p.1, fun _ => 1, p.2) : StaticConn n L) = connFamilyEnds p := by
  funext q
  show readRows p.1 q.1.1 ⬝ᵥ (mixing (fun _ => 1) q.1.2 q.1.1 *ᵥ writeCols p.2 q.1.2) = _
  rw [mixing_one_srk, Matrix.one_mulVec]
  rfl

/-- The range at the good point contains the range with the ends `𝟏`. -/
private theorem range_ends_le_srk (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap
      ≤ LinearMap.range (fderiv ℝ staticConnFamily
          ((p.1, fun _ => 1, p.2) : StaticConn n L)).toLinearMap := by
  have h1 : Differentiable ℝ (fun p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ) =>
      ((p.1, fun _ => 1, p.2) : StaticConn n L)) :=
    differentiable_fst.prodMk ((differentiable_const _).prodMk differentiable_snd)
  have h2 := ((analyticOnNhd_staticConnFamily (n := n) (L := L)
    (p.1, fun _ => 1, p.2) (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp p (h1 p).hasFDerivAt
  have h3 := h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => (staticConnFamily_one p).symm)
  rintro _ ⟨v, rfl⟩
  exact ⟨_, (DFunLike.congr_fun h3.fderiv v).symm⟩

/-- At the good point, scaling the mixing matrices moves the corner `C_{L+1,0}`. -/
private theorem exists_corner_ne_srk (hn : 0 < n) (hL : 0 < L)
    (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    ∃ Cd ∈ LinearMap.range (fderiv ℝ staticConnFamily
      ((p.1, fun _ => 1, p.2) : StaticConn n L)).toLinearMap, Cd (cornerIdx L) ≠ 0 := by
  -- the line `A_ℓ = (1 + t) I`
  let γ : ℝ → StaticConn n L := fun t => (p.1, fun _ => (1 + t) • 1, p.2)
  have hγ : HasDerivAt γ ((0, fun _ => 1, 0) : StaticConn n L) 0 := by
    refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk (hasDerivAt_pi.2 fun ℓ => ?_)
      (hasDerivAt_const _ _))
    have h := ((hasDerivAt_id' (0 : ℝ)).const_add 1).smul_const
      (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [one_smul] at h
    exact h
  have h0 : γ 0 = (p.1, fun _ => 1, p.2) := by
    simp only [γ, add_zero, one_smul]
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (analyticOnNhd_staticConnFamily (n := n)
    (L := L) (p.1, fun _ => 1, p.2) (Set.mem_univ _)).differentiableAt.hasFDerivAt hγ h0.symm
  refine ⟨_, ⟨(0, fun _ => 1, 0), rfl⟩, ?_⟩
  -- the corner is `n (1 + t)^L`
  have h2 := hasDerivAt_pi.1 h1 (cornerIdx L)
  have h3 : (fun t => (staticConnFamily ∘ γ) t (cornerIdx L))
      = fun t : ℝ => (1 + t) ^ L * (n : ℝ) := by
    funext t
    show readRows p.1 (Fin.last L)
      ⬝ᵥ (mixing (fun _ => (1 + t) • 1) 0 (Fin.last L) *ᵥ (1 : Fin n → ℝ)) = _
    rw [mixing_smul_one_srk, Matrix.smul_mulVec, Matrix.one_mulVec, readRows, Fin.snoc_last,
      dotProduct_smul, one_dotProduct_one, Fintype.card_fin, Fin.val_last, smul_eq_mul]
  have h4 : HasDerivAt (fun t : ℝ => (1 + t) ^ L * (n : ℝ)) (L * n) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_pow L).mul_const (n : ℝ)
    refine h.congr_deriv ?_
    simp
  have h5 := h2.unique (h3 ▸ h4)
  intro h
  have h6 : (L : ℝ) * n = 0 := h5.symm.trans h
  exact (mul_ne_zero (Nat.cast_ne_zero.2 hL.ne') (Nat.cast_ne_zero.2 hn.ne')) h6

/-! ### Almost all connections -/

/-- The space of the connections carries its Borel sets: as a space of families of numbers, a matrix
space is `Fin n → Fin n → ℝ`. -/
theorem borelSpace_staticConn (n L : ℕ) : BorelSpace (StaticConn n L) :=
  inferInstanceAs (BorelSpace
    ((Fin L → Fin n → ℝ) × (Fin L → Fin n → Fin n → ℝ) × (Fin L → Fin n → ℝ)))

/-- The generic rank, with the instances of the space as explicit arguments: the topology of a space
of matrices comes by two paths, which agree only by unfolding. -/
private theorem ae_rank_ge_srk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (hB : BorelSpace E) (μ : Measure E)
    (hμ : μ.IsAddHaarMeasure) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → F} (hG : AnalyticOnNhd ℝ G Set.univ) (x₀ : E) :
    ∀ᵐ x ∂μ, Module.finrank ℝ (LinearMap.range (fderiv ℝ G x₀).toLinearMap)
      ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ G x).toLinearMap) :=
  Skips.ae_finrank_range_fderiv_ge_of_isPreconnected μ isOpen_univ isPreconnected_univ
    (by rw [Set.compl_univ, measure_empty]) hG (Set.mem_univ x₀)

/-- A generic property holds almost everywhere, with the instances as explicit arguments. -/
private theorem ae_of_generically_srk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (hB : BorelSpace E) (μ : Measure E)
    (hμ : μ.IsAddHaarMeasure) {P : E → Prop} (hP : Generically P) : ∀ᵐ x ∂μ, P x := hP.ae μ

/-- Generic mixing matrices are invertible. -/
private theorem generically_isUnit_srk :
    Generically fun c : StaticConn n L => ∀ ℓ, IsUnit (c.2.1 ℓ).det := by
  refine Generically.all fun ℓ => ?_
  refine ⟨fun c => (c.2.1 ℓ).det, ContDiff.analyticOnNhd ?_, ⟨(0, fun _ => 1, 0), ?_⟩,
    fun c h => isUnit_iff_ne_zero.2 h⟩
  · simp only [Matrix.det_apply']
    fun_prop
  · show (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero

/-- Every rescaling of the family `C_kj = a_k b_j` is a direction of the rows and columns:
`ȧ_k = -μ'_k a_k`, `ḃ_j = μ_j b_j`. -/
private theorem rescaleDir_mem_srk (p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ))
    (ρ ρ' : Fin (L + 1) → ℝ) : rescaleDir (connFamily p) ρ ρ'
      ∈ LinearMap.range (fderiv ℝ connFamily p).toLinearMap := by
  have h2 : Differentiable ℝ (connFamily (n := n) (L := L)) := by
    unfold connFamily dotProduct
    fun_prop
  let γ : ℝ → (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ) := fun t =>
    (fun k => (1 + t * -ρ' k) • p.1 k, fun j => (1 + t * ρ j) • p.2 j)
  let η : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ) :=
    (fun k => -ρ' k • p.1 k, fun j => ρ j • p.2 j)
  have hlin : ∀ s : ℝ, HasDerivAt (fun t : ℝ => 1 + t * s) s 0 := fun s => by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const s).const_add 1
  have hγ : HasDerivAt γ η 0 :=
    (hasDerivAt_pi.2 fun k => (hlin _).smul_const _).prodMk
      (hasDerivAt_pi.2 fun j => (hlin _).smul_const _)
  have h0 : γ 0 = p := by
    simp only [γ, zero_mul, add_zero, one_smul]
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (h2 p).hasFDerivAt hγ h0.symm
  refine ⟨η, h1.unique (hasDerivAt_pi.2 fun q => ?_)⟩
  have h3 : (fun t => (connFamily ∘ γ) t q)
      = fun t : ℝ => (1 + t * -ρ' q.1.1) * (1 + t * ρ q.1.2) * connFamily p q := by
    funext t
    show ((1 + t * -ρ' q.1.1) • p.1 q.1.1) ⬝ᵥ ((1 + t * ρ q.1.2) • p.2 q.1.2) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl
  rw [h3]
  refine (((hlin (-ρ' q.1.1)).fun_mul (hlin (ρ q.1.2))).mul_const (connFamily p q)).congr_deriv ?_
  show (_ : ℝ) = (ρ q.1.2 - ρ' q.1.1) * connFamily p q
  ring

/-- **The connections of static hyper-connections reach the tangent space of `𝒞_n`:** for almost all
connections, the derivative of `𝔭 ↦ C` has the rank `dim 𝒞_n`, and its range contains the rescalings
of the rows and columns of `C`. -/
theorem ae_rank_staticConnFamily (hn : 0 < n) (hL : 0 < L) (μ : Measure (StaticConn n L))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ c ∂μ, Module.finrank ℝ (LinearMap.range (fderiv ℝ staticConnFamily c).toLinearMap)
        = connDim n L
      ∧ ∀ ρ ρ' : Fin (L + 1) → ℝ, rescaleDir (staticConnFamily c) ρ ρ'
          ∈ LinearMap.range (fderiv ℝ staticConnFamily c).toLinearMap := by
  -- a good point `(a, 1, b)`: the rank is at least `(dim 𝒞_n - 1) + 1`
  obtain ⟨p, hp⟩ := (ae_rank_connFamilyEnds n L hn Measure.addHaar).exists
  have hlow : connDim n L ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ staticConnFamily
      ((p.1, fun _ => 1, p.2) : StaticConn n L)).toLinearMap) := by
    rw [← hp]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (range_ends_le_srk p) ?_)
    intro h
    obtain ⟨Cd, hCd, hne⟩ := exists_corner_ne_srk hn hL p
    rw [← h] at hCd
    exact hne ((range_fderiv_connFamilyEnds n L hn p Cd).1 hCd).2
  filter_upwards [ae_rank_ge_srk (borelSpace_staticConn n L) μ ‹_› analyticOnNhd_staticConnFamily
      ((p.1, fun _ => 1, p.2) : StaticConn n L),
    ae_of_generically_srk (borelSpace_staticConn n L) μ ‹_› generically_isUnit_srk] with c hc hinv
  -- the upper bound: both ranges have the same dimension, so they are equal
  have hle := range_static_le_srk hinv
  have hup := rank_connFamily_le n L (gauge_srk c)
  have h1 := Submodule.finrank_mono hle
  have h2 := hlow.trans hc
  have heq := Submodule.eq_of_le_of_finrank_le hle (hup.trans h2)
  refine ⟨le_antisymm (h1.trans hup) h2, fun ρ ρ' => ?_⟩
  rw [heq, staticConnFamily_eq_srk hinv]
  exact rescaleDir_mem_srk _ ρ ρ'

/-- The matrices whose rows and columns add up to zero, the directions of the doubly stochastic
matrices. -/
def zeroSums (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | X *ᵥ 1 = 0 ∧ 1 ᵥ* X = 0}
  zero_mem' := ⟨Matrix.zero_mulVec _, Matrix.vecMul_zero _⟩
  add_mem' := by
    rintro X Y ⟨h, h'⟩ ⟨k, k'⟩
    exact ⟨by rw [Matrix.add_mulVec, h, k, add_zero], by rw [Matrix.vecMul_add, h', k', add_zero]⟩
  smul_mem' := by
    rintro c X ⟨h, h'⟩
    exact ⟨by rw [Matrix.smul_mulVec, h, smul_zero], by rw [Matrix.vecMul_smul, h', smul_zero]⟩

/-- **Connections with mixing matrices whose rows and columns add up to `1`:** the read weights, the
matrices `X_ℓ = A_ℓ - 𝟏𝟏^⊤/n`, and the write weights. -/
abbrev DSConn (n L : ℕ) : Type :=
  (Fin L → Fin n → ℝ) × (Fin L → zeroSums n) × (Fin L → Fin n → ℝ)

/-- The connections `(a, 𝟏𝟏^⊤/n + X, b)`. -/
noncomputable def dsToStatic (c : DSConn n L) : StaticConn n L :=
  (c.1, fun ℓ => (Matrix.of fun _ _ => (n : ℝ)⁻¹) + (c.2.1 ℓ : Matrix (Fin n) (Fin n) ℝ), c.2.2)

/-- The connection family of such connections. -/
noncomputable def dsConnFamily (c : DSConn n L) : ConnIdx L → ℝ := staticConnFamily (dsToStatic c)

/-! ### Mixing matrices whose rows and columns add up to `1` -/

/-- The connections `(a, 𝟏𝟏^⊤/n + X, b)` are polynomials in `(a, X, b)`. -/
private theorem contDiff_dsToStatic_srk : ContDiff ℝ ⊤ (dsToStatic (n := n) (L := L)) := by
  have h : ∀ ℓ : Fin L, ContDiff ℝ ⊤ fun c : DSConn n L =>
      (c.2.1 ℓ : Matrix (Fin n) (Fin n) ℝ) := fun ℓ =>
    ((zeroSums n).subtypeL.contDiff).comp (by fun_prop : ContDiff ℝ ⊤ fun c : DSConn n L => c.2.1 ℓ)
  exact contDiff_fst.prodMk ((contDiff_pi.2 fun ℓ => contDiff_const.add (h ℓ)).prodMk
    (contDiff_snd.comp contDiff_snd))

/-- The connection family is analytic in the connections `(a, X, b)`. -/
theorem analyticOnNhd_dsConnFamily : AnalyticOnNhd ℝ (dsConnFamily (n := n) (L := L)) Set.univ :=
  (contDiff_staticConnFamily_srk.comp
    (contDiff_dsToStatic_srk (n := n) (L := L))).analyticOnNhd

/-- The rows of the matrices `𝟏𝟏^⊤/n + X` add up to `1`. -/
theorem dsToStatic_mulVec_one (hn : 0 < n) (c : DSConn n L) (ℓ : Fin L) :
    (dsToStatic c).2.1 ℓ *ᵥ 1 = 1 := by
  show ((Matrix.of fun _ _ => (n : ℝ)⁻¹) + (c.2.1 ℓ : Matrix (Fin n) (Fin n) ℝ)) *ᵥ 1 = 1
  rw [Matrix.add_mulVec, (c.2.1 ℓ).2.1, add_zero]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')

/-- The columns of the matrices `𝟏𝟏^⊤/n + X` add up to `1`. -/
theorem one_vecMul_dsToStatic (hn : 0 < n) (c : DSConn n L) (ℓ : Fin L) :
    1 ᵥ* (dsToStatic c).2.1 ℓ = 1 := by
  show 1 ᵥ* ((Matrix.of fun _ _ => (n : ℝ)⁻¹) + (c.2.1 ℓ : Matrix (Fin n) (Fin n) ℝ)) = 1
  rw [Matrix.vecMul_add, (c.2.1 ℓ).2.2, add_zero]
  funext i
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.one_apply, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')

/-- The products of matrices whose rows add up to `1` have rows that add up to `1`. -/
private theorem mixing_mulVec_one_srk {A : Fin L → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ ℓ, A ℓ *ᵥ 1 = 1) (k : Fin (L + 1)) : mixing A 0 k *ᵥ 1 = 1 := by
  induction k using Fin.induction with
  | zero => exact Matrix.one_mulVec _
  | succ ℓ ih => rw [mixing_succ_srk A (Fin.zero_le _), ← Matrix.mulVec_mulVec, ih, hA]

/-- **The corner `C_{L+1,0} = 𝟏^⊤ A_L ⋯ A_1 𝟏` is `n`** for such mixing matrices. -/
theorem dsConnFamily_corner (hn : 0 < n) (c : DSConn n L) : dsConnFamily c (cornerIdx L) = n := by
  show readRows (dsToStatic c).1 (Fin.last L)
    ⬝ᵥ (mixing (dsToStatic c).2.1 0 (Fin.last L) *ᵥ (1 : Fin n → ℝ)) = _
  rw [mixing_mulVec_one_srk (dsToStatic_mulVec_one hn c), readRows, Fin.snoc_last,
    one_dotProduct_one, Fintype.card_fin]

/-- The corner does not move. -/
theorem fderiv_dsConnFamily_corner (hn : 0 < n) (c v : DSConn n L) :
    fderiv ℝ dsConnFamily c v (cornerIdx L) = 0 := by
  have h1 := hasFDerivAt_pi'.1 (analyticOnNhd_dsConnFamily (n := n) (L := L) c
    (Set.mem_univ _)).differentiableAt.hasFDerivAt (cornerIdx L)
  have h2 : HasFDerivAt (fun c : DSConn n L => dsConnFamily c (cornerIdx L))
      (0 : DSConn n L →L[ℝ] ℝ) c := by
    simp only [dsConnFamily_corner hn]
    exact hasFDerivAt_const _ _
  exact DFunLike.congr_fun (h1.unique h2) v

/-- The products of matrices whose columns add up to `1` have columns that add up to `1`. -/
private theorem one_vecMul_mixing_srk {A : Fin L → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ ℓ, 1 ᵥ* A ℓ = 1) (k : Fin (L + 1)) : 1 ᵥ* mixing A 0 k = 1 := by
  induction k using Fin.induction with
  | zero => exact Matrix.vecMul_one _
  | succ ℓ ih => rw [mixing_succ_srk A (Fin.zero_le _), ← Matrix.vecMul_vecMul, hA, ih]

/-- The rows and columns of Theorem 3 without the ends `𝟏^⊤` and `𝟏`. -/
private noncomputable def dsGauge_srk (c : DSConn n L) :
    (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ) :=
  (fun ℓ => (gauge_srk (dsToStatic c)).1 ℓ.castSucc, fun ℓ => (gauge_srk (dsToStatic c)).2 ℓ.succ)

/-- For the matrices `𝟏𝟏^⊤/n + X_ℓ`, the ends of the rows and columns of Theorem 3 are `𝟏^⊤` and
`𝟏`. -/
private theorem gauge_dsToStatic_srk (hn : 0 < n) (c : DSConn n L) :
    gauge_srk (dsToStatic c) = (readRows (dsGauge_srk c).1, writeCols (dsGauge_srk c).2) := by
  refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
  · show (gauge_srk (dsToStatic c)).1 k = readRows (dsGauge_srk c).1 k
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · have h1 : (gauge_srk (dsToStatic c)).1 (Fin.last L) = 1 := by
        show readRows (dsToStatic c).1 (Fin.last L) ᵥ* mixing (dsToStatic c).2.1 0 (Fin.last L) = _
        rw [readRows, Fin.snoc_last, one_vecMul_mixing_srk (one_vecMul_dsToStatic hn c)]
      rw [h1, readRows, Fin.snoc_last]
    · unfold readRows
      rw [Fin.snoc_castSucc]
      rfl
  · refine Fin.cases ?_ (fun ℓ => ?_) j
    · show (mixing (dsToStatic c).2.1 0 0)⁻¹ *ᵥ (1 : Fin n → ℝ) = 1
      show (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ (1 : Fin n → ℝ) = 1
      rw [inv_one, Matrix.one_mulVec]
    · rfl

/-- The range of the derivative with such mixing matrices lies in that with the ends `𝟏`. -/
private theorem range_ds_le_srk (hn : 0 < n) {c : DSConn n L}
    (hc : ∀ ℓ, IsUnit ((dsToStatic c).2.1 ℓ).det) :
    LinearMap.range (fderiv ℝ dsConnFamily c).toLinearMap
      ≤ LinearMap.range (fderiv ℝ connFamilyEnds (dsGauge_srk c)).toLinearMap := by
  have hs : DifferentiableAt ℝ (dsToStatic (n := n) (L := L)) c :=
    ((contDiff_dsToStatic_srk (n := n) (L := L)).differentiable (by simp)) c
  have h1 := ((analyticOnNhd_staticConnFamily (n := n) (L := L) (dsToStatic c)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp c hs.hasFDerivAt
  rintro _ ⟨v, rfl⟩
  have h2 : fderiv ℝ dsConnFamily c v
      = fderiv ℝ staticConnFamily (dsToStatic c) (fderiv ℝ dsToStatic c v) :=
    DFunLike.congr_fun h1.fderiv v
  refine (range_fderiv_connFamilyEnds n L hn _ _).2 ⟨?_, ?_⟩
  · -- the range for all connections
    rw [← gauge_dsToStatic_srk hn c]
    exact range_static_le_srk hc ⟨_, h2.symm⟩
  · exact fderiv_dsConnFamily_corner hn c v

/-- **The rank with the two ends fixed** is at most `dim 𝒞_n - 1` at all rows and columns: at almost
every point it is at least the rank at the given one. -/
private theorem rank_connFamilyEnds_le_srk (hn : 0 < n)
    (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap) + 1
      ≤ connDim n L := by
  have han : AnalyticOnNhd ℝ (connFamilyEnds (n := n) (L := L)) Set.univ := by
    have h1 : ContDiff ℝ ⊤ fun p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ) =>
        ((p.1, fun _ => 1, p.2) : StaticConn n L) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have h2 : ContDiff ℝ ⊤ (connFamilyEnds (n := n) (L := L)) := by
      have h3 := (contDiff_staticConnFamily_srk (n := n) (L := L)).comp h1
      rwa [show staticConnFamily ∘ _ = connFamilyEnds from
        funext fun p => staticConnFamily_one (L := L) p] at h3
    exact h2.analyticOnNhd
  obtain ⟨q, h1, h2⟩ := ((ae_rank_ge_srk inferInstance
    (Measure.addHaar : Measure ((Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ))) inferInstance
    han p).and (ae_rank_connFamilyEnds n L hn Measure.addHaar)).exists
  omega

/-- The matrix `X = 1 - 𝟏𝟏^⊤/n`, for which the mixing matrix is `1`. -/
noncomputable def idSums (hn : 0 < n) : zeroSums n :=
  ⟨1 - Matrix.of fun _ _ => (n : ℝ)⁻¹, by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    constructor
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (mul_inv_cancel₀ hn').symm
    · rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero]
      funext i
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.one_apply, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (mul_inv_cancel₀ hn').symm⟩

/-- The connections `(a, 1, b)` as connections of this kind. -/
theorem dsToStatic_idSums (hn : 0 < n) (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    dsToStatic ((p.1, fun _ => idSums hn, p.2) : DSConn n L) = (p.1, fun _ => 1, p.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun ℓ => ?_) rfl)
  exact add_sub_cancel _ _

/-- With `X_ℓ = 1 - 𝟏𝟏^⊤/n` the family is `C_kj = a_k b_j`. -/
theorem dsConnFamily_idSums (hn : 0 < n) (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    dsConnFamily ((p.1, fun _ => idSums hn, p.2) : DSConn n L) = connFamilyEnds p := by
  rw [← staticConnFamily_one, ← dsToStatic_idSums hn]
  rfl

/-- The space of these connections carries its Borel sets. -/
theorem borelSpace_dsConn (n L : ℕ) : BorelSpace (DSConn n L) := by
  have : BorelSpace (zeroSums n) :=
    inferInstanceAs (BorelSpace {X : Fin n → Fin n → ℝ // X ∈ (zeroSums n : Set (Matrix _ _ ℝ))})
  have : SecondCountableTopology (zeroSums n) := inferInstanceAs (SecondCountableTopology
    {X : Fin n → Fin n → ℝ // X ∈ (zeroSums n : Set (Matrix _ _ ℝ))})
  exact inferInstanceAs (BorelSpace
    ((Fin L → Fin n → ℝ) × (Fin L → zeroSums n) × (Fin L → Fin n → ℝ)))

/-- For generic `X_ℓ` the mixing matrices are invertible. -/
private theorem generically_isUnit_ds_srk (hn : 0 < n) :
    Generically fun c : DSConn n L => ∀ ℓ, IsUnit ((dsToStatic c).2.1 ℓ).det := by
  refine Generically.all fun ℓ => ?_
  have hdet : ContDiff ℝ ⊤ fun c : StaticConn n L => (c.2.1 ℓ).det := by
    simp only [Matrix.det_apply']
    fun_prop
  refine ⟨fun c => ((dsToStatic c).2.1 ℓ).det,
    (hdet.comp (contDiff_dsToStatic_srk (n := n) (L := L))).analyticOnNhd,
    ⟨(0, fun _ => idSums hn, 0), ?_⟩, fun c h => isUnit_iff_ne_zero.2 h⟩
  have h := dsToStatic_idSums (L := L) hn (0, 0)
  show ((dsToStatic ((0, fun _ => idSums hn, 0) : DSConn n L)).2.1 ℓ).det ≠ 0
  rw [h]
  show (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0
  rw [Matrix.det_one]
  exact one_ne_zero

/-- **Doubly stochastic mixing:** for almost all connections whose mixing matrices have rows and
columns that add up to `1`, the derivative of `𝔭 ↦ C` has the rank `dim 𝒞_n - 1`, and its range
contains the rescalings of the rows and columns of `C` that do not move `C_{L+1,0} = n`. -/
theorem ae_rank_dsConnFamily (hn : 0 < n) (μ : Measure (DSConn n L))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ c ∂μ, Module.finrank ℝ (LinearMap.range (fderiv ℝ dsConnFamily c).toLinearMap) + 1
        = connDim n L
      ∧ ∀ ρ ρ' : Fin (L + 1) → ℝ, ρ 0 = ρ' (Fin.last L) → rescaleDir (dsConnFamily c) ρ ρ'
          ∈ LinearMap.range (fderiv ℝ dsConnFamily c).toLinearMap := by
  -- a good point `(a, 1, b)`: the rank is at least `dim 𝒞_n - 1`
  obtain ⟨p, hp⟩ := (ae_rank_connFamilyEnds n L hn Measure.addHaar).exists
  have hlow : Module.finrank ℝ (LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap)
      ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ dsConnFamily
        ((p.1, fun _ => idSums hn, p.2) : DSConn n L)).toLinearMap) := by
    refine Submodule.finrank_mono ?_
    have h1 : Differentiable ℝ (fun p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ) =>
        ((p.1, fun _ => idSums hn, p.2) : DSConn n L)) :=
      differentiable_fst.prodMk ((differentiable_const _).prodMk differentiable_snd)
    have h2 := ((analyticOnNhd_dsConnFamily (n := n) (L := L) (p.1, fun _ => idSums hn, p.2)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp p (h1 p).hasFDerivAt
    have h3 := h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => (dsConnFamily_idSums hn p).symm)
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (DFunLike.congr_fun h3.fderiv v).symm⟩
  filter_upwards [ae_rank_ge_srk (borelSpace_dsConn n L) μ ‹_› analyticOnNhd_dsConnFamily
      ((p.1, fun _ => idSums hn, p.2) : DSConn n L),
    ae_of_generically_srk (borelSpace_dsConn n L) μ ‹_› (generically_isUnit_ds_srk hn)]
    with c hc hinv
  -- the upper bound: both ranges have the same dimension, so they are equal
  have hle := range_ds_le_srk hn hinv
  have hup := rank_connFamilyEnds_le_srk hn (dsGauge_srk c)
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap)
      ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ dsConnFamily c).toLinearMap) := hlow.trans hc
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨by omega, fun ρ ρ' h0 => ?_⟩
  -- the rescalings with `μ_0 = μ'_{L+1}` do not move the corner
  rw [heq]
  refine (range_fderiv_connFamilyEnds n L hn _ _).2 ⟨?_, ?_⟩
  · rw [← gauge_dsToStatic_srk hn c, dsConnFamily, staticConnFamily_eq_srk hinv]
    exact rescaleDir_mem_srk _ ρ ρ'
  · show (ρ 0 - ρ' (Fin.last L)) * _ = 0
    rw [h0, sub_self, zero_mul]

end HyperLatent
