import HyperLatent.Latent.DirectSymmetries
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import SkipsLean.Generic.AnalyticZeroSet
import SkipsLean.Symmetry.Reduction

/-!
# The normal form of latent attention (Proposition 1, last part)

Paper, Proposition 1: "For almost all weights they can turn the first `d_c` rows of `W_DKV`, the
first `d_c'` rows of `W_DQ` and the first `d_h` rows of every `W_UQ,i` and `W_UV,i` into the
identity, or into a lower triangular matrix in the first two cases if `ν` is RMSNorm, and the first
row of `W_KR` into `(1, 0, …, 1, 0)`. The number of entries that this fixes is
`d_c² + d_c'² + 2 H d_h² + d_R` for latents without normalization,
`d_c (d_c - 1)/2 + d_c' (d_c' - 1)/2 + 2 H d_h² + d_R` for latents with RMSNorm."

"The first rows" are given by injections `eK : dc ↪ d`, `eQ : dq ↪ d`, `fQ : dh ↪ dq`,
`fV : dh ↪ dc`, and "the first row" by an index `k₀ : d`, so the statement holds for any choice of
the rows. The rotary part has the coordinates `pl × Fin 2`, one pair for every plane that `𝓡`
turns, and `𝓡` is `rotaryPow ϑ 1`, which turns the plane `c` by the angle `ϑ c`.

* `NormalForm`: the conditions on the entries of the normal form.
* `ae_exists_normalForm`: for almost all weights the maps (i) to (v) lead to it.
* `FixedEntry`, `card_fixedEntry`: the entries that the normal form fixes, and their number;
  `normalForm_iff`: the normal form says that these entries, at the places `fixedPlace`, have the
  values `fixedValue`, and nothing else. The places are different (`fixedPlace_injective`).
* `DirectNormalForm`, `ae_exists_directNormalForm`, `card_directFixedEntry`: the same for latent
  attention without query compression, where the first `d_h` rows of every `W_Q,i` become the
  identity.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d H dh dc dq pl : Type} [Fintype d] [Fintype H] [Fintype dh] [Fintype dc]
  [Fintype dq] [Fintype pl] [DecidableEq dh] [DecidableEq pl] [LinearOrder dc] [LinearOrder dq]

/-- The top block of a matrix that writes a latent, in the normal form: the identity without
normalization, a lower triangular matrix for RMSNorm. -/
def TopBlock {m : Type} [LinearOrder m] (ν : Normalization) (B : Matrix m m ℝ) : Prop :=
  match ν with
  | .none => B = 1
  | .rms _ => ∀ i j, i < j → B i j = 0

/-- **The normal form of Proposition 1.** -/
structure NormalForm (ν ν' : Normalization) (eK : dc ↪ d) (eQ : dq ↪ d) (fQ : dh ↪ dq)
    (fV : dh ↪ dc) (k₀ : d) (R : MlaIn d H dh dc dq (pl × Fin 2)) : Prop where
  /-- The chosen rows of `W_DKV` form the identity or a lower triangular matrix. -/
  dkv : TopBlock ν (R.DKV.submatrix eK id)
  /-- The chosen rows of `W_DQ` form the identity or a lower triangular matrix. -/
  dq : TopBlock ν' (R.DQ.submatrix eQ id)
  /-- The chosen rows of every `W_UQ,i` form the identity. -/
  uq : ∀ i, (R.UQ i).submatrix fQ id = 1
  /-- The chosen rows of every `W_UV,i` form the identity. -/
  uv : ∀ i, (R.UV i).submatrix fV id = 1
  /-- The chosen row of `W_KR` is `(1, 0, …, 1, 0)`. -/
  kr : ∀ c, R.KR k₀ (c, 0) = 1 ∧ R.KR k₀ (c, 1) = 0

/-! ### The rotary keys: the matrix `Z` -/

/-- The block diagonal matrix with the blocks `(α_c, -β_c; β_c, α_c)`, one for every plane. -/
private def blk_nf (α β : pl → ℝ) : Matrix (pl × Fin 2) (pl × Fin 2) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (if x.2 = y.2 then α x.1 else if x.2 = 0 then -β x.1 else β x.1) else 0

/-- These matrices multiply like the complex numbers `α_c + i β_c`. -/
private theorem blk_mul_nf (α β γ δ : pl → ℝ) :
    blk_nf α β * blk_nf γ δ = blk_nf (α * γ - β * δ) (α * δ + β * γ) := by
  ext ⟨c, i⟩ ⟨c', j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  -- only the plane of the row contributes
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [blk_nf, Ne.symm hb]) (by simp)]
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [blk_nf, Fin.sum_univ_two] <;> ring
  · simp [blk_nf, hc]

omit [Fintype pl] in
/-- The block diagonal matrix with `α = 1`, `β = 0` is the identity. -/
private theorem blk_one_nf : blk_nf (1 : pl → ℝ) 0 = 1 := by
  ext ⟨c, i⟩ ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [blk_nf]
  · simp [blk_nf, hc]

/-- **The map (iii) of the normal form:** `Z` commutes with `𝓡` and "takes a nonzero pair of entries
of the first row of `W_KR` to `(1, 0)`", for every plane. -/
private theorem exists_rotary_nf (ϑ : pl → ℝ) (r : pl × Fin 2 → ℝ) (hr : ∀ c, r (c, 0) ≠ 0) :
    ∃ Z : Matrix (pl × Fin 2) (pl × Fin 2) ℝ, IsUnit Z.det
      ∧ Z * Skips.rotaryPow ϑ 1 = Skips.rotaryPow ϑ 1 * Z
      ∧ ∀ c, (r ᵥ* Z) (c, 0) = 1 ∧ (r ᵥ* Z) (c, 1) = 0 := by
  -- the pair is `(p, q)`; the blocks are the matrices of `(p + i q) / (p² + q²)`
  set p : pl → ℝ := fun c => r (c, 0) with hp
  set q : pl → ℝ := fun c => r (c, 1) with hq
  have hs : ∀ c, p c ^ 2 + q c ^ 2 ≠ 0 := fun c =>
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hr c)) (sq_nonneg _))
  set α : pl → ℝ := fun c => p c / (p c ^ 2 + q c ^ 2) with hα
  set β : pl → ℝ := fun c => q c / (p c ^ 2 + q c ^ 2) with hβ
  refine ⟨blk_nf α β, ?_, ?_, fun c => ?_⟩
  · -- the inverse has the blocks of `p - i q`
    refine Matrix.isUnit_det_of_right_inverse (B := blk_nf p (-q)) ?_
    rw [blk_mul_nf, ← blk_one_nf]
    congr 1 <;> funext c <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply,
        Pi.zero_apply, hα, hβ]
    · have := hs c
      field_simp
      ring
    · ring
  · -- `𝓡` has the blocks of `cos ϑ_c + i sin ϑ_c`, and complex numbers commute
    have hR : Skips.rotaryPow ϑ 1 = blk_nf (fun c => Real.cos (((1 : ℤ) : ℝ) * ϑ c))
      (fun c => Real.sin (((1 : ℤ) : ℝ) * ϑ c)) := rfl
    rw [hR, blk_mul_nf, blk_mul_nf]
    congr 1 <;> ring
  · -- the row `(p, q)` times its block
    have h : ∀ j, (r ᵥ* blk_nf α β) (c, j)
        = r (c, 0) * blk_nf α β (c, 0) (c, j) + r (c, 1) * blk_nf α β (c, 1) (c, j) := by
      intro j
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        Finset.sum_eq_single c (fun b _ hb => by simp [blk_nf, hb]) (by simp), Fin.sum_univ_two]
    have h' := hs c
    rw [h, h]
    constructor
    · simp only [blk_nf, Matrix.of_apply, hα, hβ, ite_true, one_ne_zero, ite_false]
      show p c * _ + q c * _ = 1
      field_simp
    · simp only [blk_nf, Matrix.of_apply, hα, hβ, ite_true, zero_ne_one, ite_false]
      show p c * _ + q c * _ = 0
      ring

/-! ### One latent: the choice of `G` for almost all weights -/

section OneLatent

variable {m : Type} [Fintype m] [LinearOrder m]

/-- Helper: `d_h` rows of width `d_h` that form the identity, among the rows of a matrix. -/
private theorem exists_rows_eq_one_nf {n k : Type} [DecidableEq k] (f : k ↪ n) :
    ∃ N : Matrix n k ℝ, N.submatrix f id = 1 := by
  classical
  refine ⟨Matrix.of fun j i => if j = f i then 1 else 0, ?_⟩
  ext a b
  simp [Matrix.one_apply]

/-- Helper: the chosen rows of a product `M N` are the chosen rows of `M`, times `N`. -/
private theorem submatrix_mul_nf {n k l : Type} [Fintype k] (M : Matrix n k ℝ) (N : Matrix k l ℝ)
    {a : Type} (f : a → n) : (M * N).submatrix f id = M.submatrix f id * N := rfl

/-- Helper: a determinant whose entries are analytic is analytic. -/
private theorem analyticOnNhd_det_nf {E n : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] (B : E → Matrix n n ℝ)
    (hB : ∀ a b, AnalyticOnNhd ℝ (fun x => B x a b) Set.univ) :
    AnalyticOnNhd ℝ (fun x => (B x).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ => hB (σ i) i)

/-- **Almost every family of matrices `u_i` avoids the zero minors:** for an invertible `A` and
fixed `v_i`, the chosen rows of `A (v_i + u_i)` form an invertible matrix for every `i`. -/
private theorem ae_det_ne_zero_nf (f : dh ↪ m) {A : Matrix m m ℝ} (hA : IsUnit A.det)
    (v : H → Matrix m dh ℝ) :
    ∀ᵐ u ∂(Measure.addHaar : Measure (H → m → dh → ℝ)),
      ∀ i, ((A * (v i + Matrix.of (u i))).submatrix f id).det ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  -- the determinant is a polynomial in the entries of `u_i`
  have han : AnalyticOnNhd ℝ (fun u : H → m → dh → ℝ =>
      ((A * (v i + Matrix.of (u i))).submatrix f id).det) Set.univ := by
    refine analyticOnNhd_det_nf _ fun a b => ?_
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, id_eq]
    refine Finset.analyticOnNhd_fun_sum _ fun k _ => analyticOnNhd_const.mul
      (analyticOnNhd_const.add ?_)
    let l : (H → m → dh → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj b ∘ₗ LinearMap.proj (φ := fun _ : m => dh → ℝ) k
        ∘ₗ LinearMap.proj (φ := fun _ : H => m → dh → ℝ) i
    exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _
  -- it is `1` at `u_i = A⁻¹ N - v_i`, where the chosen rows of `N` form the identity
  obtain ⟨N, hN⟩ := exists_rows_eq_one_nf f
  have hne : ∃ u : H → m → dh → ℝ,
      ((A * (v i + Matrix.of (u i))).submatrix f id).det ≠ 0 := by
    refine ⟨fun _ => A⁻¹ * N - v i, ?_⟩
    have h : v i + Matrix.of (A⁻¹ * N - v i) = A⁻¹ * N := add_sub_cancel _ _
    rw [h, Matrix.mul_nonsing_inv_cancel_left A N hA, hN, Matrix.det_one]
    exact one_ne_zero
  rw [ae_iff]
  simpa only [not_not] using Skips.measure_zeroSet_of_analytic Measure.addHaar han hne

/-- **LQ factorization:** an orthogonal `G` with `X G` lower triangular. -/
private theorem exists_orthogonal_lower_nf (X : Matrix m m ℝ) :
    ∃ G ∈ Matrix.orthogonalGroup m ℝ, ∀ i j, i < j → (X * G) i j = 0 := by
  -- the QR factorization of `Xᵀ`, transposed
  obtain ⟨Q, hQ, h⟩ := Skips.exists_orthogonal_transpose_mul_upperTriangular Xᵀ
  refine ⟨Q, hQ, fun i j hij => ?_⟩
  have h' : (Qᵀ * Xᵀ) j i = 0 := h hij
  rwa [← Matrix.transpose_mul, Matrix.transpose_apply] at h'

omit [LinearOrder m] in
/-- The orthogonal group is compact: it is closed and its entries are at most `1`. -/
private theorem isCompact_orthogonal_nf [DecidableEq m] :
    IsCompact {G : Matrix m m ℝ | G ∈ Matrix.orthogonalGroup m ℝ} := by
  have hK : IsCompact (Set.univ.pi fun _ : m => Set.univ.pi fun _ : m => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset ?_ fun G hG => ?_
  · have h : {G : Matrix m m ℝ | G ∈ Matrix.orthogonalGroup m ℝ} = {G | G * Gᵀ = 1} :=
      Set.ext fun G => mem_orthogonalGroup_iff m ℝ
    rw [h]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  · exact fun i _ j _ => abs_le.1 (entry_norm_bound_of_unitary hG i j)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The good weights are measurable, for RMSNorm:** those for which some orthogonal `G` makes
`X G` lower triangular and all chosen blocks of `Gᵀ U_i` invertible. The set is a countable union of
projections of closed sets along the compact orthogonal group. -/
private theorem measurableSet_good_nf [BorelSpace F] (f : dh ↪ m) {X : F → Matrix m m ℝ}
    (hX : Continuous X) {U : F → H → Matrix m dh ℝ} (hU : ∀ i, Continuous fun x => U x i) :
    MeasurableSet {x : F | ∃ G ∈ Matrix.orthogonalGroup m ℝ, (∀ i j, i < j → (X x * G) i j = 0)
      ∧ ∀ i, ((Gᵀ * U x i).submatrix f id).det ≠ 0} := by
  -- the product `π` of the determinants
  set π : Matrix m m ℝ × F → ℝ := fun p => ∏ i, ((p.1ᵀ * U p.2 i).submatrix f id).det with hπ
  have hπc : Continuous π := by
    refine continuous_finsetProd _ fun i _ => Continuous.matrix_det ?_
    exact (continuous_fst.matrix_transpose.matrix_mul ((hU i).comp continuous_snd)).matrix_submatrix
      _ _
  -- the part of the good set where `|π| ≥ 1 / (n + 1)`
  let C : ℕ → Set (Matrix m m ℝ × F) := fun n =>
    {p | (∀ i j, i < j → (X p.2 * p.1) i j = 0) ∧ 1 / ((n : ℝ) + 1) ≤ |π p|}
  have hC : ∀ n, IsClosed (C n) := by
    intro n
    have h1 : IsClosed {p : Matrix m m ℝ × F | ∀ i j, i < j → (X p.2 * p.1) i j = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_eq (((hX.comp continuous_snd).matrix_mul continuous_fst).matrix_elem i j)
        continuous_const
    exact h1.inter (isClosed_le continuous_const hπc.abs)
  -- its projection is closed
  have hP : ∀ n, IsClosed {x : F | ∃ G ∈ Matrix.orthogonalGroup m ℝ, (G, x) ∈ C n} := by
    intro n
    have hcomp : CompactSpace {G : Matrix m m ℝ | G ∈ Matrix.orthogonalGroup m ℝ} :=
      isCompact_iff_compactSpace.1 isCompact_orthogonal_nf
    let j : {G : Matrix m m ℝ | G ∈ Matrix.orthogonalGroup m ℝ} × F → Matrix m m ℝ × F :=
      fun p => (p.1.1, p.2)
    have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h := isClosedMap_snd_of_compactSpace _ ((hC n).preimage hj)
    convert h using 1
    ext x
    constructor
    · rintro ⟨G, hG, hx⟩
      exact ⟨(⟨G, hG⟩, x), hx, rfl⟩
    · rintro ⟨⟨⟨G, hG⟩, y⟩, hy, rfl⟩
      exact ⟨G, hG, hy⟩
  -- the good set is the union of these projections
  convert MeasurableSet.iUnion fun n => (hP n).measurableSet using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨G, hG, hl, hd⟩
    have h0 : 0 < |π (G, x)| := abs_pos.2 (Finset.prod_ne_zero_iff.2 fun i _ => hd i)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    exact ⟨n, G, hG, hl, hn.le⟩
  · rintro ⟨n, G, hG, hl, hn⟩
    have h0 : 0 < |π (G, x)| := lt_of_lt_of_le (by positivity) hn
    exact ⟨G, hG, hl, fun i => Finset.prod_ne_zero_iff.1 (abs_pos.1 h0) i (Finset.mem_univ i)⟩

/-- **One latent, for almost all weights:** `D x` is the matrix that writes the latent and `U x i`
are matrices that read it. Some change of basis `G` that passes the normalization turns the chosen
rows of `D x` into the identity or into a lower triangular matrix, and the chosen rows of every
`G⁻¹ U x i` form an invertible matrix. The map `J` moves the `U x i` alone, and `x₀` is a point
where the chosen rows of `D x₀` form the identity.

For fixed `D x`, fix `G`. Then almost all `U x i` are good, and Fubini's theorem along `J` gives the
statement. The measurability instance and the measure are explicit, because the topology of the
product of spaces of matrices, where the lemma is used, is found along two ways. -/
private theorem ae_exists_latent_nf (hB : BorelSpace F) (μ : Measure F)
    (hμ : μ.IsAddHaarMeasure) (ν : Normalization)
    {n : Type} (e : m ↪ n) (f : dh ↪ m) (D : F →ₗ[ℝ] Matrix n m ℝ)
    (U : F →ₗ[ℝ] (H → Matrix m dh ℝ)) (J : (H → m → dh → ℝ) →ₗ[ℝ] F) (hDJ : ∀ u, D (J u) = 0)
    (hUJ : ∀ u i, U (J u) i = Matrix.of (u i)) (x₀ : F) (hx₀ : (D x₀).submatrix e id = 1) :
    ∀ᵐ x ∂μ, ∃ G : Matrix m m ℝ, ν.Passes G ∧ TopBlock ν ((D x * G).submatrix e id)
      ∧ ∀ i, IsUnit ((G⁻¹ * U x i).submatrix f id).det := by
  -- the chosen rows `X` of the matrix that writes the latent, and the reads, are linear in `x`
  let Xl : F →ₗ[ℝ] Matrix m m ℝ :=
    { toFun := fun x => (D x).submatrix e id
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  have hX : Continuous Xl := Xl.continuous_of_finiteDimensional
  have hU : ∀ i, Continuous fun x => U x i := fun i =>
    (LinearMap.proj (φ := fun _ : H => Matrix m dh ℝ) i ∘ₗ U).continuous_of_finiteDimensional
  -- they move along `J` as they should
  have hXJ : ∀ y u, Xl (y + J u) = Xl y := by
    intro y u
    have h : Xl (J u) = 0 := by
      show (D (J u)).submatrix e id = 0
      rw [hDJ]; rfl
    rw [map_add, h, add_zero]
  have hUJ' : ∀ y u i, U (y + J u) i = U y i + Matrix.of (u i) := by
    intro y u i
    rw [map_add, Pi.add_apply, hUJ]
  cases ν with
  | none =>
    -- `X` is invertible for almost all weights
    have h1 : ∀ᵐ x ∂μ, (Xl x).det ≠ 0 := by
      have han : AnalyticOnNhd ℝ (fun x => (Xl x).det) Set.univ :=
        analyticOnNhd_det_nf _ fun a b =>
          (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b ∘ₗ Xl)).analyticOnNhd _
      have hne : ∃ x, (Xl x).det ≠ 0 :=
        ⟨x₀, by rw [show Xl x₀ = 1 from hx₀, Matrix.det_one]; exact one_ne_zero⟩
      rw [ae_iff]
      simpa only [not_not] using Skips.measure_zeroSet_of_analytic μ han hne
    -- the chosen rows of `X U_i` form an invertible matrix, by Fubini
    have h2 : ∀ᵐ x ∂μ, x ∈ {x : F | (Xl x).det = 0
        ∨ ∀ i, ((Xl x * U x i).submatrix f id).det ≠ 0} := by
      refine ae_mem_of_ae_add_linearMap_mem J Measure.addHaar μ ?_ fun y => ?_
      · -- the set is the union of a closed and of a measurable set
        have hm1 : MeasurableSet {x : F | (Xl x).det = 0} :=
          (isClosed_eq hX.matrix_det continuous_const).measurableSet
        have hm2 : MeasurableSet {x : F | ∀ i, ((Xl x * U x i).submatrix f id).det ≠ 0} := by
          simp only [Set.ofPred_forall]
          refine MeasurableSet.iInter fun i => (isOpen_ne_fun ?_ continuous_const).measurableSet
          exact ((hX.matrix_mul (hU i)).matrix_submatrix _ _).matrix_det
        exact hm1.union hm2
      · by_cases hy : (Xl y).det = 0
        · exact ae_of_all _ fun u => Or.inl (by rw [hXJ]; exact hy)
        · filter_upwards [ae_det_ne_zero_nf f (isUnit_iff_ne_zero.2 hy) (U y)] with u hu
          exact Or.inr fun i => by rw [hXJ, hUJ']; exact hu i
    -- `G = X⁻¹`
    filter_upwards [h1, h2] with x hx1 hx2
    have hu : IsUnit (Xl x).det := isUnit_iff_ne_zero.2 hx1
    refine ⟨(Xl x)⁻¹, Matrix.isUnit_nonsing_inv_det _ hu, ?_, fun i => ?_⟩
    · show (D x * (Xl x)⁻¹).submatrix e id = 1
      rw [submatrix_mul_nf]
      exact Matrix.mul_nonsing_inv _ hu
    · rw [Matrix.nonsing_inv_nonsing_inv _ hu]
      exact isUnit_iff_ne_zero.2 (hx2.resolve_left hx1 i)
  | rms ε =>
    -- for every `D x`, take `G` from the LQ factorization; almost all `U_i` are good for it
    have h : ∀ᵐ x ∂μ, x ∈ {x : F | ∃ G ∈ Matrix.orthogonalGroup m ℝ,
        (∀ i j, i < j → (Xl x * G) i j = 0) ∧ ∀ i, ((Gᵀ * U x i).submatrix f id).det ≠ 0} := by
      refine ae_mem_of_ae_add_linearMap_mem J Measure.addHaar μ
        (measurableSet_good_nf f hX hU) fun y => ?_
      obtain ⟨G, hG, hl⟩ := exists_orthogonal_lower_nf (Xl y)
      have hGt : IsUnit Gᵀ.det :=
        Matrix.isUnit_det_of_right_inverse ((mem_orthogonalGroup_iff' m ℝ).1 hG)
      filter_upwards [ae_det_ne_zero_nf f hGt (U y)] with u hu
      refine ⟨G, hG, fun i j hij => ?_, fun i => ?_⟩
      · rw [hXJ]; exact hl i j hij
      · rw [hUJ']; exact hu i
    filter_upwards [h] with x hx
    obtain ⟨G, hG, hl, hd⟩ := hx
    refine ⟨G, hG, hl, fun i => ?_⟩
    rw [Matrix.inv_eq_left_inv ((mem_orthogonalGroup_iff' m ℝ).1 hG)]
    exact isUnit_iff_ne_zero.2 (hd i)

/-- Helper: a linear function that is not zero does not vanish at almost every point. -/
private theorem ae_linear_ne_zero_nf (hB : BorelSpace F) (μ : Measure F)
    (hμ : μ.IsAddHaarMeasure) (l : F →ₗ[ℝ] ℝ) (hl : ∃ x, l x ≠ 0) : ∀ᵐ x ∂μ, l x ≠ 0 := by
  have h : μ {x | l x = 0} = 0 := Skips.measure_zeroSet_of_analytic μ
    ((LinearMap.toContinuousLinearMap l).analyticOnNhd Set.univ) hl
  rw [ae_iff]
  simpa only [not_not] using h

/-- Helper: the chosen rows of a matrix that is linear in the weights form an invertible matrix for
almost all weights, if they form the identity at some weights. -/
private theorem ae_rows_nf (hB : BorelSpace F) (μ : Measure F) (hμ : μ.IsAddHaarMeasure) {n : Type}
    (f : dh ↪ n) (Q : F →ₗ[ℝ] Matrix n dh ℝ) (x₀ : F) (hx₀ : (Q x₀).submatrix f id = 1) :
    ∀ᵐ x ∂μ, ((Q x).submatrix f id).det ≠ 0 := by
  have han : AnalyticOnNhd ℝ (fun x => ((Q x).submatrix f id).det) Set.univ :=
    analyticOnNhd_det_nf _ fun a b =>
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ (f a) b ∘ₗ Q)).analyticOnNhd _
  have hne : ∃ x, ((Q x).submatrix f id).det ≠ 0 :=
    ⟨x₀, by rw [hx₀, Matrix.det_one]; exact one_ne_zero⟩
  rw [ae_iff]
  simpa only [not_not] using Skips.measure_zeroSet_of_analytic μ han hne

end OneLatent

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
omit [DecidableEq dh] [DecidableEq pl] [LinearOrder dc] [LinearOrder dq] in
/-- The space of the inner weights carries its Borel sets: it is a product of spaces of
matrices. -/
private theorem borelSpace_mlaIn_nf : BorelSpace (MlaIn d H dh dc dq (pl × Fin 2)) :=
  inferInstanceAs (BorelSpace ((d → dc → ℝ) × (d → dq → ℝ) × (d → pl × Fin 2 → ℝ)
    × (H → dq → dh → ℝ) × (H → dc → dh → ℝ) × (H → dc → dh → ℝ) × (H → dq → pl × Fin 2 → ℝ)))

omit [DecidableEq pl] in
/-- **Almost all weights are good** for the three choices of the proof of Proposition 1: the changes
of basis `G` and `G'` of the two latents, and the first entries of the pairs in the row `k₀` of
`W_KR`. -/
private theorem ae_good_nf (ν ν' : Normalization) (eK : dc ↪ d) (eQ : dq ↪ d) (fQ : dh ↪ dq)
    (fV : dh ↪ dc) (k₀ : d) (hB : BorelSpace (MlaIn d H dh dc dq (pl × Fin 2)))
    (μ : Measure (MlaIn d H dh dc dq (pl × Fin 2))) (hμ : μ.IsAddHaarMeasure) :
    ∀ᵐ R ∂μ,
      (∃ G : Matrix dc dc ℝ, ν.Passes G ∧ TopBlock ν ((R.DKV * G).submatrix eK id)
        ∧ ∀ i, IsUnit ((G⁻¹ * R.UV i).submatrix fV id).det)
      ∧ (∃ G' : Matrix dq dq ℝ, ν'.Passes G' ∧ TopBlock ν' ((R.DQ * G').submatrix eQ id)
        ∧ ∀ i, IsUnit ((G'⁻¹ * R.UQ i).submatrix fQ id).det)
      ∧ ∀ c, R.KR k₀ (c, 0) ≠ 0 := by
  classical
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (ae_all_iff.2 fun c => ?_))
  · -- the latent of the keys and values, along the matrices `W_UV,i`
    obtain ⟨N, hN⟩ := exists_rows_eq_one_nf eK
    exact ae_exists_latent_nf hB μ hμ ν eK fV
      { toFun := fun R => R.DKV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun R => R.UV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun u => (0, 0, 0, 0, 0, fun i => Matrix.of (u i), 0)
        map_add' := fun u w => by simp only [Prod.mk_add_mk, add_zero]; rfl
        map_smul' := fun a u => by simp only [Prod.smul_mk, smul_zero, RingHom.id_apply]; rfl }
      (fun _ => rfl) (fun _ _ => rfl) (N, 0, 0, 0, 0, 0, 0) hN
  · -- the latent of the queries, along the matrices `W_UQ,i`
    obtain ⟨N, hN⟩ := exists_rows_eq_one_nf eQ
    exact ae_exists_latent_nf hB μ hμ ν' eQ fQ
      { toFun := fun R => R.DQ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun R => R.UQ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun u => (0, 0, 0, fun i => Matrix.of (u i), 0, 0, 0)
        map_add' := fun u w => by simp only [Prod.mk_add_mk, add_zero]; rfl
        map_smul' := fun a u => by simp only [Prod.smul_mk, smul_zero, RingHom.id_apply]; rfl }
      (fun _ => rfl) (fun _ _ => rfl) (0, N, 0, 0, 0, 0, 0) hN
  · -- an entry of `W_KR` is a linear function that is not zero
    exact ae_linear_ne_zero_nf hB μ hμ
      { toFun := fun R => R.KR k₀ (c, 0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      ⟨(0, 0, Matrix.of fun _ _ => 1, 0, 0, 0, 0), one_ne_zero⟩

/-- **Proposition 1, the normal form:** for almost all weights the maps (i) to (v) turn the weights
of the layer into the normal form. -/
theorem ae_exists_normalForm (ν ν' : Normalization) (ϑ : pl → ℝ) (eK : dc ↪ d) (eQ : dq ↪ d)
    (fQ : dh ↪ dq) (fV : dh ↪ dc) (k₀ : d) (μ : Measure (MlaIn d H dh dc dq (pl × Fin 2)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ R ∂μ, ∃ σ : MlaSym H dh dc dq (pl × Fin 2), σ.Valid ν ν' (Skips.rotaryPow ϑ 1)
      ∧ NormalForm ν ν' eK eQ fQ fV k₀ (σ.act R) := by
  filter_upwards [ae_good_nf ν ν' eK eQ fQ fV k₀ borelSpace_mlaIn_nf μ ‹_›] with R hR
  obtain ⟨⟨G, hG, hGt, hV⟩, ⟨G', hG', hGt', hQ⟩, hKR⟩ := hR
  obtain ⟨Z, hZ, hZc, hZr⟩ := exists_rotary_nf ϑ (R.KR k₀) hKR
  -- `K_i⁻¹` and `K'_i⁻¹` are the chosen rows of `G'⁻¹ W_UQ,i` and of `G⁻¹ W_UV,i`
  refine ⟨⟨G, G', Z, fun i => ((G'⁻¹ * R.UQ i).submatrix fQ id)⁻¹,
    fun i => ((G⁻¹ * R.UV i).submatrix fV id)⁻¹⟩, ⟨hG, hG', hZ, hZc,
      fun i => Matrix.isUnit_nonsing_inv_det _ (hQ i),
      fun i => Matrix.isUnit_nonsing_inv_det _ (hV i)⟩, ⟨hGt, hGt', fun i => ?_, fun i => ?_, hZr⟩⟩
  · show (G'⁻¹ * R.UQ i * ((G'⁻¹ * R.UQ i).submatrix fQ id)⁻¹).submatrix fQ id = 1
    rw [submatrix_mul_nf]
    exact Matrix.mul_nonsing_inv _ (hQ i)
  · show (G⁻¹ * R.UV i * ((G⁻¹ * R.UV i).submatrix fV id)⁻¹).submatrix fV id = 1
    rw [submatrix_mul_nf]
    exact Matrix.mul_nonsing_inv _ (hV i)

/-- The entries of an `m × m` block that the normal form fixes: all entries without normalization,
the entries above the diagonal for RMSNorm. -/
def TopEntry (m : Type) [LinearOrder m] (ν : Normalization) : Type :=
  match ν with
  | .none => m × m
  | .rms _ => {p : m × m // p.1 < p.2}

noncomputable instance (m : Type) [LinearOrder m] [Fintype m] (ν : Normalization) :
    Fintype (TopEntry m ν) := by
  cases ν
  · exact inferInstanceAs (Fintype (m × m))
  · exact inferInstanceAs (Fintype {p : m × m // p.1 < p.2})

/-- **The index set of the entries that the normal form fixes:** those of the top blocks of `W_DKV`
and `W_DQ`, the `d_h × d_h` blocks of every `W_UQ,i` and `W_UV,i`, and one row of `W_KR`. -/
abbrev FixedEntry (H dh dc dq pl : Type) [LinearOrder dc] [LinearOrder dq]
    (ν ν' : Normalization) : Type :=
  TopEntry dc ν ⊕ TopEntry dq ν' ⊕ (H × dh × dh) ⊕ (H × dh × dh) ⊕ (pl × Fin 2)

/-- Helper: an `m × m` matrix has `m (m - 1) / 2` entries above the diagonal. They are the free
entries of an antisymmetric matrix. -/
private theorem card_above_nf (m : Type) [LinearOrder m] [Fintype m] :
    Fintype.card {p : m × m // p.1 < p.2} = Fintype.card m * (Fintype.card m - 1) / 2 := by
  -- the pairs off the diagonal are the pairs above it and, swapped, the pairs below it
  have h1 : Fintype.card {p : m × m // p.2 < p.1} = Fintype.card {p : m × m // p.1 < p.2} :=
    Fintype.card_congr ((Equiv.prodComm m m).subtypeEquiv fun _ => Iff.rfl)
  have h2 : Fintype.card {p : m × m // p.1 < p.2 ∨ p.2 < p.1}
      = Fintype.card {p : m × m // p.1 < p.2} + Fintype.card {p : m × m // p.2 < p.1} :=
    Fintype.card_subtype_or_disjoint _ _ fun r hr hq x hx => lt_asymm (hr x hx) (hq x hx)
  have h3 : Fintype.card {p : m × m // p.1 < p.2 ∨ p.2 < p.1}
      = Fintype.card m * (Fintype.card m - 1) := by
    rw [Nat.mul_sub_one, Fintype.card_subtype, ← Finset.card_univ (α := m), ← Finset.offDiag_card]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, lt_or_lt_iff_ne]
  omega

/-- The number of the entries of a top block that the normal form fixes. -/
private theorem card_topEntry_nf (m : Type) [LinearOrder m] [Fintype m] (ν : Normalization) :
    Fintype.card (TopEntry m ν) = ν.dim (Fintype.card m) := by
  cases ν with
  | none => exact (Fintype.card_prod m m).trans (pow_two _).symm
  | rms ε => exact card_above_nf m

omit [DecidableEq dh] [DecidableEq pl] in
/-- **Proposition 1, the number of the entries that the normal form fixes:**
`d_c² + d_c'² + 2 H d_h² + d_R` without normalization of the latents, and
`d_c (d_c - 1)/2 + d_c' (d_c' - 1)/2 + 2 H d_h² + d_R` for latents with RMSNorm. -/
theorem card_fixedEntry (ν ν' : Normalization) :
    Fintype.card (FixedEntry H dh dc dq pl ν ν')
      = ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Fintype.card (pl × Fin 2) := by
  simp only [FixedEntry, Fintype.card_sum, Fintype.card_prod, card_topEntry_nf]
  ring

/-! ### The normal form as a condition on single entries -/

/-- **The places of the entries of the inner weights** of a layer: those of `W_DKV`, `W_DQ`, `W_KR`
and of the matrices `W_UQ,i`, `W_UK,i`, `W_UV,i` and `W_QR,i` of every head. -/
abbrev MlaPlace (d H dh dc dq dR : Type) : Type :=
  (d × dc) ⊕ (d × dq) ⊕ (d × dR) ⊕ (H × dq × dh) ⊕ (H × dc × dh) ⊕ (H × dc × dh) ⊕ (H × dq × dR)

/-- The entry of the inner weights at a place. -/
def mlaEntry {dR : Type} (R : MlaIn d H dh dc dq dR) : MlaPlace d H dh dc dq dR → ℝ
  | .inl p => R.DKV p.1 p.2
  | .inr (.inl p) => R.DQ p.1 p.2
  | .inr (.inr (.inl p)) => R.KR p.1 p.2
  | .inr (.inr (.inr (.inl p))) => R.UQ p.1 p.2.1 p.2.2
  | .inr (.inr (.inr (.inr (.inl p)))) => R.UK p.1 p.2.1 p.2.2
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => R.UV p.1 p.2.1 p.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr p))))) => R.QR p.1 p.2.1 p.2.2

/-- The row and the column of a fixed entry in its top block. -/
def TopEntry.pair {m : Type} [LinearOrder m] : (ν : Normalization) → TopEntry m ν → m × m
  | .none, p => p
  | .rms _, p => p.1

/-- The value of a fixed entry of a top block: that of the identity without normalization, and `0`
above the diagonal for RMSNorm. -/
def TopEntry.value {m : Type} [LinearOrder m] : (ν : Normalization) → TopEntry m ν → ℝ
  | .none, p => if p.1 = p.2 then 1 else 0
  | .rms _, _ => 0

omit [Fintype dc] [Fintype dq] in
/-- A top block has the normal form if its fixed entries have their values. -/
private theorem topBlock_iff_nf {m : Type} [LinearOrder m] (ν : Normalization)
    (B : Matrix m m ℝ) : TopBlock ν B ↔ ∀ e : TopEntry m ν,
      B (TopEntry.pair ν e).1 (TopEntry.pair ν e).2 = TopEntry.value ν e := by
  cases ν with
  | none =>
    refine ⟨fun h e => ?_, fun h => ?_⟩
    · have h' : B = 1 := h
      rw [h']
      exact Matrix.one_apply
    · show B = 1
      ext i j
      exact (h (i, j)).trans Matrix.one_apply.symm
  | rms ε => exact ⟨fun h e => h _ _ e.2, fun h i j hij => h ⟨(i, j), hij⟩⟩

/-- Different fixed entries of a top block have different places. -/
private theorem pair_injective_nf {m : Type} [LinearOrder m] (ν : Normalization) :
    Function.Injective (TopEntry.pair (m := m) ν) := by
  cases ν with
  | none => exact fun _ _ h => h
  | rms ε => exact Subtype.val_injective

/-- **The place of a fixed entry** among the entries of the inner weights. -/
def fixedPlace (ν ν' : Normalization) (eK : dc ↪ d) (eQ : dq ↪ d) (fQ : dh ↪ dq) (fV : dh ↪ dc)
    (k₀ : d) : FixedEntry H dh dc dq pl ν ν' → MlaPlace d H dh dc dq (pl × Fin 2)
  | .inl e => .inl (eK (TopEntry.pair ν e).1, (TopEntry.pair ν e).2)
  | .inr (.inl e) => .inr (.inl (eQ (TopEntry.pair ν' e).1, (TopEntry.pair ν' e).2))
  | .inr (.inr (.inl (i, a, b))) => .inr (.inr (.inr (.inl (i, fQ a, b))))
  | .inr (.inr (.inr (.inl (i, a, b)))) => .inr (.inr (.inr (.inr (.inr (.inl (i, fV a, b))))))
  | .inr (.inr (.inr (.inr c))) => .inr (.inr (.inl (k₀, c)))

/-- **The value at which an entry is fixed.** -/
def fixedValue (ν ν' : Normalization) : FixedEntry H dh dc dq pl ν ν' → ℝ
  | .inl e => TopEntry.value ν e
  | .inr (.inl e) => TopEntry.value ν' e
  | .inr (.inr (.inl (_, a, b))) => if a = b then 1 else 0
  | .inr (.inr (.inr (.inl (_, a, b)))) => if a = b then 1 else 0
  | .inr (.inr (.inr (.inr (_, j)))) => if j = 0 then 1 else 0

omit [Fintype d] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq] [Fintype pl] [DecidableEq pl] in
/-- **The normal form fixes exactly the entries of `FixedEntry`:** weights have the normal form if
and only if their entries at these places have the prescribed values. -/
theorem normalForm_iff (ν ν' : Normalization) (eK : dc ↪ d) (eQ : dq ↪ d) (fQ : dh ↪ dq)
    (fV : dh ↪ dc) (k₀ : d) (R : MlaIn d H dh dc dq (pl × Fin 2)) :
    NormalForm ν ν' eK eQ fQ fV k₀ R
      ↔ ∀ e, mlaEntry R (fixedPlace ν ν' eK eQ fQ fV k₀ e) = fixedValue ν ν' e := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ (e | e | ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨c, j⟩)
    · exact (topBlock_iff_nf ν _).1 h1 e
    · exact (topBlock_iff_nf ν' _).1 h2 e
    · exact (congrFun (congrFun (h3 i) a) b).trans Matrix.one_apply
    · exact (congrFun (congrFun (h4 i) a) b).trans Matrix.one_apply
    · fin_cases j
      · exact (h5 c).1
      · exact (h5 c).2
  · intro h
    refine ⟨(topBlock_iff_nf ν _).2 fun e => h (.inl e),
      (topBlock_iff_nf ν' _).2 fun e => h (.inr (.inl e)), fun i => ?_, fun i => ?_,
      fun c => ⟨h (.inr (.inr (.inr (.inr (c, 0))))), h (.inr (.inr (.inr (.inr (c, 1)))))⟩⟩
    · ext a b
      exact (h (.inr (.inr (.inl (i, a, b))))).trans Matrix.one_apply.symm
    · ext a b
      exact (h (.inr (.inr (.inr (.inl (i, a, b)))))).trans Matrix.one_apply.symm

omit [Fintype d] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq] [Fintype pl] [DecidableEq dh]
  [DecidableEq pl] in
/-- The places of different fixed entries are different, so `card_fixedEntry` is the number of the
entries that the normal form fixes. -/
theorem fixedPlace_injective (ν ν' : Normalization) (eK : dc ↪ d) (eQ : dq ↪ d) (fQ : dh ↪ dq)
    (fV : dh ↪ dc) (k₀ : d) : Function.Injective
      (fixedPlace (H := H) (pl := pl) ν ν' eK eQ fQ fV k₀) := by
  rintro (e | e | ⟨i, a, b⟩ | ⟨i, a, b⟩ | c) (e' | e' | ⟨i', a', b'⟩ | ⟨i', a', b'⟩ | c') h <;>
    simp only [fixedPlace, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq] at h
  · rw [pair_injective_nf ν (Prod.ext h.1 h.2)]
  · rw [pair_injective_nf ν' (Prod.ext h.1 h.2)]
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rw [h.2]

/-! ### Without query compression -/

/-- **The normal form of Proposition 1 without query compression** (Appendix A): the chosen rows of
`W_DKV` form the identity or a lower triangular matrix, those of every `W_Q,i` and `W_UV,i` the
identity, and the chosen row of `W_KR` is `(1, 0, …, 1, 0)`. -/
structure DirectNormalForm (ν : Normalization) (eK : dc ↪ d) (fQ : dh ↪ d) (fV : dh ↪ dc) (k₀ : d)
    (R : DirectIn d H dh dc (pl × Fin 2)) : Prop where
  dkv : TopBlock ν (R.DKV.submatrix eK id)
  q : ∀ i, (R.Q i).submatrix fQ id = 1
  uv : ∀ i, (R.UV i).submatrix fV id = 1
  kr : ∀ c, R.KR k₀ (c, 0) = 1 ∧ R.KR k₀ (c, 1) = 0

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
omit [DecidableEq dh] [DecidableEq pl] [LinearOrder dc] in
/-- The space of the inner weights carries its Borel sets. -/
private theorem borelSpace_directIn_nf : BorelSpace (DirectIn d H dh dc (pl × Fin 2)) :=
  inferInstanceAs (BorelSpace ((d → dc → ℝ) × (d → pl × Fin 2 → ℝ) × (H → d → dh → ℝ)
    × (H → dc → dh → ℝ) × (H → dc → dh → ℝ) × (H → d → pl × Fin 2 → ℝ)))

/-- **Proposition 1 without query compression, the normal form:** for almost all weights the maps
(i), (iii), (iv) and (v) turn the weights of the layer into the normal form. -/
theorem ae_exists_directNormalForm (ν : Normalization) (ϑ : pl → ℝ) (eK : dc ↪ d) (fQ : dh ↪ d)
    (fV : dh ↪ dc) (k₀ : d) (μ : Measure (DirectIn d H dh dc (pl × Fin 2)))
    [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ R ∂μ, ∃ σ : DirectSym H dh dc (pl × Fin 2), σ.Valid ν (Skips.rotaryPow ϑ 1)
      ∧ DirectNormalForm ν eK fQ fV k₀ (σ.act R) := by
  classical
  have hB := borelSpace_directIn_nf (d := d) (H := H) (dh := dh) (dc := dc) (pl := pl)
  -- the latent, along the matrices `W_UV,i`
  have h1 : ∀ᵐ R ∂μ, ∃ G : Matrix dc dc ℝ, ν.Passes G
      ∧ TopBlock ν ((R.DKV * G).submatrix eK id)
      ∧ ∀ i, IsUnit ((G⁻¹ * R.UV i).submatrix fV id).det := by
    obtain ⟨N, hN⟩ := exists_rows_eq_one_nf eK
    exact ae_exists_latent_nf hB μ hμ ν eK fV
      { toFun := fun R => R.DKV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun R => R.UV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      { toFun := fun u => (0, 0, 0, 0, fun i => Matrix.of (u i), 0)
        map_add' := fun u w => by simp only [Prod.mk_add_mk, add_zero]; rfl
        map_smul' := fun a u => by simp only [Prod.smul_mk, smul_zero, RingHom.id_apply]; rfl }
      (fun _ => rfl) (fun _ _ => rfl) (N, 0, 0, 0, 0, 0) hN
  -- the chosen rows of every `W_Q,i` form an invertible matrix
  have h2 : ∀ᵐ R ∂μ, ∀ i, ((R.Q i).submatrix fQ id).det ≠ 0 := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨N, hN⟩ := exists_rows_eq_one_nf fQ
    exact ae_rows_nf hB μ hμ fQ
      { toFun := fun R => R.Q i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (0, 0, fun _ => N, 0, 0, 0) hN
  -- the first entries of the pairs in the row `k₀` of `W_KR` do not vanish
  have h3 : ∀ᵐ R ∂μ, ∀ c, R.KR k₀ (c, 0) ≠ 0 := by
    refine ae_all_iff.2 fun c => ?_
    exact ae_linear_ne_zero_nf hB μ hμ
      { toFun := fun R => R.KR k₀ (c, 0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      ⟨(0, Matrix.of fun _ _ => 1, 0, 0, 0, 0), one_ne_zero⟩
  filter_upwards [h1, h2, h3] with R ⟨G, hG, hGt, hV⟩ hQ hKR
  obtain ⟨Z, hZ, hZc, hZr⟩ := exists_rotary_nf ϑ (R.KR k₀) hKR
  have hQ' : ∀ i, IsUnit ((R.Q i).submatrix fQ id).det := fun i => isUnit_iff_ne_zero.2 (hQ i)
  refine ⟨⟨G, Z, fun i => ((R.Q i).submatrix fQ id)⁻¹,
    fun i => ((G⁻¹ * R.UV i).submatrix fV id)⁻¹⟩, ⟨hG, hZ, hZc,
      fun i => Matrix.isUnit_nonsing_inv_det _ (hQ' i),
      fun i => Matrix.isUnit_nonsing_inv_det _ (hV i)⟩, ⟨hGt, fun i => ?_, fun i => ?_, hZr⟩⟩
  · show (R.Q i * ((R.Q i).submatrix fQ id)⁻¹).submatrix fQ id = 1
    rw [submatrix_mul_nf]
    exact Matrix.mul_nonsing_inv _ (hQ' i)
  · show (G⁻¹ * R.UV i * ((G⁻¹ * R.UV i).submatrix fV id)⁻¹).submatrix fV id = 1
    rw [submatrix_mul_nf]
    exact Matrix.mul_nonsing_inv _ (hV i)

/-- **The index set of the entries that this normal form fixes.** -/
abbrev DirectFixedEntry (H dh dc pl : Type) [LinearOrder dc] (ν : Normalization) : Type :=
  TopEntry dc ν ⊕ (H × dh × dh) ⊕ (H × dh × dh) ⊕ (pl × Fin 2)

omit [DecidableEq dh] [DecidableEq pl] in
/-- **The number of these entries:** `d_c² + 2 H d_h² + d_R` without normalization of the latent,
and `d_c (d_c - 1)/2 + 2 H d_h² + d_R` for a latent with RMSNorm; the terms with `d_c'` are
absent. -/
theorem card_directFixedEntry (ν : Normalization) :
    Fintype.card (DirectFixedEntry H dh dc pl ν)
      = ν.dim (Fintype.card dc) + 2 * Fintype.card H * Fintype.card dh ^ 2
        + Fintype.card (pl × Fin 2) := by
  simp only [DirectFixedEntry, Fintype.card_sum, Fintype.card_prod, card_topEntry_nf]
  ring

/-- The places of the entries of the inner weights without query compression. -/
abbrev DirectPlace (d H dh dc dR : Type) : Type :=
  (d × dc) ⊕ (d × dR) ⊕ (H × d × dh) ⊕ (H × dc × dh) ⊕ (H × dc × dh) ⊕ (H × d × dR)

/-- The entry of the inner weights at a place. -/
def directEntry {dR : Type} (R : DirectIn d H dh dc dR) : DirectPlace d H dh dc dR → ℝ
  | .inl p => R.DKV p.1 p.2
  | .inr (.inl p) => R.KR p.1 p.2
  | .inr (.inr (.inl p)) => R.Q p.1 p.2.1 p.2.2
  | .inr (.inr (.inr (.inl p))) => R.UK p.1 p.2.1 p.2.2
  | .inr (.inr (.inr (.inr (.inl p)))) => R.UV p.1 p.2.1 p.2.2
  | .inr (.inr (.inr (.inr (.inr p)))) => R.QR p.1 p.2.1 p.2.2

/-- The place of a fixed entry without query compression. -/
def directFixedPlace (ν : Normalization) (eK : dc ↪ d) (fQ : dh ↪ d) (fV : dh ↪ dc) (k₀ : d) :
    DirectFixedEntry H dh dc pl ν → DirectPlace d H dh dc (pl × Fin 2)
  | .inl e => .inl (eK (TopEntry.pair ν e).1, (TopEntry.pair ν e).2)
  | .inr (.inl (i, a, b)) => .inr (.inr (.inl (i, fQ a, b)))
  | .inr (.inr (.inl (i, a, b))) => .inr (.inr (.inr (.inr (.inl (i, fV a, b)))))
  | .inr (.inr (.inr c)) => .inr (.inl (k₀, c))

/-- The value at which an entry is fixed. -/
def directFixedValue (ν : Normalization) : DirectFixedEntry H dh dc pl ν → ℝ
  | .inl e => TopEntry.value ν e
  | .inr (.inl (_, a, b)) => if a = b then 1 else 0
  | .inr (.inr (.inl (_, a, b))) => if a = b then 1 else 0
  | .inr (.inr (.inr (_, j))) => if j = 0 then 1 else 0

omit [Fintype d] [Fintype H] [Fintype dh] [Fintype dc] [Fintype pl] [DecidableEq pl] in
/-- **The normal form without query compression fixes exactly the entries of
`DirectFixedEntry`.** -/
theorem directNormalForm_iff (ν : Normalization) (eK : dc ↪ d) (fQ : dh ↪ d) (fV : dh ↪ dc) (k₀ : d)
    (R : DirectIn d H dh dc (pl × Fin 2)) :
    DirectNormalForm ν eK fQ fV k₀ R
      ↔ ∀ e, directEntry R (directFixedPlace ν eK fQ fV k₀ e) = directFixedValue ν e := by
  constructor
  · rintro ⟨h1, h3, h4, h5⟩ (e | ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨c, j⟩)
    · exact (topBlock_iff_nf ν _).1 h1 e
    · exact (congrFun (congrFun (h3 i) a) b).trans Matrix.one_apply
    · exact (congrFun (congrFun (h4 i) a) b).trans Matrix.one_apply
    · fin_cases j
      · exact (h5 c).1
      · exact (h5 c).2
  · intro h
    refine ⟨(topBlock_iff_nf ν _).2 fun e => h (.inl e), fun i => ?_, fun i => ?_,
      fun c => ⟨h (.inr (.inr (.inr (c, 0)))), h (.inr (.inr (.inr (c, 1))))⟩⟩
    · ext a b
      exact (h (.inr (.inl (i, a, b)))).trans Matrix.one_apply.symm
    · ext a b
      exact (h (.inr (.inr (.inl (i, a, b))))).trans Matrix.one_apply.symm

omit [Fintype d] [Fintype H] [Fintype dh] [Fintype dc] [Fintype pl] [DecidableEq dh]
  [DecidableEq pl] in
/-- The places of different fixed entries are different. -/
theorem directFixedPlace_injective (ν : Normalization) (eK : dc ↪ d) (fQ : dh ↪ d) (fV : dh ↪ dc)
    (k₀ : d) : Function.Injective (directFixedPlace (H := H) (pl := pl) ν eK fQ fV k₀) := by
  rintro (e | ⟨i, a, b⟩ | ⟨i, a, b⟩ | c) (e' | ⟨i', a', b'⟩ | ⟨i', a', b'⟩ | c') h <;>
    simp only [directFixedPlace, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq] at h
  · rw [pair_injective_nf ν (Prod.ext h.1 h.2)]
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · rw [h.2]

end HyperLatent
