import HyperLatent.Static.Dense
import SkipsLean.Dimension.GenericRankOn

/-!
# The dimension of the connection matrices (Lemma 8)

Paper, Appendix C.2. "Let `𝒞_n` be the set of all families `C_kj = a_k b_j`, `j < k`, with any rows
`a_1, …, a_{L+1} ∈ ℝ^{1 × n}` and columns `b_0, …, b_L ∈ ℝ^{n × 1}`."

**Lemma 8** (Dimension of the connection matrices). "For almost all `a_1, …, a_{L+1}` and
`b_0, …, b_L`, the derivative of the map that takes them to `C` has the rank

  `dim 𝒞_n = n (2L + 3 - 2n)` if `2n ≤ L + 2`,  `(L + 1)(L + 2)/2` if `2n ≥ L + 1`.

With `b_0 = 𝟏` and `a_{L+1} = 𝟏^⊤` fixed, the rank is smaller by one, and the image of the map is
the part of `𝒞_n` with `C_{L+1,0} = n`."

As in `HyperLatent/Static/Dense.lean`, rows and columns are numbered by `Fin (L + 1)`: row `k` is
row `k + 1` of the paper, and the entries of a family are those with `j ≤ k` (`ConnIdx L`).

* `connFamily`: the map `(a, b) ↦ C`; `connFamilyEnds`: the same with the two ends fixed.
* `connDim n L`: the number of the lemma; `connDim_of_le`: the two formulas agree for `2n = L + 1`
  and `2n = L + 2`.
* `ae_rank_connFamily`, `ae_rank_connFamilyEnds`, `range_connFamilyEnds`: the lemma.
* `staticGain n L`: the number `e(n, L)` of Theorem 4, and `connDim_eq`:
  `dim 𝒞_n = e(n, L) + 2L + 1`, the arithmetic at the end of the proof of Theorem 4.
-/

namespace HyperLatent

open Matrix MeasureTheory

/-- The places `(k, j)` of a connection family: `j ≤ k`, both in `{0, …, L}`. -/
abbrev ConnIdx (L : ℕ) : Type := {p : Fin (L + 1) × Fin (L + 1) // p.2 ≤ p.1}

/-- The place of `C_{L+1,0}`, the readout row and the column of the embedding. -/
def cornerIdx (L : ℕ) : ConnIdx L := ⟨(Fin.last L, 0), Fin.zero_le _⟩

/-- **The connection family** `C_kj = a_k b_j` of the rows `a` and the columns `b`. -/
def connFamily {n L : ℕ} (p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) :
    ConnIdx L → ℝ :=
  fun q => p.1 q.1.1 ⬝ᵥ p.2 q.1.2

/-- The connection family with the ends `b_0 = 𝟏` and `a_{L+1} = 𝟏^⊤` fixed. -/
def connFamilyEnds {n L : ℕ} (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) : ConnIdx L → ℝ :=
  connFamily (readRows p.1, writeCols p.2)

/-- **The dimension of the connection matrices:** `n (2L + 3 - 2n)` if `2n ≤ L + 2`, and
`(L + 1)(L + 2)/2` otherwise. -/
def connDim (n L : ℕ) : ℕ :=
  if 2 * n ≤ L + 2 then n * (2 * L + 3 - 2 * n) else (L + 1) * (L + 2) / 2

/-! ### The number of places -/

/-- Helper: `(L + 1)(L + 2)` is even. -/
private theorem two_mul_tri_cd (L : ℕ) : 2 * ((L + 1) * (L + 2) / 2) = (L + 1) * (L + 2) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self (L + 1)).two_dvd

/-- The second formula holds for `2n ≥ L + 1`. -/
theorem connDim_of_le {n L : ℕ} (h : L + 1 ≤ 2 * n) : connDim n L = (L + 1) * (L + 2) / 2 := by
  have hT := two_mul_tri_cd L
  unfold connDim
  split_ifs with h'
  · -- `2n = L + 1` or `2n = L + 2`
    obtain h1 | h1 : L + 1 = 2 * n ∨ L + 2 = 2 * n := by omega
    · have h2 : 2 * L + 3 - 2 * n = L + 2 := by omega
      rw [h2]
      have h3 : 2 * (n * (L + 2)) = (L + 1) * (L + 2) := by rw [h1]; ring
      omega
    · have h2 : 2 * L + 3 - 2 * n = L + 1 := by omega
      rw [h2]
      have h3 : 2 * (n * (L + 1)) = (L + 1) * (L + 2) := by rw [h1]; ring
      omega
  · rfl

/-- Helper: the *border* of the paper: the first `n` columns and the last `n` rows. -/
private def border_cd (n L : ℕ) (q : ConnIdx L) : Prop := q.1.2.val < n ∨ L < q.1.1.val + n

/-- Helper: whether a place lies in the border is decidable. -/
private instance decBorder_cd (n L : ℕ) : DecidablePred (border_cd n L) := fun q => by
  unfold border_cd; infer_instance

/-- Helper: `∑_{k < M} (k + 1 - n)`, the size of the triangle `n ≤ j ≤ k < M`. -/
private theorem two_mul_sum_cd (n M : ℕ) :
    2 * ∑ k ∈ Finset.range M, (k + 1 - n) = (M - n) * (M - n + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    by_cases h : n ≤ M
    · obtain ⟨r, rfl⟩ : ∃ r, M = n + r := ⟨M - n, by omega⟩
      have h1 : n + r - n = r := by omega
      have h2 : n + r + 1 - n = r + 1 := by omega
      rw [h1, h2]
      ring
    · have h1 : M - n = 0 := by omega
      have h2 : M + 1 - n = 0 := by omega
      rw [h1, h2]

/-- Helper: the number of places outside the border is a triangular number. -/
private theorem two_mul_card_interior_cd (n L : ℕ) :
    2 * Fintype.card {q : ConnIdx L // ¬ border_cd n L q}
      = (L + 1 - n - n) * (L + 1 - n - n + 1) := by
  rw [← two_mul_sum_cd n (L + 1 - n)]
  congr 1
  -- row `k ≤ L - n` has the places `n ≤ j ≤ k`
  have h1 : ∑ k ∈ Finset.range (L + 1 - n), (k + 1 - n)
      = ((Finset.range (L + 1 - n)).sigma fun k => Finset.Ico n (k + 1)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun k _ => (Nat.card_Ico n (k + 1)).symm
  rw [h1, Fintype.card_subtype]
  refine Finset.card_bij (fun q _ => ⟨q.1.1.val, q.1.2.val⟩) ?_ ?_ ?_
  · intro q hq
    have hq' := (Finset.mem_filter.1 hq).2
    have hle : q.1.2.val ≤ q.1.1.val := q.2
    unfold border_cd at hq'
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
    dsimp only
    omega
  · intro q _ q' _ h
    have h2 := Sigma.mk.inj h
    exact Subtype.ext (Prod.ext (Fin.ext h2.1) (Fin.ext (eq_of_heq h2.2)))
  · rintro ⟨k, j⟩ h
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h
    dsimp only at h
    refine ⟨⟨(⟨k, by omega⟩, ⟨j, by omega⟩), Fin.mk_le_mk.2 (by omega)⟩, ?_, rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold border_cd
    dsimp only
    omega

/-- Helper: there are `(L + 1)(L + 2)/2` places. -/
private theorem card_connIdx_cd (L : ℕ) : Fintype.card (ConnIdx L) = (L + 1) * (L + 2) / 2 := by
  have h := two_mul_card_interior_cd 0 L
  have h1 : Fintype.card {q : ConnIdx L // ¬ border_cd 0 L q} = Fintype.card (ConnIdx L) := by
    refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun q => ?_)
    have := q.1.1.isLt
    unfold border_cd
    omega
  rw [h1, Nat.sub_zero, Nat.sub_zero] at h
  have hT := two_mul_tri_cd L
  have h2 : (L + 1) * (L + 1 + 1) = (L + 1) * (L + 2) := rfl
  omega

/-- Helper: **the border has `dim 𝒞_n` places.** -/
private theorem card_border_cd (n L : ℕ) :
    Fintype.card {q : ConnIdx L // border_cd n L q} = connDim n L := by
  have h1 := two_mul_card_interior_cd n L
  have h2 := Fintype.card_subtype_compl (fun q : ConnIdx L => border_cd n L q)
  have h3 := Fintype.card_subtype_le (fun q : ConnIdx L => border_cd n L q)
  rw [card_connIdx_cd] at h2 h3
  have hT := two_mul_tri_cd L
  by_cases h : L + 1 ≤ 2 * n
  · -- every place lies in the border
    rw [connDim_of_le h]
    have h4 : L + 1 - n - n = 0 := by omega
    rw [h4, Nat.zero_mul] at h1
    omega
  · -- the interior is a triangle with the side `L + 1 - 2n`
    obtain ⟨r, rfl⟩ : ∃ r, L = 2 * n + r := ⟨L - 2 * n, by omega⟩
    have h4 : 2 * n + r + 1 - n - n = r + 1 := by omega
    have h5 : 2 * (2 * n + r) + 3 - 2 * n = 2 * n + 2 * r + 3 := by omega
    unfold connDim
    rw [ite_eq_left (by omega), h5]
    rw [h4] at h1
    have h6 : (2 * n + r + 1) * (2 * n + r + 2)
        = (r + 1) * (r + 1 + 1) + 2 * (n * (2 * n + 2 * r + 3)) := by ring
    omega

/-! ### The derivative -/

/-- Helper: the derivative of `(a, b) ↦ C` at `p`: `Ċ_kj = ȧ_k b_j + a_k ḃ_j`. -/
private def connDeriv_cd {n L : ℕ} (p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) :
    ((Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) →ₗ[ℝ] (ConnIdx L → ℝ) where
  toFun v := fun q => v.1 q.1.1 ⬝ᵥ p.2 q.1.2 + p.1 q.1.1 ⬝ᵥ v.2 q.1.2
  map_add' v w := by
    ext q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct, dotProduct_add]
    ring
  map_smul' c v := by
    ext q
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_dotProduct, dotProduct_smul,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- Helper: the entries of the derivative. -/
private theorem connDeriv_apply_cd {n L : ℕ}
    (p v : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) (q : ConnIdx L) :
    connDeriv_cd p v q = v.1 q.1.1 ⬝ᵥ p.2 q.1.2 + p.1 q.1.1 ⬝ᵥ v.2 q.1.2 := rfl

/-- Helper: `(a, b) ↦ C` is analytic: its entries are polynomials. -/
private theorem analyticOnNhd_connFamily_cd (n L : ℕ) :
    AnalyticOnNhd ℝ (connFamily (n := n) (L := L)) Set.univ := by
  refine ContDiff.analyticOnNhd ?_
  unfold connFamily dotProduct
  fun_prop

/-- Helper: the derivative of a quadratic polynomial at `0`. -/
private theorem hasDerivAt_quad_cd (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => x + t * y + t ^ 2 * z) y 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x).fun_add
    (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const z)
  refine h.congr_deriv ?_
  norm_num

/-- Helper: the derivative of `connFamily`. -/
private theorem hasFDerivAt_connFamily_cd {n L : ℕ}
    (p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) :
    HasFDerivAt connFamily (LinearMap.toContinuousLinearMap (connDeriv_cd p)) p := by
  have hd : DifferentiableAt ℝ (connFamily (n := n) (L := L)) p :=
    (analyticOnNhd_connFamily_cd n L p (Set.mem_univ _)).differentiableAt
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  -- along the line `p + t v` the entries are quadratic in `t`
  have h1 : HasDerivAt (fun t : ℝ => connFamily (p + t • v)) (fderiv ℝ connFamily p v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      have hl' := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
      rw [one_smul] at hl'
      exact hl'
    refine HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt hl ?_
    rw [zero_smul, add_zero]
  refine h1.unique (hasDerivAt_pi.2 fun q => ?_)
  have h2 : (fun t : ℝ => connFamily (p + t • v) q) = fun t =>
      p.1 q.1.1 ⬝ᵥ p.2 q.1.2 + t * connDeriv_cd p v q + t ^ 2 * (v.1 q.1.1 ⬝ᵥ v.2 q.1.2) := by
    funext t
    show (p.1 q.1.1 + t • v.1 q.1.1) ⬝ᵥ (p.2 q.1.2 + t • v.2 q.1.2) = _
    rw [connDeriv_apply_cd]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h2]
  exact hasDerivAt_quad_cd _ _ _

/-- Helper: the range of the derivative is that of `connDeriv_cd`. -/
private theorem range_fderiv_connFamily_cd {n L : ℕ}
    (p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) :
    LinearMap.range (fderiv ℝ connFamily p).toLinearMap = LinearMap.range (connDeriv_cd p) := by
  rw [(hasFDerivAt_connFamily_cd p).fderiv]
  rfl

/-! ### The rank at a good point -/

/-- Helper: the first `n` of the vectors `v_0, …, v_L` (all of them if `n > L + 1`) can be paired
with some `x` to any given numbers, that is, they are linearly independent. -/
private def Frame_cd {n L : ℕ} (v : Fin (L + 1) → Fin n → ℝ) : Prop :=
  ∀ c : Fin (L + 1) → ℝ, ∃ x : Fin n → ℝ, ∀ j : Fin (L + 1), j.val < n → v j ⬝ᵥ x = c j

/-- Helper: the square matrix of the first `n ≤ L + 1` of the vectors `v_0, …, v_L`. -/
private def frameMat_cd {n L : ℕ} (hn : n ≤ L + 1) (v : Fin (L + 1) → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => v (Fin.castLE hn i)

/-- Helper: `n ≤ L + 1` vectors form a frame if and only if their matrix is invertible. -/
private theorem frame_iff_cd {n L : ℕ} (hn : n ≤ L + 1) (v : Fin (L + 1) → Fin n → ℝ) :
    Frame_cd v ↔ (frameMat_cd hn v).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro h c
    obtain ⟨x, hx⟩ := h fun j => if hj : j.val < n then c ⟨j.val, hj⟩ else 0
    refine ⟨x, funext fun i => (hx (Fin.castLE hn i) i.isLt).trans ?_⟩
    exact dite_eq_left i.isLt
  · intro h c
    obtain ⟨x, hx⟩ := h fun i => c (Fin.castLE hn i)
    exact ⟨x, fun j hj => congrFun hx ⟨j.val, hj⟩⟩

/-- Helper: a vector that is orthogonal to a frame of `n ≤ L + 1` vectors is zero. -/
private theorem Frame_cd.eq_zero {n L : ℕ} (hn : n ≤ L + 1) {v : Fin (L + 1) → Fin n → ℝ}
    (hv : Frame_cd v) {x : Fin n → ℝ} (hx : ∀ j : Fin (L + 1), j.val < n → v j ⬝ᵥ x = 0) :
    x = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero ((frame_iff_cd hn v).1 hv)
    (funext fun i => hx (Fin.castLE hn i) i.isLt)

/-- Helper: at a point where the first `n` columns and the last `n` rows are frames, all values of
the derivative on the border occur. -/
private theorem exists_border_cd {n L : ℕ}
    {p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)}
    (ha : Frame_cd fun k => p.1 k.rev) (hb : Frame_cd p.2) (c : ConnIdx L → ℝ) :
    ∃ v, ∀ q, border_cd n L q → connDeriv_cd p v q = c q := by
  -- `ȧ_k` with `ȧ_k b_j = c_kj` for `j < n`
  choose x hx using fun k : Fin (L + 1) =>
    hb fun j => if h : j ≤ k then c ⟨(k, j), h⟩ else 0
  -- `y_j` with `a_k y_j = c_kj - ȧ_k b_j` for the last `n` rows
  choose y hy using fun j : Fin (L + 1) =>
    ha fun i => (if h : j ≤ i.rev then c ⟨(i.rev, j), h⟩ else 0) - x i.rev ⬝ᵥ p.2 j
  refine ⟨(x, fun j => if j.val < n then 0 else y j), fun q hq => ?_⟩
  obtain ⟨⟨k, j⟩, hkj⟩ := q
  rw [connDeriv_apply_cd]
  dsimp only
  have hle : j ≤ k := hkj
  split_ifs with hj
  · -- a column `j < n`: here `ḃ_j = 0`
    rw [dotProduct_zero, add_zero, dotProduct_comm, hx k j hj, dite_eq_left hle]
  · -- one of the last `n` rows
    have hk : L < k.val + n := hq.resolve_left hj
    have h1 := hy j k.rev (by rw [Fin.val_rev]; omega)
    dsimp only at h1
    rw [Fin.rev_rev, dite_eq_left hle] at h1
    rw [h1]
    ring

/-- Helper: at such a point the derivative is determined by its values on the border, if
`2n ≤ L + 2`. -/
private theorem eq_zero_of_border_cd {n L : ℕ} (hn : 2 * n ≤ L + 2)
    {p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)}
    (ha : Frame_cd fun k => p.1 k.rev) (hb : Frame_cd p.2)
    {v : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)}
    (hv : ∀ q, border_cd n L q → connDeriv_cd p v q = 0) : connDeriv_cd p v = 0 := by
  have hn' : n ≤ L + 1 := by omega
  -- the matrix `X` with `a_k X = ȧ_k` for the last `n` rows
  choose x hx using fun s : Fin n => ha fun i => v.1 i.rev s
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s => x s r
  have hX : ∀ i : Fin (L + 1), i.val < n → p.1 i.rev ᵥ* X = v.1 i.rev := fun i hi =>
    funext fun s => hx s i hi
  -- `ḃ_j = -X b_j` for the columns `j ≤ L + 1 - n`
  have hB : ∀ j : Fin (L + 1), j.val + n ≤ L + 1 → v.2 j + X *ᵥ p.2 j = 0 := by
    intro j hj
    refine ha.eq_zero hn' fun i hi => ?_
    have h1 : j ≤ i.rev := by rw [Fin.le_def, Fin.val_rev]; omega
    have h2 := hv ⟨(i.rev, j), h1⟩ (Or.inr (by show L < i.rev.val + n; rw [Fin.val_rev]; omega))
    rw [connDeriv_apply_cd] at h2
    dsimp only at h2 ⊢
    rw [dotProduct_add, dotProduct_mulVec, hX i hi, add_comm]
    exact h2
  -- `ȧ_k = a_k X` for the rows `k ≥ n - 1`
  have hA : ∀ k : Fin (L + 1), n ≤ k.val + 1 → v.1 k - p.1 k ᵥ* X = 0 := by
    intro k hk
    refine hb.eq_zero hn' fun j hj => ?_
    have h1 : j ≤ k := by rw [Fin.le_def]; omega
    have h2 := hv ⟨(k, j), h1⟩ (Or.inl hj)
    rw [connDeriv_apply_cd] at h2
    dsimp only at h2
    rw [dotProduct_comm, sub_dotProduct, ← dotProduct_mulVec,
      eq_neg_of_add_eq_zero_right (hB j (by omega)), dotProduct_neg, sub_neg_eq_add]
    exact h2
  -- so `Ċ_kj = a_k X b_j - a_k X b_j = 0` outside the border
  funext q
  by_cases hq : border_cd n L q
  · exact hv q hq
  · have hle : q.1.2.val ≤ q.1.1.val := q.2
    unfold border_cd at hq
    rw [connDeriv_apply_cd, sub_eq_zero.1 (hA q.1.1 (by omega)),
      eq_neg_of_add_eq_zero_left (hB q.1.2 (by omega)), dotProduct_neg, ← dotProduct_mulVec]
    exact add_neg_cancel _

/-- Helper: the restriction of a family to the border. -/
private def toBorder_cd (n L : ℕ) :
    (ConnIdx L → ℝ) →ₗ[ℝ] ({q : ConnIdx L // border_cd n L q} → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val

/-- Helper: **at a point where the first `n` columns and the last `n` rows are frames, the rank is
at least `dim 𝒞_n`.** -/
private theorem connDim_le_rank_cd {n L : ℕ}
    {p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)}
    (ha : Frame_cd fun k => p.1 k.rev) (hb : Frame_cd p.2) :
    connDim n L ≤ Module.finrank ℝ (LinearMap.range (connDeriv_cd p)) := by
  -- the restriction to the border maps the range onto all families on the border
  have hsurj : Function.Surjective
      ((toBorder_cd n L).domRestrict (LinearMap.range (connDeriv_cd p))) := by
    intro c
    obtain ⟨v, hv⟩ := exists_border_cd ha hb
      fun q => if h : border_cd n L q then c ⟨q, h⟩ else 0
    refine ⟨⟨connDeriv_cd p v, v, rfl⟩, funext fun q => ?_⟩
    exact (hv q.1 q.2).trans (dite_eq_left q.2)
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card, card_border_cd] at h

/-- Helper: at such a point the rank is at most `dim 𝒞_n`, if `2n ≤ L + 2`. -/
private theorem rank_le_connDim_cd {n L : ℕ} (hn : 2 * n ≤ L + 2)
    {p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)}
    (ha : Frame_cd fun k => p.1 k.rev) (hb : Frame_cd p.2) :
    Module.finrank ℝ (LinearMap.range (connDeriv_cd p)) ≤ connDim n L := by
  -- the restriction to the border is injective on the range
  have hinj : Function.Injective
      ((toBorder_cd n L).domRestrict (LinearMap.range (connDeriv_cd p))) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨_, v, rfl⟩ hv
    refine Subtype.ext (eq_zero_of_border_cd hn ha hb fun q hq => ?_)
    exact congrFun (LinearMap.mem_ker.1 hv) ⟨q, hq⟩
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, card_border_cd] at h

/-! ### One good point, and the generic rank -/

/-- Helper: the vectors `𝟏, e_1, …, e_{n-1}, 0, …, 0`. -/
private def goodVec_cd (n L : ℕ) : Fin (L + 1) → Fin n → ℝ :=
  fun j i => if j.val = 0 then 1 else if i.val = j.val then 1 else 0

/-- Helper: the vectors `𝟏, e_1, …, e_{n-1}` are a frame. -/
private theorem frame_goodVec_cd (n L : ℕ) : Frame_cd (goodVec_cd n L) := by
  intro c
  rcases n with _ | m
  · exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  -- `x_i = c_i` for `i ≥ 1`, and `x_0 = c_0 - ∑_{i ≥ 1} c_i`
  let c' : Fin m → ℝ := fun i => if h : i.val + 1 < L + 1 then c ⟨i.val + 1, h⟩ else 0
  refine ⟨Fin.cons (c 0 - ∑ i, c' i) c', fun j hj => ?_⟩
  unfold dotProduct goodVec_cd
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h0 : j.val = 0
  · have hj0 : j = 0 := Fin.ext h0
    simp only [h0, ite_true, one_mul]
    rw [hj0, sub_add_cancel]
  · obtain ⟨r, hr⟩ : ∃ r, j.val = r + 1 := ⟨j.val - 1, by omega⟩
    have hrm : r < m := by omega
    have h1 : c' ⟨r, hrm⟩ = c j := by
      have h2 : r + 1 < L + 1 := by rw [← hr]; exact j.isLt
      exact (dite_eq_left h2).trans (congrArg c (Fin.ext hr.symm))
    have h2 : ∑ i : Fin m, (if (Fin.succ i).val = j.val then (1 : ℝ) else 0) * c' i
        = c' ⟨r, hrm⟩ := by
      rw [Finset.sum_eq_single (⟨r, hrm⟩ : Fin m)]
      · rw [ite_eq_left (by rw [Fin.val_succ, hr]), one_mul]
      · intro i _ hi
        rw [ite_eq_right (fun h => hi (Fin.ext (by
          rw [Fin.val_succ, hr] at h; exact Nat.succ.inj h))), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    have h3 : ¬ ((0 : Fin (m + 1)).val = j.val) := by rw [Fin.val_zero]; omega
    simp only [h0, h3, ite_false, zero_mul, zero_add]
    rw [h2, h1]

/-- The rank is at most `dim 𝒞_n` at all rows and columns. -/
theorem rank_connFamily_le (n L : ℕ)
    (p : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ connFamily p).toLinearMap) ≤ connDim n L := by
  by_cases h : 2 * n ≤ L + 2
  · have hn : n ≤ L + 1 := by omega
    -- the rank at almost every point is at least the rank at `p`
    have hae := Skips.ae_finrank_range_fderiv_ge_of_isPreconnected
      (Measure.addHaar : Measure ((Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)))
      isOpen_univ isPreconnected_univ (by rw [Set.compl_univ, measure_empty])
      (analyticOnNhd_connFamily_cd n L) (Set.mem_univ p)
    -- the points with two frames form an open set that is not empty
    let U : Set ((Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) :=
      {q | (frameMat_cd hn fun k => q.1 k.rev).det ≠ 0 ∧ (frameMat_cd hn q.2).det ≠ 0}
    have hU : IsOpen U := by
      refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const) (isOpen_ne_fun ?_ continuous_const)
      · exact Continuous.matrix_det (continuous_matrix fun i j => by
          unfold frameMat_cd; simp only [Matrix.of_apply]; fun_prop)
      · exact Continuous.matrix_det (continuous_matrix fun i j => by
          unfold frameMat_cd; simp only [Matrix.of_apply]; fun_prop)
    have hU' : U.Nonempty := by
      refine ⟨(fun k => goodVec_cd n L k.rev, goodVec_cd n L), ?_, ?_⟩
      · refine (frame_iff_cd hn _).1 ?_
        simp only [Fin.rev_rev]
        exact frame_goodVec_cd n L
      · exact (frame_iff_cd hn _).1 (frame_goodVec_cd n L)
    -- so there is a point with both properties
    obtain ⟨q, hqU, hq⟩ := (Measure.dense_of_ae hae).inter_open_nonempty U hU hU'
    refine le_trans hq ?_
    rw [range_fderiv_connFamily_cd]
    exact rank_le_connDim_cd h ((frame_iff_cd hn _).2 hqU.1) ((frame_iff_cd hn _).2 hqU.2)
  · -- the number of the lemma is the number of all places
    rw [connDim_of_le (by omega), ← card_connIdx_cd, ← Module.finrank_fintype_fun_eq_card ℝ]
    exact Submodule.finrank_le _

/-- **Lemma 8, the rank:** for almost all rows `a` and columns `b`, the derivative of
`(a, b) ↦ C` has the rank `dim 𝒞_n`. -/
theorem ae_rank_connFamily (n L : ℕ)
    (μ : Measure ((Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, Module.finrank ℝ (LinearMap.range (fderiv ℝ connFamily p).toLinearMap)
      = connDim n L := by
  have hae := Skips.ae_finrank_range_fderiv_ge_of_isPreconnected μ
    isOpen_univ isPreconnected_univ (by rw [Set.compl_univ, measure_empty])
    (analyticOnNhd_connFamily_cd n L)
    (Set.mem_univ ((fun k => goodVec_cd n L k.rev, goodVec_cd n L) :
      (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)))
  refine hae.mono fun p hp => le_antisymm (rank_connFamily_le n L p) (le_trans ?_ hp)
  rw [range_fderiv_connFamily_cd]
  refine connDim_le_rank_cd ?_ (frame_goodVec_cd n L)
  simp only [Fin.rev_rev]
  exact frame_goodVec_cd n L

/-! ### The two ends fixed -/

/-- Helper: the linear part of `(a, b) ↦ ((a, 𝟏^⊤), (𝟏, b))`. -/
private def endsLin_cd (n L : ℕ) : ((Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) →ₗ[ℝ]
    ((Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) where
  toFun v := (Fin.snoc v.1 (0 : Fin n → ℝ), Fin.cons (0 : Fin n → ℝ) v.2)
  map_add' v w := by
    refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
    · refine Fin.lastCases ?_ (fun ℓ => ?_) k
      · simp only [Prod.fst_add, Pi.add_apply, Fin.snoc_last, add_zero]
      · simp only [Prod.fst_add, Pi.add_apply, Fin.snoc_castSucc]
    · refine Fin.cases ?_ (fun ℓ => ?_) j
      · simp only [Prod.snd_add, Pi.add_apply, Fin.cons_zero, add_zero]
      · simp only [Prod.snd_add, Pi.add_apply, Fin.cons_succ]
  map_smul' c v := by
    refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
    · refine Fin.lastCases ?_ (fun ℓ => ?_) k
      · simp only [Prod.smul_fst, Pi.smul_apply, Fin.snoc_last, smul_zero]
      · simp only [Prod.smul_fst, Pi.smul_apply, Fin.snoc_castSucc, RingHom.id_apply]
    · refine Fin.cases ?_ (fun ℓ => ?_) j
      · simp only [Prod.smul_snd, Pi.smul_apply, Fin.cons_zero, smul_zero]
      · simp only [Prod.smul_snd, Pi.smul_apply, Fin.cons_succ, RingHom.id_apply]

/-- Helper: `(a, b) ↦ ((a, 𝟏^⊤), (𝟏, b))` is affine. -/
private theorem ends_eq_cd {n L : ℕ} (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    (readRows p.1, writeCols p.2) = (readRows 0, writeCols 0) + endsLin_cd n L p := by
  refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
  · show readRows p.1 k
      = readRows 0 k + (Fin.snoc p.1 (0 : Fin n → ℝ) : Fin (L + 1) → Fin n → ℝ) k
    unfold readRows
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · simp only [Fin.snoc_last, add_zero]
    · simp only [Fin.snoc_castSucc, Pi.zero_apply, zero_add]
  · show writeCols p.2 j
      = writeCols 0 j + (Fin.cons (0 : Fin n → ℝ) p.2 : Fin (L + 1) → Fin n → ℝ) j
    unfold writeCols
    refine Fin.cases ?_ (fun ℓ => ?_) j
    · simp only [Fin.cons_zero, add_zero]
    · simp only [Fin.cons_succ, Pi.zero_apply, zero_add]

/-- Helper: the derivative with the two ends fixed is the derivative with free ends, restricted to
the directions that do not move the ends. -/
private theorem hasFDerivAt_connFamilyEnds_cd {n L : ℕ}
    (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    HasFDerivAt connFamilyEnds (LinearMap.toContinuousLinearMap
      (connDeriv_cd (readRows p.1, writeCols p.2) ∘ₗ endsLin_cd n L)) p := by
  have h1 : HasFDerivAt (fun p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ) =>
      ((readRows p.1, writeCols p.2) : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)))
      (LinearMap.toContinuousLinearMap (endsLin_cd n L)) p := by
    have h2 := (LinearMap.toContinuousLinearMap (endsLin_cd n L)).hasFDerivAt (x := p)
    have h3 := h2.const_add ((readRows 0, writeCols 0) :
      (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ))
    exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ends_eq_cd q)
  have h4 := (hasFDerivAt_connFamily_cd (readRows p.1, writeCols p.2)).comp p h1
  exact h4

/-- Helper: the range of the derivative with the two ends fixed. -/
private theorem range_fderiv_connFamilyEnds_cd {n L : ℕ}
    (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap
      = LinearMap.range (connDeriv_cd (readRows p.1, writeCols p.2) ∘ₗ endsLin_cd n L) := by
  rw [(hasFDerivAt_connFamilyEnds_cd p).fderiv]
  rfl

/-- Helper: the map with fixed ends is analytic. -/
private theorem analyticOnNhd_connFamilyEnds_cd (n L : ℕ) :
    AnalyticOnNhd ℝ (connFamilyEnds (n := n) (L := L)) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ) =>
      ((readRows 0, writeCols 0) : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ))
        + LinearMap.toContinuousLinearMap (endsLin_cd n L) p) Set.univ :=
    analyticOnNhd_const.add (ContinuousLinearMap.analyticOnNhd _ _)
  have h2 := (analyticOnNhd_connFamily_cd n L).comp h1 (Set.mapsTo_univ _ _)
  refine h2.congr isOpen_univ fun p _ => ?_
  exact (congrArg connFamily (ends_eq_cd p)).symm

/-- Helper: numbers `X` with given column sums `α` and given row sums `β` of the same total. -/
private theorem exists_sums_cd {n : ℕ} (hn : 0 < n) (α β : Fin n → ℝ)
    (h : ∑ i, α i = ∑ i, β i) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, (1 : Fin n → ℝ) ᵥ* X = α ∧ X *ᵥ (1 : Fin n → ℝ) = β := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨Matrix.of fun r s => (β r + α s) / n - (∑ i, β i) / (n * n), ?_, ?_⟩
  · funext s
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.one_apply, one_mul]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- **The range of the derivative with the two ends fixed,** at all rows `a` and columns `b`: a
direction is in the range with fixed ends if and only if it is in the range with free ends and does
not move `C_{L+1,0}`. The change of basis `a_k ↦ a_k M⁻¹`, `b_j ↦ M b_j` of the proof of Lemma 8, to
first order, brings the moved ends back. -/
theorem range_fderiv_connFamilyEnds (n L : ℕ) (hn : 0 < n)
    (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) (Cd : ConnIdx L → ℝ) :
    Cd ∈ LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap ↔
      Cd ∈ LinearMap.range (fderiv ℝ connFamily (readRows p.1, writeCols p.2)).toLinearMap
        ∧ Cd (cornerIdx L) = 0 := by
  rw [range_fderiv_connFamilyEnds_cd, range_fderiv_connFamily_cd]
  have hlast : readRows p.1 (Fin.last L) = 1 := Fin.snoc_last _ _
  have hzero : writeCols p.2 0 = 1 := rfl
  constructor
  · -- fixed ends: `ȧ_{L+1} = 0` and `ḃ_0 = 0`
    rintro ⟨v, rfl⟩
    refine ⟨⟨endsLin_cd n L v, rfl⟩, ?_⟩
    rw [LinearMap.comp_apply, connDeriv_apply_cd]
    show (Fin.snoc v.1 (0 : Fin n → ℝ) : Fin (L + 1) → Fin n → ℝ) (Fin.last L) ⬝ᵥ _
      + _ ⬝ᵥ (Fin.cons (0 : Fin n → ℝ) v.2 : Fin (L + 1) → Fin n → ℝ) 0 = 0
    rw [Fin.snoc_last, Fin.cons_zero, zero_dotProduct, dotProduct_zero, add_zero]
  · rintro ⟨⟨v, rfl⟩, h0⟩
    rw [connDeriv_apply_cd] at h0
    have h1 : v.1 (Fin.last L) ⬝ᵥ 1 + 1 ⬝ᵥ v.2 0 = 0 := by
      rw [← hzero]
      nth_rewrite 2 [hzero]
      rw [← hlast]
      exact h0
    -- `X` with `𝟏^⊤ X = ȧ_{L+1}` and `X 𝟏 = -ḃ_0`
    obtain ⟨X, hX1, hX2⟩ := exists_sums_cd hn (v.1 (Fin.last L)) (-v.2 0) (by
      rw [dotProduct_one, one_dotProduct] at h1
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      linarith)
    -- `(ȧ - a X, ḃ + X b)` gives the same `Ċ` and does not move the ends
    refine ⟨(fun ℓ => v.1 ℓ.castSucc - p.1 ℓ ᵥ* X, fun ℓ => v.2 ℓ.succ + X *ᵥ p.2 ℓ), ?_⟩
    have ha : ∀ k, (Fin.snoc (fun ℓ => v.1 ℓ.castSucc - p.1 ℓ ᵥ* X) (0 : Fin n → ℝ) :
        Fin (L + 1) → Fin n → ℝ) k = v.1 k - readRows p.1 k ᵥ* X := by
      refine Fin.lastCases ?_ fun ℓ => ?_
      · rw [Fin.snoc_last, hlast, hX1, sub_self]
      · unfold readRows
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hb : ∀ j, (Fin.cons (0 : Fin n → ℝ) (fun ℓ => v.2 ℓ.succ + X *ᵥ p.2 ℓ) :
        Fin (L + 1) → Fin n → ℝ) j = v.2 j + X *ᵥ writeCols p.2 j := by
      refine Fin.cases ?_ fun ℓ => ?_
      · rw [Fin.cons_zero, hzero, hX2, add_neg_cancel]
      · unfold writeCols
        rw [Fin.cons_succ, Fin.cons_succ]
    funext q
    rw [LinearMap.comp_apply, connDeriv_apply_cd, connDeriv_apply_cd]
    refine (congrArg₂ (fun x y => x ⬝ᵥ writeCols p.2 q.1.2 + readRows p.1 q.1.1 ⬝ᵥ y)
      (ha q.1.1) (hb q.1.2)).trans ?_
    dsimp only
    rw [sub_dotProduct, dotProduct_add, dotProduct_mulVec]
    ring

/-- Helper: with the ends fixed the rank is smaller by one, at all rows and columns. -/
private theorem rank_connFamilyEnds_cd (n L : ℕ) (hn : 0 < n)
    (p : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap) + 1
      = Module.finrank ℝ (LinearMap.range
          (fderiv ℝ connFamily (readRows p.1, writeCols p.2)).toLinearMap) := by
  set R := LinearMap.range (fderiv ℝ connFamily (readRows p.1, writeCols p.2)).toLinearMap with hR
  -- the value at the corner, on the range with free ends; its kernel is the range with fixed ends
  let φ : R →ₗ[ℝ] ℝ := (LinearMap.proj (cornerIdx L)).domRestrict R
  have hker : (LinearMap.ker φ).map R.subtype
      = LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap := by
    ext Cd
    rw [range_fderiv_connFamilyEnds n L hn p Cd]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Cd, h1⟩, h2, rfl⟩
  -- it is not zero: `ȧ_{L+1} = 𝟏^⊤` moves the corner by `n`
  have hsurj : Function.Surjective φ := by
    refine LinearMap.surjective fun h0 => ?_
    have h1 : connDeriv_cd (readRows p.1, writeCols p.2)
        ((fun _ => 1, 0) : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ)) ∈ R := by
      rw [hR, range_fderiv_connFamily_cd]
      exact ⟨_, rfl⟩
    have h2 : connDeriv_cd (readRows p.1, writeCols p.2)
        ((fun _ => 1, 0) : (Fin (L + 1) → Fin n → ℝ) × (Fin (L + 1) → Fin n → ℝ))
        (cornerIdx L) = 0 := DFunLike.congr_fun h0 ⟨_, h1⟩
    rw [connDeriv_apply_cd] at h2
    have h3 : (1 : Fin n → ℝ) ⬝ᵥ 1 + readRows p.1 (Fin.last L) ⬝ᵥ (0 : Fin n → ℝ) = 0 := h2
    rw [dotProduct_zero, add_zero, one_dotProduct_one, Fintype.card_fin] at h3
    exact hn.ne' (Nat.cast_eq_zero.1 h3)
  have h4 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at h4
  rw [← hker, Submodule.finrank_map_subtype_eq, add_comm]
  exact h4

/-- **Lemma 8, with the two ends fixed:** the rank is smaller by one. -/
theorem ae_rank_connFamilyEnds (n L : ℕ) (hn : 0 < n)
    (μ : Measure ((Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, Module.finrank ℝ (LinearMap.range (fderiv ℝ connFamilyEnds p).toLinearMap) + 1
      = connDim n L := by
  -- the good point has the ends `b_0 = 𝟏` and `a_{L+1} = 𝟏^⊤`
  let p₀ : (Fin L → Fin n → ℝ) × (Fin L → Fin n → ℝ) :=
    (fun ℓ => goodVec_cd n L ℓ.castSucc.rev, fun ℓ => goodVec_cd n L ℓ.succ)
  have ha : readRows p₀.1 = fun k => goodVec_cd n L k.rev := by
    funext k
    unfold readRows
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · rw [Fin.snoc_last, Fin.rev_last]
      rfl
    · rw [Fin.snoc_castSucc]
  have hb : writeCols p₀.2 = goodVec_cd n L := by
    funext j
    unfold writeCols
    refine Fin.cases ?_ (fun ℓ => ?_) j
    · rfl
    · rw [Fin.cons_succ]
  have hae := Skips.ae_finrank_range_fderiv_ge_of_isPreconnected μ
    isOpen_univ isPreconnected_univ (by rw [Set.compl_univ, measure_empty])
    (analyticOnNhd_connFamilyEnds_cd n L) (Set.mem_univ p₀)
  refine hae.mono fun p hp => le_antisymm ?_ (le_trans ?_ (Nat.add_le_add_right hp 1))
  · rw [rank_connFamilyEnds_cd n L hn p]
    exact rank_connFamily_le n L _
  · rw [rank_connFamilyEnds_cd n L hn p₀, range_fderiv_connFamily_cd, ha, hb]
    refine connDim_le_rank_cd ?_ (frame_goodVec_cd n L)
    simp only [Fin.rev_rev]
    exact frame_goodVec_cd n L

/-! ### The image with the two ends fixed -/

/-- Helper: a change of basis `a_k ↦ a_k M⁻¹`, `b_j ↦ M b_j` keeps the family. -/
private theorem connFamily_cob_cd {n L : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} (h : N * M = 1)
    (a b : Fin (L + 1) → Fin n → ℝ) :
    connFamily (fun k => a k ᵥ* N, fun j => M *ᵥ b j) = connFamily (a, b) := by
  funext q
  show (a q.1.1 ᵥ* N) ⬝ᵥ (M *ᵥ b q.1.2) = a q.1.1 ⬝ᵥ b q.1.2
  rw [← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

/-- Helper: if `α u = n`, there is an invertible `M` with `M u = 𝟏` and `α M⁻¹ = 𝟏^⊤`. -/
private theorem exists_cob_ends_cd {n : ℕ} (hn : 0 < n) {α u : Fin n → ℝ} (h : α ⬝ᵥ u = n) :
    ∃ M N : Matrix (Fin n) (Fin n) ℝ, N * M = 1 ∧ M *ᵥ u = 1 ∧ α ᵥ* N = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- first an invertible `M₁` with `M₁ u = 𝟏`
  have hu : u ≠ 0 := fun h0 => hn' (by rw [← h, h0, dotProduct_zero])
  have h1 : (1 : Fin n → ℝ) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 ⟨0, hn⟩)
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hu h1
  let M₁ := LinearMap.toMatrix' A.toLinearEquiv.toLinearMap
  let N₁ := LinearMap.toMatrix' A.symm.toLinearEquiv.toLinearMap
  have hNM : N₁ * M₁ = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun x => A.symm_apply_apply x)
  have hMu : M₁ *ᵥ u = 1 := (LinearMap.toMatrix'_mulVec _ _).trans hA
  -- then `M₂ = 1 + 𝟏 γ / n` with `γ = α M₁⁻¹ - 𝟏^⊤`; it keeps `𝟏`, because `γ 𝟏 = 0`
  let γ : Fin n → ℝ := α ᵥ* N₁ - 1
  have hγ : γ ⬝ᵥ 1 = 0 := by
    show (α ᵥ* N₁ - 1) ⬝ᵥ 1 = 0
    rw [sub_dotProduct, ← hMu, ← dotProduct_mulVec, mulVec_mulVec, hNM, one_mulVec, h, hMu,
      one_dotProduct_one, Fintype.card_fin, sub_self]
  let P : Matrix (Fin n) (Fin n) ℝ := (n : ℝ)⁻¹ • vecMulVec 1 γ
  have hPP : P * P = 0 := by
    show ((n : ℝ)⁻¹ • vecMulVec 1 γ) * ((n : ℝ)⁻¹ • vecMulVec 1 γ) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hγ]
    simp
  have hP1 : P *ᵥ 1 = 0 := by
    show ((n : ℝ)⁻¹ • vecMulVec 1 γ) *ᵥ 1 = 0
    rw [smul_mulVec, vecMulVec_mulVec, hγ]
    simp
  have h1P : (1 : Fin n → ℝ) ᵥ* P = γ := by
    show (1 : Fin n → ℝ) ᵥ* ((n : ℝ)⁻¹ • vecMulVec 1 γ) = γ
    rw [vecMul_smul, vecMul_vecMulVec, one_dotProduct_one, Fintype.card_fin, smul_smul,
      inv_mul_cancel₀ hn', one_smul]
  have hγP : γ ᵥ* P = 0 := by
    show γ ᵥ* ((n : ℝ)⁻¹ • vecMulVec 1 γ) = 0
    rw [vecMul_smul, vecMul_vecMulVec, hγ, zero_smul, smul_zero]
  refine ⟨(1 + P) * M₁, N₁ * (1 - P), ?_, ?_, ?_⟩
  · have h2 : (1 - P) * (1 + P) = 1 := by
      rw [sub_mul, mul_add, mul_add, hPP, one_mul, one_mul, mul_one]
      abel
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), h2, Matrix.one_mul, hNM]
  · rw [← mulVec_mulVec, hMu, add_mulVec, one_mulVec, hP1, add_zero]
  · have h2 : α ᵥ* N₁ = 1 + γ := (add_sub_cancel _ _).symm
    rw [← vecMul_vecMul, h2, vecMul_sub, vecMul_one, add_vecMul, h1P, hγP]
    abel

/-- **Lemma 8, the image:** the families with the ends `b_0 = 𝟏` and `a_{L+1} = 𝟏^⊤` are the
families of `𝒞_n` with `C_{L+1,0} = n`. -/
theorem range_connFamilyEnds (n L : ℕ) (hn : 0 < n) :
    Set.range (connFamilyEnds (n := n) (L := L))
      = {C | C ∈ Set.range (connFamily (n := n) (L := L)) ∧ C (cornerIdx L) = n} := by
  ext C
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    show readRows p.1 (Fin.last L) ⬝ᵥ (1 : Fin n → ℝ) = n
    unfold readRows
    rw [Fin.snoc_last, one_dotProduct_one, Fintype.card_fin]
  · rintro ⟨⟨⟨a, b⟩, rfl⟩, h0⟩
    -- the change of basis that brings the ends to `𝟏^⊤` and `𝟏`
    obtain ⟨M, N, hNM, hu, hα⟩ := exists_cob_ends_cd hn h0
    refine ⟨(fun ℓ => a ℓ.castSucc ᵥ* N, fun ℓ => M *ᵥ b ℓ.succ), ?_⟩
    rw [← connFamily_cob_cd hNM a b]
    refine congrArg connFamily (Prod.ext (funext fun k => ?_) (funext fun j => ?_))
    · show readRows (fun ℓ => a ℓ.castSucc ᵥ* N) k = a k ᵥ* N
      unfold readRows
      refine Fin.lastCases ?_ (fun ℓ => ?_) k
      · rw [Fin.snoc_last]
        exact hα.symm
      · rw [Fin.snoc_castSucc]
    · refine Fin.cases ?_ (fun ℓ => ?_) j
      · exact hu.symm
      · rfl

/-! ### The arithmetic of `e(n, L)` -/

/-- **The number `e(n, L)` of Theorem 4:** `(n - 1)(2L - 2n + 1)` if `2n ≤ L + 1`, and
`L (L - 1)/2` otherwise. -/
def staticGain (n L : ℕ) : ℕ :=
  if 2 * n ≤ L + 1 then (n - 1) * (2 * L - 2 * n + 1) else L * (L - 1) / 2

/-- The end of the proof of Theorem 4: `dim 𝒞_n - (2L + 1) = e(n, L)`. -/
theorem connDim_eq (n L : ℕ) (hn : 0 < n) : connDim n L = staticGain n L + (2 * L + 1) := by
  by_cases h : 2 * n ≤ L + 1
  · -- both numbers are given by their first formula
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, L = 2 * m + 1 + r := ⟨L - (2 * m + 1), by omega⟩
    unfold connDim staticGain
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have h1 : 2 * (2 * m + 1 + r) + 3 - 2 * (m + 1) = 2 * m + 2 * r + 3 := by omega
    have h2 : 2 * (2 * m + 1 + r) - 2 * (m + 1) + 1 = 2 * m + 2 * r + 1 := by omega
    rw [h1, h2, Nat.add_sub_cancel]
    ring
  · -- both numbers are given by their second formula
    rw [connDim_of_le (by omega)]
    unfold staticGain
    rw [ite_eq_right h]
    have hT := two_mul_tri_cd L
    rcases L with _ | K
    · rfl
    · have h1 : 2 * ((K + 1) * (K + 1 - 1) / 2) = (K + 1) * K := by
        rw [Nat.add_sub_cancel, mul_comm (K + 1) K]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self K).two_dvd
      have h2 : (K + 1 + 1) * (K + 1 + 2) = (K + 1) * K + 2 * (2 * (K + 1) + 1) := by ring
      omega

end HyperLatent
