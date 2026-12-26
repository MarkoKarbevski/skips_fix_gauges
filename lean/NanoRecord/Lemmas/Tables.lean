import SkipsLean.Imports

/-!
# Tables behind affine coefficients

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"Tables behind affine coefficients".

"Let `n, r, m, p ≥ 1`. Let `Y_1, …, Y_p ∈ ℝ^{n×r}` be matrices, the *tables*, let
`w_1, …, w_p ∈ ℝᵐ` be columns and `b_1, …, b_p` numbers, and for a row `h ∈ ℝᵐ` let
`Φ(h) = Σ_k (h w_k + b_k) Y_k ∈ ℝ^{n×r}`. Let `A` be the `(m+1) × p` matrix whose first row is
`b̄ᵀ = (b_1, …, b_p)` and whose column `k` continues with `w_k`. Assume that `Y_1, …, Y_p` are
linearly independent and that `A` has rank `p`. Let `(Y'_k, w'_k, b'_k)` be an arbitrary second set
of data, with `Φ'` and `A'` defined in the same way.
(i) We have `Φ' = Φ` on an open set of `h` if and only if there is `M ∈ GL(p)` with
`Y'_a = Σ_c M_ac Y_c` for all `a` and `A' = A M⁻¹`. This `M` is unique.
(ii) Let `F ⊆ {1, …, p}`. The second sets of data with `Φ' = Φ` on an open set, `Y'_k = Y_k` for
all `k ∉ F` and `b'_k = b_k` for all `k` are those of (i) for the matrices `M ∈ GL(p)` whose rows
`k ∉ F` are rows of the identity and with `Mᵀ b̄ = b̄`. If `b_k ≠ 0` for some `k ∈ F`, these `M`
form a manifold of dimension `(|F| − 1) p`."

The column `k` of `A` is the pair `(b k, w k)`, so "`A` has rank `p`" says that these `p` pairs
are linearly independent, and `A' = A M⁻¹` is written as `A = A' M`:
`(b c, w c) = Σ_a M a c • (b' a, w' a)` for all `c`. An open set is a nonempty open set.

* `tableSum`: the function `Φ`.
* `tables_iff`: part (i), with the uniqueness of `M`.
* `tables_fixed_iff`: part (ii), the matrices.
* `fixedDirections`, `sub_one_mem_fixedDirections_iff`, `finrank_fixedDirections`: part (ii), the
  dimension. The matrices `M` of (ii) are the invertible matrices of an affine space through the
  identity; its space of directions, the matrices `N` whose rows `k ∉ F` vanish and with
  `Nᵀ b̄ = 0`, has the dimension `(|F| − 1) p`.
* `isOpen_isUnit_fixedDirections`: the invertible matrices of this affine space are an open
  subset of it, which contains the identity; this is how they form a manifold of that dimension.
-/

namespace NanoRecord

open Matrix

variable {n r m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]

/-- `Φ(h) = Σ_k (h w_k + b_k) Y_k`. -/
def tableSum (Y : p → Matrix n r ℝ) (w : p → m → ℝ) (b : p → ℝ) (h : m → ℝ) : Matrix n r ℝ :=
  ∑ k, (h ⬝ᵥ w k + b k) • Y k

omit [DecidableEq p] in
/-- The coefficients of an affine function that vanishes on a nonempty open set are zero. -/
private lemma affine_eq_zero {U : Set (m → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (u : m → ℝ) (d : ℝ) (h : ∀ x ∈ U, x ⬝ᵥ u + d = 0) : u = 0 ∧ d = 0 := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hu : u = 0 := by
    funext j
    have hc : Continuous fun t : ℝ => x + t • (Pi.single j 1 : m → ℝ) := by fun_prop
    have hmem : ∀ᶠ t in nhds (0 : ℝ), x + t • (Pi.single j 1 : m → ℝ) ∈ U :=
      hc.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hx))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmem
    have h1 := h _ (hball (y := ε / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith))
    have h0 := h x hx
    rw [add_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul] at h1
    have h2 : ε / 2 * u j = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  refine ⟨hu, ?_⟩
  have h0 := h x hx
  rwa [hu, dotProduct_zero, zero_add] at h0

omit [DecidableEq p] in
/-- Step 1 of the proof: equal functions `Φ` have equal coefficients. -/
private lemma coeff_eq (Y Y' : p → Matrix n r ℝ) (w w' : p → m → ℝ) (b b' : p → ℝ)
    {U : Set (m → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, tableSum Y' w' b' x = tableSum Y w b x) :
    (∑ k, b' k • Y' k = ∑ k, b k • Y k) ∧
      ∀ j, ∑ k, w' k j • Y' k = ∑ k, w k j • Y k := by
  have key : ∀ i l, (fun j => ∑ k, w' k j * Y' k i l - ∑ k, w k j * Y k i l) = 0 ∧
      ∑ k, b' k * Y' k i l - ∑ k, b k * Y k i l = 0 := by
    intro i l
    refine affine_eq_zero hU hne _ _ fun x hx => ?_
    have h1 := congrFun (congrFun (h x hx) i) l
    simp only [tableSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib] at h1
    have h2 : ∀ (v : p → m → ℝ) (Z : p → Matrix n r ℝ),
        ∑ j, x j * ∑ k, v k j * Z k i l = ∑ k, x ⬝ᵥ v k * Z k i l := by
      intro v Z
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    have h3 : (x ⬝ᵥ fun j => ∑ k, w' k j * Y' k i l - ∑ k, w k j * Y k i l) =
        ∑ k, x ⬝ᵥ w' k * Y' k i l - ∑ k, x ⬝ᵥ w k * Y k i l := by
      rw [← h2 w' Y', ← h2 w Y, ← Finset.sum_sub_distrib]
      simp only [dotProduct, mul_sub]
    rw [h3]
    linarith
  constructor
  · ext i l
    simpa [Matrix.sum_apply, sub_eq_zero] using (key i l).2
  · intro j
    ext i l
    simpa [Matrix.sum_apply, sub_eq_zero] using congrFun (key i l).1 j

omit [DecidableEq p] in
/-- Coefficients with respect to linearly independent tables are unique. -/
private lemma coeff_unique {V : Type*} [AddCommGroup V] [Module ℝ V] {Y : p → V}
    (hY : LinearIndependent ℝ Y) {f g : p → ℝ} (h : ∑ c, f c • Y c = ∑ c, g c • Y c) :
    f = g := by
  have h1 := Fintype.linearIndependent_iff.1 hY (fun c => f c - g c) (by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext c
  exact sub_eq_zero.1 (h1 c)

omit [DecidableEq p] in
private lemma sum_comp {V q : Type*} [AddCommGroup V] [Module ℝ V] (Y Y' : p → V)
    (M : Matrix p p ℝ) (hM : ∀ a, Y' a = ∑ c, M a c • Y c) (B : Matrix q p ℝ) (i : q) :
    ∑ a, B i a • Y' a = ∑ c, (B * M) i c • Y c := by
  simp only [hM, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

/-- Step 2 of the proof: `A' Z' = A Z` gives an invertible `M` with `Z' = M Z`, `A = A' M`. -/
private lemma exists_matrix {V q : Type*} [Fintype q] [AddCommGroup V] [Module ℝ V]
    (Y Y' : p → V) (A A' : Matrix q p ℝ) (hY : LinearIndependent ℝ Y)
    (hA : Function.Injective A.mulVec)
    (h : ∀ i, ∑ k, A' i k • Y' k = ∑ k, A i k • Y k) :
    ∃ M : Matrix p p ℝ, IsUnit M.det ∧ (∀ a, Y' a = ∑ c, M a c • Y c) ∧ A = A' * M := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' A)
    (LinearMap.ker_eq_bot.2 hA)
  have hB : LinearMap.toMatrix' g * A = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h1
  set B := LinearMap.toMatrix' g
  have hN : ∀ k, Y k = ∑ a, (B * A') k a • Y' a := by
    intro k
    have h1 : ∑ i, B k i • ∑ a, A' i a • Y' a = ∑ i, B k i • ∑ a, A i a • Y a := by
      simp only [h]
    have h2 : ∀ (C : Matrix q p ℝ) (Z : p → V),
        ∑ i, B k i • ∑ a, C i a • Z a = ∑ a, (B * C) k a • Z a := by
      intro C Z
      simp only [Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    rw [h2, h2, hB] at h1
    rw [h1]
    simp [Matrix.one_apply]
  have hle : Submodule.span ℝ (Set.range Y) ≤ Submodule.span ℝ (Set.range Y') := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, hN k]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range Y')) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range Y')
  have hspan : Submodule.span ℝ (Set.range Y) = Submodule.span ℝ (Set.range Y') := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [finrank_span_eq_card hY]
    exact finrank_range_le_card Y'
  have hex : ∀ a, ∃ f : p → ℝ, ∑ c, f c • Y c = Y' a := by
    intro a
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).1 ?_
    rw [hspan]
    exact Submodule.subset_span ⟨a, rfl⟩
  choose f hf using hex
  let M : Matrix p p ℝ := Matrix.of f
  have hM : ∀ a, Y' a = ∑ c, M a c • Y c := fun a => (hf a).symm
  refine ⟨M, ?_, hM, ?_⟩
  · have hNM : (B * A') * M = 1 := by
      ext k c
      refine congrFun (coeff_unique hY (f := ((B * A') * M) k)
        (g := (1 : Matrix p p ℝ) k) ?_) c
      rw [← sum_comp Y Y' M hM, ← hN k]
      simp [Matrix.one_apply]
    exact Matrix.isUnit_det_of_left_inverse hNM
  · ext i c
    refine congrFun (coeff_unique hY (f := A i) (g := (A' * M) i) ?_) c
    rw [← sum_comp Y Y' M hM, h i]

omit [Fintype m] [DecidableEq p] in
/-- The equation `A = A' M`, by its first row and its other rows. -/
private lemma pair_iff (w w' : p → m → ℝ) (b b' : p → ℝ) (M : Matrix p p ℝ) (c : p) :
    (b c, w c) = ∑ a, M a c • (b' a, w' a) ↔
      b c = ∑ a, M a c * b' a ∧ ∀ j, w c j = ∑ a, M a c * w' a j := by
  rw [Prod.ext_iff, funext_iff]
  simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

omit [DecidableEq p] in
/-- The direction of part (i) from the matrix to the functions, for all `h`. -/
private lemma tableSum_eq (Y Y' : p → Matrix n r ℝ) (w w' : p → m → ℝ) (b b' : p → ℝ)
    (M : Matrix p p ℝ) (hM : ∀ a, Y' a = ∑ c, M a c • Y c)
    (hw : ∀ c, (b c, w c) = ∑ a, M a c • (b' a, w' a)) (h : m → ℝ) :
    tableSum Y' w' b' h = tableSum Y w b h := by
  have h1 := sum_comp Y Y' M hM (Matrix.of fun (_ : Unit) a => h ⬝ᵥ w' a + b' a) ()
  simp only [Matrix.of_apply] at h1
  rw [tableSum, h1, tableSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨h2, h3⟩ := (pair_iff w w' b b' M c).1 (hw c)
  congr 1
  have h4 : h ⬝ᵥ w c = ∑ a, h ⬝ᵥ w' a * M a c := by
    simp only [dotProduct, h3, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h4, h2, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.of_apply]; ring

/-- The direction of part (i) from the functions to the matrix. -/
private lemma exists_of_eqOn (Y Y' : p → Matrix n r ℝ) (w w' : p → m → ℝ) (b b' : p → ℝ)
    (hY : LinearIndependent ℝ Y) (hA : LinearIndependent ℝ fun k => (b k, w k))
    {U : Set (m → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, tableSum Y' w' b' x = tableSum Y w b x) :
    ∃ M : Matrix p p ℝ, IsUnit M.det ∧ (∀ a, Y' a = ∑ c, M a c • Y c) ∧
      ∀ c, (b c, w c) = ∑ a, M a c • (b' a, w' a) := by
  obtain ⟨h1, h2⟩ := coeff_eq Y Y' w w' b b' hU hne h
  let A : Matrix (Option m) p ℝ := Matrix.of fun i k => i.elim (b k) (w k)
  let A' : Matrix (Option m) p ℝ := Matrix.of fun i k => i.elim (b' k) (w' k)
  have hinj : Function.Injective A.mulVec := by
    rw [Matrix.mulVec_injective_iff, Fintype.linearIndependent_iff]
    intro g hg
    refine Fintype.linearIndependent_iff.1 hA g ?_
    refine Prod.ext ?_ (funext fun j => ?_)
    · have h3 : ∑ k, g k * b k = 0 := by
        have h4 := congrFun hg none
        rw [Finset.sum_apply] at h4
        exact h4
      simpa [Prod.fst_sum] using h3
    · have h3 : ∑ k, g k * w k j = 0 := by
        have h4 := congrFun hg (some j)
        rw [Finset.sum_apply] at h4
        exact h4
      simpa [Prod.snd_sum, Finset.sum_apply] using h3
  obtain ⟨M, hdet, hM, hAM⟩ := exists_matrix Y Y' A A' hY hinj (by
    rintro (_ | j)
    · exact h1
    · exact h2 j)
  refine ⟨M, hdet, hM, fun c => (pair_iff w w' b b' M c).2 ⟨?_, fun j => ?_⟩⟩
  · have h3 := congrFun (congrFun hAM none) c
    rw [Matrix.mul_apply] at h3
    exact h3.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  · have h3 := congrFun (congrFun hAM (some j)) c
    rw [Matrix.mul_apply] at h3
    exact h3.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)

/-- **Part (i).** Let the tables `Y` be linearly independent and let `A` have rank `p`. A second
set of data gives the same function `Φ` on a nonempty open set if and only if
`Y'_a = Σ_c M_ac Y_c` and `A = A' M` for an invertible matrix `M`, and this `M` is unique. -/
theorem tables_iff (Y Y' : p → Matrix n r ℝ) (w w' : p → m → ℝ) (b b' : p → ℝ)
    (hY : LinearIndependent ℝ Y) (hA : LinearIndependent ℝ fun k => (b k, w k))
    {U : Set (m → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    (∀ h ∈ U, tableSum Y' w' b' h = tableSum Y w b h) ↔
      ∃! M : Matrix p p ℝ, IsUnit M.det ∧ (∀ a, Y' a = ∑ c, M a c • Y c) ∧
        ∀ c, (b c, w c) = ∑ a, M a c • (b' a, w' a) := by
  constructor
  · intro h
    obtain ⟨M, hdet, hM, hw⟩ := exists_of_eqOn Y Y' w w' b b' hY hA hU hne h
    refine ⟨M, ⟨hdet, hM, hw⟩, ?_⟩
    rintro M' ⟨-, hM', -⟩
    ext a c
    exact congrFun (coeff_unique hY (f := M' a) (g := M a) ((hM' a).symm.trans (hM a))) c
  · rintro ⟨M, ⟨-, hM, hw⟩, -⟩ x -
    exact tableSum_eq Y Y' w w' b b' M hM hw x

/-- **Part (ii), the matrices.** Under the hypotheses of part (i), a second set of data has the
same `Φ` on a nonempty open set, the same tables `Y_k` for `k ∉ F` and the same numbers `b_k`
if and only if it is given, as in part (i), by an invertible matrix `M` whose rows `k ∉ F` are
rows of the identity and with `Mᵀ b̄ = b̄`. -/
theorem tables_fixed_iff (Y Y' : p → Matrix n r ℝ) (w w' : p → m → ℝ) (b b' : p → ℝ)
    (hY : LinearIndependent ℝ Y) (hA : LinearIndependent ℝ fun k => (b k, w k))
    {U : Set (m → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (F : Set p) :
    ((∀ h ∈ U, tableSum Y' w' b' h = tableSum Y w b h) ∧ (∀ k, k ∉ F → Y' k = Y k) ∧ b' = b) ↔
      ∃ M : Matrix p p ℝ, IsUnit M.det ∧ (∀ a, Y' a = ∑ c, M a c • Y c) ∧
        (∀ c, (b c, w c) = ∑ a, M a c • (b' a, w' a)) ∧
        (∀ k, k ∉ F → ∀ c, M k c = (1 : Matrix p p ℝ) k c) ∧ Mᵀ *ᵥ b = b := by
  constructor
  · rintro ⟨h, hF, rfl⟩
    obtain ⟨M, hdet, hM, hw⟩ := exists_of_eqOn Y Y' w w' b' b' hY hA hU hne h
    refine ⟨M, hdet, hM, hw, fun k hk c => ?_, ?_⟩
    · refine congrFun (coeff_unique hY (f := M k) (g := (1 : Matrix p p ℝ) k) ?_) c
      rw [← hM k, hF k hk]
      simp [Matrix.one_apply]
    · funext c
      exact ((pair_iff w w' b' b' M c).1 (hw c)).1.symm
  · rintro ⟨M, hdet, hM, hw, hF, hb⟩
    refine ⟨fun x _ => tableSum_eq Y Y' w w' b b' M hM hw x, fun k hk => ?_, ?_⟩
    · rw [hM k]
      simp [hF k hk, Matrix.one_apply]
    · have h1 : Mᵀ *ᵥ b' = b := by
        funext c
        exact ((pair_iff w w' b b' M c).1 (hw c)).1.symm
      have hinj : Function.Injective Mᵀ.mulVec :=
        Matrix.mulVec_injective_of_isUnit
          ((Matrix.isUnit_iff_isUnit_det _).2 (by rwa [Matrix.det_transpose]))
      exact hinj (h1.trans hb.symm)

/-- The directions of the affine space of part (ii): the matrices `N` whose rows `k ∉ F` vanish
and with `Nᵀ b̄ = 0`. -/
def fixedDirections (F : Set p) (b : p → ℝ) : Submodule ℝ (Matrix p p ℝ) where
  carrier := {N | (∀ k, k ∉ F → ∀ c, N k c = 0) ∧ Nᵀ *ᵥ b = 0}
  add_mem' := by
    rintro N N' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun k hk c => by rw [Matrix.add_apply, h1 k hk c, h1' k hk c, add_zero], ?_⟩
    rw [Matrix.transpose_add, Matrix.add_mulVec, h2, h2', add_zero]
  zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro a N ⟨h1, h2⟩
    refine ⟨fun k hk c => by rw [Matrix.smul_apply, h1 k hk c, smul_zero], ?_⟩
    rw [Matrix.transpose_smul, Matrix.smul_mulVec, h2, smul_zero]

/-- The equation of one column of a direction: `Σ_{a ∈ F} x_a b_a = 0`. -/
private def columnForm (F : Set p) [Fintype F] (b : p → ℝ) : (F → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k : F, x k * b k
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

omit [DecidableEq p] in
private lemma sum_subtype_eq (F : Set p) [Fintype F] (b x : p → ℝ) (hx : ∀ k, k ∉ F → x k = 0) :
    ∑ k : F, x k * b k = ∑ k, x k * b k := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ F)) (by simp) fun k => x k * b k]
  refine Finset.sum_filter_of_ne fun k _ hk => ?_
  by_contra hkF
  exact hk (by rw [hx k hkF, zero_mul])

open Classical in
/-- A direction is a family of `p` columns, each in the kernel of `columnForm`. -/
private noncomputable def directionsEquiv (F : Set p) (b : p → ℝ) :
    fixedDirections F b ≃ₗ[ℝ] (p → LinearMap.ker (columnForm F b)) where
  toFun N c := ⟨fun k => N.1 k c, by
    have h := congrFun N.2.2 c
    rw [LinearMap.mem_ker]
    exact (sum_subtype_eq F b (fun k => N.1 k c) fun k hk => N.2.1 k hk c).trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun k c => if hk : k ∈ F then (f c).1 ⟨k, hk⟩ else 0, by
    refine ⟨fun k hk c => by simp [hk], funext fun c => ?_⟩
    have h := (f c).2
    rw [LinearMap.mem_ker] at h
    refine Eq.trans ?_ h
    refine (sum_subtype_eq F b
      (fun k => if hk : k ∈ F then (f c).1 ⟨k, hk⟩ else 0) fun k hk => by simp [hk]).symm.trans ?_
    exact Finset.sum_congr rfl fun k _ => by simp⟩
  left_inv N := by
    ext k c
    by_cases hk : k ∈ F
    · simp [hk]
    · simp [hk, N.2.1 k hk c]
  right_inv f := by
    funext c
    ext k
    simp

/-- The two conditions of part (ii) on a matrix `M` say that `M - 1` is a direction. -/
theorem sub_one_mem_fixedDirections_iff (F : Set p) (b : p → ℝ) (M : Matrix p p ℝ) :
    ((∀ k, k ∉ F → ∀ c, M k c = (1 : Matrix p p ℝ) k c) ∧ Mᵀ *ᵥ b = b) ↔
      M - 1 ∈ fixedDirections F b := by
  show _ ↔ (∀ k, k ∉ F → ∀ c, (M - 1) k c = 0) ∧ (M - 1)ᵀ *ᵥ b = 0
  simp only [Matrix.sub_apply, sub_eq_zero, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.sub_mulVec, Matrix.one_mulVec]

/-- **Part (ii), the dimension.** If `b_k ≠ 0` for some `k ∈ F`, the space of directions has the
dimension `(|F| − 1) p`. -/
theorem finrank_fixedDirections (F : Set p) (b : p → ℝ) (hb : ∃ k ∈ F, b k ≠ 0) :
    Module.finrank ℝ (fixedDirections F b) = (Nat.card F - 1) * Fintype.card p := by
  classical
  obtain ⟨k, hk, hbk⟩ := hb
  have hsurj : Function.Surjective (columnForm F b) := by
    refine LinearMap.surjective fun h0 => hbk ?_
    have h1 := LinearMap.congr_fun h0 (Pi.single ⟨k, hk⟩ 1)
    simpa [columnForm, Pi.single_apply] using h1
  have h2 := LinearMap.finrank_range_add_finrank_ker (columnForm F b)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h2
  have h3 : Module.finrank ℝ (LinearMap.ker (columnForm F b)) = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card]
    omega
  rw [(directionsEquiv F b).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, h3,
    Finset.card_univ, smul_eq_mul, mul_comm]


/-- **Part (ii), the manifold.** The directions `N` for which `1 + N` is invertible form an open
subset of the space of directions, and `N = 0` is one of them. -/
theorem isOpen_isUnit_fixedDirections (F : Set p) (b : p → ℝ) :
    IsOpen {N : fixedDirections F b | IsUnit (1 + (N : Matrix p p ℝ)).det} ∧
      IsUnit (1 + ((0 : fixedDirections F b) : Matrix p p ℝ)).det := by
  constructor
  · simp only [isUnit_iff_ne_zero]
    exact isOpen_ne_fun (continuous_const.add continuous_subtype_val).matrix_det continuous_const
  · simp

end NanoRecord
