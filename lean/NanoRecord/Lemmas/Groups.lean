import SkipsLean.Imports

/-!
# A weight per group

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"A weight per group".

"Let `d = n u`. For `g = 1, …, n` let `P_g` be the diagonal `d × d` matrix with ones at the
channels `(g−1)u+1, …, gu` of group `g` and zeros elsewhere, and for `c ∈ ℝⁿ` let
`M_c = Σ_g c_g P_g`, the matrix that multiplies the channels of group `g` by `c_g`. For
`G ∈ GL(d)` the following are equivalent.
(i) For every `c ∈ ℝⁿ` there is `c' ∈ ℝⁿ` with `G M_{c'} = M_c G`.
(ii) There are `c, c' ∈ ℝⁿ` with `G M_{c'} = M_c G` such that the entries of `c` are pairwise
distinct.
(iii) There is a permutation `π` of `{1, …, n}` such that the block `P_g G P_{g'}` vanishes unless
`g' = π(g)`.
These `G` form a group. The connected component of the identity in it consists of the matrices
`blockdiag(G_1, …, G_n)` with `det G_g > 0` for all `g`, and the orthogonal matrices in this
component are those with `G_g ∈ SO(u)` for all `g`, a group of dimension `n u(u−1)/2`."

The channels are the pairs `(g, e)` of a group `g : γ` and an entry `e : u` of the group.

* `groupScale`: the matrix `M_c`.
* `PassesGroups`: property (i).
* `groups_tfae`: the equivalence of (i), (ii) and (iii).
* `exists_subgroup_passesGroups`: these `G` form a group.
* `blockDiagonal_of_isPreconnected`: one half of the statement on the connected component of the
  identity, in the form that Section 3 of the paper uses ("in a continuous family [`G`] maps every
  group to itself"): a connected set of such matrices that contains the identity consists of
  block diagonal matrices, and `det_block_pos_of_isPreconnected`: their blocks have positive
  determinants. That every block diagonal matrix with such blocks lies in the component is not
  stated here.
* `block_orthogonal`: the blocks of an orthogonal block diagonal matrix are orthogonal. The
  converse, and that the blocks have the determinant `1` on the component, are not stated here.
* `skewBlockDiagonal`, `finrank_skewBlockDiagonal`: the dimension `n u(u−1)/2`, as the dimension
  of the space of the antisymmetric block diagonal matrices. That this space is the tangent
  space at the identity of the group of the matrices `blockdiag(G_1, …, G_n)` with orthogonal
  blocks is not proved here.
-/

namespace NanoRecord

open Matrix

variable {γ u : Type*} [Fintype γ] [DecidableEq γ] [Fintype u] [DecidableEq u]

/-- `M_c`: the diagonal matrix that multiplies the channels of the group `g` by `c g`. -/
def groupScale (c : γ → ℝ) : Matrix (γ × u) (γ × u) ℝ :=
  Matrix.diagonal fun x => c x.1

/-- Property (i): for every `c` there is `c'` with `G M_{c'} = M_c G`. -/
def PassesGroups (G : Matrix (γ × u) (γ × u) ℝ) : Prop :=
  ∀ c : γ → ℝ, ∃ c' : γ → ℝ, G * groupScale c' = groupScale c * G

/-- The equation `G M_{c'} = M_c G`, entry by entry. -/
private lemma mul_groupScale_iff (G : Matrix (γ × u) (γ × u) ℝ) (c c' : γ → ℝ) :
    G * groupScale c' = groupScale c * G ↔
      ∀ g g' e f, G (g, e) (g', f) * c' g' = c g * G (g, e) (g', f) := by
  unfold groupScale
  constructor
  · intro h g g' e f
    have h' := congrFun (congrFun h (g, e)) (g', f)
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h'
  · intro h
    ext ⟨g, e⟩ ⟨g', f⟩
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact h g g' e f

/-- A row of an invertible matrix has a nonzero entry. -/
private lemma exists_ne_zero_of_isUnit_det (G : Matrix (γ × u) (γ × u) ℝ) (hG : IsUnit G.det)
    (x : γ × u) : ∃ y, G x y ≠ 0 := by
  by_contra h
  push Not at h
  exact hG.ne_zero (Matrix.det_eq_zero_of_row_eq_zero x h)

/-- **The equivalence.** For an invertible matrix `G`, properties (i), (ii) and (iii) of the lemma
are equivalent. -/
theorem groups_tfae (G : Matrix (γ × u) (γ × u) ℝ) (hG : IsUnit G.det) :
    List.TFAE [PassesGroups G,
      ∃ c c' : γ → ℝ, Function.Injective c ∧ G * groupScale c' = groupScale c * G,
      ∃ π : Equiv.Perm γ, ∀ g g' e f, g' ≠ π g → G (g, e) (g', f) = 0] := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨c', hc'⟩ := h fun g => ((Fintype.equivFin γ g : ℕ) : ℝ)
    refine ⟨_, c', ?_, hc'⟩
    intro a b hab
    exact (Fintype.equivFin γ).injective (Fin.ext (Nat.cast_injective hab))
  tfae_have 2 → 3 := by
    rintro ⟨c, c', hc, h⟩
    rw [mul_groupScale_iff] at h
    rcases isEmpty_or_nonempty u with hu | ⟨⟨e₀⟩⟩
    · exact ⟨1, fun _ _ e => isEmptyElim e⟩
    have key : ∀ g g' e f, G (g, e) (g', f) ≠ 0 → c' g' = c g := by
      intro g g' e f hne
      have h' := h g g' e f
      rw [mul_comm] at h'
      exact mul_right_cancel₀ hne h'
    have hex : ∀ g, ∃ g', c' g' = c g := by
      intro g
      obtain ⟨⟨g', f⟩, hne⟩ := exists_ne_zero_of_isUnit_det G hG (g, e₀)
      exact ⟨g', key g g' e₀ f hne⟩
    choose p hp using hex
    have hinj : Function.Injective p := fun a b hab => hc (by rw [← hp a, ← hp b, hab])
    have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hinj
    refine ⟨Equiv.ofBijective p hbij, fun g g' e f hne => ?_⟩
    by_contra hG0
    obtain ⟨g'', rfl⟩ := hbij.2 g'
    have h1 := key g (p g'') e f hG0
    rw [hp g''] at h1
    exact hne (by rw [hc h1]; rfl)
  tfae_have 3 → 1 := by
    rintro ⟨π, hπ⟩ c
    refine ⟨fun g' => c (π.symm g'), (mul_groupScale_iff G _ _).2 fun g g' e f => ?_⟩
    by_cases hg : g' = π g
    · subst hg
      rw [Equiv.symm_apply_apply, mul_comm]
    · rw [hπ g g' e f hg, zero_mul, mul_zero]
  tfae_finish

/-- **These `G` form a group:** a subgroup of the invertible matrices. -/
theorem exists_subgroup_passesGroups :
    ∃ S : Subgroup (GL (γ × u) ℝ), ∀ G : GL (γ × u) ℝ,
      G ∈ S ↔ PassesGroups (G : Matrix (γ × u) (γ × u) ℝ) := by
  refine ⟨{ carrier := {G | PassesGroups (G : Matrix (γ × u) (γ × u) ℝ)}
            mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun G => Iff.rfl⟩
  · intro G H hG hH c
    obtain ⟨c', hc'⟩ := hG c
    obtain ⟨c'', hc''⟩ := hH c'
    refine ⟨c'', ?_⟩
    rw [Units.val_mul, Matrix.mul_assoc, hc'', ← Matrix.mul_assoc, hc', Matrix.mul_assoc]
  · intro c
    exact ⟨c, by rw [Units.val_one, Matrix.one_mul, Matrix.mul_one]⟩
  · intro G hG c
    have hdet : IsUnit (G : Matrix (γ × u) (γ × u) ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp G.isUnit
    obtain ⟨π, hπ⟩ := ((groups_tfae _ hdet).out 1 3).mp hG
    have h : (G : Matrix (γ × u) (γ × u) ℝ) * groupScale c
        = groupScale (fun g => c (π g)) * (G : Matrix (γ × u) (γ × u) ℝ) := by
      refine (mul_groupScale_iff _ _ _).2 fun g g' e f => ?_
      by_cases hg : g' = π g
      · subst hg
        rw [mul_comm]
      · rw [hπ g g' e f hg, zero_mul, mul_zero]
    refine ⟨fun g => c (π g), ?_⟩
    calc ((G⁻¹ : GL (γ × u) ℝ) : Matrix (γ × u) (γ × u) ℝ) * groupScale (fun g => c (π g))
        = (G⁻¹ : GL (γ × u) ℝ).val * (groupScale (fun g => c (π g)) * G.val)
            * (G⁻¹ : GL (γ × u) ℝ).val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = groupScale c * (G⁻¹ : GL (γ × u) ℝ).val := by
          rw [← h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

omit [Fintype γ] [DecidableEq γ] [Fintype u] [DecidableEq u] in
/-- The matrices whose blocks vanish outside the graph of `π` form a closed set. -/
private lemma isClosed_blocks (π : Equiv.Perm γ) :
    IsClosed {G : Matrix (γ × u) (γ × u) ℝ | ∀ g g' e f, g' ≠ π g → G (g, e) (g', f) = 0} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun g => isClosed_iInter fun g' => isClosed_iInter fun e =>
    isClosed_iInter fun f => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_id.matrix_elem _ _) continuous_const

/-- **A connected set through the identity.** If a preconnected set of invertible matrices with
property (i) contains the identity, all its matrices are block diagonal. -/
theorem blockDiagonal_of_isPreconnected (S : Set (Matrix (γ × u) (γ × u) ℝ))
    (hS : IsPreconnected S) (h1 : (1 : Matrix (γ × u) (γ × u) ℝ) ∈ S)
    (hinv : ∀ G ∈ S, IsUnit G.det) (hpass : ∀ G ∈ S, PassesGroups G) :
    ∀ G ∈ S, ∀ g g' e f, g ≠ g' → G (g, e) (g', f) = 0 := by
  rcases isEmpty_or_nonempty u with hu | ⟨⟨e₀⟩⟩
  · exact fun _ _ _ _ e => isEmptyElim e
  let Z : Equiv.Perm γ → Set (Matrix (γ × u) (γ × u) ℝ) := fun π =>
    {G | ∀ g g' e f, g' ≠ π g → G (g, e) (g', f) = 0}
  have hZ : ∀ π, IsClosed (Z π) := fun π => isClosed_blocks π
  have hV : IsClosed (⋃ π : {π : Equiv.Perm γ // π ≠ 1}, Z π) :=
    isClosed_iUnion_of_finite fun π => hZ π
  have hdisj : ∀ G ∈ S, G ∈ Z 1 → G ∉ ⋃ π : {π : Equiv.Perm γ // π ≠ 1}, Z π := by
    intro G hGS hG1 hG2
    obtain ⟨⟨π, hπ⟩, hGπ⟩ := Set.mem_iUnion.mp hG2
    obtain ⟨g, hg⟩ : ∃ g, π g ≠ g := by
      by_contra hall
      push Not at hall
      exact hπ (Equiv.ext hall)
    obtain ⟨⟨g', f⟩, hne⟩ := exists_ne_zero_of_isUnit_det G (hinv G hGS) (g, e₀)
    by_cases hgg : g' = g
    · exact hne (hGπ g g' e₀ f (by rw [hgg]; exact hg.symm))
    · exact hne (hG1 g g' e₀ f hgg)
  have hcover : S ⊆ Z 1 ∪ ⋃ π : {π : Equiv.Perm γ // π ≠ 1}, Z π := by
    intro G hGS
    obtain ⟨π, hπ⟩ := ((groups_tfae G (hinv G hGS)).out 1 3).mp (hpass G hGS)
    by_cases h : π = 1
    · subst h
      exact Or.inl hπ
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨π, h⟩, hπ⟩)
  have hone : (1 : Matrix (γ × u) (γ × u) ℝ) ∈ Z 1 := by
    intro g g' e f hne
    exact Matrix.one_apply_ne fun h => hne (congrArg Prod.fst h).symm
  have hempty : S ∩ (Z 1 ∩ ⋃ π : {π : Equiv.Perm γ // π ≠ 1}, Z π) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun G hG => hdisj G hG.1 hG.2.1 hG.2.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS _ _ (hZ 1) hV hcover hempty with h | h
  · intro G hGS g g' e f hne
    exact h hGS g g' e f hne.symm
  · exact absurd (h h1) (hdisj 1 h1 hone)

/-- **Orthogonal block diagonal matrices** have orthogonal blocks. -/
theorem block_orthogonal (G : Matrix (γ × u) (γ × u) ℝ)
    (hG : G ∈ Matrix.orthogonalGroup (γ × u) ℝ)
    (hblock : ∀ g g' e f, g ≠ g' → G (g, e) (g', f) = 0) (g : γ) :
    (Matrix.of fun e f => G (g, e) (g, f)) ∈ Matrix.orthogonalGroup u ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hG ⊢
  ext e f
  have h := congrFun (congrFun hG (g, e)) (g, f)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g] at h
  · rw [Matrix.mul_apply]
    refine Eq.trans h ?_
    simp [Matrix.one_apply]
  · intro g' _ hne
    exact Finset.sum_eq_zero fun x _ => by rw [hblock g g' e x hne.symm, zero_mul]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

/-- The antisymmetric block diagonal matrices. -/
def skewBlockDiagonal (γ u : Type*) [Fintype γ] [Fintype u] :
    Submodule ℝ (Matrix (γ × u) (γ × u) ℝ) where
  carrier := {X | Xᵀ = -X ∧ ∀ g g' e f, g ≠ g' → X (g, e) (g', f) = 0}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨by rw [Matrix.transpose_add, hX, hY, neg_add], fun g g' e f h => ?_⟩
    rw [Matrix.add_apply, hX' g g' e f h, hY' g g' e f h, add_zero]
  zero_mem' := ⟨by simp, fun _ _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro a X ⟨hX, hX'⟩
    refine ⟨by rw [Matrix.transpose_smul, hX, smul_neg], fun g g' e f h => ?_⟩
    rw [Matrix.smul_apply, hX' g g' e f h, smul_zero]

/-- The entries below the diagonal of the diagonal blocks, for a numbering of the entries `u`. -/
private noncomputable def lowerEntries (γ u : Type*) [Fintype γ] [Fintype u] :
    skewBlockDiagonal γ u →ₗ[ℝ] (γ × (Σ j : Fin (Fintype.card u), Fin j) → ℝ) where
  toFun X x := X.1 (x.1, (Fintype.equivFin u).symm x.2.1)
    (x.1, (Fintype.equivFin u).symm ⟨x.2.2, x.2.2.2.trans x.2.1.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq γ] [DecidableEq u] in
private lemma lowerEntries_injective : Function.Injective (lowerEntries γ u) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨X, hX, hX'⟩ h
  have hskew : ∀ x y, X y x = -X x y := fun x y => congrFun (congrFun hX x) y
  have hlow : ∀ g a b, Fintype.equivFin u b < Fintype.equivFin u a → X (g, a) (g, b) = 0 := by
    intro g a b hab
    have h' := congrFun h (g, ⟨Fintype.equivFin u a, ⟨Fintype.equivFin u b, hab⟩⟩)
    change X (g, (Fintype.equivFin u).symm (Fintype.equivFin u a))
      (g, (Fintype.equivFin u).symm (Fintype.equivFin u b)) = 0 at h'
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  refine Subtype.ext ?_
  ext ⟨g, a⟩ ⟨g', b⟩
  change X (g, a) (g', b) = 0
  by_cases hg : g = g'
  · subst hg
    rcases lt_trichotomy (Fintype.equivFin u a) (Fintype.equivFin u b) with hab | hab | hab
    · rw [hskew (g, b) (g, a), hlow g b a hab, neg_zero]
    · obtain rfl := (Fintype.equivFin u).injective hab
      have := hskew (g, a) (g, a)
      linarith
    · exact hlow g a b hab
  · exact hX' g g' a b hg

omit [DecidableEq u] in
private lemma lowerEntries_surjective : Function.Surjective (lowerEntries γ u) := by
  intro w
  let φ := Fintype.equivFin u
  let X : Matrix (γ × u) (γ × u) ℝ := fun x y =>
    if x.1 = y.1 then
      if h : φ y.2 < φ x.2 then w (x.1, ⟨φ x.2, ⟨φ y.2, h⟩⟩)
      else if h : φ x.2 < φ y.2 then -w (x.1, ⟨φ y.2, ⟨φ x.2, h⟩⟩) else 0
    else 0
  have hX : Xᵀ = -X := by
    ext ⟨g, a⟩ ⟨g', b⟩
    change X (g', b) (g, a) = -X (g, a) (g', b)
    by_cases hg : g = g'
    · subst hg
      rcases lt_trichotomy (φ a) (φ b) with hab | hab | hab
      · simp [X, hab, hab.not_gt]
      · simp [X, hab]
      · simp [X, hab, hab.not_gt]
    · simp [X, hg, Ne.symm hg]
  have hX' : ∀ g g' e f, g ≠ g' → X (g, e) (g', f) = 0 := fun g g' e f hg => ite_eq_right hg
  refine ⟨⟨X, hX, hX'⟩, ?_⟩
  ext ⟨g, j, i⟩
  have hij : (⟨i, i.2.trans j.2⟩ : Fin (Fintype.card u)) < j := i.2
  change X (g, φ.symm j) (g, φ.symm ⟨i, i.2.trans j.2⟩) = w (g, ⟨j, i⟩)
  have hcast : ∀ (k : Fin (Fintype.card u)) (h : (i : ℕ) < k), k = j →
      w (g, ⟨k, ⟨i, h⟩⟩) = w (g, ⟨j, i⟩) := by
    rintro k h rfl
    rfl
  simpa [X, hij] using hcast _ _ (φ.apply_symm_apply j)

omit [DecidableEq u] in
/-- **The dimension `n u(u−1)/2`.** -/
theorem finrank_skewBlockDiagonal :
    Module.finrank ℝ (skewBlockDiagonal γ u)
      = Fintype.card γ * (Fintype.card u * (Fintype.card u - 1) / 2) := by
  rw [(LinearEquiv.ofBijective (lowerEntries γ u)
    ⟨lowerEntries_injective, lowerEntries_surjective⟩).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id]


/-- **Positive determinants.** Under the hypotheses of `blockDiagonal_of_isPreconnected`, every
block of every matrix of the set has a positive determinant. -/
theorem det_block_pos_of_isPreconnected (S : Set (Matrix (γ × u) (γ × u) ℝ))
    (hS : IsPreconnected S) (h1 : (1 : Matrix (γ × u) (γ × u) ℝ) ∈ S)
    (hinv : ∀ G ∈ S, IsUnit G.det) (hpass : ∀ G ∈ S, PassesGroups G) :
    ∀ G ∈ S, ∀ g, 0 < (Matrix.of fun e f => G (g, e) (g, f)).det := by
  intro G hG g
  have hblock := blockDiagonal_of_isPreconnected S hS h1 hinv hpass
  have hcont : Continuous fun G : Matrix (γ × u) (γ × u) ℝ =>
      (Matrix.of fun e f => G (g, e) (g, f)).det :=
    Continuous.matrix_det (continuous_matrix fun e f => continuous_id.matrix_elem (g, e) (g, f))
  have hne : ∀ H ∈ S, (Matrix.of fun e f => H (g, e) (g, f)).det ≠ 0 := by
    intro H hH
    have hmul : (Matrix.of fun e f => H (g, e) (g, f)) *
        (Matrix.of fun e f => H⁻¹ (g, e) (g, f)) = 1 := by
      ext e f
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv H (hinv H hH)) (g, e)) (g, f)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g] at h
      · rw [Matrix.mul_apply]
        simpa [Matrix.one_apply] using h
      · intro g' _ hg'
        exact Finset.sum_eq_zero fun k _ => by
          rw [hblock H hH g g' e k (Ne.symm hg'), zero_mul]
      · exact fun hg => absurd (Finset.mem_univ g) hg
    intro h0
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  have hone : (Matrix.of fun e f => (1 : Matrix (γ × u) (γ × u) ℝ) (g, e) (g, f)).det = 1 := by
    rw [← Matrix.det_one (n := u) (R := ℝ)]
    congr 1
    ext e f
    simp [Matrix.one_apply]
  by_contra hneg
  obtain ⟨H, hH, hH0⟩ := hS.intermediate_value hG h1 hcont.continuousOn
    ⟨not_lt.1 hneg, hone ▸ zero_le_one⟩
  exact hne H hH hH0

end NanoRecord
