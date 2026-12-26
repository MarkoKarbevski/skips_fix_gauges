import SkipsLean.Imports

/-!
# Leading channels

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"Leading channels".

"Let `1 ≤ c ≤ d`, and let `E_c ⊆ ℝᵈ` be the space of the rows whose entries after the first `c`
are zero.
(i) Let `ω ∈ E_c` be nonzero. The matrices `G ∈ O(d)` with `ω G ∈ E_c` form a compact smooth
submanifold of `O(d)` of dimension `d(d−1)/2 − (d−c)`.
(ii) Let `ω_1, …, ω_k` span `E_c`. The matrices `G ∈ O(d)` with `ω_j G ∈ E_c` for all `j` are the
matrices `blockdiag(G_1, G_2)` with `G_1 ∈ O(c)` and `G_2 ∈ O(d−c)`, a group of dimension
`c(c−1)/2 + (d−c)(d−c−1)/2`."

The channels are `c ⊕ r`: the leading channels `Sum.inl i` and the other channels `Sum.inr j`, so
`d = |c| + |r|`.

* `Leading`: the rows of `E_c`.
* `leading_iff_fromBlocks`: part (ii), the matrices. That they form a group, and its dimension,
  are not stated here.
* `finrank_skew_leading`: for part (i), the tangent space only. At a matrix `G` of the set, with
  `v = ω G`, the tangent space of the set consists of the `G X` with `X` antisymmetric and
  `v X ∈ E_c` (proof of the lemma); these `X` form a space of dimension `d(d−1)/2 − (d−c)`.
  That the set is a smooth submanifold with this tangent space is not stated here.
* `isCompact_leading`: for part (i), the set is compact.
-/

namespace NanoRecord

open Matrix

variable {c r κ : Type*} [Fintype c] [DecidableEq c] [Fintype r] [DecidableEq r]

/-- The rows of `E_c`: the entries at the channels that are not leading vanish. -/
def Leading (x : c ⊕ r → ℝ) : Prop :=
  ∀ j : r, x (Sum.inr j) = 0

/-- **Part (ii).** Let the rows `ω k` lie in `E_c` and span it. An orthogonal matrix `G` maps all
of them into `E_c` if and only if `G = blockdiag(G₁, G₂)` with orthogonal `G₁` and `G₂`. -/
theorem leading_iff_fromBlocks (ω : κ → (c ⊕ r → ℝ)) (hω : ∀ k, Leading (ω k))
    (hspan : ∀ x : c ⊕ r → ℝ, Leading x → x ∈ Submodule.span ℝ (Set.range ω))
    (G : Matrix (c ⊕ r) (c ⊕ r) ℝ) (hG : G ∈ Matrix.orthogonalGroup (c ⊕ r) ℝ) :
    (∀ k, Leading (ω k ᵥ* G)) ↔
      ∃ G₁ ∈ Matrix.orthogonalGroup c ℝ, ∃ G₂ ∈ Matrix.orthogonalGroup r ℝ,
        G = Matrix.fromBlocks G₁ 0 0 G₂ := by
  constructor
  · intro h
    have hall : ∀ x : c ⊕ r → ℝ, Leading x → Leading (x ᵥ* G) := by
      intro x hx
      have hs := hspan x hx
      clear hx
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact h k
      | zero => intro j; simp
      | add x y _ _ hx hy =>
        intro j
        rw [Matrix.add_vecMul, Pi.add_apply, hx j, hy j, add_zero]
      | smul a x _ hx =>
        intro j
        rw [Matrix.smul_vecMul, Pi.smul_apply, hx j, smul_zero]
    have h12 : G.toBlocks₁₂ = 0 := by
      ext i j
      have := hall (Pi.single (Sum.inl i) 1) (fun j => by simp) j
      simpa [Matrix.toBlocks₁₂] using this
    have hblock : G = Matrix.fromBlocks G.toBlocks₁₁ 0 G.toBlocks₂₁ G.toBlocks₂₂ := by
      rw [← h12, Matrix.fromBlocks_toBlocks]
    generalize G.toBlocks₁₁ = A at hblock
    generalize G.toBlocks₂₁ = C at hblock
    generalize G.toBlocks₂₂ = D at hblock
    subst hblock
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hG
    obtain ⟨hA, -, hC, hD⟩ := hG
    simp only [Matrix.transpose_zero, Matrix.mul_zero, add_zero] at hA hC hD
    have hC0 : C = 0 := by
      calc C = C * (Aᵀ * A) := by rw [mul_eq_one_comm.1 hA, Matrix.mul_one]
        _ = 0 := by rw [← Matrix.mul_assoc, hC, Matrix.zero_mul]
    subst hC0
    rw [Matrix.zero_mul, zero_add] at hD
    refine ⟨A, ?_, D, ?_, rfl⟩
    · rw [Matrix.mem_orthogonalGroup_iff, hA]
    · rw [Matrix.mem_orthogonalGroup_iff, hD]
  · rintro ⟨G₁, -, G₂, -, rfl⟩ k j
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hω k _]

/-- The antisymmetric matrices `X` with `v X ∈ E_c`, as a subspace of all matrices. -/
def skewLeading (v : c ⊕ r → ℝ) : Submodule ℝ (Matrix (c ⊕ r) (c ⊕ r) ℝ) where
  carrier := {X | Xᵀ = -X ∧ Leading (v ᵥ* X)}
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨by rw [Matrix.transpose_add, hX, hY, neg_add], fun j => ?_⟩
    rw [Matrix.vecMul_add, Pi.add_apply, hX' j, hY' j, add_zero]
  zero_mem' := ⟨by simp, fun j => by simp⟩
  smul_mem' := by
    rintro a X ⟨hX, hX'⟩
    refine ⟨by rw [Matrix.transpose_smul, hX, smul_neg], fun j => ?_⟩
    rw [Matrix.vecMul_smul, Pi.smul_apply, hX' j, smul_zero]

/-- The antisymmetric matrices, as a subspace of all matrices. -/
private def skew (n : Type*) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {X | Xᵀ = -X}
  add_mem' := by
    intro X Y hX hY
    change _ᵀ = -_
    rw [Matrix.transpose_add, show Xᵀ = -X from hX, show Yᵀ = -Y from hY, neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro a X hX
    change _ᵀ = -_
    rw [Matrix.transpose_smul, show Xᵀ = -X from hX, smul_neg]

private lemma skew_apply {n : Type*} {X : Matrix n n ℝ} (hX : X ∈ skew n) (a b : n) :
    X b a = -X a b :=
  congrFun (congrFun (show Xᵀ = -X from hX) a) b

/-- The antisymmetric `N × N` matrices form a space of dimension `N(N−1)/2`: such a matrix is
given by its entries below the diagonal. -/
private lemma finrank_skew (n : Type*) [Fintype n] :
    Module.finrank ℝ (skew n) = Fintype.card n * (Fintype.card n - 1) / 2 := by
  let e := Fintype.equivFin n
  let φ : skew n →ₗ[ℝ] ((Σ i : Fin (Fintype.card n), Fin i.val) → ℝ) :=
    { toFun := fun X p => X.1 (e.symm p.1) (e.symm ⟨p.2, p.2.2.trans p.1.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : ∀ X p, φ X p = X.1 (e.symm p.1) (e.symm ⟨p.2, p.2.2.trans p.1.2⟩) :=
    fun _ _ => rfl
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hlt : ∀ a b : n, e b < e a → X.1 a b = 0 := by
      intro a b hab
      have := congrFun hX ⟨e a, ⟨(e b).val, hab⟩⟩
      simpa [hφ] using this
    apply Subtype.ext
    ext a b
    rw [ZeroMemClass.coe_zero, Matrix.zero_apply]
    rcases lt_trichotomy (e a) (e b) with h | h | h
    · rw [skew_apply X.2 b a, hlt b a h, neg_zero]
    · obtain rfl := e.injective h
      linarith [skew_apply X.2 a a]
    · exact hlt a b h
  have hsurj : Function.Surjective φ := by
    intro y
    let Y : Matrix n n ℝ := fun a b =>
      if h : e b < e a then y ⟨e a, ⟨(e b).val, h⟩⟩
      else if h : e a < e b then -y ⟨e b, ⟨(e a).val, h⟩⟩ else 0
    have hY : Y ∈ skew n := by
      change Yᵀ = -Y
      ext a b
      rw [Matrix.transpose_apply, Matrix.neg_apply]
      rcases lt_trichotomy (e a) (e b) with h | h | h
      · simp [Y, h, h.not_gt]
      · simp [Y, h]
      · simp [Y, h, h.not_gt]
    refine ⟨⟨Y, hY⟩, ?_⟩
    funext ⟨i, j⟩
    have hji : (⟨j.val, j.2.trans i.2⟩ : Fin (Fintype.card n)) < i := j.2
    rw [hφ]
    have hy : ∀ (i' : Fin (Fintype.card n)) (_ : i' = i) (hj : j.val < i'.val),
        y ⟨i', ⟨j.val, hj⟩⟩ = y ⟨i, j⟩ := by
      rintro _ rfl _
      rfl
    simpa [Y, hji] using hy _ (e.apply_symm_apply i) (by simp)
  rw [(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

omit [DecidableEq c] [DecidableEq r] in
/-- **Part (i), the tangent space.** For a nonzero row `v` of `E_c`, the antisymmetric matrices
`X` with `v X ∈ E_c` form a space of dimension `d(d−1)/2 − (d−c)`, where `d = |c| + |r|`. -/
theorem finrank_skew_leading (v : c ⊕ r → ℝ) (hv : Leading v) (hv0 : v ≠ 0) :
    Module.finrank ℝ (skewLeading v) + Fintype.card r
      = (Fintype.card c + Fintype.card r) * (Fintype.card c + Fintype.card r - 1) / 2 := by
  let L : skew (c ⊕ r) →ₗ[ℝ] (r → ℝ) :=
    { toFun := fun X j => (v ᵥ* X.1) (Sum.inr j)
      map_add' := fun X Y => by
        funext j
        simp [Matrix.vecMul_add]
      map_smul' := fun a X => by
        funext j
        simp [Matrix.vecMul_smul] }
  have hvv : v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_self_eq_zero.1 h)
  have hsurj : Function.Surjective L := by
    intro z
    let y : c ⊕ r → ℝ := Sum.elim 0 z
    have hvy : v ⬝ᵥ y = 0 := by
      simp [y, dotProduct, Fintype.sum_sum_type, hv _]
    refine ⟨⟨(v ⬝ᵥ v)⁻¹ • (Matrix.vecMulVec v y - Matrix.vecMulVec y v), ?_⟩, ?_⟩
    · change _ᵀ = -_
      rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_vecMulVec,
        Matrix.transpose_vecMulVec, ← smul_neg, neg_sub]
    · funext j
      change (v ᵥ* _) (Sum.inr j) = z j
      rw [Matrix.vecMul_smul, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec,
        Matrix.vecMul_vecMulVec, hvy, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hvv,
        one_smul]
      rfl
  have hker : (LinearMap.ker L).map (skew (c ⊕ r)).subtype = skewLeading v := by
    ext X
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.2, fun j => congrFun (LinearMap.mem_ker.1 hX) j⟩
    · rintro ⟨hX, hX'⟩
      exact ⟨⟨X, hX⟩, LinearMap.mem_ker.2 (funext hX'), rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_skew, Fintype.card_sum] at h
  rw [← hker, Submodule.finrank_map_subtype_eq, add_comm, h]


/-- **Part (i), compactness.** The orthogonal matrices `G` with `ω G ∈ E_c` form a compact set. -/
theorem isCompact_leading (ω : c ⊕ r → ℝ) :
    IsCompact {G : Matrix (c ⊕ r) (c ⊕ r) ℝ |
      G ∈ Matrix.orthogonalGroup (c ⊕ r) ℝ ∧ Leading (ω ᵥ* G)} := by
  have hbox : IsCompact (Set.univ.pi fun _ : c ⊕ r => Set.univ.pi fun _ : c ⊕ r =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have h1 : IsClosed {G : Matrix (c ⊕ r) (c ⊕ r) ℝ | G * Gᵀ = 1} :=
      isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
    have h2 : IsClosed {G : Matrix (c ⊕ r) (c ⊕ r) ℝ | ∀ j : r, (ω ᵥ* G) (Sum.inr j) = 0} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq
        ((continuous_apply (Sum.inr j)).comp (continuous_const.matrix_vecMul continuous_id))
        continuous_const
    convert h1.inter h2 using 1
    ext G
    exact and_congr_left' (Matrix.mem_orthogonalGroup_iff _ _)
  · rintro G ⟨hG, -⟩ i - j -
    have h : ∑ k, G i k * G i k = 1 := by
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).1 hG) i) i
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have hle : G i j * G i j ≤ 1 := h ▸ Finset.single_le_sum
      (f := fun k => G i k * G i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 hle)

end NanoRecord
