import Diffusion.Basis.TwoTimesteps

/-!
# Three timesteps fix the basis under LayerNorm

Paper, Appendix B.1: "Under LayerNorm a layer sees a hidden state only through `h P`, so a change of
basis is an orthogonal `Q` with `Q 𝟏 = ±𝟏`, which commutes with `P`", where `P = I - 𝟏 𝟏^⊤ / d`.

* `centering d`: the matrix `P`; `permMat π`: permutation matrices.
* `exists_perm_of_scales_layerNorm`: Proposition 7.
* `diagonals`: Lemma 10, which the proofs of Theorem 5 and Proposition 11 use.
-/

namespace Diffusion

open Matrix

variable {d n : Type*} [Fintype d] [DecidableEq d] [Fintype n]

/-- **The matrix `P = I - 𝟏 𝟏^⊤ / d`** that subtracts from a row its mean. -/
noncomputable def centering (d : Type*) [Fintype d] [DecidableEq d] : Matrix d d ℝ :=
  1 - (Fintype.card d : ℝ)⁻¹ • Matrix.of fun _ _ => 1

/-- **Permutation matrices:** column `k` has the entry `1` in the row `π k`, and zeros elsewhere. -/
def permMat (π : Equiv.Perm d) : Matrix d d ℝ := Matrix.of fun i k => if i = π k then 1 else 0

/-- `P M = 0` says that all rows of `M` are equal. -/
private theorem rows_eq_of_centering {m : Type*} {M : Matrix d m ℝ} (h : centering d * M = 0)
    (i j : d) (k : m) : M i k = M j k := by
  -- each entry of the column `k` is the mean of the column
  have key : ∀ i, M i k = (Fintype.card d : ℝ)⁻¹ * ∑ l, M l k := by
    intro i
    have h1 := congrFun (congrFun h i) k
    rw [centering, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.mul_apply] at h1
    simp only [Matrix.of_apply, one_mul, smul_eq_mul, Matrix.zero_apply] at h1
    linarith
  rw [key i, key j]

/-- Three linearly independent vectors do not lie in the span of two vectors. -/
private theorem not_three_in_plane {V : Type*} [AddCommGroup V] [Module ℝ V] {x y z v w : V}
    (h : LinearIndependent ℝ ![x, y, z]) (hx : x ∈ Submodule.span ℝ {v, w})
    (hy : y ∈ Submodule.span ℝ {v, w}) (hz : z ∈ Submodule.span ℝ {v, w}) : False := by
  classical
  have h1 := linearIndependent_le_span' _ h (({v, w} : Finset V) : Set V) (by
    rintro _ ⟨i, rfl⟩
    rw [Finset.coe_pair]
    fin_cases i
    exacts [hx, hy, hz])
  have h2 : ({v, w} : Finset V).card ≤ 2 := Finset.card_le_two
  have h3 : 3 ≤ ({v, w} : Finset V).card := by
    simpa only [Cardinal.mk_fin, Finset.coe_sort_coe, Fintype.card_coe, Nat.cast_le] using h1
  omega

omit [DecidableEq d] in
/-- If at most one of at least four indices has a property, then three indices do not have it. -/
private theorem exists_three (hd : 4 ≤ Fintype.card d) (p : d → Prop)
    (h : ∀ i j, p i → p j → i = j) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ¬p i ∧ ¬p j ∧ ¬p k := by
  classical
  have h1 : (Finset.univ.filter p).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset d)) p
  rw [Finset.card_univ] at h2
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.1
    (show 2 < (Finset.univ.filter fun i => ¬p i).card by omega)
  exact ⟨i, j, k, hij, hik, hjk, (Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2,
    (Finset.mem_filter.1 hk).2⟩

omit [DecidableEq d] in
/-- If any three of at least four vectors are linearly independent, none of them is zero. -/
private theorem ne_zero_of_three {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hd : 4 ≤ Fintype.card d) {v : d → V}
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![v i, v j, v k]) (i : d) :
    v i ≠ 0 := by
  obtain ⟨j, k, -, hjk, -, -, hj, hk, -⟩ :=
    exists_three hd (fun j => j = i) fun a b ha hb => ha.trans hb.symm
  exact (h i j k (Ne.symm hj) (Ne.symm hk) hjk).ne_zero 0

/-- `Q 𝟏 = ±𝟏`: the rows and the columns of `Q` have the same sum `ε`, with `ε² = 1`. -/
private theorem sums_of_mulVec_one {Q : Matrix d d ℝ} (hQ : Q ∈ orthogonalGroup d ℝ)
    (hQ1 : Q *ᵥ 1 = 1 ∨ Q *ᵥ 1 = -1) :
    ∃ ε : ℝ, ε * ε = 1 ∧ (∀ i, ∑ k, Q i k = ε) ∧ ∀ k, ∑ i, Q i k = ε := by
  have hT : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' d ℝ).1 hQ
  obtain ⟨ε, hε, h⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ Q *ᵥ 1 = ε • (1 : d → ℝ) := by
    rcases hQ1 with h | h
    · exact ⟨1, by norm_num, by rw [h, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [h, neg_one_smul]⟩
  -- multiply by `Q^⊤`
  have h' : Qᵀ *ᵥ 1 = ε • (1 : d → ℝ) := by
    have h1 := congrArg (fun v => ε • (Qᵀ *ᵥ v)) h
    simp only [Matrix.mulVec_mulVec, hT, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul, hε,
      one_smul] at h1
    exact h1.symm
  refine ⟨ε, hε, fun i => ?_, fun k => ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using congrFun h i
  · simpa [Matrix.mulVec, dotProduct] using congrFun h' k

/-- An orthogonal matrix with `Q 𝟏 = ±𝟏` and at least four rows has no row of equal entries. -/
private theorem not_row_const (hd : 4 ≤ Fintype.card d) {Q : Matrix d d ℝ}
    (hQ : Q ∈ orthogonalGroup d ℝ) (hQ1 : Q *ᵥ 1 = 1 ∨ Q *ᵥ 1 = -1) (i : d) (q : ℝ)
    (h : ∀ k, Q i k = q) : False := by
  obtain ⟨ε, hε, hr, -⟩ := sums_of_mulVec_one hQ hQ1
  have hT : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff d ℝ).1 hQ
  -- `d q² = 1` and `d q = ±1`
  have h1 := congrFun (congrFun hT i) i
  have h2 := hr i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp only [Matrix.transpose_apply, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
  have h3 : (4 : ℝ) ≤ Fintype.card d := by exact_mod_cast hd
  -- so `d = d² q² = 1`
  have h4 : (Fintype.card d : ℝ) = 1 := by
    calc (Fintype.card d : ℝ) = Fintype.card d * (Fintype.card d * (q * q)) := by rw [h1, mul_one]
      _ = (Fintype.card d * q) * (Fintype.card d * q) := by ring
      _ = 1 := by rw [h2, hε]
  linarith

/-- If two nonzero multiples of `x` and `y` are multiples of one vector, then `x` and `y` are
linearly dependent. -/
private theorem not_both_multiples {V : Type*} [AddCommGroup V] [Module ℝ V] {x y z t : V}
    (h : LinearIndependent ℝ ![x, y, z]) {a b a' b' : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a • x = a' • t) (h2 : b • y = b' • t) : False := by
  have hx : x ≠ 0 := h.ne_zero 0
  have h3 := Fintype.linearIndependent_iff.1 h ![b' * a, -(a' * b), 0] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    rw [mul_smul, h1, neg_smul, mul_smul, h2, zero_smul, add_zero, smul_smul, smul_smul,
      mul_comm b' a', add_neg_cancel])
  have h4 : a' = 0 := by
    have := h3 1
    simpa [hb] using this
  rw [h4, zero_smul] at h1
  exact (smul_ne_zero ha hx) h1

/-- **Case A of Proposition 7.** If every column of `Q` differs in at most one entry from one
column `κ`, then `P Q = ± P Π`. -/
private theorem exists_perm_of_columns (hd : 4 ≤ Fintype.card d) {Q : Matrix d d ℝ}
    (hQ : Q ∈ orthogonalGroup d ℝ) (hQ1 : Q *ᵥ 1 = 1 ∨ Q *ᵥ 1 = -1) (κ : d → ℝ)
    (h : ∀ i j k, Q i k ≠ κ i → Q j k ≠ κ j → i = j) :
    ∃ (π : Equiv.Perm d) (u : ℝ), (u = 1 ∨ u = -1) ∧
      centering d * Q = u • (centering d * permMat π) := by
  obtain ⟨ε, hε, -, hc⟩ := sums_of_mulVec_one hQ hQ1
  have hT : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' d ℝ).1 hQ
  -- all columns of `Q` have the same sum, so they differ from `κ` by the same number `m`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ k, ∑ i, (Q i k - κ i) = m :=
    ⟨ε - ∑ i, κ i, fun k => by rw [Finset.sum_sub_distrib, hc k]⟩
  have hf : ∀ k, ∃ i, ∀ j, Q j k = κ j + if j = i then m else 0 := by
    intro k
    by_cases hk : ∃ i, Q i k ≠ κ i
    · obtain ⟨i, hi⟩ := hk
      have h0 : ∀ j, j ≠ i → Q j k = κ j := fun j hj => by
        by_contra hne
        exact hj (h j i k hne hi)
      refine ⟨i, fun j => ?_⟩
      by_cases hj : j = i
      · rw [ite_eq_left hj, ← hm k, Finset.sum_eq_single i
          (fun l _ hl => by rw [h0 l hl, sub_self]) (fun h => absurd (Finset.mem_univ _) h), hj]
        ring
      · rw [ite_eq_right hj, add_zero, h0 j hj]
    · push Not at hk
      have hm0 : m = 0 := by
        rw [← hm k]
        exact Finset.sum_eq_zero fun i _ => by rw [hk i, sub_self]
      exact ⟨k, fun j => by rw [hm0, ite_self, add_zero, hk j]⟩
  choose f hf using hf
  -- the products of two columns
  have hp : ∀ k l, (∑ i, κ i * κ i) + m * κ (f k) + m * κ (f l) + (if f k = f l then m * m else 0)
      = (1 : Matrix d d ℝ) k l := by
    intro k l
    rw [← hT, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hf, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
      mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)]
    split_ifs <;> ring
  have hp1 : ∀ k, (∑ i, κ i * κ i) + 2 * (m * κ (f k)) + m * m = 1 := by
    intro k
    have a := hp k k
    rw [ite_eq_left rfl, Matrix.one_apply_eq] at a
    linarith
  -- two columns do not differ from `κ` in the same row
  have hinj : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have a := hp k l
    rw [ite_eq_left hkl, Matrix.one_apply_ne hne, ← hkl] at a
    linarith [hp1 k]
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 hinj
  -- so `m² = 1`, and all entries of `κ` are equal
  obtain ⟨k₀, l₀, hkl⟩ := Fintype.one_lt_card_iff.1 (show 1 < Fintype.card d by omega)
  have hmm : m * m = 1 := by
    have a := hp k₀ l₀
    rw [ite_eq_right (fun e => hkl (hinj e)), Matrix.one_apply_ne hkl] at a
    linarith [hp1 k₀, hp1 l₀]
  have hκ : ∀ i j, κ i = κ j := by
    intro i j
    obtain ⟨k, rfl⟩ := hbij.2 i
    obtain ⟨l, rfl⟩ := hbij.2 j
    have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmm; exact zero_ne_one hmm
    exact mul_left_cancel₀ hm0 (by linarith [hp1 k, hp1 l])
  refine ⟨Equiv.ofBijective f hbij, m, mul_self_eq_one_iff.1 hmm, ?_⟩
  -- `P` maps the constant column to zero
  have hPc : ∀ i, ∑ j, centering d i j = 0 := by
    intro i
    have hd0 : (Fintype.card d : ℝ) ≠ 0 := by
      have : Fintype.card d ≠ 0 := by omega
      exact_mod_cast this
    simp [centering, Matrix.one_apply, Finset.sum_sub_distrib, hd0]
  ext i k
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ j, centering d i j * Q j k
      = ∑ j, (centering d i j * κ k₀ + m * (centering d i j *
          permMat (Equiv.ofBijective f hbij) j k)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hf k j, hκ j k₀, permMat, Matrix.of_apply, Equiv.ofBijective_apply]
        split_ifs <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hPc i, zero_mul, zero_add]

/-- **Case B of Proposition 7.** The equations `Q_ik σ_i - Z_ki σ'_k = ω_i` make every `ω_i` a
multiple of `σ_i`. -/
private theorem offset_mem_span (hd : 4 ≤ Fintype.card d) {Q Z : Matrix d d ℝ}
    (hQ : Q ∈ orthogonalGroup d ℝ) (hQ1 : Q *ᵥ 1 = 1 ∨ Q *ᵥ 1 = -1)
    {V : Type*} [AddCommGroup V] [Module ℝ V] {σ τ ω : d → V}
    (hσ : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![σ i, σ j, σ k])
    (h : ∀ i k, Q i k • σ i - Z k i • τ k = ω i) (i : d) : ∃ κ : ℝ, ω i = κ • σ i := by
  by_contra hi
  push Not at hi
  -- if `ω_i` is not a multiple of `σ_i`, all `σ'_k` lie in the plane of `σ_i` and `ω_i`
  have hplane : ∀ i, (∀ κ : ℝ, ω i ≠ κ • σ i) → ∀ k, τ k ∈ Submodule.span ℝ {σ i, ω i} := by
    intro i hi k
    have hz : Z k i ≠ 0 := fun h0 => hi (Q i k) (by rw [← h i k, h0, zero_smul, sub_zero])
    refine Submodule.mem_span_pair.2 ⟨(Z k i)⁻¹ * Q i k, -(Z k i)⁻¹, ?_⟩
    rw [← h i k, neg_smul, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul]
    abel
  -- of any three indices one, `l`, has `σ_l` outside of this plane
  obtain ⟨l, hl⟩ : ∃ l, σ l ∉ Submodule.span ℝ {σ i, ω i} := by
    by_contra hne
    push Not at hne
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ :=
      exists_three hd (fun j => j = i) fun a b ha hb => ha.trans hb.symm
    exact not_three_in_plane (hσ a b c hab hac hbc) (hne a) (hne b) (hne c)
  by_cases hωl : ∃ κ : ℝ, ω l = κ • σ l
  · -- if `ω_l = κ σ_l`, the row `l` of `Q` is constant
    obtain ⟨κ, hκ⟩ := hωl
    refine not_row_const hd hQ hQ1 l κ fun k => ?_
    by_contra hne
    have a : (Q l k - κ) • σ l = Z k l • τ k := by
      rw [sub_smul, ← hκ, ← h l k]
      abel
    refine hl ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 ?_)
    rw [a]
    exact Submodule.smul_mem _ _ (hplane i hi k)
  · -- otherwise all `σ'_k` lie in two different planes, and the row `i` of `Q` is constant
    push Not at hωl
    refine not_row_const hd hQ hQ1 i (Q i i) fun k => ?_
    by_contra hne
    -- if not, `σ_i` lies in the plane of `σ_l` and `ω_l`
    have a : (Q i k - Q i i) • σ i = Z k i • τ k - Z i i • τ i := by
      have b := (h i k).trans (h i i).symm
      rw [sub_eq_sub_iff_add_eq_add] at b
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, b, add_comm]
    have hσi : σ i ∈ Submodule.span ℝ {σ l, ω l} := by
      refine (Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 ?_
      rw [a]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hplane l hωl k))
        (Submodule.smul_mem _ _ (hplane l hωl i))
    have hωi : ω i ∈ Submodule.span ℝ {σ l, ω l} := by
      rw [← h i i]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hσi)
        (Submodule.smul_mem _ _ (hplane l hωl i))
    -- then `σ_l`, `σ_i`, `ω_i` are three independent vectors in this plane
    have hind : LinearIndependent ℝ ![σ l, σ i, ω i] := by
      refine linearIndependent_finCons.2 ⟨?_, ?_⟩
      · exact (LinearIndependent.pair_iff' (ne_zero_of_three hd hσ i)).2 fun a ha => hi a ha.symm
      · rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union]
    exact not_three_in_plane hind (Submodule.subset_span (Set.mem_insert _ _)) hσi hωi

/-- **Proposition 7 (LayerNorm).** "Let `Q` be orthogonal with `Q 𝟏 = ±𝟏`, let `d ≥ 4`, let `W` have
`d` rows and rank `d`, and let the scales `s_1, s_2, s_3` be such that any three of the vectors `σ_i
= (s_{1,i}, s_{2,i}, s_{3,i})`, `i = 1, …, d`, are linearly independent. If `P Q^⊤ diag(s_j) W = P
diag(s_j') W'` for `j = 1, 2, 3`, with scales `s_j'` without zero entries, then there are a
permutation matrix `Π` and a sign with `P Q = ± P Π`." The proof does not use that the entries of
`s_j'` are not zero, so this is no hypothesis here. -/
theorem exists_perm_of_scales_layerNorm (hd : 4 ≤ Fintype.card d) {Q : Matrix d d ℝ}
    (hQ : Q ∈ orthogonalGroup d ℝ) (hQ1 : Q *ᵥ 1 = 1 ∨ Q *ᵥ 1 = -1) {W : Matrix d n ℝ}
    (hW : W.rank = Fintype.card d) {s : Fin 3 → d → ℝ}
    (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ
      ![fun l => s l i, fun l => s l j, fun l => s l k])
    {s' : Fin 3 → d → ℝ} {W' : Matrix d n ℝ}
    (h : ∀ l, centering d * (Qᵀ * (diagonal (s l) * W)) = centering d * (diagonal (s' l) * W')) :
    ∃ (π : Equiv.Perm d) (u : ℝ), (u = 1 ∨ u = -1) ∧
      centering d * Q = u • (centering d * permMat π) := by
  -- `W` has a right inverse `V`; put `Z = W' V`
  obtain ⟨V, hV⟩ : ∃ V : Matrix n d ℝ, W * V = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hW)
  have h0 : ∀ l, centering d * (Qᵀ * diagonal (s l) - diagonal (s' l) * (W' * V)) = 0 := by
    intro l
    have a := congrArg (fun M => M * V) (h l)
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one] at a
    rw [Matrix.mul_sub, a, sub_self]
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- all rows of the difference are equal: `Q_ik σ_i - Z_ki σ'_k = ω_i`
  obtain ⟨ω, hω⟩ : ∃ ω : d → Fin 3 → ℝ, ∀ i k,
      Q i k • (fun l => s l i) - (W' * V) k i • (fun l => s' l k) = ω i := by
    refine ⟨fun i l => Q i i₀ * s l i - s' l i₀ * (W' * V) i₀ i, fun i k => funext fun l => ?_⟩
    have a := rows_eq_of_centering (h0 l) k i₀ i
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply] at a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← a, mul_comm (s' l k)]
  -- case B does not occur
  choose κ hκ using offset_mem_span (σ := fun i l => s l i) hd hQ hQ1 hs hω
  -- case A: `(Q_ik - κ_i) σ_i = Z_ki σ'_k`
  have hA : ∀ i k, (Q i k - κ i) • (fun l => s l i) = (W' * V) k i • (fun l => s' l k) := by
    intro i k
    rw [sub_smul, ← hκ i, ← hω i k, sub_sub_cancel]
  refine exists_perm_of_columns hd hQ hQ1 κ fun i j k hi hj => ?_
  by_contra hij
  -- a third index
  obtain ⟨a, b, -, hab, -, -, ha, hb, -⟩ :=
    exists_three hd (fun a => a = i) fun a b ha hb => ha.trans hb.symm
  obtain ⟨c, hci, hcj⟩ : ∃ c, i ≠ c ∧ j ≠ c := by
    by_cases haj : j = a
    · exact ⟨b, Ne.symm hb, haj ▸ hab⟩
    · exact ⟨a, Ne.symm ha, haj⟩
  exact not_both_multiples (hs i j c hij hci hcj) (sub_ne_zero.2 hi) (sub_ne_zero.2 hj)
    (hA i k) (hA j k)

omit [Fintype n] in
/-- **Lemma 10 (Diagonals).** "Let `Z` be a matrix with `d ≥ 4` rows, any three of which are
linearly independent, let `u_1`, `u_2` be rows without zero entries whose ratios `u_{2,i}/u_{1,i}`
are pairwise different, and let `P (diag(u̇_j) Z + diag(u_j) Ż) = 0` for `j = 1, 2`. Then `u̇_1 = λ
⊙ u_1`, `u̇_2 = λ ⊙ u_2` and `Ż = -diag(λ) Z` with one row `λ`." -/
theorem diagonals (hd : 4 ≤ Fintype.card d) {Z Z' : Matrix d n ℝ}
    (hZ : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![Z i, Z j, Z k])
    {u₁ u₂ u₁' u₂' : d → ℝ} (h₁ : ∀ i, u₁ i ≠ 0) (h₂ : ∀ i, u₂ i ≠ 0)
    (hr : ∀ i j, i ≠ j → u₂ i / u₁ i ≠ u₂ j / u₁ j)
    (e₁ : centering d * (diagonal u₁' * Z + diagonal u₁ * Z') = 0)
    (e₂ : centering d * (diagonal u₂' * Z + diagonal u₂ * Z') = 0) :
    ∃ l : d → ℝ, u₁' = l * u₁ ∧ u₂' = l * u₂ ∧ Z' = -(diagonal l * Z) := by
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- all rows of the two matrices are equal; `w₁` and `w₂` are these rows
  obtain ⟨w₁, hw₁⟩ : ∃ w : n → ℝ, ∀ i k, u₁' i * Z i k + u₁ i * Z' i k = w k :=
    ⟨_, fun i k => by
      simpa only [Matrix.add_apply, Matrix.diagonal_mul] using rows_eq_of_centering e₁ i i₀ k⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w : n → ℝ, ∀ i k, u₂' i * Z i k + u₂ i * Z' i k = w k :=
    ⟨_, fun i k => by
      simpa only [Matrix.add_apply, Matrix.diagonal_mul] using rows_eq_of_centering e₂ i i₀ k⟩
  -- divide by `u₁`, `u₂` and subtract
  have key : ∀ i k, (u₁' i / u₁ i - u₂' i / u₂ i) * Z i k = w₁ k / u₁ i - w₂ k / u₂ i := by
    intro i k
    have a := h₁ i
    have b := h₂ i
    rw [← hw₁ i k, ← hw₂ i k]
    field_simp
    ring
  -- for two different indices the factor on the left side is zero
  obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j, u₁' i / u₁ i - u₂' i / u₂ i = 0 ∧
      u₁' j / u₁ j - u₂' j / u₂ j = 0 ∧ i ≠ j := by
    by_contra hne
    push Not at hne
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := exists_three hd _ hne
    -- otherwise three rows of `Z` lie in the span of `w₁` and `w₂`
    have hmem : ∀ i, u₁' i / u₁ i - u₂' i / u₂ i ≠ 0 → Z i ∈ Submodule.span ℝ {w₁, w₂} := by
      intro i hi
      refine Submodule.mem_span_pair.2 ⟨(u₁' i / u₁ i - u₂' i / u₂ i)⁻¹ * (u₁ i)⁻¹,
        -((u₁' i / u₁ i - u₂' i / u₂ i)⁻¹ * (u₂ i)⁻¹), funext fun k => ?_⟩
      have h := key i k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← inv_mul_cancel_left₀ hi (Z i k), h]
      ring
    exact not_three_in_plane (hZ i j k hij hik hjk) (hmem i hi) (hmem j hj) (hmem k hk)
  -- so `w₁` is a multiple of `w₂` with two different factors, and both rows are zero
  have hw₂0 : ∀ k, w₂ k = 0 := by
    intro k
    have a := key i k
    have b := key j k
    rw [hi, zero_mul, eq_comm, sub_eq_zero, div_eq_div_iff (h₁ i) (h₂ i)] at a
    rw [hj, zero_mul, eq_comm, sub_eq_zero, div_eq_div_iff (h₁ j) (h₂ j)] at b
    have c := hr i j hij
    rw [Ne, div_eq_div_iff (h₁ i) (h₁ j), ← sub_eq_zero] at c
    refine (mul_eq_zero.1 ?_).resolve_left c
    linear_combination u₂ j * a - u₂ i * b
  have hw₁0 : ∀ k, w₁ k = 0 := by
    intro k
    have a := key i k
    rw [hi, zero_mul, hw₂0 k, zero_div, sub_zero, eq_comm, div_eq_zero_iff] at a
    exact a.resolve_right (h₁ i)
  -- the rows of `Z` are not zero, so the factor is zero for all indices
  have hl : ∀ i, u₁' i / u₁ i = u₂' i / u₂ i := by
    intro i
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (ne_zero_of_three (v := fun i => Z i) hd hZ i)
    have a := key i k
    rw [hw₁0, hw₂0, zero_div, zero_div, sub_zero] at a
    exact sub_eq_zero.1 ((mul_eq_zero.1 a).resolve_right hk)
  refine ⟨fun i => u₁' i / u₁ i, funext fun i => (div_mul_cancel₀ _ (h₁ i)).symm,
    funext fun i => ?_, ?_⟩
  · rw [Pi.mul_apply, hl i, div_mul_cancel₀ _ (h₂ i)]
  · ext i k
    have a := hw₁ i k
    have b := h₁ i
    rw [hw₁0] at a
    rw [Matrix.neg_apply, Matrix.diagonal_mul]
    field_simp
    linarith

end Diffusion
