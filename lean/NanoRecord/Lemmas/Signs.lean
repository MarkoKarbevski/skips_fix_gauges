import SkipsLean.Imports

/-!
# Rows with signs

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"Rows with signs", parts (i) to (iii).

"Let `s¹, …, sᵏ ∈ {+1, −1}ᵈ` be rows of signs and let `G` be a `d × d` matrix. We say that two
channels `i ≠ j` are *told apart* if `sᵃ_i sᵃ_j ≠ sᵇ_i sᵇ_j` for some `a` and `b`.
(i) For every row `ρ ∈ ℝᵈ` there is a row `ρ' ∈ ℝᵈ` with `(ρ ⊙ sᵃ) G = ρ' ⊙ sᵃ` for all `a`, if
and only if `G_ij = 0` for all channels `i, j` that are told apart.
(ii) If every two channels are told apart, the matrices `G` of (i) are the diagonal matrices.
(iii) If `s¹, …, sᵏ` are independent and uniformly distributed, the probability that some two
channels are not told apart is at most `d(d−1)/2 · 2^{−(k−1)}`."

Rows are functions `d → ℝ`, a matrix acts on a row from the right (`ρ ᵥ* G`), and the entrywise
product `ρ ⊙ s` of two rows is their product as functions, `ρ * s`.

* `IsSigns`, `ToldApart`: the rows of signs and the relation of the lemma.
* `signs_iff`: part (i).
* `signs_diagonal`: part (ii).
* `orthogonal_diagonal`: an orthogonal diagonal matrix has the entries `1` and `-1` (used with
  part (ii) in Section 3 of the paper).
* `signRows`, `card_not_told_apart_le`: part (iii), as a count over all `k × d` matrices of signs.

Part (iv) of the lemma is `Lemmas/SignsTwoRows.lean`. The remark after its proof is not stated.
-/

namespace NanoRecord

open Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d]

/-- A family of rows of signs: every entry is `1` or `-1`. -/
def IsSigns (s : ι → d → ℝ) : Prop :=
  ∀ a i, s a i = 1 ∨ s a i = -1

/-- The channels `i` and `j` are *told apart* by the rows `s`: `sᵃ_i sᵃ_j ≠ sᵇ_i sᵇ_j` for some
rows `a` and `b`. -/
def ToldApart (s : ι → d → ℝ) (i j : d) : Prop :=
  ∃ a b, s a i * s a j ≠ s b i * s b j

/-- **Part (i).** For every row `ρ` there is a row `ρ'` with `(ρ ⊙ sᵃ) G = ρ' ⊙ sᵃ` for all `a`,
if and only if `G i j = 0` for all channels `i`, `j` that are told apart. -/
theorem signs_iff (s : ι → d → ℝ) (hs : IsSigns s) (G : Matrix d d ℝ) :
    (∀ ρ : d → ℝ, ∃ ρ' : d → ℝ, ∀ a, (ρ * s a) ᵥ* G = ρ' * s a) ↔
      ∀ i j, ToldApart s i j → G i j = 0 := by
  constructor
  · rintro h i j ⟨a, b, hab⟩
    obtain ⟨ρ', hρ⟩ := h (Pi.single i 1)
    have key : ∀ c, s c i * s c j * G i j = ρ' j := by
      intro c
      have h1 : s c i * G i j = ρ' j * s c j := by
        have h2 := congrFun (hρ c) j
        have h3 : (Pi.single i 1 * s c : d → ℝ) = Pi.single i (s c i) := by
          ext l
          by_cases hl : l = i
          · subst hl; simp
          · simp [hl]
        rw [h3, Matrix.single_vecMul] at h2
        simpa using h2
      rcases hs c j with h4 | h4 <;> rw [h4] at h1 ⊢ <;> linarith
    have h5 : (s a i * s a j - s b i * s b j) * G i j = 0 := by
      rw [sub_mul, key a, key b, sub_self]
    exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hab)
  · intro h ρ
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨b⟩⟩
    · exact ⟨0, fun a => (hι.false a).elim⟩
    · refine ⟨((ρ * s b) ᵥ* G) * s b, fun a => ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : ToldApart s i j
      · simp [h i j hij]
      · have h1 : s a i * s a j = s b i * s b j := by
          by_contra hne
          exact hij ⟨a, b, hne⟩
        have h2 : s a j * s a j = 1 := by
          rcases hs a j with h4 | h4 <;> rw [h4] <;> norm_num
        calc ρ i * s a i * G i j = ρ i * (s a i * (s a j * s a j)) * G i j := by rw [h2, mul_one]
          _ = ρ i * (s a i * s a j) * s a j * G i j := by ring
          _ = ρ i * s b i * G i j * s b j * s a j := by rw [h1]; ring

omit [Fintype d] [DecidableEq d] in
/-- A channel is not told apart from itself. -/
private lemma not_toldApart_self (s : ι → d → ℝ) (hs : IsSigns s) (i : d) :
    ¬ ToldApart s i i := by
  rintro ⟨a, b, hab⟩
  apply hab
  rcases hs a i with h1 | h1 <;> rcases hs b i with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- **Part (ii).** If every two channels are told apart, the matrices `G` of part (i) are the
diagonal matrices. -/
theorem signs_diagonal (s : ι → d → ℝ) (hs : IsSigns s)
    (hall : ∀ i j, i ≠ j → ToldApart s i j) (G : Matrix d d ℝ) :
    (∀ ρ : d → ℝ, ∃ ρ' : d → ℝ, ∀ a, (ρ * s a) ᵥ* G = ρ' * s a) ↔
      ∃ g : d → ℝ, G = Matrix.diagonal g := by
  rw [signs_iff s hs G]
  constructor
  · intro h
    refine ⟨fun i => G i i, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij, h i j (hall i j hij)]
  · rintro ⟨g, rfl⟩ i j hij
    refine Matrix.diagonal_apply_ne _ ?_
    rintro rfl
    exact not_toldApart_self s hs i hij

/-- An orthogonal diagonal matrix has the entries `1` and `-1`. -/
theorem orthogonal_diagonal (g : d → ℝ)
    (h : Matrix.diagonal g ∈ Matrix.orthogonalGroup d ℝ) : ∀ i, g i = 1 ∨ g i = -1 := by
  intro i
  have h1 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff d ℝ).mp h) i) i
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at h1
  exact mul_self_eq_one_iff.mp (by simpa using h1)

/-- The rows of signs of a `k × d` matrix of bits: `1` for `true` and `-1` for `false`. -/
def signRows {k : ℕ} (σ : Fin k → d → Bool) : Fin k → d → ℝ :=
  fun a i => if σ a i then 1 else -1

omit [Fintype d] [DecidableEq d] in
/-- The rows `signRows σ` are rows of signs. -/
theorem isSigns_signRows {k : ℕ} (σ : Fin k → d → Bool) : IsSigns (signRows σ) := by
  intro a i
  unfold signRows
  cases σ a i <;> simp

omit [Fintype d] [DecidableEq d] in
/-- If `i` and `j` are not told apart, the bits at `i` and `j` agree in all rows or in none. -/
private lemma bits_of_not_toldApart {k : ℕ} (σ : Fin k → d → Bool) {i j : d}
    (h : ¬ ToldApart (signRows σ) i j) (a b : Fin k) :
    (σ a i ^^ σ a j) = (σ b i ^^ σ b j) := by
  have h1 : signRows σ a i * signRows σ a j = signRows σ b i * signRows σ b j := by
    by_contra hne
    exact h ⟨a, b, hne⟩
  revert h1
  unfold signRows
  cases σ a i <;> cases σ a j <;> cases σ b i <;> cases σ b j <;> norm_num

open Classical in
/-- The count for one pair of channels: flipping the bits at `i` in the rows after the first one
gives `2^n` different matrices of bits for every matrix that does not tell `i` and `j` apart. -/
private lemma card_pair_le (n : ℕ) (i j : d) (hij : i ≠ j) :
    (Finset.univ.filter fun σ : Fin (n + 1) → d → Bool =>
      ¬ ToldApart (signRows σ) i j).card * 2 ^ n ≤ 2 ^ ((n + 1) * Fintype.card d) := by
  let f : (Fin (n + 1) → d → Bool) × (Fin n → Bool) → (Fin (n + 1) → d → Bool) :=
    fun p a => Function.update (p.1 a) i (p.1 a i ^^ (Fin.cons false p.2 : Fin (n + 1) → Bool) a)
  have hinj : Set.InjOn f ((Finset.univ.filter fun σ : Fin (n + 1) → d → Bool =>
      ¬ ToldApart (signRows σ) i j) ×ˢ (Finset.univ : Finset (Fin n → Bool)) : Finset _) := by
    rintro ⟨σ, c⟩ hσ ⟨τ, e⟩ hτ hf
    have hσ' := bits_of_not_toldApart σ (Finset.mem_filter.mp (Finset.mem_product.mp hσ).1).2
    have hτ' := bits_of_not_toldApart τ (Finset.mem_filter.mp (Finset.mem_product.mp hτ).1).2
    have hne : ∀ a l, l ≠ i → σ a l = τ a l := by
      intro a l hl
      simpa [f, hl] using congrFun (congrFun hf a) l
    have hi : ∀ a, (σ a i ^^ (Fin.cons false c : Fin (n + 1) → Bool) a) =
        (τ a i ^^ (Fin.cons false e : Fin (n + 1) → Bool) a) := by
      intro a
      simpa [f] using congrFun (congrFun hf a) i
    have h0 : σ 0 i = τ 0 i := by simpa using hi 0
    have hall : ∀ a, σ a i = τ a i := by
      intro a
      have h1 := hσ' a 0
      have h2 := hτ' a 0
      rw [← h0, ← hne 0 j hij.symm, ← h1, ← hne a j hij.symm] at h2
      exact (Bool.xor_left_inj.mp h2).symm
    have hστ : σ = τ := by
      funext a l
      by_cases hl : l = i
      · rw [hl, hall a]
      · exact hne a l hl
    have hce : c = e := by
      funext a
      have h1 := hi a.succ
      rw [hall a.succ, Fin.cons_succ, Fin.cons_succ] at h1
      exact Bool.xor_right_inj.mp h1
    rw [hστ, hce]
  have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ] at hcard
  simpa [← pow_mul, mul_comm] using hcard

/-- **Part (iii).** Among the `2^(k d)` matrices of signs with `k ≥ 1` rows, the share of those
for which some two channels are not told apart is at most `d(d−1)/2 · 2^{−(k−1)}`: their number
times `2^(k−1)` is at most `(d choose 2) · 2^(k d)`. -/
theorem card_not_told_apart_le (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {σ : Fin k → d → Bool // ∃ i j, i ≠ j ∧ ¬ ToldApart (signRows σ) i j} * 2 ^ (k - 1)
      ≤ (Fintype.card d).choose 2 * 2 ^ (k * Fintype.card d) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let E : Finset d → Finset (Fin (n + 1) → d → Bool) := fun S =>
    Finset.univ.filter fun σ => ∀ i ∈ S, ∀ j ∈ S, ¬ ToldApart (signRows σ) i j
  have hsub : (Finset.univ.filter fun σ : Fin (n + 1) → d → Bool =>
      ∃ i j, i ≠ j ∧ ¬ ToldApart (signRows σ) i j) ⊆
      (Finset.powersetCard 2 (Finset.univ : Finset d)).biUnion E := by
    intro σ hσ
    obtain ⟨i, j, hij, hT⟩ := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_biUnion.mpr ⟨{i, j}, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hself := not_toldApart_self (signRows σ) (isSigns_signRows σ)
      have hT' : ¬ ToldApart (signRows σ) j i := by
        rintro ⟨a, b, hab⟩
        exact hT ⟨a, b, by rwa [mul_comm, mul_comm (signRows σ b i)]⟩
      intro x hx y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hself _
      · exact hT
      · exact hT'
      · exact hself _
  have hE : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset d),
      (E S).card * 2 ^ n ≤ 2 ^ ((n + 1) * Fintype.card d) := by
    intro S hS
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) (card_pair_le n i j hij)
    intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hσ).2 i (by simp) j (by simp)⟩
  calc _ ≤ (∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset d), (E S).card) * 2 ^ n :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ S ∈ Finset.powersetCard 2 (Finset.univ : Finset d), (E S).card * 2 ^ n :=
        Finset.sum_mul _ _ _
    _ ≤ (Finset.powersetCard 2 (Finset.univ : Finset d)).card •
        2 ^ ((n + 1) * Fintype.card d) := Finset.sum_le_card_nsmul _ _ _ hE
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

end NanoRecord
