import SkipsLean.Imports

/-!
# Segments of hidden states

Paper, Section 3: "Identity skips join the hidden states into *segments*: `h_{ℓ-1}` and `h_ℓ` belong
to the same segment if layer `ℓ` has an identity skip. All hidden states of a segment share one
matrix `G`. We call a segment *free* if no plain layer writes into it."

* `Link`: what matters here of a layer and its skip: whether the layer writes its cells directly
  (`plain`), and whether the skip is the identity (`tied`).
* `Link.Rel`: the changes of basis `Z` before and `Z'` behind a layer that can go together, to first
  order: Appendix B.1, "`Z_ℓ = 0` if layer `ℓ` is plain and `Z_ℓ = Z_{ℓ-1}` if it has an identity
  skip."
* `freeSegments`: **the number `F` of free segments.**
* `firstFree`, `laterFree`: whether the segment of `h_0` is free, and the number of the other free
  segments, for the induction over the layers.
-/

namespace LSTM

open Matrix

/-- **A layer and its skip,** as far as changes of basis are concerned (see the header). -/
structure Link where
  plain : Prop
  tied : Prop

/-- **The changes of basis before and behind a layer that go together,** to first order. -/
def Link.Rel {d : Type} (k : Link) (Z Z' : Matrix d d ℝ) : Prop :=
  (k.plain → Z' = 0) ∧ (k.tied → Z' = Z)

variable {L : ℕ}

/-- The hidden state `k` is the first one of its segment: it is `h_0`, or the layer that writes it
has no identity skip. -/
def StartsSegment (κ : Fin L → Link) (k : Fin (L + 1)) : Prop :=
  ∀ ℓ : Fin L, ℓ.succ = k → ¬ (κ ℓ).tied

/-- Identity skips lead from the hidden state `k` to the hidden state `m`. -/
def SameSegment (κ : Fin L → Link) (k m : Fin (L + 1)) : Prop :=
  k ≤ m ∧ ∀ ℓ : Fin L, k ≤ ℓ.castSucc → ℓ.succ ≤ m → (κ ℓ).tied

/-- No plain layer writes into the segment that starts with the hidden state `k`. -/
def FreeFrom (κ : Fin L → Link) (k : Fin (L + 1)) : Prop :=
  ∀ ℓ : Fin L, SameSegment κ k ℓ.succ → ¬ (κ ℓ).plain

/-- **The number `F` of free segments.** -/
noncomputable def freeSegments (κ : Fin L → Link) : ℕ :=
  Nat.card {k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k}

/-- The segment of `h_0` is free. -/
def firstFree (κ : Fin L → Link) : Prop := FreeFrom κ 0

/-- The number of the free segments that do not contain `h_0`. -/
noncomputable def laterFree (κ : Fin L → Link) : ℕ :=
  Nat.card {k : Fin (L + 1) // k ≠ 0 ∧ StartsSegment κ k ∧ FreeFrom κ k}

/-! ### The recursion over the layers -/

/-- Helper: the first hidden state starts its segment. -/
private theorem startsSegment_zero (κ : Fin L → Link) : StartsSegment κ 0 :=
  fun ℓ h => absurd h (Fin.succ_ne_zero ℓ)

/-- Helper: identity skips lead from `h_{k+1}` to `h_{m+1}` if they lead from the `k`-th to the
`m`-th hidden state of the network behind the first layer. -/
private theorem sameSegment_succ_succ (κ : Fin (L + 1) → Link) (k m : Fin (L + 1)) :
    SameSegment κ k.succ m.succ ↔ SameSegment (fun ℓ => κ ℓ.succ) k m := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Fin.succ_le_succ_iff.1 h1, fun ℓ h3 h4 =>
      h2 ℓ.succ (by rw [Fin.castSucc_succ]; exact Fin.succ_le_succ_iff.2 h3)
        (Fin.succ_le_succ_iff.2 h4)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Fin.succ_le_succ_iff.2 h1, fun ℓ h3 h4 => ?_⟩
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact absurd h3 (by rw [Fin.castSucc_zero]; exact (Fin.succ_pos k).not_ge)
    · exact h2 ℓ (Fin.succ_le_succ_iff.1 (by rwa [Fin.castSucc_succ] at h3))
        (Fin.succ_le_succ_iff.1 h4)

/-- Helper: identity skips lead from `h_0` to `h_{m+1}` if the first layer has one and they lead
from `h_1` to `h_{m+1}`. -/
private theorem sameSegment_zero_succ (κ : Fin (L + 1) → Link) (m : Fin (L + 1)) :
    SameSegment κ 0 m.succ ↔ (κ 0).tied ∧ SameSegment (fun ℓ => κ ℓ.succ) 0 m := by
  constructor
  · rintro ⟨-, h2⟩
    refine ⟨h2 0 (Fin.zero_le _) (Fin.succ_le_succ_iff.2 (Fin.zero_le _)), Fin.zero_le _,
      fun ℓ _ h4 => h2 ℓ.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.2 h4)⟩
  · rintro ⟨h1, -, h2⟩
    refine ⟨Fin.zero_le _, fun ℓ _ h4 => ?_⟩
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact h1
    · exact h2 ℓ (Fin.zero_le _) (Fin.succ_le_succ_iff.1 h4)

/-- Helper: a hidden state is in its own segment. -/
private theorem sameSegment_self (κ : Fin L → Link) (k : Fin (L + 1)) : SameSegment κ k k :=
  ⟨le_rfl, fun _ h1 h2 => absurd (h2.trans h1) (Fin.castSucc_lt_succ).not_ge⟩

/-- Helper: the segment that starts with `h_1` is free if the first layer is not plain and the first
segment behind it is free. -/
private theorem freeFrom_one (κ : Fin (L + 1) → Link) :
    FreeFrom κ (Fin.succ 0) ↔ ¬ (κ 0).plain ∧ firstFree fun ℓ => κ ℓ.succ := by
  constructor
  · refine fun h => ⟨h 0 (sameSegment_self κ _), fun ℓ hℓ => h ℓ.succ ?_⟩
    exact (sameSegment_succ_succ κ 0 ℓ.succ).2 hℓ
  · rintro ⟨h1, h2⟩ ℓ hℓ
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact h1
    · exact h2 ℓ ((sameSegment_succ_succ κ 0 ℓ.succ).1 hℓ)

/-- Helper: the same for a segment that starts later, which the first layer does not write into. -/
private theorem freeFrom_succ_succ (κ : Fin (L + 1) → Link) (k : Fin L) :
    FreeFrom κ k.succ.succ ↔ FreeFrom (fun ℓ => κ ℓ.succ) k.succ := by
  constructor
  · exact fun h ℓ hℓ => h ℓ.succ ((sameSegment_succ_succ κ k.succ ℓ.succ).2 hℓ)
  · intro h ℓ hℓ
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact absurd (Fin.succ_le_succ_iff.1 hℓ.1) (Fin.succ_pos k).not_ge
    · exact h ℓ ((sameSegment_succ_succ κ k.succ ℓ.succ).1 hℓ)

/-- Helper: `h_1` starts a segment if the first layer has no identity skip. -/
private theorem startsSegment_one (κ : Fin (L + 1) → Link) :
    StartsSegment κ (Fin.succ 0) ↔ ¬ (κ 0).tied :=
  ⟨fun h => h 0 rfl, fun h ℓ hℓ => by rwa [Fin.succ_injective _ hℓ]⟩

/-- Helper: a later hidden state starts a segment if it does so behind the first layer. -/
private theorem startsSegment_succ_succ (κ : Fin (L + 1) → Link) (k : Fin L) :
    StartsSegment κ k.succ.succ ↔ StartsSegment (fun ℓ => κ ℓ.succ) k.succ := by
  constructor
  · exact fun h ℓ hℓ => h ℓ.succ (congrArg Fin.succ hℓ)
  · intro h ℓ hℓ
    have h1 : ℓ = k.succ := Fin.succ_injective _ hℓ
    rw [h1]
    exact h k rfl

open Classical in
/-- Helper: the number of the later free segments, counted from `h_1` on. -/
private theorem laterFree_eq (κ : Fin L → Link) : laterFree κ
    = (Finset.univ.filter fun k : Fin L => StartsSegment κ k.succ ∧ FreeFrom κ k.succ).card := by
  rw [laterFree, Nat.card_eq_fintype_card, Fintype.card_subtype, Fin.card_filter_univ_succ,
    ite_eq_right (fun h => h.1 rfl)]
  exact congrArg Finset.card (Finset.filter_congr fun k _ =>
    ⟨fun h => h.2, fun h => ⟨Fin.succ_ne_zero k, h⟩⟩)

open Classical in
/-- The free segments are that of `h_0`, if it is free, and the others. -/
theorem freeSegments_eq (κ : Fin L → Link) :
    freeSegments κ = laterFree κ + if firstFree κ then 1 else 0 := by
  rw [laterFree_eq, freeSegments, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fin.card_filter_univ_succ]
  by_cases h : firstFree κ
  · rw [ite_eq_left ⟨startsSegment_zero κ, h⟩, ite_eq_left h]
  · rw [ite_eq_right fun h1 => h h1.2, ite_eq_right h, add_zero]

/-- Without layers, `h_0` is free. -/
theorem firstFree_zero (κ : Fin 0 → Link) : firstFree κ := fun ℓ => ℓ.elim0

theorem laterFree_zero (κ : Fin 0 → Link) : laterFree κ = 0 := by
  classical
  rw [laterFree_eq]
  rfl

/-- **One layer more in front:** the segment of `h_0` is free if the first layer has no identity
skip, or if it is not plain and the segment of the next hidden state is free. -/
theorem firstFree_succ (κ : Fin (L + 1) → Link) :
    firstFree κ ↔ ((κ 0).tied → ¬ (κ 0).plain ∧ firstFree fun ℓ => κ ℓ.succ) := by
  constructor
  · refine fun h ht => ⟨h 0 ((sameSegment_zero_succ κ 0).2 ⟨ht, sameSegment_self _ _⟩),
      fun ℓ hℓ => h ℓ.succ ((sameSegment_zero_succ κ ℓ.succ).2 ⟨ht, hℓ⟩)⟩
  · intro h ℓ hℓ
    have h1 := (sameSegment_zero_succ κ ℓ).1 hℓ
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact (h h1.1).1
    · exact (h h1.1).2 ℓ h1.2

open Classical in
/-- **One layer more in front:** the other free segments are those of the network behind the first
layer, and the segment of the next hidden state if it is free and the first layer is neither plain
nor has an identity skip. -/
theorem laterFree_succ (κ : Fin (L + 1) → Link) :
    laterFree κ = laterFree (fun ℓ => κ ℓ.succ)
      + if ¬ (κ 0).tied ∧ ¬ (κ 0).plain ∧ firstFree (fun ℓ => κ ℓ.succ) then 1 else 0 := by
  rw [laterFree_eq κ, laterFree_eq fun ℓ => κ ℓ.succ, Fin.card_filter_univ_succ]
  have h1 : (Finset.univ.filter fun k : Fin L => StartsSegment κ k.succ.succ
        ∧ FreeFrom κ k.succ.succ).card
      = (Finset.univ.filter fun k : Fin L => StartsSegment (fun ℓ => κ ℓ.succ) k.succ
        ∧ FreeFrom (fun ℓ => κ ℓ.succ) k.succ).card :=
    congrArg Finset.card (Finset.filter_congr fun k _ =>
      and_congr (startsSegment_succ_succ κ k) (freeFrom_succ_succ κ k))
  have h2 : (StartsSegment κ (Fin.succ 0) ∧ FreeFrom κ (Fin.succ 0))
      ↔ ¬ (κ 0).tied ∧ ¬ (κ 0).plain ∧ firstFree fun ℓ => κ ℓ.succ :=
    and_congr (startsSegment_one κ) (freeFrom_one κ)
  rw [h1]
  by_cases h : ¬ (κ 0).tied ∧ ¬ (κ 0).plain ∧ firstFree fun ℓ => κ ℓ.succ
  · rw [ite_eq_left (h2.2 h), ite_eq_left h]
  · rw [ite_eq_right fun h3 => h (h2.1 h3), ite_eq_right h, add_zero]

/-! ### The cases of Table 1 -/

/-- Without identity skips and with plain layers only, `h_0` is the only free segment. -/
theorem freeSegments_of_plain {κ : Fin L → Link} (hp : ∀ ℓ, (κ ℓ).plain)
    (ht : ∀ ℓ, ¬ (κ ℓ).tied) : freeSegments κ = 1 := by
  classical
  have h : firstFree κ ∧ laterFree κ = 0 := by
    induction L with
    | zero => exact ⟨firstFree_zero κ, laterFree_zero κ⟩
    | succ L ih =>
      refine ⟨(firstFree_succ κ).2 fun h => absurd h (ht 0), ?_⟩
      rw [laterFree_succ, (ih (fun ℓ => hp ℓ.succ) fun ℓ => ht ℓ.succ).2,
        ite_eq_right fun h => h.2.1 (hp 0)]
  rw [freeSegments_eq, h.2, ite_eq_left h.1]

/-- Without identity skips and with projected layers only, every hidden state is a free segment. -/
theorem freeSegments_of_projected {κ : Fin L → Link} (hp : ∀ ℓ, ¬ (κ ℓ).plain)
    (ht : ∀ ℓ, ¬ (κ ℓ).tied) : freeSegments κ = L + 1 := by
  classical
  have h : firstFree κ ∧ laterFree κ = L := by
    induction L with
    | zero => exact ⟨firstFree_zero κ, laterFree_zero κ⟩
    | succ L ih =>
      have h1 := ih (fun ℓ => hp ℓ.succ) fun ℓ => ht ℓ.succ
      refine ⟨(firstFree_succ κ).2 fun h => absurd h (ht 0), ?_⟩
      rw [laterFree_succ, h1.2, ite_eq_left ⟨ht 0, hp 0, h1.1⟩]
  rw [freeSegments_eq, h.2, ite_eq_left h.1]

/-- With identity skips at all layers and one plain layer, no segment is free. -/
theorem freeSegments_of_tied_plain {κ : Fin L → Link} (ht : ∀ ℓ, (κ ℓ).tied)
    (hp : ∃ ℓ, (κ ℓ).plain) : freeSegments κ = 0 := by
  classical
  have h : ¬ firstFree κ ∧ laterFree κ = 0 := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨ℓ, hℓ⟩ := hp
      exact h ℓ ⟨Fin.zero_le _, fun m _ _ => ht m⟩ hℓ
    · clear hp
      induction L with
      | zero => exact laterFree_zero κ
      | succ L ih => rw [laterFree_succ, ih fun ℓ => ht ℓ.succ, ite_eq_right fun h => h.1 (ht 0)]
  rw [freeSegments_eq, h.2, ite_eq_right h.1]

/-- With identity skips at all layers and projected layers only, the one segment is free. -/
theorem freeSegments_of_tied_projected {κ : Fin L → Link} (ht : ∀ ℓ, (κ ℓ).tied)
    (hp : ∀ ℓ, ¬ (κ ℓ).plain) : freeSegments κ = 1 := by
  classical
  have h : laterFree κ = 0 := by
    clear hp
    induction L with
    | zero => exact laterFree_zero κ
    | succ L ih => rw [laterFree_succ, ih fun ℓ => ht ℓ.succ, ite_eq_right fun h => h.1 (ht 0)]
  have h1 : firstFree κ := fun ℓ _ => hp ℓ
  rw [freeSegments_eq, h, ite_eq_left h1]

end LSTM
