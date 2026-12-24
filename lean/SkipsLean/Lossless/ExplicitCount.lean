import SkipsLean.Lossless.Explicit

/-!
# How many entries the explicit reductions of a transformer fix

Paper (extended abstract): Appendix B, "Exact reduction inside the layers": "This fixes `2 d_h²`
entries per head", "This fixes one entry per hidden unit", and the display of part (iii), "The
number of fixed entries is `d_model² + layer symmetries` with identity skips, `(L+1) d_model² +
layer symmetries` without skips, with `d_model (d_model - 1)/2` in the place of `d_model²` under
pre-RMSNorm." The entries are in `Lossless/Explicit.lean`.
-/

namespace Skips

open Matrix

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ) (R : ReductionRows dIn d dOut H dh hid)

/-! ### Counting on plain sums, products and sigma types -/

/-- A subset of a sum of four finite types is counted part by part. -/
private theorem card_four_cnt {X₁ X₂ X₃ X₄ : Type*} [Finite X₁] [Finite X₂] [Finite X₃] [Finite X₄]
    {p : X₁ ⊕ (X₂ ⊕ (X₃ ⊕ X₄)) → Prop} {a b c e n : ℕ} (hE : Nat.card {x // p (.inl x)} = a)
    (hR : Nat.card {x // p (.inr (.inl x))} = b) (hW : Nat.card {x // p (.inr (.inr (.inl x)))} = c)
    (hD : Nat.card {x // p (.inr (.inr (.inr x)))} = e) (h : a + (b + (c + e)) = n) :
    Nat.card {x // p x} = n := by
  rw [Nat.card_congr (Equiv.subtypeSum (p := p)), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSum (p := fun e => p (.inr e))), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSum (p := fun e => p (.inr (.inr e)))), Nat.card_sum,
    hE, hR, hW, hD, h]

/-- A subset of a sigma type over the blocks is counted block by block. -/
private theorem card_sigma_cnt {X : Fin L → Type*} [∀ ℓ, Finite (X ℓ)] (p : (Σ ℓ, X ℓ) → Prop) :
    Nat.card {e // p e} = ∑ ℓ, Nat.card {x // p ⟨ℓ, x⟩} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun e => ⟨e.1.1, e.1.2, e.2⟩
      invFun := fun e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Nothing satisfies a predicate that is never true. -/
private theorem card_none_cnt {X : Type*} {p : X → Prop} (h : ∀ x, ¬ p x) :
    Nat.card {x // p x} = 0 :=
  have : IsEmpty {x // p x} := ⟨fun x => h x.1 x.2⟩
  Nat.card_of_isEmpty

/-- Pairs whose first member is one of the rows chosen by the injection `r`: they are as many as
the pairs that name the row by its index. -/
private theorem card_rows_cnt {X K Y : Type*} (r : K ↪ X) (q : K → Y → Prop) {p : X × Y → Prop}
    (h : ∀ x y, p (x, y) ↔ ∃ k, x = r k ∧ q k y) :
    Nat.card {e // p e} = Nat.card {e : K × Y // q e.1 e.2} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun e => ⟨(r e.1.1, e.1.2), (h _ _).2 ⟨_, rfl, e.2⟩⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨k, y⟩, hk⟩ ⟨⟨k', y'⟩, hk'⟩ he
    have h1 := congrArg (fun e => e.1.1) he
    have h2 := congrArg (fun e => e.1.2) he
    obtain rfl := r.injective h1
    obtain rfl : y = y' := h2
    rfl
  · rintro ⟨⟨x, y⟩, hp⟩
    obtain ⟨k, rfl, hq⟩ := (h _ _).1 hp
    exact ⟨⟨(k, y), hq⟩, rfl⟩

/-- `d` full rows of length `d`: `d²` entries. -/
private theorem card_square_cnt {X : Type*} (r : d ↪ X) {p : X × d → Prop}
    (h : ∀ x y, p (x, y) ↔ ∃ k, x = r k) : Nat.card {e // p e} = Fintype.card d ^ 2 := by
  rw [card_rows_cnt r (fun _ _ => True) (fun x y => by simp [h]),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_prod,
    Nat.card_eq_fintype_card, sq]

/-- There are `d (d - 1) / 2` pairs `i < j`: the pairs `i < j` and `j < i` together are the pairs
of different indices. -/
private theorem card_lt_cnt [LinearOrder d] :
    Nat.card {e : d × d // e.1 < e.2} = Fintype.card d * (Fintype.card d - 1) / 2 := by
  classical
  have hswap : Nat.card {e : d × d // e.2 < e.1} = Nat.card {e : d × d // e.1 < e.2} :=
    Nat.card_congr ((Equiv.prodComm d d).subtypeEquiv fun _ => Iff.rfl)
  have hne : Nat.card {e : d × d // e.1 < e.2} + Nat.card {e : d × d // e.2 < e.1}
      = Fintype.card d * (Fintype.card d - 1) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint, Nat.mul_sub_one, ← Finset.card_univ,
      ← Finset.offDiag_card]
    · congr 1
      ext e
      simp [lt_or_lt_iff_ne]
    · exact Finset.disjoint_filter.2 fun e _ h1 h2 => lt_asymm h1 h2
  omega

/-- The entries on one side of the diagonal in `d` rows of length `d`. -/
private theorem card_strict_cnt [LinearOrder d] {X : Type*} (r : d ↪ X) {p : X × d → Prop}
    (h : ∀ x y, p (x, y) ↔ ∃ k, x = r k ∧ k < y) :
    Nat.card {e // p e} = Fintype.card d * (Fintype.card d - 1) / 2 := by
  rw [card_rows_cnt r (fun k y => k < y) h, card_lt_cnt]

/-- Exchanging rows and columns does not change a count. -/
private theorem card_swap_cnt {X Y : Type*} (p : X × Y → Prop) :
    Nat.card {e // p e} = Nat.card {e : Y × X // p (e.2, e.1)} :=
  Nat.card_congr ((Equiv.prodComm X Y).subtypeEquiv fun _ => Iff.rfl)

omit [Fintype d] in
/-- One block, the read: a subset of the places of `[queries, keys, values | second part]` that
holds the rows `r` of the queries and of the values has `2 d_h²` entries per head, and those of the
second part. -/
private theorem card_read_cnt {h k u : Type*} [Finite d] [Fintype h] [Fintype k] [Finite u]
    (r : k ↪ d) {p : d × ((h × (k ⊕ (k ⊕ k))) ⊕ u) → Prop}
    (hQ : ∀ j i c, p (j, .inl (i, .inl c)) ↔ ∃ c', j = r c')
    (hK : ∀ j i c, ¬ p (j, .inl (i, .inr (.inl c))))
    (hV : ∀ j i c, p (j, .inl (i, .inr (.inr c))) ↔ ∃ c', j = r c') :
    Nat.card {e // p e} = Fintype.card h * (2 * Fintype.card k ^ 2)
      + Nat.card {e : d × u // p (e.1, .inr e.2)} := by
  -- the three kinds of places: queries, values, second part
  have e : ((k × (h × k)) ⊕ (k × (h × k))) ⊕ {e : d × u // p (e.1, .inr e.2)} ≃ {e // p e} := by
    refine Equiv.ofBijective (Sum.elim (Sum.elim
      (fun x => ⟨(r x.1, .inl (x.2.1, .inl x.2.2)), (hQ _ _ _).2 ⟨_, rfl⟩⟩)
      (fun x => ⟨(r x.1, .inl (x.2.1, .inr (.inr x.2.2))), (hV _ _ _).2 ⟨_, rfl⟩⟩))
      (fun x => ⟨(x.1.1, .inr x.1.2), x.2⟩)) ⟨?_, ?_⟩
    · rintro ((⟨a, i, c⟩ | ⟨a, i, c⟩) | ⟨⟨a, c⟩, hp⟩) ((⟨a', i', c'⟩ | ⟨a', i', c'⟩) |
        ⟨⟨a', c'⟩, hp'⟩) he <;> simp_all
    · rintro ⟨⟨j, (⟨i, c | c | c⟩ | c)⟩, hp⟩
      · obtain ⟨c', rfl⟩ := (hQ _ _ _).1 hp
        exact ⟨.inl (.inl (c', i, c)), rfl⟩
      · exact (hK _ _ _ hp).elim
      · obtain ⟨c', rfl⟩ := (hV _ _ _).1 hp
        exact ⟨.inl (.inr (c', i, c)), rfl⟩
      · exact ⟨.inr ⟨(j, c), hp⟩, rfl⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := h), Nat.card_eq_fintype_card (α := k)]
  ring

omit [Fintype d] in
/-- The gated hidden units of one block: the entries of one row of the value matrix. -/
private theorem card_value_cnt {u : Type*} [Fintype u] (j₀ : d) {p : d × (u ⊕ u) → Prop}
    (hG : ∀ j i, ¬ p (j, .inl i)) (hV : ∀ j i, p (j, .inr i) ↔ j = j₀) :
    Nat.card {e // p e} = Fintype.card u := by
  rw [← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨(j₀, .inr i), (hV _ _).2 rfl⟩) ⟨?_, ?_⟩)
  · intro i i' he
    simpa using he
  · rintro ⟨⟨j, i | i⟩, hp⟩
    · exact (hG _ _ hp).elim
    · obtain rfl := (hV _ _).1 hp
      exact ⟨i, rfl⟩

/-- The reads of a network of attention blocks and gated blocks. -/
private theorem card_readsGated_cnt (r : ∀ ℓ, dh ℓ ↪ d) (j₀ : d)
    {p : (Σ ℓ, d × ((H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ⊕ (hid ℓ ⊕ hid ℓ))) → Prop}
    (hQ : ∀ ℓ j i c, p ⟨ℓ, j, .inl (i, .inl c)⟩ ↔ ∃ c', j = r ℓ c')
    (hK : ∀ ℓ j i c, ¬ p ⟨ℓ, j, .inl (i, .inr (.inl c))⟩)
    (hV : ∀ ℓ j i c, p ⟨ℓ, j, .inl (i, .inr (.inr c))⟩ ↔ ∃ c', j = r ℓ c')
    (hG : ∀ ℓ j i, ¬ p ⟨ℓ, j, .inr (.inl i)⟩) (hU : ∀ ℓ j i, p ⟨ℓ, j, .inr (.inr i)⟩ ↔ j = j₀) :
    Nat.card {e // p e}
      = ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  rw [card_sigma_cnt]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [card_read_cnt (r ℓ) (hQ ℓ) (hK ℓ) (hV ℓ),
    card_value_cnt (p := fun e => p ⟨ℓ, e.1, .inr e.2⟩) j₀ (hG ℓ) (hU ℓ)]

/-- The reads of a network of attention blocks and MLP blocks. -/
private theorem card_readsMlp_cnt (r : ∀ ℓ, dh ℓ ↪ d)
    {p : (Σ ℓ, d × ((H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ⊕ hid ℓ)) → Prop}
    (hQ : ∀ ℓ j i c, p ⟨ℓ, j, .inl (i, .inl c)⟩ ↔ ∃ c', j = r ℓ c')
    (hK : ∀ ℓ j i c, ¬ p ⟨ℓ, j, .inl (i, .inr (.inl c))⟩)
    (hV : ∀ ℓ j i c, p ⟨ℓ, j, .inl (i, .inr (.inr c))⟩ ↔ ∃ c', j = r ℓ c')
    (hU : ∀ ℓ j i, ¬ p ⟨ℓ, j, .inr i⟩) :
    Nat.card {e // p e} = ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  rw [card_sigma_cnt]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [card_read_cnt (r ℓ) (hQ ℓ) (hK ℓ) (hV ℓ),
    card_none_cnt (p := fun e : d × hid ℓ => p ⟨ℓ, e.1, .inr e.2⟩) fun e => hU ℓ e.1 e.2, add_zero]

/-- The writes, when every block has the same number `n` of fixed entries. -/
private theorem card_writes_cnt {X : Fin L → Type*} [∀ ℓ, Finite (X ℓ)] {p : (Σ ℓ, X ℓ) → Prop}
    {n : ℕ} (h : ∀ ℓ, Nat.card {x // p ⟨ℓ, x⟩} = n) : Nat.card {e // p e} = L * n := by
  rw [card_sigma_cnt, Finset.sum_congr rfl fun ℓ _ => h ℓ]
  simp

/-! ### The number of fixed entries, attention blocks and gated blocks -/

/-- **Parts (i) and (ii), the count:** the entries fixed inside the layers are as many as the layer
symmetries, `2 d_h²` per head and `1` per gated hidden unit. -/
theorem card_insideGated (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideGated sees σ χ R e}
      = ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  apply card_four_cnt
  case hE => -- the embedding: nothing
    exact card_none_cnt (by simp [insideGated])
  case hR => -- the reads: the queries and the values of the heads, and the gated units
    refine card_readsGated_cnt R.rowHead R.rowValue ?_ ?_ ?_ ?_ ?_ <;> simp [insideGated]
  case hW => -- the writes: nothing
    exact card_none_cnt (by simp [insideGated])
  case hD => -- the readout: nothing
    exact card_none_cnt (by simp [insideGated])
  case h => ring

/-- **Part (iii), the count without skips and without normalization:**
`(L+1) d² + layer symmetries`. -/
theorem card_fixedSkiplessGated (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideGated sees σ χ R e ∨ basisSkiplessGated sees σ χ R e}
      = (L + 1) * Fintype.card d ^ 2
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  apply card_four_cnt
  case hE => -- the embedding: `d²`
    exact card_square_cnt R.rowE (by simp [insideGated, basisSkiplessGated])
  case hR => -- the reads: the queries and the values of the heads, and the gated units
    refine card_readsGated_cnt R.rowHead R.rowValue ?_ ?_ ?_ ?_ ?_ <;>
      simp [insideGated, basisSkiplessGated]
  case hW => -- the writes: `d²` per block
    exact card_writes_cnt fun ℓ => card_square_cnt (R.rowWrite ℓ)
      (by simp [insideGated, basisSkiplessGated])
  case hD => -- the readout: nothing
    exact card_none_cnt (by simp [insideGated, basisSkiplessGated])
  case h => ring

/-- **Part (iii), the count with identity skips and without normalization:**
`d² + layer symmetries`. -/
theorem card_fixedResidualGated (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideGated sees σ χ R e ∨ basisResidualGated sees σ χ R e}
      = Fintype.card d ^ 2
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  apply card_four_cnt
  case hE => -- the embedding: nothing
    exact card_none_cnt (by simp [insideGated, basisResidualGated])
  case hR => -- the reads: the queries and the values of the heads, and the gated units
    refine card_readsGated_cnt R.rowHead R.rowValue ?_ ?_ ?_ ?_ ?_ <;>
      simp [insideGated, basisResidualGated]
  case hW => -- the writes: nothing
    exact card_none_cnt (by simp [insideGated, basisResidualGated])
  case hD => -- the readout: `d²`
    exact (card_swap_cnt _).trans (card_square_cnt R.colD
      (by simp [insideGated, basisResidualGated]))
  case h => ring

/-- **Part (iii), the count without skips under pre-RMSNorm:**
`(L+1) d(d-1)/2 + layer symmetries`. -/
theorem card_fixedSkiplessGatedRMS [LinearOrder d] (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideGated sees σ χ R e ∨ basisSkiplessGatedRMS sees σ χ R e}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  apply card_four_cnt
  case hE => -- the embedding: `d (d - 1) / 2`
    exact card_strict_cnt R.rowE (by simp [insideGated, basisSkiplessGatedRMS])
  case hR => -- the reads: the queries and the values of the heads, and the gated units
    refine card_readsGated_cnt R.rowHead R.rowValue ?_ ?_ ?_ ?_ ?_ <;>
      simp [insideGated, basisSkiplessGatedRMS]
  case hW => -- the writes: `d (d - 1) / 2` per block
    exact card_writes_cnt fun ℓ => card_strict_cnt (R.rowWrite ℓ)
      (by simp [insideGated, basisSkiplessGatedRMS])
  case hD => -- the readout: nothing
    exact card_none_cnt (by simp [insideGated, basisSkiplessGatedRMS])
  case h => ring

/-- **Part (iii), the count with identity skips under pre-RMSNorm:**
`d(d-1)/2 + layer symmetries`. -/
theorem card_fixedResidualGatedRMS [LinearOrder d] (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideGated sees σ χ R e ∨ basisResidualGatedRMS sees σ χ R e}
      = Fintype.card d * (Fintype.card d - 1) / 2
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  apply card_four_cnt
  case hE => -- the embedding: nothing
    exact card_none_cnt (by simp [insideGated, basisResidualGatedRMS])
  case hR => -- the reads: the queries and the values of the heads, and the gated units
    refine card_readsGated_cnt R.rowHead R.rowValue ?_ ?_ ?_ ?_ ?_ <;>
      simp [insideGated, basisResidualGatedRMS]
  case hW => -- the writes: nothing
    exact card_none_cnt (by simp [insideGated, basisResidualGatedRMS])
  case hD => -- the readout: `d (d - 1) / 2`
    exact (card_swap_cnt _).trans (card_strict_cnt R.colD
      (by simp [insideGated, basisResidualGatedRMS]))
  case h => ring

/-! ### The number of fixed entries, attention blocks and MLP blocks -/

/-- **Parts (i) and (ii), the count:** the entries fixed inside the layers are as many as the layer
symmetries, `2 d_h²` per head. -/
theorem card_insideMlp (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideMlp sees σ χ R e}
      = ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  apply card_four_cnt
  case hE => -- the embedding: nothing
    exact card_none_cnt (by simp [insideMlp])
  case hR => -- the reads: the queries and the values of the heads
    refine card_readsMlp_cnt R.rowHead ?_ ?_ ?_ ?_ <;> simp [insideMlp]
  case hW => -- the writes: nothing
    exact card_none_cnt (by simp [insideMlp])
  case hD => -- the readout: nothing
    exact card_none_cnt (by simp [insideMlp])
  case h => ring

/-- **Part (iii), the count without skips and without normalization:**
`(L+1) d² + layer symmetries`. -/
theorem card_fixedSkiplessMlp (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideMlp sees σ χ R e ∨ basisSkiplessMlp sees σ χ R e}
      = (L + 1) * Fintype.card d ^ 2
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  apply card_four_cnt
  case hE => -- the embedding: `d²`
    exact card_square_cnt R.rowE (by simp [insideMlp, basisSkiplessMlp])
  case hR => -- the reads: the queries and the values of the heads
    refine card_readsMlp_cnt R.rowHead ?_ ?_ ?_ ?_ <;> simp [insideMlp, basisSkiplessMlp]
  case hW => -- the writes: `d²` per block
    exact card_writes_cnt fun ℓ => card_square_cnt (R.rowWrite ℓ)
      (by simp [insideMlp, basisSkiplessMlp])
  case hD => -- the readout: nothing
    exact card_none_cnt (by simp [insideMlp, basisSkiplessMlp])
  case h => ring

/-- **Part (iii), the count with identity skips and without normalization:**
`d² + layer symmetries`. -/
theorem card_fixedResidualMlp (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideMlp sees σ χ R e ∨ basisResidualMlp sees σ χ R e}
      = Fintype.card d ^ 2
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  apply card_four_cnt
  case hE => -- the embedding: nothing
    exact card_none_cnt (by simp [insideMlp, basisResidualMlp])
  case hR => -- the reads: the queries and the values of the heads
    refine card_readsMlp_cnt R.rowHead ?_ ?_ ?_ ?_ <;> simp [insideMlp, basisResidualMlp]
  case hW => -- the writes: nothing
    exact card_none_cnt (by simp [insideMlp, basisResidualMlp])
  case hD => -- the readout: `d²`
    exact (card_swap_cnt _).trans (card_square_cnt R.colD (by simp [insideMlp, basisResidualMlp]))
  case h => ring

/-- **Part (iii), the count without skips under pre-RMSNorm:**
`(L+1) d(d-1)/2 + layer symmetries`. -/
theorem card_fixedSkiplessMlpRMS [LinearOrder d] (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideMlp sees σ χ R e ∨ basisSkiplessMlpRMS sees σ χ R e}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  apply card_four_cnt
  case hE => -- the embedding: `d (d - 1) / 2`
    exact card_strict_cnt R.rowE (by simp [insideMlp, basisSkiplessMlpRMS])
  case hR => -- the reads: the queries and the values of the heads
    refine card_readsMlp_cnt R.rowHead ?_ ?_ ?_ ?_ <;> simp [insideMlp, basisSkiplessMlpRMS]
  case hW => -- the writes: `d (d - 1) / 2` per block
    exact card_writes_cnt fun ℓ => card_strict_cnt (R.rowWrite ℓ)
      (by simp [insideMlp, basisSkiplessMlpRMS])
  case hD => -- the readout: nothing
    exact card_none_cnt (by simp [insideMlp, basisSkiplessMlpRMS])
  case h => ring

/-- **Part (iii), the count with identity skips under pre-RMSNorm:**
`d(d-1)/2 + layer symmetries`. -/
theorem card_fixedResidualMlpRMS [LinearOrder d] (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideMlp sees σ χ R e ∨ basisResidualMlpRMS sees σ χ R e}
      = Fintype.card d * (Fintype.card d - 1) / 2
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  apply card_four_cnt
  case hE => -- the embedding: nothing
    exact card_none_cnt (by simp [insideMlp, basisResidualMlpRMS])
  case hR => -- the reads: the queries and the values of the heads
    refine card_readsMlp_cnt R.rowHead ?_ ?_ ?_ ?_ <;> simp [insideMlp, basisResidualMlpRMS]
  case hW => -- the writes: nothing
    exact card_none_cnt (by simp [insideMlp, basisResidualMlpRMS])
  case hD => -- the readout: `d (d - 1) / 2`
    exact (card_swap_cnt _).trans (card_strict_cnt R.colD
      (by simp [insideMlp, basisResidualMlpRMS]))
  case h => ring

end Skips
