import HyperLatent.Deployed.Named
import HyperLatent.Deployed.Upper
import HyperLatent.Reductions

/-!
# mHC as deployed: the exact reduction

Paper, Appendix E, "mHC", the last sentences. The reduction of the connections of mHC changes in two
places. With finitely many Sinkhorn steps only the last row of the logits can be made zero: every
row of `φ^res`, arranged as a matrix `X`, and `β^res` are replaced by the matrix with the entries
`X_rm - X_nm`. And in the last layer the mixing matrix acts on the output, so this layer is reduced
like an inner one. With gates at the end, their scale is absorbed as well.

* `fixedEntryD`, `ReducedGatesD`: the entries that the reduction fixes in a layer.
* `exists_reducedGatesD`: for all connection parameters there are reduced ones that differ from them
  by the named changes, and so with the same hidden states, all streams of the last one included.
* `card_fixedGatesD`: their number is the number of the redundant connection parameters.
* `ae_exists_reduced_mhc_steps`, `ae_exists_reduced_mhcEnd`: for almost all weights the named
  changes lead to weights with all these fixed entries, with those of the readout and with those
  inside the layers. The named changes preserve the function (`StepsNamed.mhcFamWith_eq`,
  `EndNamed.mhcEndFam_eq`).
* `card_reduced_mhc_steps`, `card_reduced_mhcEnd`: they fix as many entries as Theorem 14 subtracts.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

section Gates

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **The entries that the reduction fixes in the layer `ℓ`,** with their values: the scales are
`1`; in the first layer all blocks of `φ^pre` and `φ^post` but the first, `φ^res` and `β^res` are
`0`; and in the other layers the entries of `φ^res` and `β^res` for the last row of the logits are
`0`, and with the map `𝒮` also those for the last column. -/
def fixedEntryD (s : Option ℕ) (ℓ : Fin L) : GateEntry n d → Option ℝ
  | .inl (.inl e) => if (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0 then some 0 else none
  | .inl (.inr (.inl _)) => none
  | .inl (.inr (.inr _)) => some 1
  | .inr (.inl (.inl e)) => if (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0 then some 0 else none
  | .inr (.inl (.inr (.inl _))) => none
  | .inr (.inl (.inr (.inr _))) => some 1
  | .inr (.inr (.inl e)) => if (ℓ : ℕ) = 0 ∨ (e.2.1 : ℕ) + 1 = n
      ∨ (s.isNone ∧ (e.2.2 : ℕ) + 1 = n) then some 0 else none
  | .inr (.inr (.inr (.inl e))) => if (ℓ : ℕ) = 0 ∨ (e.1 : ℕ) + 1 = n
      ∨ (s.isNone ∧ (e.2 : ℕ) + 1 = n) then some 0 else none
  | .inr (.inr (.inr (.inr _))) => some 1

/-- The connection parameters `g` of the layer `ℓ` have the fixed entries of the reduction. -/
def ReducedGatesD (s : Option ℕ) (ℓ : Fin L) (g : GateIn n d) : Prop :=
  ∀ e c, fixedEntryD s ℓ e = some c → gateEntry g e = c

/-! ### The reduced connection parameters -/

/-- The reduced logits: with the map `𝒮` the matrix with the entries `X_rm - X_rn - X_nm + X_nn`,
and with finitely many steps the one with the entries `X_rm - X_nm`. The index `z` is the last one,
`n`. -/
private def redLogits_dr (s : Option ℕ) (z : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r m => if s.isNone then X r m - X r z - X z m + X z z else X r m - X z m

/-- The reduced parameters of a read or write gate: the scale is absorbed into `φ`, and in the first
layer the first block becomes the sum of the blocks and the others become zero. -/
private def reduceGate_dr (first : Prop) [Decidable first]
    (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ :=
  (Matrix.of fun p e => if first then (if (p.1 : ℕ) = 0 then γ.2.2 * ∑ i, γ.1 (i, p.2) e else 0)
    else γ.2.2 * γ.1 p e, γ.2.1, 1)

/-- The reduced parameters of the mixing matrix: zero in the first layer, and otherwise every row of
`α φ^res`, as a matrix, and `β^res` with the reduced logits. -/
private def reduceRes_dr (s : Option ℕ) (first : Prop) [Decidable first] (z : Fin n)
    (γ : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ) :
    Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ :=
  (Matrix.of fun p e => if first then 0
      else γ.2.2 * redLogits_dr s z (Matrix.of fun r m => γ.1 p (r, m)) e.1 e.2,
    if first then 0 else redLogits_dr s z γ.2.1, 1)

/-- The reduced connection parameters of the layer `ℓ`. -/
private def reduceLayer_dr (s : Option ℕ) (z : Fin n) (ℓ : Fin L) (g : GateIn n d) : GateIn n d :=
  (reduceGate_dr ((ℓ : ℕ) = 0) g.1, reduceGate_dr ((ℓ : ℕ) = 0) g.2.1,
    reduceRes_dr s ((ℓ : ℕ) = 0) z g.2.2)

omit [Fintype d] in
/-- The last row of the reduced logits is zero, and with the map `𝒮` also the last column. -/
private theorem redLogits_eq_zero_dr {s : Option ℕ} {z r m : Fin n} (hz : (z : ℕ) + 1 = n)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (h : (r : ℕ) + 1 = n ∨ (s.isNone ∧ (m : ℕ) + 1 = n)) : redLogits_dr s z X r m = 0 := by
  rcases h with h | ⟨hs, h⟩
  · obtain rfl : r = z := Fin.ext (by omega)
    simp only [redLogits_dr, Matrix.of_apply]
    split_ifs <;> ring
  · obtain rfl : m = z := Fin.ext (by omega)
    simp only [redLogits_dr, Matrix.of_apply, hs, ite_true]
    ring

omit [Fintype d] in
/-- The reduced parameters have the fixed entries of the reduction. -/
private theorem reducedGatesD_reduceLayer_dr (s : Option ℕ) {z : Fin n} (hz : (z : ℕ) + 1 = n)
    (ℓ : Fin L) (g : GateIn n d) : ReducedGatesD s ℓ (reduceLayer_dr s z ℓ g) := by
  -- the matrices of the read and of the write gate
  have hgate : ∀ (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) (e : (Fin n × d) × Fin n)
      (c : ℝ), (if (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0 then some (0 : ℝ) else none) = some c →
      (reduceGate_dr ((ℓ : ℕ) = 0) γ).1 e.1 e.2 = c := by
    intro γ e c h
    by_cases hc : (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0
    · rw [ite_eq_left hc] at h
      simp only [reduceGate_dr, Matrix.of_apply, hc.1, hc.2, ite_true, ite_false]
      exact Option.some.inj h
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)
  rintro ((e | i | u) | (e | i | u) | (e | e | u)) c h
  · exact hgate g.1 e c h
  · exact absurd h (by simp [fixedEntryD])
  · exact Option.some.inj h
  · exact hgate g.2.1 e c h
  · exact absurd h (by simp [fixedEntryD])
  · exact Option.some.inj h
  · -- the matrix `φ^res`
    simp only [fixedEntryD] at h
    split_ifs at h with hc
    rw [← Option.some.inj h]
    simp only [gateEntry, reduceLayer_dr, reduceRes_dr, Matrix.of_apply]
    split_ifs with he
    · rfl
    · rw [redLogits_eq_zero_dr hz _ (hc.resolve_left he), mul_zero]
  · -- the bias `β^res`
    simp only [fixedEntryD] at h
    split_ifs at h with hc
    rw [← Option.some.inj h]
    simp only [gateEntry, reduceLayer_dr, reduceRes_dr]
    split_ifs with he
    · rfl
    · exact redLogits_eq_zero_dr hz _ (hc.resolve_left he)
  · exact Option.some.inj h

/-! ### The reduction is one of the named changes -/

omit [Fintype d] in
/-- The reduced read and write gates are the old ones: in the first layer the sums of the blocks of
`α φ` agree, and in the others `α φ`. -/
private theorem sameGate_reduceGate_dr (hn : 1 ≤ n) (first : Prop) [Decidable first]
    (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    SameGate first γ (reduceGate_dr first γ) := by
  refine ⟨rfl, fun h a i => ?_, fun h => ?_⟩
  · -- only the first block is not zero, and it is the sum of the blocks
    simp only [reduceGate_dr, Matrix.of_apply, h, ite_true, one_mul]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)
      (fun s _ hs => ite_eq_right fun h' => hs (Fin.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), ite_eq_left rfl, Finset.mul_sum]
  · ext p e
    simp only [reduceGate_dr, Matrix.smul_apply, Matrix.of_apply, h, ite_false, smul_eq_mul,
      one_mul]

/-- The logits `X` and the reduced ones differ by redundant logits. -/
private theorem redLogits_sub_mem_dr (s : Option ℕ) (z : Fin n) (α : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun r m => α * redLogits_dr s z X r m - α * X r m : Matrix (Fin n) (Fin n) ℝ)
      ∈ unseenLogits n s := by
  cases s with
  | none =>
    refine ⟨fun r => α * (X z z - X r z), fun m => -(α * X z m), fun r m => ?_⟩
    simp only [redLogits_dr, Matrix.of_apply, Option.isNone_none, ite_true]
    ring
  | some K =>
    refine ⟨fun m => -(α * X z m), fun r m => ?_⟩
    simp only [redLogits_dr, Matrix.of_apply, Option.isNone_some, Bool.false_eq_true, ite_false]
    ring

omit [Fintype d] in
/-- **The reduced connection parameters give the same connections.** -/
private theorem sameGatesD_reduceLayer_dr (s : Option ℕ) (hn : 1 ≤ n) (z : Fin n) (ℓ : Fin L)
    (g : GateIn n d) : SameGatesD s ℓ g (reduceLayer_dr s z ℓ g) := by
  refine ⟨sameGate_reduceGate_dr hn _ g.1, sameGate_reduceGate_dr hn _ g.2.1, ?_⟩
  by_cases h : (ℓ : ℕ) = 0
  · exact Or.inl h
  refine Or.inr ⟨?_, fun x => ?_⟩
  · -- the bias
    have h1 := redLogits_sub_mem_dr s z 1 g.2.2.2.1
    simp only [one_mul] at h1
    simp only [reduceLayer_dr, reduceRes_dr, h, ite_false]
    exact h1
  · -- the rows of `α φ^res`
    simp only [reduceLayer_dr, reduceRes_dr, h, ite_false, one_mul, Matrix.of_apply]
    exact redLogits_sub_mem_dr s z g.2.2.2.2 (Matrix.of fun r m => g.2.2.1 x (r, m))

omit [Fintype T] in
/-- **The exact reduction of the connections of mHC as deployed:** for all weights there are
connection parameters with the fixed entries of the reduction that differ from the given ones by the
named changes. So the hidden states are the same, for all inputs and all streams. The weights of the
layers stay. -/
theorem exists_reducedGatesD (s : Option ℕ) (hn : 1 ≤ n) (g : Fin L → GateIn n d) :
    ∃ g' : Fin L → GateIn n d, (∀ ℓ, SameGatesD s ℓ (g ℓ) (g' ℓ)) ∧ (∀ ℓ, ReducedGatesD s ℓ (g' ℓ))
      ∧ ∀ (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (w : LayerWts κ)
          (u : Matrix T d ℝ),
        mhcHidden (mixingMap s) κ χ εg (w, g') u = mhcHidden (mixingMap s) κ χ εg (w, g) u := by
  -- `z` is the last index
  let z : Fin n := ⟨n - 1, by omega⟩
  have h : ∀ ℓ, SameGatesD s ℓ (g ℓ) (reduceLayer_dr s z ℓ (g ℓ)) := fun ℓ =>
    sameGatesD_reduceLayer_dr s hn z ℓ (g ℓ)
  exact ⟨fun ℓ => reduceLayer_dr s z ℓ (g ℓ), h, fun ℓ => reducedGatesD_reduceLayer_dr s
    (show n - 1 + 1 = n by omega) ℓ _, fun κ χ εg w u => mhcHidden_sameGatesD χ εg w h u⟩

/-! ### The number of the fixed entries -/

/-- The number that an entry adds to the count of the fixed entries: `1` if it is fixed. -/
private def countEntry_dr (o : Option ℝ) : ℕ := if o.isSome then 1 else 0

/-- An entry that is fixed exactly under the condition `c` counts `1` under `c`. -/
private theorem countEntry_ite_dr (c : Prop) [Decidable c] (x : ℝ) :
    countEntry_dr (if c then some x else none) = if c then 1 else 0 := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- In the first layer `(n - 1) d n` entries of `φ^pre` lie in a block after the first one, and no
entry is fixed in the other layers. The same holds for `φ^post`. -/
private theorem count_blocks_dr (hn : 1 ≤ n) (first : Prop) [Decidable first] :
    ∑ e : (Fin n × d) × Fin n, (if first ∧ (e.1.1 : ℕ) ≠ 0 then 1 else 0 : ℕ)
      = if first then n * (n - 1) * Fintype.card d else 0 := by
  by_cases h : first
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    -- the first block counts `0`, each of the `n - 1` others `d n`
    simp only [h, true_and, ite_true, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, ne_eq,
      not_true_eq_false, ite_false, Nat.succ_ne_zero, not_false_eq_true, Nat.add_sub_cancel]
    ring
  · simp only [h, false_and, ite_false, Finset.sum_const_zero]

/-- The last row of an `n × n` matrix has `n` places, and `2n - 1` places lie in the last row or in
the last column. -/
private theorem count_logits_dr (s : Option ℕ) (hn : 1 ≤ n) (first : Prop) [Decidable first] :
    ∑ e : Fin n × Fin n, (if first ∨ (e.1 : ℕ) + 1 = n ∨ (s.isNone ∧ (e.2 : ℕ) + 1 = n)
        then 1 else 0 : ℕ) = if first then n ^ 2 else redundantLogits n s := by
  by_cases h : first
  · simp only [h, true_or, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul, mul_one, pow_two]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : ∀ i : Fin k, ¬ (i : ℕ) = k := fun i => i.isLt.ne
    -- each of the first `n - 1` rows has one such place or none, the last row has `n`
    cases s <;>
    · simp only [h, false_or, ite_false, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last, Nat.add_right_cancel_iff, hk, or_true, or_false,
        ite_true, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, true_and, false_and,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, redundantLogits]
      omega

/-- **The number of the entries that the reduction fixes** in the layer `ℓ` is the number of its
redundant connection parameters. -/
theorem card_fixedGatesD [DecidableEq d] (s : Option ℕ) (hn : 1 ≤ n) (ℓ : Fin L) :
    (Finset.univ.filter fun e : GateEntry n d => (fixedEntryD s ℓ e).isSome).card
      = leftRedundant (redundantLogits n s) n (Fintype.card d) ℓ := by
  rw [Finset.card_filter]
  change ∑ e : GateEntry n d, countEntry_dr (fixedEntryD s ℓ e) = _
  have hsome : countEntry_dr (some 1) = 1 := rfl
  have hnone : countEntry_dr none = 0 := rfl
  -- the entries of `φ^res`: for each of the `n d` rows the places of the redundant logits
  have hres : ∑ e : (Fin n × d) × (Fin n × Fin n), (if (ℓ : ℕ) = 0 ∨ (e.2.1 : ℕ) + 1 = n
      ∨ (s.isNone ∧ (e.2.2 : ℕ) + 1 = n) then 1 else 0 : ℕ) = n * Fintype.card d
        * (if (ℓ : ℕ) = 0 then n ^ 2 else redundantLogits n s) := by
    rw [Fintype.sum_prod_type]
    simp only [count_logits_dr s hn, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
  -- the sum over the three gates, with one scale each
  simp only [Fintype.sum_sum_type, fixedEntryD, countEntry_ite_dr, count_blocks_dr hn, hres,
    count_logits_dr s hn, hsome, hnone, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_unit, smul_eq_mul, mul_one, leftRedundant]
  split_ifs <;> ring

end Gates

variable {T d dIn dOut n L : ℕ} {sees : Fin T → Fin T → Prop} [DecidableRel sees]
  {κ : Fin L → PaperLayer} {t : Fin T}

/-! ### The change of basis and the symmetries inside the layers -/

section Basis

open scoped Kronecker

variable {T d : Type} [Fintype T] [Fintype d] [DecidableEq d] {n L : ℕ}

omit [DecidableEq d] in
/-- The matrix `(I_n ⊗ G^⊤) φ` is zero at a block and a column at which `φ` is. -/
private theorem kronecker_mul_eq_zero_dr {m : Type} (G : Matrix d d ℝ)
    (φ : Matrix (Fin n × d) m ℝ) (r : Fin n) (i : m) (h : ∀ b, φ (r, b) i = 0) (a : d) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * φ) (r, a) i = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.kroneckerMap_apply]
  by_cases hp : r = p.1
  · rw [show p = (r, p.2) from Prod.ext hp.symm rfl, h, mul_zero]
  · rw [Matrix.one_apply_ne hp, zero_mul, zero_mul]

omit [DecidableEq d] in
/-- **The change of basis keeps the fixed entries of the connection parameters:** it mixes only the
entries of a block in the same column, and there all or none are fixed, at the value `0`. -/
private theorem reducedGatesD_changeBasis_dr {s : Option ℕ} {ℓ : Fin L} {g : GateIn n d}
    (hg : ReducedGatesD s ℓ g) (G : Matrix d d ℝ) : ReducedGatesD s ℓ (g.changeBasis G) := by
  rintro ((⟨⟨r, a⟩, i⟩ | i | u) | (⟨⟨r, a⟩, i⟩ | i | u) | (⟨⟨r, a⟩, i⟩ | e | u)) c h
  · obtain rfl : (0 : ℝ) = c := by
      simp only [fixedEntryD] at h
      split_ifs at h
      exact Option.some.inj h
    exact kronecker_mul_eq_zero_dr G g.1.1 r i (fun b => hg (.inl (.inl ((r, b), i))) 0 h) a
  · exact hg _ c h
  · exact hg _ c h
  · obtain rfl : (0 : ℝ) = c := by
      simp only [fixedEntryD] at h
      split_ifs at h
      exact Option.some.inj h
    exact kronecker_mul_eq_zero_dr G g.2.1.1 r i
      (fun b => hg (.inr (.inl (.inl ((r, b), i)))) 0 h) a
  · exact hg _ c h
  · exact hg _ c h
  · obtain rfl : (0 : ℝ) = c := by
      simp only [fixedEntryD] at h
      split_ifs at h
      exact Option.some.inj h
    exact kronecker_mul_eq_zero_dr G g.2.2.1 r i
      (fun b => hg (.inr (.inr (.inl ((r, b), i)))) 0 h) a
  · exact hg _ c h
  · exact hg _ c h

end Basis

/-! ### Almost all weights -/

/-- Almost everywhere in a coordinate of the parameters is almost everywhere in the parameters. -/
private theorem ae_comp_dr {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (l : P →ₗ[ℝ] V) (hl : Function.Surjective l)
    {Q : V → Prop} (hQ : ∀ ν : Measure V, ν.IsAddHaarMeasure → ∀ᵐ v ∂ν, Q v) :
    ∀ᵐ p ∂μ, Q (l p) := by
  -- a measurable null set that contains the exceptions
  obtain ⟨N, hN, hNm, hN0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (hQ Measure.addHaar inferInstance))
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have h1 : ∀ᵐ v ∂(Measure.addHaar : Measure V), v ∈ Nᶜ := compl_mem_ae_iff.2 hN0
  refine ((ae_comp_linearMap_mem_iff l μ Measure.addHaar hl hNm.compl).2 h1).mono fun p hp => ?_
  by_contra h
  exact hp (hN h)

/-- **The reductions of all weights but those of the gates at the end, for almost all weights:**
there are an orthogonal `G`, symmetries inside the layers and changes of the connection parameters
that reduce the readout, the layers and the connection parameters. Here `l` takes the weights of the
residual network and `lg` the connection parameters from the parameters. -/
private theorem ae_exists_reduced_dr (s : Option ℕ) (ε : Fin (L + 1) → ℝ) (hd : 2 ≤ d)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
    [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (l : P →ₗ[ℝ] NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d)))
    (hl : Function.Surjective l) (lg : P → Fin L → GateIn n (Fin d)) :
    ∀ᵐ p ∂μ, ∃ (G : Matrix (Fin d) (Fin d) ℝ) (w : LayerWts (paperSpec sees κ d))
        (g : Fin L → GateIn n (Fin d)), G ∈ Matrix.orthogonalGroup (Fin d) ℝ
      ∧ (∀ ℓ, ((κ ℓ).kind sees).Inside ((l p).2.1 ℓ) (w ℓ)) ∧ (∀ ℓ, SameGatesD s ℓ (lg p ℓ) (g ℓ))
      ∧ (∀ ℓ, ReducedGatesD s ℓ ((g ℓ).changeBasis G)) ∧ ReducedReadout (.rms ε) (G⁻¹ * (l p).2.2)
      ∧ ∀ ℓ, (κ ℓ).Reduced d sees (((κ ℓ).kind sees).changeBasis G (w ℓ)) := by
  -- almost all weights of the residual network can be reduced
  have h1 := ae_comp_dr μ l hl fun ν hν =>
    @ae_exists_reduced_residual _ _ _ _ _ _ _ _ _ (.rms ε) hd hOut hκ ν hν
  filter_upwards [h1] with p ⟨_, ⟨G, w, hG, hw, h2⟩, hD, hred⟩
  subst h2
  -- the reduced connection parameters
  obtain ⟨g, hg, hgr, -⟩ := exists_reducedGatesD (T := Fin T) s hn (lg p)
  exact ⟨G, w, g, hG, hw, hg, fun ℓ => reducedGatesD_changeBasis_dr (hgr ℓ) G, hD, hred⟩

/-- The parameters of a network without its connections, for the sum of the streams at the end. -/
private def netSum_dr (κ : Fin L → LayerSpec (Fin T) (Fin d)) (n dIn dOut : ℕ) :
    NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ × (Fin L → GateIn n (Fin d)))
      →ₗ[ℝ] NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) where
  toFun θ := (θ.1, θ.2.1.1, θ.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The parameters of a network without its connections, for the gates at the end. -/
private def netEnd_dr (κ : Fin L → LayerSpec (Fin T) (Fin d)) (n dIn dOut : ℕ) :
    NetParams (Fin d) (Fin dIn) (Fin dOut)
        ((LayerWts κ × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d))
      →ₗ[ℝ] NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts κ) where
  toFun θ := (θ.1, θ.2.1.1.1, θ.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The middle part of the parameters with gates at the end has finite dimension. -/
private theorem finiteDimensional_mid_dr (κ : Fin L → LayerSpec (Fin T) (Fin d)) (n : ℕ) :
    FiniteDimensional ℝ ((LayerWts κ × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d)) := by
  have h1 : FiniteDimensional ℝ (LayerWts κ × (Fin L → GateIn n (Fin d))) := inferInstance
  have h2 : FiniteDimensional ℝ (EndIn n (Fin d)) := inferInstance
  exact Module.Finite.prod

/-- **The reduction of mHC with `K + 1` Sinkhorn steps and the sum of the streams at the end:** for
almost all weights the named changes lead to weights with the fixed entries of the connection
parameters, of the readout and of every layer. -/
theorem ae_exists_reduced_mhc_steps (K : ℕ) (ε : Fin (L + 1) → ℝ) (hd : 2 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))),
      StepsNamed K (paperKind sees κ) θ θ' ∧ (∀ ℓ, ReducedGatesD (some K) ℓ (θ'.2.1.2 ℓ))
        ∧ ReducedReadout (.rms ε) θ'.2.2 ∧ ∀ ℓ, (κ ℓ).Reduced d sees (θ'.2.1.1 ℓ) := by
  filter_upwards [ae_exists_reduced_dr (some K) ε hd hOut hκ hn μ
    (netSum_dr (paperSpec sees κ d) n dIn dOut) (fun v => ⟨(v.1, (v.2.1, 0), v.2.2), rfl⟩)
    (fun θ => θ.2.1.2)] with θ ⟨G, w, g, hG, hw, hg, hgr, hD, hred⟩
  exact ⟨(θ.1 * G, (fun ℓ => ((κ ℓ).kind sees).changeBasis G (w ℓ), fun ℓ => (g ℓ).changeBasis G),
    G⁻¹ * θ.2.2), ⟨G, w, g, hG, hw, hg, rfl⟩, hgr, hD, hred⟩

/-- **The reduction of mHC with gates at the end,** with the doubly stochastic matrix or finitely
many Sinkhorn steps: the scale of the gates at the end becomes `1` as well. -/
theorem ae_exists_reduced_mhcEnd (s : Option ℕ) (ε : Fin (L + 1) → ℝ) (hd : 2 ≤ d)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      ((LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut)
        ((LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))) × EndIn n (Fin d)),
      EndNamed s (paperKind sees κ) θ θ' ∧ (∀ ℓ, ReducedGatesD s ℓ (θ'.2.1.1.2 ℓ))
        ∧ θ'.2.1.2.2.2 = 1 ∧ ReducedReadout (.rms ε) θ'.2.2
        ∧ ∀ ℓ, (κ ℓ).Reduced d sees (θ'.2.1.1.1 ℓ) := by
  have := finiteDimensional_mid_dr (paperSpec sees κ d) n
  filter_upwards [ae_exists_reduced_dr s ε hd hOut hκ hn μ
    (netEnd_dr (paperSpec sees κ d) n dIn dOut) (fun v => ⟨(v.1, ((v.2.1, 0), 0), v.2.2), rfl⟩)
    (fun θ => θ.2.1.1.2)] with θ ⟨G, w, g, hG, hw, hg, hgr, hD, hred⟩
  -- the scale of the gates at the end is absorbed into their matrix
  let e : EndIn n (Fin d) := (θ.2.1.2.2.2 • θ.2.1.2.1, θ.2.1.2.2.1, 1)
  have he : SameGate False θ.2.1.2 e := ⟨rfl, fun h => h.elim, fun _ => one_smul ℝ _⟩
  exact ⟨(θ.1 * G, ((fun ℓ => ((κ ℓ).kind sees).changeBasis G (w ℓ),
      fun ℓ => (g ℓ).changeBasis G), e.changeBasis G), G⁻¹ * θ.2.2),
    ⟨G, w, g, e, hG, hw, hg, he, rfl⟩, hgr, rfl, hD, hred⟩

omit [DecidableRel sees] in
/-- The number of the fixed entries in all layers and of those of the readout. -/
private theorem card_fixed_dr (s : Option ℕ) (ε : Fin (L + 1) → ℝ) (hd : 1 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∑ ℓ : Fin L,
        (Finset.univ.filter fun e : GateEntry n (Fin d) => (fixedEntryD s ℓ e).isSome).card
        + fixedOutside d dOut (.rms ε) κ
      = connRedundant (redundantLogits n s) n d L + (d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym) := by
  rw [show fixedOutside d dOut (.rms ε) κ = d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym from
      card_reduced_residual (.rms ε) hd hOut hκ, ← sum_leftRedundant _ n d hL,
    Finset.sum_congr rfl fun ℓ _ => card_fixedGatesD s hn ℓ, Fintype.card_fin]

omit [DecidableRel sees] in
/-- **The number of the fixed entries** with finitely many Sinkhorn steps and the sum of the streams
at the end is what Theorem 14 subtracts: the redundant connection parameters, `d (d - 1)/2` and the
layer symmetries. -/
theorem card_reduced_mhc_steps (K : ℕ) (ε : Fin (L + 1) → ℝ) (hd : 1 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∑ ℓ : Fin L,
        (Finset.univ.filter fun e : GateEntry n (Fin d) => (fixedEntryD (some K) ℓ e).isSome).card
        + fixedOutside d dOut (.rms ε) κ
      = connRedundant n n d L + (d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym) :=
  card_fixed_dr (some K) ε hd hOut hκ hn hL

omit [DecidableRel sees] in
/-- **The number of the fixed entries** with gates at the end: one more, their scale. -/
theorem card_reduced_mhcEnd (s : Option ℕ) (ε : Fin (L + 1) → ℝ) (hd : 1 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    (∑ ℓ : Fin L,
        (Finset.univ.filter fun e : GateEntry n (Fin d) => (fixedEntryD s ℓ e).isSome).card + 1)
        + fixedOutside d dOut (.rms ε) κ
      = connRedundant (redundantLogits n s) n d L + 1
        + (d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym) := by
  rw [Nat.add_right_comm, card_fixed_dr s ε hd hOut hκ hn hL, Nat.add_right_comm]

end HyperLatent
