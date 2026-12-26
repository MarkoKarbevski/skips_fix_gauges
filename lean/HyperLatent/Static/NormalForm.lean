import HyperLatent.Networks.Families
import HyperLatent.Static.NormalFormAux

/-!
# The reduction of static hyper-connections that reaches the bound

Paper, Appendix E ("Static hyper-connections"): "Before the steps above, apply Theorem 3, which
fixes `A_ℓ = I`. Let first `2n ≤ L + 2`, and let `ι_j ∈ ℝ^{n × 1}` be the unit vectors." The four
steps then give

* `b_j = ι_j` for `1 ≤ j < n` (step 1);
* for `k < n`, "all entries [of `a_k`] after the first `k` can be made zero" (step 2);
* for `j > L + 1 - n`, "all entries of `b_j` after the first `L + 1 - j` can be made zero" (step 3);
* "the first entry of `b_j` is `1` for `n ≤ j ≤ L` and, without normalization, […] the first entry
  of `a_k` is `1` for `1 ≤ k ≤ L`" (step 4).

"If `2n > L + 2`, let `n' = ⌊(L + 2)/2⌋`", take these entries for `n'` streams, and fill up the rows
`a_k` and the columns `b_j` with zeros.

Here the layers are numbered from `0`, so the layer `ℓ : Fin L` has the row `a_{ℓ+1}` and the column
`b_{ℓ+1}` of the paper, and the streams are numbered from `0`, so `ι_j` is the unit vector at
`j - 1`.

* `activeStreams n L`: `n`, or `n'` if `2n > L + 2`.
* `fixedRead`, `fixedWrite`: the fixed entries of the read and write weights, with their values.
* `ae_exists_static_normalForm`: for almost all connections there are connections with these entries
  and `A_ℓ = I` that compute the same function, with `E` and the writes multiplied by numbers;
  `ae_exists_static_normalForm_scaled`: without normalization, with the reads multiplied by numbers
  too.
* `card_fixed_static`: with the `n² L` entries of the `A_ℓ`, the number of the fixed entries is
  `(n² + 2n) L - e(n, L) - L` under pre-RMSNorm and `(n² + 2n) L - e(n, L)` without normalization:
  "as many entries as the theorems call redundant".
-/

namespace HyperLatent

open Matrix MeasureTheory

variable {n L : ℕ}

/-- The number of streams that the normal form uses: `n`, or `⌊(L + 2)/2⌋` if `2n > L + 2`. -/
def activeStreams (n L : ℕ) : ℕ := min n ((L + 2) / 2)

/-- **The fixed entries of the read weights** of the layer `ℓ`, with their values: `0` after the
first `ℓ + 1` entries and outside the active streams; without normalization (`scaled`) the first
entry is `1`. -/
def fixedRead (scaled : Bool) (ℓ : Fin L) (i : Fin n) : Option ℝ :=
  if (ℓ : ℕ) < i ∨ activeStreams n L ≤ i then some 0
  else if scaled = true ∧ (i : ℕ) = 0 then some 1 else none

/-- **The fixed entries of the write weights** of the layer `ℓ`, with their values: the unit vector
at `ℓ` in the first layers; in the others `0` after the first `L - ℓ` entries and outside the active
streams, and the first entry is `1`. -/
def fixedWrite (ℓ : Fin L) (i : Fin n) : Option ℝ :=
  if (ℓ : ℕ) + 1 < activeStreams n L then some (if (i : ℕ) = ℓ then 1 else 0)
  else if L ≤ (ℓ : ℕ) + i ∨ activeStreams n L ≤ i then some 0
  else if (i : ℕ) = 0 then some 1 else none

/-- The read weights `a` and the write weights `b` have the fixed entries of the normal form. -/
def StaticNormalForm (scaled : Bool) (a b : Fin L → Fin n → ℝ) : Prop :=
  (∀ ℓ i c, fixedRead scaled ℓ i = some c → a ℓ i = c)
    ∧ ∀ ℓ i c, fixedWrite ℓ i = some c → b ℓ i = c

/-- The fixed entries of the read weights: the zeros, and with `scaled` the first entries `1`. -/
private theorem eq_of_fixedRead_nfm (hn : 0 < n) {scaled : Bool} {a : ℕ → ℕ → ℝ}
    (ha : ∀ k i, k < i ∨ activeStreams n L ≤ i → a k i = 0)
    (h0 : scaled = true → ∀ k < L, a k 0 = 1) (ℓ : Fin L) (i : Fin n) (c : ℝ)
    (h : fixedRead scaled ℓ i = some c) : a ℓ i = c := by
  have hm : 0 < activeStreams n L := by unfold activeStreams; omega
  unfold fixedRead at h
  split_ifs at h with h1 h2
  · rw [ha ℓ i h1]
    exact Option.some.inj h
  · rw [h2.2, h0 h2.1 ℓ ℓ.isLt]
    exact Option.some.inj h

/-- **The normal form for one family of connections** that satisfies the conditions `GoodNf`. It
also says that the first entries of the read weights do not vanish. -/
private theorem exists_normalForm_nfm (hn : 0 < n) (c : StaticConn n L)
    (hc : GoodNf n (activeStreams n L) L (connNat (staticConnFamily c))) :
    ∃ (a : ℕ → ℕ → ℝ) (b' : Fin L → Fin n → ℝ) (κ : ℝ) (ω : Fin L → ℝ),
      (∀ k i, k < i ∨ activeStreams n L ≤ i → a k i = 0) ∧ (∀ k < L, a k 0 ≠ 0) ∧
      (∀ ℓ i x, fixedWrite ℓ i = some x → b' ℓ i = x) ∧ κ ≠ 0 ∧ (∀ ℓ, ω ℓ ≠ 0) ∧
      ∀ (T d dIn dOut : Type) [Fintype d] [Fintype dIn]
        (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
        (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ),
        staticEval Lyr χ c.1 c.2.1 c.2.2 E D x
          = staticEval (fun ℓ v => ω ℓ • Lyr ℓ v) χ (fun ℓ i => a ℓ i) (fun _ => 1) b' (κ • E) D
              x := by
  have hm : 0 < activeStreams n L ∧ activeStreams n L ≤ n
      ∧ (activeStreams n L < n → L + 1 ≤ 2 * activeStreams n L) := by
    unfold activeStreams; omega
  obtain ⟨a, b, lam, hlam, ha, ha0, hb1, hb2, hb3, hC⟩ :=
    exists_normalForm_of_good hm.1 hm.2.1 hm.2.2 hc
  refine ⟨a, fun ℓ i => b (ℓ + 1) i, lam 0, fun ℓ => lam (ℓ + 1), ha, ha0, ?_,
    hlam 0 (Nat.zero_le _), fun ℓ => hlam _ ℓ.isLt, ?_⟩
  · -- the fixed entries of the write weights
    intro ℓ i x h
    unfold fixedWrite at h
    show b (ℓ + 1) i = x
    split_ifs at h with h1 h2 h3 h4
    · rw [hb1 _ _ (Nat.succ_pos _) h1, ite_eq_left (by omega)]
      exact Option.some.inj h
    · rw [hb1 _ _ (Nat.succ_pos _) h1, ite_eq_right (by omega)]
      exact Option.some.inj h
    · rw [hb2 _ _ (not_lt.1 h1) (by omega)]
      exact Option.some.inj h
    · rw [h4, hb3 _ ℓ.isLt (not_lt.1 h1)]
      exact Option.some.inj h
  · -- the families `C` agree up to the factors of the columns, which the rescaling removes
    intro T d dIn dOut _ _ Lyr χ E D x
    set a' : Fin L → Fin n → ℝ := fun ℓ i => a ℓ i with ha'
    set b' : Fin L → Fin n → ℝ := fun ℓ i => b (ℓ + 1) i with hb'
    have hfam : ∀ k j : Fin (L + 1), j ≤ k → connMatrix c.1 c.2.1 c.2.2 k j
        = (Matrix.of fun k j : Fin (L + 1) => lam j * connMatrix a' (fun _ => 1) b' k j) k j := by
      intro k j hjk
      have h1 := hC k j hjk (Nat.lt_succ_iff.1 k.isLt)
      have h2 := connNat_one a' b' hjk
      rw [connNat_apply _ hjk] at h1 h2
      refine h1.trans ?_
      rw [Matrix.of_apply]
      refine congrArg _ (Eq.trans ?_ h2.symm)
      rw [← Fin.sum_univ_eq_sum_range (fun i => (if (k : ℕ) = L then 1 else a k i)
        * (if (j : ℕ) = 0 then 1 else b j i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      · refine Fin.lastCases ?_ (fun ℓ => ?_) k
        · rw [readRows, Fin.snoc_last, Fin.val_last, ite_eq_left rfl, Pi.one_apply]
        · rw [readRows, Fin.snoc_castSucc, Fin.val_castSucc, ite_eq_right ℓ.isLt.ne]
      · refine Fin.cases ?_ (fun ℓ => ?_) j
        · rw [writeCols, Fin.cons_zero, Fin.val_zero, ite_eq_left rfl, Pi.one_apply]
        · rw [writeCols, Fin.cons_succ, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero _)]
    rw [staticEval_eq_denseEval, staticEval_eq_denseEval, denseEval_congr Lyr χ hfam]
    have h := denseEval_rescale_cols (fun ℓ v => lam (ℓ + 1) • Lyr ℓ v) χ
      (connMatrix a' (fun _ => 1) b') (fun j => lam j)
      (fun j => hlam j (Nat.lt_succ_iff.1 j.isLt)) (lam 0 • E) D x
    refine Eq.trans ?_ h
    have hL : (fun (ℓ : Fin L) (v : Matrix T d ℝ) =>
        (lam (ℓ.succ : Fin (L + 1)))⁻¹ • lam (ℓ + 1) • Lyr ℓ v) = Lyr := by
      funext ℓ v
      rw [Fin.val_succ, smul_smul, inv_mul_cancel₀ (hlam _ ℓ.isLt), one_smul]
    have hE : (lam ((0 : Fin (L + 1)) : ℕ))⁻¹ • lam 0 • E = E := by
      rw [Fin.val_zero, smul_smul, inv_mul_cancel₀ (hlam 0 (Nat.zero_le _)), one_smul]
    rw [hE, hL]

/-- The space of the connections carries the Borel σ-algebra: as a space of families of numbers, a
matrix space is `Fin n → Fin n → ℝ`. -/
private theorem borelSpace_conn_nfm (n L : ℕ) : BorelSpace (StaticConn n L) :=
  inferInstanceAs (BorelSpace
    ((Fin L → Fin n → ℝ) × (Fin L → Fin n → Fin n → ℝ) × (Fin L → Fin n → ℝ)))

/-- A generic property holds almost everywhere, with the instances of the space as explicit
arguments: the topology of a space of matrices comes by two paths, which agree only by unfolding. -/
private theorem ae_of_generically_nfm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] (hB : BorelSpace X) (μ : Measure X)
    (hμ : μ.IsAddHaarMeasure) {P : X → Prop} (h : Generically P) : ∀ᵐ x ∂μ, P x :=
  h.ae μ

open scoped Matrix.Norms.Elementwise in
/-- For almost all connections the family `C` satisfies the conditions for a normal form. -/
private theorem ae_goodNf_nfm (hn : 0 < n) (μ : Measure (StaticConn n L))
    [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ c ∂μ, GoodNf n (activeStreams n L) L (connNat (staticConnFamily c)) :=
  ae_of_generically_nfm (borelSpace_conn_nfm n L) μ hμ
    (generically_goodNf (by unfold activeStreams; omega) (by unfold activeStreams; omega)
      (by unfold activeStreams; omega))

/-- **Factors of the reads:** without normalization, a layer that reads `ρ_ℓ v` with the row `a_ℓ`
reads the same as the layer with the row `ρ_ℓ a_ℓ`. -/
private theorem staticEval_smul_read_nfm {T d dIn dOut : Type} [Fintype d] [Fintype dIn]
    (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (ρ : Fin L → ℝ) (a : Fin L → Fin n → ℝ)
    (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ) (E : Matrix dIn d ℝ)
    (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    staticEval (fun ℓ v => Lyr ℓ (ρ ℓ • v)) (fun _ v => v) a A b E D x
      = staticEval Lyr (fun _ v => v) (fun ℓ i => ρ ℓ * a ℓ i) A b E D x := by
  -- the hidden states agree, layer by layer
  have hh : ∀ ℓ, streamHidden (fun ℓ v => Lyr ℓ (ρ ℓ • v)) (fun _ v => v)
        (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ)) (x * E) ℓ
      = streamHidden Lyr (fun _ v => v)
          (fun ℓ _ => Connections.static (fun i => ρ ℓ * a ℓ i) (A ℓ) (b ℓ)) (x * E) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rfl
    | succ ℓ ih =>
      rw [streamHidden_succ, streamHidden_succ, ih]
      set h := streamHidden Lyr (fun _ v => v)
        (fun ℓ _ => Connections.static (fun i => ρ ℓ * a ℓ i) (A ℓ) (b ℓ)) (x * E) ℓ.castSucc
      have hread : ρ ℓ • (Connections.static (T := T) (a ℓ) (A ℓ) (b ℓ)).read h
          = (Connections.static (fun i => ρ ℓ * a ℓ i) (A ℓ) (b ℓ)).read h := by
        ext t k
        simp only [Connections.read, Connections.static, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
      simp only [hread]
      rfl
  unfold staticEval streamEval
  rw [hh]

/-- **The reduction of static hyper-connections,** with or without a normalization: for almost all
connections `(a, A, b)` there are read and write weights in the normal form with which, and with
`A_ℓ = I`, the network computes the same function, when the embedding is multiplied by a number `κ`
and the write of the layer `ℓ` by a number `ω ℓ`. -/
theorem ae_exists_static_normalForm (hn : 0 < n) (μ : Measure (StaticConn n L))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ c ∂μ, ∃ (a' b' : Fin L → Fin n → ℝ) (κ : ℝ) (ω : Fin L → ℝ),
      StaticNormalForm false a' b' ∧ κ ≠ 0 ∧ (∀ ℓ, ω ℓ ≠ 0) ∧
      ∀ (T d dIn dOut : Type) [Fintype d] [Fintype dIn]
        (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
        (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ),
        staticEval Lyr χ c.1 c.2.1 c.2.2 E D x
          = staticEval (fun ℓ v => ω ℓ • Lyr ℓ v) χ a' (fun _ => 1) b' (κ • E) D x := by
  filter_upwards [ae_goodNf_nfm hn μ] with c hc
  obtain ⟨a, b', κ, ω, ha, _, hb, hκ, hω, h⟩ := exists_normalForm_nfm hn c hc
  exact ⟨fun ℓ i => a ℓ i, b', κ, ω,
    ⟨eq_of_fixedRead_nfm hn ha fun h => absurd h Bool.false_ne_true, hb⟩, hκ, hω, h⟩

/-- **The reduction without normalization:** the reads of the layers can be multiplied by numbers
`ρ ℓ` as well, and then the first entry of every `a_ℓ` is `1`. -/
theorem ae_exists_static_normalForm_scaled (hn : 0 < n) (μ : Measure (StaticConn n L))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ c ∂μ, ∃ (a' b' : Fin L → Fin n → ℝ) (κ : ℝ) (ω ρ : Fin L → ℝ),
      StaticNormalForm true a' b' ∧ κ ≠ 0 ∧ (∀ ℓ, ω ℓ ≠ 0) ∧ (∀ ℓ, ρ ℓ ≠ 0) ∧
      ∀ (T d dIn dOut : Type) [Fintype d] [Fintype dIn]
        (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
        (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ),
        staticEval Lyr (fun _ v => v) c.1 c.2.1 c.2.2 E D x
          = staticEval (fun ℓ v => ω ℓ • Lyr ℓ (ρ ℓ • v)) (fun _ v => v) a' (fun _ => 1) b'
            (κ • E) D x := by
  filter_upwards [ae_goodNf_nfm hn μ] with c hc
  obtain ⟨a, b', κ, ω, ha, ha0, hb, hκ, hω, h⟩ := exists_normalForm_nfm hn c hc
  -- divide every row by its first entry
  refine ⟨fun ℓ i => a ℓ i / a ℓ 0, b', κ, ω, fun ℓ => a ℓ 0,
    ⟨eq_of_fixedRead_nfm hn (a := fun k i => a k i / a k 0) (fun k i hi => ?_)
      fun _ k hk => div_self (ha0 k hk), hb⟩, hκ, hω, fun ℓ => ha0 ℓ ℓ.isLt, ?_⟩
  · rw [ha k i hi, zero_div]
  · intro T d dIn dOut _ _ Lyr E D x
    rw [h T d dIn dOut Lyr (fun _ v => v) E D x,
      staticEval_smul_read_nfm (fun ℓ v => ω ℓ • Lyr ℓ v) (fun ℓ => a ℓ 0)]
    have hrow : (fun (ℓ : Fin L) (i : Fin n) => a ℓ 0 * (a ℓ i / a ℓ 0))
        = fun (ℓ : Fin L) (i : Fin n) => a ℓ i := by
      funext ℓ i
      exact mul_div_cancel₀ _ (ha0 ℓ ℓ.isLt)
    rw [hrow]

/-- The number of the entries that the normal form fixes in the read and write weights. -/
def fixedCount (scaled : Bool) (n L : ℕ) : ℕ :=
  ∑ ℓ : Fin L, ((Finset.univ.filter fun i : Fin n => (fixedRead scaled ℓ i).isSome).card
    + (Finset.univ.filter fun i : Fin n => (fixedWrite ℓ i).isSome).card)

/-- If the entries that are not fixed are those in `[lo, hi)`, there are `n - (hi - lo)` fixed
ones. -/
private theorem card_isSome_nfm {f : Fin n → Option ℝ} {lo hi : ℕ} (hhi : hi ≤ n)
    (hf : ∀ i, f i = none ↔ lo ≤ (i : ℕ) ∧ (i : ℕ) < hi) :
    (Finset.univ.filter fun i => (f i).isSome).card + (hi - lo) = n := by
  have h1 : (Finset.univ.filter fun i => ¬ (f i).isSome = true).card = hi - lo := by
    rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      Fin.valEmbedding_apply, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none, hf]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact h
    · exact fun h => ⟨⟨x, by omega⟩, h, rfl⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun i => (f i).isSome = true
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2

/-- The number of the entries of a row that are not fixed. -/
private theorem card_read_nfm (hn : 0 < n) (hL : 0 < L) (scaled : Bool) (ℓ : Fin L) :
    (Finset.univ.filter fun i : Fin n => (fixedRead scaled ℓ i).isSome).card
      + min ((ℓ : ℕ) + 1) (activeStreams n L) = n + if scaled = true then 1 else 0 := by
  have hm : 0 < activeStreams n L ∧ activeStreams n L ≤ n := by unfold activeStreams; omega
  have hhi : min ((ℓ : ℕ) + 1) (activeStreams n L) ≤ n := by omega
  have h := card_isSome_nfm (f := fixedRead scaled ℓ) (lo := if scaled = true then 1 else 0) hhi
    fun i => by
      unfold fixedRead
      cases scaled <;> split_ifs <;> simp_all <;> omega
  split_ifs at h ⊢ <;> omega

/-- The number of the entries of a column that are not fixed. -/
private theorem card_write_nfm (hn : 0 < n) (hL : 0 < L) (ℓ : Fin L) :
    (Finset.univ.filter fun i : Fin n => (fixedWrite ℓ i).isSome).card
      + (if (ℓ : ℕ) + 1 < activeStreams n L then 0 else min (L - ℓ) (activeStreams n L) - 1)
      = n := by
  have hm : 0 < activeStreams n L ∧ activeStreams n L ≤ n := by unfold activeStreams; omega
  have hhi : (if (ℓ : ℕ) + 1 < activeStreams n L then 0
      else min (L - ℓ) (activeStreams n L)) ≤ n := by split_ifs <;> omega
  have h := card_isSome_nfm (f := fixedWrite ℓ) (lo := 1) hhi fun i => by
    unfold fixedWrite
    split_ifs <;> simp_all <;> omega
  split_ifs at h ⊢ <;> omega

/-- `∑_{r < N} min(r + 1, m)` for `m = q + 1` and `N ≥ q`. -/
private theorem two_mul_sum_min_nfm (q N : ℕ) (hN : q ≤ N) :
    2 * ∑ r ∈ Finset.range N, min (r + 1) (q + 1) + (q + 1) * q = 2 * (q + 1) * N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h : ∑ r ∈ Finset.range q, min (r + 1) (q + 1) = ∑ r ∈ Finset.range q, (r + 1) :=
      Finset.sum_congr rfl fun r hr => by have := Finset.mem_range.1 hr; omega
    have h2 : ∀ M, 2 * ∑ r ∈ Finset.range M, (r + 1) = M * (M + 1) := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [h, h2]
    ring
  | succ N hN ih =>
    have h : min (N + 1) (q + 1) = q + 1 := by omega
    rw [Finset.sum_range_succ, h]
    linarith

/-- The entries that are not fixed, summed over the layers, for `q + 1` streams and `q + r`
layers. -/
private theorem sum_free_nfm (q r : ℕ) (hqr : q ≤ r) :
    ∑ ℓ : Fin (q + r), min ((ℓ : ℕ) + 1) (q + 1)
      + ∑ ℓ : Fin (q + r), (if (ℓ : ℕ) + 1 < q + 1 then 0 else min (q + r - ℓ) (q + 1) - 1)
      = 2 * q * r + r := by
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => min (ℓ + 1) (q + 1)) (q + r),
    Fin.sum_univ_eq_sum_range (fun ℓ => if ℓ + 1 < q + 1 then 0 else min (q + r - ℓ) (q + 1) - 1)
      (q + r),
    Finset.sum_range_add (fun ℓ => if ℓ + 1 < q + 1 then 0 else min (q + r - ℓ) (q + 1) - 1) q r]
  -- the first `q` columns are unit vectors
  have h1 : ∑ ℓ ∈ Finset.range q, (if ℓ + 1 < q + 1 then 0 else min (q + r - ℓ) (q + 1) - 1) = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ => ite_eq_left (by have := Finset.mem_range.1 hℓ; omega)
  -- the others, from the last to the first
  have h2 : ∑ x ∈ Finset.range r,
        (if q + x + 1 < q + 1 then 0 else min (q + r - (q + x)) (q + 1) - 1) + r
      = ∑ x ∈ Finset.range r, min (x + 1) (q + 1) := by
    rw [← Finset.sum_range_reflect (fun x => min (x + 1) (q + 1))]
    have h : ∑ _x ∈ Finset.range r, 1 = r := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    refine (congrArg (_ + ·) h.symm).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.mem_range.1 hx
    rw [ite_eq_right (by omega)]
    omega
  have h3 := two_mul_sum_min_nfm q (q + r) (by omega)
  have h4 := two_mul_sum_min_nfm q r hqr
  rw [h1]
  nlinarith

/-- **The reduction fixes as many entries as the connections have redundant ones:** besides the
`n² L` entries of the `A_ℓ` these are `2nL - e(n, L) - L` under pre-RMSNorm and `2nL - e(n, L)`
without normalization. -/
theorem card_fixed_static (hn : 0 < n) (hL : 0 < L) :
    fixedCount false n L + (staticGain n L + L) = 2 * n * L
      ∧ fixedCount true n L + staticGain n L = 2 * n * L := by
  -- `m = q + 1` active streams and `L = q + r` layers
  obtain ⟨q, hq⟩ : ∃ q, activeStreams n L = q + 1 :=
    ⟨activeStreams n L - 1, by unfold activeStreams; omega⟩
  obtain ⟨r, hr⟩ : ∃ r, L = q + r := ⟨L - q, by unfold activeStreams at hq; omega⟩
  -- the fixed entries and the others
  have hcount : ∀ scaled, fixedCount scaled n L + (2 * q * r + r)
      = 2 * n * L + if scaled = true then L else 0 := by
    intro scaled
    have hfree : ∑ ℓ : Fin L, min ((ℓ : ℕ) + 1) (activeStreams n L)
        + ∑ ℓ : Fin L, (if (ℓ : ℕ) + 1 < activeStreams n L then 0
            else min (L - ℓ) (activeStreams n L) - 1) = 2 * q * r + r := by
      rw [hq]
      have hqr : q ≤ r := by unfold activeStreams at hq; omega
      clear hq hn hL
      subst hr
      exact sum_free_nfm q r hqr
    have h : ∑ ℓ : Fin L, ((Finset.univ.filter fun i : Fin n => (fixedRead scaled ℓ i).isSome).card
          + min ((ℓ : ℕ) + 1) (activeStreams n L)
        + ((Finset.univ.filter fun i : Fin n => (fixedWrite ℓ i).isSome).card
          + (if (ℓ : ℕ) + 1 < activeStreams n L then 0
              else min (L - ℓ) (activeStreams n L) - 1)))
        = L * ((n + if scaled = true then 1 else 0) + n) := by
      rw [Finset.sum_congr rfl fun ℓ _ => by rw [card_read_nfm hn hL, card_write_nfm hn hL],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp only [Finset.sum_add_distrib] at h
    unfold fixedCount
    rw [Finset.sum_add_distrib, ← hfree]
    have h' : L * ((n + if scaled = true then 1 else 0) + n)
        = 2 * n * L + if scaled = true then L else 0 := by split_ifs <;> ring
    omega
  -- `e(n, L) + L = 2 q r + r`
  have hgain : staticGain n L + L = 2 * q * r + r := by
    unfold staticGain
    unfold activeStreams at hq
    split_ifs with h
    · obtain rfl : n = q + 1 := by omega
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have h1 : 2 * L - 2 * (q + 1) + 1 = 2 * s + 1 := by omega
      rw [h1, Nat.add_sub_cancel, hr]
      ring
    · obtain h1 | h1 : r = q ∨ r = q + 1 := by omega
      · have h2 : L * (L - 1) / 2 = q * (L - 1) := by
          rw [show L = 2 * q by omega, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
        obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
        have h3 : L - 1 = 2 * s + 1 := by omega
        rw [h2, h3, h1, hr, h1]
        ring
      · have h2 : L * (L - 1) / 2 = L * q := by
          rw [show L - 1 = 2 * q by omega, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
        rw [h2, hr, h1]
        ring
  have h0 := hcount false
  have h1 := hcount true
  rw [ite_eq_right Bool.false_ne_true] at h0
  rw [ite_eq_left rfl] at h1
  omega

end HyperLatent
