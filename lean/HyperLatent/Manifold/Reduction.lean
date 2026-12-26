import HyperLatent.Manifold.FunDim

/-!
# The exact reduction of the connections of mHC

Paper, Section 4.2: "So the exact reduction of `φ^res` deletes the `2n - 1` columns that give the
last row and the last column of `Ω_ℓ` and keeps the other `(n - 1)²`", and Appendix E: "Replace
every `φ` by `α φ` and `α` by `1`. In the layers `2, …, L - 1`, replace every row of `φ^res`,
arranged as a matrix `X`, and `β^res` by the matrix with the entries `X_rm - X_rn - X_nm + X_nn`,
whose last row and column are zero. Set `φ^res` and `β^res` to zero in the first and in the last
layer, and in the first layer replace the first block of `φ^pre` and of `φ^post` by `φ̄` and the
others by zero."

* `ReducedGates ℓ g`: the entries that this fixes in the connection parameters `g` of the layer `ℓ`.
* `exists_reducedGates`: for all weights there are such parameters with the same function.
* `card_fixedGates`: the number of the fixed entries of the layer `ℓ` is `layerRedundant n d L ℓ`,
  so in all layers together it is the number `R` of Theorem 5 (`sum_layerRedundant`).
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- The places of the entries of the connection parameters of a layer: `φ`, `β` and `α` for the read
weights, the write weights and the mixing matrix. -/
abbrev GateEntry (n : ℕ) (d : Type) : Type :=
  (((Fin n × d) × Fin n) ⊕ Fin n ⊕ Unit) ⊕ (((Fin n × d) × Fin n) ⊕ Fin n ⊕ Unit)
    ⊕ (((Fin n × d) × (Fin n × Fin n)) ⊕ (Fin n × Fin n) ⊕ Unit)

/-- The number at an entry of the connection parameters. -/
def gateEntry (g : GateIn n d) : GateEntry n d → ℝ
  | .inl (.inl e) => g.1.1 e.1 e.2
  | .inl (.inr (.inl i)) => g.1.2.1 i
  | .inl (.inr (.inr _)) => g.1.2.2
  | .inr (.inl (.inl e)) => g.2.1.1 e.1 e.2
  | .inr (.inl (.inr (.inl i))) => g.2.1.2.1 i
  | .inr (.inl (.inr (.inr _))) => g.2.1.2.2
  | .inr (.inr (.inl e)) => g.2.2.1 e.1 e.2
  | .inr (.inr (.inr (.inl e))) => g.2.2.2.1 e.1 e.2
  | .inr (.inr (.inr (.inr _))) => g.2.2.2.2

/-- **The entries that the reduction fixes in the layer `ℓ`,** with their values: the scales are
`1`; in the first layer all blocks of `φ^pre` and `φ^post` but the first are `0`; in the first and
in the last layer `φ^res` and `β^res` are `0`; and in the other layers their entries for the last
row and the last column of the logits are `0`. -/
def fixedEntry {L : ℕ} (ℓ : Fin L) : GateEntry n d → Option ℝ
  | .inl (.inl e) => if (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0 then some 0 else none
  | .inl (.inr (.inl _)) => none
  | .inl (.inr (.inr _)) => some 1
  | .inr (.inl (.inl e)) => if (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0 then some 0 else none
  | .inr (.inl (.inr (.inl _))) => none
  | .inr (.inl (.inr (.inr _))) => some 1
  | .inr (.inr (.inl e)) => if ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)
      ∨ (e.2.1 : ℕ) + 1 = n ∨ (e.2.2 : ℕ) + 1 = n then some 0 else none
  | .inr (.inr (.inr (.inl e))) => if ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)
      ∨ (e.1 : ℕ) + 1 = n ∨ (e.2 : ℕ) + 1 = n then some 0 else none
  | .inr (.inr (.inr (.inr _))) => some 1

/-- The connection parameters `g` of the layer `ℓ` have the fixed entries of the reduction. -/
def ReducedGates {L : ℕ} (ℓ : Fin L) (g : GateIn n d) : Prop :=
  ∀ e c, fixedEntry ℓ e = some c → gateEntry g e = c

/-! ### The reduced connection parameters -/

/-- The matrix with the entries `X_rm - X_rn - X_nm + X_nn`; the index `z` is the last one, `n`. -/
private def corner_red (z : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r m => X r m - X r z - X z m + X z z

/-- The reduced parameters of a read or write gate: the scale is absorbed into `φ`, and in the first
layer the first block becomes the sum of the blocks and the others become zero. -/
private def reduceGate_red (first : Prop) [Decidable first]
    (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ :=
  (Matrix.of fun p e => if first then (if (p.1 : ℕ) = 0 then γ.2.2 * ∑ i, γ.1 (i, p.2) e else 0)
    else γ.2.2 * γ.1 p e, γ.2.1, 1)

/-- The reduced parameters of the mixing matrix: zero in the first and in the last layer, and
otherwise every row of `α φ^res`, as a matrix, and `β^res` with last row and column zero. -/
private def reduceRes_red (ends : Prop) [Decidable ends] (z : Fin n)
    (γ : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ) :
    Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ :=
  (Matrix.of fun p e => if ends then 0
      else γ.2.2 * corner_red z (Matrix.of fun r m => γ.1 p (r, m)) e.1 e.2,
    if ends then 0 else corner_red z γ.2.1, 1)

/-- The reduced connection parameters of the layer `ℓ`. -/
private def reduceLayer_red (z : Fin n) (ℓ : Fin L) (g : GateIn n d) : GateIn n d :=
  (reduceGate_red ((ℓ : ℕ) = 0) g.1, reduceGate_red ((ℓ : ℕ) = 0) g.2.1,
    reduceRes_red ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L) z g.2.2)

omit [Fintype d] in
/-- The last row and the last column of `X_rm - X_rn - X_nm + X_nn` are zero. -/
private theorem corner_eq_zero_red {z r m : Fin n} (hz : (z : ℕ) + 1 = n)
    (X : Matrix (Fin n) (Fin n) ℝ) (h : (r : ℕ) + 1 = n ∨ (m : ℕ) + 1 = n) :
    corner_red z X r m = 0 := by
  rcases h with h | h
  · obtain rfl : r = z := Fin.ext (by omega)
    simp only [corner_red, Matrix.of_apply]
    ring
  · obtain rfl : m = z := Fin.ext (by omega)
    simp only [corner_red, Matrix.of_apply]
    ring

omit [Fintype d] in
/-- The reduced parameters have the fixed entries of the reduction. -/
private theorem reducedGates_reduceLayer_red {z : Fin n} (hz : (z : ℕ) + 1 = n) (ℓ : Fin L)
    (g : GateIn n d) : ReducedGates ℓ (reduceLayer_red z ℓ g) := by
  -- the matrices of the read and of the write gate
  have hgate : ∀ (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) (e : (Fin n × d) × Fin n)
      (c : ℝ), (if (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0 then some (0 : ℝ) else none) = some c →
      (reduceGate_red ((ℓ : ℕ) = 0) γ).1 e.1 e.2 = c := by
    intro γ e c h
    by_cases hc : (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0
    · rw [ite_eq_left hc] at h
      simp only [reduceGate_red, Matrix.of_apply, hc.1, hc.2, ite_true, ite_false]
      exact Option.some.inj h
    · rw [ite_eq_right hc] at h
      exact absurd h (by simp)
  rintro ((e | i | u) | (e | i | u) | (e | e | u)) c h
  · exact hgate g.1 e c h
  · exact absurd h (by simp [fixedEntry])
  · exact Option.some.inj h
  · exact hgate g.2.1 e c h
  · exact absurd h (by simp [fixedEntry])
  · exact Option.some.inj h
  · -- the matrix `φ^res`
    simp only [fixedEntry] at h
    split_ifs at h with hc
    rw [← Option.some.inj h]
    simp only [gateEntry, reduceLayer_red, reduceRes_red, Matrix.of_apply]
    split_ifs with he
    · rfl
    · rw [corner_eq_zero_red hz _ (hc.resolve_left he), mul_zero]
  · -- the bias `β^res`
    simp only [fixedEntry] at h
    split_ifs at h with hc
    rw [← Option.some.inj h]
    simp only [gateEntry, reduceLayer_red, reduceRes_red]
    split_ifs with he
    · rfl
    · exact corner_eq_zero_red hz _ (hc.resolve_left he)
  · exact Option.some.inj h

/-! ### One layer -/

omit [Fintype T] in
/-- If all streams are equal, so are the blocks of the normalized row `ĥ`. -/
private theorem gateState_const_red (ε : ℝ) (u : Matrix T d ℝ) (t : T) (i j : Fin n) (c : d) :
    gateState ε (fun _ : Fin n => u) t (i, c) = gateState ε (fun _ : Fin n => u) t (j, c) := rfl

omit [Fintype T] in
/-- **The input of a read or write gate stays:** `ĥ φ' = α ĥ φ`; in the first layer the blocks of
`ĥ` are equal, so only the sum of the blocks of `φ` acts. -/
private theorem reduceGate_apply_red (first : Prop) [Decidable first] (G : Matrix T (Fin n × d) ℝ)
    (hG : first → ∀ t i j c, G t (i, c) = G t (j, c))
    (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) (t : T) (e : Fin n) :
    (reduceGate_red first γ).2.2 * (G * (reduceGate_red first γ).1) t e
      = γ.2.2 * (G * γ.1) t e := by
  simp only [reduceGate_red, one_mul, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  by_cases h : first
  · simp only [h, ite_true]
    -- only the first block of `φ'` is not zero
    have hn : 0 < n := e.pos
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun i _ hi => ?_)
        (fun h' => absurd (Finset.mem_univ _) h')]
    · simp only [ite_true, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hG h t ⟨0, hn⟩ i c]
      ring
    · have hi' : ¬ (i : ℕ) = 0 := fun h' => hi (Fin.ext h')
      simp only [hi', ite_false, mul_zero, Finset.sum_const_zero]
  · simp only [h, ite_false]
    exact Finset.sum_congr rfl fun p _ => by ring

omit [Fintype T] in
/-- The reduced read weights are the old ones. -/
private theorem reduce_a_red (ε : ℝ) (z : Fin n) (ℓ : Fin L) (g : GateIn n d)
    (h : Fin n → Matrix T d ℝ) (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    (mhcConn ε (reduceLayer_red z ℓ g) h).a = (mhcConn ε g h).a := by
  funext t i
  refine congrArg (fun s => Real.sigmoid (s + g.1.2.1 i))
    (reduceGate_apply_red _ (gateState ε h) (fun h0 t i j c => ?_) g.1 t i)
  obtain ⟨u, rfl⟩ := hh h0
  exact gateState_const_red ε u t i j c

omit [Fintype T] in
/-- The reduced write weights are the old ones. -/
private theorem reduce_b_red (ε : ℝ) (z : Fin n) (ℓ : Fin L) (g : GateIn n d)
    (h : Fin n → Matrix T d ℝ) (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    (mhcConn ε (reduceLayer_red z ℓ g) h).b = (mhcConn ε g h).b := by
  funext t i
  refine congrArg (fun s => 2 * Real.sigmoid (s + g.2.1.2.1 i))
    (reduceGate_apply_red _ (gateState ε h) (fun h0 t i j c => ?_) g.2.1 t i)
  obtain ⟨u, rfl⟩ := hh h0
  exact gateState_const_red ε u t i j c

omit [Fintype T] in
/-- **In the inner layers the mixing matrix stays:** the logits differ by the matrix
`X_rn + X_nm - X_nn` of `𝒦`. -/
private theorem reduce_A_red (ε : ℝ) (z : Fin n) (ℓ : Fin L) (g : GateIn n d)
    (h : Fin n → Matrix T d ℝ) (hℓ : ¬ ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)) :
    (mhcConn ε (reduceLayer_red z ℓ g) h).A = (mhcConn ε g h).A := by
  funext t
  refine (sinkhorn_eq_sinkhorn_iff _ _).2 ?_
  -- the old logits `X`
  set X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r m =>
    g.2.2.2.2 * (gateState ε h * g.2.2.1) t (r, m) + g.2.2.2.1 r m with hX
  refine ⟨fun r => X r z - X z z, fun m => X z m, fun r m => ?_⟩
  -- the new logits are `X_rm - X_rn - X_nm + X_nn`
  have h1 : (reduceLayer_red z ℓ g).2.2.2.2
        * (gateState ε h * (reduceLayer_red z ℓ g).2.2.1) t (r, m)
        + (reduceLayer_red z ℓ g).2.2.2.1 r m = corner_red z X r m := by
    simp only [reduceLayer_red, reduceRes_red, hℓ, ite_false, one_mul, Matrix.mul_apply,
      Matrix.of_apply, corner_red, hX, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
    ring
  rw [Matrix.sub_apply, Matrix.of_apply (f := fun r m => _), h1]
  simp only [corner_red, Matrix.of_apply]
  ring

omit [Fintype T] in
/-- **A layer that is not the last one computes the same streams** with the reduced parameters. In
the first layer all streams are equal, so `A h = h` for both mixing matrices. -/
private theorem step_reduce_red (F : Matrix T d ℝ → Matrix T d ℝ) (ε : ℝ) (z : Fin n) (ℓ : Fin L)
    (g : GateIn n d) (h : Fin n → Matrix T d ℝ) (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u)
    (hℓ : (ℓ : ℕ) + 1 ≠ L) :
    (mhcConn ε (reduceLayer_red z ℓ g) h).step h (F ((mhcConn ε (reduceLayer_red z ℓ g) h).read h))
      = (mhcConn ε g h).step h (F ((mhcConn ε g h).read h)) := by
  funext i
  ext t k
  simp only [Connections.step, Connections.read, Matrix.of_apply, reduce_a_red ε z ℓ g h hh,
    reduce_b_red ε z ℓ g h hh]
  congr 1
  by_cases h0 : (ℓ : ℕ) = 0
  · -- the rows of a doubly stochastic matrix add up to one
    obtain ⟨u, rfl⟩ := hh h0
    have hrow : ∀ g : GateIn n d, ∑ j, (mhcConn ε g fun _ : Fin n => u).A t i j = 1 :=
      fun g => sum_row_of_mem_doublyStochastic (isScaling_sinkhorn _).mem i
    simp only [← Finset.sum_mul, hrow]
  · rw [reduce_A_red ε z ℓ g h (not_or.2 ⟨h0, hℓ⟩)]

omit [Fintype T] in
/-- **Every layer computes the same sum of the streams** with the reduced parameters, as the columns
of both mixing matrices add up to one. -/
private theorem sum_step_reduce_red (F : Matrix T d ℝ → Matrix T d ℝ) (ε : ℝ) (z : Fin n)
    (ℓ : Fin L) (g : GateIn n d) (h : Fin n → Matrix T d ℝ)
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    ∑ i, (mhcConn ε (reduceLayer_red z ℓ g) h).step h
        (F ((mhcConn ε (reduceLayer_red z ℓ g) h).read h)) i
      = ∑ i, (mhcConn ε g h).step h (F ((mhcConn ε g h).read h)) i := by
  have hcol : ∀ (g : GateIn n d) t j, ∑ i, (mhcConn ε g h).A t i j = 1 :=
    fun g t j => sum_col_of_mem_doublyStochastic (isScaling_sinkhorn _).mem j
  -- the sum of the streams of a step does not contain the mixing matrix
  have key : ∀ (g : GateIn n d) (o : Matrix T d ℝ) t k,
      (∑ i, (mhcConn ε g h).step h o i) t k
        = ∑ j, h j t k + (∑ i, (mhcConn ε g h).b t i) * o t k := by
    intro g o t k
    simp only [Matrix.sum_apply, Connections.step, Matrix.of_apply, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, one_mul]
  ext t k
  rw [key, key]
  simp only [Connections.read, reduce_a_red ε z ℓ g h hh, reduce_b_red ε z ℓ g h hh]

/-! ### The whole network -/

omit [Fintype T] [Fintype d] in
/-- **The hidden states before the last layer stay** if the connections `conn` and `conn'` give the
same step in every layer but the last one; in the first layer only at equal streams. -/
private theorem streamHidden_congr_red (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (u : Matrix T d ℝ)
    (hstep : ∀ (ℓ : Fin L) h, ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) → (ℓ : ℕ) + 1 ≠ L →
      (conn' ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn' ℓ h).read h)))
        = (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h)))) :
    ∀ (m : ℕ) (hm : m < L), streamHidden Lyr χ conn' u (Fin.castSucc ⟨m, hm⟩)
      = streamHidden Lyr χ conn u (Fin.castSucc ⟨m, hm⟩)
  | 0, _ => rfl
  | m + 1, hm => by
    have h1 := streamHidden_succ Lyr χ conn' u ⟨m, by omega⟩
    have h2 := streamHidden_succ Lyr χ conn u ⟨m, by omega⟩
    rw [streamHidden_congr_red Lyr χ conn conn' u hstep m (by omega)] at h1
    refine h1.trans (Eq.trans (hstep _ _ (fun h0 => ?_) ?_) h2.symm)
    · obtain rfl : m = 0 := h0
      exact ⟨u, rfl⟩
    · exact (show m + 1 ≠ L by omega)

omit [Fintype T] [Fintype d] in
/-- **The sum of the streams at the end stays** if moreover the sum of the streams of the step is
the same in every layer. -/
private theorem sum_streamHidden_congr_red (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (u : Matrix T d ℝ)
    (hstep : ∀ (ℓ : Fin L) h, ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) → (ℓ : ℕ) + 1 ≠ L →
      (conn' ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn' ℓ h).read h)))
        = (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h))))
    (hsum : ∀ (ℓ : Fin L) h, ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) →
      ∑ i, (conn' ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn' ℓ h).read h))) i
        = ∑ i, (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h))) i) :
    ∑ i, streamHidden Lyr χ conn' u (Fin.last L) i
      = ∑ i, streamHidden Lyr χ conn u (Fin.last L) i := by
  rcases L with _ | L
  · rfl
  have h1 := streamHidden_succ Lyr χ conn' u (Fin.last L)
  have h2 := streamHidden_succ Lyr χ conn u (Fin.last L)
  -- the hidden states before the last layer are the same
  have h3 : streamHidden Lyr χ conn' u (Fin.last L).castSucc
      = streamHidden Lyr χ conn u (Fin.last L).castSucc :=
    streamHidden_congr_red Lyr χ conn conn' u hstep L (Nat.lt_succ_self L)
  rw [h3] at h1
  rw [← Fin.succ_last, h1, h2]
  refine hsum _ _ fun h0 => ?_
  obtain rfl : L = 0 := h0
  exact ⟨u, rfl⟩

omit [Fintype T] [Fintype dOut] in
/-- **The exact reduction of the connections of mHC:** for all weights there are connection
parameters with the fixed entries of the reduction for which the network computes the same function.
The weights of the layers, `E` and `D` stay. -/
theorem exists_reducedGates (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (hn : 1 ≤ n) (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) :
    ∃ g : Fin L → GateIn n d, (∀ ℓ, ReducedGates ℓ (g ℓ)) ∧
      ∀ x, mhcFam κ χ εg n ((θ.1, (θ.2.1.1, g), θ.2.2) :
        NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) x = mhcFam κ χ εg n θ x := by
  -- `z` is the last index
  let z : Fin n := ⟨n - 1, by omega⟩
  refine ⟨fun ℓ => reduceLayer_red z ℓ (θ.2.1.2 ℓ), fun ℓ => reducedGates_reduceLayer_red
    (show n - 1 + 1 = n by omega) ℓ _, fun x => ?_⟩
  exact congrArg (fun s => (χ (Fin.last L)).map s * θ.2.2)
    (sum_streamHidden_congr_red (lyr κ θ.2.1.1) χ.map (fun ℓ h => mhcConn (εg ℓ) (θ.2.1.2 ℓ) h)
      (fun ℓ h => mhcConn (εg ℓ) (reduceLayer_red z ℓ (θ.2.1.2 ℓ)) h) (x * θ.1)
      (fun ℓ h hh hℓ => step_reduce_red
        (fun v => lyr κ θ.2.1.1 ℓ ((χ ℓ.castSucc).map v)) (εg ℓ) z ℓ _ h hh hℓ)
      (fun ℓ h hh => sum_step_reduce_red
        (fun v => lyr κ θ.2.1.1 ℓ ((χ ℓ.castSucc).map v)) (εg ℓ) z ℓ _ h hh))

/-! ### The number of the fixed entries -/

/-- The number that an entry adds to the count of the fixed entries: `1` if it is fixed. -/
private def countEntry_red (o : Option ℝ) : ℕ := if o.isSome then 1 else 0

/-- An entry that is fixed exactly under the condition `c` counts `1` under `c`. -/
private theorem countEntry_ite_red (c : Prop) [Decidable c] (x : ℝ) :
    countEntry_red (if c then some x else none) = if c then 1 else 0 := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- In the first layer `(n - 1) d n` entries of `φ^pre` lie in a block after the first one, and no
entry is fixed in the other layers. The same holds for `φ^post`. -/
private theorem count_blocks_red (hn : 1 ≤ n) (first : Prop) [Decidable first] :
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

/-- `2n - 1` places of an `n × n` matrix lie in the last row or in the last column. -/
private theorem count_corner_red (hn : 1 ≤ n) (ends : Prop) [Decidable ends] :
    ∑ e : Fin n × Fin n,
        (if ends ∨ (e.1 : ℕ) + 1 = n ∨ (e.2 : ℕ) + 1 = n then 1 else 0 : ℕ)
      = if ends then n ^ 2 else 2 * n - 1 := by
  by_cases h : ends
  · simp only [h, true_or, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul, mul_one, pow_two]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : ∀ i : Fin k, ¬ (i : ℕ) = k := fun i => i.isLt.ne
    -- each of the first `n - 1` rows has one such place, the last row has `n`
    simp only [h, false_or, ite_false, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last, Nat.add_right_cancel_iff, hk, or_true, true_or, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- **The number of the entries that the reduction fixes** in the layer `ℓ` is the number of its
redundant connection parameters. -/
theorem card_fixedGates [DecidableEq d] (hn : 1 ≤ n) (ℓ : Fin L) :
    (Finset.univ.filter fun e : GateEntry n d => (fixedEntry ℓ e).isSome).card
      = layerRedundant n (Fintype.card d) L ℓ := by
  rw [Finset.card_filter]
  change ∑ e : GateEntry n d, countEntry_red (fixedEntry ℓ e) = _
  have hsome : countEntry_red (some 1) = 1 := rfl
  have hnone : countEntry_red none = 0 := rfl
  -- the entries of `φ^res`: for each of the `n d` rows the places in the last row and column
  have hres : ∑ e : (Fin n × d) × (Fin n × Fin n), (if ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)
      ∨ (e.2.1 : ℕ) + 1 = n ∨ (e.2.2 : ℕ) + 1 = n then 1 else 0 : ℕ) = n * Fintype.card d
        * (if (ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L then n ^ 2 else 2 * n - 1) := by
    rw [Fintype.sum_prod_type]
    simp only [count_corner_red hn, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
  -- the sum over the three gates, with one scale each
  simp only [Fintype.sum_sum_type, fixedEntry, countEntry_ite_red, count_blocks_red hn, hres,
    count_corner_red hn, hsome, hnone, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_unit, smul_eq_mul, mul_one, layerRedundant]
  split_ifs <;> ring

end HyperLatent
