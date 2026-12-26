import LinearHybrid.General.Reducible
import LinearHybrid.Layers.Moves

/-!
# The exact reduction of the parts of a layer

Paper, Proposition 2: "For almost all weights, (i) can make the first tap of every channel equal to
`1`, (ii) every `γ_j` or the first entry of every column of `W_V`, (iii) the first `r` rows of every
`W↓` the identity, and (iv) the number `δ` of one head and one gain `γ^K` for every rotated pair and
every other channel equal to `1`." Appendix C: "In every head of Kimi K3, multiply `b` and the
columns of `W↑` of this head by `a`, and set `a = 1`."

The entries that get fixed values are described by `Entries`, and the statements are of the form
`ReducibleBy` (`General/Reducible.lean`): they also contain a change of basis of the hidden states,
which multiplies all reads by a matrix `B`.

* `reducibleBy_ones`, `reducibleBy_taps`, `reducibleBy_identity`, `reducibleBy_columns`: numbers
  that become `1`, the first taps, the first rows of `W↓`, and the first entries of some columns.
* `Forget.Strict`, `Gate.Strict`, `Core.Strict`, `Core.Scaled`: forget gates, output gates and
  memories with fixed entries that compute the same numbers, up to factors for every output channel
  in the last case.
* `perHead_strict`, `perChannel_strict`, `bounded_strict`, `full_strict`, `lowRank_strict`: the
  gates.
* `deltaCore_strict`, `mamba2Core_strict`, `mamba3Core_strict`, `mamba3Core_scaled`,
  `softmaxCore_scaled`: the memories. `Core.Strict.normed`: an output normalization with gains.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

/-! ### Functions of the weights that are analytic -/

section Analytic

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The entries of the second part of a point. -/
private theorem analytic_snd_entry {m n : Type} [Fintype m] [Fintype n] (i : m) (j : n) :
    AnalyticOnNhd ℝ (fun x : P × Matrix m n ℝ => x.2 i j) Set.univ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => n → ℝ) i).comp
      (ContinuousLinearMap.snd ℝ P (Matrix m n ℝ)))).analyticOnNhd _

/-- The entries of the product `A W` of the two parts of a point. -/
private theorem analytic_mul_entry {n : Type} [Fintype n] (i : Fin d) (j : n) :
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) n ℝ => (x.1 * x.2) i j)
      Set.univ := by
  have h1 : ∀ k, AnalyticOnNhd ℝ
      (fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) n ℝ => x.1 i k) Set.univ := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Matrix (Fin d) (Fin d) ℝ)
          (Matrix (Fin d) n ℝ)))).analyticOnNhd _
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ => (h1 k).mul (analytic_snd_entry k j)

end Analytic

/-! ### The basic maps -/

/-- **Numbers that become `1`,** for example the output gains, or the numbers `a` in Kimi K3. -/
theorem reducibleBy_ones (Γ : Type) [Fintype Γ] : ReducibleBy (d := d)
    (.row (id : Γ → Γ) fun _ => 1) fun _ γ γ' => (∀ i, γ i ≠ 0) ∧ γ' = 1 := by
  refine ⟨fun _ γ => ∏ i, γ i, ?_, ⟨1, by simp⟩, fun A γ hγ S _ => ⟨1, fun _ => rfl, fun i =>
    Finset.prod_ne_zero_iff.1 hγ i (Finset.mem_univ i), rfl⟩⟩
  exact Finset.analyticOnNhd_fun_prod _ fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Γ => ℝ) i).analyticOnNhd _).comp
      analyticOnNhd_snd (Set.mapsTo_univ _ _)

/-- **The taps:** "(i) can make the first tap of every channel equal to `1`." -/
theorem reducibleBy_taps {c : ℕ} (hc : 0 < c) (C : Type) [Fintype C] : ReducibleBy (d := d)
    (E := Matrix (Fin c) C ℝ) (.oneRow (id : C → C)) fun _ κ κ' => ∃ a : C → ℝ, (∀ ch, a ch ≠ 0)
      ∧ κ' = divTaps a κ := by
  refine ⟨fun _ κ => ∏ ch, κ ⟨0, hc⟩ ch, ?_, ⟨Matrix.of fun _ _ => 1, by simp⟩,
    fun A κ hκ S _ => ?_⟩
  · exact Finset.analyticOnNhd_fun_prod _ fun ch _ => analytic_snd_entry _ ch
  · have h1 : ∀ ch, κ ⟨0, hc⟩ ch ≠ 0 := fun ch =>
      Finset.prod_ne_zero_iff.1 hκ ch (Finset.mem_univ ch)
    refine ⟨divTaps (κ ⟨0, hc⟩) κ, Entries.fixed_oneRow.2 fun k ch hk => ?_, _, h1, rfl⟩
    rw [show k = ⟨0, hc⟩ from Fin.ext hk]
    exact div_self (h1 ch)

/-- **The first rows of `W↓`:** "(iii) [can make] the first `r` rows of every `W↓` the identity." -/
theorem reducibleBy_identity {r : ℕ} (hr : r ≤ d) : ReducibleBy (d := d)
    (E := Matrix (Fin d) (Fin r) ℝ) (.idRows (id : Fin r → Fin r)) fun B W W' =>
      ∃ Y Y' : Matrix (Fin r) (Fin r) ℝ, Y * Y' = 1 ∧ W' = B * W * Y := by
  refine ⟨fun A W => ((A * W).submatrix (Fin.castLE hr) id).det, ?_,
    ⟨Matrix.of fun i j => if (i : ℕ) = j then 1 else 0, ?_⟩, fun A W hW S hS => ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => analytic_mul_entry _ _)
  · have h1 : ((1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.of fun (i : Fin d) (j : Fin r) =>
        if (i : ℕ) = j then (1 : ℝ) else 0).submatrix (Fin.castLE hr) id = 1 := by
      ext i j
      rw [Matrix.one_mul, submatrix_apply, Matrix.of_apply, Matrix.one_apply]
      exact ite_congr (propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩) (fun _ => rfl)
        fun _ => rfl
    have h2 := (congrArg Matrix.det h1).trans Matrix.det_one
    exact fun h3 => one_ne_zero (h2.symm.trans h3)
  · -- `Y` is the inverse of the first rows
    have h1 := isUnit_iff_ne_zero.2 (hS.isUnit_first hr hW)
    set Y' := (S * (A * W)).submatrix (Fin.castLE hr) id with hY
    refine ⟨S * A * W * Y'⁻¹, Entries.fixed_idRows.2 fun k j hk => ?_, Y'⁻¹, Y',
      Matrix.nonsing_inv_mul _ h1, rfl⟩
    have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv _ h1) ⟨k, hk⟩) j
    rw [Matrix.one_apply] at h2
    refine Eq.trans ?_ (h2.trans (ite_congr (propext Fin.ext_iff) (fun _ => rfl) fun _ => rfl))
    rw [Matrix.mul_assoc S A W]
    rfl

/-- **The first entries of some columns:** "(ii) [can make] […] the first entry of every column of
`W_V`" equal to `1`. The columns `p j` are multiplied by numbers, and the other columns stay as they
are. -/
theorem reducibleBy_columns (hd : 0 < d) {n I : Type} [Fintype n] [Fintype I] (p : I → n) :
    ReducibleBy (d := d) (E := Matrix (Fin d) n ℝ) (.oneRow p) fun B W W' =>
      ∃ b : I → ℝ, (∀ j, b j ≠ 0) ∧
        (∀ i j, W' i (p j) = b j * (B * W) i (p j)) ∧
          ∀ i k, (∀ j, p j ≠ k) → W' i k = (B * W) i k := by
  classical
  refine ⟨fun A W => ∏ j, (A * W) ⟨0, hd⟩ (p j), ?_, ⟨Matrix.of fun _ _ => 1, by simp⟩,
    fun A W hW S hS => ?_⟩
  · exact Finset.analyticOnNhd_fun_prod _ fun j _ => analytic_mul_entry _ _
  · -- the first entries after the change of basis
    have h1 : ∀ j, (S * A * W) ⟨0, hd⟩ (p j) ≠ 0 := fun j => by
      rw [Matrix.mul_assoc, hS.mul_first _ rfl]
      exact mul_ne_zero (hS.2 _) (Finset.prod_ne_zero_iff.1 hW j (Finset.mem_univ j))
    refine ⟨Matrix.of fun i k => if ∃ j, p j = k then ((S * A * W) ⟨0, hd⟩ k)⁻¹ * (S * A * W) i k
      else (S * A * W) i k, Entries.fixed_oneRow.2 fun k j hk => ?_,
        fun j => ((S * A * W) ⟨0, hd⟩ (p j))⁻¹, fun j => inv_ne_zero (h1 j), fun i j => ?_,
          fun i k hk => ?_⟩
    · rw [show k = ⟨0, hd⟩ from Fin.ext hk, Matrix.of_apply, ite_eq_left ⟨j, rfl⟩]
      exact inv_mul_cancel₀ (h1 j)
    · rw [Matrix.of_apply, ite_eq_left ⟨j, rfl⟩]
    · rw [Matrix.of_apply, ite_eq_right fun ⟨j, hj⟩ => hk j hj]

/-! ### The gates -/

section Gates

/-- **Forget gates with fixed entries that compute the same numbers.** -/
def Forget.Strict {H K : Type} (F : Forget H K) (E : Entries (F.Wt (Fin d))) : Prop :=
  ReducibleBy E fun B φ φ' => ∀ x, F.val φ (x ᵥ* B) = F.val φ' x

/-- **Output gates with fixed entries and the same columns,** after the change of basis. -/
def Gate.Strict {J : Type} (G : Gate J) (E : Entries (G.Wt (Fin d))) : Prop :=
  ReducibleBy E fun B φ φ' => G.col φ' = B * G.col φ

variable {H K J : Type} [Fintype H] [Fintype K] [Fintype J]

/-- The forget gates for the row `x B`. -/
theorem Forget.val_vecMul {H K : Type} (F : Forget H K) (φ : F.Wt (Fin d)) (x : Fin d → ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) : F.val φ (x ᵥ* B) = F.val (B * φ.1, φ.2) x :=
  congrArg (fun z => F.α z φ.2) (vecMul_vecMul x B φ.1)

omit [Fintype K] in
/-- The forget gates of Gated DeltaNet have no maps, and no entries become fixed. -/
theorem perHead_strict : (Forget.perHead H K).Strict (d := d) .none :=
  .free fun B φ => ⟨(B * φ.1, φ.2), fun x => Forget.val_vecMul _ φ x B⟩

/-- **The forget gates of Kimi Linear:** the first `r` rows of `W↓` become the identity. The weights
are `(W↓, (a, b, W↑))`. -/
theorem perChannel_strict {r : ℕ} (hr : r ≤ d) :
    (Forget.perChannel r H K).Strict (d := d) (.prod (.idRows (id : Fin r → Fin r)) .none) := by
  have h1 := (reducibleBy_identity (d := d) hr).extend (E := Matrix (Fin d) (Fin r) ℝ)
    (E' := (H → ℝ) × (H × K → ℝ) × Matrix (Fin r) (H × K) ℝ)
    (Q := fun B φ φ' => ∀ x, (Forget.perChannel r H K).val (φ.1, φ.2) (x ᵥ* B)
      = (Forget.perChannel r H K).val (φ'.1, φ'.2) x) fun B φ W' h => by
    obtain ⟨Y, Y', hY, rfl⟩ := h
    exact ⟨(φ.2.1, φ.2.2.1, Y' * φ.2.2.2), fun x =>
      (Forget.val_vecMul (Forget.perChannel r H K) (φ.1, φ.2) x B).trans
        (Forget.perChannel_changeFactors hY (B * φ.1) φ.2.1 φ.2.2.1 φ.2.2.2 x).symm⟩
  exact h1

/-- **The forget gates of Kimi K3:** the first `r` rows of `W↓` become the identity, and the numbers
`a` become `1`. The weights are `(W↓, (a, b, W↑))`. -/
theorem bounded_strict {r : ℕ} (hr : r ≤ d) : (Forget.bounded r H K).Strict (d := d)
    (.prod (.idRows (id : Fin r → Fin r)) (.prod (.row (id : H → H) fun _ => 1) .none)) := by
  -- `W↓` and `a` first, then the other parameters
  have h1 := ((reducibleBy_identity (d := d) hr).prod (reducibleBy_ones H)).extend
    (E' := (H × K → ℝ) × Matrix (Fin r) (H × K) ℝ)
    (Q := fun B x x' => ∀ y, (Forget.bounded r H K).val (x.1.1, (x.1.2, x.2)) (y ᵥ* B)
      = (Forget.bounded r H K).val (x'.1.1, (x'.1.2, x'.2)) y) fun B x x' h => by
    obtain ⟨⟨Y, Y', hY, h2⟩, h3, h4⟩ := h
    refine ⟨(fun hl => x.2.1 hl / (x.1.2 hl.1)⁻¹, Matrix.of fun i hl =>
      (Y' * x.2.2) i hl / (x.1.2 hl.1)⁻¹), fun y => ?_⟩
    have h5 := Forget.bounded_scale (fun h => inv_ne_zero (h3 h)) (B * x.1.1 * Y) x.1.2 x.2.1
      (Y' * x.2.2) y
    have h6 : (fun h => (x.1.2 h)⁻¹ * x.1.2 h) = x'.2 := by
      rw [h4]
      exact funext fun h => inv_mul_cancel₀ (h3 h)
    rw [h6, Forget.bounded_changeFactors hY, ← h2] at h5
    exact (Forget.val_vecMul (Forget.bounded r H K) (x.1.1, (x.1.2, x.2)) y B).trans h5.symm
  -- the weights in their usual order
  let l : (Matrix (Fin d) (Fin r) ℝ × ((H → ℝ) × (H × K → ℝ) × Matrix (Fin r) (H × K) ℝ)) ≃ₗ[ℝ]
      (Matrix (Fin d) (Fin r) ℝ × (H → ℝ)) × ((H × K → ℝ) × Matrix (Fin r) (H × K) ℝ) :=
    { toFun := fun φ => ((φ.1, φ.2.1), φ.2.2)
      invFun := fun x => (x.1.1, (x.1.2, x.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (h1.comap l).of_fixed fun θ hθ => ?_
  obtain ⟨h2, -⟩ := Entries.fixed_prod.1 (Entries.fixed_comap.1 hθ)
  obtain ⟨h3, h4⟩ := Entries.fixed_prod.1 h2
  exact Entries.fixed_prod.2 ⟨h3, Entries.fixed_prod.2 ⟨h4, Entries.fixed_none _⟩⟩

omit [Fintype J] in
/-- The columns of the output gates after the change of basis. -/
theorem Gate.mul_col (G : Gate J) (φ : G.Wt (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ) :
    G.col (B * φ.1, φ.2) = B * G.col φ := Matrix.mul_assoc B φ.1 (G.up φ.2)

/-- A matrix `W_G` has no maps, and no entries become fixed. -/
theorem full_strict [DecidableEq J] : (Gate.full J).Strict (d := d) .none :=
  .free fun B φ => ⟨(B * φ.1, φ.2), Gate.mul_col _ φ B⟩

/-- **The output gates of Kimi Linear:** the first `r` rows of `W↓` become the identity. -/
theorem lowRank_strict {r : ℕ} (hr : r ≤ d) :
    (Gate.lowRank r J).Strict (d := d) (.prod (.idRows (id : Fin r → Fin r)) .none) := by
  have h1 := (reducibleBy_identity (d := d) hr).extend (E := Matrix (Fin d) (Fin r) ℝ)
    (E' := Matrix (Fin r) J ℝ) (Q := fun B φ φ' => (Gate.lowRank r J).col (φ'.1, φ'.2)
      = B * (Gate.lowRank r J).col (φ.1, φ.2)) fun B φ W' h => by
    obtain ⟨Y, Y', hY, rfl⟩ := h
    exact ⟨Y' * φ.2, (Gate.lowRank_changeFactors hY (B * φ.1) φ.2).trans
      (Gate.mul_col (Gate.lowRank r J) (φ.1, φ.2) B)⟩
  exact h1

end Gates

/-! ### The memories -/

section Cores

variable {T J : Type} [Fintype J]

/-- **A memory with fixed entries that computes the same numbers.** -/
def Core.Strict (K : Core T J) (E : Entries (K.Wt (Fin d))) : Prop :=
  ReducibleBy E fun B θ θ' => ∀ v : Matrix T (Fin d) ℝ, K.val θ (v * B) = K.val θ' v

/-- **A memory with fixed entries that computes the same numbers up to factors** `a j ≠ 0`, one for
every output channel. -/
def Core.Scaled (K : Core T J) (E : Entries (K.Wt (Fin d))) : Prop :=
  ReducibleBy E fun B θ θ' => ∃ a : J → ℝ, (∀ j, a j ≠ 0) ∧
    ∀ (v : Matrix T (Fin d) ℝ) t j, K.val θ (v * B) t j = a j * K.val θ' v t j

omit [Fintype J] in
/-- The numbers of a memory for the input `v B`. -/
theorem Core.val_mul (K : Core T J) (θ : K.Wt (Fin d)) (v : Matrix T (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) : K.val θ (v * B) = K.val (B * θ.1, θ.2) v :=
  congrArg (fun Z => K.p Z θ.2) (Matrix.mul_assoc v B θ.1)

omit [Fintype J] in
/-- A memory that computes the same numbers does so up to the factors `1`. -/
theorem Core.Strict.scaled {K : Core T J} {E : Entries (K.Wt (Fin d))} (h : K.Strict E) :
    K.Scaled E := h.mono fun _ _ _ h1 => ⟨fun _ => 1, fun _ => one_ne_zero, fun v t j => by
      rw [h1 v, one_mul]⟩

/-! #### An output normalization with gains -/

section Normed

variable {B' Γ : Type} [DecidableEq B'] [Fintype Γ]

/-- The weights of a memory with an output normalization: those of the memory, and the gains. -/
def normedSplit (K : Core T J) (d : ℕ) (grp : J → B') (ε : B' → ℝ) (gi : J → Γ) :
    (K.normed grp ε gi).Wt (Fin d) ≃ₗ[ℝ] K.Wt (Fin d) × (Γ → ℝ) where
  toFun θ := ((θ.1, θ.2.1), θ.2.2)
  invFun x := (x.1.1, (x.1.2, x.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **An output normalization with gains:** all gains become `1`. -/
theorem Core.Strict.normed {K : Core T J} {E : Entries (K.Wt (Fin d))} (h : K.Strict E)
    (grp : J → B') (ε : B' → ℝ) (gi : J → Γ) : (K.normed grp ε gi).Scaled
      ((E.prod (.row (id : Γ → Γ) fun _ => 1)).comap (normedSplit K d grp ε gi).toLinearMap) := by
  refine ((ReducibleBy.prod h (reducibleBy_ones Γ)).comap (normedSplit K d grp ε gi)).mono ?_
  rintro B θ θ' ⟨h1, h2, h3⟩
  refine ⟨fun j => θ.2.2 (gi j), fun j => h2 _, fun v t j => ?_⟩
  have h4 : θ'.2.2 (gi j) = 1 := congrFun h3 (gi j)
  show θ.2.2 (gi j) * rmsGroups grp ε (K.val (θ.1, θ.2.1) (v * B) t) j
    = θ.2.2 (gi j) * (θ'.2.2 (gi j) * rmsGroups grp ε (K.val (θ'.1, θ'.2.1) v t) j)
  have h5 : K.val (θ.1, θ.2.1) (v * B) = K.val (θ'.1, θ'.2.1) v := h1 v
  rw [h4, one_mul, h5]

end Normed

end Cores

/-! #### Gated DeltaNet, Kimi Delta Attention and Mamba-2 -/

section Channels

variable {n c : ℕ} {G H K V : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V]
  [DecidableEq K] [DecidableEq V]

/-- The weights of the memory of Gated DeltaNet and Kimi Delta Attention: those of the forget gates
and the taps, and the columns of the channels and of the write gates. -/
def deltaSplit (n c d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (grp : H → G) (εq εk : G → ℝ)
    (F : Forget H K) : (deltaCore n c V grp εq εk F).Wt (Fin d) ≃ₗ[ℝ]
      (F.Wt (Fin d) × Matrix (Fin c) (Chan G H K V) ℝ) × Matrix (Fin d) (Chan G H K V ⊕ H) ℝ where
  toFun θ := (((Matrix.of fun i a => θ.1 i (.inr (.inr a)), θ.2.2), θ.2.1),
    Matrix.of fun i => Sum.elim (fun ch => θ.1 i (.inl ch)) fun h => θ.1 i (.inr (.inl h)))
  invFun x := (Matrix.of fun i => Sum.elim (fun ch => x.2 i (.inl ch))
    (Sum.elim (fun h => x.2 i (.inr h)) fun a => x.1.1.1 i a), (x.1.2, x.1.1.2))
  map_add' θ θ' := Prod.ext rfl (Matrix.ext fun i a => by rcases a with ch | h <;> rfl)
  map_smul' r θ := Prod.ext rfl (Matrix.ext fun i a => by rcases a with ch | h <;> rfl)
  left_inv θ := Prod.ext (Matrix.ext fun i a => by rcases a with ch | h | a <;> rfl) rfl
  right_inv x := Prod.ext rfl (Matrix.ext fun i a => by rcases a with ch | h <;> rfl)

/-- **The memory of Gated DeltaNet and Kimi Delta Attention:** the first tap of every channel
becomes `1`, and the entries of the forget gates get their fixed values. -/
theorem deltaCore_strict (hc : 0 < c) {grp : H → G} {εq εk : G → ℝ} {F : Forget H K}
    {E : Entries (F.Wt (Fin d))} (hF : F.Strict E) :
    (deltaCore n c V grp εq εk F).Strict (((E.prod (.oneRow (id : Chan G H K V →
      Chan G H K V))).prod .none).comap (deltaSplit n c d V grp εq εk F).toLinearMap) := by
  have h1 := (ReducibleBy.prod hF (reducibleBy_taps (d := d) hc (Chan G H K V))).extend
    (E' := Matrix (Fin d) (Chan G H K V ⊕ H) ℝ)
    (Q := fun B x x' => ∀ v : Matrix (Fin n) (Fin d) ℝ, (deltaCore n c V grp εq εk F).val
      ((deltaSplit n c d V grp εq εk F).symm x) (v * B)
        = (deltaCore n c V grp εq εk F).val ((deltaSplit n c d V grp εq εk F).symm x') v)
    fun B x x' h => by
      obtain ⟨h2, a, h3, h4⟩ := h
      refine ⟨scaleCols a (B * x.2), fun v => ?_⟩
      -- the products of the input with the columns
      have e1 : ∀ s ch, ∑ i, v s i * (a ch * (B * x.2) i (.inl ch))
          = a ch * ∑ i, (v * B) s i * x.2 i (.inl ch) := fun s ch => by
        have e2 : (v * (B * x.2)) s (.inl ch) = ((v * B) * x.2) s (.inl ch) := by
          rw [Matrix.mul_assoc]
        rw [show ∑ i, (v * B) s i * x.2 i (.inl ch) = (v * (B * x.2)) s (.inl ch) from e2.symm,
          Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      refine (deltaCore_p_congr (Z := (v * B) * ((deltaSplit n c d V grp εq εk F).symm x).1)
        (Z' := v * ((deltaSplit n c d V grp εq εk F).symm (x', scaleCols a (B * x.2))).1)
          ?_ (fun s h => ?_) fun s => ?_).symm
      · -- the convolutions
        have e3 := conv_scaleCols h3 x.1.2
          ((v * B) * ((deltaSplit n c d V grp εq εk F).symm x).1)
        rw [← h4] at e3
        refine Eq.trans (congrArg _ (Matrix.ext fun s ch => ?_)) e3
        exact e1 s ch
      · -- the write gates
        show (v * (B * x.2)) s (.inr h) = ((v * B) * x.2) s (.inr h)
        rw [Matrix.mul_assoc]
      · -- the forget gates
        exact (h2 (v s)).symm
  refine (h1.comap (deltaSplit n c d V grp εq εk F)).mono fun B θ θ' h2 v => ?_
  have h3 := h2 v
  rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h3

/-- The weights of the memory of Mamba-2: the taps, and the others. -/
def mamba2Split (n c d : ℕ) (K V : Type) [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
    (grp : H → G) : (mamba2Core n c K V grp).Wt (Fin d) ≃ₗ[ℝ] Matrix (Fin c) (Chan G H K V) ℝ ×
      (Matrix (Fin d) (Chan G H K V ⊕ H) ℝ
        × ((Chan G H K V → ℝ) × (H → ℝ) × (H → ℝ) × (H → ℝ))) where
  toFun θ := (θ.2.1, (θ.1, θ.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The memory of Mamba-2:** the first tap of every channel becomes `1`. -/
theorem mamba2Core_strict (hc : 0 < c) {grp : H → G} : (mamba2Core n c K V grp).Strict
    ((Entries.prod (.oneRow (id : Chan G H K V → Chan G H K V)) .none).comap
      (mamba2Split n c d K V grp).toLinearMap) := by
  have h1 := (reducibleBy_taps (d := d) hc (Chan G H K V)).extend
    (E' := Matrix (Fin d) (Chan G H K V ⊕ H) ℝ
      × ((Chan G H K V → ℝ) × (H → ℝ) × (H → ℝ) × (H → ℝ)))
    (Q := fun B x x' => ∀ v : Matrix (Fin n) (Fin d) ℝ, (mamba2Core n c K V grp).val
      ((mamba2Split n c d K V grp).symm x) (v * B)
        = (mamba2Core n c K V grp).val ((mamba2Split n c d K V grp).symm x') v)
    fun B x x' h => by
      obtain ⟨a, h3, rfl⟩ := h
      refine ⟨(scaleCols a (B * x.2.1), x.2.2), fun v => ?_⟩
      exact (Core.val_mul (mamba2Core n c K V grp) (x.2.1, (x.1, x.2.2)) v B).trans
        (mamba2Core_scaleChannels h3 (B * x.2.1, (x.1, x.2.2)) v).symm
  refine (h1.comap (mamba2Split n c d K V grp)).mono fun B θ θ' h2 v => ?_
  have h3 := h2 v
  rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h3

end Channels

/-! #### Mamba-3 and softmax attention with an output gate -/

section Rotated

variable {n H : ℕ} {R U V : Type} [Fintype R] [Fintype U] [Fintype V] [DecidableEq R]
  [DecidableEq U] [DecidableEq V]

/-- **One channel for every rotated pair, and every other channel.** -/
def rep : R ⊕ U → RotChan R U := Sum.map (fun m => (m, 0)) id

/-- The channel that stands for the channel `l`: the first one of its pair, or `l` itself. -/
private def repOf : RotChan R U → RotChan R U := Sum.map (fun x => (x.1, 0)) id

omit [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U] in
/-- The channels `rep a` stand for themselves. -/
private theorem repOf_rep (a : R ⊕ U) : repOf (rep a) = rep a := by cases a <;> rfl

omit [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U] in
/-- Gains divided by the gain of the channel that stands for each of them. -/
private theorem gain_rep {γ : RotChan R U → ℝ} (h : ∀ l, γ l ≠ 0) (a : R ⊕ U) :
    (γ (repOf (rep a)))⁻¹ * γ (rep a) = 1 := by
  rw [repOf_rep]
  exact inv_mul_cancel₀ (h _)

omit [DecidableEq R] [DecidableEq U] in
/-- No gain is zero if their product is not. -/
private theorem prod_gains_ne {γ : RotChan R U → ℝ} (h : ∏ l, γ l ≠ 0) (l : RotChan R U) :
    γ l ≠ 0 := Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l)

/-- A product of coordinates of the weights is analytic. -/
private theorem analytic_prod_coord {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι] (l : ι → E →L[ℝ] ℝ) :
    AnalyticOnNhd ℝ (fun x : P × E => ∏ i, l i x.2) Set.univ :=
  Finset.analyticOnNhd_fun_prod _ fun i _ =>
    ((l i).comp (ContinuousLinearMap.snd ℝ P E)).analyticOnNhd _

/-- **The entries of Mamba-3 that the maps (iv) fix:** "the number `δ` of one head", the first one,
"and one gain `γ^K` for every rotated pair and every other channel" are `1`. -/
def mamba3GainEntries (H : ℕ) (R U : Type) [Fintype R] [Fintype U] :
    Entries (Mamba3Params (Fin H) R U) :=
  .prod .none (.prod (.row (rep : R ⊕ U → RotChan R U) fun _ => 1) (.prod .none (.prod .none
    (.prod .none (.row (I := {h : Fin H // (h : ℕ) = 0}) (fun h => h.1) fun _ => 1)))))

omit [DecidableEq R] [DecidableEq U] in
/-- **Proposition 2 (iv), the reduction.** -/
theorem reducibleBy_mamba3Gains (hH : 0 < H) : ReducibleBy (d := d) (mamba3GainEntries H R U)
    fun _ e e' => ∃ (a : RotChan R U → ℝ) (c : ℝ), (∀ l, a l ≠ 0) ∧
      (∀ m, a (.inl (m, 0)) = a (.inl (m, 1))) ∧ c ≠ 0 ∧ e' = scaleE a c e := by
  refine ⟨fun _ e => (∏ l, e.2.1 l) * e.2.2.2.2.2 ⟨0, hH⟩, ?_, ⟨1, ?_⟩, fun A e he S _ => ?_⟩
  · have h1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × Mamba3Params (Fin H) R U =>
        ∏ l, x.2.2.1 l) Set.univ := by
      refine Finset.analyticOnNhd_fun_prod _ fun l _ => ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RotChan R U => ℝ) l).analyticOnNhd
        _).comp (analyticOnNhd_fst.comp (analyticOnNhd_snd.comp analyticOnNhd_snd
          (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
    have h2 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × Mamba3Params (Fin H) R U =>
        x.2.2.2.2.2.2 ⟨0, hH⟩) Set.univ := by
      have h3 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × Mamba3Params (Fin H) R U =>
          x.2.2.2.2.2.2) Set.univ :=
        analyticOnNhd_snd.comp (analyticOnNhd_snd.comp (analyticOnNhd_snd.comp
          (analyticOnNhd_snd.comp (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))
            (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _))
              (Set.mapsTo_univ _ _)
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H => ℝ) ⟨0, hH⟩).analyticOnNhd
        _).comp h3 (Set.mapsTo_univ _ _)
    exact h1.mul h2
  · show (∏ l : RotChan R U, (1 : ℝ)) * 1 ≠ 0
    simp
  · have h1 := prod_gains_ne (left_ne_zero_of_mul he)
    have h2 : e.2.2.2.2.2 ⟨0, hH⟩ ≠ 0 := right_ne_zero_of_mul he
    refine ⟨scaleE (fun l => (e.2.1 (repOf l))⁻¹) (e.2.2.2.2.2 ⟨0, hH⟩)⁻¹ e, ?_,
      fun l => (e.2.1 (repOf l))⁻¹, _, fun l => inv_ne_zero (h1 _), fun m => rfl, inv_ne_zero h2,
        rfl⟩
    refine Entries.fixed_prod.2 ⟨Entries.fixed_none _, Entries.fixed_prod.2 ⟨gain_rep h1,
      Entries.fixed_prod.2 ⟨Entries.fixed_none _, Entries.fixed_prod.2 ⟨Entries.fixed_none _,
        Entries.fixed_prod.2 ⟨Entries.fixed_none _, fun h => ?_⟩⟩⟩⟩⟩
    show (e.2.2.2.2.2 ⟨0, hH⟩)⁻¹ * e.2.2.2.2.2 h.1 = 1
    rw [show h.1 = ⟨0, hH⟩ from Fin.ext h.2]
    exact inv_mul_cancel₀ h2

/-- **The memory of Mamba-3, before an output normalization:** the maps (iv). -/
theorem mamba3Core_strict (hH : 0 < H) {εq εk : ℝ} :
    (mamba3Core n (Fin H) R U V εq εk).Strict (d := d) (.prod .none (mamba3GainEntries H R U)) := by
  have h1 := (reducibleBy_mamba3Gains (d := d) (R := R) (U := U) hH).extend
    (E := Mamba3Params (Fin H) R U) (E' := Matrix (Fin d) (Mamba3Col (Fin H) R U V) ℝ)
    (Q := fun B x x' => ∀ v : Matrix (Fin n) (Fin d) ℝ,
      (mamba3Core n (Fin H) R U V εq εk).val (x.2, x.1) (v * B)
        = (mamba3Core n (Fin H) R U V εq εk).val (x'.2, x'.1) v) fun B x x' h => by
    obtain ⟨a, c, h2, h3, h4, rfl⟩ := h
    refine ⟨scaleV (fun _ _ => c⁻¹) (B * x.2), fun v => ?_⟩
    exact (Core.val_mul (mamba3Core n (Fin H) R U V εq εk) (x.2, x.1) v B).trans
      (mamba3Core_scaleGains h2 h3 h4 (B * x.2, x.1) v).symm
  refine (h1.comap (LinearEquiv.prodComm ℝ (Matrix (Fin d) (Mamba3Col (Fin H) R U V) ℝ)
    (Mamba3Params (Fin H) R U))).of_fixed fun θ hθ => ?_
  obtain ⟨h2, -⟩ := Entries.fixed_prod.1 (Entries.fixed_comap.1 hθ)
  exact Entries.fixed_prod.2 ⟨Entries.fixed_none _, h2⟩

/-- **The memory of Mamba-3 without output normalization:** the maps (iv), and (ii) for the columns
of `W_V`, whose first entries become `1`. -/
theorem mamba3Core_scaled (hd : 0 < d) (hH : 0 < H) {εq εk : ℝ} :
    (mamba3Core n (Fin H) R U V εq εk).Scaled (d := d)
      (.prod (.oneRow fun hj : Fin H × V => .v hj.1 hj.2) (mamba3GainEntries H R U)) := by
  refine ((reducibleBy_columns hd (n := Mamba3Col (Fin H) R U V)
    fun hj : Fin H × V => .v hj.1 hj.2).prod (reducibleBy_mamba3Gains hH)).mono ?_
  rintro B θ θ' ⟨⟨b, h1, h2, h3⟩, a, c, h4, h5, h6, h7⟩
  -- the new columns
  have h8 : θ'.1 = scaleV (fun h j => b (h, j)) (B * θ.1) := by
    ext i k
    cases k
    case v h j => exact h2 i (h, j)
    all_goals exact h3 i _ fun _ => nofun
  refine ⟨fun hj => (c * b hj)⁻¹, fun hj => inv_ne_zero (mul_ne_zero h6 (h1 hj)),
    fun v t hj => ?_⟩
  have h9 : (mamba3Core n (Fin H) R U V εq εk).val θ' v t hj
      = c * b hj * (mamba3Core n (Fin H) R U V εq εk).val (B * θ.1, θ.2) v t hj := by
    have h10 := congrArg (fun Z => (mamba3Core n (Fin H) R U V εq εk).p Z (scaleE a c θ.2) t hj)
      (mul_scaleV v (fun h j => b (h, j)) (B * θ.1))
    refine Eq.trans ?_ (h10.trans (mamba3Core_p_scaled h4 h5 t hj.1 hj.2))
    show (mamba3Core n (Fin H) R U V εq εk).p (v * θ'.1) θ'.2 t hj = _
    rw [h8, h7]
  rw [h9, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero h6 (h1 hj)), one_mul]
  exact congrFun (congrFun (Core.val_mul (mamba3Core n (Fin H) R U V εq εk) θ v B) t) hj

variable {G H' : Type} [Fintype G] [Fintype H']

/-- **Softmax attention with an output gate:** the first entries of the columns of `W_V` become `1`,
and one gain `γ^K` for every rotated pair and every other channel. The weights are `(W, (γ^Q,
γ^K))`. -/
theorem softmaxCore_scaled (hd : 0 < d) {grp : H' → G} {ϑ : R → ℝ} {εq : H' → ℝ} {εk : G → ℝ} :
    (softmaxCore n R U V grp ϑ εq εk).Scaled (d := d)
      (.prod (.oneRow fun gj : G × V => .v gj.1 gj.2)
        (.prod .none (.row (rep : R ⊕ U → RotChan R U) fun _ => 1))) := by
  -- the gains
  have h0 : ReducibleBy (d := d) (E := (RotChan R U → ℝ) × (RotChan R U → ℝ))
      (.prod .none (.row (rep : R ⊕ U → RotChan R U) fun _ => 1)) fun _ e e' =>
        ∃ a : RotChan R U → ℝ, (∀ l, a l ≠ 0) ∧ (∀ m, a (.inl (m, 0)) = a (.inl (m, 1))) ∧
          e' = (fun l => e.1 l / a l, fun l => a l * e.2 l) := by
    refine ⟨fun _ e => ∏ l, e.2 l, ?_, ⟨1, by simp⟩, fun A e he S _ => ?_⟩
    · exact analytic_prod_coord fun l => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : RotChan R U => ℝ) l).comp
          (ContinuousLinearMap.snd ℝ (RotChan R U → ℝ) (RotChan R U → ℝ))
    · have h1 := prod_gains_ne he
      refine ⟨(fun l => e.1 l / (e.2 (repOf l))⁻¹, fun l => (e.2 (repOf l))⁻¹ * e.2 l), ?_,
        fun l => (e.2 (repOf l))⁻¹, fun l => inv_ne_zero (h1 _), fun m => rfl, rfl⟩
      exact Entries.fixed_prod.2 ⟨Entries.fixed_none _, gain_rep h1⟩
  refine ((reducibleBy_columns hd (n := SoftmaxCol G H' (RotChan R U) V)
    fun gj : G × V => .v gj.1 gj.2).prod h0).mono ?_
  rintro B θ θ' ⟨⟨b, h1, h2, h3⟩, a, h4, h5, h6⟩
  -- the new columns
  have h7 : θ'.1 = scaleValues (fun g j => b (g, j)) (B * θ.1) := by
    ext i k
    cases k
    case v g j => exact h2 i (g, j)
    all_goals exact h3 i _ fun _ => nofun
  refine ⟨fun hj => (b (grp hj.1, hj.2))⁻¹, fun hj => inv_ne_zero (h1 _), fun v t hj => ?_⟩
  have h8 : (softmaxCore n R U V grp ϑ εq εk).val θ' v t hj = b (grp hj.1, hj.2)
      * (softmaxCore n R U V grp ϑ εq εk).val (B * θ.1, θ.2) v t hj := by
    have h9 : θ' = (scaleValues (fun g j => b (g, j)) (B * θ.1),
      (fun l => θ.2.1 l / a l, fun l => a l * θ.2.2 l)) := Prod.ext h7 h6
    rw [h9]
    refine (softmaxCore_scaleValues (fun g j => b (g, j)) (B * θ.1,
      (fun l => θ.2.1 l / a l, fun l => a l * θ.2.2 l)) v t hj).trans ?_
    exact congrArg (b (grp hj.1, hj.2) * ·) (congrFun (congrFun
      (softmaxCore_scaleGains h4 h5 (B * θ.1, θ.2) v) t) hj)
  rw [h8, ← mul_assoc, inv_mul_cancel₀ (h1 _), one_mul]
  exact congrFun (congrFun (Core.val_mul (softmaxCore n R U V grp ϑ εq εk) θ v B) t) hj

end Rotated

end LinearHybrid
