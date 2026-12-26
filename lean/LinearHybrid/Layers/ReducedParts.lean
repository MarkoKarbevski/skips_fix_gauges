import LinearHybrid.General.Reducible
import LinearHybrid.Layers.Moves

/-!
# The exact reduction of the parts of a layer

Paper, Proposition 2: "For almost all weights, (i) can make the first tap of every channel equal to
`1`, (ii) every `γ_j` or the first entry of every column of `W_V`, (iii) the first `r` rows of every
`W↓` the identity, (iv) the number `δ` of one head and one gain `γ^K` for every rotated pair and
every other channel equal to `1`, and (v) every number `a`."

The entries that get fixed values are described by `Entries`, and the statements are of the form
`ReducibleBy` (`General/Reducible.lean`): they also contain a change of basis of the hidden states,
which multiplies all reads by a matrix `B`. The relation in each of them is the map itself. The
reductions of whole layers are in `LinearHybrid/Layers/Reduced.lean`.

* `reducibleBy_ones`: numbers that become `1`, such as the output gains and the numbers `a`.
* `reducibleBy_taps`: the first taps. `reducibleBy_identity`: the first rows of `W↓`.
* `reducibleBy_columns`: the first entries of some columns.
* `reducibleBy_mamba3Gains`, `reducibleBy_softmaxGains`: the gains `γ^K`, and `δ` in Mamba-3.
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

/-! ### Mamba-3 and softmax attention with an output gate -/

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

omit [DecidableEq R] [DecidableEq U] in
/-- **The gains of softmax attention with an output gate:** one gain `γ^K` for every rotated pair
and every other channel becomes `1`. The gains are `(γ^Q, γ^K)`. -/
theorem reducibleBy_softmaxGains :
    ReducibleBy (d := d) (E := (RotChan R U → ℝ) × (RotChan R U → ℝ))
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

end Rotated

end LinearHybrid
