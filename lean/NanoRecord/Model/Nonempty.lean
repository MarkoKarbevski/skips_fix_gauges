import NanoRecord.Model.Differentiable

/-!
# Step 10: the set `U_Z` is not empty

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, Step 10,
the paragraph "The set `U_Z` is not empty": "Let all rows of `E` be the same nonzero row, and let
`λ_s`, `B_pre`, `b_pre`, `E^(1)`, and all `p_a^ℓ` and `p_m^ℓ` be zero. Let all `r_a^ℓ` and
`r_m^ℓ` be `1`. Then the stream is the same nonzero row for all sequences, all tokens and all
states up to `c³`. So the layers 1 and 3 read one nonzero row `n`, and
`v_{t,i} = s_0^ℓ n W_{V,i}^ℓ` in both layers. With `s_0^ℓ = 1` we can choose `W_{V,i}^ℓ` such
that `n W_{V,i}^ℓ` has norm `1`. This `θ` lies in `U_Z`."

* `exists_valuesAbove`: for `ε > 0` and finitely many sequences `z_k` there is a `θ` at which
  every value of the layers 1 and 3 has `‖v‖² > 10⁻⁸` on all `z_k`.
* `measure_valuesAbove_pos`: so these `θ` form a set of positive measure, for every additive
  Haar measure on the space of the parameters (with `isOpen_valuesAbove`,
  `Model/Differentiable.lean`). The statement of `ae_rank_jacobian_le` (`Model/Bound.lean`) is
  therefore about a set of weights that is not a set of measure zero.
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F] [Fintype cs] [Fintype cg]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The streams at the `θ` of the construction -/

section Construction

omit [DecidableEq P] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F]
  [Fintype cs] [Fintype cg]

/-- The conditions of the construction, without those on the values: all rows of `E` are the row
of ones; `λ_s`, `B_pre`, `b_pre`, `E^(1)` and all `p_a^ℓ`, `p_m^ℓ` are zero; all `r_a^ℓ`, `r_m^ℓ`
are one. -/
private structure Flat (θ : Params P pl hid V NB F cs cg) : Prop where
  E : ∀ v, θ.E v = 1
  lamS : θ.lamS = 0
  Bpre : θ.Bpre = 0
  bpre : θ.bpre = 0
  Ev1 : θ.Ev1 = 0
  pa : ∀ ℓ, θ.pa ℓ = 0
  pm : ∀ ℓ, θ.pm ℓ = 0
  ra : ∀ ℓ, θ.ra ℓ = 1
  rm : ∀ ℓ, θ.rm ℓ = 1

/-- RMSNorm, applied twice to the row of ones, gives a positive multiple of the row of ones. -/
private lemma exists_rmsRow_one (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ Skips.rmsRow ε (Skips.rmsRow ε (1 : ι → ℝ)) = b • (1 : ι → ℝ) := by
  have hpos : ∀ v : ι → ℝ,
      0 < (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card ι : ℝ) + ε))⁻¹ := by
    intro v
    have h1 : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
    have h2 : 0 ≤ (v ⬝ᵥ v) / (Fintype.card ι : ℝ) := div_nonneg h1 (Nat.cast_nonneg _)
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  refine ⟨_, mul_pos (hpos (Skips.rmsRow ε (1 : ι → ℝ))) (hpos (1 : ι → ℝ)), ?_⟩
  rw [mul_smul]
  rfl

variable {n : ℕ} {c : Consts n P pl V NB cs cg} {θ : Params P pl hid V NB F cs cg}
  {z : Fin n → V}

private lemma mlpStep_id [Fintype hid] (j : Fin 11) (x : Stream n P pl) :
    mlpStep c θ j 1 0 x = x := by
  funext t
  simp only [mlpStep, one_smul, zero_smul, add_zero]

private lemma attnPaired_zero [DecidableEq pl]
    (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)) (nr : Stream n P pl)
    (aux : Fin n → Head P → Wide pl → ℝ) (t : Fin n) : attnPaired c a 0 nr aux t = 0 := by
  simp only [attnPaired, AttnParams.out, zero_smul]

private lemma attnNarrow_zero [DecidableEq pl]
    (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) (nr : Stream n P pl)
    (aux : Fin n → Head P → Rot pl → ℝ) (α : Option (Fin n → Head P → ℝ)) (t : Fin n) :
    attnNarrow c a 0 nr aux α t = 0 := by
  simp only [attnNarrow, AttnParams.out, zero_smul]

private lemma flat_x0 [Fintype cs] (h : Flat θ) (t : Fin n) :
    x0 c θ z t = Skips.rmsRow c.ε 1 := by
  simp only [x0, h.E, h.lamS, zero_mul, zero_smul, add_zero, ite_self]

variable [Fintype cs] [Fintype F]

private lemma flat_gpre (h : Flat θ) (t : Fin n) (o : OutPre P) : gpre c θ z t o = 0 := by
  simp only [gpre, h.Bpre, h.bpre, Matrix.vecMul_zero, add_zero, smul_zero, Pi.zero_apply]

variable [DecidableEq pl] [Fintype hid]

private lemma flat_h0 (h : Flat θ) : h0 c θ z = fun _ => Skips.rmsRow c.ε 1 := by
  rw [h0, h.rm, h.pm, mlpStep_id]
  funext t
  simp only [hbar0, c0, h.ra, h.pa, mul_zero, attnPaired_zero, flat_gpre h, zero_smul, one_smul,
    add_zero, flat_x0 h]

variable [Fintype cg]

private lemma flat_h1 (h : Flat θ) : h1 c θ z = fun _ => Skips.rmsRow c.ε 1 := by
  rw [h1, h.rm, h.pm, mlpStep_id]
  funext t
  simp only [hbar1, h.ra, h.pa, mul_zero, attnNarrow_zero, flat_gpre h, zero_smul, one_smul,
    add_zero, flat_h0 h]

private lemma flat_h2 (h : Flat θ) : h2 c θ z = fun _ => Skips.rmsRow c.ε 1 := by
  rw [h2, h.rm, h.pm, mlpStep_id]
  funext t
  simp only [hbar2, h.ra, h.pa, mul_zero, attnPaired_zero, flat_gpre h, zero_smul, one_smul,
    add_zero, flat_h1 h]

/-- The values of a layer with `s₀ = 1`, all entries of `W_V` equal to `M` and no `aux`, that
reads the row `b (1, …, 1)`: their squared norm is above `10⁻⁸` if `b M ≥ 1`. -/
private lemma above_val {ch hd q v : Type*} [Fintype ch] [Nonempty ch] [Fintype v] [Nonempty v]
    {a : AttnParams ch hd q v} {M b : ℝ} (hs : a.s0 = 1) (hW : ∀ i r s, a.WV i r s = M)
    (hb : 1 ≤ b * M) {nr : Fin n → ch → ℝ} {aux : Fin n → hd → v → ℝ} {t : Fin n} {i : hd}
    (hnr : nr t = b • (1 : ch → ℝ)) (haux : aux t i = 0) :
    (1e-8 : ℝ) < a.val nr aux t i ⬝ᵥ a.val nr aux t i := by
  have hval : ∀ s, a.val nr aux t i s = (Fintype.card ch : ℝ) * (b * M) := by
    intro s
    simp only [AttnParams.val, hs, hnr, haux, one_smul, add_zero, Matrix.vecMul, dotProduct, hW,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hc : (1 : ℝ) ≤ Fintype.card ch := by exact_mod_cast Fintype.card_pos (α := ch)
  have hv : (1 : ℝ) ≤ Fintype.card v := by exact_mod_cast Fintype.card_pos (α := v)
  have h1 : (1 : ℝ) ≤ (Fintype.card ch : ℝ) * (b * M) := one_le_mul_of_one_le_of_one_le hc hb
  simp only [dotProduct, hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 := one_le_mul_of_one_le_of_one_le hv (one_le_mul_of_one_le_of_one_le h1 h1)
  exact lt_of_lt_of_le (by norm_num) h2

end Construction

omit [DecidableEq P] [Fintype V] [Fintype NB] in
/-- **Step 10, "The set `U_Z` is not empty".** Let `ε > 0`, and let the rotation have a plane.
For finitely many sequences `z_k` there is a `θ` at which every value of the layers 1 and 3 has
`‖v‖² > 10⁻⁸` on all `z_k`. -/
theorem exists_valuesAbove [Nonempty pl] {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (c : ∀ k, Consts (n k) P pl V NB cs cg) (hε : ∀ k, 0 < (c k).ε)
    (z : ∀ k, Fin (n k) → V) :
    ∃ θ : Params P pl hid V NB F cs cg,
      ∀ k, ValuesAbove1 (c k) θ (z k) ∧ ValuesAbove3 (c k) θ (z k) := by
  choose b hb hbr using fun k => exists_rmsRow_one (Chan P pl) (hε k)
  -- one `M` for all `k`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k, 1 ≤ b k * M := by
    refine ⟨∑ k, (b k)⁻¹, fun k => ?_⟩
    have h1 : (b k)⁻¹ ≤ ∑ k, (b k)⁻¹ :=
      Finset.single_le_sum (f := fun k => (b k)⁻¹) (fun j _ => (inv_pos.mpr (hb j)).le)
        (Finset.mem_univ k)
    calc (1 : ℝ) = b k * (b k)⁻¹ := (mul_inv_cancel₀ (hb k).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hb k).le
  let θ : Params P pl hid V NB F cs cg :=
    { (0 : Params P pl hid V NB F cs cg) with
      E := fun _ => 1
      ra := fun _ => 1
      rm := fun _ => 1
      a1 := { (0 : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) with
        WV := fun _ _ _ => M
        s0 := 1 }
      a3 := { (0 : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) with
        WV := fun _ _ _ => M
        s0 := 1 } }
  have h : Flat θ := ⟨fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩
  refine ⟨θ, fun k => ⟨fun t i => ?_, fun t i => ?_⟩⟩
  · have : Nonempty (Chan P pl) := ⟨(i, (0, (Classical.arbitrary pl, 0)))⟩
    refine above_val (b := b k) rfl (fun _ _ _ => rfl) (hM k) ?_ ?_
    · rw [flat_h0 h]
      exact hbr k
    · funext s
      simp only [auxNarrow, gatedVE, rowsOf, h.Ev1, Pi.zero_apply, mul_zero]
  · have : Nonempty (Chan P pl) := ⟨(i, (0, (Classical.arbitrary pl, 0)))⟩
    refine above_val (b := b k) rfl (fun _ _ _ => rfl) (hM k) ?_ rfl
    rw [flat_h2 h]
    exact hbr k

omit [DecidableEq P] [Fintype V] [Fintype NB] in
/-- **Step 10: the set `U_Z` has positive measure.** Let `ε > 0`, let the activation of the
small nets be differentiable, and let the rotation have a plane. For finitely many sequences
`z_k`, the `θ = e x` at which every value of the layers 1 and 3 has `‖v‖² > 10⁻⁸` on all `z_k`
form a set of positive measure, for every additive Haar measure on `E`. -/
theorem measure_valuesAbove_pos [Nonempty pl] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg) (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (c : ∀ k, Consts (n k) P pl V NB cs cg)
    (hε : ∀ k, 0 < (c k).ε) (hact : ∀ k, Differentiable ℝ (c k).act)
    (z : ∀ k, Fin (n k) → V) :
    0 < μ {x : E | ∀ k, ValuesAbove1 (c k) (e x) (z k) ∧ ValuesAbove3 (c k) (e x) (z k)} := by
  obtain ⟨θ, hθ⟩ := exists_valuesAbove (hid := hid) (F := F) c hε z
  refine (isOpen_valuesAbove e c hε hact z).measure_pos μ ⟨e.symm θ, ?_⟩
  simpa using hθ

end NanoRecord
