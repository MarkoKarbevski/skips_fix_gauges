import SkipsLean.EqualRows.FreeUnits
import SkipsLean.Generic.Params

/-!
# The conditions on the reads of an MLP block hold for almost all reads

Paper (extended abstract), Appendix C.3, the proof of the lemma "Free variables": "For an MLP layer
it is, token by token, a rational relation between the columns `c_j`, or a rational combination of
the matrices `c_j c_j^⊤` that is zero or, in the case (0), a multiple of `I`, and for almost all
`c_j` there is none." These are the hypotheses `hc` of `freeFamily_tanh`, `freeFamily_sigmoid` and
`freeFamily_gauss` (`EqualRows/FreeUnits.lean`).
-/

namespace Skips

open Matrix MeasureTheory

variable {d hid : Type*} [Fintype d] [DecidableEq d] [Fintype hid]

omit [DecidableEq d] in
/-- Helper: an analytic function of the read that is not zero is nonzero at almost every read. -/
private theorem ae_ne_zero_gnu {f : (d → hid → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ c, f c ≠ 0) : ∀ᵐ c : d → hid → ℝ, f c ≠ 0 := by
  have h1 : (volume : Measure (d → hid → ℝ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure fun _ : d => (volume : Measure (hid → ℝ))
  rw [ae_iff]
  simpa only [not_not] using measure_zeroSet_of_analytic volume hf hne

omit [DecidableEq d] in
/-- Helper: the entries of the read are analytic functions of the read. -/
private theorem analyticOnNhd_entry_gnu (i : d) (j : hid) :
    AnalyticOnNhd ℝ (fun c : d → hid → ℝ => c i j) Set.univ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : hid => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => hid → ℝ) i)).analyticOnNhd _

omit [DecidableEq d] in
/-- **For almost all reads no rational relation holds between the columns.** -/
theorem ae_linearIndependent_columns (hd : 1 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, LinearIndependent ℚ fun j : hid => fun i : d => c i j := by
  classical
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- countably many relations `κ ≠ 0`, each a linear condition on the row `i₀` of the read
  have h : ∀ᵐ c : d → hid → ℝ, ∀ κ : hid → ℚ, κ ≠ 0 → ∑ j, (κ j : ℝ) * c i₀ j ≠ 0 := by
    refine ae_all_iff.2 fun κ => ?_
    by_cases hκ : κ = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hκ h
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hκ
    refine (ae_ne_zero_gnu (f := fun c : d → hid → ℝ => ∑ j, (κ j : ℝ) * c i₀ j)
      (Finset.analyticOnNhd_fun_sum _ fun j _ =>
        analyticOnNhd_const.mul (analyticOnNhd_entry_gnu i₀ j))
      ⟨fun _ j => if j = j₀ then 1 else 0, ?_⟩).mono fun _ h _ => h
    simpa using hj₀
  filter_upwards [h] with c hc
  rw [Fintype.linearIndependent_iff]
  intro κ hκ
  by_contra hne
  refine hc κ (fun h0 => hne fun j => congrFun h0 j) ?_
  have h1 := congrFun hκ i₀
  simpa only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, Pi.zero_apply] using h1

/-- **For almost all reads no rational combination of the matrices `c_j c_j^⊤`, other than `0`, is a
multiple of the identity matrix.** -/
theorem ae_no_combination_vecMulVec (hd : 2 ≤ Fintype.card d) :
    ∀ᵐ c : d → hid → ℝ, ∀ κ : hid → ℚ, (∃ x : ℝ, ∑ j, (κ j : ℝ) •
      Matrix.vecMulVec (fun i => c i j) (fun i => c i j) = x • (1 : Matrix d d ℝ)) → κ = 0 := by
  classical
  obtain ⟨i₁, i₂, h12⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  -- the entry `(i₁, i₂)` of the combination is zero, since it is off the diagonal
  have h : ∀ᵐ c : d → hid → ℝ, ∀ κ : hid → ℚ, κ ≠ 0 →
      ∑ j, (κ j : ℝ) * (c i₁ j * c i₂ j) ≠ 0 := by
    refine ae_all_iff.2 fun κ => ?_
    by_cases hκ : κ = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hκ h
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hκ
    refine (ae_ne_zero_gnu (f := fun c : d → hid → ℝ => ∑ j, (κ j : ℝ) * (c i₁ j * c i₂ j))
      (Finset.analyticOnNhd_fun_sum _ fun j _ => analyticOnNhd_const.mul
        ((analyticOnNhd_entry_gnu i₁ j).mul (analyticOnNhd_entry_gnu i₂ j)))
      ⟨fun _ j => if j = j₀ then 1 else 0, ?_⟩).mono fun _ h _ => h
    simpa using hj₀
  filter_upwards [h] with c hc κ ⟨x, hx⟩
  by_contra hne
  refine hc κ hne ?_
  have h1 := congrFun (congrFun hx i₁) i₂
  simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Matrix.one_apply_ne h12, mul_zero] using h1

end Skips
