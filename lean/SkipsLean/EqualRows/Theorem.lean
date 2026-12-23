import SkipsLean.EqualRows.Step
import SkipsLean.EqualRows.Rank
import SkipsLean.EqualRows.DataAttention
import SkipsLean.EqualRows.DataMlp
import SkipsLean.EqualRows.DataGated
import SkipsLean.DepthMixed.Theorem
import SkipsLean.Dimension.UpperBoundSymmetriesRMSNormZero

/-!
# Skipless transformers attain the bound without normalization, and for `ε = 0`

The equality in Theorem 5.2 of the dimension paper (Theorem 5 of the extended abstract) for networks
of attention blocks and MLP blocks in any number and any order, without normalization and under
pre-RMSNorm with `ε = 0`; `DepthMixed/Theorem.lean` has the case `ε > 0`. The MLP blocks are all
`tanh`, all GELU, all SwiGLU or all GeGLU blocks, or are absent. The attention blocks have any
number of heads, of width at most `d` and of total width at least `d`; every token sees itself and
some token sees another one. The dimension is `P - (L + 1) g - 2 ∑ H d_h²`, minus the number of
hidden units if the MLP blocks are gated, with `g = d²` without normalization and
`g = d (d - 1) / 2 + 1` for `ε = 0`. The identity skips raise it by exactly `L g`: stated here without
normalization, and for `ε = 0` in `ResidualZero/Attention.lean`.

For `ε = 0`, `fd` is `funDim` of Lean's total network. The same value is attained on batches of
inputs at which no hidden state has a zero row (the theorems `exists_ae_exists_batch_…`), so it is
also the functional dimension that the paper takes over such inputs.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees]

/-! ### The blocks keep equal rows -/

omit [Fintype d] [DecidableEq d] in
/-- Helper: the attention weights of a token that sees itself add up to `1`. -/
private theorem sum_attnWeights_eqt (hrefl : ∀ t, sees t t) (Z : Matrix T T ℝ) (t : T) :
    ∑ s, attnWeights sees Z t s = 1 := by
  have hpos : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    refine Finset.sum_pos' (fun s _ => ?_) ⟨t, Finset.mem_univ t, ?_⟩
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · rw [ite_eq_left (hrefl t)]
      exact Real.exp_pos _
  have h : ∀ s, attnWeights sees Z t s
      = (if sees t s then Real.exp (Z t s) else 0)
        / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    intro s
    simp only [attnWeights, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [zero_div]
  simp only [h]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- Helper: the two coordinates `i ≠ j` of a vector, as a linear map onto `ℝ²`. -/
private def twoCoords_eqt {ι : Type} (i j : ι) : (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![LinearMap.proj i, LinearMap.proj j]

private theorem twoCoords_surjective_eqt {ι : Type} {i j : ι} (hij : i ≠ j) :
    Function.Surjective (twoCoords_eqt i j) := by
  classical
  intro y
  refine ⟨fun k => if k = i then y 0 else y 1, ?_⟩
  funext m
  fin_cases m
  · simp [twoCoords_eqt]
  · simp [twoCoords_eqt, hij.symm]

private theorem twoCoords_eq_zero_eqt {ι : Type} {i j : ι} {a : ι → ℝ} (hi : a i = 0)
    (hj : a j = 0) : twoCoords_eqt i j a = 0 := by
  funext m
  fin_cases m
  · simpa [twoCoords_eqt] using hi
  · simpa [twoCoords_eqt] using hj

omit [DecidableEq d] in
/-- Networks of attention blocks and MLP blocks keep equal rows, if `σ` vanishes only at `0`. -/
theorem keepsEqualRows_attentionMlp {σ : ℝ → ℝ} (hσ : ∀ z, σ z = 0 → z = 0)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (ℓ : Fin L) :
    KeepsEqualRows (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) ℓ := by
  refine ⟨fun a => Sum.elim (fun p => a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))))
    (fun j => σ (a (Sum.inr j))), fun a => ?_, ?_⟩
  · -- the weights of a token add up to `1`
    ext t p
    rcases p with p | j
    · show ∑ s, attnWeights sees _ t s * a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))) = _
      rw [← Finset.sum_mul, sum_attnWeights_eqt hrefl, one_mul]
      rfl
    · rfl
  · rcases hk.kind ℓ with ⟨-, h⟩ | ⟨-, h⟩
    · have h2 : 1 < Fintype.card (H ℓ × dh ℓ) := by rw [Fintype.card_prod]; omega
      obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 h2
      refine ⟨1, fun _ => twoCoords_eqt (Sum.inl (p.1, Sum.inr (Sum.inr p.2)))
        (Sum.inl (q.1, Sum.inr (Sum.inr q.2))), fun _ => twoCoords_surjective_eqt ?_,
        fun a ha => ⟨0, twoCoords_eq_zero_eqt (congrFun ha (Sum.inl p)) (congrFun ha (Sum.inl q))⟩⟩
      intro he
      simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at he
      exact hpq (Prod.ext he.1 he.2)
    · obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le hd h)
      exact ⟨1, fun _ => twoCoords_eqt (Sum.inr p) (Sum.inr q),
        fun _ => twoCoords_surjective_eqt (fun he => hpq (Sum.inr.inj he)),
        fun a ha => ⟨0, twoCoords_eq_zero_eqt (hσ _ (congrFun ha (Sum.inr p)))
          (hσ _ (congrFun ha (Sum.inr q)))⟩⟩

omit [DecidableEq d] in
/-- Networks of attention blocks and gated blocks keep equal rows, if `σ` vanishes only at `0`. -/
theorem keepsEqualRows_attentionGated {σ : ℝ → ℝ} (hσ : ∀ z, σ z = 0 → z = 0)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (ℓ : Fin L) :
    KeepsEqualRows (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) ℓ := by
  refine ⟨fun a => Sum.elim (fun p => a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))))
    (fun j => σ (a (Sum.inr (Sum.inl j))) * a (Sum.inr (Sum.inr j))), fun a => ?_, ?_⟩
  · ext t p
    rcases p with p | j
    · show ∑ s, attnWeights sees _ t s * a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))) = _
      rw [← Finset.sum_mul, sum_attnWeights_eqt hrefl, one_mul]
      rfl
    · rfl
  · rcases hk.kind ℓ with ⟨-, h⟩ | ⟨-, h⟩
    · have h2 : 1 < Fintype.card (H ℓ × dh ℓ) := by rw [Fintype.card_prod]; omega
      obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 h2
      refine ⟨1, fun _ => twoCoords_eqt (Sum.inl (p.1, Sum.inr (Sum.inr p.2)))
        (Sum.inl (q.1, Sum.inr (Sum.inr q.2))), fun _ => twoCoords_surjective_eqt ?_,
        fun a ha => ⟨0, twoCoords_eq_zero_eqt (congrFun ha (Sum.inl p)) (congrFun ha (Sum.inl q))⟩⟩
      intro he
      simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at he
      exact hpq (Prod.ext he.1 he.2)
    · -- each of two hidden units has a zero gate or a zero value: four pairs of coordinates
      obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le hd h)
      refine ⟨4, ![twoCoords_eqt (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)),
        twoCoords_eqt (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr q)),
        twoCoords_eqt (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inl q)),
        twoCoords_eqt (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr q))], fun i => ?_, fun a ha => ?_⟩
      · fin_cases i
        · exact twoCoords_surjective_eqt (by simpa using hpq)
        · exact twoCoords_surjective_eqt (by simp)
        · exact twoCoords_surjective_eqt (by simp)
        · exact twoCoords_surjective_eqt (by simpa using hpq)
      · have hp : σ (a (Sum.inr (Sum.inl p))) * a (Sum.inr (Sum.inr p)) = 0 :=
          congrFun ha (Sum.inr p)
        have hq : σ (a (Sum.inr (Sum.inl q))) * a (Sum.inr (Sum.inr q)) = 0 :=
          congrFun ha (Sum.inr q)
        rcases mul_eq_zero.1 hp with hp | hp <;> rcases mul_eq_zero.1 hq with hq | hq
        · exact ⟨0, twoCoords_eq_zero_eqt (hσ _ hp) (hσ _ hq)⟩
        · exact ⟨1, twoCoords_eq_zero_eqt (hσ _ hp) hq⟩
        · exact ⟨2, twoCoords_eq_zero_eqt hp (hσ _ hq)⟩
        · exact ⟨3, twoCoords_eq_zero_eqt hp hq⟩

private theorem tanh_zero_eqt (z : ℝ) (h : Real.tanh z = 0) : z = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h
  exact h.resolve_right (Real.cosh_pos z).ne'

private theorem gelu_zero_eqt (z : ℝ) (h : gelu z = 0) : z = 0 :=
  (mul_eq_zero.1 h).resolve_right (gaussCdf_pos z).ne'

private theorem silu_zero_eqt (z : ℝ) (h : silu z = 0) : z = 0 :=
  (div_eq_zero_iff.1 h).resolve_right (by positivity)

/-! ### A good parameter -/

private theorem exists_good_tanh_eqt (z : Bool) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ (θ : Params (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (chi0 z) H dh hid) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionMlp sees Real.tanh (chi0 z) H dh hid) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2))) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh (chi0 z) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (chi0 z) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  refine exists_goodAt_zero (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (chi0 z) H dh hid) z
    rfl hf hd hdOut (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)) fun k v' hv' O hO =>
      ?_
  show Nonempty (BlockData _ k z
    (symDim z d + (2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · exact nonempty_blockData_attention z sees hrefl t₁ t₂ h12 hs (H k) (dh k)
          (isAttentionBlock_sum _ k h0 h0) hd (hk.width_head k) hW v' hv' O hO
  · have hz : 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2)
        = 0 := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul, mul_zero]
    rw [hz, add_zero]
    exact nonempty_blockData_tanh z (hid k) (isMlpBlock_sum k h0) hd hW v' hv' O hO

private theorem exists_good_gelu_eqt (z : Bool) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ (θ : Params (Arch.attentionMlp (T := T) (d := d) sees gelu (chi0 z) H dh hid) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionMlp sees gelu (chi0 z) H dh hid) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2))) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu (chi0 z) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (chi0 z) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  refine exists_goodAt_zero (Arch.attentionMlp (T := T) (d := d) sees gelu (chi0 z) H dh hid) z
    rfl hf hd hdOut (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)) fun k v' hv' O hO =>
      ?_
  show Nonempty (BlockData _ k z
    (symDim z d + (2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · exact nonempty_blockData_attention z sees hrefl t₁ t₂ h12 hs (H k) (dh k)
          (isAttentionBlock_sum _ k h0 h0) hd (hk.width_head k) hW v' hv' O hO
  · have hz : 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2)
        = 0 := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul, mul_zero]
    rw [hz, add_zero]
    exact nonempty_blockData_gelu z (hid k) (isMlpBlock_sum k h0) hd hW v' hv' O hO

private theorem exists_good_swiglu_eqt (z : Bool) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ (θ : Params (Arch.attentionGated (T := T) (d := d) sees silu (chi0 z) H dh hid) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionGated sees silu (chi0 z) H dh hid) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) +
          Fintype.card (hid ℓ))) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu (chi0 z) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (chi0 z) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  refine exists_goodAt_zero (Arch.attentionGated (T := T) (d := d) sees silu (chi0 z) H dh hid) z
    rfl hf hd hdOut (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ))
      fun k v' hv' O hO => ?_
  show Nonempty (BlockData _ k z
    (symDim z d + (2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) + Fintype.card (hid k))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · have hz : 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) + Fintype.card (hid k)
        = 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) := by
      rw [Fintype.card_eq_zero (α := hid k), add_zero]
    rw [hz]
    exact nonempty_blockData_attention z sees hrefl t₁ t₂ h12 hs (H k) (dh k)
      (isAttentionBlock_sum _ k (isEmpty_sum.2 ⟨h0, h0⟩) h0) hd (hk.width_head k) hW v' hv' O hO
  · have hz : 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) + Fintype.card (hid k)
        = Fintype.card (hid k) := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul, mul_zero, zero_add]
    rw [hz]
    exact nonempty_blockData_swiglu z (hid k) (isGatedBlock_sum k h0) hd hW v' hv' O hO

private theorem exists_good_geglu_eqt (z : Bool) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ (θ : Params (Arch.attentionGated (T := T) (d := d) sees gelu (chi0 z) H dh hid) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionGated sees gelu (chi0 z) H dh hid) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) +
          Fintype.card (hid ℓ))) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu (chi0 z) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (chi0 z) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  refine exists_goodAt_zero (Arch.attentionGated (T := T) (d := d) sees gelu (chi0 z) H dh hid) z
    rfl hf hd hdOut (fun ℓ => 2 * (Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ))
      fun k v' hv' O hO => ?_
  show Nonempty (BlockData _ k z
    (symDim z d + (2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) + Fintype.card (hid k))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · have hz : 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) + Fintype.card (hid k)
        = 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) := by
      rw [Fintype.card_eq_zero (α := hid k), add_zero]
    rw [hz]
    exact nonempty_blockData_attention z sees hrefl t₁ t₂ h12 hs (H k) (dh k)
      (isAttentionBlock_sum _ k (isEmpty_sum.2 ⟨h0, h0⟩) h0) hd (hk.width_head k) hW v' hv' O hO
  · have hz : 2 * (Fintype.card (H k) * Fintype.card (dh k) ^ 2) + Fintype.card (hid k)
        = Fintype.card (hid k) := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul, mul_zero, zero_add]
    rw [hz]
    exact nonempty_blockData_geglu z (hid k) (isGatedBlock_sum k h0) hd hW v' hv' O hO

/-! ### Without normalization -/

/-- **Attention blocks and `tanh` blocks in any order, without normalization:** at almost every
parameter `fd = P - (L + 1) d² - 2 ∑ H d_h²`. -/
theorem ae_funDim_attention_tanh_skipless
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees Real.tanh id H dh hid) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_tanh_eqt (dIn := dIn) false hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt
    (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) rfl hf hd hdIn θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionMlp (sees := sees) (σ := Real.tanh) μ hdIn
    hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and GELU blocks in any order, without normalization:** at almost every
parameter `fd = P - (L + 1) d² - 2 ∑ H d_h²`. -/
theorem ae_funDim_attention_gelu_skipless
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees gelu id H dh hid) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_gelu_eqt (dIn := dIn) false hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt
    (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) rfl hf hd hdIn θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionMlp (sees := sees) (σ := gelu) μ hdIn hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and SwiGLU blocks in any order, without normalization:** at almost every
parameter `fd = P - (L + 1) d² - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attention_swiglu_skipless
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees silu id H dh hid) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_swiglu_eqt (dIn := dIn) false hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt
    (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) rfl hf hd hdIn θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionGated (sees := sees) (σ := silu) μ hdIn
    hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and GeGLU blocks in any order, without normalization:** at almost every
parameter `fd = P - (L + 1) d² - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attention_geglu_skipless
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees gelu id H dh hid) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees id H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_geglu_eqt (dIn := dIn) false hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt
    (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) rfl hf hd hdIn θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionGated (sees := sees) (σ := gelu) μ hdIn
    hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-! ### Under pre-RMSNorm with `ε = 0` -/

/-- **Attention blocks and `tanh` blocks in any order, under pre-RMSNorm with `ε = 0`:** at almost
every parameter `fd = P - (L + 1) (d (d - 1) / 2 + 1) - 2 ∑ H d_h²`. -/
theorem ae_funDim_attention_tanh_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees Real.tanh (rmsNorm 0) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_tanh_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid) rfl hf hd hdIn
    (keepsEqualRows_attentionMlp tanh_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionMlp_rmsNorm_zero (sees := sees) (σ := Real.tanh) μ
    hdIn hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and GELU blocks in any order, under pre-RMSNorm with `ε = 0`:** at almost
every parameter `fd = P - (L + 1) (d (d - 1) / 2 + 1) - 2 ∑ H d_h²`. -/
theorem ae_funDim_attention_gelu_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees gelu (rmsNorm 0) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
      = Module.finrank ℝ (Params
          (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_gelu_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) rfl hf hd hdIn
    (keepsEqualRows_attentionMlp gelu_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionMlp_rmsNorm_zero (sees := sees) (σ := gelu) μ hdIn
    hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and SwiGLU blocks in any order, under pre-RMSNorm with `ε = 0`:** at almost
every parameter `fd = P - (L + 1) (d (d - 1) / 2 + 1) - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attention_swiglu_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees silu (rmsNorm 0) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_swiglu_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid) rfl hf hd hdIn
    (keepsEqualRows_attentionGated silu_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionGated_rmsNorm_zero (sees := sees) (σ := silu) μ hdIn
    hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-- **Attention blocks and GeGLU blocks in any order, under pre-RMSNorm with `ε = 0`:** at almost
every parameter `fd = P - (L + 1) (d (d - 1) / 2 + 1) - 2 ∑ H d_h² - ∑ d_hidden`. -/
theorem ae_funDim_attention_geglu_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees gelu (rmsNorm 0) H dh hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_geglu_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) rfl hf hd hdIn
    (keepsEqualRows_attentionGated gelu_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionGated_rmsNorm_zero (sees := sees) (σ := gelu) μ hdIn
    hk.width_head
    hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  exact le_antisymm h2 h1

/-! ### For `ε = 0`, on inputs at which the network is defined -/

omit [DecidableEq d] [Fintype dOut] in
/-- Helper: under pre-RMSNorm with `ε = 0`, if no hidden state of the input `x₀` has a zero row, the
same holds for all inputs near `x₀`. -/
private theorem eventually_hidden_ne_zero_eqt (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x₀ : Matrix T dIn ℝ)
    (h : ∀ j t, hidden A 0 θ x₀ j t ≠ 0) :
    ∀ᶠ x in nhds x₀, ∀ j t, hidden A 0 θ x j t ≠ 0 := by
  -- the hidden states are continuous at `x₀`, one after the other
  have hc : ∀ j, ContinuousAt (fun x => hidden A 0 θ x j) x₀ := by
    intro j
    induction j using Fin.induction with
    | zero =>
      simp only [hidden_zero]
      exact (continuous_id.matrix_mul continuous_const).continuousAt
    | succ ℓ ih =>
      simp only [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
      have h1 : ContinuousAt (fun x => A.χ (hidden A 0 θ x ℓ.castSucc)) x₀ := by
        rw [hχ]
        exact ContinuousAt.comp (f := fun x => hidden A 0 θ x ℓ.castSucc)
          (analyticAt_rmsNorm_zero _ (h ℓ.castSucc)).continuousAt ih
      have h2 : ContinuousAt (fun x => A.χ (hidden A 0 θ x ℓ.castSucc) * θ.read ℓ) x₀ :=
        ContinuousAt.comp (g := fun M : Matrix T d ℝ => M * θ.read ℓ)
          (continuous_id.matrix_mul continuous_const).continuousAt h1
      have h3 : ContinuousAt
          (fun x => A.f ℓ (A.χ (hidden A 0 θ x ℓ.castSucc) * θ.read ℓ)) x₀ :=
        ContinuousAt.comp (f := fun x => A.χ (hidden A 0 θ x ℓ.castSucc) * θ.read ℓ)
          (hf ℓ _ (Set.mem_univ _)).continuousAt h2
      exact ContinuousAt.comp (g := fun M : Matrix T (A.w ℓ) ℝ => M * θ.write ℓ)
        (continuous_id.matrix_mul continuous_const).continuousAt h3
  rw [Filter.eventually_all]
  intro j
  rw [Filter.eventually_all]
  intro t
  have ht : ContinuousAt (fun x => hidden A 0 θ x j t) x₀ :=
    ContinuousAt.comp (g := fun M : Matrix T d ℝ => M t) (continuous_apply t).continuousAt (hc j)
  exact ht.eventually_ne (h j t)

/-- Helper: a good parameter and the upper bound give, for one row `ξ` and almost every parameter,
batches arbitrarily close to the input with all rows `ξ`, on whose inputs no hidden state has a zero
row, and on which the rank of the Jacobian is `P - r`. -/
private theorem exists_batch_eqt [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hrow : ∀ ℓ, KeepsEqualRows A ℓ)
    (θ : Params A dIn dOut) (v : d → ℝ) (r : ℕ) (h : GoodAt A true θ 0 v r)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (hup : ∀ᵐ θ' ∂μ, funDim A 0 θ' + r ≤ Module.finrank ℝ (Params A dIn dOut)) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ' ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden A 0 θ' (X i) j t ≠ 0) ∧
        jacobianRank A 0 X θ' + r = Module.finrank ℝ (Params A dIn dOut) := by
  obtain ⟨ξ, hξ, hae⟩ := exists_ae_exists_batch_of_goodAt_zero A hχ hf hd hdIn hrow θ v r h μ
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [hae, hup] with θ' h1 h2 N hN
  obtain ⟨n, X, hX, hr⟩ := h1.2 _ (Filter.inter_mem hN
    (eventually_hidden_ne_zero_eqt A hχ hf θ' _ h1.1))
  refine ⟨n, X, fun i => (hX i).1, fun i => (hX i).2, le_antisymm ?_ hr⟩
  exact (Nat.add_le_add_right (jacobianRank_le_funDim (A := A) (S := 0) θ' X) r).trans h2

/-- **Attention blocks and `tanh` blocks for `ε = 0`, in the paper's own sense:** there is a
row `ξ ≠ 0` such that for almost every parameter there are finite batches, arbitrarily close to the
input with all tokens `ξ`, on whose inputs no hidden state has a zero row and on which the rank of
the Jacobian is the value of `ae_funDim_attention_tanh_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attention_tanh_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionMlp sees Real.tanh (rmsNorm 0) H dh hid) 0 θ (X i) j t ≠ 0)
          ∧
        jacobianRank (Arch.attentionMlp sees Real.tanh (rmsNorm 0) H dh hid) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
          = Module.finrank ℝ (Params
            (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid) dIn dOut)
          := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_tanh_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  rw [← Finset.mul_sum] at hgood
  exact exists_batch_eqt (Arch.attentionMlp (T := T) (d := d) sees Real.tanh (rmsNorm 0) H dh hid)
    rfl hf hd hdIn (keepsEqualRows_attentionMlp tanh_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood
      μ
    (ae_funDim_add_le_skipless_attentionMlp_rmsNorm_zero μ hdIn hk.width_head hk.width_total)

/-- **Attention blocks and GELU blocks for `ε = 0`, in the paper's own sense:** there is a
row `ξ ≠ 0` such that for almost every parameter there are finite batches, arbitrarily close to the
input with all tokens `ξ`, on whose inputs no hidden state has a zero row and on which the rank of
the Jacobian is the value of `ae_funDim_attention_gelu_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attention_gelu_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionMlp sees gelu (rmsNorm 0) H dh hid) 0 θ (X i) j t ≠ 0) ∧
        jacobianRank (Arch.attentionMlp sees gelu (rmsNorm 0) H dh hid) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + 2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2)
          = Module.finrank ℝ (Params
            (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_gelu_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  rw [← Finset.mul_sum] at hgood
  exact exists_batch_eqt (Arch.attentionMlp (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid)
    rfl hf hd hdIn (keepsEqualRows_attentionMlp gelu_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood
      μ
    (ae_funDim_add_le_skipless_attentionMlp_rmsNorm_zero μ hdIn hk.width_head hk.width_total)

/-- **Attention blocks and SwiGLU blocks for `ε = 0`, in the paper's own sense:** there is a
row `ξ ≠ 0` such that for almost every parameter there are finite batches, arbitrarily close to the
input with all tokens `ξ`, on whose inputs no hidden state has a zero row and on which the rank of
the Jacobian is the value of `ae_funDim_attention_swiglu_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attention_swiglu_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionGated sees silu (rmsNorm 0) H dh hid) 0 θ (X i) j t ≠ 0) ∧
        jacobianRank (Arch.attentionGated sees silu (rmsNorm 0) H dh hid) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
            (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_swiglu_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hgood
  exact exists_batch_eqt (Arch.attentionGated (T := T) (d := d) sees silu (rmsNorm 0) H dh hid)
    rfl hf hd hdIn (keepsEqualRows_attentionGated silu_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _
      hgood μ
    (ae_funDim_add_le_skipless_attentionGated_rmsNorm_zero μ hdIn hk.width_head hk.width_total)

/-- **Attention blocks and GeGLU blocks for `ε = 0`, in the paper's own sense:** there is a
row `ξ ≠ 0` such that for almost every parameter there are finite batches, arbitrarily close to the
input with all tokens `ξ`, on whose inputs no hidden state has a zero row and on which the rank of
the Jacobian is the value of `ae_funDim_attention_geglu_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attention_geglu_skipless_rmsNorm_zero
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionGated sees gelu (rmsNorm 0) H dh hid) 0 θ (X i) j t ≠ 0) ∧
        jacobianRank (Arch.attentionGated sees gelu (rmsNorm 0) H dh hid) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (2 * ∑ ℓ, Fintype.card (H ℓ) * Fintype.card (dh ℓ) ^ 2
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
            (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attention sees (rmsNorm 0) H dh ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_geglu_eqt (dIn := dIn) true hd hdOut hk hrefl t₁ t₂ h12 hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hgood
  exact exists_batch_eqt (Arch.attentionGated (T := T) (d := d) sees gelu (rmsNorm 0) H dh hid)
    rfl hf hd hdIn (keepsEqualRows_attentionGated gelu_zero_eqt (rmsNorm 0) hd hk hrefl) θ₀ v _
      hgood μ
    (ae_funDim_add_le_skipless_attentionGated_rmsNorm_zero μ hdIn hk.width_head hk.width_total)

/-! ### Gated blocks alone, for `ε = 0`

The theorems above ask for two different tokens. For networks of `tanh` blocks and of GELU blocks
alone, `Depth/TanhZero.lean` and `Depth/GeluZero.lean` have the value for any number of tokens. -/

/-- Helper: the blocks of `Arch.gated` are gated blocks. -/
private def isGatedBlock_eqt {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L) :
    IsGatedBlock (Arch.gated (T := T) (d := d) σ χ hid) ℓ σ (hid ℓ) where
  er := Equiv.refl _
  ew := Equiv.refl _
  f_eq := fun _ _ _ => rfl

omit [Fintype T] [DecidableEq d] in
/-- Helper: networks of gated blocks keep equal rows, if `σ` vanishes only at `0`. -/
private theorem keepsEqualRows_gated_eqt {σ : ℝ → ℝ} (hσ : ∀ z, σ z = 0 → z = 0)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (hd : 2 ≤ Fintype.card d)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) (ℓ : Fin L) :
    KeepsEqualRows (Arch.gated (T := T) (d := d) σ χ hid) ℓ := by
  refine ⟨fun a j => σ (a (Sum.inl j)) * a (Sum.inr j), fun a => rfl, ?_⟩
  -- each of two hidden units has a zero gate or a zero value: four pairs of coordinates
  obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le hd (hW ℓ))
  refine ⟨4, ![twoCoords_eqt (Sum.inl p) (Sum.inl q), twoCoords_eqt (Sum.inl p) (Sum.inr q),
    twoCoords_eqt (Sum.inr p) (Sum.inl q), twoCoords_eqt (Sum.inr p) (Sum.inr q)],
    fun i => ?_, fun a ha => ?_⟩
  · fin_cases i
    · exact twoCoords_surjective_eqt (by simpa using hpq)
    · exact twoCoords_surjective_eqt (by simp)
    · exact twoCoords_surjective_eqt (by simp)
    · exact twoCoords_surjective_eqt (by simpa using hpq)
  · have hp : σ (a (Sum.inl p)) * a (Sum.inr p) = 0 := congrFun ha p
    have hq : σ (a (Sum.inl q)) * a (Sum.inr q) = 0 := congrFun ha q
    rcases mul_eq_zero.1 hp with hp | hp <;> rcases mul_eq_zero.1 hq with hq | hq
    · exact ⟨0, twoCoords_eq_zero_eqt (hσ _ hp) (hσ _ hq)⟩
    · exact ⟨1, twoCoords_eq_zero_eqt (hσ _ hp) hq⟩
    · exact ⟨2, twoCoords_eq_zero_eqt hp (hσ _ hq)⟩
    · exact ⟨3, twoCoords_eq_zero_eqt hp hq⟩

/-- **Networks of SwiGLU blocks without skip connections, under pre-RMSNorm with `ε = 0`,** on
sequences of any number of tokens: with at least `d` hidden units in every block,
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - ∑ d_hidden` at almost every parameter. -/
theorem ae_funDim_swiglu_skipless_rmsNorm_zero [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.gated silu (rmsNorm 0) hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (hid ℓ))
      = Module.finrank ℝ
          (Params (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨θ₀, v, hgood⟩ := exists_goodAt_zero (dIn := dIn) (dOut := dOut)
    (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) true rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_silu ℓ) hd hdOut
    (fun ℓ => Fintype.card (hid ℓ))
    (fun k v' hv' O hO => nonempty_blockData_swiglu true (hid k) (isGatedBlock_eqt k) hd (hW k) v'
      hv' O hO)
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_silu ℓ) hd hdIn
    (keepsEqualRows_gated_eqt silu_zero_eqt (rmsNorm 0) hd hW) θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_skipless_gated_rmsNorm_zero μ hdIn hW] with θ h1 h2
  exact le_antisymm h2 h1

/-- **The same in the paper's own sense:** for almost every parameter the value of
`ae_funDim_swiglu_skipless_rmsNorm_zero` is the rank of the Jacobian on finite batches of inputs at
which no hidden state has a zero row, arbitrarily close to an input with all tokens equal. -/
theorem exists_ae_exists_batch_swiglu_skipless_rmsNorm_zero [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.gated silu (rmsNorm 0) hid) 0 θ (X i) j t ≠ 0) ∧
        jacobianRank (Arch.gated silu (rmsNorm 0) hid) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (hid ℓ))
          = Module.finrank ℝ
              (Params (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨θ₀, v, hgood⟩ := exists_goodAt_zero (dIn := dIn) (dOut := dOut)
    (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) true rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_silu ℓ) hd hdOut
    (fun ℓ => Fintype.card (hid ℓ))
    (fun k v' hv' O hO => nonempty_blockData_swiglu true (hid k) (isGatedBlock_eqt k) hd (hW k) v'
      hv' O hO)
  exact exists_batch_eqt (Arch.gated (T := T) (d := d) silu (rmsNorm 0) hid) rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_silu ℓ) hd hdIn
    (keepsEqualRows_gated_eqt silu_zero_eqt (rmsNorm 0) hd hW) θ₀ v _ hgood μ
    (ae_funDim_add_le_skipless_gated_rmsNorm_zero μ hdIn hW)

/-- **Networks of GeGLU blocks without skip connections, under pre-RMSNorm with `ε = 0`,** on
sequences of any number of tokens: with at least `d` hidden units in every block,
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - ∑ d_hidden` at almost every parameter. -/
theorem ae_funDim_geglu_skipless_rmsNorm_zero [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.gated gelu (rmsNorm 0) hid) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (hid ℓ))
      = Module.finrank ℝ
          (Params (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨θ₀, v, hgood⟩ := exists_goodAt_zero (dIn := dIn) (dOut := dOut)
    (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) true rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_gelu ℓ) hd hdOut
    (fun ℓ => Fintype.card (hid ℓ))
    (fun k v' hv' O hO => nonempty_blockData_geglu true (hid k) (isGatedBlock_eqt k) hd (hW k) v'
      hv' O hO)
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_gelu ℓ) hd hdIn
    (keepsEqualRows_gated_eqt gelu_zero_eqt (rmsNorm 0) hd hW) θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_skipless_gated_rmsNorm_zero μ hdIn hW] with θ h1 h2
  exact le_antisymm h2 h1

/-- **The same in the paper's own sense:** for almost every parameter the value of
`ae_funDim_geglu_skipless_rmsNorm_zero` is the rank of the Jacobian on finite batches of inputs at
which no hidden state has a zero row, arbitrarily close to an input with all tokens equal. -/
theorem exists_ae_exists_batch_geglu_skipless_rmsNorm_zero [Nonempty T]
    (μ : Measure (Params (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.gated gelu (rmsNorm 0) hid) 0 θ (X i) j t ≠ 0) ∧
        jacobianRank (Arch.gated gelu (rmsNorm 0) hid) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (hid ℓ))
          = Module.finrank ℝ
              (Params (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨θ₀, v, hgood⟩ := exists_goodAt_zero (dIn := dIn) (dOut := dOut)
    (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) true rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_gelu ℓ) hd hdOut
    (fun ℓ => Fintype.card (hid ℓ))
    (fun k v' hv' O hO => nonempty_blockData_geglu true (hid k) (isGatedBlock_eqt k) hd (hW k) v'
      hv' O hO)
  exact exists_batch_eqt (Arch.gated (T := T) (d := d) gelu (rmsNorm 0) hid) rfl
    (fun ℓ => analyticOnNhd_f_gated analyticOnNhd_gelu ℓ) hd hdIn
    (keepsEqualRows_gated_eqt gelu_zero_eqt (rmsNorm 0) hd hW) θ₀ v _ hgood μ
    (ae_funDim_add_le_skipless_gated_rmsNorm_zero μ hdIn hW)

/-! ### The gain of the skips without normalization -/

/-- **The gain of the skips is exact, attention blocks and `tanh` blocks without
normalization:** at almost every parameter the identity skips raise the functional dimension by
exactly `L d²`. -/
theorem ae_funDim_attention_tanh_residual_eq_add
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees Real.tanh id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees Real.tanh id H dh hid) 1 θ
      = funDim (Arch.attentionMlp sees Real.tanh id H dh hid) 0 θ + L * Fintype.card d ^ 2 := by
  filter_upwards [ae_funDim_attention_tanh_skipless μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionMlp_residual_eq_add_of_skipless hasDerivAt_tanh analyticOnNhd_tanh
      (tanh_unitsRigid _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs]
        with θ h1 h2
  exact h2 h1

/-- **The gain of the skips is exact, attention blocks and GELU blocks without
normalization:** at almost every parameter the identity skips raise the functional dimension by
exactly `L d²`. -/
theorem ae_funDim_attention_gelu_residual_eq_add
    (μ : Measure (Params
      (Arch.attentionMlp (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees gelu id H dh hid) 1 θ
      = funDim (Arch.attentionMlp sees gelu id H dh hid) 0 θ + L * Fintype.card d ^ 2 := by
  filter_upwards [ae_funDim_attention_gelu_skipless μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionMlp_residual_eq_add_of_skipless hasDerivAt_gelu analyticOnNhd_gelu
      (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs]
        with θ h1 h2
  exact h2 h1

/-- **The gain of the skips is exact, attention blocks and SwiGLU blocks without
normalization:** at almost every parameter the identity skips raise the functional dimension by
exactly `L d²`. -/
theorem ae_funDim_attention_swiglu_residual_eq_add
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees silu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees silu id H dh hid) 1 θ
      = funDim (Arch.attentionGated sees silu id H dh hid) 0 θ + L * Fintype.card d ^ 2 := by
  filter_upwards [ae_funDim_attention_swiglu_skipless μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionGated_residual_eq_add_of_skipless hasDerivAt_silu analyticOnNhd_silu
      (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs]
        with θ h1 h2
  exact h2 h1

/-- **The gain of the skips is exact, attention blocks and GeGLU blocks without
normalization:** at almost every parameter the identity skips raise the functional dimension by
exactly `L d²`. -/
theorem ae_funDim_attention_geglu_residual_eq_add
    (μ : Measure (Params
      (Arch.attentionGated (T := T) (d := d) sees gelu id H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees gelu id H dh hid) 1 θ
      = funDim (Arch.attentionGated sees gelu id H dh hid) 0 θ + L * Fintype.card d ^ 2 := by
  filter_upwards [ae_funDim_attention_geglu_skipless μ hd hdIn hdOut hk hrefl t₁ t₂ h12 hs,
    ae_funDim_attentionGated_residual_eq_add_of_skipless hasDerivAt_gelu analyticOnNhd_gelu
      (gelu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t₁ t₂ h12 (hrefl t₂) hs]
        with θ h1 h2
  exact h2 h1

end Skips
