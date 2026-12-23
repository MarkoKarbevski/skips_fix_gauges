import SkipsLean.PositionDepth.BlockStep
import SkipsLean.PositionDepth.DataAttention
import SkipsLean.PositionDepth.UpperBoundZero
import SkipsLean.EqualRows.Theorem
import SkipsLean.Residual.DepthTransformerPos
import SkipsLean.Residual.DepthTransformerPosGated
import SkipsLean.Residual.DepthTransformerPosRMS
import SkipsLean.Residual.DepthTransformerPosGatedRMS

/-!
# Skipless transformers with a position kernel and a position bias attain the bound

The equality in Theorem 5.2 of the dimension paper (Theorem 5 of the extended abstract) for networks
of attention blocks with a fixed position kernel and a fixed position bias on the scores
(`Network/AttentionPos.lean`) and MLP blocks, in any number and any order: without normalization and
under pre-RMSNorm with `ε > 0` and with `ε = 0`. `DepthMixed/Theorem.lean` and
`EqualRows/Theorem.lean` are the case without kernel and bias. The MLP blocks are all `tanh`, all
GELU, all SwiGLU or all GeGLU blocks, or are absent. The attention blocks have any number of heads,
of width at most `d` and of total width at least `d`; every token sees itself; and the kernels
satisfy `KernelAt`. The dimension is `P - (L + 1) g - ∑ H (c + d_h²)`, minus the number of hidden
units if the MLP blocks are gated, with `g = d²`, `d (d - 1) / 2`, `d (d - 1) / 2 + 1` in the three
cases, and `c` the dimension of the matrices that commute with `R`. The identity skips raise it by
exactly `L g`: stated here in the first two cases, and for `ε = 0` in `ResidualZero/Theorem.lean`.

`PositionDepth/Rotary.lean` and `PositionDepth/Bias.lean` have the statements for rotary embeddings
and for a position bias alone.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-! ### The conditions on the kernel -/

/-- **The conditions on the position kernels.** The token `t` sees two other tokens `s₁`, `s₂`
(possibly the same one), at which the kernel of block `ℓ` is `R ℓ` and `(R ℓ)²`, with `R ℓ`
invertible; the kernel does not vanish at any two different tokens (when the heads do not have width
`0`); and a matrix that commutes with `R ℓ` commutes with the kernel at every pair of tokens `t'`,
`s'` such that `t'` sees `s'`. For rotary embeddings `s₁` and `s₂` are the tokens one and two
positions before `t`, and `R ℓ` is the rotation (`kernelAt_rotary`). For the kernel `1` they are any
other token, and `R ℓ = 1` (`kernelAt_one`). -/
structure KernelAt (sees : T → T → Prop) (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (t s₁ s₂ : T) : Prop where
  ne₁ : s₁ ≠ t
  ne₂ : s₂ ≠ t
  sees₁ : sees t s₁
  sees₂ : sees t s₂
  isUnit : ∀ ℓ, IsUnit (R ℓ).det
  eq₁ : ∀ ℓ, K ℓ t s₁ = R ℓ
  eq₂ : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ
  ne_zero : ∀ ℓ, Nonempty (dh ℓ) → ∀ t' s', t' ≠ s' → K ℓ t' s' ≠ 0
  comm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
    ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ

/-- A block of `Arch.attentionPos ⊕ Arch.mlp` without heads is an MLP block. -/
def isMlpBlock_sumPos {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L)
    (hH : IsEmpty (H ℓ)) :
    IsMlpBlock (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) ℓ σ (hid ℓ) where
  er := Equiv.emptySum _ _
  ew := Equiv.emptySum _ _
  f_eq := by
    rintro M t (p | p)
    · exact isEmptyElim p.1
    · rfl

/-- A block of `Arch.attentionPos ⊕ Arch.gated` without heads is a gated block. -/
def isGatedBlock_sumPos {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L)
    (hH : IsEmpty (H ℓ)) :
    IsGatedBlock (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) ℓ σ (hid ℓ) where
  er := Equiv.emptySum _ _
  ew := Equiv.emptySum _ _
  f_eq := by
    rintro M t (p | p)
    · exact isEmptyElim p.1
    · rfl

omit [DecidableEq d] in
/-- Helper: the heads of an attention block of total width at least `d ≥ 2` have positive width. -/
private theorem nonempty_width_pdt {H₀ p : Type} [Fintype H₀] [Fintype p]
    (hd : 2 ≤ Fintype.card d) (hW : Fintype.card d ≤ Fintype.card H₀ * Fintype.card p) :
    Nonempty p := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [Fintype.card_eq_zero (α := p), mul_zero] at hW
  omega

/-! ### The blocks keep equal rows -/

omit [Fintype d] [DecidableEq d] in
/-- Helper: the attention weights of a token that sees itself add up to `1`. -/
private theorem sum_attnWeights_pdt (hrefl : ∀ t, sees t t) (Z : Matrix T T ℝ) (t : T) :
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
private def twoCoords_pdt {ι : Type} (i j : ι) : (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![LinearMap.proj i, LinearMap.proj j]

private theorem twoCoords_surjective_pdt {ι : Type} {i j : ι} (hij : i ≠ j) :
    Function.Surjective (twoCoords_pdt i j) := by
  classical
  intro y
  refine ⟨fun k => if k = i then y 0 else y 1, ?_⟩
  funext m
  fin_cases m
  · simp [twoCoords_pdt]
  · simp [twoCoords_pdt, hij.symm]

private theorem twoCoords_eq_zero_pdt {ι : Type} {i j : ι} {a : ι → ℝ} (hi : a i = 0)
    (hj : a j = 0) : twoCoords_pdt i j a = 0 := by
  funext m
  fin_cases m
  · simpa [twoCoords_pdt] using hi
  · simpa [twoCoords_pdt] using hj

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Networks of attention blocks with a kernel and a bias and MLP blocks keep equal rows, if `σ`
vanishes only at `0`. -/
theorem keepsEqualRows_attentionPosMlp {σ : ℝ → ℝ} (hσ : ∀ z, σ z = 0 → z = 0)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (ℓ : Fin L) :
    KeepsEqualRows (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) ℓ := by
  refine ⟨fun a => Sum.elim (fun p => a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))))
    (fun j => σ (a (Sum.inr j))), fun a => ?_, ?_⟩
  · -- the weights of a token add up to `1`
    ext t p
    rcases p with p | j
    · show ∑ s, attnWeights sees _ t s * a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))) = _
      rw [← Finset.sum_mul, sum_attnWeights_pdt hrefl, one_mul]
      rfl
    · rfl
  · rcases hk.kind ℓ with ⟨-, h⟩ | ⟨-, h⟩
    · have h2 : 1 < Fintype.card (H ℓ × dh ℓ) := by rw [Fintype.card_prod]; omega
      obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 h2
      refine ⟨1, fun _ => twoCoords_pdt (Sum.inl (p.1, Sum.inr (Sum.inr p.2)))
        (Sum.inl (q.1, Sum.inr (Sum.inr q.2))), fun _ => twoCoords_surjective_pdt ?_,
        fun a ha => ⟨0, twoCoords_eq_zero_pdt (congrFun ha (Sum.inl p)) (congrFun ha (Sum.inl q))⟩⟩
      intro he
      simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at he
      exact hpq (Prod.ext he.1 he.2)
    · obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le hd h)
      exact ⟨1, fun _ => twoCoords_pdt (Sum.inr p) (Sum.inr q),
        fun _ => twoCoords_surjective_pdt (fun he => hpq (Sum.inr.inj he)),
        fun a ha => ⟨0, twoCoords_eq_zero_pdt (hσ _ (congrFun ha (Sum.inr p)))
          (hσ _ (congrFun ha (Sum.inr q)))⟩⟩

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Networks of attention blocks with a kernel and a bias and gated blocks keep equal rows, if `σ`
vanishes only at `0`. -/
theorem keepsEqualRows_attentionPosGated {σ : ℝ → ℝ} (hσ : ∀ z, σ z = 0 → z = 0)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (ℓ : Fin L) :
    KeepsEqualRows (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) ℓ := by
  refine ⟨fun a => Sum.elim (fun p => a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))))
    (fun j => σ (a (Sum.inr (Sum.inl j))) * a (Sum.inr (Sum.inr j))), fun a => ?_, ?_⟩
  · ext t p
    rcases p with p | j
    · show ∑ s, attnWeights sees _ t s * a (Sum.inl (p.1, Sum.inr (Sum.inr p.2))) = _
      rw [← Finset.sum_mul, sum_attnWeights_pdt hrefl, one_mul]
      rfl
    · rfl
  · rcases hk.kind ℓ with ⟨-, h⟩ | ⟨-, h⟩
    · have h2 : 1 < Fintype.card (H ℓ × dh ℓ) := by rw [Fintype.card_prod]; omega
      obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 h2
      refine ⟨1, fun _ => twoCoords_pdt (Sum.inl (p.1, Sum.inr (Sum.inr p.2)))
        (Sum.inl (q.1, Sum.inr (Sum.inr q.2))), fun _ => twoCoords_surjective_pdt ?_,
        fun a ha => ⟨0, twoCoords_eq_zero_pdt (congrFun ha (Sum.inl p)) (congrFun ha (Sum.inl q))⟩⟩
      intro he
      simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at he
      exact hpq (Prod.ext he.1 he.2)
    · -- each of two hidden units has a zero gate or a zero value: four pairs of coordinates
      obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 (lt_of_lt_of_le hd h)
      refine ⟨4, ![twoCoords_pdt (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)),
        twoCoords_pdt (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr q)),
        twoCoords_pdt (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inl q)),
        twoCoords_pdt (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr q))], fun i => ?_, fun a ha => ?_⟩
      · fin_cases i
        · exact twoCoords_surjective_pdt (by simpa using hpq)
        · exact twoCoords_surjective_pdt (by simp)
        · exact twoCoords_surjective_pdt (by simp)
        · exact twoCoords_surjective_pdt (by simpa using hpq)
      · have hp : σ (a (Sum.inr (Sum.inl p))) * a (Sum.inr (Sum.inr p)) = 0 :=
          congrFun ha (Sum.inr p)
        have hq : σ (a (Sum.inr (Sum.inl q))) * a (Sum.inr (Sum.inr q)) = 0 :=
          congrFun ha (Sum.inr q)
        rcases mul_eq_zero.1 hp with hp | hp <;> rcases mul_eq_zero.1 hq with hq | hq
        · exact ⟨0, twoCoords_eq_zero_pdt (hσ _ hp) (hσ _ hq)⟩
        · exact ⟨1, twoCoords_eq_zero_pdt (hσ _ hp) hq⟩
        · exact ⟨2, twoCoords_eq_zero_pdt hp (hσ _ hq)⟩
        · exact ⟨3, twoCoords_eq_zero_pdt hp hq⟩

private theorem tanh_zero_pdt (z : ℝ) (h : Real.tanh z = 0) : z = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h
  exact h.resolve_right (Real.cosh_pos z).ne'

private theorem gelu_zero_pdt (z : ℝ) (h : gelu z = 0) : z = 0 :=
  (mul_eq_zero.1 h).resolve_right (gaussCdf_pos z).ne'

private theorem silu_zero_pdt (z : ℝ) (h : silu z = 0) : z = 0 :=
  (div_eq_zero_iff.1 h).resolve_right (by positivity)

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem keeps_mlp_pdt {σ : ℝ → ℝ} (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (ℓ : Fin L) :
    KeepsEqualRows (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) ℓ := by
  rcases hσ with rfl | rfl
  · exact keepsEqualRows_attentionPosMlp tanh_zero_pdt χ hd hk hrefl ℓ
  · exact keepsEqualRows_attentionPosMlp gelu_zero_pdt χ hd hk hrefl ℓ

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem keeps_gated_pdt {σ : ℝ → ℝ} (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (hd : 2 ≤ Fintype.card d) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) (ℓ : Fin L) :
    KeepsEqualRows (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) ℓ := by
  rcases hσ with rfl | rfl
  · exact keepsEqualRows_attentionPosGated silu_zero_pdt χ hd hk hrefl ℓ
  · exact keepsEqualRows_attentionPosGated gelu_zero_pdt χ hd hk hrefl ℓ

/-! ### A good parameter -/

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analyticOnNhd_mlp_pdt {σ : ℝ → ℝ} (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analyticOnNhd_gated_pdt {σ : ℝ → ℝ} (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)

private theorem exists_good_mlp_pdt {σ : ℝ → ℝ} (hσ : σ = Real.tanh ∨ σ = gelu) (z : Bool)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (chi0 z) H dh hid K b) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionPosMlp sees σ (chi0 z) H dh hid K b) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (Fintype.card (H ℓ) *
          (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))) := by
  have : Nonempty T := ⟨t⟩
  refine exists_goodAt_zero
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (chi0 z) H dh hid K b) z rfl
    (fun ℓ => analyticOnNhd_mlp_pdt hσ (chi0 z) ℓ) hd hdOut
    (fun ℓ => Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
    fun k v' hv' O hO => ?_
  show Nonempty (BlockData _ k z (symDim z d
    + (Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · have := nonempty_width_pdt hd hW
    exact nonempty_blockData_attentionPos z sees hrefl (H k) (dh k) (K k) (b k)
      (isAttentionPosBlock_sum K b _ k h0 h0) t s₁ s₂ hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂ (R k)
      (hK.isUnit k) (hK.eq₁ k) (hK.eq₂ k) (hK.ne_zero k this) hd (hk.width_head k) hW v' hv' O hO
  · have hz : Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        = 0 := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul]
    rw [hz, add_zero]
    rcases hσ with rfl | rfl
    · exact nonempty_blockData_tanh z (hid k) (isMlpBlock_sumPos k h0) hd hW v' hv' O hO
    · exact nonempty_blockData_gelu z (hid k) (isMlpBlock_sumPos k h0) hd hW v' hv' O hO

private theorem exists_good_gated_pdt {σ : ℝ → ℝ} (hσ : σ = silu ∨ σ = gelu) (z : Bool)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (chi0 z) H dh hid K b) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionPosGated sees σ (chi0 z) H dh hid K b) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (Fintype.card (H ℓ) *
          (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + Fintype.card (hid ℓ))) := by
  have : Nonempty T := ⟨t⟩
  refine exists_goodAt_zero
    (Arch.attentionPosGated (T := T) (d := d) sees σ (chi0 z) H dh hid K b) z rfl
    (fun ℓ => analyticOnNhd_gated_pdt hσ (chi0 z) ℓ) hd hdOut
    (fun ℓ => Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + Fintype.card (hid ℓ))
    fun k v' hv' O hO => ?_
  show Nonempty (BlockData _ k z (symDim z d
    + (Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        + Fintype.card (hid k))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · have hz : Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        + Fintype.card (hid k)
        = Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2) := by
      rw [Fintype.card_eq_zero (α := hid k), add_zero]
    rw [hz]
    have := nonempty_width_pdt hd hW
    exact nonempty_blockData_attentionPos z sees hrefl (H k) (dh k) (K k) (b k)
      (isAttentionPosBlock_sum K b _ k (isEmpty_sum.2 ⟨h0, h0⟩) h0) t s₁ s₂ hK.ne₁ hK.ne₂ hK.sees₁
        hK.sees₂ (R k)
      (hK.isUnit k) (hK.eq₁ k) (hK.eq₂ k) (hK.ne_zero k this) hd (hk.width_head k) hW v' hv' O hO
  · have hz : Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        + Fintype.card (hid k)
        = Fintype.card (hid k) := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul, zero_add]
    rw [hz]
    rcases hσ with rfl | rfl
    · exact nonempty_blockData_swiglu z (hid k) (isGatedBlock_sumPos k h0) hd hW v' hv' O hO
    · exact nonempty_blockData_geglu z (hid k) (isGatedBlock_sumPos k h0) hd hW v' hv' O hO

/-! ### Without normalization -/

/-- **Attention blocks with a position kernel and a position bias, in any order with `tanh` blocks
or GELU blocks, without normalization:** at almost every parameter
`fd = P - (L + 1) d² - ∑ H (c + d_h²)`, `c` the dimension of the matrices that commute with `R`. -/
theorem ae_funDim_attentionPosMlp_skipless (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mlp_pdt (dIn := dIn) (b := b) hσ false hd hdOut hk hrefl hK
  have h1 := ae_finrank_le_funDim_of_goodAt
    (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) rfl
    (fun ℓ => analyticOnNhd_mlp_pdt hσ _ ℓ) hd hdIn θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionPosMlp (sees := sees) (σ := σ) K b R hK.comm μ
    hdIn hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Attention blocks with a position kernel and a position bias, in any order with SwiGLU blocks
or GeGLU blocks, without normalization:** at almost every parameter
`fd = P - (L + 1) d² - ∑ H (c + d_h²) - ∑ d_hidden`, `c` the dimension of the matrices that commute
with `R`. -/
theorem ae_funDim_attentionPosGated_skipless (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn
      dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_gated_pdt (dIn := dIn) (b := b) hσ false hd hdOut hk hrefl hK
  have h1 := ae_finrank_le_funDim_of_goodAt
    (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) rfl
    (fun ℓ => analyticOnNhd_gated_pdt hσ _ ℓ) hd hdIn θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionPosGated (sees := sees) (σ := σ) K b R hK.comm μ
    hdIn hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib] at h1
  exact le_antisymm h2 h1

/-! ### Under pre-RMSNorm with `ε > 0` -/

/-- **Attention blocks with a position kernel and a position bias, in any order with `tanh` blocks
or GELU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter
`fd = P - (L + 1) d (d - 1) / 2 - ∑ H (c + d_h²)`, `c` the dimension of the matrices that commute
with `R`. -/
theorem ae_funDim_attentionPosMlp_skipless_rmsNorm (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from the steps of the blocks
  have h1 := ae_finrank_le_funDim_of_hasBlockStep hε
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) rfl
    (fun ℓ => analyticOnNhd_mlp_pdt hσ _ ℓ) hdIn hdOut
    (fun ℓ => Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      (fun ℓ => by
      rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
      · have := nonempty_width_pdt hd hW
        exact hasBlockStep_attentionPos hε rfl (fun ℓ => analyticOnNhd_mlp_pdt hσ _ ℓ) ℓ sees hrefl
          (H ℓ) (dh ℓ) (K ℓ) (b ℓ) (isAttentionPosBlock_sum K b _ ℓ h0 h0) t s₁ s₂ hK.ne₁ hK.ne₂
          hK.sees₁ hK.sees₂ (R ℓ) (hK.isUnit ℓ) (hK.eq₁ ℓ) (hK.eq₂ ℓ) (hK.ne_zero ℓ this) hd
          (hk.width_head ℓ) hW
      · have hz : Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^
        2)
            = 0 := by
          rw [Fintype.card_eq_zero (α := H ℓ), zero_mul]
        rw [hz]
        rcases hσ with rfl | rfl
        · exact hasBlockStep_tanh hε rfl
                (fun ℓ => analyticOnNhd_mlp_pdt (Or.inl rfl) _ ℓ) ℓ (hid ℓ)
                  (isMlpBlock_sumPos ℓ h0) hd hW
        · exact hasBlockStep_gelu hε rfl
                (fun ℓ => analyticOnNhd_mlp_pdt (Or.inr rfl) _ ℓ) ℓ (hid ℓ)
                  (isMlpBlock_sumPos ℓ h0) hd hW) μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionPosMlp_rmsNorm (sees := sees) (σ := σ) K b R ε
    hK.comm μ
    hdIn hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Attention blocks with a position kernel and a position bias, in any order with SwiGLU blocks
or GeGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter
`fd = P - (L + 1) d (d - 1) / 2 - ∑ H (c + d_h²) - ∑ d_hidden`, `c` the dimension of the matrices
that commute with `R`. -/
theorem ae_funDim_attentionPosGated_skipless_rmsNorm (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from the steps of the blocks
  have h1 := ae_finrank_le_funDim_of_hasBlockStep hε
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) rfl
    (fun ℓ => analyticOnNhd_gated_pdt hσ _ ℓ) hdIn hdOut
    (fun ℓ => Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + Fintype.card (hid ℓ)) (fun ℓ => by
      rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
      · have hz : Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^
        2)
            + Fintype.card (hid ℓ)
            = Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              := by
          rw [Fintype.card_eq_zero (α := hid ℓ), add_zero]
        rw [hz]
        have := nonempty_width_pdt hd hW
        exact hasBlockStep_attentionPos hε rfl (fun ℓ => analyticOnNhd_gated_pdt hσ _ ℓ) ℓ sees
          hrefl
          (H ℓ) (dh ℓ) (K ℓ) (b ℓ) (isAttentionPosBlock_sum K b _ ℓ (isEmpty_sum.2 ⟨h0, h0⟩) h0) t
            s₁ s₂ hK.ne₁ hK.ne₂
          hK.sees₁ hK.sees₂ (R ℓ) (hK.isUnit ℓ) (hK.eq₁ ℓ) (hK.eq₂ ℓ) (hK.ne_zero ℓ this) hd
          (hk.width_head ℓ) hW
      · have hz : Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^
        2)
            + Fintype.card (hid ℓ)
            = Fintype.card (hid ℓ) := by
          rw [Fintype.card_eq_zero (α := H ℓ), zero_mul, zero_add]
        rw [hz]
        rcases hσ with rfl | rfl
        · exact hasBlockStep_swiglu hε rfl
                (fun ℓ => analyticOnNhd_gated_pdt (Or.inl rfl) _ ℓ) ℓ (hid ℓ)
                  (isGatedBlock_sumPos ℓ h0) hd hW
        · exact hasBlockStep_geglu hε rfl
                (fun ℓ => analyticOnNhd_gated_pdt (Or.inr rfl) _ ℓ) ℓ (hid ℓ)
                  (isGatedBlock_sumPos ℓ h0) hd hW) μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionPosGated_rmsNorm (sees := sees) (σ := σ) K b R ε
    hK.comm μ
    hdIn hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib] at h1
  exact le_antisymm h2 h1

/-! ### Under pre-RMSNorm with `ε = 0` -/

/-- **Attention blocks with a position kernel and a position bias, in any order with `tanh` blocks
or GELU blocks, under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - ∑ H (c + d_h²)`, `c` the dimension of the matrices that
commute with `R`. -/
theorem ae_funDim_attentionPosMlp_skipless_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mlp_pdt (dIn := dIn) (b := b) hσ true hd hdOut hk hrefl hK
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) rfl
    (fun ℓ => analyticOnNhd_mlp_pdt hσ _ ℓ) hd hdIn
    (keeps_mlp_pdt hσ (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionPosMlp_rmsNorm_zero (sees := sees) (σ := σ) K b R
    hK.comm μ
    hdIn hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  exact le_antisymm h2 h1

/-- **Attention blocks with a position kernel and a position bias, in any order with SwiGLU blocks
or GeGLU blocks, under pre-RMSNorm with `ε = 0`:** at almost every parameter
`fd = P - (L + 1) (d (d - 1) / 2 + 1) - ∑ H (c + d_h²) - ∑ d_hidden`, `c` the dimension of the
matrices that commute with `R`. -/
theorem ae_funDim_attentionPosGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_good_gated_pdt (dIn := dIn) (b := b) hσ true hd hdOut hk hrefl hK
  have h1 := ae_finrank_le_funDim_of_goodAt_zero
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) rfl
    (fun ℓ => analyticOnNhd_gated_pdt hσ _ ℓ) hd hdIn
    (keeps_gated_pdt hσ (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
  -- the upper bound
  have h2 := ae_funDim_add_le_skipless_attentionPosGated_rmsNorm_zero (sees := sees) (σ := σ) K b R
    hK.comm μ
    hdIn hk.width_head hk.width_total
  filter_upwards [h1, h2] with θ h1 h2
  rw [Finset.sum_add_distrib] at h1
  exact le_antisymm h2 h1

/-! ### For `ε = 0`, on inputs at which the network is defined -/

omit [DecidableEq d] [Fintype dOut] in
/-- Helper: under pre-RMSNorm with `ε = 0`, if no hidden state of the input `x₀` has a zero row, the
same holds for all inputs near `x₀`. -/
private theorem eventually_hidden_ne_zero_pdt (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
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
private theorem exists_batch_pdt [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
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
    (eventually_hidden_ne_zero_pdt A hχ hf θ' _ h1.1))
  refine ⟨n, X, fun i => (hX i).1, fun i => (hX i).2, le_antisymm ?_ hr⟩
  exact (Nat.add_le_add_right (jacobianRank_le_funDim (A := A) (S := 0) θ' X) r).trans h2

/-- **The same in the paper's own sense, for `ε = 0`:** there is a row `ξ ≠ 0` such that for almost
every parameter there are finite batches, arbitrarily close to the input with all tokens `ξ`, on
whose inputs no hidden state has a zero row and on which the rank of the Jacobian is the value of
`ae_funDim_attentionPosMlp_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attentionPosMlp_skipless_rmsNorm_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ (X i) j t ≠ 0) ∧
        jacobianRank (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
            (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_mlp_pdt (dIn := dIn) (b := b) hσ true hd hdOut hk hrefl hK
  exact exists_batch_pdt (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl
    (fun ℓ => analyticOnNhd_mlp_pdt hσ _ ℓ) hd hdIn
    (keeps_mlp_pdt hσ (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
    (ae_funDim_add_le_skipless_attentionPosMlp_rmsNorm_zero K b R hK.comm μ hdIn hk.width_head
      hk.width_total)

/-- **The same in the paper's own sense, for `ε = 0`:** there is a row `ξ ≠ 0` such that for almost
every parameter there are finite batches, arbitrarily close to the input with all tokens `ξ`, on
whose inputs no hidden state has a zero row and on which the rank of the Jacobian is the value of
`ae_funDim_attentionPosGated_skipless_rmsNorm_zero`. -/
theorem exists_ae_exists_batch_attentionPosGated_skipless_rmsNorm_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ ∂μ, ∀ N ∈ nhds (rowsEq T ξ),
      ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        (∀ i j t, hidden (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ (X i) j t ≠
          0) ∧
        jacobianRank (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 X θ
            + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
            (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut) :=
              by
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨θ₀, v, hgood⟩ := exists_good_gated_pdt (dIn := dIn) (b := b) hσ true hd hdOut hk hrefl hK
  rw [Finset.sum_add_distrib] at hgood
  exact exists_batch_pdt (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl
    (fun ℓ => analyticOnNhd_gated_pdt hσ _ ℓ) hd hdIn
    (keeps_gated_pdt hσ (rmsNorm 0) hd hk hrefl) θ₀ v _ hgood μ
    (ae_funDim_add_le_skipless_attentionPosGated_rmsNorm_zero K b R hK.comm μ hdIn hk.width_head
      hk.width_total)

/-! ### The gain of the skips -/

/-- **The gain of the skips is exact, attention blocks with a position kernel and a position bias
and `tanh` blocks or GELU blocks, without normalization:** at almost every parameter the identity
skips raise the functional dimension by exactly `L d²`. The widths `dh ℓ` are asked to be positive
in every block, also where there are no heads. -/
theorem ae_funDim_attentionPosMlp_residual_eq_add (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
      = funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ + L * Fintype.card d ^ 2 := by
  classical
  have h1 : ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPosMlp_residual K b hasDerivAt_tanh analyticOnNhd_tanh
        (tanh_unitsRigid _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
          hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPosMlp_residual K b hasDerivAt_gelu analyticOnNhd_gelu
        (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
          hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
  filter_upwards [h1, ae_funDim_attentionPosMlp_skipless hσ μ hd hdIn hdOut hk hrefl hK]
    with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d ^ 2 = g at h0 h1 ⊢
  omega

/-- **The gain of the skips is exact, attention blocks with a position kernel and a position bias
and SwiGLU blocks or GeGLU blocks, without normalization:** at almost every parameter the identity
skips raise the functional dimension by exactly `L d²`. The widths `dh ℓ` are asked to be positive
in every block, also where there are no heads. -/
theorem ae_funDim_attentionPosGated_residual_eq_add (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn
      dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
      = funDim (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ + L * Fintype.card d ^ 2 := by
  classical
  have h1 : ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn dOut) := by
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPosGated_residual K b hasDerivAt_silu analyticOnNhd_silu
        (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂
          (hrefl t) hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPosGated_residual K b hasDerivAt_gelu analyticOnNhd_gelu
        (gelu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂
          (hrefl t) hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
  filter_upwards [h1, ae_funDim_attentionPosGated_skipless hσ μ hd hdIn hdOut hk hrefl hK]
    with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d ^ 2 = g at h0 h1 ⊢
  omega

/-- **The gain of the skips is exact, attention blocks with a position kernel and a position bias
and `tanh` blocks or GELU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter the
identity skips raise the functional dimension by exactly `L d (d - 1) / 2`. The widths `dh ℓ` are
asked to be positive in every block, also where there are no heads. -/
theorem ae_funDim_attentionPosMlp_residual_rmsNorm_eq_add (hε : 0 < ε)
  (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
      = funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ + L *
        (Fintype.card d * (Fintype.card d - 1) / 2) := by
  classical
  have h1 : ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_tanh analyticOnNhd_tanh
        (tanh_unitsRigid _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
          hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPosMlp_residual_rmsNorm K b hε hasDerivAt_gelu analyticOnNhd_gelu
        (gelu_unitsRigid _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
          hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
  filter_upwards [h1, ae_funDim_attentionPosMlp_skipless_rmsNorm hε hσ μ hd hdIn hdOut hk hrefl hK]
    with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = g at h0 h1 ⊢
  omega

/-- **The gain of the skips is exact, attention blocks with a position kernel and a position bias
and SwiGLU blocks or GeGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter the
identity skips raise the functional dimension by exactly `L d (d - 1) / 2`. The widths `dh ℓ` are
asked to be positive in every block, also where there are no heads. -/
theorem ae_funDim_attentionPosGated_residual_rmsNorm_eq_add (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
      = funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ + L *
        (Fintype.card d * (Fintype.card d - 1) / 2) := by
  classical
  have h1 : ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut) := by
    rcases hσ with rfl | rfl
    · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_silu analyticOnNhd_silu
        (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂
          (hrefl t) hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
    · exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_gelu analyticOnNhd_gelu
        (gelu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hk.width_head hdh0 t s₁ s₂ hK.ne₁ hK.ne₂
          (hrefl t) hK.sees₁
        hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂ hK.comm
  filter_upwards [h1, ae_funDim_attentionPosGated_skipless_rmsNorm hε hσ μ hd hdIn hdOut hk hrefl
    hK]
    with θ h1 h0
  rw [add_one_mul] at h0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = g at h0 h1 ⊢
  omega

end Skips
