import SkipsLean.OneBlock.ResidualRMSZeroKinds
import SkipsLean.Network.AttentionPos

/-!
# One attention block with a position kernel under pre-RMSNorm with `ε = 0`: the gain of the skip

Skips paper, Theorem B.1 (v): "Let the network be pre-RMSNorm with `ε = 0`, without biases, with
a tanh, GELU, SwiGLU, GeGLU or attention block. For generic parameters the skip raises the
functional dimension by at least `d_model (d_model − 1)/2 + 1`, the dimension of
`CO(d_model)`." Its proof (Appendix B, Part (v)) uses of the block only that it is analytic and
that "For generic parameters `w E` and `g(w)` are linearly independent for all `w` in an open
set"; "The bound then holds whatever `V_θ` is." So it applies to an attention block with rotary
embeddings or with a fixed bias on the scores (the note "Rotary and additive position
encodings: the functional dimension of residual networks", 12 December 2026, lists `ε = 0` as
not covered; this file covers the statement of Theorem B.1 (v) for it).

Here, for `Arch.attentionPos sees (rmsNorm 0) H dh K b` (`Network/AttentionPos.lean`) with one
block, ANY position kernel `K` and ANY position bias `b`, a head of positive width, and a mask
in which every token sees some token, as in `OneBlock/ResidualRMSZeroKinds.lean`:

* `ae_exists_linearIndependent_rows_attentionPos`: the condition of the proof at almost every
  parameter (on an input with equal rows `v` every token gets `N_0(v E) ∑_i W_V W_O`, whatever
  the scores are);
* `ae_funDimOn_skipless_add_le_attentionPos_oneBlock_residual_rmsNorm_zero`: Theorem B.1 (v).
The functional dimension is the one on the inputs at which no normalized row vanishes
(`funDimOn`, `residualZeroDomain`, `skiplessZeroDomain`), on both sides at the same parameter.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Nonempty T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]

omit [Fintype d] [DecidableEq d] in
/-- Helper: two vectors `x ≠ 0` and `y`, with `y` no multiple of `x`, are linearly independent. -/
private theorem linearIndependent_pair_rzp {x y : d → ℝ} (hx : x ≠ 0)
    (hy : ∀ c : ℝ, y ≠ c • x) : LinearIndependent ℝ ![x, y] :=
  (LinearIndependent.pair_iff' hx).2 fun a h => hy a h.symm

omit [DecidableEq d] in
/-- Helper: RMSNorm with `ε = 0` fixes a row on the sphere of radius `√d`. -/
private theorem rmsRow_zero_of_sphere_rzp {x : d → ℝ} (hx : x ⬝ᵥ x = Fintype.card d)
    (hd : (Fintype.card d : ℝ) ≠ 0) : rmsRow 0 x = x := by
  unfold rmsRow
  rw [hx, div_self hd, add_zero, Real.sqrt_one, inv_one, one_smul]

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper (the input of the proof, copy of the private `exists_linearIndependent_of_row_rzk` of
`OneBlock/ResidualRMSZeroKinds.lean`): if `E` has rank `d` and some `x` on the sphere of radius
`√d` has, at the state with every row `x`, every row of the output of the block not a multiple of
`x`, then the input `w` with every row `v`, `v E = x`, has for every token the rows of `w E` and
of `g(w)` linearly independent. -/
private theorem exists_linearIndependent_of_row_rzp (A : Arch T d 1) (θ : Params A dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hd : 0 < Fintype.card d) {x : d → ℝ}
    (hx : x ⬝ᵥ x = Fintype.card d)
    (hturn : ∀ t (c : ℝ), (A.f 0 ((Matrix.of fun _ : T => x) * θ.read 0) * θ.write 0) t ≠ c • x) :
    ∃ w : Matrix T dIn ℝ, ∀ t, LinearIndependent ℝ
      ![(w * θ.E) t, (A.f 0 (rmsNorm 0 (w * θ.E) * θ.read 0) * θ.write 0) t] := by
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  -- `x ≠ 0`, since `x ⬝ᵥ x = d > 0`
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_dotProduct] at hx
    exact hd0 hx.symm
  -- `v E = x` for some `v`, since `E` has rank `d`
  obtain ⟨v, hv⟩ := (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE) x
  refine ⟨Matrix.of fun _ => v, fun t => ?_⟩
  -- every row of `w E` is `x`, and so is every row of `N_0(w E)`
  have hwE : (Matrix.of fun _ : T => v) * θ.E = Matrix.of fun _ : T => x := by
    ext s j
    rw [Matrix.mul_apply_eq_vecMul]
    exact congrFun hv j
  have hN : rmsNorm 0 (Matrix.of fun _ : T => x) = Matrix.of fun _ : T => x := by
    ext s j
    show rmsRow 0 x j = x j
    rw [rmsRow_zero_of_sphere_rzp hx hd0]
  rw [hwE, hN]
  exact linearIndependent_pair_rzp hx0 (hturn t)

omit [Fintype T] [Nonempty T] in
/-- Helper (a copy of a private helper of `Absorb/RMSNormGeneric.lean`): a matrix with `d`
columns has rank `d` if some `d` of its rows form an invertible matrix. -/
private theorem rank_eq_card_of_isUnit_det_rows_rzp {m : Type*} (M : Matrix m d ℝ) (ρ : d ↪ m)
    (h : IsUnit (M.submatrix ρ id).det) : M.rank = Fintype.card d :=
  le_antisymm (Matrix.rank_le_card_width M)
    ((Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h)).symm.le.trans
      (Matrix.rank_submatrix_le M ρ id))

omit [Nonempty T] [Fintype d] [DecidableEq d] in
/-- Helper (copy of the private `attnWeights_sum_lsp` of `OneBlock/LearnedSkipAttentionPos.lean`):
row `t` of the weights sums to `1` when token `t` sees some token, whatever the scores are. -/
private theorem attnWeights_sum_rzp (sees : T → T → Prop) [DecidableRel sees] (Z : Matrix T T ℝ)
    (t : T) (ht : ∃ s, sees t s) : ∑ s, attnWeights sees Z t s = 1 := by
  obtain ⟨s, hs⟩ := ht
  -- the denominator is positive
  have hS : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    refine Finset.sum_pos' (fun s' _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · simp only [hs, ite_true]
      exact Real.exp_pos _
  have h1 : ∀ s, attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
      / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    intro s
    simp only [attnWeights, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [zero_div]
  simp only [h1, ← Finset.sum_div]
  exact div_self hS.ne'

omit [Nonempty T] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (equal tokens, with a position kernel and a position bias): on the state with every
row `x`, row `t` of the output of the block, for a token `t` that sees some token, has the entry
`b` equal to `∑_{(i, k)} (x W_{V,i})_k (W_{O,i})_{k b}`: the weights of row `t` sum to `1`
whatever the scores are, and all values are equal. -/
private theorem row_attentionPos_rzp (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (x : d → ℝ) (R : Matrix d (H 0 × (dh 0 ⊕ (dh 0 ⊕ dh 0))) ℝ)
    (W : Matrix (H 0 × dh 0) d ℝ) (t : T) (ht : ∃ s, sees t s) (a : d) :
    ((Arch.attentionPos sees χ H dh K b).f 0 ((Matrix.of fun _ : T => x) * R) * W) t a
      = ∑ p : H 0 × dh 0, (x ᵥ* R) (p.1, Sum.inr (Sum.inr p.2)) * W p a := by
  obtain ⟨s, hs⟩ := ht
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  show ∑ s', attnWeights sees _ t s' * (x ᵥ* R) (p.1, Sum.inr (Sum.inr p.2))
    = (x ᵥ* R) (p.1, Sum.inr (Sum.inr p.2))
  rw [← Finset.sum_mul, attnWeights_sum_rzp sees _ t ⟨s, hs⟩, one_mul]

omit [Nonempty T] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: for `a₁, a₂` in `d`, the entry `(a₁, a₂)` of `S = ∑_i W_{V,i} W_{O,i}` is not `0`
for almost every `θ`: it is a polynomial in the weights, equal to `|H| d_h` at the weights with
all entries `1`. -/
private theorem ae_valueOutput_ne_zero_rzp (sees : T → T → Prop) [DecidableRel sees]
    [Nonempty (H 0)] [Nonempty (dh 0)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm 0) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (a₁ a₂ : d) :
    ∀ᵐ θ ∂μ, ∑ p : H 0 × dh 0,
      θ.read 0 a₁ (p.1, Sum.inr (Sum.inr p.2)) * θ.write 0 p a₂ ≠ 0 := by
  -- the value columns of the read, a linear map of the parameters
  let lV : Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm 0) H dh K b) dIn dOut
      →ₗ[ℝ] Matrix d (H 0 × dh 0) ℝ :=
    { toFun := fun θ => (θ.read 0).submatrix id (fun p => (p.1, Sum.inr (Sum.inr p.2)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let lW := Params.linWrite
    (A := Arch.attentionPos (T := T) (d := d) sees (rmsNorm 0) H dh K b) (dIn := dIn)
    (dOut := dOut) 0
  have hg : AnalyticOnNhd ℝ (fun θ => (lV θ * lW θ) a₁ a₂) Set.univ :=
    analyticOnNhd_mul_apply lV lW a₁ a₂
  -- at the weights with all entries `1` it is `|H| d_h ≠ 0`
  have hne : ∃ θ, (lV θ * lW θ) a₁ a₂ ≠ 0 := by
    refine ⟨⟨0, fun _ => Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1, 0⟩, ?_⟩
    show ∑ _p : H 0 × dh 0, (1 : ℝ) * 1 ≠ 0
    simp
  -- an analytic function that is not identically zero is nonzero almost everywhere
  filter_upwards [ae_ne_zero_of_analytic μ hg hne] with θ hθ
  exact hθ

omit [Nonempty T] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **The condition of the proof of Theorem B.1 (v) for an attention block with a position
kernel** and a head of positive width, for a mask in which every token sees some token: at
almost every parameter there is an input `w` at which, for every token, the rows of `w E` and of
the output of the block are linearly independent. -/
theorem ae_exists_linearIndependent_rows_attentionPos (sees : T → T → Prop)
    [DecidableRel sees] (hsees : ∀ t, ∃ s, sees t s) [Nonempty (H 0)] [Nonempty (dh 0)]
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm 0) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, ∃ w : Matrix T dIn ℝ, ∀ t, LinearIndependent ℝ
      ![(w * θ.E) t,
        ((Arch.attentionPos sees (rmsNorm 0) H dh K b).f 0 (rmsNorm 0 (w * θ.E) * θ.read 0)
          * θ.write 0) t] := by
  obtain ⟨a₁, a₂, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  -- for almost every `θ`: `d` rows of `E` are invertible and the entry `(a₁, a₂)` of `S` is not
  -- `0`
  filter_upwards [ae_isUnit_det_submatrix μ, ae_valueOutput_ne_zero_rzp sees K b μ a₁ a₂]
    with θ hθ hS
  have hE := rank_eq_card_of_isUnit_det_rows_rzp θ.E ρ (hθ.2.2.1 ρ)
  -- the row `x = √d e_{a₁}` on the sphere: `x S = √d S_{a₁}` is no multiple of `x`
  have hsq : Real.sqrt (Fintype.card d) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (by omega))
  have hx : (Real.sqrt (Fintype.card d) • Pi.single a₁ 1 : d → ℝ)
      ⬝ᵥ (Real.sqrt (Fintype.card d) • Pi.single a₁ 1) = Fintype.card d := by
    rw [smul_dotProduct, dotProduct_smul, single_dotProduct, Pi.single_eq_same, smul_eq_mul,
      smul_eq_mul, one_mul, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_one]
  refine exists_linearIndependent_of_row_rzp _ θ hE (by omega) hx fun t c h => hS ?_
  -- coordinate `a₂` of both sides: `√d S_{a₁ a₂} = c √d 0`
  have hb := congrFun h a₂
  rw [row_attentionPos_rzp sees _ K b _ _ _ t (hsees t) a₂] at hb
  have hv : ∀ q, ((Real.sqrt (Fintype.card d) • Pi.single a₁ 1 : d → ℝ) ᵥ* θ.read 0) q
      = Real.sqrt (Fintype.card d) * θ.read 0 a₁ q := by
    intro q
    rw [Matrix.smul_vecMul, Matrix.single_one_vecMul]
    rfl
  simp only [hv, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne' hab, mul_zero, mul_assoc,
    ← Finset.mul_sum] at hb
  exact (mul_eq_zero.1 hb).resolve_left hsq

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- **Theorem B.1 (v) of the skips paper for an attention block with a position kernel and a
position bias** (rotary embeddings, ALiBi), with a head of positive width, for a mask in which
every token sees some token: under pre-RMSNorm with `ε = 0`, at almost every parameter the skip
raises the functional dimension by at least `d (d − 1)/2 + 1`. -/
theorem ae_funDimOn_skipless_add_le_attentionPos_oneBlock_residual_rmsNorm_zero
    (sees : T → T → Prop) [DecidableRel sees] (hsees : ∀ t, ∃ s, sees t s) [Nonempty (H 0)]
    [Nonempty (dh 0)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm 0) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDimOn (Arch.attentionPos sees (rmsNorm 0) H dh K b) 0 θ
          (skiplessZeroDomain (Arch.attentionPos sees (rmsNorm 0) H dh K b) θ)
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      ≤ funDimOn (Arch.attentionPos sees (rmsNorm 0) H dh K b) 1 θ
          (residualZeroDomain (Arch.attentionPos sees (rmsNorm 0) H dh K b) θ) := by
  -- the block is analytic, for every kernel and bias
  have hf := analyticOnNhd_f_attentionPos (T := T) (d := d) sees (rmsNorm 0) H dh K b 0
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hdOut
  -- for almost every `θ`: `d` rows of `E` and `d` columns of `D` are invertible, and the input
  -- `w` of the proof exists
  filter_upwards [ae_isUnit_det_submatrix μ,
    ae_exists_linearIndependent_rows_attentionPos sees hsees K b μ hd hdIn] with θ hθ hw
  exact funDimOn_skipless_add_le_funDimOn_residual_rmsNorm_zero rfl hd hf θ
    (rank_eq_card_of_isUnit_det_rows_rzp θ.E ρ (hθ.2.2.1 ρ))
    (rank_eq_card_of_isUnit_det θ.D c (hθ.2.1 c)) hw

end Skips
