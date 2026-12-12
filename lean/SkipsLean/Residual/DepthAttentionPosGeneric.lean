import SkipsLean.Residual.DepthAttentionPos
import SkipsLean.Residual.DepthAttentionGeneric

/-!
# The conditions of the small-writes lemma with a position kernel hold at almost every parameter

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 4, Step 2 (b): "`B_i^{(m)}` is the `B_i` of the paper with the keys
`W_{K,i} (R^m)^⊤`, and `W_{K,i} ↦ W_{K,i} (R^m)^⊤` is a linear bijection of the weights."

Here: for `L` attention blocks with heads of width `1 ≤ d_h ≤ d`, `d_in, d_out ≥ d ≥ 2`, and an
invertible `d_h × d_h` matrix `R ℓ` for every block, almost every parameter satisfies
`SmallWritesGenericAttentionPos θ R` (`Residual/DepthAttentionPos.lean`). For `R ℓ = 1` these
are the conditions `SmallWritesGenericAttention θ` of `Residual/DepthAttention.lean`, which hold
at almost every parameter by `ae_smallWritesGenericAttention`
(`Residual/DepthAttentionGeneric.lean`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]

/-- Helper (the private `keyMap_t5` of `OneBlock/AttentionPosGeneric.lean`): the parameters with
the key matrix `W_K` of every head of block `ℓ` replaced by `W_K (M ℓ)^⊤`. -/
private def keyMap_dpg (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  E := θ.E
  read ℓ := Matrix.of fun a p => Sum.elim (fun k => θ.read ℓ a (p.1, Sum.inl k))
    (Sum.elim (fun k => ∑ k', θ.read ℓ a (p.1, Sum.inr (Sum.inl k')) * M ℓ k k')
      (fun k => θ.read ℓ a (p.1, Sum.inr (Sum.inr k)))) p.2
  write := θ.write
  D := θ.D

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: replacing the keys by `M'` and then by `M` replaces them by `M M'`. -/
private theorem keyMap_comp_dpg (M M' : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    keyMap_dpg M (keyMap_dpg M' θ) = keyMap_dpg (fun ℓ => M ℓ * M' ℓ) θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
  ext a ⟨i, k | k | k⟩
  · rfl
  · simp only [keyMap_dpg, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring)
  · rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: replacing the keys by `1` changes nothing. -/
private theorem keyMap_one_dpg
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    keyMap_dpg (fun _ => 1) θ = θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
  ext a ⟨i, k | k | k⟩
  · rfl
  · simp [keyMap_dpg, Matrix.one_apply]
  · rfl

/-- Helper: the key replacement is linear. -/
private def keyLin_dpg (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  toFun := keyMap_dpg M
  map_add' θ η := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
    ext a ⟨i, k | k | k⟩
    · rfl
    · simp [keyMap_dpg, add_mul, Finset.sum_add_distrib]
    · rfl
  map_smul' c θ := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
    ext a ⟨i, k | k | k⟩
    · rfl
    · simp [keyMap_dpg, Finset.mul_sum, mul_assoc]
    · rfl

/-- Helper: for an invertible family `M`, the key replacement is a continuous linear
equivalence (its inverse replaces the keys by `M'`). -/
private noncomputable def keyCLE_dpg (M M' : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (h1 : ∀ ℓ, M ℓ * M' ℓ = 1) (h2 : ∀ ℓ, M' ℓ * M ℓ = 1) :
    Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut ≃L[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
  (LinearEquiv.ofLinearMap (keyLin_dpg M) (keyLin_dpg M')
    (LinearMap.ext fun θ => by
      show keyMap_dpg M (keyMap_dpg M' θ) = θ
      rw [keyMap_comp_dpg]; simp only [h1]; exact keyMap_one_dpg θ)
    (LinearMap.ext fun θ => by
      show keyMap_dpg M' (keyMap_dpg M θ) = θ
      rw [keyMap_comp_dpg]; simp only [h2]; exact keyMap_one_dpg θ)).toContinuousLinearEquiv

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: after the key replacement by `M`, the score matrix of head `i` of block `ℓ` is
`headScoreK θ ℓ i (M ℓ)` and its value matrix is unchanged. -/
private theorem keyMap_score_dpg (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) :
    headScore (keyMap_dpg M θ) ℓ i = headScoreK θ ℓ i (M ℓ) ∧
    headValue (keyMap_dpg M θ) ℓ i = headValue θ ℓ i := by
  -- the key matrix becomes `W_K (M ℓ)^⊤`, the query matrix is unchanged
  have hK : ((keyMap_dpg M θ).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k))) * (M ℓ)ᵀ := by
    ext a k
    simp [keyMap_dpg, Matrix.mul_apply]
  have hQ : ((keyMap_dpg M θ).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)) := rfl
  refine ⟨?_, rfl⟩
  rw [headScore, headScoreK, hK, hQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rfl

/-- Helper: for an invertible family `M`, at almost every `θ` the clause `exists_v` holds for
the matrices `headScoreK θ ℓ i (M ℓ)`: `SmallWritesGenericAttention` at the parameters with
the keys `W_K (M ℓ)^⊤`, which are generic as the key replacement is a linear bijection. -/
private theorem ae_exists_v_dpg
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hM : ∀ ℓ, IsUnit (M ℓ).det) :
    ∀ᵐ θ ∂μ, ∃ v : dIn → ℝ, (∀ p : (Σ ℓ, H ℓ), headScoreK θ p.1 p.2 (M p.1) *ᵥ v ≠ 0)
      ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ,
          headScoreK θ p.1 p.2 (M p.1) *ᵥ v ≠ r • (headScoreK θ q.1 q.2 (M q.1) *ᵥ v))
      ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValue θ p.1 p.2 ≠ 0) := by
  -- the family `M` and its inverse family
  have h1 : ∀ ℓ, M ℓ * (M ℓ)⁻¹ = 1 := fun ℓ => Matrix.mul_nonsing_inv _ (hM ℓ)
  have h2 : ∀ ℓ, (M ℓ)⁻¹ * M ℓ = 1 := fun ℓ => Matrix.nonsing_inv_mul _ (hM ℓ)
  -- the key replacement `Ψ_M` is a continuous linear equivalence, so `μ.map Ψ_M` is Haar and
  -- the conditions of `SmallWritesGenericAttention` hold at `Ψ_M θ` for almost every `θ`
  let Ψ := keyCLE_dpg (T := T) (d := d) (sees := sees) (H := H) (dIn := dIn) (dOut := dOut)
    M (fun ℓ => (M ℓ)⁻¹) h1 h2
  have hg := ae_smallWritesGenericAttention (μ.map Ψ) hd hdIn hdOut hdh hdh0
  filter_upwards [ae_of_ae_map Ψ.continuous.measurable.aemeasurable hg] with θ hθ
  -- at `Ψ_M θ` the score matrices are `headScoreK θ ℓ i (M ℓ)`, the value matrices unchanged
  obtain ⟨v, ha, hb, hc⟩ := hθ.exists_v
  have hS := keyMap_score_dpg M θ
  refine ⟨v, fun p => ?_, fun p q hpq r => ?_, fun p => ?_⟩
  · rw [← (hS p.1 p.2).1]; exact ha p
  · rw [← (hS p.1 p.2).1, ← (hS q.1 q.2).1]; exact hb p q hpq r
  · rw [← (hS p.1 p.2).2]; exact hc p

/-- **The conditions of the small-writes lemma with a position kernel are generic:** with
`d_in, d_out ≥ d ≥ 2`, heads of width `1 ≤ d_h ≤ d` and invertible matrices `R ℓ`, almost every
parameter satisfies `SmallWritesGenericAttentionPos θ R`. -/
theorem ae_smallWritesGenericAttentionPos
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det) :
    ∀ᵐ θ ∂μ, SmallWritesGenericAttentionPos θ R := by
  -- the rank conditions from `SmallWritesGenericAttention θ`; the clauses for `R` and `R * R`
  -- (invertible: `det (R R) = det R det R`) from the key replacements
  have hRR : ∀ ℓ, IsUnit (R ℓ * R ℓ).det := fun ℓ => by
    rw [Matrix.det_mul]; exact (hR ℓ).mul (hR ℓ)
  filter_upwards [ae_smallWritesGenericAttention μ hd hdIn hdOut hdh hdh0,
    ae_exists_v_dpg μ hd hdIn hdOut hdh hdh0 R hR,
    ae_exists_v_dpg μ hd hdIn hdOut hdh hdh0 (fun ℓ => R ℓ * R ℓ) hRR] with θ h0 h1 h2
  exact ⟨h0.rank_E, h0.rank_D, h0.rank_Q, h0.rank_K, h0.rank_V, h0.rank_O, h1, h2⟩


end Skips
