import SkipsLean.Residual.DepthAttentionPosRMS
import SkipsLean.Residual.DepthAttentionRMSDim

/-!
# Residual networks of attention blocks with a position kernel under pre-RMSNorm: the dimension

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2: "for almost all weights the residual network has functional
dimension […] `P − d_model (d_model − 1)/2 − s` under pre-RMSNorm with `ε > 0`. […] the skips
raise the functional dimension by at least […] `L d_model (d_model − 1)/2`"; Theorem 1 (ii) is
its case of one block.

Here, for `Arch.attentionPos sees (rmsNorm ε) H dh K b` with `ε > 0`, heads of width
`1 ≤ d_h ≤ d` (any numbers of heads), `d_in, d_out ≥ d ≥ 2`, an invertible matrix `R ℓ` for
every block, a token `t` that sees itself and two other tokens `s₁`, `s₂` with
`K ℓ t s₁ = R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ`, and a kernel such that every matrix that commutes
with `R ℓ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`:

* `ae_smallWritesGenericAttentionPosRMS`: the conditions of the proof hold at almost every `θ`;
* `ae_eventually_funDim_smallWrites_attentionPos_rmsNorm`: the small-writes lemma;
* `ae_funDim_attentionPos_residual_rmsNorm`: `fd = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`;
* `ae_funDim_attentionPos_residual_rmsNorm_ge_add`: the skips raise the functional dimension by
  at least `L d(d−1)/2`, when every block has total width `H d_h ≥ d`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] {ε : ℝ}

/-! ### Helpers: the key replacement `W_K ↦ W_K (M ℓ)^⊤` -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `keyMap_dpg` of `Residual/DepthAttentionPosGeneric.lean`): the parameters with
the key matrix `W_K` of every head of block `ℓ` replaced by `W_K (M ℓ)^⊤`. -/
private def keyMap_prd {χ : Matrix T d ℝ → Matrix T d ℝ} (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  E := θ.E
  read ℓ := Matrix.of fun a p => Sum.elim (fun k => θ.read ℓ a (p.1, Sum.inl k))
    (Sum.elim (fun k => ∑ k', θ.read ℓ a (p.1, Sum.inr (Sum.inl k')) * M ℓ k k')
      (fun k => θ.read ℓ a (p.1, Sum.inr (Sum.inr k)))) p.2
  write := θ.write
  D := θ.D

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: replacing the keys by `M'` and then by `M` replaces them by `M M'`. -/
private theorem keyMap_comp_prd {χ : Matrix T d ℝ → Matrix T d ℝ}
    (M M' : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    keyMap_prd M (keyMap_prd M' θ) = keyMap_prd (fun ℓ => M ℓ * M' ℓ) θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
  ext a ⟨i, k | k | k⟩
  · rfl
  · simp only [keyMap_prd, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring)
  · rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: replacing the keys by `1` changes nothing. -/
private theorem keyMap_one_prd {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    keyMap_prd (fun _ => 1) θ = θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
  ext a ⟨i, k | k | k⟩
  · rfl
  · simp [keyMap_prd, Matrix.one_apply]
  · rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the key replacement is linear. -/
private def keyLin_prd {χ : Matrix T d ℝ → Matrix T d ℝ} (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
  toFun := keyMap_prd M
  map_add' θ η := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
    ext a ⟨i, k | k | k⟩
    · rfl
    · simp [keyMap_prd, add_mul, Finset.sum_add_distrib]
    · rfl
  map_smul' c θ := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
    ext a ⟨i, k | k | k⟩
    · rfl
    · simp [keyMap_prd, Finset.mul_sum, mul_assoc]
    · rfl

/-- Helper: for an invertible family `M`, the key replacement is a continuous linear
equivalence (its inverse replaces the keys by `M'`). -/
private noncomputable def keyCLE_prd {χ : Matrix T d ℝ → Matrix T d ℝ}
    (M M' : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (h1 : ∀ ℓ, M ℓ * M' ℓ = 1) (h2 : ∀ ℓ, M' ℓ * M ℓ = 1) :
    Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut ≃L[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut :=
  (LinearEquiv.ofLinearMap (keyLin_prd M) (keyLin_prd M')
    (LinearMap.ext fun θ => by
      show keyMap_prd M (keyMap_prd M' θ) = θ
      rw [keyMap_comp_prd]; simp only [h1]; exact keyMap_one_prd θ)
    (LinearMap.ext fun θ => by
      show keyMap_prd M' (keyMap_prd M θ) = θ
      rw [keyMap_comp_prd]; simp only [h2]; exact keyMap_one_prd θ)).toContinuousLinearEquiv

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: after the key replacement by `M`, the score matrix of head `i` of block `ℓ` on the
model space is `headScoreModelK θ ℓ i (M ℓ)` and its value matrix is unchanged. -/
private theorem keyMap_score_prd {χ : Matrix T d ℝ → Matrix T d ℝ}
    (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) (ℓ : Fin L)
    (i : H ℓ) :
    headScoreModel (keyMap_prd M θ) ℓ i = headScoreModelK θ ℓ i (M ℓ) ∧
    headValueModel (keyMap_prd M θ) ℓ i = headValueModel θ ℓ i := by
  -- the key matrix becomes `W_K (M ℓ)^⊤`, the query matrix is unchanged
  have hK : ((keyMap_prd M θ).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inr (Sum.inl k)))
      = ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inl k))) * (M ℓ)ᵀ := by
    ext a k
    simp [keyMap_prd, Matrix.mul_apply]
  have hQ : ((keyMap_prd M θ).read ℓ).submatrix id (fun k : dh ℓ => (i, Sum.inl k))
      = ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)) := rfl
  refine ⟨?_, rfl⟩
  rw [headScoreModel, headScoreModelK, hK, hQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Helper: for an invertible family `M`, at almost every `θ` the clause `exists_v` holds for
the matrices `headScoreModelK θ ℓ i (M ℓ)`: `SmallWritesGenericAttentionRMS` at the parameters
with the keys `W_K (M ℓ)^⊤`, which are generic as the key replacement is a linear bijection. -/
private theorem ae_exists_v_prd
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hM : ∀ ℓ, IsUnit (M ℓ).det) :
    ∀ᵐ θ ∂μ, ∃ v : d → ℝ, (∀ p : (Σ ℓ, H ℓ), headScoreModelK θ p.1 p.2 (M p.1) *ᵥ v ≠ 0)
      ∧ (∀ p q : (Σ ℓ, H ℓ), p ≠ q → ∀ r : ℝ, headScoreModelK θ p.1 p.2 (M p.1) *ᵥ v
          ≠ r • (headScoreModelK θ q.1 q.2 (M q.1) *ᵥ v))
      ∧ (∀ p : (Σ ℓ, H ℓ), v ᵥ* headValueModel θ p.1 p.2 ≠ 0) := by
  -- the family `M` and its inverse family
  have h1 : ∀ ℓ, M ℓ * (M ℓ)⁻¹ = 1 := fun ℓ => Matrix.mul_nonsing_inv _ (hM ℓ)
  have h2 : ∀ ℓ, (M ℓ)⁻¹ * M ℓ = 1 := fun ℓ => Matrix.nonsing_inv_mul _ (hM ℓ)
  -- the key replacement `Ψ_M` is a continuous linear equivalence, so `μ.map Ψ_M` is Haar and
  -- the conditions of `SmallWritesGenericAttentionRMS` hold at `Ψ_M θ` for almost every `θ`
  let Ψ := keyCLE_prd (T := T) (d := d) (sees := sees) (χ := rmsNorm ε) (H := H)
    (dIn := dIn) (dOut := dOut) M (fun ℓ => (M ℓ)⁻¹) h1 h2
  have hg := ae_smallWritesGenericAttentionRMS (μ.map Ψ) hd hdIn hdOut hdh hdh0
  filter_upwards [ae_of_ae_map Ψ.continuous.measurable.aemeasurable hg] with θ hθ
  -- at `Ψ_M θ` the score matrices are `headScoreModelK θ ℓ i (M ℓ)`, the value matrices
  -- unchanged
  obtain ⟨v, ha, hb, hc⟩ := hθ.exists_v
  have hS := keyMap_score_prd M θ
  refine ⟨v, fun p => ?_, fun p q hpq r => ?_, fun p => ?_⟩
  · rw [← (hS p.1 p.2).1]; exact ha p
  · rw [← (hS p.1 p.2).1, ← (hS q.1 q.2).1]; exact hb p q hpq r
  · rw [← (hS p.1 p.2).2]; exact hc p

/-- **The conditions of the small-writes lemma under pre-RMSNorm with a position kernel are
generic:** with `d_in, d_out ≥ d ≥ 2`, heads of width `1 ≤ d_h ≤ d` and invertible matrices
`R ℓ`, almost every parameter satisfies `SmallWritesGenericAttentionPosRMS θ R`. -/
theorem ae_smallWritesGenericAttentionPosRMS
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det) :
    ∀ᵐ θ ∂μ, SmallWritesGenericAttentionPosRMS θ R := by
  -- the rank conditions from `SmallWritesGenericAttentionRMS θ`; the clauses for `R` and
  -- `R * R` (invertible: `det (R R) = det R det R`) from the key replacements
  have hRR : ∀ ℓ, IsUnit (R ℓ * R ℓ).det := fun ℓ => by
    rw [Matrix.det_mul]; exact (hR ℓ).mul (hR ℓ)
  filter_upwards [ae_smallWritesGenericAttentionRMS μ hd hdIn hdOut hdh hdh0,
    ae_exists_v_prd μ hd hdIn hdOut hdh hdh0 R hR,
    ae_exists_v_prd μ hd hdIn hdOut hdh hdh0 (fun ℓ => R ℓ * R ℓ) hRR] with θ h0 h1 h2
  exact ⟨h0.rank_E, h0.rank_D, h0.rank_Q, h0.rank_K, h0.rank_V, h0.rank_O, h1, h2⟩

variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-- **Small writes under pre-RMSNorm, attention blocks with a position kernel, at almost every
parameter:** for all small `τ ≠ 0`, `fd(θ_τ) = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_eventually_funDim_smallWrites_attentionPos_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ.smallWrites τ)
          + (Fintype.card d * (Fintype.card d - 1) / 2
            + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ
            (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
              dIn dOut) := by
  -- the continuous linear equivalence `ofPos` maps `μ` to an additive Haar measure, so the
  -- conditions of the proof hold at `θ.ofPos` for almost every `θ`
  let e : Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut :=
    (Params.posEquiv K b).symm.toContinuousLinearEquiv
  filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable
    (ae_smallWritesGenericAttentionPosRMS (μ.map e) hd hdIn hdOut hdh hdh0 R hR)] with θ hθ
  -- the small-writes lemma at `θ.ofPos`, and `θ = θ.ofPos.toPos`
  have h := eventually_funDim_smallWrites_attentionPos_rmsNorm K b hε t s₁ s₂ h1 h2 htt ht1
    ht2 R hR hK1 hK2 hcomm (Params.ofPos θ) hθ
  rwa [Params.toPos_ofPos] at h

/-- **Theorem 2 of the note, residual networks under pre-RMSNorm** (Theorem 1 (ii) for one
block): with `ε > 0`, at almost every parameter the residual network of `L` attention blocks
with the position kernel `K` has the functional dimension
`P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPos_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
            dIn dOut) := by
  classical
  -- one parameter `θ₀` with the small-writes lemma, and one small `τ ≠ 0`:
  -- `fd(θ₀_τ) = P - d(d-1)/2 - s_R`
  obtain ⟨θ₀, hθ₀⟩ := (ae_eventually_funDim_smallWrites_attentionPos_rmsNorm K b hε μ hd hdIn
    hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm).exists
  obtain ⟨τ, hτ⟩ := hθ₀.exists
  -- at almost every `θ`, `fd(θ) ≥ fd(θ₀_τ)` (analytic outputs) and
  -- `fd(θ) ≤ P - d(d-1)/2 - s_R`
  filter_upwards [ae_funDim_ge (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1
      (fun ℓ => analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
      (analyticOnNhd_rmsNorm hε) μ (θ₀.smallWrites τ),
    ae_funDim_add_le_residual_attentionPos_rmsNorm K b R ε hcomm μ hdIn hdh] with θ h1 h2
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hτ h2 ⊢
  omega

/-- **Theorem 2 of the note, the gain under pre-RMSNorm:** if moreover every block has total
width `H d_h ≥ d`, at almost every parameter the skips raise the functional dimension by at
least `L d(d−1)/2`. -/
theorem ae_funDim_attentionPos_residual_rmsNorm_ge_add [DecidableEq T] (hε : 0 < ε)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 θ := by
  classical
  -- `fd₁ = P - d(d-1)/2 - s_R` and `fd₀ ≤ P - (L + 1) d(d-1)/2 - s_R`
  filter_upwards [ae_funDim_attentionPos_residual_rmsNorm K b hε μ hd hdIn hdOut hdh hdh0 t s₁
      s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm,
    ae_funDim_add_le_skipless_attentionPos_rmsNorm K b R ε hcomm μ hdIn hdh hH] with θ h1 h2
  rw [add_one_mul] at h2
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at h1 h2 ⊢
  omega

end Skips
