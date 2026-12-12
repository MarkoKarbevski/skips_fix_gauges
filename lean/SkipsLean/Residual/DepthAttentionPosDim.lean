import SkipsLean.Residual.DepthAttentionPosGeneric
import SkipsLean.Dimension.GenericRank

/-!
# Residual networks of attention blocks with a position kernel at any depth: the dimension

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2: "for almost all weights the residual network has functional
dimension `P − d_model² − s` without normalization […] and the skips raise the functional
dimension by at least `L d_model²`", with `s` "counting `d_h² + c_R` for every head".

Here, for `Arch.attentionPos sees id H dh K b` (`Network/AttentionPos.lean`) without
normalization, heads of width `1 ≤ d_h ≤ d` (any numbers of heads), `d_in, d_out ≥ d ≥ 2`, an
invertible matrix `R ℓ` for every block, a token `t` that sees itself and two other tokens
`s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ`, and a kernel such that every matrix
that commutes with `R ℓ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`; `c_ℓ` is the
dimension of the commutant of `R ℓ`:

* `ae_eventually_funDim_smallWrites_attentionPos`: the small-writes lemma at almost every `θ`;
* `ae_funDim_attentionPos_residual`: `fd = P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)` at almost every
  parameter;
* `ae_funDim_attentionPos_residual_ge_add`: the skips raise the functional dimension by at least
  `L d²`, when every block has total width `H d_h ≥ d`.
The cases of rotary embeddings and of a position bias alone:
`Residual/DepthAttentionRotary.lean`. Not stated here: pre-RMSNorm; networks that also have MLP
blocks.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-- **Small writes, attention blocks with a position kernel, at almost every parameter:** for
all small `τ ≠ 0`, `fd(θ_τ) = P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_eventually_funDim_smallWrites_attentionPos [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPos sees id H dh K b) 1 (θ.smallWrites τ)
          + (Fintype.card d ^ 2
            + ∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
        = Module.finrank ℝ
            (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- the continuous linear equivalence `ofPos` maps `μ` to an additive Haar measure, so the
  -- conditions of the proof hold at `θ.ofPos` for almost every `θ`
  let e : Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
    (Params.posEquiv K b).symm.toContinuousLinearEquiv
  filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable
    (ae_smallWritesGenericAttentionPos (μ.map e) hd hdIn hdOut hdh hdh0 R hR)] with θ hθ
  -- the small-writes lemma at `θ.ofPos`, and `θ = θ.ofPos.toPos`
  have h := eventually_funDim_smallWrites_attentionPos K b t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1
    hK2 hcomm (Params.ofPos θ) hθ
  rwa [Params.toPos_ofPos] at h

/-- **Theorem 2 of the note, residual networks without normalization:** at almost every
parameter the residual network of `L` attention blocks with the position kernel `K` has the
functional dimension `P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
theorem ae_funDim_attentionPos_residual [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh K b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  classical
  -- one parameter `θ₀` with the small-writes lemma, and one small `τ ≠ 0`:
  -- `fd(θ₀_τ) = P - d² - s_R`
  obtain ⟨θ₀, hθ₀⟩ := (ae_eventually_funDim_smallWrites_attentionPos K b μ hd hdIn hdOut hdh hdh0
    t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm).exists
  obtain ⟨τ, hτ⟩ := hθ₀.exists
  -- at almost every `θ`, `fd(θ) ≥ fd(θ₀_τ)` (analytic outputs) and `fd(θ) ≤ P - d² - s_R`
  filter_upwards [ae_funDim_ge (Arch.attentionPos sees id H dh K b) 1
      (fun ℓ => analyticOnNhd_f_attentionPos sees id H dh K b ℓ) analyticOnNhd_id μ
      (θ₀.smallWrites τ),
    ae_funDim_add_le_residual_attentionPos K b R hcomm μ hdIn hdh] with θ h1 h2
  omega

/-- **Theorem 2 of the note, the gain, without normalization:** if moreover every block has
total width `H d_h ≥ d`, at almost every parameter the skips raise the functional dimension by
at least `L d²`. -/
theorem ae_funDim_attentionPos_residual_ge_add [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh K b) 0 θ + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPos sees id H dh K b) 1 θ := by
  classical
  -- `fd₁ = P - d² - s_R` and `fd₀ ≤ P - (L + 1) d² - s_R`
  filter_upwards [ae_funDim_attentionPos_residual K b μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2
      htt ht1 ht2 R hR hK1 hK2 hcomm,
    ae_funDim_add_le_skipless_attentionPos K b R hcomm μ hdIn hdh hH] with θ h1 h2
  rw [add_one_mul] at h2
  omega

end Skips
