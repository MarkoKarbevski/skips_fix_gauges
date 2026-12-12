import SkipsLean.Residual.LocalIdentifiabilityTransformer
import SkipsLean.Residual.LocalIdentifiabilityAttentionPos
import SkipsLean.Residual.DepthTransformerPosGated
import SkipsLean.Residual.DepthTransformerPosGatedRMS

/-!
# Residual networks of attention blocks with a position kernel and gated blocks: identifiability

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2, last sentence: "So the network is locally identifiable up to its
symmetries (Corollary 4.9)", for the networks of Theorem 2: the attention blocks with rotary
embeddings "in any order with the MLP blocks allowed there". Skips paper, Corollary 4.9
(Residual networks are locally identifiable): "Let the blocks be analytic, with or without
pre-RMSNorm, and let `θ` be generic parameters of the residual network. Every `θ′` near `θ` with
the same function is obtained from `θ` by symmetries inside the blocks and by one matrix
`G ∈ G`, all close to the identity. The matrix `G` is the same at all hidden states".

Here for `Arch.attentionPosGated` (`Network/TransformerPos.lean`; with MLP blocks:
`Residual/LocalIdentifiabilityTransformerPos.lean`),
in the form of `Residual/LocalIdentifiabilityTransformer.lean` (the twin without a kernel) and
of `Residual/LocalIdentifiabilityAttentionPos.lean` (attention blocks with a kernel alone): the
symmetries of `θ` are written with `Params.sumOf`; the changes of basis inside the heads act on
the attention part `θ.sumFst` (seen as parameters of `Arch.attention` by `Params.ofPos`), the one
of the queries and keys commuting with `R ℓ`; the rescalings of the values of gated units act on
the second part `θ.sumSnd`; and one change of basis acts at all hidden states (orthogonal under
pre-RMSNorm).

* At one parameter with the functional dimension of Theorem 2 and the rank conditions:
  `exists_cob_heads_of_eval_eq_residual_attentionPosGated` and `…_rmsNorm`.
* At almost every parameter, for every activation with the conclusion of Lemma B.3
  (`GatedUnitsRescale`): `ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual` and
  `…_rmsNorm`; named for SwiGLU and GeGLU blocks.
* For rotary embeddings with the standard angles together with SwiGLU blocks.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ σ' : ℝ → ℝ} {ε : ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Attention blocks with a position kernel and gated blocks -/

/-- **From the equality condition to local identifiability, attention blocks with a position
kernel and gated blocks, without normalization, at one parameter:** if `E` has rank `d`, the query
and value matrices of every head have rank `d_h`, no value column of a gated unit vanishes, every
matrix that commutes with `R ℓ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`, and `θ` has the
functional dimension of Theorem 2 of the note, then every `θ'` near `θ` with the same function is
`θ` after changes of basis inside the heads, near the identity, with the one of the queries and
keys commuting with `R ℓ`, rescalings of the values of the gated units, near `1`, and the change
of basis by one invertible `G` near the identity at all hidden states. -/
theorem exists_cob_heads_of_eval_eq_residual_attentionPosGated
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0)
    (hfd : funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
          dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  sorry

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
gated blocks, without normalization:** under the hypotheses of
`ae_funDim_attentionPosGated_residual`, at almost every parameter `θ`, every `θ'` near `θ` with
the same function is `θ` after changes of basis inside the heads, near the identity, with the one
of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near
`1`, and the change of basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  sorry

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
SwiGLU blocks, without normalization:** at almost every parameter `θ`, every `θ'` near `θ` with
the same function is `θ` after changes of basis inside the heads, near the identity, with the one
of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near
`1`, and the change of basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual [DecidableEq T]
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees silu id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees silu id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  sorry

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
GeGLU blocks, without normalization:** at almost every parameter `θ`, every `θ'` near `θ` with the
same function is `θ` after changes of basis inside the heads, near the identity, with the one of
the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near `1`,
and the change of basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_geglu_residual [DecidableEq T]
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees gelu id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees gelu id H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees gelu id H dh hid K b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  sorry

/-- **From the equality condition to local identifiability, attention blocks with a position
kernel and gated blocks, under pre-RMSNorm with `ε > 0`, at one parameter:** if `E` has rank `d`,
the query and value matrices of every head have rank `d_h`, no value column of a gated unit
vanishes, every matrix that commutes with `R ℓ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`,
and `θ` has the functional dimension of Theorem 2 of the note, then every `θ'` near `θ` with the
same function is `θ` after changes of basis inside the heads, near the identity, with the one of
the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units, near `1`,
and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem exists_cob_heads_of_eval_eq_residual_attentionPosGated_rmsNorm (hε : 0 < ε)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hv : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0)
    (hfd : funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
          dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  sorry

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
gated blocks, under pre-RMSNorm with `ε > 0`:** under the hypotheses of
`ae_funDim_attentionPosGated_residual_rmsNorm`, at almost every parameter `θ`, every `θ'` near `θ`
with the same function is `θ` after changes of basis inside the heads, near the identity, with the
one of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units,
near `1`, and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual_rmsNorm [DecidableEq T]
    (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  sorry

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
SwiGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter `θ`, every `θ'` near
`θ` with the same function is `θ` after changes of basis inside the heads, near the identity, with
the one of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units,
near `1`, and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual_rmsNorm [DecidableEq T]
    (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees silu (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  sorry

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel and
GeGLU blocks, under pre-RMSNorm with `ε > 0`:** at almost every parameter `θ`, every `θ'` near `θ`
with the same function is `θ` after changes of basis inside the heads, near the identity, with the
one of the queries and keys commuting with `R ℓ`, rescalings of the values of the gated units,
near `1`, and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_geglu_residual_rmsNorm [DecidableEq T]
    (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees gelu (rmsNorm ε) H dh hid K b) 1 θ' x
          = eval (Arch.attentionPosGated sees gelu (rmsNorm ε) H dh hid K b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  sorry

end Skips

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Rotary embeddings with the standard angles, with SwiGLU blocks -/

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : Fin (n + 3) → Fin (n + 3) → Prop} [DecidableRel sees]
variable {H hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)] {ε : ℝ}

/-- **Theorem 2 of the note, local identifiability, for a transformer with rotary embeddings and
SwiGLU blocks, without normalization:** `L` blocks in any order, the attention blocks with heads
of width `d_h = 2 m_ℓ ≥ 2` and rotary embeddings with the standard angles, on the tokens at the
positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and itself. At almost every
parameter `θ`, every `θ'` near `θ` with the same function is `θ` after changes of basis inside the
heads, near the identity, with the one of the queries and keys commuting with the rotation,
rescalings of the values of the gated units, near `1`, and the change of basis by one invertible
`G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_swiglu_residual
    (m : Fin L → ℕ) (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix (Fin (n + 3)) dIn ℝ,
        eval (Arch.attentionPosGated sees silu id H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu id H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (Fin (m ℓ) × Fin 2) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix _ _ ℝ) * rotaryPow (standardAngle (m ℓ)) 1
                = rotaryPow (standardAngle (m ℓ)) 1 * (Kq ℓ i : Matrix _ _ ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos
                  (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b)
                (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G) := by
  sorry

/-- **Theorem 2 of the note, local identifiability, for a transformer with rotary embeddings and
SwiGLU blocks, under pre-RMSNorm with `ε > 0`:** `L` blocks in any order, the attention blocks
with heads of width `d_h = 2 m_ℓ ≥ 2` and rotary embeddings with the standard angles, on the
tokens at the positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and itself. At
almost every parameter `θ`, every `θ'` near `θ` with the same function is `θ` after changes of
basis inside the heads, near the identity, with the one of the queries and keys commuting with the
rotation, rescalings of the values of the gated units, near `1`, and the change of basis by one
orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_swiglu_residual_rmsNorm (hε : 0 < ε)
    (m : Fin L → ℕ) (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix (Fin (n + 3)) dIn ℝ,
        eval (Arch.attentionPosGated sees silu (rmsNorm ε) H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ' x
          = eval (Arch.attentionPosGated sees silu (rmsNorm ε) H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (Fin (m ℓ) × Fin 2) ℝ) (c : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix _ _ ℝ)) ∈ W
            ∧ c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix _ _ ℝ) * rotaryPow (standardAngle (m ℓ)) 1
                = rotaryPow (standardAngle (m ℓ)) 1 * (Kq ℓ i : Matrix _ _ ℝ))
            ∧ θ' = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos
                  (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b)
                (θ.sumSnd.rescale c)).cob (fun _ => Q) (fun _ => Q) := by
  sorry


end Skips
