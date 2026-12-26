import HyperLatent.Layers.Rotary
import HyperLatent.Layers.Units
import HyperLatent.Layers.Attention
import HyperLatent.Latent.FreeForm
import HyperLatent.Latent.Directions
import HyperLatent.Latent.Direct
import HyperLatent.Networks.Static
import HyperLatent.Manifold.FunDim

/-!
# Theorems 2, 4 and 5 for the layers of the paper

Paper "Which Parameters of Hyper-Connections and Latent Attention Are Redundant?" The functional
dimension of residual networks, of static hyper-connections and of mHC whose layers are "MLA,
attention, `tanh`, GELU, SwiGLU or GeGLU layers, in any number and order (scope in Appendix A)".

A network is given by its kinds of layers `κ ℓ` (`LayerKind`, `HyperLatent/Layers/Kinds.lean`), all
in the scope for the same token `t`. Its weights are a point `θ` of the space `NetParams`, whose
dimension `Module.finrank ℝ (NetParams …)` is the number `Params` of parameters. The functional
dimension at `θ` is `Skips.funDimOf F θ`, the largest rank of the Jacobian of
`θ ↦ (F θ x_1, …, F θ x_m)` over all finite batches of inputs. "For almost all weights" is `∀ᵐ θ ∂μ`
for any additive Haar measure `μ` on the weights, such as the Lebesgue measure.

* `LayerKind.exists_freeForm`, `LayerKind.hasSymmetries`: every kind has the two properties from
  which the theorems follow.
* `functionalDimension_residual`: **Theorem 2** (and (F3) of Section 2).
* `exists_flat_dense_le`: **Lemma 12.**
* `functionalDimension_static`, `functionalDimension_static_eq_add`,
  `functionalDimension_doublyStochastic`: **Theorem 4.**
* `functionalDimension_mhc`: **Theorem 5.**

The layers of the paper with rotary embeddings, their scope and their numbers of layer symmetries
are in `HyperLatent/Layers/Rotary.lean`. `HyperLatent/PaperForms.lean` has the theorems with the
widths, the scope and the counts written out.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ}

namespace LayerKind

/-- **Every layer in the scope has a free form at some weights:** its attention weights and the
outputs of its hidden units can be treated as independent numbers, and then only its symmetries do
not move its output (Lemma 6, Lemmas 10 and 11, and the steps "Hidden units", "Heads" and "One MLA
layer" of the proof of Theorem 2). -/
theorem exists_freeForm (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T) (h : κ.Scope d t)
    (e₀ : d → ℝ) (he : e₀ ≠ 0) : ∃ q, Nonempty (FreeForm (κ.spec d) q t e₀ κ.sym) := by
  cases κ with
  | attention sees H dh K b Rot =>
    exact exists_freeForm_attention sees H dh K b Rot hd h.1 h.2.1 t h.2.2.1 h.2.2.2.1
      h.2.2.2.2.2 e₀
  | tanh hid => exact exists_freeForm_tanh hid hd h t e₀ he
  | gelu hid => exact exists_freeForm_gelu hid hd h t e₀ he
  | swiglu hid => exact exists_freeForm_swiglu hid hd h t e₀ he
  | geglu hid => exact exists_freeForm_geglu hid hd h t e₀ he
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h2, h3, h4, h5, h6, h7, h8, hν, hν', ht, hR, hR1, -⟩ := h
    exact exists_freeForm_mla sees K Rot ν ν' hν hν' h2 h3 h4 h5 h6 h7 h8 t ht hR hR1 e₀
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h2, h4, h7, h8, hν, ht, hR, hR1, -⟩ := h
    exact exists_freeForm_direct sees K Rot ν hν h2 h4 h7 h8 t ht hR hR1 e₀

/-- **The symmetries of every layer in the scope,** as the upper bounds use them. -/
theorem hasSymmetries (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T) (h : κ.Scope d t) :
    (κ.spec d).HasSymmetries κ.sym := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  cases κ with
  | attention sees H dh K b Rot =>
    exact hasSymmetries_attention sees H dh K b Rot h.1 h.2.2.2.2.1
  | tanh hid => exact hasSymmetries_mlp Real.tanh Skips.analyticOnNhd_tanh hid
  | gelu hid => exact hasSymmetries_mlp Skips.gelu Skips.analyticOnNhd_gelu hid
  | swiglu hid => exact hasSymmetries_gated Skips.silu Skips.analyticOnNhd_silu hid
  | geglu hid => exact hasSymmetries_gated Skips.gelu Skips.analyticOnNhd_gelu hid
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h2, h3, -, -, h6, h7, -, hν, hν', -, hR, -, hK⟩ := h
    exact hasSymmetries_mla sees K Rot ν ν' hν hν' h2 h3 h6 h7 hR hK
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h2, -, h7, -, hν, -, hR, -, hK⟩ := h
    exact hasSymmetries_direct sees K Rot ν hν h2 h7 hR hK

end LayerKind

/-- **Theorem 2 (Nothing else is redundant in latent attention).** "Let the layers of a residual
network be MLA, attention, `tanh`, GELU, SwiGLU or GeGLU layers, in any number and order (scope in
Appendix A). For almost all weights, its functional dimension is `Params - d² - layer symmetries`
without normalization and `Params - d (d - 1)/2 - layer symmetries` under pre-RMSNorm."

`χ` is `.none`, or `.rms ε` with an own constant `ε ℓ > 0` for the RMSNorm of every layer and of the
readout, and `χ.dim d` is `d²` or `d (d - 1)/2`. -/
theorem functionalDimension_residual (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (fun ℓ => (κ ℓ).spec d) χ) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d)) :=
  ae_funDimOf_residualFam _ (fun ℓ => (κ ℓ).sym) χ hχ hd hIn hOut
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t
    (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ)) μ

/-- **Lemma 12 (Dense connections)** for the layers of the paper: "There are weights of the layers,
of `E` and of `D` such that the flat directions of the dense network at `C = (1, …, 1)` form a space
of dimension at most `dim 𝔤 + layer symmetries + ϱ`", where `ϱ` is `connRho χ`. -/
theorem exists_flat_dense_le (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) :
    ∃ θ₀ : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d), Module.finrank ℝ
      (flatOf (denseFam (fun ℓ => (κ ℓ).spec d) χ) ((θ₀.1, (θ₀.2.1, 1), θ₀.2.2) :
          NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ))))
      ≤ χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym + connRho χ :=
  exists_finrank_flatOf_denseFam_le _ (fun ℓ => (κ ℓ).sym) hχ hd hIn hOut
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ))

/-- **Theorem 4 (Functional dimension with static hyper-connections),** the values: at almost all
weights the functional dimension with `n` streams is that of the residual network with the same
layers, `dim θ - dim 𝔤 - layer symmetries`, plus `staticRise χ n`, which is `e(n, L)` without
normalization and `e(n, L) + L` under pre-RMSNorm. Here `dim θ` is the number of parameters of the
residual network. -/
theorem functionalDimension_static (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (staticFam (fun ℓ => (κ ℓ).spec d) χ n) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
        + staticRise χ n :=
  ae_funDimOf_staticFam _ (fun ℓ => (κ ℓ).sym) χ hχ hd hIn hOut
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t
    (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ)) hn hL μ

/-- **Theorem 4, in the words of the paper:** "For almost all weights, static hyper-connections with
`n` streams raise the functional dimension of the residual network (1) with the same layers by
`e(n, L)` without normalization, and by `e(n, L) + L` under pre-RMSNorm." -/
theorem functionalDimension_static_eq_add (κ : Fin L → LayerKind T) (χ : HiddenNorm L)
    (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)))
    [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ', Skips.funDimOf (staticFam (fun ℓ => (κ ℓ).spec d) χ n) θ
      = Skips.funDimOf (residualFam (fun ℓ => (κ ℓ).spec d) χ) θ' + staticRise χ n := by
  filter_upwards [functionalDimension_static κ χ hχ hd hIn hOut t hκ hn hL μ] with θ hθ
  filter_upwards [functionalDimension_residual κ χ hχ hd hIn hOut t hκ μ'] with θ' hθ'
  omega

/-- **Theorem 4, the last sentence:** "The same holds if the `A_ℓ` are doubly stochastic matrices
with positive entries, `a_ℓ ∈ (0, 1)^{1 × n}` and `b_ℓ ∈ (0, 2)^{n × 1}`." The parameters are the
read and write weights and mixing matrices whose rows and columns add up to one; those of the
sentence are an open set of them. -/
theorem functionalDimension_doublyStochastic (κ : Fin L → LayerKind T) (χ : HiddenNorm L)
    (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hn : 0 < n)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × DSConn n L)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (dsFam (fun ℓ => (κ ℓ).spec d) χ n) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
        + staticRise χ n :=
  ae_funDimOf_dsFam _ (fun ℓ => (κ ℓ).sym) χ hχ hd hIn hOut
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t
    (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ)) hn μ

/-- **Theorem 5 (Functional dimension of mHC).** "Let the layers be those of Theorem 2, under
pre-RMSNorm, with `L ≥ 2` and the connections (7). For almost all weights, the functional dimension
is `Params - d (d - 1)/2 - layer symmetries - R`, where `R` is the number of redundant connection
parameters", `mhcRedundant n d L`. The statement holds for `L = 1` as well, with the number `R` that
Appendix D gives for this case. Every RMSNorm has its own constant: `ε ℓ` on the hidden state `ℓ`,
which the next layer or the readout reads, and `εg ℓ` in the gates of the layer `ℓ`. -/
theorem functionalDimension_mhc (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + mhcRedundant n (Fintype.card d) L)
      = Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) :=
  ae_funDimOf_mhcFam _ (fun ℓ => (κ ℓ).sym) hε hεg hn hL (by omega) hIn hOut
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) t
    (fun ℓ => (κ ℓ).exists_freeForm hd t (hκ ℓ)) μ

end HyperLatent
