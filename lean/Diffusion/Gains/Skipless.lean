import Diffusion.Gains.NormalizedLayer
import Diffusion.Gains.Theorem
import Diffusion.Skipless.Heads
import Diffusion.Skipless.Plain
import Diffusion.Skipless.Theorem

/-!
# The functional dimension without conditioning, without skips

Paper, (F2) in Section 2, for networks without skips: "For attention, `tanh`, GELU, SwiGLU and GeGLU
layers (scope in Appendix A) and almost all weights, the functional dimension of (1) is `Params -
(L + 1) d (d - 1)/2 - layer symmetries`". Appendix B.2: "Under pre-RMSNorm, (F2) holds for networks
in which queries and keys are normalized".

The upper bound is `GainRegular.ae_funDimOn_le` of `Gains/Theorem.lean`: the changes of basis and
the layer symmetries are flat and independent. The lower bound comes from weights that are good for
all layers (`Skipless/Theorem.lean`). For the kinds without gains their data is in the companion
library (`Skipless/Plain.lean`), for attention layers with normalized queries and keys in
`Skipless/Heads.lean`.

* `nonempty_layerData`: the data for all kinds of layers.
* `gainRegular`: the layers of the scope as the upper bounds use them.
* `ae_funDimOn_ofKinds_skipless`: **(F2) without skips,** for any mixture of the kinds of layers.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (LayerSpec LayerWts NetParams)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]

/-! ### The data of the layers -/

/-- **Every kind of layer in the scope has the data of the step,** with its layer symmetries. -/
theorem nonempty_layerData {ε : ℝ} (hε : 0 < ε) (hd : 2 ≤ Fintype.card d) {κ : GainKind T} {t : T}
    (hκ : κ.Scope d t false) : Nonempty (LayerData (κ.layer d) ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + κ.sym)) := by
  classical
  cases κ with
  | plain s => exact nonempty_layerData_plain hε hd hκ
  | normalized sees H dh K b R ν =>
    have hs := (hasSymmetries_normalized (d := d) hκ).analytic
    obtain ⟨⟨h1, h2⟩, ⟨-, hrefl, s₁, s₂, hK⟩, hν⟩ := hκ
    obtain ⟨F, q, hF, ⟨hq⟩, hS⟩ := exists_good_normalized (d := d) (b := b) hd hν h1 h2 hK
    exact nonempty_layerData_heads F hs normalizedValue hF hq hS (hrefl rfl) hK.ne₁ hK.ne₂
      hK.sees₁ hK.sees₂ hε

/-- **The layers are analytic** in their weights and their input together. -/
theorem GainKind.analyticOnNhd_layer {κ : GainKind T} {t : T} {skips : Bool}
    (hκ : κ.Scope d t skips) : AnalyticOnNhd ℝ
      (fun p : (κ.layer d).Wt × Matrix T d ℝ => (κ.layer d).out p.1 p.2) Set.univ := by
  -- the output is `f(γ, v W_read) W_write`, and `γ`, `v`, `W_read`, `W_write` are projections
  have h1 : AnalyticOnNhd ℝ (fun p : ((Matrix d κ.r ℝ × (κ.Γ → ℝ)) × Matrix κ.w d ℝ)
      × Matrix T d ℝ => (p.1.1.2, p.2 * p.1.1.1)) Set.univ :=
    (contDiff_fst.fst.snd (n := ⊤)).analyticOnNhd.prod (analyticOnNhd_matrix_mul
      (contDiff_snd (n := ⊤)).analyticOnNhd (contDiff_fst.fst.fst (n := ⊤)).analyticOnNhd)
  have h2 : AnalyticOnNhd ℝ (fun p : ((Matrix d κ.r ℝ × (κ.Γ → ℝ)) × Matrix κ.w d ℝ)
      × Matrix T d ℝ => κ.f p.1.1.2 (p.2 * p.1.1.1) * p.1.2) Set.univ :=
    analyticOnNhd_matrix_mul ((κ.analyticOnNhd_f hκ).comp h1 fun _ _ => Set.mem_univ _)
      (contDiff_fst.snd (n := ⊤)).analyticOnNhd
  exact h2

/-! ### The network -/

section Network

variable {κ : Fin L → GainKind T} {t : T} {skips : Bool}

omit [Fintype T] [DecidableEq d] in
/-- The scope of a layer asks for a write with at least `d` rows. -/
theorem GainKind.Scope.le_width {κ : GainKind T} (hκ : κ.Scope d t skips) :
    Fintype.card d ≤ Fintype.card κ.w := by
  cases κ with
  | plain s =>
    cases s with
    | attention sees H dh K b R => exact hκ.1.2.trans (Fintype.card_prod H dh).ge
    | tanh hid => exact hκ
    | gelu hid => exact hκ
    | swiglu hid => exact hκ
    | geglu hid => exact hκ
  | normalized sees H dh K b R ν => exact hκ.1.2.trans (Fintype.card_prod H dh).ge

/-- **The network with the layers `κ`, as the upper bounds use it.** -/
noncomputable def gainRegular {ε : ℝ} (hε : 0 < ε) (hκ : ∀ ℓ, (κ ℓ).Scope d t skips)
    (hd : 0 < Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    GainRegular (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut where
  ε := ε
  eps_pos := hε
  norm := rfl
  analytic ℓ := (κ ℓ).analyticOnNhd_f (hκ ℓ)
  le_dIn := hdIn
  le_dOut := hdOut
  le_width ℓ := (hκ ℓ).le_width
  syms := gainSyms _ κ hd hκ
  rigid ℓ := (κ ℓ).exists_rigid hd (hκ ℓ)

/-- The number of its layer symmetries. -/
theorem count_gainRegular {ε : ℝ} (hε : 0 < ε) (hκ : ∀ ℓ, (κ ℓ).Scope d t skips)
    (hd : 0 < Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    (gainRegular hε hκ hd hdIn hdOut).syms.count = ∑ ℓ, (κ ℓ).sym :=
  Finset.sum_congr rfl fun ℓ _ => (κ ℓ).finrank_alg_add_finrank_scal hd (hκ ℓ)

/-- **The weights of the network,** sorted layer by layer. -/
private noncomputable def sortWts_sl (χ : Matrix T d ℝ → Matrix T d ℝ) (κ : Fin L → GainKind T) :
    GainParams (GainArch.ofKinds χ κ) dIn dOut ≃ₗ[ℝ]
      NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).layer d) where
  toFun θ := (θ.1.E, fun ℓ => ((θ.1.read ℓ, θ.2 ℓ), θ.1.write ℓ), θ.1.D)
  invFun q := (⟨q.1, fun ℓ => (q.2.1 ℓ).1.1, fun ℓ => (q.2.1 ℓ).2, q.2.2⟩,
    fun ℓ => (q.2.1 ℓ).1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq d] in
/-- **The two networks agree:** the network (1) with gains and without skips is the network of
`Skipless/Defs.lean` at the sorted weights. -/
private theorem eval_eq_skiplessFam (ε : ℝ)
    (θ : GainParams (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut) (x : Matrix T dIn ℝ) :
    (GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 0 θ x
      = skiplessFam (fun ℓ => (κ ℓ).layer d) ε (sortWts_sl (rmsNorm ε) κ θ) x := by
  -- the hidden states agree, layer by layer
  have h : ∀ ℓ, (GainArch.ofKinds (d := d) (rmsNorm ε) κ).hidden 0 θ x ℓ
      = skiplessHidden (fun ℓ => (κ ℓ).layer d) ε (sortWts_sl (rmsNorm ε) κ θ).2.1
          (x * θ.1.E) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [GainArch.hidden_zero, skiplessHidden_zero]
    | succ ℓ ih =>
      rw [GainArch.hidden_succ, skiplessHidden_succ, ← ih, Pi.zero_apply, Matrix.mul_zero, zero_add]
      rfl
  rw [GainArch.eval, h]
  rfl

/-- **(F2) without skips,** under pre-RMSNorm with `ε > 0`: "for attention, `tanh`, GELU, SwiGLU and
GeGLU layers (scope in Appendix A) and almost all weights, the functional dimension of […] is
`Params - (L + 1) d (d - 1)/2 - layer symmetries`", for any mixture of these kinds and of attention
layers with normalized queries and keys. -/
theorem ae_funDimOn_ofKinds_skipless {ε : ℝ} (hε : 0 < ε) (κ : Fin L → GainKind T) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t false) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (GainParams (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimOn ((GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 0) θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (GainParams (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut) := by
  have : Nonempty T := ⟨t⟩
  let N := gainRegular hε hκ (by omega) hdIn hdOut
  have hcount : N.syms.count = ∑ ℓ, (κ ℓ).sym :=
    count_gainRegular hε hκ (by omega) hdIn hdOut
  -- the outputs are analytic in the weights
  have han := GainArch.analyticOnNhd_eval (dIn := dIn) (dOut := dOut)
    (A := GainArch.ofKinds (d := d) (rmsNorm ε) κ) (fun ℓ => (κ ℓ).analyticOnNhd_f (d := d) (hκ ℓ))
    (analyticOnNhd_rmsNorm hε) 0
  -- weights at which there are not more flat directions
  obtain ⟨θ', hθ'⟩ := exists_finrank_flatOn_skiplessFam_le (dIn := dIn) (dOut := dOut)
    (fun ℓ => (κ ℓ).layer d) (fun ℓ => (κ ℓ).sym) hε hdIn hdOut
    (fun ℓ => GainKind.analyticOnNhd_layer (d := d) (hκ ℓ))
    fun ℓ => nonempty_layerData (d := d) hε hd (hκ ℓ)
  let Φ := (sortWts_sl (d := d) (dIn := dIn) (dOut := dOut)
    (rmsNorm ε) κ).toContinuousLinearEquiv
  have heval : (GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 0
      = fun θ => skiplessFam (dIn := dIn) (dOut := dOut) (fun ℓ => (κ ℓ).layer d) ε (Φ θ) :=
    funext fun θ => funext fun x => eval_eq_skiplessFam ε θ x
  have hflat : Module.finrank ℝ (flatOn ((GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 0)
      (Φ.symm θ')) ≤ (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym := by
    refine le_trans ?_ hθ'
    -- the sorting maps the flat directions of the one network to those of the other
    refine LinearMap.finrank_le_finrank_of_injective
      (f := Φ.toLinearEquiv.toLinearMap.restrict (q := flatOn (skiplessFam (dIn := dIn)
        (dOut := dOut) (fun ℓ => (κ ℓ).layer d) ε) θ') fun η hη => ?_)
      fun η η' h => Subtype.ext (Φ.injective (congrArg Subtype.val h))
    refine mem_flatOn.2 fun x => ?_
    have h := mem_flatOn.1 hη x
    rw [heval] at h
    have h2 := Φ.comp_right_fderiv
      (f := fun q => skiplessFam (dIn := dIn) (dOut := dOut) (fun ℓ => (κ ℓ).layer d) ε q x)
      (x := Φ.symm θ')
    rw [Φ.apply_symm_apply] at h2
    exact (DFunLike.congr_fun h2 η).symm.trans h
  have h0 := funDimOn_add_finrank_flatOn _ (Φ.symm θ') fun x =>
    (han x (Φ.symm θ') (Set.mem_univ _)).differentiableAt
  filter_upwards [N.ae_funDimOn_le false μ, ae_funDimOn_ge μ _ han (Φ.symm θ')] with θ h1 h2
  rw [hcount, basisDim] at h1
  simp only [Bool.false_eq_true, ite_false] at h1
  have h1' : funDimOn ((GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 0) θ
      + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym)
      ≤ Module.finrank ℝ (GainParams (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut) := h1
  omega

end Network

end Diffusion
