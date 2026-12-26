import Diffusion.Gains.NormalizedLayer
import HyperLatent.Layers.Attention
import HyperLatent.Layers.Units
import HyperLatent.Networks.Residual

/-!
# The functional dimension without conditioning, with skips

Paper, (F2) in Section 2, for residual networks: "For attention, `tanh`, GELU, SwiGLU and GeGLU
layers (scope in Appendix A) and almost all weights, the functional dimension of (1) is `Params - d
(d - 1)/2 - layer symmetries`". Appendix B.2: "Under pre-RMSNorm, (F2) holds for networks in which
queries and keys are normalized".

The proof is that of `HyperLatent`: a residual network of any layers with the two properties
`LayerSpec.HasSymmetries` and `FreeForm` has this functional dimension (`ae_funDimOf_residualFam`).
For the kinds without gains both are in `HyperLatent/Layers/`, for attention layers with normalized
queries and keys in `Gains/NormalizedLayer.lean`.

* `ae_funDimOn_ofKinds_residual`: **(F2) with skips,** for any mixture of the kinds of layers.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (Generically LayerSpec FreeForm)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]

/-! ### The layers -/

/-- The columns of the read of an attention layer, sorted into the families `W_Q`, `W_K` and `W_V`
of its heads. -/
private def headReads (d H dh : Type) : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ ≃ₗ[ℝ]
    (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) where
  toFun W := (fun i => Matrix.of fun a k => W a (i, Sum.inl k),
    fun i => Matrix.of fun a k => W a (i, Sum.inr (Sum.inl k)),
    fun i => Matrix.of fun a k => W a (i, Sum.inr (Sum.inr k)))
  invFun q := Matrix.of fun a p =>
    Sum.elim (q.1 p.1 a) (Sum.elim (q.2.1 p.1 a) (q.2.2 p.1 a)) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv W := by
    ext a ⟨i, k | k | k⟩ <;> rfl
  right_inv _ := rfl

omit [DecidableEq T] [DecidableEq d] in
/-- The map of an attention layer of `HyperLatent` is that of `Skips.PosBlockSpec`. -/
private theorem attentionMap_headReads (sees : T → T → Prop) [DecidableRel sees] {H dh : Type}
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (R : Matrix dh dh ℝ) (W : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (v : Matrix T d ℝ) :
    HyperLatent.attentionMap sees K b (headReads d H dh W) v
      = (PosBlockSpec.attention sees H dh K b R).f (v * W) := by
  ext t ⟨i, k⟩
  -- the scores of the head `i` are the same: `q K k^⊤` is a double sum
  have h : posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (v * (headReads d H dh W).1 i)
      (v * (headReads d H dh W).2.1 i)
      = Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
          * (∑ j, ∑ j', (v * W) t' (i, Sum.inl j) * K t' s' j j'
              * (v * W) s' (i, Sum.inr (Sum.inl j'))) + b i t' s' := by
    ext t' s'
    refine congrArg (fun z => (Real.sqrt (Fintype.card dh))⁻¹ * z + b i t' s') ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ => (mul_assoc _ _ _).symm
  show ∑ s, attnWeights sees (posScores _ K (b i) _ _) t s * _ = ∑ s, attnWeights sees _ t s * _
  rw [h]
  rfl

/-- The columns of the read of a gated layer, sorted into the gate and the value matrix. -/
private def gateReads (d hid : Type) :
    Matrix d (hid ⊕ hid) ℝ ≃ₗ[ℝ] Matrix d hid ℝ × Matrix d hid ℝ where
  toFun W := (Matrix.of fun a j => W a (Sum.inl j), Matrix.of fun a j => W a (Sum.inr j))
  invFun q := Matrix.of fun a j => Sum.elim (q.1 a) (q.2 a) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv W := by
    ext a (j | j) <;> rfl
  right_inv _ := rfl

/-- **The layer `κ` as a layer of `HyperLatent`:** its weights are those of the layer `s`, sorted
in another way by `e`, and `s` has the two properties that the theorem on residual networks uses,
with the symmetries of `κ`. -/
private structure AsLayer (d : Type) [Fintype d] [DecidableEq d] (κ : GainKind T) (t : T) where
  s : LayerSpec T d
  e : ((Matrix d κ.r ℝ × (κ.Γ → ℝ)) × Matrix κ.w d ℝ) ≃ₗ[ℝ] s.Wt
  out_eq : ∀ p v, s.out (e p) v = κ.f p.1.2 (v * p.1.1) * p.2
  syms : s.HasSymmetries κ.sym
  free : ∀ e₀ : d → ℝ, e₀ ≠ 0 → ∃ q, Nonempty (FreeForm s q t e₀ κ.sym)

/-- The weights of a layer without gains, sorted by a linear equivalence `e` of its read: the
family of gains is empty and can be dropped. -/
private def plainWts (s : PosBlockSpec T) {In : Type} [AddCommGroup In] [Module ℝ In]
    (e : Matrix d s.r ℝ ≃ₗ[ℝ] In) :
    ((Matrix d s.r ℝ × (Empty → ℝ)) × Matrix s.w d ℝ) ≃ₗ[ℝ] In × Matrix s.w d ℝ where
  toFun p := (e p.1.1, p.2)
  invFun q := ((e.symm q.1, 0), q.2)
  map_add' p q := Prod.ext (e.map_add p.1.1 q.1.1) rfl
  map_smul' c p := Prod.ext (e.map_smul c p.1.1) rfl
  left_inv p := Prod.ext (Prod.ext (e.symm_apply_apply p.1.1) (Subsingleton.elim _ _)) rfl
  right_inv q := Prod.ext (e.apply_symm_apply q.1) rfl

/-- **Every kind of layer in the scope is a layer of `HyperLatent`** with the two properties. -/
private theorem exists_asLayer (hd : 2 ≤ Fintype.card d) {κ : GainKind T} {t : T} {skips : Bool}
    (hκ : κ.Scope d t skips) : Nonempty (AsLayer d κ t) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  cases κ with
  | normalized sees H dh K b R ν =>
    -- the inner weights of the layer are the read and the gains, as they stand
    exact ⟨⟨normalizedLayer d sees H dh K b R ν, LinearEquiv.refl ℝ _, fun _ _ => rfl,
      hasSymmetries_normalized hκ, fun e₀ _ => exists_freeForm_normalized hd hκ e₀⟩⟩
  | plain s =>
    cases s with
    | attention sees H dh K b R =>
      obtain ⟨⟨h1, h2⟩, htt, -, s₁, s₂, hK⟩ := hκ
      -- there are coordinates in the heads
      have hHdh : 0 < Fintype.card H * Fintype.card dh := by omega
      have hdh : Nonempty dh := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left hHdh)
      -- the conditions on the tokens, as `HyperLatent` states them
      have ht : HyperLatent.TokenAt sees K R t :=
        ⟨htt, s₁, s₂, hK.ne₁, hK.ne₂, hK.sees₁, hK.sees₂, hK.eq₁ 0, hK.eq₂ 0⟩
      refine ⟨⟨HyperLatent.attentionLayer d sees H dh K b,
        plainWts (T := T) (.attention sees H dh K b R) (headReads d H dh), fun p v => ?_,
        HyperLatent.hasSymmetries_attention sees H dh K b R h1 (hK.comm 0),
        fun e₀ _ => HyperLatent.exists_freeForm_attention sees H dh K b R hd h1 h2 t ht
          (hK.isUnit 0) (hK.ne_zero 0 hdh) e₀⟩⟩
      -- the maps agree, and both write through the same matrix
      exact congrFun (congrArg (fun (M : Matrix T (H × dh) ℝ) (V : Matrix (H × dh) d ℝ) => M * V)
        (attentionMap_headReads sees K b R p.1.1 v)) p.2
    | tanh hid =>
      exact ⟨⟨HyperLatent.mlpLayer T d Real.tanh hid,
        plainWts (T := T) (.tanh hid) (LinearEquiv.refl ℝ (Matrix d hid ℝ)), fun _ _ => rfl,
        HyperLatent.hasSymmetries_mlp Real.tanh Skips.analyticOnNhd_tanh hid,
        HyperLatent.exists_freeForm_tanh hid hd hκ t⟩⟩
    | gelu hid =>
      exact ⟨⟨HyperLatent.mlpLayer T d Skips.gelu hid,
        plainWts (T := T) (.gelu hid) (LinearEquiv.refl ℝ (Matrix d hid ℝ)), fun _ _ => rfl,
        HyperLatent.hasSymmetries_mlp Skips.gelu Skips.analyticOnNhd_gelu hid,
        HyperLatent.exists_freeForm_gelu hid hd hκ t⟩⟩
    | swiglu hid =>
      exact ⟨⟨HyperLatent.gatedLayer T d Skips.silu hid,
        plainWts (T := T) (.swiglu hid) (gateReads d hid), fun _ _ => rfl,
        HyperLatent.hasSymmetries_gated Skips.silu Skips.analyticOnNhd_silu hid,
        HyperLatent.exists_freeForm_swiglu hid hd hκ t⟩⟩
    | geglu hid =>
      exact ⟨⟨HyperLatent.gatedLayer T d Skips.gelu hid,
        plainWts (T := T) (.geglu hid) (gateReads d hid), fun _ _ => rfl,
        HyperLatent.hasSymmetries_gated Skips.gelu Skips.analyticOnNhd_gelu hid,
        HyperLatent.exists_freeForm_geglu hid hd hκ t⟩⟩

/-! ### The network -/

variable {κ : Fin L → GainKind T} {t : T}

/-- **The weights of the network,** sorted layer by layer as in `HyperLatent`. -/
private noncomputable def sortWts (χ : Matrix T d ℝ → Matrix T d ℝ) (Λ : ∀ ℓ, AsLayer d (κ ℓ) t) :
    GainParams (GainArch.ofKinds χ κ) dIn dOut ≃ₗ[ℝ]
      HyperLatent.NetParams d dIn dOut (HyperLatent.LayerWts fun ℓ => (Λ ℓ).s) where
  toFun θ := (θ.1.E, fun ℓ => (Λ ℓ).e ((θ.1.read ℓ, θ.2 ℓ), θ.1.write ℓ), θ.1.D)
  invFun q := (⟨q.1, fun ℓ => ((Λ ℓ).e.symm (q.2.1 ℓ)).1.1, fun ℓ => ((Λ ℓ).e.symm (q.2.1 ℓ)).2,
    q.2.2⟩, fun ℓ => ((Λ ℓ).e.symm (q.2.1 ℓ)).1.2)
  map_add' θ θ' := by
    refine Prod.ext rfl (Prod.ext (funext fun ℓ => ?_) rfl)
    exact (Λ ℓ).e.map_add ((θ.1.read ℓ, θ.2 ℓ), θ.1.write ℓ) ((θ'.1.read ℓ, θ'.2 ℓ), θ'.1.write ℓ)
  map_smul' c θ := by
    refine Prod.ext rfl (Prod.ext (funext fun ℓ => ?_) rfl)
    exact (Λ ℓ).e.map_smul c ((θ.1.read ℓ, θ.2 ℓ), θ.1.write ℓ)
  left_inv θ := by
    simp only [LinearEquiv.symm_apply_apply]
  right_inv q := by
    refine Prod.ext rfl (Prod.ext (funext fun ℓ => ?_) rfl)
    exact (Λ ℓ).e.apply_symm_apply (q.2.1 ℓ)

/-- **The two networks agree:** the network (1) with gains and skips is the residual network of
`HyperLatent` at the sorted weights. -/
private theorem eval_eq_residualFam (ε : ℝ) (Λ : ∀ ℓ, AsLayer d (κ ℓ) t)
    (θ : GainParams (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut) (x : Matrix T dIn ℝ) :
    (GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 1 θ x
      = HyperLatent.residualFam (fun ℓ => (Λ ℓ).s) (.rms fun _ => ε)
          (sortWts (rmsNorm ε) Λ θ) x := by
  -- the hidden states agree, layer by layer
  have h : ∀ ℓ, (GainArch.ofKinds (d := d) (rmsNorm ε) κ).hidden 1 θ x ℓ
      = HyperLatent.residualHidden
          (HyperLatent.lyr (fun ℓ => (Λ ℓ).s) (sortWts (rmsNorm ε) Λ θ).2.1)
          (HyperLatent.HiddenNorm.rms fun _ : Fin (L + 1) => ε).map (x * θ.1.E) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [GainArch.hidden_zero, HyperLatent.residualHidden_zero]
    | succ ℓ ih =>
      rw [GainArch.hidden_succ, HyperLatent.residualHidden_succ, ← ih, Pi.one_apply, Matrix.mul_one]
      exact congrArg _ ((Λ ℓ).out_eq ((θ.1.read ℓ, θ.2 ℓ), θ.1.write ℓ) _).symm
  rw [GainArch.eval, h]
  rfl

/-- **(F2) with skips,** under pre-RMSNorm with `ε > 0`: "for attention, `tanh`, GELU, SwiGLU and
GeGLU layers (scope in Appendix A) and almost all weights, the functional dimension of (1) is
`Params - d (d - 1)/2 - layer symmetries`", for any mixture of these kinds and of attention layers
with normalized queries and keys. -/
theorem ae_funDimOn_ofKinds_residual {ε : ℝ} (hε : 0 < ε) (κ : Fin L → GainKind T) (t : T)
    {skips : Bool} (hκ : ∀ ℓ, (κ ℓ).Scope d t skips) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (μ : Measure (GainParams (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimOn ((GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 1) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (GainParams (GainArch.ofKinds (d := d) (rmsNorm ε) κ) dIn dOut) := by
  -- every layer as a layer of `HyperLatent`, and the weights sorted accordingly
  have Λ : ∀ ℓ, AsLayer d (κ ℓ) t := fun ℓ => (exists_asLayer hd (hκ ℓ)).some
  let Φ := (sortWts (dIn := dIn) (dOut := dOut) (rmsNorm ε) Λ).toContinuousLinearEquiv
  have hχ : (HyperLatent.HiddenNorm.rms fun _ : Fin (L + 1) => ε).Pos := fun _ => hε
  -- the derivative of the sorting is the sorting itself, which is onto
  have hΦ : ∀ θ, Function.Surjective (fderiv ℝ Φ θ) := fun θ => by
    rw [Φ.fderiv]
    exact Φ.surjective
  -- the theorem for the residual networks of `HyperLatent`, at almost all sorted weights
  have h := HyperLatent.ae_funDimOf_residualFam (dIn := dIn) (dOut := dOut) (fun ℓ => (Λ ℓ).s)
    (fun ℓ => (κ ℓ).sym) (.rms fun _ => ε) hχ hd hdIn hdOut (fun ℓ => (Λ ℓ).syms) t
    (fun ℓ => (Λ ℓ).free) Measure.addHaar
  -- so at almost all weights
  have h' := ae_of_submersion Measure.addHaar μ isOpen_univ Φ.contDiff.contDiffOn
    (fun θ _ => hΦ θ) h
  filter_upwards [h'] with θ hθ
  -- the functional dimension and the number of weights are the same
  have h1 : funDimOn ((GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 1) θ
      = funDimOf (HyperLatent.residualFam (dIn := dIn) (dOut := dOut) (fun ℓ => (Λ ℓ).s)
          (.rms fun _ => ε)) (Φ θ) := by
    rw [show (GainArch.ofKinds (d := d) (rmsNorm ε) κ).eval 1
        = fun θ => HyperLatent.residualFam (dIn := dIn) (dOut := dOut) (fun ℓ => (Λ ℓ).s)
          (.rms fun _ => ε) (Φ θ) from funext fun θ => funext fun x => eval_eq_residualFam ε Λ θ x]
    exact funDimOn_comp _ (fun x => (HyperLatent.analyticOnNhd_residualFam
      (fun ℓ => (Λ ℓ).syms.analytic) hχ x _ (Set.mem_univ _)).differentiableAt)
      Φ.differentiableAt (hΦ θ)
  rw [h1, (sortWts (dIn := dIn) (dOut := dOut) (rmsNorm ε) Λ).finrank_eq]
  exact hθ (Set.mem_univ θ)

end Diffusion
