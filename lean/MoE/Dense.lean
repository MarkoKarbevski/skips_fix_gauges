import LinearHybrid.MainSkipless
import MoE.Residual
import MoE.Skipless

/-!
# Networks with mixtures of experts in which every token uses all experts

The gate of the expert `x` is a softmax `e^{z_x} / ∑_y e^{z_y}` of the logits `z = v_t R`, or a
normalized sigmoid `σ(z_x) / ∑_y σ(z_y)`, and the layer is `∑_x p_x(v_t R) E_x(v_t)` with SwiGLU
experts `E_x` of `m` hidden units.

The other layers are those of `LinearHybrid/HybridLayer.lean`: causal softmax attention with and
without rotary embeddings and output gates, linear attention, state-space layers, and MLP layers.
All widths are numbers, and the scope, the layer symmetries and the numbers of parameters are
written out. `d` is the width of the hidden states, and `L` the number of layers.

* `MixLayer`: the layers. `MixLayer.sym`: the layer symmetries, for a mixture of `E` experts
  `d + E m` with a softmax and `E m` with normalized sigmoids. `MixLayer.params`: the number of
  parameters, for a mixture `d E + 3 d E m`.
* `funDim_residual_moe_none`, `funDim_residual_moe_rms`: **with skips,** for almost all weights the
  functional dimension is `Params - d² - layer symmetries` without normalization and
  `Params - d (d - 1)/2 - layer symmetries` under pre-RMSNorm.
* `funDim_skipless_moe_none`, `funDim_skipless_moe_rms`: **without skips** it is
  `Params - (L+1) d² - layer symmetries` and `Params - (L+1) d (d - 1)/2 - layer symmetries`.
* `funDim_residual_eq_skipless_moe_none`, `funDim_residual_eq_skipless_moe_rms`: **skips raise it by
  exactly** `L d²` and `L d (d - 1)/2`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- **The layers:** those of `LinearHybrid/HybridLayer.lean`, and mixtures of `E` SwiGLU experts
with `m` hidden units each and a gating rule. -/
inductive MixLayer : Type
  | hybrid (κ : HybridLayer)
  | experts (ρ : Rule) (E m : ℕ)

namespace MixLayer

/-- The layer on `T` tokens with hidden states of width `d`. -/
noncomputable def spec (T d : ℕ) : MixLayer → LayerSpec (Fin T) (Fin d)
  | hybrid κ => κ.spec T d
  | experts ρ E m => gluMoE (Fin d) .silu (ρ.gating (Fin E)) (fun _ => Finset.univ)
      (Prod.fst : Fin E × Fin m → Fin E)

/-- **The scope.** For a mixture of experts: there are an expert and a hidden unit, and for
normalized sigmoids at least two experts (the gate of a single one would be `1`). -/
def InScope (T d : ℕ) : MixLayer → Prop
  | hybrid κ => κ.InScope T d
  | experts ρ E m => 1 ≤ E ∧ 1 ≤ m ∧ (ρ = .sigmoidSelected → 2 ≤ E)

/-- For networks without skips, the layer writes at least `d` numbers for every token. -/
def Wide (d : ℕ) : MixLayer → Prop
  | hybrid κ => κ.Wide d
  | experts _ E m => d ≤ E * m

/-- **The layer symmetries:** for a mixture of experts `d · shift` motions of the router, with
`shift = 1` for a softmax and `0` for normalized sigmoids, and one for every hidden unit. -/
def sym (d : ℕ) : MixLayer → ℕ
  | hybrid κ => κ.sym
  | experts ρ E m => d * ρ.shift + E * m

/-- **The number of parameters:** for a mixture of experts, `d E` of the router and `3 d` for every
hidden unit. -/
def params (d : ℕ) : MixLayer → ℕ
  | hybrid κ => κ.params d
  | experts _ E m => d * E + 3 * d * (E * m)

variable {T d : ℕ}

/-- When every token uses all experts, they are covered. -/
private theorem covers_all {X : Type} [Fintype X] (ρ : Rule) [Nonempty (Fin T)] :
    ρ.Covers (Set.range fun _ : Fin T => (Finset.univ : Finset X)) := by
  obtain ⟨t⟩ := ‹Nonempty (Fin T)›
  exact ⟨fun x => ⟨_, ⟨t, rfl⟩, Finset.mem_univ x⟩, fun _ x y =>
    Relation.EqvGen.rel x y ⟨_, ⟨t, rfl⟩, Finset.mem_univ x, Finset.mem_univ y⟩⟩

private theorem moeSym_all (ρ : Rule) (E m : ℕ) (hE : 1 ≤ E)
    (h2 : ρ = .sigmoidSelected → 2 ≤ E) [Nonempty (Fin T)] :
    moeSym (ρ.gating (Fin E)) (Prod.fst : Fin E × Fin m → Fin E)
      (Set.range fun _ : Fin T => Finset.univ) (Fintype.card (Fin d)) = d * ρ.shift + E * m := by
  have hE0 : Nonempty (Fin E) := nonempty_fin hE
  have hc : ρ.Covers (Set.range fun _ : Fin T => (Finset.univ : Finset (Fin E))) := covers_all ρ
  have h3 := moeSym_of_all (ρ.gating (Fin E)) (ex := (Prod.fst : Fin E × Fin m → Fin E))
    (𝒮 := Set.range fun _ : Fin T => Finset.univ) (fun j => hc.1 j.1) (Fintype.card (Fin d))
  rw [h3, ρ.finrank_still hc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  rintro hρ _ ⟨t, rfl⟩
  rw [Finset.card_univ, Fintype.card_fin]
  exact h2 hρ

private theorem surjective_fst {E m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (Prod.fst : Fin E × Fin m → Fin E) := fun x => ⟨(x, ⟨0, hm⟩), rfl⟩

/-- **The symmetries of every layer in the scope.** -/
theorem hasSymmetries (κ : MixLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) :
    (κ.spec T d).HasSymmetries (κ.sym d) := by
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  cases κ with
  | hybrid κ => exact κ.hasSymmetries hd hT h
  | experts ρ E m =>
    have h1 := moe_hasSymmetries (T := Fin T) (d := Fin d) (a := .silu) (g := ρ.gating (Fin E))
      (σ := fun _ => Finset.univ) (ex := (Prod.fst : Fin E × Fin m → Fin E))
    rw [moeSym_all ρ E m h.1 h.2.2] at h1
    exact h1

/-- **Every layer in the scope can be isolated,** which the proof for networks with skips uses. -/
theorem isolated (κ : MixLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) :
    Isolated (κ.spec T d) (κ.sym d) := by
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  cases κ with
  | hybrid κ => exact κ.isolated hd hT h
  | experts ρ E m =>
    have h1 := moe_isolated (T := Fin T) (d := Fin d) (a := .silu) (g := ρ.gating (Fin E))
      (σ := fun _ => Finset.univ) (ex := (Prod.fst : Fin E × Fin m → Fin E)) (ρ.rigid _ _)
        fun _ x _ => surjective_fst h.2.1 x
    rw [moeSym_all ρ E m h.1 h.2.2] at h1
    exact h1

/-- **The step of the induction for networks without skips.** -/
theorem chained (κ : MixLayer) (hd : 2 ≤ d) (hT : 2 ≤ T) (h : κ.InScope T d) (hw : κ.Wide d) :
    Chained (κ.spec T d) (κ.sym d) := by
  have hd0 : Nonempty (Fin d) := nonempty_fin (by omega)
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  cases κ with
  | hybrid κ => exact κ.chained hd hT h hw
  | experts ρ E m =>
    -- any two tokens share all hidden units
    have h0 : ∀ t t', Overlap (Fintype.card (Fin d)) (fun _ : Fin T => Finset.univ)
        (Prod.fst : Fin E × Fin m → Fin E) t t' := fun t t' => by
      unfold Overlap shared
      simp only [Finset.mem_univ, and_self, Finset.filter_true, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
      exact hw
    have h1 := moe_chained (T := Fin T) (d := Fin d) (g := ρ.gating (Fin E))
      (σ := fun _ => Finset.univ) (ex := (Prod.fst : Fin E × Fin m → Fin E)) (ρ.rigid _ _)
        (fun _ x _ => surjective_fst h.2.1 x) (fun t => h0 t t) fun t t' => .rel _ _ (h0 t t')
    rw [moeSym_all ρ E m h.1 h.2.2] at h1
    exact h1

/-- The number of parameters of a layer is the dimension of the space of its weights. -/
theorem finrank_wt (κ : MixLayer) (T d : ℕ) :
    Module.finrank ℝ (κ.spec T d).Wt = κ.params d := by
  cases κ with
  | hybrid κ => exact κ.finrank_wt T d
  | experts ρ E m =>
    show Module.finrank ℝ ((Matrix (Fin d) (Fin E) ℝ × (Matrix (Fin d) (Fin E × Fin m) ℝ
      × Matrix (Fin d) (Fin E × Fin m) ℝ)) × Matrix (Fin E × Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one,
      Fintype.card_prod, Fintype.card_fin, params]
    ring

end MixLayer

/-! ### The theorems -/

variable {T d dIn dOut L : ℕ} {κ : Fin L → MixLayer}

/-- The layers of a network. -/
noncomputable abbrev mixSpec (κ : Fin L → MixLayer) (T d : ℕ) : Fin L → LayerSpec (Fin T) (Fin d) :=
  fun ℓ => (κ ℓ).spec T d

/-- The number of parameters of a network: those of the embedding, of the layers and of the
readout. -/
theorem finrank_mixParams (κ : Fin L → MixLayer) :
    Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d)))
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [finrank_netParams, Module.finrank_pi_fintype]
  congr 2
  exact Finset.sum_congr rfl fun ℓ _ => (κ ℓ).finrank_wt T d

/-- **With skips,** both cases in one statement: `χ` is `.none`, or `.rms ε` with an own constant
`ε ℓ > 0` for the RMSNorm of every layer and of the readout, and `χ.dim d` is `d²` or
`d (d - 1)/2`. -/
theorem funDim_residual_moe (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (mixSpec κ T d) χ) θ + (χ.dim d + ∑ ℓ, (κ ℓ).sym d)
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  filter_upwards [ae_funDimOf_residualFam_of_isolated (mixSpec κ T d) (fun ℓ => (κ ℓ).sym d) χ hχ
    (card_fin_le hIn) (card_fin_le hOut) (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
      (fun ℓ => (κ ℓ).isolated hd hT (hκ ℓ)) μ] with θ h
  rw [finrank_mixParams, Fintype.card_fin] at h
  exact h

/-- **Without skips,** both cases in one statement. -/
theorem funDim_skipless_moe (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (mixSpec κ T d) χ) θ
        + ((L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym d)
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  have hT0 : Nonempty (Fin T) := nonempty_fin (by omega)
  filter_upwards [ae_funDimOf_skiplessFam_of_chained (mixSpec κ T d) (fun ℓ => (κ ℓ).sym d) χ hχ
    (card_fin_le hIn) (card_fin_le hOut) (fun ℓ => (κ ℓ).hasSymmetries hd hT (hκ ℓ))
      (fun ℓ => (κ ℓ).chained hd hT (hκ ℓ) (hw ℓ)) μ] with θ h
  rw [finrank_mixParams, Fintype.card_fin] at h
  exact h

/-- **The gain of the skips,** both cases in one statement: at almost all weights, the network with
identity skips has a functional dimension that is larger by exactly `L dim 𝔤` than that of the
network without skips with the same weights. -/
theorem funDim_residual_eq_skipless_moe (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (mixSpec κ T d) χ) θ
      = Skips.funDimOf (skiplessFam (mixSpec κ T d) χ) θ + L * χ.dim d := by
  filter_upwards [funDim_residual_moe χ hχ hT hd hIn hOut hκ μ,
    funDim_skipless_moe χ hχ hT hd hIn hOut hκ hw μ] with θ h1 h2
  have h3 : (L + 1) * χ.dim d = L * χ.dim d + χ.dim d := by ring
  omega

/-! ### The two cases written out -/

/-- **With skips and without normalization:** `Params - d² - layer symmetries`. -/
theorem funDim_residual_moe_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (mixSpec κ T d) .none) θ + d ^ 2 + ∑ ℓ, (κ ℓ).sym d
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_residual_moe .none (fun _ => trivial) hT hd hIn hOut hκ μ] with θ h
  rw [← h, add_assoc]
  rfl

/-- **With skips and pre-RMSNorm:** `Params - d (d - 1)/2 - layer symmetries`. -/
theorem funDim_residual_moe_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (mixSpec κ T d) (.rms ε)) θ + d * (d - 1) / 2
        + ∑ ℓ, (κ ℓ).sym d
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_residual_moe (.rms ε) hε hT hd hIn hOut hκ μ] with θ h
  rw [← h, add_assoc]
  rfl

/-- **Without skips and without normalization:** `Params - (L+1) d² - layer symmetries`. -/
theorem funDim_skipless_moe_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (mixSpec κ T d) .none) θ + (L + 1) * d ^ 2
        + ∑ ℓ, (κ ℓ).sym d
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_skipless_moe .none (fun _ => trivial) hT hd hIn hOut hκ hw μ] with θ h
  rw [← h, add_assoc]
  rfl

/-- **Without skips and with pre-RMSNorm:** `Params - (L+1) d (d - 1)/2 - layer symmetries`. -/
theorem funDim_skipless_moe_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (mixSpec κ T d) (.rms ε)) θ
        + (L + 1) * (d * (d - 1) / 2) + ∑ ℓ, (κ ℓ).sym d
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [funDim_skipless_moe (.rms ε) hε hT hd hIn hOut hκ hw μ] with θ h
  rw [← h, add_assoc]
  rfl

/-- **The gain of the skips without normalization:** exactly `L d²`. -/
theorem funDim_residual_eq_skipless_moe_none (hT : 2 ≤ T) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (mixSpec κ T d) .none) θ
      = Skips.funDimOf (skiplessFam (mixSpec κ T d) .none) θ + L * d ^ 2 :=
  funDim_residual_eq_skipless_moe .none (fun _ => trivial) hT hd hIn hOut hκ hw μ

/-- **The gain of the skips under pre-RMSNorm:** exactly `L d (d - 1)/2`. -/
theorem funDim_residual_eq_skipless_moe_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hT : 2 ≤ T)
    (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (mixSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (mixSpec κ T d) (.rms ε)) θ
      = Skips.funDimOf (skiplessFam (mixSpec κ T d) (.rms ε)) θ + L * (d * (d - 1) / 2) :=
  funDim_residual_eq_skipless_moe (.rms ε) hε hT hd hIn hOut hκ hw μ

end MoE
