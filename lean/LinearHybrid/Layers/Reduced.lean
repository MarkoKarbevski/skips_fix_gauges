import LinearHybrid.Layers.Inside
import LinearHybrid.Layers.ReducedParts
import LinearHybrid.Main
import LinearHybrid.Networks.Reduced

/-!
# The exact reduction of every layer

Paper, Proposition 2: "For almost all weights, (i) can make the first tap of every channel equal to
`1`, (ii) every `γ_j` or the first entry of every column of `W_V`, (iii) the first `r` rows of every
`W↓` the identity, (iv) the number `δ` of one head and one gain `γ^K` for every rotated pair and
every other channel equal to `1`, and (v) every number `a`. Together they fix as many entries as
Table 1 counts, the layer symmetries."

* `HybridLayer.entries`: the entries of the inner weights of a layer that the maps inside the layer
  fix, with their values. `HybridLayer.count_entries`: their number is `HybridLayer.sym`, the *layer
  symmetries*. `HybridLayer.distinct_entries`: they are linearly independent, so all different.
* `HybridLayer.generically_exists_reduced`: **Proposition 2, the exact reduction** of one layer.
  `HybridLayer.reducible`: the same together with a change of basis of the hidden states.
* `HybridLayer.rowNum`, `HybridLayer.firstRow`: the rows of the write in their order, and the first
  `d` of them.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

namespace HybridLayer

/-! ### The entries that the maps inside a layer fix -/

/-- **The entries of the inner weights that the maps inside a layer fix,** with their values.

* The first tap of every channel of a convolution is `1`, and so is every output gain. In Mamba-3
  without output normalization and in softmax attention with an output gate, the first entry of
  every column of `W_V` is `1`.
* The first `r` rows of every matrix `W↓` are the identity. In Kimi K3 the number `a` of every head
  is `1`.
* In Mamba-3 the number `δ` of the first head is `1`, and there and in gated softmax attention one
  gain `γ^K` of every rotated pair and those of the other channels are `1`.
* Softmax attention without an output gate has the entries of `softmaxEntries`. In a SwiGLU or GeGLU
  layer the first entry of the second column of every hidden unit is `1`. -/
noncomputable def entries (T d : ℕ) : (κ : HybridLayer) → Entries (κ.spec T d).In
  | gatedDeltaNet H G c dk dv _ _ _ _ _ =>
      -- `((W, ((κ, (a, b)), γ)), (W_G, _))`
      show Entries ((Matrix (Fin d) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) ⊕ Fin H ⊕ Fin H) ℝ ×
        ((Matrix (Fin c) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)) ℝ × ((Fin H → ℝ) × (Fin H → ℝ)))
          × (Fin dv → ℝ))) × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) from
      .prod (.prod .none (.prod (.prod (.oneRow id) .none) (.row id fun _ => 1))) .none
  | kimiLinear H c dh r _ _ _ =>
      -- `((W, ((κ, (a, b, W↑)), γ)), (W↓', W↑'))`
      show Entries ((Matrix (Fin d) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ ×
        ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ × ((Fin H → ℝ) ×
          (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ)) × (Fin dh → ℝ)))
            × (Matrix (Fin d) (Fin r) ℝ × Matrix (Fin r) (Fin H × Fin dh) ℝ)) from
      .prod (.prod (.idRows fun j => .inr (.inr j))
        (.prod (.prod (.oneRow id) .none) (.row id fun _ => 1))) (.prod (.idRows id) .none)
  | kimiK3 H c dh r _ _ _ =>
      -- `((W, ((κ, (a, b, W↑)), γ)), (W_G, _))`
      show Entries ((Matrix (Fin d) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ ×
        ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ × ((Fin H → ℝ) ×
          (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ)) × (Fin dh → ℝ)))
            × (Matrix (Fin d) (Fin H × Fin dh) ℝ × (Fin 0 → ℝ))) from
      .prod (.prod (.idRows fun j => .inr (.inr j)) (.prod (.prod (.oneRow id)
        (.prod (.row id fun _ => 1) .none)) (.row id fun _ => 1))) .none
  | mamba2 H G c dk dv _ _ =>
      -- `(((W, (κ, biases, b, a, δ)), (W_G, _)), γ)`
      show Entries (((Matrix (Fin d) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) ⊕ Fin H) ℝ ×
        Mamba2Params c (Fin G) (Fin H) (Fin dk) (Fin dv)) ×
          (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) × (Fin H × Fin dv → ℝ)) from
      .prod (.prod (.prod .none (.prod (.oneRow id) .none)) .none) (.row id fun _ => 1)
  | mamba3 H p u dv _ _ =>
      -- `((W, (γ^Q, γ^K, b^Q, b^K, b, δ)), (W_G, _))`
      show Entries ((Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ ×
        Mamba3Params (Fin H) (Fin p) (Fin u)) × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ)))
          from
      .prod (.prod (.oneRow fun hj : Fin H × Fin dv => .v hj.1 hj.2)
        (mamba3GainEntries H (Fin p) (Fin u))) .none
  | mamba3Norm H p u dv _ _ _ =>
      -- `((W, ((γ^Q, γ^K, b^Q, b^K, b, δ), γ)), (W_G, _))`
      show Entries ((Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ ×
        (Mamba3Params (Fin H) (Fin p) (Fin u) × (Fin H × Fin dv → ℝ))) ×
          (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) from
      .prod (.prod .none (.prod (mamba3GainEntries H (Fin p) (Fin u)) (.row id fun _ => 1))) .none
  | gatedSoftmax H G p u dv _ _ _ _ =>
      -- `((W, (γ^Q, γ^K)), (W_G, _))`
      show Entries ((Matrix (Fin d) (SoftmaxCol (Fin G) (Fin H) (RotChan (Fin p) (Fin u))
        (Fin dv)) ℝ × ((RotChan (Fin p) (Fin u) → ℝ) × (RotChan (Fin p) (Fin u) → ℝ))) ×
          (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) from
      .prod (.prod (.oneRow fun gj : Fin G × Fin dv => .v gj.1 gj.2)
        (.prod .none (.row rep fun _ => 1))) .none
  | softmax H p u _ => softmaxEntries d H p u
  | tanh _ => .none
  | gelu _ => .none
  | swiglu m =>
      show Entries (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) from
      .prod .none (.oneRow id)
  | geglu m =>
      show Entries (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) from
      .prod .none (.oneRow id)

/-! ### Their number -/

/-- Helper: the number of entries of Mamba-3 that the maps (iv) fix, `d_k - d_R/2 + 1`. -/
private theorem count_mamba3GainEntries {H : ℕ} (hH : 0 < H) (p u : ℕ) :
    (mamba3GainEntries H (Fin p) (Fin u)).count = p + u + 1 := by
  have h1 : Fintype.card {h : Fin H // (h : ℕ) = 0} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨⟨0, hH⟩, rfl⟩, fun x => Subtype.ext (Fin.ext x.2)⟩
  simp only [mamba3GainEntries, Entries.count_prod, Entries.count_none, Entries.count_row,
    Fintype.card_sum, Fintype.card_fin, h1]
  ring

/-- **The number of these entries is the number of layer symmetries.** "Together they fix as many
entries as Table 1 counts." -/
theorem count_entries {T d : ℕ} (κ : HybridLayer) (hd : 0 < d) (h : κ.InScope T d) :
    (κ.entries T d).count = κ.sym := by
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨-, -, hc, -⟩ := h
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_prod, Entries.count_prod, Entries.count_prod, Entries.count_none,
      Entries.count_none, Entries.count_none, Entries.count_oneRow hc, Entries.count_row,
      card_chan_fin, Fintype.card_fin]
    simp only [sym, channels]
    ring
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨-, hc, -, -, hr, -⟩ := h
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_prod, Entries.count_prod, Entries.count_prod, Entries.count_prod,
      Entries.count_none, Entries.count_none, Entries.count_oneRow hc, Entries.count_row,
      Entries.count_idRows hr, Entries.count_idRows hr, card_chan_fin, Fintype.card_fin]
    simp only [sym, channels]
    ring
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨-, hc, -, -, hr, -⟩ := h
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_prod, Entries.count_prod, Entries.count_prod, Entries.count_prod,
      Entries.count_none, Entries.count_none, Entries.count_oneRow hc, Entries.count_row,
      Entries.count_row, Entries.count_idRows hr, card_chan_fin, Fintype.card_fin, Fintype.card_fin]
    simp only [sym, channels]
    ring
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨-, -, hc, -⟩ := h
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_prod, Entries.count_prod, Entries.count_prod, Entries.count_none,
      Entries.count_none, Entries.count_none, Entries.count_oneRow hc, Entries.count_row,
      card_chan_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp only [sym, channels]
    ring
  | mamba3 H p u dv εq εk =>
    obtain ⟨hH, -⟩ := h
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_prod, Entries.count_none, Entries.count_oneRow hd, count_mamba3GainEntries hH,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp only [sym]
    ring
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨hH, -⟩ := h
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_prod, Entries.count_prod, Entries.count_none, Entries.count_none,
      Entries.count_row, count_mamba3GainEntries hH, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    simp only [sym]
    ring
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_prod, Entries.count_prod, Entries.count_none, Entries.count_none,
      Entries.count_oneRow hd, Entries.count_row, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    simp only [sym]
    ring
  | softmax H p u ϑ =>
    obtain ⟨-, hdh, -⟩ := h
    exact count_softmaxEntries hd (by omega)
  | tanh m => exact Entries.count_none
  | gelu m => exact Entries.count_none
  | swiglu m =>
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_none, Entries.count_oneRow hd, Fintype.card_fin, zero_add]
    rfl
  | geglu m =>
    refine (Entries.count_prod _ _).trans ?_
    rw [Entries.count_none, Entries.count_oneRow hd, Fintype.card_fin, zero_add]
    rfl

/-- Helper: the channels that stand for the pairs and the other channels are different. -/
private theorem rep_injective (p u : ℕ) :
    Function.Injective (rep : Fin p ⊕ Fin u → RotChan (Fin p) (Fin u)) :=
  Function.Injective.sumMap (fun _ _ h => congrArg Prod.fst h) Function.injective_id

/-- Helper: the entries of Mamba-3 that the maps (iv) fix are different. -/
private theorem distinct_mamba3GainEntries (H p u : ℕ) :
    (mamba3GainEntries H (Fin p) (Fin u)).Distinct :=
  Entries.distinct_prod Entries.distinct_none (Entries.distinct_prod
    (Entries.distinct_row (rep_injective p u) _) (Entries.distinct_prod Entries.distinct_none
      (Entries.distinct_prod Entries.distinct_none (Entries.distinct_prod Entries.distinct_none
        (Entries.distinct_row Subtype.val_injective _)))))

open Entries in
/-- **These entries are linearly independent,** so no entry is counted twice. -/
theorem distinct_entries {T d : ℕ} (κ : HybridLayer) : (κ.entries T d).Distinct := by
  have h0 {E : Type} [AddCommGroup E] [Module ℝ E] : (none : Entries E).Distinct := distinct_none
  have h1 {n : Type} [Fintype n] : (row (id : n → n) fun _ => 1).Distinct :=
    distinct_row Function.injective_id _
  have h2 {n : Type} [Fintype n] {m : ℕ} :
      (Entries.oneRow (id : n → n) : Entries (Matrix (Fin m) n ℝ)).Distinct :=
    distinct_oneRow Function.injective_id
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    exact distinct_prod (distinct_prod h0 (distinct_prod (distinct_prod h2 h0) h1)) h0
  | kimiLinear H c dh r εq εk ε =>
    exact distinct_prod (distinct_prod (distinct_idRows (Sum.inr_injective.comp Sum.inr_injective))
      (distinct_prod (distinct_prod h2 h0) h1))
        (distinct_prod (distinct_idRows Function.injective_id) h0)
  | kimiK3 H c dh r εq εk ε =>
    exact distinct_prod (distinct_prod (distinct_idRows (Sum.inr_injective.comp Sum.inr_injective))
      (distinct_prod (distinct_prod h2 (distinct_prod h1 h0)) h1)) h0
  | mamba2 H G c dk dv grp ε =>
    exact distinct_prod (distinct_prod (distinct_prod h0 (distinct_prod h2 h0)) h0) h1
  | mamba3 H p u dv εq εk =>
    have h3 : Function.Injective fun hj : Fin H × Fin dv =>
        (.v hj.1 hj.2 : Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) := fun x y h => by
      obtain ⟨h4, h5⟩ := Mamba3Col.v.inj h
      exact Prod.ext h4 h5
    exact distinct_prod (distinct_prod (distinct_oneRow h3) (distinct_mamba3GainEntries H p u)) h0
  | mamba3Norm H p u dv εq εk ε =>
    exact distinct_prod (distinct_prod h0 (distinct_prod (distinct_mamba3GainEntries H p u) h1)) h0
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    have h3 : Function.Injective fun gj : Fin G × Fin dv =>
        (.v gj.1 gj.2 : SoftmaxCol (Fin G) (Fin H) (RotChan (Fin p) (Fin u)) (Fin dv)) :=
      fun x y h => by
        obtain ⟨h4, h5⟩ := SoftmaxCol.v.inj h
        exact Prod.ext h4 h5
    exact distinct_prod (distinct_prod (distinct_oneRow h3)
      (distinct_prod h0 (distinct_row (rep_injective p u) _))) h0
  | softmax H p u ϑ => exact distinct_softmaxEntries
  | tanh m => exact h0
  | gelu m => exact h0
  | swiglu m => exact distinct_prod h0 h2
  | geglu m => exact distinct_prod h0 h2

/-! ### The rows of the write -/

/-- **The number of rows of the write `W_O`.** -/
def rows : HybridLayer → ℕ
  | gatedDeltaNet H _ _ _ dv _ _ _ _ _ => H * dv
  | kimiLinear H _ dh _ _ _ _ => H * dh
  | kimiK3 H _ dh _ _ _ _ => H * dh
  | mamba2 H _ _ _ dv _ _ => H * dv
  | mamba3 H _ _ dv _ _ => H * dv
  | mamba3Norm H _ _ dv _ _ _ => H * dv
  | gatedSoftmax H _ _ _ dv _ _ _ _ => H * dv
  | softmax H p u _ => H * (p * 2 + u)
  | tanh m => m
  | gelu m => m
  | swiglu m => m
  | geglu m => m

/-- **The rows of the write in their order,** head by head. -/
def rowNum (T d : ℕ) : (κ : HybridLayer) → (κ.spec T d).w ≃ Fin κ.rows
  | gatedDeltaNet H _ _ _ dv _ _ _ _ _ => (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))
  | kimiLinear H _ dh _ _ _ _ => (finProdFinEquiv : Fin H × Fin dh ≃ Fin (H * dh))
  | kimiK3 H _ dh _ _ _ _ => (finProdFinEquiv : Fin H × Fin dh ≃ Fin (H * dh))
  | mamba2 H _ _ _ dv _ _ => (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))
  | mamba3 H _ _ dv _ _ => (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))
  | mamba3Norm H _ _ dv _ _ _ => (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))
  | gatedSoftmax H _ _ _ dv _ _ _ _ => (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))
  | softmax H p u _ => headRows H p u
  | tanh m => Equiv.refl (Fin m)
  | gelu m => Equiv.refl (Fin m)
  | swiglu m => Equiv.refl (Fin m)
  | geglu m => Equiv.refl (Fin m)

/-- Under the hypotheses of Theorem 4 the write has at least `d` rows. -/
theorem le_rows {T d : ℕ} {κ : HybridLayer} (h : κ.InScope T d) (hw : κ.Wide d) : d ≤ κ.rows := by
  cases κ with
  | softmax H p u ϑ =>
    have h1 : d ≤ H * (2 * p + u) := hw
    rwa [mul_comm 2 p] at h1
  | tanh m => exact h
  | gelu m => exact h
  | swiglu m => exact h
  | geglu m => exact h
  | _ => exact hw

/-- **The first `d` rows of the write.** -/
def firstRow {T d : ℕ} {κ : HybridLayer} (h : d ≤ κ.rows) (i : Fin d) : (κ.spec T d).w :=
  (κ.rowNum T d).symm (Fin.castLE h i)

/-! ### The reduction of one layer -/

/-- **From the parts with fixed entries to the whole weights:** the linear map `l` picks the parts
`E₀` of the weights that have fixed entries, and the other weights may depend on their choice. -/
private theorem reducibleBy_of_core {d : ℕ} {E E₀ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {F₀ : Entries E₀}
    {F : Entries E} {R : Matrix (Fin d) (Fin d) ℝ → E₀ → E₀ → Prop}
    {Q : Matrix (Fin d) (Fin d) ℝ → E → E → Prop} (h : ReducibleBy F₀ R) (l : E →ₗ[ℝ] E₀)
    (hl : Function.Surjective l) (hF : ∀ θ, F₀.Fixed (l θ) → F.Fixed θ)
    (hQ : ∀ B θ y, R B (l θ) y → ∃ θ', l θ' = y ∧ Q B θ θ') : ReducibleBy F Q := by
  obtain ⟨test, h1, ⟨y₀, h2⟩, h3⟩ := h
  obtain ⟨θ₀, rfl⟩ := hl y₀
  refine ⟨fun A θ => test A (l θ), ?_, ⟨θ₀, h2⟩, fun A θ hθ S hS => ?_⟩
  · have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × E => (x.1, l x.2)) Set.univ :=
      analyticOnNhd_fst.prod ((l.toContinuousLinearMap.analyticOnNhd Set.univ).comp
        analyticOnNhd_snd (Set.mapsTo_univ _ _))
    exact h1.comp e1 (Set.mapsTo_univ _ _)
  · obtain ⟨y, h4, h5⟩ := h3 A (l θ) hθ S hS
    obtain ⟨θ', rfl, h6⟩ := hQ _ _ _ h5
    exact ⟨θ', hF _ h4, h6⟩

/-- **What `LayerMaps.Reducible.of_diagonal` asks for:** the maps inside the layer lead to the fixed
values, and they divide the rows of the write by numbers. -/
private def DivReducible (T d : ℕ) (κ : HybridLayer) : Prop :=
  ReducibleBy (κ.entries T d) fun B R R' => ∃ g : (κ.spec T d).w → ℝ, (∀ j, g j ≠ 0) ∧
    ∀ W : Matrix (κ.spec T d).w (Fin d) ℝ,
      κ.Inside T d (κ.changeReads T d B R, W) (R', Matrix.of fun j k => W j k / g j)

/-- Then the maps of the layer have an exact reduction. -/
private theorem DivReducible.reducible {T d : ℕ} {κ : HybridLayer} (h : DivReducible T d κ)
    (hd : 0 < d) (hs : κ.InScope T d) :
    (κ.maps hd hs).Reducible (κ.entries T d) (κ.rowNum T d) :=
  LayerMaps.Reducible.of_diagonal (m := κ.maps hd hs) h _

/-- Numbers multiplied by their inverses. -/
private theorem inv_mul_eq_one {Γ : Type} {γ γ' : Γ → ℝ} (h : ∀ i, γ i ≠ 0) (h' : γ' = 1) :
    (fun i => (γ i)⁻¹ * γ i) = γ' := by
  rw [h']
  exact funext fun i => inv_mul_cancel₀ (h i)

variable {T d : ℕ}

/-- The reduction of Gated DeltaNet: the first taps and the gains. -/
private theorem reducible_gatedDeltaNet {H G c dk dv : ℕ} {grp : Fin H → Fin G} {a : Act}
    {εq εk : Fin G → ℝ} {ε : Fin H → ℝ} (hc : 0 < c) :
    DivReducible T d (gatedDeltaNet H G c dk dv grp a εq εk ε) := by
  let E : Type := (Matrix (Fin d) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) ⊕ Fin H ⊕ Fin H) ℝ ×
    ((Matrix (Fin c) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)) ℝ × ((Fin H → ℝ) × (Fin H → ℝ)))
      × (Fin dv → ℝ))) × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))
  -- the taps and the gains
  let l : E →ₗ[ℝ] Matrix (Fin c) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)) ℝ × (Fin dv → ℝ) :=
    { toFun := fun R => (R.1.2.1.1, R.1.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine reducibleBy_of_core (E := E) ((reducibleBy_taps hc _).prod (reducibleBy_ones _)) l
    (fun y => ⟨((0, ((y.1, 0), y.2)), 0), rfl⟩) (fun R hR => ?_) fun B (R : E) y hy => ?_
  · obtain ⟨h1, h2⟩ := Entries.fixed_prod.1 hR
    exact Entries.fixed_prod.2 ⟨Entries.fixed_prod.2 ⟨Entries.fixed_none _, Entries.fixed_prod.2
      ⟨Entries.fixed_prod.2 ⟨h1, Entries.fixed_none _⟩, h2⟩⟩, Entries.fixed_none _⟩
  · obtain ⟨⟨b, hb, hy1⟩, hγ, hy2⟩ := hy
    have hg : ∀ j, (R.1.2.2 j)⁻¹ ≠ 0 := fun j => inv_ne_zero (hγ j)
    exact ⟨((scaleCols b (B * R.1.1), ((divTaps b R.1.2.1.1, R.1.2.1.2),
      fun j => (R.1.2.2 j)⁻¹ * R.1.2.2 j)), (B * R.2.1, R.2.2)),
        Prod.ext hy1.symm (inv_mul_eq_one hγ hy2), fun hj => (R.1.2.2 hj.2)⁻¹, fun hj => hg hj.2,
          fun W => ⟨b, fun j => (R.1.2.2 j)⁻¹, hb, hg, rfl⟩⟩

/-- The reduction of Kimi Linear: the first taps, the gains and the first rows of both `W↓`. -/
private theorem reducible_kimiLinear {H c dh r : ℕ} {εq εk ε : Fin H → ℝ} (hc : 0 < c)
    (hr : r ≤ d) : DivReducible T d (kimiLinear H c dh r εq εk ε) := by
  let E : Type := (Matrix (Fin d) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ ×
    ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ × ((Fin H → ℝ) ×
      (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ)) × (Fin dh → ℝ)))
        × (Matrix (Fin d) (Fin r) ℝ × Matrix (Fin r) (Fin H × Fin dh) ℝ)
  -- the matrices `W↓`, the taps and the gains
  let l : E →ₗ[ℝ] (Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ) ×
      (Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ × (Fin dh → ℝ)) :=
    { toFun := fun R => ((Matrix.of fun i x => R.1.1 i (.inr (.inr x)), R.2.1),
        (R.1.2.1.1, R.1.2.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine reducibleBy_of_core (E := E)
    (((reducibleBy_identity hr).prod (reducibleBy_identity hr)).prod
      ((reducibleBy_taps hc _).prod (reducibleBy_ones _))) l
      (fun y => ⟨((Matrix.of fun i => Sum.elim 0 (Sum.elim 0 (y.1.1 i)), ((y.2.1, 0), y.2.2)),
        (y.1.2, 0)), rfl⟩) (fun R hR => ?_) fun B (R : E) y hy => ?_
  · obtain ⟨h1, h2⟩ := Entries.fixed_prod.1 hR
    obtain ⟨h3, h4⟩ := Entries.fixed_prod.1 h1
    obtain ⟨h5, h6⟩ := Entries.fixed_prod.1 h2
    exact Entries.fixed_prod.2 ⟨Entries.fixed_prod.2 ⟨h3, Entries.fixed_prod.2
      ⟨Entries.fixed_prod.2 ⟨h5, Entries.fixed_none _⟩, h6⟩⟩,
        Entries.fixed_prod.2 ⟨h4, Entries.fixed_none _⟩⟩
  · obtain ⟨⟨⟨Y, Y', hY, hy1⟩, Z, Z', hZ, hy2⟩, ⟨b, hb, hy3⟩, hγ, hy4⟩ := hy
    have hg : ∀ j, (R.1.2.2 j)⁻¹ ≠ 0 := fun j => inv_ne_zero (hγ j)
    exact ⟨((mulFactor Y (scaleCols b (B * R.1.1)), ((divTaps b R.1.2.1.1, (R.1.2.1.2.1,
      R.1.2.1.2.2.1, (Y' * R.1.2.1.2.2.2 : Matrix (Fin r) (Fin H × Fin dh) ℝ))),
        fun j => (R.1.2.2 j)⁻¹ * R.1.2.2 j)), mulFactors Z Z' (B * R.2.1, R.2.2)),
          Prod.ext (Prod.ext hy1.symm hy2.symm) (Prod.ext hy3.symm (inv_mul_eq_one hγ hy4)),
            fun hj => (R.1.2.2 hj.2)⁻¹, fun hj => hg hj.2,
              fun W => ⟨b, fun j => (R.1.2.2 j)⁻¹, Y, Y', Z, Z', hb, hg, hY, hZ, rfl⟩⟩

/-- The reduction of Kimi K3: the first taps, the gains, the first rows of `W↓` and the numbers
`a`. -/
private theorem reducible_kimiK3 {H c dh r : ℕ} {εq εk ε : Fin H → ℝ} (hc : 0 < c)
    (hr : r ≤ d) : DivReducible T d (kimiK3 H c dh r εq εk ε) := by
  let E : Type := (Matrix (Fin d) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ ×
    ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ × ((Fin H → ℝ) ×
      (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ)) × (Fin dh → ℝ)))
        × (Matrix (Fin d) (Fin H × Fin dh) ℝ × (Fin 0 → ℝ))
  -- the matrix `W↓`, the numbers `a`, the taps and the gains
  let l : E →ₗ[ℝ] (Matrix (Fin d) (Fin r) ℝ × (Fin H → ℝ)) ×
      (Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ × (Fin dh → ℝ)) :=
    { toFun := fun R => ((Matrix.of fun i x => R.1.1 i (.inr (.inr x)), R.1.2.1.2.1),
        (R.1.2.1.1, R.1.2.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine reducibleBy_of_core (E := E) (((reducibleBy_identity hr).prod (reducibleBy_ones _)).prod
    ((reducibleBy_taps hc _).prod (reducibleBy_ones _))) l
      (fun y => ⟨((Matrix.of fun i => Sum.elim 0 (Sum.elim 0 (y.1.1 i)),
        ((y.2.1, (y.1.2, 0)), y.2.2)), 0), rfl⟩) (fun R hR => ?_) fun B (R : E) y hy => ?_
  · obtain ⟨h1, h2⟩ := Entries.fixed_prod.1 hR
    obtain ⟨h3, h4⟩ := Entries.fixed_prod.1 h1
    obtain ⟨h5, h6⟩ := Entries.fixed_prod.1 h2
    exact Entries.fixed_prod.2 ⟨Entries.fixed_prod.2 ⟨h3, Entries.fixed_prod.2
      ⟨Entries.fixed_prod.2 ⟨h5, Entries.fixed_prod.2 ⟨h4, Entries.fixed_none _⟩⟩, h6⟩⟩,
        Entries.fixed_none _⟩
  · obtain ⟨⟨⟨Y, Y', hY, hy1⟩, ha, hy2⟩, ⟨b, hb, hy3⟩, hγ, hy4⟩ := hy
    have hg : ∀ j, (R.1.2.2 j)⁻¹ ≠ 0 := fun j => inv_ne_zero (hγ j)
    have hμ : ∀ h, (R.1.2.1.2.1 h)⁻¹ ≠ 0 := fun h => inv_ne_zero (ha h)
    exact ⟨((mulFactor Y (scaleCols b (B * R.1.1)), ((divTaps b R.1.2.1.1,
      (fun h => (R.1.2.1.2.1 h)⁻¹ * R.1.2.1.2.1 h,
        fun hj => R.1.2.1.2.2.1 hj / (R.1.2.1.2.1 hj.1)⁻¹,
          Matrix.of fun i hj => (Y' * R.1.2.1.2.2.2 : Matrix (Fin r) (Fin H × Fin dh) ℝ) i hj
            / (R.1.2.1.2.1 hj.1)⁻¹)), fun j => (R.1.2.2 j)⁻¹ * R.1.2.2 j)), (B * R.2.1, R.2.2)),
              Prod.ext (Prod.ext hy1.symm (inv_mul_eq_one ha hy2))
                (Prod.ext hy3.symm (inv_mul_eq_one hγ hy4)),
                  fun hj => (R.1.2.2 hj.2)⁻¹, fun hj => hg hj.2,
                    fun W => ⟨b, fun j => (R.1.2.2 j)⁻¹, Y, Y', fun h => (R.1.2.1.2.1 h)⁻¹,
                      hb, hg, hY, hμ, rfl⟩⟩

/-- The reduction of Mamba-2: the first taps and the gains. -/
private theorem reducible_mamba2 {H G c dk dv : ℕ} {grp : Fin H → Fin G} {ε : Fin G → ℝ}
    (hc : 0 < c) : DivReducible T d (mamba2 H G c dk dv grp ε) := by
  let E : Type := ((Matrix (Fin d) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) ⊕ Fin H) ℝ ×
    Mamba2Params c (Fin G) (Fin H) (Fin dk) (Fin dv)) ×
      (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) × (Fin H × Fin dv → ℝ)
  -- the taps and the gains
  let l : E →ₗ[ℝ] Matrix (Fin c) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)) ℝ ×
      (Fin H × Fin dv → ℝ) :=
    { toFun := fun R => (R.1.1.2.1, R.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine reducibleBy_of_core (E := E) ((reducibleBy_taps hc _).prod (reducibleBy_ones _)) l
    (fun y => ⟨(((0, (y.1, 0)), 0), y.2), rfl⟩) (fun R hR => ?_) fun B (R : E) y hy => ?_
  · obtain ⟨h1, h2⟩ := Entries.fixed_prod.1 hR
    exact Entries.fixed_prod.2 ⟨Entries.fixed_prod.2 ⟨Entries.fixed_prod.2 ⟨Entries.fixed_none _,
      Entries.fixed_prod.2 ⟨h1, Entries.fixed_none _⟩⟩, Entries.fixed_none _⟩, h2⟩
  · obtain ⟨⟨b, hb, hy1⟩, hγ, hy2⟩ := hy
    have hg : ∀ j, (R.2 j)⁻¹ ≠ 0 := fun j => inv_ne_zero (hγ j)
    exact ⟨(((scaleCols b (B * R.1.1.1), (divTaps b R.1.1.2.1, R.1.1.2.2)), (B * R.1.2.1, R.1.2.2)),
      fun j => (R.2 j)⁻¹ * R.2 j), Prod.ext hy1.symm (inv_mul_eq_one hγ hy2),
        fun j => (R.2 j)⁻¹, hg, fun W => ⟨b, fun j => (R.2 j)⁻¹, hb, hg, rfl⟩⟩

/-- The reduction of Mamba-3 without output normalization: the map (iv) and the first entries of the
columns of `W_V`. -/
private theorem reducible_mamba3 {H p u dv : ℕ} {εq εk : ℝ} (hd : 0 < d) (hH : 0 < H) :
    DivReducible T d (mamba3 H p u dv εq εk) := by
  let E : Type := (Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ ×
    Mamba3Params (Fin H) (Fin p) (Fin u)) × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))
  refine reducibleBy_of_core (E := E) ((reducibleBy_columns hd
    fun hj : Fin H × Fin dv => Mamba3Col.v hj.1 hj.2).prod (reducibleBy_mamba3Gains hH))
      (LinearMap.fst ℝ _ _) (fun y => ⟨(y, 0), rfl⟩)
        (fun R hR => Entries.fixed_prod.2 ⟨hR, Entries.fixed_none _⟩) fun B (R : E) y hy => ?_
  obtain ⟨⟨b, hb, hy1, hy2⟩, m, c, hm, hm', hc, hy3⟩ := hy
  -- the new columns
  have h1 : y.1 = scaleV (fun h j => c * b (h, j) * c⁻¹) (B * R.1.1) := by
    have h2 : (fun h j => c * b (h, j) * c⁻¹) = fun h j => b (h, j) :=
      funext fun h => funext fun j => by rw [mul_comm c, mul_assoc, mul_inv_cancel₀ hc, mul_one]
    rw [h2]
    ext i k
    cases k
    case v h j => exact hy1 i (h, j)
    all_goals exact hy2 i _ fun _ => nofun
  have hg : ∀ hj, c * b hj ≠ 0 := fun hj => mul_ne_zero hc (hb hj)
  exact ⟨((scaleV (fun h j => c * b (h, j) * c⁻¹) (B * R.1.1), scaleE m c R.1.2),
    (B * R.2.1, R.2.2)), Prod.ext h1.symm hy3.symm, fun hj => c * b hj, hg,
      fun W => ⟨m, c, fun hj => c * b hj, hm, hm', hc, hg, rfl⟩⟩

/-- The reduction of Mamba-3 with output normalization: the map (iv) and the gains. -/
private theorem reducible_mamba3Norm {H p u dv : ℕ} {εq εk : ℝ} {ε : Fin H → ℝ} (hH : 0 < H) :
    DivReducible T d (mamba3Norm H p u dv εq εk ε) := by
  let E : Type := (Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ ×
    (Mamba3Params (Fin H) (Fin p) (Fin u) × (Fin H × Fin dv → ℝ))) ×
      (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))
  -- the parameters without the columns
  let l : E →ₗ[ℝ] Mamba3Params (Fin H) (Fin p) (Fin u) × (Fin H × Fin dv → ℝ) :=
    { toFun := fun R => R.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine reducibleBy_of_core (E := E) ((reducibleBy_mamba3Gains hH).prod (reducibleBy_ones _)) l
    (fun y => ⟨((0, y), 0), rfl⟩) (fun R hR => Entries.fixed_prod.2 ⟨Entries.fixed_prod.2
      ⟨Entries.fixed_none _, hR⟩, Entries.fixed_none _⟩) fun B (R : E) y hy => ?_
  obtain ⟨⟨m, c, hm, hm', hc, hy1⟩, hγ, hy2⟩ := hy
  have hg : ∀ j, (R.1.2.2 j)⁻¹ ≠ 0 := fun j => inv_ne_zero (hγ j)
  exact ⟨((scaleV (fun _ _ => c⁻¹) (B * R.1.1), (scaleE m c R.1.2.1,
    fun hj => (R.1.2.2 hj)⁻¹ * R.1.2.2 hj)), (B * R.2.1, R.2.2)),
      Prod.ext hy1.symm (inv_mul_eq_one hγ hy2), fun j => (R.1.2.2 j)⁻¹, hg,
        fun W => ⟨m, c, fun j => (R.1.2.2 j)⁻¹, hm, hm', hc, hg, rfl⟩⟩

/-- The reduction of softmax attention with an output gate: the gains `γ^K` and the first entries of
the columns of `W_V`. -/
private theorem reducible_gatedSoftmax {H G p u dv : ℕ} {grp : Fin H → Fin G} {ϑ : Fin p → ℝ}
    {εq : Fin H → ℝ} {εk : Fin G → ℝ} (hd : 0 < d) :
    DivReducible T d (gatedSoftmax H G p u dv grp ϑ εq εk) := by
  let E : Type := (Matrix (Fin d) (SoftmaxCol (Fin G) (Fin H) (RotChan (Fin p) (Fin u))
    (Fin dv)) ℝ × ((RotChan (Fin p) (Fin u) → ℝ) × (RotChan (Fin p) (Fin u) → ℝ))) ×
      (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))
  refine reducibleBy_of_core (E := E) ((reducibleBy_columns hd
    fun gj : Fin G × Fin dv => SoftmaxCol.v gj.1 gj.2).prod reducibleBy_softmaxGains)
      (LinearMap.fst ℝ _ _) (fun y => ⟨(y, 0), rfl⟩)
        (fun R hR => Entries.fixed_prod.2 ⟨hR, Entries.fixed_none _⟩) fun B (R : E) y hy => ?_
  obtain ⟨⟨b, hb, hy1, hy2⟩, m, hm, hm', hy3⟩ := hy
  -- the new columns
  have h1 : y.1 = scaleValues (fun g j => b (g, j)) (B * R.1.1) := by
    ext i k
    cases k
    case v g j => exact hy1 i (g, j)
    all_goals exact hy2 i _ fun _ => nofun
  exact ⟨((scaleValues (fun g j => b (g, j)) (B * R.1.1),
    (fun l => R.1.2.1 l / m l, fun l => m l * R.1.2.2 l)), (B * R.2.1, R.2.2)),
      Prod.ext h1.symm hy3.symm, fun hj => b (grp hj.1, hj.2), fun hj => hb _,
        fun W => ⟨m, fun g j => b (g, j), hm, hm', fun g j => hb (g, j), rfl⟩⟩

/-- The reduction of the second matrix of a SwiGLU or GeGLU layer: its first row becomes `1`. -/
private theorem reducibleBy_secondColumns {m : ℕ} (hd : 0 < d) :
    ReducibleBy (E := Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)
      (.prod .none (.oneRow id)) fun (B : Matrix (Fin d) (Fin d) ℝ) R R' =>
        ∃ g : Fin m → ℝ, (∀ j, g j ≠ 0) ∧
          R' = (B * R.1, Matrix.of fun i j => g j * (B * R.2) i j) := by
  refine reducibleBy_of_core (reducibleBy_columns hd (id : Fin m → Fin m)) (LinearMap.snd ℝ _ _)
    (fun y => ⟨(0, y), rfl⟩) (fun R hR => Entries.fixed_prod.2 ⟨Entries.fixed_none _, hR⟩)
      fun B R y hy => ?_
  obtain ⟨b, hb, hy1, -⟩ := hy
  exact ⟨_, (Matrix.ext fun i j => (hy1 i j).symm), b, hb, rfl⟩

/-- A `tanh` layer has no maps inside and no fixed entries. -/
private theorem reducible_tanh {m : ℕ} : DivReducible T d (tanh m) := by
  refine ReducibleBy.free fun B R => ⟨(tanh m).changeReads T d B R, fun _ => 1,
    fun _ => one_ne_zero, fun W => ?_⟩
  exact Prod.ext rfl (Matrix.ext fun _ _ => div_one _)

/-- A GELU layer has no maps inside and no fixed entries. -/
private theorem reducible_gelu {m : ℕ} : DivReducible T d (gelu m) := by
  refine ReducibleBy.free fun B R => ⟨(gelu m).changeReads T d B R, fun _ => 1,
    fun _ => one_ne_zero, fun W => ?_⟩
  exact Prod.ext rfl (Matrix.ext fun _ _ => div_one _)

/-- The reduction of a SwiGLU layer: the first entries of the second columns. -/
private theorem reducible_swiglu {m : ℕ} (hd : 0 < d) : DivReducible T d (swiglu m) := by
  refine ReducibleBy.mono (reducibleBy_secondColumns (m := m) hd) fun B R R' hR => ?_
  obtain ⟨g, hg, rfl⟩ := hR
  exact ⟨g, hg, fun W => ⟨g, hg, rfl⟩⟩

/-- The reduction of a GeGLU layer: the first entries of the second columns. -/
private theorem reducible_geglu {m : ℕ} (hd : 0 < d) : DivReducible T d (geglu m) := by
  refine ReducibleBy.mono (reducibleBy_secondColumns (m := m) hd) fun B R R' hR => ?_
  obtain ⟨g, hg, rfl⟩ := hR
  exact ⟨g, hg, fun W => ⟨g, hg, rfl⟩⟩

/-- The product of a matrix with one block for every head and a write. -/
private theorem headBlocks_mul_apply {I K ι : Type} [Fintype I] [Fintype K] [DecidableEq I]
    (P : I → Matrix K K ℝ) (W : Matrix (I × K) ι ℝ) (x : I × K) (k : ι) :
    (headBlocks P * W) x k = ∑ l, P x.1 x.2 l * W (x.1, l) k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · refine Finset.sum_congr rfl fun l _ => ?_
    show (if x.1 = x.1 then P x.1 x.2 l else 0) * W (x.1, l) k = _
    rw [ite_eq_left rfl]
  · intro i _ hi
    refine Finset.sum_eq_zero fun l _ => ?_
    show (if x.1 = i then P x.1 x.2 l else 0) * W (i, l) k = 0
    rw [ite_eq_right hi.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The reduction of softmax attention without an output gate.** The changes of basis of the
queries and keys give `W_Q` its entries, and those of the values make the first `d_h` rows of `W_V`
the identity. -/
private theorem reducible_softmax {H p u : ℕ} {ϑ : Fin p → ℝ} (hd : 0 < d)
    (hs : (softmax H p u ϑ).InScope T d) :
    ((softmax H p u ϑ).maps hd hs).Reducible ((softmax H p u ϑ).entries T d)
      ((softmax H p u ϑ).rowNum T d) := by
  have h : p * 2 + u ≤ d := by
    have h1 : 2 * p + u ≤ d := hs.2.1
    omega
  classical
  -- the queries of all heads
  obtain ⟨test, ht, ⟨Q₀, hQ₀⟩, hred⟩ := ReducibleBy.pi (ι := Fin H) fun _ =>
    reducibleBy_queries (d := d) (p := p) hd (by omega : u ≤ d)
  refine ⟨fun A R => test A R.1 * ∏ i, (firstRows h (A * R.2.2 i)).det,
    fun A R => headBlocks fun i => firstRows h (A * R.2.2 i), ?_, ?_, ?_, fun A R hR S hS => ?_⟩
  · -- `test` is analytic
    have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ ×
        ((Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
          (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
            (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ)) => (x.1, x.2.1)) Set.univ :=
      analyticOnNhd_fst.prod (analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))
    refine (ht.comp e1 (Set.mapsTo_univ _ _)).mul (Finset.analyticOnNhd_fun_prod _ fun i _ => ?_)
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun l _ => analytic_values i _ _)
  · -- `next` is analytic
    refine fun x _ => analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => ?_
    show AnalyticAt ℝ (fun x : Matrix (Fin d) (Fin d) ℝ ×
        ((Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
          (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
            (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ)) =>
      if a.1 = b.1 then (x.1 * x.2.2.2 a.1) (Fin.castLE h (chanNum p u a.2)) b.2 else 0) x
    split_ifs
    · exact analytic_values a.1 _ _ x (Set.mem_univ _)
    · exact analyticAt_const
  · -- weights with `test ≠ 0` and `next = 1` at `A = 1`
    have h1 : firstRows h ((1 : Matrix (Fin d) (Fin d) ℝ) * Matrix.of fun (k : Fin d)
        (l : RotChan (Fin p) (Fin u)) => if (k : ℕ) = chanNum p u l then (1 : ℝ) else 0) = 1 := by
      rw [Matrix.one_mul]
      ext l l'
      rw [Matrix.one_apply]
      exact ite_congr (propext ⟨fun e => (chanNum p u).injective (Fin.ext e),
        fun e => by rw [e]; rfl⟩) (fun _ => rfl) fun _ => rfl
    refine ⟨(Q₀, 0, fun _ => Matrix.of fun k l => if (k : ℕ) = chanNum p u l then 1 else 0), ?_,
      fun W => ?_⟩
    · refine mul_ne_zero hQ₀ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      exact fun e => one_ne_zero ((congrArg Matrix.det h1).trans Matrix.det_one ▸ e :
        (1 : ℝ) = 0)
    · have h2 : ∀ W : Matrix (Fin H × RotChan (Fin p) (Fin u)) (Fin d) ℝ,
          headBlocks (fun _ : Fin H => firstRows h ((1 : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.of fun (k : Fin d) (l : RotChan (Fin p) (Fin u)) =>
              if (k : ℕ) = chanNum p u l then (1 : ℝ) else 0)) * W = W := fun W => by
        rw [h1, headBlocks_one, Matrix.one_mul]
      exact h2 W
  · obtain ⟨Q', h1, h2⟩ := hred A R.1 (left_ne_zero_of_mul hR) S hS
    choose P hP hPc hQ' using h2
    -- the first rows of the values after the change of basis
    let S' : Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ :=
      S.submatrix (fun l => Fin.castLE h (chanNum p u l)) fun l => Fin.castLE h (chanNum p u l)
    let M (i : Fin H) : Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ :=
      firstRows h (S * A * R.2.2 i)
    have h3 : ∀ i, M i = S' * firstRows h (A * R.2.2 i) := fun i => by
      show firstRows h (S * A * R.2.2 i) = _
      rw [Matrix.mul_assoc]
      exact firstRows_mul h hS _
    have h4 : ∀ i, IsUnit (M i).det := fun i => by
      have h5 : S'.det = (S.submatrix (Fin.castLE h) (Fin.castLE h)).det :=
        Matrix.det_submatrix_equiv_self (chanNum p u) (S.submatrix (Fin.castLE h) (Fin.castLE h))
      rw [h3, Matrix.det_mul, h5]
      exact isUnit_iff_ne_zero.2 (mul_ne_zero (hS.det_first h) (Finset.prod_ne_zero_iff.1
        (right_ne_zero_of_mul hR) i (Finset.mem_univ i)))
    refine ⟨(Q', fun i => S * A * R.2.1 i * ((P i)⁻¹)ᵀ, fun i => S * A * R.2.2 i * (M i)⁻¹),
      headBlocks fun _ => S', ?_, ?_, fun W => ?_⟩
    · -- the entries
      refine Entries.fixed_prod.2 ⟨h1, Entries.fixed_prod.2 ⟨Entries.fixed_none _,
        Entries.fixed_pi.2 fun i => Entries.fixed_idRows.2 fun k j hk => ?_⟩⟩
      have h5 := congrFun (congrFun (Matrix.mul_nonsing_inv (M i) (h4 i))
        ((chanNum p u).symm ⟨k, hk⟩)) ((chanNum p u).symm j)
      rw [Matrix.one_apply] at h5
      have h6 : Fin.castLE h (chanNum p u ((chanNum p u).symm ⟨k, hk⟩)) = k := by
        rw [Equiv.apply_symm_apply]
        rfl
      have h7 : (M i * (M i)⁻¹) ((chanNum p u).symm ⟨k, hk⟩) ((chanNum p u).symm j)
          = (S * A * R.2.2 i * (M i)⁻¹) k ((chanNum p u).symm j) := by
        show ∑ l, (S * A * R.2.2 i) (Fin.castLE h (chanNum p u ((chanNum p u).symm ⟨k, hk⟩))) l
          * (M i)⁻¹ l _ = _
        rw [h6]
        rfl
      refine h7.symm.trans (h5.trans (ite_congr (propext ⟨fun e => ?_, fun e => ?_⟩)
        (fun _ => rfl) fun _ => rfl))
      · exact congrArg Fin.val ((chanNum p u).symm.injective e)
      · exact congrArg _ (Fin.ext e)
    · -- the factors are lower triangular
      refine ⟨fun x y hxy => ?_, fun x => ?_⟩
      · show (if x.1 = y.1 then S' x.2 y.2 else 0) = 0
        split_ifs with e
        · refine hS.1 _ _ ?_
          have h5 : headRows H p u (x.1, x.2) < headRows H p u (x.1, y.2) := by
            rw [show ((x.1, y.2) : Fin H × RotChan (Fin p) (Fin u)) = y from Prod.ext e rfl]
            exact hxy
          exact Fin.lt_def.2 (Fin.lt_def.1 (headRows_lt h5))
        · rfl
      · show (if x.1 = x.1 then S' x.2 x.2 else 0) ≠ 0
        rw [ite_eq_left rfl]
        exact hS.2 _
    · -- the maps inside the layer
      obtain rfl : Q' = fun i => S * A * R.1 i * P i := funext hQ'
      have h5 : ∀ i, IsUnit ((M i)⁻¹).det := fun i => Matrix.isUnit_nonsing_inv_det _ (h4 i)
      refine ⟨P, fun i => (M i)⁻¹, fun i => ⟨hP i, hPc i ϑ, h5 i⟩, Prod.ext rfl ?_⟩
      -- the inverse of `(M i)⁻¹` is `M i`
      have h6 : ∀ (W : Matrix (Fin H × RotChan (Fin p) (Fin u)) (Fin d) ℝ),
          headBlocks (fun _ => S') * headBlocks (fun i => firstRows h (A * R.2.2 i)) * W
            = Matrix.of fun x k => ∑ l, ((M x.1)⁻¹)⁻¹ x.2 l * W (x.1, l) k := fun W => by
        ext x k
        have h7 : ((M x.1)⁻¹)⁻¹ = S' * firstRows h (A * R.2.2 x.1) := by
          rw [Matrix.nonsing_inv_nonsing_inv _ (h4 x.1), h3]
        rw [headBlocks_mul, headBlocks_mul_apply, Matrix.of_apply, h7]
      exact h6 W

/-- **The exact reduction of one layer,** together with a change of basis of the hidden states: the
maps inside the layer give the entries `HybridLayer.entries` their fixed values. -/
theorem reducible {T d : ℕ} (κ : HybridLayer) (hd : 0 < d) (h : κ.InScope T d) :
    (κ.maps hd h).Reducible (κ.entries T d) (κ.rowNum T d) := by
  cases κ with
  | gatedDeltaNet => exact (reducible_gatedDeltaNet h.2.2.1).reducible hd h
  | kimiLinear => exact (reducible_kimiLinear h.2.1 h.2.2.2.2.1).reducible hd h
  | kimiK3 => exact (reducible_kimiK3 h.2.1 h.2.2.2.2.1).reducible hd h
  | mamba2 => exact (reducible_mamba2 h.2.2.1).reducible hd h
  | mamba3 => exact (reducible_mamba3 hd h.1).reducible hd h
  | mamba3Norm => exact (reducible_mamba3Norm h.1).reducible hd h
  | gatedSoftmax => exact (reducible_gatedSoftmax hd).reducible hd h
  | softmax => exact reducible_softmax hd h
  | tanh => exact reducible_tanh.reducible hd h
  | gelu => exact reducible_gelu.reducible hd h
  | swiglu => exact (reducible_swiglu hd).reducible hd h
  | geglu => exact (reducible_geglu hd).reducible hd h

/-- **Proposition 2, the exact reduction:** for almost all weights `q` of a layer the maps inside
the layer lead to weights `q'` that have the fixed values at all entries of `HybridLayer.entries`:
the first taps, the gains, the first rows of `W↓`, and so on. Their number is `HybridLayer.sym`
(`count_entries`), and `q'` computes the same map as `q` (`HybridLayer.Inside.out_eq`).
`Generically` says that this holds where some analytic function does not vanish, so at almost all
weights (`Generically.ae`). -/
theorem generically_exists_reduced {T d : ℕ} (κ : HybridLayer) (hd : 0 < d) (h : κ.InScope T d) :
    Generically fun q : (κ.spec T d).Wt => ∃ q' : (κ.spec T d).Wt,
      κ.Inside T d q q' ∧ (κ.entries T d).Fixed q'.1 :=
  (κ.reducible hd h).generically

end HybridLayer

end LinearHybrid
