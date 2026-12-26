import LinearHybrid.Layers.Reduced
import LinearHybrid.Layers.ReducedSoftmax
import LinearHybrid.MainSkipless
import LinearHybrid.Networks.Reduced

/-!
# The exact reductions

Paper, Proposition 2: "For almost all weights, (i) can make the first tap of every channel equal to
`1`, (ii) every `γ_j` or the first entry of every column of `W_V`, (iii) the first `r` rows of every
`W↓` the identity, and (iv) the number `δ` of one head and one gain `γ^K` for every rotated pair and
every other channel equal to `1`. Together they fix as many entries as the last row of Table 1 says,
the layer symmetries."

Appendix C (Reductions that reach the bound): "The maps of this paper can be applied together, and
they fix as many entries as the theorems call redundant."

* `HybridLayer.entries`: the entries of the inner weights of a layer that the maps inside the layer
  fix, with their values. `HybridLayer.count_entries`: their number is `HybridLayer.sym`, the *layer
  symmetries*. `HybridLayer.distinct_entries`: they are linearly independent, so all different.
* `HybridLayer.generically_exists_reduced`: **Proposition 2, the exact reduction** of one layer.
  `HybridLayer.reducible`: the same together with a change of basis of the hidden states.
* `ae_exists_reduced_hybrid`, `ae_exists_reduced_hybrid_skipless`: **Appendix C.** For almost all
  weights of a residual or a skipless network there are weights with the same function and with the
  fixed values at all entries of `hybridEntries` or `hybridSkiplessEntries`.
* `count_hybridEntries`, `count_hybridSkiplessEntries`: the number of these entries.
* `funDim_add_count_hybrid`, `funDim_add_count_hybrid_skipless`: at almost all weights it is the
  number of parameters minus the functional dimension.
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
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

/-- Helper: the number of channels with a convolution. -/
private theorem card_chan_fin (G H K V : ℕ) :
    Fintype.card (Chan (Fin G) (Fin H) (Fin K) (Fin V)) = 2 * (G * K) + H * V := by
  simp only [card_chan, Fintype.card_fin]

/-- Helper: the number of entries of Mamba-3 that the maps (iv) fix, `d_k - d_R/2 + 1`. -/
private theorem count_mamba3GainEntries {H : ℕ} (hH : 0 < H) (p u : ℕ) :
    (mamba3GainEntries H (Fin p) (Fin u)).count = p + u + 1 := by
  have h1 : Fintype.card {h : Fin H // (h : ℕ) = 0} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨⟨0, hH⟩, rfl⟩, fun x => Subtype.ext (Fin.ext x.2)⟩
  simp only [mamba3GainEntries, Entries.count_prod, Entries.count_none, Entries.count_row,
    Fintype.card_sum, Fintype.card_fin, h1]
  ring

/-- **The number of these entries is the number of layer symmetries.** "Together they fix as many
entries as the last row of Table 1 says." -/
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

open Entries in
/-- **The exact reduction of one layer,** together with a change of basis of the hidden states. -/
theorem reducible {T d : ℕ} (κ : HybridLayer) (hd : 0 < d) (h : κ.InScope T d) :
    Reducible (κ.spec T d) (κ.entries T d) (κ.rowNum T d) := by
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨-, -, hc, -⟩ := h
    refine (gated_reducible (T := Fin T) (((deltaCore_strict (n := T) (V := Fin dv) (grp := grp)
      (εq := εq) (εk := εk) hc (perHead_strict (d := d) (H := Fin H) (K := Fin dk))).normed
        Prod.fst ε Prod.snd)) (full_strict (J := Fin H × Fin dv)) a
          (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))).of_fixed fun R hR => ?_
    obtain ⟨h1, -⟩ := fixed_prod.1 hR
    obtain ⟨h2, h3⟩ := fixed_prod.1 (fixed_comap.1 h1)
    obtain ⟨h4, -⟩ := fixed_prod.1 (fixed_comap.1 h2)
    obtain ⟨-, h5⟩ := fixed_prod.1 h4
    exact fixed_prod.2 ⟨fixed_prod.2 ⟨fixed_none _, fixed_prod.2 ⟨fixed_prod.2 ⟨h5, fixed_none _⟩,
      h3⟩⟩, fixed_none _⟩
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨-, hc, -, -, hr, -⟩ := h
    refine (gated_reducible (T := Fin T) (((deltaCore_strict (n := T) (V := Fin dh)
      (grp := (id : Fin H → Fin H)) (εq := εq) (εk := εk) hc
        (perChannel_strict (d := d) (H := Fin H) (K := Fin dh) hr)).normed Prod.fst ε Prod.snd))
          (lowRank_strict (J := Fin H × Fin dh) hr) .sigmoid
            (finProdFinEquiv : Fin H × Fin dh ≃ Fin (H * dh))).of_fixed fun R hR => ?_
    obtain ⟨h1, h6⟩ := fixed_prod.1 hR
    obtain ⟨h2, h3⟩ := fixed_prod.1 (fixed_comap.1 h1)
    obtain ⟨h4, -⟩ := fixed_prod.1 (fixed_comap.1 h2)
    obtain ⟨h7, h5⟩ := fixed_prod.1 h4
    obtain ⟨h8, -⟩ := fixed_prod.1 h7
    exact fixed_prod.2 ⟨fixed_prod.2 ⟨fun x => h8 x, fixed_prod.2 ⟨fixed_prod.2
      ⟨h5, fixed_none _⟩, h3⟩⟩, h6⟩
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨-, hc, -, -, hr, -⟩ := h
    refine (gated_reducible (T := Fin T) (((deltaCore_strict (n := T) (V := Fin dh)
      (grp := (id : Fin H → Fin H)) (εq := εq) (εk := εk) hc
        (bounded_strict (d := d) (H := Fin H) (K := Fin dh) hr)).normed Prod.fst ε Prod.snd))
          (full_strict (J := Fin H × Fin dh)) .sigmoid
            (finProdFinEquiv : Fin H × Fin dh ≃ Fin (H * dh))).of_fixed fun R hR => ?_
    obtain ⟨h1, -⟩ := fixed_prod.1 hR
    obtain ⟨h2, h3⟩ := fixed_prod.1 (fixed_comap.1 h1)
    obtain ⟨h4, -⟩ := fixed_prod.1 (fixed_comap.1 h2)
    obtain ⟨h7, h5⟩ := fixed_prod.1 h4
    obtain ⟨h8, h9⟩ := fixed_prod.1 h7
    exact fixed_prod.2 ⟨fixed_prod.2 ⟨fun x => h8 x, fixed_prod.2 ⟨fixed_prod.2 ⟨h5, h9⟩, h3⟩⟩,
      fixed_none _⟩
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨-, -, hc, -⟩ := h
    refine (gatedNorm_reducible (T := Fin T) (mamba2Core_strict (d := d) (n := T) (K := Fin dk)
      (V := Fin dv) (grp := grp) hc) (full_strict (J := Fin H × Fin dv)) .silu
        (fun hj => grp hj.1) ε
          (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))).of_fixed fun R hR => ?_
    obtain ⟨h1, h2⟩ := fixed_prod.1 hR
    obtain ⟨h3, -⟩ := fixed_prod.1 h1
    obtain ⟨h4, -⟩ := fixed_prod.1 (fixed_comap.1 h3)
    exact fixed_prod.2 ⟨fixed_prod.2 ⟨fixed_prod.2 ⟨fixed_none _, fixed_prod.2 ⟨h4, fixed_none _⟩⟩,
      fixed_none _⟩, h2⟩
  | mamba3 H p u dv εq εk =>
    obtain ⟨hH, -⟩ := h
    exact gated_reducible (T := Fin T) (mamba3Core_scaled (n := T) (R := Fin p) (U := Fin u)
      (V := Fin dv) (εq := εq) (εk := εk) hd hH) (full_strict (J := Fin H × Fin dv)) .silu
        (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨hH, -⟩ := h
    refine (gated_reducible (T := Fin T) ((mamba3Core_strict (d := d) (n := T) (R := Fin p)
      (U := Fin u) (V := Fin dv) (εq := εq) (εk := εk) hH).normed Prod.fst ε id)
        (full_strict (J := Fin H × Fin dv)) .silu
          (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))).of_fixed fun R hR => ?_
    obtain ⟨h1, -⟩ := fixed_prod.1 hR
    obtain ⟨h2, h3⟩ := fixed_prod.1 (fixed_comap.1 h1)
    obtain ⟨-, h4⟩ := fixed_prod.1 h2
    exact fixed_prod.2 ⟨fixed_prod.2 ⟨fixed_none _, fixed_prod.2 ⟨h4, h3⟩⟩, fixed_none _⟩
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    exact gated_reducible (T := Fin T) (softmaxCore_scaled (n := T) (R := Fin p) (U := Fin u)
      (V := Fin dv) (grp := grp) (ϑ := ϑ) (εq := εq) (εk := εk) hd)
        (full_strict (J := Fin H × Fin dv)) .sigmoid
          (finProdFinEquiv : Fin H × Fin dv ≃ Fin (H * dv))
  | softmax H p u ϑ =>
    obtain ⟨-, hdh, -⟩ := h
    exact softmaxLayer_reducible hd (by omega) ϑ
  | tanh m => exact mlpLayer_reducible _ _
  | gelu m => exact mlpLayer_reducible _ _
  | swiglu m => exact gatedLayer_reducible hd _ _
  | geglu m => exact gatedLayer_reducible hd _ _

/-- **Proposition 2, the exact reduction:** for almost all weights `q` of a layer there are weights
`q'` that compute the same map and have the fixed values at all entries of `HybridLayer.entries`,
the first taps, the gains, the first rows of `W↓`, and so on. Their number is `HybridLayer.sym`
(`count_entries`). `Generically` says that this holds where some analytic function does not vanish,
so at almost all weights (`Generically.ae`). -/
theorem generically_exists_reduced {T d : ℕ} (κ : HybridLayer) (hd : 0 < d) (h : κ.InScope T d) :
    Generically fun q : (κ.spec T d).Wt => ∃ q' : (κ.spec T d).Wt,
      (∀ v, (κ.spec T d).out q' v = (κ.spec T d).out q v) ∧ (κ.entries T d).Fixed q'.1 :=
  (κ.reducible hd h).generically

end HybridLayer

/-! ### The reduction of a network -/

variable {T d dIn dOut L : ℕ} {κ : Fin L → HybridLayer}

/-- **The entries of a residual network that the reduction fixes:** the first `d` columns of the
readout `D` are the identity, or a lower triangular matrix under pre-RMSNorm, and in every layer the
entries `HybridLayer.entries` have their fixed values. -/
noncomputable def hybridEntries (κ : Fin L → HybridLayer) (T : ℕ) (χ : HiddenNorm L)
    (hOut : d ≤ dOut) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))) :=
  residualEntries (hybridSpec κ T d) (fun ℓ => (κ ℓ).entries T d) χ hOut

/-- **The entries of a skipless network that the reduction fixes:** the first `d` rows of the
embedding `E` and of the write of every layer are the identity, or lower triangular matrices under
pre-RMSNorm, and in every layer the entries `HybridLayer.entries` have their fixed values. -/
noncomputable def hybridSkiplessEntries (κ : Fin L → HybridLayer) (T : ℕ) (χ : HiddenNorm L)
    (hIn : d ≤ dIn) (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    Entries (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))) :=
  skiplessEntries (hybridSpec κ T d) (fun ℓ => (κ ℓ).entries T d) χ hIn
    fun ℓ => HybridLayer.firstRow (T := T) (hr ℓ)

/-- **The number of the fixed entries of a residual network** is `d²`, or `d (d - 1)/2` under
pre-RMSNorm, plus the layer symmetries. -/
theorem count_hybridEntries (χ : HiddenNorm L) (hd : 0 < d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) :
    (hybridEntries (dIn := dIn) κ T χ hOut).count = χ.dim d + ∑ ℓ, (κ ℓ).sym :=
  (count_residualEntries _ χ hOut).trans (congrArg _
    (Finset.sum_congr rfl fun ℓ _ => (κ ℓ).count_entries hd (hκ ℓ)))

/-- **The number of the fixed entries of a skipless network** is `(L + 1) d²`, or `(L + 1) d (d -
1)/2` under pre-RMSNorm, plus the layer symmetries. -/
theorem count_hybridSkiplessEntries (χ : HiddenNorm L) (hd : 0 < d) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    (hybridSkiplessEntries (dOut := dOut) κ T χ hIn hr).count
      = (L + 1) * χ.dim d + ∑ ℓ, (κ ℓ).sym :=
  (count_skiplessEntries _ χ hIn _).trans (congrArg _
    (Finset.sum_congr rfl fun ℓ _ => (κ ℓ).count_entries hd (hκ ℓ)))

/-- The fixed entries of a residual network are linearly independent. -/
theorem distinct_hybridEntries (χ : HiddenNorm L) (hOut : d ≤ dOut) :
    (hybridEntries (dIn := dIn) κ T χ hOut).Distinct :=
  distinct_residualEntries (fun ℓ => (κ ℓ).distinct_entries) χ hOut

/-- The fixed entries of a skipless network are linearly independent. -/
theorem distinct_hybridSkiplessEntries (χ : HiddenNorm L) (hIn : d ≤ dIn)
    (hr : ∀ ℓ, d ≤ (κ ℓ).rows) :
    (hybridSkiplessEntries (dOut := dOut) κ T χ hIn hr).Distinct :=
  distinct_skiplessEntries (fun ℓ => (κ ℓ).distinct_entries) χ hIn fun ℓ =>
    ((κ ℓ).rowNum T d).symm.injective.comp (Fin.castLE_injective (hr ℓ))

/-- **Appendix C, residual networks.** For almost all weights `θ` there are weights `θ'` with the
same function that have the fixed values at all entries of `hybridEntries`. -/
theorem ae_exists_reduced_hybrid (χ : HiddenNorm L) (hd : 0 < d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', residualFam (hybridSpec κ T d) χ θ' = residualFam (hybridSpec κ T d) χ θ
      ∧ (hybridEntries κ T χ hOut).Fixed θ' :=
  ae_exists_reduced_residual (fun ℓ => (κ ℓ).reducible hd (hκ ℓ)) χ hOut μ

/-- **Appendix C, skipless networks.** For almost all weights `θ` there are weights `θ'` with the
same function that have the fixed values at all entries of `hybridSkiplessEntries`. -/
theorem ae_exists_reduced_hybrid_skipless (χ : HiddenNorm L) (hd : 0 < d) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hr : ∀ ℓ, d ≤ (κ ℓ).rows)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ', skiplessFam (hybridSpec κ T d) χ θ' = skiplessFam (hybridSpec κ T d) χ θ
      ∧ (hybridSkiplessEntries κ T χ hIn hr).Fixed θ' :=
  ae_exists_reduced_skipless (fun ℓ => (κ ℓ).reducible hd (hκ ℓ))
    (fun ℓ => ((κ ℓ).rowNum T d).injective) χ hIn
      (fun ℓ i => by
        show (((κ ℓ).rowNum T d ((κ ℓ).rowNum T d |>.symm (Fin.castLE (hr ℓ) i)) : Fin _) : ℕ) = i
        rw [Equiv.apply_symm_apply]
        rfl) μ

/-- **"They fix as many entries as the theorems call redundant",** for residual networks: at almost
all weights the functional dimension and the number of the fixed entries add up to the number of
parameters. -/
theorem funDim_add_count_hybrid (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (hybridSpec κ T d) χ) θ
        + (hybridEntries (dIn := dIn) κ T χ hOut).count
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [count_hybridEntries χ (by omega) hOut hκ]
  exact funDim_hybrid χ hχ hT hd hIn hOut hκ μ

/-- **"They fix as many entries as the theorems call redundant",** for skipless networks. -/
theorem funDim_add_count_hybrid_skipless (χ : HiddenNorm L) (hχ : χ.Pos) (hT : 2 ≤ T) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope T d) (hw : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (hybridSpec κ T d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam (hybridSpec κ T d) χ) θ
        + (hybridSkiplessEntries (dOut := dOut) κ T χ hIn
          fun ℓ => HybridLayer.le_rows (hκ ℓ) (hw ℓ)).count
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  rw [count_hybridSkiplessEntries χ (by omega) hIn hκ]
  exact funDim_skipless χ hχ hT hd hIn hOut hκ hw μ

end LinearHybrid
