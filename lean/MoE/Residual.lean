import MoE.Ordinary
import MoE.TopK

/-!
# Residual networks with mixture-of-experts layers

The layers of a residual network are attention, latent attention and MLP layers, and
mixture-of-experts layers with top-`k` routing, in any number and order (`MoEKind`). A
mixture-of-experts layer has a router `R ∈ ℝ^{d × X}`, SwiGLU experts, and one of the gating rules
of `MoE/Rules.lean`. Its hidden units are `J`, and the unit `j` belongs to the expert `ex j`.

* `ae_funDimOn_moe`: **the functional dimension.** For almost all weights `θ` it is

    `Params - dim 𝔤 - ∑_ℓ sym_ℓ(θ)`,

  over the inputs without ties, where `sym_ℓ` is the number of layer symmetries of an ordinary
  layer, and for a mixture of experts the number `moeSym` of the symmetries that are left by the
  selections that occur at `θ`: `d · dim(still) + #(used units) + 3 d · #(unused units)`.
* `ae_funDimOn_moe_le`: it is never larger than with all experts in use.
* `ae_funDimOn_moe_of_covers`: it is this largest value, if the selections that occur at `θ` cover
  the experts (`MoEKind.Covers`): for a softmax over the selected experts, all experts are linked by
  common selections; for the other two rules, every expert is selected.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- **The gating rules** of `MoE/Rules.lean`. -/
inductive Rule
  | softmaxSelected
  | softmaxAll
  | sigmoidSelected

namespace Rule

/-- The rule for the experts `X`. -/
noncomputable def gating (X : Type) [Fintype X] : Rule → Gating X
  | softmaxSelected => MoE.softmaxSelected X
  | softmaxAll => MoE.softmaxAll X
  | sigmoidSelected => MoE.sigmoidSelected X

/-- The number of motions of the logits that no gate sees when all experts are in use: the common
shift for a softmax, none for normalized sigmoids. -/
def shift : Rule → ℕ
  | softmaxSelected => 1
  | softmaxAll => 1
  | sigmoidSelected => 0

theorem rigid {X : Type} [Fintype X] (ρ : Rule) (𝒮 : Set (Finset X)) (d : Type) [Fintype d]
    [Nonempty d] : (ρ.gating X).Rigid 𝒮 d := by
  cases ρ
  · exact rigid_softmaxSelected 𝒮 d
  · exact rigid_softmaxAll 𝒮 d
  · exact rigid_sigmoidSelected 𝒮 d

/-- **The selections `𝒮` cover the experts:** every expert is selected, and for a softmax over the
selected experts all experts are linked by common selections. -/
def Covers {X : Type} (ρ : Rule) (𝒮 : Set (Finset X)) : Prop :=
  (∀ x, ∃ S ∈ 𝒮, x ∈ S) ∧ (ρ = softmaxSelected → ∀ x y, (linked 𝒮) x y)

/-- If the selections cover the experts, only the common shift of a softmax is invisible. For
normalized sigmoids every selection needs at least two experts. -/
theorem finrank_still {X : Type} [Fintype X] [Nonempty X] (ρ : Rule) {𝒮 : Set (Finset X)}
    (h : ρ.Covers 𝒮) (h2 : ρ = sigmoidSelected → ∀ S ∈ 𝒮, 2 ≤ S.card) :
    Module.finrank ℝ ((ρ.gating X).still 𝒮) = ρ.shift := by
  cases ρ
  · exact finrank_still_softmaxSelected_of_linked (h.2 rfl)
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨S, hS, hx⟩ := h.1 x
    exact finrank_still_softmaxAll ⟨S, hS, x, hx⟩
  · refine finrank_still_sigmoidSelected fun x => ?_
    obtain ⟨S, hS, hx⟩ := h.1 x
    exact ⟨S, hS, h2 rfl S hS, hx⟩

/-- There are always at least `shift` invisible motions. -/
theorem shift_le {X : Type} [Fintype X] [Nonempty X] (ρ : Rule) (𝒮 : Set (Finset X)) :
    ρ.shift ≤ Module.finrank ℝ ((ρ.gating X).still 𝒮) := by
  classical
  -- the constant vector is not seen by a softmax
  have h1 : ∀ g : Gating X, (fun _ => 1 : X → ℝ) ∈ g.still 𝒮 →
      1 ≤ Module.finrank ℝ (g.still 𝒮) := by
    intro g hg
    obtain ⟨x⟩ := ‹Nonempty X›
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hg⟩, fun h =>
      one_ne_zero (congrFun (congrArg Subtype.val h) x)⟩
  cases ρ
  · exact h1 _ (mem_still_softmaxSelected.2 fun _ _ _ _ _ _ => rfl)
  · by_cases h𝒮 : ∃ S ∈ 𝒮, S.Nonempty
    · exact h1 _ ((mem_still_softmaxAll h𝒮).2 fun _ _ => rfl)
    · exact h1 _ fun S hS x hx => absurd ⟨S, hS, x, hx⟩ h𝒮
  · exact Nat.zero_le _

end Rule

/-! ### The layers -/

/-- **The layers:** attention, latent attention or MLP layers, and mixtures of SwiGLU experts `X`
with the hidden units `J`, a gating rule, and the top-`k` selection `r`. -/
inductive MoEKind (T : Type) : Type 1
  | ordinary (κ : LayerKind T)
  | experts (ρ : Rule) (X J : Type) [Fintype X] [Fintype J] (k : ℕ) (r : TopK X k) (ex : J → X)

namespace MoEKind

variable {T : Type} [Fintype T]

/-- The layer, as one that chooses a pattern. -/
noncomputable def routed (d : Type) [Fintype d] : MoEKind T → Routed T d
  | ordinary κ => MoE.ordinary (κ.spec d)
  | @experts _ ρ X _ _ _ _ r ex => topkMoE T d .silu (ρ.gating X) r ex

/-- **The scope.** An ordinary layer is in the scope of `HyperLatent/Layers/Kinds.lean`, for the
token `t`. In a mixture of experts there is an expert, every expert has a hidden unit, and a token
selects at least one expert, and at least two for normalized sigmoids. -/
def Scope (d : Type) [Fintype d] (t : T) : MoEKind T → Prop
  | ordinary κ => κ.Scope d t
  | @experts _ ρ X _ _ _ k _ ex => Nonempty X ∧ Function.Surjective ex ∧ 1 ≤ k
      ∧ (ρ = .sigmoidSelected → 2 ≤ k ∧ 2 ≤ Fintype.card X)

/-- **The number of symmetries of the layer with all its parts in use:** the layer symmetries of an
ordinary layer, and `d · shift + |J|` for a mixture of experts, with `shift = 1` for a softmax and
`0` for normalized sigmoids. -/
noncomputable def sym (d : ℕ) : MoEKind T → ℕ
  | ordinary κ => κ.sym
  | @experts _ ρ _ J _ _ _ _ _ => d * ρ.shift + Fintype.card J

/-- **The number of symmetries of the layer with the patterns `𝒬`.** -/
noncomputable def symOf (d : Type) [Fintype d] : (κ : MoEKind T) → Set (κ.routed d).Pat → ℕ
  | ordinary κ, _ => κ.sym
  | @experts _ ρ X _ _ _ _ _ ex, 𝒬 => topkSym (ρ.gating X) ex (Fintype.card d) 𝒬

/-- **The patterns `𝒬` cover the experts** (see `Rule.Covers`). -/
def Covers (d : Type) [Fintype d] : (κ : MoEKind T) → Set (κ.routed d).Pat → Prop
  | ordinary _, _ => True
  | @experts _ ρ _ _ _ _ _ _ _, 𝒬 => ρ.Covers (selected 𝒬)

/-- **Every layer in the scope has the properties that the count uses.** -/
theorem good [Nonempty T] {d : Type} [Fintype d] (κ : MoEKind T) (hd : 2 ≤ Fintype.card d) {t : T}
    (h : κ.Scope d t) : (κ.routed d).Good (κ.symOf d) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  cases κ with
  | ordinary κ => exact ordinary_good κ hd h
  | experts ρ X J k r ex => exact topkMoE_good (fun 𝒮 => ρ.rigid 𝒮 d) h.2.1

/-- Ties are exceptional in every layer. -/
theorem fewTies {d : Type} [Fintype d] (κ : MoEKind T) : (κ.routed d).FewTies := by
  cases κ with
  | ordinary κ =>
    exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun _ _ _ => trivial,
      fun i => i.elim⟩
  | experts ρ X J k r ex => exact topkMoE_fewTies

end MoEKind

/-! ### The symmetries that are left by the selections -/

namespace MoEKind

variable {T d : Type} [Fintype T] [Fintype d]

/-- **The selections never leave fewer symmetries** than there are with all parts in use. -/
theorem sym_le_symOf [Nonempty d] (κ : MoEKind T) {t : T} (h : κ.Scope d t)
    (𝒬 : Set (κ.routed d).Pat) : κ.sym (Fintype.card d) ≤ κ.symOf d 𝒬 := by
  cases κ with
  | ordinary κ => exact le_rfl
  | experts ρ X J k r ex =>
    have : Nonempty X := h.1
    have h1 : ρ.shift ≤ Module.finrank ℝ ((ρ.gating X).still (selected 𝒬)) := ρ.shift_le _
    have h2 := card_used_le (selected 𝒬) ex
    have h3 : 1 ≤ 3 * Fintype.card d := by
      have := Fintype.card_pos (α := d)
      omega
    show Fintype.card d * ρ.shift + Fintype.card J ≤ Fintype.card d * _ + Fintype.card (Used _ ex)
      + 3 * Fintype.card d * (Fintype.card J - Fintype.card (Used _ ex))
    have h4 := Nat.mul_le_mul_left (Fintype.card d) h1
    have h5 := Nat.mul_le_mul_right (Fintype.card J - Fintype.card (Used (selected 𝒬) ex)) h3
    omega

/-- **Selections that cover the experts** leave only the symmetries of the layer with all its parts
in use. The patterns are some that the layer chooses. -/
theorem symOf_eq_sym (κ : MoEKind T) {t : T} (h : κ.Scope d t) {𝒬 : Set (κ.routed d).Pat}
    (h𝒬 : ∀ π ∈ 𝒬, ∃ R v, (κ.routed d).route R v = π) (hc : κ.Covers d 𝒬) :
    κ.symOf d 𝒬 = κ.sym (Fintype.card d) := by
  cases κ with
  | ordinary κ => rfl
  | experts ρ X J k r ex =>
    obtain ⟨hX, -, -, h2⟩ := h
    have hc' : ρ.Covers (selected (T := T) 𝒬) := hc
    have h3 : ρ = .sigmoidSelected → ∀ S ∈ selected (T := T) 𝒬, 2 ≤ S.card := by
      rintro hρ _ ⟨σ, hσ, t', rfl⟩
      obtain ⟨R, v, hR⟩ := h𝒬 σ hσ
      have h4 : σ t' = r.sel ((v * R.1) t') := (congrFun hR t').symm
      rw [h4, r.card_sel]
      exact le_min (h2 hρ).1 (h2 hρ).2
    show moeSym (ρ.gating X) ex (selected (T := T) 𝒬) (Fintype.card d) = _
    rw [moeSym_of_all _ fun j => hc'.1 (ex j), ρ.finrank_still hc' h3]
    rfl

end MoEKind

/-- **The number of parameters of a mixture of experts:** `d |X|` of the router and `3 d` for every
hidden unit. -/
theorem finrank_experts {T d X J : Type} [Fintype T] [Fintype d] [Fintype X] [Fintype J] (ρ : Rule)
    {k : ℕ} (r : TopK X k) (ex : J → X) :
    Module.finrank ℝ ((MoEKind.experts (T := T) ρ X J k r ex).routed d).Wt
      = Fintype.card d * Fintype.card X + 3 * Fintype.card d * Fintype.card J := by
  show Module.finrank ℝ ((Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) × Matrix J d ℝ) = _
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one]
  ring

/-! ### The theorems -/

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- The layers of a network, as layers that choose patterns. -/
noncomputable abbrev moeLayers (d : Type) [Fintype d] (κ : Fin L → MoEKind T) :
    Fin L → Routed T d := fun ℓ => (κ ℓ).routed d

/-- **The functional dimension of a residual network with mixture-of-experts layers,** for almost
all weights, over the inputs without ties: the number of parameters minus `dim 𝔤`, which is `d²`
without normalization and `d (d - 1)/2` under pre-RMSNorm, minus the symmetries of the layers that
are left by the selections that occur. -/
theorem ae_funDimOn_moe (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ,
      funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
        + (χ.dim (Fintype.card d)
          + ∑ ℓ, (κ ℓ).symOf d (seen true (moeLayers d κ) χ θ ℓ))
      = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hIn0 : Nonempty dIn := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := hIn0
  have hgood := fun ℓ => (κ ℓ).good hd (hκ ℓ)
  have h1 := ae_admissible (s := moeLayers d κ) (χ := χ) (dOut := dOut)
    (fun ℓ => (hgood ℓ).analytic) (fun ℓ => (κ ℓ).fewTies) hχ
      (x₀ := Matrix.of fun (_ : T) (_ : dIn) => 1) (fun _ h => one_ne_zero (congrFun h i₀)) μ
  have h2 := ae_funDimOn_routed (s := moeLayers d κ) (χ := χ) (fun ℓ => (κ ℓ).symOf d) hgood hχ hIn
    hOut μ
  filter_upwards [h1, h2] with θ hθ1 hθ2
  exact hθ2 ⟨_, hθ1⟩

/-- **The functional dimension is never larger** than the number of parameters minus `dim 𝔤` minus
the symmetries of the layers with all experts in use. -/
theorem ae_funDimOn_moe_le (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ,
      funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
      ≤ Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_funDimOn_moe κ χ hχ hd hIn hOut t hκ μ] with θ hθ
  have h1 : ∑ ℓ, (κ ℓ).sym (Fintype.card d)
      ≤ ∑ ℓ, (κ ℓ).symOf d (seen true (moeLayers d κ) χ θ ℓ) :=
    Finset.sum_le_sum fun ℓ _ => (κ ℓ).sym_le_symOf (hκ ℓ) _
  omega

/-- **The functional dimension is this largest value, if the selections that occur cover the
experts** in every layer: for almost all weights with this property, it is the number of parameters
minus `dim 𝔤` minus `d · shift + |J|` for every mixture of experts and the layer symmetries of the
other layers. -/
theorem ae_funDimOn_moe_of_covers (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (∀ ℓ, (κ ℓ).Covers d (seen true (moeLayers d κ) χ θ ℓ)) →
      funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
          + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  filter_upwards [ae_funDimOn_moe κ χ hχ hd hIn hOut t hκ μ] with θ hθ hc
  rw [← hθ]
  refine congrArg (fun n => _ + (χ.dim (Fintype.card d) + n)) (Finset.sum_congr rfl fun ℓ _ => ?_)
  refine ((κ ℓ).symOf_eq_sym (hκ ℓ) ?_ (hc ℓ)).symm
  rintro _ ⟨x, -, rfl⟩
  exact ⟨_, _, rfl⟩

end MoE
