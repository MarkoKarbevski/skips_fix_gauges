import MoE.Residual

/-!
# Networks without skips with mixture-of-experts layers

The layers are those of `MoE/Residual.lean`, in any number and order. In an attention layer every
token attends to itself, and latent attention is left out (`MoEKind.SkiplessScope`).

Without skips every layer has its own change of basis. For a mixture of experts, one needs that the
tokens agree on it. They do if the selections that occur are **connected** (`MoEKind.Linked`): every
selection has at least `d` hidden units, and any two selections are connected by a chain of
selections in which neighbors share at least `d` hidden units.

* `connected_of_wide`: if every expert has at least `d` hidden units, the selections are connected
  as soon as they link all experts.
* `connected_of_large`: if `d ≤ (2 k - E) m` for `E` experts with `m` hidden units each, all
  selections of `k` experts are connected.
* `ae_funDimOn_moe_skipless`: **the functional dimension without skips.** For almost all weights `θ`
  with connected selections it is

    `Params - (L + 1) dim 𝔤 - ∑_ℓ sym_ℓ(θ)`.

* `ae_funDimOn_moe_skipless_of_covers`: if the selections also cover the experts, `sym_ℓ(θ)` is
  `d · shift + |J|` for a mixture of experts.
* `ae_funDimOn_moe_gain`: **the gain of the skips:** for almost all weights at which this holds with
  and without skips, the skips raise the functional dimension by exactly `L dim 𝔤`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### When the selections are connected -/

section Connected

variable {X J : Type} [Fintype X] [Fintype J] {ex : J → X} {𝒮 : Set (Finset X)}

open Classical in
/-- **The number of hidden units of the expert `x`.** -/
noncomputable def units (ex : J → X) (x : X) : ℕ := (Finset.univ.filter fun j => ex j = x).card

omit [Fintype X] in
/-- A common expert with at least `n` hidden units makes two selections share `n` hidden units. -/
private theorem shared_of_mem {n : ℕ} (hwide : ∀ x, n ≤ units ex x) {S S' : Finset X} {x : X}
    (h : x ∈ S) (h' : x ∈ S') : n ≤ shared ex S S' := by
  classical
  refine (hwide x).trans (Finset.card_le_card fun j hj => ?_)
  have h1 := (Finset.mem_filter.1 hj).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 ▸ h, h1 ▸ h'⟩

omit [Fintype X] in
/-- **Wide experts:** if every expert has at least `n` hidden units, and the selections are not
empty and link all experts, then the selections are connected. -/
theorem connected_of_wide {n : ℕ} (hwide : ∀ x, n ≤ units ex x) (hne : ∀ S ∈ 𝒮, S.Nonempty)
    (hl : ∀ x y, (linked 𝒮) x y) : Connected n ex 𝒮 := by
  refine ⟨fun S hS => ?_, fun S hS S' hS' => ?_⟩
  · obtain ⟨x, hx⟩ := hne S hS
    exact shared_of_mem hwide hx hx
  · have h1 : ∀ x y, Relation.EqvGen (fun x y => ∃ S ∈ 𝒮, x ∈ S ∧ y ∈ S) x y →
        ((∃ S ∈ 𝒮, x ∈ S) ↔ ∃ S ∈ 𝒮, y ∈ S) ∧ ∀ S ∈ 𝒮, x ∈ S → ∀ S' ∈ 𝒮, y ∈ S' →
          Relation.EqvGen (fun A B => A ∈ 𝒮 ∧ B ∈ 𝒮 ∧ n ≤ shared ex A B) S S' := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨A, hA, hx, hy⟩ := h
        exact ⟨⟨fun _ => ⟨A, hA, hy⟩, fun _ => ⟨A, hA, hx⟩⟩, fun S hS hxS S' hS' hyS' =>
          (Relation.EqvGen.rel S A ⟨hS, hA, shared_of_mem hwide hxS hx⟩).trans _ _ _
            (.rel A S' ⟨hA, hS', shared_of_mem hwide hy hyS'⟩)⟩
      | refl x =>
        exact ⟨Iff.rfl, fun S hS hxS S' hS' hxS' =>
          .rel _ _ ⟨hS, hS', shared_of_mem hwide hxS hxS'⟩⟩
      | symm x y _ ih =>
        exact ⟨ih.1.symm, fun S hS hy S' hS' hx => (ih.2 S' hS' hx S hS hy).symm _ _⟩
      | trans x y z _ _ ih1 ih2 =>
        refine ⟨ih1.1.trans ih2.1, fun S hS hx S' hS' hz => ?_⟩
        obtain ⟨A, hA, hy⟩ := ih1.1.1 ⟨S, hS, hx⟩
        exact (ih1.2 S hS hx A hA hy).trans _ _ _ (ih2.2 A hA hy S' hS' hz)
    obtain ⟨x, hx⟩ := hne S hS
    obtain ⟨y, hy⟩ := hne S' hS'
    exact (h1 x y (hl x y)).2 S hS hx S' hS' hy

/-- **Large selections:** if every expert has at least `m` hidden units, every selection has at
least `k` experts, and `n ≤ (2 k - E) m` for the number `E` of experts, then the selections are
connected. -/
theorem connected_of_large {n k m : ℕ} (hm : ∀ x, m ≤ units ex x) (hk : ∀ S ∈ 𝒮, k ≤ S.card)
    (hn : n ≤ (2 * k - Fintype.card X) * m) : Connected n ex 𝒮 := by
  classical
  have h1 : ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮, n ≤ shared ex S S' := by
    intro S hS S' hS'
    -- two selections have at least `2 k - E` common experts
    have h2 : 2 * k - Fintype.card X ≤ (S ∩ S').card := by
      have h3 := Finset.card_union_add_card_inter S S'
      have h4 := Finset.card_le_univ (S ∪ S')
      have h5 := hk S hS
      have h6 := hk S' hS'
      omega
    -- each of them has at least `m` hidden units
    have h3 : (S ∩ S').card * m ≤ shared ex S S' := by
      have h4 : (Finset.univ.filter fun j => ex j ∈ S ∧ ex j ∈ S')
          = (S ∩ S').biUnion fun x => Finset.univ.filter fun j => ex j = x := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_inter]
        exact ⟨fun h => ⟨ex j, h, rfl⟩, fun ⟨x, h, hx⟩ => hx ▸ h⟩
      have h5 : shared ex S S' = (Finset.univ.filter fun j => ex j ∈ S ∧ ex j ∈ S').card := by
        unfold shared
        exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
      rw [h5, h4, Finset.card_biUnion fun x _ y _ hxy => Finset.disjoint_left.2 fun j hj hj' =>
        hxy ((Finset.mem_filter.1 hj).2.symm.trans (Finset.mem_filter.1 hj').2)]
      calc (S ∩ S').card * m = ∑ _x ∈ S ∩ S', m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun x _ => (hm x).trans (le_of_eq (by
          unfold units
          exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)))
    exact hn.trans ((Nat.mul_le_mul_right m h2).trans h3)
  exact ⟨fun S hS => h1 S hS S hS, fun S hS S' hS' => .rel _ _ ⟨hS, hS', h1 S hS S' hS'⟩⟩

end Connected

/-! ### The layers -/

namespace MoEKind

variable {T : Type} [Fintype T]

/-- **The scope without skips:** in an attention layer every token attends to itself, and latent
attention is left out. -/
def SkiplessScope (d : Type) [Fintype d] (t : T) : MoEKind T → Prop
  | ordinary κ => κ.Scope d t ∧ SelfSeeing κ
  | @experts _ ρ X J iX iJ k r ex => (@experts T ρ X J iX iJ k r ex).Scope d t

omit [Fintype T] in
theorem SkiplessScope.scope {d : Type} [Fintype d] {t : T} {κ : MoEKind T}
    (h : κ.SkiplessScope d t) : κ.Scope d t := by
  cases κ with
  | ordinary κ => exact h.1
  | experts ρ X J k r ex => exact h

/-- **The patterns `𝒬` are connected:** there is one, and the selections are connected by shared
hidden units. -/
def Linked (d : Type) [Fintype d] : (κ : MoEKind T) → Set (κ.routed d).Pat → Prop
  | ordinary _, _ => True
  | @experts _ _ _ _ _ _ _ _ ex, 𝒬 => 𝒬.Nonempty ∧ Connected (Fintype.card d) ex (selected 𝒬)

/-- **Every layer in the scope has the properties that the count without skips uses.** -/
theorem goodSkipless [Nonempty T] {d : Type} [Fintype d] (κ : MoEKind T) (hd : 2 ≤ Fintype.card d)
    {t : T} (h : κ.SkiplessScope d t) : (κ.routed d).GoodSkipless (κ.symOf d) (κ.Linked d) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  cases κ with
  | ordinary κ => exact ordinary_goodSkipless κ hd h.1 h.2
  | experts ρ X J k r ex =>
    have h1 := topkMoE_goodSkipless (T := T) (r := r) (fun 𝒮 => ρ.rigid 𝒮 d) h.2.1
    exact ⟨h1.toCalm, h1.symmetric, fun n π hok => h1.chained n π hok.2⟩

/-- An ordinary layer has no ties. -/
private theorem calm_or (d : Type) [Fintype d] (κ : MoEKind T) :
    (∀ R v, (κ.routed d).calm R v) ∨ ∀ 𝒬, κ.Linked d 𝒬 → 𝒬.Nonempty := by
  cases κ with
  | ordinary κ => exact .inl fun _ _ => trivial
  | experts ρ X J k r ex => exact .inr fun 𝒬 h => h.1

end MoEKind

/-! ### The theorems -/

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **The functional dimension of a network without skips with mixture-of-experts layers,** for
almost all weights at which the selections that occur are connected, over the inputs without ties:
the number of parameters minus `(L + 1) dim 𝔤`, minus the symmetries of the layers that are left by
the selections that occur. -/
theorem ae_funDimOn_moe_skipless (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (∀ ℓ, (κ ℓ).Linked d (seen false (moeLayers d κ) χ θ ℓ)) →
      funDimOn (routedFam false (moeLayers d κ) χ) {x | Admissible false (moeLayers d κ) χ θ x} θ
          + ((L + 1) * χ.dim (Fintype.card d)
            + ∑ ℓ, (κ ℓ).symOf d (seen false (moeLayers d κ) χ θ ℓ))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_funDimOn_routed_skipless (s := moeLayers d κ) (χ := χ)
    (fun ℓ => (κ ℓ).symOf d) (fun ℓ => (κ ℓ).Linked d) (fun ℓ => (κ ℓ).goodSkipless hd (hκ ℓ)) hχ
      hIn hOut μ] with θ hθ hl
  refine hθ ?_ hl
  -- an input without ties: a mixture of experts chooses a pattern, and ordinary layers have no ties
  by_cases h : ∀ ℓ, ∀ R v, ((κ ℓ).routed d).calm R v
  · exact ⟨0, fun ℓ => h ℓ _ _⟩
  · obtain ⟨ℓ, hℓ⟩ := not_forall.1 h
    obtain ⟨_, x, hx, -⟩ := ((κ ℓ).calm_or d).resolve_left hℓ _ (hl ℓ)
    exact ⟨x, hx⟩

/-- **If the selections also cover the experts,** the layer symmetries are those of the layers with
all experts in use: `d · shift + |J|` for every mixture of experts. -/
theorem ae_funDimOn_moe_skipless_of_covers (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (∀ ℓ, (κ ℓ).Linked d (seen false (moeLayers d κ) χ θ ℓ)
        ∧ (κ ℓ).Covers d (seen false (moeLayers d κ) χ θ ℓ)) →
      funDimOn (routedFam false (moeLayers d κ) χ) {x | Admissible false (moeLayers d κ) χ θ x} θ
          + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  filter_upwards [ae_funDimOn_moe_skipless κ χ hχ hd hIn hOut t hκ μ] with θ hθ hc
  rw [← hθ fun ℓ => (hc ℓ).1]
  refine congrArg (fun n => _ + ((L + 1) * χ.dim (Fintype.card d) + n))
    (Finset.sum_congr rfl fun ℓ _ => ?_)
  refine ((κ ℓ).symOf_eq_sym (hκ ℓ).scope ?_ (hc ℓ).2).symm
  rintro _ ⟨x, -, rfl⟩
  exact ⟨_, _, rfl⟩

/-- **The gain of the skips:** for almost all weights at which the selections cover the experts with
and without skips, and are connected without skips, the network with skips has a functional
dimension that is larger by exactly `L dim 𝔤`: `L d²` without normalization, and
`L d (d - 1)/2` under pre-RMSNorm. -/
theorem ae_funDimOn_moe_gain (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (∀ ℓ, (κ ℓ).Covers d (seen true (moeLayers d κ) χ θ ℓ)) →
      (∀ ℓ, (κ ℓ).Linked d (seen false (moeLayers d κ) χ θ ℓ)
        ∧ (κ ℓ).Covers d (seen false (moeLayers d κ) χ θ ℓ)) →
      funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
        = funDimOn (routedFam false (moeLayers d κ) χ)
            {x | Admissible false (moeLayers d κ) χ θ x} θ + L * χ.dim (Fintype.card d) := by
  filter_upwards [ae_funDimOn_moe_of_covers κ χ hχ hd hIn hOut t (fun ℓ => (hκ ℓ).scope) μ,
    ae_funDimOn_moe_skipless_of_covers κ χ hχ hd hIn hOut t hκ μ] with θ h1 h2 hc1 hc2
  have h3 := h1 hc1
  have h4 := h2 hc2
  have h5 : (L + 1) * χ.dim (Fintype.card d)
      = L * χ.dim (Fintype.card d) + χ.dim (Fintype.card d) := by ring
  omega

end MoE
