import MoE.SmallInputs

/-!
# The functional dimension at inference, for almost all weights

At inference a token uses the `k` experts with the largest logits. For a residual network with at
most `d + 1` experts in every layer, **for almost all weights every set of `k` experts is selected
at some input** (`ae_allSelected`). So the functional dimension over the inputs without ties is, for
almost all weights, the number of parameters minus `dim 𝔤` minus
`d · shift + |J|` for every mixture of experts and the layer symmetries of the other layers
(`ae_funDimOn_moe_eq`). The number `k` does not enter (`exists_ae_funDimOn_moe`). The bound `d + 1`
is sharp for `k = 1` (`MoE/Unused.lean`).

* `MoEKind.FewExperts`: at most `d + 1` experts. At generic weights the logits `v R` then take every
  value, up to a constant that is the same for all experts.
* `MoEKind.Several`: for a softmax over the selected experts, at least two are selected (or there is
  only one). With one selected expert this gate is `1`, and the outputs do not see the router.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- **A set of the right size with the largest logits is the selection.** -/
theorem TopK.sel_eq_of_card {X : Type} [Fintype X] {k : ℕ} (r : TopK X k) {z : X → ℝ} {S : Finset X}
    (hS : S.card = min k (Fintype.card X)) (h : ∀ x ∈ S, ∀ y ∉ S, z y < z x) : r.sel z = S := by
  classical
  refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [r.card_sel, hS])).symm
  by_contra hx'
  have h4 : ¬ r.sel z ⊆ S := fun h5 =>
    hx' ((Finset.eq_of_subset_of_card_le h5 (by rw [r.card_sel, hS])) ▸ hx)
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h4
  exact absurd (h x hx y hy') (not_lt.2 (r.largest z y hy x hx'))

namespace MoEKind

variable {T : Type} [Fintype T]

/-- **At most `d + 1` experts.** -/
def FewExperts (d : Type) [Fintype d] : MoEKind T → Prop
  | ordinary _ => True
  | @experts _ _ X _ _ _ _ _ _ => Fintype.card X ≤ Fintype.card d + 1

/-- **With a softmax over the selected experts, at least two are selected,** or there is only one
expert. -/
def Several : MoEKind T → Prop
  | ordinary _ => True
  | @experts _ ρ X _ _ _ k _ _ => ρ = .softmaxSelected → 2 ≤ k ∨ Fintype.card X ≤ 1

/-- **Every set of `k` experts is selected:** for every such set there is a pattern in `𝒬` in which
all tokens select it. If there are fewer than `k` experts, it is the set of all. -/
def AllSelected (d : Type) [Fintype d] : (κ : MoEKind T) → Set (κ.routed d).Pat → Prop
  | ordinary _, _ => True
  | @experts _ _ X _ _ _ k _ _, 𝒬 =>
      ∀ S : Finset X, S.card = min k (Fintype.card X) → (fun _ : T => S) ∈ 𝒬

/-- The logits of a token take every value, up to a constant that is the same for all experts. -/
private def RouterOnto (d : Type) [Fintype d] : (κ : MoEKind T) → (κ.routed d).In → Prop
  | ordinary _, _ => True
  | @experts _ _ X J _ _ _ _ _, R =>
      ∀ z : X → ℝ, ∃ (v : d → ℝ) (c : ℝ), ∀ x,
        ∑ i, v i * (R : Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)).1 i x = z x + c

/-- At generic weights the differences of the router columns to one of them are independent. -/
private theorem generically_routerOnto {d : Type} [Fintype d] (κ : MoEKind T)
    (h : κ.FewExperts d) : Generically fun q : (κ.routed d).Wt => κ.RouterOnto d q.1 := by
  classical
  cases κ with
  | ordinary κ => exact Generically.of_forall fun _ => trivial
  | experts ρ X J k r ex =>
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact Generically.of_forall fun _ _ => ⟨0, 0, fun x => hX.elim x⟩
    let Y := {x : X // x ≠ x₀}
    let l : ((Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) × Matrix J d ℝ) →ₗ[ℝ] Matrix d Y ℝ :=
      { toFun := fun q => Matrix.of fun i y => q.1.1 i y.1 - q.1.1 i x₀
        map_add' := fun p q => Matrix.ext fun i y => add_sub_add_comm _ _ _ _
        map_smul' := fun a q => Matrix.ext fun i y => (mul_sub a _ _).symm }
    have hY : Fintype.card Y ≤ Fintype.card d := by
      have h1 : Fintype.card Y = Fintype.card X - 1 := Set.card_ne_eq x₀
      have h2 : Fintype.card X ≤ Fintype.card d + 1 := h
      omega
    have h1 := (generically_rank_mlf (m := d) (n := Y) hY).comp_linearMap
      (LinearMap.toContinuousLinearMap l) fun M =>
        ⟨((Matrix.of fun i x => if hx : x = x₀ then 0 else M i ⟨x, hx⟩, 0), 0),
          Matrix.ext fun i y => by
            show (if hx : y.1 = x₀ then (0 : ℝ) else M i ⟨y.1, hx⟩)
              - (if hx : x₀ = x₀ then (0 : ℝ) else M i ⟨x₀, hx⟩) = M i y
            rw [dite_eq_right y.2, dite_eq_left rfl, sub_zero]⟩
    refine h1.mono fun q hq z => ?_
    obtain ⟨B, hB⟩ := exists_left_inverse_mlh hq
    -- the differences to the expert `x₀`
    let v : d → ℝ := (fun y : Y => z y.1 - z x₀) ᵥ* B
    have hv : v ᵥ* l q = fun y : Y => z y.1 - z x₀ := by
      show ((fun y : Y => z y.1 - z x₀) ᵥ* B) ᵥ* l q = _
      have hB' : B * l q = 1 := hB
      rw [Matrix.vecMul_vecMul, hB', Matrix.vecMul_one]
    refine ⟨v, ∑ i, v i * q.1.1 i x₀ - z x₀, fun x => ?_⟩
    by_cases hx : x = x₀
    · rw [hx]
      show ∑ i, v i * q.1.1 i x₀ = _
      ring
    · have h2 : ∑ i, v i * (q.1.1 i x - q.1.1 i x₀) = z x - z x₀ := congrFun hv ⟨x, hx⟩
      have h3 : ∑ i, v i * (q.1.1 i x - q.1.1 i x₀)
          = ∑ i, v i * q.1.1 i x - ∑ i, v i * q.1.1 i x₀ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
      show ∑ i, v i * q.1.1 i x = _
      linarith

/-- **If the inputs of the layer reach every open cone, every selection occurs.** -/
private theorem allSelected_of_cones {d : Type} [Fintype d] (κ : MoEKind T) {R : (κ.routed d).In}
    (hR : κ.RouterOnto d R) {𝒬 : Set (κ.routed d).Pat}
    (h : ∀ D : Set (Matrix T d ℝ), IsOpen D → D.Nonempty →
      (∀ c : ℝ, 0 < c → ∀ v ∈ D, c • v ∈ D) → ∃ v ∈ D, (κ.routed d).route R v ∈ 𝒬) :
    κ.AllSelected d 𝒬 := by
  classical
  cases κ with
  | ordinary κ => trivial
  | experts ρ X J k r ex =>
    intro S hS
    obtain ⟨u, c₀, hu⟩ := hR fun x => if x ∈ S then 1 else 0
    let R' : Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ) := R
    -- the hidden states at which the logits of `S` are the largest ones, at every token
    let D : Set (Matrix T d ℝ) := {v | ∀ t, ∀ x ∈ S, ∀ y ∉ S, (v * R'.1) t y < (v * R'.1) t x}
    have hopen : IsOpen D := by
      refine isOpen_iff_mem_nhds.2 fun v hv => ?_
      have hcont : ∀ t x, ContinuousAt (fun v : Matrix T d ℝ => (v * R'.1) t x) v := fun t x =>
        (analyticAt_entry (analyticAt_matrix_mul analyticAt_id analyticAt_const) t x).continuousAt
      have h1 : ∀ᶠ w : Matrix T d ℝ in 𝓝 v, ∀ t x y, x ∈ S → y ∉ S →
          (w * R'.1) t y < (w * R'.1) t x := by
        refine eventually_all.2 fun t => eventually_all.2 fun x => eventually_all.2 fun y => ?_
        by_cases hxy : x ∈ S ∧ y ∉ S
        · filter_upwards [(hcont t y).eventually_lt (hcont t x) (hv t x hxy.1 y hxy.2)]
            with w hw _ _
          exact hw
        · exact Eventually.of_forall fun w hx hy => absurd ⟨hx, hy⟩ hxy
      filter_upwards [h1] with w hw t x hx y hy
      exact hw t x y hx hy
    -- the logits `1` on `S` and `0` elsewhere
    have hne : D.Nonempty := by
      refine ⟨Matrix.of fun _ => u, fun t x hx y hy => ?_⟩
      show ∑ i, u i * R'.1 i y < ∑ i, u i * R'.1 i x
      have h1 := hu x
      have h2 := hu y
      rw [ite_eq_left hx] at h1
      rw [ite_eq_right hy] at h2
      show ∑ i, u i * R'.1 i y < ∑ i, u i * R'.1 i x
      linarith
    have hcone : ∀ c : ℝ, 0 < c → ∀ v ∈ D, c • v ∈ D := by
      intro c hc v hv t x hx y hy
      have h1 : ∀ z, (c • v * R'.1) t z = c * (v * R'.1) t z := fun z => by
        rw [Matrix.smul_mul]
        rfl
      rw [h1, h1]
      exact mul_lt_mul_of_pos_left (hv t x hx y hy) hc
    obtain ⟨v, hv, hmem⟩ := h D hopen hne hcone
    have h1 : ((MoEKind.experts ρ X J k r ex).routed d).route R v = fun _ : T => S :=
      funext fun t => r.sel_eq_of_card hS (hv t)
    exact h1 ▸ hmem

/-- **If every set of `k` experts is selected, the selections cover the experts.** -/
theorem covers_of_allSelected [Nonempty T] {d : Type} [Fintype d] (κ : MoEKind T) {t : T}
    (h : κ.Scope d t) (hs : κ.Several) {𝒬 : Set (κ.routed d).Pat} (ha : κ.AllSelected d 𝒬) :
    κ.Covers d 𝒬 := by
  classical
  cases κ with
  | ordinary κ => trivial
  | experts ρ X J k r ex =>
    obtain ⟨hX, -, hk, -⟩ := h
    have hX1 : 1 ≤ Fintype.card X := Fintype.card_pos
    -- a set of the right size that contains a given small set
    have h1 : ∀ S₀ : Finset X, S₀.card ≤ min k (Fintype.card X) →
        ∃ S ∈ selected (T := T) 𝒬, S₀ ⊆ S := by
      intro S₀ hS₀
      obtain ⟨S, h2, -, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S₀) hS₀
        (by rw [Finset.card_univ]; exact min_le_right _ _)
      exact ⟨S, ⟨_, ha S h3, t, rfl⟩, h2⟩
    refine ⟨fun x => ?_, fun hρ x y => ?_⟩
    · obtain ⟨S, hS, h2⟩ := h1 {x} (by
        rw [Finset.card_singleton]
        exact le_min hk hX1)
      exact ⟨S, hS, h2 (Finset.mem_singleton_self x)⟩
    · by_cases hxy : x = y
      · exact hxy ▸ (linked _).refl x
      · obtain ⟨S, hS, h2⟩ := h1 {x, y} (by
          rw [Finset.card_pair hxy]
          have h3 : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff.2 ⟨x, y, hxy⟩
          rcases hs hρ with h4 | h4
          · exact le_min h4 h3
          · omega)
        exact Relation.EqvGen.rel x y ⟨S, hS, h2 (Finset.mem_insert_self x _),
          h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩

/-- **Layers that differ only in the number of experts that a token uses,** and in the choice at
ties. -/
inductive SameExperts : MoEKind T → MoEKind T → Prop
  | ordinary (κ : LayerKind T) : SameExperts (.ordinary κ) (.ordinary κ)
  | experts (ρ : Rule) (X J : Type) [Fintype X] [Fintype J] (k k' : ℕ) (r : TopK X k)
      (r' : TopK X k') (ex : J → X) :
      SameExperts (.experts ρ X J k r ex) (.experts ρ X J k' r' ex)

omit [Fintype T] in
theorem SameExperts.sym_eq {κ κ' : MoEKind T} (h : SameExperts κ κ') (d : ℕ) :
    κ.sym d = κ'.sym d := by
  cases h <;> rfl

theorem SameExperts.finrank_eq {κ κ' : MoEKind T} (h : SameExperts κ κ') (d : Type) [Fintype d] :
    Module.finrank ℝ (κ.routed d).Wt = Module.finrank ℝ (κ'.routed d).Wt := by
  cases h <;> rfl

end MoEKind

/-! ### The theorems -/

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **For almost all weights every set of `k` experts is selected,** in every layer of a residual
network with at most `d + 1` experts per layer, by all tokens of some input without ties. -/
theorem ae_allSelected (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hE : ∀ ℓ, (κ ℓ).FewExperts d)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ, (κ ℓ).AllSelected d (seen true (moeLayers d κ) χ θ ℓ) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have h1 := ae_exists_layerInput_mem (s := moeLayers d κ) (χ := χ) (dOut := dOut)
    (fun ℓ => (κ ℓ).tame hd (hκ ℓ)) (fun ℓ => ((κ ℓ).good hd (hκ ℓ)).analytic)
      (fun ℓ => (κ ℓ).fewTies) hχ hIn μ
  have h2 : ∀ᵐ θ ∂μ, ∀ ℓ, (κ ℓ).RouterOnto d (θ.2.1 ℓ).1 := by
    classical
    refine ae_all_iff.2 fun ℓ => ?_
    let l : NetParams d dIn dOut (RoutedWts (moeLayers d κ)) →L[ℝ] (moeLayers d κ ℓ).Wt :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (moeLayers d κ ℓ).Wt) ℓ).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    exact (((κ ℓ).generically_routerOnto (hE ℓ)).comp_linearMap l fun q =>
      ⟨(0, Pi.single ℓ q, 0), Pi.single_eq_same (M := fun ℓ => (moeLayers d κ ℓ).Wt) ℓ q⟩).ae μ
  filter_upwards [h1, h2] with θ h3 h4 ℓ
  refine (κ ℓ).allSelected_of_cones (h4 ℓ) fun D hD hne hcone => ?_
  obtain ⟨x, hx, hmem⟩ := h3 ℓ D hD hne hcone
  exact ⟨_, hmem, x, hx, rfl⟩

/-- **The functional dimension at inference.** For almost all weights of a residual network with at
most `d + 1` experts in every layer, over the inputs without ties, it is the number of parameters
minus `dim 𝔤` minus the symmetries of the layers with all experts in use. -/
theorem ae_funDimOn_moe_eq (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hE : ∀ ℓ, (κ ℓ).FewExperts d) (hk : ∀ ℓ, (κ ℓ).Several)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ,
      funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
          + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
        = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  filter_upwards [ae_funDimOn_moe_of_covers κ χ hχ hd hIn hOut t hκ μ,
    ae_allSelected (dOut := dOut) κ χ hχ hd hIn t hκ hE μ] with θ h1 h2
  exact h1 fun ℓ => (κ ℓ).covers_of_allSelected (hκ ℓ) (hk ℓ) (h2 ℓ)

omit [Nonempty T] in
/-- The numbers of parameters of two such networks are equal. -/
private theorem finrank_params_eq {κ κ' : Fin L → MoEKind T}
    (h : ∀ ℓ, MoEKind.SameExperts (κ ℓ) (κ' ℓ)) :
    Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))
      = Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ'))) := by
  have h1 : ∀ κ : Fin L → MoEKind T,
      Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))
        = Module.finrank ℝ (Matrix dIn d ℝ) + (∑ ℓ, Module.finrank ℝ ((κ ℓ).routed d).Wt
          + Module.finrank ℝ (Matrix d dOut ℝ)) := fun κ => by
    show Module.finrank ℝ (Matrix dIn d ℝ × ((∀ ℓ, ((κ ℓ).routed d).Wt) × Matrix d dOut ℝ)) = _
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype]
  rw [h1, h1]
  exact congrArg (fun n => _ + (n + _)) (Finset.sum_congr rfl fun ℓ _ => (h ℓ).finrank_eq d)

/-- **The number `k` of selected experts does not enter.** Two networks with at most `d + 1` experts
in every layer that differ only in the numbers `k`, such as one that is trained with all experts and
one that uses two of them, have the same functional dimension at almost all weights. -/
theorem exists_ae_funDimOn_moe (κ κ' : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hsame : ∀ ℓ, MoEKind.SameExperts (κ ℓ) (κ' ℓ))
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hE : ∀ ℓ, (κ ℓ).FewExperts d) (hk : ∀ ℓ, (κ ℓ).Several)
    (hκ' : ∀ ℓ, (κ' ℓ).Scope d t) (hE' : ∀ ℓ, (κ' ℓ).FewExperts d) (hk' : ∀ ℓ, (κ' ℓ).Several)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ')))) [μ'.IsAddHaarMeasure] :
    ∃ N : ℕ,
      (∀ᵐ θ ∂μ, funDimOn (routedFam true (moeLayers d κ) χ)
        {x | Admissible true (moeLayers d κ) χ θ x} θ = N) ∧
      (∀ᵐ θ ∂μ', funDimOn (routedFam true (moeLayers d κ') χ)
        {x | Admissible true (moeLayers d κ') χ θ x} θ = N) := by
  have h1 : ∑ ℓ, (κ ℓ).sym (Fintype.card d) = ∑ ℓ, (κ' ℓ).sym (Fintype.card d) :=
    Finset.sum_congr rfl fun ℓ _ => (hsame ℓ).sym_eq _
  have h2 := finrank_params_eq (d := d) (dIn := dIn) (dOut := dOut) hsame
  refine ⟨Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))
    - (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d)), ?_, ?_⟩
  · filter_upwards [ae_funDimOn_moe_eq κ χ hχ hd hIn hOut t hκ hE hk μ] with θ h
    omega
  · filter_upwards [ae_funDimOn_moe_eq κ' χ hχ hd hIn hOut t hκ' hE' hk' μ'] with θ h
    omega

end MoE
