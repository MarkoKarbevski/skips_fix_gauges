import MoE.Inference

/-!
# With more experts, one of them can stay unused

If a token uses `k` of more than `k (d + 1)` experts, there is a nonempty open set of weights at
which one expert is never selected (`exists_open_unused`). Its router column lies between the
others, so for every hidden state `v ≠ 0` at least `k` experts have a larger logit. There the
functional dimension is smaller than `Params - dim 𝔤 - layer symmetries`, by at least `3 d - 1`
(`exists_open_funDimOn_lt`).

For `k = 1` this is the case of at least `d + 2` experts. So the bound `d + 1` of
`MoE/Inference.lean` is sharp.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace MoEKind

variable {T : Type} [Fintype T]

/-- **A mixture of more than `k (d + 1)` experts,** of which a token uses `k`. -/
def ManyExperts (d : Type) [Fintype d] : MoEKind T → Prop
  | ordinary _ => False
  | @experts _ _ X _ _ _ k _ _ => k * (Fintype.card d + 1) + 1 ≤ Fintype.card X

/-- **An expert is unused:** no token selects it in any of the patterns `𝒬`. -/
def Unused (d : Type) [Fintype d] : (κ : MoEKind T) → Set (κ.routed d).Pat → Prop
  | ordinary _, _ => False
  | @experts _ _ X _ _ _ _ _ _, 𝒬 => ∃ x₀ : X, ∀ S ∈ selected (T := T) 𝒬, x₀ ∉ S

/-- **An unused expert costs at least `3 d - 1` dimensions.** -/
theorem sym_add_le_symOf {d : Type} [Fintype d] [Nonempty d] (κ : MoEKind T) {t : T}
    (h : κ.Scope d t) {𝒬 : Set (κ.routed d).Pat} (hu : κ.Unused d 𝒬) :
    κ.sym (Fintype.card d) + (3 * Fintype.card d - 1) ≤ κ.symOf d 𝒬 := by
  classical
  cases κ with
  | ordinary κ => exact hu.elim
  | experts ρ X J k r ex =>
    obtain ⟨x₀, hx₀⟩ := hu
    have : Nonempty X := h.1
    obtain ⟨j₀, hj₀⟩ := h.2.1 x₀
    have h1 : ρ.shift ≤ Module.finrank ℝ ((ρ.gating X).still (selected (T := T) 𝒬)) := ρ.shift_le _
    have h2 : Fintype.card (Used (selected (T := T) 𝒬) ex) < Fintype.card J := by
      refine Fintype.card_lt_of_injective_of_notMem
        (fun j : Used (selected (T := T) 𝒬) ex => (j.1 : J)) Subtype.val_injective (b := j₀) ?_
      rintro ⟨⟨j, S, hS, hj⟩, rfl⟩
      exact hx₀ S hS (hj₀ ▸ hj)
    have h3 := Fintype.card_pos (α := d)
    show Fintype.card d * ρ.shift + Fintype.card J + (3 * Fintype.card d - 1)
      ≤ Fintype.card d * _ + Fintype.card (Used (selected (T := T) 𝒬) ex)
        + 3 * Fintype.card d * (Fintype.card J - Fintype.card (Used (selected (T := T) 𝒬) ex))
    have h4 := Nat.mul_le_mul_left (Fintype.card d) h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h2
    have h5 : Fintype.card J - Fintype.card (Used (selected (T := T) 𝒬) ex) = m + 1 := by omega
    have h6 : m ≤ 3 * Fintype.card d * m := Nat.le_mul_of_pos_left m (by omega)
    rw [h5, Nat.mul_add, Nat.mul_one]
    omega

/-- For every direction `v ≠ 0`, one of the vectors `e_i` and `-(1, …, 1)` has a positive product
with `v`. -/
private theorem exists_simplex {d : Type} [Fintype d] [DecidableEq d] {v : d → ℝ} (hv : v ≠ 0) :
    ∃ o : Option d, 0 < ∑ i, v i * (o.elim (-1) fun i' => Pi.single (M := fun _ => ℝ) i' 1 i) := by
  classical
  by_cases h : ∃ i, 0 < v i
  · obtain ⟨i, hi⟩ := h
    refine ⟨some i, ?_⟩
    show 0 < ∑ j, v j * Pi.single (M := fun _ => ℝ) i 1 j
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
      fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, mul_one]
    exact hi
  · have h1 : ∀ i, v i ≤ 0 := fun i => not_lt.1 fun hi => h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    refine ⟨none, ?_⟩
    show 0 < ∑ j, v j * (-1)
    refine Finset.sum_pos' (fun j _ => by linarith [h1 j]) ⟨i, Finset.mem_univ i, ?_⟩
    have h2 : v i < 0 := lt_of_le_of_ne (h1 i) hi
    linarith

/-- **An open set of router weights at which an expert is never selected.** -/
private theorem exists_open_unused_layer {d : Type} [Fintype d] [Nonempty d] (κ : MoEKind T)
    (h : κ.ManyExperts d) : ∃ U : Set (κ.routed d).In, IsOpen U ∧ U.Nonempty ∧
      ∀ R ∈ U, ∀ 𝒬 : Set (κ.routed d).Pat,
        (∀ π ∈ 𝒬, ∃ v, (κ.routed d).calm R v ∧ (κ.routed d).route R v = π) → κ.Unused d 𝒬 := by
  classical
  cases κ with
  | ordinary κ => exact h.elim
  | experts ρ X J k r ex =>
    have hX : k * (Fintype.card d + 1) + 1 ≤ Fintype.card X := h
    -- `k` copies of the simplex, and the expert `x₀` in the middle
    obtain ⟨e⟩ : Nonempty (Option (Fin k × Option d) ↪ X) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
        exact hX)
    let x₀ : X := e none
    let In := Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)
    let P : In → (d → ℝ) → Prop := fun R v => ∀ c : Fin k, ∃ o : Option d,
      0 < ∑ i, v i * (R.1 i (e (some (c, o))) - R.1 i x₀)
    let R₀ : In := (Matrix.of fun i x => if hx : x ∈ Set.range e then
      ((e.toEquivRange.symm ⟨x, hx⟩).elim 0 fun p =>
        p.2.elim (-1) fun i' => Pi.single (M := fun _ => ℝ) i' 1 i) else 0, 0)
    have hR₀ : ∀ i y, R₀.1 i (e y) = y.elim 0 fun p =>
        p.2.elim (-1) fun i' => Pi.single (M := fun _ => ℝ) i' 1 i := by
      intro i y
      show (if hx : e y ∈ Set.range e then _ else _) = _
      rw [dite_eq_left ⟨y, rfl⟩]
      have h1 : e.toEquivRange.symm ⟨e y, ⟨y, rfl⟩⟩ = y :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
      rw [h1]
    have h0 : ∀ v : d → ℝ, v ≠ 0 → P R₀ v := by
      intro v hv c
      obtain ⟨o, ho⟩ := exists_simplex hv
      refine ⟨o, ?_⟩
      have h1 : ∀ i, R₀.1 i (e (some (c, o))) - R₀.1 i x₀
          = o.elim (-1) fun i' => Pi.single (M := fun _ => ℝ) i' 1 i := fun i => by
        rw [hR₀, hR₀]
        exact sub_zero _
      simp only [h1]
      exact ho
    -- the property holds near `R₀` for all `v` on the sphere
    have h1 : ∀ᶠ R in 𝓝 R₀, ∀ v ∈ Metric.sphere (0 : d → ℝ) 1, P R v := by
      refine (isCompact_sphere (0 : d → ℝ) 1).eventually_forall_of_forall_eventually fun v hv => ?_
      refine eventually_all.2 fun c => ?_
      obtain ⟨o, ho⟩ := h0 v (fun h2 => by
        rw [h2, mem_sphere_zero_iff_norm, norm_zero] at hv
        exact zero_ne_one hv) c
      have hent : ∀ i x, Continuous fun z : In × (d → ℝ) => z.1.1 i x := fun i x =>
        (continuous_apply x).comp ((continuous_apply i).comp
          ((continuous_fst.comp continuous_fst : Continuous fun z : In × (d → ℝ) => z.1.1)))
      have hc : Continuous fun z : In × (d → ℝ) =>
          ∑ i, z.2 i * (z.1.1 i (e (some (c, o))) - z.1.1 i x₀) :=
        continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
          ((hent i _).sub (hent i _))
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (a := (0 : ℝ)) ho)] with z hz
      exact ⟨o, hz⟩
    obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 h1
    refine ⟨U, hUo, ⟨R₀, hU0⟩, fun R hR 𝒬 h𝒬 => ⟨x₀, ?_⟩⟩
    rintro _ ⟨σ, hσ, t, rfl⟩ hx₀
    obtain ⟨v, hcalm, hroute⟩ := h𝒬 σ hσ
    let R' : In := R
    have hσt : σ t = r.sel ((v * R'.1) t) := (congrFun hroute t).symm
    rw [hσt] at hx₀
    have hcard : (r.sel ((v * R'.1) t)).card ≤ k := (r.card_sel _).le.trans (min_le_left _ _)
    have hk : 1 ≤ k := le_trans (Finset.card_pos.2 ⟨_, hx₀⟩) hcard
    have hnt : r.NoTie ((v * R'.1) t) := hcalm t
    have hz : ∀ x, (v * R'.1) t x = ∑ i, v t i * R'.1 i x := fun _ => rfl
    have hv : v t ≠ 0 := by
      intro hv
      -- all logits are `0`, and some expert is not selected
      have h2 : k < (Finset.univ : Finset X).card := by
        rw [Finset.card_univ]
        have := Nat.mul_le_mul_left k (Nat.le_add_left 1 (Fintype.card d))
        omega
      obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_lt h2)
      have h3 := hnt x₀ hx₀ y hy
      rw [hz, hz] at h3
      simp only [hv, Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_irrefl] at h3
    -- `k` experts have a larger logit than `x₀`
    have hn : 0 < ‖v t‖ := norm_pos_iff.2 hv
    have h3 : P R' (v t) := by
      intro c
      obtain ⟨o, ho⟩ := hU R hR (‖v t‖⁻¹ • v t) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']) c
      refine ⟨o, ?_⟩
      have h4 : ∑ i, (‖v t‖⁻¹ • v t) i * (R'.1 i (e (some (c, o))) - R'.1 i x₀)
          = ‖v t‖⁻¹ * ∑ i, v t i * (R'.1 i (e (some (c, o))) - R'.1 i x₀) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      have h5 : 0 < ∑ i, (‖v t‖⁻¹ • v t) i * (R'.1 i (e (some (c, o))) - R'.1 i x₀) := ho
      rw [h4] at h5
      exact (mul_pos_iff_of_pos_left (inv_pos.2 hn)).1 h5
    choose o ho using h3
    have h4 : ∀ c, e (some (c, o c)) ∈ r.sel ((v * R'.1) t) := by
      intro c
      by_contra hc
      have h5 := hnt x₀ hx₀ _ hc
      rw [hz, hz] at h5
      have h6 := ho c
      simp only [mul_sub, Finset.sum_sub_distrib] at h6
      linarith
    have h5 : (Finset.univ.image fun y : Option (Fin k) => e (y.map fun c => (c, o c)))
        ⊆ r.sel ((v * R'.1) t) := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      cases y with
      | none => exact hx₀
      | some c => exact h4 c
    have h6 := Finset.card_le_card h5
    have h7 : Function.Injective fun y : Option (Fin k) => e (y.map fun c => (c, o c)) :=
      e.injective.comp (Option.map_injective fun c c' hc => congrArg Prod.fst hc)
    rw [Finset.card_image_of_injective _ h7, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at h6
    omega

end MoEKind

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

omit [Nonempty T] in
/-- **With more than `k (d + 1)` experts in a layer, there is a nonempty open set of weights at
which one of them is never selected,** with skips and without. -/
theorem exists_open_unused [Nonempty d] (b : Bool) (κ : Fin L → MoEKind T) (χ : HiddenNorm L)
    (ℓ₀ : Fin L) (h : (κ ℓ₀).ManyExperts d) :
    ∃ U : Set (NetParams d dIn dOut (RoutedWts (moeLayers d κ))), IsOpen U ∧ U.Nonempty ∧
      ∀ θ ∈ U, (κ ℓ₀).Unused d (seen b (moeLayers d κ) χ θ ℓ₀) := by
  obtain ⟨U, hUo, ⟨R, hR⟩, hU⟩ := (κ ℓ₀).exists_open_unused_layer h
  have hc : Continuous fun θ : NetParams d dIn dOut (RoutedWts (moeLayers d κ)) => (θ.2.1 ℓ₀).1 :=
    continuous_fst.comp ((continuous_apply ℓ₀).comp (continuous_fst.comp continuous_snd))
  refine ⟨_, hUo.preimage hc, ⟨(0, Pi.single ℓ₀ (R, 0), 0), ?_⟩, fun θ hθ => hU _ hθ _ ?_⟩
  · show (Pi.single (M := fun ℓ => (moeLayers d κ ℓ).Wt) ℓ₀ (R, 0) ℓ₀).1 ∈ U
    rw [Pi.single_eq_same]
    exact hR
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx ℓ₀, rfl⟩

/-- **There the functional dimension is smaller,** by at least `3 d - 1`, for almost all weights of
this open set. -/
theorem exists_open_funDimOn_lt (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (ℓ₀ : Fin L) (h : (κ ℓ₀).ManyExperts d)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∃ U : Set (NetParams d dIn dOut (RoutedWts (moeLayers d κ))), IsOpen U ∧ U.Nonempty ∧
      ∀ᵐ θ ∂μ, θ ∈ U →
        funDimOn (routedFam true (moeLayers d κ) χ) {x | Admissible true (moeLayers d κ) χ θ x} θ
            + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym (Fintype.card d))
            + (3 * Fintype.card d - 1)
          ≤ Module.finrank ℝ (NetParams d dIn dOut (RoutedWts (moeLayers d κ))) := by
  classical
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨U, hUo, hUn, hU⟩ := exists_open_unused (dIn := dIn) (dOut := dOut) true κ χ ℓ₀ h
  refine ⟨U, hUo, hUn, ?_⟩
  filter_upwards [ae_funDimOn_moe κ χ hχ hd hIn hOut t hκ μ] with θ hθ hmem
  have h1 := (κ ℓ₀).sym_add_le_symOf (hκ ℓ₀) (hU θ hmem)
  have h2 : ∑ ℓ, (κ ℓ).sym (Fintype.card d) + (3 * Fintype.card d - 1)
      ≤ ∑ ℓ, (κ ℓ).symOf d (seen true (moeLayers d κ) χ θ ℓ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ₀),
      ← Finset.add_sum_erase _ (fun ℓ => (κ ℓ).symOf d (seen true (moeLayers d κ) χ θ ℓ))
        (Finset.mem_univ ℓ₀)]
    have h3 := Finset.sum_le_sum (s := Finset.univ.erase ℓ₀) fun ℓ _ =>
      (κ ℓ).sym_le_symOf (hκ ℓ) (seen true (moeLayers d κ) χ θ ℓ)
    omega
  omega

end MoE
