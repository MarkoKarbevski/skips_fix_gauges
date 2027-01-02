import MoE.Gating

/-!
# The gating rules in use

With logits `z` and a set `S` of selected experts, the gate of `x ∈ S` is

* `softmaxSelected`: `e^{z_x} / ∑_{y ∈ S} e^{z_y}`, the softmax over the selected experts, as in
  Mixtral. If all experts are selected, this is the softmax of a dense mixture of experts.
* `softmaxAll`: `e^{z_x} / ∑_y e^{z_y}`, the softmax over all experts, as in Switch Transformers.
* `sigmoidSelected`: `σ(z_x) / ∑_{y ∈ S} σ(z_y)`, as in DeepSeek-V3.

All three are `normalized w N`: `w(z_x) / ∑_{y ∈ N S} w(z_y)`.

The motions `n` of the logits that no gate sees, for selections `S ∈ 𝒮`:

* `mem_still_softmaxSelected`: `n` is constant on every `S ∈ 𝒮`. So the dimension is the number of
  classes of experts that are linked by common selections (`finrank_still_softmaxSelected`), and `1`
  if all experts are linked.
* `mem_still_softmaxAll`: `n` is constant, dimension `1`, if some `S ∈ 𝒮` is not empty.
* `mem_still_sigmoidSelected`: `n` vanishes on every `S ∈ 𝒮` with at least two experts. So the
  dimension is `0` if every expert occurs in such an `S`.

In each case nothing else is invisible (`rigid_…`).
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {X : Type} [Fintype X]

/-! ### Normalized rules -/

open Classical in
/-- The gate `w(z_x) / ∑_{y ∈ N} w(z_y)` of `x ∈ S`, and `0` outside `S`. -/
noncomputable def normGate (w : ℝ → ℝ) (N S : Finset X) (z : X → ℝ) (x : X) : ℝ :=
  if x ∈ S then w (z x) / ∑ y ∈ N, w (z y) else 0

section Norm

variable {w w' : ℝ → ℝ} {N S : Finset X} {x : X}

omit [Fintype X] in
theorem normGate_of_mem (hx : x ∈ S) (z : X → ℝ) :
    normGate w N S z x = w (z x) / ∑ y ∈ N, w (z y) := ite_eq_left hx

omit [Fintype X] in
theorem sum_weights_pos (hw : ∀ u, 0 < w u) (hS : S ⊆ N) (hx : x ∈ S) (z : X → ℝ) :
    0 < ∑ y ∈ N, w (z y) := Finset.sum_pos (fun y _ => hw (z y)) ⟨x, hS hx⟩

/-- **The gate of `x` does not move along `n`** if and only if
`w'(z_x) n_x ∑_y w(z_y) = w(z_x) ∑_y w'(z_y) n_y`. -/
theorem fderiv_normGate_eq_zero_iff (hw : ∀ u, 0 < w u) (hw' : ∀ u, HasDerivAt w (w' u) u)
    (hS : S ⊆ N) (hx : x ∈ S) (z n : X → ℝ) :
    fderiv ℝ (fun z => normGate w N S z x) z n = 0 ↔
      w' (z x) * n x * ∑ y ∈ N, w (z y) = w (z x) * ∑ y ∈ N, w' (z y) * n y := by
  have h0 := sum_weights_pos hw hS hx z
  have h1 : ∀ y : X, DifferentiableAt ℝ (fun z : X → ℝ => w (z y)) z := fun y =>
    ((hw' (z y)).comp_hasFDerivAt (f := fun z : X → ℝ => z y) z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y).hasFDerivAt).differentiableAt
  have h2 : (fun z => normGate w N S z x) = fun z => w (z x) / ∑ y ∈ N, w (z y) :=
    funext fun z => normGate_of_mem hx z
  have h3 : DifferentiableAt ℝ (fun z : X → ℝ => w (z x) / ∑ y ∈ N, w (z y)) z := by
    have h4 : DifferentiableAt ℝ (fun z : X → ℝ => ∑ y ∈ N, w (z y)) z :=
      DifferentiableAt.fun_sum fun y _ => h1 y
    simp only [div_eq_mul_inv]
    exact (h1 x).fun_mul
      ((hasDerivAt_inv h0.ne').comp_hasFDerivAt z h4.hasFDerivAt).differentiableAt
  -- the derivative along the line `z + s n`
  have h4 : HasDerivAt (fun s : ℝ => z + s • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add z
  have h5 : ∀ y, HasDerivAt (fun s : ℝ => w ((z + s • n) y)) (w' (z y) * n y) 0 := fun y =>
    HasDerivAt.comp_of_eq (0 : ℝ) (hw' (z y)) (hasDerivAt_pi.1 h4 y) (by simp)
  have h6 := (h5 x).fun_div (HasDerivAt.fun_sum (u := N) fun y _ => h5 y) (by
    simpa using h0.ne')
  have h7 := h3.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by simp)
  have h8 := h7.unique h6
  simp only [zero_smul, add_zero] at h8
  rw [h2, h8, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 h0.ne'), sub_eq_zero]

end Norm

/-- **A normalized gating rule:** the gate of `x ∈ S` is `w(z_x) / ∑_{y ∈ N S} w(z_y)`, with a
positive analytic function `w`. -/
noncomputable def normalized (w : ℝ → ℝ) (hw : ∀ u, 0 < w u) (ha : AnalyticOnNhd ℝ w Set.univ)
    (N : Finset X → Finset X) (hN : ∀ S, S ⊆ N S) : Gating X where
  p S := normGate w (N S) S
  analytic S x := by
    have h1 : ∀ y : X, AnalyticOnNhd ℝ (fun z : X → ℝ => w (z y)) Set.univ := fun y =>
      ha.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y).analyticOnNhd _)
        (Set.mapsTo_univ _ _)
    by_cases hx : x ∈ S
    · have h2 : (fun z => normGate w (N S) S z x) = fun z => w (z x) / ∑ y ∈ N S, w (z y) :=
        funext fun z => normGate_of_mem hx z
      rw [h2]
      exact fun z hz => (h1 x z hz).fun_div (Finset.analyticAt_fun_sum _ fun y _ => h1 y z hz)
        (sum_weights_pos hw (hN S) hx z).ne'
    · have h2 : (fun z => normGate w (N S) S z x) = fun _ => 0 := funext fun z => ite_eq_right hx
      rw [h2]
      exact analyticOnNhd_const
  zero_off S z x hx := ite_eq_right hx
  ne_zero S x hx := by
    rw [normGate_of_mem hx]
    exact (div_pos (hw _) (sum_weights_pos hw (hN S) hx 0)).ne'

/-- **Softmax over the selected experts.** -/
noncomputable def softmaxSelected (X : Type) [Fintype X] : Gating X :=
  normalized Real.exp Real.exp_pos (fun _ _ => analyticAt_rexp) id fun _ => subset_rfl

/-- **Softmax over all experts,** of which only the selected ones are used. -/
noncomputable def softmaxAll (X : Type) [Fintype X] : Gating X :=
  normalized Real.exp Real.exp_pos (fun _ _ => analyticAt_rexp) (fun _ => Finset.univ)
    Finset.subset_univ

/-- **Sigmoids, normalized over the selected experts.** -/
noncomputable def sigmoidSelected (X : Type) [Fintype X] : Gating X :=
  normalized Real.sigmoid Real.sigmoid_pos analyticOnNhd_sigmoid id fun _ => subset_rfl

/-! ### Softmax over the selected experts -/

/-- The gates do not see `n` at the logits `z` if and only if `n_x` is the weighted mean of `n`. -/
private theorem softmax_iff {N S : Finset X} (hS : S ⊆ N) {x : X} (hx : x ∈ S) (z n : X → ℝ) :
    fderiv ℝ (fun z => normGate Real.exp N S z x) z n = 0 ↔
      ∑ y ∈ N, Real.exp (z y) * (n y - n x) = 0 := by
  rw [fderiv_normGate_eq_zero_iff Real.exp_pos Real.hasDerivAt_exp hS hx, mul_assoc,
    mul_right_inj' (Real.exp_pos _).ne']
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_mul]
  constructor <;> intro h <;> linear_combination -h

/-- **No gate sees `n`** if and only if `n` is constant on every selection. -/
theorem mem_still_softmaxSelected {𝒮 : Set (Finset X)} {n : X → ℝ} :
    n ∈ (softmaxSelected X).still 𝒮 ↔ ∀ S ∈ 𝒮, ∀ x ∈ S, ∀ y ∈ S, n x = n y := by
  constructor
  · intro h S hS x hx y hy
    -- at the logits `0`, both are the mean of `n` over `S`
    have h1 : ∀ x ∈ S, (S.card : ℝ) * n x = ∑ y ∈ S, n y := fun x hx => by
      have h2 := (softmax_iff (N := S) subset_rfl hx 0 n).1 (h S hS x hx 0)
      simp only [Pi.zero_apply, Real.exp_zero, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul] at h2
      linear_combination -h2
    have h2 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne'
    exact mul_left_cancel₀ h2 ((h1 x hx).trans (h1 y hy).symm)
  · intro h S hS x hx z
    refine (softmax_iff (N := S) subset_rfl hx z n).2 (Finset.sum_eq_zero fun y hy => ?_)
    rw [h S hS y hy x hx, sub_self, mul_zero]

/-- **Nothing else is invisible:** the router `R₀ = 0` shows it. -/
theorem rigid_softmaxSelected (𝒮 : Set (Finset X)) (d : Type) [Fintype d] :
    (softmaxSelected X).Rigid 𝒮 d := by
  classical
  refine ⟨0, fun R hR i => mem_still_softmaxSelected.2 fun S hS x hx y hy => ?_⟩
  have h1 : ∀ x ∈ S, (S.card : ℝ) * R i x = ∑ y ∈ S, R i y := fun x hx => by
    have h2 := hR S hS x hx (Pi.single i 1)
    rw [vecMul_zero, single_one_vecMul] at h2
    have h3 := (softmax_iff (N := S) subset_rfl hx 0 (R i)).1 h2
    simp only [Pi.zero_apply, Real.exp_zero, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at h3
    linear_combination -h3
  have h2 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne'
  exact mul_left_cancel₀ h2 ((h1 x hx).trans (h1 y hy).symm)

omit [Fintype X] in
/-- **Experts that are linked by common selections:** the equivalence relation generated by
"`x` and `y` occur in one selection". -/
def linked (𝒮 : Set (Finset X)) : Setoid X :=
  Relation.EqvGen.setoid fun x y => ∃ S ∈ 𝒮, x ∈ S ∧ y ∈ S

/-- **The dimension of the invisible motions** is the number of classes of linked experts. -/
theorem finrank_still_softmaxSelected (𝒮 : Set (Finset X)) :
    Module.finrank ℝ ((softmaxSelected X).still 𝒮) = Nat.card (Quotient (linked 𝒮)) := by
  classical
  have hfin : Finite (Quotient (linked 𝒮)) := Quotient.finite _
  have := Fintype.ofFinite (Quotient (linked 𝒮))
  let l : (Quotient (linked 𝒮) → ℝ) →ₗ[ℝ] (softmaxSelected X).still 𝒮 :=
    { toFun := fun f => ⟨fun x => f (Quotient.mk _ x), mem_still_softmaxSelected.2
        fun S hS x hx y hy => congrArg f
          (Quotient.sound (Relation.EqvGen.rel x y ⟨S, hS, hx, hy⟩))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective l := fun f f' h => funext fun c => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact congrFun (congrArg Subtype.val h) x
  have hsurj : Function.Surjective l := by
    rintro ⟨n, hn⟩
    have h1 : ∀ x y, (linked 𝒮) x y → n x = n y := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨S, hS, hx, hy⟩ := h
        exact mem_still_softmaxSelected.1 hn S hS x hx y hy
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact ⟨Quotient.lift n h1, Subtype.ext (funext fun x => rfl)⟩
  rw [← (LinearEquiv.ofBijective l ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- If all experts are linked, only the common shift of all logits is invisible. -/
theorem finrank_still_softmaxSelected_of_linked [Nonempty X] {𝒮 : Set (Finset X)}
    (h : ∀ x y, (linked 𝒮) x y) : Module.finrank ℝ ((softmaxSelected X).still 𝒮) = 1 := by
  rw [finrank_still_softmaxSelected, Nat.card_eq_one_iff_unique]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x₀⟩⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound (h x y)

/-! ### Softmax over all experts -/

/-- **No gate sees `n`** if and only if `n` is constant, if some expert is selected. -/
theorem mem_still_softmaxAll {𝒮 : Set (Finset X)} (h𝒮 : ∃ S ∈ 𝒮, S.Nonempty) {n : X → ℝ} :
    n ∈ (softmaxAll X).still 𝒮 ↔ ∀ x y, n x = n y := by
  classical
  constructor
  · intro h
    obtain ⟨S, hS, x, hx⟩ := h𝒮
    have h1 : ∀ z : X → ℝ, ∑ y, Real.exp (z y) * (n y - n x) = 0 := fun z =>
      (softmax_iff (Finset.subset_univ S) hx z n).1 (h S hS x hx z)
    -- compare the logits `0` with those that are `log 2` at `y`
    have h2 : ∀ y, n y = n x := by
      intro y
      have h3 := h1 0
      have h4 := h1 (Pi.single y (Real.log 2))
      have h5 : ∑ y', Real.exp ((Pi.single y (Real.log 2) : X → ℝ) y') * (n y' - n x)
          = ∑ y', Real.exp ((0 : X → ℝ) y') * (n y' - n x) + (n y - n x) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y),
          ← Finset.sum_erase_add Finset.univ (fun y' => Real.exp ((0 : X → ℝ) y') * (n y' - n x))
            (Finset.mem_univ y)]
        have h6 : ∑ y' ∈ Finset.univ.erase y, Real.exp ((Pi.single y (Real.log 2) : X → ℝ) y')
            * (n y' - n x) = ∑ y' ∈ Finset.univ.erase y, Real.exp ((0 : X → ℝ) y')
              * (n y' - n x) := Finset.sum_congr rfl fun y' hy' => by
          rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hy'), Pi.zero_apply]
        rw [h6, Pi.single_eq_same, Real.exp_log two_pos, Pi.zero_apply, Real.exp_zero]
        ring
      rw [h4, h3, zero_add] at h5
      linear_combination -h5
    exact fun y y' => (h2 y).trans (h2 y').symm
  · intro h S _ x hx z
    refine (softmax_iff (Finset.subset_univ S) hx z n).2 (Finset.sum_eq_zero fun y _ => ?_)
    rw [h y x, sub_self, mul_zero]

/-- Only the common shift of all logits is invisible. -/
theorem finrank_still_softmaxAll {𝒮 : Set (Finset X)} (h𝒮 : ∃ S ∈ 𝒮, S.Nonempty) :
    Module.finrank ℝ ((softmaxAll X).still 𝒮) = 1 := by
  obtain ⟨S, hS, x₀, hx₀⟩ := id h𝒮
  refine finrank_eq_one (⟨fun _ => 1, (mem_still_softmaxAll h𝒮).2 fun _ _ => rfl⟩ :
    (softmaxAll X).still 𝒮) (fun h => one_ne_zero (congrFun (congrArg Subtype.val h) x₀))
      fun n => ⟨n.1 x₀, Subtype.ext (funext fun x => ?_)⟩
  show n.1 x₀ * 1 = n.1 x
  rw [mul_one]
  exact (mem_still_softmaxAll h𝒮).1 n.2 x₀ x

/-- **Exponentials with different rates are independent.** -/
theorem exp_independent {b c : X → ℝ} (hb : Function.Injective b)
    (h : ∀ s : ℝ, ∑ y, Real.exp (s * b y) * c y = 0) : c = 0 := by
  let f : ℝ → (Multiplicative ℝ →* ℝ) := fun b =>
    { toFun := fun s => Real.exp (Multiplicative.toAdd s * b)
      map_one' := by simp
      map_mul' := fun s s' => by rw [toAdd_mul, add_mul, Real.exp_add] }
  have hf : Function.Injective f := fun b b' h => by
    have h1 : Real.exp (1 * b) = Real.exp (1 * b') :=
      DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℝ))
    simpa using h1
  have h1 := (linearIndependent_monoidHom (Multiplicative ℝ) ℝ).comp (fun y => f (b y))
    (hf.comp hb)
  refine funext (Fintype.linearIndependent_iff.1 h1 c (funext fun s => ?_))
  rw [Finset.sum_apply, Pi.zero_apply, ← h (Multiplicative.toAdd s)]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- A router whose logits have different rates in one direction `i₀`, and are `0` in the others. -/
noncomputable def rateRouter {d : Type} [DecidableEq d] (i₀ : d) (X : Type) [Fintype X] :
    Matrix d X ℝ := Matrix.of fun i x => if i = i₀ then ((Fintype.equivFin X x : ℕ) : ℝ) else 0

theorem vecMul_rateRouter {d : Type} [Fintype d] [DecidableEq d] (i₀ : d) (y : d → ℝ) (x : X) :
    (y ᵥ* rateRouter i₀ X) x = y i₀ * ((Fintype.equivFin X x : ℕ) : ℝ) := by
  simp [vecMul, dotProduct, rateRouter]

theorem injective_rate {u : ℝ} (hu : u ≠ 0) :
    Function.Injective fun x : X => u * ((Fintype.equivFin X x : ℕ) : ℝ) := fun _ _ h =>
  (Fintype.equivFin X).injective (Fin.ext (Nat.cast_injective (mul_left_cancel₀ hu h)))

/-- A linear condition on rows `y` that holds for `y_{i₀} ≠ 0` holds for the unit rows, in the form
that is used below: if `y Ṙ` has equal entries at `x` and `x'` for these `y`, so has every row of
`Ṙ`. -/
private theorem row_eq_of_forall {d : Type} [Fintype d] [DecidableEq d] {i₀ : d} {u : d → ℝ}
    (h : ∀ y : d → ℝ, y i₀ ≠ 0 → y ⬝ᵥ u = 0) (i : d) : u i = 0 := by
  have h1 := h (Pi.single i₀ 1) (by rw [Pi.single_eq_same]; exact one_ne_zero)
  rw [single_one_dotProduct] at h1
  by_cases hi : i = i₀
  · rw [hi]
    exact h1
  · have h2 := h (Pi.single i 1 + Pi.single i₀ 1) (by
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi), zero_add]
      exact one_ne_zero)
    rw [add_dotProduct, single_one_dotProduct, single_one_dotProduct, h1, add_zero] at h2
    exact h2

/-- **Nothing else is invisible:** a router with different rates shows it. -/
theorem rigid_softmaxAll (𝒮 : Set (Finset X)) (d : Type) [Fintype d] [Nonempty d] :
    (softmaxAll X).Rigid 𝒮 d := by
  classical
  by_cases h𝒮 : ∃ S ∈ 𝒮, S.Nonempty
  swap
  · -- if no expert is selected, there is no gate
    exact ⟨0, fun _ _ _ S hS x hx => absurd ⟨S, hS, x, hx⟩ h𝒮⟩
  obtain ⟨i₀⟩ := ‹Nonempty d›
  refine ⟨rateRouter i₀ X, fun R hR i => (mem_still_softmaxAll h𝒮).2 ?_⟩
  obtain ⟨S, hS, x, hx⟩ := h𝒮
  suffices h : ∀ y', R i y' - R i x = 0 from fun y y' =>
    (sub_eq_zero.1 (h y)).trans (sub_eq_zero.1 (h y')).symm
  intro y'
  refine row_eq_of_forall (i₀ := i₀) (u := fun i => R i y' - R i x) (fun y hy => ?_) i
  -- the coefficients `y (Ṙ_{y'} - Ṙ_x)` of the exponentials `e^{s y_{i₀} a_{y'}}`
  have h1 : ∀ s : ℝ, ∑ y', Real.exp (s * (y i₀ * ((Fintype.equivFin X y' : ℕ) : ℝ)))
      * ((y ᵥ* R) y' - (y ᵥ* R) x) = 0 := by
    have h2 : (fun s : ℝ => ∑ y', Real.exp (s * (y i₀ * ((Fintype.equivFin X y' : ℕ) : ℝ)))
        * ((y ᵥ* R) y' - (y ᵥ* R) x)) = fun _ => 0 := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        (continuous_finsetSum _ fun y' _ => ((Real.continuous_exp.comp
          (continuous_id.mul continuous_const)).mul continuous_const)) continuous_const
            fun s hs => ?_
      have h3 := (softmax_iff (Finset.subset_univ S) hx _ _).1 (hR S hS x hx (s • y))
      have h4 : s ≠ 0 := hs
      refine mul_left_cancel₀ h4 ?_
      rw [mul_zero, ← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [vecMul_rateRouter, smul_vecMul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      ring
    exact fun s => congrFun h2 s
  have h2 := congrFun (exp_independent (injective_rate hy) h1) y'
  have h3 : y ⬝ᵥ (fun i => R i y' - R i x) = (y ᵥ* R) y' - (y ᵥ* R) x := by
    simp only [dotProduct, vecMul, mul_sub, Finset.sum_sub_distrib]
  rw [h3]
  exact h2

/-! ### Sigmoids, normalized over the selected experts -/

private theorem hasDerivAt_sig (u : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid u * (1 - Real.sigmoid u)) u :=
  Real.hasDerivAt_sigmoid u

/-- The gates do not see `n` at the logits `z` only if `(1 - σ(z_x)) n_x` is the same for all
selected experts. -/
private theorem sigmoid_eq {S : Finset X} {z n : X → ℝ}
    (h : ∀ x ∈ S, fderiv ℝ (fun z => normGate Real.sigmoid S S z x) z n = 0) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : (1 - Real.sigmoid (z x)) * n x = (1 - Real.sigmoid (z y)) * n y := by
  have h1 : ∀ x ∈ S, (1 - Real.sigmoid (z x)) * n x * ∑ y ∈ S, Real.sigmoid (z y)
      = ∑ y ∈ S, Real.sigmoid (z y) * (1 - Real.sigmoid (z y)) * n y := fun x hx => by
    have h2 := (fderiv_normGate_eq_zero_iff Real.sigmoid_pos hasDerivAt_sig subset_rfl hx z n).1
      (h x hx)
    exact mul_left_cancel₀ (Real.sigmoid_pos (z x)).ne' (by linear_combination h2)
  have h2 : ∑ y ∈ S, Real.sigmoid (z y) ≠ 0 :=
    (Finset.sum_pos (fun y _ => Real.sigmoid_pos (z y)) ⟨x, hx⟩).ne'
  exact mul_right_cancel₀ h2 ((h1 x hx).trans (h1 y hy).symm)

/-- **No gate sees `n`** if and only if `n` vanishes on every selection with at least two experts.
(For a selection of one expert the gate is `1`.) -/
theorem mem_still_sigmoidSelected {𝒮 : Set (Finset X)} {n : X → ℝ} :
    n ∈ (sigmoidSelected X).still 𝒮 ↔ ∀ S ∈ 𝒮, 2 ≤ S.card → ∀ x ∈ S, n x = 0 := by
  classical
  constructor
  · intro h S hS hc x hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
    -- the logits `0`, and those that are `1` at `x`
    have h1 := sigmoid_eq (z := 0) (fun x hx => h S hS x hx 0) hx hy
    have h2 := sigmoid_eq (z := Pi.single x 1) (fun x' hx' => h S hS x' hx' _) hx hy
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hyx] at h2
    simp only [Pi.zero_apply] at h1
    have h3 : (Real.sigmoid 1 - Real.sigmoid 0) * n x = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun h4 =>
      one_ne_zero (Real.sigmoid_injective h4))
  · intro h S hS x hx z
    refine (fderiv_normGate_eq_zero_iff Real.sigmoid_pos hasDerivAt_sig subset_rfl hx z n).2 ?_
    by_cases hc : 2 ≤ S.card
    · have h1 : ∑ y ∈ S, Real.sigmoid (z y) * (1 - Real.sigmoid (z y)) * n y = 0 :=
        Finset.sum_eq_zero fun y hy => by rw [h S hS hc y hy, mul_zero]
      rw [h S hS hc x hx]
      show _ = _ * ∑ y ∈ S, Real.sigmoid (z y) * (1 - Real.sigmoid (z y)) * n y
      rw [h1]
      ring
    · have h1 : S = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy =>
        Finset.card_le_one.1 (by omega) y hy x hx⟩
      subst h1
      rw [Finset.sum_singleton, Finset.sum_singleton]
      ring

/-- **The router has no invisible motion** if every expert occurs in a selection of at least two. -/
theorem finrank_still_sigmoidSelected {𝒮 : Set (Finset X)}
    (h : ∀ x, ∃ S ∈ 𝒮, 2 ≤ S.card ∧ x ∈ S) :
    Module.finrank ℝ ((sigmoidSelected X).still 𝒮) = 0 := by
  have h1 : (sigmoidSelected X).still 𝒮 = ⊥ := (Submodule.eq_bot_iff _).2 fun n hn =>
    funext fun x => by
      obtain ⟨S, hS, hc, hx⟩ := h x
      exact mem_still_sigmoidSelected.1 hn S hS hc x hx
  rw [h1, finrank_bot]

/-- **Nothing else is invisible:** a router with different rates shows it. -/
theorem rigid_sigmoidSelected (𝒮 : Set (Finset X)) (d : Type) [Fintype d] [Nonempty d] :
    (sigmoidSelected X).Rigid 𝒮 d := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  refine ⟨rateRouter i₀ X, fun R hR i => mem_still_sigmoidSelected.2 fun S hS hc x hx => ?_⟩
  obtain ⟨x', hx', hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
  refine row_eq_of_forall (i₀ := i₀) (u := fun i => R i x) (fun y hy => ?_) i
  have h0 : y ⬝ᵥ (fun i => R i x) = (y ᵥ* R) x := rfl
  rw [h0]
  -- at the rows `s y`, divided by `s`
  have h1 : ∀ s : ℝ, (1 - Real.sigmoid (s * (y i₀ * ((Fintype.equivFin X x : ℕ) : ℝ))))
        * (y ᵥ* R) x
      - (1 - Real.sigmoid (s * (y i₀ * ((Fintype.equivFin X x' : ℕ) : ℝ)))) * (y ᵥ* R) x' = 0 := by
    have h2 : (fun s : ℝ => (1 - Real.sigmoid (s * (y i₀ * ((Fintype.equivFin X x : ℕ) : ℝ))))
          * (y ᵥ* R) x
        - (1 - Real.sigmoid (s * (y i₀ * ((Fintype.equivFin X x' : ℕ) : ℝ)))) * (y ᵥ* R) x')
          = fun _ => 0 := by
      have hc : ∀ c : ℝ, Continuous fun s : ℝ => 1 - Real.sigmoid (s * c) := fun c =>
        continuous_const.sub (continuous_sigmoid.comp (continuous_id.mul continuous_const))
      refine Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        (((hc _).mul continuous_const).sub ((hc _).mul continuous_const)) continuous_const
          fun s hs => ?_
      have h3 := sigmoid_eq (z := (s • y) ᵥ* rateRouter i₀ X) (n := (s • y) ᵥ* R)
        (fun x'' hx'' => hR S hS x'' hx'' (s • y)) hx hx'
      rw [vecMul_rateRouter, vecMul_rateRouter, smul_vecMul] at h3
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc] at h3
      have h4 : s ≠ 0 := hs
      refine mul_left_cancel₀ h4 ?_
      linear_combination h3
    exact fun s => congrFun h2 s
  have h2 := h1 0
  have h3 := h1 1
  simp only [zero_mul, one_mul] at h2 h3
  have h4 : 1 - Real.sigmoid 0 ≠ 0 := (sub_pos.2 (Real.sigmoid_lt_one 0)).ne'
  have h5 : (y ᵥ* R) x = (y ᵥ* R) x' := mul_left_cancel₀ h4 (by linear_combination h2)
  rw [← h5] at h3
  have h6 : (Real.sigmoid (y i₀ * ((Fintype.equivFin X x' : ℕ) : ℝ))
      - Real.sigmoid (y i₀ * ((Fintype.equivFin X x : ℕ) : ℝ))) * (y ᵥ* R) x = 0 := by
    linear_combination h3
  exact (mul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 fun h7 =>
    hne (injective_rate hy (Real.sigmoid_injective h7)))

end MoE
