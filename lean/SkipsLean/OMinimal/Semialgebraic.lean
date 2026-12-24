import SkipsLean.OMinimal.Structure
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The semialgebraic sets form an o-minimal structure

An example of an o-minimal structure, so that the definition in `OMinimal/Structure.lean` is not
empty. A subset of `ℝ^k` is semialgebraic if it is a finite combination, by unions and
complements, of sets `{x | 0 < p x}` with polynomials `p`. The projection of a semialgebraic set
is semialgebraic: this is the theorem of Tarski and Seidenberg (J. Bochnak, M. Coste, M.-F. Roy,
*Real Algebraic Geometry*, 1998, Theorem 2.2.1).

In this structure the polynomials, the quotients and the roots are definable, but not the
exponential. That there is an o-minimal structure on the real field with the exponential is a
theorem of A. J. Wilkie (1996), and one with the exponential and the error function is constructed
by P. Speissegger (1997); neither is proved here.
-/

namespace Skips

/-- **The semialgebraic subsets of `ℝ^k`.** -/
inductive IsSemialgebraic {k : ℕ} : Set (Fin k → ℝ) → Prop
  | pos (p : MvPolynomial (Fin k) ℝ) : IsSemialgebraic {x | 0 < MvPolynomial.eval x p}
  | union {A B : Set (Fin k → ℝ)} :
      IsSemialgebraic A → IsSemialgebraic B → IsSemialgebraic (A ∪ B)
  | compl {A : Set (Fin k → ℝ)} : IsSemialgebraic A → IsSemialgebraic Aᶜ

/-! ### Operations on semialgebraic sets -/

private theorem empty_oms {k : ℕ} : IsSemialgebraic (∅ : Set (Fin k → ℝ)) := by
  have h := IsSemialgebraic.pos (0 : MvPolynomial (Fin k) ℝ)
  have h0 : {x : Fin k → ℝ | 0 < MvPolynomial.eval x (0 : MvPolynomial (Fin k) ℝ)} = ∅ := by
    ext x; simp
  rwa [h0] at h

private theorem inter_oms {k : ℕ} {A B : Set (Fin k → ℝ)} (hA : IsSemialgebraic A)
    (hB : IsSemialgebraic B) : IsSemialgebraic (A ∩ B) := by
  have h := (hA.compl.union hB.compl).compl
  rwa [Set.compl_union, compl_compl, compl_compl] at h

private theorem biUnion_oms {k : ℕ} {ι : Type*} (s : Finset ι) {A : ι → Set (Fin k → ℝ)}
    (hA : ∀ i ∈ s, IsSemialgebraic (A i)) : IsSemialgebraic (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty_oms
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

private theorem biInter_oms {k : ℕ} {ι : Type*} (s : Finset ι) {A : ι → Set (Fin k → ℝ)}
    (hA : ∀ i ∈ s, IsSemialgebraic (A i)) : IsSemialgebraic (⋂ i ∈ s, A i) := by
  have h := (biUnion_oms s fun i hi => (hA i hi).compl).compl
  simpa only [Set.compl_iUnion, compl_compl] using h

/-- The set of the points whose coordinates `σ 0, …, σ (k-1)` form a point of `A`. -/
private theorem comap_oms {k m : ℕ} (σ : Fin k → Fin m) {A : Set (Fin k → ℝ)}
    (hA : IsSemialgebraic A) : IsSemialgebraic {x : Fin m → ℝ | (fun i => x (σ i)) ∈ A} := by
  induction hA with
  | pos p =>
    have h := IsSemialgebraic.pos (MvPolynomial.rename σ p)
    simp only [MvPolynomial.eval_rename] at h
    exact h
  | union _ _ hA hB => exact hA.union hB
  | compl _ hA => exact hA.compl

/-- The zero set of a polynomial is semialgebraic. -/
theorem IsSemialgebraic.zero {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    IsSemialgebraic {x | MvPolynomial.eval x p = 0} := by
  have h1 : {x | MvPolynomial.eval x p = 0} = ({x | 0 < MvPolynomial.eval x p} ∪
      {x | 0 < MvPolynomial.eval x (-p)})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, map_neg, neg_pos, not_or,
      not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  rw [h1]
  exact ((IsSemialgebraic.pos p).union (IsSemialgebraic.pos (-p))).compl

/-! ### One variable: order isomorphisms of `ℝ` that keep the signs of polynomials -/

section OneVariable

open Polynomial Set Filter SignType

/-- A polynomial without zeros between `s` and `t` has the same sign at `s` and at `t`. -/
private theorem const_sign_oms (p : ℝ[X]) {s t : ℝ} (h : ∀ u ∈ uIcc s t, p.eval u ≠ 0) :
    sign (p.eval s) = sign (p.eval t) := by
  have hiv : uIcc (p.eval s) (p.eval t) ⊆ (fun u => p.eval u) '' uIcc s t :=
    intermediate_value_uIcc p.continuous.continuousOn
  have h0 : (0 : ℝ) ∉ uIcc (p.eval s) (p.eval t) := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := hiv h0
    exact h u hu hu0
  rw [mem_uIcc] at h0
  push Not at h0
  rcases lt_trichotomy (p.eval s) 0 with hs | hs | hs
  · rw [sign_neg hs, sign_neg (h0.1 hs.le)]
  · exact absurd hs (h s left_mem_uIcc)
  · rcases lt_trichotomy (p.eval t) 0 with ht | ht | ht
    · exact absurd (h0.2 ht.le) (not_lt.2 hs.le)
    · exact absurd ht (h t right_mem_uIcc)
    · rw [sign_pos hs, sign_pos ht]

/-- The mean value theorem for signs: if `p'` has no zero in `(s, t)` nor at `u ∈ [s, t]`, then
`p t - p s` has the sign of `p' u`. -/
private theorem sign_sub_oms (p : ℝ[X]) {s t u : ℝ} (hst : s < t) (hu : u ∈ Icc s t)
    (h : ∀ v ∈ Ioo s t, (derivative p).eval v ≠ 0) (hu0 : (derivative p).eval u ≠ 0) :
    sign (p.eval t - p.eval s) = sign ((derivative p).eval u) := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun v => p.eval v)
    (fun v => (derivative p).eval v) hst p.continuous.continuousOn
    fun v _ => p.hasDerivAt v
  have h1 : p.eval t - p.eval s = (derivative p).eval ξ * (t - s) := by
    rw [hξe, div_mul_cancel₀ _ (sub_pos.2 hst).ne']
  rw [h1, sign_mul, sign_pos (sub_pos.2 hst), mul_one]
  refine const_sign_oms _ fun v hv => ?_
  -- a point between `ξ` and `u` is `u` or lies in `(s, t)`
  rcases eq_or_ne v u with rfl | hvu
  · exact hu0
  · refine h v ?_
    rcases mem_uIcc.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hξ.1.trans_le h1, (lt_of_le_of_ne h2 hvu).trans_le hu.2⟩
    · exact ⟨hu.1.trans_lt (lt_of_le_of_ne h1 hvu.symm), h2.trans_lt hξ.2⟩

/-- Near `+∞` a polynomial that is not constant has the sign of its derivative. -/
private theorem eventually_atTop_oms (p : ℝ[X]) (hp : derivative p ≠ 0) :
    ∀ᶠ t in atTop, 0 < p.eval t * (derivative p).eval t := by
  have hdeg : 0 < p.natDegree := by
    by_contra h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), derivative_C]
  have hp0 : p ≠ 0 := by rintro rfl; exact hp derivative_zero
  have hlt : Tendsto (fun t => (p * derivative p).eval t) atTop atTop := by
    refine tendsto_atTop_of_leadingCoeff_nonneg ?_ ?_
    · rw [← natDegree_pos_iff_degree_pos, natDegree_mul hp0 hp]
      omega
    · rw [leadingCoeff_mul, leadingCoeff_derivative, ← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [hlt.eventually_gt_atTop 0] with t ht
  rwa [eval_mul] at ht

/-- Near `-∞` a polynomial that is not constant has the sign opposite to its derivative. -/
private theorem eventually_atBot_oms (p : ℝ[X]) (hp : derivative p ≠ 0) :
    ∀ᶠ t in atBot, p.eval t * (derivative p).eval t < 0 := by
  have hd : derivative (p.comp (-X)) = -(derivative p).comp (-X) := by
    rw [derivative_comp, derivative_neg, derivative_X]; ring
  have h1 := eventually_atTop_oms (p.comp (-X)) (by
    rw [hd, neg_ne_zero]
    intro h0
    apply hp
    have h2 := congrArg (fun r : ℝ[X] => r.comp (-X)) h0
    simpa [comp_assoc] using h2)
  have h2 := tendsto_neg_atBot_atTop.eventually h1
  filter_upwards [h2] with t ht
  rw [hd] at ht
  simp only [eval_comp, eval_neg, eval_X, neg_neg] at ht
  linarith

/-- If neither `p` nor `p'` has a zero in `(-∞, t]`, their signs at `t` are opposite. -/
private theorem sign_neg_infty_oms (p : ℝ[X]) (hp : derivative p ≠ 0) {t : ℝ}
    (h : ∀ u ≤ t, p.eval u ≠ 0) (h' : ∀ u ≤ t, (derivative p).eval u ≠ 0) :
    sign (p.eval t) = -sign ((derivative p).eval t) := by
  obtain ⟨s, hs, hst⟩ := ((eventually_atBot_oms p hp).and (eventually_le_atBot t)).exists
  have h1 : sign (p.eval s) = sign (p.eval t) :=
    const_sign_oms p fun u hu => h u (by rw [uIcc_of_le hst] at hu; exact hu.2)
  have h2 : sign ((derivative p).eval s) = sign ((derivative p).eval t) :=
    const_sign_oms _ fun u hu => h' u (by rw [uIcc_of_le hst] at hu; exact hu.2)
  rw [← h1, ← h2]
  rcases mul_neg_iff.1 hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [sign_pos h3, sign_neg h4]; rfl
  · rw [sign_neg h3, sign_pos h4]

/-- An order isomorphism of `ℝ` that is the identity on `(-∞, a]` and sends `u` to `v`. -/
private theorem exists_shift_oms {a u v : ℝ} (hu : a < u) (hv : a < v) :
    ∃ θ : ℝ ≃o ℝ, (∀ x ≤ a, θ x = x) ∧ θ u = v := by
  have hs : 0 < (v - a) / (u - a) := div_pos (sub_pos.2 hv) (sub_pos.2 hu)
  have hsv : (v - a) / (u - a) * (u - a) = v - a := div_mul_cancel₀ _ (sub_pos.2 hu).ne'
  generalize (v - a) / (u - a) = s at hs hsv
  let g : ℝ → ℝ := fun x => if x ≤ a then x else a + s * (x - a)
  have hg1 : ∀ x ≤ a, g x = x := fun x hx => ite_eq_left hx
  have hg2 : ∀ x, a < x → g x = a + s * (x - a) := fun x hx => ite_eq_right (not_le.2 hx)
  have hmono : StrictMono g := by
    intro x y hxy
    rcases le_or_gt y a with hy | hy
    · rw [hg1 x (hxy.le.trans hy), hg1 y hy]; exact hxy
    · rw [hg2 y hy]
      rcases le_or_gt x a with hx | hx
      · rw [hg1 x hx]; nlinarith [mul_pos hs (sub_pos.2 hy)]
      · rw [hg2 x hx]; nlinarith [mul_pos hs (sub_pos.2 hxy)]
  have hsurj : Function.Surjective g := by
    intro y
    rcases le_or_gt y a with hy | hy
    · exact ⟨y, hg1 y hy⟩
    · refine ⟨a + (y - a) / s, ?_⟩
      rw [hg2 _ (by linarith [div_pos (sub_pos.2 hy) hs]), add_sub_cancel_left,
        mul_div_cancel₀ _ hs.ne']
      ring
  refine ⟨hmono.orderIsoOfSurjective g hsurj, fun x hx => hg1 x hx, ?_⟩
  change g u = v
  rw [hg2 u hu, hsv]; ring

/-- A strictly increasing function on a finite set extends to an order isomorphism of `ℝ`. -/
private theorem exists_orderIso_oms (W : Finset ℝ) (f : ℝ → ℝ) :
    StrictMonoOn f W → ∃ φ : ℝ ≃o ℝ, ∀ w ∈ W, φ w = f w := by
  classical
  induction W using Finset.induction_on_max with
  | empty => exact fun _ => ⟨OrderIso.refl ℝ, by simp⟩
  | insert m W' hm ih =>
    intro hf
    obtain ⟨φ, hφ⟩ := ih (hf.mono (by simp))
    rcases W'.eq_empty_or_nonempty with rfl | hne
    · refine ⟨OrderIso.addRight (f m - m), fun w hw => ?_⟩
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp
      · simp at hw
    · -- move the image of `m` above the image of the largest element of `W'`
      have hm' := W'.max'_mem hne
      have h1 : f (W'.max' hne) < φ m := by rw [← hφ _ hm']; exact φ.strictMono (hm _ hm')
      have h2 : f (W'.max' hne) < f m := hf (by simp [hm']) (by simp) (hm _ hm')
      obtain ⟨θ, hθ1, hθ2⟩ := exists_shift_oms h1 h2
      refine ⟨φ.trans θ, fun w hw => ?_⟩
      rw [OrderIso.trans_apply]
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hθ2
      · rw [hφ w hw]
        refine hθ1 _ ?_
        rw [← hφ w hw, ← hφ _ hm']
        exact φ.monotone (W'.le_max' w hw)

/-- If the order isomorphism `φ` agrees with `ψ` on a finite set that contains the zeros of `f`, and
`ψ` keeps the signs of `f` and `g`, then so does `φ`. -/
private theorem sign_of_agree_oms (Z : Finset ℝ) (ψ φ : ℝ ≃o ℝ) (f g : ℝ[X])
    (hs : ∀ t, sign (f.eval t) = sign (g.eval (ψ t)))
    (hZ : f ≠ 0 → ∀ t, f.eval t = 0 → t ∈ Z) (hφ : ∀ z ∈ Z, φ z = ψ z) (t : ℝ) :
    sign (f.eval t) = sign (g.eval (φ t)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · have h1 := hs (ψ.symm (φ t))
    rw [ψ.apply_symm_apply] at h1
    rw [← h1, eval_zero, eval_zero]
  · by_cases ht : f.eval t = 0
    · rw [hφ t (hZ hf t ht), hs]
    · rw [hs t]
      refine const_sign_oms g fun v hv hv0 => ?_
      -- a zero `v` of `g` between `ψ t` and `φ t` is `ψ z = φ z` for a zero `z ≠ t` of `f`
      obtain ⟨z, rfl⟩ := ψ.surjective v
      have hz0 : f.eval z = 0 := by rw [← sign_eq_zero_iff, hs, hv0, sign_zero]
      have hz := hφ z (hZ hf z hz0)
      rcases lt_trichotomy z t with hzt | rfl | hzt
      · have h1 := ψ.strictMono hzt
        have h2 := φ.strictMono hzt
        rw [hz] at h2
        rcases mem_uIcc.1 hv with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact absurd h1 (not_lt.2 h3)
        · exact absurd h2 (not_lt.2 h3)
      · exact ht hz0
      · have h1 := ψ.strictMono hzt
        have h2 := φ.strictMono hzt
        rw [hz] at h2
        rcases mem_uIcc.1 hv with ⟨_, h3⟩ | ⟨_, h3⟩
        · exact absurd h2 (not_lt.2 h3)
        · exact absurd h1 (not_lt.2 h3)

/-- **A zero of `p` is matched by a zero of `q`** at the same place with respect to `Z`: here `Z`
contains the zeros of `p'`, and `ψ` keeps the signs of the derivatives, and on `Z` those of `p` and
`q`. -/
private theorem exists_root_oms (Z : Finset ℝ) (ψ : ℝ ≃o ℝ) (p q : ℝ[X]) (hq : derivative q ≠ 0)
    (hZp : ∀ t, (derivative p).eval t = 0 → t ∈ Z)
    (hd : ∀ t, sign ((derivative p).eval t) = sign ((derivative q).eval (ψ t)))
    (hZ : ∀ z ∈ Z, sign (p.eval z) = sign (q.eval (ψ z))) {c : ℝ} (hc : p.eval c = 0) :
    ∃ c', q.eval c' = 0 ∧
      ∀ z ∈ Z, (z < c → ψ z < c') ∧ (c < z → c' < ψ z) ∧ (z = c → c' = ψ z) := by
  classical
  by_cases hcZ : c ∈ Z
  · refine ⟨ψ c, ?_, fun z _ => ⟨fun h => ψ.strictMono h, fun h => ψ.strictMono h, ?_⟩⟩
    · rw [← sign_eq_zero_iff, ← hZ c hcZ, hc, sign_zero]
    · rintro rfl; rfl
  have hc0 : (derivative p).eval c ≠ 0 := fun h => hcZ (hZp c h)
  -- the zeros of `q'` are the images of zeros of `p'`
  have hq0 : ∀ u, (derivative q).eval (ψ u) = 0 → u ∈ Z := fun u hu =>
    hZp u (by rw [← sign_eq_zero_iff, hd, hu, sign_zero])
  -- on the left of `ψ c`, a point where `q` has the sign of `-p' c`
  obtain ⟨s, hsc, hsZ, hs⟩ : ∃ s < ψ c, (∀ z ∈ Z, z < c → ψ z ≤ s) ∧
      sign (q.eval s) = -sign ((derivative p).eval c) := by
    rcases (Z.filter (· < c)).eq_empty_or_nonempty with hL | hL
    · have hno : ∀ z ∈ Z, ¬ z < c := fun z hz h => by
        have : z ∈ Z.filter (· < c) := Finset.mem_filter.2 ⟨hz, h⟩
        rw [hL] at this; simp at this
      -- `q'` has no zero in `(-∞, ψ c]`
      obtain ⟨s, hs, hsc⟩ :=
        ((eventually_atBot_oms q hq).and (eventually_lt_atBot (ψ c))).exists
      refine ⟨s, hsc, fun z hz h => absurd h (hno z hz), ?_⟩
      have h1 : sign ((derivative q).eval s) = sign ((derivative q).eval (ψ c)) := by
        refine const_sign_oms _ fun v hv hv0 => ?_
        rw [uIcc_of_le hsc.le] at hv
        obtain ⟨u, rfl⟩ := ψ.surjective v
        have hu := hq0 u hv0
        rcases (ψ.le_iff_le.1 hv.2).lt_or_eq with h | rfl
        · exact hno u hu h
        · exact hcZ hu
      rw [hd c, ← h1]
      rcases mul_neg_iff.1 hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [sign_pos h3, sign_neg h4]; rfl
      · rw [sign_neg h3, sign_pos h4]
    · have hw := Finset.mem_filter.1 ((Z.filter (· < c)).max'_mem hL)
      have hle : ∀ z ∈ Z.filter (· < c), z ≤ (Z.filter (· < c)).max' hL :=
        fun z hz => Finset.le_max' _ z hz
      generalize (Z.filter (· < c)).max' hL = w at hw hle
      refine ⟨ψ w, ψ.strictMono hw.2,
        fun z hz h => ψ.monotone (hle z (Finset.mem_filter.2 ⟨hz, h⟩)), ?_⟩
      have h1 := sign_sub_oms p hw.2 (right_mem_Icc.2 hw.2.le) (fun v hv h0 =>
        absurd (hle v (Finset.mem_filter.2 ⟨hZp v h0, hv.2⟩)) (not_le.2 hv.1)) hc0
      rw [← hZ w hw.1, ← h1, hc, zero_sub, Left.sign_neg, neg_neg]
  -- on the right of `ψ c`, a point where `q` has the sign of `p' c`
  obtain ⟨s', hsc', hsZ', hs'⟩ : ∃ s > ψ c, (∀ z ∈ Z, c < z → s ≤ ψ z) ∧
      sign (q.eval s) = sign ((derivative p).eval c) := by
    rcases (Z.filter (c < ·)).eq_empty_or_nonempty with hL | hL
    · have hno : ∀ z ∈ Z, ¬ c < z := fun z hz h => by
        have : z ∈ Z.filter (c < ·) := Finset.mem_filter.2 ⟨hz, h⟩
        rw [hL] at this; simp at this
      obtain ⟨s, hs, hsc⟩ :=
        ((eventually_atTop_oms q hq).and (eventually_gt_atTop (ψ c))).exists
      refine ⟨s, hsc, fun z hz h => absurd h (hno z hz), ?_⟩
      have h1 : sign ((derivative q).eval (ψ c)) = sign ((derivative q).eval s) := by
        refine const_sign_oms _ fun v hv hv0 => ?_
        rw [uIcc_of_le hsc.le] at hv
        obtain ⟨u, rfl⟩ := ψ.surjective v
        have hu := hq0 u hv0
        rcases (ψ.le_iff_le.1 hv.1).lt_or_eq with h | rfl
        · exact hno u hu h
        · exact hcZ hu
      rw [hd c, h1]
      rcases mul_pos_iff.1 hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [sign_pos h3, sign_pos h4]
      · rw [sign_neg h3, sign_neg h4]
    · have hw := Finset.mem_filter.1 ((Z.filter (c < ·)).min'_mem hL)
      have hle : ∀ z ∈ Z.filter (c < ·), (Z.filter (c < ·)).min' hL ≤ z :=
        fun z hz => Finset.min'_le _ z hz
      generalize (Z.filter (c < ·)).min' hL = w at hw hle
      refine ⟨ψ w, ψ.strictMono hw.2,
        fun z hz h => ψ.monotone (hle z (Finset.mem_filter.2 ⟨hz, h⟩)), ?_⟩
      have h1 := sign_sub_oms p hw.2 (left_mem_Icc.2 hw.2.le) (fun v hv h0 =>
        absurd (hle v (Finset.mem_filter.2 ⟨hZp v h0, hv.1⟩)) (not_le.2 hv.2)) hc0
      rw [← hZ w hw.1, ← h1, hc, sub_zero]
  -- `q` has opposite signs at `s < s'`, hence a zero between
  obtain ⟨c', hc', hc'0⟩ : ∃ c' ∈ uIcc s s', q.eval c' = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := const_sign_oms q hcon
    rw [hs, hs'] at h1
    exact hc0 (sign_eq_zero_iff.1 (SignType.neg_eq_self_iff.1 h1))
  have hs0 : q.eval s ≠ 0 := by
    intro h0
    rw [h0, sign_zero, eq_comm, SignType.neg_eq_zero_iff] at hs
    exact hc0 (sign_eq_zero_iff.1 hs)
  have hs0' : q.eval s' ≠ 0 := by
    rw [← sign_ne_zero, hs']; exact sign_ne_zero.2 hc0
  rw [uIcc_of_le (hsc.trans hsc').le] at hc'
  have h1 : s < c' := lt_of_le_of_ne hc'.1 (by rintro rfl; exact hs0 hc'0)
  have h2 : c' < s' := lt_of_le_of_ne hc'.2 (by rintro rfl; exact hs0' hc'0)
  refine ⟨c', hc'0, fun z hz => ⟨fun h => (hsZ z hz h).trans_lt h1,
    fun h => h2.trans_le (hsZ' z hz h), ?_⟩⟩
  rintro rfl
  exact absurd hz hcZ

/-- Rolle: between two zeros of `p` there is a zero of `p'`. -/
private theorem rolle_oms (p : ℝ[X]) {s t : ℝ} (hst : s < t) (hs : p.eval s = 0)
    (ht : p.eval t = 0) : ∃ v ∈ Ioo s t, (derivative p).eval v = 0 :=
  exists_hasDerivAt_eq_zero (f := fun v => p.eval v) hst p.continuous.continuousOn
    (hs.trans ht.symm) fun v _ => p.hasDerivAt v

/-- **The key lemma.** Let the finite set `Z` contain the zeros of `p'`, let `ψ` keep the signs of
the derivatives of `p` and `q`, and on `Z` those of `p` and `q`. Then `ψ` can be changed outside `Z`
to an order isomorphism that keeps the signs of `p` and `q` everywhere. -/
private theorem extend_oms (Z : Finset ℝ) (ψ : ℝ ≃o ℝ) (p q : ℝ[X]) (hp : derivative p ≠ 0)
    (hq : derivative q ≠ 0) (hZp : ∀ t, (derivative p).eval t = 0 → t ∈ Z)
    (hd : ∀ t, sign ((derivative p).eval t) = sign ((derivative q).eval (ψ t)))
    (hZ : ∀ z ∈ Z, sign (p.eval z) = sign (q.eval (ψ z))) :
    ∃ φ : ℝ ≃o ℝ, (∀ z ∈ Z, φ z = ψ z) ∧ ∀ t, sign (p.eval t) = sign (q.eval (φ t)) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; exact hp derivative_zero
  have hq0 : ∀ u, (derivative q).eval (ψ u) = 0 → u ∈ Z := fun u hu =>
    hZp u (by rw [← sign_eq_zero_iff, hd, hu, sign_zero])
  -- the zeros of `p` and `Z`, with their images
  have hroot := fun c (hc : p.eval c = 0) => exists_root_oms Z ψ p q hq hZp hd hZ hc
  choose g hg0 hg using hroot
  let f : ℝ → ℝ := fun t => if h : p.eval t = 0 then g t h else ψ t
  have hf1 : ∀ t (h : p.eval t = 0), f t = g t h := fun t h => dite_eq_left h
  have hfZ : ∀ z ∈ Z, f z = ψ z := by
    intro z hz
    by_cases h : p.eval z = 0
    · rw [hf1 z h]; exact (hg z h z hz).2.2 rfl
    · exact dite_eq_right h
  let W : Finset ℝ := Z ∪ p.roots.toFinset
  have hW : ∀ t, t ∈ W ↔ t ∈ Z ∨ p.eval t = 0 := by
    intro t; simp [W, hp0]
  have hmono : StrictMonoOn f W := by
    intro s hs t ht hst
    rcases (hW s).1 hs with hs | hs
    · rcases (hW t).1 ht with ht | ht
      · rw [hfZ s hs, hfZ t ht]; exact ψ.strictMono hst
      · rw [hfZ s hs, hf1 t ht]; exact (hg t ht s hs).1 hst
    · rcases (hW t).1 ht with ht | ht
      · rw [hf1 s hs, hfZ t ht]; exact (hg s hs t ht).2.1 hst
      · obtain ⟨v, hv, hv0⟩ := rolle_oms p hst hs ht
        have hvZ := hZp v hv0
        rw [hf1 s hs, hf1 t ht]
        exact ((hg s hs v hvZ).2.1 hv.1).trans ((hg t ht v hvZ).1 hv.2)
  obtain ⟨φ, hφ⟩ := exists_orderIso_oms W f hmono
  have hφZ : ∀ z ∈ Z, φ z = ψ z := fun z hz => by
    rw [hφ z ((hW z).2 (Or.inl hz)), hfZ z hz]
  have hφr : ∀ c, p.eval c = 0 → q.eval (φ c) = 0 := fun c hc => by
    rw [hφ c ((hW c).2 (Or.inr hc)), hf1 c hc]; exact hg0 c hc
  -- `φ` keeps the signs of the derivatives
  have hd' : ∀ t, sign ((derivative p).eval t) = sign ((derivative q).eval (φ t)) :=
    sign_of_agree_oms Z ψ φ _ _ hd (fun _ => hZp) hφZ
  -- every zero of `q` is the image of a zero of `p`
  have hqr : ∀ u, q.eval (φ u) = 0 → p.eval u = 0 := by
    intro u hu
    obtain ⟨c, hc, hcZ⟩ := exists_root_oms (Z.image ψ) ψ.symm q p hp
      (fun t ht => by
        obtain ⟨v, rfl⟩ := ψ.surjective t
        exact Finset.mem_image_of_mem _ (hq0 v ht))
      (fun t => by rw [hd, ψ.apply_symm_apply])
      (fun z hz => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
        rw [ψ.symm_apply_apply, hZ v hv]) hu
    have hqc := hφr c hc
    -- `φ u` and `φ c` are zeros of `q`; if they differ there is a point of `ψ Z` between
    rcases lt_trichotomy (φ u) (φ c) with h | h | h
    · obtain ⟨v, hv, hv0⟩ := rolle_oms q h hu hqc
      obtain ⟨z, rfl⟩ := ψ.surjective v
      have hz := hq0 z hv0
      have h1 := (hcZ (ψ z) (Finset.mem_image_of_mem _ hz)).2.1 hv.1
      rw [ψ.symm_apply_apply] at h1
      have h2 := φ.strictMono h1
      rw [hφZ z hz] at h2
      exact absurd hv.2 (not_lt.2 h2.le)
    · rw [φ.injective h]; exact hc
    · obtain ⟨v, hv, hv0⟩ := rolle_oms q h hqc hu
      obtain ⟨z, rfl⟩ := ψ.surjective v
      have hz := hq0 z hv0
      have h1 := (hcZ (ψ z) (Finset.mem_image_of_mem _ hz)).1 hv.2
      rw [ψ.symm_apply_apply] at h1
      have h2 := φ.strictMono h1
      rw [hφZ z hz] at h2
      exact absurd hv.1 (not_lt.2 h2.le)
  have hdr : ∀ u, (derivative q).eval (φ u) = 0 → u ∈ Z := fun u hu =>
    hZp u (by rw [← sign_eq_zero_iff, hd', hu, sign_zero])
  refine ⟨φ, hφZ, fun t => ?_⟩
  by_cases htZ : t ∈ Z
  · rw [hφZ t htZ]; exact hZ t htZ
  by_cases ht0 : p.eval t = 0
  · rw [ht0, hφr t ht0]
  have ht' : (derivative p).eval t ≠ 0 := fun h => htZ (hZp t h)
  have ht'q : (derivative q).eval (φ t) ≠ 0 := fun h => htZ (hdr t h)
  rcases (W.filter (· < t)).eq_empty_or_nonempty with hL | hL
  · -- no zero of `p` or `p'` in `(-∞, t]`
    have hno : ∀ z ∈ W, ¬ z ≤ t := fun z hz h => by
      rcases h.lt_or_eq with h | rfl
      · have : z ∈ W.filter (· < t) := Finset.mem_filter.2 ⟨hz, h⟩
        rw [hL] at this; simp at this
      · exact ((hW z).1 hz).elim htZ ht0
    rw [sign_neg_infty_oms p hp (fun u hu h => hno u ((hW u).2 (Or.inr h)) hu)
      (fun u hu h => hno u ((hW u).2 (Or.inl (hZp u h))) hu), hd' t]
    refine (sign_neg_infty_oms q hq (fun v hv h => ?_) fun v hv h => ?_).symm
    · obtain ⟨u, rfl⟩ := φ.surjective v
      exact hno u ((hW u).2 (Or.inr (hqr u h))) (φ.le_iff_le.1 hv)
    · obtain ⟨u, rfl⟩ := φ.surjective v
      exact hno u ((hW u).2 (Or.inl (hdr u h))) (φ.le_iff_le.1 hv)
  · -- `w`: the largest point of `W` below `t`
    have hw := Finset.mem_filter.1 ((W.filter (· < t)).max'_mem hL)
    have hle : ∀ z ∈ W.filter (· < t), z ≤ (W.filter (· < t)).max' hL :=
      fun z hz => Finset.le_max' _ z hz
    generalize (W.filter (· < t)).max' hL = w at hw hle
    have hno : ∀ z ∈ W, w < z → ¬ z ≤ t := fun z hz h1 h2 => by
      rcases h2.lt_or_eq with h | rfl
      · exact absurd (hle z (Finset.mem_filter.2 ⟨hz, h⟩)) (not_le.2 h1)
      · exact ((hW z).1 hz).elim htZ ht0
    have hwt := φ.strictMono hw.2
    by_cases hw0 : p.eval w = 0
    · -- `p` and `q` leave their zeros at `w` and `φ w` in the direction of the derivatives
      have h1 := sign_sub_oms p hw.2 (right_mem_Icc.2 hw.2.le) (fun v hv h0 =>
        hno v ((hW v).2 (Or.inl (hZp v h0))) hv.1 hv.2.le) ht'
      have h2 := sign_sub_oms q hwt (right_mem_Icc.2 hwt.le) (fun v hv h0 => by
        obtain ⟨u, rfl⟩ := φ.surjective v
        exact hno u ((hW u).2 (Or.inl (hdr u h0))) (φ.lt_iff_lt.1 hv.1)
          (φ.lt_iff_lt.1 hv.2).le) ht'q
      rw [hw0, sub_zero] at h1
      rw [hφr w hw0, sub_zero] at h2
      rw [h1, h2, hd' t]
    · -- no zero of `p` in `[w, t]`
      have hwZ : w ∈ Z := ((hW w).1 hw.1).resolve_right hw0
      have h1 : sign (p.eval w) = sign (p.eval t) := by
        refine const_sign_oms p fun u hu h => ?_
        rw [uIcc_of_le hw.2.le] at hu
        rcases hu.1.lt_or_eq with h3 | rfl
        · exact hno u ((hW u).2 (Or.inr h)) h3 hu.2
        · exact hw0 h
      have h2 : sign (q.eval (φ w)) = sign (q.eval (φ t)) := by
        refine const_sign_oms q fun v hv h => ?_
        rw [uIcc_of_le hwt.le] at hv
        obtain ⟨u, rfl⟩ := φ.surjective v
        have hu0 := hqr u h
        rcases (φ.le_iff_le.1 hv.1).lt_or_eq with h3 | rfl
        · exact hno u ((hW u).2 (Or.inr hu0)) h3 (φ.le_iff_le.1 hv.2)
        · exact hw0 hu0
      rw [← h1, ← h2, hφZ w hwZ]
      exact hZ w hwZ

end OneVariable

/-! ### Finite families of polynomials with parameters -/

section Families

open Polynomial Set SignType

variable {R ι : Type*} [CommRing R]

/-- Division with remainder without fractions: after a multiplication by an even power of the
leading coefficient of `q`, the polynomial `p` has a remainder modulo `q`. -/
private theorem pseudo_oms (q : R[X]) (hq : 0 < q.natDegree) : ∀ (n : ℕ) (p : R[X]),
    p.natDegree = n → ∃ (r s : R[X]) (m : ℕ), r.natDegree < q.natDegree ∧
      C q.leadingCoeff ^ (2 * m) * p = q * s + r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn
    rcases lt_or_ge p.natDegree q.natDegree with hlt | hge
    · exact ⟨p, 0, 0, hlt, by simp⟩
    -- cancel the leading term of `p`
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
    let u : R[X] := C (q.leadingCoeff * p.leadingCoeff) * X ^ k
    let p₁ : R[X] := C q.leadingCoeff ^ 2 * p - q * u
    have hle : p₁.natDegree ≤ p.natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [← C_pow]; exact natDegree_C_mul_le _ _
      · refine natDegree_mul_le.trans ?_
        have : u.natDegree ≤ k := natDegree_C_mul_X_pow_le (q.leadingCoeff * p.leadingCoeff) k
        omega
    have hcoeff : p₁.coeff p.natDegree = 0 := by
      have h1 : (q * u).coeff p.natDegree = q.leadingCoeff * (q.leadingCoeff * p.leadingCoeff) := by
        change (q * (C (q.leadingCoeff * p.leadingCoeff) * X ^ k)).coeff p.natDegree = _
        rw [← mul_assoc, hk, coeff_mul_X_pow, coeff_mul_C]; rfl
      rw [coeff_sub, h1, ← C_pow, coeff_C_mul]
      change q.leadingCoeff ^ 2 * p.leadingCoeff - _ = 0
      ring
    have hlt : p₁.natDegree < p.natDegree := by
      refine lt_of_le_of_ne hle fun h => ?_
      have h0 : p₁ = 0 := by rw [← leadingCoeff_eq_zero, leadingCoeff, h, hcoeff]
      rw [h0, natDegree_zero] at h
      omega
    obtain ⟨r, s, m, hr, he⟩ := ih p₁.natDegree (hpn ▸ hlt) p₁ rfl
    refine ⟨r, s + C q.leadingCoeff ^ (2 * m) * u, m + 1, hr, ?_⟩
    calc C q.leadingCoeff ^ (2 * (m + 1)) * p
        = C q.leadingCoeff ^ (2 * m) * p₁ + q * (C q.leadingCoeff ^ (2 * m) * u) := by
          change _ = C q.leadingCoeff ^ (2 * m) * (C q.leadingCoeff ^ 2 * p - q * u) + _
          ring
      _ = _ := by rw [he]; ring

/-- If the leading coefficient vanishes at a parameter, the leading term can be erased. -/
private theorem map_eraseLead_oms (f : R →+* ℝ) (q : R[X]) (h : f q.leadingCoeff = 0) :
    q.map f = q.eraseLead.map f := by
  have h1 := congrArg (fun r : R[X] => r.map f) q.eraseLead_add_C_mul_X_pow
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h, C_0, zero_mul, add_zero] at h1
  exact h1.symm

/-- **The sign of `p` at the zeros of `q`** is the sign of one of finitely many polynomials of
smaller degree than `q`; which one depends on the signs of finitely many coefficients. -/
private theorem remainder_oms (e : ι → R →+* ℝ) (p : R[X]) : ∀ (n : ℕ) (q : R[X]),
    q.natDegree = n → ∃ (D : Finset R[X]) (A : Finset R),
      (∀ r ∈ D, r.natDegree < q.natDegree) ∧ ∀ (x y : ι) (φ : ℝ → ℝ),
        (∀ a ∈ A, sign (e x a) = sign (e y a)) →
        (∀ r ∈ D, ∀ t, sign ((r.map (e x)).eval t) = sign ((r.map (e y)).eval (φ t))) →
        (∀ t, sign ((q.map (e x)).eval t) = sign ((q.map (e y)).eval (φ t))) →
        q.map (e x) ≠ 0 → ∀ z, (q.map (e x)).eval z = 0 →
          sign ((p.map (e x)).eval z) = sign ((p.map (e y)).eval (φ z)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hqn
    rcases Nat.eq_zero_or_pos q.natDegree with h0 | hpos
    · -- a constant that is not zero has no zeros
      refine ⟨∅, ∅, by simp, fun x y φ _ _ _ hne z hz => absurd ?_ hne⟩
      rw [eq_C_of_natDegree_eq_zero h0, map_C, eval_C] at hz
      rw [eq_C_of_natDegree_eq_zero h0, map_C, hz, C_0]
    have hltE : q.eraseLead.natDegree < q.natDegree := by
      have := q.eraseLead_natDegree_le
      omega
    obtain ⟨D, A, hD, hDA⟩ := ih _ (hqn ▸ hltE) q.eraseLead rfl
    obtain ⟨r, s, m, hr, he⟩ := pseudo_oms q hpos _ p rfl
    refine ⟨insert r (insert q.eraseLead D), insert q.leadingCoeff A, ?_, ?_⟩
    · intro r' hr'
      rw [Finset.mem_insert, Finset.mem_insert] at hr'
      rcases hr' with rfl | rfl | hr'
      · exact hr
      · exact hltE
      · exact (hD r' hr').trans hltE
    intro x y φ hA hDs hq hne z hz
    have ha := hA q.leadingCoeff (Finset.mem_insert_self _ _)
    by_cases hax : e x q.leadingCoeff = 0
    · -- the leading coefficient vanishes: erase the leading term
      have hay : e y q.leadingCoeff = 0 := by
        rw [← sign_eq_zero_iff, ← ha, hax, sign_zero]
      have hx := map_eraseLead_oms (e x) q hax
      have hy := map_eraseLead_oms (e y) q hay
      rw [hx, hy] at hq
      rw [hx] at hne hz
      exact hDA x y φ (fun a h => hA a (Finset.mem_insert_of_mem h))
        (fun r' h => hDs r' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))) hq hne z hz
    · -- at a zero of `q`, the polynomial `p` has the sign of the remainder
      have key : ∀ (w : ι) (t : ℝ), e w q.leadingCoeff ≠ 0 → (q.map (e w)).eval t = 0 →
          sign ((p.map (e w)).eval t) = sign ((r.map (e w)).eval t) := by
        intro w t hw ht
        have h1 := congrArg (fun f : R[X] => (f.map (e w)).eval t) he
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, map_C, eval_mul,
          eval_add, eval_pow, eval_C, ht, zero_mul, zero_add] at h1
        have h2 : 0 < e w q.leadingCoeff ^ (2 * m) := (even_two_mul m).pow_pos hw
        rw [← h1, sign_mul, sign_pos h2, one_mul]
      have hay : e y q.leadingCoeff ≠ 0 := by
        rw [← sign_ne_zero, ← ha]; exact sign_ne_zero.2 hax
      have hzy : (q.map (e y)).eval (φ z) = 0 := by
        rw [← sign_eq_zero_iff, ← hq, hz, sign_zero]
      rw [key x z hax hz, key y (φ z) hay hzy]
      exact hDs r (Finset.mem_insert_self _ _) z

/-- The family `S` has finitely many sign diagrams: for some finite set `P` of coefficients, if the
elements of `P` have the same signs at the parameters `x` and `y`, then an order isomorphism of
`ℝ` carries the signs of all `f_x`, `f ∈ S`, to the signs of `f_y`. -/
private def Good_oms (e : ι → R →+* ℝ) (S : Finset R[X]) : Prop :=
  ∃ P : Finset R, ∀ x y : ι, (∀ a ∈ P, sign (e x a) = sign (e y a)) →
    ∃ φ : ℝ ≃o ℝ, ∀ f ∈ S, ∀ t,
      sign ((f.map (e x)).eval t) = sign ((f.map (e y)).eval (φ t))

/-- The step of the induction: from the families with one polynomial of degree `n` less. -/
private theorem good_insert_oms (e : ι → R →+* ℝ) {n : ℕ} (hn : 0 < n) [DecidableEq R[X]]
    (p : R[X]) (hp : p.natDegree = n) (T U : Finset R[X]) (hT : ∀ f ∈ T, f.natDegree < n)
    (hU : ∀ f ∈ U, f.natDegree ≤ n)
    (ih : ∀ T' : Finset R[X], (∀ f ∈ T', f.natDegree < n) → Good_oms e (T' ∪ U)) :
    Good_oms e (T ∪ insert p U) := by
  classical
  have hrem := fun q : R[X] => remainder_oms e p q.natDegree q rfl
  choose D A hD hDA using hrem
  -- the derived family: `p'`, and the polynomials of `D q` for `q` in the family
  let S₀ : Finset R[X] := insert (derivative p) T ∪ U
  let T₂ : Finset R[X] := insert (derivative p) T ∪ S₀.biUnion D
  have hp' : (derivative p).natDegree < n := by
    rw [← hp]; exact natDegree_derivative_lt (by omega)
  have hS₀ : ∀ f ∈ S₀, f.natDegree ≤ n := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hp'.le
      · exact (hT f hf).le
    · exact hU f hf
  obtain ⟨P₁, hP₁⟩ := ih (insert p.eraseLead T) (by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · have := p.eraseLead_natDegree_le
      omega
    · exact hT f hf)
  obtain ⟨P₂, hP₂⟩ := ih T₂ (by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hp'
      · exact hT f hf
    · obtain ⟨q, hq, hf⟩ := Finset.mem_biUnion.1 hf
      exact (hD q f hf).trans_le (hS₀ q hq))
  refine ⟨insert p.leadingCoeff (P₁ ∪ P₂ ∪ S₀.biUnion A), fun x y hP => ?_⟩
  have ha := hP p.leadingCoeff (Finset.mem_insert_self _ _)
  have hsub : ∀ a ∈ P₁ ∪ P₂ ∪ S₀.biUnion A, sign (e x a) = sign (e y a) := fun a h =>
    hP a (Finset.mem_insert_of_mem h)
  by_cases hax : e x p.leadingCoeff = 0
  · -- the leading coefficient vanishes: erase the leading term
    have hay : e y p.leadingCoeff = 0 := by
      rw [← sign_eq_zero_iff, ← ha, hax, sign_zero]
    obtain ⟨φ, hφ⟩ := hP₁ x y fun a h => hsub a (by simp [h])
    refine ⟨φ, fun f hf t => ?_⟩
    rw [Finset.mem_union, Finset.mem_insert] at hf
    rcases hf with hf | rfl | hf
    · exact hφ f (by simp [hf]) t
    · rw [map_eraseLead_oms (e x) f hax, map_eraseLead_oms (e y) f hay]
      exact hφ _ (by simp) t
    · exact hφ f (by simp [hf]) t
  have hay : e y p.leadingCoeff ≠ 0 := by
    rw [← sign_ne_zero, ← ha]; exact sign_ne_zero.2 hax
  obtain ⟨ψ, hψ⟩ := hP₂ x y fun a h => hsub a (by simp [h])
  have hψ₀ : ∀ q ∈ S₀, ∀ t, sign ((q.map (e x)).eval t) = sign ((q.map (e y)).eval (ψ t)) := by
    intro q hq t
    refine hψ q ?_ t
    rcases Finset.mem_union.1 hq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  have hder : ∀ w : ι, e w p.leadingCoeff ≠ 0 → derivative (p.map (e w)) ≠ 0 := by
    intro w hw
    rw [derivative_ne_zero, natDegree_map_of_leadingCoeff_ne_zero _ hw]
    omega
  -- `Z`: the zeros of the polynomials of `S₀` that are not zero at `x`
  let Z : Finset ℝ := S₀.biUnion fun q => (q.map (e x)).roots.toFinset
  have hZ : ∀ q ∈ S₀, q.map (e x) ≠ 0 → ∀ t, (q.map (e x)).eval t = 0 → t ∈ Z := by
    intro q hq hne t ht
    refine Finset.mem_biUnion.2 ⟨q, hq, ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hne]; exact ht
  have hdS : derivative p ∈ S₀ := by simp [S₀]
  obtain ⟨φ, hφZ, hφ⟩ := extend_oms Z ψ (p.map (e x)) (p.map (e y)) (hder x hax) (hder y hay)
    (fun t ht => hZ _ hdS (by rw [← derivative_map]; exact hder x hax) t
      (by rwa [← derivative_map]))
    (fun t => by rw [derivative_map, derivative_map]; exact hψ₀ _ hdS t)
    (fun z hz => by
      obtain ⟨q, hq, hz⟩ := Finset.mem_biUnion.1 hz
      rw [Multiset.mem_toFinset] at hz
      refine hDA q x y ψ (fun a h => hsub a ?_) (fun r hr => hψ r ?_) (hψ₀ q hq)
        (ne_zero_of_mem_roots hz) z (isRoot_of_mem_roots hz)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, hq, h⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, hq, hr⟩)))
  refine ⟨φ, fun f hf t => ?_⟩
  rw [Finset.mem_union, Finset.mem_insert] at hf
  have hagree : ∀ q ∈ S₀, sign ((q.map (e x)).eval t) = sign ((q.map (e y)).eval (φ t)) :=
    fun q hq => sign_of_agree_oms Z ψ φ _ _ (hψ₀ q hq) (hZ q hq) hφZ t
  rcases hf with hf | rfl | hf
  · exact hagree f (by simp [S₀, hf])
  · exact hφ t
  · exact hagree f (by simp [S₀, hf])

/-- **Every finite family of polynomials has finitely many sign diagrams.** -/
private theorem good_oms (e : ι → R →+* ℝ) : ∀ (n : ℕ) (S : Finset R[X]),
    (∀ f ∈ S, f.natDegree < n) → Good_oms e S := by
  classical
  intro n
  induction n with
  | zero => exact fun S hS => ⟨∅, fun x y _ => ⟨OrderIso.refl ℝ, fun f hf => absurd (hS f hf)
      (Nat.not_lt_zero _)⟩⟩
  | succ n ihn =>
    -- induction on the number of polynomials of degree at most `n` that are not yet replaced
    have key : ∀ U : Finset R[X], (∀ f ∈ U, f.natDegree ≤ n) → ∀ T : Finset R[X],
        (∀ f ∈ T, f.natDegree < n) → Good_oms e (T ∪ U) := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _ T hT; rw [Finset.union_empty]; exact ihn T hT
      | insert p U _ ihU =>
        intro hU T hT
        have hU' : ∀ f ∈ U, f.natDegree ≤ n := fun f hf => hU f (Finset.mem_insert_of_mem hf)
        have hpn := hU p (Finset.mem_insert_self _ _)
        rcases hpn.lt_or_eq with hlt | heq
        · have h1 := ihU hU' (insert p T) (by
            intro f hf
            rcases Finset.mem_insert.1 hf with rfl | hf
            · exact hlt
            · exact hT f hf)
          rwa [Finset.insert_union, ← Finset.union_insert] at h1
        rcases Nat.eq_zero_or_pos n with h0 | hn
        · -- `p` is a constant
          obtain ⟨P, hP⟩ := ihU hU' T hT
          refine ⟨insert (p.coeff 0) P, fun x y h => ?_⟩
          obtain ⟨φ, hφ⟩ := hP x y fun a ha => h a (Finset.mem_insert_of_mem ha)
          refine ⟨φ, fun f hf t => ?_⟩
          rw [Finset.mem_union, Finset.mem_insert] at hf
          rcases hf with hf | rfl | hf
          · exact hφ f (Finset.mem_union_left _ hf) t
          · rw [eq_C_of_natDegree_eq_zero (heq.trans h0), map_C, map_C, eval_C, eval_C]
            exact h _ (Finset.mem_insert_self _ _)
          · exact hφ f (Finset.mem_union_right _ hf) t
        · exact good_insert_oms e hn p heq T U hT hU' (ihU hU')
    intro S hS
    have h1 := key S (fun f hf => Nat.lt_succ_iff.1 (hS f hf)) ∅ (by simp)
    rwa [Finset.empty_union] at h1

end Families

/-! ### The projection -/

/-- The points where a polynomial has a given sign. -/
private theorem setOf_sign_oms {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (s : SignType) :
    IsSemialgebraic {x | SignType.sign (MvPolynomial.eval x p) = s} := by
  cases s with
  | zero => simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using IsSemialgebraic.zero p
  | neg =>
    simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, map_neg, neg_pos]
      using IsSemialgebraic.pos (-p)
  | pos => simpa only [SignType.pos_eq_one, sign_eq_one_iff] using IsSemialgebraic.pos p

/-- If membership in `B` depends only on the signs of finitely many polynomials, then `B` is
semialgebraic. -/
private theorem of_signs_oms {k : ℕ} (P : Finset (MvPolynomial (Fin k) ℝ)) (B : Set (Fin k → ℝ))
    (h : ∀ x y, (∀ a ∈ P, SignType.sign (MvPolynomial.eval x a) =
      SignType.sign (MvPolynomial.eval y a)) → x ∈ B → y ∈ B) : IsSemialgebraic B := by
  classical
  -- `B` is the union of the cells of the sign vectors that occur in `B`
  let F : Finset (P → SignType) := Finset.univ.filter fun σ =>
    ∃ x ∈ B, ∀ a : P, SignType.sign (MvPolynomial.eval x a.1) = σ a
  have hB : B = ⋃ σ ∈ F, ⋂ a ∈ (Finset.univ : Finset P),
      {x | SignType.sign (MvPolynomial.eval x a.1) = σ a} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop, F,
      Finset.mem_filter, Finset.mem_univ, true_and, forall_true_left]
    constructor
    · exact fun hy => ⟨fun a => SignType.sign (MvPolynomial.eval y a.1), ⟨y, hy, fun _ => rfl⟩,
        fun _ => rfl⟩
    · rintro ⟨σ, ⟨x, hx, hσ⟩, hy⟩
      exact h x y (fun a ha => (hσ ⟨a, ha⟩).trans (hy ⟨a, ha⟩).symm) hx
  rw [hB]
  exact biUnion_oms F fun σ _ => biInter_oms _ fun a _ => setOf_sign_oms a.1 (σ a)

open Polynomial in
/-- A polynomial in `k + 1` variables as a polynomial in the last variable. -/
private theorem eval_last_oms {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (x : Fin k → ℝ) (t : ℝ) :
    ((MvPolynomial.aeval (Fin.snoc (α := fun _ => (MvPolynomial (Fin k) ℝ)[X])
      (fun i => C (MvPolynomial.X i)) X) p).map (MvPolynomial.eval x)).eval t =
      MvPolynomial.eval (Fin.snoc (α := fun _ => ℝ) x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, Polynomial.algebraMap_apply, map_C, eval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, eval_mul, hp, MvPolynomial.aeval_X,
      MvPolynomial.eval_X]
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

/-- Membership of `(x, t)` in a semialgebraic set depends only on the signs of the values at `t` of
finitely many polynomials in one variable, whose coefficients are polynomials in `x`. -/
private theorem exists_family_oms {k : ℕ} {A : Set (Fin (k + 1) → ℝ)} (hA : IsSemialgebraic A) :
    ∃ S : Finset (Polynomial (MvPolynomial (Fin k) ℝ)), ∀ (x y : Fin k → ℝ) (t u : ℝ),
      (∀ f ∈ S, SignType.sign ((f.map (MvPolynomial.eval x)).eval t) =
        SignType.sign ((f.map (MvPolynomial.eval y)).eval u)) →
      (Fin.snoc (α := fun _ => ℝ) x t ∈ A ↔ Fin.snoc (α := fun _ => ℝ) y u ∈ A) := by
  classical
  induction hA with
  | pos p =>
    refine ⟨{MvPolynomial.aeval (Fin.snoc (α := fun _ => Polynomial (MvPolynomial (Fin k) ℝ))
      (fun i => Polynomial.C (MvPolynomial.X i)) Polynomial.X) p}, fun x y t u h => ?_⟩
    have h1 := h _ (Finset.mem_singleton_self _)
    rw [eval_last_oms, eval_last_oms] at h1
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sign_eq_one_iff, h1, sign_eq_one_iff]
  | union _ _ hA hB =>
    obtain ⟨S, hS⟩ := hA
    obtain ⟨S', hS'⟩ := hB
    refine ⟨S ∪ S', fun x y t u h => ?_⟩
    rw [Set.mem_union, Set.mem_union, hS x y t u fun f hf => h f (Finset.mem_union_left _ hf),
      hS' x y t u fun f hf => h f (Finset.mem_union_right _ hf)]
  | compl _ hA =>
    obtain ⟨S, hS⟩ := hA
    exact ⟨S, fun x y t u h => not_congr (hS x y t u h)⟩

/-- **The theorem of Tarski and Seidenberg:** the projection of a semialgebraic subset of `ℝ^(k+1)`
on its first `k` coordinates is semialgebraic. -/
theorem IsSemialgebraic.proj {k : ℕ} {A : Set (Fin (k + 1) → ℝ)} (hA : IsSemialgebraic A) :
    IsSemialgebraic ((fun x (i : Fin k) => x i.castSucc) '' A) := by
  obtain ⟨S, hS⟩ := exists_family_oms hA
  -- finitely many sign diagrams, distinguished by the signs of the polynomials of `P`
  obtain ⟨P, hP⟩ := good_oms (fun x : Fin k → ℝ => MvPolynomial.eval x)
    (S.sup Polynomial.natDegree + 1) S fun f hf => Nat.lt_succ_of_le (Finset.le_sup hf)
  refine of_signs_oms P _ fun x y hxy => ?_
  rintro ⟨z, hz, rfl⟩
  obtain ⟨φ, hφ⟩ := hP _ y hxy
  -- if `(x, t) ∈ A` then `(y, φ t) ∈ A`
  have hz' : Fin.snoc (α := fun _ => ℝ) (fun i : Fin k => z i.castSucc) (z (Fin.last k)) = z :=
    Fin.snoc_init_self z
  have h1 := (hS _ y (z (Fin.last k)) (φ (z (Fin.last k))) fun f hf => hφ f hf _).1
    (by rw [hz']; exact hz)
  exact ⟨_, h1, funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i⟩

/-! ### The semialgebraic subsets of `ℝ` -/

/-- If membership in `A` can change only at the points of a finite set `Z`, then `A` is a finite
union of points and intervals. -/
private theorem isFiniteUnion_oms (Z : Finset ℝ) (A : Set ℝ)
    (h : ∀ s t, s < t → (∀ z ∈ Z, ¬ (s ≤ z ∧ z ≤ t)) → (s ∈ A ↔ t ∈ A)) :
    IsFiniteUnionOfIntervals A := by
  classical
  -- the points of `A` in a given position with respect to `Z`
  let I : (Z → SignType) → Set ℝ := fun σ => {t | t ∈ A ∧ ∀ z : Z, SignType.sign (t - z.1) = σ z}
  have hI : ∀ σ, (I σ).OrdConnected := by
    refine fun σ => ⟨fun s hs t ht u hu => ?_⟩
    rcases hu.1.eq_or_lt with rfl | hsu
    · exact hs
    have hno : ∀ z ∈ Z, ¬ (s ≤ z ∧ z ≤ u) := by
      intro z hz hzz
      have h1 := (hs.2 ⟨z, hz⟩).trans (ht.2 ⟨z, hz⟩).symm
      have h2 : z < t ∨ z = t := (hzz.2.trans hu.2).lt_or_eq
      rcases hzz.1.lt_or_eq with h3 | h3
      · rw [sign_neg (sub_neg.2 h3)] at h1
        have h4 := sign_eq_neg_one_iff.1 h1.symm
        linarith [hzz.2, hu.2]
      · have h4 : SignType.sign (t - z) = 0 := by rw [← h1, h3, sub_self, sign_zero]
        have h5 := sign_eq_zero_iff.1 h4
        linarith [hu.2]
    refine ⟨(h s u hsu hno).1 hs.1, fun z => le_antisymm ?_ ?_⟩
    · rw [← ht.2 z]; exact SignType.sign.monotone (sub_le_sub_right hu.2 _)
    · rw [← hs.2 z]; exact SignType.sign.monotone (sub_le_sub_right hu.1 _)
  let e := Fintype.equivFin (Z → SignType)
  refine ⟨Fintype.card (Z → SignType), fun j => I (e.symm j), fun j => hI _, ?_⟩
  ext t
  rw [Set.mem_iUnion]
  constructor
  · exact fun ht => ⟨e fun z => SignType.sign (t - z.1), ht, fun z => by rw [e.symm_apply_apply]⟩
  · rintro ⟨j, hj⟩; exact hj.1

private theorem lt_const_oms (a : ℝ) : IsSemialgebraic {x : Fin 1 → ℝ | x 0 < a} := by
  have h := IsSemialgebraic.pos (MvPolynomial.C a - MvPolynomial.X (0 : Fin 1))
  simpa only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_pos] using h

private theorem const_lt_oms (a : ℝ) : IsSemialgebraic {x : Fin 1 → ℝ | a < x 0} := by
  have h := IsSemialgebraic.pos (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a)
  simpa only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_pos] using h

private theorem le_const_oms (a : ℝ) : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ≤ a} := by
  have h := (const_lt_oms a).compl
  simpa only [Set.compl_ofPred, not_lt] using h

private theorem const_le_oms (a : ℝ) : IsSemialgebraic {x : Fin 1 → ℝ | a ≤ x 0} := by
  have h := (lt_const_oms a).compl
  simpa only [Set.compl_ofPred, not_lt] using h

/-- An interval is semialgebraic. -/
private theorem ordConnected_oms {I : Set ℝ} (hI : I.OrdConnected) :
    IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I} := by
  rcases hI.isPreconnected.mem_intervals with h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact inter_oms (const_le_oms _) (le_const_oms _)
  · rw [h]; exact inter_oms (const_le_oms _) (lt_const_oms _)
  · rw [h]; exact inter_oms (const_lt_oms _) (le_const_oms _)
  · rw [h]; exact inter_oms (const_lt_oms _) (lt_const_oms _)
  · rw [h]; exact const_le_oms _
  · rw [h]; exact const_lt_oms _
  · rw [h]; exact le_const_oms _
  · rw [h]; exact lt_const_oms _
  · rw [h]
    have h1 := (empty_oms (k := 1)).compl
    rwa [Set.compl_empty] at h1
  · rw [h]; exact empty_oms

/-- The semialgebraic subsets of `ℝ` are the finite unions of points and intervals. -/
theorem isSemialgebraic_iff_isFiniteUnionOfIntervals (A : Set ℝ) :
    IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ A} ↔ IsFiniteUnionOfIntervals A := by
  classical
  constructor
  · intro hA
    -- the signs of finitely many polynomials decide; they change only at their zeros
    obtain ⟨S, hS⟩ := exists_family_oms (k := 0) hA
    let x₀ : Fin 0 → ℝ := Fin.elim0
    have hmem : ∀ t : ℝ, Fin.snoc (α := fun _ => ℝ) x₀ t ∈ {x : Fin 1 → ℝ | x 0 ∈ A} ↔ t ∈ A := by
      intro t
      have h0 : Fin.snoc (α := fun _ => ℝ) x₀ t (0 : Fin 1) = t :=
        Fin.snoc_last (α := fun _ => ℝ) (n := 0) t x₀
      rw [Set.mem_ofPred_eq, h0]
    refine isFiniteUnion_oms
      (S.biUnion fun f => (f.map (MvPolynomial.eval x₀)).roots.toFinset) A fun s t hst hno => ?_
    rw [← hmem s, ← hmem t]
    refine hS x₀ x₀ s t fun f hf => ?_
    rcases eq_or_ne (f.map (MvPolynomial.eval x₀)) 0 with h0 | h0
    · rw [h0, Polynomial.eval_zero, Polynomial.eval_zero]
    · refine const_sign_oms _ fun u hu hu0 => ?_
      rw [Set.uIcc_of_le hst.le] at hu
      refine hno u (Finset.mem_biUnion.2 ⟨f, hf, ?_⟩) hu
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]
      exact hu0
  · rintro ⟨n, I, hI, rfl⟩
    have h := biUnion_oms Finset.univ fun j _ => ordConnected_oms (hI j)
    have h1 : {x : Fin 1 → ℝ | x 0 ∈ ⋃ j, I j} =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), {x : Fin 1 → ℝ | x 0 ∈ I j} := by
      ext x; simp
    rw [h1]
    exact h

private theorem diag_oms (k : ℕ) :
    IsSemialgebraic {x : Fin (k + 1) → ℝ | x 0 = x (Fin.last k)} := by
  have h := IsSemialgebraic.zero (MvPolynomial.X 0 - MvPolynomial.X (Fin.last k))
  simpa only [map_sub, MvPolynomial.eval_X, sub_eq_zero] using h

private theorem setOf_lt_oms : IsSemialgebraic {x : Fin 2 → ℝ | x 0 < x 1} := by
  have h := IsSemialgebraic.pos (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0)
  simpa only [map_sub, MvPolynomial.eval_X, sub_pos] using h

private theorem setOf_add_oms : IsSemialgebraic {x : Fin 3 → ℝ | x 0 + x 1 = x 2} := by
  have h := IsSemialgebraic.zero
    (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1 - MvPolynomial.X 2)
  simpa only [map_sub, map_add, MvPolynomial.eval_X, sub_eq_zero] using h

private theorem setOf_mul_oms : IsSemialgebraic {x : Fin 3 → ℝ | x 0 * x 1 = x 2} := by
  have h := IsSemialgebraic.zero
    (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 - MvPolynomial.X 2)
  simpa only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] using h

/-- **The o-minimal structure of the semialgebraic sets.** -/
def semialgebraicStructure : OMinimalStructure where
  Def _ A := IsSemialgebraic A
  empty := fun _ => empty_oms
  union := IsSemialgebraic.union
  compl := IsSemialgebraic.compl
  prod_left := comap_oms Fin.succ
  prod_right := comap_oms Fin.castSucc
  proj := IsSemialgebraic.proj
  diag := diag_oms
  lt := setOf_lt_oms
  add := setOf_add_oms
  mul := setOf_mul_oms
  tame := isSemialgebraic_iff_isFiniteUnionOfIntervals

end Skips
