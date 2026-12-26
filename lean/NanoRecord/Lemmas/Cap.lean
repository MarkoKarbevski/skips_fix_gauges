import SkipsLean.Imports

/-!
# Capped logits

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"Capped logits".

"Let `cap(z) = 23 sig((z+5)/7.5)`, applied entrywise, let `d ≥ 1` and `n ≥ 2`, let
`D, D' ∈ ℝ^{d×n}`, and let `Ω ⊆ ℝᵈ` be open.
(i) We have `softmax(y D') = softmax(y D)` for all `y ∈ Ω` if and only if `D' = D + u 1ᵀ` for a
column `u ∈ ℝᵈ`.
(ii) Let `D` have two different columns. Then `softmax(cap(y D')) = softmax(cap(y D))` for all
`y ∈ Ω` if and only if `D' = D`.
(iii) Let all columns of `D` be equal. Then the identity of (ii) holds for all `y ∈ Ω` if and only
if all columns of `D'` are equal."

Here `sig(z) = 1 / (1 + e^{−z})` is the logistic function (Appendix A), and an open set is a
nonempty open set.

* `softmaxRow`: the softmax of a row; `Skips.softmaxRows` of `SkipsLean/OneHot/Softmax.lean` is
  this function on every row of a matrix.
* `capLogit`: the function `cap`.
* `softmax_eq_iff`: part (i).
* `softmax_cap_eq_iff`: part (ii).
* `softmax_cap_eq_iff_of_columns_eq`: part (iii).
-/

namespace NanoRecord

open Matrix

variable {d n : Type*} [Fintype d] [Fintype n]

/-- The softmax of a row. -/
noncomputable def softmaxRow (p : n → ℝ) : n → ℝ :=
  fun j => Real.exp (p j) / ∑ l, Real.exp (p l)

/-- `cap(z) = 23 sig((z + 5) / 7.5)` with the logistic function `sig(z) = 1 / (1 + e^{−z})`. -/
noncomputable def capLogit (z : ℝ) : ℝ :=
  23 * (1 / (1 + Real.exp (-((z + 5) / 7.5))))

/-- Step 1: two rows have the same softmax if and only if their difference is constant. -/
private lemma softmaxRow_eq_iff (p p' : n → ℝ) :
    softmaxRow p' = softmaxRow p ↔ ∀ j k, p' j - p j = p' k - p k := by
  constructor
  · intro h
    have key : ∀ j, p' j - p j
        = Real.log (∑ l, Real.exp (p' l)) - Real.log (∑ l, Real.exp (p l)) := by
      intro j
      have hS : 0 < ∑ l, Real.exp (p l) :=
        Finset.sum_pos (fun l _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      have hS' : 0 < ∑ l, Real.exp (p' l) :=
        Finset.sum_pos (fun l _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      have hj := congrArg Real.log (congrFun h j)
      simp only [softmaxRow] at hj
      rw [Real.log_div (Real.exp_pos _).ne' hS'.ne', Real.log_div (Real.exp_pos _).ne' hS.ne',
        Real.log_exp, Real.log_exp] at hj
      linarith
    intro j k
    rw [key j, key k]
  · intro h
    funext j
    have hl : ∀ l, Real.exp (p' l) = Real.exp (p l) * Real.exp (p' j - p j) := by
      intro l
      rw [← Real.exp_add]
      congr 1
      linarith [h l j]
    simp only [softmaxRow]
    rw [Finset.sum_congr rfl fun l _ => hl l, ← Finset.sum_mul, hl j,
      mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Step 2: a column that is orthogonal to all rows of a nonempty open set is zero. -/
private lemma eq_zero_of_dotProduct_eq_zero {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (a : d → ℝ) (h : ∀ y ∈ Ω, y ⬝ᵥ a = 0) : a = 0 := by
  obtain ⟨y, hy⟩ := hne
  have hc : Filter.Tendsto (fun ε : ℝ => y + ε • a) (nhds 0) (nhds y) := by
    have : Continuous fun ε : ℝ => y + ε • a := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) {0}ᶜ, y + ε • a ∈ Ω :=
    (hc.eventually (hΩ.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := h _ hε
  rw [add_dotProduct, h y hy, zero_add, smul_dotProduct, smul_eq_mul] at h1
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hε0)

/-- **Part (i).** Two readouts give the same softmax on a nonempty open set of rows if and only
if they differ by a column added to all columns: `D' = D + u 1ᵀ`. -/
theorem softmax_eq_iff (D D' : Matrix d n ℝ) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    (∀ y ∈ Ω, softmaxRow (y ᵥ* D') = softmaxRow (y ᵥ* D)) ↔
      ∃ u : d → ℝ, ∀ i j, D' i j = D i j + u i := by
  constructor
  · intro h
    have key : ∀ j k i, D' i j - D i j = D' i k - D i k := by
      intro j k i
      have h0 := eq_zero_of_dotProduct_eq_zero hΩ hne
        (fun i => (D' i j - D i j) - (D' i k - D i k)) (fun y hy => by
          have h1 := (softmaxRow_eq_iff _ _).mp (h y hy) j k
          simp only [vecMul, dotProduct] at h1
          simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
          linarith)
      have h2 := congrFun h0 i
      simp only [Pi.zero_apply] at h2
      linarith
    rcases isEmpty_or_nonempty n with hn | ⟨⟨k⟩⟩
    · exact ⟨0, fun i j => hn.elim j⟩
    · exact ⟨fun i => D' i k - D i k, fun i j => by linarith [key j k i]⟩
  · rintro ⟨u, hu⟩ y -
    rw [softmaxRow_eq_iff]
    intro j k
    simp only [vecMul, dotProduct, hu, mul_add, Finset.sum_add_distrib]
    ring

/-- The denominator of `cap (s z)` as an entire function of `z`. -/
private noncomputable def capDen (s : ℝ) (z : ℂ) : ℂ :=
  1 + Complex.exp (-((z * s + 5) / 7.5))

/-- On the real line `capDen s` is the denominator of `cap (s t)`. -/
private lemma capLogit_mul_capDen (s t : ℝ) :
    ((capLogit (t * s) : ℝ) : ℂ) * capDen s t = 23 := by
  have h : capDen s t = ((1 + Real.exp (-((t * s + 5) / 7.5)) : ℝ) : ℂ) := by
    simp only [capDen]
    push_cast
    rfl
  have hpos : (1 + Real.exp (-((t * s + 5) / 7.5)) : ℝ) ≠ 0 := by positivity
  rw [h, ← Complex.ofReal_mul]
  have : capLogit (t * s) * (1 + Real.exp (-((t * s + 5) / 7.5))) = 23 := by
    rw [capLogit, mul_assoc, one_div, inv_mul_cancel₀ hpos, mul_one]
  rw [this]
  norm_num

/-- A zero `z` of `capDen s` lies on the line `Re z = -5 / s`. -/
private lemma re_of_capDen_eq_zero {s : ℝ} {z : ℂ} (h : capDen s z = 0) : z.re * s = -5 := by
  have h1 : Complex.exp (-((z * s + 5) / 7.5)) = -1 := by
    rw [capDen] at h
    linear_combination h
  have h2 := congrArg norm h1
  rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at h2
  have h3 : (-((z * s + 5) / 7.5) : ℂ) = ((-(1 / 7.5) : ℝ) : ℂ) * (z * s + 5) := by
    push_cast
    ring
  rw [h3, Complex.re_ofReal_mul] at h2
  have h4 : (z * s + 5 : ℂ).re = z.re * s + 5 := by simp
  rw [h4] at h2
  norm_num at h2
  linarith

/-- For `s ≠ 0` the function `capDen s` has a zero. -/
private lemma exists_capDen_eq_zero {s : ℝ} (hs : s ≠ 0) : ∃ z : ℂ, capDen s z = 0 := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  refine ⟨(-5 - 7.5 * (Real.pi * Complex.I)) / s, ?_⟩
  have h : (-(((-5 - 7.5 * (Real.pi * Complex.I)) / s * s + 5) / 7.5) : ℂ)
      = Real.pi * Complex.I := by
    rw [div_mul_cancel₀ _ hs']
    ring
  rw [capDen, h, Complex.exp_pi_mul_I]
  norm_num

/-- Step 3: for pairwise distinct real numbers `s`, the functions `t ↦ cap (s t)` are linearly
independent on every neighbourhood of `1`. -/
private lemma cap_independent (S : Finset ℝ) (c : ℝ → ℝ)
    (h : ∀ᶠ t in nhds (1 : ℝ), ∑ s ∈ S, c s * capLogit (t * s) = 0) : ∀ s ∈ S, c s = 0 := by
  classical
  -- The identity multiplied by all denominators is an identity between entire functions.
  let G : ℂ → ℂ := fun z => ∑ s ∈ S, (c s : ℂ) * ∏ r ∈ S.erase s, capDen r z
  have hden : ∀ r, Differentiable ℂ (capDen r) := by
    intro r
    unfold capDen
    fun_prop
  have hG : AnalyticOnNhd ℂ G Set.univ := by
    refine (Differentiable.differentiableOn ?_).analyticOnNhd isOpen_univ
    refine Differentiable.fun_sum fun s _ => Differentiable.const_mul ?_ _
    exact Differentiable.fun_finsetProd fun r _ => hden r
  have hreal : ∀ᶠ t : ℝ in nhds (1 : ℝ), G (t : ℂ) = 0 := by
    filter_upwards [h] with t ht
    have h1 : (23 : ℂ) * G t
        = (∏ r ∈ S, capDen r t) * ((∑ s ∈ S, c s * capLogit (t * s) : ℝ) : ℂ) := by
      simp only [G]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_prod_erase S (fun r => capDen r (t : ℂ)) hs, ← capLogit_mul_capDen s t]
      ring
    rw [ht, Complex.ofReal_zero, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, G z = 0 := by
    have htend : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (1 : ℝ) {1}ᶜ)
        (nhdsWithin (1 : ℂ) {1}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
        rw [Complex.ofReal_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    exact htend.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently
  have hzero : ∀ z, G z = 0 := fun z =>
    hG.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 1) hfreq
      (Set.mem_univ z)
  -- At a zero of one denominator only one term is left.
  have hne : ∀ s ∈ S, s ≠ 0 → c s = 0 := by
    intro s hs hs0
    obtain ⟨z, hz⟩ := exists_capDen_eq_zero hs0
    have h1 := hzero z
    simp only [G] at h1
    rw [Finset.sum_eq_single_of_mem s hs (fun r _ hrs => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrs.symm, hs⟩) hz, mul_zero])] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Complex.ofReal_eq_zero.mp h2
    · obtain ⟨r, hr, hr0⟩ := Finset.prod_eq_zero_iff.mp h2
      have h3 := re_of_capDen_eq_zero hz
      have h4 := re_of_capDen_eq_zero hr0
      have hz0 : z.re ≠ 0 := by
        intro h0
        rw [h0] at h3
        norm_num at h3
      exact absurd (mul_left_cancel₀ hz0 (h4.trans h3.symm)) (Finset.mem_erase.mp hr).1
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    have h1 := h.self_of_nhds
    rw [Finset.sum_eq_single_of_mem 0 hs (fun r hr hr0 => by rw [hne r hr hr0, zero_mul])] at h1
    refine (mul_eq_zero.mp h1).resolve_right ?_
    unfold capLogit
    positivity
  · exact hne s hs hs0

/-- Finitely many nonzero columns: some row of a nonempty open set is orthogonal to none. -/
private lemma exists_forall_dotProduct_ne_zero (B : Finset (d → ℝ)) (hB : ∀ b ∈ B, b ≠ 0)
    {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ y ∈ Ω, ∀ b ∈ B, y ⬝ᵥ b ≠ 0 := by
  classical
  induction B using Finset.induction_on generalizing Ω with
  | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
  | insert b B _ ih =>
    have hopen : IsOpen (Ω ∩ {y | y ⬝ᵥ b ≠ 0}) := by
      refine hΩ.inter (isOpen_ne_fun ?_ continuous_const)
      simp only [dotProduct]
      fun_prop
    have hne' : (Ω ∩ {y | y ⬝ᵥ b ≠ 0}).Nonempty := by
      by_contra hcon
      refine hB b (Finset.mem_insert_self _ _) (eq_zero_of_dotProduct_eq_zero hΩ hne b ?_)
      intro y hy
      by_contra hyb
      exact hcon ⟨y, hy, hyb⟩
    obtain ⟨y, hy, hyB⟩ := ih (fun b' hb' => hB b' (Finset.mem_insert_of_mem hb')) hopen hne'
    refine ⟨y, hy.1, fun b' hb' => ?_⟩
    rcases Finset.mem_insert.mp hb' with rfl | hb'
    · exact hy.2
    · exact hyB b' hb'

/-- Step 4: for pairwise distinct columns `a`, the functions `y ↦ cap (y a)` are linearly
independent on every nonempty open set of rows. -/
private lemma cap_independent_columns {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (A : Finset (d → ℝ)) (c : (d → ℝ) → ℝ)
    (h : ∀ y ∈ Ω, ∑ a ∈ A, c a * capLogit (y ⬝ᵥ a) = 0) : ∀ a ∈ A, c a = 0 := by
  classical
  obtain ⟨y, hy, hyB⟩ := exists_forall_dotProduct_ne_zero
    (A.offDiag.image fun p => p.1 - p.2) (by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2) hΩ hne
  have hinj : Set.InjOn (fun a => y ⬝ᵥ a) (A : Set (d → ℝ)) := by
    intro a ha b hb hab
    by_contra hne
    refine hyB (a - b) (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩) ?_
    rw [dotProduct_sub]
    exact sub_eq_zero.mpr hab
  have hinv : ∀ a ∈ A, Function.invFunOn (fun a => y ⬝ᵥ a) (A : Set (d → ℝ)) (y ⬝ᵥ a) = a :=
    fun a ha => hinj.leftInvOn_invFunOn ha
  have hS := cap_independent (A.image fun a => y ⬝ᵥ a)
    (fun s => c (Function.invFunOn (fun a => y ⬝ᵥ a) (A : Set (d → ℝ)) s)) (by
      have hc : Filter.Tendsto (fun t : ℝ => t • y) (nhds 1) (nhds y) := by
        have : Continuous fun t : ℝ => t • y := by fun_prop
        simpa using this.tendsto 1
      filter_upwards [hc.eventually (hΩ.mem_nhds hy)] with t ht
      rw [Finset.sum_image hinj, ← h _ ht]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hinv a ha, smul_dotProduct, smul_eq_mul])
  intro a ha
  have := hS _ (Finset.mem_image_of_mem _ ha)
  rwa [hinv a ha] at this

/-- Step 5: the identity of part (ii) for two indices `j`, `k`. -/
private lemma columns_of_softmax_cap_eq (D D' : Matrix d n ℝ) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (h : ∀ y ∈ Ω, softmaxRow (fun j => capLogit ((y ᵥ* D') j))
        = softmaxRow (fun j => capLogit ((y ᵥ* D) j))) (j k : n) :
    (((fun i => D' i j) = fun i => D i j) ∧ ((fun i => D' i k) = fun i => D i k)) ∨
      (((fun i => D i j) = fun i => D i k) ∧ ((fun i => D' i j) = fun i => D' i k)) := by
  classical
  have h' : ∀ y ∈ Ω, capLogit (y ⬝ᵥ fun i => D' i j) - capLogit (y ⬝ᵥ fun i => D i j)
      = capLogit (y ⬝ᵥ fun i => D' i k) - capLogit (y ⬝ᵥ fun i => D i k) :=
    fun y hy => (softmaxRow_eq_iff _ _).mp (h y hy) j k
  generalize (fun i => D' i j) = a' at *
  generalize (fun i => D i j) = a at *
  generalize (fun i => D' i k) = b' at *
  generalize (fun i => D i k) = b at *
  have key := cap_independent_columns hΩ hne {a', a, b', b}
    (fun x => (if x = a' then 1 else 0) - (if x = a then 1 else 0) - (if x = b' then 1 else 0)
      + (if x = b then 1 else 0)) (by
      intro y hy
      simp only [add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_insert, Finset.mem_singleton,
        true_or, or_true, ite_true]
      linarith [h' y hy])
  have h1 := key a' (by simp)
  have h2 := key a (by simp)
  have h3 := key b' (by simp)
  have h4 := key b (by simp)
  by_cases e1 : a' = a
  · subst e1
    left
    refine ⟨rfl, ?_⟩
    by_contra e
    simp [e] at h3
  · right
    by_cases e2 : a' = b'
    · subst e2
      refine ⟨?_, rfl⟩
      by_contra e
      simp [Ne.symm e1, e] at h2
    · exfalso
      simp only [ite_true, ite_eq_right e1, ite_eq_right e2] at h1
      split_ifs at h1 <;> norm_num at h1

/-- **Part (ii).** If `D` has two different columns, two readouts give the same softmax of the
capped logits on a nonempty open set of rows if and only if they are equal. -/
theorem softmax_cap_eq_iff (D D' : Matrix d n ℝ) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (hD : ∃ j k, (fun i => D i j) ≠ fun i => D i k) :
    (∀ y ∈ Ω, softmaxRow (fun j => capLogit ((y ᵥ* D') j))
        = softmaxRow (fun j => capLogit ((y ᵥ* D) j))) ↔ D' = D := by
  constructor
  · intro h
    have key := columns_of_softmax_cap_eq D D' hΩ hne h
    obtain ⟨k, l, hkl⟩ := hD
    have hj : ∀ j, (fun i => D' i j) = fun i => D i j := by
      intro j
      by_cases hjk : (fun i => D i j) = fun i => D i k
      · rcases key j l with h1 | h1
        · exact h1.1
        · exact absurd (hjk.symm.trans h1.1) hkl
      · rcases key j k with h1 | h1
        · exact h1.1
        · exact absurd h1.1 hjk
    ext i j
    exact congrFun (hj j) i
  · rintro rfl y -
    rfl

/-- **Part (iii).** If all columns of `D` are equal, the identity of part (ii) holds on a nonempty
open set of rows if and only if all columns of `D'` are equal. -/
theorem softmax_cap_eq_iff_of_columns_eq (D D' : Matrix d n ℝ) {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (hD : ∀ j k, (fun i => D i j) = fun i => D i k) :
    (∀ y ∈ Ω, softmaxRow (fun j => capLogit ((y ᵥ* D') j))
        = softmaxRow (fun j => capLogit ((y ᵥ* D) j))) ↔
      ∀ j k, (fun i => D' i j) = fun i => D' i k := by
  constructor
  · intro h j k
    rcases columns_of_softmax_cap_eq D D' hΩ hne h j k with h1 | h1
    · exact h1.1.trans ((hD j k).trans h1.2.symm)
    · exact h1.2
  · intro hD' y _
    rw [softmaxRow_eq_iff]
    intro j k
    simp only [vecMul]
    rw [hD' j k, hD j k]

end NanoRecord
