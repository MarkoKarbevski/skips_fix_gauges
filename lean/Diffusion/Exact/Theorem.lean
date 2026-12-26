import Diffusion.Exact.GenericScores
import Diffusion.Exact.GenericWeights
import Diffusion.Exact.Kernel
import SkipsLean.Lossless.Family

/-!
# Theorem 5 (Qwen-Image-2.1)

Paper, Section 5, Theorem 5: "Let the design of Qwen-Image-2.1 have `L/2` blocks, `H ≥ 2` heads,
[…]. For almost all weights its functional dimension, at all timesteps, is `Params - L/2 (H d_h² +
d_h/2 + d_hidden) - (d_text + d + d_in)`. At the released sizes `17,180,736` of `7,115,124,736` are
redundant."

* `ae_funDimOn_add_redundant_le`: the upper bound, from the reduction, for any set of inputs.
* `theorem5`: the functional dimension, for all inputs whose layouts lie in a set that contains a
  rich one and whose timesteps lie in a set that contains an interval.
* `inScope_released`: the released sizes are in the scope of the theorem.
-/

namespace Diffusion.Qwen21

namespace Design

open Matrix MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable (N : Design)

/-- The inputs with layouts in `𝓛` and timesteps in `J`, with the output read at a target token. -/
def Inputs (𝓛 : Set Layout) (J : Set ℝ) : Type :=
  {z : Input N // z.Λ ∈ 𝓛 ∧ z.t ∈ J ∧ z.Λ.kind z.r = .target}

/-! ### The upper bound -/

/-- The functional dimension is the rank of the Jacobian on some finite batch. -/
private theorem exists_batch_eq {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : P → X → Y) (p : P) :
    ∃ (n : ℕ) (x : Fin n → X), funDimOn F p = Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p).toLinearMap) :=
  Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (x : Fin n → X), r = Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p).toLinearMap)})
    ⟨_, 0, fun i => i.elim0, rfl⟩
    ⟨Module.finrank ℝ P, by rintro _ ⟨n, x, rfl⟩; exact LinearMap.finrank_range_le _⟩

/-- The weights with the fixed entries of the reduction and the values `β` at the other entries. -/
private noncomputable def glue (β : {e : N.Entry // fixed e = none} → ℝ) : N.Wts :=
  fun e => if h : fixed e = none then β ⟨e, h⟩ else (fixed e).getD 0

/-- They depend smoothly on `β`. -/
private theorem contDiff_glue : ContDiff ℝ 1 (glue N) := by
  refine contDiff_pi.2 fun e => ?_
  by_cases h : fixed e = none
  · simp only [glue, h, dite_true]
    exact contDiff_apply ℝ (fun _ => ℝ) _
  · simp only [glue, h, dite_false]
    exact contDiff_const

/-- Weights with the fixed entries have this form. -/
private theorem glue_eq {θ : N.Wts} (h : ∀ e v, fixed e = some v → θ e = v) :
    glue N (fun e => θ e) = θ := by
  funext e
  by_cases he : fixed e = none
  · simp [glue, he]
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 he
    simp [glue, hv, h e v hv]

/-- The entries that are not fixed: `Params` minus the redundant ones. -/
private theorem card_free (hN : N.InScope) :
    Fintype.card {e : N.Entry // fixed e = none} + N.redundant = N.params := by
  have hH : 0 < N.H := by have := hN.two_le_H; omega
  rw [← card_fixed hH hN.p_pos, ← card_entry N, Fintype.card_subtype, ← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ) fun e : N.Entry => fixed e = none]
  congr 2
  ext e
  simp [← Option.ne_none_iff_isSome]

/-- The output is analytic in the weights. -/
private theorem analytic_eval (hN : N.InScope) (z : Input N) :
    AnalyticOnNhd ℝ (fun θ : N.Wts => eval θ z) Set.univ :=
  analyticOnNhd_eval hN.ε_pos hN.εq_pos hN.act.analytic z

/-- **The upper bound of Theorem 5,** for any set of inputs: "no reduction that keeps the function
fixes more entries than `Params` minus the functional dimension". -/
theorem ae_funDimOn_add_redundant_le (hN : N.InScope) (Z : Set (Input N)) (μ : Measure N.Wts)
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimOn (fun (θ : N.Wts) (z : Z) => eval θ z) θ + N.redundant ≤ N.params := by
  -- the bound holds at every point `θ₀`
  refine Filter.Eventually.of_forall fun θ₀ => ?_
  have hH : 0 < N.H := by have := hN.two_le_H; omega
  set F : N.Wts → Z → Fin N.dOut → ℝ := fun θ z => eval θ z
  have hF : ∀ z, AnalyticOnNhd ℝ (fun θ => F θ z) Set.univ := fun z => analytic_eval N hN z
  suffices h : funDimOn F θ₀ ≤ Fintype.card {e : N.Entry // fixed e = none} by
    have := card_free N hN
    omega
  by_contra hlt
  push Not at hlt
  -- otherwise the functions of the reduced weights miss the function of almost every `θ` …
  have h1 : ∀ᵐ θ ∂μ, ∀ β ∈ (Set.univ : Set ({e : N.Entry // fixed e = none} → ℝ)),
      F (glue N β) ≠ F θ := by
    refine Skips.ae_forall_ne_of_locallyLipschitzOn μ F (fun β => F (glue N β)) Set.univ
      (fun z => ?_) ?_
    · have h2 : ContDiff ℝ 1 fun β => F (glue N β) z := (hF z).contDiff.comp (contDiff_glue N)
      exact h2.locallyLipschitz.locallyLipschitzOn
    · filter_upwards [ae_funDimOn_ge μ F hF θ₀] with θ hθ
      obtain ⟨n, x, hx⟩ := exists_batch_eq F θ
      refine ⟨n, x, contDiffAt_pi.2 fun i => (hF (x i) θ (Set.mem_univ θ)).contDiffAt, ?_⟩
      rw [← hx, Module.finrank_fintype_fun_eq_card]
      exact lt_of_lt_of_le hlt hθ
  -- … against the reduction
  obtain ⟨θ, h2, θ', h3, h4⟩ := (h1.and (ae_exists_reduced hH hN.p_pos μ)).exists
  refine h2 (fun e => θ' e) (Set.mem_univ _) ?_
  rw [glue_eq N h3]
  exact funext fun z => h4 z

/-! ### The lower bound -/

/-- **An interval** on which `τ` takes every value at most once, and not the value at `0`. -/
private theorem exists_interval {ι : Type*} [Nonempty ι] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) : ∃ a b, a < b ∧ Set.Ioo a b ⊆ Set.Ioo t₀ t₁
      ∧ Set.InjOn (timeEmb ω) (Set.Ioo a b) ∧ ∀ t ∈ Set.Ioo a b, timeEmb ω t ≠ timeEmb ω 0 := by
  obtain ⟨t₂, h02, h21, hinj⟩ := exists_injOn_timeEmb hω ht
  by_cases h : ∃ z ∈ Set.Ioo t₀ t₂, timeEmb ω z = timeEmb ω 0
  · -- at most one point `z` has the value at `0`: take the points behind it
    obtain ⟨z, hz, hz0⟩ := h
    have hsub : Set.Ioo z t₂ ⊆ Set.Ioo t₀ t₂ := Set.Ioo_subset_Ioo_left hz.1.le
    refine ⟨z, t₂, hz.2, hsub.trans (Set.Ioo_subset_Ioo_right h21), hinj.mono hsub,
      fun t ht' he => ?_⟩
    exact ht'.1.ne (hinj hz (hsub ht') (hz0.trans he.symm))
  · push Not at h
    exact ⟨t₀, t₂, h02, Set.Ioo_subset_Ioo_right h21, hinj, h⟩

/-- **A family of timesteps** in an interval that contains a given one. -/
private theorem exists_family {a b : ℝ} (hab : a < b) {τ : ℝ} (hτ : τ ∈ Set.Ioo a b) {n : ℕ}
    (hn : 0 < n) : ∃ t : Fin n → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Set.Ioo a b)
      ∧ t ⟨0, hn⟩ = τ := by
  -- infinitely many other points
  let f := ((Set.Ioo_infinite hab).sdiff (Set.finite_singleton τ)).natEmbedding
  have hf : ∀ k, (f k : ℝ) ∈ Set.Ioo a b ∧ (f k : ℝ) ≠ τ := fun k => (f k).2
  refine ⟨fun j => if (j : ℕ) = 0 then τ else f j, fun j j' h => ?_, fun j => ?_, by simp⟩
  · by_cases h1 : (j : ℕ) = 0 <;> by_cases h2 : (j' : ℕ) = 0
    · exact Fin.ext (h1.trans h2.symm)
    · simp only [h1, h2, ite_true, ite_false] at h
      exact absurd h.symm (hf j').2
    · simp only [h1, h2, ite_true, ite_false] at h
      exact absurd h (hf j).2
    · simp only [h1, h2, ite_false] at h
      exact Fin.ext (f.injective (Subtype.ext h))
  · by_cases h1 : (j : ℕ) = 0
    · simpa only [h1, ite_true] using hτ
    · simpa only [h1, ite_false] using (hf j).1

/-- **The properties of the pathway** of Lemma 9 hold for generic weights, at the timesteps for
which they hold for generic `A` and `B`, and for generic columns of `M_2` and `M_4`. -/
private theorem generically_rigid {T₀ T₁ : Set ℝ}
    (h₀ : Generically fun q : Matrix (Fin N.R ⊕ Fin N.R) (Fin N.d) ℝ × Matrix (Fin N.d) (Fin N.d) ℝ
      => PathRigid N.ω T₀ (noBias (Fin N.R) (Fin N.d) (Fin N.d))
        (noBias (Fin N.R) (Fin N.d) (Fin N.d) q))
    (h₁ : Generically fun q : (Matrix (Fin N.R ⊕ Fin N.R) (Fin N.d) ℝ
        × Matrix (Fin N.d) (Fin N.d) ℝ) × (Fin N.d → ℝ) =>
      SinhRigid N.ω T₁ (noBias (Fin N.R) (Fin N.d) (Fin N.d) q.1) q.2) :
    Generically fun θ : N.Wts => (LinearIndependent ℝ fun i => mM θ 0 i)
      ∧ PathRigid N.ω T₀ (noBias (Fin N.R) (Fin N.d) (Fin N.d))
        (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ))
      ∧ ∀ (k : Fin 5) (i : Fin N.d), SinhRigid N.ω T₁
        (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) ((mM θ k)ᵀ i) := by
  -- the matrices are linear functions of the weights, and they take all values
  have hM := comp_linear (generically_linearIndependent (k := Fin N.d) (E := Fin N.d → ℝ)
    (by rw [Module.finrank_fintype_fun_eq_card]))
    ({ toFun := fun θ i j => θ (.M 0 i j)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : N.Wts →ₗ[ℝ] (Fin N.d → Fin N.d → ℝ))
    (fun M => ⟨fun e => match e with
      | .M _ i j => M i j
      | _ => 0, rfl⟩)
  have hP := comp_linear h₀
    ({ toFun := fun θ => (mA θ, mB θ)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      N.Wts →ₗ[ℝ] Matrix (Fin N.R ⊕ Fin N.R) (Fin N.d) ℝ × Matrix (Fin N.d) (Fin N.d) ℝ)
    (fun q => ⟨fun e => match e with
      | .A r j => q.1 r j
      | .B i j => q.2 i j
      | _ => 0, rfl⟩)
  have hS : ∀ (k : Fin 5) (i : Fin N.d), Generically fun θ : N.Wts => SinhRigid N.ω T₁
      (noBias (Fin N.R) (Fin N.d) (Fin N.d) (mA θ, mB θ)) ((mM θ k)ᵀ i) := fun k i =>
    comp_linear h₁
      ({ toFun := fun θ => ((mA θ, mB θ), (mM θ k)ᵀ i)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : N.Wts →ₗ[ℝ] (Matrix (Fin N.R ⊕ Fin N.R) (Fin N.d) ℝ
          × Matrix (Fin N.d) (Fin N.d) ℝ) × (Fin N.d → ℝ))
      (fun q => ⟨fun e => match e with
        | .A r j => q.1.1 r j
        | .B i j => q.1.2 i j
        | .M _ i _ => q.2 i
        | _ => 0, rfl⟩)
  exact hM.and (hP.and (Generically.all fun k => Generically.all fun i => hS k i))

/-- **The lower bound at one point:** there are weights at which the functional dimension is at
least `Params` minus the redundant ones. -/
private theorem exists_le_funDimOn (hN : N.InScope) {𝓛 : Set Layout}
    (h𝓛 : ∃ Λ ∈ 𝓛, Nonempty (Rich Λ)) {J : Set ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hJ : Set.Ioo t₀ t₁ ⊆ J) (μ : Measure N.Wts) [μ.IsAddHaarMeasure] : ∃ θ' : N.Wts,
      N.params ≤ funDimOn (fun (θ : N.Wts) (z : Inputs N 𝓛 J) => eval θ z.1) θ' + N.redundant := by
  classical
  obtain ⟨Λ, hΛ, ⟨R⟩⟩ := h𝓛
  have hd := hN.le_d
  have : NeZero N.B := ⟨hN.B_pos.ne'⟩
  have : Nonempty (Fin N.R) := ⟨⟨0, hN.R_pos⟩⟩
  have : Nonempty (Fin N.d) := ⟨⟨0, by omega⟩⟩
  -- an interval of timesteps with different `τ`, and the timesteps of Lemma 9 in it
  obtain ⟨a, b, hab, hsub, hinj, hne⟩ := exists_interval hN.ω_pos ht
  obtain ⟨T₀, hT₀, -, hrigid⟩ := exists_times_pathway (m := Fin N.d) (k := Fin N.d) hN.ω_pos
    hN.ω_injective hab
  obtain ⟨T₁, hT₁, hsinh⟩ := exists_times_sinh (m := Fin N.d) (k := Fin N.d) hN.ω_pos
    hN.ω_injective hab
  -- each of them, and one more, lies in a family of `d - 1` timesteps
  obtain ⟨s, hs⟩ := Set.nonempty_Ioo.2 hab
  let K : Finset ℝ := insert s (T₀ ∪ T₁)
  have hK : ∀ τ ∈ K, τ ∈ Set.Ioo a b := by
    intro τ hτ
    simp only [K, Finset.mem_insert, Finset.mem_union] at hτ
    rcases hτ with rfl | h | h
    · exact hs
    · exact hT₀ (Finset.mem_coe.2 h)
    · exact hT₁ (Finset.mem_coe.2 h)
  have : Nonempty K := ⟨⟨s, Finset.mem_insert_self _ _⟩⟩
  have hn : 0 < N.d - 1 := by omega
  have : Nontrivial (Fin (N.d - 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  choose t htinj htI ht0 using fun τ : K => exists_family hab (hK τ τ.2) hn
  have hτ : ∀ k, Function.Injective fun j : Option (Fin (N.d - 1)) =>
      timeEmb N.ω (j.elim 0 (t k)) := by
    rintro k (_ | j) (_ | j') h
    · rfl
    · exact absurd h.symm (hne _ (htI k j'))
    · exact absurd h (hne _ (htI k j))
    · exact congrArg some (htinj k (hinj (htI k j) (htI k j') h))
  -- weights with all properties that hold for almost all of them
  have hgood : ∀ᵐ θ ∂μ, ∀ k, Good θ (t k) := (Generically.all fun k =>
    generically_good hN (by rw [Fintype.card_fin]; omega) (hτ k)).ae μ
  have hfree : ∀ᵐ θ ∂μ, ∀ k j, FreeAt θ Λ (t k j) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => ae_freeAt hN Λ (t k j) μ
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hθM, hθP, hθS⟩ :=
    ((hgood.and hfree).and ((generically_rigid N hrigid hsinh).ae μ)).exists
  -- enumerate the timesteps, and pass from free numbers to the network
  let e := Fintype.equivFin (K × Fin (N.d - 1))
  have hmem : ∀ τ ∈ T₀ ∪ T₁, ∃ k j, t k j = τ := fun τ h =>
    ⟨⟨τ, Finset.mem_insert_of_mem h⟩, ⟨0, hn⟩, ht0 _⟩
  obtain ⟨θ', hθ'⟩ := exists_finrank_flatOn_le hN.ε_pos hN.εq_pos hN.εt_pos hN.act.analytic
    (θ := θ) (Λ := Λ) (t := fun i => t (e.symm i).1 (e.symm i).2) (fun i => hθ2 _ _)
    (k := N.redundant) fun V hV => finrank_le_of_freeFlat hN R hθ1 (T₀ := T₀) (T₁ := T₁)
      (fun τ h => hmem τ (Finset.mem_union_left _ (Finset.mem_coe.1 h)))
      (fun τ h => hmem τ (Finset.mem_union_right _ (Finset.mem_coe.1 h)))
      hθM hθP (hθS 1) (hθS 3) V fun η hη k j => by
        have h1 := hV η hη (e (k, j))
        rwa [Equiv.symm_apply_apply] at h1
  refine ⟨θ', ?_⟩
  -- a direction that is flat for all inputs is flat for these inputs
  have h1 : flatOn (fun (θ : N.Wts) (z : Inputs N 𝓛 J) => eval θ z.1) θ'
      ≤ flatOn (fun (θ : N.Wts) (z : Fin (Fintype.card (K × Fin (N.d - 1))) × Tokens N Λ.n
        × {r : Fin Λ.n // Λ.kind r = .target}) =>
          eval θ (input Λ z.2.1 (t (e.symm z.1).1 (e.symm z.1).2) z.2.2)) θ' := by
    intro η hη
    rw [mem_flatOn] at hη ⊢
    exact fun z => hη ⟨input Λ z.2.1 (t (e.symm z.1).1 (e.symm z.1).2) z.2.2,
      hΛ, hJ (hsub (htI _ _)), z.2.2.2⟩
  have h2 := (Submodule.finrank_mono h1).trans hθ'
  -- count the parameters
  have h3 := funDimOn_add_finrank_flatOn
    (fun (θ : N.Wts) (z : Inputs N 𝓛 J) => eval θ z.1) θ'
    fun z => (analytic_eval N hN z.1 θ' (Set.mem_univ θ')).differentiableAt
  rw [Module.finrank_fintype_fun_eq_card, card_entry] at h3
  omega

/-- **Theorem 5 (Qwen-Image-2.1).** For almost all weights the functional dimension is `Params - L/2
(H d_h² + d_h/2 + d_hidden) - (d_text + d + d_in)`, for the inputs with layouts in a set that
contains a rich layout, and timesteps in a set that contains an interval. -/
theorem theorem5 (hN : N.InScope) {𝓛 : Set Layout} (h𝓛 : ∃ Λ ∈ 𝓛, Nonempty (Rich Λ)) {J : Set ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hJ : Set.Ioo t₀ t₁ ⊆ J) (μ : Measure N.Wts) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimOn (fun (θ : N.Wts) (z : Inputs N 𝓛 J) => eval θ z.1) θ + N.redundant
      = N.params := by
  obtain ⟨θ', hθ'⟩ := exists_le_funDimOn N hN h𝓛 ht hJ μ
  -- the functional dimension at almost every point is at least that at `θ'`
  filter_upwards [ae_funDimOn_ge μ (fun (θ : N.Wts) (z : Inputs N 𝓛 J) => eval θ z.1)
      (fun z => analytic_eval N hN z.1) θ',
    ae_funDimOn_add_redundant_le N hN {z | z.Λ ∈ 𝓛 ∧ z.t ∈ J ∧ z.Λ.kind z.r = .target} μ]
    with θ h1 h2
  exact le_antisymm h2 (hθ'.trans (Nat.add_le_add_right h1 _))

end Design

/-- The powers of `10000` with exponents at most zero lie between `0` and `π`. -/
private theorem rpow_mem {x : ℝ} (hx : x ≤ 0) :
    0 < (10000 : ℝ) ^ x ∧ (10000 : ℝ) ^ x < Real.pi := by
  have h1 : (10000 : ℝ) ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hx
  exact ⟨by positivity, by linarith [Real.pi_gt_three]⟩

/-- A power of `10000` determines its exponent. -/
private theorem rpow_inj {x y : ℝ} (h : (10000 : ℝ) ^ x = (10000 : ℝ) ^ y) : x = y :=
  (Real.rpow_right_inj (by norm_num) (by norm_num)).1 h

/-- The frequencies of the released sizes lie between `0` and `π`. -/
private theorem released_freq (j : Fin released.p) :
    0 < released.freq j ∧ released.freq j < Real.pi := by
  show 0 < (if (j : ℕ) < 8 then (10000 : ℝ) ^ (-((j : ℕ) : ℝ) / 8)
    else if (j : ℕ) < 36 then (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 8) / 28)
    else (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 36) / 28)) ∧ (if (j : ℕ) < 8 then _
    else if (j : ℕ) < 36 then _ else _) < Real.pi
  have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  split_ifs with h1 h2
  · exact rpow_mem (by linarith)
  · have h3 : (8 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast not_lt.1 h1
    exact rpow_mem (by linarith)
  · have h3 : (36 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast not_lt.1 h2
    exact rpow_mem (by linarith)

/-- **The released sizes are in the scope of Theorem 5.** -/
theorem inScope_released : released.InScope := by
  refine
    { B_pos := by norm_num [released]
      two_le_H := by norm_num [released]
      p_pos := by norm_num [released]
      le_d := by norm_num [Design.d, released]
      d_le_text := by norm_num [Design.d, released]
      two_le_dIn := by norm_num [released]
      three_le_dOut := by norm_num [released]
      three_le_hid := by norm_num [released]
      R_pos := by norm_num [released]
      ω_pos := fun i => ?_
      ω_injective := fun i i' h => ?_
      ε_pos := by norm_num [released]
      εq_pos := by norm_num [released]
      εt_pos := by norm_num [released]
      act := geluLike_tanhGelu
      freq_pos := fun j => (released_freq j).1
      freq_lt := fun j => (released_freq j).2
      freq_ne := fun j j' hj hax h => hj ?_ }
  · -- the frequencies of the timestep pathway are positive …
    show 0 < 1000 * (10000 : ℝ) ^ (-((i : ℕ) : ℝ) / 128)
    positivity
  · -- … and different
    have h1 : 1000 * (10000 : ℝ) ^ (-((i : ℕ) : ℝ) / 128)
        = 1000 * (10000 : ℝ) ^ (-((i' : ℕ) : ℝ) / 128) := h
    have h2 := rpow_inj (mul_left_cancel₀ (by norm_num) h1)
    have h3 : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  · -- two planes of one axis lie in the same range, and there the exponents are different
    change (if (j : ℕ) < 8 then (0 : Fin 3) else if (j : ℕ) < 36 then 1 else 2)
      = (if (j' : ℕ) < 8 then (0 : Fin 3) else if (j' : ℕ) < 36 then 1 else 2) at hax
    change (if (j : ℕ) < 8 then (10000 : ℝ) ^ (-((j : ℕ) : ℝ) / 8)
        else if (j : ℕ) < 36 then (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 8) / 28)
        else (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 36) / 28))
      = (if (j' : ℕ) < 8 then (10000 : ℝ) ^ (-((j' : ℕ) : ℝ) / 8)
        else if (j' : ℕ) < 36 then (10000 : ℝ) ^ (-(((j' : ℕ) : ℝ) - 8) / 28)
        else (10000 : ℝ) ^ (-(((j' : ℕ) : ℝ) - 36) / 28)) at h
    have h3 : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := by
      split_ifs at hax h
      all_goals first
        | exact absurd hax (by decide)
        | linarith [rpow_inj h]
    exact Fin.ext (by exact_mod_cast h3)

end Diffusion.Qwen21
