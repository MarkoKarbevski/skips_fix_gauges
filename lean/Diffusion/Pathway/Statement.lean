import Diffusion.Pathway.Generic

/-!
# Lemma 9 as the paper states it

Paper, **Lemma 9** (The pathway): "For almost all `A`, `a`, `B` and `b`, and for almost all `A` and
`B` if there are no biases, the following holds on every interval."

`Pathway/Generic.lean` has the parts (i) to (iii) at finitely many timesteps of one interval, which
is what Theorems 4 and 5 use. Here they are for all intervals at once: intervals with rational ends
are enough, and there are countably many of them.

* `lemma9`: the parts (i), (ii) and (iii) with biases; `lemma9_noBias`: without biases.
* `lemma9_times`, `lemma9_times_noBias`: part (iv).
-/

namespace Diffusion

open Matrix MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {ι m k : Type*} [Fintype ι] [Fintype m] [Fintype k]

/-- The functions `1, φ_1, …, φ_{d_c}` of the timesteps in `T`; the index `none` stands for the
constant function. -/
noncomputable def oneAndPathway (ω : ι → ℝ) (q : PathWts ι m k) (T : Set ℝ) : Option k → T → ℝ :=
  fun l t => l.elim 1 (pathway ω q t)

/-- `PathRigid` contains (i): the functions `1, φ_1, …, φ_{d_c}` are linearly independent. -/
theorem PathRigid.linearIndependent {ω : ι → ℝ} {T : Set ℝ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] {j : V →ₗ[ℝ] PathWts ι m k} {q : PathWts ι m k} [Nonempty k]
    (h : PathRigid ω T j q) : LinearIndependent ℝ (oneAndPathway ω q T) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  obtain ⟨h1, h2⟩ := h.eq_zero (v := fun l => a (some l)) (r := a none) fun t ht => by
    have h3 := congrFun ha ⟨t, ht⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_option,
      oneAndPathway, Option.elim_none, Option.elim_some, mul_one] at h3
    rw [← h3, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  intro l
  cases l with
  | none => exact h2
  | some l => exact congrFun h1 l

/-- A property that holds for almost all `x` on every interval with rational ends, and passes to
larger intervals, holds for almost all `x` on every interval. -/
private theorem ae_all_intervals {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : X → Set ℝ → Prop} (hP : ∀ x (T T' : Set ℝ), T ⊆ T' → P x T → P x T')
    (h : ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ᵐ x ∂μ, P x (Set.Ioo t₀ t₁)) :
    ∀ᵐ x ∂μ, ∀ t₀ t₁ : ℝ, t₀ < t₁ → P x (Set.Ioo t₀ t₁) := by
  have h1 : ∀ᵐ x ∂μ, ∀ (a b : ℚ), (a : ℝ) < b → P x (Set.Ioo (a : ℝ) b) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : (a : ℝ) < b
    · filter_upwards [h a b hab] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun x h' => absurd h' hab
  filter_upwards [h1] with x hx t₀ t₁ ht
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn ht
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
  exact hP x _ _ (Set.Ioo_subset_Ioo ha.le hb'.le) (hx a b hb)

/-! ### The parts (i) to (iii) -/

section Lemma9

variable {ω : ι → ℝ}

/-- The parts (i) to (iii) for weights `j v` of the pathway, where `v` runs through a space `V`. -/
private theorem ae_of_times [Nonempty k] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [hV : BorelSpace V] (j : V →ₗ[ℝ] PathWts ι m k)
    (h₁ : ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∃ T₀ : Finset ℝ, (T₀ : Set ℝ) ⊆ Set.Ioo t₀ t₁ ∧
      Generically fun v => PathRigid ω T₀ j (j v))
    (h₂ : ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∃ T₀ : Finset ℝ, (T₀ : Set ℝ) ⊆ Set.Ioo t₀ t₁ ∧
      Generically fun q : V × (k → ℝ) => SinhRigid ω T₀ (j q.1) q.2)
    (μ : Measure V) [hμ : μ.IsAddHaarMeasure] (ν : Measure (k → ℝ)) [ν.IsAddHaarMeasure] :
    ∀ᵐ v ∂μ,
      (∀ t₀ t₁ : ℝ, t₀ < t₁ → LinearIndependent ℝ (oneAndPathway ω (j v) (Set.Ioo t₀ t₁)))
      ∧ (∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ (η : V) (X : Matrix k k ℝ) (x : k → ℝ),
          (∀ t ∈ Set.Ioo t₀ t₁, pathwayDir ω (j v) (j η) t = pathway ω (j v) t ᵥ* X + x) → η = 0)
      ∧ ∀ᵐ w ∂ν, ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ (v' : k → ℝ) (κ : ℝ),
          (∀ t ∈ Set.Ioo t₀ t₁, pathway ω (j v) t ⬝ᵥ v'
            = κ * Real.sinh (2 * (pathway ω (j v) t ⬝ᵥ w))) → κ = 0 ∧ v' = 0 := by
  have h1 : ∀ᵐ v ∂μ, ∀ t₀ t₁ : ℝ, t₀ < t₁ → PathRigid ω (Set.Ioo t₀ t₁) j (j v) := by
    have hmono : ∀ (v : V) (T T' : Set ℝ), T ⊆ T' → PathRigid ω T j (j v) →
        PathRigid ω T' j (j v) := fun v T T' hT h => PathRigid.mono hT h
    have hint : ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ᵐ v ∂μ, PathRigid ω (Set.Ioo t₀ t₁) j (j v) := by
      intro t₀ t₁ ht
      obtain ⟨T₀, hT₀, h⟩ := h₁ t₀ t₁ ht
      exact (h.ae μ).mono fun v hv => hmono v _ _ hT₀ hv
    exact ae_all_intervals (μ := μ) (P := fun v T => PathRigid ω T j (j v)) hmono hint
  have h2 : ∀ᵐ z ∂(μ.prod ν), ∀ t₀ t₁ : ℝ, t₀ < t₁ →
      SinhRigid ω (Set.Ioo t₀ t₁) (j z.1) z.2 := by
    have hmono : ∀ (z : V × (k → ℝ)) (T T' : Set ℝ), T ⊆ T' → SinhRigid ω T (j z.1) z.2 →
        SinhRigid ω T' (j z.1) z.2 := fun z T T' hT h => SinhRigid.mono hT h
    have hint : ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ᵐ z ∂(μ.prod ν),
        SinhRigid ω (Set.Ioo t₀ t₁) (j z.1) z.2 := by
      intro t₀ t₁ ht
      obtain ⟨T₀, hT₀, h⟩ := h₂ t₀ t₁ ht
      exact (h.ae (μ.prod ν)).mono fun z hz => hmono z _ _ hT₀ hz
    exact ae_all_intervals (μ := μ.prod ν) (P := fun z T => SinhRigid ω T (j z.1) z.2) hmono hint
  filter_upwards [h1, Measure.ae_ae_of_ae_prod h2] with v hv hv'
  refine ⟨fun t₀ t₁ ht => (hv t₀ t₁ ht).linearIndependent,
    fun t₀ t₁ ht η X x he => (hv t₀ t₁ ht η X x he).1, ?_⟩
  filter_upwards [hv'] with w hw t₀ t₁ ht v' κ he
  exact (hw t₀ t₁ ht v' κ he).symm

/-- The measurable sets of a space of matrices are the Borel sets of the topology of the norm. -/
private theorem borelSpace_matrix {a b : Type*} [Fintype a] [Fintype b] :
    @BorelSpace (Matrix a b ℝ) (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) _ := by
  have h : BorelSpace (a → b → ℝ) := Pi.borelSpace
  exact h

private theorem borelSpace_noBias : @BorelSpace (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ)
    (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) _ := by
  have h1 := borelSpace_matrix (a := ι ⊕ ι) (b := m)
  have h2 := borelSpace_matrix (a := m) (b := k)
  have : ProperSpace (Matrix m k ℝ) := FiniteDimensional.proper_real _
  exact Prod.borelSpace

private theorem borelSpace_pathWts : @BorelSpace (PathWts ι m k)
    (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) _ := by
  have h1 := borelSpace_matrix (a := ι ⊕ ι) (b := m)
  have h2 := borelSpace_matrix (a := m) (b := k)
  have : ProperSpace (Matrix m k ℝ) := FiniteDimensional.proper_real _
  have h3 : BorelSpace (Matrix (ι ⊕ ι) m ℝ × (m → ℝ)) := Prod.borelSpace
  have h4 : BorelSpace (Matrix m k ℝ × (k → ℝ)) := Prod.borelSpace
  exact Prod.borelSpace

variable [Nonempty ι] [Nonempty m] [Nonempty k]

/-- **Lemma 9 (The pathway), (i) to (iii), with biases.** "For almost all `A`, `a`, `B` and `b` […]
the following holds on every interval. (i) The functions `1, φ_1, …, φ_{d_c}` of `t` are linearly
independent. (ii) If `φ̇ = φ X + x` for all `t`, with a matrix `X` and a row `x`, along a direction
`(Ȧ, ȧ, Ḃ, ḃ)`, then this direction is zero. (iii) For almost all columns `w`: if `φ v = κ sinh(2 φ
w)` for all `t`, with a column `v` and a number `κ`, then `κ = 0` and `v = 0`." The weights are `q =
((A, a), (B, b))`, and `pathwayDir ω q η t` is the derivative `φ̇` at `t` along the direction `η`
(`fderiv_pathway`). -/
theorem lemma9 (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω) (μ : Measure (PathWts ι m k))
    [hμ : μ.IsAddHaarMeasure] (ν : Measure (k → ℝ)) [ν.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ,
      (∀ t₀ t₁ : ℝ, t₀ < t₁ → LinearIndependent ℝ (oneAndPathway ω q (Set.Ioo t₀ t₁)))
      ∧ (∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ (η : PathWts ι m k) (X : Matrix k k ℝ) (x : k → ℝ),
          (∀ t ∈ Set.Ioo t₀ t₁, pathwayDir ω q η t = pathway ω q t ᵥ* X + x) → η = 0)
      ∧ ∀ᵐ w ∂ν, ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ (v : k → ℝ) (κ : ℝ),
          (∀ t ∈ Set.Ioo t₀ t₁, pathway ω q t ⬝ᵥ v = κ * Real.sinh (2 * (pathway ω q t ⬝ᵥ w))) →
            κ = 0 ∧ v = 0 :=
  ae_of_times (V := PathWts ι m k) (hV := borelSpace_pathWts) LinearMap.id
    (fun _ _ ht => by
      obtain ⟨T₀, h1, h2, -⟩ := exists_times_pathway (m := m) (k := k) hω hinj ht
      exact ⟨T₀, h1, h2⟩)
    (fun _ _ ht => by
      obtain ⟨T₀, h1, h2, -⟩ := exists_times_sinh_both (m := m) (k := k) hω hinj ht
      exact ⟨T₀, h1, h2⟩) μ (hμ := hμ) ν

/-- **Lemma 9, (i) to (iii), without biases:** the same "for almost all `A` and `B` if there are no
biases". The weights of the pathway are `noBias ι m k (A, B)`, and the directions are `(Ȧ, Ḃ)`. -/
theorem lemma9_noBias (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω)
    (μ : Measure (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ)) [hμ : μ.IsAddHaarMeasure]
    (ν : Measure (k → ℝ)) [ν.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ,
      (∀ t₀ t₁ : ℝ, t₀ < t₁ →
        LinearIndependent ℝ (oneAndPathway ω (noBias ι m k q) (Set.Ioo t₀ t₁)))
      ∧ (∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ (η : Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) (X : Matrix k k ℝ)
          (x : k → ℝ), (∀ t ∈ Set.Ioo t₀ t₁, pathwayDir ω (noBias ι m k q) (noBias ι m k η) t
            = pathway ω (noBias ι m k q) t ᵥ* X + x) → η = 0)
      ∧ ∀ᵐ w ∂ν, ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ (v : k → ℝ) (κ : ℝ),
          (∀ t ∈ Set.Ioo t₀ t₁, pathway ω (noBias ι m k q) t ⬝ᵥ v
            = κ * Real.sinh (2 * (pathway ω (noBias ι m k q) t ⬝ᵥ w))) → κ = 0 ∧ v = 0 :=
  ae_of_times (V := Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) (hV := borelSpace_noBias) (noBias ι m k)
    (fun _ _ ht => by
      obtain ⟨T₀, h1, -, h2⟩ := exists_times_pathway (m := m) (k := k) hω hinj ht
      exact ⟨T₀, h1, h2⟩)
    (fun _ _ ht => by
      obtain ⟨T₀, h1, -, h2⟩ := exists_times_sinh_both (m := m) (k := k) hω hinj ht
      exact ⟨T₀, h1, h2⟩) μ (hμ := hμ) ν

end Lemma9

/-! ### Part (iv) -/

private theorem ae_of_generically {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [hV : BorelSpace V] {P : V → Prop}
    (h : Generically P) (μ : Measure V) [hμ : μ.IsAddHaarMeasure] : ∀ᵐ v ∂μ, P v := h.ae μ

/-- **Lemma 9 (iv), with biases:** "Let `τ` take pairwise different values at `t_1, …, t_S`, `S ≤
d_c`. For almost all `A`, `a`, `B` and `b`, and also without biases, the rows `φ(t_1), …, φ(t_S)`
are linearly independent." The frequencies are arbitrary. -/
theorem lemma9_times [Nonempty ι] [Nonempty m] (ω : ι → ℝ) {S : ℕ} (hS : S ≤ Fintype.card k)
    {t : Fin S → ℝ} (ht : Function.Injective fun j => timeEmb ω (t j))
    (μ : Measure (PathWts ι m k)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ, LinearIndependent ℝ fun j => pathway ω q (t j) :=
  ae_of_generically (hV := borelSpace_pathWts)
    (generically_linearIndependent_pathway ω hS ht) μ (hμ := hμ)

/-- **Lemma 9 (iv), without biases.** -/
theorem lemma9_times_noBias [Nonempty ι] [Nonempty m] (ω : ι → ℝ) {S : ℕ}
    (hS : S ≤ Fintype.card k) {t : Fin S → ℝ}
    (ht : Function.Injective fun j => timeEmb ω (t j))
    (μ : Measure (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ q ∂μ, LinearIndependent ℝ fun j => pathway ω (noBias ι m k q) (t j) :=
  ae_of_generically (hV := borelSpace_noBias)
    (generically_linearIndependent_noBias ω hS ht) μ (hμ := hμ)

end Diffusion
