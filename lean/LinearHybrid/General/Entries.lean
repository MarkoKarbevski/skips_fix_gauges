import HyperLatent.Networks.Families

/-!
# Entries with fixed values

Paper, Proposition 2: "For almost all weights, (i) can make the first tap of every channel equal to
`1`, […]. Together they fix as many entries as the last row of Table 1 says", and Appendix C: "The
maps of this paper can be applied together, and they fix as many entries as the theorems call
redundant."

* `Entries E`: a finite family of entries of the weights `E`, each with a value. An entry is a
  coordinate of the weights, as a linear map to `ℝ`.
* `Entries.Fixed`: the weights have these values at these entries. `Entries.count`: the number of
  the entries. `Entries.Distinct`: the entries are linearly independent, so they are different
  entries.
* `Entries.Distinct.finrank_add_count`: the weights with these fixed values are then described by
  `Params - count` numbers.
* `Entries.none`, `Entries.prod`, `Entries.pi`, `Entries.net`, `Entries.row`, `Entries.mat`: entries
  of the parts of the weights, of a row, and of a matrix.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **Entries of the weights `E` with values:** the entry `i` is the number `entry i θ` of the
weights `θ`, and its value is `value i`. -/
structure Entries (E : Type) [AddCommGroup E] [Module ℝ E] where
  I : Type
  [fintypeI : Fintype I]
  entry : I → E →ₗ[ℝ] ℝ
  value : I → ℝ

attribute [instance] Entries.fintypeI

namespace Entries

section Defs

variable {E : Type} [AddCommGroup E] [Module ℝ E] (F : Entries E)

/-- **The entries of the weights `θ` have the fixed values.** -/
def Fixed (θ : E) : Prop := ∀ i, F.entry i θ = F.value i

/-- **The number of the entries.** -/
def count : ℕ := Fintype.card F.I

/-- **The entries are linearly independent.** So no entry is counted twice. -/
def Distinct : Prop := LinearIndependent ℝ F.entry

/-- **The other entries:** the weights with zeros at the entries form a space of dimension
`Params - count`, so the weights with the fixed values are described by `Params - count` numbers. -/
theorem Distinct.finrank_add_count [FiniteDimensional ℝ E] {F : Entries E} (h : F.Distinct) :
    Module.finrank ℝ (⨅ i, LinearMap.ker (F.entry i) : Submodule ℝ E) + F.count
      = Module.finrank ℝ E := by
  classical
  -- the intersection of the kernels is the kernel of `θ ↦ (entry i θ)_i`, which is surjective
  let l : E →ₗ[ℝ] F.I → ℝ := LinearMap.pi F.entry
  have h1 : LinearMap.ker l = ⨅ i, LinearMap.ker (F.entry i) := LinearMap.ker_pi F.entry
  have h2 : LinearMap.range l = ⊤ := by
    by_contra h0
    -- otherwise a functional that is not zero vanishes on the range
    obtain ⟨φ, hφ, h3⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h0)
    refine hφ ?_
    -- it is a relation between the entries
    have h4 : ∀ x : F.I → ℝ, φ x = ∑ i, x i * φ (Pi.single i 1) := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have h5 : ∑ i, φ (Pi.single i 1) • F.entry i = 0 := LinearMap.ext fun θ => by
      have h6 : φ (l θ) = 0 := h3 ⟨θ, rfl⟩
      rw [h4] at h6
      rw [LinearMap.sum_apply, LinearMap.zero_apply, ← h6]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h7 := Fintype.linearIndependent_iff.1 h _ h5
    refine LinearMap.ext fun x => ?_
    rw [h4, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [h7 i, mul_zero]
  have h3 := LinearMap.finrank_range_add_finrank_ker l
  rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, h1] at h3
  rw [count, add_comm]
  exact h3

end Defs

/-! ### The entries of the parts of the weights -/

section Parts

variable {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- No entries. -/
def none : Entries E where
  I := Empty
  entry := Empty.elim
  value := Empty.elim

theorem fixed_none (θ : E) : (none : Entries E).Fixed θ := fun i => i.elim

theorem count_none : (none : Entries E).count = 0 := Fintype.card_empty

theorem distinct_none : (none : Entries E).Distinct := by
  have : IsEmpty (none : Entries E).I := inferInstanceAs (IsEmpty Empty)
  exact linearIndependent_empty_type

/-- **The entries of the two parts of a pair.** -/
def prod (F : Entries E) (F' : Entries E') : Entries (E × E') where
  I := F.I ⊕ F'.I
  entry := Sum.elim (fun i => F.entry i ∘ₗ LinearMap.fst ℝ E E')
    fun i => F'.entry i ∘ₗ LinearMap.snd ℝ E E'
  value := Sum.elim F.value F'.value

theorem fixed_prod {F : Entries E} {F' : Entries E'} {θ : E × E'} :
    (F.prod F').Fixed θ ↔ F.Fixed θ.1 ∧ F'.Fixed θ.2 :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, fun h i => by
    rcases i with i | i
    · exact h.1 i
    · exact h.2 i⟩

theorem count_prod (F : Entries E) (F' : Entries E') :
    (F.prod F').count = F.count + F'.count := Fintype.card_sum

theorem distinct_prod {F : Entries E} {F' : Entries E'} (h : F.Distinct) (h' : F'.Distinct) :
    (F.prod F').Distinct := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h1 : ∀ θ : E × E',
      ∑ i, g (.inl i) * F.entry i θ.1 + ∑ i, g (.inr i) * F'.entry i θ.2 = 0 := by
    intro θ
    have h2 := LinearMap.congr_fun hg θ
    rw [LinearMap.sum_apply] at h2
    exact (Fintype.sum_sum_type _).symm.trans h2
  have h3 := Fintype.linearIndependent_iff.1 h (fun i => g (.inl i)) (LinearMap.ext fun x => by
    have h4 := h1 (x, 0)
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero] at h4
    rw [LinearMap.sum_apply]
    exact h4)
  have h5 := Fintype.linearIndependent_iff.1 h' (fun i => g (.inr i)) (LinearMap.ext fun x => by
    have h4 := h1 (0, x)
    simp only [map_zero, mul_zero, Finset.sum_const_zero, zero_add] at h4
    rw [LinearMap.sum_apply]
    exact h4)
  rintro (i | i)
  · exact h3 i
  · exact h5 i

/-- **The entries of the parts of a finite family.** -/
def pi {ι : Type} [Fintype ι] {E : ι → Type} [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)]
    (F : ∀ k, Entries (E k)) : Entries (∀ k, E k) where
  I := Σ k, (F k).I
  entry x := (F x.1).entry x.2 ∘ₗ LinearMap.proj x.1
  value x := (F x.1).value x.2

section Pi

variable {ι : Type} [Fintype ι] {E : ι → Type} [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)]
  {F : ∀ k, Entries (E k)}

theorem fixed_pi {θ : ∀ k, E k} : (pi F).Fixed θ ↔ ∀ k, (F k).Fixed (θ k) :=
  ⟨fun h k i => h ⟨k, i⟩, fun h x => h x.1 x.2⟩

theorem count_pi (F : ∀ k, Entries (E k)) : (pi F).count = ∑ k, (F k).count := Fintype.card_sigma

theorem distinct_pi (h : ∀ k, (F k).Distinct) : (pi F).Distinct := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  rintro ⟨k, i⟩
  refine Fintype.linearIndependent_iff.1 (h k) (fun i => g ⟨k, i⟩) (LinearMap.ext fun x => ?_) i
  have h1 := LinearMap.congr_fun hg (Pi.single k x)
  rw [LinearMap.sum_apply] at h1
  have h2 : ∑ k', ∑ j, g ⟨k', j⟩ * (F k').entry j (Pi.single k x k') = 0 :=
    (Fintype.sum_sigma fun y : Σ k, (F k).I =>
      g y * (F y.1).entry y.2 (Pi.single k x y.1)).symm.trans h1
  rw [Finset.sum_eq_single k] at h2
  · rw [LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
    show g ⟨k, j⟩ * (F k).entry j x = g ⟨k, j⟩ * (F k).entry j (Pi.single k x k)
    rw [Pi.single_eq_same]
  · intro k' _ hk
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne hk, map_zero, mul_zero]
  · exact fun hk => absurd (Finset.mem_univ k) hk

end Pi

end Parts

/-! ### The entries of rows and matrices -/

section Places

variable {I m n : Type} [Fintype I]

/-- **Some entries of a row,** at the places `p`. -/
def row (p : I → n) (value : I → ℝ) : Entries (n → ℝ) where
  I := I
  entry i := LinearMap.proj (p i)
  value := value

theorem fixed_row {p : I → n} {value : I → ℝ} {x : n → ℝ} :
    (row p value).Fixed x ↔ ∀ i, x (p i) = value i := Iff.rfl

theorem count_row (p : I → n) (value : I → ℝ) : (row p value).count = Fintype.card I := rfl

theorem distinct_row {p : I → n} (hp : Function.Injective p) (value : I → ℝ) :
    (row p value).Distinct := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have h1 := LinearMap.congr_fun hg (Pi.single (p i) 1)
  rw [LinearMap.sum_apply, Finset.sum_eq_single i] at h1
  · have h2 : g i * (Pi.single (p i) 1 : n → ℝ) (p i) = 0 := h1
    rwa [Pi.single_eq_same, mul_one] at h2
  · intro j _ hj
    show g j * (Pi.single (p i) 1 : n → ℝ) (p j) = 0
    rw [Pi.single_eq_of_ne fun h => hj (hp h), mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- **Some entries of a matrix,** at the places `p`. -/
def mat (p : I → m × n) (value : I → ℝ) : Entries (Matrix m n ℝ) where
  I := I
  entry i := Matrix.entryLinearMap ℝ ℝ (p i).1 (p i).2
  value := value

theorem fixed_mat {p : I → m × n} {value : I → ℝ} {W : Matrix m n ℝ} :
    (mat p value).Fixed W ↔ ∀ i, W (p i).1 (p i).2 = value i := Iff.rfl

theorem count_mat (p : I → m × n) (value : I → ℝ) : (mat p value).count = Fintype.card I := rfl

theorem distinct_mat {p : I → m × n} (hp : Function.Injective p) (value : I → ℝ) :
    (mat p value).Distinct := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have h1 := LinearMap.congr_fun hg (Matrix.of fun a b => if (a, b) = p i then 1 else 0)
  rw [LinearMap.sum_apply, Finset.sum_eq_single i] at h1
  · have h2 : g i * (if ((p i).1, (p i).2) = p i then (1 : ℝ) else 0) = 0 := h1
    rwa [ite_eq_left rfl, mul_one] at h2
  · intro j _ hj
    show g j * (if ((p j).1, (p j).2) = p i then (1 : ℝ) else 0) = 0
    rw [ite_eq_right fun h => hj (hp h), mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

end Places

/-! ### The entries of a network -/

section Net

variable {d dIn dOut Mid : Type} [Fintype d] [Fintype dIn] [Fintype dOut] [NormedAddCommGroup Mid]
  [NormedSpace ℝ Mid]

/-- **The entries of the weights of a network:** those of the embedding, of the weights between it
and the readout, and of the readout. -/
noncomputable def net (F₁ : Entries (Matrix dIn d ℝ)) (F₂ : Entries Mid)
    (F₃ : Entries (Matrix d dOut ℝ)) : Entries (NetParams d dIn dOut Mid) :=
  F₁.prod (F₂.prod F₃)

variable {F₁ : Entries (Matrix dIn d ℝ)} {F₂ : Entries Mid} {F₃ : Entries (Matrix d dOut ℝ)}

theorem fixed_net {θ : NetParams d dIn dOut Mid} :
    (net F₁ F₂ F₃).Fixed θ ↔ F₁.Fixed θ.1 ∧ F₂.Fixed θ.2.1 ∧ F₃.Fixed θ.2.2 :=
  fixed_prod.trans (and_congr_right fun _ => fixed_prod)

theorem count_net (F₁ : Entries (Matrix dIn d ℝ)) (F₂ : Entries Mid)
    (F₃ : Entries (Matrix d dOut ℝ)) :
    (net F₁ F₂ F₃).count = F₁.count + (F₂.count + F₃.count) :=
  (count_prod _ _).trans (congrArg _ (count_prod _ _))

theorem distinct_net (h₁ : F₁.Distinct) (h₂ : F₂.Distinct) (h₃ : F₃.Distinct) :
    (net F₁ F₂ F₃).Distinct := distinct_prod h₁ (distinct_prod h₂ h₃)

end Net

end Entries

end LinearHybrid
