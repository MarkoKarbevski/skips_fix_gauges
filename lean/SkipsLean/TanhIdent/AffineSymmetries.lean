import SkipsLean.TanhIdent.Independent
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The affine symmetries of `tanh`

V. Vlačić and H. Bölcskei, *Affine Symmetries and Neural Network Identifiability* (arXiv
2006.11727v2), define irreducible networks for any nonlinearity through its affine symmetries
(their Definitions 1 and 16; Definition 8 is the informal version), and state for `tanh`:

* Lemma 2, from H. J. Sussmann, *Uniqueness of the weights for minimal feedforward nets with a
  given input-output map*, Neural Networks 5 (1992), Lemma 1: the only affine symmetries of `tanh`
  with nonzero `α_s` and `β_s` are `α tanh(β t + γ) - α tanh(β t + γ) = 0` and `α tanh(β t + γ) + α
  tanh(-β t - γ) = 0` (`isAffineSymmetry_tanh`);
* Lemma 1: a network is irreducible with respect to `tanh` if and only if no two different nodes
  have the same parents and incoming weights and biases that agree up to one sign
  (`irreducible_iff`). So `TanhNet.Irreducible` is their notion.
-/

namespace Skips

/-- **An affine symmetry of `σ`** (their Definition 1): `∑_s α_s σ(β_s t + γ_s) = ζ` for all real
`t`, and the functions `σ(β_s · + γ_s)` with `s` in a proper subset are linearly independent, as a
family, together with `1`. In that paper the index set is not empty; here this is asked where the
notion is used. -/
structure IsAffineSymmetry (σ : ℝ → ℝ) {S : Type*} [Fintype S] (ζ : ℝ) (α β γ : S → ℝ) : Prop where
  sum_eq : ∀ t, ∑ s, α s * σ (β s * t + γ s) = ζ
  minimal : ∀ T : Finset S, T ≠ Finset.univ → ∀ (c : ℝ) (lam : S → ℝ),
    (∀ t, ∑ s ∈ T, lam s * σ (β s * t + γ s) + c = 0) → c = 0 ∧ ∀ s ∈ T, lam s = 0

/-- Helper: `tanh (s x) = s tanh x` for a sign `s`. -/
private theorem tanh_sign_mul_ind {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    Real.tanh (s * x) = s * Real.tanh x := by
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]

/-- Helper: `β t + γ` with `β ≠ 0` takes every real value. -/
private theorem exists_mul_add_eq_ind {β : ℝ} (hβ : β ≠ 0) (γ x : ℝ) : ∃ t, β * t + γ = x :=
  ⟨(x - γ) / β, by field_simp; ring⟩

/-- Helper: `tanh 1 ≠ 0`. -/
private theorem tanh_one_ne_zero_ind : Real.tanh 1 ≠ 0 := fun h =>
  one_ne_zero (Real.tanh_injective (h.trans Real.tanh_zero.symm))

/-- Helper: `tanh (β t + γ)` with `β ≠ 0` and `1` are linearly independent. -/
private theorem eq_zero_of_mul_tanh_ind {β : ℝ} (hβ : β ≠ 0) {γ a c : ℝ}
    (h : ∀ t, a * Real.tanh (β * t + γ) + c = 0) : c = 0 ∧ a = 0 := by
  obtain ⟨t₀, h₀⟩ := exists_mul_add_eq_ind hβ γ 0
  obtain ⟨t₁, h₁⟩ := exists_mul_add_eq_ind hβ γ 1
  have hc : c = 0 := by simpa [h₀] using h t₀
  have h2 := h t₁
  rw [h₁, hc, add_zero] at h2
  exact ⟨hc, (mul_eq_zero.1 h2).resolve_right tanh_one_ne_zero_ind⟩

/-- Helper: if finitely many functions `tanh (β_s t + γ_s)` with `β_s ≠ 0` and `1` are linearly
dependent, then two of the vectors `(β_s, γ_s)` agree up to one sign. -/
private theorem exists_pair_ind {S : Type} [Fintype S] [Nonempty S] {ζ : ℝ} {α β γ : S → ℝ}
    (hα : ∀ s, α s ≠ 0) (hβ : ∀ s, β s ≠ 0)
    (h : ∀ t, ∑ s, α s * Real.tanh (β s * t + γ s) = ζ) :
    ∃ s₁ s₂, s₁ ≠ s₂ ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ β s₁ = s * β s₂ ∧ γ s₁ = s * γ s₂ := by
  by_contra! hno
  -- otherwise the network with one layer is irreducible
  let N : LineNet S := ⟨β, fun _ _ => 0, γ, fun _ => 0, fun _ _ h => absurd rfl h,
    fun u => Or.inl (hβ u), fun u₁ u₂ hne s hs h => hno u₁ u₂ hne s hs h.1 h.2.2⟩
  have hN : N.IsRealMap fun s t => Real.tanh (β s * t + γ s) := fun u t => by simp [N]
  obtain ⟨s⟩ := ‹Nonempty S›
  refine hα s (N.eq_zero_of_forall_real hN (a := 0) (c := -ζ) (lam := α) (fun t => ?_) s)
  rw [h t]
  ring

/-- **Sussmann's lemma:** an affine symmetry of `tanh` with nonzero `α_s` and `β_s` has two terms,
the same function with opposite coefficients, or `(β, γ)` and `(-β, -γ)` with equal coefficients,
and `ζ = 0`. -/
theorem isAffineSymmetry_tanh {S : Type} [Fintype S] [Nonempty S] {ζ : ℝ} {α β γ : S → ℝ}
    (hα : ∀ s, α s ≠ 0) (hβ : ∀ s, β s ≠ 0) (h : IsAffineSymmetry Real.tanh ζ α β γ) :
    ζ = 0 ∧ ∃ s₁ s₂, s₁ ≠ s₂ ∧ (∀ s, s = s₁ ∨ s = s₂) ∧
      ((α s₂ = -α s₁ ∧ β s₂ = β s₁ ∧ γ s₂ = γ s₁) ∨
        (α s₂ = α s₁ ∧ β s₂ = -β s₁ ∧ γ s₂ = -γ s₁)) := by
  classical
  obtain ⟨s₁, s₂, hne, s, hs, h1, h2⟩ := exists_pair_ind hα hβ h.sum_eq
  -- the two functions agree up to the sign `s`
  have h3 : ∀ t, Real.tanh (β s₁ * t + γ s₁) = s * Real.tanh (β s₂ * t + γ s₂) := fun t => by
    rw [← tanh_sign_mul_ind hs, h1, h2]
    ring_nf
  -- so there are no other terms
  have hT : ({s₁, s₂} : Finset S) = Finset.univ := by
    by_contra hT
    have h4 := (h.minimal _ hT 0 (fun x => if x = s₁ then 1 else -s) fun t => by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, h3]
      ring).2 s₁ (Finset.mem_insert_self _ _)
    rw [ite_eq_left rfl] at h4
    exact one_ne_zero h4
  have hsum := h.sum_eq
  simp only [← hT, Finset.sum_pair hne, h3] at hsum
  obtain ⟨h4, h5⟩ := eq_zero_of_mul_tanh_ind (hβ s₂) (γ := γ s₂) (a := α s₁ * s + α s₂) (c := -ζ)
    fun t => by rw [← hsum t]; ring
  refine ⟨neg_eq_zero.1 h4, s₁, s₂, hne, fun x => ?_, ?_⟩
  · have hx := Finset.mem_univ x
    rwa [← hT, Finset.mem_insert, Finset.mem_singleton] at hx
  · rcases hs with rfl | rfl
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

/-- Both kinds are affine symmetries of `tanh`. -/
theorem isAffineSymmetry_tanh_of_pair {S : Type} [Fintype S] {α β γ : S → ℝ}
    (hβ : ∀ s, β s ≠ 0) {s₁ s₂ : S} (hne : s₁ ≠ s₂) (hS : ∀ s, s = s₁ ∨ s = s₂)
    (h : (α s₂ = -α s₁ ∧ β s₂ = β s₁ ∧ γ s₂ = γ s₁) ∨
      (α s₂ = α s₁ ∧ β s₂ = -β s₁ ∧ γ s₂ = -γ s₁)) : IsAffineSymmetry Real.tanh 0 α β γ := by
  classical
  refine ⟨fun t => ?_, fun T hT c lam hlam => ?_⟩
  · have hT : (Finset.univ : Finset S) = {s₁, s₂} := by
      ext x
      simpa using hS x
    rw [hT, Finset.sum_pair hne]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2, h3]
      ring
    · rw [h1, h2, h3, show -β s₁ * t + -γ s₁ = -(β s₁ * t + γ s₁) by ring, Real.tanh_neg]
      ring
  · -- a proper subset is empty or has one element
    obtain ⟨x, hx⟩ : ∃ x, x ∉ T := by
      by_contra! hx
      exact hT (Finset.eq_univ_iff_forall.2 hx)
    rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨by simpa using hlam 0, fun s hs => absurd hs (Finset.notMem_empty s)⟩
    have hTy : T = {y} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hy, fun z hz => ?_⟩
      have h1 : z ≠ x := fun h => hx (h ▸ hz)
      have h2 : y ≠ x := fun h => hx (h ▸ hy)
      rcases hS x with rfl | rfl <;> rcases hS y with rfl | rfl <;> rcases hS z with rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2
    subst hTy
    simp only [Finset.sum_singleton] at hlam
    obtain ⟨h1, h2⟩ := eq_zero_of_mul_tanh_ind (hβ y) hlam
    exact ⟨h1, fun s hs => by rw [Finset.mem_singleton.1 hs, h2]⟩

namespace TanhNet

variable {I : Type} {D : ℕ} {U : Type} [Fintype I] [Fintype U]

/-- **Reducible with respect to `tanh`** (their Definition 16): the nodes of a nonempty set `A` have
the same parents, their vectors of incoming weights are `β_u κ` with nonzero numbers `β_u`, and
`(ζ, (α_u, β_u, θ_u)_{u ∈ A})` is an affine symmetry of `tanh` with nonzero `α_u`. The entries of
`κ` are `0` where there is no edge. -/
def ReducibleByAffineSymmetry (N : TanhNet I D U) : Prop :=
  ∃ A : Finset U, A.Nonempty ∧ ∃ (κIn : I → ℝ) (κ β : U → ℝ), (∀ u ∈ A, β u ≠ 0) ∧
    (∀ u ∈ A, ∀ i, N.ωIn u i = β u * κIn i) ∧ (∀ u ∈ A, ∀ v, N.ω u v = β u * κ v) ∧
      ∃ (ζ : ℝ) (α : U → ℝ), (∀ u ∈ A, α u ≠ 0) ∧
        IsAffineSymmetry Real.tanh ζ (fun u : A => α u) (fun u : A => β u) (fun u : A => N.θ u)

omit [Fintype I] [Fintype U] in
/-- **Their Lemma 1:** irreducible with respect to `tanh` in the sense of affine symmetries is the
condition on pairs of nodes. -/
theorem irreducible_iff (N : TanhNet I D U) : N.Irreducible ↔ ¬N.ReducibleByAffineSymmetry := by
  classical
  refine ⟨fun hN ⟨A, hA, κIn, κ, β, hβ, hIn, hω, ζ, α, hα, h⟩ => ?_, fun h u₁ u₂ hne s hs hu => ?_⟩
  · -- an affine symmetry on `A` gives two nodes that agree up to one sign
    have : Nonempty A := hA.to_subtype
    obtain ⟨-, s₁, s₂, hne, -, h1⟩ := isAffineSymmetry_tanh (fun s : A => hα s s.2)
      (fun s : A => hβ s s.2) h
    have hne' : (s₂ : U) ≠ s₁ := fun h => hne (Subtype.ext h.symm)
    have key : ∀ s : ℝ, β s₂ = s * β s₁ → (∀ i, N.ωIn s₂ i = s * N.ωIn s₁ i) ∧
        ∀ v, N.ω s₂ v = s * N.ω s₁ v := fun s hs =>
      ⟨fun i => by rw [hIn s₂ s₂.2, hIn s₁ s₁.2, hs, mul_assoc],
        fun v => by rw [hω s₂ s₂.2, hω s₁ s₁.2, hs, mul_assoc]⟩
    rcases h1 with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · obtain ⟨h4, h5⟩ := key 1 (by rw [one_mul]; exact h2)
      exact hN s₂ s₁ hne' 1 (Or.inl rfl) ⟨h4, h5, by rw [one_mul]; exact h3⟩
    · obtain ⟨h4, h5⟩ := key (-1) (by rw [neg_one_mul]; exact h2)
      exact hN s₂ s₁ hne' (-1) (Or.inr rfl) ⟨h4, h5, by rw [neg_one_mul]; exact h3⟩
  · -- two nodes that agree up to one sign are a set `A` with an affine symmetry
    obtain ⟨h1, h2, h3⟩ := hu
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hmem : ∀ u ∈ ({u₁, u₂} : Finset U), u = u₁ ∨ u = u₂ := fun u hu => by simpa using hu
    have hα : ∀ u, (if u = u₁ then -s else 1) ≠ 0 := fun u => by
      split_ifs
      exacts [neg_ne_zero.2 hs0, one_ne_zero]
    have hβ : ∀ u, (if u = u₁ then s else 1) ≠ 0 := fun u => by
      split_ifs
      exacts [hs0, one_ne_zero]
    refine h ⟨{u₁, u₂}, Finset.insert_nonempty _ _, N.ωIn u₂, N.ω u₂, fun u => if u = u₁ then s
      else 1, fun u _ => hβ u, fun u hu i => ?_, fun u hu v => ?_, 0,
      fun u => if u = u₁ then -s else 1, fun u _ => hα u, ?_⟩
    · rcases hmem u hu with rfl | rfl
      · simp only [ite_true, h1]
      · simp only [ite_eq_right hne.symm, one_mul]
    · rcases hmem u hu with rfl | rfl
      · simp only [ite_true, h2]
      · simp only [ite_eq_right hne.symm, one_mul]
    · refine isAffineSymmetry_tanh_of_pair (s₁ := ⟨u₂, by simp⟩) (s₂ := ⟨u₁, by simp⟩)
        (fun u => hβ u) (fun h => hne.symm (congrArg Subtype.val h))
        (fun u => ?_) ?_
      · exact (hmem u u.2).symm.imp Subtype.ext Subtype.ext
      · simp only [ite_eq_left, ite_eq_right hne.symm, h3]
        rcases hs with rfl | rfl
        · exact Or.inl ⟨rfl, rfl, one_mul _⟩
        · exact Or.inr ⟨neg_neg _, rfl, neg_one_mul _⟩

end TanhNet

end Skips
