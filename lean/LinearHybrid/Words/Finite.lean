import LinearHybrid.General.FreeNumbers

/-!
# From finitely many words to functions of a word

Paper, proof of Theorem 10, "From words to functions": "Let a direction be flat on all sequences of
a finite set of words, and let `η` be its component after the table. […] `η` determines the motion
of `h_1` on every sequence, and hence the motions of the word vectors. So the space of the flat
directions has the dimension of the space of their components `η`. This space can only shrink when
words are added. Take a finite set of words for which its dimension is the smallest. Then adding
words does not change it. So every `η` in it determines a motion `δ(e, ς)` of every word, and
together with these motions it is flat on all sequences of words. A vocabulary that is large enough
can contain this finite set."

Here the words are the points of any set `X`, their motions lie in a space `D`, the components `η`
in a space `M`, and the equation of a flat direction on the sequence `c` is linear, `A c (δ, η) = 0`
with the motions `δ` of the words of `c`.
-/

namespace LinearHybrid

/-- **From words to functions.** Suppose that on a sequence with one repeated word `x` only the
motion `0` of this word is flat with `η = 0`, and that all `η` that are flat on all sequences,
together with some motion `δ(x)` of every word, lie in `N`. Then every vocabulary that is large
enough can be filled with words of `X` such that the flat directions on all sequences of this
vocabulary form a space of at most the dimension of `N`. -/
theorem exists_words_finrank_le {T X D M Y : Type*} [Fintype T] [Nonempty T] [Nonempty X]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D] [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup Y] [Module ℝ Y]
    (A : (T → X) → ((T → D) × M) →ₗ[ℝ] Y)
    (hA : ∀ (x : X) (δ : D), A (fun _ => x) (fun _ => δ, 0) = 0 → δ = 0) {N : Submodule ℝ M}
    (hN : ∀ (δ : X → D) (η : M), (∀ c : T → X, A c (fun t => δ (c t), η) = 0) → η ∈ N) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V → ∃ w : V → X,
      ∀ P : Submodule ℝ ((V → D) × M),
        (∀ p ∈ P, ∀ c : T → V, A (fun t => w (c t)) (fun t => p.1 (c t), p.2) = 0) →
          Module.finrank ℝ P ≤ Module.finrank ℝ N := by
  classical
  obtain ⟨t₀⟩ := id ‹Nonempty T›
  obtain ⟨x₀⟩ := id ‹Nonempty X›
  -- the motion of a word is determined by `η`
  have huniq : ∀ (x : X) (δ δ' : D) (η : M), A (fun _ => x) (fun _ => δ, η) = 0 →
      A (fun _ => x) (fun _ => δ', η) = 0 → δ = δ' := by
    intro x δ δ' η h h'
    refine sub_eq_zero.1 (hA x _ ?_)
    have h1 : ((fun _ => δ - δ', 0) : (T → D) × M) = (fun _ => δ, η) - (fun _ => δ', η) :=
      Prod.ext rfl (sub_self η).symm
    rw [h1, map_sub, h, h', sub_self]
  -- the `η` that are flat on a sequence `c`, with motions that are flat on its repeated words
  let Λ : (T → X) → ((T → D) × M) →ₗ[ℝ] (T → Y) × Y := fun c =>
    { toFun := fun p => (fun t => A (fun _ => c t) (fun _ => p.1 t, p.2), A c p)
      map_add' := fun p q => Prod.ext (funext fun t => by
        show A _ (fun _ => p.1 t + q.1 t, p.2 + q.2) = A _ (fun _ => p.1 t, p.2)
          + A _ (fun _ => q.1 t, q.2)
        rw [← map_add]
        rfl) (map_add _ _ _)
      map_smul' := fun a p => Prod.ext (funext fun t => by
        show A _ (fun _ => a • p.1 t, a • p.2) = a • A _ (fun _ => p.1 t, p.2)
        rw [← map_smul]
        rfl) (map_smul _ _ _) }
  let S : (T → X) → Submodule ℝ M := fun c =>
    (LinearMap.ker (Λ c)).map (LinearMap.snd ℝ (T → D) M)
  have hS : ∀ c η, η ∈ S c ↔ ∃ δ : T → D, (∀ t, A (fun _ => c t) (fun _ => δ t, η) = 0)
      ∧ A c (δ, η) = 0 := by
    intro c η
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : Λ c p = 0 := hp
      exact ⟨p.1, fun t => congrFun (congrArg Prod.fst h1) t, congrArg Prod.snd h1⟩
    · rintro ⟨δ, h1, h2⟩
      exact ⟨(δ, η), LinearMap.mem_ker.2 (Prod.ext (funext h1) h2), rfl⟩
  -- what is flat on all sequences comes from a motion of every word
  have hinf : ⨅ c, S c ≤ N := by
    intro η hη
    have h1 : ∀ x, ∃ δ : D, A (fun _ => x) (fun _ => δ, η) = 0 := by
      intro x
      obtain ⟨δ, h2, -⟩ := (hS _ _).1 ((Submodule.mem_iInf _).1 hη fun _ => x)
      exact ⟨δ t₀, h2 t₀⟩
    choose δ hδ using h1
    refine hN δ η fun c => ?_
    obtain ⟨δ', h2, h3⟩ := (hS _ _).1 ((Submodule.mem_iInf _).1 hη c)
    have h4 : δ' = fun t => δ (c t) := funext fun t => huniq _ _ _ η (h2 t) (hδ (c t))
    rwa [h4] at h3
  -- finitely many sequences are enough
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq S
  refine ⟨Fintype.card (s × T), fun V _ hV => ?_⟩
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hV
  let w : V → X := Function.extend ι (fun i => (i.1 : T → X) i.2) fun _ => x₀
  have hw : ∀ i, w (ι i) = (i.1 : T → X) i.2 := fun i => ι.injective.extend_apply _ _ i
  refine ⟨w, fun P hP => ?_⟩
  -- a flat direction is given by its component `η`, which lies in `N`
  let l : P →ₗ[ℝ] N := LinearMap.codRestrict N ((LinearMap.snd ℝ (V → D) M) ∘ₗ P.subtype)
    fun p => hinf (by
      rw [← hs]
      refine (Submodule.mem_iInf _).2 fun c => (Submodule.mem_iInf _).2 fun hc => (hS _ _).2
        ⟨fun t => (p : (V → D) × M).1 (ι (⟨c, hc⟩, t)), fun t => ?_, ?_⟩
      · have h1 := hP p p.2 fun _ => ι (⟨c, hc⟩, t)
        simp only [hw] at h1
        exact h1
      · have h1 := hP p p.2 fun t => ι (⟨c, hc⟩, t)
        simp only [hw] at h1
        exact h1)
  refine LinearMap.finrank_le_finrank_of_injective (f := l) ((injective_iff_map_eq_zero l).2
    fun p hp => ?_)
  have h1 : (p : (V → D) × M).2 = 0 := congrArg Subtype.val hp
  refine Subtype.ext (Prod.ext (funext fun v => hA (w v) _ ?_) h1)
  have h2 := hP p p.2 fun _ => v
  rwa [h1] at h2

end LinearHybrid
