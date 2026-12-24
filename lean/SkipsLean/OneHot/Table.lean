import SkipsLean.OneHot.Defs

/-!
# From free attention weights to a table with finitely many words

Paper (extended abstract): the appendix on language models, "Finitely many words" and "Free
attention weights", as a statement of linear algebra. A word is a point `u` of an open set `Ω` of a
space `X₀`. A context `h : T → X₀` of words gives linear conditions on a direction `p` of the
weights and on the directions `δ (h t)` of its words,

  `N(λ, h, y) p + M(λ, h, y) (δ ∘ h) = 0`,  `N = ∑_a λ^a N_a(h, y)`, `M = ∑_a λ^a M_a(h, y)`,

with free variables `y` (the attention weights of the first block), which in the network have the
values `y = w_λ(h)`. Every word alone gives the condition `N₀(u) p + M₀(u) (δ u) = 0`. The
conditions of one context determine the direction of the word at the token `t₁` from `p`:
`g(λ, h, y) δ(h t₁) = E(λ, h, y) p`.

If the conditions for all `h` and all `y` leave at most `r` dimensions of `p` (`freeSol`), then for
arbitrarily large `λ` there is a finite table of words whose contexts, with `y = w_λ(h)`, leave at
most `r` dimensions of `(p, δ)` (`tableSol`). The family `w_λ` has to be free on every finite set of
contexts with different words in which no two words occur together twice
(`OneHot/WordWeights.lean`).
-/

namespace Skips

open Filter
open scoped Topology

section Defs

variable {T X₀ Y W₀ P F F₀ : Type*}
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [Fintype T]

/-- `∑_a λ^a Φ_a(z)`. -/
noncomputable def laurentSum {Z E : Type*} [AddCommGroup E] [Module ℝ E] (S : Finset ℤ)
    (Φ : ℤ → Z → E) (lam : ℝ) (z : Z) : E :=
  ∑ a ∈ S, lam ^ a • Φ a z

/-- The directions `p` of the weights for which some directions `δ u` of the words `u ∈ Ω` satisfy
all conditions, with free variables `y ∈ W`. -/
def freeSol (S : Finset ℤ) (N : ℤ → (T → X₀) × Y → W₀ →L[ℝ] F)
    (M : ℤ → (T → X₀) × Y → (T → P) →L[ℝ] F) (N₀ : X₀ → W₀ →L[ℝ] F₀) (M₀ : X₀ → P →L[ℝ] F₀)
    (lam : ℝ) (Ω : Set X₀) (W : Set Y) : Submodule ℝ W₀ where
  carrier := {p | ∃ δ : X₀ → P, (∀ u ∈ Ω, N₀ u p + M₀ u (δ u) = 0) ∧
    ∀ h : T → X₀, (∀ t, h t ∈ Ω) → ∀ y ∈ W,
      laurentSum S N lam (h, y) p + laurentSum S M lam (h, y) (fun t => δ (h t)) = 0}
  zero_mem' := ⟨fun _ => 0, fun u _ => by simp, fun h _ y _ => by
    have h0 : (fun t => (fun _ => 0 : X₀ → P) (h t)) = (0 : T → P) := rfl
    rw [h0, map_zero, map_zero, add_zero]⟩
  add_mem' := by
    rintro p q ⟨δ, h1, h2⟩ ⟨δ', h1', h2'⟩
    refine ⟨fun u => δ u + δ' u, fun u hu => ?_, fun h hh y hy => ?_⟩
    · have e := congrArg₂ (· + ·) (h1 u hu) (h1' u hu)
      simp only [add_zero] at e
      rw [← e, map_add, map_add]
      abel
    · have e := congrArg₂ (· + ·) (h2 h hh y hy) (h2' h hh y hy)
      simp only [add_zero] at e
      have h0 : (fun t => δ (h t) + δ' (h t)) = (fun t => δ (h t)) + fun t => δ' (h t) := rfl
      rw [← e, h0, map_add, map_add]
      abel
  smul_mem' := by
    rintro c p ⟨δ, h1, h2⟩
    refine ⟨fun u => c • δ u, fun u hu => ?_, fun h hh y hy => ?_⟩
    · have e := congrArg (c • ·) (h1 u hu)
      simp only [smul_zero] at e
      rw [← e, map_smul, map_smul, smul_add]
    · have e := congrArg (c • ·) (h2 h hh y hy)
      simp only [smul_zero] at e
      have h0 : (fun t => c • δ (h t)) = c • fun t => δ (h t) := rfl
      rw [← e, h0, map_smul, map_smul, smul_add]

/-- The directions `p` of the weights and `δ v` of the words of a table `x : V → X₀` that satisfy
the conditions of all words and of all contexts `c : T → V`, with `y = w_λ(h)`. -/
def tableSol (S : Finset ℤ) (N : ℤ → (T → X₀) × Y → W₀ →L[ℝ] F)
    (M : ℤ → (T → X₀) × Y → (T → P) →L[ℝ] F) (N₀ : X₀ → W₀ →L[ℝ] F₀) (M₀ : X₀ → P →L[ℝ] F₀)
    (wf : ℝ → (T → X₀) → Y) (lam : ℝ) {V : Type*} (x : V → X₀) : Submodule ℝ (W₀ × (V → P)) where
  carrier := {q | (∀ v, N₀ (x v) q.1 + M₀ (x v) (q.2 v) = 0) ∧ ∀ c : T → V,
    laurentSum S N lam (x ∘ c, wf lam (x ∘ c)) q.1
      + laurentSum S M lam (x ∘ c, wf lam (x ∘ c)) (q.2 ∘ c) = 0}
  zero_mem' := ⟨fun v => by simp, fun c => by
    have h0 : ((0 : W₀ × (V → P)).2 ∘ c) = (0 : T → P) := rfl
    rw [h0, map_zero, Prod.fst_zero, map_zero, add_zero]⟩
  add_mem' := by
    rintro p q ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun v => ?_, fun c => ?_⟩
    · have e := congrArg₂ (· + ·) (h1 v) (h1' v)
      simp only [add_zero] at e
      rw [← e, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, map_add]
      abel
    · have e := congrArg₂ (· + ·) (h2 c) (h2' c)
      simp only [add_zero] at e
      have h0 : (p + q).2 ∘ c = p.2 ∘ c + q.2 ∘ c := rfl
      rw [← e, h0, Prod.fst_add, map_add, map_add]
      abel
  smul_mem' := by
    rintro a p ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun c => ?_⟩
    · have e := congrArg (a • ·) (h1 v)
      simp only [smul_zero] at e
      rw [← e, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, map_smul, smul_add]
    · have e := congrArg (a • ·) (h2 c)
      simp only [smul_zero] at e
      have h0 : (a • p).2 ∘ c = a • p.2 ∘ c := rfl
      rw [← e, h0, Prod.smul_fst, map_smul, map_smul, smul_add]

end Defs

/-! ### Laurent polynomials in `λ` with analytic coefficients in a normed space -/

section Laurent

variable {Z G G₁ G₂ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] {D : Set Z}

/-- Helper: `f(λ, z) = ∑_a λ^a ψ_a(z)` for `λ > 0` and `z ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_tab (D : Set Z) (f : ℝ → Z → G) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → G), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ z ∈ D, f lam z = ∑ a ∈ S, lam ^ a • ψ a z

/-- Helper: an analytic function that does not depend on `λ`. -/
private theorem isLaurent_of_analytic_tab {f : Z → G} (hf : AnalyticOnNhd ℝ f D) :
    IsLaurent_tab D fun _ z => f z :=
  ⟨{0}, fun _ => f, fun _ _ => hf, fun lam _ z _ => by simp⟩

/-- Helper: the expression `laurentSum` at a point that depends on `z` through a continuous linear
map. -/
private theorem isLaurent_laurentSum_tab {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    {S : Finset ℤ} {Φ : ℤ → Z' → G} {D' : Set Z'} (hΦ : ∀ a ∈ S, AnalyticOnNhd ℝ (Φ a) D')
    (l : Z →L[ℝ] Z') (hl : Set.MapsTo l D D') :
    IsLaurent_tab D fun lam z => laurentSum S Φ lam (l z) :=
  ⟨S, fun a z => Φ a (l z), fun a ha => (hΦ a ha).comp (l.analyticOnNhd _) hl,
    fun _ _ _ _ => rfl⟩

/-- Helper: at a fixed `λ` the expression `laurentSum` is continuous. -/
private theorem continuousOn_laurentSum_tab {S : Finset ℤ} {Φ : ℤ → Z → G}
    (hΦ : ∀ a ∈ S, AnalyticOnNhd ℝ (Φ a) D) (lam : ℝ) : ContinuousOn (laurentSum S Φ lam) D := by
  show ContinuousOn (fun z => ∑ a ∈ S, lam ^ a • Φ a z) D
  exact continuousOn_finsetSum _ fun a ha =>
    (hΦ a ha).continuousOn.const_smul (lam ^ a)

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_tab.add {f g : ℝ → Z → G} (hf : IsLaurent_tab D f)
    (hg : IsLaurent_tab D g) : IsLaurent_tab D fun lam z => f lam z + g lam z := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a z => (if a ∈ S then ψ a z else 0) + (if a ∈ S' then ψ' a z else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl z hz => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl z hz, eg lam hl z hz]
    simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: a continuous bilinear map of two Laurent polynomials. -/
private theorem IsLaurent_tab.bilin {f : ℝ → Z → G₁} {g : ℝ → Z → G₂} (B : G₁ →L[ℝ] G₂ →L[ℝ] G)
    (hf : IsLaurent_tab D f) (hg : IsLaurent_tab D g) :
    IsLaurent_tab D fun lam z => B (f lam z) (g lam z) := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c z => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, B (ψ q.1 z) (ψ' q.2 z),
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl z hz => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    intro z hz
    exact (B.analyticAt_bilinear (ψ q.1 z, ψ' q.2 z)).comp₂ (hψ _ h1.1 z hz) (hψ' _ h1.2 z hz)
  · beta_reduce
    have h2 : B (∑ a ∈ S, lam ^ a • ψ a z) (∑ b ∈ S', lam ^ b • ψ' b z)
        = ∑ q ∈ S ×ˢ S', lam ^ (q.1 + q.2) • B (ψ q.1 z) (ψ' q.2 z) := by
      rw [map_sum B, _root_.sum_apply, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, _root_.smul_apply, smul_smul, zpow_add₀ hl.ne', mul_comm]
    rw [ef lam hl z hz, eg lam hl z hz, h2,
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]

/-- Helper: a continuous linear map of a Laurent polynomial. -/
private theorem IsLaurent_tab.clm {f : ℝ → Z → G₁} (hf : IsLaurent_tab D f) (l : G₁ →L[ℝ] G) :
    IsLaurent_tab D fun lam z => l (f lam z) := by
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  refine ⟨S, fun a z => l (ψ a z), fun a ha =>
    (l.analyticOnNhd Set.univ).comp (hψ a ha) (Set.mapsTo_univ _ _), fun lam hl z hz => ?_⟩
  beta_reduce
  rw [ef lam hl z hz, map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

/-- Helper: a finite sum of Laurent polynomials. -/
private theorem isLaurent_sum_tab {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → G}
    (hf : ∀ i ∈ s, IsLaurent_tab D (f i)) : IsLaurent_tab D fun lam z => ∑ i ∈ s, f i lam z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_of_analytic_tab (D := D) (analyticOnNhd_const (v := (0 : G)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: a finite product of real Laurent polynomials. -/
private theorem isLaurent_prod_tab {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_tab D (f i)) : IsLaurent_tab D fun lam z => ∏ i ∈ s, f i lam z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_of_analytic_tab (D := D) (analyticOnNhd_const (v := (1 : ℝ)))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).bilin (ContinuousLinearMap.mul ℝ ℝ)
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: a scalar times a vector. -/
private theorem IsLaurent_tab.smul {f : ℝ → Z → ℝ} {g : ℝ → Z → G} (hf : IsLaurent_tab D f)
    (hg : IsLaurent_tab D g) : IsLaurent_tab D fun lam z => f lam z • g lam z :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hg

/-- Helper: the composition of two linear maps. -/
private theorem IsLaurent_tab.clmComp {f : ℝ → Z → G₂ →L[ℝ] G} {g : ℝ → Z → G₁ →L[ℝ] G₂}
    (hf : IsLaurent_tab D f) (hg : IsLaurent_tab D g) :
    IsLaurent_tab D fun lam z => (f lam z).comp (g lam z) :=
  hf.bilin (ContinuousLinearMap.compL ℝ G₁ G₂ G) hg

/-- Helper: a linear map to a finite product, one factor at a time. -/
private theorem isLaurent_pi_tab {T : Type*} [Fintype T] [DecidableEq T]
    {f : T → ℝ → Z → G₁ →L[ℝ] G}
    (hf : ∀ t, IsLaurent_tab D (f t)) :
    IsLaurent_tab D fun lam z => (ContinuousLinearMap.pi fun t => f t lam z : G₁ →L[ℝ] T → G) := by
  have h1 : (fun lam z => (ContinuousLinearMap.pi fun t => f t lam z : G₁ →L[ℝ] T → G))
      = fun lam z => ∑ t, (ContinuousLinearMap.single ℝ (fun _ : T => G) t).comp (f t lam z) := by
    funext lam z
    refine ContinuousLinearMap.ext fun p => funext fun s => ?_
    rw [_root_.sum_apply, Finset.sum_apply]
    simp [Pi.single_apply]
  rw [h1]
  exact isLaurent_sum_tab _ fun t _ =>
    (hf t).clm (ContinuousLinearMap.compL ℝ G₁ G (T → G)
      (ContinuousLinearMap.single ℝ (fun _ : T => G) t))

end Laurent

/-! ### The main context and the auxiliary contexts -/

/-- Helper: the contexts over the words `T ⊕ T × T`. The main context `none` reads the words
`inl t`. The auxiliary context of `t` has the word `inl t` at the token `t₁` and new words
elsewhere. -/
private def ctx_tab {T : Type*} [DecidableEq T] (t₁ : T) : Option T → T → T ⊕ T × T
  | none, t => Sum.inl t
  | some t, s => if s = t₁ then Sum.inl t else Sum.inr (t, s)

private theorem ctx_injective_tab {T : Type*} [DecidableEq T] (t₁ : T) (k : Option T) :
    Function.Injective (ctx_tab t₁ k) := by
  intro s s' h
  cases k with
  | none => simpa [ctx_tab] using h
  | some t =>
    by_cases h1 : s = t₁ <;> by_cases h2 : s' = t₁ <;> simp [ctx_tab, h1, h2] at h ⊢
    exact h

/-- Helper: no two words occur together in two of the contexts. -/
private theorem ctx_pairs_tab {T : Type*} [DecidableEq T] (t₁ : T) (k l : Option T)
    (t s t' s' : T) (hkl : k ≠ l) (hts : t ≠ s) (h1 : ctx_tab t₁ k t = ctx_tab t₁ l t')
    (h2 : ctx_tab t₁ k s = ctx_tab t₁ l s') : False := by
  cases k with
  | none =>
    cases l with
    | none => exact hkl rfl
    | some b =>
      by_cases h3 : t' = t₁ <;> by_cases h4 : s' = t₁ <;> simp [ctx_tab, h3, h4] at h1 h2
      exact hts (h1.trans h2.symm)
  | some a =>
    cases l with
    | none =>
      by_cases h3 : t = t₁ <;> by_cases h4 : s = t₁ <;> simp [ctx_tab, h3, h4] at h1 h2
      exact hts (h3.trans h4.symm)
    | some b =>
      by_cases h3 : t = t₁ <;> by_cases h4 : t' = t₁ <;> simp [ctx_tab, h3, h4] at h1
      · exact hkl (congrArg some h1)
      · exact hkl (congrArg some h1.1)

/-! ### The conditions on `p` alone -/

section Elim

variable {T W₀ P F F₀ : Type*} [Fintype T] [DecidableEq T]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]

/-- Helper: the conditions of a context and of its words as conditions on `p` alone, when the
direction `δ t` of the word at the token `t` satisfies `g t • δ t = E t p`. The denominators `g t`
are cleared by their product. -/
private noncomputable def elimMap_tab (N : W₀ →L[ℝ] F) (M : (T → P) →L[ℝ] F)
    (N₀ : T → W₀ →L[ℝ] F₀) (M₀ : T → P →L[ℝ] F₀) (g : T → ℝ) (E : T → W₀ →L[ℝ] P) :
    W₀ →L[ℝ] F × (T → F₀) :=
  ((∏ t, g t) • N + M.comp (ContinuousLinearMap.pi fun t =>
    (∏ s ∈ Finset.univ.erase t, g s) • E t)).prod
    (ContinuousLinearMap.pi fun t => g t • N₀ t + (M₀ t).comp (E t))

private theorem elimMap_apply_tab (N : W₀ →L[ℝ] F) (M : (T → P) →L[ℝ] F)
    (N₀ : T → W₀ →L[ℝ] F₀) (M₀ : T → P →L[ℝ] F₀) (g : T → ℝ) (E : T → W₀ →L[ℝ] P) (p : W₀)
    (δ : T → P) (hδ : ∀ t, g t • δ t = E t p) :
    elimMap_tab N M N₀ M₀ g E p
      = ((∏ t, g t) • (N p + M δ), fun t => g t • (N₀ t p + M₀ t (δ t))) := by
  refine Prod.ext ?_ (funext fun t => ?_)
  · show (∏ t, g t) • N p + M (fun t => (∏ s ∈ Finset.univ.erase t, g s) • E t p)
      = (∏ t, g t) • (N p + M δ)
    have h1 : (fun t => (∏ s ∈ Finset.univ.erase t, g s) • E t p) = (∏ t, g t) • δ := by
      funext t
      rw [← hδ t, smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ t)]
      rfl
    rw [h1, map_smul, ← smul_add]
  · show g t • N₀ t p + M₀ t (E t p) = g t • (N₀ t p + M₀ t (δ t))
    rw [← hδ t, map_smul, ← smul_add]

/-- Helper: `elimMap_tab` of Laurent polynomials. -/
private theorem isLaurent_elimMap_tab {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set Z} {N : ℝ → Z → W₀ →L[ℝ] F} {M : ℝ → Z → (T → P) →L[ℝ] F}
    {N₀ : T → ℝ → Z → W₀ →L[ℝ] F₀} {M₀ : T → ℝ → Z → P →L[ℝ] F₀} {g : T → ℝ → Z → ℝ}
    {E : T → ℝ → Z → W₀ →L[ℝ] P} (hN : IsLaurent_tab D N) (hM : IsLaurent_tab D M)
    (hN₀ : ∀ t, IsLaurent_tab D (N₀ t)) (hM₀ : ∀ t, IsLaurent_tab D (M₀ t))
    (hg : ∀ t, IsLaurent_tab D (g t)) (hE : ∀ t, IsLaurent_tab D (E t)) :
    IsLaurent_tab D fun lam z => elimMap_tab (N lam z) (M lam z) (fun t => N₀ t lam z)
      (fun t => M₀ t lam z) (fun t => g t lam z) (fun t => E t lam z) := by
  -- the first component
  have h1 := ((isLaurent_prod_tab Finset.univ fun t _ => hg t).smul hN).add
    (hM.clmComp (isLaurent_pi_tab fun t =>
      (isLaurent_prod_tab (Finset.univ.erase t) fun s _ => hg s).smul (hE t)))
  -- the second component
  have h2 := isLaurent_pi_tab fun t => ((hg t).smul (hN₀ t)).add ((hM₀ t).clmComp (hE t))
  have h3 := (h1.clm (ContinuousLinearMap.compL ℝ W₀ F (F × (T → F₀))
      (ContinuousLinearMap.inl ℝ F (T → F₀)))).add
    (h2.clm (ContinuousLinearMap.compL ℝ W₀ (T → F₀) (F × (T → F₀))
      (ContinuousLinearMap.inr ℝ F (T → F₀))))
  refine cast (congrArg _ (funext fun lam => funext fun z => ?_)) h3
  refine ContinuousLinearMap.ext fun p => ?_
  exact Prod.ext (add_zero _) (zero_add _)

end Elim

/-! ### The choice of finitely many words -/

section Words

/-- Helper: an analytic function on a convex open set that is not identically zero is not zero on a
dense subset. -/
private theorem subset_closure_ne_zero_tab {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set Z} (hD : IsOpen D) (hDc : Convex ℝ D) {f : Z → ℝ} (hf : AnalyticOnNhd ℝ f D) {z₀ : Z}
    (hz₀ : z₀ ∈ D) (h₀ : f z₀ ≠ 0) : D ⊆ closure {z | z ∈ D ∧ f z ≠ 0} := by
  intro z hz
  by_contra hcon
  -- otherwise `f` vanishes near `z`
  have h1 : ∀ᶠ y in 𝓝 z, f y = 0 := by
    filter_upwards [hD.mem_nhds hz, isClosed_closure.isOpen_compl.mem_nhds hcon] with y hy hy'
    by_contra hne
    exact hy' (subset_closure ⟨hy, hne⟩)
  exact h₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc.isPreconnected hz h1 hz₀)

/-- Helper: finitely many such functions have a common point where none of them is zero. -/
private theorem exists_forall_ne_zero_tab {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : Set Z} (hD : IsOpen D) (hDc : Convex ℝ D) (hD0 : D.Nonempty) (s : Finset ι)
    {f : ι → Z → ℝ} (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) D) (h : ∀ i ∈ s, ∃ z ∈ D, f i z ≠ 0) :
    ∃ z ∈ D, ∀ i ∈ s, f i z ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hD0.some, hD0.some_mem, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨z₁, hz₁, h1⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨z₂, hz₂, h2⟩ := h i (Finset.mem_insert_self i s)
    -- near `z₁` the functions of `s` are not zero, and `f i` is not zero on a dense set
    have h3 : ∀ᶠ z in 𝓝 z₁, ∀ j ∈ s, f j z ≠ 0 := (Finset.eventually_all s).2 fun j hj =>
      (hf j (Finset.mem_insert_of_mem hj) z₁ hz₁).continuousAt.eventually_ne (h1 j hj)
    have h4 := mem_closure_iff_frequently.1 (subset_closure_ne_zero_tab hD hDc
      (hf i (Finset.mem_insert_self i s)) hz₂ h2 hz₁)
    obtain ⟨z, ⟨hz, h5⟩, h6⟩ := (h4.and_eventually h3).exists
    exact ⟨z, hz, Finset.forall_mem_insert _ _ _ |>.2 ⟨h5, h6⟩⟩

/-- Helper: in a finite-dimensional space, finitely many submodules of a family have the same
intersection as the whole family. -/
private theorem exists_finset_iInf_eq_tab {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : ι → Submodule ℝ V) :
    ∃ s : Finset ι, ⨅ i ∈ s, N i = ⨅ i, N i := by
  classical
  -- a finite intersection that is minimal among the finite intersections
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := WellFounded.has_min
    (wellFounded_lt (α := Submodule ℝ V)) (Set.range fun s : Finset ι => ⨅ i ∈ s, N i)
    ⟨_, ∅, rfl⟩
  refine ⟨s, le_antisymm (le_iInf fun i => ?_) (le_iInf₂ fun i _ => iInf_le N i)⟩
  have h1 : (⨅ j ∈ insert i s, N j) ≤ ⨅ j ∈ s, N j :=
    le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_insert_of_mem hj)
  have h2 : (⨅ j ∈ insert i s, N j) = ⨅ j ∈ s, N j := by
    by_contra hne
    exact hs _ ⟨insert i s, rfl⟩ (lt_of_le_of_ne h1 hne)
  exact h2.ge.trans (iInf₂_le i (Finset.mem_insert_self i s))

variable {T X₀ : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]

omit [NormedSpace ℝ X₀] in
private theorem isOpen_words_tab {K : Type*} [Finite K] {Ω : Set X₀} (hΩ : IsOpen Ω) :
    IsOpen {x : K → X₀ | ∀ k, x k ∈ Ω} := by
  have h := isOpen_set_pi (Set.finite_univ (α := K)) fun _ _ => hΩ
  simpa only [Set.pi, Set.mem_univ, forall_true_left] using h

private theorem convex_words_tab {K : Type*} {Ω : Set X₀} (hΩ : Convex ℝ Ω) :
    Convex ℝ {x : K → X₀ | ∀ k, x k ∈ Ω} := by
  intro x hx y hy a b ha hb hab k
  exact hΩ (hx k) (hy k) ha hb hab

omit [DecidableEq T] in
/-- Helper: for finitely many injective maps `σ k : T → K` there are words `y : K → Ω` such that
`G` is not zero at any of the contexts `y ∘ σ k`. -/
private theorem exists_reference_tab {K : Type*} [Fintype K] {Ω : Set X₀} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) {G : (T → X₀) → ℝ} (hG : AnalyticOnNhd ℝ G {h | ∀ t, h t ∈ Ω})
    {h₀ : T → X₀} (hh₀ : ∀ t, h₀ t ∈ Ω) (hG0 : G h₀ ≠ 0) (t₁ : T) (σ : K → T → K)
    (hσ : ∀ k, Function.Injective (σ k)) :
    ∃ y : K → X₀, (∀ k, y k ∈ Ω) ∧ ∀ k, G (y ∘ σ k) ≠ 0 := by
  -- the maps `y ↦ G (y ∘ σ k)` are analytic
  have h2 : ∀ k, AnalyticOnNhd ℝ (fun y : K → X₀ => G (y ∘ σ k)) {x : K → X₀ | ∀ k, x k ∈ Ω} := by
    intro k
    have h2 := hG.comp ((ContinuousLinearMap.pi fun t => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : K => X₀) (σ k t)).analyticOnNhd {x : K → X₀ | ∀ k, x k ∈ Ω})
      fun x hx t => hx (σ k t)
    exact h2
  -- as `σ k` is injective, every context is `y ∘ σ k` for some `y`
  have h3 : ∀ k, ∃ y ∈ {x : K → X₀ | ∀ k, x k ∈ Ω}, G (y ∘ σ k) ≠ 0 := by
    intro k
    refine ⟨Function.extend (σ k) h₀ fun _ => h₀ t₁, fun j => ?_, ?_⟩
    · by_cases hj : ∃ t, σ k t = j
      · obtain ⟨t, rfl⟩ := hj
        rw [(hσ k).extend_apply]
        exact hh₀ t
      · rw [Function.extend_apply' _ _ _ hj]
        exact hh₀ t₁
    · rwa [Function.extend_comp (hσ k)]
  obtain ⟨y, hy, h1⟩ := exists_forall_ne_zero_tab (isOpen_words_tab (K := K) hΩ)
    (convex_words_tab hΩc) ⟨fun _ => h₀ t₁, fun _ => hh₀ t₁⟩ Finset.univ
    (f := fun k y => G (y ∘ σ k)) (fun k _ => h2 k) fun k _ => h3 k
  exact ⟨y, hy, fun k => h1 k (Finset.mem_univ k)⟩

/-- Helper: **the words of the table.** `f` is a family of linear maps that is continuous in the
words, and `G` is analytic and not identically zero. There is a finite set `Q` of words such that
the maps `f x`, for tuples `x` of words of `Q`, have the same common kernel as for all words of `Ω`,
and such that every word of `Q` stands at the token `t₁` of a context of words of `Q` with
`G ≠ 0`. -/
private theorem exists_words_tab {𝒱 W₀ F : Type*} [Fintype 𝒱] [NormedAddCommGroup W₀]
    [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X₀} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (t₁ : T) {G : (T → X₀) → ℝ}
    (hG : AnalyticOnNhd ℝ G {h | ∀ t, h t ∈ Ω}) (hG0 : ∃ h : T → X₀, (∀ t, h t ∈ Ω) ∧ G h ≠ 0)
    {f : (𝒱 → X₀) → W₀ →L[ℝ] F} (hf : ContinuousOn f {x | ∀ v, x v ∈ Ω}) :
    ∃ Q : Finset X₀, Q.Nonempty ∧ (∀ u ∈ Q, u ∈ Ω) ∧
      (∀ u ∈ Q, ∃ h : T → X₀, (∀ t, h t ∈ Q) ∧ h t₁ = u ∧ G h ≠ 0) ∧
      ∀ p : W₀, (∀ x : 𝒱 → X₀, (∀ v, x v ∈ Q) → f x p = 0) →
        ∀ x : 𝒱 → X₀, (∀ v, x v ∈ Ω) → f x p = 0 := by
  classical
  obtain ⟨h₀, hh₀, hG0⟩ := hG0
  -- two tuples of reference words that determine each other
  let σ : T ⊕ T → T → T ⊕ T := Sum.elim (fun t => Function.update Sum.inr t₁ (Sum.inl t))
    fun t => Function.update Sum.inl t₁ (Sum.inr t)
  have hσ1 : ∀ k, σ k t₁ = k := by
    rintro (t | t) <;> simp [σ]
  have hσ : ∀ k, Function.Injective (σ k) := by
    rintro (t | t) s s' h <;> by_cases h1 : s = t₁ <;> by_cases h2 : s' = t₁ <;>
      simp_all [σ]
  obtain ⟨y, hy, hyG⟩ := exists_reference_tab hΩ hΩc hG hh₀ hG0 t₁ σ hσ
  -- the set `A` of the words that are determined with the first tuple is dense in `Ω`
  let y₁ : T → X₀ := y ∘ Sum.inl
  let A : Set X₀ := {u | u ∈ Ω ∧ G (Function.update y₁ t₁ u) ≠ 0}
  have hA : Ω ⊆ closure A := by
    refine subset_closure_ne_zero_tab hΩ hΩc (f := fun u => G (Function.update y₁ t₁ u)) ?_
      (hy (Sum.inr t₁)) ?_
    · refine hG.comp (f := fun u => Function.update y₁ t₁ u) (AnalyticOnNhd.pi fun t => ?_)
        fun u hu t => ?_
      · by_cases ht : t = t₁
        · subst ht
          simpa only [Function.update_self] using analyticOnNhd_id
        · simpa only [Function.update_of_ne ht] using analyticOnNhd_const
      · by_cases ht : t = t₁
        · subst ht
          simpa only [Function.update_self] using hu
        · show Function.update y₁ t₁ u t ∈ Ω
          rw [Function.update_of_ne ht]
          exact hy _
    · have h1 : Function.update y₁ t₁ (y (Sum.inr t₁)) = y ∘ σ (Sum.inr t₁) :=
        (Function.comp_update y Sum.inl t₁ (Sum.inr t₁)).symm
      show G (Function.update y₁ t₁ (y (Sum.inr t₁))) ≠ 0
      rw [h1]
      exact hyG _
  -- finitely many tuples of words of `A` have the common kernel of all of them
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq_tab
    fun x : {x : 𝒱 → X₀ // ∀ v, x v ∈ A} => LinearMap.ker (f x).toLinearMap
  refine ⟨(s.biUnion fun x => Finset.univ.image x.1) ∪ Finset.univ.image y,
    ⟨y (Sum.inl t₁), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
    fun u hu => ?_, fun u hu => ?_, fun p hp x hx => ?_⟩
  · rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨x, -, hu⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
      exact (x.2 v).1
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      exact hy k
  · rcases Finset.mem_union.1 hu with hu' | hu'
    · obtain ⟨x, -, hu'⟩ := Finset.mem_biUnion.1 hu'
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu'
      refine ⟨Function.update y₁ t₁ (x.1 v), fun t => ?_, Function.update_self _ _ _, (x.2 v).2⟩
      by_cases ht : t = t₁
      · subst ht
        rwa [Function.update_self]
      · rw [Function.update_of_ne ht]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu'
      exact ⟨y ∘ σ k, fun t => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)), congrArg y (hσ1 k), hyG k⟩
  · -- `f x p` vanishes for tuples of words of `A`
    have h1 : ∀ x : 𝒱 → X₀, (∀ v, x v ∈ A) → f x p = 0 := by
      have h2 : p ∈ ⨅ x : {x : 𝒱 → X₀ // ∀ v, x v ∈ A}, LinearMap.ker (f x).toLinearMap := by
        rw [← hs]
        refine (Submodule.mem_iInf _).2 fun x' => (Submodule.mem_iInf _).2 fun hx' => ?_
        exact LinearMap.mem_ker.2 (hp x' fun v => Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨x', hx', Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩))
      exact fun x hx => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h2 ⟨x, hx⟩)
    -- and these tuples are dense
    have h3 : x ∈ closure {x : 𝒱 → X₀ | ∀ v, x v ∈ A} := by
      have h4 := closure_pi_set (Set.univ : Set 𝒱) fun _ => A
      have h5 : x ∈ closure (Set.pi Set.univ fun _ : 𝒱 => A) := by
        rw [h4]
        exact fun v _ => hA (hx v)
      simpa only [Set.pi, Set.mem_univ, forall_true_left] using h5
    have h6 : ContinuousWithinAt (fun x => f x p) {x : 𝒱 → X₀ | ∀ v, x v ∈ A} x :=
      ((hf x hx).mono fun x' hx' v => (hx' v).1).clm_apply continuousWithinAt_const
    have h7 := h6.mem_closure_image h3
    have h8 : (fun x => f x p) '' {x : 𝒱 → X₀ | ∀ v, x v ∈ A} ⊆ {0} := by
      rintro _ ⟨x', hx', rfl⟩
      exact h1 x' hx'
    exact closure_minimal h8 isClosed_singleton h7

end Words

/-- Helper: a finite set `Q` of words is the range of a table with any larger number of words. -/
private theorem exists_table_of_words_tab {X₀ V : Type*} [Fintype V] {Q : Finset X₀}
    (hQ : Q.Nonempty) (hV : Q.card ≤ Fintype.card V) :
    ∃ x : V → X₀, (∀ v, x v ∈ Q) ∧ ∀ u ∈ Q, ∃ v, x v = u := by
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := V)
    (by rwa [Fintype.card_coe])
  have : Nonempty Q := ⟨⟨hQ.choose, hQ.choose_spec⟩⟩
  refine ⟨fun v => (Function.invFun φ v : Q), fun v => (Function.invFun φ v : Q).2, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := Function.invFun_surjective φ.injective ⟨u, hu⟩
  exact ⟨v, congrArg Subtype.val hv⟩

section Final

variable {T X₀ Y W₀ P F F₀ : Type*} [Fintype T] [DecidableEq T]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]

/-- Helper: the conditions on `p` of a context and of its words, with one point `za t` for every
token `t` (a context with the word `z.1 t` at the token `t₁`, and attention weights) that gives the
direction of the word `z.1 t`. -/
private noncomputable def condMap_tab (S : Finset ℤ) (N : ℤ → (T → X₀) × Y → W₀ →L[ℝ] F)
    (M : ℤ → (T → X₀) × Y → (T → P) →L[ℝ] F) (N₀ : X₀ → W₀ →L[ℝ] F₀) (M₀ : X₀ → P →L[ℝ] F₀)
    (S' : Finset ℤ) (g : ℤ → (T → X₀) × Y → ℝ) (E : ℤ → (T → X₀) × Y → W₀ →L[ℝ] P) (lam : ℝ)
    (z : (T → X₀) × Y) (za : T → (T → X₀) × Y) : W₀ →L[ℝ] F × (T → F₀) :=
  elimMap_tab (laurentSum S N lam z) (laurentSum S M lam z) (fun t => N₀ (z.1 t))
    (fun t => M₀ (z.1 t)) (fun t => laurentSum S' g lam (za t)) fun t => laurentSum S' E lam (za t)

/-- Helper: at one `λ`, the directions `p` that satisfy the conditions `condMap_tab` of all contexts
and all free variables satisfy the conditions of `freeSol`, near the words `u` for which the context
`Function.update h₀ t₁ u` with the free variables `y₀` determines the direction of `u`. -/
private theorem mem_freeSol_tab {S : Finset ℤ} {N : ℤ → (T → X₀) × Y → W₀ →L[ℝ] F}
    {M : ℤ → (T → X₀) × Y → (T → P) →L[ℝ] F} {N₀ : X₀ → W₀ →L[ℝ] F₀} {M₀ : X₀ → P →L[ℝ] F₀}
    {S' : Finset ℤ} {g : ℤ → (T → X₀) × Y → ℝ} {E : ℤ → (T → X₀) × Y → W₀ →L[ℝ] P} {lam : ℝ}
    {t₁ : T} {Ω' : Set X₀} {W : Set Y} {h₀ : T → X₀} {y₀ : Y} (hy₀ : y₀ ∈ W)
    (hg : ∀ u ∈ Ω', laurentSum S' g lam (Function.update h₀ t₁ u, y₀) ≠ 0) {p : W₀}
    (hp : ∀ h : T → X₀, (∀ t, h t ∈ Ω') → ∀ y ∈ W,
      condMap_tab S N M N₀ M₀ S' g E lam (h, y)
        (fun t => (Function.update h₀ t₁ (h t), y₀)) p = 0) :
    p ∈ freeSol S N M N₀ M₀ lam Ω' W := by
  -- the direction of the word `u`
  let δ : X₀ → P := fun u => (laurentSum S' g lam (Function.update h₀ t₁ u, y₀))⁻¹ •
    laurentSum S' E lam (Function.update h₀ t₁ u, y₀) p
  have hδ : ∀ u ∈ Ω', laurentSum S' g lam (Function.update h₀ t₁ u, y₀) • δ u
      = laurentSum S' E lam (Function.update h₀ t₁ u, y₀) p := by
    intro u hu
    exact smul_inv_smul₀ (hg u hu) _
  have h1 : ∀ h : T → X₀, (∀ t, h t ∈ Ω') → ∀ y ∈ W,
      laurentSum S N lam (h, y) p + laurentSum S M lam (h, y) (fun t => δ (h t)) = 0 ∧
        ∀ t, N₀ (h t) p + M₀ (h t) (δ (h t)) = 0 := by
    intro h hh y hy
    have h2 := (elimMap_apply_tab (laurentSum S N lam (h, y)) (laurentSum S M lam (h, y))
      (fun t => N₀ (h t)) (fun t => M₀ (h t))
      (fun t => laurentSum S' g lam (Function.update h₀ t₁ (h t), y₀))
      (fun t => laurentSum S' E lam (Function.update h₀ t₁ (h t), y₀)) p (fun t => δ (h t))
      fun t => hδ _ (hh t)).symm.trans (hp h hh y hy)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact ⟨(smul_eq_zero.1 h3).resolve_left
        (Finset.prod_ne_zero_iff.2 fun t _ => hg _ (hh t)),
      fun t => (smul_eq_zero.1 (congrFun h4 t)).resolve_left (hg _ (hh t))⟩
  exact ⟨δ, fun u hu => (h1 (fun _ => u) (fun _ => hu) y₀ hy₀).2 t₁, fun h hh y hy =>
    (h1 h hh y hy).1⟩

/-- Helper: a solution on a table satisfies the conditions `condMap_tab` for a context `c₀` of the
table and contexts `ca t` of the table that have the word `c₀ t` at the token `t₁`. -/
private theorem condMap_eq_zero_tab {S : Finset ℤ} {N : ℤ → (T → X₀) × Y → W₀ →L[ℝ] F}
    {M : ℤ → (T → X₀) × Y → (T → P) →L[ℝ] F} {N₀ : X₀ → W₀ →L[ℝ] F₀} {M₀ : X₀ → P →L[ℝ] F₀}
    {S' : Finset ℤ} {g : ℤ → (T → X₀) × Y → ℝ} {E : ℤ → (T → X₀) × Y → W₀ →L[ℝ] P} {lam : ℝ}
    {t₁ : T} {wf : ℝ → (T → X₀) → Y} {V : Type*} {x : V → X₀} {q : W₀ × (V → P)}
    (hq : q ∈ tableSol S N M N₀ M₀ wf lam x)
    (hdet : ∀ c : T → V, laurentSum S' g lam (x ∘ c, wf lam (x ∘ c)) • q.2 (c t₁)
      = laurentSum S' E lam (x ∘ c, wf lam (x ∘ c)) q.1)
    (c₀ : T → V) (ca : T → T → V) (hca : ∀ t, ca t t₁ = c₀ t) :
    condMap_tab S N M N₀ M₀ S' g E lam (x ∘ c₀, wf lam (x ∘ c₀))
      (fun t => (x ∘ ca t, wf lam (x ∘ ca t))) q.1 = 0 := by
  refine (elimMap_apply_tab _ _ _ _ _ _ q.1 (q.2 ∘ c₀) fun t => ?_).trans ?_
  · have h1 := hdet (ca t)
    rw [hca t] at h1
    exact h1
  · refine Prod.ext ?_ (funext fun t => ?_)
    · exact (congrArg _ (hq.2 c₀)).trans (smul_zero _)
    · exact (congrArg _ (hq.1 (c₀ t))).trans (smul_zero _)

end Final

variable {T X₀ Y W₀ P F F₀ : Type*} [Fintype T] [DecidableEq T]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [FiniteDimensional ℝ X₀]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]

/-- **A finite table of words.** -/
theorem exists_table {Ω : Set X₀} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩ0 : Ω.Nonempty)
    {W : Set Y} (hW : IsOpen W) (hWc : Convex ℝ W) (hW0 : W.Nonempty)
    {wf : ℝ → (T → X₀) → Y}
    (hmem : ∀ᶠ lam : ℝ in atTop, ∀ h : T → X₀, (∀ t, h t ∈ Ω) → wf lam h ∈ W)
    (hwf : ∀ᶠ lam : ℝ in atTop, AnalyticOnNhd ℝ (wf lam) {h | ∀ t, h t ∈ Ω})
    (hfree : ∀ (m : ℕ) (𝒱 : Type) [Fintype 𝒱] (c : Fin m → T → 𝒱),
      (∀ k, Function.Injective (c k)) →
      (∀ k l t s t' s', k ≠ l → t ≠ s → c k t = c l t' → c k s = c l s' → False) →
      FreeFamily {x : 𝒱 → X₀ | ∀ v, x v ∈ Ω} {y : Fin m → Y | ∀ k, y k ∈ W}
        (fun lam x k => wf lam (x ∘ c k)))
    {S : Finset ℤ} {N : ℤ → (T → X₀) × Y → W₀ →L[ℝ] F} {M : ℤ → (T → X₀) × Y → (T → P) →L[ℝ] F}
    (hN : ∀ a ∈ S, AnalyticOnNhd ℝ (N a) {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W})
    (hM : ∀ a ∈ S, AnalyticOnNhd ℝ (M a) {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W})
    {N₀ : X₀ → W₀ →L[ℝ] F₀} {M₀ : X₀ → P →L[ℝ] F₀} (hN₀ : AnalyticOnNhd ℝ N₀ Ω)
    (hM₀ : AnalyticOnNhd ℝ M₀ Ω)
    -- the word at the token `t₁` is determined by `p`
    (t₁ : T) {S' : Finset ℤ} {g : ℤ → (T → X₀) × Y → ℝ} {E : ℤ → (T → X₀) × Y → W₀ →L[ℝ] P}
    (hg : ∀ a ∈ S', AnalyticOnNhd ℝ (g a) {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W})
    (hE : ∀ a ∈ S', AnalyticOnNhd ℝ (E a) {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W})
    (helim : ∀ lam : ℝ, 0 < lam → ∀ h : T → X₀, (∀ t, h t ∈ Ω) → ∀ y ∈ W, ∀ (p : W₀) (δ : T → P),
      (∀ t, N₀ (h t) p + M₀ (h t) (δ t) = 0) →
      laurentSum S N lam (h, y) p + laurentSum S M lam (h, y) δ = 0 →
      laurentSum S' g lam (h, y) • δ t₁ = laurentSum S' E lam (h, y) p)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hg0 : ∃ (h : T → X₀) (y : Y), (∀ t, h t ∈ Ω) ∧ y ∈ W ∧ laurentSum S' g lam₁ (h, y) ≠ 0)
    -- the count with free variables, near any word
    {r : ℕ} (hcount : ∀ Ω' ⊆ Ω, IsOpen Ω' → Ω'.Nonempty →
      Module.finrank ℝ (freeSol S N M N₀ M₀ lam₁ Ω' W) ≤ r) :
    ∃ᶠ lam : ℝ in atTop, ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V], m₀ ≤ Fintype.card V →
      ∃ x : V → X₀, (∀ v, x v ∈ Ω) ∧
        Module.finrank ℝ (tableSol S N M N₀ M₀ wf lam x) ≤ r := by
  classical
  obtain ⟨h₀, y₀, hh₀, hy₀, hg0⟩ := hg0
  -- the set `Ω'` of the words `u` whose direction is determined, at `λ₁`, by the context
  -- `Function.update h₀ t₁ u` with the free variables `y₀`
  let Ω' : Set X₀ := Ω ∩ (fun u => laurentSum S' g lam₁ (Function.update h₀ t₁ u, y₀)) ⁻¹' {0}ᶜ
  have hupd : ∀ u ∈ Ω, ∀ t, Function.update h₀ t₁ u t ∈ Ω := by
    intro u hu t
    by_cases ht : t = t₁
    · subst ht
      rwa [Function.update_self]
    · rw [Function.update_of_ne ht]
      exact hh₀ t
  have hΩ' : IsOpen Ω' := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hΩ isOpen_compl_singleton
    refine (continuousOn_laurentSum_tab hg lam₁).comp
      (f := fun u => (Function.update h₀ t₁ u, y₀)) ?_ fun u hu => ⟨hupd u hu, hy₀⟩
    have h1 : Continuous fun u : X₀ => Function.update h₀ t₁ u :=
      (continuous_const (y := h₀)).update t₁ continuous_id
    exact (h1.prodMk (continuous_const (y := y₀))).continuousOn
  have hcount' := hcount Ω' Set.inter_subset_left hΩ'
    ⟨h₀ t₁, hh₀ t₁, by
      show laurentSum S' g lam₁ (Function.update h₀ t₁ (h₀ t₁), y₀) ≠ 0
      rwa [Function.update_eq_self]⟩
  -- the family of the main context and of the auxiliary contexts is free
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (T ⊕ T × T ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  obtain ⟨m, ⟨e'⟩⟩ : ∃ m, Nonempty (Option T ≃ Fin m) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  let c : Fin m → T → Fin n := fun k => e ∘ ctx_tab t₁ (e'.symm k)
  have hF := hfree _ _ c (fun k => e.injective.comp (ctx_injective_tab t₁ _))
    fun k l t s t' s' hkl hts h1 h2 => ctx_pairs_tab t₁ _ _ t s t' s'
      (fun h => hkl (e'.symm.injective h)) hts (e.injective h1) (e.injective h2)
  -- the context `k` with its free variables, as a function of all words and all free variables
  let pt : Option T → ((Fin n → X₀) × (Fin m → Y)) →L[ℝ] (T → X₀) × Y := fun k =>
    ((ContinuousLinearMap.pi fun t => ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => X₀) (e (ctx_tab t₁ k t))).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y)
        (e' k)).comp (ContinuousLinearMap.snd ℝ _ _))
  let D : Set ((Fin n → X₀) × (Fin m → Y)) := {x | ∀ v, x v ∈ Ω} ×ˢ {y | ∀ k, y k ∈ W}
  have hpt : ∀ k, Set.MapsTo (pt k) D {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W} :=
    fun k z hz => ⟨fun t => hz.1 _, hz.2 _⟩
  -- a context with words of `Ω` can be the main context, with the auxiliary contexts of
  -- the words of `Ω'` above
  have hpoint : ∀ (h : T → X₀) (y : Y), (∀ t, h t ∈ Ω) → y ∈ W → ∃ z ∈ D, pt none z = (h, y) ∧
      ∀ t, pt (some t) z = (Function.update h₀ t₁ (h t), y₀) := by
    intro h y hh hy
    refine ⟨(fun v => Sum.elim h (fun q => h₀ q.2) (e.symm v),
      fun k => (e'.symm k).elim y fun _ => y₀), ⟨fun v => ?_, fun k => ?_⟩, ?_, fun t => ?_⟩
    · show Sum.elim h (fun q => h₀ q.2) (e.symm v) ∈ Ω
      rcases e.symm v with t | q
      · exact hh t
      · exact hh₀ q.2
    · show (e'.symm k).elim y (fun _ => y₀) ∈ W
      rcases e'.symm k with _ | t
      · exact hy
      · exact hy₀
    · refine Prod.ext (funext fun t => ?_) ?_
      · show Sum.elim h (fun q => h₀ q.2) (e.symm (e (ctx_tab t₁ none t))) = h t
        rw [Equiv.symm_apply_apply]
        rfl
      · show (e'.symm (e' none)).elim y (fun _ => y₀) = y
        rw [Equiv.symm_apply_apply]
        rfl
    · refine Prod.ext (funext fun s => ?_) ?_
      · show Sum.elim h (fun q => h₀ q.2) (e.symm (e (ctx_tab t₁ (some t) s)))
          = Function.update h₀ t₁ (h t) s
        rw [Equiv.symm_apply_apply]
        by_cases hs : s = t₁
        · subst hs
          simp [ctx_tab]
        · simp [ctx_tab, hs]
      · show (e'.symm (e' (some t))).elim y (fun _ => y₀) = y₀
        rw [Equiv.symm_apply_apply]
        rfl
  -- the conditions on `p` are Laurent polynomials in `λ`
  have hL : IsLaurent_tab D fun lam z => condMap_tab S N M N₀ M₀ S' g E lam (pt none z)
      fun t => pt (some t) z := by
    have h1 : ∀ t, AnalyticOnNhd ℝ (fun z => (pt none z).1 t) D := fun t =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => X₀) t).comp
        ((ContinuousLinearMap.fst ℝ (T → X₀) Y).comp (pt none))).analyticOnNhd D
    exact isLaurent_elimMap_tab (isLaurent_laurentSum_tab hN _ (hpt none))
      (isLaurent_laurentSum_tab hM _ (hpt none))
      (fun t => isLaurent_of_analytic_tab (hN₀.comp (h1 t) fun z hz => (hpt none hz).1 t))
      (fun t => isLaurent_of_analytic_tab (hM₀.comp (h1 t) fun z hz => (hpt none hz).1 t))
      (fun t => isLaurent_laurentSum_tab hg _ (hpt (some t)))
      fun t => isLaurent_laurentSum_tab hE _ (hpt (some t))
  obtain ⟨S₀, Φ, hΦ, eΦ⟩ := hL
  -- the common kernel at `λ₁` is contained in `freeSol`
  have hker₁ : Module.finrank ℝ
      (⨅ z : D, LinearMap.ker (∑ a ∈ S₀, lam₁ ^ a • Φ a z).toLinearMap : Submodule ℝ W₀) ≤ r := by
    refine (Submodule.finrank_mono fun p hp => ?_).trans hcount'
    refine mem_freeSol_tab (E := E) (Ω' := Ω') (h₀ := h₀) hy₀ (fun u hu => hu.2)
      fun h hh y hy => ?_
    obtain ⟨z, hz, h1, h2⟩ := hpoint h y (fun t => (hh t).1) hy
    have h3 : condMap_tab S N M N₀ M₀ S' g E lam₁ (pt none z) (fun t => pt (some t) z) p = 0 := by
      have h4 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hp ⟨z, hz⟩)
      exact (DFunLike.congr_fun (eΦ lam₁ hlam₁ z hz) p).trans h4
    rw [h1, show (fun t => pt (some t) z) = fun t => (Function.update h₀ t₁ (h t), y₀) from
      funext h2] at h3
    exact h3
  -- so for arbitrarily large `λ` it is not larger with `y = w_λ(h)`
  obtain ⟨z₂, hz₂, hz₂', -⟩ := hpoint h₀ y₀ hh₀ hy₀
  have key := hF.exists_finrank_iInf_ker_le S₀ Φ hΦ r lam₁ hlam₁ hker₁ S'
    (fun a z => g a (pt none z))
    (fun a ha => (hg a ha).comp ((pt none).analyticOnNhd _) (hpt none)) lam₁ hlam₁ z₂ hz₂
    (by rw [hz₂']; exact hg0)
  refine (key.and_eventually (hmem.and (hwf.and (eventually_gt_atTop 0)))).mono ?_
  rintro lam ⟨⟨hr, x₀, hx₀, hgx⟩, hml, hwl, hl⟩
  -- from here on `λ` is fixed, and everything is analytic in the words
  have hptx : ∀ (x : Fin n → X₀) k, pt k (x, fun k => wf lam (x ∘ c k))
      = (x ∘ e ∘ ctx_tab t₁ k, wf lam (x ∘ e ∘ ctx_tab t₁ k)) := by
    intro x k
    refine Prod.ext rfl ?_
    show wf lam (x ∘ e ∘ ctx_tab t₁ (e'.symm (e' k))) = _
    rw [Equiv.symm_apply_apply]
  let G : (T → X₀) → ℝ := fun h => laurentSum S' g lam (h, wf lam h)
  have hG : AnalyticOnNhd ℝ G {h | ∀ t, h t ∈ Ω} := by
    refine Finset.analyticOnNhd_fun_sum _ fun a ha => ?_
    have h1 := (hg a ha).comp₂ analyticOnNhd_id hwl fun h hh => ⟨hh, hml h hh⟩
    exact (analyticOnNhd_const (v := lam ^ a)).smul h1
  have hG0 : ∃ h : T → X₀, (∀ t, h t ∈ Ω) ∧ G h ≠ 0 := by
    refine ⟨x₀ ∘ e ∘ ctx_tab t₁ none, fun t => hx₀ _, ?_⟩
    rw [hptx x₀ none] at hgx
    exact hgx
  have hf : ContinuousOn (fun x : Fin n → X₀ =>
      ∑ a ∈ S₀, lam ^ a • Φ a (x, fun k => wf lam (x ∘ c k))) {x | ∀ v, x v ∈ Ω} := by
    have h1 : ContinuousOn (fun x : Fin n → X₀ =>
        (x, fun k => wf lam (x ∘ c k))) {x | ∀ v, x v ∈ Ω} := by
      refine continuousOn_id.prodMk (continuousOn_pi.2 fun k => ?_)
      refine hwl.continuousOn.comp (f := fun x => x ∘ c k) ?_ fun x hx t => hx _
      exact (continuous_pi fun t => continuous_apply (c k t)).continuousOn
    refine continuousOn_finsetSum _ fun a ha => ?_
    have h2 : ContinuousOn (fun x : Fin n → X₀ => Φ a (x, fun k => wf lam (x ∘ c k)))
        {x | ∀ v, x v ∈ Ω} :=
      (hΦ a ha).continuousOn.comp h1 fun x hx => ⟨hx, fun k => hml _ fun t => hx _⟩
    exact h2.const_smul (lam ^ a)
  -- the words of the table
  obtain ⟨Q, hQ0, hQΩ, hQG, hQp⟩ := exists_words_tab hΩ hΩc t₁ hG hG0 hf
  refine ⟨Q.card, fun V _ hV => ?_⟩
  obtain ⟨x, hxQ, hQx⟩ := exists_table_of_words_tab hQ0 hV
  refine ⟨x, fun v => hQΩ _ (hxQ v), ?_⟩
  -- every context of the table gives the direction of its word at `t₁`
  have hdet : ∀ q ∈ tableSol S N M N₀ M₀ wf lam x, ∀ c : T → V,
      laurentSum S' g lam (x ∘ c, wf lam (x ∘ c)) • q.2 (c t₁)
        = laurentSum S' E lam (x ∘ c, wf lam (x ∘ c)) q.1 := by
    intro q hq c
    have h1 : ∀ t, (x ∘ c) t ∈ Ω := fun t => hQΩ _ (hxQ _)
    exact helim lam hl (x ∘ c) h1 _ (hml _ h1) q.1 (q.2 ∘ c) (fun t => hq.1 (c t)) (hq.2 c)
  -- the directions `p` of the solutions on the table lie in the common kernel
  have hker : ∀ q : tableSol S N M N₀ M₀ wf lam x,
      q.1.1 ∈ (⨅ h : {x : Fin n → X₀ | ∀ v, x v ∈ Ω}, LinearMap.ker
        (∑ a ∈ S₀, lam ^ a • Φ a (h, fun k => wf lam (h.1 ∘ c k))).toLinearMap :
          Submodule ℝ W₀) := by
    rintro ⟨q, hq⟩
    refine (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_
    refine hQp q.1 (fun x' hx' => ?_) h.1 h.2
    -- a tuple of words of `Q` is a tuple of words of the table
    choose w hw using fun v => hQx _ (hx' v)
    obtain rfl : x ∘ w = x' := funext hw
    have hz : ((x ∘ w, fun k => wf lam ((x ∘ w) ∘ c k)) :
        (Fin n → X₀) × (Fin m → Y)) ∈ D :=
      ⟨fun v => hQΩ _ (hx' v), fun k => hml _ fun t => hQΩ _ (hx' _)⟩
    have h1 := condMap_eq_zero_tab hq (hdet q hq) (w ∘ e ∘ ctx_tab t₁ none)
      (fun t => w ∘ e ∘ ctx_tab t₁ (some t)) fun t => by simp [ctx_tab]
    have h2 := DFunLike.congr_fun (eΦ lam hl _ hz) q.1
    beta_reduce at h2
    simp only [hptx] at h2
    exact h2.symm.trans h1
  -- and they determine the solutions
  let π : tableSol S N M N₀ M₀ wf lam x →ₗ[ℝ] (⨅ h :
      {x : Fin n → X₀ | ∀ v, x v ∈ Ω}, LinearMap.ker
        (∑ a ∈ S₀, lam ^ a • Φ a (h, fun k => wf lam (h.1 ∘ c k))).toLinearMap :
          Submodule ℝ W₀) :=
    LinearMap.codRestrict _ ((LinearMap.fst ℝ W₀ (V → P)).comp (Submodule.subtype _)) hker
  refine (LinearMap.finrank_le_finrank_of_injective (f := π) ?_).trans hr
  refine (injective_iff_map_eq_zero π).2 ?_
  rintro ⟨q, hq⟩ hq0
  have h1 : q.1 = 0 := congrArg Subtype.val hq0
  refine Subtype.ext (Prod.ext h1 (funext fun v => ?_))
  -- the word `x v` stands at `t₁` in a context `c` of the table with `G ≠ 0`, and `c t₁ = v`
  obtain ⟨h, hhQ, hh1, hhG⟩ := hQG _ (hxQ v)
  choose w hw using fun t => hQx _ (hhQ t)
  have h2 : x ∘ Function.update w t₁ v = h := by
    funext t
    by_cases ht : t = t₁
    · subst ht
      show x (Function.update w t v t) = h t
      rw [Function.update_self, hh1]
    · show x (Function.update w t₁ v t) = h t
      rw [Function.update_of_ne ht, hw]
  have h3 := hdet q hq (Function.update w t₁ v)
  rw [h2, Function.update_self, h1, map_zero] at h3
  exact (smul_eq_zero.1 h3).resolve_left hhG

end Skips
