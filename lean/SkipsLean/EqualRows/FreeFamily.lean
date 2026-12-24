import SkipsLean.Imports
import SkipsLean.Generic.AnalyticZeroSet

/-!
# Free families

Paper (dimension paper), Lemma D.4 "Free variables": `FreeFamily` is the property of part (i), and
`FreeFamily.exists_finrank_iInf_ker_le` is part (ii). The weights of a block depend on a number `λ
→ ∞`, and its output and the derivative of its output are Laurent polynomials in `λ` whose
coefficients are analytic in the hidden state `h` and in some numbers `w = w_λ(h)`, such as the
attention weights. The family `w_λ` is free if such expressions, at any number of hidden states
together, vanish identically as soon as, at every choice of the hidden states, they vanish at
`w = w_λ(h)` for all large `λ`. Then the common kernel of linear maps of this form is, for some
large `λ`, no larger than with `w` as a free variable.
-/

namespace Skips

open Filter
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **The family `w_λ` is free on `B × W`.** For all `m` and all analytic `ψ_a` on `(B × W)^m`:
when `∑_a λ^a ψ_a((h_i, w_λ(h_i))_i) = 0` for all `h_1, …, h_m ∈ B` and all large `λ`, every `ψ_a`
vanishes on `(B × W)^m`. How large `λ` has to be may depend on `h_1, …, h_m`. And for large `λ` all
`w_λ(h)`, `h ∈ B`, lie in `W`. -/
structure FreeFamily (B : Set X) (W : Set Y) (wf : ℝ → X → Y) : Prop where
  mem : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B, wf lam h ∈ W
  free : ∀ (m : ℕ) (S : Finset ℤ) (ψ : ℤ → (Fin m → X × Y) → ℝ),
    (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) {p | ∀ i, p i ∈ B ×ˢ W}) →
    (∀ h : Fin m → X, (∀ i, h i ∈ B) → ∀ᶠ lam : ℝ in atTop,
      ∑ a ∈ S, lam ^ a * ψ a (fun i => (h i, wf lam (h i))) = 0) →
    ∀ a ∈ S, ∀ p : Fin m → X × Y, (∀ i, p i ∈ B ×ˢ W) → ψ a p = 0

/-! ### Laurent polynomials in `λ` with analytic coefficients -/

/-- Helper: `f(λ, p) = ∑_a λ^a ψ_a(p)` for `λ > 0` and `p ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_ff {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Set Z)
    (f : ℝ → Z → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → ℝ), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ p ∈ D, f lam p = ∑ a ∈ S, lam ^ a * ψ a p

section Laurent

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}

private theorem isLaurent_const_ff (c : ℝ) : IsLaurent_ff D fun _ _ => c :=
  ⟨{0}, fun _ _ => c, fun _ _ => analyticOnNhd_const, fun lam _ p _ => by simp⟩

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_ff.add {f g : ℝ → Z → ℝ} (hf : IsLaurent_ff D f)
    (hg : IsLaurent_ff D g) : IsLaurent_ff D fun lam p => f lam p + g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a p => (if a ∈ S then ψ a p else 0) + (if a ∈ S' then ψ' a p else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl p hp => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: products of two Laurent polynomials. -/
private theorem IsLaurent_ff.mul {f g : ℝ → Z → ℝ} (hf : IsLaurent_ff D f)
    (hg : IsLaurent_ff D g) : IsLaurent_ff D fun lam p => f lam p * g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c p => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, ψ q.1 p * ψ' q.2 p,
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl p hp => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact (hψ _ h1.1).mul (hψ' _ h1.2)
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← (Finset.mem_filter.1 hq).2, zpow_add₀ hl.ne']
    ring

private theorem isLaurent_sum_ff {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_ff D (f i)) : IsLaurent_ff D fun lam p => ∑ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_ff (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem isLaurent_prod_ff {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_ff D (f i)) : IsLaurent_ff D fun lam p => ∏ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_ff (D := D) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: the determinant of a matrix of Laurent polynomials. -/
private theorem isLaurent_det_ff {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Z → Matrix n n ℝ} (hM : ∀ i j, IsLaurent_ff D fun lam p => M lam p i j) :
    IsLaurent_ff D fun lam p => (M lam p).det := by
  simp only [Matrix.det_apply']
  exact isLaurent_sum_ff _ fun σ _ => (isLaurent_const_ff _).mul
    (isLaurent_prod_ff _ fun i _ => hM (σ i) i)

/-- Helper: at a fixed point, a Laurent polynomial is analytic in `λ > 0`. -/
private theorem IsLaurent_ff.analyticOnNhd {f : ℝ → Z → ℝ} (hf : IsLaurent_ff D f) {p : Z}
    (hp : p ∈ D) : AnalyticOnNhd ℝ (fun lam => f lam p) (Set.Ioi 0) := by
  obtain ⟨S, ψ, -, ef⟩ := hf
  have h : AnalyticOnNhd ℝ (fun lam : ℝ => ∑ a ∈ S, lam ^ a * ψ a p) (Set.Ioi 0) :=
    Finset.analyticOnNhd_fun_sum _ fun a _ x hx =>
      ((analyticAt_id (𝕜 := ℝ) (z := x)).zpow (n := a) (ne_of_gt hx)).mul analyticAt_const
  exact h.congr isOpen_Ioi fun lam hl => (ef lam hl p hp).symm

/-- Helper: a Laurent polynomial at points that depend on `p` through a continuous linear map. -/
private theorem IsLaurent_ff.comp {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    {f : ℝ → Z → ℝ} (hf : IsLaurent_ff D f) {D' : Set Z'} (l : Z' →L[ℝ] Z)
    (hl : Set.MapsTo l D' D) : IsLaurent_ff D' fun lam p => f lam (l p) := by
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  exact ⟨S, fun a p => ψ a (l p), fun a ha => (hψ a ha).comp (l.analyticOnNhd _) hl,
    fun lam h p hp => ef lam h _ (hl hp)⟩

end Laurent

/-- Helper: in a finite-dimensional space, finitely many submodules of a family have the same
intersection as the whole family. -/
private theorem exists_finset_iInf_eq_ff {V ι : Type*} [AddCommGroup V] [Module ℝ V]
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

/-- Helper: a subspace that meets a complement of `K` only in `0` has at most the dimension of
`K`. -/
private theorem finrank_le_of_disjoint_compl_ff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {K C N : Submodule ℝ V} (hC : IsCompl K C) (hN : N ⊓ C = ⊥) :
    Module.finrank ℝ N ≤ Module.finrank ℝ K := by
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq N C
  have h3 := Submodule.finrank_le (N ⊔ C)
  rw [hN, finrank_bot] at h2
  omega

/-- **Lemma D.4 (ii) of the dimension paper.** Let `𝓛(λ, h, w) = ∑_a λ^a Φ_a(h, w)` be linear maps
on a finite-dimensional space `V`, with `Φ_a` analytic on `B × W`, and let `w_λ` be free on `B ×
W`. If for one `λ₁ > 0` the common kernel of all `𝓛(λ₁, h, w)` has dimension at most `r`, then for
arbitrarily large `λ` the common kernel of the `𝓛(λ, h, w_λ(h))`, `h ∈ B`, has dimension at most
`r`. At the same `λ`, a second expression `∑_a λ^a g_a(h, w)` that is not zero for some `λ₂ > 0`
and some `(h, w)` is not zero at `(h, w_λ(h))` for some `h ∈ B`. -/
theorem FreeFamily.exists_finrank_iInf_ker_le {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set X} {W : Set Y} {wf : ℝ → X → Y} (hfree : FreeFamily B W wf) (S : Finset ℤ)
    (Φ : ℤ → X × Y → V →L[ℝ] E) (hΦ : ∀ a ∈ S, AnalyticOnNhd ℝ (Φ a) (B ×ˢ W)) (r : ℕ)
    (lam₁ : ℝ) (hlam₁ : 0 < lam₁)
    (hr : Module.finrank ℝ
      (⨅ p : (B ×ˢ W : Set (X × Y)), LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p).toLinearMap :
        Submodule ℝ V) ≤ r)
    (S' : Finset ℤ) (g : ℤ → X × Y → ℝ) (hg : ∀ a ∈ S', AnalyticOnNhd ℝ (g a) (B ×ˢ W))
    (lam₂ : ℝ) (hlam₂ : 0 < lam₂) (p₂ : X × Y) (hp₂ : p₂ ∈ B ×ˢ W)
    (hg₂ : ∑ a ∈ S', lam₂ ^ a * g a p₂ ≠ 0) :
    ∃ᶠ lam : ℝ in atTop,
      Module.finrank ℝ
        (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)).toLinearMap :
          Submodule ℝ V) ≤ r ∧
      ∃ h ∈ B, ∑ a ∈ S', lam ^ a * g a (h, wf lam h) ≠ 0 := by
  classical
  -- `J(λ, q)`, `q` a tuple of points: the values of the maps at the points, on the complement `C`
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl
    (⨅ p : (B ×ˢ W : Set (X × Y)), LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p).toLinearMap :
      Submodule ℝ V)
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq_ff
    fun p : (B ×ˢ W : Set (X × Y)) => LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p).toLinearMap
  let m := s.card
  let ι : Fin m ≃ s := s.equivFin.symm
  let J : ℝ → (Fin m → X × Y) → C →ₗ[ℝ] (Fin m → E) := fun lam q =>
    LinearMap.pi fun i => (∑ a ∈ S, lam ^ a • Φ a (q i)).toLinearMap ∘ₗ C.subtype
  have hJ : ∀ lam q (c : C) i, J lam q c i = ∑ a ∈ S, lam ^ a • Φ a (q i) c := by
    intro lam q c i
    show (∑ a ∈ S, lam ^ a • Φ a (q i)) (c : V) = _
    rw [_root_.sum_apply]
    rfl
  -- `J` is injective at `λ₁` and finitely many points `q₁`
  let q₁ : Fin m → X × Y := fun i => ((ι i : (B ×ˢ W : Set (X × Y))) : X × Y)
  have hq₁ : ∀ i, q₁ i ∈ B ×ˢ W := fun i => (ι i : (B ×ˢ W : Set (X × Y))).2
  have hinj₁ : LinearMap.ker (J lam₁ q₁) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    have h1 : (c : V) ∈ (⨅ p : (B ×ˢ W : Set (X × Y)),
        LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p).toLinearMap : Submodule ℝ V) := by
      rw [← hs]
      refine (Submodule.mem_iInf _).2 fun p => (Submodule.mem_iInf _).2 fun hp => ?_
      have h2 := congrFun (LinearMap.mem_ker.1 hc) (ι.symm ⟨p, hp⟩)
      have h3 : q₁ (ι.symm ⟨p, hp⟩) = p := by
        show ((ι (ι.symm ⟨p, hp⟩) : (B ×ˢ W : Set (X × Y))) : X × Y) = p
        rw [Equiv.apply_symm_apply]
      have h4 : (∑ a ∈ S, lam₁ ^ a • Φ a (q₁ (ι.symm ⟨p, hp⟩))) (c : V) = 0 := h2
      rw [h3] at h4
      exact h4
    have h5 : (c : V) ∈ (⊥ : Submodule ℝ V) := by
      rw [← hC.inf_eq_bot]; exact ⟨h1, c.2⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 h5)
  -- with a left inverse `K`, the determinant `Δ(λ, q)` of `K ∘ J(λ, q)`
  obtain ⟨K, hK⟩ := (J lam₁ q₁).exists_leftInverse_of_injective hinj₁
  let b := Module.finBasis ℝ C
  let Δ : ℝ → (Fin m → X × Y) → ℝ := fun lam q => (LinearMap.toMatrix b b (K ∘ₗ J lam q)).det
  have hΔ₁ : Δ lam₁ q₁ ≠ 0 := by
    show (LinearMap.toMatrix b b (K ∘ₗ J lam₁ q₁)).det ≠ 0
    rw [hK, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  have hΔinj : ∀ lam q, Δ lam q ≠ 0 → LinearMap.ker (J lam q) = ⊥ := by
    intro lam q h
    have hdet : LinearMap.det (K ∘ₗ J lam q) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b]
      exact h
    have hinj := ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
    rw [LinearMap.coe_comp] at hinj
    exact LinearMap.ker_eq_bot.2 hinj.of_comp
  -- `Δ` is a Laurent polynomial in `λ` with analytic coefficients
  have hΔL : IsLaurent_ff {q : Fin m → X × Y | ∀ i, q i ∈ B ×ˢ W} Δ := by
    refine isLaurent_det_ff fun i j => ⟨S, fun a q => LinearMap.toContinuousLinearMap
      (b.coord i ∘ₗ K) (fun l => Φ a (q l) (b j : V)), fun a ha => ?_, fun lam _ q _ => ?_⟩
    · refine (ContinuousLinearMap.analyticOnNhd _ Set.univ).comp (AnalyticOnNhd.pi fun l => ?_)
        (Set.mapsTo_univ _ _)
      intro q hq
      have h1 : AnalyticAt ℝ (fun q : Fin m → X × Y => Φ a (q l)) q :=
        (hΦ a ha _ (hq l)).comp_of_eq
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X × Y) l).analyticAt q) rfl
      have h2 := ((ContinuousLinearMap.apply ℝ E (b j : V)).analyticAt _).comp h1
      exact h2
    · beta_reduce
      rw [LinearMap.toMatrix_apply]
      show b.coord i (K (J lam q (b j))) = ∑ a ∈ S, lam ^ a * (b.coord i ∘ₗ K) _
      have h1 : J lam q (b j) = ∑ a ∈ S, lam ^ a • fun l => Φ a (q l) (b j : V) := by
        funext l
        rw [hJ, Finset.sum_apply]
        rfl
      rw [h1, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      rfl
  have hGL : IsLaurent_ff (B ×ˢ W) fun lam p => ∑ a ∈ S', lam ^ a * g a p :=
    ⟨S', g, hg, fun _ _ _ _ => rfl⟩
  -- the product of `Δ` and of the second expression, at `m + 1` points
  let linit : (Fin (m + 1) → X × Y) →L[ℝ] (Fin m → X × Y) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
  let llast : (Fin (m + 1) → X × Y) →L[ℝ] X × Y := ContinuousLinearMap.proj (Fin.last m)
  have hPL := (hΔL.comp (D' := {q : Fin (m + 1) → X × Y | ∀ i, q i ∈ B ×ˢ W}) linit
    fun q hq i => hq i.castSucc).mul (hGL.comp llast fun q hq => hq (Fin.last m))
  obtain ⟨S₀, ψ, hψ, eψ⟩ := hPL
  -- otherwise this product vanishes at `w = w_λ` for all large `λ`
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hzero := hfree.free (m + 1) S₀ ψ hψ (fun h hh => by
    filter_upwards [hcon, hfree.mem, eventually_gt_atTop 0] with lam h1 h2 h3
    rw [← eψ lam h3 _ fun i => ⟨hh i, h2 _ (hh i)⟩]
    by_contra hne
    obtain ⟨hne1, hne2⟩ := mul_ne_zero_iff.1 hne
    refine h1 ⟨?_, h (Fin.last m), hh _, hne2⟩
    refine (finrank_le_of_disjoint_compl_ff hC ?_).trans hr
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    have h4 : (⟨c, hc.2⟩ : C) ∈ LinearMap.ker
        (J lam (linit fun i => (h i, wf lam (h i)))) := by
      refine LinearMap.mem_ker.2 (funext fun i => ?_)
      exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hc.1 ⟨h i.castSucc, hh _⟩)
    rw [hΔinj _ _ hne1] at h4
    exact congrArg Subtype.val ((Submodule.mem_bot ℝ).1 h4))
  -- so the product vanishes for all `λ > 0` and all points
  have hprod : ∀ lam : ℝ, lam ∈ Set.Ioi 0 → Δ lam q₁ * ∑ a ∈ S', lam ^ a * g a p₂ = 0 := by
    intro lam hl
    let q : Fin (m + 1) → X × Y := Fin.snoc (α := fun _ => X × Y) q₁ p₂
    have hq : ∀ i, q i ∈ B ×ˢ W := by
      refine Fin.lastCases ?_ fun i => ?_
      · simpa only [q, Fin.snoc_last] using hp₂
      · simpa only [q, Fin.snoc_castSucc] using hq₁ i
    have e := (eψ lam hl q hq).trans
      (Finset.sum_eq_zero fun a ha => by rw [hzero a ha q hq, mul_zero])
    beta_reduce at e
    have e1 : linit q = q₁ := funext fun i => by
      show q i.castSucc = q₁ i
      simp only [q, Fin.snoc_castSucc]
    have e2 : llast q = p₂ := by
      show q (Fin.last m) = p₂
      simp only [q, Fin.snoc_last]
    rw [e1, e2] at e
    exact e
  -- a product of two analytic functions of `λ > 0` that are not zero somewhere is not zero
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hΔL.analyticOnNhd hq₁)
    (hGL.analyticOnNhd hp₂) hprod isPreconnected_Ioi with h | h
  · exact hΔ₁ (h lam₁ hlam₁)
  · exact hg₂ (h lam₂ hlam₂)

end Skips
