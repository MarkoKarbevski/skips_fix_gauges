import Diffusion.Skipless.Defs
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# One layer in front of good weights

Paper, Appendix B.2, the case without skips, which follows the companion paper (Appendix D,
Proposition D.3 "The step"): "Weights that are good at `k + 1` become good at `k` with suitable
weights of block `k + 1`". The statement here is for any network `G` after the layer and for any
layer with `LayerData`.

* `Good.exists_prepend`: the step.

The proof. Let `G` have the good weights `p`, and let `U` be the open and dense set of the hidden
states `h` at which the derivative of `G(p, ·)` is one-to-one. A pair `(Z, (ω, η))` of `flatAfter`
for the network with the layer `s` in front satisfies `𝐃G(p, o)[η, ȯ] = 0`, where `o` is the output
of `s` and `ȯ` its derivative along `(h Z, ω)`. For large `λ` the numbers of the layer can be taken
as free (`Skips.FreeFamily.exists_finrank_iInf_ker_le`). With free numbers `ȯ` is a function of `o`
alone where `o ∈ U`, so `ȯ = o Z'` by `FreeCount`, and `(Z', η)` lies in `flatAfter G p`.
-/

namespace Diffusion

open Matrix Skips Filter
open HyperLatent (LayerSpec)
open scoped Matrix.Norms.Elementwise Topology

/-! ### Helpers: families of linear maps -/

/-- `x ↦ 𝐃f(a(x)) (b(x))` is analytic. -/
private theorem analyticAt_fderiv_apply_st {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace F] {f : E → F} {a : G → E} {b : G → E} {x : G}
    (hf : AnalyticAt ℝ f (a x)) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => fderiv ℝ f (a y) (b y)) x := by
  have h1 := hf.fderiv.comp ha
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp₂ h1 hb

/-- A linear map `J` is injective if `K ∘ J` has a determinant `≠ 0` for some `K`. -/
private theorem injective_of_det_ne_zero_st {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {J : E →ₗ[ℝ] F} {K : F →ₗ[ℝ] E} (h : (LinearMap.toMatrix b b (K ∘ₗ J)).det ≠ 0) :
    Function.Injective J := by
  rw [LinearMap.det_toMatrix] at h
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hinj := ((Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))).1
  rw [LinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- An entry of the matrix of `K ∘ J x` is analytic in `x` if `J x` is, at every vector. -/
private theorem analyticOnNhd_entry_st {X E F ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (K : F →ₗ[ℝ] E) {D : Set X} {J : X → E →ₗ[ℝ] F}
    (hJ : ∀ w, AnalyticOnNhd ℝ (fun x => J x w) D) (i j : ι) :
    AnalyticOnNhd ℝ (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j) D := by
  have e : (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j)
      = fun x => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K) (J x (b j)) := by
    funext x
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [e]
  intro x hx
  have hc := ((LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K)).analyticAt _).comp (hJ (b j) x hx)
  exact hc

/-- An analytic family of linear maps on a connected open set `D` that is injective at one point
of `D` is injective on an open set `V ⊆ D` that meets every open set that meets `D`. -/
private theorem exists_open_injective_st {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set X} (hDo : IsOpen D) (hDc : IsPreconnected D) {J : X → E →ₗ[ℝ] F}
    (hJ : ∀ w, AnalyticOnNhd ℝ (fun x => J x w) D) {x₀ : X} (hx₀ : x₀ ∈ D)
    (h₀ : Function.Injective (J x₀)) :
    ∃ V : Set X, IsOpen V ∧ V ⊆ D ∧ (∀ x ∈ V, Function.Injective (J x)) ∧
      ∀ O : Set X, IsOpen O → (O ∩ D).Nonempty → (O ∩ V).Nonempty := by
  -- a left inverse `K` of `J x₀`, and the determinant `φ x` of `K ∘ J x`
  obtain ⟨K, hK⟩ := (J x₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h₀)
  let b := Module.finBasis ℝ E
  let φ : X → ℝ := fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det
  have hφ : AnalyticOnNhd ℝ φ D := by
    show AnalyticOnNhd ℝ (fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det) D
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => analyticOnNhd_entry_st b K hJ (σ i) i)
  have hφ₀ : φ x₀ = 1 := by
    show (LinearMap.toMatrix b b (K ∘ₗ J x₀)).det = 1
    rw [hK, LinearMap.toMatrix_id, Matrix.det_one]
  refine ⟨D ∩ φ ⁻¹' {0}ᶜ, hφ.continuousOn.isOpen_inter_preimage hDo isOpen_compl_singleton,
    Set.inter_subset_left, fun x hx => injective_of_det_ne_zero_st b hx.2, ?_⟩
  -- if `φ` vanished on a nonempty open subset of `D`, it would vanish on `D`
  rintro O hO ⟨y, hyO, hyD⟩
  by_contra hne
  have hzero : φ =ᶠ[𝓝 y] 0 :=
    Filter.eventually_of_mem ((hO.inter hDo).mem_nhds ⟨hyO, hyD⟩) fun x hx => by
      by_contra hx'
      exact hne ⟨x, hx.1, hx.2, hx'⟩
  have h1 := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hyD hzero hx₀
  rw [hφ₀] at h1
  exact one_ne_zero h1

/-- `h ↦ h Z` is analytic. -/
private theorem analyticAt_mul_const_st {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) (h : Matrix l m ℝ) : AnalyticAt ℝ (fun h : Matrix l m ℝ => h * Z) h :=
  (LinearMap.toContinuousLinearMap (mulRightLinearMap l ℝ Z)).analyticAt h

/-- `K ∘ ∑_a c_a M_a = ∑_a c_a (K ∘ M_a)`. -/
private theorem comp_sum_smul_st {V E F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] (K : E →ₗ[ℝ] F) (S : Finset ℤ) (c : ℤ → ℝ)
    (M : ℤ → V →ₗ[ℝ] E) : K ∘ₗ ∑ a ∈ S, c a • M a = ∑ a ∈ S, c a • (K ∘ₗ M a) := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]

/-! ### Helpers: Laurent polynomials in `λ` with analytic coefficients -/

/-- `f(λ, p) = ∑_a λ^a ψ_a(p)` for `λ > 0` and `p ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_st {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Set Z)
    (f : ℝ → Z → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → ℝ), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ p ∈ D, f lam p = ∑ a ∈ S, lam ^ a * ψ a p

section Laurent_st


variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}

/-- A constant is a Laurent polynomial. -/
private theorem isLaurent_const_st (c : ℝ) : IsLaurent_st D fun _ _ => c :=
  ⟨{0}, fun _ _ => c, fun _ _ => analyticOnNhd_const, fun lam _ p _ => by simp⟩

/-- Sums of two Laurent polynomials. -/
private theorem IsLaurent_st.add {f g : ℝ → Z → ℝ} (hf : IsLaurent_st D f)
    (hg : IsLaurent_st D g) : IsLaurent_st D fun lam p => f lam p + g lam p := by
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

/-- Products of two Laurent polynomials. -/
private theorem IsLaurent_st.mul {f g : ℝ → Z → ℝ} (hf : IsLaurent_st D f)
    (hg : IsLaurent_st D g) : IsLaurent_st D fun lam p => f lam p * g lam p := by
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

/-- Finite sums of Laurent polynomials. -/
private theorem isLaurent_sum_st {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_st D (f i)) : IsLaurent_st D fun lam p => ∑ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_st (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Finite products of Laurent polynomials. -/
private theorem isLaurent_prod_st {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_st D (f i)) : IsLaurent_st D fun lam p => ∏ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_st (D := D) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The determinant of a matrix of Laurent polynomials. -/
private theorem isLaurent_det_st {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Z → Matrix n n ℝ} (hM : ∀ i j, IsLaurent_st D fun lam p => M lam p i j) :
    IsLaurent_st D fun lam p => (M lam p).det := by
  simp only [Matrix.det_apply']
  exact isLaurent_sum_st _ fun σ _ => (isLaurent_const_st _).mul
    (isLaurent_prod_st _ fun i _ => hM (σ i) i)

end Laurent_st

/-- A family of linear maps that is analytic at every vector, applied to an analytic vector. -/
private theorem analyticAt_clm_apply_st {X X' E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : X' → E →L[ℝ] F} {a : X → X'} {b : X → E} {x : X}
    (hD : ∀ q, AnalyticAt ℝ (fun p => D p q) (a x)) (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (fun y => D (a y) (b y)) x := by
  let e := Module.finBasis ℝ E
  have h1 : (fun y => D (a y) (b y))
      = fun y => ∑ i, LinearMap.toContinuousLinearMap (e.coord i) (b y) • D (a y) (e i) := by
    funext y
    conv_lhs => rw [← e.sum_repr (b y), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (((LinearMap.toContinuousLinearMap (e.coord i)).analyticAt _).comp hb).smul
      ((hD (e i)).comp ha)

/-- A family of linear maps on a finite-dimensional space is analytic if its values at
every vector are. -/
private theorem analyticAt_clm_of_apply_st {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : X → E →L[ℝ] F} {x : X} (hD : ∀ q, AnalyticAt ℝ (fun p => D p q) x) :
    AnalyticAt ℝ D x := by
  let e := Module.finBasis ℝ E
  have h1 : D = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap (e.coord i)) (D y (e i)) := by
    funext y
    refine ContinuousLinearMap.ext fun q => ?_
    rw [_root_.sum_apply]
    conv_lhs => rw [← e.sum_repr q, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap (e.coord i))).analyticAt _).comp (hD (e i))

/-- A finite sum `∑_a c_a D_a` of linear maps at a vector. -/
private theorem sum_smul_clm_apply_st {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] (S : Finset ℤ) (c : ℤ → ℝ)
    (D : ℤ → E →L[ℝ] F) (q : E) : (∑ a ∈ S, c a • D a) q = ∑ a ∈ S, c a • D a q := by
  rw [_root_.sum_apply]
  rfl

/-- The lemma "Dimension" for linear maps that are analytic at every vector. -/
private theorem freeFamily_finrank_st {X Y V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set X} {W : Set Y} {wf : ℝ → X → Y} (hfree : FreeFamily B W wf) (S : Finset ℤ)
    (Φ : ℤ → X × Y → V →ₗ[ℝ] E)
    (hΦ : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun x => Φ a x q) (B ×ˢ W)) (r : ℕ)
    (lam₁ : ℝ) (hlam₁ : 0 < lam₁)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ W : Set (X × Y)),
      LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p) : Submodule ℝ V) ≤ r)
    (S' : Finset ℤ) (g : ℤ → X × Y → ℝ) (hg : ∀ a ∈ S', AnalyticOnNhd ℝ (g a) (B ×ˢ W))
    (lam₂ : ℝ) (hlam₂ : 0 < lam₂) (p₂ : X × Y) (hp₂ : p₂ ∈ B ×ˢ W)
    (hg₂ : ∑ a ∈ S', lam₂ ^ a * g a p₂ ≠ 0) :
    ∃ᶠ lam : ℝ in atTop,
      Module.finrank ℝ (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)) :
          Submodule ℝ V) ≤ r ∧
      ∃ h ∈ B, ∑ a ∈ S', lam ^ a * g a (h, wf lam h) ≠ 0 := by
  have e : ∀ (lam : ℝ) (x : X × Y),
      (∑ a ∈ S, lam ^ a • LinearMap.toContinuousLinearMap (Φ a x)).toLinearMap
        = ∑ a ∈ S, lam ^ a • Φ a x := by
    intro lam x
    ext q
    refine (sum_smul_clm_apply_st S (fun a => lam ^ a) _ q).trans ?_
    rw [LinearMap.sum_apply]
    rfl
  have h1 := hfree.exists_finrank_iInf_ker_le S
    (fun a x => LinearMap.toContinuousLinearMap (Φ a x))
    (fun a ha x hx => analyticAt_clm_of_apply_st fun q => hΦ a ha q x hx) r lam₁ hlam₁
    ((congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
      (iInf_congr fun p : (B ×ˢ W : Set (X × Y)) =>
        congrArg LinearMap.ker (e lam₁ p))).trans_le hr)
    S' g hg lam₂ hlam₂ p₂ hp₂ hg₂
  refine h1.mono fun lam h2 => ⟨?_, h2.2⟩
  exact (congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
    (iInf_congr fun h : B => congrArg LinearMap.ker (e lam (h, wf lam h)))).symm.trans_le h2.1

/-- A family of linear maps `∑_a λ^a M_a(x)` that is injective at `λ₂` and `x₂` is injective where a
Laurent polynomial in `λ` with analytic coefficients does not vanish, and this one does not vanish
at `λ₂` and `x₂`. -/
private theorem exists_laurent_injective_st {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D : Set X} (S : Finset ℤ)
    {M : ℤ → X → E →ₗ[ℝ] F} (hM : ∀ a ∈ S, ∀ u, AnalyticOnNhd ℝ (fun x => M a x u) D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) {x₂ : X} (hx₂ : x₂ ∈ D)
    (h₂ : Function.Injective ⇑(∑ a ∈ S, lam₂ ^ a • M a x₂)) :
    ∃ (S' : Finset ℤ) (g : ℤ → X → ℝ), (∀ a ∈ S', AnalyticOnNhd ℝ (g a) D) ∧
      ∑ a ∈ S', lam₂ ^ a * g a x₂ ≠ 0 ∧ ∀ lam : ℝ, 0 < lam → ∀ x ∈ D,
        ∑ a ∈ S', lam ^ a * g a x ≠ 0 → Function.Injective ⇑(∑ a ∈ S, lam ^ a • M a x) := by
  -- a left inverse `K` at `(λ₂, x₂)`, and the determinant of `K ∘ ∑_a λ^a M_a(x)`
  obtain ⟨K, hK⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h₂)
  let b := Module.finBasis ℝ E
  have hdet : IsLaurent_st D fun lam x =>
      (LinearMap.toMatrix b b (K ∘ₗ ∑ a ∈ S, lam ^ a • M a x)).det := by
    refine isLaurent_det_st fun i j => ⟨S, fun a x => LinearMap.toMatrix b b (K ∘ₗ M a x) i j,
      fun a ha => analyticOnNhd_entry_st b K (hM a ha) i j, fun lam _ x _ => ?_⟩
    simp only [comp_sum_smul_st, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
  obtain ⟨S', g, hg, eg⟩ := hdet
  refine ⟨S', g, hg, ?_, fun lam hlam x hx hne => ?_⟩
  · rw [← eg lam₂ hlam₂ x₂ hx₂]
    beta_reduce
    rw [hK, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  · rw [← eg lam hlam x hx] at hne
    exact injective_of_det_ne_zero_st b hne

/-! ### Helpers: the network after the layer -/

variable {T d dOut : Type} [Fintype T] [Fintype d] [Fintype dOut]
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ Q] in
/-- **The chain rule** for the layer `s` in front of `G`. -/
private theorem fderiv_prepend_st {s : LayerSpec T d} {ε : ℝ} (hε : 0 < ε)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    {G : Q × Matrix T d ℝ → Matrix T dOut ℝ} (hG : AnalyticOnNhd ℝ G Set.univ) (q : s.Wt) (p : Q)
    (h : Matrix T d ℝ) (ω : s.Wt) (η : Q) (u : Matrix T d ℝ) :
    fderiv ℝ (prepend s ε G) ((q, p), h) ((ω, η), u)
      = fderiv ℝ G (p, s.out q (rmsNorm ε h)) (η,
        fderiv ℝ (fun z : Matrix T d ℝ × s.Wt => s.out z.2 z.1) (rmsNorm ε h, q)
          (fderiv ℝ (rmsNorm ε) h u, ω)) := by
  -- the derivatives of RMSNorm, of the layer, and of `G`
  have h1 := (analyticOnNhd_rmsNorm hε h (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have hs' : AnalyticAt ℝ (fun z : Matrix T d ℝ × s.Wt => s.out z.2 z.1) (rmsNorm ε h, q) :=
    AnalyticAt.comp (g := fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2)
      (f := fun z : Matrix T d ℝ × s.Wt => (z.2, z.1)) (hs (q, rmsNorm ε h) (Set.mem_univ _))
      (analyticAt_snd.prod analyticAt_fst)
  have h2 := hs'.differentiableAt.hasFDerivAt
  have h3 := (hG (p, s.out q (rmsNorm ε h)) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  -- the projections of `((q, p), h)`
  have hq := ((ContinuousLinearMap.fst ℝ s.Wt Q).comp
    (ContinuousLinearMap.fst ℝ (s.Wt × Q) (Matrix T d ℝ))).hasFDerivAt (x := ((q, p), h))
  have hp := ((ContinuousLinearMap.snd ℝ s.Wt Q).comp
    (ContinuousLinearMap.fst ℝ (s.Wt × Q) (Matrix T d ℝ))).hasFDerivAt (x := ((q, p), h))
  have hN : HasFDerivAt (fun z : (s.Wt × Q) × Matrix T d ℝ => rmsNorm ε z.2) _ ((q, p), h) :=
    HasFDerivAt.comp ((q, p), h) (g := rmsNorm ε) h1 hasFDerivAt_snd
  have h4 : HasFDerivAt (fun z : (s.Wt × Q) × Matrix T d ℝ => s.out z.1.1 (rmsNorm ε z.2)) _
      ((q, p), h) :=
    HasFDerivAt.comp ((q, p), h) (g := fun z : Matrix T d ℝ × s.Wt => s.out z.2 z.1)
      (f := fun z : (s.Wt × Q) × Matrix T d ℝ => (rmsNorm ε z.2, z.1.1)) h2 (hN.prodMk hq)
  have h5 : HasFDerivAt (prepend s ε G) _ ((q, p), h) :=
    HasFDerivAt.comp ((q, p), h) (g := G)
      (f := fun z : (s.Wt × Q) × Matrix T d ℝ => (z.1.2, s.out z.1.1 (rmsNorm ε z.2))) h3
      (hp.prodMk h4)
  rw [h5.fderiv]
  rfl

/-- The derivative of `G(p, ·)` at the hidden state `o`, as a linear map. -/
private noncomputable def kerLin_st (G : Q × Matrix T d ℝ → Matrix T dOut ℝ) (p : Q)
    (o : Matrix T d ℝ) : Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ :=
  (fderiv ℝ G (p, o)).toLinearMap ∘ₗ LinearMap.inr ℝ Q (Matrix T d ℝ)

omit [FiniteDimensional ℝ Q] in
/-- If the derivative of `G(p, ·)` is injective at one hidden state, it is so on an open dense set.
-/
private theorem exists_dense_injective_st {G : Q × Matrix T d ℝ → Matrix T dOut ℝ}
    (hG : AnalyticOnNhd ℝ G Set.univ) {p : Q} {h₁ : Matrix T d ℝ}
    (h1 : ∀ u : Matrix T d ℝ, fderiv ℝ G (p, h₁) (0, u) = 0 → u = 0) :
    ∃ U : Set (Matrix T d ℝ), IsOpen U ∧ Dense U ∧
      ∀ o ∈ U, Function.Injective (kerLin_st G p o) := by
  obtain ⟨U, hUo, -, hU, hmeet⟩ := exists_open_injective_st isOpen_univ isPreconnected_univ
    (J := kerLin_st G p) (fun u o _ => analyticAt_fderiv_apply_st (a := fun o => (p, o))
      (b := fun _ => ((0 : Q), u)) (hG _ (Set.mem_univ _)) (analyticAt_const.prod analyticAt_id)
      analyticAt_const) (Set.mem_univ h₁) ((injective_iff_map_eq_zero _).2 h1)
  refine ⟨U, hUo, dense_iff_inter_open.2 fun O hO hne => ?_, hU⟩
  exact hmeet O hO (by rwa [Set.inter_univ])

/-- **The count for the network:** with `FreeCount`, the `(Z, (ω, η))` for which the identity holds
with free numbers form a space of dimension at most `r + N`. -/
private theorem finrank_le_of_freeCount_st {s : LayerSpec T d} {ε : ℝ} (hε : 0 < ε)
    {G : Q × Matrix T d ℝ → Matrix T dOut ℝ} (hG : AnalyticOnNhd ℝ G Set.univ) {p : Q} {r N : ℕ}
    (hr : Module.finrank ℝ (flatAfter G p) ≤ r) {Y : Type} {B U : Set (Matrix T d ℝ)} {W : Set Y}
    (hUo : IsOpen U) (hUd : Dense U) (hU : ∀ o ∈ U, Function.Injective (kerLin_st G p o))
    {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × s.Wt → Matrix T d ℝ}
    (hopen : (interior {h' : Matrix T d ℝ |
      ∃ h ∈ B, ∃ y ∈ W, h' = out (rmsNorm ε h, y)}).Nonempty)
    (hcount : FreeCount s ε B W out dotl N) (P : Submodule ℝ (Matrix d d ℝ × (s.Wt × Q)))
    (hP : ∀ v ∈ P, ∀ h ∈ B, ∀ y ∈ W, fderiv ℝ G (p, out (rmsNorm ε h, y)) (v.2.2,
      dotl (rmsNorm ε h, y) (fderiv ℝ (rmsNorm ε) h (h * v.1), v.2.1)) = 0) :
    Module.finrank ℝ P ≤ r + N := by
  obtain ⟨Zp, K, hK, H⟩ := hcount
  -- `(Z, (ω, η)) ↦ (Z, ω)`
  let β : Matrix d d ℝ × (s.Wt × Q) →ₗ[ℝ] Matrix d d ℝ × s.Wt :=
    (LinearMap.fst ℝ _ _).prod (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)
  -- `FreeCount` with `U`, and `F o` a solution `u` of `𝐃G(p, o)[η, u] = 0`
  have key : ∀ v ∈ P, (∀ h ∈ B, ∀ y ∈ W,
      dotl (rmsNorm ε h, y) (fderiv ℝ (rmsNorm ε) h (h * v.1), v.2.1)
        = out (rmsNorm ε h, y) * Zp (β v)) ∧ (Zp (β v) = 0 → β v ∈ K) := by
    intro v hv
    have hsol : ∀ o, ∃ u', (∃ u, fderiv ℝ G (p, o) (v.2.2, u) = 0) →
        fderiv ℝ G (p, o) (v.2.2, u') = 0 := fun o => by
      by_cases H : ∃ u, fderiv ℝ G (p, o) (v.2.2, u) = 0
      · exact ⟨H.choose, fun _ => H.choose_spec⟩
      · exact ⟨0, fun H' => absurd H' H⟩
    choose F hF using hsol
    obtain ⟨h1, h2⟩ := H (β v) U F hUo hUd fun h hh y hy hoU => by
      have e := hP v hv h hh y hy
      rw [fderiv_rmsNorm_mul hε] at e
      -- two solutions differ by an element of the kernel, which is `0`
      refine hU _ hoU (sub_eq_zero.1 ?_)
      rw [← map_sub]
      have e2 := congrArg₂ (· - ·) e (hF _ ⟨_, e⟩)
      beta_reduce at e2
      rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero] at e2
      exact e2
    refine ⟨fun h hh y hy => ?_, h2⟩
    rw [fderiv_rmsNorm_mul hε]
    exact h1 h hh y hy
  -- `(Z', η)` lies in `flatAfter G p`
  have hflat : ∀ v ∈ P, (Zp (β v), v.2.2) ∈ flatAfter G p := by
    intro v hv h
    -- the identity holds at the outputs of the layer, so near a point, so everywhere
    let g : Matrix T d ℝ → Matrix T dOut ℝ := fun o => fderiv ℝ G (p, o) (v.2.2, o * Zp (β v))
    have hg : AnalyticOnNhd ℝ g Set.univ := fun o _ =>
      analyticAt_fderiv_apply_st (a := fun o => (p, o)) (b := fun o => (v.2.2, o * Zp (β v)))
        (hG _ (Set.mem_univ _)) (analyticAt_const.prod analyticAt_id)
        (analyticAt_const.prod (analyticAt_mul_const_st _ _))
    obtain ⟨o₀, ho₀⟩ := hopen
    have hzero : ∀ o ∈ {h' : Matrix T d ℝ |
        ∃ h ∈ B, ∃ y ∈ W, h' = out (rmsNorm ε h, y)}, g o = 0 := by
      rintro _ ⟨h, hh, y, hy, rfl⟩
      show fderiv ℝ G (p, out (rmsNorm ε h, y)) (v.2.2, out (rmsNorm ε h, y) * Zp (β v)) = 0
      rw [← (key v hv).1 h hh y hy]
      exact hP v hv h hh y hy
    exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ o₀) (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 ho₀) hzero)
      (Set.mem_univ h)
  -- the linear map `(Z, (ω, η)) ↦ (Z', η)`; its kernel lies in `K`
  let Λ : P →ₗ[ℝ] flatAfter G p :=
    (((Zp ∘ₗ β).prod (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)) ∘ₗ P.subtype).codRestrict _
      fun v => hflat v.1 v.2
  have hΛ : ∀ v : P, Λ v = 0 → Zp (β v.1) = 0 ∧ v.1.2.2 = 0 := fun v hv =>
    ⟨congrArg (fun z => z.1.1) hv, congrArg (fun z => z.1.2) hv⟩
  let κ : LinearMap.ker Λ →ₗ[ℝ] K :=
    (β ∘ₗ P.subtype ∘ₗ (LinearMap.ker Λ).subtype).codRestrict K fun v =>
      (key v.1.1 v.1.2).2 (hΛ v.1 (LinearMap.mem_ker.1 v.2)).1
  have hκ : Function.Injective κ := by
    intro v w hvw
    have h1 : β v.1.1 = β w.1.1 := congrArg Subtype.val hvw
    have h2 : v.1.1.2.2 = 0 := (hΛ v.1 (LinearMap.mem_ker.1 v.2)).2
    have h3 : w.1.1.2.2 = 0 := (hΛ w.1 (LinearMap.mem_ker.1 w.2)).2
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun z => z.1) h1)
      (Prod.ext (congrArg (fun z => z.2) h1) (h2.trans h3.symm))))
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ
  have h2 := (Submodule.finrank_le (LinearMap.range Λ)).trans hr
  have h3 := (LinearMap.finrank_le_finrank_of_injective hκ).trans hK
  omega

/-- `(Z, (ω, η)) ↦ 𝐃G(p, o)[b η, b' D(Dχ[h Z], ω)]` with `b, b' ∈ {0, 1}`: with the coefficient `D`
of `λ^a` in the derivative of the layer, and `b = 1` for `a = 0` only, this is the coefficient of
`λ^a` in the derivative of the network with the layer. -/
private noncomputable def coefLin_st {s : LayerSpec T d} (G : Q × Matrix T d ℝ → Matrix T dOut ℝ)
    (p : Q) (o h : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ)
    (D : (Matrix T d ℝ × s.Wt) →L[ℝ] Matrix T d ℝ) (b b' : Prop) [Decidable b] [Decidable b'] :
    Matrix d d ℝ × (s.Wt × Q) →ₗ[ℝ] Matrix T dOut ℝ :=
  (fderiv ℝ G (p, o)).toLinearMap ∘ₗ
    (if b then LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ else 0).prod
      (if b' then D.toLinearMap ∘ₗ (Dχ.toLinearMap ∘ₗ mulLeftLinearMap d ℝ h ∘ₗ
        LinearMap.fst ℝ _ _).prod (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _) else 0)

omit [Fintype T] [Fintype dOut] [FiniteDimensional ℝ Q] in
/-- The values of `coefLin_st`. -/
private theorem coefLin_apply_st {s : LayerSpec T d} (G : Q × Matrix T d ℝ → Matrix T dOut ℝ)
    (p : Q) (o h : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ)
    (D : (Matrix T d ℝ × s.Wt) →L[ℝ] Matrix T d ℝ) (b b' : Prop) [Decidable b] [Decidable b']
    (v : Matrix d d ℝ × (s.Wt × Q)) : coefLin_st G p o h Dχ D b b' v
      = fderiv ℝ G (p, o) (if b then v.2.2 else 0,
        if b' then D (Dχ (h * v.1), v.2.1) else 0) := by
  unfold coefLin_st
  split_ifs <;> rfl

omit [Fintype T] [Fintype dOut] [FiniteDimensional ℝ Q] in
/-- The sum of the coefficients `coefLin_st` with the powers of `λ`. -/
private theorem sum_coefLin_st {s : LayerSpec T d} (G : Q × Matrix T d ℝ → Matrix T dOut ℝ)
    (p : Q) (o h : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ) (S : Finset ℤ)
    (D : ℤ → (Matrix T d ℝ × s.Wt) →L[ℝ] Matrix T d ℝ) (lam : ℝ)
    (v : Matrix d d ℝ × (s.Wt × Q)) :
    (∑ a ∈ insert 0 S, lam ^ a • coefLin_st G p o h Dχ (D a) (a = 0) (a ∈ S)) v
      = fderiv ℝ G (p, o) (v.2.2, (∑ a ∈ S, lam ^ a • D a) (Dχ (h * v.1), v.2.1)) := by
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, coefLin_apply_st, ← map_smul]
  rw [← map_sum]
  refine congrArg (fderiv ℝ G (p, o)) (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self 0 S) fun a _ ha => by
      simp [ha]]
    simp
  · rw [Prod.snd_sum, sum_smul_clm_apply_st,
      ← Finset.sum_subset (Finset.subset_insert 0 S) fun a _ ha => by simp [ha]]
    exact Finset.sum_congr rfl fun a ha => by simp [ha]

/-! ### The step -/

/-- **The step:** a layer with `LayerData` and the number `N`, in front of a network `G` with good
weights `p` and the number `r`, can be given weights `q` such that `(q, p)` are good weights with
the number `r + N`. -/
theorem Good.exists_prepend [DecidableEq d] {s : LayerSpec T d} {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (D : LayerData s ε N)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    {G : Q × Matrix T d ℝ → Matrix T dOut ℝ} (hG : AnalyticOnNhd ℝ G Set.univ) {p : Q} {r : ℕ}
    (h : Good G p r) : ∃ q : s.Wt, Good (prepend s ε G) (q, p) (r + N) := by
  classical
  -- the derivative of `G(p, ·)` is injective on an open dense set
  obtain ⟨h₁, hh₁⟩ := h.exists_injective
  obtain ⟨U, hUo, hUd, hU⟩ := exists_dense_injective_st hG hh₁
  obtain ⟨lam₂, hlam₂, h₂, hh₂, y₂, hy₂, hinj⟩ := D.injective
  obtain ⟨lam₁, hlam₁, hcount⟩ := D.count
  have hNa : AnalyticOnNhd ℝ (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) Set.univ :=
    analyticOnNhd_rmsNorm hε
  -- the maps of `x = (h, y)`: the arguments of `out`, `out`, and the derivatives
  have hBW : IsOpen (D.B ×ˢ D.W) := D.isOpen_B.prod D.isOpen_W
  have hBWc : IsPreconnected (D.B ×ˢ D.W) := D.isPreconnected_B.prod D.isPreconnected_W
  have hNp : ∀ x, AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y => (rmsNorm ε x.1, x.2)) x :=
    fun x => by
      have hc := (hNa x.1 (Set.mem_univ _)).comp (analyticAt_fst (𝕜 := ℝ) (p := x))
      exact AnalyticAt.prod hc analyticAt_snd
  have hoa : ∀ x, AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y => D.out (rmsNorm ε x.1, x.2)) x :=
    fun x => (D.analytic_out _ (Set.mem_univ _)).comp (hNp x)
  have hDN : ∀ {b : Matrix T d ℝ × D.Y → Matrix T d ℝ}, ∀ x, AnalyticAt ℝ b x →
      AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y => fderiv ℝ (rmsNorm ε) x.1 (b x)) x :=
    fun x hb => analyticAt_fderiv_apply_st (hNa x.1 (Set.mem_univ _)) analyticAt_fst hb
  have hdq : ∀ a ∈ D.S, ∀ {u : Matrix T d ℝ × D.Y → Matrix T d ℝ × s.Wt}, ∀ x, AnalyticAt ℝ u x →
      AnalyticAt ℝ (fun x => D.dot a (rmsNorm ε x.1, x.2) (u x)) x := fun a ha u x hu =>
    analyticAt_clm_apply_st (fun u => D.analytic_dot a ha u _ (Set.mem_univ _)) (hNp x) hu
  have hGa : ∀ {b : Matrix T d ℝ × D.Y → Q × Matrix T d ℝ}, ∀ x, AnalyticAt ℝ b x →
      AnalyticAt ℝ (fun x => fderiv ℝ G (p, D.out (rmsNorm ε x.1, x.2)) (b x)) x := by
    intro b x hb
    have h1 : AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y => (p, D.out (rmsNorm ε x.1, x.2))) x :=
      analyticAt_const.prod (hoa x)
    exact analyticAt_fderiv_apply_st (hG (p, D.out (rmsNorm ε x.1, x.2)) (Set.mem_univ _)) h1 hb
  -- the coefficients `Φ_a` of the left side of the identity
  let Φ : ℤ → Matrix T d ℝ × D.Y → Matrix d d ℝ × (s.Wt × Q) →ₗ[ℝ] Matrix T dOut ℝ := fun a x =>
    coefLin_st G p (D.out (rmsNorm ε x.1, x.2)) x.1 (fderiv ℝ (rmsNorm ε) x.1)
      (D.dot a (rmsNorm ε x.1, x.2)) (a = 0) (a ∈ D.S)
  have hΦ : ∀ a ∈ insert 0 D.S, ∀ v, AnalyticOnNhd ℝ (fun x => Φ a x v) (D.B ×ˢ D.W) := by
    intro a _ v x _
    simp only [Φ, coefLin_apply_st]
    refine hGa x (analyticAt_const.prod ?_)
    by_cases ha : a ∈ D.S
    · simp only [ha, ite_true]
      refine hdq a ha x (AnalyticAt.prod (hDN x ?_) analyticAt_const)
      exact (analyticAt_mul_const_st v.1 x.1).comp analyticAt_fst
    · simp only [ha, ite_false]
      exact analyticAt_const
  -- their sum is the left side of the identity
  have hΦs : ∀ (lam : ℝ) (x : Matrix T d ℝ × D.Y) (v : Matrix d d ℝ × (s.Wt × Q)),
      (∑ a ∈ insert 0 D.S, lam ^ a • Φ a x) v
        = fderiv ℝ G (p, D.out (rmsNorm ε x.1, x.2)) (v.2.2,
          (∑ a ∈ D.S, lam ^ a • D.dot a (rmsNorm ε x.1, x.2))
            (fderiv ℝ (rmsNorm ε) x.1 (x.1 * v.1), v.2.1)) := fun lam x v =>
    sum_coefLin_st G p _ x.1 _ D.S (fun a => D.dot a (rmsNorm ε x.1, x.2)) lam v
  -- the common kernel with free numbers
  have hker : Module.finrank ℝ (⨅ x : (D.B ×ˢ D.W : Set (Matrix T d ℝ × D.Y)),
      LinearMap.ker (∑ a ∈ insert 0 D.S, lam₁ ^ a • Φ a x) :
        Submodule ℝ (Matrix d d ℝ × (s.Wt × Q))) ≤ r + N := by
    refine finrank_le_of_freeCount_st hε hG h.finrank_le hUo hUd hU D.out_open hcount _ ?_
    intro v hv h hh y hy
    exact (hΦs lam₁ (h, y) v).symm.trans
      (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hv ⟨(h, y), hh, hy⟩))
  -- the derivative in the hidden state before the layer: its coefficients `M_a`
  let κ : Matrix T d ℝ × D.Y → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ × s.Wt := fun x =>
    LinearMap.inl ℝ _ _ ∘ₗ (fderiv ℝ (rmsNorm ε) x.1).toLinearMap
  let M : ℤ → Matrix T d ℝ × D.Y → Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ := fun a x =>
    kerLin_st G p (D.out (rmsNorm ε x.1, x.2)) ∘ₗ
      (D.dot a (rmsNorm ε x.1, x.2)).toLinearMap ∘ₗ κ x
  have hκ : ∀ u x, AnalyticAt ℝ (fun x => κ x u) x := fun u x =>
    AnalyticAt.prod (hDN x analyticAt_const) analyticAt_const
  have hM : ∀ a ∈ D.S, ∀ u, AnalyticOnNhd ℝ (fun x => M a x u) (D.B ×ˢ D.W) := fun a ha u x _ =>
    hGa x (analyticAt_const.prod (hdq a ha x (hκ u x)))
  have hMs : ∀ (lam : ℝ) (x : Matrix T d ℝ × D.Y) (u : Matrix T d ℝ),
      (∑ a ∈ D.S, lam ^ a • M a x) u
        = fderiv ℝ G (p, D.out (rmsNorm ε x.1, x.2)) (0,
          (∑ a ∈ D.S, lam ^ a • D.dot a (rmsNorm ε x.1, x.2))
            (fderiv ℝ (rmsNorm ε) x.1 u, 0)) := by
    intro lam x u
    simp only [M, ← comp_sum_smul_st]
    refine congrArg (kerLin_st G p (D.out (rmsNorm ε x.1, x.2))) ?_
    rw [LinearMap.sum_apply]
    exact (sum_smul_clm_apply_st D.S (fun a => lam ^ a)
      (fun a => D.dot a (rmsNorm ε x.1, x.2)) (κ x u)).symm
  -- it is injective with free numbers, at `λ₂` and some `x₄`
  obtain ⟨x₄, hx₄, hM₄⟩ : ∃ x ∈ D.B ×ˢ D.W,
      Function.Injective ⇑(∑ a ∈ D.S, lam₂ ^ a • M a x) := by
    -- the derivative of the layer is injective on an open set `V₂` that is dense in `B × W`
    obtain ⟨V₂, -, hV₂D, hV₂, hmeet⟩ := exists_open_injective_st hBW hBWc
      (J := fun x => (∑ a ∈ D.S, lam₂ ^ a • D.dot a (rmsNorm ε x.1, x.2)).toLinearMap ∘ₗ κ x)
      (fun u x _ => by
        show AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y =>
          (∑ a ∈ D.S, lam₂ ^ a • D.dot a (rmsNorm ε x.1, x.2)) (κ x u)) x
        simp only [sum_smul_clm_apply_st]
        exact Finset.analyticAt_fun_sum _ fun a ha => analyticAt_const.fun_smul
          (hdq a ha x (hκ u x)))
      (x₀ := (h₂, y₂)) ⟨hh₂, hy₂⟩ ((injective_iff_map_eq_zero _).2 fun u hu => hinj u hu)
    -- some output lies in `U`, and so do the outputs near it
    obtain ⟨h₃, hh₃, hU₃⟩ := hUd.inter_open_nonempty _ isOpen_interior D.out_open
    obtain ⟨h, hh, y, hy, rfl⟩ := interior_subset hh₃
    have hcont : Continuous fun x : Matrix T d ℝ × D.Y => D.out (rmsNorm ε x.1, x.2) :=
      continuous_iff_continuousAt.2 fun x => (hoa x).continuousAt
    obtain ⟨x, hx1, hx2⟩ := hmeet _ (hUo.preimage hcont) ⟨(h, y), hU₃, hh, hy⟩
    refine ⟨x, hV₂D hx2, (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
    rw [hMs] at hu
    have h3 := (injective_iff_map_eq_zero _).1 (hU _ hx1) _ hu
    exact (injective_iff_map_eq_zero _).1 (hV₂ x hx2) u h3
  obtain ⟨S', g, hg, hg₂, hginj⟩ := exists_laurent_injective_st D.S hM hlam₂ hx₄ hM₄
  -- the lemma on the common kernel: one large `λ` for both conditions
  have hfreq := freeFamily_finrank_st D.isFree (insert 0 D.S) Φ hΦ (r + N) lam₁ hlam₁ hker S' g hg
    lam₂ hlam₂ x₄ hx₄ hg₂
  obtain ⟨lam, ⟨hfin, h₅, hh₅, hne₅⟩, eout, edot, hwf, hlam⟩ := (hfreq.and_eventually
    (D.out_eq.and (D.dot_eq.and (D.isFree.mem.and (eventually_gt_atTop 0))))).exists
  -- the chain rule, with the free numbers at `w_λ(h)`
  have hchain : ∀ h ∈ D.B, ∀ (ω : s.Wt) (η : Q) (u : Matrix T d ℝ),
      fderiv ℝ (prepend s ε G) ((D.q lam, p), h) ((D.scale lam ω, η), u)
        = fderiv ℝ G (p, D.out (rmsNorm ε h, D.wf lam h)) (η,
          (∑ a ∈ D.S, lam ^ a • D.dot a (rmsNorm ε h, D.wf lam h))
            (fderiv ℝ (rmsNorm ε) h u, ω)) := by
    intro h hh ω η u
    rw [fderiv_prepend_st hε hs hG, edot h hh, eout h hh]
  refine ⟨D.q lam, ⟨h₅, fun u hu => ?_⟩, ?_⟩
  · -- the derivative in the hidden state is injective at `h₅`
    have e1 := hchain h₅ hh₅ 0 0 u
    rw [map_zero] at e1
    exact (injective_iff_map_eq_zero _).1
      (hginj lam hlam (h₅, D.wf lam h₅) ⟨hh₅, hwf h₅ hh₅⟩ hne₅) u
      ((hMs _ _ _).trans (e1.symm.trans hu))
  · -- a flat direction is `(Z, (scale λ ω, η))` with `(Z, (ω, η))` in the common kernel
    refine le_trans ?_ hfin
    let σ := LinearEquiv.ofInjectiveEndo (D.scale lam) (D.scale_injective lam hlam)
    let Ψ : Matrix d d ℝ × (s.Wt × Q) →ₗ[ℝ] Matrix d d ℝ × (s.Wt × Q) :=
      LinearMap.id.prodMap (σ.toLinearMap.prodMap LinearMap.id)
    refine (Submodule.finrank_mono fun v hv => ?_).trans (Submodule.finrank_map_le Ψ _)
    have hσ : D.scale lam (σ.symm v.2.1) = v.2.1 := σ.apply_symm_apply v.2.1
    refine ⟨(v.1, (σ.symm v.2.1, v.2.2)), (Submodule.mem_iInf _).2 fun h => ?_,
      Prod.ext rfl (Prod.ext hσ rfl)⟩
    refine LinearMap.mem_ker.2 ((hΦs lam (h.1, D.wf lam h.1) _).trans ?_)
    refine (hchain h.1 h.2 (σ.symm v.2.1) v.2.2 (h.1 * v.1)).symm.trans ?_
    rw [hσ]
    exact hv h.1

end Diffusion
