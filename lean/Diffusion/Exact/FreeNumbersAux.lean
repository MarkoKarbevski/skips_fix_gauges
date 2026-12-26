import Diffusion.Exact.Limit
import Diffusion.General.FunDim
import HyperLatent.Layers.FreeSoftmax

/-!
# Theorem 5: lemmas for `FreeNumbers.lean`

Paper, Appendix B.5, "Small writes and free variables". This file holds what the proofs of
`FreeNumbers.lean` need besides the property `FreeAt` of the weights.

* `exists_finrank_flatOn_le_of_tendsto`: rescaled Jacobians that converge.
* `freeOn_attn`, `freeOn_sigmoid`: the numbers of attention layers and of gates are free
  (`HyperLatent/Layers/FreeSoftmax.lean`), if no combination of their scores or arguments with
  integer coefficients is constant.
* `exists_scales_affine`: the scales of several layers, for maps that are affine in the scales.
* `limitDir_lin`, `exists_limitDir_affine`, `ana_limitDir`: the limit `limitDir` of the derivative
  is linear in the direction, affine in the scales of the layers, and analytic in the inputs and the
  numbers.
* `rowOf`: the attention weights of a token from all of them but one.
* `limitMap`, `laterNumbers`, `attOf`: the limits at several timesteps, and the numbers of all
  layers.
-/

namespace Diffusion.Qwen21.Design.FreeNumbersAux

open Matrix Filter Topology
open HyperLatent (FreeOn)
open Skips (rmsRow)
open scoped Matrix.Norms.Elementwise

/-! ### Limits of rescaled Jacobians -/

/-- The multiplication of every coordinate by a number that is not zero. -/
noncomputable def diagEquiv {ι : Type*} (c : ι → ℝ) (hc : ∀ e, c e ≠ 0) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.piCongrRight fun e => LinearEquiv.smulOfNeZero ℝ ℝ (c e) (hc e)

/-- The values of `diagEquiv`. -/
theorem diagEquiv_apply {ι : Type*} (c : ι → ℝ) (hc : ∀ e, c e ≠ 0) (θ : ι → ℝ) :
    diagEquiv c hc θ = fun e => c e * θ e := rfl

/-- **Rescaled Jacobians that converge:** let `S τ`, `τ ≠ 0`, be linear isomorphisms of the
directions such that `D_p F(p τ)(x) (S τ η)` converges to `J x η` as `τ → 0`, for all inputs `x`
and all directions `η`. Then for some `τ` the flat directions at `p τ` form a space of dimension at
most that of the common kernel of the maps `J x`. (The proof is the one of
`HyperLatent/General/Families.lean`.) -/
theorem exists_finrank_flatOn_le_of_tendsto {P X Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P → X → Y) (p : ℝ → P) (S : ℝ → P → P) (e : ℝ → P ≃ₗ[ℝ] P)
    (he : ∀ τ, τ ≠ 0 → ∀ η, S τ η = e τ η) (J : X → P →ₗ[ℝ] Y)
    (hJ : ∀ x η, Tendsto (fun τ => fderiv ℝ (fun q => F q x) (p τ) (S τ η)) (𝓝[≠] 0)
      (𝓝 (J x η))) {k : ℕ}
    (hk : ∀ V : Submodule ℝ P, (∀ η ∈ V, ∀ x, J x η = 0) → Module.finrank ℝ V ≤ k) :
    ∃ τ, Module.finrank ℝ (flatOn F (p τ)) ≤ k := by
  -- finitely many inputs `y i` already give the common kernel `V` of the maps `J x`
  obtain ⟨n, y, hy⟩ := exists_batch J
  let J₀ : P →ₗ[ℝ] Fin n → Y := LinearMap.pi fun i => J (y i)
  have hV := hk (LinearMap.ker J₀) fun η hη x =>
    hy η (fun i => congrFun (LinearMap.mem_ker.1 hη) i) x
  -- a basis `b` of a complement `C` of `V`: the images `(J (y i) (b k))_i` are independent
  obtain ⟨C, hC⟩ := (LinearMap.ker J₀).exists_isCompl
  let b := Module.finBasis ℝ C
  have hinj : LinearMap.ker (J₀ ∘ₗ C.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun v hv => Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _
      (LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hv)) v.2)
  have hli₀ : LinearIndependent ℝ (fun k => J₀ (b k : P)) :=
    b.linearIndependent.map' (J₀ ∘ₗ C.subtype) hinj
  -- the rescaled Jacobians at the `b k` converge to these images
  have htend : Tendsto (fun τ => fun k => fun i =>
      fderiv ℝ (fun q => F q (y i)) (p τ) (S τ (b k))) (𝓝[≠] 0) (𝓝 fun k => J₀ (b k : P)) :=
    tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun i => hJ (y i) (b k)
  -- linear independence is an open condition
  obtain ⟨τ, hτ, hτ0⟩ := ((htend.eventually
    (isOpen_setOfPred_linearIndependent.mem_nhds hli₀)).and self_mem_nhdsWithin).exists
  refine ⟨τ, ?_⟩
  -- so the rescaled Jacobian `L` at `p τ` on the inputs `y i` has at least the rank `dim C`
  let L : P →ₗ[ℝ] Fin n → Y :=
    (LinearMap.pi fun i => (fderiv ℝ (fun q => F q (y i)) (p τ)).toLinearMap) ∘ₗ (e τ).toLinearMap
  have hL : ∀ η i, L η i = fderiv ℝ (fun q => F q (y i)) (p τ) (S τ η) := fun η i => by
    rw [he τ hτ0]
    rfl
  have hli : LinearIndependent ℝ (fun k => L (b k)) := by
    have h : (fun k => L (b k)) = fun k => fun i =>
        fderiv ℝ (fun q => F q (y i)) (p τ) (S τ (b k)) := funext fun k => funext (hL _)
    rw [h]
    exact hτ
  have hrank : Module.finrank ℝ C ≤ Module.finrank ℝ (LinearMap.range L) := by
    rw [← Fintype.card_fin (Module.finrank ℝ C), ← finrank_span_eq_card hli]
    exact Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩))
  -- the `η` with a flat image lie in the kernel of `L`
  have hflat : (flatOn F (p τ)).comap (e τ).toLinearMap ≤ LinearMap.ker L := fun η hη =>
    LinearMap.mem_ker.2 (funext fun i => mem_flatOn.1 (Submodule.mem_comap.1 hη) (y i))
  have h1 := Submodule.finrank_mono hflat
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 := Submodule.finrank_add_eq_of_isCompl hC
  -- an isomorphism does not change the dimension
  have h4 : Module.finrank ℝ ((flatOn F (p τ)).comap (e τ).toLinearMap)
      = Module.finrank ℝ (flatOn F (p τ)) := by
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq (e τ).symm _
  omega

/-! ### Free numbers -/

/-- Free numbers stay free after a linear map onto another space. -/
theorem freeOn_map {X Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {N : Set X} {wf : ℝ → X → Y} (h : FreeOn N wf) (e : Y →L[ℝ] Y')
    (he : Function.Surjective e) : FreeOn N fun lam x => e (wf lam x) := by
  rintro m O hO hON S ψ hψ hz a ha ⟨x, y'⟩ hp
  choose g hg using he
  -- the numbers `e y`
  let E : (Fin m → X) × (Fin m → Y) →L[ℝ] (Fin m → X) × (Fin m → Y') :=
    (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
      e.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y) i).comp
        (ContinuousLinearMap.snd ℝ _ _)))
  have h1 := h m O hO hON S (fun a q => ψ a (E q))
    (fun a ha q hq => (hψ a ha (E q) ⟨hq.1, trivial⟩).comp_of_eq (E.analyticAt q) rfl)
    hz a ha (x, fun i => g (y' i)) ⟨hp.1, trivial⟩
  have h2 : E (x, fun i => g (y' i)) = (x, y') := Prod.ext rfl (funext fun i => hg _)
  rwa [h2] at h1

/-- An analytic function with two different values is not constant on a nonempty open set. -/
theorem exists_ne_of_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) {x x' : X} (hne : f x ≠ f x') {O : Set X}
    (hO : IsOpen O) (hO' : O.Nonempty) (c : ℝ) : ∃ h ∈ O, f h ≠ c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hO'
  have h1 : Set.EqOn f (fun _ => c) Set.univ :=
    hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (Set.mem_univ z) (by filter_upwards [hO.mem_nhds hz] with y hy using hcon y hy)
  exact hne ((h1 (Set.mem_univ x)).trans (h1 (Set.mem_univ x')).symm)

/-- **Attention weights are free,** if no combination of the scores with integer coefficients as in
`freeOn_softmax` is constant. -/
theorem freeOn_attn {X T K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [Fintype T] [DecidableEq T] [Fintype K]
    (sees : T → T → Prop) [DecidableRel sees] (ref : T → T)
    (href : ∀ t, (∃ s, sees t s) → sees t (ref t)) (sc : K → T → T → X → ℝ)
    (hsc : ∀ i t s, AnalyticOnNhd ℝ (sc i t s) Set.univ)
    (hind : ∀ κ : K → T → T → ℤ, (∀ i t s, ¬ sees t s → κ i t s = 0) →
      (∀ i t, ∑ s, κ i t s = 0) → κ ≠ 0 → ∃ x x',
        ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * sc i t s x ≠ ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * sc i t s x') :
    FreeOn (Y := ∀ t : T, K → {s : T // sees t s ∧ s ≠ ref t} → ℝ) Set.univ
      fun lam x t i s => softmaxRow (sees t) (fun s => lam * sc i t s x) s := by
  have h := HyperLatent.freeOn_softmax sees ref href sc (fun _ _ _ => 0) hsc
    fun κ h1 h2 h3 O _ hO hO' c => by
      obtain ⟨x, x', hne⟩ := hind κ h1 h2 h3
      refine exists_ne_of_analytic (f := fun x => ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * sc i t s x)
        ?_ hne hO hO' c
      exact Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun t _ =>
        Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul (hsc i t s)
  simp only [attnWeights_eq_softmaxRow, add_zero] at h
  exact h

/-- `e^z / (e^z + 1)` is the sigmoid. -/
theorem softmaxRow_two (z : ℝ) (v : Fin 2 → ℝ) (h0 : v 0 = z) (h1 : v 1 = 0) :
    softmaxRow (fun _ : Fin 2 => (0 : Fin 2) = 0) v 0 = Real.sigmoid z := by
  simp only [softmaxRow, ite_true, Fin.sum_univ_two, h0, h1, Real.exp_zero, Real.sigmoid,
    Real.exp_neg]
  have := Real.exp_pos z
  field_simp

/-- **The numbers of the gates are free,** if no combination of their arguments with integer
coefficients is constant: `1/(1 + e^{-z})` is the first of the two weights of the softmax of the
scores `z` and `0`. -/
theorem freeOn_sigmoid {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [Fintype K] (z : K → X → ℝ)
    (hz : ∀ i, AnalyticOnNhd ℝ (z i) Set.univ)
    (hind : ∀ κ : K → ℤ, κ ≠ 0 → ∃ x x',
      ∑ i, (κ i : ℝ) * z i x ≠ ∑ i, (κ i : ℝ) * z i x') :
    FreeOn (Y := K → ℝ) Set.univ fun lam x i => Real.sigmoid (lam * z i x) := by
  -- the token `0` sees the tokens `0` and `1`, with the scores `z` and `0`
  have h := freeOn_attn (T := Fin 2) (K := K) (fun t _ => t = 0) (fun _ => 1)
    (fun t ⟨s, hs⟩ => hs) (fun i _ s x => if s = 0 then z i x else 0)
    (fun i t s => by
      by_cases hs : s = 0
      · simpa only [hs, ite_true] using hz i
      · simpa only [hs, ite_false] using analyticOnNhd_const)
    fun κ h1 h2 h3 => by
      -- the coefficients of the two scores of the token `0` are opposite to each other
      have h4 : ∀ i, κ i 0 1 = -κ i 0 0 := fun i => by
        have := h2 i 0
        rw [Fin.sum_univ_two] at this
        omega
      have h5 : ∀ i s, κ i 1 s = 0 := fun i s => h1 i 1 s one_ne_zero
      obtain ⟨x, x', hne⟩ := hind (fun i => κ i 0 0) fun h0 => h3 <| by
        funext i t s
        have h6 : κ i 0 0 = 0 := congrFun h0 i
        fin_cases t <;> fin_cases s <;> simp [h4, h5, h6]
      refine ⟨x, x', ?_⟩
      simpa only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, mul_zero, add_zero, h5,
        Int.cast_zero, zero_mul] using hne
  -- the first weight of the token `0`
  let e : (∀ t : Fin 2, K → {s : Fin 2 // t = 0 ∧ s ≠ 1} → ℝ) →L[ℝ] (K → ℝ) :=
    ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      (⟨0, rfl, zero_ne_one⟩ : {s : Fin 2 // (0 : Fin 2) = 0 ∧ s ≠ 1})).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => _ → ℝ) i).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun t : Fin 2 => K → {s : Fin 2 // t = 0 ∧ s ≠ 1} → ℝ) 0))
  have h' := freeOn_map h e fun y => ⟨fun _ i _ => y i, rfl⟩
  have h7 : ∀ (lam : ℝ) (x : X) (i : K), softmaxRow (fun _ : Fin 2 => (0 : Fin 2) = 0)
      (fun s => lam * if s = 0 then z i x else 0) 0 = Real.sigmoid (lam * z i x) :=
    fun lam x i => softmaxRow_two _ _ (by simp) (by simp)
  simp only [← h7]
  exact h'

/-! ### The scales of the numbers of several layers -/

/-- **The scales of the numbers of several layers:** `exists_scales_linearMap` for maps that are
affine in the scales `c`, for all states of a space. -/
theorem exists_scales_affine {ι X Y V E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (num : ι → ℝ → X → Y) (hfree : ∀ k, FreeOn Set.univ (num k))
    (hnum : ∀ k lam, AnalyticOnNhd ℝ (num k lam) Set.univ)
    (M : (ι → ℝ) → X × (ι → Y) → V →ₗ[ℝ] E)
    (hM : ∀ c p, M c p = M 0 p + ∑ k, c k • (M (Pi.single k 1) p - M 0 p))
    (hMa : ∀ c η, AnalyticOnNhd ℝ (fun p => M c p η) Set.univ) {r : ℕ}
    (hr : ∀ W : Submodule ℝ V, (∀ η ∈ W, ∀ p, M 1 p η = 0) → Module.finrank ℝ W ≤ r) :
    ∃ c : ι → ℝ, (∀ k, 0 < c k) ∧ ∀ W : Submodule ℝ V,
      (∀ η ∈ W, ∀ x, M c (x, fun k => num k (c k) x) η = 0) → Module.finrank ℝ W ≤ r := by
  have h0 := HyperLatent.exists_scales_linearMap (Yk := fun _ : ι => Y) (r := r)
    isOpen_univ num hfree (fun k lam _ => hnum k lam) (M 0)
    (fun k p => M (Pi.single k 1) p - M 0 p)
    (fun η p _ => hMa 0 η p trivial)
    (fun k η p _ => (hMa (Pi.single k 1) η p trivial).fun_sub (hMa 0 η p trivial))
    (hr _ fun η hη p => by
      have h1 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη
        ⟨p, Set.mk_mem_prod (Set.mem_univ _) (Set.mem_univ _)⟩)
      rw [hM 1 p]
      simpa only [Pi.one_apply, one_smul] using h1)
  obtain ⟨c, hc, h⟩ := h0
  refine ⟨c, hc, fun W hW => (Submodule.finrank_mono fun η hη => ?_).trans h⟩
  refine (Submodule.mem_iInf _).2 fun x => LinearMap.mem_ker.2 ?_
  rw [← hM]
  exact hW η hη x

variable {N : Design}

/-! ### The derivatives are linear in the direction -/

section Linear

variable (θ : N.Wts) (a : ℝ) (η η₂ : N.Wts)

/-- The matrices outside the blocks are linear in the weights. -/
theorem mats_lin : (mT₁ (a • η + η₂) = a • mT₁ η + mT₁ η₂) ∧ (mT₂ (a • η + η₂) = a • mT₂ η + mT₂ η₂)
    ∧ (mE (a • η + η₂) = a • mE η + mE η₂) ∧ (mD (a • η + η₂) = a • mD η + mD η₂)
    ∧ (mA (a • η + η₂) = a • mA η + mA η₂) ∧ (mB (a • η + η₂) = a • mB η + mB η₂)
    ∧ ∀ k, mM (a • η + η₂) k = a • mM η k + mM η₂ k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The matrices of a block are linear in the weights. -/
theorem mats_block_lin (b : Fin N.B) : (∀ i, mWV (a • η + η₂) b i = a • mWV η b i + mWV η₂ b i)
    ∧ (∀ i, mWO (a • η + η₂) b i = a • mWO η b i + mWO η₂ b i)
    ∧ (mGate (a • η + η₂) b = a • mGate η b + mGate η₂ b)
    ∧ (mValue (a • η + η₂) b = a • mValue η b + mValue η₂ b)
    ∧ mOutput (a • η + η₂) b = a • mOutput η b + mOutput η₂ b :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-- `pathwayDir` is linear in the direction. -/
theorem pathwayDir_lin {ι m c : Type*} [Fintype ι] [Fintype m] (ω : ι → ℝ)
    (q p p₂ : PathWts ι m c) (t : ℝ) :
    pathwayDir ω q (a • p + p₂) t = a • pathwayDir ω q p t + pathwayDir ω q p₂ t := by
  have h1 : ∀ j, pathIn ω (a • p + p₂) t j = a * pathIn ω p t j + pathIn ω p₂ t j := fun j => by
    show (timeEmb ω t ᵥ* (a • p.1.1 + p₂.1.1) + (a • p.1.2 + p₂.1.2)) j = _
    simp only [pathIn, vecMul_add, vecMul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  funext k
  have h2 : ∀ j, (a • p + p₂).2.1 j k = a * p.2.1 j k + p₂.2.1 j k := fun j => rfl
  have h3 : (a • p + p₂).2.2 k = a * p.2.2 k + p₂.2.2 k := rfl
  have h4 : ∑ j, (Skips.siluDeriv (pathIn ω q t j) * pathIn ω (a • p + p₂) t j * q.2.1 j k
        + Skips.silu (pathIn ω q t j) * (a • p + p₂).2.1 j k)
      = a * ∑ j, (Skips.siluDeriv (pathIn ω q t j) * pathIn ω p t j * q.2.1 j k
          + Skips.silu (pathIn ω q t j) * p.2.1 j k)
        + ∑ j, (Skips.siluDeriv (pathIn ω q t j) * pathIn ω p₂ t j * q.2.1 j k
          + Skips.silu (pathIn ω q t j) * p₂.2.1 j k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h1, h2]; ring
  simp only [pathwayDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h4, h3]
  ring

/-- `φDir` is linear in the direction. -/
theorem φDir_lin (t : ℝ) : φDir θ (a • η + η₂) t = a • φDir θ η t + φDir θ η₂ t := by
  simp only [φDir, ← pathwayDir_lin]
  rw [← map_smul, ← map_add]
  rfl

/-- `modDir` is linear in the direction. -/
theorem modDir_lin (k : Fin 5) (t : ℝ) :
    modDir θ (a • η + η₂) k t = a • modDir θ η k t + modDir θ η₂ k t := by
  simp only [modDir, φDir_lin, (mats_lin a η η₂).2.2.2.2.2.2, add_vecMul, smul_vecMul, vecMul_add,
    vecMul_smul]
  module

/-- `gatesDir` is linear in the direction. -/
theorem gatesDir_lin (k : Fin 5) (t : ℝ) :
    gatesDir θ (a • η + η₂) k t = a • gatesDir θ η k t + gatesDir θ η₂ k t := by
  funext j
  simp only [gatesDir, modDir_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `textRowDir` is linear in the direction. -/
theorem textRowDir_lin (c : Fin N.text → ℝ) :
    textRowDir θ (a • η + η₂) c = a • textRowDir θ η c + textRowDir θ η₂ c := by
  have h1 : textArgDir θ (a • η + η₂) c = a • textArgDir θ η c + textArgDir θ η₂ c := by
    have h2 : (rmsRow N.εt c * fun x => (a • η + η₂) (.gain x))
        = a • (rmsRow N.εt c * fun x => η (.gain x)) + rmsRow N.εt c * fun x => η₂ (.gain x) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    simp only [textArgDir, h2, (mats_lin a η η₂).1, add_vecMul, smul_vecMul, vecMul_add,
      vecMul_smul]
    module
  have h3 : (fun i => deriv N.act (textArg θ c i) * textArgDir θ (a • η + η₂) c i)
      = a • (fun i => deriv N.act (textArg θ c i) * textArgDir θ η c i)
        + fun i => deriv N.act (textArg θ c i) * textArgDir θ η₂ c i := by
    funext i
    simp only [h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [textRowDir, h3, (mats_lin a η η₂).2.1, add_vecMul, smul_vecMul, vecMul_add,
    vecMul_smul]
  module

/-- `rowsDir` is linear in the direction. -/
theorem rowsDir_lin (Λ : Layout) (u : Tokens N Λ.n) :
    rowsDir θ (a • η + η₂) Λ u = a • rowsDir θ η Λ u + rowsDir θ η₂ Λ u := by
  funext r
  by_cases h : Λ.kind r = .text
  · simp only [rowsDir, h, ite_true, Pi.add_apply, Pi.smul_apply, textRowDir_lin]
  · simp only [rowsDir, h, ite_false, Pi.add_apply, Pi.smul_apply]
    show _ ᵥ* mE _ = a • (_ ᵥ* mE _) + _ ᵥ* mE _
    rw [(mats_lin a η η₂).2.2.1, vecMul_add, vecMul_smul]

/-- `lnDir` is linear in the motion of the row. -/
theorem lnDir_lin {d : Type*} [Fintype d] (ε : ℝ) (h h' h₂ : d → ℝ) :
    lnDir ε h (a • h' + h₂) = a • lnDir ε h h' + lnDir ε h h₂ := by
  simp only [lnDir, map_add, map_smul]

/-- `attReadDir` is linear in the direction and the motion of the hidden states. -/
theorem attReadDir_lin (Λ : Layout) (t : ℝ) (h h' h₂ : Fin Λ.n → Fin N.d → ℝ) :
    attReadDir θ (a • η + η₂) Λ t h (a • h' + h₂)
      = a • attReadDir θ η Λ t h h' + attReadDir θ η₂ Λ t h h₂ := by
  funext q j
  simp only [attReadDir, modDir_lin, lnDir_lin, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul]
  ring

/-- `headDir` is linear in the direction and the motion of the row. -/
theorem headDir_lin (b : Fin N.B) (i : Fin N.H) (v v' v₂ : Fin N.d → ℝ) :
    headDir θ (a • η + η₂) b i v (a • v' + v₂)
      = a • headDir θ η b i v v' + headDir θ η₂ b i v v₂ := by
  simp only [headDir, (mats_block_lin a η η₂ b).1, (mats_block_lin a η η₂ b).2.1, add_vecMul,
    smul_vecMul, vecMul_add, vecMul_smul]
  module

/-- `scoreDir` is linear in the direction and the motion of the rows. -/
theorem scoreDir_lin (Λ : Layout) (b : Fin N.B) (i : Fin N.H) (v v' v₂ : Fin Λ.n → Fin N.d → ℝ)
    (r q : Fin Λ.n) : scoreDir θ (a • η + η₂) Λ b i v (a • v' + v₂) r q
      = a * scoreDir θ η Λ b i v v' r q + scoreDir θ η₂ Λ b i v v₂ r q := by
  have h : (scoreWts (a • η + η₂) b i, (a • v' + v₂) r, (a • v' + v₂) q)
      = a • (scoreWts η b i, v' r, v' q) + (scoreWts η₂ b i, v₂ r, v₂ q) := rfl
  simp only [scoreDir]
  rw [h, map_add, map_smul, smul_eq_mul]
  ring

/-- `softmaxDir` is linear in the motion of the scores. -/
theorem softmaxDir_lin {Q : Type*} [Fintype Q] (w z z₂ : Q → ℝ) :
    softmaxDir w (a • z + z₂) = a • softmaxDir w z + softmaxDir w z₂ := by
  funext q
  have h : ∑ p, w p * (a • z + z₂) p = a * ∑ p, w p * z p + ∑ p, w p * z₂ p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [softmaxDir, h]
  simp only [softmaxDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `headsDir` is linear in the direction and the motions of the attention weights and the rows. -/
theorem headsDir_lin (b : Fin N.B) {Q : Type*} [Fintype Q] (π π' π₂ : Fin N.H → Q → ℝ)
    (v v' v₂ : Q → Fin N.d → ℝ) : headsDir θ (a • η + η₂) b π (a • π' + π₂) v (a • v' + v₂)
      = a • headsDir θ η b π π' v v' + headsDir θ η₂ b π π₂ v v₂ := by
  simp only [headsDir, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, headDir_lin, smul_eq_mul]
  module

/-- `gateArgDir` is linear in the direction and the motion of the row. -/
theorem gateArgDir_lin (b : Fin N.B) (v v' v₂ : Fin N.d → ℝ) (j : Fin N.hid) :
    gateArgDir θ (a • η + η₂) b v (a • v' + v₂) j
      = a * gateArgDir θ η b v v' j + gateArgDir θ η₂ b v v₂ j := by
  have h : (mGate (a • η + η₂) b)ᵀ j = a • (mGate η b)ᵀ j + (mGate η₂ b)ᵀ j := rfl
  simp only [gateArgDir, h, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- `unitsDir` is linear in the direction and the motions of the numbers and the row. -/
theorem unitsDir_lin (b : Fin N.B) (y y' y₂ : Fin N.hid → ℝ) (v v' v₂ : Fin N.d → ℝ) :
    unitsDir θ (a • η + η₂) b y (a • y' + y₂) v (a • v' + v₂)
      = a • unitsDir θ η b y y' v v' + unitsDir θ η₂ b y y₂ v v₂ := by
  simp only [unitsDir, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (mGate (a • η + η₂) b)ᵀ j = a • (mGate η b)ᵀ j + (mGate η₂ b)ᵀ j := rfl
  have h2 : (mValue (a • η + η₂) b)ᵀ j = a • (mValue η b)ᵀ j + (mValue η₂ b)ᵀ j := rfl
  have h3 : mOutput (a • η + η₂) b j = a • mOutput η b j + mOutput η₂ b j := rfl
  simp only [h1, h2, h3, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  module

/-- `outDir` is linear in the direction and the motion of the hidden state. -/
theorem outDir_lin (t : ℝ) (h h' h₂ : Fin N.d → ℝ) :
    outDir θ (a • η + η₂) t h (a • h' + h₂) = a • outDir θ η t h h' + outDir θ η₂ t h h₂ := by
  have h1 : lnDir N.ε h (a • h' + h₂) * scale θ 4 t + lnRow N.ε h * modDir θ (a • η + η₂) 4 t
      = a • (lnDir N.ε h h' * scale θ 4 t + lnRow N.ε h * modDir θ η 4 t)
        + (lnDir N.ε h h₂ * scale θ 4 t + lnRow N.ε h * modDir θ η₂ 4 t) := by
    funext j
    simp only [modDir_lin, lnDir_lin, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  simp only [outDir, h1, (mats_lin a η η₂).2.2.2.1, add_vecMul, smul_vecMul, vecMul_add,
    vecMul_smul]
  module

variable [NeZero N.B] (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ)

/-- `state₁Dir` is linear in the direction. -/
theorem state₁Dir_lin (l : ℝ) (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) (r : Fin Λ.n) :
    state₁Dir θ (a • η + η₂) Λ u t l π r
      = a • state₁Dir θ η Λ u t l π r + state₁Dir θ η₂ Λ u t l π r := by
  -- the attention weights move by a linear function of the direction
  have h1 : (fun i => softmaxDir (π r i) fun q => l * scoreDir θ (a • η + η₂) Λ 0 i
        (attRead θ Λ t (rows θ Λ u))
        (attReadDir θ (a • η + η₂) Λ t (rows θ Λ u) (rowsDir θ (a • η + η₂) Λ u)) r q)
      = a • (fun i => softmaxDir (π r i) fun q => l * scoreDir θ η Λ 0 i
          (attRead θ Λ t (rows θ Λ u))
          (attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u)) r q)
        + fun i => softmaxDir (π r i) fun q => l * scoreDir θ η₂ Λ 0 i
          (attRead θ Λ t (rows θ Λ u))
          (attReadDir θ η₂ Λ t (rows θ Λ u) (rowsDir θ η₂ Λ u)) r q := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, ← softmaxDir_lin]
    refine congrArg (softmaxDir _) (funext fun q => ?_)
    rw [rowsDir_lin, attReadDir_lin, scoreDir_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [state₁Dir]
  rw [h1, rowsDir_lin, attReadDir_lin, headsDir_lin, gatesDir_lin]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

omit [NeZero N.B] in
/-- `attentionDir` is linear in the direction. -/
theorem attentionDir_lin (l : ℝ) (b : Fin N.B) (π : Fin N.H → Fin Λ.n → ℝ)
    (h : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    attentionDir θ (a • η + η₂) Λ t l b π h r
      = a • attentionDir θ η Λ t l b π h r + attentionDir θ η₂ Λ t l b π h r := by
  have h1 : (fun i => softmaxDir (π i) fun q => l * scoreDir θ (a • η + η₂) Λ b i
        (attRead θ Λ t h) 0 r q)
      = a • (fun i => softmaxDir (π i) fun q => l * scoreDir θ η Λ b i (attRead θ Λ t h) 0 r q)
        + fun i => softmaxDir (π i) fun q => l * scoreDir θ η₂ Λ b i (attRead θ Λ t h) 0 r q := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, ← softmaxDir_lin]
    refine congrArg (softmaxDir _) (funext fun q => ?_)
    have h2 := scoreDir_lin θ a η η₂ Λ b i (attRead θ Λ t h) 0 0 r q
    rw [smul_zero, add_zero] at h2
    rw [h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 := fun π' π₂ => headsDir_lin θ a η η₂ b π π' π₂ (attRead θ Λ t h) 0 0
  simp only [smul_zero, add_zero] at h3
  simp only [attentionDir]
  rw [h1, h3]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

omit [NeZero N.B] in
/-- `swigluDir` is linear in the direction. -/
theorem swigluDir_lin (m : ℝ) (b : Fin N.B) (y : Fin N.hid → ℝ) (h : Fin N.d → ℝ) :
    swigluDir θ (a • η + η₂) t m b y h
      = a • swigluDir θ η t m b y h + swigluDir θ η₂ t m b y h := by
  have h2 : ∀ k, mM (a • η + η₂) k = a • mM η k + mM η₂ k := (mats_lin a η η₂).2.2.2.2.2.2
  have h0 : lnRow N.ε h * (φ θ t ᵥ* mM (a • η + η₂) 2)
      = a • (lnRow N.ε h * (φ θ t ᵥ* mM η 2)) + lnRow N.ε h * (φ θ t ᵥ* mM η₂ 2) := by
    rw [h2, vecMul_add, vecMul_smul, mul_add, mul_smul_comm]
  have h1 : (fun j => y j * (1 - y j) * (m * gateArgDir θ (a • η + η₂) b (mlpRead θ t h)
        (lnRow N.ε h * (φ θ t ᵥ* mM (a • η + η₂) 2)) j))
      = a • (fun j => y j * (1 - y j) * (m * gateArgDir θ η b (mlpRead θ t h)
          (lnRow N.ε h * (φ θ t ᵥ* mM η 2)) j))
        + fun j => y j * (1 - y j) * (m * gateArgDir θ η₂ b (mlpRead θ t h)
          (lnRow N.ε h * (φ θ t ᵥ* mM η₂ 2)) j) := by
    funext j
    rw [h0, gateArgDir_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [swigluDir]
  rw [h1, h0, unitsDir_lin, h2, vecMul_add, vecMul_smul]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- **The limit of the derivative is linear in the direction.** -/
theorem limitDir_lin (l m : Fin N.B → ℝ) (r : Fin Λ.n) (w : Numbers N Λ.n) :
    limitDir θ (a • η + η₂) Λ u t l m r w
      = a • limitDir θ η Λ u t l m r w + limitDir θ η₂ Λ u t l m r w := by
  simp only [limitDir]
  rw [← outDir_lin]
  refine congrArg (outDir _ _ _ _) ?_
  have h1 : ∀ b, (if b = 0 then 0 else attentionDir θ (a • η + η₂) Λ t (l b) b (w.1 b r)
        (state₁ θ Λ u t (w.1 0)) r : Fin N.d → ℝ)
      = a • (if b = 0 then 0 else attentionDir θ η Λ t (l b) b (w.1 b r)
          (state₁ θ Λ u t (w.1 0)) r)
        + if b = 0 then 0 else attentionDir θ η₂ Λ t (l b) b (w.1 b r)
          (state₁ θ Λ u t (w.1 0)) r := fun b => by
    by_cases hb : b = 0
    · simp only [hb, ite_true, smul_zero, add_zero]
    · simp only [hb, ite_false, attentionDir_lin]
  simp only [h1, state₁Dir_lin, swigluDir_lin, Finset.sum_add_distrib, ← Finset.smul_sum]
  module

end Linear

/-! ### The derivatives are affine in the scales -/

section Affine

variable (θ η : N.Wts)

/-- The part of `headsDir` that comes from the motion of the weights. -/
theorem headsDir_affine (b : Fin N.B) {Q : Type*} [Fintype Q] (π : Fin N.H → Q → ℝ)
    (l : ℝ) (s : Fin N.H → Q → ℝ) (v v' : Q → Fin N.d → ℝ) :
    headsDir θ η b π (fun i => softmaxDir (π i) fun q => l * s i q) v v'
      = headsDir θ η b π 0 v v' + l • headsDir θ 0 b π (fun i => softmaxDir (π i) (s i)) v 0 := by
  have h1 : (fun i => softmaxDir (π i) fun q => l * s i q)
      = l • (fun i => softmaxDir (π i) (s i)) + 0 := by
    funext i
    have h2 := softmaxDir_lin l (π i) (s i) 0
    have h3 : softmaxDir (π i) (0 : Q → ℝ) = 0 := by
      funext q
      simp only [softmaxDir, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [h3, add_zero, add_zero] at h2
    rw [add_zero, Pi.smul_apply, ← h2]
    rfl
  have h := headsDir_lin θ l 0 η b π (fun i => softmaxDir (π i) (s i)) 0 v 0 v'
  rw [smul_zero, zero_add, smul_zero, zero_add] at h
  rw [h1, h, add_comm]

/-- The part of `unitsDir` that comes from the motion of the numbers. -/
theorem unitsDir_affine (b : Fin N.B) (y : Fin N.hid → ℝ) (m : ℝ) (c s : Fin N.hid → ℝ)
    (v v' : Fin N.d → ℝ) :
    unitsDir θ η b y (fun j => c j * (m * s j)) v v'
      = unitsDir θ η b y 0 v v' + m • unitsDir θ 0 b y (fun j => c j * s j) v 0 := by
  have h1 : (fun j => c j * (m * s j)) = m • (fun j => c j * s j) + 0 := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
    ring
  have h := unitsDir_lin θ m 0 η b y (fun j => c j * s j) 0 v 0 v'
  rw [smul_zero, zero_add, smul_zero, zero_add] at h
  rw [h1, h, add_comm]

variable [NeZero N.B] (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ)

/-- **The limit of the derivative is affine in the scales** of the layers. -/
theorem exists_limitDir_affine (r : Fin Λ.n) (w : Numbers N Λ.n) :
    ∃ (A : Fin N.dOut → ℝ) (B C : Fin N.B → Fin N.dOut → ℝ), ∀ l m : Fin N.B → ℝ,
      limitDir θ η Λ u t l m r w = A + ∑ b, l b • B b + ∑ b, m b • C b := by
  classical
  -- the first layer
  obtain ⟨A₀, B₀, h₀⟩ : ∃ A B : Fin N.d → ℝ, ∀ l, state₁Dir θ η Λ u t l (w.1 0) r = A + l • B := by
    refine ⟨rowsDir θ η Λ u r + headsDir θ η 0 (w.1 0 r) 0 (attRead θ Λ t (rows θ Λ u))
        (attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u)) * gates θ 1 (time Λ t r)
      + heads θ 0 (w.1 0 r) (attRead θ Λ t (rows θ Λ u)) * gatesDir θ η 1 (time Λ t r),
      headsDir θ 0 0 (w.1 0 r) (fun i => softmaxDir (w.1 0 r i) (scoreDir θ η Λ 0 i
        (attRead θ Λ t (rows θ Λ u))
        (attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u)) r)) (attRead θ Λ t (rows θ Λ u)) 0
        * gates θ 1 (time Λ t r), fun l => ?_⟩
    rw [state₁Dir, headsDir_affine, add_mul, smul_mul_assoc]
    module
  -- the later attention layers
  have h₁ : ∀ b, ∃ A B : Fin N.d → ℝ, ∀ l, (if b = 0 then 0 else attentionDir θ η Λ t l b (w.1 b r)
      (state₁ θ Λ u t (w.1 0)) r) = A + l • B := fun b => by
    by_cases hb : b = 0
    · exact ⟨0, 0, fun l => by simp only [hb, ite_true, smul_zero, add_zero]⟩
    · simp only [hb, ite_false, attentionDir, headsDir_affine, add_mul, smul_mul_assoc]
      exact ⟨_, _, fun l => rfl⟩
  -- the SwiGLU layers
  have h₂ : ∀ b, ∃ A B : Fin N.d → ℝ, ∀ m, swigluDir θ η (time Λ t r) m b (w.2 b r)
      (state₁ θ Λ u t (w.1 0) r) = A + m • B := fun b => by
    simp only [swigluDir, unitsDir_affine, add_mul, smul_mul_assoc, add_right_comm]
    exact ⟨_, _, fun m => rfl⟩
  choose A₁ B₁ h₁ using h₁
  choose A₂ B₂ h₂ using h₂
  -- the readout
  let L : (Fin N.d → ℝ) →ₗ[ℝ] (Fin N.dOut → ℝ) :=
    { toFun := outDir θ 0 t (state₁ θ Λ u t (w.1 0) r)
      map_add' := fun x y => by
        have h := outDir_lin θ 1 0 0 t (state₁ θ Λ u t (w.1 0) r) x y
        rwa [one_smul, one_smul, one_smul, add_zero] at h
      map_smul' := fun a x => by
        have h := outDir_lin θ a 0 0 t (state₁ θ Λ u t (w.1 0) r) x 0
        have h0 := outDir_lin θ 0 0 0 t (state₁ θ Λ u t (w.1 0) r) 0 0
        have h1 := outDir_lin θ 1 0 0 t (state₁ θ Λ u t (w.1 0) r) 0 0
        rw [one_smul, one_smul, one_smul, add_zero, add_zero] at h1
        rw [smul_zero, add_zero, add_zero, left_eq_add.1 h1, add_zero] at h
        exact h }
  have hL : ∀ x, outDir θ η t (state₁ θ Λ u t (w.1 0) r) x
      = L x + outDir θ η t (state₁ θ Λ u t (w.1 0) r) 0 := fun x => by
    have h := outDir_lin θ 1 0 η t (state₁ θ Λ u t (w.1 0) r) x 0
    rwa [one_smul, one_smul, one_smul, add_zero, zero_add] at h
  refine ⟨outDir θ η t (state₁ θ Λ u t (w.1 0) r) 0 + L (A₀ + ∑ b, A₁ b + ∑ b, A₂ b),
    fun b => L ((if b = 0 then B₀ else 0) + B₁ b), fun b => L (B₂ b), fun l m => ?_⟩
  have h3 : ∑ b, l b • ((if b = 0 then B₀ else 0) + B₁ b) = l 0 • B₀ + ∑ b, l b • B₁ b := by
    simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [← map_smul, ← map_sum]
  rw [h3, limitDir, hL, h₀]
  simp only [h₁, h₂, Finset.sum_add_distrib, map_add]
  abel

end Affine

/-! ### Analytic functions of the inputs and the numbers -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- The coordinates of an analytic function are analytic. -/
theorem ana_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → ι → E} (hf : AnalyticAt ℝ f p) (i : ι) : AnalyticAt ℝ (fun x => f x i) p :=
  analyticAt_pi_iff.1 hf i

/-- Products of an analytic row and a fixed matrix are analytic. -/
theorem ana_vecMul {m n : Type*} [Fintype m] [Fintype n] {f : P → m → ℝ}
    (hf : AnalyticAt ℝ f p) (M : Matrix m n ℝ) : AnalyticAt ℝ (fun x => f x ᵥ* M) p :=
  ((LinearMap.toContinuousLinearMap (Matrix.vecMulLinear M)).analyticAt _).comp_of_eq hf rfl

/-- Dot products of analytic rows are analytic. -/
theorem ana_dot {m : Type*} [Fintype m] {f g : P → m → ℝ} (hf : AnalyticAt ℝ f p)
    (hg : AnalyticAt ℝ g p) : AnalyticAt ℝ (fun x => f x ⬝ᵥ g x) p :=
  Finset.analyticAt_fun_sum _ fun i _ => (ana_apply hf i).fun_mul (ana_apply hg i)

/-- The value of an analytic family of linear maps at an analytic vector is analytic. -/
theorem ana_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : P → E →L[ℝ] F} {g : P → E} (hf : AnalyticAt ℝ f p)
    (hg : AnalyticAt ℝ g p) : AnalyticAt ℝ (fun x => f x (g x)) p :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (f p, g p)).comp_of_eq
    (hf.prod hg) rfl

/-- RMSNorm of an analytic row is analytic. -/
theorem ana_rmsRow {d : Type*} [Fintype d] {ε : ℝ} (hε : 0 < ε) {f : P → d → ℝ}
    (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ (fun x => rmsRow ε (f x)) p := by
  have h0 : 0 < (f p ⬝ᵥ f p) / (Fintype.card d : ℝ) + ε :=
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (f p i))
      (Nat.cast_nonneg _)) hε
  have h1 : AnalyticAt ℝ (fun x => (f x ⬝ᵥ f x) / (Fintype.card d : ℝ) + ε) p :=
    (ana_dot hf hf).div_const.fun_add analyticAt_const
  -- the inverse of the square root is `e^{-log(·)/2}` at a positive number
  have h2 : AnalyticAt ℝ (fun y : ℝ => (Real.sqrt y)⁻¹)
      ((f p ⬝ᵥ f p) / (Fintype.card d : ℝ) + ε) := by
    have h : AnalyticAt ℝ (fun y => Real.exp (Real.log y * (-(1 / 2))))
        ((f p ⬝ᵥ f p) / (Fintype.card d : ℝ) + ε) :=
      ((analyticAt_log h0).mul analyticAt_const).rexp
    refine h.congr ?_
    filter_upwards [lt_mem_nhds h0] with y hy
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy.le, Real.rpow_def_of_pos hy]
  exact (h2.comp_of_eq h1 rfl).fun_smul hf

/-- LayerNorm is RMSNorm after a linear map. -/
theorem ana_lnRow {d : Type*} [Fintype d] {ε : ℝ} (hε : 0 < ε) {f : P → d → ℝ}
    (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ (fun x => lnRow ε (f x)) p :=
  ana_rmsRow hε (AnalyticAt.pi fun j => (ana_apply hf j).fun_sub
    (Finset.analyticAt_fun_sum _ fun i _ => ana_apply hf i).div_const)

/-- The derivative of LayerNorm is analytic in the row and its motion. -/
theorem ana_lnDir {d : Type*} [Fintype d] {ε : ℝ} (hε : 0 < ε) {f g : P → d → ℝ}
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (fun x => lnDir ε (f x) (g x)) p := by
  have h : AnalyticAt ℝ (lnRow ε) (f p) := ana_lnRow hε analyticAt_id
  exact ana_clm (h.fderiv.comp_of_eq hf rfl) hg

variable (θ η : N.Wts)

/-- What an attention layer reads is analytic in the hidden states. -/
theorem ana_attRead (hε : 0 < N.ε) (Λ : Layout) (t : ℝ) {h : P → Fin Λ.n → Fin N.d → ℝ}
    (hh : AnalyticAt ℝ h p) : AnalyticAt ℝ (fun x => attRead θ Λ t (h x)) p :=
  AnalyticAt.pi fun q => (ana_lnRow hε (ana_apply hh q)).fun_mul analyticAt_const

/-- Its derivative is analytic in the hidden states and their motion. -/
theorem ana_attReadDir (hε : 0 < N.ε) (Λ : Layout) (t : ℝ) {h h' : P → Fin Λ.n → Fin N.d → ℝ}
    (hh : AnalyticAt ℝ h p) (hh' : AnalyticAt ℝ h' p) :
    AnalyticAt ℝ (fun x => attReadDir θ η Λ t (h x) (h' x)) p :=
  AnalyticAt.pi fun q => ((ana_lnDir hε (ana_apply hh q) (ana_apply hh' q)).fun_mul
    analyticAt_const).fun_add ((ana_lnRow hε (ana_apply hh q)).fun_mul analyticAt_const)

/-- What a SwiGLU layer reads is analytic in the hidden state. -/
theorem ana_mlpRead (hε : 0 < N.ε) (t : ℝ) {h : P → Fin N.d → ℝ} (hh : AnalyticAt ℝ h p) :
    AnalyticAt ℝ (fun x => mlpRead θ t (h x)) p :=
  (ana_lnRow hε hh).fun_mul analyticAt_const

/-- The scores of a head are analytic in the weights and the rows. -/
theorem ana_qkScore {d h : Type*} [Fintype d] [Fintype h] {ε : ℝ} (hε : 0 < ε)
    (R : Matrix h h ℝ) (w : ScoreWts d h × (d → ℝ) × (d → ℝ)) :
    AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => qkScore ε R p.1 p.2.1 p.2.2) w := by
  -- the entries of the weights and the rows
  have hWQ : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.1.1.1) w :=
    analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq analyticAt_fst rfl) rfl
  have hWK : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.1.1.2) w :=
    analyticAt_snd.comp_of_eq (analyticAt_fst.comp_of_eq analyticAt_fst rfl) rfl
  have hgQ : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.1.2.1) w :=
    analyticAt_fst.comp_of_eq (analyticAt_snd.comp_of_eq analyticAt_fst rfl) rfl
  have hgK : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.1.2.2) w :=
    analyticAt_snd.comp_of_eq (analyticAt_snd.comp_of_eq analyticAt_fst rfl) rfl
  have ha : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.2.1) w :=
    analyticAt_fst.comp_of_eq analyticAt_snd rfl
  have hb : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.2.2) w :=
    analyticAt_snd.comp_of_eq analyticAt_snd rfl
  have hq : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.2.1 ᵥ* p.1.1.1) w :=
    AnalyticAt.pi fun j => Finset.analyticAt_fun_sum _ fun i _ => (ana_apply ha i).fun_mul
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hWQ i) j)
  have hk : AnalyticAt ℝ (fun p : ScoreWts d h × (d → ℝ) × (d → ℝ) => p.2.2 ᵥ* p.1.1.2) w :=
    AnalyticAt.pi fun j => Finset.analyticAt_fun_sum _ fun i _ => (ana_apply hb i).fun_mul
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hWK i) j)
  exact ana_dot (ana_vecMul ((ana_rmsRow hε hq).fun_mul hgQ) R) ((ana_rmsRow hε hk).fun_mul hgK)

/-- The scores are analytic in the rows. -/
theorem ana_score (hεq : 0 < N.εq) (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    {v : P → Fin Λ.n → Fin N.d → ℝ} (hv : AnalyticAt ℝ v p) (r q : Fin Λ.n) :
    AnalyticAt ℝ (fun x => score θ Λ b i (v x) r q) p := by
  have h : AnalyticAt ℝ (fun x => (scoreWts θ b i, v x r, v x q)) p :=
    analyticAt_const.prod ((ana_apply hv r).prod (ana_apply hv q))
  exact ((ana_qkScore hεq _ _).comp_of_eq h rfl).div_const

/-- The derivatives of the scores are analytic in the rows and their motion. -/
theorem ana_scoreDir (hεq : 0 < N.εq) (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    {v v' : P → Fin Λ.n → Fin N.d → ℝ} (hv : AnalyticAt ℝ v p) (hv' : AnalyticAt ℝ v' p)
    (r q : Fin Λ.n) : AnalyticAt ℝ (fun x => scoreDir θ η Λ b i (v x) (v' x) r q) p := by
  have h : AnalyticAt ℝ (fun x => (scoreWts θ b i, v x r, v x q)) p :=
    analyticAt_const.prod ((ana_apply hv r).prod (ana_apply hv q))
  have h' : AnalyticAt ℝ (fun x => (scoreWts η b i, v' x r, v' x q)) p :=
    analyticAt_const.prod ((ana_apply hv' r).prod (ana_apply hv' q))
  exact (ana_clm ((ana_qkScore hεq _ _).fderiv.comp_of_eq h rfl) h').div_const

/-- The motion of attention weights is analytic in the weights and the motion of the scores. -/
theorem ana_softmaxDir {Q : Type*} [Fintype Q] {w z : P → Q → ℝ} (hw : AnalyticAt ℝ w p)
    (hz : ∀ q, AnalyticAt ℝ (fun x => z x q) p) :
    AnalyticAt ℝ (fun x => softmaxDir (w x) (z x)) p :=
  AnalyticAt.pi fun q => (ana_apply hw q).fun_mul ((hz q).fun_sub
    (Finset.analyticAt_fun_sum _ fun q' _ => (ana_apply hw q').fun_mul (hz q')))

/-- Attention weights are analytic in the scores. -/
theorem ana_softmaxRow {Q : Type*} [Fintype Q] (sees : Q → Prop) [DecidablePred sees]
    {z : P → Q → ℝ} (hz : ∀ q, AnalyticAt ℝ (fun x => z x q) p) :
    AnalyticAt ℝ (fun x => softmaxRow sees (z x)) p := by
  refine AnalyticAt.pi fun q => ?_
  by_cases hq : sees q
  · simp only [softmaxRow, hq, ite_true]
    have h1 : ∀ q, AnalyticAt ℝ (fun x => Real.exp (z x q)) p := fun q => (hz q).rexp
    refine (h1 q).fun_div (Finset.analyticAt_fun_sum _ fun q' _ => ?_) ?_
    · by_cases hq' : sees q'
      · simpa only [hq', ite_true] using h1 q'
      · simpa only [hq', ite_false] using analyticAt_const
    · refine (Finset.sum_pos' (fun q' _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩).ne'
      · split_ifs <;> positivity
      · rw [ite_eq_left hq]
        positivity
  · simp only [softmaxRow, hq, ite_false]
    exact analyticAt_const

/-- The sigmoid is analytic. -/
theorem ana_sigmoid {z : P → ℝ} (hz : AnalyticAt ℝ z p) :
    AnalyticAt ℝ (fun x => Real.sigmoid (z x)) p := by
  simp only [Real.sigmoid]
  exact (analyticAt_const.fun_add hz.fun_neg.rexp).fun_inv
    (add_pos one_pos (Real.exp_pos _)).ne'

/-- `headOut` is analytic in the row. -/
theorem ana_headOut (b : Fin N.B) (i : Fin N.H) {v : P → Fin N.d → ℝ} (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun x => headOut θ b i (v x)) p := ana_vecMul (ana_vecMul hv _) _

/-- `headDir` is analytic in the row and its motion. -/
theorem ana_headDir (b : Fin N.B) (i : Fin N.H) {v v' : P → Fin N.d → ℝ} (hv : AnalyticAt ℝ v p)
    (hv' : AnalyticAt ℝ v' p) : AnalyticAt ℝ (fun x => headDir θ η b i (v x) (v' x)) p :=
  (ana_vecMul ((ana_vecMul hv' _).fun_add (ana_vecMul hv _)) _).fun_add
    (ana_vecMul (ana_vecMul hv _) _)

/-- `heads` is analytic in the attention weights and the rows. -/
theorem ana_heads (b : Fin N.B) {Q : Type*} [Fintype Q] {π : P → Fin N.H → Q → ℝ}
    {v : P → Q → Fin N.d → ℝ} (hπ : AnalyticAt ℝ π p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun x => heads θ b (π x) (v x)) p :=
  Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun q _ =>
    (ana_apply (ana_apply hπ i) q).fun_smul (ana_headOut θ b i (ana_apply hv q))

/-- `headsDir` is analytic in the attention weights, the rows and their motions. -/
theorem ana_headsDir (b : Fin N.B) {Q : Type*} [Fintype Q] {π π' : P → Fin N.H → Q → ℝ}
    {v v' : P → Q → Fin N.d → ℝ} (hπ : AnalyticAt ℝ π p) (hπ' : AnalyticAt ℝ π' p)
    (hv : AnalyticAt ℝ v p) (hv' : AnalyticAt ℝ v' p) :
    AnalyticAt ℝ (fun x => headsDir θ η b (π x) (π' x) (v x) (v' x)) p :=
  Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun q _ =>
    ((ana_apply (ana_apply hπ i) q).fun_smul
      (ana_headDir θ η b i (ana_apply hv q) (ana_apply hv' q))).fun_add
    ((ana_apply (ana_apply hπ' i) q).fun_smul (ana_headOut θ b i (ana_apply hv q)))

/-- The dot product of an analytic row and a fixed row is analytic. -/
theorem ana_dot_const {m : Type*} [Fintype m] {f : P → m → ℝ} (hf : AnalyticAt ℝ f p)
    (c : m → ℝ) : AnalyticAt ℝ (fun x => f x ⬝ᵥ c) p := ana_dot hf analyticAt_const

/-- `units` is analytic in the numbers and the row. -/
theorem ana_units (b : Fin N.B) {y : P → Fin N.hid → ℝ} {v : P → Fin N.d → ℝ}
    (hy : AnalyticAt ℝ y p) (hv : AnalyticAt ℝ v p) :
    AnalyticAt ℝ (fun x => units θ b (y x) (v x)) p :=
  Finset.analyticAt_fun_sum _ fun j _ =>
    (((ana_apply hy j).fun_mul (ana_dot_const hv _)).fun_mul (ana_dot_const hv _)).fun_smul
      analyticAt_const

/-- `gateArgDir` is analytic in the row and its motion. -/
theorem ana_gateArgDir (b : Fin N.B) {v v' : P → Fin N.d → ℝ} (hv : AnalyticAt ℝ v p)
    (hv' : AnalyticAt ℝ v' p) (j : Fin N.hid) :
    AnalyticAt ℝ (fun x => gateArgDir θ η b (v x) (v' x) j) p :=
  (ana_dot_const hv' _).fun_add (ana_dot_const hv _)

/-- `unitsDir` is analytic in the numbers, the row and their motions. -/
theorem ana_unitsDir (b : Fin N.B) {y y' : P → Fin N.hid → ℝ} {v v' : P → Fin N.d → ℝ}
    (hy : AnalyticAt ℝ y p) (hy' : AnalyticAt ℝ y' p) (hv : AnalyticAt ℝ v p)
    (hv' : AnalyticAt ℝ v' p) :
    AnalyticAt ℝ (fun x => unitsDir θ η b (y x) (y' x) (v x) (v' x)) p :=
  Finset.analyticAt_fun_sum _ fun j _ =>
    ((((((ana_apply hy' j).fun_mul (ana_dot_const hv _)).fun_mul (ana_dot_const hv _)).fun_add
      (((ana_apply hy j).fun_mul (ana_gateArgDir θ η b hv hv' j)).fun_mul
        (ana_dot_const hv _))).fun_add
      (((ana_apply hy j).fun_mul (ana_dot_const hv _)).fun_mul
        ((ana_dot_const hv' _).fun_add (ana_dot_const hv _)))).fun_smul analyticAt_const).fun_add
    ((((ana_apply hy j).fun_mul (ana_dot_const hv _)).fun_mul (ana_dot_const hv _)).fun_smul
      analyticAt_const)

/-- `outDir` is analytic in the hidden state and its motion. -/
theorem ana_outDir (hε : 0 < N.ε) (t : ℝ) {h h' : P → Fin N.d → ℝ} (hh : AnalyticAt ℝ h p)
    (hh' : AnalyticAt ℝ h' p) : AnalyticAt ℝ (fun x => outDir θ η t (h x) (h' x)) p :=
  (ana_vecMul (((ana_lnDir hε hh hh').fun_mul analyticAt_const).fun_add
    ((ana_lnRow hε hh).fun_mul analyticAt_const)) _).fun_add
    (ana_vecMul ((ana_lnRow hε hh).fun_mul analyticAt_const) _)

/-! ### The embedded rows -/

/-- The argument of the activation of the text projection is analytic in the embedding. -/
theorem ana_textArg (hεt : 0 < N.εt) {c : P → Fin N.text → ℝ} (hc : AnalyticAt ℝ c p) :
    AnalyticAt ℝ (fun x => textArg θ (c x)) p :=
  ana_vecMul ((ana_rmsRow hεt hc).fun_mul analyticAt_const) _

/-- The embedded rows are analytic in the inputs. -/
theorem ana_rows (hεt : 0 < N.εt) (hact : AnalyticOnNhd ℝ N.act Set.univ) (Λ : Layout)
    {u : P → Tokens N Λ.n} (hu : AnalyticAt ℝ u p) : AnalyticAt ℝ (fun x => rows θ Λ (u x)) p := by
  refine AnalyticAt.pi fun r => ?_
  by_cases h : Λ.kind r = .text
  · simp only [rows, h, ite_true]
    have h1 : AnalyticAt ℝ (fun x => (u x r).1) p :=
      analyticAt_fst.comp_of_eq (ana_apply hu r) rfl
    exact ana_vecMul (AnalyticAt.pi fun i => (hact _ trivial).comp_of_eq
      (ana_apply (ana_textArg θ hεt h1) i) rfl) _
  · simp only [rows, h, ite_false]
    have h1 : AnalyticAt ℝ (fun x => (u x r).2) p :=
      analyticAt_snd.comp_of_eq (ana_apply hu r) rfl
    exact ana_vecMul h1 _

/-- The derivatives of the embedded rows are analytic in the inputs. -/
theorem ana_rowsDir (hεt : 0 < N.εt) (hact : AnalyticOnNhd ℝ N.act Set.univ) (Λ : Layout)
    {u : P → Tokens N Λ.n} (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (fun x => rowsDir θ η Λ (u x)) p := by
  refine AnalyticAt.pi fun r => ?_
  by_cases h : Λ.kind r = .text
  · simp only [rowsDir, h, ite_true]
    have h1 : AnalyticAt ℝ (fun x => (u x r).1) p :=
      analyticAt_fst.comp_of_eq (ana_apply hu r) rfl
    have h2 : AnalyticAt ℝ (fun x => textArgDir θ η (u x r).1) p :=
      (ana_vecMul ((ana_rmsRow hεt h1).fun_mul analyticAt_const) _).fun_add
        (ana_vecMul ((ana_rmsRow hεt h1).fun_mul analyticAt_const) _)
    exact (ana_vecMul (AnalyticAt.pi fun i => ((hact.deriv _ trivial).comp_of_eq
      (ana_apply (ana_textArg θ hεt h1) i) rfl).fun_mul (ana_apply h2 i)) _).fun_add
      (ana_vecMul (AnalyticAt.pi fun i => (hact _ trivial).comp_of_eq
        (ana_apply (ana_textArg θ hεt h1) i) rfl) _)
  · simp only [rowsDir, h, ite_false]
    have h1 : AnalyticAt ℝ (fun x => (u x r).2) p :=
      analyticAt_snd.comp_of_eq (ana_apply hu r) rfl
    exact ana_vecMul h1 _

/-! ### The limit of the derivative -/

variable [NeZero N.B] (Λ : Layout) (t : ℝ)

/-- The hidden states after the first layer are analytic in the inputs and the attention weights. -/
theorem ana_state₁ (hε : 0 < N.ε) (hεt : 0 < N.εt) (hact : AnalyticOnNhd ℝ N.act Set.univ)
    {u : P → Tokens N Λ.n} (hu : AnalyticAt ℝ u p) {π : P → Fin Λ.n → Fin N.H → Fin Λ.n → ℝ}
    (hπ : AnalyticAt ℝ π p) : AnalyticAt ℝ (fun x => state₁ θ Λ (u x) t (π x)) p := by
  have h1 := ana_rows θ hεt hact Λ hu
  exact AnalyticAt.pi fun r => (ana_apply h1 r).fun_add
    ((ana_heads θ 0 (ana_apply hπ r) (ana_attRead θ hε Λ t h1)).fun_mul analyticAt_const)

/-- Their derivatives are analytic in the inputs and the attention weights. -/
theorem ana_state₁Dir (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) {u : P → Tokens N Λ.n} (hu : AnalyticAt ℝ u p)
    {π : P → Fin Λ.n → Fin N.H → Fin Λ.n → ℝ} (hπ : AnalyticAt ℝ π p) (l : ℝ) (r : Fin Λ.n) :
    AnalyticAt ℝ (fun x => state₁Dir θ η Λ (u x) t l (π x) r) p := by
  have h1 := ana_rows θ hεt hact Λ hu
  have h2 := ana_rowsDir θ η hεt hact Λ hu
  have h3 := ana_attRead θ hε Λ t h1
  have h4 := ana_attReadDir θ η hε Λ t h1 h2
  refine ((ana_apply h2 r).fun_add ((ana_headsDir θ η 0 (ana_apply hπ r)
    (AnalyticAt.pi fun i => ?_) h3 h4).fun_mul analyticAt_const)).fun_add
    ((ana_heads θ 0 (ana_apply hπ r) h3).fun_mul analyticAt_const)
  exact ana_softmaxDir (ana_apply (ana_apply hπ r) i) fun q =>
    analyticAt_const.fun_mul (ana_scoreDir θ η hεq Λ 0 i h3 h4 r q)

omit [NeZero N.B] in
/-- `attentionDir` is analytic in the attention weights and the hidden states. -/
theorem ana_attentionDir (hε : 0 < N.ε) (hεq : 0 < N.εq) (l : ℝ) (b : Fin N.B)
    {π : P → Fin N.H → Fin Λ.n → ℝ} (hπ : AnalyticAt ℝ π p) {h : P → Fin Λ.n → Fin N.d → ℝ}
    (hh : AnalyticAt ℝ h p) (r : Fin Λ.n) :
    AnalyticAt ℝ (fun x => attentionDir θ η Λ t l b (π x) (h x) r) p := by
  have h3 := ana_attRead θ hε Λ t hh
  refine (ana_headsDir θ η b hπ (AnalyticAt.pi fun i => ?_) h3 analyticAt_const).fun_mul
    analyticAt_const
  exact ana_softmaxDir (ana_apply hπ i) fun q =>
    analyticAt_const.fun_mul (ana_scoreDir θ η hεq Λ b i h3 analyticAt_const r q)

omit [NeZero N.B] in
/-- `swigluDir` is analytic in the numbers and the hidden state. -/
theorem ana_swigluDir (hε : 0 < N.ε) (m : ℝ) (b : Fin N.B) {y : P → Fin N.hid → ℝ}
    (hy : AnalyticAt ℝ y p) {h : P → Fin N.d → ℝ} (hh : AnalyticAt ℝ h p) :
    AnalyticAt ℝ (fun x => swigluDir θ η t m b (y x) (h x)) p := by
  have h1 := ana_mlpRead θ hε t hh
  have h2 : AnalyticAt ℝ (fun x => lnRow N.ε (h x) * (φ θ t ᵥ* mM η 2)) p :=
    (ana_lnRow hε hh).fun_mul analyticAt_const
  refine ((ana_unitsDir θ η b hy (AnalyticAt.pi fun j => ?_) h1 h2).fun_mul
    analyticAt_const).fun_add ((ana_units θ b hy h1).fun_mul analyticAt_const)
  exact ((ana_apply hy j).fun_mul (analyticAt_const.fun_sub (ana_apply hy j))).fun_mul
    (analyticAt_const.fun_mul (ana_gateArgDir θ η b h1 h2 j))

/-- **The limit of the derivative is analytic** in the inputs and the numbers of the layers. -/
theorem ana_limitDir (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) {u : P → Tokens N Λ.n} (hu : AnalyticAt ℝ u p)
    {w : P → Numbers N Λ.n} (hw : AnalyticAt ℝ w p) (l m : Fin N.B → ℝ) (r : Fin Λ.n) :
    AnalyticAt ℝ (fun x => limitDir θ η Λ (u x) t l m r (w x)) p := by
  have h1 : AnalyticAt ℝ (fun x => (w x).1) p := analyticAt_fst.comp_of_eq hw rfl
  have h2 : AnalyticAt ℝ (fun x => (w x).2) p := analyticAt_snd.comp_of_eq hw rfl
  have h3 := ana_state₁ θ Λ t hε hεt hact hu (ana_apply h1 0)
  refine ana_outDir θ η hε t (ana_apply h3 r)
    (((ana_state₁Dir θ η Λ t hε hεq hεt hact hu (ana_apply h1 0) (l 0) r).fun_add
      (Finset.analyticAt_fun_sum _ fun b _ => ?_)).fun_add
      (Finset.analyticAt_fun_sum _ fun b _ => ana_swigluDir θ η _ hε (m b) b
        (ana_apply (ana_apply h2 b) r) (ana_apply h3 r)))
  by_cases hb : b = 0
  · simp only [hb, ite_true]
    exact analyticAt_const
  · simp only [hb, ite_false]
    exact ana_attentionDir θ η Λ t hε hεq (l b) b (ana_apply (ana_apply h1 b) r) h3 r

end Analytic

/-! ### The attention weights of a token, but one -/

section Rows

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (sees : Q → Prop) [DecidablePred sees] (ref : Q)

/-- **The attention weights of a token from all of them but one:** they add up to `1`, which gives
the weight of the token `ref`. -/
def rowOf (y : {q : Q // sees q ∧ q ≠ ref} → ℝ) (q : Q) : ℝ :=
  if h : sees q ∧ q ≠ ref then y ⟨q, h⟩ else if sees q then 1 - ∑ s, y s else 0

variable {sees ref}

/-- Attention weights are the row that belongs to their numbers. -/
theorem rowOf_eq {w : Q → ℝ} (hw : IsWeights sees w) :
    rowOf sees ref (fun q => w q) = w := by
  funext q
  unfold rowOf
  by_cases h : sees q ∧ q ≠ ref
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    by_cases hq : sees q
    · -- the token `q = ref`: the weights add up to `1`
      have e : q = ref := not_not.1 fun hne => h ⟨hq, hne⟩
      have h1 : ∑ s : {q : Q // sees q ∧ q ≠ ref}, w s
          = ∑ s ∈ Finset.univ.filter fun s => sees s ∧ s ≠ ref, w s :=
        (Finset.sum_subtype _ (fun s => by simp) w).symm
      have h2 : ∑ s ∈ Finset.univ.filter (fun s => sees s ∧ s ≠ ref), w s
          = ∑ s ∈ Finset.univ.erase ref, w s := by
        refine Finset.sum_subset (fun s hs => ?_) fun s hs hs' => ?_
        · exact Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hs).2.2, Finset.mem_univ s⟩
        · exact hw.1 s fun h => hs' (Finset.mem_filter.2
            ⟨Finset.mem_univ s, h, (Finset.mem_erase.1 hs).1⟩)
      rw [ite_eq_left hq, h1, h2, ← hw.2 ⟨q, hq⟩,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ref), add_sub_cancel_right, e]
    · rw [ite_eq_right hq, hw.1 q hq]

omit [DecidableEq Q] in
/-- The softmax gives attention weights. -/
theorem isWeights_softmaxRow (z : Q → ℝ) : IsWeights sees (softmaxRow sees z) := by
  refine ⟨fun q hq => by simp only [softmaxRow, hq, ite_false], fun ⟨q, hq⟩ => ?_⟩
  have h : 0 < ∑ q', if sees q' then Real.exp (z q') else 0 := by
    refine Finset.sum_pos' (fun q' _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
    · split_ifs <;> positivity
    · rw [ite_eq_left hq]
      positivity
  rw [← div_self h.ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun q' _ => by simp only [softmaxRow]; split_ifs <;> simp

/-- The row is analytic in the numbers. -/
theorem ana_rowOf {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {y : P → {q : Q // sees q ∧ q ≠ ref} → ℝ} (hy : AnalyticAt ℝ y p) :
    AnalyticAt ℝ (fun x => rowOf sees ref (y x)) p := by
  refine AnalyticAt.pi fun q => ?_
  unfold rowOf
  by_cases h : sees q ∧ q ≠ ref
  · simp only [dite_eq_left h]
    exact ana_apply hy _
  · by_cases hs : sees q
    · simp only [dite_eq_right h, ite_eq_left hs]
      exact analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun s _ => ana_apply hy s)
    · simp only [dite_eq_right h, ite_eq_right hs]
      exact analyticAt_const

end Rows

/-! ### The maps and the numbers at several timesteps -/

/-- A sum over the timesteps that is not constant in one summand is not constant. -/
theorem exists_ne_of_component {S : ℕ} {A : Type*} (f : Fin S → A → ℝ) (j₀ : Fin S) {a a' : A}
    (h : f j₀ a ≠ f j₀ a') : ∃ x x' : Fin S → A, ∑ j, f j (x j) ≠ ∑ j, f j (x' j) := by
  refine ⟨fun _ => a, Function.update (fun _ => a) j₀ a', fun e => h ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self] at e
  have h1 : ∑ j ∈ Finset.univ.erase j₀, f j (Function.update (fun _ => a) j₀ a' j)
      = ∑ j ∈ Finset.univ.erase j₀, f j a := Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1] at e
  exact add_right_cancel e

/-- A function of the scales that is affine is given by its values at `0` and at the unit vectors.
-/
theorem affine_eq {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    {f : (ι → ℝ) → E} {A : E} {B : ι → E} (h : ∀ c, f c = A + ∑ k, c k • B k) (c : ι → ℝ) :
    f c = f 0 + ∑ k, c k • (f (Pi.single k 1) - f 0) := by
  have h0 : f 0 = A := by
    rw [h]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  have h1 : ∀ k, f (Pi.single k 1) - f 0 = B k := fun k => by
    rw [h0, h, add_sub_cancel_left, Finset.sum_eq_single k, Pi.single_eq_same, one_smul]
    · intro k' _ hk
      rw [Pi.single_eq_of_ne hk, zero_smul]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  simp only [h1]
  rw [h0, h c]

variable [NeZero N.B] (θ : N.Wts) (Λ : Layout) {S : ℕ} (t : Fin S → ℝ)

/-- The limits of the derivatives at the target tokens and at all timesteps, as a linear map in the
direction, for given inputs `x j` and numbers `w j` at every timestep. -/
noncomputable def limitMap (l m : Fin N.B → ℝ) (x : Fin S → Tokens N Λ.n)
    (w : Fin S → Numbers N Λ.n) :
    N.Wts →ₗ[ℝ] (Fin S → {r : Fin Λ.n // Λ.kind r = .target} → Fin N.dOut → ℝ) where
  toFun η j r := limitDir θ η Λ (x j) (t j) l m r (w j)
  map_add' η η₂ := funext fun j => funext fun r => by
    have h := limitDir_lin θ 1 η η₂ Λ (x j) (t j) l m r (w j)
    rwa [one_smul, one_smul] at h
  map_smul' a η := funext fun j => funext fun r => by
    have h := limitDir_lin θ a η 0 Λ (x j) (t j) l m r (w j)
    have h1 := limitDir_lin θ 1 0 0 Λ (x j) (t j) l m r (w j)
    rw [one_smul, one_smul, add_zero] at h1
    rwa [left_eq_add.1 h1, add_zero, add_zero] at h

/-- The values of `limitMap`. -/
theorem limitMap_apply (l m : Fin N.B → ℝ) (x : Fin S → Tokens N Λ.n) (w : Fin S → Numbers N Λ.n)
    (η : N.Wts) (j : Fin S) (r : {r : Fin Λ.n // Λ.kind r = .target}) :
    limitMap θ Λ t l m x w η j r = limitDir θ η Λ (x j) (t j) l m r (w j) := rfl

/-- The maps are affine in scales `c` on which the scales of the layers depend in an affine way. -/
theorem limitMap_affine {ι : Type*} [Fintype ι] [DecidableEq ι] {l m : (ι → ℝ) → Fin N.B → ℝ}
    {α α' : Fin N.B → ℝ} {β β' : ι → Fin N.B → ℝ} (hl : ∀ c b, l c b = α b + ∑ k, c k * β k b)
    (hm : ∀ c b, m c b = α' b + ∑ k, c k * β' k b) (x : Fin S → Tokens N Λ.n)
    (w : Fin S → Numbers N Λ.n) (c : ι → ℝ) :
    limitMap θ Λ t (l c) (m c) x w = limitMap θ Λ t (l 0) (m 0) x w
      + ∑ k, c k • (limitMap θ Λ t (l (Pi.single k 1)) (m (Pi.single k 1)) x w
        - limitMap θ Λ t (l 0) (m 0) x w) := by
  refine LinearMap.ext fun η => funext fun j => funext fun r => ?_
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, limitMap_apply]
  obtain ⟨A, B, C, h⟩ := exists_limitDir_affine θ η Λ (x j) (t j) r (w j)
  refine affine_eq (f := fun c => limitDir θ η Λ (x j) (t j) (l c) (m c) r (w j))
    (A := A + ∑ b, α b • B b + ∑ b, α' b • C b)
    (B := fun k => ∑ b, β k b • B b + ∑ b, β' k b • C b) (fun c => ?_) c
  -- exchange the sums over the layers and over the scales
  have h1 : ∀ (γ : ι → Fin N.B → ℝ) (D : Fin N.B → Fin N.dOut → ℝ),
      ∑ b, (∑ k, c k * γ k b) • D b = ∑ k, c k • ∑ b, γ k b • D b := fun γ D => by
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  simp only [h, hl, hm, add_smul, Finset.sum_add_distrib, smul_add, h1]
  abel

/-- The numbers of all layers, if the first attention layer has the weights `π`, and the later
layers have their numbers at the scales `l`, `m`. -/
noncomputable def laterNumbers (u : Tokens N Λ.n) (t : ℝ) (l m : Fin N.B → ℝ)
    (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) : Numbers N Λ.n :=
  (fun b r i => if b = 0 then π r i else softmaxRow (Λ.sees r) fun q => l b
      * score θ Λ b i (attRead θ Λ t (state₁ θ Λ u t π)) r q,
    fun b r j => Real.sigmoid (m b
      * (mlpRead θ (time Λ t r) (state₁ θ Λ u t π r) ⬝ᵥ (mGate θ b)ᵀ j)))

/-- The numbers at the weights of the first layer are those of `realNumbers`. -/
theorem laterNumbers_firstWeights (u : Tokens N Λ.n) (t : ℝ) {l l' : Fin N.B → ℝ}
    (m : Fin N.B → ℝ) (hl : ∀ b, b ≠ 0 → l' b = l b) :
    laterNumbers θ Λ u t l' m (firstWeights θ Λ u t (l 0)) = realNumbers θ Λ u t l m := by
  refine Prod.ext (funext fun b => funext fun r => funext fun i => ?_) rfl
  by_cases hb : b = 0
  · simp only [laterNumbers, realNumbers, hb, ite_true]
  · simp only [laterNumbers, realNumbers, hb, ite_false, hl b hb]

/-- The inputs at all timesteps, with one further variable. -/
abbrev Inputs (N : Design) (Λ : Layout) (S : ℕ) : Type := (Fin S → Tokens N Λ.n) × ℝ

/-- The free attention weights of one layer at all timesteps. -/
abbrev FreeAtt (N : Design) (Λ : Layout) (S : ℕ) (ref : Fin Λ.n → Fin Λ.n) : Type :=
  ∀ r : Fin Λ.n, Fin S × Fin N.H → {q : Fin Λ.n // Λ.sees r q ∧ q ≠ ref r} → ℝ

/-- The free numbers of the gates of one layer at all timesteps. -/
abbrev FreeGates (N : Design) (Λ : Layout) (S : ℕ) : Type := Fin S × Fin Λ.n × Fin N.hid → ℝ

variable {ref : Fin Λ.n → Fin Λ.n}

/-- The attention weights at the timestep `j`. -/
def attOf (y : FreeAtt N Λ S ref) (j : Fin S) (r : Fin Λ.n) (i : Fin N.H) : Fin Λ.n → ℝ :=
  rowOf (Λ.sees r) (ref r) (y r (j, i))

omit [NeZero N.B] in
/-- All families of attention weights occur. -/
theorem attOf_eq {π : Fin S → Fin Λ.n → Fin N.H → Fin Λ.n → ℝ}
    (hπ : ∀ j r i, IsWeights (Λ.sees r) (π j r i)) (j : Fin S) :
    attOf Λ (ref := ref) (fun r k q => π k.1 r k.2 q) j = π j :=
  funext fun r => funext fun i => rowOf_eq (hπ j r i)

section Ana

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

omit [NeZero N.B] in
/-- The attention weights are analytic in the free ones. -/
theorem ana_attOf {y : P → FreeAtt N Λ S ref} (hy : AnalyticAt ℝ y p) (j : Fin S) :
    AnalyticAt ℝ (fun x => attOf Λ (y x) j) p :=
  AnalyticAt.pi fun r => AnalyticAt.pi fun i => ana_rowOf
    (ana_apply (analyticAt_pi_iff.1 hy r) (j, i))

/-- The numbers of all layers are analytic in the inputs and the weights of the first layer. -/
theorem ana_laterNumbers (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) {u : P → Tokens N Λ.n} (hu : AnalyticAt ℝ u p)
    (t : ℝ) (l m : Fin N.B → ℝ) {π : P → Fin Λ.n → Fin N.H → Fin Λ.n → ℝ}
    (hπ : AnalyticAt ℝ π p) :
    AnalyticAt ℝ (fun x => laterNumbers θ Λ (u x) t l m (π x)) p := by
  have h1 := ana_state₁ θ Λ t hε hεt hact hu hπ
  refine AnalyticAt.prod (AnalyticAt.pi fun b => AnalyticAt.pi fun r => AnalyticAt.pi fun i => ?_)
    (AnalyticAt.pi fun b => AnalyticAt.pi fun r => AnalyticAt.pi fun j => ?_)
  · by_cases hb : b = 0
    · simp only [hb, ite_true]
      exact ana_apply (ana_apply hπ r) i
    · simp only [hb, ite_false]
      exact ana_softmaxRow _ fun q => analyticAt_const.fun_mul
        (ana_score θ hεq Λ b i (ana_attRead θ hε Λ t h1) r q)
  · exact ana_sigmoid (analyticAt_const.fun_mul
      (ana_dot_const (ana_mlpRead θ hε _ (ana_apply h1 r)) _))

/-- The maps are analytic in the inputs and the numbers. -/
theorem ana_limitMap (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) {x : P → Fin S → Tokens N Λ.n}
    (hx : AnalyticAt ℝ x p) {w : P → Fin S → Numbers N Λ.n}
    (hw : ∀ j, AnalyticAt ℝ (fun q => w q j) p) (l m : Fin N.B → ℝ) (η : N.Wts) :
    AnalyticAt ℝ (fun q => limitMap θ Λ t l m (x q) (w q) η) p :=
  AnalyticAt.pi fun j => AnalyticAt.pi fun r =>
    ana_limitDir θ η Λ (t j) hε hεq hεt hact (ana_apply hx j) (hw j) l m r

end Ana

end Diffusion.Qwen21.Design.FreeNumbersAux
