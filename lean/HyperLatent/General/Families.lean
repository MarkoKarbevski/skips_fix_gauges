import SkipsLean.Dimension.FunDimFamily
import SkipsLean.Dimension.GenericRankOn

/-!
# Flat directions of a family of functions

Paper, Section 2 and Appendix A ("Scope"): "The *functional dimension* of a network is the rank of
the Jacobian of the map from its `Params` parameters to its outputs, on a large enough set of inputs
(Grigsby et al., 2025)." "The functional dimension is the number of parameters minus the dimension
of the space of *flat* directions, those along which the output does not change to first order at
any input. As the outputs are analytic in the weights, it has the same value at almost all weights,
and this is its largest value (Karbevski and Mijoski, 2026, Appendix F)."

`Skips.funDimOf F p` (`SkipsLean/Dimension/FunDimFamily.lean`) is the functional dimension of any
family `F` of functions with parameters `p` in a normed space. Here, for any family:

* `flatOf F p`: the space of the flat directions at `p`.
* `funDimOf_add_finrank_flatOf`: functional dimension plus dimension of the flat directions is the
  number of parameters.
* `ae_funDimOf_ge`: at almost every parameter the functional dimension is at least its value at any
  given parameter, for a family that is analytic in the parameters.
* `eventually_finrank_comap_flatOf_le`, `eventually_finrank_flatOf_le`: the step "Small writes" of
  the proofs, on a space of directions or on all of them. If the Jacobians at the
  parameters `p τ`, after a rescaling `S τ` of the directions, converge as `τ → 0`, then for small
  `τ` the flat directions at `p τ` form a space of at most the dimension of the common kernel of the
  limits ("The rank is lower semicontinuous, so it suffices to study the directions for which this
  limit vanishes").
* `ae_funDimOf_ge_of_tendsto`: the two together, the lower bound of Theorems 2, 4 and 5.
-/

namespace HyperLatent

open Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {T dIn dOut : Type*} [Fintype T] [Fintype dIn] [Fintype dOut]

/-- **The flat directions of the family `F` at `p`:** the output does not change along them to first
order, at any input. -/
noncomputable def flatOf (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P) : Submodule ℝ P :=
  ⨅ x : Matrix T dIn ℝ, LinearMap.ker (fderiv ℝ (fun q => F q x) p).toLinearMap

omit [FiniteDimensional ℝ P] [Fintype T] [Fintype dIn] [Fintype dOut] in
theorem mem_flatOf {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ} {p η : P} :
    η ∈ flatOf F p ↔ ∀ x, fderiv ℝ (fun q => F q x) p η = 0 := by
  rw [flatOf, Submodule.mem_iInf]
  exact forall_congr' fun x => LinearMap.mem_ker

/-- Finitely many maps of a family of linear maps on a space of finite dimension already have the
common kernel of the family: adding a map can only shrink the kernel, so a kernel of least
dimension cannot shrink further. -/
private theorem exists_batch_fam {X Q M : Type*} [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ Q] [AddCommGroup M] [Module ℝ M] (J : X → Q →ₗ[ℝ] M) :
    ∃ (n : ℕ) (Y : Fin n → X), ∀ η, (∀ i, J (Y i) η = 0) → ∀ x, J x η = 0 := by
  -- among the common kernels of finitely many maps, take one of least dimension
  obtain ⟨n, Y, hY⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ (n : ℕ) (Y : Fin n → X),
      k = Module.finrank ℝ (LinearMap.ker (LinearMap.pi fun i => J (Y i)))})
    ⟨_, 0, fun i => i.elim0, rfl⟩
  refine ⟨n, Y, fun η hη x => ?_⟩
  -- adding the map `J x` can only shrink the kernel ...
  have hle : LinearMap.ker (LinearMap.pi fun i => J ((Fin.cons x Y : Fin (n + 1) → X) i))
      ≤ LinearMap.ker (LinearMap.pi fun i => J (Y i)) := by
    intro ξ hξ
    rw [LinearMap.mem_ker] at hξ ⊢
    funext i
    exact congrFun hξ i.succ
  -- ... and its dimension is not smaller, so the kernel stays the same
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [← hY]
    exact Nat.sInf_le ⟨n + 1, Fin.cons x Y, rfl⟩)
  have hmem : η ∈ LinearMap.ker (LinearMap.pi fun i => J (Y i)) :=
    LinearMap.mem_ker.2 (funext hη)
  rw [← heq, LinearMap.mem_ker] at hmem
  exact congrFun hmem 0

/-- The rank of the Jacobian of the family `F` on the batch `X` of inputs. -/
private noncomputable def rankOn_fam (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The ranks in the definition of `funDimOf` are at most the number of parameters. -/
private theorem bddAbove_fam (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P) :
    BddAbove {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), r = rankOn_fam F p X} := by
  refine ⟨Module.finrank ℝ P, ?_⟩
  rintro _ ⟨n, X, rfl⟩
  exact LinearMap.finrank_range_le _

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The rank on a batch is at most the functional dimension. -/
private theorem rankOn_le_fam (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) : rankOn_fam F p X ≤ Skips.funDimOf F p :=
  le_csSup (bddAbove_fam F p) ⟨n, X, rfl⟩

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The functional dimension is the rank on some batch. -/
private theorem exists_rankOn_eq_fam (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), Skips.funDimOf F p = rankOn_fam F p X :=
  Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), r = rankOn_fam F p X})
    ⟨_, 0, fun i => i.elim0, rfl⟩ (bddAbove_fam F p)

omit [FiniteDimensional ℝ P] [Fintype dIn] in
/-- The kernel of the Jacobian on a batch: the directions along which the output at every input of
the batch does not change to first order. -/
private theorem mem_ker_batch_fam {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ} {p : P}
    (hF : ∀ x, DifferentiableAt ℝ (fun q => F q x) p) {n : ℕ} (X : Fin n → Matrix T dIn ℝ)
    (η : P) :
    η ∈ LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap ↔
      ∀ i, fderiv ℝ (fun q => F q (X i)) p η = 0 := by
  -- the derivative of the outputs on the batch is the tuple of the derivatives of the outputs
  have h : fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p =
      ContinuousLinearMap.pi fun i => fderiv ℝ (fun q => F q (X i)) p :=
    fderiv_pi fun i => hF (X i)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, h]
  exact funext_iff

omit [Fintype dIn] in
/-- **Functional dimension and flat directions:** if the outputs are differentiable in the
parameters at `p`, the functional dimension is the number of parameters minus the dimension of the
space of flat directions. -/
theorem funDimOf_add_finrank_flatOf (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P)
    (hF : ∀ x, DifferentiableAt ℝ (fun q => F q x) p) :
    Skips.funDimOf F p + Module.finrank ℝ (flatOf F p) = Module.finrank ℝ P := by
  -- on every batch: rank–nullity, and the kernel contains the flat directions
  have hrn : ∀ {n : ℕ} (X : Fin n → Matrix T dIn ℝ), rankOn_fam F p X + Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap)
        = Module.finrank ℝ P := fun X => LinearMap.finrank_range_add_finrank_ker _
  have hle : ∀ {n : ℕ} (X : Fin n → Matrix T dIn ℝ), flatOf F p ≤
      LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap :=
    fun X η hη => (mem_ker_batch_fam hF X η).2 fun i => mem_flatOf.1 hη (X i)
  -- a batch `X₀` whose kernel is the space of flat directions
  obtain ⟨n₀, X₀, hX₀⟩ :=
    exists_batch_fam fun x : Matrix T dIn ℝ => (fderiv ℝ (fun q => F q x) p).toLinearMap
  have h₀ : LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n₀ => F q (X₀ i)) p).toLinearMap
      ≤ flatOf F p := fun η hη =>
    mem_flatOf.2 (hX₀ η ((mem_ker_batch_fam hF X₀ η).1 hη))
  -- the rank on `X₀` is the largest one
  obtain ⟨n, X, hX⟩ := exists_rankOn_eq_fam F p
  have h1 := hrn X
  have h2 := Submodule.finrank_mono (hle X)
  have h3 := hrn X₀
  have h4 := Submodule.finrank_mono h₀
  have h5 := rankOn_le_fam F p X₀
  omega

omit [Fintype dIn] in
/-- **The generic value is the largest one:** for a family that is analytic in the parameters, the
functional dimension at almost every parameter is at least its value at `p₀`. -/
theorem ae_funDimOf_ge [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) (p₀ : P) :
    ∀ᵐ p ∂μ, Skips.funDimOf F p₀ ≤ Skips.funDimOf F p := by
  -- a batch `X` on which the rank at `p₀` is the functional dimension at `p₀`
  obtain ⟨n, X, hX⟩ := exists_rankOn_eq_fam F p₀
  have hG : AnalyticOnNhd ℝ (fun q : P => fun i : Fin n => F q (X i)) Set.univ :=
    fun q hq => AnalyticAt.pi fun i => hF (X i) q hq
  -- the rank on `X` is at least as large at almost every parameter
  have h := Skips.ae_finrank_range_fderiv_ge_of_isPreconnected μ isOpen_univ
    isPreconnected_univ (by rw [Set.compl_univ, measure_empty]) hG (Set.mem_univ p₀)
  filter_upwards [h] with p hp
  rw [hX]
  exact le_trans hp (rankOn_le_fam F p X)

omit [FiniteDimensional ℝ P] [Fintype dIn] in
/-- **Rescaled Jacobians that converge,** on a space `Q` of directions: let `S τ` be linear maps
from `Q` to the directions such that `D_p F(p τ)(x) (S τ η)` converges to `J x η` as `τ → 0`,
`τ ≠ 0`, for all inputs `x` and all `η ∈ Q`. Then for all small `τ ≠ 0` the `η` for which `S τ η` is
flat at `p τ` form a space of dimension at most that of the common kernel of the maps `J x`. -/
theorem eventually_finrank_comap_flatOf_le {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    [FiniteDimensional ℝ Q] (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : ℝ → P)
    (S : ℝ → Q →ₗ[ℝ] P) (J : Matrix T dIn ℝ → Q →ₗ[ℝ] Matrix T dOut ℝ)
    (hJ : ∀ x η, Tendsto (fun τ => fderiv ℝ (fun q => F q x) (p τ) (S τ η)) (𝓝[≠] 0)
      (𝓝 (J x η))) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ), Module.finrank ℝ ((flatOf F (p τ)).comap (S τ))
      ≤ Module.finrank ℝ (⨅ x, LinearMap.ker (J x) : Submodule ℝ Q) := by
  -- finitely many inputs `X i` already give the common kernel `V` of the maps `J x`
  obtain ⟨n, X, hX⟩ := exists_batch_fam J
  set V : Submodule ℝ Q := ⨅ x, LinearMap.ker (J x) with hV
  -- a basis `b` of a complement `C` of `V`: the images `(J (X i) (b k))_i` are independent
  obtain ⟨C, hC⟩ := V.exists_isCompl
  let b := Module.finBasis ℝ C
  let J₀ : Q →ₗ[ℝ] Fin n → Matrix T dOut ℝ := LinearMap.pi fun i => J (X i)
  have hinj : LinearMap.ker (J₀ ∘ₗ C.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' : (v : Q) ∈ V := by
      rw [hV, Submodule.mem_iInf]
      exact fun x => LinearMap.mem_ker.2
        (hX v (fun i => congrFun (LinearMap.mem_ker.1 hv) i) x)
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ hv' v.2)
  have hli₀ : LinearIndependent ℝ (fun k => J₀ (b k : Q)) :=
    b.linearIndependent.map' (J₀ ∘ₗ C.subtype) hinj
  -- the rescaled Jacobians at the `b k` converge to these images
  have htend : Tendsto (fun τ => fun k => fun i =>
      fderiv ℝ (fun q => F q (X i)) (p τ) (S τ (b k))) (𝓝[≠] 0) (𝓝 fun k => J₀ (b k : Q)) :=
    tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun i => hJ (X i) (b k)
  -- linear independence is an open condition
  filter_upwards [htend.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli₀)] with τ hτ
  -- so the rescaled Jacobian `L` at `p τ` on the inputs `X i` has at least the rank `dim C`
  let L : Q →ₗ[ℝ] Fin n → Matrix T dOut ℝ :=
    (LinearMap.pi fun i => (fderiv ℝ (fun q => F q (X i)) (p τ)).toLinearMap) ∘ₗ S τ
  have hli : LinearIndependent ℝ (fun k => L (b k)) := hτ
  have hrank : Module.finrank ℝ C ≤ Module.finrank ℝ (LinearMap.range L) := by
    rw [← Fintype.card_fin (Module.finrank ℝ C), ← finrank_span_eq_card hli]
    exact Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩))
  -- the `η` with a flat image lie in the kernel of `L`
  have hflat : (flatOf F (p τ)).comap (S τ) ≤ LinearMap.ker L := fun η hη =>
    LinearMap.mem_ker.2 (funext fun i => mem_flatOf.1 (Submodule.mem_comap.1 hη) (X i))
  have h1 := Submodule.finrank_mono hflat
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 := Submodule.finrank_add_eq_of_isCompl hC
  omega

omit [Fintype dIn] in
/-- **Rescaled Jacobians that converge:** let `S τ` be linear isomorphisms of the directions such
that `D_p F(p τ)(x) (S τ η)` converges to `J x η` as `τ → 0`, `τ ≠ 0`, for all inputs `x` and all
directions `η`. Then for all small `τ ≠ 0` the flat directions at `p τ` form a space of dimension
at most that of the common kernel of the maps `J x`. -/
theorem eventually_finrank_flatOf_le (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : ℝ → P)
    (S : ℝ → P ≃ₗ[ℝ] P) (J : Matrix T dIn ℝ → P →ₗ[ℝ] Matrix T dOut ℝ)
    (hJ : ∀ x η, Tendsto (fun τ => fderiv ℝ (fun q => F q x) (p τ) (S τ η)) (𝓝[≠] 0)
      (𝓝 (J x η))) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ), Module.finrank ℝ (flatOf F (p τ))
      ≤ Module.finrank ℝ (⨅ x, LinearMap.ker (J x) : Submodule ℝ P) := by
  filter_upwards [eventually_finrank_comap_flatOf_le F p (fun τ => (S τ).toLinearMap) J hJ]
    with τ hτ
  -- an isomorphism does not change the dimension
  have h : Module.finrank ℝ ((flatOf F (p τ)).comap (S τ).toLinearMap)
      = Module.finrank ℝ (flatOf F (p τ)) := by
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq (S τ).symm _
  omega

omit [Fintype dIn] in
/-- **The lower bound of Theorems 2, 4 and 5 from one limit:** if the limits `J x` of rescaled
Jacobians have a common kernel of dimension at most `m`, then at almost every parameter the
functional dimension is at least the number of parameters minus `m`. -/
theorem ae_funDimOf_ge_of_tendsto [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) (p : ℝ → P) (S : ℝ → P ≃ₗ[ℝ] P)
    (J : Matrix T dIn ℝ → P →ₗ[ℝ] Matrix T dOut ℝ)
    (hJ : ∀ x η, Tendsto (fun τ => fderiv ℝ (fun q => F q x) (p τ) (S τ η)) (𝓝[≠] 0)
      (𝓝 (J x η))) (m : ℕ)
    (hm : Module.finrank ℝ (⨅ x, LinearMap.ker (J x) : Submodule ℝ P) ≤ m) :
    ∀ᵐ q ∂μ, Module.finrank ℝ P ≤ Skips.funDimOf F q + m := by
  -- one small `τ` at which the flat directions form a space of dimension at most `m`
  obtain ⟨τ, hτ⟩ := (eventually_finrank_flatOf_le F p S J hJ).exists
  have h := funDimOf_add_finrank_flatOf F (p τ) fun x =>
    (hF x (p τ) (Set.mem_univ _)).differentiableAt
  -- the functional dimension at `p τ` is at most the generic one
  filter_upwards [ae_funDimOf_ge μ F hF (p τ)] with q hq
  omega

omit [Fintype dIn] in
/-- **The upper bound from flat directions:** a space `V` of flat directions bounds the functional
dimension. -/
theorem funDimOf_add_finrank_le (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P)
    (hF : ∀ x, DifferentiableAt ℝ (fun q => F q x) p) (V : Submodule ℝ P)
    (hV : ∀ η ∈ V, ∀ x, fderiv ℝ (fun q => F q x) p η = 0) :
    Skips.funDimOf F p + Module.finrank ℝ V ≤ Module.finrank ℝ P := by
  have h := funDimOf_add_finrank_flatOf F p hF
  have hV' : V ≤ flatOf F p := fun η hη => mem_flatOf.2 (hV η hη)
  have h' := Submodule.finrank_mono hV'
  omega

end HyperLatent
