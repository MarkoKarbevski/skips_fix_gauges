import SkipsLean.Dimension.FunDimFamily
import SkipsLean.Dimension.GenericRankOn
import SkipsLean.Dimension.SubmersionNull

/-!
# The functional dimension of a family of functions on any set of inputs

Paper, Section 2: "The *functional dimension* of a network is the rank of the Jacobian of the map
from its `Params` parameters to its outputs, on a large enough set of inputs (Grigsby et al., 2025).
An input of (2) is a pair of `x` and one of the timesteps at which the network is run." Appendix A:
"A direction is *flat* if the outputs at all inputs do not change to first order along it. The
functional dimension at given parameters is `Params` minus the dimension of the space of flat
directions."

`Skips.funDimOf` (`SkipsLean/Dimension/FunDimFamily.lean`) is the functional dimension of a family
of functions of a matrix. Here the inputs are the elements of any type `X`: pairs of a timestep and
a matrix for the networks of the paper.

* `funDimOn F p`: the functional dimension at `p`, the largest rank over the finite batches of
  inputs.
* `flatOn F p`: the space of flat directions; `funDimOn_add_finrank_flatOn`.
* `ae_funDimOn_ge`: for a family that is analytic in the parameters, the functional dimension at
  almost all parameters is at least its value at any given parameter.
* `ae_funDimOn_comp`: parameters that enter through a submersion.
* `ae_of_submersion`: a property of almost all points holds at the image of almost all points under
  a submersion.
-/

namespace Diffusion

open MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The functional dimension of the family `F` at the parameter `p`:** the largest rank of the
Jacobian of `q ↦ (F_q(x_1), …, F_q(x_n))` at `p` over the finite batches of inputs. -/
noncomputable def funDimOn (F : P → X → Y) (p : P) : ℕ :=
  sSup {r : ℕ | ∃ (n : ℕ) (x : Fin n → X), r = Module.finrank ℝ (LinearMap.range
    (fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p).toLinearMap)}

/-- **The flat directions of the family `F` at `p`:** the output does not change along them to first
order, at any input. -/
noncomputable def flatOn (F : P → X → Y) (p : P) : Submodule ℝ P :=
  ⨅ x : X, LinearMap.ker (fderiv ℝ (fun q => F q x) p).toLinearMap

theorem mem_flatOn {F : P → X → Y} {p η : P} :
    η ∈ flatOn F p ↔ ∀ x, fderiv ℝ (fun q => F q x) p η = 0 := by
  rw [flatOn, Submodule.mem_iInf]
  exact forall_congr' fun x => LinearMap.mem_ker

/-- The functional dimension of a network of `SkipsLean` is that of its family of functions. -/
theorem funDim_eq_funDimOn {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn]
    [Fintype dOut] (A : Skips.Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Skips.Params A dIn dOut) : Skips.funDim A S θ = funDimOn (Skips.eval A S) θ :=
  rfl

/-- The flat directions of a network of `SkipsLean` are those of its family of functions. -/
theorem flat_eq_flatOn {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn]
    [Fintype dOut] (A : Skips.Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Skips.Params A dIn dOut) : Skips.flat A S θ = flatOn (Skips.eval A S) θ :=
  rfl

/-- The rank of the Jacobian of the family `F` on the batch `x` of inputs. -/
private noncomputable def rankOn (F : P → X → Y) (p : P) {n : ℕ} (x : Fin n → X) : ℕ :=
  Module.finrank ℝ (LinearMap.range
    (fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p).toLinearMap)

section FiniteDimensional

variable [FiniteDimensional ℝ P]

/-- Finitely many maps of a family of linear maps on a space of finite dimension already have the
common kernel of the family: adding a map can only shrink the kernel, so a kernel of least dimension
cannot shrink further. -/
theorem exists_batch {X Q M : Type*} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    [AddCommGroup M] [Module ℝ M] (J : X → Q →ₗ[ℝ] M) :
    ∃ (n : ℕ) (y : Fin n → X), ∀ η, (∀ i, J (y i) η = 0) → ∀ x, J x η = 0 := by
  -- among the common kernels of finitely many maps, take one of least dimension
  obtain ⟨n, y, hy⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ (n : ℕ) (y : Fin n → X),
      k = Module.finrank ℝ (LinearMap.ker (LinearMap.pi fun i => J (y i)))})
    ⟨_, 0, fun i => i.elim0, rfl⟩
  refine ⟨n, y, fun η hη x => ?_⟩
  -- adding the map `J x` can only shrink the kernel ...
  have hle : LinearMap.ker (LinearMap.pi fun i => J ((Fin.cons x y : Fin (n + 1) → X) i))
      ≤ LinearMap.ker (LinearMap.pi fun i => J (y i)) := by
    intro ξ hξ
    rw [LinearMap.mem_ker] at hξ ⊢
    funext i
    exact congrFun hξ i.succ
  -- ... and its dimension is not smaller, so the kernel stays the same
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [← hy]
    exact Nat.sInf_le ⟨n + 1, Fin.cons x y, rfl⟩)
  have hmem : η ∈ LinearMap.ker (LinearMap.pi fun i => J (y i)) :=
    LinearMap.mem_ker.2 (funext hη)
  rw [← heq, LinearMap.mem_ker] at hmem
  exact congrFun hmem 0

/-- The ranks in the definition of `funDimOn` are at most the number of parameters. -/
private theorem bddAbove_rankOn (F : P → X → Y) (p : P) :
    BddAbove {r : ℕ | ∃ (n : ℕ) (x : Fin n → X), r = rankOn F p x} := by
  refine ⟨Module.finrank ℝ P, ?_⟩
  rintro _ ⟨n, x, rfl⟩
  exact LinearMap.finrank_range_le _

/-- The rank on a batch is at most the functional dimension. -/
private theorem rankOn_le (F : P → X → Y) (p : P) {n : ℕ} (x : Fin n → X) :
    rankOn F p x ≤ funDimOn F p :=
  le_csSup (bddAbove_rankOn F p) ⟨n, x, rfl⟩

/-- The functional dimension is the rank on some batch. -/
private theorem exists_rankOn_eq (F : P → X → Y) (p : P) :
    ∃ (n : ℕ) (x : Fin n → X), funDimOn F p = rankOn F p x :=
  Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (x : Fin n → X), r = rankOn F p x})
    ⟨_, 0, fun i => i.elim0, rfl⟩ (bddAbove_rankOn F p)

omit [FiniteDimensional ℝ P] in
/-- The kernel of the Jacobian on a batch: the directions along which the output at every input of
the batch does not change to first order. -/
private theorem mem_ker_batch {F : P → X → Y} {p : P}
    (hF : ∀ x, DifferentiableAt ℝ (fun q => F q x) p) {n : ℕ} (x : Fin n → X) (η : P) :
    η ∈ LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p).toLinearMap ↔
      ∀ i, fderiv ℝ (fun q => F q (x i)) p η = 0 := by
  -- the derivative of the outputs on the batch is the tuple of the derivatives of the outputs
  have h : fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p =
      ContinuousLinearMap.pi fun i => fderiv ℝ (fun q => F q (x i)) p :=
    fderiv_pi fun i => hF (x i)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, h]
  exact funext_iff

/-- **Functional dimension and flat directions:** "The functional dimension at given parameters is
`Params` minus the dimension of the space of flat directions." -/
theorem funDimOn_add_finrank_flatOn (F : P → X → Y) (p : P)
    (hF : ∀ x, DifferentiableAt ℝ (fun q => F q x) p) :
    funDimOn F p + Module.finrank ℝ (flatOn F p) = Module.finrank ℝ P := by
  -- on every batch: rank–nullity, and the kernel contains the flat directions
  have hrn : ∀ {n : ℕ} (x : Fin n → X), rankOn F p x + Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p).toLinearMap)
        = Module.finrank ℝ P := fun x => LinearMap.finrank_range_add_finrank_ker _
  have hle : ∀ {n : ℕ} (x : Fin n → X), flatOn F p ≤
      LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (x i)) p).toLinearMap :=
    fun x η hη => (mem_ker_batch hF x η).2 fun i => mem_flatOn.1 hη (x i)
  -- a batch `x₀` whose kernel is the space of flat directions
  obtain ⟨n₀, x₀, hx₀⟩ := exists_batch fun x : X => (fderiv ℝ (fun q => F q x) p).toLinearMap
  have h₀ : LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n₀ => F q (x₀ i)) p).toLinearMap
      ≤ flatOn F p := fun η hη => mem_flatOn.2 (hx₀ η ((mem_ker_batch hF x₀ η).1 hη))
  -- the rank on `x₀` is the largest one
  obtain ⟨n, x, hx⟩ := exists_rankOn_eq F p
  have h1 := hrn x
  have h2 := Submodule.finrank_mono (hle x)
  have h3 := hrn x₀
  have h4 := Submodule.finrank_mono h₀
  have h5 := rankOn_le F p x₀
  omega

/-- **The upper bound from flat directions:** a space `V` of flat directions bounds the functional
dimension. -/
theorem funDimOn_add_finrank_le (F : P → X → Y) (p : P)
    (hF : ∀ x, DifferentiableAt ℝ (fun q => F q x) p) (V : Submodule ℝ P) (hV : V ≤ flatOn F p) :
    funDimOn F p + Module.finrank ℝ V ≤ Module.finrank ℝ P := by
  have h := funDimOn_add_finrank_flatOn F p hF
  have h' := Submodule.finrank_mono hV
  omega

/-- **The generic value is the largest one:** for a family that is analytic in the parameters, the
functional dimension at almost every parameter is at least its value at `p₀`. -/
theorem ae_funDimOn_ge [CompleteSpace Y] [FiniteDimensional ℝ Y] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure] (F : P → X → Y)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) (p₀ : P) :
    ∀ᵐ p ∂μ, funDimOn F p₀ ≤ funDimOn F p := by
  -- a batch `x` on which the rank at `p₀` is the functional dimension at `p₀`
  obtain ⟨n, x, hx⟩ := exists_rankOn_eq F p₀
  have hG : AnalyticOnNhd ℝ (fun q : P => fun i : Fin n => F q (x i)) Set.univ :=
    fun q hq => AnalyticAt.pi fun i => hF (x i) q hq
  -- the rank on `x` is at least as large at almost every parameter
  have h := Skips.ae_finrank_range_fderiv_ge_of_isPreconnected μ isOpen_univ
    isPreconnected_univ (by rw [Set.compl_univ, measure_empty]) hG (Set.mem_univ p₀)
  filter_upwards [h] with p hp
  rw [hx]
  exact le_trans hp (rankOn_le F p x)

end FiniteDimensional

/-! ### Parameters that enter through a submersion -/

section Submersion

variable {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']

/-- **The functional dimension at `q` is that of `F` at `M q`,** if the parameters `q` enter only
through a map `M` whose derivative at `q` is onto. -/
theorem funDimOn_comp (F : P → X → Y) {M : P' → P} {q : P'}
    (hF : ∀ x, DifferentiableAt ℝ (fun p => F p x) (M q)) (hM : DifferentiableAt ℝ M q)
    (hs : Function.Surjective (fderiv ℝ M q)) :
    funDimOn (fun q => F (M q)) q = funDimOn F (M q) := by
  -- the Jacobians on a batch have the same range: by the chain rule the first is the second after
  -- the derivative of `M`
  have key : ∀ {n : ℕ} (x : Fin n → X),
      LinearMap.range (fderiv ℝ (fun q : P' => fun i : Fin n => F (M q) (x i)) q).toLinearMap
        = LinearMap.range
          (fderiv ℝ (fun p : P => fun i : Fin n => F p (x i)) (M q)).toLinearMap := by
    intro n x
    have hG : DifferentiableAt ℝ (fun p : P => fun i : Fin n => F p (x i)) (M q) :=
      differentiableAt_pi.2 fun i => hF (x i)
    have h : fderiv ℝ (fun q : P' => fun i : Fin n => F (M q) (x i)) q
        = (fderiv ℝ (fun p : P => fun i : Fin n => F p (x i)) (M q)).comp (fderiv ℝ M q) :=
      fderiv_comp q hG hM
    rw [h]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs)
  unfold funDimOn
  refine congrArg sSup (Set.ext fun r => exists_congr fun n => exists_congr fun x => ?_)
  rw [key x]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']

/-- **Almost all points under a submersion:** if a property holds at almost all points of `P`, and
`M` is continuously differentiable with a derivative that is onto on an open set `U`, then the
property holds at the image `M q` of almost every point `q` of `U`. -/
theorem ae_of_submersion [MeasurableSpace P] [BorelSpace P] [MeasurableSpace P'] [BorelSpace P']
    (μ : Measure P) [μ.IsAddHaarMeasure] (μ' : Measure P') [μ'.IsAddHaarMeasure] {M : P' → P}
    {U : Set P'} (hU : IsOpen U) (hM : ContDiffOn ℝ 1 M U)
    (hs : ∀ q ∈ U, Function.Surjective (fderiv ℝ M q)) {A : P → Prop} (h : ∀ᵐ p ∂μ, A p) :
    ∀ᵐ q ∂μ', q ∈ U → A (M q) := by
  have h0 := Skips.measure_inter_preimage_eq_zero_of_surjective_fderiv μ' μ M U hU hM hs _
    (ae_iff.1 h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq hqU
  by_contra hne
  exact hq ⟨hqU, hne⟩

end Submersion

end Diffusion
