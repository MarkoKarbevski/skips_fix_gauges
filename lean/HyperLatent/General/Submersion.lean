import HyperLatent.General.Families
import SkipsLean.Dimension.SubmersionNull

/-!
# Parameters that enter a family through a submersion

Let `F` be a family of functions with parameters in `P`, and let the parameters `q ∈ P'` of another
family enter only through a map `M : P' → P`, so that it is `q ↦ F (M q)`. Where the derivative of
`M` is onto, both Jacobians have the same rank. So the second family has the same functional
dimension, and all its `dim P' - dim P` further parameters are redundant.

* `funDimOf_comp`: at one point.
* `ae_funDimOf_comp`: at almost all parameters.
-/

namespace HyperLatent

open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  {T dIn dOut : Type*} [Fintype T] [Fintype dOut]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] in
/-- **The Jacobians of `q ↦ F (M q)` and of `F` on a batch `X` of inputs** have the same range,
where the derivative of `M` is onto: by the chain rule the first is the second after this
derivative. -/
private theorem range_fderiv_comp_sub (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) {M : P' → P}
    {q : P'} (hF : ∀ x, DifferentiableAt ℝ (fun p => F p x) (M q)) (hM : DifferentiableAt ℝ M q)
    (hs : Function.Surjective (fderiv ℝ M q)) {n : ℕ} (X : Fin n → Matrix T dIn ℝ) :
    LinearMap.range (fderiv ℝ (fun q : P' => fun i : Fin n => F (M q) (X i)) q).toLinearMap
      = LinearMap.range
        (fderiv ℝ (fun p : P => fun i : Fin n => F p (X i)) (M q)).toLinearMap := by
  have hG : DifferentiableAt ℝ (fun p : P => fun i : Fin n => F p (X i)) (M q) :=
    differentiableAt_pi.2 fun i => hF (X i)
  have h : fderiv ℝ (fun q : P' => fun i : Fin n => F (M q) (X i)) q
      = (fderiv ℝ (fun p : P => fun i : Fin n => F p (X i)) (M q)).comp (fderiv ℝ M q) :=
    fderiv_comp q hG hM
  rw [h]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] in
/-- **The functional dimension at `q` is that of `F` at `M q`,** if the derivative of `M` at `q` is
onto. -/
theorem funDimOf_comp (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) {M : P' → P} {q : P'}
    (hF : ∀ x, DifferentiableAt ℝ (fun p => F p x) (M q)) (hM : DifferentiableAt ℝ M q)
    (hs : Function.Surjective (fderiv ℝ M q)) :
    Skips.funDimOf (fun q => F (M q)) q = Skips.funDimOf F (M q) := by
  -- the ranks on every batch are the same
  unfold Skips.funDimOf
  refine congrArg sSup (Set.ext fun r => exists_congr fun n => exists_congr fun X => ?_)
  rw [range_fderiv_comp_sub F hF hM hs X]

omit [FiniteDimensional ℝ P'] in
/-- The linear maps onto a space of finite dimension form an open set: their rank is at least the
dimension of the space, and the rank is lower semicontinuous. -/
private theorem isOpen_surjective_sub : IsOpen {A : P' →L[ℝ] P | Function.Surjective A} := by
  have h := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := P') (F := P) (Module.finrank ℝ P)
  convert h using 1
  ext A
  have h1 : Function.Surjective A ↔ LinearMap.range (A : P' →ₗ[ℝ] P) = ⊤ :=
    LinearMap.range_eq_top.symm
  simp only [Set.mem_ofPred_eq]
  rw [h1, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
  exact ⟨fun h2 => by rw [h2, finrank_top], fun h2 => Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) h2)⟩

/-- **The further parameters are redundant:** if at almost all parameters the functional dimension
of `F` is `dim P - c`, and `M` is analytic with a derivative that is onto at almost all points, then
at almost all parameters the functional dimension of `q ↦ F (M q)` is `dim P - c` as well. -/
theorem ae_funDimOf_comp [MeasurableSpace P] [BorelSpace P] [MeasurableSpace P'] [BorelSpace P']
    (μ : Measure P) [μ.IsAddHaarMeasure] (μ' : Measure P') [μ'.IsAddHaarMeasure]
    (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun p => F p x) Set.univ) {M : P' → P}
    (hM : AnalyticOnNhd ℝ M Set.univ) (hs : ∀ᵐ q ∂μ', Function.Surjective (fderiv ℝ M q)) {c : ℕ}
    (h : ∀ᵐ p ∂μ, Skips.funDimOf F p + c = Module.finrank ℝ P) :
    ∀ᵐ q ∂μ', Skips.funDimOf (fun q => F (M q)) q + c = Module.finrank ℝ P := by
  -- the points `U` at which the derivative of `M` is onto form an open set
  have hU : IsOpen {q | Function.Surjective (fderiv ℝ M q)} :=
    isOpen_surjective_sub.preimage ((hM.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  -- the exceptional parameters of `F` form a null set, and so does its preimage in `U`
  have h0 := Skips.measure_inter_preimage_eq_zero_of_surjective_fderiv μ' μ M _ hU
    hM.contDiff.contDiffOn (fun _ hq => hq) _ (ae_iff.1 h)
  filter_upwards [hs, measure_eq_zero_iff_ae_notMem.1 h0] with q hq hq0
  -- outside of it the functional dimension is that of `F` at `M q`
  rw [funDimOf_comp F (fun x => (hF x _ trivial).differentiableAt)
    (hM q trivial).differentiableAt hq]
  by_contra hne
  exact hq0 ⟨hq, hne⟩

end HyperLatent
