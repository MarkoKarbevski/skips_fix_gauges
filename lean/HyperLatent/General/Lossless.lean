import HyperLatent.General.Families
import SkipsLean.Lossless.Family

/-!
# No lossless reduction goes further, for any analytic family

Paper, Section 5: "By Karbevski and Mijoski (2026, Proposition 7), whose proof uses only that the
outputs are analytic in the weights, no reduction that keeps the function can fix more entries. Nor
can any other model with fewer parameters than the functional dimension compute the same functions,
if its outputs are locally Lipschitz in its parameters."

The authors' library proves this for any family whose Jacobian on some finite batch has the rank in
question (`Skips.ae_forall_ne_of_locallyLipschitzOn`). Here it is put in terms of the functional
dimension.

* `ae_forall_ne_of_finrank_lt`: a family `G` with fewer parameters than the functional dimension of
  the analytic family `F`, and locally Lipschitz in them, misses `F θ` for almost every `θ`.
* `ae_forall_ne_of_affine`: the first sentence. A reduction that fixes entries of the weights leaves
  weights in an affine subspace `p + j(B)` of the space of weights; if its dimension is less than
  the functional dimension, then for almost every `θ` no weights in it have the function of `θ`.
-/

namespace HyperLatent

open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] {T dIn dOut : Type*} [Fintype T] [Fintype dOut]

/-- **No other model with fewer parameters computes the same functions:** let the outputs of `F` be
analytic in the parameters, and let `G β`, `β ∈ V`, be functions that depend on `β` in a locally
Lipschitz way at every input. If `β` has fewer coordinates than the functional dimension of `F` at
almost every `θ`, then for almost every `θ` no `β ∈ V` has `G β = F θ`. -/
theorem ae_forall_ne_of_finrank_lt (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ)
    (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ) (V : Set B)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x)
    (hr : ∀ᵐ θ ∂μ, Module.finrank ℝ B < Skips.funDimOf F θ) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ F θ := by
  refine Skips.ae_forall_ne_of_locallyLipschitzOn μ F G V hG ?_
  filter_upwards [hr] with θ hθ
  -- the functional dimension is the rank on some batch `X`
  obtain ⟨n, X, hX⟩ : ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), Skips.funDimOf F θ
      = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ).toLinearMap) :=
    Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), r = Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ).toLinearMap)})
      ⟨_, 0, fun i => i.elim0, rfl⟩
      ⟨Module.finrank ℝ P, by rintro _ ⟨n, X, rfl⟩; exact LinearMap.finrank_range_le _⟩
  refine ⟨n, X, ?_, hX ▸ hθ⟩
  -- the outputs on the batch are analytic, so they are `C¹`
  exact contDiffAt_pi.2 fun i => (hF (X i) θ (Set.mem_univ θ)).contDiffAt

/-- **No reduction that keeps the function can fix more entries:** let `p + j β` be the weights that
a reduction can produce, where `j` is a linear map from a space `B`, such as the values of the
entries that it does not fix. If `B` has a smaller dimension than the functional dimension at almost
every `θ`, then for almost every `θ` none of these weights has the function of `θ`. -/
theorem ae_forall_ne_of_affine (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) (p : P) (j : B →ₗ[ℝ] P)
    (hr : ∀ᵐ θ ∂μ, Module.finrank ℝ B < Skips.funDimOf F θ) :
    ∀ᵐ θ ∂μ, ∀ β, F (p + j β) ≠ F θ := by
  have h := ae_forall_ne_of_finrank_lt μ F hF (fun β => F (p + j β)) Set.univ (fun x => ?_) hr
  · filter_upwards [h] with θ hθ β
    exact hθ β trivial
  -- the outputs are `C¹` in `β`, so they are locally Lipschitz
  have h1 : ContDiff ℝ 1 fun β : B => F (p + j β) x := by
    have h2 : ContDiff ℝ 1 fun q => F q x := (hF x).contDiff
    exact h2.comp (contDiff_const.add (LinearMap.toContinuousLinearMap j).contDiff)
  exact h1.locallyLipschitz.locallyLipschitzOn

end HyperLatent
