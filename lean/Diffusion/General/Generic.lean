import HyperLatent.General.Generic
import Diffusion.Modulated.Fold

/-!
# Generic conditions

"For almost all weights" means outside the zero set of an analytic function that is not zero
everywhere: the predicate `Generically` of `HyperLatent/General/Generic.lean`. Here are the forms
that the proofs use.

* `generically_ne_zero`: a smooth function in the sense `ContDiff ℝ ⊤`, that is analytic, does not
  vanish.
* `generically_injective`: a linear map that depends on the point in an analytic way is injective at
  generic points if it is so at one point. "This is so if it is so at one choice of them."
* `generically_rank_cols`, `generically_rank_rows`: generic matrices have full rank.
* `Generically.comp_linear`: a property of some coordinates of the point.
-/

namespace Diffusion

open HyperLatent (Generically)
open Matrix
open scoped Matrix.Norms.Elementwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An analytic function that is not zero everywhere does not vanish at generic points. -/
theorem generically_ne_zero {G : E → ℝ} (hG : ContDiff ℝ ⊤ G) {x₀ : E} (h : G x₀ ≠ 0) :
    Generically fun x => G x ≠ 0 :=
  ⟨G, hG.analyticOnNhd, ⟨x₀, h⟩, fun _ hx => hx⟩

/-- **A property of some coordinates of a point:** if `P` holds at generic points of `F`, then `P (l
x)` holds at generic points `x`, for a linear map `l` onto `F`. -/
theorem comp_linear [FiniteDimensional ℝ E] {P : F → Prop} (h : Generically P) (l : E →ₗ[ℝ] F)
    (hl : Function.Surjective l) : Generically fun x => P (l x) := by
  have h1 := h.comp_linearMap (LinearMap.toContinuousLinearMap l) hl
  exact h1

/-- **Injective at one point, injective at generic points,** for a family `L x` of linear maps on a
space of finite dimension that is analytic in `x`. -/
theorem generically_injective {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (L : E → V →ₗ[ℝ] W)
    (hL : ∀ v, ContDiff ℝ ⊤ fun x => L x v) {x₀ : E} (h : Function.Injective (L x₀)) :
    Generically fun x => Function.Injective (L x) := by
  classical
  -- a left inverse `B` at `x₀`, and the determinant of `B ∘ L x`
  obtain ⟨B, hB⟩ := (L x₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  let b := Module.finBasis ℝ V
  have hent : ∀ i j, ContDiff ℝ ⊤ fun x => LinearMap.toMatrix b b (B ∘ₗ L x) i j := by
    intro i j
    have h1 : (fun x => LinearMap.toMatrix b b (B ∘ₗ L x) i j)
        = fun x => ((b.coord i) ∘ₗ B) (L x (b j)) := by
      funext x
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [h1]
    exact (contDiff_linear ((b.coord i) ∘ₗ B)).comp (hL (b j))
  refine (generically_ne_zero (G := fun x => (LinearMap.toMatrix b b (B ∘ₗ L x)).det)
    ?_ (x₀ := x₀) ?_).mono fun x hx => ?_
  · simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hent _ _)
  · show (LinearMap.toMatrix b b (B ∘ₗ L x₀)).det ≠ 0
    rw [hB, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  · -- where it does not vanish, `B ∘ L x` is injective, so `L x` is
    have h1 : Function.Injective (B ∘ₗ L x) := by
      have h2 : LinearMap.det (B ∘ₗ L x) ≠ 0 := by rwa [← LinearMap.det_toMatrix b]
      exact (LinearMap.equivOfDetNeZero _ h2).injective
    exact Function.Injective.of_comp h1

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Generic matrices with at least as many rows as columns have independent columns. -/
theorem generically_rank_cols (h : Fintype.card n ≤ Fintype.card m) :
    Generically fun M : Matrix m n ℝ => M.rank = Fintype.card n := by
  classical
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le h
  -- the map `x ↦ M x` is injective at the first columns of the identity
  refine (generically_injective (fun M : Matrix m n ℝ => M.mulVecLin) (fun v => ?_)
    (x₀ := Matrix.of fun i j => if i = φ j then 1 else 0) ?_).mono fun M hM => ?_
  · exact contDiff_linear
      { toFun := fun M : Matrix m n ℝ => M.mulVec v
        map_add' := fun M M' => Matrix.add_mulVec M M' v
        map_smul' := fun c M => Matrix.smul_mulVec c M v }
  · intro v w hvw
    funext j
    have h1 := congrFun hvw (φ j)
    simpa [Matrix.mulVec, dotProduct, φ.injective.eq_iff] using h1
  · rw [Matrix.rank, LinearMap.finrank_range_of_inj hM, Module.finrank_fintype_fun_eq_card]

/-- Generic matrices with at least as many columns as rows have independent rows. -/
theorem generically_rank_rows (h : Fintype.card m ≤ Fintype.card n) :
    Generically fun M : Matrix m n ℝ => M.rank = Fintype.card m := by
  have h1 := comp_linear (generically_rank_cols (m := n) (n := m) h)
    (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap
    (Matrix.transposeLinearEquiv m n ℝ ℝ).surjective
  exact h1.mono fun M hM => by rw [← Matrix.rank_transpose]; exact hM

end Diffusion
