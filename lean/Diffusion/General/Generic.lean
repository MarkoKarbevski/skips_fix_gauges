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
* `comp_linear`: a property of some coordinates of the point.
* `generically_ker`, `generically_matrix`, `generically_li`: a kernel that is zero, and rows that
  are independent. `exists_left_inverse`, `exists_blocks`: inverses from a kernel that is zero.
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

/-! ### Kernels and independent rows -/

section Kernels

/-- A property under a condition that does not depend on the point. -/
theorem generically_imp {q : Prop} {P : E → Prop} (h : q → Generically P) :
    Generically fun x => q → P x := by
  by_cases hq : q
  · exact (h hq).mono fun x hx _ => hx
  · exact .of_forall fun x hx => absurd hx hq

/-- The entries of a diagonal matrix are smooth. -/
@[fun_prop]
theorem contDiff_diagonal_of {ι : Type*} [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞}
    {f : E → ι → ℝ} (hf : ContDiff ℝ n f) (i j : ι) :
    ContDiff ℝ n fun x => diagonal (f x) i j := by
  by_cases h : i = j
  · subst h
    simpa using contDiff_pi.1 hf i
  · simp only [diagonal_apply_ne _ h]
    exact contDiff_const

/-- **Trivial kernel at one point, trivial kernel at generic points,** for linear maps `L x` that
are smooth in `x`. -/
theorem generically_ker {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : E → V → W}
    (hl : ∀ x, IsLinearMap ℝ (L x)) (hL : ∀ v, ContDiff ℝ ⊤ fun x => L x v) (x₀ : E)
    (h : ∀ v, L x₀ v = 0 → v = 0) : Generically fun x => ∀ v, L x v = 0 → v = 0 := by
  refine (generically_injective (fun x => (hl x).mk' (L x)) hL (x₀ := x₀) ?_).mono fun x hx _ hv =>
    hx (hv.trans (hl x).map_zero.symm)
  exact (injective_iff_map_eq_zero _).2 h

/-- The same for the maps `v ↦ A v` of matrices. -/
theorem generically_matrix {κ ι : Type*} [Fintype κ] [Fintype ι] {A : E → Matrix κ ι ℝ}
    (hA : ∀ i j, ContDiff ℝ ⊤ fun x => A x i j) (x₀ : E) (h : ∀ v, A x₀ *ᵥ v = 0 → v = 0) :
    Generically fun x => ∀ v, A x *ᵥ v = 0 → v = 0 :=
  generically_ker (L := fun x v => A x *ᵥ v) (fun x => (A x).mulVecLin.isLinear)
    (fun _ => contDiff_pi.2 fun i => ContDiff.sum fun j _ => (hA i j).mul contDiff_const) x₀ h

/-- **Independent at one point, independent at generic points.** -/
theorem generically_li {n : ℕ} {κ : Type*} [Fintype κ] {f : E → Fin n → κ → ℝ}
    (hf : ∀ k i, ContDiff ℝ ⊤ fun x => f x k i) (x₀ : E) (h : LinearIndependent ℝ (f x₀)) :
    Generically fun x => LinearIndependent ℝ (f x) := by
  refine (generically_injective (fun x => Fintype.linearCombination ℝ (f x)) (fun c => ?_)
    (x₀ := x₀) (linearIndependent_iff_injective_fintypeLinearCombination.1 h)).mono fun x hx =>
      linearIndependent_iff_injective_fintypeLinearCombination.2 hx
  show ContDiff ℝ ⊤ fun x => ∑ k, c k • f x k
  exact ContDiff.sum fun k _ => contDiff_pi.2 fun i => contDiff_const.mul (hf k i)

/-- Two vectors with a minor that is not zero are independent. -/
theorem li_two {κ : Type*} {u v : κ → ℝ} (i j : κ) (h : u i * v j ≠ u j * v i) :
    LinearIndependent ℝ ![u, v] := by
  refine LinearIndependent.pair_iff.2 fun s t he => ?_
  have h1 : s * u i + t * v i = 0 := congrFun he i
  have h2 : s * u j + t * v j = 0 := congrFun he j
  have h3 : u i * v j - u j * v i ≠ 0 := sub_ne_zero.2 h
  exact ⟨(mul_eq_zero.1 (show s * (u i * v j - u j * v i) = 0 by
      linear_combination v j * h1 - v i * h2)).resolve_right h3,
    (mul_eq_zero.1 (show t * (u i * v j - u j * v i) = 0 by
      linear_combination u i * h2 - u j * h1)).resolve_right h3⟩

/-- Three vectors with a triangular minor are independent. -/
theorem li_three {κ : Type*} {u v w : κ → ℝ} (i j l : κ) (hui : u i = 1) (hvi : v i = 0)
    (hwi : w i = 0) (hvj : v j = 1) (hwj : w j = 0) (hwl : w l = 1) :
    LinearIndependent ℝ ![u, v, w] := by
  refine Fintype.linearIndependent_iff.2 fun g he => ?_
  rw [Fin.sum_univ_three] at he
  have h0 : g 0 * u i + g 1 * v i + g 2 * w i = 0 := congrFun he i
  have h1 : g 0 * u j + g 1 * v j + g 2 * w j = 0 := congrFun he j
  have h2 : g 0 * u l + g 1 * v l + g 2 * w l = 0 := congrFun he l
  rw [hui, hvi, hwi] at h0
  have g0 : g 0 = 0 := by linarith
  rw [hvj, hwj, g0] at h1
  have g1 : g 1 = 0 := by linarith
  rw [hwl, g0, g1] at h2
  have g2 : g 2 = 0 := by linarith
  intro k
  fin_cases k
  exacts [g0, g1, g2]

/-- A matrix with the kernel zero has a left inverse. -/
theorem exists_left_inverse {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι ℝ} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ B : Matrix ι κ ℝ, B * A = 1 := by
  classical
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h1 := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
    LinearMap.toMatrix'_toLin'] at h1

/-- **Matrices that are invertible together:** if the matrices `W i` together are a square matrix
with the kernel zero, then the blocks `U i` of its inverse are inverses. -/
theorem exists_blocks {H : ℕ} {δ h : Type*} [Fintype δ] [Fintype h] [DecidableEq δ] [DecidableEq h]
    (e : Fin H × h ≃ δ) {W : Fin H → Matrix δ h ℝ}
    (hW : ∀ v : Fin H × h → ℝ, (Matrix.of fun a (y : Fin H × h) => W y.1 a y.2) *ᵥ v = 0 → v = 0) :
    ∃ U : Fin H → Matrix h δ ℝ,
      (∀ i i', U i * W i' = if i = i' then 1 else 0) ∧ ∑ i, W i * U i = 1 := by
  obtain ⟨B, hB⟩ := exists_left_inverse hW
  refine ⟨fun i => Matrix.of fun x a => B (i, x) a, fun i i' => ?_, ?_⟩
  · ext x y
    have h1 := congrFun (congrFun hB (i, x)) (i', y)
    have h2 : ∑ a, B (i, x) a * W i' a y
        = (1 : Matrix (Fin H × h) (Fin H × h) ℝ) (i, x) (i', y) := h1
    rw [Matrix.mul_apply]
    refine h2.trans ?_
    by_cases hi : i = i'
    · subst hi
      simp [Matrix.one_apply]
    · simp [hi]
  · have h3 := (Matrix.mul_eq_one_comm_of_equiv e).1 hB
    rw [← h3]
    ext a a'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl

end Kernels

end Diffusion
