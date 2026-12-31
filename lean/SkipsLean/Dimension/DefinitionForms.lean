import SkipsLean.Dimension.GenericRank
import SkipsLean.Lossless.Entries
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Equivalent forms of the functional dimension, and generic parameters

Paper (extended abstract): Appendix A.2.1, "Networks of analytic layers": Definition "Fisher
information", Lemma "Equivalent forms of the functional dimension" and Lemma "Generic parameters",
for networks with real-analytic blocks, without normalization or with a real-analytic `χ`.

* The Fisher information matrix at `θ` for a density `p` of the inputs,
  `I_p(θ) = ∫ D_θF(θ, x)ᵀ D_θF(θ, x) p(x) dx`, here with an index for every entry of the weights
  (`Params.Entry`): `fisherMatrix`. It is defined when the integrals are finite (`FisherFinite`).
* "The following are equivalent: (i) `fd(θ) = r`; (ii) `dim 𝒦(θ) = P - r`; (iii) `rank I_p(θ) = r`",
  for "a continuous probability density that is positive on a nonempty open set": `funDim_eq_iff`,
  `rank_fisherMatrix`. "Moreover, some batch of at most `max(fd(θ), 1)` inputs attains the maximum
  in the definition of `fd(θ)`": `exists_batch_card_le_funDim`, with at most `fd(θ)` inputs, since a
  batch may be empty here.
* "(a) Every `θ'` close enough to `θ` has `fd(θ') ≥ fd(θ)`": `eventually_funDim_ge`. "(b) The set
  `Z` is closed and has measure zero", with `Z = {θ' : fd(θ') < fd_max}`: `isClosed_funDim_lt`,
  `measure_funDim_lt_eq_zero`. "(c) `fd(θ) = fd_max` if and only if `fd` is constant near `θ`":
  `funDim_eq_funDimMax_iff`.
* "(d) Let `fd(θ) = fd_max`, and let `X` be a batch of `n` inputs on which `DF_X(θ)` has rank
  `fd(θ)`. Then `θ` has a neighbourhood `U` such that `F_X(U)` is a submanifold […] of dimension
  `fd(θ)`, and `{θ' ∈ U : F_θ' = F_θ}` is a submanifold of dimension `P - fd(θ)`":
  `exists_chart_of_funDim_eq_max`, with a chart `φ` of the weights near `θ` with values in `ℝ^r ×
  ℝ^(P-r)`: in this chart the outputs on `X` are an injective immersion of the first component, and
  the weights with the function `F_θ` are those with the first component `0`.
-/

namespace Skips

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
variable (A : Arch T d L) (S : Fin L → Matrix d d ℝ)

/-! ### The Fisher information matrix -/

/-- The derivative of the output at `x` in the entry `e` of the weights. -/
noncomputable def entryDeriv [DecidableEq (Params.Entry A dIn dOut)] (θ : Params A dIn dOut)
    (e : Params.Entry A dIn dOut) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ (Params.entryEquiv.symm (Pi.single e 1))

/-- **Definition (Fisher information).** The matrix `∫ D_θF(θ, x)ᵀ D_θF(θ, x) p(x) dx` for the
density `p` of the inputs. -/
noncomputable def fisherMatrix [DecidableEq (Params.Entry A dIn dOut)] (p : Matrix T dIn ℝ → ℝ)
    (θ : Params A dIn dOut) : Matrix (Params.Entry A dIn dOut) (Params.Entry A dIn dOut) ℝ :=
  Matrix.of fun e e' => ∫ x : T → dIn → ℝ, (∑ t, ∑ o,
    entryDeriv A S θ e (Matrix.of x) t o * entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x)

/-- The integrals in the Fisher information matrix are finite. -/
def FisherFinite [DecidableEq (Params.Entry A dIn dOut)] (p : Matrix T dIn ℝ → ℝ)
    (θ : Params A dIn dOut) : Prop :=
  ∀ e e', Integrable fun x : T → dIn → ℝ => (∑ t, ∑ o,
    entryDeriv A S θ e (Matrix.of x) t o * entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x)

variable {A S}

/-- The output at an input is differentiable in the weights, for real-analytic blocks. -/
private theorem differentiableAt_eval_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    DifferentiableAt ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ :=
  (analyticOnNhd_eval_params A S hf hχ x θ (Set.mem_univ _)).differentiableAt

/-- The outputs on a batch are real-analytic in the weights, for real-analytic blocks. -/
private theorem analyticOnNhd_evalBatch_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {n : ℕ} (X : Fin n → Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (evalBatch A S X : Params A dIn dOut → Fin n → Matrix T dOut ℝ) Set.univ :=
  AnalyticOnNhd.pi fun i => analyticOnNhd_eval_params A S hf hχ (X i)

/-- A direction is in the kernel of the Jacobian on a batch if and only if the derivative of the
output at every input of the batch vanishes along it. -/
private theorem mem_ker_fderiv_evalBatch_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (η : Params A dIn dOut) :
    η ∈ LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap ↔
      ∀ i, fderiv ℝ (fun θ' => eval A S θ' (X i)) θ η = 0 := by
  -- the derivative of the outputs on the batch is the tuple of the derivatives of the outputs
  have h : fderiv ℝ (evalBatch A S X) θ =
      ContinuousLinearMap.pi fun i => fderiv ℝ (fun θ' => eval A S θ' (X i)) θ :=
    fderiv_pi fun i => differentiableAt_eval_dfm hf hχ θ (X i)
  rw [LinearMap.mem_ker]
  show fderiv ℝ (evalBatch A S X) θ η = 0 ↔ _
  rw [h]
  constructor
  · intro h0 i
    exact congr_fun h0 i
  · intro h0
    funext i
    exact h0 i

omit [Fintype T] in
/-- A direction is flat if and only if the derivative of the output at every input vanishes along
it. -/
private theorem mem_flat_dfm (θ η : Params A dIn dOut) :
    η ∈ flat A S θ ↔ ∀ x : Matrix T dIn ℝ, fderiv ℝ (fun θ' => eval A S θ' x) θ η = 0 := by
  rw [flat, Submodule.mem_iInf]
  exact Iff.rfl

/-- Every flat direction is in the kernel of the Jacobian on every batch. -/
private theorem flat_le_ker_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) :
    flat A S θ ≤ LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap := fun η hη =>
  (mem_ker_fderiv_evalBatch_dfm hf hχ θ X η).2 fun i => (mem_flat_dfm θ η).1 hη (X i)

omit [Fintype T] in
/-- Rank–nullity for the Jacobian on a batch. -/
private theorem jacobianRank_add_ker_dfm (θ : Params A dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) :
    jacobianRank A S X θ +
        Module.finrank ℝ (LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap) =
      Module.finrank ℝ (Params A dIn dOut) :=
  LinearMap.finrank_range_add_finrank_ker _

/-- On a batch that attains the functional dimension, the kernel of the Jacobian is the space of
flat directions. -/
private theorem ker_eq_flat_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (hX : jacobianRank A S X θ = funDim A S θ) :
    LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap = flat A S θ := by
  -- both spaces have dimension `P - fd(θ)`, and the second lies in the first
  refine (Submodule.eq_of_le_of_finrank_le (flat_le_ker_dfm hf hχ θ X) ?_).symm
  have h1 := jacobianRank_add_ker_dfm (S := S) θ X
  have h2 := funDim_add_finrank_flat (S := S) θ (differentiableAt_eval_dfm hf hχ θ)
  omega

/-- **Lemma (Equivalent forms), (i) and (ii):** the functional dimension is `r` if and only if the
flat directions have dimension `P - r`, for `r ≤ P`. -/
theorem funDim_eq_iff (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) {r : ℕ}
    (hr : r ≤ Module.finrank ℝ (Params A dIn dOut)) :
    funDim A S θ = r ↔
      Module.finrank ℝ (flat A S θ) = Module.finrank ℝ (Params A dIn dOut) - r := by
  -- `fd(θ) + dim 𝒦(θ) = P`
  have h := funDim_add_finrank_flat (S := S) θ (differentiableAt_eval_dfm hf hχ θ)
  omega

omit [Fintype T] in
/-- A linear map of the weights, as a function of the pair (weights, input), is analytic. -/
private theorem analyticOnNhd_fst_dfm {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) :
    AnalyticOnNhd ℝ (fun p : Params A dIn dOut × V => l p.1) Set.univ :=
  ((LinearMap.toContinuousLinearMap l).comp
    (ContinuousLinearMap.fst ℝ (Params A dIn dOut) V)).analyticOnNhd _

/-- The product of two analytic matrix-valued maps is analytic: matrix multiplication is a
continuous bilinear map. -/
private theorem analyticOnNhd_matMul_dfm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {s : Set E}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun y => f y * g y) s := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact fun y hy => (B'.analyticAt_bilinear (f y, g y)).comp₂ (hf y hy) (hg y hy)

/-- The output is real-analytic in the weights and the input jointly, for real-analytic blocks. -/
private theorem analyticOnNhd_eval_joint_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) :
    AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A S p.1 p.2)
      Set.univ := by
  -- the weights are continuous linear functions of the pair, and so is the input
  have hE : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.E) Set.univ :=
    analyticOnNhd_fst_dfm (F := Matrix dIn d ℝ)
      { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hr : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.read ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_fst_dfm (F := Matrix d (A.r ℓ) ℝ)
      { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hw : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.write ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_fst_dfm (F := Matrix (A.w ℓ) d ℝ)
      { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hD : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.D) Set.univ :=
    analyticOnNhd_fst_dfm (F := Matrix d dOut ℝ)
      { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hx : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.2) Set.univ :=
    (ContinuousLinearMap.snd ℝ (Params A dIn dOut) (Matrix T dIn ℝ)).analyticOnNhd _
  -- every hidden state is analytic in the pair, by induction on `ℓ`
  have hh : ∀ ℓ : Fin (L + 1), AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T dIn ℝ => hidden A S p.1 p.2 ℓ) Set.univ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      -- `h_0 = x E`
      simp only [hidden_zero]
      exact analyticOnNhd_matMul_dfm hx hE
    | succ ℓ ih =>
      -- `h_{ℓ+1} = h_ℓ S_ℓ + f_ℓ (χ(h_ℓ) W_read) W_write`
      simp only [hidden_succ]
      exact (analyticOnNhd_matMul_dfm ih analyticOnNhd_const).add
        (analyticOnNhd_matMul_dfm ((hf ℓ).comp (analyticOnNhd_matMul_dfm
          (hχ.comp ih (Set.mapsTo_univ _ _)) (hr ℓ)) (Set.mapsTo_univ _ _)) (hw ℓ))
  -- the output `χ(h_L) D`
  simp only [eval]
  exact analyticOnNhd_matMul_dfm (hχ.comp (hh (Fin.last L)) (Set.mapsTo_univ _ _)) hD

/-- For a jointly analytic map `J`, the derivative of `θ' ↦ J (θ', x)` at `θ` along a fixed `η` is
an analytic function of `x`: it is `DJ(θ, x) (η, 0)`. -/
private theorem analyticOnNhd_partial_dfm {E V F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {J : E × V → F} (hJ : AnalyticOnNhd ℝ J Set.univ)
    (θ η : E) : AnalyticOnNhd ℝ (fun x : V => fderiv ℝ (fun θ' => J (θ', x)) θ η) Set.univ := by
  have h1 : (fun x : V => fderiv ℝ (fun θ' => J (θ', x)) θ η)
      = fun x => ContinuousLinearMap.apply ℝ F ((η, 0) : E × V) (fderiv ℝ J (θ, x)) := by
    funext x
    have h2 : HasFDerivAt (fun θ' : E => (θ', x)) (ContinuousLinearMap.inl ℝ E V) θ :=
      hasFDerivAt_prodMk_left θ x
    have h3 := (hJ (θ, x) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp θ h2
    exact DFunLike.congr_fun h3.fderiv η
  rw [h1]
  have h4 : AnalyticOnNhd ℝ (fun x : V => ((θ, x) : E × V)) Set.univ := fun x _ =>
    analyticAt_const.prod analyticAt_id
  have h5 := hJ.fderiv.comp h4 (Set.mapsTo_univ _ _)
  exact ((ContinuousLinearMap.apply ℝ F ((η, 0) : E × V)).analyticOnNhd Set.univ).comp h5
    (Set.mapsTo_univ _ _)

/-- The derivative of the output along a fixed direction of the weights is an analytic function of
the input. -/
private theorem analyticOnNhd_dir_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ η : Params A dIn dOut) :
    AnalyticOnNhd ℝ (fun x : Matrix T dIn ℝ => fderiv ℝ (fun θ' => eval A S θ' x) θ η)
      Set.univ :=
  analyticOnNhd_partial_dfm (analyticOnNhd_eval_joint_dfm (S := S) hf hχ) θ η

omit [Fintype T] in
/-- The derivative along the direction with the entries `v` is `∑ v_e` times the derivative in the
entry `e`. -/
private theorem sum_entryDeriv_dfm [DecidableEq (Params.Entry A dIn dOut)] (θ : Params A dIn dOut)
    (v : Params.Entry A dIn dOut → ℝ) (x : Matrix T dIn ℝ) (t : T) (o : dOut) :
    ∑ e, v e * entryDeriv A S θ e x t o =
      fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ (Params.entryEquiv.symm v) t o := by
  -- the derivative after `entryEquiv⁻¹`, at the entry `(t, o)` of the output, is linear in `v`
  let l : (Params.Entry A dIn dOut → ℝ) →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ t o ∘ₗ
      (fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ).toLinearMap ∘ₗ
      (Params.entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).symm.toLinearMap
  have h := LinearMap.pi_apply_eq_sum_univ l v
  have h' : ∀ e : Params.Entry A dIn dOut,
      (fun j => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
    intro e
    funext j
    rw [Pi.single_apply]
    simp only [eq_comm]
  simp only [h', smul_eq_mul] at h
  exact h.symm

/-- The Fisher information matrix applied to `v`: the entry `e` is the integral of the derivative
in the entry `e` times the derivative along `v`. -/
private theorem fisher_mulVec_dfm [DecidableEq (Params.Entry A dIn dOut)] (θ : Params A dIn dOut)
    {p : Matrix T dIn ℝ → ℝ} (hfin : FisherFinite A S p θ) (v : Params.Entry A dIn dOut → ℝ)
    (e : Params.Entry A dIn dOut) :
    (Integrable fun x : T → dIn → ℝ => (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
      fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' (Matrix.of x)) θ
        (Params.entryEquiv.symm v) t o) * p (Matrix.of x)) ∧
    (fisherMatrix A S p θ *ᵥ v) e = ∫ x : T → dIn → ℝ,
      (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' (Matrix.of x)) θ
          (Params.entryEquiv.symm v) t o) * p (Matrix.of x) := by
  -- the integrand is the sum over `e'` of `v e'` times the integrands of the matrix
  have h : (fun x : T → dIn → ℝ => (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
      fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' (Matrix.of x)) θ
        (Params.entryEquiv.symm v) t o) * p (Matrix.of x)) =
      fun x => ∑ e', (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x) * v e' := by
    funext x
    simp only [← sum_entryDeriv_dfm, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e' _ => ?_
    ring
  rw [h]
  have hi : ∀ e' ∈ Finset.univ, Integrable fun x : T → dIn → ℝ =>
      (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x) * v e' :=
    fun e' _ => (hfin e e').mul_const (v e')
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun e' _ => (integral_mul_const _ _).symm

/-- **The kernel of the Fisher information matrix is the space of flat directions,** in the
coordinates given by the entries. -/
private theorem fisher_mulVec_eq_zero_iff_dfm [DecidableEq (Params.Entry A dIn dOut)]
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (θ : Params A dIn dOut) {p : Matrix T dIn ℝ → ℝ} (hpc : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    {U : Set (Matrix T dIn ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hpU : ∀ x ∈ U, 0 < p x)
    (hfin : FisherFinite A S p θ) (v : Params.Entry A dIn dOut → ℝ) :
    fisherMatrix A S p θ *ᵥ v = 0 ↔ Params.entryEquiv.symm v ∈ flat A S θ := by
  -- `G x` is the derivative of the output at `x` along `v`
  set G : Matrix T dIn ℝ → Matrix T dOut ℝ := fun x =>
    fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ (Params.entryEquiv.symm v) with hG
  have hGa : AnalyticOnNhd ℝ G Set.univ := analyticOnNhd_dir_dfm hf hχ θ _
  rw [mem_flat_dfm]
  constructor
  · intro h0
    -- `vᵀ I v = ∫ ‖G x‖² p x dx = 0`
    have hq : ∀ x : T → dIn → ℝ, ∑ e, v e * ((∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        G (Matrix.of x) t o) * p (Matrix.of x)) =
        (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) := by
      intro x
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ => ?_
      -- `∑ v_e` times the derivative in the entry `e` is `G x`
      have hs : ∑ e, v e * entryDeriv A S θ e (Matrix.of x) t o = G (Matrix.of x) t o :=
        sum_entryDeriv_dfm θ v (Matrix.of x) t o
      calc ∑ e, v e * (entryDeriv A S θ e (Matrix.of x) t o * G (Matrix.of x) t o * p (Matrix.of x))
          = (∑ e, v e * entryDeriv A S θ e (Matrix.of x) t o) *
              (G (Matrix.of x) t o * p (Matrix.of x)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun e _ => by ring
        _ = G (Matrix.of x) t o ^ 2 * p (Matrix.of x) := by rw [hs]; ring
    have hi : ∀ e ∈ Finset.univ, Integrable fun x : T → dIn → ℝ =>
        v e * ((∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
          G (Matrix.of x) t o) * p (Matrix.of x)) :=
      fun e _ => (fisher_mulVec_dfm θ hfin v e).1.const_mul (v e)
    have hint : Integrable fun x : T → dIn → ℝ =>
        (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) := by
      have h := integrable_finsetSum _ hi
      simpa only [hq] using h
    have hzero : ∫ x : T → dIn → ℝ, (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) = 0 := by
      have h := integral_finsetSum _ hi
      simp only [hq] at h
      rw [h]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [integral_const_mul, ← (fisher_mulVec_dfm θ hfin v e).2, h0, Pi.zero_apply, mul_zero]
    have hnn : ∀ x : T → dIn → ℝ, 0 ≤ (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) :=
      fun x => mul_nonneg (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun o _ => sq_nonneg _)
        (hp0 _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => hnn x) hint).1 hzero
    -- the integrand is continuous, so it vanishes everywhere
    have hGc : Continuous fun x : T → dIn → ℝ => G (Matrix.of x) :=
      continuousOn_univ.1 hGa.continuousOn
    have hcont : Continuous fun x : T → dIn → ℝ =>
        (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) := by
      have h1 : ∀ t o, Continuous fun x : T → dIn → ℝ => G (Matrix.of x) t o := fun t o =>
        (continuous_apply o).comp ((continuous_apply t).comp hGc)
      have h2 : Continuous fun x : T → dIn → ℝ => p (Matrix.of x) := hpc
      exact (continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun o _ =>
        (h1 t o).pow 2).mul h2
    have hall := (Continuous.ae_eq_iff_eq volume hcont continuous_zero).1 hae
    -- on `U` the density is positive, so `G = 0` there
    have hGU : ∀ x ∈ U, G x = 0 := by
      intro x hx
      have h1 : (∑ t, ∑ o, G x t o ^ 2) * p x = 0 := congrFun hall x
      have h2 := (mul_eq_zero.1 h1).resolve_right (hpU x hx).ne'
      ext t o
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        Finset.sum_nonneg fun o _ => sq_nonneg (G x t o)).1 h2 t (Finset.mem_univ t)
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg (G x t o)).1 h3 o
        (Finset.mem_univ o)
      exact pow_eq_zero_iff two_ne_zero |>.1 h4
    -- an analytic function on a connected space that vanishes on an open set vanishes everywhere
    obtain ⟨x₀, hx₀⟩ := hUne
    have hev : G =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [hU.mem_nhds hx₀] with x hx
      exact hGU x hx
    intro x
    exact hGa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ x₀) hev (Set.mem_univ x)
  · -- a flat direction makes every integrand `0`
    intro h0
    funext e
    rw [(fisher_mulVec_dfm θ hfin v e).2]
    simp [h0]

/-- **Lemma (Equivalent forms), (iii):** the Fisher information matrix has the functional dimension
as its rank, for a continuous density `p ≥ 0` that is positive on a nonempty open set and for which
the integrals are finite. -/
theorem rank_fisherMatrix [DecidableEq (Params.Entry A dIn dOut)]
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (θ : Params A dIn dOut) {p : Matrix T dIn ℝ → ℝ} (hpc : Continuous p) (hp0 : ∀ x, 0 ≤ p x)
    {U : Set (Matrix T dIn ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hpU : ∀ x ∈ U, 0 < p x)
    (hfin : FisherFinite A S p θ) :
    (fisherMatrix A S p θ).rank = funDim A S θ := by
  -- the kernel of the matrix is the image of the flat directions in the coordinates
  have hker : LinearMap.ker (fisherMatrix A S p θ).mulVecLin =
      (flat A S θ).map (Params.entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).toLinearMap := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      fisher_mulVec_eq_zero_iff_dfm hf hχ θ hpc hp0 hU hUne hpU hfin v]
    exact (Submodule.mem_map_equiv (e := Params.entryEquiv) (p := flat A S θ)).symm
  -- rank–nullity for the matrix, and `fd(θ) + dim 𝒦(θ) = P`
  have h1 := LinearMap.finrank_range_add_finrank_ker (fisherMatrix A S p θ).mulVecLin
  rw [hker, LinearEquiv.finrank_map_eq, Module.finrank_fintype_fun_eq_card,
    Params.card_entry] at h1
  have h2 := funDim_add_finrank_flat (S := S) θ (differentiableAt_eval_dfm hf hχ θ)
  have h3 : (fisherMatrix A S p θ).rank =
    Module.finrank ℝ (LinearMap.range (fisherMatrix A S p θ).mulVecLin) := rfl
  omega

/-- The greedy choice of a batch: for every `m` some batch of at most `m` inputs has a Jacobian of
rank at least `min m (fd(θ))`. An input is added only if it raises the rank. -/
private theorem exists_batch_le_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) (m : ℕ) :
    ∃ n ≤ m, ∃ X : Fin n → Matrix T dIn ℝ, min m (funDim A S θ) ≤ jacobianRank A S X θ := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i => i.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨n, hn, X, hX⟩ := ih
    by_cases hlt : jacobianRank A S X θ < funDim A S θ
    · -- some input raises the rank: otherwise the kernel on `X` is flat at every input
      have hex : ∃ x : Matrix T dIn ℝ, jacobianRank A S X θ <
          jacobianRank A S (Fin.cons x X : Fin (n + 1) → Matrix T dIn ℝ) θ := by
        by_contra hno
        push Not at hno
        have hle : LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap ≤ flat A S θ := by
          intro η hη
          rw [mem_flat_dfm]
          intro x
          -- adding `x` to the batch can only shrink the kernel
          have hle' : LinearMap.ker (fderiv ℝ (evalBatch A S
                (Fin.cons x X : Fin (n + 1) → Matrix T dIn ℝ)) θ).toLinearMap ≤
              LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap := by
            intro ξ hξ
            rw [mem_ker_fderiv_evalBatch_dfm hf hχ] at hξ ⊢
            intro i
            simpa only [Fin.cons_succ] using hξ i.succ
          -- the rank is not larger, so the kernel stays the same
          have heq := Submodule.eq_of_le_of_finrank_le hle' (by
            have h1 := jacobianRank_add_ker_dfm (S := S) θ X
            have h2 := jacobianRank_add_ker_dfm (S := S) θ
              (Fin.cons x X : Fin (n + 1) → Matrix T dIn ℝ)
            have h3 := hno x
            omega)
          rw [← heq, mem_ker_fderiv_evalBatch_dfm hf hχ] at hη
          simpa only [Fin.cons_zero] using hη 0
        -- then the rank on `X` is `P - dim 𝒦(θ) = fd(θ)`
        have h1 := Submodule.finrank_mono hle
        have h2 := jacobianRank_add_ker_dfm (S := S) θ X
        have h3 := funDim_add_finrank_flat (S := S) θ (differentiableAt_eval_dfm hf hχ θ)
        omega
      obtain ⟨x, hx⟩ := hex
      refine ⟨n + 1, by omega, Fin.cons x X, ?_⟩
      have h1 : m ≤ jacobianRank A S X θ := by
        rcases min_le_iff.1 hX with h | h
        · exact h
        · omega
      exact (min_le_left _ _).trans (by omega)
    · -- the rank is already the functional dimension
      exact ⟨n, by omega, X, (min_le_right _ _).trans (not_lt.1 hlt)⟩

/-- **Lemma (Equivalent forms), "Moreover":** some batch of at most `fd(θ)` inputs attains the
functional dimension. -/
theorem exists_batch_card_le_funDim (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) :
    ∃ n ≤ funDim A S θ, ∃ X : Fin n → Matrix T dIn ℝ, jacobianRank A S X θ = funDim A S θ := by
  -- the greedy choice with `m = fd(θ)`
  obtain ⟨n, hn, X, hX⟩ := exists_batch_le_dfm (S := S) hf hχ θ (funDim A S θ)
  rw [min_self] at hX
  exact ⟨n, hn, X, le_antisymm (jacobianRank_le_funDim θ X) hX⟩

/-! ### Generic parameters -/

variable (A S) in
/-- The functional dimension of the parameter space: the largest value. -/
noncomputable def funDimMax (dIn dOut : Type*) [Fintype dIn] [Fintype dOut] : ℕ :=
  sSup (Set.range fun θ : Params A dIn dOut => funDim A S θ)

/-- The values of the functional dimension are at most `P`. -/
private theorem bddAbove_range_funDim_dfm :
    BddAbove (Set.range fun θ : Params A dIn dOut => funDim A S θ) := by
  refine ⟨Module.finrank ℝ (Params A dIn dOut), ?_⟩
  rintro _ ⟨θ, rfl⟩
  -- the value is the rank on some batch
  obtain ⟨n, X, hX⟩ := exists_jacobianRank_eq_funDim (S := S) θ
  show funDim A S θ ≤ _
  rw [← hX]
  exact jacobianRank_le_finrank θ X

/-- Every value is at most the largest value. -/
theorem funDim_le_funDimMax (θ : Params A dIn dOut) :
    funDim A S θ ≤ funDimMax A S dIn dOut :=
  le_csSup bddAbove_range_funDim_dfm ⟨θ, rfl⟩

/-- The largest value is attained. -/
theorem exists_funDim_eq_funDimMax :
    ∃ θ : Params A dIn dOut, funDim A S θ = funDimMax A S dIn dOut :=
  -- a nonempty set of naturals that is bounded above contains its supremum
  Nat.sSup_mem (Set.range_nonempty _) bddAbove_range_funDim_dfm

/-- The rank of a continuous family of linear maps does not fall near a point: the linear maps of
rank at least `r` form an open set. -/
private theorem eventually_finrank_range_ge_dfm {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {J : W → E →L[ℝ] F} {w : W} (hJ : ContinuousAt J w) :
    ∀ᶠ w' in 𝓝 w, Module.finrank ℝ (LinearMap.range (J w).toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range (J w').toLinearMap) := by
  have hrank : ∀ f : E →L[ℝ] F, (f : E →ₗ[ℝ] F).rank =
      ((Module.finrank ℝ (LinearMap.range f.toLinearMap) : ℕ) : Cardinal) :=
    fun f => (Module.finrank_eq_rank ℝ (LinearMap.range f.toLinearMap)).symm
  have hopen := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F)
    (Module.finrank ℝ (LinearMap.range (J w).toLinearMap))
  have hmem := hopen.mem_nhds (x := J w) (hrank (J w)).ge
  filter_upwards [hJ.preimage_mem_nhds hmem] with w' hw'
  have h : ((Module.finrank ℝ (LinearMap.range (J w).toLinearMap) : ℕ) : Cardinal) ≤
      (J w' : E →ₗ[ℝ] F).rank := hw'
  rw [hrank (J w')] at h
  exact_mod_cast h

/-- The rank of the Jacobian on a batch does not fall near `θ`: the Jacobian is continuous in the
weights. -/
private theorem eventually_jacobianRank_ge_dfm (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) :
    ∀ᶠ θ' in 𝓝 θ, jacobianRank A S X θ ≤ jacobianRank A S X θ' :=
  eventually_finrank_range_ge_dfm
    ((analyticOnNhd_evalBatch_dfm hf hχ X).fderiv θ (Set.mem_univ _)).continuousAt

/-- **Lemma (Generic parameters), part (a).** -/
theorem eventually_funDim_ge (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) :
    ∀ᶠ θ' in 𝓝 θ, funDim A S θ ≤ funDim A S θ' := by
  -- a batch that attains `fd(θ)`; its rank does not fall near `θ`
  obtain ⟨n, X, hX⟩ := exists_jacobianRank_eq_funDim (S := S) θ
  filter_upwards [eventually_jacobianRank_ge_dfm (S := S) hf hχ θ X] with θ' hθ'
  rw [← hX]
  exact hθ'.trans (jacobianRank_le_funDim θ' X)

/-- **Lemma (Generic parameters), part (b), first half.** -/
theorem isClosed_funDim_lt (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) :
    IsClosed {θ : Params A dIn dOut | funDim A S θ < funDimMax A S dIn dOut} := by
  -- the complement `{fd ≥ fd_max}` is open by (a)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro θ hθ
  have hθ' : funDimMax A S dIn dOut ≤ funDim A S θ := not_lt.1 hθ
  filter_upwards [eventually_funDim_ge (S := S) hf hχ θ] with θ' h
  exact not_lt.2 (hθ'.trans h)

/-- **Lemma (Generic parameters), part (b), second half.** -/
theorem measure_funDim_lt_eq_zero (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    μ {θ : Params A dIn dOut | funDim A S θ < funDimMax A S dIn dOut} = 0 := by
  -- at almost every `θ` the value is at least that at a parameter that attains the maximum
  obtain ⟨θ₀, hθ₀⟩ := exists_funDim_eq_funDimMax (A := A) (S := S) (dIn := dIn) (dOut := dOut)
  have h := ae_funDim_ge A S hf hχ μ θ₀
  rw [ae_iff, hθ₀] at h
  simpa only [not_le] using h

/-- **Lemma (Generic parameters), part (c).** -/
theorem funDim_eq_funDimMax_iff (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) :
    funDim A S θ = funDimMax A S dIn dOut ↔ ∀ᶠ θ' in 𝓝 θ, funDim A S θ' = funDim A S θ := by
  constructor
  · -- `⇒`: near `θ` the value is at least `fd_max` by (a), and at most `fd_max`
    intro h
    filter_upwards [eventually_funDim_ge (S := S) hf hχ θ] with θ' hθ'
    exact le_antisymm (h ▸ funDim_le_funDimMax θ') hθ'
  · -- `⇐`: the parameters with the value `fd_max` are dense, since the others have measure zero
    intro h
    have hae : ∀ᵐ θ' ∂(Measure.addHaar : Measure (Params A dIn dOut)),
        funDim A S θ' = funDimMax A S dIn dOut := by
      have h0 := measure_funDim_lt_eq_zero (S := S) hf hχ
        (Measure.addHaar : Measure (Params A dIn dOut))
      refine measure_mono_null (fun θ' hθ' => ?_) h0
      exact lt_of_le_of_ne (funDim_le_funDimMax θ') hθ'
    obtain ⟨θ', h1, h2⟩ := (Measure.dense_of_ae hae).inter_nhds_nonempty h
    exact h2.symm.trans h1

/-- For a linear map `D` of rank `r` between finite-dimensional spaces, a linear `π : Y → ℝ^r`
with `π ∘ D` onto: a left inverse of the inclusion of the range, followed by coordinates. -/
private theorem exists_surjective_comp_dfm {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (D : E →L[ℝ] Y) {r : ℕ}
    (hr : Module.finrank ℝ (LinearMap.range D.toLinearMap) = r) :
    ∃ π : Y →L[ℝ] (Fin r → ℝ), Function.Surjective (π.comp D) := by
  set R := LinearMap.range D.toLinearMap
  -- a left inverse `p` of the inclusion `R → Y`, and coordinates `e` on `R`
  obtain ⟨p, hp⟩ := R.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype R)
  let e : R ≃ₗ[ℝ] (Fin r → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (hr.trans (Module.finrank_fin_fun ℝ).symm)
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ p), fun v => ?_⟩
  -- `e⁻¹ v` lies in the range of `D`
  obtain ⟨w, hw⟩ := (e.symm v).2
  refine ⟨w, ?_⟩
  have hpv : p (e.symm v : Y) = e.symm v := LinearMap.congr_fun hp (e.symm v)
  show e (p (D w)) = v
  have hw' : D w = (e.symm v : Y) := hw
  rw [hw', hpv, LinearEquiv.apply_symm_apply]

/-- An onto linear map `D : E → ℝ^r` is completed by a linear map `κ : E → ℝ^k`, for
`r + k = dim E`, to a linear equivalence `(D, κ)`: a projection onto the kernel of `D`, followed
by coordinates. -/
private theorem exists_complement_dfm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r k : ℕ} (hk : r + k = Module.finrank ℝ E)
    (D : E →L[ℝ] (Fin r → ℝ)) (hD : Function.Surjective D) :
    ∃ (κ : E →L[ℝ] (Fin k → ℝ)) (e : E ≃L[ℝ] (Fin r → ℝ) × (Fin k → ℝ)),
      (e : E →L[ℝ] (Fin r → ℝ) × (Fin k → ℝ)) = D.prod κ := by
  let K : Submodule ℝ E := LinearMap.ker (D : E →ₗ[ℝ] (Fin r → ℝ))
  -- the kernel has dimension `k`
  have hK : Module.finrank ℝ K = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] (Fin r → ℝ))
    rw [LinearMap.range_eq_top.2 hD, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : Module.finrank ℝ K =
      Module.finrank ℝ (LinearMap.ker (D : E →ₗ[ℝ] (Fin r → ℝ))) := rfl
    omega
  obtain ⟨q, hq⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let c : K ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (hK.trans (Module.finrank_fin_fun ℝ).symm)
  let κ : E →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap (c.toLinearMap ∘ₗ q)
  have hκ : ∀ v : K, κ (v : E) = c v := fun v => congrArg c (LinearMap.congr_fun hq v)
  -- `(D, κ)` is injective: on the kernel of `D`, `κ` is the coordinates `c`
  have hinj : Function.Injective (D.prod κ : E →ₗ[ℝ] (Fin r → ℝ) × (Fin k → ℝ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h1 : D v = 0 := congrArg Prod.fst hv
    have h2 : κ v = 0 := congrArg Prod.snd hv
    have h3 : c ⟨v, h1⟩ = 0 := (hκ ⟨v, h1⟩).symm.trans h2
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff c).1 h3)
  -- the two spaces have the same dimension
  have hdim : Module.finrank ℝ E = Module.finrank ℝ ((Fin r → ℝ) × (Fin k → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, hk]
  refine ⟨κ, (LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext v <;> rfl

/-- **The constant rank theorem, the chart.** Let `F : E → Y` be `C¹` and let `DF(θ)` have rank
`r`, `r + k = dim E`. For a neighbourhood `W` of `θ` there are a linear `π : Y → ℝ^r` and a chart
`φ` near `θ` with values in `ℝ^r × ℝ^k`, `C¹` with a `C¹` inverse, whose domain lies in `W`, whose
target is a ball around `0 = φ θ`, and whose first component is `π (F θ') - π (F θ)`. -/
private theorem exists_chart_dfm {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : E → Y} (hF : ContDiff ℝ 1 F) (θ : E) {r k : ℕ} (hk : r + k = Module.finrank ℝ E)
    (hr : Module.finrank ℝ (LinearMap.range (fderiv ℝ F θ).toLinearMap) = r)
    {W : Set E} (hW : W ∈ 𝓝 θ) :
    ∃ (φ : OpenPartialHomeomorph E ((Fin r → ℝ) × (Fin k → ℝ))) (π : Y →L[ℝ] (Fin r → ℝ)) (ρ : ℝ),
      0 < ρ ∧ θ ∈ φ.source ∧ φ θ = 0 ∧ φ.source ⊆ W ∧ φ.target = Metric.ball 0 ρ ∧
      ContDiff ℝ 1 φ ∧ (∀ y ∈ φ.target, ContDiffAt ℝ 1 φ.symm y) ∧
      ∀ θ', (φ θ').1 = π (F θ') - π (F θ) := by
  -- `π` with `π ∘ DF(θ)` onto, and the completion `(π ∘ DF(θ), κ)`
  obtain ⟨π, hπ⟩ := exists_surjective_comp_dfm (fderiv ℝ F θ) hr
  obtain ⟨κ, e, he⟩ := exists_complement_dfm hk _ hπ
  -- the map `Φ θ' = (π (F θ') - π (F θ), κ θ' - κ θ)`
  let Φ : E → (Fin r → ℝ) × (Fin k → ℝ) := fun θ' => (π (F θ') - π (F θ), κ θ' - κ θ)
  have hΦ : ContDiff ℝ 1 Φ :=
    ((π.contDiff.comp hF).sub contDiff_const).prodMk (κ.contDiff.sub contDiff_const)
  have hΦ' : HasFDerivAt Φ (e : E →L[ℝ] (Fin r → ℝ) × (Fin k → ℝ)) θ := by
    rw [he]
    have h1 : HasFDerivAt F (fderiv ℝ F θ) θ :=
      (hF.differentiable one_ne_zero θ).hasFDerivAt
    have h2 := π.hasFDerivAt.comp θ h1
    exact (h2.sub_const (π (F θ))).prodMk (κ.hasFDerivAt.sub_const (κ θ))
  have hΦ0 : Φ θ = 0 := Prod.ext (sub_self _) (sub_self _)
  -- the inverse function theorem
  let φ₀ := ContDiffAt.toOpenPartialHomeomorph (n := 1) Φ hΦ.contDiffAt hΦ' one_ne_zero
  have hφ₀ : ∀ θ', φ₀ θ' = Φ θ' := fun _ => rfl
  have hθ : θ ∈ φ₀.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (n := 1) hΦ.contDiffAt hΦ' one_ne_zero
  have h0 : (0 : (Fin r → ℝ) × (Fin k → ℝ)) ∈ φ₀.target := by
    have h := φ₀.map_source hθ
    rwa [hφ₀, hΦ0] at h
  have hsymm0 : φ₀.symm 0 = θ := by
    have h := φ₀.left_inv hθ
    rwa [hφ₀, hΦ0] at h
  have hsmooth : ContDiffAt ℝ 1 φ₀.symm 0 := by
    have h := ContDiffAt.to_localInverse (n := 1) hΦ.contDiffAt hΦ' one_ne_zero
    rw [hΦ0] at h
    exact h
  -- a ball around `0` in the target, on which the inverse is `C¹` with values in `W`
  have hev : ∀ᶠ y in 𝓝 (0 : (Fin r → ℝ) × (Fin k → ℝ)),
      y ∈ φ₀.target ∧ ContDiffAt ℝ 1 φ₀.symm y ∧ φ₀.symm y ∈ W := by
    have h1 : ∀ᶠ y in 𝓝 (0 : (Fin r → ℝ) × (Fin k → ℝ)), y ∈ φ₀.target :=
      φ₀.open_target.mem_nhds h0
    have h2 : ∀ᶠ y in 𝓝 (0 : (Fin r → ℝ) × (Fin k → ℝ)), φ₀.symm y ∈ W :=
      hsmooth.continuousAt.preimage_mem_nhds (by rwa [hsymm0])
    exact h1.and ((hsmooth.eventually (by simp)).and h2)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- restrict the inverse chart to this ball
  let φ := (φ₀.symm.restrOpen (Metric.ball 0 ρ) Metric.isOpen_ball).symm
  have htarget : φ.target = Metric.ball 0 ρ := by
    show φ₀.target ∩ Metric.ball 0 ρ = _
    exact Set.inter_eq_right.2 fun y hy => (hball y hy).1
  have hφ : ∀ θ', φ θ' = Φ θ' := fun _ => rfl
  have hφs : ∀ y, φ.symm y = φ₀.symm y := fun _ => rfl
  have hθφ : θ ∈ φ.source := by
    have h := φ.map_target (x := 0) (by rw [htarget]; exact Metric.mem_ball_self hρ)
    rwa [hφs, hsymm0] at h
  refine ⟨φ, π, ρ, hρ, hθφ, (hφ θ).trans hΦ0, fun θ' hθ' => ?_, htarget, hΦ, fun y hy => ?_,
    fun θ' => rfl⟩
  · -- `θ' = φ⁻¹ (φ θ')` lies in `W`
    have h1 := φ.map_source hθ'
    rw [htarget] at h1
    have h2 := (hball _ h1).2.2
    rwa [← hφs, φ.left_inv hθ'] at h2
  · rw [htarget] at hy
    exact (hball y hy).2.1

/-- **The constant rank theorem, the fibres.** In a chart `φ` as in `exists_chart_dfm`, let `H` be
differentiable on the domain and let its derivative vanish at every `θ'` of the domain on the
kernel of `DF(θ')`, where `DF(θ')` has rank `r`. Then `H` depends on the first component of the
chart only: along the second component the derivative of `H ∘ φ⁻¹` is `0`, and the target of the
chart is convex. -/
private theorem eq_of_fst_eq_dfm {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : E → Y} (hF : Differentiable ℝ F) (θ : E) {r k : ℕ} (hk : r + k = Module.finrank ℝ E)
    {φ : OpenPartialHomeomorph E ((Fin r → ℝ) × (Fin k → ℝ))} {π : Y →L[ℝ] (Fin r → ℝ)} {ρ : ℝ}
    (htarget : φ.target = Metric.ball 0 ρ)
    (hsymm : ∀ y ∈ φ.target, DifferentiableAt ℝ φ.symm y)
    (hφ : ∀ θ', (φ θ').1 = π (F θ') - π (F θ))
    (hr : ∀ θ' ∈ φ.source, Module.finrank ℝ (LinearMap.range (fderiv ℝ F θ').toLinearMap) = r)
    {H : E → Z} (hH : Differentiable ℝ H)
    (hker : ∀ θ' ∈ φ.source, ∀ η, fderiv ℝ F θ' η = 0 → fderiv ℝ H θ' η = 0)
    {y z : (Fin r → ℝ) × (Fin k → ℝ)} (hy : y ∈ φ.target) (hz : z ∈ φ.target) (hyz : y.1 = z.1) :
    H (φ.symm y) = H (φ.symm z) := by
  -- at `y` in the target, with `θ' = φ⁻¹ y` and `M = D(φ⁻¹)(y)`: `π ∘ DF(θ') ∘ M` is the first
  -- component
  have hM : ∀ y ∈ φ.target, ∀ w : (Fin r → ℝ) × (Fin k → ℝ),
      π (fderiv ℝ F (φ.symm y) (fderiv ℝ φ.symm y w)) = w.1 := by
    intro y hy w
    have h1 : HasFDerivAt (fun y' => π (F (φ.symm y')) - π (F θ))
        (π.comp ((fderiv ℝ F (φ.symm y)).comp (fderiv ℝ φ.symm y))) y :=
      (π.hasFDerivAt.comp y ((hF _).hasFDerivAt.comp y (hsymm y hy).hasFDerivAt)).sub_const _
    have h2 : (fun y' => π (F (φ.symm y')) - π (F θ)) =ᶠ[𝓝 y] Prod.fst := by
      filter_upwards [φ.open_target.mem_nhds hy] with y' hy'
      rw [← hφ, φ.right_inv hy']
    have h3 : HasFDerivAt (Prod.fst : (Fin r → ℝ) × (Fin k → ℝ) → (Fin r → ℝ))
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin k → ℝ)) y := hasFDerivAt_fst
    exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2.symm).unique h3) w
  -- so the kernel of `π ∘ DF(θ')` is that of `DF(θ')`: both have dimension `k`
  have hkerπ : ∀ y ∈ φ.target, ∀ η, π (fderiv ℝ F (φ.symm y) η) = 0 →
      fderiv ℝ F (φ.symm y) η = 0 := by
    intro y hy η hη
    set D := fderiv ℝ F (φ.symm y)
    have hsurj : Function.Surjective ((π.comp D : E →L[ℝ] (Fin r → ℝ)) : E →ₗ[ℝ] (Fin r → ℝ)) :=
      fun v => ⟨fderiv ℝ φ.symm y (v, 0), hM y hy (v, 0)⟩
    have hle : LinearMap.ker (D : E →ₗ[ℝ] Y) ≤
        LinearMap.ker ((π.comp D : E →L[ℝ] (Fin r → ℝ)) : E →ₗ[ℝ] (Fin r → ℝ)) := by
      intro ξ hξ
      have h1 : D ξ = 0 := hξ
      show π (D ξ) = 0
      rw [h1, map_zero]
    have heq := Submodule.eq_of_le_of_finrank_le hle (by
      have h1 := LinearMap.finrank_range_add_finrank_ker
        ((π.comp D : E →L[ℝ] (Fin r → ℝ)) : E →ₗ[ℝ] (Fin r → ℝ))
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h1
      have h2 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] Y)
      have h3 : Module.finrank ℝ (LinearMap.range (D : E →ₗ[ℝ] Y)) = r :=
        hr _ (φ.map_target hy)
      omega)
    have h4 : η ∈ LinearMap.ker (D : E →ₗ[ℝ] Y) := by
      rw [heq]
      exact hη
    exact h4
  -- on the slice `{b : (y.1, b) ∈ target}`, a convex set, `b ↦ H (φ⁻¹ (y.1, b))` has derivative `0`
  let j : (Fin k → ℝ) → (Fin r → ℝ) × (Fin k → ℝ) := fun b => (y.1, b)
  have hj : ∀ b, HasFDerivAt j (ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin k → ℝ)) b :=
    fun b => hasFDerivAt_prodMk_right y.1 b
  have hconv : Convex ℝ {b | j b ∈ φ.target} := by
    intro b hb c hc s t hs ht hst
    have h1 : Convex ℝ φ.target := htarget ▸ convex_ball 0 ρ
    have h2 := h1 hb hc hs ht hst
    have h3 : s • j b + t • j c = j (s • b + t • c) :=
      Prod.ext (by show s • y.1 + t • y.1 = y.1; rw [← add_smul, hst, one_smul]) rfl
    rw [h3] at h2
    exact h2
  have hderiv : ∀ b ∈ {b | j b ∈ φ.target},
      HasFDerivWithinAt (fun b => H (φ.symm (j b))) (0 : (Fin k → ℝ) →L[ℝ] Z)
        {b | j b ∈ φ.target} b := by
    intro b hb
    have h1 := (hH (φ.symm (j b))).hasFDerivAt.comp b
      ((hsymm (j b) hb).hasFDerivAt.comp b (hj b))
    refine (h1.congr_fderiv ?_).hasFDerivWithinAt
    ext1 β
    -- the direction `D(φ⁻¹) (0, β)` is in the kernel of `π ∘ DF`, so in that of `DF`
    exact hker _ (φ.map_target hb) _ (hkerπ _ hb _ (hM _ hb (0, β)))
  have hbound := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hderiv
    (fun b _ => norm_zero.le) (x := z.2) (y := y.2)
    (by show (y.1, z.2) ∈ φ.target; rw [hyz]; exact hz) (by exact hy)
  rw [zero_mul] at hbound
  have h := sub_eq_zero.1 (norm_le_zero_iff.1 hbound)
  have hz' : j z.2 = z := Prod.ext hyz rfl
  have hy' : j y.2 = y := rfl
  rw [← hz']
  exact h

/-- **Lemma (Generic parameters), part (d):** let `fd(θ) = fd_max`, and let the Jacobian on the
batch `X` have rank `fd(θ) = r` at `θ`. There is a chart `φ` of class `C¹` near `θ`, with
values in `ℝ^r × ℝ^(P-r)` and `φ θ = 0`, such that the outputs on `X` are `g ((φ θ').1)` for a
`C¹` map `g` that is injective, with injective derivative and with a continuous inverse on the
first components of the chart, and such that `θ'` in the domain of `φ` computes the function `F_θ`
if and only if `(φ θ').1 = 0`. So the outputs on `X` near `θ` form a submanifold of dimension `r`,
and the weights near `θ` with the function `F_θ` a submanifold of dimension `P - r`. -/
theorem exists_chart_of_funDim_eq_max (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (θ : Params A dIn dOut) {r : ℕ}
    (hr : funDim A S θ = r) (hmax : r = funDimMax A S dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (hX : jacobianRank A S X θ = r) :
    ∃ (φ : OpenPartialHomeomorph (Params A dIn dOut)
        ((Fin r → ℝ) × (Fin (Module.finrank ℝ (Params A dIn dOut) - r) → ℝ)))
      (g : (Fin r → ℝ) → (Fin n → Matrix T dOut ℝ)),
      θ ∈ φ.source ∧ φ θ = 0 ∧ ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
      (∀ θ' ∈ φ.source, evalBatch A S X θ' = g (φ θ').1) ∧
      (∀ θ' ∈ φ.source, ContDiffAt ℝ 1 g (φ θ').1 ∧
        Function.Injective (fderiv ℝ g (φ θ').1)) ∧
      Topology.IsEmbedding (fun u : {u // ∃ θ' ∈ φ.source, (φ θ').1 = u} => g u.1) ∧
      ∀ θ' ∈ φ.source, eval A S θ' = eval A S θ ↔ (φ θ').1 = 0 := by
  classical
  subst hr
  set P := Module.finrank ℝ (Params A dIn dOut) with hP
  -- the outputs on `X` and at every input are real-analytic in the weights
  have hFa := analyticOnNhd_evalBatch_dfm (dOut := dOut) (S := S) hf hχ X
  have hF : ContDiff ℝ 1 (evalBatch A S X : Params A dIn dOut → Fin n → Matrix T dOut ℝ) :=
    contDiffOn_univ.1 hFa.contDiffOn_of_completeSpace
  have hrP : funDim A S θ + (P - funDim A S θ) = P := by
    have h := jacobianRank_le_finrank (S := S) θ X
    omega
  -- near `θ` the rank on `X` is at least `r` by continuity, and at most `fd ≤ fd_max = r`
  have hW : ∀ᶠ θ' in 𝓝 θ, jacobianRank A S X θ' = funDim A S θ ∧
      funDim A S θ' = funDim A S θ := by
    filter_upwards [eventually_jacobianRank_ge_dfm (S := S) hf hχ θ X] with θ' h1
    have h2 := jacobianRank_le_funDim (S := S) θ' X
    have h3 := funDim_le_funDimMax (S := S) θ'
    omega
  -- the chart, with its domain in this neighbourhood
  obtain ⟨φ, π, ρ, hρ, hθ, hφθ, hsource, htarget, hφ1, hφ2, hφπ⟩ :=
    exists_chart_dfm hF θ (k := P - funDim A S θ) hrP hX hW
  have hrank : ∀ θ' ∈ φ.source, Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (evalBatch A S X) θ').toLinearMap) = funDim A S θ :=
    fun θ' hθ' => (hsource hθ').1
  -- a direction in the kernel of the Jacobian on `X` at `θ'` in the domain is flat at `θ'`
  have hflat : ∀ θ' ∈ φ.source, ∀ η, fderiv ℝ (evalBatch A S X) θ' η = 0 → η ∈ flat A S θ' := by
    intro θ' hθ' η hη
    rw [← ker_eq_flat_dfm hf hχ θ' X ((hsource hθ').1.trans (hsource hθ').2.symm)]
    exact hη
  have hsymmd : ∀ y ∈ φ.target, DifferentiableAt ℝ φ.symm y :=
    fun y hy => (hφ2 y hy).differentiableAt one_ne_zero
  -- the points `(u, 0)` with `u` in the ball are in the target
  have hslice : ∀ u : Fin (funDim A S θ) → ℝ, u ∈ Metric.ball 0 ρ →
      ((u, 0) : (Fin (funDim A S θ) → ℝ) × (Fin (P - funDim A S θ) → ℝ)) ∈ φ.target := by
    intro u hu
    rw [htarget, mem_ball_zero_iff, Prod.norm_mk, norm_zero]
    exact max_lt (mem_ball_zero_iff.1 hu) hρ
  have hfst : ∀ θ' ∈ φ.source, (φ θ').1 ∈ Metric.ball (0 : Fin (funDim A S θ) → ℝ) ρ := by
    intro θ' hθ'
    have h := φ.map_source hθ'
    rw [htarget, mem_ball_zero_iff] at h
    exact mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt h)
  -- `g u` is the outputs on `X` at `φ⁻¹ (u, 0)`
  let g : (Fin (funDim A S θ) → ℝ) → (Fin n → Matrix T dOut ℝ) :=
    fun u => evalBatch A S X (φ.symm (u, 0))
  have hg1 : ∀ u ∈ Metric.ball (0 : Fin (funDim A S θ) → ℝ) ρ, ContDiffAt ℝ 1 g u := by
    intro u hu
    have h1 : ContDiffAt ℝ 1 (fun u : Fin (funDim A S θ) → ℝ =>
        ((u, 0) : (Fin (funDim A S θ) → ℝ) × (Fin (P - funDim A S θ) → ℝ))) u :=
      contDiffAt_id.prodMk contDiffAt_const
    have h2 := (hφ2 _ (hslice u hu)).comp u h1
    exact hF.contDiffAt.comp u h2
  -- `π (g u) = u + π (F_X θ)`
  have hπg : ∀ u ∈ Metric.ball (0 : Fin (funDim A S θ) → ℝ) ρ,
      π (g u) - π (evalBatch A S X θ) = u := by
    intro u hu
    have h := hφπ (φ.symm (u, 0))
    rw [φ.right_inv (hslice u hu)] at h
    exact h.symm
  -- the outputs on `X` depend on the first component only
  have hdep : ∀ θ' ∈ φ.source, evalBatch A S X θ' = g (φ θ').1 := by
    intro θ' hθ'
    have h := eq_of_fst_eq_dfm (H := evalBatch A S X) (hF.differentiable one_ne_zero) θ hrP htarget
      hsymmd hφπ hrank (hF.differentiable one_ne_zero) (fun _ _ _ h => h) (φ.map_source hθ')
      (hslice _ (hfst θ' hθ')) rfl
    rwa [φ.left_inv hθ'] at h
  refine ⟨φ, g, hθ, hφθ, hφ1.contDiffOn, fun y hy => (hφ2 y hy).contDiffWithinAt, hdep,
    fun θ' hθ' => ⟨hg1 _ (hfst θ' hθ'), ?_⟩, ?_, fun θ' hθ' => ⟨fun heq => ?_, fun h0 => ?_⟩⟩
  · -- `π ∘ Dg` is the identity
    have hu := hfst θ' hθ'
    have h1 := (π.hasFDerivAt.comp (φ θ').1
      ((hg1 _ hu).differentiableAt one_ne_zero).hasFDerivAt).sub_const (π (evalBatch A S X θ))
    have h2 : (fun u => π (g u) - π (evalBatch A S X θ)) =ᶠ[𝓝 (φ θ').1] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with u hu'
      exact hπg u hu'
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id _)
    intro v w hvw
    have h4 : ∀ v, π (fderiv ℝ g (φ θ').1 v) = v := fun v => DFunLike.congr_fun h3 v
    rw [← h4 v, ← h4 w, hvw]
  · -- `y ↦ π y - π (F_X θ)` is a continuous inverse of `g`
    have hsub : ∀ u : {u // ∃ θ' ∈ φ.source, (φ θ').1 = u},
        u.1 ∈ Metric.ball (0 : Fin (funDim A S θ) → ℝ) ρ := by
      rintro ⟨u, θ', hθ', rfl⟩
      exact hfst θ' hθ'
    have hc : Continuous fun u : {u // ∃ θ' ∈ φ.source, (φ θ').1 = u} => g u.1 :=
      continuous_iff_continuousAt.2 fun u =>
        ((hg1 u.1 (hsub u)).continuousAt).comp continuous_subtype_val.continuousAt
    refine Topology.IsEmbedding.of_comp hc
      (g := fun y => π y - π (evalBatch A S X θ)) (π.continuous.sub continuous_const) ?_
    have h : ((fun y => π y - π (evalBatch A S X θ)) ∘
        fun u : {u // ∃ θ' ∈ φ.source, (φ θ').1 = u} => g u.1) = Subtype.val :=
      funext fun u => hπg u.1 (hsub u)
    rw [h]
    exact Topology.IsEmbedding.subtypeVal
  · -- the same function: the same outputs on `X`, so the first component is that at `θ`
    have h1 : evalBatch A S X θ' = evalBatch A S X θ := funext fun i => congrFun heq (X i)
    rw [hφπ, h1, sub_self]
  · -- the first component is `0`, as at `θ`: at every input the output is that at `θ`
    funext x
    have hd : Differentiable ℝ fun θ' : Params A dIn dOut => eval A S θ' x :=
      fun θ' => differentiableAt_eval_dfm hf hχ θ' x
    have h := eq_of_fst_eq_dfm (H := fun θ' : Params A dIn dOut => eval A S θ' x)
      (hF.differentiable one_ne_zero) θ hrP htarget hsymmd hφπ hrank hd
      (fun θ' hθ' η hη => (mem_flat_dfm θ' η).1 (hflat θ' hθ' η hη) x)
      (φ.map_source hθ') (φ.map_source hθ) (by rw [h0, hφθ]; rfl)
    rwa [φ.left_inv hθ', φ.left_inv hθ] at h

end Skips
