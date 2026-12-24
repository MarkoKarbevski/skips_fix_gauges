import SkipsLean.OneHot.Defs

/-!
# A softmax at the end

Paper (extended abstract): the appendix on language models, "Softmax output". The network ends with
a softmax of every row of `eval A S θ x`. Two rows have the same softmax if and only if they differ
by a constant row, so only the differences of the outputs matter. With one output `o` as the
reference, they are the outputs of the network with the readout `θ.subLogit o`, whose columns are
the columns `j ≠ o` of `D` minus the column `o`. It has `d` parameters less.

* `softmaxRows`: the softmax of every row.
* `softmaxRows_eval_eq_iff`: two networks with a softmax compute the same function if and only if
  the networks `subLogit o` do.
* `finrank_range_fderiv_softmax`: on every batch the Jacobian of the network with the softmax has
  the rank of the Jacobian of the network `subLogit o`; so the functional dimensions agree, on all
  inputs (`funDimSoftmax_eq`) and on one-hot inputs (`funDimOneHotSoftmax_eq`).
* `ae_funDimSoftmax`, `ae_funDimOneHotSoftmax`: if a network with one output less has the functional
  dimension `P' - r` at almost all weights, the network with the softmax has `P - d - r`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  [DecidableEq dOut]

omit [Fintype T] [DecidableEq dOut] in
/-- The softmax of every row. -/
noncomputable def softmaxRows (Z : Matrix T dOut ℝ) : Matrix T dOut ℝ :=
  Matrix.of fun t j => Real.exp (Z t j) / ∑ k, Real.exp (Z t k)

/-- The weights with the readout `D_j - D_o`, `j ≠ o`: one output less. -/
def Params.subLogit {A : Arch T d L} (θ : Params A dIn dOut) (o : dOut) :
    Params A dIn {j : dOut // j ≠ o} where
  E := θ.E
  read := θ.read
  write := θ.write
  D := Matrix.of fun i j => θ.D i j - θ.D i o

/-- The functional dimension of the network with a softmax at the end: the largest rank of the
Jacobian over all finite batches. -/
noncomputable def funDimSoftmax (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Params A dIn dOut) : ℕ :=
  sSup {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), r = Module.finrank ℝ (LinearMap.range
    (fderiv ℝ (fun (θ' : Params A dIn dOut) (i : Fin n) => softmaxRows (eval A S θ' (X i)))
      θ).toLinearMap)}

/-- The functional dimension on one-hot inputs of the network with a softmax at the end. -/
noncomputable def funDimOneHotSoftmax [DecidableEq T] [Fintype V] [DecidableEq V] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut) : ℕ :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun (θ' : Params A V dOut) (c : T → V) =>
    softmaxRows (eval A S θ' (oneHot c))) θ).toLinearMap)

/-- The rank of the derivative does not change when a map `B` is composed with an onto linear map
`P` before it and with a differentiable map `G` that has a differentiable left inverse `H` after
it. The map `s` is a differentiable section of `P` through `θ`. Nothing is assumed on `B`: if it is
not differentiable, both derivatives are `0`. -/
private theorem finrank_range_fderiv_comp_smx {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (P : E →L[ℝ] E') (s : E' → E) (B : E' → F') (G : F' → F) (H : F → F') (θ : E)
    (hs : Differentiable ℝ s) (hPs : ∀ ψ, P (s ψ) = ψ) (hsθ : s (P θ) = θ)
    (hP : Function.Surjective P) (hG : Differentiable ℝ G)
    (hH : ∀ y, DifferentiableAt ℝ H (G y)) (hHG : ∀ y, H (G y) = y) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun x => G (B (P x))) θ).toLinearMap)
      = Module.finrank ℝ (LinearMap.range (fderiv ℝ B (P θ)).toLinearMap) := by
  by_cases hB : DifferentiableAt ℝ B (P θ)
  · -- the chain rule: the derivative is `G' ∘ B' ∘ P`
    have h1 : HasFDerivAt (fun x => B (P x)) ((fderiv ℝ B (P θ)).comp P) θ :=
      hB.hasFDerivAt.comp θ P.hasFDerivAt
    have h2 : HasFDerivAt (fun x => G (B (P x)))
        ((fderiv ℝ G (B (P θ))).comp ((fderiv ℝ B (P θ)).comp P)) θ :=
      (hG (B (P θ))).hasFDerivAt.comp θ h1
    -- `G'` is injective, as `H' ∘ G' = 1`
    have h3 : HasFDerivAt (fun y => H (G y))
        ((fderiv ℝ H (G (B (P θ)))).comp (fderiv ℝ G (B (P θ)))) (B (P θ)) :=
      (hH (B (P θ))).hasFDerivAt.comp (B (P θ)) (hG (B (P θ))).hasFDerivAt
    have h4 : HasFDerivAt (fun y => H (G y)) (ContinuousLinearMap.id ℝ F') (B (P θ)) := by
      simp only [hHG]
      exact hasFDerivAt_id _
    have h5 := h3.unique h4
    have hinj : Function.Injective (fderiv ℝ G (B (P θ))).toLinearMap := by
      intro a b hab
      have ha := DFunLike.congr_fun h5 a
      have hb := DFunLike.congr_fun h5 b
      have hab' : fderiv ℝ G (B (P θ)) a = fderiv ℝ G (B (P θ)) b := hab
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab']
    -- so the range is the image under `G'` of the range of `B'`
    have h6 : LinearMap.range (fderiv ℝ (fun x => G (B (P x))) θ).toLinearMap
        = (LinearMap.range (fderiv ℝ B (P θ)).toLinearMap).map
          (fderiv ℝ G (B (P θ))).toLinearMap := by
      rw [h2.fderiv]
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, ⟨P x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        obtain ⟨x, rfl⟩ := hP y
        exact ⟨x, rfl⟩
    rw [h6]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  · -- if the composition were differentiable at `θ`, then `B = H ∘ (G ∘ B ∘ P) ∘ s` would be too
    have hn : ¬ DifferentiableAt ℝ (fun x => G (B (P x))) θ := by
      intro hc
      apply hB
      have hc' : DifferentiableAt ℝ (fun x => G (B (P x))) (s (P θ)) := by rwa [hsθ]
      have h1 : DifferentiableAt ℝ (fun ψ => G (B (P (s ψ)))) (P θ) :=
        hc'.comp (P θ) (hs (P θ))
      simp only [hPs] at h1
      have h2 : DifferentiableAt ℝ (fun ψ => H (G (B ψ))) (P θ) :=
        (hH (B (P θ))).comp (P θ) h1
      simpa only [hHG] using h2
    rw [fderiv_zero_of_not_differentiableAt hB, fderiv_zero_of_not_differentiableAt hn]
    show Module.finrank ℝ (LinearMap.range (0 : E →ₗ[ℝ] F))
      = Module.finrank ℝ (LinearMap.range (0 : E' →ₗ[ℝ] F'))
    rw [LinearMap.range_zero, LinearMap.range_zero, finrank_bot, finrank_bot]

/-- The differences with the column `o`. -/
private def subCol_smx (o : dOut) (Z : Matrix T dOut ℝ) : Matrix T {j : dOut // j ≠ o} ℝ :=
  Matrix.of fun t j => Z t j - Z t o

/-- The softmax as a function of the differences with the column `o`, which gets the entry `0`. -/
private noncomputable def ofSub_smx (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) :
    Matrix T dOut ℝ :=
  Matrix.of fun t j => Real.exp (if h : j ≠ o then Y t ⟨j, h⟩ else 0)
    / ∑ k, Real.exp (if h : k ≠ o then Y t ⟨k, h⟩ else 0)

/-- The logarithms of the ratios `p_j / p_o`: the left inverse of `ofSub_smx`. -/
private noncomputable def logRatio_smx (o : dOut) (p : Matrix T dOut ℝ) :
    Matrix T {j : dOut // j ≠ o} ℝ :=
  Matrix.of fun t j => Real.log (p t j) - Real.log (p t o)

omit [Fintype T] in
/-- The softmax depends only on the differences with the column `o`. -/
private theorem softmaxRows_eq_smx (o : dOut) (Z : Matrix T dOut ℝ) :
    softmaxRows Z = ofSub_smx o (subCol_smx o Z) := by
  ext t j
  -- `exp (Z_j - Z_o) = exp Z_j / exp Z_o`, also for `j = o`
  have h : ∀ k, Real.exp (if h : k ≠ o then subCol_smx o Z t ⟨k, h⟩ else 0)
      = Real.exp (Z t k) / Real.exp (Z t o) := by
    intro k
    rw [← Real.exp_sub]
    by_cases hk : k = o
    · subst hk; simp
    · simp [hk, subCol_smx]
  simp only [softmaxRows, ofSub_smx, Matrix.of_apply, h]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

omit [DecidableEq dOut] in
/-- The sum of the exponentials is positive. -/
private theorem sum_exp_pos_smx (o : dOut) (f : dOut → ℝ) : 0 < ∑ k, Real.exp (f k) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨o, Finset.mem_univ o⟩

omit [Fintype T] in
/-- `logRatio_smx` is a left inverse of `ofSub_smx`. -/
private theorem logRatio_ofSub_smx (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) :
    logRatio_smx o (ofSub_smx o Y) = Y := by
  ext t j
  have hS := (sum_exp_pos_smx o fun k => if h : k ≠ o then Y t ⟨k, h⟩ else 0).ne'
  simp only [logRatio_smx, ofSub_smx, Matrix.of_apply]
  rw [Real.log_div (Real.exp_pos _).ne' hS, Real.log_div (Real.exp_pos _).ne' hS,
    Real.log_exp, Real.log_exp]
  simp [j.2]

omit [Fintype T] in
/-- The entries of `ofSub_smx` are positive. -/
private theorem ofSub_pos_smx (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) (t : T) (j : dOut) :
    0 < ofSub_smx o Y t j :=
  div_pos (Real.exp_pos _) (sum_exp_pos_smx o _)

/-- The softmax of a batch is a differentiable function of the differences. -/
private theorem differentiable_ofSub_smx {ι : Type*} [Fintype ι] (o : dOut) :
    Differentiable ℝ (fun (Y : ι → Matrix T {j : dOut // j ≠ o} ℝ) i => ofSub_smx o (Y i)) := by
  -- every entry is a differentiable function
  have hc : ∀ (i : ι) (t : T) (k : dOut), Differentiable ℝ
      (fun Y : ι → T → {j : dOut // j ≠ o} → ℝ => if h : k ≠ o then Y i t ⟨k, h⟩ else 0) := by
    intro i t k
    by_cases hk : k = o
    · simp [hk]
    · simp only [ne_eq, hk, not_false_eq_true, dite_true]
      fun_prop
  refine differentiable_pi.2 fun i => differentiable_pi.2 fun t => differentiable_pi.2 fun j => ?_
  have hsum : Differentiable ℝ (fun Y : ι → T → {j : dOut // j ≠ o} → ℝ =>
      ∑ k, Real.exp (if h : k ≠ o then Y i t ⟨k, h⟩ else 0)) :=
    Differentiable.fun_sum fun k _ => (hc i t k).exp
  -- the quotient is the product with the inverse of the sum
  simp only [ofSub_smx, Matrix.of_apply, div_eq_mul_inv]
  exact ((hc i t j).exp).fun_mul (hsum.fun_inv fun Y => (sum_exp_pos_smx o _).ne')

/-- `logRatio_smx` on a batch is differentiable at positive entries. -/
private theorem differentiableAt_logRatio_smx {ι : Type*} [Fintype ι] (o : dOut)
    (p : ι → Matrix T dOut ℝ) (hp : ∀ i t j, 0 < p i t j) :
    DifferentiableAt ℝ (fun (q : ι → Matrix T dOut ℝ) i => logRatio_smx o (q i)) p := by
  have hc : ∀ (i : ι) (t : T) (k : dOut), DifferentiableAt ℝ
      (fun q : ι → T → dOut → ℝ => q i t k) p := by
    intro i t k
    fun_prop
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun t =>
    differentiableAt_pi.2 fun j => ?_
  exact ((hc i t j).log (hp i t j).ne').fun_sub ((hc i t o).log (hp i t o).ne')

omit [Fintype T] [Fintype dOut] [DecidableEq dOut] in
/-- The outputs of the network `subLogit o` are the differences of the outputs. -/
private theorem eval_subLogit_smx (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (o : dOut)
    (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    eval A S (θ.subLogit o) x = subCol_smx o (eval A S θ x) := by
  -- the hidden states do not read `D`
  have hh : hidden A S (θ.subLogit o) x = hidden A S θ x := rfl
  have hD : ∀ i (j : {j : dOut // j ≠ o}), (θ.subLogit o).D i j = θ.D i j - θ.D i o :=
    fun _ _ => rfl
  ext t j
  simp only [eval, hh, hD, subCol_smx, Matrix.of_apply, Matrix.mul_apply, mul_sub,
    Finset.sum_sub_distrib]

omit [Fintype T] in
/-- The network with the softmax as a function of the network `subLogit o`. -/
private theorem softmaxRows_eval_smx (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (o : dOut)
    (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    softmaxRows (eval A S θ x) = ofSub_smx o (eval A S (θ.subLogit o) x) := by
  rw [eval_subLogit_smx, ← softmaxRows_eq_smx]

/-- `subLogit o` as a linear map. -/
private def subLogitLin_smx (A : Arch T d L) (o : dOut) :
    Params A dIn dOut →ₗ[ℝ] Params A dIn {j : dOut // j ≠ o} where
  toFun θ := θ.subLogit o
  map_add' θ η := by
    refine Params.ext' rfl (fun _ => rfl) (fun _ => rfl) ?_
    ext i j
    simp only [Params.subLogit, Params.add_D, Matrix.of_apply, Matrix.add_apply]
    ring
  map_smul' c θ := by
    refine Params.ext' rfl (fun _ => rfl) (fun _ => rfl) ?_
    ext i j
    simp only [Params.subLogit, Params.smul_D, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The linear right inverse of `subLogit o`: the column `o` of the readout is `0`. -/
private def addLogitLin_smx (A : Arch T d L) (o : dOut) :
    Params A dIn {j : dOut // j ≠ o} →ₗ[ℝ] Params A dIn dOut where
  toFun ψ := ⟨ψ.E, ψ.read, ψ.write, Matrix.of fun i j => if h : j ≠ o then ψ.D i ⟨j, h⟩ else 0⟩
  map_add' θ η := by
    refine Params.ext' rfl (fun _ => rfl) (fun _ => rfl) ?_
    ext i j
    by_cases hj : j = o <;> simp [hj]
  map_smul' c θ := by
    refine Params.ext' rfl (fun _ => rfl) (fun _ => rfl) ?_
    ext i j
    by_cases hj : j = o <;> simp [hj]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- `addLogitLin_smx` is a right inverse of `subLogitLin_smx`. -/
private theorem subLogit_addLogit_smx (A : Arch T d L) (o : dOut)
    (ψ : Params A dIn {j : dOut // j ≠ o}) :
    subLogitLin_smx A o (addLogitLin_smx A o ψ) = ψ := by
  refine Params.ext' rfl (fun _ => rfl) (fun _ => rfl) ?_
  ext i j
  simp [subLogitLin_smx, addLogitLin_smx, Params.subLogit, j.2]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- `subLogit o` is onto. -/
private theorem subLogitLin_surjective_smx (A : Arch T d L) (o : dOut) :
    Function.Surjective (subLogitLin_smx (dIn := dIn) A o) :=
  fun ψ => ⟨_, subLogit_addLogit_smx A o ψ⟩

/-- **Two networks with a softmax compute the same outputs if and only if the networks with one
output less do.** -/
theorem softmaxRows_eval_eq_iff (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (o : dOut)
    (θ θ' : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    softmaxRows (eval A S θ x) = softmaxRows (eval A S θ' x)
      ↔ eval A S (θ.subLogit o) x = eval A S (θ'.subLogit o) x := by
  constructor
  · -- the logarithms of the ratios recover the differences of the outputs
    intro h
    have h1 := congrArg (logRatio_smx o) h
    rwa [softmaxRows_eval_smx A S o, softmaxRows_eval_smx A S o, logRatio_ofSub_smx,
      logRatio_ofSub_smx] at h1
  · intro h
    rw [softmaxRows_eval_smx A S o, softmaxRows_eval_smx A S o, h]

/-- The network with one output less has `d` parameters less. -/
theorem finrank_params_subLogit (A : Arch T d L) (o : dOut) :
    Module.finrank ℝ (Params A dIn dOut)
      = Module.finrank ℝ (Params A dIn {j : dOut // j ≠ o}) + Fintype.card d := by
  -- `dOut` has one element more than `{j // j ≠ o}`
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  -- the dimension is the sum of the dimensions of the four components
  rw [(Params.linearEquivProd (A := A) (dIn := dIn) (dOut := dOut)).finrank_eq,
    (Params.linearEquivProd (A := A) (dIn := dIn) (dOut := {j : dOut // j ≠ o})).finrank_eq]
  simp only [Params.Prod, Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, hc]
  ring

/-- **The rank on every batch.** The inputs of the batch may be indexed by any finite type. -/
theorem finrank_range_fderiv_softmax {ι : Type*} [Fintype ι] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (o : dOut) (θ : Params A dIn dOut) (X : ι → Matrix T dIn ℝ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ
        (fun (θ' : Params A dIn dOut) (i : ι) => softmaxRows (eval A S θ' (X i))) θ).toLinearMap)
      = Module.finrank ℝ (LinearMap.range (fderiv ℝ
        (fun (θ' : Params A dIn {j : dOut // j ≠ o}) (i : ι) => eval A S θ' (X i))
          (θ.subLogit o)).toLinearMap) := by
  -- `subLogit o` as a continuous linear map, and its affine section through `θ`
  let P := LinearMap.toContinuousLinearMap (subLogitLin_smx (dIn := dIn) A o)
  let Q := LinearMap.toContinuousLinearMap (addLogitLin_smx (dIn := dIn) A o)
  have hPQ : ∀ ψ, P (Q ψ) = ψ := subLogit_addLogit_smx A o
  -- the network with the softmax is `G ∘ B ∘ P`, with `G` the softmax as a function of differences
  have hfun : (fun (θ' : Params A dIn dOut) (i : ι) => softmaxRows (eval A S θ' (X i)))
      = fun θ' i => ofSub_smx o (eval A S (P θ') (X i)) := by
    funext θ' i
    exact softmaxRows_eval_smx A S o θ' (X i)
  rw [hfun]
  exact finrank_range_fderiv_comp_smx P (fun ψ => θ + (Q ψ - Q (P θ)))
    (fun (θ' : Params A dIn {j : dOut // j ≠ o}) (i : ι) => eval A S θ' (X i))
    (fun Y i => ofSub_smx o (Y i)) (fun p i => logRatio_smx o (p i)) θ
    ((Q.differentiable.sub_const _).const_add _)
    (fun ψ => by rw [map_add, map_sub, hPQ, hPQ]; abel)
    (by simp only [sub_self, add_zero])
    (subLogitLin_surjective_smx A o) (differentiable_ofSub_smx o)
    (fun Y => differentiableAt_logRatio_smx o _ fun i t j => ofSub_pos_smx o (Y i) t j)
    (fun Y => funext fun i => logRatio_ofSub_smx o (Y i))

/-- **The functional dimension with a softmax at the end** is that of the network with one output
less. -/
theorem funDimSoftmax_eq (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (o : dOut)
    (θ : Params A dIn dOut) : funDimSoftmax A S θ = funDim A S (θ.subLogit o) := by
  -- the two sets of ranks are equal
  unfold funDimSoftmax funDim
  simp only [finrank_range_fderiv_softmax A S o θ]
  rfl

/-- The same on one-hot inputs. -/
theorem funDimOneHotSoftmax_eq [DecidableEq T] [Fintype V] [DecidableEq V] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (o : dOut) (θ : Params A V dOut) :
    funDimOneHotSoftmax A S θ = funDimOneHot A S (θ.subLogit o) := by
  exact finrank_range_fderiv_softmax A S o θ (fun c : T → V => oneHot c)

/-- What holds for almost all weights of the network with one output less holds at `θ.subLogit o`
for almost all `θ`. -/
theorem ae_subLogit (A : Arch T d L) (o : dOut) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (μ' : Measure (Params A dIn {j : dOut // j ≠ o})) [μ'.IsAddHaarMeasure]
    {p : Params A dIn {j : dOut // j ≠ o} → Prop} (h : ∀ᵐ θ' ∂μ', p θ') :
    ∀ᵐ θ ∂μ, p (θ.subLogit o) := by
  -- the exceptional set lies in a measurable null set `N`
  rw [ae_iff] at h
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null h
  have hc : ∀ᵐ y ∂μ', y ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  -- its preimage under the onto linear map `subLogit o` is a null set
  have h1 := (ae_comp_linearMap_mem_iff (subLogitLin_smx A o) μ μ'
    (subLogitLin_surjective_smx A o) hN.compl).2 hc
  refine h1.mono fun θ hθ => ?_
  by_contra hn
  exact hθ (hsub hn)

/-- **The count with a softmax at the end:** `d` dimensions less than the number of parameters
allows, in addition to the `r` of the network with one output less. -/
theorem ae_funDimSoftmax (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (o : dOut) {r : ℕ}
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (μ' : Measure (Params A dIn {j : dOut // j ≠ o})) [μ'.IsAddHaarMeasure]
    (h : ∀ᵐ θ' ∂μ', funDim A S θ' + r = Module.finrank ℝ (Params A dIn {j : dOut // j ≠ o})) :
    ∀ᵐ θ ∂μ, funDimSoftmax A S θ + (Fintype.card d + r)
      = Module.finrank ℝ (Params A dIn dOut) := by
  filter_upwards [ae_subLogit A o μ μ' h] with θ hθ
  rw [funDimSoftmax_eq A S o θ, finrank_params_subLogit A o]
  omega

/-- The same on one-hot inputs. -/
theorem ae_funDimOneHotSoftmax [DecidableEq T] [Fintype V] [DecidableEq V] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (o : dOut) {r : ℕ} (μ : Measure (Params A V dOut))
    [μ.IsAddHaarMeasure] (μ' : Measure (Params A V {j : dOut // j ≠ o})) [μ'.IsAddHaarMeasure]
    (h : ∀ᵐ θ' ∂μ', funDimOneHot A S θ' + r = Module.finrank ℝ (Params A V {j : dOut // j ≠ o})) :
    ∀ᵐ θ ∂μ, funDimOneHotSoftmax A S θ + (Fintype.card d + r)
      = Module.finrank ℝ (Params A V dOut) := by
  filter_upwards [ae_subLogit A o μ μ' h] with θ hθ
  rw [funDimOneHotSoftmax_eq A S o θ, finrank_params_subLogit A o]
  omega

end Skips
