import HyperLatent.Main
import HyperLatent.Deployed.PaperForms
import SkipsLean.OneHot.Softmax

/-!
# A softmax at the end

Paper, Section 6 and Appendix F. With a softmax at the end, adding the same column to all columns of
the readout `D` changes nothing, so `d` more parameters are redundant. The companion paper shows for
its networks that these are all that the softmax costs, and its argument uses only the readout: the
softmax of a row is an injective function of the differences between its entries and one of them,
with a smooth left inverse. So it applies to every family of networks `y = H(E, m)(x) D`. If there
are at least `d + 1` outputs, the counts of Theorems 2, 4, 5 and 14 hold with a softmax at the end,
with `Params - d` in the place of `Params`.

* `readoutFam H`: the family `y = H(E, m)(x) D`; `softmaxFam H`: the same with a softmax at the end.
* `ae_funDimOf_softmaxFam`: the count with a softmax from the count with one output less.
* `funDim_softmax_residual`, `funDim_softmax_static`, `funDim_softmax_doublyStochastic`,
  `funDim_softmax_mhc`, `funDim_softmax_mhc_steps`, `funDim_softmax_mhc_end`,
  `funDim_softmax_mhc_deployed`: the networks of the paper.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  [DecidableEq dOut]

/-- **The networks that end with the readout:** the outputs are `H(E, m)(x) D`. -/
def readoutFam {Mid : Type} (H : Matrix dIn d ℝ × Mid → Matrix T dIn ℝ → Matrix T d ℝ)
    (θ : NetParams d dIn dOut Mid) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  H (θ.1, θ.2.1) x * θ.2.2

/-- **The same networks with a softmax at the end,** applied to every row of the outputs. -/
noncomputable def softmaxFam {Mid : Type}
    (H : Matrix dIn d ℝ × Mid → Matrix T dIn ℝ → Matrix T d ℝ)
    (θ : NetParams d dIn dOut Mid) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  Skips.softmaxRows (readoutFam H θ x)

/-! ### The softmax as a function of the differences with one output

The lemmas of this part are those of `SkipsLean/OneHot/Softmax.lean`, where they are private. -/

/-- The rank of the derivative does not change when a map `B` is composed with an onto linear map
`P` before it and with a differentiable map `G` that has a differentiable left inverse `H` after
it. The map `s` is a differentiable section of `P` through `θ`. Nothing is assumed on `B`: if it is
not differentiable, both derivatives are `0`. -/
private theorem finrank_range_fderiv_comp_so {E E' F F' : Type*}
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
private def subCol_so (o : dOut) (Z : Matrix T dOut ℝ) : Matrix T {j : dOut // j ≠ o} ℝ :=
  Matrix.of fun t j => Z t j - Z t o

/-- The softmax as a function of the differences with the column `o`, which gets the entry `0`. -/
private noncomputable def ofSub_so (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) :
    Matrix T dOut ℝ :=
  Matrix.of fun t j => Real.exp (if h : j ≠ o then Y t ⟨j, h⟩ else 0)
    / ∑ k, Real.exp (if h : k ≠ o then Y t ⟨k, h⟩ else 0)

/-- The logarithms of the ratios `p_j / p_o`: the left inverse of `ofSub_so`. -/
private noncomputable def logRatio_so (o : dOut) (p : Matrix T dOut ℝ) :
    Matrix T {j : dOut // j ≠ o} ℝ :=
  Matrix.of fun t j => Real.log (p t j) - Real.log (p t o)

omit [Fintype T] in
/-- The softmax depends only on the differences with the column `o`. -/
private theorem softmaxRows_eq_so (o : dOut) (Z : Matrix T dOut ℝ) :
    Skips.softmaxRows Z = ofSub_so o (subCol_so o Z) := by
  ext t j
  -- `exp (Z_j - Z_o) = exp Z_j / exp Z_o`, also for `j = o`
  have h : ∀ k, Real.exp (if h : k ≠ o then subCol_so o Z t ⟨k, h⟩ else 0)
      = Real.exp (Z t k) / Real.exp (Z t o) := by
    intro k
    rw [← Real.exp_sub]
    by_cases hk : k = o
    · subst hk; simp
    · simp [hk, subCol_so]
  simp only [Skips.softmaxRows, ofSub_so, Matrix.of_apply, h]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

omit [DecidableEq dOut] in
/-- The sum of the exponentials is positive. -/
private theorem sum_exp_pos_so (o : dOut) (f : dOut → ℝ) : 0 < ∑ k, Real.exp (f k) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨o, Finset.mem_univ o⟩

omit [Fintype T] in
/-- `logRatio_so` is a left inverse of `ofSub_so`. -/
private theorem logRatio_ofSub_so (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) :
    logRatio_so o (ofSub_so o Y) = Y := by
  ext t j
  have hS := (sum_exp_pos_so o fun k => if h : k ≠ o then Y t ⟨k, h⟩ else 0).ne'
  simp only [logRatio_so, ofSub_so, Matrix.of_apply]
  rw [Real.log_div (Real.exp_pos _).ne' hS, Real.log_div (Real.exp_pos _).ne' hS,
    Real.log_exp, Real.log_exp]
  simp [j.2]

omit [Fintype T] in
/-- The entries of `ofSub_so` are positive. -/
private theorem ofSub_pos_so (o : dOut) (Y : Matrix T {j : dOut // j ≠ o} ℝ) (t : T) (j : dOut) :
    0 < ofSub_so o Y t j :=
  div_pos (Real.exp_pos _) (sum_exp_pos_so o _)

/-- The softmax of a batch is a differentiable function of the differences. -/
private theorem differentiable_ofSub_so {ι : Type*} [Fintype ι] (o : dOut) :
    Differentiable ℝ (fun (Y : ι → Matrix T {j : dOut // j ≠ o} ℝ) i => ofSub_so o (Y i)) := by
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
  simp only [ofSub_so, Matrix.of_apply, div_eq_mul_inv]
  exact ((hc i t j).exp).fun_mul (hsum.fun_inv fun Y => (sum_exp_pos_so o _).ne')

/-- `logRatio_so` on a batch is differentiable at positive entries. -/
private theorem differentiableAt_logRatio_so {ι : Type*} [Fintype ι] (o : dOut)
    (p : ι → Matrix T dOut ℝ) (hp : ∀ i t j, 0 < p i t j) :
    DifferentiableAt ℝ (fun (q : ι → Matrix T dOut ℝ) i => logRatio_so o (q i)) p := by
  have hc : ∀ (i : ι) (t : T) (k : dOut), DifferentiableAt ℝ
      (fun q : ι → T → dOut → ℝ => q i t k) p := by
    intro i t k
    fun_prop
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun t =>
    differentiableAt_pi.2 fun j => ?_
  exact ((hc i t j).log (hp i t j).ne').fun_sub ((hc i t o).log (hp i t o).ne')

/-! ### One output less -/

/-- The weights with the readout `D_j - D_o`, `j ≠ o`, as a linear map of the weights. -/
private def subLogit_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid] (o : dOut) :
    NetParams d dIn dOut Mid →ₗ[ℝ] NetParams d dIn {j : dOut // j ≠ o} Mid where
  toFun θ := (θ.1, θ.2.1, Matrix.of fun i j => θ.2.2 i j - θ.2.2 i o)
  map_add' θ η := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext i j
    exact add_sub_add_comm (θ.2.2 i j) (η.2.2 i j) (θ.2.2 i o) (η.2.2 i o)
  map_smul' c θ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext i j
    exact (mul_sub c (θ.2.2 i j) (θ.2.2 i o)).symm

/-- The linear right inverse of `subLogit_so`: the column `o` of the readout is `0`. -/
private def addLogit_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid] (o : dOut) :
    NetParams d dIn {j : dOut // j ≠ o} Mid →ₗ[ℝ] NetParams d dIn dOut Mid where
  toFun ψ := (ψ.1, ψ.2.1, Matrix.of fun i j => if h : j ≠ o then ψ.2.2 i ⟨j, h⟩ else 0)
  map_add' θ η := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext i j
    show (if h : j ≠ o then θ.2.2 i ⟨j, h⟩ + η.2.2 i ⟨j, h⟩ else 0)
      = (if h : j ≠ o then θ.2.2 i ⟨j, h⟩ else 0) + (if h : j ≠ o then η.2.2 i ⟨j, h⟩ else 0)
    by_cases hj : j = o <;> simp [hj]
  map_smul' c θ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext i j
    show (if h : j ≠ o then c * θ.2.2 i ⟨j, h⟩ else 0)
      = c * (if h : j ≠ o then θ.2.2 i ⟨j, h⟩ else 0)
    by_cases hj : j = o <;> simp [hj]

/-- `addLogit_so` is a right inverse of `subLogit_so`. -/
private theorem subLogit_addLogit_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    (o : dOut) (ψ : NetParams d dIn {j : dOut // j ≠ o} Mid) :
    subLogit_so o (addLogit_so o ψ) = ψ := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext i j
  show (if h : (j : dOut) ≠ o then ψ.2.2 i ⟨j, h⟩ else 0)
    - (if h : o ≠ o then ψ.2.2 i ⟨o, h⟩ else 0) = ψ.2.2 i j
  simp [j.2]

omit [Fintype T] in
/-- The network with the softmax as a function of the network with one output less. -/
private theorem softmaxFam_eq_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    (H : Matrix dIn d ℝ × Mid → Matrix T dIn ℝ → Matrix T d ℝ) (o : dOut)
    (θ : NetParams d dIn dOut Mid) (x : Matrix T dIn ℝ) :
    softmaxFam H θ x = ofSub_so o (readoutFam H (subLogit_so o θ) x) := by
  -- the outputs with one output less are the differences of the outputs
  have h : readoutFam H (subLogit_so o θ) x = subCol_so o (readoutFam H θ x) := by
    ext t j
    show ∑ i, H (θ.1, θ.2.1) x t i * (θ.2.2 i j - θ.2.2 i o)
      = ∑ i, H (θ.1, θ.2.1) x t i * θ.2.2 i j - ∑ i, H (θ.1, θ.2.1) x t i * θ.2.2 i o
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h, ← softmaxRows_eq_so]
  rfl

/-- **The functional dimension with a softmax at the end** is that of the network with one output
less, at the weights with the readout `D_j - D_o`. -/
private theorem funDimOf_softmaxFam_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] (H : Matrix dIn d ℝ × Mid → Matrix T dIn ℝ → Matrix T d ℝ)
    (o : dOut) (θ : NetParams d dIn dOut Mid) :
    Skips.funDimOf (softmaxFam H) θ
      = Skips.funDimOf (readoutFam (dOut := {j : dOut // j ≠ o}) H) (subLogit_so o θ) := by
  -- the linear map and its right inverse, as continuous maps
  let P := LinearMap.toContinuousLinearMap (subLogit_so (d := d) (dIn := dIn) (Mid := Mid) o)
  let Q := LinearMap.toContinuousLinearMap (addLogit_so (d := d) (dIn := dIn) (Mid := Mid) o)
  have hPQ : ∀ ψ, P (Q ψ) = ψ := subLogit_addLogit_so o
  -- the two ranks agree on every batch
  have key : ∀ (m : ℕ) (X : Fin m → Matrix T dIn ℝ),
      Module.finrank ℝ (LinearMap.range (fderiv ℝ
        (fun (q : NetParams d dIn dOut Mid) (i : Fin m) => softmaxFam H q (X i)) θ).toLinearMap)
      = Module.finrank ℝ (LinearMap.range (fderiv ℝ
        (fun (q : NetParams d dIn {j : dOut // j ≠ o} Mid) (i : Fin m) => readoutFam H q (X i))
          (subLogit_so o θ)).toLinearMap) := by
    intro m X
    have hfun : (fun (q : NetParams d dIn dOut Mid) (i : Fin m) => softmaxFam H q (X i))
        = fun q i => ofSub_so o (readoutFam H (P q) (X i)) :=
      funext fun q => funext fun i => softmaxFam_eq_so H o q (X i)
    rw [hfun]
    exact finrank_range_fderiv_comp_so P (fun ψ => θ + (Q ψ - Q (P θ)))
      (fun (q : NetParams d dIn {j : dOut // j ≠ o} Mid) (i : Fin m) => readoutFam H q (X i))
      (fun Y i => ofSub_so o (Y i)) (fun p i => logRatio_so o (p i)) θ
      ((Q.differentiable.sub_const _).const_add _)
      (fun ψ => by rw [map_add, map_sub, hPQ, hPQ]; abel)
      (by simp only [sub_self, add_zero])
      (fun ψ => ⟨_, hPQ ψ⟩) (differentiable_ofSub_so o)
      (fun Y => differentiableAt_logRatio_so o _ fun i t j => ofSub_pos_so o (Y i) t j)
      (fun Y => funext fun i => logRatio_ofSub_so o (Y i))
  unfold Skips.funDimOf
  simp only [key]

/-- What holds for almost all weights of the network with one output less holds at
`subLogit_so o θ` for almost all `θ`. -/
private theorem ae_subLogit_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] (o : dOut) (μ : Measure (NetParams d dIn dOut Mid))
    [μ.IsAddHaarMeasure] {p : NetParams d dIn {j : dOut // j ≠ o} Mid → Prop}
    (h : ∀ (μ' : Measure (NetParams d dIn {j : dOut // j ≠ o} Mid)) [μ'.IsAddHaarMeasure],
      ∀ᵐ θ' ∂μ', p θ') : ∀ᵐ θ ∂μ, p (subLogit_so o θ) := by
  have : ProperSpace (NetParams d dIn dOut Mid) := FiniteDimensional.proper ℝ _
  have : ProperSpace (NetParams d dIn {j : dOut // j ≠ o} Mid) := FiniteDimensional.proper ℝ _
  -- the exceptional set lies in a measurable null set `N`
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h Measure.addHaar))
  -- its preimage under the onto linear map is a null set
  have h1 := (ae_comp_linearMap_mem_iff (subLogit_so o) μ Measure.addHaar
    (fun ψ => ⟨_, subLogit_addLogit_so o ψ⟩) hN.compl).2 (compl_mem_ae_iff.2 hN0)
  refine h1.mono fun θ hθ => ?_
  by_contra hn
  exact hθ (hsub hn)

omit [Fintype T] in
/-- The network with one output less has `d` parameters less. -/
private theorem finrank_subLogit_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] (o : dOut) : Module.finrank ℝ (NetParams d dIn dOut Mid)
      = Module.finrank ℝ (NetParams d dIn {j : dOut // j ≠ o} Mid) + Fintype.card d := by
  -- `dOut` has one element more than `{j // j ≠ o}`
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  show Module.finrank ℝ (Matrix dIn d ℝ × Mid × Matrix d dOut ℝ)
    = Module.finrank ℝ (Matrix dIn d ℝ × Mid × Matrix d {j : dOut // j ≠ o} ℝ) + Fintype.card d
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, hc]
  ring

/-- **The transfer of a value:** if `F` and `F'` are the networks `H(E, m)(x) D` with all outputs
and with one output less, and the functional dimension of `F'` plus `a` is `b` at almost all
weights, then the same holds for `F` with a softmax at the end. -/
private theorem ae_transfer_so {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] (H : Matrix dIn d ℝ × Mid → Matrix T dIn ℝ → Matrix T d ℝ)
    (o : dOut) {F : NetParams d dIn dOut Mid → Matrix T dIn ℝ → Matrix T dOut ℝ}
    {F' : NetParams d dIn {j : dOut // j ≠ o} Mid → Matrix T dIn ℝ
      → Matrix T {j : dOut // j ≠ o} ℝ}
    (hF : F = readoutFam H) (hF' : F' = readoutFam H) {a b : ℕ}
    (μ : Measure (NetParams d dIn dOut Mid)) [μ.IsAddHaarMeasure]
    (h : ∀ (μ' : Measure (NetParams d dIn {j : dOut // j ≠ o} Mid)) [μ'.IsAddHaarMeasure],
      ∀ᵐ θ' ∂μ', Skips.funDimOf F' θ' + a = b) :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) => Skips.softmaxRows (F θ x)) θ + a
      = b := by
  subst hF hF'
  refine (ae_subLogit_so o μ h).mono fun θ hθ => ?_
  have h1 : Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) => Skips.softmaxRows (readoutFam H θ x)) θ
      = Skips.funDimOf (readoutFam (dOut := {j : dOut // j ≠ o}) H) (subLogit_so o θ) :=
    funDimOf_softmaxFam_so H o θ
  rw [h1]
  exact hθ

/-- If there are more than `d` outputs, there is an output `o`, and at least `d` others. -/
private theorem exists_output_so (hOut : Fintype.card d < Fintype.card dOut) :
    ∃ o : dOut, Fintype.card d ≤ Fintype.card {j : dOut // j ≠ o} := by
  obtain ⟨o⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  exact ⟨o, by omega⟩

/-- **The count with a softmax at the end.** If the network with one output less has `r` redundant
parameters at almost all weights, the network with a softmax at the end has `d + r`. The maps `H`
are arbitrary. -/
theorem ae_funDimOf_softmaxFam {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] (H : Matrix dIn d ℝ × Mid → Matrix T dIn ℝ → Matrix T d ℝ)
    (o : dOut) {r : ℕ} (μ : Measure (NetParams d dIn dOut Mid)) [μ.IsAddHaarMeasure]
    (h : ∀ (μ' : Measure (NetParams d dIn {j : dOut // j ≠ o} Mid)) [μ'.IsAddHaarMeasure],
      ∀ᵐ θ' ∂μ', Skips.funDimOf (readoutFam (dOut := {j : dOut // j ≠ o}) H) θ' + r
        = Module.finrank ℝ (NetParams d dIn {j : dOut // j ≠ o} Mid)) :
    ∀ᵐ θ ∂μ, Skips.funDimOf (softmaxFam H) θ + (Fintype.card d + r)
      = Module.finrank ℝ (NetParams d dIn dOut Mid) := by
  refine (ae_transfer_so H o (F := readoutFam H) (F' := readoutFam H) rfl rfl μ h).mono
    fun θ hθ => ?_
  have h1 : Skips.funDimOf (softmaxFam H) θ + r
      = Module.finrank ℝ (NetParams d dIn {j : dOut // j ≠ o} Mid) := hθ
  rw [finrank_subLogit_so o, ← h1]
  ring

variable [DecidableEq T] [DecidableEq d] {n L : ℕ}

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The space of the middle parameters of mHC with gates at the end has finite dimension. -/
private theorem finiteDimensional_mid_so (κ : Fin L → LayerSpec T d) (n : ℕ) :
    FiniteDimensional ℝ ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) := by
  have h1 : FiniteDimensional ℝ (LayerWts κ × (Fin L → GateIn n d)) := inferInstance
  have h2 : FiniteDimensional ℝ (EndIn n d) := inferInstance
  exact Module.Finite.prod

/-- What the readout of the residual network reads, as a function of `E` and the layers `w`. -/
private noncomputable def residualRead_so (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (p : Matrix dIn d ℝ × LayerWts κ) (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  χ.map (Fin.last L) (residualHidden (lyr κ p.2) χ.map (x * p.1) (Fin.last L))

/-- What the readout of static hyper-connections reads, as a function of `E` and `(w, a, A, b)`. -/
private noncomputable def staticRead_so (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (n : ℕ)
    (p : Matrix dIn d ℝ × (LayerWts κ × StaticConn n L)) (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  χ.map (Fin.last L) (∑ i, streamHidden (lyr κ p.2.1) χ.map
    (fun ℓ _ => Connections.static (p.2.2.1 ℓ) (p.2.2.2.1 ℓ) (p.2.2.2.2 ℓ)) (x * p.1)
    (Fin.last L) i)

/-- The same for mixing matrices whose rows and columns add up to one. -/
private noncomputable def dsRead_so (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (n : ℕ)
    (p : Matrix dIn d ℝ × (LayerWts κ × DSConn n L)) (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  staticRead_so κ χ n (p.1, (p.2.1, dsToStatic p.2.2)) x

/-- What the readout of mHC with the mixing map `S` reads. -/
private noncomputable def mhcRead_so (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (p : Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d))) (x : Matrix T dIn ℝ) :
    Matrix T d ℝ :=
  χ.map (Fin.last L) (∑ i, mhcHidden S κ χ εg p.2 (x * p.1) (Fin.last L) i)

/-- What the readout of mHC with gates at the end reads. -/
private noncomputable def endRead_so (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (εe : ℝ)
    (p : Matrix dIn d ℝ × ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d))
    (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  χ.map (Fin.last L) (combine (endGate εe p.2.2 (mhcHidden S κ χ εg p.2.1 (x * p.1)
    (Fin.last L))) (mhcHidden S κ χ εg p.2.1 (x * p.1) (Fin.last L)))

omit [Fintype T] [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
/-- The residual network ends with the readout. -/
private theorem residualFam_eq_so (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) :
    residualFam (dIn := dIn) (dOut := dOut) κ χ = readoutFam (residualRead_so κ χ) := rfl

omit [Fintype T] [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
/-- The networks with static hyper-connections end with the readout. -/
private theorem staticFam_eq_so (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (n : ℕ) :
    staticFam (dIn := dIn) (dOut := dOut) κ χ n = readoutFam (staticRead_so κ χ n) := rfl

omit [Fintype T] [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
/-- So do those with mixing matrices whose rows and columns add up to one. -/
private theorem dsFam_eq_so (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (n : ℕ) :
    dsFam (dIn := dIn) (dOut := dOut) κ χ n = readoutFam (dsRead_so κ χ n) := rfl

omit [Fintype T] [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
/-- So does mHC. -/
private theorem mhcFam_eq_so (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) :
    mhcFam (dIn := dIn) (dOut := dOut) κ χ εg n = readoutFam (mhcRead_so sinkhorn κ χ εg) := rfl

omit [Fintype T] [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
/-- So does mHC with the mixing map `S`. -/
private theorem mhcFamWith_eq_so (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) :
    mhcFamWith (dIn := dIn) (dOut := dOut) S κ χ εg = readoutFam (mhcRead_so S κ χ εg) := rfl

omit [Fintype T] [Fintype dOut] [DecidableEq dOut] [DecidableEq T] [DecidableEq d] in
/-- So does mHC with gates at the end. -/
private theorem mhcEndFam_eq_so (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (εe : ℝ) :
    mhcEndFam (dIn := dIn) (dOut := dOut) S κ χ εg εe
      = readoutFam (endRead_so S κ χ εg εe) := rfl

/-- **Theorem 2 with a softmax at the end.** -/
theorem funDim_softmax_residual (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d < Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) =>
        Skips.softmaxRows (residualFam (fun ℓ => (κ ℓ).spec d) χ θ x)) θ
        + (Fintype.card d + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d)) := by
  obtain ⟨o, ho⟩ := exists_output_so hOut
  -- the network ends with the readout `D`
  have key := ae_transfer_so (residualRead_so _ χ) o
    (residualFam_eq_so _ χ) (residualFam_eq_so _ χ) μ
    fun μ' _ => functionalDimension_residual κ χ hχ hd hIn ho t hκ μ'
  -- one output less costs `d` parameters
  rw [finrank_subLogit_so o]
  filter_upwards [key] with θ hθ
  omega

/-- **Theorem 4 with a softmax at the end:** the number of parameters of the residual network with
the same layers minus `d`, `dim 𝔤` and the layer symmetries, plus `staticRise χ n`. -/
theorem funDim_softmax_static (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d < Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) =>
        Skips.softmaxRows (staticFam (fun ℓ => (κ ℓ).spec d) χ n θ x)) θ
        + (Fintype.card d + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
        + staticRise χ n := by
  obtain ⟨o, ho⟩ := exists_output_so hOut
  -- the network ends with the readout `D`
  have key := ae_transfer_so (staticRead_so _ χ n) o
    (staticFam_eq_so _ χ n) (staticFam_eq_so _ χ n) μ
    fun μ' _ => functionalDimension_static κ χ hχ hd hIn ho t hκ hn hL μ'
  -- one output less costs `d` parameters
  rw [finrank_subLogit_so o]
  filter_upwards [key] with θ hθ
  omega

/-- **The last sentence of Theorem 4 with a softmax at the end.** -/
theorem funDim_softmax_doublyStochastic (κ : Fin L → LayerKind T) (χ : HiddenNorm L)
    (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d < Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 0 < n)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × DSConn n L)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) =>
        Skips.softmaxRows (dsFam (fun ℓ => (κ ℓ).spec d) χ n θ x)) θ
        + (Fintype.card d + (χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
        + staticRise χ n := by
  obtain ⟨o, ho⟩ := exists_output_so hOut
  -- the network ends with the readout `D`
  have key := ae_transfer_so (dsRead_so _ χ n) o
    (dsFam_eq_so _ χ n) (dsFam_eq_so _ χ n) μ
    fun μ' _ => functionalDimension_doublyStochastic κ χ hχ hd hIn ho t hκ hn μ'
  -- one output less costs `d` parameters
  rw [finrank_subLogit_so o]
  filter_upwards [key] with θ hθ
  omega

/-- **Theorem 5 with a softmax at the end.** -/
theorem funDim_softmax_mhc (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d < Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) =>
        Skips.softmaxRows (mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n θ x)) θ
        + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + mhcRedundant n (Fintype.card d) L))
      = Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) := by
  obtain ⟨o, ho⟩ := exists_output_so hOut
  -- the network ends with the readout `D`
  have key := ae_transfer_so (mhcRead_so sinkhorn _ (.rms ε) εg) o
    (mhcFam_eq_so _ _ εg) (mhcFam_eq_so _ _ εg) μ
    fun μ' _ => functionalDimension_mhc κ hε hεg hd hIn ho t hκ hn hL μ'
  -- one output less costs `d` parameters
  rw [finrank_subLogit_so o]
  filter_upwards [key] with θ hθ
  omega

/-- **Theorem 14 with a softmax at the end,** finitely many Sinkhorn steps. -/
theorem funDim_softmax_mhc_steps (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d < Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) => Skips.softmaxRows
        (mhcFamWith (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ x)) θ
        + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + connRedundant n n (Fintype.card d) L))
      = Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) := by
  obtain ⟨o, ho⟩ := exists_output_so hOut
  -- the network ends with the readout `D`
  have key := ae_transfer_so (mhcRead_so (sinkhornIter K) _ (.rms ε) εg) o
    (mhcFamWith_eq_so _ _ _ εg) (mhcFamWith_eq_so _ _ _ εg) μ
    fun μ' _ => functionalDimension_mhc_steps κ hε hεg hd hIn ho t hκ hn hL hK μ'
  -- one output less costs `d` parameters
  rw [finrank_subLogit_so o]
  filter_upwards [key] with θ hθ
  omega

/-- **Theorem 14 with a softmax at the end,** gates at the end. -/
theorem funDim_softmax_mhc_end (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d < Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n)
    (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) => Skips.softmaxRows
        (mhcEndFam sinkhorn (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ x)) θ
        + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + (connRedundant (2 * n - 1) n (Fintype.card d) L + 1)))
      = Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)) := by
  obtain ⟨o, ho⟩ := exists_output_so hOut
  have := finiteDimensional_mid_so (fun ℓ => (κ ℓ).spec d) n
  -- the network ends with the readout `D`
  have key := ae_transfer_so (endRead_so sinkhorn _ (.rms ε) εg εe) o
    (mhcEndFam_eq_so _ _ _ εg εe) (mhcEndFam_eq_so _ _ _ εg εe) μ
    fun μ' _ => functionalDimension_mhc_end κ hε hεg hεe hd hIn ho t hκ hn hL μ'
  -- one output less costs `d` parameters
  rw [finrank_subLogit_so o]
  filter_upwards [key] with θ hθ
  omega

/-- **Theorem 14 with a softmax at the end,** finitely many Sinkhorn steps and gates at the end. -/
theorem funDim_softmax_mhc_deployed (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d < Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n)
    (hL : 1 ≤ L) {K : ℕ} (hK : 1 ≤ K)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix T dIn ℝ) => Skips.softmaxRows
        (mhcEndFam (sinkhornIter K) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ x)) θ
        + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
          + (connRedundant n n (Fintype.card d) L + 1)))
      = Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)) := by
  obtain ⟨o, ho⟩ := exists_output_so hOut
  have := finiteDimensional_mid_so (fun ℓ => (κ ℓ).spec d) n
  -- the network ends with the readout `D`
  have key := ae_transfer_so (endRead_so (sinkhornIter K) _ (.rms ε) εg εe) o
    (mhcEndFam_eq_so _ _ _ εg εe) (mhcEndFam_eq_so _ _ _ εg εe) μ
    fun μ' _ => functionalDimension_mhc_deployed κ hε hεg hεe hd hIn ho t hκ hn hL hK μ'
  -- one output less costs `d` parameters
  rw [finrank_subLogit_so o]
  filter_upwards [key] with θ hθ
  omega

end HyperLatent
