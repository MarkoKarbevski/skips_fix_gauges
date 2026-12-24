import SkipsLean.OneHot.Defs
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The upper bounds without skips on one-hot inputs, under pre-RMSNorm

Paper (extended abstract): the appendix on language models. With identity skips, and without
normalization, the contexts are inputs like any others, so the functional dimension on one-hot
inputs is at most that for real inputs (`funDimOneHot_le_funDim`). Without skips, under pre-RMSNorm,
the network reads the table only through the normalized words `n_v`.

* For `ε > 0` they lie in an open ball, and `n_v ↦ n_v G`, together with `G⁻¹` on the read of the
  first block, keeps all outputs for every `G` near `1`: the changes of basis at `h_0` have
  dimension `d²` in place of `d (d - 1) / 2`.
* For `ε = 0` they lie on the sphere `|n|² = d`. The norms of the `V` words do not matter, and the
  orthogonal matrices keep the sphere: dimension `V + d (d - 1) / 2`.
* For `ε = 0` and a small vocabulary more matrices `G` keep the norms of the `V` normalized words:
  these are `V` linear conditions on `G Gᵀ`. So the dimension at `h_0` is at least `d²` for every
  `V ≥ d`, which is more than `V + d (d - 1) / 2` for `V < d (d + 1) / 2`.

The networks have `L + 1` blocks: attention blocks with a position kernel and a position bias, in
any order with MLP blocks or gated blocks.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dOut] [Fintype V] [DecidableEq V]

omit [DecidableEq d] in
/-- The contexts are a batch of inputs. -/
theorem funDimOneHot_le_funDim (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut) :
    funDimOneHot A S θ ≤ funDim A S θ := by
  -- the outputs on the batch of all contexts are the outputs on all contexts, renumbered
  let e : ((T → V) → Matrix T dOut ℝ) ≃L[ℝ] (Fin (Fintype.card (T → V)) → Matrix T dOut ℝ) :=
    (LinearEquiv.funCongrLeft ℝ (Matrix T dOut ℝ)
      (Fintype.equivFin (T → V)).symm).toContinuousLinearEquiv
  have h1 : evalBatch A S (contextBatch T V) = e ∘ evalContexts (dOut := dOut) A S := rfl
  have h2 : fderiv ℝ (evalBatch A S (contextBatch T V)) θ
      = (e : ((T → V) → Matrix T dOut ℝ) →L[ℝ] _).comp (fderiv ℝ (evalContexts A S) θ) := by
    rw [h1]
    exact e.comp_fderiv
  -- so the two Jacobians have the same rank
  have h3 : funDimOneHot A S θ = jacobianRank A S (contextBatch T V) θ := by
    unfold funDimOneHot jacobianRank
    rw [h2]
    have h4 : LinearMap.range ((e : ((T → V) → Matrix T dOut ℝ) →L[ℝ] _).comp
          (fderiv ℝ (evalContexts A S) θ)).toLinearMap
        = (LinearMap.range (fderiv ℝ (evalContexts A S) θ).toLinearMap).map
          e.toLinearEquiv.toLinearMap := LinearMap.range_comp _ _
    rw [h4]
    exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm
  rw [h3]
  exact jacobianRank_le_funDim θ _

section Generic

variable {A : Arch T d L} {S : Fin L → Matrix d d ℝ}

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: a direction that is flat for all inputs is in the kernel of the derivative of the
outputs on all contexts. Where these outputs are not differentiable, Mathlib's derivative is `0`. -/
private theorem flat_le_ker_contexts_ubo (θ : Params A V dOut) :
    flat A S θ ≤ LinearMap.ker (fderiv ℝ (evalContexts A S) θ).toLinearMap := by
  intro η hη
  rw [LinearMap.mem_ker]
  show fderiv ℝ (evalContexts A S) θ η = 0
  by_cases h : DifferentiableAt ℝ (evalContexts A S) θ
  · -- the derivative is the tuple of the derivatives of the outputs on each context
    have h1 : fderiv ℝ (evalContexts A S) θ = ContinuousLinearMap.pi fun c : T → V =>
        fderiv ℝ (fun θ' : Params A V dOut => eval A S θ' (oneHot c)) θ :=
      fderiv_pi (differentiableAt_pi.1 h)
    rw [flat, Submodule.mem_iInf] at hη
    rw [h1]
    funext c
    exact LinearMap.mem_ker.1 (hη (oneHot c))
  · rw [fderiv_zero_of_not_differentiableAt h, _root_.zero_apply]

omit [DecidableEq d] in
/-- Helper (`mem_flat_of_hasDerivAt'` for contexts): the velocity at `θ` of a curve of weights
that keeps the outputs on all contexts is in the kernel of their derivative. -/
private theorem mem_ker_contexts_of_hasDerivAt_ubo (θ : Params A V dOut)
    (γ : ℝ → Params A V dOut) (η : Params A V dOut) (hγ : HasDerivAt γ η 0) (hγ0 : γ 0 = θ)
    (hconst : ∀ᶠ τ in nhds (0 : ℝ), evalContexts A S (γ τ) = evalContexts A S θ) :
    η ∈ LinearMap.ker (fderiv ℝ (evalContexts A S) θ).toLinearMap := by
  rw [LinearMap.mem_ker]
  show fderiv ℝ (evalContexts A S) θ η = 0
  by_cases h : DifferentiableAt ℝ (evalContexts A S) θ
  · -- the chain rule, and the outputs are constant along the curve
    have hl : HasFDerivAt (evalContexts A S) (fderiv ℝ (evalContexts A S) θ) (γ 0) := by
      rw [hγ0]
      exact h.hasFDerivAt
    have h1 := hl.comp_hasDerivAt (0 : ℝ) hγ
    have h2 : HasDerivAt (evalContexts A S ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (evalContexts A S θ)).congr_of_eventuallyEq hconst
    exact h1.unique h2
  · rw [fderiv_zero_of_not_differentiableAt h, _root_.zero_apply]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: a space of directions in the kernel bounds the functional dimension on contexts
(rank–nullity). -/
private theorem funDimOneHot_add_finrank_le_ubo (θ : Params A V dOut)
    (W : Submodule ℝ (Params A V dOut))
    (hW : W ≤ LinearMap.ker (fderiv ℝ (evalContexts A S) θ).toLinearMap) :
    funDimOneHot A S θ + Module.finrank ℝ W ≤ Module.finrank ℝ (Params A V dOut) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ (evalContexts A S) θ).toLinearMap
  have h1 := Submodule.finrank_mono hW
  unfold funDimOneHot
  omega

end Generic

/-! ### Moving the table and the read of the first block -/

section Table

variable {A : Arch T d (L + 1)}

/-- Helper: the weights `θ` with the table `E'` and with the matrix `M` in front of the read of the
first block. -/
private def tableMove_ubo (θ : Params A V dOut) (E' : Matrix V d ℝ) (M : Matrix d d ℝ) :
    Params A V dOut where
  E := E'
  read ℓ := (if ℓ = 0 then M else 1) * θ.read ℓ
  write := θ.write
  D := θ.D

/-- Helper: the direction that moves the table by `Ed` and the read of the first block by
`Md W_read`. -/
private def tableDir_ubo (θ : Params A V dOut) (Ed : Matrix V d ℝ) (Md : Matrix d d ℝ) :
    Params A V dOut where
  E := Ed
  read ℓ := (if ℓ = 0 then Md else 0) * θ.read ℓ
  write _ := 0
  D := 0

omit [Fintype T] [DecidableEq T] [Fintype dOut] in
/-- Helper: without skips the network reads the table only through the normalized words. If
`N(E' v) M = N(E v)` for every word `v`, then the table `E'`, with `M` in front of the read of the
first block, gives the same outputs on all contexts. -/
private theorem evalContexts_tableMove_ubo {ε : ℝ} (hA : A.χ = rmsNorm ε) (θ : Params A V dOut)
    (E' : Matrix V d ℝ) (M : Matrix d d ℝ)
    (hM : ∀ v, rmsRow ε (E' v) ᵥ* M = rmsRow ε (θ.E v)) :
    evalContexts A 0 (tableMove_ubo θ E' M) = evalContexts A 0 θ := by
  funext c
  -- the row `t` of `h_0` is the row `c t` of the table
  have hrow : ∀ (F : Matrix V d ℝ) (t : T), (oneHot c * F) t = F (c t) := by
    intro F t
    funext k
    simp [oneHot, Matrix.mul_apply]
  -- the hidden states after the first block agree
  have hh : ∀ ℓ : Fin (L + 1), hidden A 0 (tableMove_ubo θ E' M) (oneHot c) ℓ.succ
      = hidden A 0 θ (oneHot c) ℓ.succ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      -- the first block reads `N(h_0) M W_read = N(h_0) W_read`
      have h1 : A.χ (oneHot c * E') * M = A.χ (oneHot c * θ.E) := by
        rw [hA]
        ext t k
        have h2 : (rmsNorm ε (oneHot c * E') * M) t = rmsNorm ε (oneHot c * θ.E) t := by
          show rmsRow ε ((oneHot c * E') t) ᵥ* M = rmsRow ε ((oneHot c * θ.E) t)
          rw [hrow, hrow, hM]
        exact congrFun h2 k
      rw [hidden_succ, hidden_succ, Fin.castSucc_zero, hidden_zero, hidden_zero]
      show oneHot c * E' * 0 + A.f 0 (A.χ (oneHot c * E') *
          ((if (0 : Fin (L + 1)) = 0 then M else 1) * θ.read 0)) * θ.write 0
        = oneHot c * θ.E * 0 + A.f 0 (A.χ (oneHot c * θ.E) * θ.read 0) * θ.write 0
      rw [ite_eq_left rfl, ← Matrix.mul_assoc, h1, Matrix.mul_zero, Matrix.mul_zero]
    | succ ℓ ih =>
      -- the later blocks do not move
      rw [hidden_succ, hidden_succ, ← Fin.succ_castSucc, ih]
      show _ + A.f ℓ.succ (_ * ((if ℓ.succ = 0 then M else 1) * θ.read ℓ.succ)) * θ.write ℓ.succ
        = _
      rw [ite_eq_right (Fin.succ_ne_zero ℓ), Matrix.one_mul]
  -- hence the outputs agree
  have hl := hh (Fin.last L)
  rw [Fin.succ_last] at hl
  show A.χ (hidden A 0 (tableMove_ubo θ E' M) (oneHot c) (Fin.last (L + 1))) * θ.D
    = A.χ (hidden A 0 θ (oneHot c) (Fin.last (L + 1))) * θ.D
  rw [hl]

omit [Fintype T] [DecidableEq T] [DecidableEq V] in
/-- Helper: the velocity of a curve of the weights `tableMove_ubo θ (E' τ) (M τ)`. -/
private theorem hasDerivAt_tableMove_ubo (θ : Params A V dOut) {E' : ℝ → Matrix V d ℝ}
    {Ed : Matrix V d ℝ} {M : ℝ → Matrix d d ℝ} {Md : Matrix d d ℝ} (hE : HasDerivAt E' Ed 0)
    (hM : ∀ i j, HasDerivAt (fun τ => M τ i j) (Md i j) 0) :
    HasDerivAt (fun τ => tableMove_ubo θ (E' τ) (M τ)) (tableDir_ubo θ Ed Md) 0 := by
  have hprod : HasDerivAt
      (fun τ : ℝ => Params.linearEquivProd (tableMove_ubo θ (E' τ) (M τ)))
      (Params.linearEquivProd (tableDir_ubo θ Ed Md)) 0 := by
    refine HasDerivAt.prodMk hE (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_))
    · -- the read of the first block is `M(τ) W_read`, the others do not move
      refine hasDerivAt_pi.2 fun ℓ => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
      show HasDerivAt (fun τ => ((if ℓ = 0 then M τ else 1) * θ.read ℓ) i k)
        (((if ℓ = 0 then Md else 0) * θ.read ℓ) i k) 0
      by_cases hℓ : ℓ = 0
      · simp only [hℓ, ite_true, Matrix.mul_apply]
        exact HasDerivAt.fun_sum fun j _ => (hM i j).mul_const _
      · simp only [hℓ, ite_false, Matrix.zero_mul]
        exact hasDerivAt_const (0 : ℝ) _
    · exact hasDerivAt_const (0 : ℝ) θ.write
    · exact hasDerivAt_const (0 : ℝ) θ.D
  exact (LinearMap.toContinuousLinearMap
    (Params.linearEquivProd (A := A) (dIn := V)
      (dOut := dOut)).symm.toLinearMap).hasFDerivAt.comp_hasDerivAt 0 hprod

end Table

/-! ### RMSNorm of one row for `ε > 0` -/

section Row

omit [DecidableEq d] in
/-- Helper: for `ε > 0` the normalized rows lie in the open ball of radius `√d`. -/
private theorem rmsRow_mem_ball_ubo {ε : ℝ} (hε : 0 < ε) (e : d → ℝ) :
    (rmsRow ε e ⬝ᵥ rmsRow ε e) / (Fintype.card d : ℝ) < 1 := by
  have hq : 0 ≤ (e ⬝ᵥ e) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (e j)) (Nat.cast_nonneg _)
  have hs : 0 < (e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε := by linarith
  -- `|n|² / d = q / (q + ε)` with `q = |e|² / d`
  have h1 : (rmsRow ε e ⬝ᵥ rmsRow ε e) / (Fintype.card d : ℝ)
      = ((e ⬝ᵥ e) / (Fintype.card d : ℝ)) / ((e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε) := by
    unfold rmsRow
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hs.le]
    ring
  rw [h1, div_lt_one hs]
  linarith

omit [DecidableEq d] in
/-- Helper: `rmsInv ε` is a left inverse of `rmsRow ε`. -/
private theorem rmsInv_rmsRow_ubo {ε : ℝ} (hε : 0 < ε) (e : d → ℝ) :
    rmsInv ε (rmsRow ε e) = e := by
  have hq : 0 ≤ (e ⬝ᵥ e) / (Fintype.card d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (e j)) (Nat.cast_nonneg _)
  have hs : 0 < (e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε := by linarith
  have h1 : (rmsRow ε e ⬝ᵥ rmsRow ε e) / (Fintype.card d : ℝ)
      = ((e ⬝ᵥ e) / (Fintype.card d : ℝ)) / ((e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε) := by
    unfold rmsRow
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hs.le]
    ring
  -- `ε / (1 - q / (q + ε)) = q + ε`
  have h2 : ε / (1 - (rmsRow ε e ⬝ᵥ rmsRow ε e) / (Fintype.card d : ℝ))
      = (e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε := by
    rw [h1, one_sub_div hs.ne', add_sub_cancel_left, div_div_cancel₀ hε.ne']
  unfold rmsInv
  rw [h2]
  unfold rmsRow
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne', one_smul]

omit [DecidableEq d] in
/-- Helper: `rmsInv ε` is a right inverse of `rmsRow ε` on the open ball. -/
private theorem rmsRow_rmsInv_ubo {ε : ℝ} (hε : 0 < ε) {n : d → ℝ}
    (hn : (n ⬝ᵥ n) / (Fintype.card d : ℝ) < 1) : rmsRow ε (rmsInv ε n) = n := by
  have hs : 0 < 1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ) := by linarith
  have hr : 0 < ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ)) := div_pos hε hs
  -- `|e|² / d + ε = ε / (1 - |n|² / d)`
  have h1 : (rmsInv ε n ⬝ᵥ rmsInv ε n) / (Fintype.card d : ℝ) + ε
      = ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ)) := by
    have h2 : (rmsInv ε n ⬝ᵥ rmsInv ε n) / (Fintype.card d : ℝ)
        = ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ)) * ((n ⬝ᵥ n) / (Fintype.card d : ℝ)) := by
      unfold rmsInv
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt hr.le, mul_div_assoc]
    rw [h2]
    generalize (n ⬝ᵥ n) / (Fintype.card d : ℝ) = q at hs
    field_simp
    ring
  unfold rmsRow
  rw [h1]
  unfold rmsInv
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hr).ne', one_smul]

omit [DecidableEq d] in
/-- Helper: `rmsRow ε` is differentiable for `ε > 0`. -/
private theorem differentiable_rmsRow_ubo {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (rmsRow ε : (d → ℝ) → d → ℝ) := by
  refine differentiable_pi.2 fun i e => ?_
  have hq : Differentiable ℝ fun e : d → ℝ => (e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε := by
    simp only [dotProduct]
    fun_prop
  have hpos : 0 < (e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε := by
    have : 0 ≤ (e ⬝ᵥ e) / (Fintype.card d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (e j)) (Nat.cast_nonneg _)
    linarith
  show DifferentiableAt ℝ (fun e : d → ℝ =>
    (Real.sqrt ((e ⬝ᵥ e) / (Fintype.card d : ℝ) + ε))⁻¹ * e i) e
  exact (((hq e).sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').mul (by fun_prop)

omit [DecidableEq d] in
/-- Helper: `rmsInv ε` is differentiable on the open ball. -/
private theorem differentiableAt_rmsInv_ubo {ε : ℝ} (hε : 0 < ε) {n : d → ℝ}
    (hn : (n ⬝ᵥ n) / (Fintype.card d : ℝ) < 1) : DifferentiableAt ℝ (rmsInv ε) n := by
  refine differentiableAt_pi.2 fun i => ?_
  have hs : 0 < 1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ) := by linarith
  have hq : Differentiable ℝ fun n : d → ℝ => 1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ) := by
    simp only [dotProduct]
    fun_prop
  show DifferentiableAt ℝ (fun n : d → ℝ =>
    Real.sqrt (ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ))) * n i) n
  have h1 : DifferentiableAt ℝ
      (fun n : d → ℝ => ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ))) n := by
    simp only [div_eq_mul_inv ε]
    exact ((hq n).inv hs.ne').const_mul ε
  exact (h1.sqrt (div_pos hε hs).ne').mul (by fun_prop)

omit [DecidableEq d] in
/-- Helper: the derivative of `rmsInv ε` in the open ball is injective, since `rmsRow ε` is a left
inverse near the point. -/
private theorem fderiv_rmsInv_injective_ubo {ε : ℝ} (hε : 0 < ε) {n : d → ℝ}
    (hn : (n ⬝ᵥ n) / (Fintype.card d : ℝ) < 1) {y : d → ℝ}
    (hy : fderiv ℝ (rmsInv ε) n y = 0) : y = 0 := by
  -- the ball is open
  have hcont : Continuous fun n : d → ℝ => (n ⬝ᵥ n) / (Fintype.card d : ℝ) := by
    simp only [dotProduct]
    fun_prop
  have hev : (rmsRow ε ∘ rmsInv ε) =ᶠ[nhds n] id :=
    Filter.eventually_of_mem ((isOpen_lt hcont continuous_const).mem_nhds hn)
      fun m hm => rmsRow_rmsInv_ubo hε hm
  have h1 := ((differentiable_rmsRow_ubo hε (rmsInv ε n)).hasFDerivAt.comp n
    (differentiableAt_rmsInv_ubo hε hn).hasFDerivAt)
  have h2 : HasFDerivAt (rmsRow ε ∘ rmsInv ε) (ContinuousLinearMap.id ℝ (d → ℝ)) n :=
    (hasFDerivAt_id n).congr_of_eventuallyEq hev
  have h3 := DFunLike.congr_fun (h1.unique h2) y
  have h4 : fderiv ℝ (rmsRow ε) (rmsInv ε n) (fderiv ℝ (rmsInv ε) n y) = y := h3
  rw [hy, map_zero] at h4
  exact h4.symm

end Row

/-! ### Curves of weights that keep the outputs on all contexts -/

section Curves

-- As in Mathlib's `MatrixExponential.lean`: without this option the instances of the operator
-- norm (e.g. `CompleteSpace`) are not found.
set_option backward.isDefEq.respectTransparency false in
/-- Helper (copy of the private `hasDerivAt_exp_smul_apply` of `Dimension/UpperBoundRMSNorm.lean`):
the derivative at `τ = 0` of an entry of `exp (τ Y)` is the entry of `Y`. -/
private theorem hasDerivAt_exp_smul_apply_ubo (Y : Matrix d d ℝ) (i j : d) :
    HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • Y) i j) (Y i j) 0 := by
  let _ : NormedRing (Matrix d d ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0 h

/-- Helper: `exp (τ Y) exp (-τ Y) = 1`. -/
private theorem exp_smul_mul_exp_smul_neg_ubo (Y : Matrix d d ℝ) (τ : ℝ) :
    NormedSpace.exp (τ • Y) * NormedSpace.exp (τ • -Y) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).neg_right.smul_left τ).smul_right τ),
    smul_neg, add_neg_cancel, NormedSpace.exp_zero]

variable {A : Arch T d (L + 1)}

omit [Fintype T] [DecidableEq T] [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper: at the table of `θ` and `M = 1` the weights are `θ`. -/
private theorem tableMove_one_ubo (θ : Params A V dOut) : tableMove_ubo θ θ.E 1 = θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
  show (if ℓ = 0 then (1 : Matrix d d ℝ) else 1) * θ.read ℓ = θ.read ℓ
  rw [ite_self, Matrix.one_mul]

/-- Helper: the change of the table for `n_v ↦ n_v X`, where `n_v` is the normalized row `v`. -/
private noncomputable def tableChange_ubo (ε : ℝ) (E : Matrix V d ℝ) (X : Matrix d d ℝ) :
    Matrix V d ℝ :=
  Matrix.of fun v => fderiv ℝ (rmsInv ε) (rmsRow ε (E v)) (rmsRow ε (E v) ᵥ* X)

/-- Helper: **the change of basis `X` of the normalized words, for `ε > 0`:** the normalized rows
move by `n_v X` and the read of the first block by `-X W_read`. This keeps the outputs on all
contexts, for every `d × d` matrix `X`. -/
private theorem tableChange_mem_ker_ubo {ε : ℝ} (hε : 0 < ε) (hA : A.χ = rmsNorm ε)
    (θ : Params A V dOut) (X : Matrix d d ℝ) :
    tableDir_ubo θ (tableChange_ubo ε θ.E X) (-X)
      ∈ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
  -- the row `n_v exp (τ X)`
  have hn : ∀ v, HasDerivAt
      (fun τ : ℝ => rmsRow ε (θ.E v) ᵥ* NormedSpace.exp (τ • X)) (rmsRow ε (θ.E v) ᵥ* X) 0 := by
    intro v
    refine hasDerivAt_pi.2 fun k => ?_
    simp only [Matrix.vecMul, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_exp_smul_apply_ubo X j k).const_mul _
  have hn0 : ∀ v, rmsRow ε (θ.E v) ᵥ* NormedSpace.exp ((0 : ℝ) • X) = rmsRow ε (θ.E v) := by
    intro v
    rw [zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
  -- the table with the normalized rows `n_v exp (τ X)`
  have hE : HasDerivAt (fun τ : ℝ => (Matrix.of fun v =>
      rmsInv ε (rmsRow ε (θ.E v) ᵥ* NormedSpace.exp (τ • X)) : Matrix V d ℝ))
      (tableChange_ubo ε θ.E X) 0 := by
    refine hasDerivAt_pi.2 fun v => ?_
    have h1 := (differentiableAt_rmsInv_ubo hε (rmsRow_mem_ball_ubo hε (θ.E v))).hasFDerivAt
    exact h1.comp_hasDerivAt_of_eq (0 : ℝ) (hn v) (hn0 v).symm
  -- the read of the first block `exp (-τ X) W_read`
  have hM : ∀ i j, HasDerivAt (fun τ : ℝ => NormedSpace.exp (τ • -X) i j) ((-X) i j) 0 :=
    hasDerivAt_exp_smul_apply_ubo (-X)
  refine mem_ker_contexts_of_hasDerivAt_ubo θ _ _ (hasDerivAt_tableMove_ubo θ hE hM) ?_ ?_
  · -- at `τ = 0` the curve is at `θ`
    have h1 : (Matrix.of fun v => rmsInv ε (rmsRow ε (θ.E v) ᵥ* NormedSpace.exp ((0 : ℝ) • X)) :
        Matrix V d ℝ) = θ.E := by
      ext v k
      show rmsInv ε (rmsRow ε (θ.E v) ᵥ* NormedSpace.exp ((0 : ℝ) • X)) k = θ.E v k
      rw [hn0, rmsInv_rmsRow_ubo hε]
    show tableMove_ubo θ (Matrix.of fun v =>
      rmsInv ε (rmsRow ε (θ.E v) ᵥ* NormedSpace.exp ((0 : ℝ) • X)))
        (NormedSpace.exp ((0 : ℝ) • -X)) = θ
    rw [h1, zero_smul, NormedSpace.exp_zero, tableMove_one_ubo]
  · -- for small `τ` all rows `n_v exp (τ X)` are in the open ball
    have hcont : Continuous fun n : d → ℝ => (n ⬝ᵥ n) / (Fintype.card d : ℝ) := by
      simp only [dotProduct]
      fun_prop
    have hball : ∀ v, ∀ᶠ τ in nhds (0 : ℝ),
        (rmsRow ε (θ.E v) ᵥ* NormedSpace.exp (τ • X)
          ⬝ᵥ rmsRow ε (θ.E v) ᵥ* NormedSpace.exp (τ • X)) / (Fintype.card d : ℝ) < 1 := by
      intro v
      have h1 : ContinuousAt (fun τ : ℝ => (rmsRow ε (θ.E v) ᵥ* NormedSpace.exp (τ • X)
          ⬝ᵥ rmsRow ε (θ.E v) ᵥ* NormedSpace.exp (τ • X)) / (Fintype.card d : ℝ)) 0 :=
        hcont.continuousAt.comp (hn v).continuousAt
      refine h1.eventually_lt continuousAt_const ?_
      rw [hn0]
      exact rmsRow_mem_ball_ubo hε (θ.E v)
    filter_upwards [Filter.eventually_all.2 hball] with τ hτ
    refine evalContexts_tableMove_ubo hA θ _ _ fun v => ?_
    show rmsRow ε (rmsInv ε (rmsRow ε (θ.E v) ᵥ* NormedSpace.exp (τ • X)))
      ᵥ* NormedSpace.exp (τ • -X) = rmsRow ε (θ.E v)
    rw [rmsRow_rmsInv_ubo hε (hτ v), Matrix.vecMul_vecMul, exp_smul_mul_exp_smul_neg_ubo,
      Matrix.vecMul_one]

omit [DecidableEq d] in
/-- Helper (copy of the private `rmsRow_zero_smul` of `Basic/RMSNorm.lean`): `N_0` forgets a
positive scale on a row. -/
private theorem rmsRow_zero_smul_ubo {c : ℝ} (hc : 0 < c) (w : d → ℝ) :
    rmsRow 0 (c • w) = rmsRow 0 w := by
  unfold rmsRow
  have hs : Real.sqrt ((c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
    have : (c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Helper: **the norms of the words do not matter for `ε = 0`:** the direction that moves every row
`E v` of the table by `c_v E v` keeps the outputs on all contexts. -/
private theorem rowScale_mem_ker_ubo (hA : A.χ = rmsNorm 0) (θ : Params A V dOut) (c : V → ℝ) :
    tableDir_ubo θ (Matrix.of fun v => c v • θ.E v) 0
      ∈ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
  -- the table with the rows `(1 + τ c_v) E v`
  have hE : HasDerivAt (fun τ : ℝ => (Matrix.of fun v => (1 + τ * c v) • θ.E v : Matrix V d ℝ))
      (Matrix.of fun v => c v • θ.E v) 0 := by
    refine hasDerivAt_pi.2 fun v => hasDerivAt_pi.2 fun k => ?_
    show HasDerivAt (fun τ : ℝ => (1 + τ * c v) * θ.E v k) (c v * θ.E v k) 0
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const (c v)).const_add 1).mul_const (θ.E v k)
    simpa using h1
  have hM : ∀ i j, HasDerivAt (fun _ : ℝ => (1 : Matrix d d ℝ) i j) ((0 : Matrix d d ℝ) i j) 0 :=
    fun i j => hasDerivAt_const (0 : ℝ) _
  refine mem_ker_contexts_of_hasDerivAt_ubo θ _ _ (hasDerivAt_tableMove_ubo θ hE hM) ?_ ?_
  · -- at `τ = 0` the curve is at `θ`
    have h1 : (Matrix.of fun v => (1 + (0 : ℝ) * c v) • θ.E v : Matrix V d ℝ) = θ.E := by
      ext v k
      show (1 + (0 : ℝ) * c v) * θ.E v k = θ.E v k
      rw [zero_mul, add_zero, one_mul]
    show tableMove_ubo θ (Matrix.of fun v => (1 + (0 : ℝ) * c v) • θ.E v) 1 = θ
    rw [h1, tableMove_one_ubo]
  · -- for small `τ` all factors `1 + τ c_v` are positive
    have hpos : ∀ v, ∀ᶠ τ in nhds (0 : ℝ), 0 < 1 + τ * c v := by
      intro v
      have h1 : ContinuousAt (fun τ : ℝ => 1 + τ * c v) 0 := by fun_prop
      refine continuousAt_const.eventually_lt h1 ?_
      norm_num
    filter_upwards [Filter.eventually_all.2 hpos] with τ hτ
    refine evalContexts_tableMove_ubo hA θ _ _ fun v => ?_
    show rmsRow 0 ((1 + τ * c v) • θ.E v) ᵥ* (1 : Matrix d d ℝ) = rmsRow 0 (θ.E v)
    rw [Matrix.vecMul_one, rmsRow_zero_smul_ubo (hτ v)]

end Curves

/-! ### The two bounds for any symmetries inside the blocks -/

section Count

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper (copy of the private `cancel_left_of_rank_ibl` of `Symmetry/InsideBlocks.lean`): a matrix
of rank equal to its number of columns cancels on the left. -/
private theorem cancel_left_of_rank_ubo {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ} (h : M * X = M * Y) : X = Y := by
  -- `v ↦ M v` is injective: `rank M + dim ker M = card n`
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [Matrix.rank] at hM
    omega
  -- compare `X` and `Y` column by column
  ext i j
  have hcol : M.mulVecLin (fun l => X l j) = M.mulVecLin (fun l => Y l j) := by
    funext p
    have := congrFun (congrFun h p) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (hinj hcol) i

omit [Fintype T] [Fintype d] [DecidableEq T] [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper: `X + b 1 = 0` with antisymmetric `X` gives `X = 0` and `b = 0`: the diagonal of `X`
vanishes. -/
private theorem antisymm_add_smul_one_eq_zero_ubo [Nonempty d] {X : Matrix d d ℝ} (hX : Xᵀ = -X)
    {b : ℝ} (h : X + b • (1 : Matrix d d ℝ) = 0) : X = 0 ∧ b = 0 := by
  obtain ⟨k⟩ := ‹Nonempty d›
  have hk : X k k = 0 := by
    have := congrFun (congrFun hX k) k
    rw [transpose_apply, Matrix.neg_apply] at this
    linarith
  have h1 := congrFun (congrFun h k) k
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hk,
    zero_add, Matrix.zero_apply] at h1
  subst h1
  rw [zero_smul, add_zero] at h
  exact ⟨h, rfl⟩

variable {A : Arch T d (L + 1)} (θ : Params A V dOut)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- Helper (copy of the private `E_eq_zero_of_mem_span_ibl` of `Symmetry/InsideBlocks.lean`): the
directions spanned by symmetries inside the blocks do not move the table. -/
private theorem E_eq_zero_of_mem_span_ubo {v : Params A V dOut}
    (hv : v ∈ Submodule.span ℝ {η | InsideBlocks A θ η}) : v.E = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact InsideBlocks.E_eq_zero hx
  | zero => rfl
  | add x y _ _ hx hy => rw [Params.add_E, hx, hy, add_zero]
  | smul a x _ hx => rw [Params.smul_E, hx, smul_zero]

omit [Fintype T] [DecidableEq T] [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper (**Lemma B.1**, the later hidden states): let `cobDir θ Y + scaleDir θ β + v = 0` with
`Y_0 = 0` and `β_0 = 0`, where `v` lies in a space `W` of directions in which a direction whose read
of a block is `0` has the write of that block `0`. If `Y_ℓ + β_ℓ 1 = 0` gives `Y_ℓ = 0` and
`β_ℓ = 0`, and the writes have rank `d`, then `Y = 0`, `β = 0` and `v = 0`. -/
private theorem later_eq_zero_ubo (W : Submodule ℝ (Params A V dOut))
    (hrw : ∀ η ∈ W, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0)
    (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    {Y : Fin (L + 1 + 1) → Matrix d d ℝ} {β : Fin (L + 1 + 1) → ℝ}
    (hYβ : ∀ ℓ, Y ℓ + β ℓ • (1 : Matrix d d ℝ) = 0 → Y ℓ = 0 ∧ β ℓ = 0)
    (hY0 : Y 0 = 0) (hβ0 : β 0 = 0) {v : Params A V dOut} (hv : v ∈ W)
    (h : cobDir θ Y + scaleDir θ β + v = 0) : Y = 0 ∧ β = 0 ∧ v = 0 := by
  have key : ∀ k : Fin (L + 1 + 1), Y k = 0 ∧ β k = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => exact ⟨hY0, hβ0⟩
    | succ ℓ ih =>
      -- the read of block `ℓ`: with `Y_ℓ = 0` the read of `v` is `0`, hence its write
      have hr : -(Y ℓ.castSucc * θ.read ℓ) + 0 + v.read ℓ = 0 := congrArg (fun η => η.read ℓ) h
      rw [ih.1, Matrix.zero_mul, neg_zero, zero_add, zero_add] at hr
      have hvw := hrw v hv ℓ hr
      -- the write of block `ℓ`: `W (Y_{ℓ+1} + β_{ℓ+1} 1) = 0`, and `W` has rank `d`
      have hwr : θ.write ℓ * Y ℓ.succ + β ℓ.succ • θ.write ℓ + v.write ℓ = 0 :=
        congrArg (fun η => η.write ℓ) h
      rw [hvw, add_zero] at hwr
      refine hYβ _ (cancel_left_of_rank_ubo (θ.write ℓ) (hw ℓ) ?_)
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero]
      exact hwr
  have hY : Y = 0 := funext fun k => (key k).1
  have hβ : β = 0 := funext fun k => (key k).2
  refine ⟨hY, hβ, ?_⟩
  -- with `Y = 0` and `β = 0` the direction is `v`
  have h1 : cobDir θ Y + scaleDir θ β = 0 := by
    rw [hY, hβ]
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
    · show θ.E * 0 + (0 : ℝ) • θ.E = 0
      rw [Matrix.mul_zero, zero_smul, add_zero]
    · show -((0 : Matrix d d ℝ) * θ.read ℓ) + 0 = 0
      rw [Matrix.zero_mul, neg_zero, add_zero]
    · show θ.write ℓ * 0 + (0 : ℝ) • θ.write ℓ = 0
      rw [Matrix.mul_zero, zero_smul, add_zero]
    · show -((0 : Matrix d d ℝ) * θ.D) + 0 = 0
      rw [Matrix.zero_mul, neg_zero, add_zero]
  rwa [h1, zero_add] at h

/-- Helper: `X ↦ tableDir_ubo θ (tableChange_ubo ε θ.E X) (-X)` is linear. -/
private noncomputable def tableChangeLin_ubo (ε : ℝ) : Matrix d d ℝ →ₗ[ℝ] Params A V dOut where
  toFun X := tableDir_ubo θ (tableChange_ubo ε θ.E X) (-X)
  map_add' X X' := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => (add_zero 0).symm) (add_zero 0).symm
    · ext v k
      show fderiv ℝ (rmsInv ε) (rmsRow ε (θ.E v)) (rmsRow ε (θ.E v) ᵥ* (X + X')) k
        = fderiv ℝ (rmsInv ε) (rmsRow ε (θ.E v)) (rmsRow ε (θ.E v) ᵥ* X) k
          + fderiv ℝ (rmsInv ε) (rmsRow ε (θ.E v)) (rmsRow ε (θ.E v) ᵥ* X') k
      rw [Matrix.vecMul_add, map_add]
      rfl
    · show (if ℓ = 0 then -(X + X') else 0) * θ.read ℓ
        = (if ℓ = 0 then -X else 0) * θ.read ℓ + (if ℓ = 0 then -X' else 0) * θ.read ℓ
      by_cases hℓ : ℓ = 0
      · rw [ite_eq_left hℓ, ite_eq_left hℓ, ite_eq_left hℓ, neg_add, Matrix.add_mul]
      · rw [ite_eq_right hℓ, ite_eq_right hℓ, ite_eq_right hℓ, Matrix.zero_mul, add_zero]
  map_smul' c X := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => (smul_zero c).symm) (smul_zero c).symm
    · ext v k
      show fderiv ℝ (rmsInv ε) (rmsRow ε (θ.E v)) (rmsRow ε (θ.E v) ᵥ* (c • X)) k
        = c * fderiv ℝ (rmsInv ε) (rmsRow ε (θ.E v)) (rmsRow ε (θ.E v) ᵥ* X) k
      rw [Matrix.vecMul_smul, map_smul]
      rfl
    · show (if ℓ = 0 then -(c • X) else 0) * θ.read ℓ
        = c • ((if ℓ = 0 then -X else 0) * θ.read ℓ)
      by_cases hℓ : ℓ = 0
      · rw [ite_eq_left hℓ, ite_eq_left hℓ, ← smul_neg, Matrix.smul_mul]
      · rw [ite_eq_right hℓ, ite_eq_right hℓ, Matrix.zero_mul, smul_zero]

/-- Helper: `c ↦ tableDir_ubo θ (c_v E v) 0` is linear. -/
private def rowScaleLin_ubo : (V → ℝ) →ₗ[ℝ] Params A V dOut where
  toFun c := tableDir_ubo θ (Matrix.of fun v => c v • θ.E v) 0
  map_add' c c' := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => (add_zero 0).symm) (add_zero 0).symm
    · ext v k
      exact add_mul (c v) (c' v) (θ.E v k)
    · show (if ℓ = 0 then (0 : Matrix d d ℝ) else 0) * θ.read ℓ
        = (if ℓ = 0 then (0 : Matrix d d ℝ) else 0) * θ.read ℓ
          + (if ℓ = 0 then (0 : Matrix d d ℝ) else 0) * θ.read ℓ
      rw [ite_self, Matrix.zero_mul, add_zero]
  map_smul' a c := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => (smul_zero a).symm) (smul_zero a).symm
    · ext v k
      exact mul_assoc a (c v) (θ.E v k)
    · show (if ℓ = 0 then (0 : Matrix d d ℝ) else 0) * θ.read ℓ
        = a • ((if ℓ = 0 then (0 : Matrix d d ℝ) else 0) * θ.read ℓ)
      rw [ite_self, Matrix.zero_mul, smul_zero]

/-- Helper (copy of the private `scaleDirLin_rz` of `Dimension/UpperBoundRMSNormZero.lean`):
`β ↦ scaleDir θ β` is linear. -/
private noncomputable def scaleDirLin_ubo : (Fin (L + 1 + 1) → ℝ) →ₗ[ℝ] Params A V dOut where
  toFun := scaleDir θ
  map_add' β β' := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
      simp only [scaleDir, Params.add_E, Params.add_read, Params.add_write, Params.add_D,
        Pi.add_apply, add_smul, add_zero]
  map_smul' c β := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
      simp only [scaleDir, Params.smul_E, Params.smul_read, Params.smul_write, Params.smul_D,
        Pi.smul_apply, smul_eq_mul, mul_smul, smul_zero, RingHom.id_apply]

/-- Helper: a family at the later hidden states `h_1, …, h_{L+1}`, with `0` at `h_0`. -/
private def laterLin_ubo {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (ι : M →ₗ[ℝ] N) : (Fin (L + 1) → M) →ₗ[ℝ] (Fin (L + 1 + 1) → N) where
  toFun Y := Fin.cons 0 fun ℓ => ι (Y ℓ)
  map_add' Y Y' := by
    funext k
    refine Fin.cases ?_ (fun ℓ => ?_) k
    · exact (add_zero 0).symm
    · exact map_add ι (Y ℓ) (Y' ℓ)
  map_smul' c Y := by
    funext k
    refine Fin.cases ?_ (fun ℓ => ?_) k
    · exact (smul_zero c).symm
    · exact map_smul ι c (Y ℓ)

/-- **The bound for `ε > 0`,** for a space `W` of directions of symmetries inside the blocks:
`fd ≤ P − d² − (L + 1) d (d − 1) / 2 − dim W` on contexts, if the table and the writes have
rank `d`. -/
private theorem funDimOneHot_add_le_of_insideBlocks_ubo {ε : ℝ} (hε : 0 < ε)
    (hA : A.χ = rmsNorm ε) (W : Submodule ℝ (Params A V dOut))
    (hW : W ≤ Submodule.span ℝ {η | InsideBlocks A θ η})
    (hrw : ∀ η ∈ W, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d) :
    funDimOneHot A 0 θ + (Fintype.card d ^ 2
        + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + Module.finrank ℝ W)
      ≤ Module.finrank ℝ (Params A V dOut) := by
  -- the linear map `((X, Y), v) ↦` the change `X` of the words, the changes of basis `Y_ℓ` at the
  -- later hidden states, and `v`
  let Φ : (Matrix d d ℝ × (Fin (L + 1) → antisymmetric d)) × W →ₗ[ℝ] Params A V dOut :=
    ((tableChangeLin_ubo θ ε).coprod
      ((cobDirLin θ).comp (laterLin_ubo (antisymmetric d).subtype))).coprod W.subtype
  have hΦ : ∀ p, Φ p = tableDir_ubo θ (tableChange_ubo ε θ.E p.1.1) (-p.1.1)
      + cobDir θ (Fin.cons 0 fun ℓ => (p.1.2 ℓ : Matrix d d ℝ)) + p.2 := fun _ => rfl
  -- its directions keep the outputs on all contexts
  have hker : LinearMap.range Φ
      ≤ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    rw [hΦ]
    refine Submodule.add_mem _ (Submodule.add_mem _ (tableChange_mem_ker_ubo hε hA θ p.1.1)
      (flat_le_ker_contexts_ubo θ (cobDir_mem_flat_skipless_rmsNorm' θ ε hA _ fun k => ?_)))
      (flat_le_ker_contexts_ubo θ ((Submodule.span_le.2 fun _ hη => InsideBlocks.mem_flat hη 0)
        (hW p.2.2)))
    refine Fin.cases ?_ (fun ℓ => ?_) k
    · show (0 : Matrix d d ℝ)ᵀ = -0
      rw [Matrix.transpose_zero, neg_zero]
    · exact (p.1.2 ℓ).2
  -- it is injective
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun p hp => ?_
    obtain ⟨⟨X, Y⟩, v⟩ := p
    rw [hΦ] at hp
    dsimp only at hp
    -- the table: `Dn⁻¹ [n_v X] = 0`, so `n_v X = 0`, so `E v X = 0`
    have h0 : tableChange_ubo ε θ.E X + θ.E * (0 : Matrix d d ℝ) + (v : Params A V dOut).E = 0 :=
      congrArg Params.E hp
    rw [E_eq_zero_of_mem_span_ubo θ (hW v.2), Matrix.mul_zero, add_zero, add_zero] at h0
    have hEX : θ.E * X = θ.E * (0 : Matrix d d ℝ) := by
      rw [Matrix.mul_zero]
      ext u k
      have h1 : rmsRow ε (θ.E u) ᵥ* X = 0 :=
        fderiv_rmsInv_injective_ubo hε (rmsRow_mem_ball_ubo hε (θ.E u)) (congrFun h0 u)
      have hs : 0 < (θ.E u ⬝ᵥ θ.E u) / (Fintype.card d : ℝ) + ε := by
        have : 0 ≤ (θ.E u ⬝ᵥ θ.E u) / (Fintype.card d : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (θ.E u j)) (Nat.cast_nonneg _)
        linarith
      unfold rmsRow at h1
      rw [Matrix.smul_vecMul] at h1
      have h2 := (smul_eq_zero.1 h1).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hs).ne')
      exact congrFun h2 k
    -- the table has rank `d`, so `X = 0`
    obtain rfl : X = 0 := cancel_left_of_rank_ubo θ.E hE hEX
    -- the later hidden states and the directions inside the blocks
    have h1 : cobDir θ (Fin.cons 0 fun ℓ => (Y ℓ : Matrix d d ℝ)) + scaleDir θ 0
        + (v : Params A V dOut) = 0 := by
      have h2 : tableDir_ubo θ (tableChange_ubo ε θ.E (0 : Matrix d d ℝ)) (-0) = 0 :=
        map_zero (tableChangeLin_ubo θ ε)
      have h3 : scaleDir θ 0 = 0 := map_zero (scaleDirLin_ubo θ)
      rw [h2, zero_add] at hp
      rw [h3, add_zero]
      exact hp
    obtain ⟨h2, -, h3⟩ := later_eq_zero_ubo θ W hrw hw (β := 0)
      (fun ℓ h => by
        rw [Pi.zero_apply, zero_smul, add_zero] at h
        exact ⟨h, rfl⟩) rfl rfl v.2 h1
    have hY : Y = 0 := funext fun ℓ => Subtype.ext (congrFun h2 ℓ.succ)
    have hv : v = 0 := Subtype.ext h3
    rw [hY, hv]
    rfl
  -- the dimensions
  have hdim : Module.finrank ℝ ((Matrix d d ℝ × (Fin (L + 1) → antisymmetric d)) × W)
      = Fintype.card d ^ 2 + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
        + Module.finrank ℝ W := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
      Module.finrank_pi_fintype (R := ℝ) (ι := Fin (L + 1)) (M := fun _ => antisymmetric d),
      finrank_antisymmetric, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h := funDimOneHot_add_finrank_le_ubo θ _ hker
  rwa [LinearMap.finrank_range_of_inj hinj, hdim] at h

/-- **The bound for `ε = 0`,** for a space `W` of directions of symmetries inside the blocks:
`fd ≤ P − V − d (d − 1) / 2 − (L + 1) (d (d − 1) / 2 + 1) − dim W` on contexts, if the table and
the writes have rank `d` and no row of the table is `0`. -/
private theorem funDimOneHot_add_le_of_insideBlocks_zero_ubo [Nonempty d]
    (hA : A.χ = rmsNorm 0) (W : Submodule ℝ (Params A V dOut))
    (hW : W ≤ Submodule.span ℝ {η | InsideBlocks A θ η})
    (hrw : ∀ η ∈ W, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0)
    (hE : θ.E.rank = Fintype.card d) (hEv : ∀ v, θ.E v ≠ 0)
    (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d) :
    funDimOneHot A 0 θ + (Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
        + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + Module.finrank ℝ W)
      ≤ Module.finrank ℝ (Params A V dOut) := by
  -- the linear map `(((c, Y), β), v) ↦` the scales `c` of the words, the changes of basis `Y_ℓ` at
  -- all hidden states, the scales `β` of the later hidden states, and `v`
  let Φ : (((V → ℝ) × (Fin (L + 1 + 1) → antisymmetric d)) × (Fin (L + 1) → ℝ)) × W →ₗ[ℝ]
      Params A V dOut :=
    (((rowScaleLin_ubo θ).coprod
      ((cobDirLin θ).comp (LinearMap.compLeft (antisymmetric d).subtype (Fin (L + 1 + 1))))).coprod
        ((scaleDirLin_ubo θ).comp (laterLin_ubo LinearMap.id))).coprod W.subtype
  have hΦ : ∀ p, Φ p = tableDir_ubo θ (Matrix.of fun u => p.1.1.1 u • θ.E u) 0
      + cobDir θ (fun ℓ => (p.1.1.2 ℓ : Matrix d d ℝ))
      + scaleDir θ (Fin.cons 0 fun ℓ => p.1.2 ℓ) + p.2 := fun _ => rfl
  -- its directions keep the outputs on all contexts
  have hker : LinearMap.range Φ
      ≤ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    rw [hΦ]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (rowScale_mem_ker_ubo hA θ p.1.1.1)
      (flat_le_ker_contexts_ubo θ (cobDir_mem_flat_skipless_rmsNorm' θ 0 hA _
        fun ℓ => (p.1.1.2 ℓ).2)))
      (flat_le_ker_contexts_ubo θ (scaleDir_mem_flat_skipless_rmsNorm_zero θ hA _)))
      (flat_le_ker_contexts_ubo θ ((Submodule.span_le.2 fun _ hη => InsideBlocks.mem_flat hη 0)
        (hW p.2.2)))
  -- it is injective
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun p hp => ?_
    obtain ⟨⟨⟨c, Y⟩, β⟩, v⟩ := p
    rw [hΦ] at hp
    dsimp only at hp
    -- the table: `c_u E u + E u Y_0 = 0`
    have h0 : (Matrix.of fun u => c u • θ.E u) + θ.E * (Y 0 : Matrix d d ℝ)
        + (0 : ℝ) • θ.E + (v : Params A V dOut).E = 0 := congrArg Params.E hp
    rw [E_eq_zero_of_mem_span_ubo θ (hW v.2), zero_smul, add_zero, add_zero] at h0
    have hrow : ∀ u, c u • θ.E u + θ.E u ᵥ* (Y 0 : Matrix d d ℝ) = 0 := fun u => congrFun h0 u
    -- the product with `E u`: `E u Y_0 (E u)ᵀ = 0`, since `Y_0` is antisymmetric, so `c_u = 0`
    have hc : c = 0 := by
      funext u
      have hanti : (θ.E u ᵥ* (Y 0 : Matrix d d ℝ)) ⬝ᵥ θ.E u = 0 := by
        have h1 : (θ.E u ᵥ* (Y 0 : Matrix d d ℝ)) ⬝ᵥ θ.E u
            = -((θ.E u ᵥ* (Y 0 : Matrix d d ℝ)) ⬝ᵥ θ.E u) := by
          have hY0 : (Y 0 : Matrix d d ℝ)ᵀ = -(Y 0 : Matrix d d ℝ) := (Y 0).2
          calc (θ.E u ᵥ* (Y 0 : Matrix d d ℝ)) ⬝ᵥ θ.E u
              = θ.E u ⬝ᵥ ((Y 0 : Matrix d d ℝ) *ᵥ θ.E u) := (Matrix.dotProduct_mulVec _ _ _).symm
            _ = θ.E u ⬝ᵥ (θ.E u ᵥ* (Y 0 : Matrix d d ℝ)ᵀ) := by rw [Matrix.vecMul_transpose]
            _ = -((θ.E u ᵥ* (Y 0 : Matrix d d ℝ)) ⬝ᵥ θ.E u) := by
              rw [hY0, Matrix.vecMul_neg, dotProduct_neg, dotProduct_comm]
        linarith
      have h2 := congrArg (fun y => y ⬝ᵥ θ.E u) (hrow u)
      simp only [add_dotProduct, smul_dotProduct, hanti, add_zero, zero_dotProduct,
        smul_eq_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_right fun h3 => hEv u (dotProduct_self_eq_zero.1 h3)
    subst hc
    -- then `E Y_0 = 0`, and the table has rank `d`
    have hY0 : (Y 0 : Matrix d d ℝ) = 0 := by
      refine cancel_left_of_rank_ubo θ.E hE ?_
      rw [Matrix.mul_zero]
      ext u k
      have h1 := hrow u
      rw [Pi.zero_apply, zero_smul, zero_add] at h1
      exact congrFun h1 k
    -- the later hidden states and the directions inside the blocks
    have h1 : cobDir θ (fun ℓ => (Y ℓ : Matrix d d ℝ))
        + scaleDir θ (Fin.cons 0 fun ℓ => β ℓ) + (v : Params A V dOut) = 0 := by
      have h2 : tableDir_ubo θ (Matrix.of fun u => (0 : V → ℝ) u • θ.E u) 0 = 0 :=
        map_zero (rowScaleLin_ubo θ)
      rw [h2, zero_add] at hp
      exact hp
    obtain ⟨h2, h3, h4⟩ := later_eq_zero_ubo θ W hrw hw
      (fun ℓ h => antisymm_add_smul_one_eq_zero_ubo (Y ℓ).2 h) hY0 rfl v.2 h1
    have hY : Y = 0 := funext fun ℓ => Subtype.ext (congrFun h2 ℓ)
    have hβ : β = 0 := funext fun ℓ => congrFun h3 ℓ.succ
    have hv : v = 0 := Subtype.ext h4
    rw [hY, hβ, hv]
    rfl
  -- the dimensions
  have hdim : Module.finrank ℝ
      ((((V → ℝ) × (Fin (L + 1 + 1) → antisymmetric d)) × (Fin (L + 1) → ℝ)) × W)
      = Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
        + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + Module.finrank ℝ W := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi_fintype (R := ℝ) (ι := Fin (L + 1 + 1)) (M := fun _ => antisymmetric d),
      finrank_antisymmetric, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
    ring
  have h := funDimOneHot_add_finrank_le_ubo θ _ hker
  rwa [LinearMap.finrank_range_of_inj hinj, hdim] at h

end Count

/-! ### Almost all weights -/

section AlmostAll

variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
variable (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- Helper: at almost all weights no row of the table is `0`. -/
private theorem ae_row_ne_zero_ubo [Nonempty d] {A : Arch T d L} (μ : Measure (Params A V dOut))
    [μ.IsAddHaarMeasure] : ∀ᵐ θ ∂μ, ∀ v, θ.E v ≠ 0 := by
  obtain ⟨k⟩ := ‹Nonempty d›
  refine ae_all_iff.2 fun v => ?_
  -- the entry `(v, k)` of the table is a linear function of the weights that is not `0`
  let l : Params A V dOut →ₗ[ℝ] ℝ :=
    { toFun := fun θ => θ.E v k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hne : ∃ θ, l θ ≠ 0 := ⟨⟨fun _ _ => 1, 0, 0, 0⟩, one_ne_zero⟩
  filter_upwards [ae_ne_zero_of_analytic μ (analyticOnNhd_linear l) hne] with θ hθ h0
  exact hθ (congrFun h0 k)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- Helper (copy of the private `analyticOnNhd_det_ubt`): the determinant of a square matrix
that depends linearly on the parameters is an analytic function of the parameters. -/
private theorem analyticOnNhd_det_ubo {A : Arch T d L} {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Params A V dOut →ₗ[ℝ] Matrix n n ℝ) :
    AnalyticOnNhd ℝ (fun θ => (Φ θ).det) Set.univ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ fun i _ =>
      analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp Φ))

/-- Helper (the private `exists_submatrix_eq_one_uba`): a matrix whose submatrix on the rows `r`
and the columns `c` (both injective) is the identity. -/
private theorem exists_submatrix_eq_one_ubo {m p n : Type*} [DecidableEq n] {r : n → m}
    (hr : Function.Injective r) {c : n → p} (hc : Function.Injective c) :
    ∃ M : Matrix m p ℝ, M.submatrix r c = 1 := by
  classical
  refine ⟨Matrix.of fun a b => if ∃ x, r x = a ∧ c x = b then 1 else 0, ?_⟩
  ext x y
  simp [Matrix.one_apply, hr.eq_iff, hc.eq_iff]

omit [Fintype T] [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- Helper (the private `ae_rank_read_cols_uba`): at generic parameters, `n ≤ d` distinct columns
`c` of the read of block `ℓ` form a matrix of rank `n`. -/
private theorem ae_rank_read_cols_ubo {A : Arch T d L} (μ : Measure (Params A V dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) {n : Type*} [Fintype n] [DecidableEq n] {c : n → A.r ℓ}
    (hc : Function.Injective c) (hn : Fintype.card n ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, ((θ.read ℓ).submatrix id c).rank = Fintype.card n := by
  -- `n` rows `ρ`, and the square submatrix of the read on the rows `ρ` and the columns `c`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨M, hM⟩ := exists_submatrix_eq_one_ubo ρ.injective hc
  let Φ : Params A V dOut →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun θ => ((θ.read ℓ).submatrix id c).submatrix ρ id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- it is the identity at the parameter whose read `ℓ` is `M`, so its determinant is not
  -- identically zero, and it is nonzero almost everywhere
  have hne : ∃ θ, (Φ θ).det ≠ 0 := by
    refine ⟨⟨0, Pi.single ℓ M, 0, 0⟩, ?_⟩
    show ((Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ M ℓ).submatrix ρ c).det ≠ 0
    rw [Pi.single_eq_same, hM, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [ae_ne_zero_of_analytic μ (analyticOnNhd_det_ubo Φ) hne] with θ hθ
  -- an invertible `n × n` submatrix gives rank `≥ n`, and the rank is at most the width `n`
  have h1 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank = Fintype.card n :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hθ))
  have h2 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank
      ≤ ((θ.read ℓ).submatrix id c).rank :=
    Matrix.rank_submatrix_le _ ρ id
  have h3 := Matrix.rank_le_card_width ((θ.read ℓ).submatrix id c)
  omega

omit [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- Helper (`ae_rank_QV_ubt` of `Dimension/UpperBoundTransformer.lean`, with a position kernel):
at generic parameters the query matrix and the value matrix of every head of the first part have
rank `d_h`, when `d_h ≤ d`. The read of the first part is made of columns of the read of the
sum. -/
private theorem ae_rank_QV_ubo {B : Arch T d L} {χ : Matrix T d ℝ → Matrix T d ℝ}
    (μ : Measure
      (Params ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).sum B) V dOut))
    [μ.IsAddHaarMeasure] (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, (∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ)) ∧
      ∀ ℓ (i : H ℓ),
        ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
          = Fintype.card (dh ℓ) := by
  classical
  -- finitely many conditions, two for each head of each block
  refine (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_).and
    (ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_)
  · exact ae_rank_read_cols_ubo μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inl k))
      (fun _ _ h => Sum.inl_injective (Prod.mk.inj (Sum.inl_injective h)).2) (hdh ℓ)
  · exact ae_rank_read_cols_ubo μ ℓ (c := fun k : dh ℓ => Sum.inl (i, Sum.inr (Sum.inr k)))
      (fun _ _ h => Sum.inr_injective (Sum.inr_injective (Prod.mk.inj (Sum.inl_injective h)).2))
      (hdh ℓ)

omit [DecidableEq T] [DecidableEq d] [DecidableEq V] in
/-- Helper: `attnPos_part` for the first part `θ.sumFst` of the parameters of a sum, with the
rank conditions read on `θ.sumFst` (it is applied at `θ.sumFst.ofPos`, whose `toPos` is
`θ.sumFst`, and whose reads are those of `θ.sumFst`). -/
private theorem attnPos_part_sum_ubo {B : Arch T d L} {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).sum B) V dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    ∃ V : Submodule ℝ (Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) V dOut),
      V ≤ Submodule.span ℝ
        {η | InsideBlocks (Arch.attentionPos sees χ H dh K b) θ.sumFst η} ∧
      (∀ η ∈ V, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0) ∧
      Module.finrank ℝ V
        = ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- the reads of `θ.sumFst.ofPos` are those of `θ.sumFst`
  have h := attnPos_part K b R hcomm (Params.ofPos (K := K) (b := b) θ.sumFst)
    (fun ℓ i => by rw [Params.ofPos_read]; exact hQ ℓ i)
    (fun ℓ i => by rw [Params.ofPos_read]; exact hV ℓ i)
  -- and `θ.sumFst.ofPos` read with the kernel is `θ.sumFst`
  rwa [Params.toPos_ofPos] at h

end AlmostAll

variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ : ℝ → ℝ} {ε : ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
variable (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)

/-- **`ε > 0`,** attention blocks and MLP blocks. -/
theorem ae_funDimOneHot_add_le_skipless_attentionPosMlp_rmsNorm (hε : 0 < ε)
    (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V
      dOut)) [μ.IsAddHaarMeasure] (hdV : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + (Fintype.card d ^ 2 + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b).w ℓ) := by
    intro ℓ
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hW ℓ
  filter_upwards [ae_rank_E_write μ hdV hw, ae_rank_QV_ubo K b μ hdh] with θ h1 h2
  -- `V_A`: the changes of basis inside the heads; the MLP part has none
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_ubo K b R hcomm θ h2.1 h2.2
  have hrwB : ∀ η ∈ (⊥ : Submodule ℝ (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm ε) hid)
      V dOut)), ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0 := fun η hη _ _ => by
    rw [(Submodule.mem_bot ℝ).1 hη]; rfl
  have h := funDimOneHot_add_le_of_insideBlocks_ubo θ hε rfl _
    (sup_le_span_ibl θ VA ⊥ hVA bot_le) (write_eq_zero_of_read_ibl VA ⊥ hrwA hrwB) h1.1 h1.2
  rwa [finrank_sup_ibl θ VA ⊥ hVA, hdimA, finrank_bot, add_zero] at h

/-- **`ε > 0`,** attention blocks and gated blocks. -/
theorem ae_funDimOneHot_add_le_skipless_attentionPosGated_rmsNorm (hε : 0 < ε)
    (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] (hdV : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + (Fintype.card d ^ 2 + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b).w ℓ) := by
    intro ℓ
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hW ℓ
  filter_upwards [ae_rank_E_write μ hdV hw, ae_rank_QV_ubo K b μ hdh,
    ae_value_ne_zero_ubt μ] with θ h1 h2 h3
  -- `V_A`: the changes of basis inside the heads; `V_B`: the rescalings of the values
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_ubo K b R hcomm θ h2.1 h2.2
  obtain ⟨VB, hVB, hrwB, hdimB⟩ := gated_part_ubt θ.sumSnd h3
  have h := funDimOneHot_add_le_of_insideBlocks_ubo θ hε rfl _
    (sup_le_span_ibl θ VA VB hVA hVB) (write_eq_zero_of_read_ibl VA VB hrwA hrwB) h1.1 h1.2
  rwa [finrank_sup_ibl θ VA VB hVA, hdimA, hdimB] at h

/-- **`ε = 0`,** attention blocks and MLP blocks. -/
theorem ae_funDimOneHot_add_le_skipless_attentionPosMlp_rmsNorm_zero
    (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V
      dOut)) [μ.IsAddHaarMeasure] (hdV : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
          + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b).w ℓ) := by
    intro ℓ
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hW ℓ
  filter_upwards [ae_rank_E_write μ hdV hw, ae_rank_QV_ubo K b μ hdh,
    ae_row_ne_zero_ubo μ] with θ h1 h2 h4
  -- `V_A`: the changes of basis inside the heads; the MLP part has none
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_ubo K b R hcomm θ h2.1 h2.2
  have hrwB : ∀ η ∈ (⊥ : Submodule ℝ (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid)
      V dOut)), ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0 := fun η hη _ _ => by
    rw [(Submodule.mem_bot ℝ).1 hη]; rfl
  have h := funDimOneHot_add_le_of_insideBlocks_zero_ubo θ rfl _
    (sup_le_span_ibl θ VA ⊥ hVA bot_le) (write_eq_zero_of_read_ibl VA ⊥ hrwA hrwB) h1.1 h4 h1.2
  rwa [finrank_sup_ibl θ VA ⊥ hVA, hdimA, finrank_bot, add_zero] at h

/-- **`ε = 0`,** attention blocks and gated blocks. -/
theorem ae_funDimOneHot_add_le_skipless_attentionPosGated_rmsNorm_zero
    (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] (hdV : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
          + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b).w ℓ) := by
    intro ℓ
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hW ℓ
  filter_upwards [ae_rank_E_write μ hdV hw, ae_rank_QV_ubo K b μ hdh,
    ae_value_ne_zero_ubt μ, ae_row_ne_zero_ubo μ] with θ h1 h2 h3 h4
  -- `V_A`: the changes of basis inside the heads; `V_B`: the rescalings of the values
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_ubo K b R hcomm θ h2.1 h2.2
  obtain ⟨VB, hVB, hrwB, hdimB⟩ := gated_part_ubt θ.sumSnd h3
  have h := funDimOneHot_add_le_of_insideBlocks_zero_ubo θ rfl _
    (sup_le_span_ibl θ VA VB hVA hVB) (write_eq_zero_of_read_ibl VA VB hrwA hrwB) h1.1 h4 h1.2
  rwa [finrank_sup_ibl θ VA VB hVA, hdimA, hdimB] at h

/-! ### All matrices that keep the lengths of the words to first order -/

section Small

/-- Helper: the product of `U diag(f) Uᵀ` and `U diag(g) Uᵀ` for `Uᵀ U = 1`. -/
private theorem conj_diagonal_mul_ubs {U : Matrix d d ℝ} (hU : Uᵀ * U = 1) (f g : d → ℝ) :
    U * diagonal f * Uᵀ * (U * diagonal g * Uᵀ) = U * diagonal (fun k => f k * g k) * Uᵀ := by
  calc U * diagonal f * Uᵀ * (U * diagonal g * Uᵀ)
      = U * diagonal f * (Uᵀ * U) * diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun k => f k * g k) * Uᵀ := by
      rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

/-- Helper: the derivative of an entry of `U diag(f(τ)) Uᵀ`. -/
private theorem hasDerivAt_conj_diagonal_ubs (U : Matrix d d ℝ) {f : ℝ → d → ℝ} {f' : d → ℝ}
    (hf : ∀ k, HasDerivAt (fun τ => f τ k) (f' k) 0) (i j : d) :
    HasDerivAt (fun τ => (U * diagonal (f τ) * Uᵀ) i j) ((U * diagonal f' * Uᵀ) i j) 0 := by
  have h : ∀ g : d → ℝ, (U * diagonal g * Uᵀ) i j = ∑ k, U i k * g k * U j k := fun g => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [h]
  exact HasDerivAt.fun_sum fun k _ => ((hf k).const_mul _).mul_const _

/-- Helper: for a symmetric matrix `S` there are curves `G(τ)` and `H(τ) = G(τ)⁻¹` through `1` with
the velocities `S` and `-S` and with `G(τ) G(τ)ᵀ = 1 + 2 τ S`. -/
private theorem exists_sqrt_curve_ubs {S : Matrix d d ℝ} (hS : Sᵀ = S) :
    ∃ G H : ℝ → Matrix d d ℝ, G 0 = 1 ∧ H 0 = 1 ∧
      (∀ i j, HasDerivAt (fun τ => G τ i j) (S i j) 0) ∧
      (∀ i j, HasDerivAt (fun τ => H τ i j) ((-S) i j) 0) ∧
      ∀ᶠ τ in nhds (0 : ℝ), G τ * H τ = 1 ∧ G τ * (G τ)ᵀ = 1 + (2 * τ) • S := by
  -- the spectral theorem: `S = U diag(a) Uᵀ` with an orthogonal matrix `U`
  obtain ⟨U, a, hU, hU', hSU⟩ : ∃ (U : Matrix d d ℝ) (a : d → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      S = U * diagonal a * Uᵀ := by
    have hH : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS
    have hmem := hH.eigenvectorUnitary.2
    refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
    · exact (Matrix.mem_orthogonalGroup_iff' d ℝ).1 hmem
    · exact (Matrix.mem_orthogonalGroup_iff d ℝ).1 hmem
    · have h := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      exact h
  -- `G(τ) = U diag(√(1 + 2 τ a)) Uᵀ`
  have hg : ∀ k, HasDerivAt (fun τ : ℝ => Real.sqrt (1 + 2 * τ * a k)) (a k) 0 := by
    intro k
    have h1 : HasDerivAt (fun τ : ℝ => 1 + 2 * τ * a k) (2 * a k) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (a k)).const_add 1)
      simpa using h
    have h2 := h1.sqrt (by norm_num)
    refine h2.congr_deriv ?_
    rw [mul_zero, zero_mul, add_zero, Real.sqrt_one]
    ring
  have hg0 : ∀ k, Real.sqrt (1 + 2 * (0 : ℝ) * a k) = 1 := fun k => by
    rw [mul_zero, zero_mul, add_zero, Real.sqrt_one]
  have hginv : ∀ k, HasDerivAt (fun τ : ℝ => (Real.sqrt (1 + 2 * τ * a k))⁻¹) (-a k) 0 := by
    intro k
    have h := (hg k).fun_inv (by rw [hg0 k]; exact one_ne_zero)
    refine h.congr_deriv ?_
    rw [hg0 k, one_pow, div_one]
  refine ⟨fun τ => U * diagonal (fun k => Real.sqrt (1 + 2 * τ * a k)) * Uᵀ,
    fun τ => U * diagonal (fun k => (Real.sqrt (1 + 2 * τ * a k))⁻¹) * Uᵀ, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hg0]
    rw [Matrix.diagonal_one, Matrix.mul_one, hU']
  · simp only [hg0, inv_one]
    rw [Matrix.diagonal_one, Matrix.mul_one, hU']
  · rw [hSU]
    exact hasDerivAt_conj_diagonal_ubs U hg
  · have h : -S = U * diagonal (fun k => -a k) * Uᵀ := by
      rw [hSU, ← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
    rw [h]
    exact hasDerivAt_conj_diagonal_ubs U hginv
  · -- for small `τ` all numbers `1 + 2 τ a_k` are positive
    have hpos : ∀ k, ∀ᶠ τ in nhds (0 : ℝ), 0 < 1 + 2 * τ * a k := by
      intro k
      have h1 : ContinuousAt (fun τ : ℝ => 1 + 2 * τ * a k) 0 := by fun_prop
      refine continuousAt_const.eventually_lt h1 ?_
      norm_num
    filter_upwards [Filter.eventually_all.2 hpos] with τ hτ
    constructor
    · rw [conj_diagonal_mul_ubs hU]
      simp only [mul_inv_cancel₀ (Real.sqrt_pos.2 (hτ _)).ne']
      rw [Matrix.diagonal_one, Matrix.mul_one, hU']
    · have ht : (U * diagonal (fun k => Real.sqrt (1 + 2 * τ * a k)) * Uᵀ)ᵀ
          = U * diagonal (fun k => Real.sqrt (1 + 2 * τ * a k)) * Uᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [ht, conj_diagonal_mul_ubs hU]
      simp only [Real.mul_self_sqrt (hτ _).le]
      -- `U diag(1 + 2 τ a) Uᵀ = 1 + 2 τ S`
      have hd : diagonal (fun k => 1 + 2 * τ * a k)
          = (1 : Matrix d d ℝ) + (2 * τ) • diagonal a := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
        rfl
      rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU', Matrix.mul_smul,
        Matrix.smul_mul, ← hSU]

variable {A : Arch T d (L + 1)}

/-- Helper: **the symmetric part:** if `S` is symmetric and `(E u S) · E u = 0` for all words `u`,
then the table moves by `E S` and the read of the first block by `-S W_read` without a change of the
outputs on all contexts to first order. -/
private theorem tableDir_symm_mem_ker_ubs (hA : A.χ = rmsNorm 0) (θ : Params A V dOut)
    {S : Matrix d d ℝ} (hS : Sᵀ = S) (hES : ∀ u, (θ.E u ᵥ* S) ⬝ᵥ θ.E u = 0) :
    tableDir_ubo θ (θ.E * S) (-S)
      ∈ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
  obtain ⟨G, H, hG0, hH0, hG, hH, hGH⟩ := exists_sqrt_curve_ubs hS
  -- the table `E G(τ)`
  have hE : HasDerivAt (fun τ : ℝ => θ.E * G τ) (θ.E * S) 0 := by
    refine hasDerivAt_pi.2 fun v => hasDerivAt_pi.2 fun k => ?_
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => (hG j k).const_mul _
  refine mem_ker_contexts_of_hasDerivAt_ubo θ _ _ (hasDerivAt_tableMove_ubo θ hE hH) ?_ ?_
  · -- at `τ = 0` the curve is at `θ`
    show tableMove_ubo θ (θ.E * G 0) (H 0) = θ
    rw [hG0, hH0, Matrix.mul_one, tableMove_one_ubo]
  · filter_upwards [hGH] with τ hτ
    refine evalContexts_tableMove_ubo hA θ _ _ fun u => ?_
    rw [Matrix.mul_apply_eq_vecMul]
    -- `E u G(τ)` is as long as `E u`: `E u (1 + 2 τ S) (E u)ᵀ = E u (E u)ᵀ`
    have hlen : (θ.E u ᵥ* G τ) ⬝ᵥ (θ.E u ᵥ* G τ) = θ.E u ⬝ᵥ θ.E u := by
      calc (θ.E u ᵥ* G τ) ⬝ᵥ (θ.E u ᵥ* G τ)
          = (θ.E u ᵥ* G τ) ⬝ᵥ ((G τ)ᵀ *ᵥ θ.E u) := by rw [Matrix.mulVec_transpose]
        _ = (θ.E u ᵥ* (G τ * (G τ)ᵀ)) ⬝ᵥ θ.E u := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        _ = θ.E u ⬝ᵥ θ.E u := by
          rw [hτ.2, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul, add_dotProduct,
            smul_dotProduct, hES, smul_zero, add_zero]
    -- so its normalized row is `n_u G(τ)`, and `G(τ) H(τ) = 1`
    unfold rmsRow
    rw [hlen, Matrix.smul_vecMul, Matrix.vecMul_vecMul, hτ.1, Matrix.vecMul_one]

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper: the direction `tableDir_ubo` is additive. -/
private theorem tableDir_add_ubs (θ : Params A V dOut) (Ed Ed' : Matrix V d ℝ)
    (Md Md' : Matrix d d ℝ) :
    tableDir_ubo θ (Ed + Ed') (Md + Md') = tableDir_ubo θ Ed Md + tableDir_ubo θ Ed' Md' := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => (add_zero 0).symm) (add_zero 0).symm
  show (if ℓ = 0 then Md + Md' else 0) * θ.read ℓ
    = (if ℓ = 0 then Md else 0) * θ.read ℓ + (if ℓ = 0 then Md' else 0) * θ.read ℓ
  by_cases hℓ : ℓ = 0
  · rw [ite_eq_left hℓ, ite_eq_left hℓ, ite_eq_left hℓ, Matrix.add_mul]
  · rw [ite_eq_right hℓ, ite_eq_right hℓ, ite_eq_right hℓ, Matrix.zero_mul, add_zero]

omit [DecidableEq T] in
/-- Helper: **the antisymmetric part:** the change of basis `Y` at `h_0` alone. -/
private theorem tableDir_antisymm_mem_ker_ubs (hA : A.χ = rmsNorm 0) (θ : Params A V dOut)
    {Y : Matrix d d ℝ} (hY : Yᵀ = -Y) :
    tableDir_ubo θ (θ.E * Y) (-Y)
      ∈ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
  -- it is `cobDir` for the family `Y, 0, …, 0`
  have h : tableDir_ubo θ (θ.E * Y) (-Y) = cobDir θ (Fin.cons Y fun _ => 0) := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) ?_
    · show (if ℓ = 0 then -Y else 0) * θ.read ℓ
        = -((Fin.cons Y (fun _ => 0) : Fin (L + 1 + 1) → Matrix d d ℝ) ℓ.castSucc * θ.read ℓ)
      refine Fin.cases ?_ (fun j => ?_) ℓ
      · rw [ite_eq_left rfl, Fin.castSucc_zero, Fin.cons_zero, Matrix.neg_mul]
      · rw [ite_eq_right (Fin.succ_ne_zero j), ← Fin.succ_castSucc, Fin.cons_succ,
          Matrix.zero_mul]
        exact neg_zero.symm
    · exact (Matrix.mul_zero _).symm
    · show (0 : Matrix d dOut ℝ)
        = -((Fin.cons Y (fun _ => 0) : Fin (L + 1 + 1) → Matrix d d ℝ) (Fin.last (L + 1)) * θ.D)
      rw [← Fin.succ_last, Fin.cons_succ, Matrix.zero_mul, neg_zero]
  rw [h]
  refine flat_le_ker_contexts_ubo θ (cobDir_mem_flat_skipless_rmsNorm' θ 0 hA _ fun k => ?_)
  refine Fin.cases ?_ (fun ℓ => ?_) k
  · exact hY
  · show (0 : Matrix d d ℝ)ᵀ = -0
    rw [Matrix.transpose_zero, neg_zero]

/-- Helper: the matrices `X` with `(E u X) · E u = 0` for all words `u`: they keep the lengths of
the words to first order. -/
private def lengthKeep_ubs (E : Matrix V d ℝ) : Matrix d d ℝ →ₗ[ℝ] (V → ℝ) where
  toFun X u := (E u ᵥ* X) ⬝ᵥ E u
  map_add' X X' := by
    funext u
    show (E u ᵥ* (X + X')) ⬝ᵥ E u = (E u ᵥ* X) ⬝ᵥ E u + (E u ᵥ* X') ⬝ᵥ E u
    rw [Matrix.vecMul_add, add_dotProduct]
  map_smul' c X := by
    funext u
    show (E u ᵥ* (c • X)) ⬝ᵥ E u = c * ((E u ᵥ* X) ⬝ᵥ E u)
    rw [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]

omit [DecidableEq d] in
/-- Helper: `(e Xᵀ) · e = (e X) · e`. -/
private theorem vecMul_transpose_dotProduct_ubs (e : d → ℝ) (X : Matrix d d ℝ) :
    (e ᵥ* Xᵀ) ⬝ᵥ e = (e ᵥ* X) ⬝ᵥ e := by
  rw [Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

/-- Helper: **every matrix `X` with `(E u X) · E u = 0` for all words `u`** gives a direction that
keeps the outputs on all contexts: the table moves by `E X`, the read of the first block by
`-X W_read`. -/
private theorem tableDir_mem_ker_ubs (hA : A.χ = rmsNorm 0) (θ : Params A V dOut)
    {X : Matrix d d ℝ} (hX : ∀ u, (θ.E u ᵥ* X) ⬝ᵥ θ.E u = 0) :
    tableDir_ubo θ (θ.E * X) (-X)
      ∈ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
  -- `X = S + Y` with `S = (X + Xᵀ) / 2` symmetric and `Y = (X - Xᵀ) / 2` antisymmetric
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix d d ℝ, S = (1 / 2 : ℝ) • (X + Xᵀ) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : Matrix d d ℝ, Y = (1 / 2 : ℝ) • (X - Xᵀ) := ⟨_, rfl⟩
  have hS : Sᵀ = S := by
    rw [hSdef, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hY : Yᵀ = -Y := by
    rw [hYdef, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
      ← smul_neg, neg_sub]
  have hXSY : X = S + Y := by
    rw [hSdef, hYdef]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hES : ∀ u, (θ.E u ᵥ* S) ⬝ᵥ θ.E u = 0 := fun u => by
    rw [hSdef, Matrix.vecMul_smul, smul_dotProduct, Matrix.vecMul_add, add_dotProduct,
      vecMul_transpose_dotProduct_ubs, hX, add_zero, smul_zero]
  have h : tableDir_ubo θ (θ.E * X) (-X)
      = tableDir_ubo θ (θ.E * S) (-S) + tableDir_ubo θ (θ.E * Y) (-Y) := by
    rw [← tableDir_add_ubs, ← Matrix.mul_add, ← neg_add, ← hXSY]
  rw [h]
  exact Submodule.add_mem _ (tableDir_symm_mem_ker_ubs hA θ hS hES)
    (tableDir_antisymm_mem_ker_ubs hA θ hY)

/-- Helper: `X ↦ tableDir_ubo θ (E X) (-X)` is linear. -/
private def tableMulLin_ubs (θ : Params A V dOut) : Matrix d d ℝ →ₗ[ℝ] Params A V dOut where
  toFun X := tableDir_ubo θ (θ.E * X) (-X)
  map_add' X X' := by rw [← tableDir_add_ubs, ← Matrix.mul_add, ← neg_add]
  map_smul' c X := by
    refine Params.ext' (Matrix.mul_smul _ _ _) (fun ℓ => ?_) (fun ℓ => (smul_zero c).symm)
      (smul_zero c).symm
    show (if ℓ = 0 then -(c • X) else 0) * θ.read ℓ = c • ((if ℓ = 0 then -X else 0) * θ.read ℓ)
    by_cases hℓ : ℓ = 0
    · rw [ite_eq_left hℓ, ite_eq_left hℓ, ← smul_neg, Matrix.smul_mul]
    · rw [ite_eq_right hℓ, ite_eq_right hℓ, Matrix.zero_mul, smul_zero]

omit [DecidableEq d] [DecidableEq V] in
/-- Helper: the space of these matrices has at least the dimension `d² - V`. -/
private theorem sq_le_finrank_lengthKeep_ubs (E : Matrix V d ℝ) :
    Fintype.card d ^ 2
      ≤ Fintype.card V + Module.finrank ℝ (LinearMap.ker (lengthKeep_ubs E)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (lengthKeep_ubs E)
  have h2 := Submodule.finrank_le (LinearMap.range (lengthKeep_ubs E))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at h1
  omega

/-- **The bound for `ε = 0` and any size of the vocabulary,** for a space `W` of directions of
symmetries inside the blocks: `fd ≤ P − d² − (L + 1) (d (d − 1) / 2 + 1) − dim W` on contexts, if
the table and the writes have rank `d` and no row of the table is `0`. -/
private theorem funDimOneHot_add_sq_le_of_insideBlocks_zero_ubs [Nonempty d]
    (θ : Params A V dOut) (hA : A.χ = rmsNorm 0) (W : Submodule ℝ (Params A V dOut))
    (hW : W ≤ Submodule.span ℝ {η | InsideBlocks A θ η})
    (hrw : ∀ η ∈ W, ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0)
    (hE : θ.E.rank = Fintype.card d) (hEv : ∀ v, θ.E v ≠ 0)
    (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d) :
    funDimOneHot A 0 θ + (Fintype.card d ^ 2
        + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + Module.finrank ℝ W)
      ≤ Module.finrank ℝ (Params A V dOut) := by
  -- the linear map `((((c, X), Y), β), v) ↦` the scales `c` of the words, the change of basis `X`
  -- at `h_0`, the changes of basis `Y_ℓ` and the scales `β` at the later hidden states, and `v`
  let Φ : ((((V → ℝ) × LinearMap.ker (lengthKeep_ubs θ.E)) × (Fin (L + 1) → antisymmetric d))
      × (Fin (L + 1) → ℝ)) × W →ₗ[ℝ] Params A V dOut :=
    ((((rowScaleLin_ubo θ).coprod
      ((tableMulLin_ubs θ).comp (LinearMap.ker (lengthKeep_ubs θ.E)).subtype)).coprod
        ((cobDirLin θ).comp (laterLin_ubo (antisymmetric d).subtype))).coprod
          ((scaleDirLin_ubo θ).comp (laterLin_ubo LinearMap.id))).coprod W.subtype
  have hΦ : ∀ p, Φ p = tableDir_ubo θ (Matrix.of fun u => p.1.1.1.1 u • θ.E u) 0
      + tableDir_ubo θ (θ.E * (p.1.1.1.2 : Matrix d d ℝ)) (-(p.1.1.1.2 : Matrix d d ℝ))
      + cobDir θ (Fin.cons 0 fun ℓ => (p.1.1.2 ℓ : Matrix d d ℝ))
      + scaleDir θ (Fin.cons 0 fun ℓ => p.1.2 ℓ) + p.2 := fun _ => rfl
  -- its directions keep the outputs on all contexts
  have hker : LinearMap.range Φ
      ≤ LinearMap.ker (fderiv ℝ (evalContexts A 0) θ).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    rw [hΦ]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (rowScale_mem_ker_ubo hA θ p.1.1.1.1)
      (tableDir_mem_ker_ubs hA θ fun u => congrFun (LinearMap.mem_ker.1 p.1.1.1.2.2) u))
      (flat_le_ker_contexts_ubo θ (cobDir_mem_flat_skipless_rmsNorm' θ 0 hA _ fun k => ?_)))
      (flat_le_ker_contexts_ubo θ (scaleDir_mem_flat_skipless_rmsNorm_zero θ hA _)))
      (flat_le_ker_contexts_ubo θ ((Submodule.span_le.2 fun _ hη => InsideBlocks.mem_flat hη 0)
        (hW p.2.2)))
    refine Fin.cases ?_ (fun ℓ => ?_) k
    · show (0 : Matrix d d ℝ)ᵀ = -0
      rw [Matrix.transpose_zero, neg_zero]
    · exact (p.1.1.2 ℓ).2
  -- it is injective
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun p hp => ?_
    obtain ⟨⟨⟨⟨c, X, hX⟩, Y⟩, β⟩, v⟩ := p
    rw [hΦ] at hp
    dsimp only at hp
    -- the table: `c_u E u + E u X = 0`
    have h0 : (Matrix.of fun u => c u • θ.E u) + θ.E * X + θ.E * (0 : Matrix d d ℝ)
        + (0 : ℝ) • θ.E + (v : Params A V dOut).E = 0 := congrArg Params.E hp
    rw [E_eq_zero_of_mem_span_ubo θ (hW v.2), zero_smul, Matrix.mul_zero, add_zero, add_zero,
      add_zero] at h0
    have hrow : ∀ u, c u • θ.E u + θ.E u ᵥ* X = 0 := fun u => congrFun h0 u
    -- the product with `E u`: `E u X (E u)ᵀ = 0`, so `c_u = 0`
    have hc : c = 0 := by
      funext u
      have hXu : (θ.E u ᵥ* X) ⬝ᵥ θ.E u = 0 := congrFun (LinearMap.mem_ker.1 hX) u
      have h2 := congrArg (fun y => y ⬝ᵥ θ.E u) (hrow u)
      simp only [add_dotProduct, smul_dotProduct, hXu, add_zero, zero_dotProduct,
        smul_eq_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_right fun h3 => hEv u (dotProduct_self_eq_zero.1 h3)
    subst hc
    -- then `E X = 0`, and the table has rank `d`
    obtain rfl : X = 0 := by
      refine cancel_left_of_rank_ubo θ.E hE ?_
      rw [Matrix.mul_zero]
      ext u k
      have h1 := hrow u
      rw [Pi.zero_apply, zero_smul, zero_add] at h1
      exact congrFun h1 k
    -- the later hidden states and the directions inside the blocks
    have h1 : cobDir θ (Fin.cons 0 fun ℓ => (Y ℓ : Matrix d d ℝ))
        + scaleDir θ (Fin.cons 0 fun ℓ => β ℓ) + (v : Params A V dOut) = 0 := by
      have h2 : tableDir_ubo θ (Matrix.of fun u => (0 : V → ℝ) u • θ.E u) 0 = 0 :=
        map_zero (rowScaleLin_ubo θ)
      have h3 : tableDir_ubo θ (θ.E * (0 : Matrix d d ℝ)) (-0) = 0 :=
        map_zero (tableMulLin_ubs θ)
      rw [h2, h3, zero_add, zero_add] at hp
      exact hp
    have hYβ : ∀ k : Fin (L + 1 + 1),
        (Fin.cons 0 (fun ℓ => (Y ℓ : Matrix d d ℝ)) : Fin (L + 1 + 1) → Matrix d d ℝ) k
            + (Fin.cons 0 (fun ℓ => β ℓ) : Fin (L + 1 + 1) → ℝ) k • (1 : Matrix d d ℝ) = 0 →
          (Fin.cons 0 (fun ℓ => (Y ℓ : Matrix d d ℝ)) : Fin (L + 1 + 1) → Matrix d d ℝ) k = 0
            ∧ (Fin.cons 0 (fun ℓ => β ℓ) : Fin (L + 1 + 1) → ℝ) k = 0 := by
      intro k
      refine Fin.cases (fun _ => ⟨rfl, rfl⟩) (fun ℓ h => ?_) k
      exact antisymm_add_smul_one_eq_zero_ubo (Y ℓ).2 h
    obtain ⟨h2, h3, h4⟩ := later_eq_zero_ubo θ W hrw hw hYβ rfl rfl v.2 h1
    have hY : Y = 0 := funext fun ℓ => Subtype.ext (congrFun h2 ℓ.succ)
    have hβ : β = 0 := funext fun ℓ => congrFun h3 ℓ.succ
    have hv : v = 0 := Subtype.ext h4
    rw [hY, hβ, hv]
    rfl
  -- the dimensions
  have hdim : Module.finrank ℝ
      ((((V → ℝ) × LinearMap.ker (lengthKeep_ubs θ.E)) × (Fin (L + 1) → antisymmetric d))
        × (Fin (L + 1) → ℝ)) + Module.finrank ℝ W
      = Fintype.card V + Module.finrank ℝ (LinearMap.ker (lengthKeep_ubs θ.E))
        + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + Module.finrank ℝ W := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi_fintype (R := ℝ) (ι := Fin (L + 1)) (M := fun _ => antisymmetric d),
      finrank_antisymmetric, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
    ring
  have h := funDimOneHot_add_finrank_le_ubo θ _ hker
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hdim] at h
  have h5 := sq_le_finrank_lengthKeep_ubs θ.E
  omega

end Small

/-! ### Small vocabularies for `ε = 0` -/

/-- **`ε = 0`, small vocabularies,** attention blocks and MLP blocks: whatever the size of the
vocabulary, at least `d²` dimensions are lost at `h_0`. This is more than
`V + d (d - 1) / 2` for `V < d (d + 1) / 2`. -/
theorem ae_funDimOneHot_add_sq_le_skipless_attentionPosMlp_rmsNorm_zero
    (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V
      dOut)) [μ.IsAddHaarMeasure] (hdV : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card d ^ 2
          + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b).w ℓ) := by
    intro ℓ
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hW ℓ
  filter_upwards [ae_rank_E_write μ hdV hw, ae_rank_QV_ubo K b μ hdh,
    ae_row_ne_zero_ubo μ] with θ h1 h2 h4
  -- `V_A`: the changes of basis inside the heads; the MLP part has none
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_ubo K b R hcomm θ h2.1 h2.2
  have hrwB : ∀ η ∈ (⊥ : Submodule ℝ (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid)
      V dOut)), ∀ ℓ, η.read ℓ = 0 → η.write ℓ = 0 := fun η hη _ _ => by
    rw [(Submodule.mem_bot ℝ).1 hη]; rfl
  have h := funDimOneHot_add_sq_le_of_insideBlocks_zero_ubs θ rfl _
    (sup_le_span_ibl θ VA ⊥ hVA bot_le) (write_eq_zero_of_read_ibl VA ⊥ hrwA hrwB) h1.1 h4 h1.2
  rwa [finrank_sup_ibl θ VA ⊥ hVA, hdimA, finrank_bot, add_zero] at h

/-- **`ε = 0`, small vocabularies,** attention blocks and gated blocks: whatever the size of the
vocabulary, at least `d²` dimensions are lost at `h_0`. This is more than
`V + d (d - 1) / 2` for `V < d (d + 1) / 2`. -/
theorem ae_funDimOneHot_add_sq_le_skipless_attentionPosGated_rmsNorm_zero
    (hd : 2 ≤ Fintype.card d)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] (hdV : Fintype.card d ≤ Fintype.card V)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
        + (Fintype.card d ^ 2
          + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          + (∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      ≤ Module.finrank ℝ (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the write of block `ℓ` has `H_ℓ d_{h,ℓ} + d_hidden,ℓ ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d ≤ Fintype.card
      ((Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b).w ℓ) := by
    intro ℓ
    show Fintype.card d ≤ Fintype.card ((H ℓ × dh ℓ) ⊕ hid ℓ)
    rw [Fintype.card_sum, Fintype.card_prod]
    exact hW ℓ
  filter_upwards [ae_rank_E_write μ hdV hw, ae_rank_QV_ubo K b μ hdh,
    ae_value_ne_zero_ubt μ, ae_row_ne_zero_ubo μ] with θ h1 h2 h3 h4
  -- `V_A`: the changes of basis inside the heads; `V_B`: the rescalings of the values
  obtain ⟨VA, hVA, hrwA, hdimA⟩ := attnPos_part_sum_ubo K b R hcomm θ h2.1 h2.2
  obtain ⟨VB, hVB, hrwB, hdimB⟩ := gated_part_ubt θ.sumSnd h3
  have h := funDimOneHot_add_sq_le_of_insideBlocks_zero_ubs θ rfl _
    (sup_le_span_ibl θ VA VB hVA hVB) (write_eq_zero_of_read_ibl VA VB hrwA hrwB) h1.1 h4 h1.2
  rwa [finrank_sup_ibl θ VA VB hVA, hdimA, hdimB] at h

end Skips
