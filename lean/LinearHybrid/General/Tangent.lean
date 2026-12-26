import LinearHybrid.General.Analytic
import HyperLatent.Networks.Residual

/-!
# How a change of basis passes a normalization, to first order

Paper, equation (6): when the hidden state `h` moves by `h Z`, the input `v = χ(h)` of a layer moves
by `v̇_t = v_t Z - φ(v_t) v_t`, with `φ(x) = x Z xᵀ / d` under pre-RMSNorm and `φ = 0` without
normalization.

* `tangent χ Z v`: this motion, as a function of `v`; `fderiv_map_mul`.
* `tangent_of_mem_lie`: it is `v Z` for the matrices `Z ∈ 𝔤`, the changes of basis that pass `χ`.
* `mem_lie_of_tangent`: proof of Lemma 7, "The change of basis": "Then `ż_j = 0` says `v_t (Z w + ẇ)
  = φ(v_t) v_t w` for all `v_t`. In the case (N) the left side has degree one in `v_t` and the right
  side degree three, so `φ = 0` and `Z` is antisymmetric. In both cases `Z ∈ 𝔤` and `ẇ = -Z w`."
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- The derivative of an analytic map at a point and along a vector that depend analytically on a
parameter. -/
theorem analyticAt_fderiv_apply {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] 
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : E → F} {b c : P → E} {x₀ : P}
    (hf : AnalyticAt ℝ f (b x₀)) (hb : AnalyticAt ℝ b x₀) (hc : AnalyticAt ℝ c x₀) :
    AnalyticAt ℝ (fun x => fderiv ℝ f (b x) (c x)) x₀ := by
  have h1 := hf.fderiv.comp_of_eq hb rfl
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp₂ h1 hc

variable {T d J : Type} [Fintype d]

/-- **The motion of `v = χ(h)` when `h` moves by `h Z`,** equation (6). -/
noncomputable def tangent (χ : Normalization) (Z : Matrix d d ℝ) (v : Matrix T d ℝ) :
    Matrix T d ℝ :=
  match χ with
  | .none => v * Z
  | .rms _ => Skips.tangentRMS Z v

/-- Equation (6). -/
theorem fderiv_map_mul [Fintype T] {χ : Normalization} (hχ : χ.Pos) (Z : Matrix d d ℝ)
    (h : Matrix T d ℝ) :
    fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h (h * Z) = tangent χ Z (χ.map h) := by
  cases χ with
  | none =>
    show fderiv ℝ (fun h : Matrix T d ℝ => h) h (h * Z) = h * Z
    rw [fderiv_fun_id]
    rfl
  | rms ε => exact Skips.fderiv_rmsNorm_mul hχ Z h

/-- The derivative of a normalization is injective. -/
theorem injective_fderiv_map [Fintype T] {χ : Normalization} (hχ : χ.Pos) (h : Matrix T d ℝ) :
    Function.Injective (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h) := by
  classical
  cases χ with
  | none =>
    show Function.Injective (fderiv ℝ (fun h : Matrix T d ℝ => h) h)
    rw [fderiv_fun_id]
    exact Function.injective_id
  | rms ε => exact Skips.injective_fderiv_rmsNorm hχ h

/-- A row of the motion under RMSNorm. -/
private theorem tangent_rms_row (ε : ℝ) (Z : Matrix d d ℝ) (v : Matrix T d ℝ) (t : T) :
    tangent (.rms ε) Z v t
      = v t ᵥ* Z - (((v t ᵥ* Z) ⬝ᵥ v t) / (Fintype.card d : ℝ)) • v t := rfl

/-- **The changes of basis that pass:** for `Z ∈ 𝔤` the input moves by `v Z`. -/
theorem tangent_of_mem_lie {χ : Normalization} {Z : Matrix d d ℝ} (hZ : Z ∈ χ.lie d)
    (v : Matrix T d ℝ) : tangent χ Z v = v * Z := by
  cases χ with
  | none => rfl
  | rms ε =>
    have h1 : Zᵀ = -Z := hZ
    refine funext fun t => ?_
    have h2 : (v t ᵥ* Z) ⬝ᵥ v t = 0 := by
      have h3 : (v t ᵥ* Z) ⬝ᵥ v t = -((v t ᵥ* Z) ⬝ᵥ v t) := by
        conv_lhs => rw [dotProduct_comm, ← mulVec_transpose, h1, neg_mulVec, dotProduct_neg,
          dotProduct_mulVec]
      linarith
    rw [tangent_rms_row, h2, zero_div, zero_smul, sub_zero]
    rfl

/-- The motion is analytic in `v`. -/
theorem analyticAt_tangent [Fintype T] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x₀ : P}
    (χ : Normalization) (Z : Matrix d d ℝ) {v : P → Matrix T d ℝ} (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x => tangent χ Z (v x)) x₀ := by
  have h1 : AnalyticAt ℝ (fun x => v x * Z) x₀ := analyticAt_matrix_mul hv analyticAt_const
  cases χ with
  | none => exact h1
  | rms ε =>
    refine analyticAt_matrix fun t i => ?_
    have h2 : AnalyticAt ℝ (fun x => ((v x * Z) t ⬝ᵥ v x t) / (Fintype.card d : ℝ)) x₀ :=
      (Finset.analyticAt_fun_sum _ fun l _ =>
        (analyticAt_entry h1 t l).fun_mul (analyticAt_entry hv t l)).div_const
    exact (analyticAt_entry h1 t i).fun_sub (h2.fun_mul (analyticAt_entry hv t i))

/-- A matrix with `x Z xᵀ = 0` for all rows `x` is antisymmetric. -/
theorem mem_antisymmetric_of_forall {Z : Matrix d d ℝ} (h : ∀ x : d → ℝ, (x ᵥ* Z) ⬝ᵥ x = 0) :
    Z ∈ Skips.antisymmetric d := by
  classical
  refine Matrix.ext fun i j => ?_
  have h1 : ∀ i j, (Pi.single i (1 : ℝ) ᵥ* Z) ⬝ᵥ Pi.single j 1 = Z i j := by
    intro i j
    rw [dotProduct_single_one, single_one_vecMul]
    rfl
  have h2 := h (Pi.single i 1 + Pi.single j 1)
  rw [add_vecMul, add_dotProduct, dotProduct_add, dotProduct_add, h1, h1, h1, h1] at h2
  have h3 := h (Pi.single i 1)
  have h4 := h (Pi.single j 1)
  rw [h1] at h3 h4
  show Z j i = -Z i j
  linarith

/-- **The step "The change of basis" in the proof of Lemma 7:** if along a motion `C'` of the
columns `C` and a motion of the hidden state by `h Z` no product `v_t c_j` moves, then `Z ∈ 𝔤` and
`C' = -Z C`. For each column one token `t` is enough. -/
theorem mem_lie_of_tangent [Nonempty J] {χ : Normalization} {Z : Matrix d d ℝ} {C C' : Matrix d J ℝ}
    {y : d → ℝ} (hy : ∀ j, (y ᵥ* C) j ≠ 0)
    (h : ∀ j, ∃ t : T, ∀ v : Matrix T d ℝ, (tangent χ Z v * C + v * C') t j = 0) :
    Z ∈ χ.lie d ∧ C' = -(Z * C) := by
  classical
  cases χ with
  | none =>
    refine ⟨Submodule.mem_top, Matrix.ext fun l j => ?_⟩
    obtain ⟨t, ht⟩ := h j
    have h1 := ht (Matrix.of fun _ => Pi.single l 1)
    have h2 : ((Matrix.of fun _ : T => Pi.single l (1 : ℝ)) * Z * C
        + (Matrix.of fun _ : T => Pi.single l (1 : ℝ)) * C') t j = (Z * C) l j + C' l j := by
      rw [Matrix.mul_assoc, Matrix.add_apply]
      simp only [Matrix.mul_apply (M := Matrix.of fun _ : T => Pi.single l (1 : ℝ)),
        Matrix.of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have h3 : (Z * C) l j + C' l j = 0 := h2.symm.trans h1
    show C' l j = -(Z * C) l j
    linarith
  | rms ε =>
    have hd : Nonempty d := by
      obtain ⟨j⟩ := ‹Nonempty J›
      by_contra hd
      rw [not_nonempty_iff] at hd
      exact hy j (by simp [vecMul, dotProduct])
    -- the equation for one row `x`
    have h1 : ∀ j (x : d → ℝ), (x ᵥ* (Z * C)) j + (x ᵥ* C') j
        = ((x ᵥ* Z) ⬝ᵥ x) / (Fintype.card d : ℝ) * (x ᵥ* C) j := by
      intro j x
      obtain ⟨t, ht⟩ := h j
      have h2 := ht (Matrix.of fun _ => x)
      have h3 : (tangent (.rms ε) Z (Matrix.of fun _ : T => x) * C
            + (Matrix.of fun _ : T => x) * C') t j
          = ((x ᵥ* Z - (((x ᵥ* Z) ⬝ᵥ x) / (Fintype.card d : ℝ)) • x) ᵥ* C) j + (x ᵥ* C') j := rfl
      rw [h3, sub_vecMul, smul_vecMul, vecMul_vecMul] at h2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
      linarith
    -- the left side has degree one, the right side degree three
    have h2 : ∀ j (x : d → ℝ), (x ᵥ* (Z * C)) j + (x ᵥ* C') j = 0 := by
      intro j x
      have h3 := h1 j x
      have h4 := h1 j ((2 : ℝ) • x)
      simp only [smul_vecMul, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul] at h4
      have h5 : 2 * ((x ᵥ* (Z * C)) j + (x ᵥ* C') j)
          = 8 * (((x ᵥ* Z) ⬝ᵥ x) / (Fintype.card d : ℝ) * (x ᵥ* C) j) := by
        rw [mul_add, h4]
        ring
      rw [← h3] at h5
      linarith
    refine ⟨mem_antisymmetric_of_forall fun x => ?_, Matrix.ext fun l j => ?_⟩
    · -- `x Z xᵀ = 0` where the product of `x` with a column does not vanish, hence everywhere
      obtain ⟨j⟩ := ‹Nonempty J›
      have hc : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have h3 : ∀ x : d → ℝ, (x ᵥ* C) j ≠ 0 → (x ᵥ* Z) ⬝ᵥ x = 0 := by
        intro x hx
        have h4 := h1 j x
        rw [h2] at h4
        exact (div_eq_zero_iff.1 ((mul_eq_zero.1 h4.symm).resolve_right hx)).resolve_right hc
      by_cases hx : (x ᵥ* C) j = 0
      · have h4 := h3 y (hy j)
        have h5 := h3 (x + y) (by rw [add_vecMul, Pi.add_apply, hx, zero_add]; exact hy j)
        have h6 := h3 (x - y) (by
          rw [sub_vecMul, Pi.sub_apply, hx, zero_sub]
          exact neg_ne_zero.2 (hy j))
        simp only [add_vecMul, sub_vecMul, add_dotProduct, sub_dotProduct, dotProduct_add,
          dotProduct_sub] at h5 h6
        linarith
      · exact h3 x hx
    · have h3 := h2 j (Pi.single l 1)
      rw [single_one_vecMul, single_one_vecMul] at h3
      show C' l j = -(Z * C) l j
      have h4 : (Z * C) l j + C' l j = 0 := h3
      linarith

end LinearHybrid
