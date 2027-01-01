import GraphNets.General.Graphs

/-!
# The moves *Unit* and *Softmax* on rows

Paper, Appendix A. *Unit*: what a ReLU unit reads is multiplied by a positive number, and what it
writes is divided by it. *Softmax*: the same number is added to the scores of all classes.

* `softmaxRow_add_const`, `vecMul_add_row`: the move *Softmax*.
* `vecMul_mul_col`, `reluRow_mul`, `average_mul`, `vecMul_inv_mul_row`: a factor for every unit goes
  through all steps from the weights that it reads to the weights that it writes.
* `hasDerivAt_exp_mul`: the velocity of the factor `exp (t a)` is `a`.
-/

namespace GraphNets

open Matrix

variable {ι d κ : Type}

/-- Adding the same number to all scores does not change their softmax. -/
theorem softmaxRow_add_const [Fintype κ] (z : κ → ℝ) (c : ℝ) :
    softmaxRow (fun k => z k + c) = softmaxRow z := by
  funext k
  simp only [softmaxRow, Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Adding `b i` to all entries of row `i` of a matrix adds the same number to all scores. -/
theorem vecMul_add_row [Fintype d] (s : d → ℝ) (U : d → κ → ℝ) (b : d → ℝ) (k : κ) :
    (s ᵥ* of fun i k => U i k + b i) k = (s ᵥ* of U) k + ∑ i, s i * b i := by
  simp only [vecMul, dotProduct, of_apply, mul_add, Finset.sum_add_distrib]

/-- Factors of the columns of a matrix are factors of what it writes. -/
theorem vecMul_mul_col [Fintype ι] (s : ι → ℝ) (c : d → ℝ) (W : ι → d → ℝ) :
    (s ᵥ* of fun i j => c j * W i j) = fun j => c j * (s ᵥ* of W) j := by
  funext j
  simp only [vecMul, dotProduct, of_apply, Finset.mul_sum, mul_left_comm]

/-- ReLU keeps positive factors. -/
theorem reluRow_mul {c : d → ℝ} (hc : ∀ i, 0 < c i) (s : d → ℝ) :
    reluRow (fun i => c i * s i) = fun i => c i * reluRow s i := by
  funext i
  simp only [reluRow, mul_max_of_nonneg _ _ (hc i).le, mul_zero]

/-- The mean over nodes keeps factors. -/
theorem average_mul (N : Finset ι) (c : d → ℝ) (s : ι → d → ℝ) :
    average N (fun v i => c i * s v i) = fun i => c i * average N s i := by
  funext i
  simp only [average, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- A matrix whose rows are divided by the factors of a state reads the same as before. -/
theorem vecMul_inv_mul_row [Fintype d] {c : d → ℝ} (hc : ∀ i, 0 < c i) (s : d → ℝ)
    (W : d → κ → ℝ) :
    (fun i => c i * s i) ᵥ* (of fun i j => (c i)⁻¹ * W i j) = s ᵥ* of W := by
  funext j
  simp only [vecMul, dotProduct, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hc i).ne'
  field_simp

/-- The factor `exp (t a)` is `1` at `t = 0`, and its velocity is `a`. -/
theorem hasDerivAt_exp_mul (a : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (t * a)) a 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).exp

end GraphNets
