import LinearHybrid.General.Analytic
import LinearHybrid.General.FreeNumbers

/-!
# Functions with at most a pole along a ray

The theorem `eq_zero_of_freeNumbers_ray` asks of a function `F(x, ς)` that a power of `μ` times
`F(x + μ⁻¹ y, ς)`, for `μ > 0`, is analytic in `(μ, ς)`, also at `μ = 0`. `RayPole y F` is this
condition for real functions. It holds for affine functions of `x`, for analytic functions of the
numbers `ς`, for sums and products, and for the factor `1/√(‖x W‖²/m + ε)` of an RMSNorm, if
`y W ≠ 0`.
-/

namespace LinearHybrid

open Matrix

variable {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **At most a pole along the rays in the direction `y`** (see the header). -/
def RayPole (y : X) (F : X → (ι → ℝ) → ℝ) : Prop :=
  ∀ x, ∃ (N : ℕ) (G : ℝ × (ι → ℝ) → ℝ), AnalyticOnNhd ℝ G Set.univ ∧
    ∀ μ : ℝ, 0 < μ → ∀ ς, G (μ, ς) = μ ^ N • F (x + μ⁻¹ • y) ς

namespace RayPole

variable {y : X} {F F' : X → (ι → ℝ) → ℝ}

/-- Affine functions of the input. -/
theorem affine {f : X → ℝ} {r : ℝ} (hf : ∀ x (t : ℝ), f (x + t • y) = f x + t * r) :
    RayPole y fun (x : X) (_ : ι → ℝ) => f x := fun x =>
  ⟨1, fun p => p.1 * f x + r, (analyticOnNhd_fst.mul analyticOnNhd_const).add analyticOnNhd_const,
    fun μ hμ ς => by
      dsimp only
      rw [hf, pow_one, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]⟩

/-- Analytic functions of the numbers, with coefficients that are constant along the rays. -/
theorem number {f : X → (ι → ℝ) → ℝ} (hf : ∀ x, AnalyticOnNhd ℝ (f x) Set.univ)
    (hy : ∀ x (t : ℝ), f (x + t • y) = f x) : RayPole y f := fun x =>
  ⟨0, fun p => f x p.2, (hf x).comp analyticOnNhd_snd (Set.mapsTo_univ _ _), fun μ _ ς => by
    dsimp only
    rw [hy, pow_zero, one_smul]⟩

/-- Constants. -/
theorem const (a : ℝ) : RayPole y fun (_ : X) (_ : ι → ℝ) => a :=
  number (fun _ => analyticOnNhd_const) fun _ _ => rfl

/-- The numbers `ς_i`. -/
theorem coord (i : ι) : RayPole y fun (_ : X) (ς : ι → ℝ) => ς i :=
  number (fun _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticOnNhd _)
    fun _ _ => rfl

/-- Products. -/
theorem mul (h : RayPole y F) (h' : RayPole y F') : RayPole y fun x ς => F x ς * F' x ς := by
  intro x
  obtain ⟨N, G, hG, h⟩ := h x
  obtain ⟨N', G', hG', h'⟩ := h' x
  refine ⟨N + N', fun p => G p * G' p, hG.mul hG', fun μ hμ ς => ?_⟩
  dsimp only
  rw [h μ hμ, h' μ hμ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Sums. -/
theorem add (h : RayPole y F) (h' : RayPole y F') : RayPole y fun x ς => F x ς + F' x ς := by
  intro x
  obtain ⟨N, G, hG, h⟩ := h x
  obtain ⟨N', G', hG', h'⟩ := h' x
  refine ⟨N + N', fun p => p.1 ^ N' * G p + p.1 ^ N * G' p,
    ((analyticOnNhd_fst.pow N').mul hG).add ((analyticOnNhd_fst.pow N).mul hG'), fun μ hμ ς => ?_⟩
  dsimp only
  rw [h μ hμ, h' μ hμ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Differences. -/
theorem sub (h : RayPole y F) (h' : RayPole y F') : RayPole y fun x ς => F x ς - F' x ς := by
  have h1 := h.add ((const (-1)).mul h')
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h1

/-- Squares. -/
theorem sq (h : RayPole y F) : RayPole y fun x ς => F x ς ^ 2 := by
  simpa only [← pow_two] using h.mul h

/-- Finite sums. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → X → (ι → ℝ) → ℝ} (h : ∀ i, RayPole y (F i)) :
    RayPole y fun x ς => ∑ i ∈ s, F i x ς := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (0 : ℝ)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- **The factor of an RMSNorm:** `1/√(‖e(x)‖²/m + ε)`, where the row `e(x)` grows along the ray. -/
theorem inv_sqrt {K : Type*} [Fintype K] {ε : ℝ} (hε : 0 < ε) {e : X → K → ℝ} {e₁ : K → ℝ}
    (he : ∀ x (t : ℝ) l, e (x + t • y) l = e x l + t * e₁ l) (he₁ : e₁ ≠ 0) :
    RayPole y fun (x : X) (_ : ι → ℝ) =>
      (Real.sqrt ((e x ⬝ᵥ e x) / (Fintype.card K : ℝ) + ε))⁻¹ := by
  intro x
  -- the number under the root, times `μ²`
  let n : ℝ → ℝ := fun μ => ((fun l => μ * e x l + e₁ l) ⬝ᵥ fun l => μ * e x l + e₁ l)
    / (Fintype.card K : ℝ) + ε * μ ^ 2
  have hsq : ∀ μ : ℝ, 0 ≤ ((fun l => μ * e x l + e₁ l) ⬝ᵥ fun l => μ * e x l + e₁ l)
      / (Fintype.card K : ℝ) := fun μ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  have hn : ∀ μ, 0 < n μ := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      obtain ⟨l, hl⟩ := Function.ne_iff.1 he₁
      have : Nonempty K := ⟨l⟩
      have h1 : 0 < e₁ ⬝ᵥ e₁ := Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
        ⟨l, Finset.mem_univ _, mul_self_pos.2 hl⟩
      have h2 : n 0 = (e₁ ⬝ᵥ e₁) / (Fintype.card K : ℝ) := by
        simp only [n, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, add_zero]
      rw [h2]
      exact div_pos h1 (Nat.cast_pos.2 Fintype.card_pos)
    · exact add_pos_of_nonneg_of_pos (hsq μ) (mul_pos hε (by positivity))
  have hna : AnalyticOnNhd ℝ n Set.univ := fun μ _ =>
    ((Finset.analyticAt_fun_sum _ fun l _ => ((analyticAt_id.fun_mul analyticAt_const).fun_add
      analyticAt_const).fun_mul ((analyticAt_id.fun_mul analyticAt_const).fun_add
        analyticAt_const)).div_const).fun_add (analyticAt_const.fun_mul (analyticAt_id.fun_pow 2))
  refine ⟨0, fun p => p.1 * (Real.sqrt (n p.1))⁻¹, fun p _ => analyticAt_fst.fun_mul
    ((((analyticAt_sqrt (hn p.1)).comp_of_eq (hna p.1 (Set.mem_univ _)) rfl).fun_inv
      (Real.sqrt_pos.2 (hn p.1)).ne').comp_of_eq analyticAt_fst rfl), fun μ hμ ς => ?_⟩
  have h1 : (e (x + μ⁻¹ • y) ⬝ᵥ e (x + μ⁻¹ • y)) / (Fintype.card K : ℝ) + ε = n μ / μ ^ 2 := by
    have h2 : e (x + μ⁻¹ • y) ⬝ᵥ e (x + μ⁻¹ • y)
        = ((fun l => μ * e x l + e₁ l) ⬝ᵥ fun l => μ * e x l + e₁ l) / μ ^ 2 := by
      simp only [dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [he]
      field_simp
    rw [h2]
    simp only [n]
    field_simp
  dsimp only
  rw [h1, Real.sqrt_div (hn μ).le, Real.sqrt_sq hμ.le, inv_div, pow_zero, one_smul, div_eq_mul_inv]

end RayPole

/-- `eq_zero_of_freeNumbers_ray` for a real function with at most a pole along the rays. -/
theorem RayPole.eq_zero {y : X} {F : X → (ι → ℝ) → ℝ} (hF : RayPole y F) (kind : ι → NumKind)
    (z : ι → X → ℝ) (r : ι → ℝ) (hz : ∀ i x (t : ℝ), z i (x + t • y) = z i x + t * r i)
    (hr0 : ∀ i, r i ≠ 0) (hrneg : ∀ i, kind i = .softplus → r i < 0)
    (hr : LinearIndependent ℚ fun i => |r i|)
    (h : ∀ x, F x (fun i => (kind i).fn (z i x)) = 0) (x : X) (ς : ι → ℝ) : F x ς = 0 :=
  eq_zero_of_freeNumbers_ray kind z y r hz hr0 hrneg hr F hF h x ς

end LinearHybrid
