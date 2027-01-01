import GraphNets.General.Graphs
import GraphNets.General.Invisible
import GraphNets.General.Moves
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A matrix that is only read by one column

If a network reads a matrix `Q` and a column `q` only through the column `Q q`, as in the scores of
attention with a trained query, most entries of `Q` and `q` are redundant. The pairs `(δQ, δq)` with
`δQ q + Q δq = 0` keep `Q q` to first order, and for `q ≠ 0` each is the velocity of a curve that
keeps it exactly.

* `columnMoves p`: the space of these pairs for `p = (Q, q)`.
* `le_finrank_columnMoves`: its dimension is at least `a c + c - a`.
* `columnMove`, `hasDerivAt_columnMove`, `columnMove_mulVec`: the curve. It also divides the rows of
  `Q` by factors `exp (t rᵢ)`, for a state whose numbers are multiplied by them.
-/

namespace GraphNets

open Matrix Filter Topology

variable {a c : Type} [Fintype c]

/-- The velocity of the column `Q q` for the velocities `(δQ, δq)`. -/
def columnVel (p : (a → c → ℝ) × (c → ℝ)) : (a → c → ℝ) × (c → ℝ) →ₗ[ℝ] a → ℝ where
  toFun η := of η.1 *ᵥ p.2 + of p.1 *ᵥ η.2
  map_add' η ζ := by
    rw [Prod.fst_add, Prod.snd_add, mulVec_add, ← of_add_of, add_mulVec]
    abel
  map_smul' x η := by
    rw [Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_of, smul_mulVec, ← smul_add]
    rfl

/-- **The pairs `(δQ, δq)` that keep the column `Q q`** to first order. -/
def columnMoves (p : (a → c → ℝ) × (c → ℝ)) : Submodule ℝ ((a → c → ℝ) × (c → ℝ)) :=
  LinearMap.ker (columnVel p)

/-- The dimension of this space is at least `a c + c - a`. -/
theorem le_finrank_columnMoves [Fintype a] (p : (a → c → ℝ) × (c → ℝ)) :
    Fintype.card a * Fintype.card c + Fintype.card c
      ≤ Module.finrank ℝ (columnMoves p) + Fintype.card a := by
  have h := (columnVel p).finrank_range_add_finrank_ker
  have h1 := Submodule.finrank_le (LinearMap.range (columnVel p))
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at h h1
  rw [columnMoves]
  omega

/-- **The curve** through the pair `p = (Q, q)` with the velocity `η = (δQ, δq)`. The term with `t²`
corrects the product `Q q`. -/
noncomputable def columnMove (p η : (a → c → ℝ) × (c → ℝ)) (r : a → ℝ) (t : ℝ) :
    (a → c → ℝ) × (c → ℝ) :=
  (fun i j => Real.exp (t * -r i) * (p.1 i j + t * η.1 i j
      - t ^ 2 * ((of η.1 *ᵥ η.2) i * p.2 j / (p.2 ⬝ᵥ p.2 + t * (p.2 ⬝ᵥ η.2)))),
    fun j => p.2 j + t * η.2 j)

/-- The curve starts at the pair. -/
theorem columnMove_zero (p η : (a → c → ℝ) × (c → ℝ)) (r : a → ℝ) : columnMove p η r 0 = p := by
  simp [columnMove]

/-- The velocity of the curve. -/
theorem hasDerivAt_columnMove [Fintype a] {p η : (a → c → ℝ) × (c → ℝ)} {r : a → ℝ} (hp : p.2 ≠ 0) :
    HasDerivAt (columnMove p η r) (η + (fun i j => -r i * p.1 i j, 0)) 0 := by
  have hq : p.2 ⬝ᵥ p.2 ≠ 0 := fun h => hp (dotProduct_self_eq_zero.1 h)
  have hl (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  refine .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_)
    (hasDerivAt_pi.2 fun j => ?_)
  · have h1 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul ((hasDerivAt_const (0 : ℝ)
      ((of η.1 *ᵥ η.2) i * p.2 j)).div (hl (p.2 ⬝ᵥ p.2) (p.2 ⬝ᵥ η.2)) (by simpa using hq))
    have h2 := (hasDerivAt_exp_mul (-r i)).mul ((hl (p.1 i j) (η.1 i j)).sub h1)
    exact HasDerivAt.congr_deriv h2 (by simp [add_comm])
  · simpa using hl (p.2 j) (η.2 j)

/-- **The curve keeps the column `Q q`** for small `t`, apart from the factors of the rows. -/
theorem columnMove_mulVec {p η : (a → c → ℝ) × (c → ℝ)} (hp : p.2 ≠ 0) (hη : η ∈ columnMoves p)
    (r : a → ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), of (columnMove p η r t).1 *ᵥ (columnMove p η r t).2
      = fun i => Real.exp (t * -r i) * (of p.1 *ᵥ p.2) i := by
  have hq : p.2 ⬝ᵥ p.2 ≠ 0 := fun h => hp (dotProduct_self_eq_zero.1 h)
  have hc : ContinuousAt (fun t : ℝ => p.2 ⬝ᵥ p.2 + t * (p.2 ⬝ᵥ η.2)) 0 := by fun_prop
  filter_upwards [hc.eventually_ne (y := 0) (by simpa only [zero_mul, add_zero])] with t ht
  funext i
  have h0 : (of η.1 *ᵥ p.2) i + (of p.1 *ᵥ η.2) i = 0 := congrFun (LinearMap.mem_ker.1 hη) i
  have h1 : (of (columnMove p η r t).1 *ᵥ (columnMove p η r t).2) i = Real.exp (t * -r i) *
      ((of p.1 *ᵥ p.2) i + t * ((of η.1 *ᵥ p.2) i + (of p.1 *ᵥ η.2) i) + t ^ 2 * (of η.1 *ᵥ η.2) i
        - t ^ 2 * ((of η.1 *ᵥ η.2) i / (p.2 ⬝ᵥ p.2 + t * (p.2 ⬝ᵥ η.2)))
          * (p.2 ⬝ᵥ p.2 + t * (p.2 ⬝ᵥ η.2))) := by
    change ∑ j, Real.exp (t * -r i) * (p.1 i j + t * η.1 i j - t ^ 2 * ((of η.1 *ᵥ η.2) i * p.2 j
      / (p.2 ⬝ᵥ p.2 + t * (p.2 ⬝ᵥ η.2)))) * (p.2 j + t * η.2 j) = _
    simp only [mul_div_right_comm]
    generalize (of η.1 *ᵥ η.2) i / (p.2 ⬝ᵥ p.2 + t * (p.2 ⬝ᵥ η.2)) = k
    simp only [mulVec, dotProduct, of_apply, mul_add, mul_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h0, mul_assoc, div_mul_cancel₀ _ ht]
  ring

end GraphNets
