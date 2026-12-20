import SkipsLean.Activations.GeluOnPath
import SkipsLean.Activations.MillsAtInfinityC
import SkipsLean.Depth.GeluPathSeparation

/-!
# A GELU block on the sphere: no direction moves the output along the input

Note of 21 December 2026 ("GELU networks: the two cases left open"), Lemma 3.2 (A GELU block on
the sphere): "Let `d_model ≥ 2`, `W ∈ ℝ^{d_model × Q}` with the columns `c_j`, and
`V ∈ ℝ^{Q × d_model}` with the rows `a_j ≠ 0`. Suppose that there are orthonormal rows `ξ₀, ξ'₀`
such that the numbers `(ξ₀ c_j)² − (ξ'₀ c_j)²`, `j = 1, …, Q`, are positive and pairwise distinct.
Then `𝒱(W, V) = {0}`." Here `𝒱(W, V)` is the space of the directions `ψ = (ψ_W, ψ_V)` with
`𝐃_θ g(n) ψ ∈ ℝ n` for every `n` on the sphere `‖n‖² = d_model`, where
`𝐃_θ g(n) ψ = σ(n W) ψ_V + (σ'(n W) ⊙ n ψ_W) V` is the derivative of the block `g(n) = σ(n W) V`
along `ψ`.

The proof follows the great circle `n(t) = (√d/2)(t ν + ν̄/t)`, `ν = ξ + i ξ'`, of Appendix D.6 of
the dimension paper, continued to complex `t`: the wedge `𝐃_θ g(n) ψ ∧ n` is holomorphic in `t` and
vanishes on `|t| = 1`; for real `t → ∞` each hidden unit contributes a Gaussian term of its own
rate `(d/8)((ξ c_j)² − (ξ' c_j)²)`, and Lemma D.9 of the dimension paper at complex arguments
(`eventually_eq_zero_of_millsRatioC_smul_add`) removes them one at a time. The library has the
complex GELU (`geluC`), the Mills ratio at complex arguments and the path (`pathRow`, in
`Depth/ComplexRMSNorm.lean`, with the same formula; that file need not be imported).

Stated here for one row `n : d → ℝ` and any finite index type `q` of hidden units, with the
direction `ψ` given by the two matrices `ψW` and `ψV` (`blockDirRow`). The hypothesis
`d_model ≥ 2` is not written: the orthonormal rows `ξ₀, ξ'₀` give it.
-/

namespace Skips

open Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The derivative of the block `n ↦ σ(n W) V` on one row `n`, along the direction `(ψW, ψV)`
of its weights: `σ(n W) ψV + (σ'(n W) ⊙ n ψW) V`, where `σ'` stands for the derivative of `σ`. -/
noncomputable def blockDirRow {q : Type*} [Fintype q] (σ σ' : ℝ → ℝ) (W : Matrix d q ℝ)
    (V : Matrix q d ℝ) (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (n : d → ℝ) : d → ℝ :=
  (fun j => σ (n ⬝ᵥ Wᵀ j)) ᵥ* ψV + (fun j => σ' (n ⬝ᵥ Wᵀ j) * (n ⬝ᵥ ψWᵀ j)) ᵥ* V

open Filter Topology

/-- `geluC (−z) = geluC z − z` (copied from `Activations/GateFarC.lean`). -/
private theorem geluC_neg_gs (z : ℂ) : geluC (-z) = geluC z - z := by
  have hf : AnalyticOnNhd ℂ (fun w : ℂ => geluC (-w)) Set.univ := fun w _ =>
    (analyticAt_geluC (-w)).comp (f := fun w : ℂ => -w) analyticAt_id.neg
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => geluC w - w) Set.univ := fun w _ =>
    (analyticAt_geluC w).sub analyticAt_id
  have hreal : ∀ x : ℝ, geluC (-(x : ℂ)) = geluC (x : ℂ) - (x : ℂ) := by
    intro x
    rw [← Complex.ofReal_neg, geluC_ofReal, geluC_ofReal, (gelu_neg_eq x).1]
    push_cast
    ring
  have ht : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.2 hx
  have hfr : ∃ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, geluC (-w) = geluC w - w :=
    ht.frequently (Filter.Frequently.of_forall hreal)
  exact congrFun (hf.eq_of_frequently_eq hg hfr) z

/-- `σ'(−z) = 1 − σ'(z)`, the derivative of `σ(z) − σ(−z) = z`. -/
private theorem deriv_geluC_neg_gs (z : ℂ) : deriv geluC (-z) = 1 - deriv geluC z := by
  have h1 : HasDerivAt (fun w : ℂ => geluC (-w)) (deriv geluC (-z) * -1) z :=
    (differentiable_geluC (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  have h2 : HasDerivAt (fun w : ℂ => geluC (-w)) (deriv geluC z - 1) z := by
    have e : (fun w : ℂ => geluC (-w)) = fun w => geluC w - w := funext geluC_neg_gs
    rw [e]
    exact (differentiable_geluC z).hasDerivAt.sub (hasDerivAt_id z)
  have := h1.unique h2
  linear_combination -this

/-- A real row as a complex row. -/
private def cv_gs (v : d → ℝ) : d → ℂ := fun i => (v i : ℂ)

/-- The wedge `u ∧ v = uᵀv − vᵀu` of two complex rows, as an array of numbers. -/
private def wedge_gs (u v : d → ℂ) : d → d → ℂ := fun i k => u i * v k - u k * v i

/-- The indicator (`1` or `0`) of a positive real number. -/
private noncomputable def ind_gs (x : ℝ) : ℂ := if 0 < x then 1 else 0

/-- The sign `±1` of a real number: positive or not. -/
private noncomputable def sgn_gs (x : ℝ) : ℂ := if 0 < x then 1 else -1

/-- The path `n(t) = (√d/2)(t ν + ν̄/t)` (as `pathRow` in `Depth/ComplexRMSNorm.lean`). -/
private noncomputable def pathRow_gs (ξ ξ' : d → ℝ) (t : ℂ) : d → ℂ :=
  fun i => ((Real.sqrt (Fintype.card d) : ℝ) : ℂ) / 2
    * (t * ((ξ i : ℂ) + Complex.I * (ξ' i : ℂ)) + t⁻¹ * ((ξ i : ℂ) - Complex.I * (ξ' i : ℂ)))

/-- `N₀(σ) = (√d/2)(ν + σ² ν̄)`, so that `n(t) = t N₀(1/t)`. -/
private noncomputable def rowN_gs (ξ ξ' : d → ℝ) (σ : ℂ) : d → ℂ :=
  fun i => ((Real.sqrt (Fintype.card d) : ℝ) : ℂ) / 2
    * (((ξ i : ℂ) + Complex.I * (ξ' i : ℂ)) + σ ^ 2 * ((ξ i : ℂ) - Complex.I * (ξ' i : ℂ)))

/-- The number `ω = s (√d/2)(ξ c + i ξ' c)` of a column `c`, `s` the sign of `ξ c`, so that
`s n(t) c = ω t + ω̄/t`. -/
private noncomputable def omega_gs (ξ ξ' c : d → ℝ) : ℂ :=
  sgn_gs (ξ ⬝ᵥ c) * (((Real.sqrt (Fintype.card d) / 2 : ℝ) : ℂ)
    * (((ξ ⬝ᵥ c : ℝ) : ℂ) + Complex.I * ((ξ' ⬝ᵥ c : ℝ) : ℂ)))

section Block

variable {q : Type*} [Fintype q]

/-- The derivative of the block at a complex row `n`:
`Φ(n) = ∑_j [σ(n c_j) ψ_{a_j} + σ'(n c_j) (n ψ_{c_j}) a_j]`. -/
private noncomputable def phiC_gs (W : Matrix d q ℝ) (V : Matrix q d ℝ) (ψW : Matrix d q ℝ)
    (ψV : Matrix q d ℝ) (n : d → ℂ) : d → ℂ :=
  fun i => ∑ j, (geluC (n ⬝ᵥ cv_gs (Wᵀ j)) * (ψV j i : ℂ)
    + deriv geluC (n ⬝ᵥ cv_gs (Wᵀ j)) * (n ⬝ᵥ cv_gs (ψWᵀ j)) * (V j i : ℂ))

/-- `Φ(n(t))/t` in the variables `σ = 1/t`, `x₁ = δ/t`, `x₂ = δ'`. -/
private noncomputable def phiT_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (σ : ℂ) (x : (q → ℂ) × (q → ℂ)) : d → ℂ :=
  fun i => ∑ j, ((ind_gs (ξ ⬝ᵥ Wᵀ j) * (rowN_gs ξ ξ' σ ⬝ᵥ cv_gs (Wᵀ j)) - x.1 j) * (ψV j i : ℂ)
    + (ind_gs (ξ ⬝ᵥ Wᵀ j) - sgn_gs (ξ ⬝ᵥ Wᵀ j) * x.2 j) * (rowN_gs ξ ξ' σ ⬝ᵥ cv_gs (ψWᵀ j))
      * (V j i : ℂ))

/-- The map `Ψ(σ, x) = Φ̃(σ, x) ∧ N₀(σ)`, so that `Φ(n(t)) ∧ n(t) = t² Ψ(1/t, x(t))`. -/
private noncomputable def psi_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (p : ℂ × ((q → ℂ) × (q → ℂ))) : d → d → ℂ :=
  wedge_gs (phiT_gs ξ ξ' W V ψW ψV p.1 p.2) (rowN_gs ξ ξ' p.1)

/-- The coefficient of `x₁ j` in `Ψ`: `−ψ_{a_j} ∧ N₀(σ)`. -/
private noncomputable def coefP_gs (ξ ξ' : d → ℝ) (ψV : Matrix q d ℝ) (j : q) (σ : ℂ) :
    d → d → ℂ :=
  -wedge_gs (cv_gs (ψV j)) (rowN_gs ξ ξ' σ)

/-- The coefficient of `x₂ j` in `Ψ`: `−s_j (N₀(σ) ψ_{c_j}) a_j ∧ N₀(σ)`. -/
private noncomputable def coefQ_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (j : q) (σ : ℂ) : d → d → ℂ :=
  -((sgn_gs (ξ ⬝ᵥ Wᵀ j) * (rowN_gs ξ ξ' σ ⬝ᵥ cv_gs (ψWᵀ j))) • wedge_gs (cv_gs (V j))
    (rowN_gs ξ ξ' σ))

end Block

omit [DecidableEq d] in
/-- `n(t) = t N₀(1/t)`. -/
private theorem pathRow_eq_gs (ξ ξ' : d → ℝ) {t : ℂ} (ht : t ≠ 0) :
    pathRow_gs ξ ξ' t = t • rowN_gs ξ ξ' t⁻¹ := by
  funext i
  simp only [pathRow_gs, rowN_gs, Pi.smul_apply, smul_eq_mul]
  field_simp

omit [DecidableEq d] in
/-- The cast of a real dot product. -/
private theorem cast_dot_gs (u v : d → ℝ) : (((u ⬝ᵥ v : ℝ)) : ℂ) = ∑ i, (u i : ℂ) * (v i : ℂ) := by
  simp [dotProduct]

omit [DecidableEq d] in
/-- `n(t) c = (√d/2)(t (ξc + iξ'c) + t⁻¹ (ξc − iξ'c))`. -/
private theorem pathRow_dot_gs (ξ ξ' c : d → ℝ) (t : ℂ) :
    pathRow_gs ξ ξ' t ⬝ᵥ cv_gs c = ((Real.sqrt (Fintype.card d) : ℝ) : ℂ) / 2
      * (t * (((ξ ⬝ᵥ c : ℝ) : ℂ) + Complex.I * ((ξ' ⬝ᵥ c : ℝ) : ℂ))
        + t⁻¹ * (((ξ ⬝ᵥ c : ℝ) : ℂ) - Complex.I * ((ξ' ⬝ᵥ c : ℝ) : ℂ))) := by
  set r : ℂ := ((Real.sqrt (Fintype.card d) : ℝ) : ℂ)
  have e : ∀ i, pathRow_gs ξ ξ' t i * cv_gs c i
      = (r / 2 * (t + t⁻¹)) * ((ξ i : ℂ) * (c i : ℂ))
        + (r / 2 * Complex.I * (t - t⁻¹)) * ((ξ' i : ℂ) * (c i : ℂ)) := fun i => by
    simp only [pathRow_gs, cv_gs]; ring
  rw [dotProduct, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, cast_dot_gs, cast_dot_gs]
  ring

omit [DecidableEq d] in
/-- `n(t) c = s ω(t)` on the path, with `ω(t) = ω t + ω̄/t` (`unitPath`), for real `t`. -/
private theorem pathRow_dot_unitPath_gs (ξ ξ' c : d → ℝ) (t : ℝ) :
    pathRow_gs ξ ξ' t ⬝ᵥ cv_gs c = sgn_gs (ξ ⬝ᵥ c) * unitPath (omega_gs ξ ξ' c) t := by
  -- `s` is real with `s² = 1`, so `ω̄ = s (√d/2)(ξc − iξ'c)`
  have hs : (starRingEnd ℂ) (sgn_gs (ξ ⬝ᵥ c)) = sgn_gs (ξ ⬝ᵥ c) := by
    unfold sgn_gs; split_ifs <;> simp
  have hs2 : sgn_gs (ξ ⬝ᵥ c) * sgn_gs (ξ ⬝ᵥ c) = 1 := by
    unfold sgn_gs; split_ifs <;> ring
  set r : ℂ := ((Real.sqrt (Fintype.card d) : ℝ) : ℂ)
  have hr : ((Real.sqrt (Fintype.card d) / 2 : ℝ) : ℂ) = r / 2 := by push_cast; ring
  have hrc : (starRingEnd ℂ) r = r := Complex.conj_ofReal _
  have hc : (starRingEnd ℂ) (omega_gs ξ ξ' c) = sgn_gs (ξ ⬝ᵥ c) * (r / 2
      * (((ξ ⬝ᵥ c : ℝ) : ℂ) - Complex.I * ((ξ' ⬝ᵥ c : ℝ) : ℂ))) := by
    simp only [omega_gs, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, hs, hr,
      map_div₀, map_ofNat, hrc]
    ring
  rw [pathRow_dot_gs, unitPath, hc, omega_gs, hr]
  linear_combination (-(r / 2 * ((t : ℂ) * (((ξ ⬝ᵥ c : ℝ) : ℂ) + Complex.I * ((ξ' ⬝ᵥ c : ℝ) : ℂ))
    + (t : ℂ)⁻¹ * (((ξ ⬝ᵥ c : ℝ) : ℂ) - Complex.I * ((ξ' ⬝ᵥ c : ℝ) : ℂ))))) * hs2

/-- GELU at `s y` for the sign `s` of a real `x`: `σ(s y) = b (s y) − (y − σ(y))` and
`σ'(s y) = b − s (1 − σ'(y))`, `b` the indicator of `x > 0`. -/
private theorem geluC_sgn_gs (x : ℝ) (y : ℂ) :
    geluC (sgn_gs x * y) = ind_gs x * (sgn_gs x * y) - (y - geluC y) ∧
      deriv geluC (sgn_gs x * y) = ind_gs x - sgn_gs x * (1 - deriv geluC y) := by
  unfold sgn_gs ind_gs
  split_ifs
  · simp only [one_mul]
    constructor <;> ring
  · rw [neg_one_mul, geluC_neg_gs, deriv_geluC_neg_gs]
    constructor <;> ring

omit [DecidableEq d] in
/-- `n(t) v = t (N₀(1/t) v)`. -/
private theorem pathRow_dot_eq_gs (ξ ξ' v : d → ℝ) {t : ℂ} (ht : t ≠ 0) :
    pathRow_gs ξ ξ' t ⬝ᵥ cv_gs v = t * (rowN_gs ξ ξ' t⁻¹ ⬝ᵥ cv_gs v) := by
  rw [pathRow_eq_gs ξ ξ' ht, smul_dotProduct, smul_eq_mul]

section Path

variable {q : Type*} [Fintype q]

omit [DecidableEq d] in
/-- On the path, for real `t > 0`: `Φ(n(t)) = t Φ̃(1/t, x(t))` with the point
`x(t) = (δ(t)/t, δ'(t))` of `geluGap` (`c₀ = 1`). -/
private theorem phi_path_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) {t : ℝ} (ht : 0 < t) :
    phiC_gs W V ψW ψV (pathRow_gs ξ ξ' t) = (t : ℂ) • phiT_gs ξ ξ' W V ψW ψV (t : ℂ)⁻¹
      (geluGap 1 (fun j => omega_gs ξ ξ' (Wᵀ j)) t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have htt : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ht0
  funext i
  simp only [phiC_gs, phiT_gs, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, geluGap]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- `n(t) c_j = s_j y_j = t N₀(1/t) c_j`, and GELU at `s_j y_j` through `δ`, `δ'`
  have h1 := pathRow_dot_unitPath_gs ξ ξ' (Wᵀ j) t
  have h2 := pathRow_dot_eq_gs ξ ξ' (Wᵀ j) ht0
  have h3 := pathRow_dot_eq_gs ξ ξ' (ψWᵀ j) ht0
  obtain ⟨g1, g2⟩ := geluC_sgn_gs (ξ ⬝ᵥ Wᵀ j) (unitPath (omega_gs ξ ξ' (Wᵀ j)) t)
  rw [h1, g1, g2, h3]
  rw [h1] at h2
  have hc : (((1 : ℝ) / t : ℝ) : ℂ) = (t : ℂ)⁻¹ := by push_cast; ring
  rw [hc]
  linear_combination (ind_gs (ξ ⬝ᵥ Wᵀ j) * (ψV j i : ℂ)) * h2
    + ((unitPath (omega_gs ξ ξ' (Wᵀ j)) t - geluC (unitPath (omega_gs ξ ξ' (Wᵀ j)) t))
      * (ψV j i : ℂ)) * htt

omit [DecidableEq d] in
/-- **The wedge on the path:** `Φ(n(t)) ∧ n(t) = t² Ψ(1/t, x(t))` for real `t > 0`. -/
private theorem wedge_path_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) {t : ℝ} (ht : 0 < t) :
    wedge_gs (phiC_gs W V ψW ψV (pathRow_gs ξ ξ' t)) (pathRow_gs ξ ξ' t)
      = ((t : ℂ) ^ 2) • psi_gs ξ ξ' W V ψW ψV ((t : ℂ)⁻¹,
        geluGap 1 (fun j => omega_gs ξ ξ' (Wᵀ j)) t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [phi_path_gs ξ ξ' W V ψW ψV ht, pathRow_eq_gs ξ ξ' ht0]
  funext i k
  simp only [wedge_gs, psi_gs, Pi.smul_apply, smul_eq_mul]
  ring

end Path

section Circle

variable {q : Type*} [Fintype q]

omit [DecidableEq d] in
/-- The complex dot product of two real rows is the real one. -/
private theorem cv_dot_gs (u v : d → ℝ) : cv_gs u ⬝ᵥ cv_gs v = ((u ⬝ᵥ v : ℝ) : ℂ) := by
  rw [cast_dot_gs]; rfl

omit [DecidableEq d] in
/-- At a real row, `Φ` is the derivative of the real block. -/
private theorem phiC_ofReal_gs (W : Matrix d q ℝ) (V : Matrix q d ℝ) (ψW : Matrix d q ℝ)
    (ψV : Matrix q d ℝ) (n : d → ℝ) :
    phiC_gs W V ψW ψV (cv_gs n) = cv_gs (blockDirRow gelu geluDeriv W V ψW ψV n) := by
  funext i
  simp only [phiC_gs, cv_dot_gs, geluC_ofReal, deriv_geluC_ofReal]
  simp only [blockDirRow, cv_gs, Pi.add_apply, vecMul, dotProduct, Finset.sum_add_distrib]
  push_cast
  rfl

omit [DecidableEq d] in
/-- "For `|t| = 1` the row `n(t)` is real": `n(e^{iφ}) = √d (cos φ ξ − sin φ ξ')`. -/
private theorem pathRow_exp_gs (ξ ξ' : d → ℝ) (φ : ℝ) :
    pathRow_gs ξ ξ' (Complex.exp (φ * Complex.I))
      = cv_gs (fun i => Real.sqrt (Fintype.card d) * (Real.cos φ * ξ i - Real.sin φ * ξ' i)) := by
  have h2 : (Complex.exp (φ * Complex.I))⁻¹ = Complex.cos φ - Complex.sin φ * Complex.I := by
    rw [← Complex.exp_neg, show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  funext i
  simp only [pathRow_gs, cv_gs]
  rw [h2, Complex.exp_mul_I]
  push_cast
  linear_combination ((Real.sqrt (Fintype.card d) : ℂ) * Complex.sin φ * (ξ' i : ℂ)) * Complex.I_sq

omit [DecidableEq d] in
/-- The great circle lies on the sphere `n ⬝ n = d`. -/
private theorem circle_dot_gs (ξ ξ' : d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) (hξ' : ξ' ⬝ᵥ ξ' = 1)
    (hξξ' : ξ ⬝ᵥ ξ' = 0) (φ : ℝ) :
    (fun i => Real.sqrt (Fintype.card d) * (Real.cos φ * ξ i - Real.sin φ * ξ' i))
      ⬝ᵥ (fun i => Real.sqrt (Fintype.card d) * (Real.cos φ * ξ i - Real.sin φ * ξ' i))
      = Fintype.card d := by
  have hs : Real.sqrt (Fintype.card d) ^ 2 = Fintype.card d := Real.sq_sqrt (Nat.cast_nonneg _)
  have e : ∀ i, Real.sqrt (Fintype.card d) * (Real.cos φ * ξ i - Real.sin φ * ξ' i)
      * (Real.sqrt (Fintype.card d) * (Real.cos φ * ξ i - Real.sin φ * ξ' i))
      = (Real.sqrt (Fintype.card d) ^ 2 * Real.cos φ ^ 2) * (ξ i * ξ i)
        - (2 * Real.sqrt (Fintype.card d) ^ 2 * Real.cos φ * Real.sin φ) * (ξ i * ξ' i)
        + (Real.sqrt (Fintype.card d) ^ 2 * Real.sin φ ^ 2) * (ξ' i * ξ' i) := fun i => by ring
  simp only [dotProduct] at hξ hξ' hξξ' ⊢
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hξ, hξ', hξξ', hs]
  linear_combination (Fintype.card d : ℝ) * Real.sin_sq_add_cos_sq φ

/-- `e^{iφ} → 1` along `φ = 1/(m+1)`, with `e^{iφ} ≠ 1` (from `Depth/ComplexBlockIdentity.lean`). -/
private theorem tendsto_exp_mul_I_gs :
    Filter.Tendsto (fun m : ℕ => Complex.exp ((((1 : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhdsWithin (1 : ℂ) {1}ᶜ) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun m => ?_⟩
  · have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Continuous fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I) := by fun_prop
    have h1 := (hc.tendsto 0).comp h0
    have e : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    rw [e] at h1
    exact h1
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have him := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hm]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hpos : 0 < Real.sin ((1 : ℝ) / ((m : ℝ) + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (lt_of_le_of_lt hle (by linarith [Real.pi_gt_three]))
    linarith

omit [DecidableEq d] in
/-- The entries of the wedge on the path are holomorphic at every `t₀ ≠ 0`. -/
private theorem analyticAt_wedge_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (i k : d) {t₀ : ℂ} (ht₀ : t₀ ≠ 0) :
    AnalyticAt ℂ (fun t => wedge_gs (phiC_gs W V ψW ψV (pathRow_gs ξ ξ' t))
      (pathRow_gs ξ ξ' t) i k) t₀ := by
  have hg : ∀ z, AnalyticAt ℂ geluC z := analyticAt_geluC
  have hg' : ∀ z, AnalyticAt ℂ (deriv geluC) z := fun z => (analyticAt_geluC z).deriv
  have hinv : AnalyticAt ℂ (fun t : ℂ => t⁻¹) t₀ := analyticAt_inv ht₀
  simp only [wedge_gs, phiC_gs, pathRow_gs, dotProduct, cv_gs]
  fun_prop

omit [DecidableEq d] in
/-- **The wedge vanishes on the path for real `t ≥ 1`:** it is holomorphic in `t ≠ 0` and
vanishes on the unit circle, where `n(t)` is real and on the sphere. -/
private theorem wedge_zero_gs {q : Type*} [Fintype q] (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ)
    (h : ∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
      ∃ m : ℝ, blockDirRow gelu geluDeriv W V ψW ψV n = m • n)
    (ξ ξ' : d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) (hξ' : ξ' ⬝ᵥ ξ' = 1) (hξξ' : ξ ⬝ᵥ ξ' = 0)
    (t : ℝ) (ht : 1 ≤ t) :
    wedge_gs (phiC_gs W V ψW ψV (pathRow_gs ξ ξ' t)) (pathRow_gs ξ ξ' t) = 0 := by
  funext i k
  -- the entry `(i, k)` as a function of the complex variable `t`
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun t =>
      wedge_gs (phiC_gs W V ψW ψV (pathRow_gs ξ ξ' t)) (pathRow_gs ξ ξ' t) i k := ⟨_, rfl⟩
  -- (a) `G` is holomorphic at every real `t₀ ≥ 1`
  have hGan : AnalyticOnNhd ℂ G ((fun t : ℝ => (t : ℂ)) '' Set.Ici 1) := by
    rintro _ ⟨t₀, ht₀, rfl⟩
    rw [hG]
    exact analyticAt_wedge_gs ξ ξ' W V ψW ψV i k
      (Complex.ofReal_ne_zero.2 (by linarith [Set.mem_Ici.1 ht₀]))
  -- (b) `G` vanishes on the unit circle: there `Φ(n)` is a multiple of the real row `n`
  have hb : ∀ φ : ℝ, G (Complex.exp (φ * Complex.I)) = 0 := by
    intro φ
    obtain ⟨m, hm⟩ := h _ (circle_dot_gs ξ ξ' hξ hξ' hξξ' φ)
    rw [hG]
    dsimp only
    rw [pathRow_exp_gs, phiC_ofReal_gs, hm]
    simp only [wedge_gs, cv_gs, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  -- (c) the identity theorem on `[1, ∞)`, from the zeros `e^{i/(m+1)} → 1`
  have hS : IsPreconnected ((fun t : ℝ => (t : ℂ)) '' Set.Ici 1) :=
    isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
  have h1S : (1 : ℂ) ∈ (fun t : ℝ => (t : ℂ)) '' Set.Ici 1 :=
    ⟨1, Set.self_mem_Ici, Complex.ofReal_one⟩
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, G z = 0 :=
    tendsto_exp_mul_I_gs.frequently (Filter.Frequently.of_forall fun m => hb _)
  have hzero := hGan.eqOn_zero_of_preconnected_of_frequently_eq_zero hS h1S hfreq
  have e := hzero ⟨t, ht, rfl⟩
  rw [hG] at e
  exact e

end Circle

section Psi

variable {q : Type*} [Fintype q]

omit [DecidableEq d] in
/-- `Ψ` is a polynomial, holomorphic everywhere. -/
private theorem analyticAt_psi_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (p : ℂ × ((q → ℂ) × (q → ℂ))) :
    AnalyticAt ℂ (psi_gs ξ ξ' W V ψW ψV) p := by
  -- the coordinates `σ`, `x₁ j`, `x₂ j` are continuous linear maps
  have h0 : AnalyticAt ℂ (fun x : ℂ × ((q → ℂ) × (q → ℂ)) => x.1) p :=
    (ContinuousLinearMap.fst ℂ ℂ ((q → ℂ) × (q → ℂ))).analyticAt p
  have h1 : ∀ j, AnalyticAt ℂ (fun x : ℂ × ((q → ℂ) × (q → ℂ)) => x.2.1 j) p := fun j =>
    ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ ℂ ((q → ℂ) × (q → ℂ))))).analyticAt p
  have h2 : ∀ j, AnalyticAt ℂ (fun x : ℂ × ((q → ℂ) × (q → ℂ)) => x.2.2 j) p := fun j =>
    ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ ℂ ((q → ℂ) × (q → ℂ))))).analyticAt p
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun k => ?_
  simp only [psi_gs, wedge_gs, phiT_gs, rowN_gs, dotProduct, cv_gs]
  fun_prop

omit [DecidableEq d] in
/-- `Ψ(σ, ·)` is affine: `Ψ(σ, x) = Ψ(σ, 0) + ∑_j (x₁ j P_j(σ) + x₂ j Q_j(σ))`. -/
private theorem psi_decomp_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (σ : ℂ) (x : (q → ℂ) × (q → ℂ)) :
    psi_gs ξ ξ' W V ψW ψV (σ, x) = psi_gs ξ ξ' W V ψW ψV (σ, 0)
      + ∑ j, (x.1 j • coefP_gs ξ ξ' ψV j σ + x.2 j • coefQ_gs ξ ξ' W V ψW j σ) := by
  funext i k
  simp only [psi_gs, wedge_gs, phiT_gs, coefP_gs, coefQ_gs, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    cv_gs, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The linear part of `Ψ(σ, ·)`. -/
private noncomputable def linPsi_gs (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (σ : ℂ) :
    (q → ℂ) × (q → ℂ) →L[ℂ] (d → d → ℂ) :=
  ∑ j, (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)).smulRight
      (coefP_gs ξ ξ' ψV j σ)
    + ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _)).smulRight
      (coefQ_gs ξ ξ' W V ψW j σ))

omit [DecidableEq d] in
/-- The derivatives of `Ψ(σ, ·)` at `0` along the two entries of unit `j` are `P_j(σ)` and
`Q_j(σ)`. -/
private theorem fderiv_psi_gs [DecidableEq q] (ξ ξ' : d → ℝ) (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (σ : ℂ) (j : q) :
    fderiv ℂ (fun x : (q → ℂ) × (q → ℂ) => psi_gs ξ ξ' W V ψW ψV (σ, x)) 0
        (Pi.single j 1, 0) = coefP_gs ξ ξ' ψV j σ ∧
      fderiv ℂ (fun x : (q → ℂ) × (q → ℂ) => psi_gs ξ ξ' W V ψW ψV (σ, x)) 0
        (0, Pi.single j 1) = coefQ_gs ξ ξ' W V ψW j σ := by
  have e : (fun x : (q → ℂ) × (q → ℂ) => psi_gs ξ ξ' W V ψW ψV (σ, x))
      = fun x => psi_gs ξ ξ' W V ψW ψV (σ, 0) + linPsi_gs ξ ξ' W V ψW ψV σ x := by
    funext x
    rw [psi_decomp_gs]
    simp [linPsi_gs]
  have hd : fderiv ℂ (fun x : (q → ℂ) × (q → ℂ) => psi_gs ξ ξ' W V ψW ψV (σ, x)) 0
      = linPsi_gs ξ ξ' W V ψW ψV σ := by
    rw [e]
    exact ((linPsi_gs ξ ξ' W V ψW ψV σ).hasFDerivAt.const_add _).fderiv
  rw [hd]
  constructor <;> simp [linPsi_gs, Pi.single_apply]

end Psi

omit [DecidableEq d] in
/-- **The separation (Steps 2–4 of the proof of Lemma 3.2):** if `Ψ(1/t, x(t)) = 0` for large
`t`, where the units have distinct rates, then `Ψ(s, 0) = 0` and the coefficients `P_j(s)`,
`Q_j(s)` of all units vanish for `s ∈ (0, 1]`; the units are taken in increasing order of
their rates (`gelu_path_zero`, `gelu_path_unit`). -/
private theorem units_zero_gs {q : Type*} [Fintype q] [DecidableEq q] (ξ ξ' : d → ℝ)
    (W : Matrix d q ℝ) (V : Matrix q d ℝ) (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ)
    (ω : q → ℂ) (hω : ∀ j, |(ω j).im| < (ω j).re)
    (hinj : Function.Injective fun j => (ω j).re ^ 2 - (ω j).im ^ 2)
    (h47 : ∀ᶠ t : ℝ in atTop, psi_gs ξ ξ' W V ψW ψV (((t : ℂ))⁻¹, geluGap 1 ω t) = 0) :
    (∀ s : ℝ, 0 < s → s ≤ 1 → psi_gs ξ ξ' W V ψW ψV ((s : ℂ), 0) = 0) ∧
      ∀ j, ∀ s : ℝ, 0 < s → s ≤ 1 →
        coefP_gs ξ ξ' ψV j (s : ℂ) = 0 ∧ coefQ_gs ξ ξ' W V ψW j (s : ℂ) = 0 := by
  have hΨ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x : (q → ℂ) × (q → ℂ), ‖x‖ ≤ 1 →
      AnalyticAt ℂ (psi_gs ξ ξ' W V ψW ψV) ((s : ℂ), x) :=
    fun s _ _ x _ => analyticAt_psi_gs ξ ξ' W V ψW ψV _
  -- Step 1: `Ψ(s, 0) = 0`
  have h0 := gelu_path_zero ω hω 1 (psi_gs ξ ξ' W V ψW ψV) one_pos hΨ h47
  refine ⟨h0, ?_⟩
  -- the units in increasing order of their rates
  set r : q → ℝ := fun j => (ω j).re ^ 2 - (ω j).im ^ 2 with hr
  have : IsTrans q (fun i j => r i < r j) := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl (fun i j : q => r i < r j) := ⟨fun _ => lt_irrefl _⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl (fun i j : q => r i < r j)
  intro j
  refine WellFounded.induction (C := fun j => ∀ s : ℝ, 0 < s → s ≤ 1 →
    coefP_gs ξ ξ' ψV j (s : ℂ) = 0 ∧ coefQ_gs ξ ξ' W V ψW j (s : ℂ) = 0) hwf j ?_
  intro j ih
  -- every other unit outside `A = {i | r_i < r_j}` has a larger rate
  have hrate : ∀ i, i ∉ {i | r i < r j} → i ≠ j →
      (ω j).re ^ 2 - (ω j).im ^ 2 < (ω i).re ^ 2 - (ω i).im ^ 2 := by
    intro i hi hij
    simp only [Set.mem_ofPred_eq, not_lt] at hi
    exact lt_of_le_of_ne hi fun e => hij (hinj e.symm)
  -- on the points supported in `A`, `Ψ(s, ·)` vanishes by Step 1 and the induction hypothesis
  have hA : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : (q → ℂ) × (q → ℂ), ‖x‖ ≤ 1 →
      (∀ i, i ∉ {i | r i < r j} → x.1 i = 0 ∧ x.2 i = 0) →
        psi_gs ξ ξ' W V ψW ψV ((s : ℂ), x) = 0 := by
    intro s hs0 hs1 x _ hx
    rw [psi_decomp_gs, h0 s hs0 hs1, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ {i | r i < r j}
    · obtain ⟨hP, hQ⟩ := ih i hi s hs0 hs1
      rw [hP, hQ, smul_zero, smul_zero, add_zero]
    · obtain ⟨h1, h2⟩ := hx i hi
      rw [h1, h2, zero_smul, zero_smul, add_zero]
  have hu := gelu_path_unit ω hω one_ne_zero (psi_gs ξ ξ' W V ψW ψV) one_pos hΨ h47
    {i | r i < r j} j (by simp) hrate hA
  intro s hs0 hs1
  obtain ⟨hP, hQ⟩ := hu s hs0 hs1
  obtain ⟨e1, e2⟩ := fderiv_psi_gs ξ ξ' W V ψW ψV (s : ℂ) j
  exact ⟨e1 ▸ hP, e2 ▸ hQ⟩

section Real

omit [DecidableEq d] in
/-- A real row `u` with `u ∧ (α ξ + iβ ξ') = 0`, `α, β ≠ 0`, `ξ, ξ'` orthonormal, is zero:
`u ∧ ξ = u ∧ ξ' = 0` makes `u` a multiple of `ξ` and of `ξ'`. -/
private theorem eq_zero_of_wedge_gs (ξ ξ' : d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) (hξ' : ξ' ⬝ᵥ ξ' = 1)
    (hξξ' : ξ ⬝ᵥ ξ' = 0) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (u : d → ℝ)
    (h : wedge_gs (cv_gs u) (fun i => ((α * ξ i : ℝ) : ℂ) + Complex.I * ((β * ξ' i : ℝ) : ℂ))
      = 0) : u = 0 := by
  -- the real and imaginary parts of the entries: `u ∧ ξ = 0` and `u ∧ ξ' = 0`
  have hre : ∀ i k, u i * ξ k = u k * ξ i := by
    intro i k
    have e := congrArg Complex.re (congrFun (congrFun h i) k)
    simp only [wedge_gs, cv_gs, Pi.zero_apply, Complex.sub_re, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.mul_im] at e
    have : α * (u i * ξ k - u k * ξ i) = 0 := by linear_combination e
    have := (mul_eq_zero.1 this).resolve_left hα
    linarith
  have him : ∀ i k, u i * ξ' k = u k * ξ' i := by
    intro i k
    have e := congrArg Complex.im (congrFun (congrFun h i) k)
    simp only [wedge_gs, cv_gs, Pi.zero_apply, Complex.sub_im, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im, Complex.mul_im] at e
    have : β * (u i * ξ' k - u k * ξ' i) = 0 := by linear_combination e
    have := (mul_eq_zero.1 this).resolve_left hβ
    linarith
  -- `u = (u ξ) ξ` and `u = (u ξ') ξ'`
  have hmul : ∀ (e : d → ℝ), e ⬝ᵥ e = 1 → (∀ i k, u i * e k = u k * e i) →
      ∀ i, u i = (u ⬝ᵥ e) * e i := by
    intro e he hue i
    calc u i = u i * (e ⬝ᵥ e) := by rw [he, mul_one]
      _ = ∑ k, u i * e k * e k := by simp only [dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ k, u k * e i * e k := Finset.sum_congr rfl fun k _ => by rw [hue i k]
      _ = (u ⬝ᵥ e) * e i := by
          simp only [dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
  have h1 := hmul ξ hξ hre
  have h2 := hmul ξ' hξ' him
  -- `u ξ = (u ξ')(ξ' ξ) = 0`
  have h0 : u ⬝ᵥ ξ = 0 := by
    have : u = (u ⬝ᵥ ξ') • ξ' := funext fun i => by rw [h2 i]; rfl
    rw [this, smul_dotProduct, dotProduct_comm ξ' ξ, hξξ', smul_zero]
  funext i
  rw [h1 i, h0, zero_mul]; rfl

omit [DecidableEq d] in
/-- `N₀(1/2) = (√d/2)((5/4) ξ + i (3/4) ξ')`. -/
private theorem rowN_half_gs (ξ ξ' : d → ℝ) :
    rowN_gs ξ ξ' ((1 / 2 : ℝ) : ℂ) = fun i =>
      ((Real.sqrt (Fintype.card d) / 2 * (5 / 4) * ξ i : ℝ) : ℂ)
        + Complex.I * ((Real.sqrt (Fintype.card d) / 2 * (3 / 4) * ξ' i : ℝ) : ℂ) := by
  funext i
  simp only [rowN_gs]
  push_cast
  ring

omit [DecidableEq d] in
/-- `N₀(1/2) c = (√d/2)((5/4) ξc + i (3/4) ξ'c)`. -/
private theorem rowN_half_dot_gs (ξ ξ' c : d → ℝ) :
    rowN_gs ξ ξ' ((1 / 2 : ℝ) : ℂ) ⬝ᵥ cv_gs c =
      ((Real.sqrt (Fintype.card d) / 2 * (5 / 4) * (ξ ⬝ᵥ c) : ℝ) : ℂ)
        + Complex.I * ((Real.sqrt (Fintype.card d) / 2 * (3 / 4) * (ξ' ⬝ᵥ c) : ℝ) : ℂ) := by
  set R := Real.sqrt (Fintype.card d) / 2
  have e : ∀ i, (((R * (5 / 4) * ξ i : ℝ) : ℂ) + Complex.I * ((R * (3 / 4) * ξ' i : ℝ) : ℂ))
      * cv_gs c i = ((R * (5 / 4) : ℝ) : ℂ) * ((ξ i : ℂ) * (c i : ℂ))
        + (Complex.I * ((R * (3 / 4) : ℝ) : ℂ)) * ((ξ' i : ℂ) * (c i : ℂ)) := fun i => by
    simp only [cv_gs]; push_cast; ring
  rw [rowN_half_gs, dotProduct, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← cast_dot_gs, ← cast_dot_gs]
  push_cast
  ring

omit [DecidableEq d] in
/-- The number `ω` of a column with `(ξ' c)² < (ξ c)²`: `|Im ω| < Re ω`, and its rate is
`(√d/2)² ((ξ c)² − (ξ' c)²)`. -/
private theorem omega_gs_props (ξ ξ' c : d → ℝ) (hd : 0 < Real.sqrt (Fintype.card d))
    (hc : (ξ' ⬝ᵥ c) ^ 2 < (ξ ⬝ᵥ c) ^ 2) :
    |(omega_gs ξ ξ' c).im| < (omega_gs ξ ξ' c).re ∧
      (omega_gs ξ ξ' c).re ^ 2 - (omega_gs ξ ξ' c).im ^ 2
        = (Real.sqrt (Fintype.card d) / 2) ^ 2 * ((ξ ⬝ᵥ c) ^ 2 - (ξ' ⬝ᵥ c) ^ 2) := by
  set R := Real.sqrt (Fintype.card d) / 2 with hR
  have hR0 : 0 < R := by positivity
  set A := ξ ⬝ᵥ c
  set B := ξ' ⬝ᵥ c
  -- `|B| < |A|`
  have hBA : |B| < |A| := sq_lt_sq.1 hc
  unfold omega_gs sgn_gs
  split_ifs with hA
  · simp only [one_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    rw [abs_of_pos hA] at hBA
    refine ⟨?_, by ring⟩
    simp only [zero_mul, sub_zero, mul_zero, zero_add, add_zero]
    rw [abs_mul, abs_of_pos hR0]
    exact mul_lt_mul_of_pos_left hBA hR0
  · have hA' : A < 0 := lt_of_le_of_ne (not_lt.1 hA) fun e => by
      rw [e, abs_zero] at hBA; exact absurd hBA (not_lt.2 (abs_nonneg _))
    simp only [neg_one_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im]
    rw [abs_of_neg hA'] at hBA
    refine ⟨?_, by ring⟩
    simp only [zero_mul, sub_zero, mul_zero, zero_add, one_mul, add_zero]
    rw [abs_neg, abs_mul, abs_of_pos hR0]
    nlinarith [mul_lt_mul_of_pos_left hBA hR0]

omit [DecidableEq d] in
/-- `d` is not empty when there is a unit row, so `√d > 0`. -/
private theorem sqrt_card_pos_gs {ξ : d → ℝ} (hξ : ξ ⬝ᵥ ξ = 1) :
    0 < Real.sqrt (Fintype.card d) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · simp [dotProduct] at hξ
  · exact Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

omit [DecidableEq d] in
/-- **Lemma 3.2 for one pair `(ξ, ξ')`:** every `ψ_{a_j}` vanishes and every `ψ_{c_j}` is
orthogonal to `ξ` and `ξ'`. -/
private theorem pair_gs {q : Type*} [Fintype q] (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (hV : ∀ j, V j ≠ 0)
    (h : ∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
      ∃ m : ℝ, blockDirRow gelu geluDeriv W V ψW ψV n = m • n)
    (ξ ξ' : d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) (hξ' : ξ' ⬝ᵥ ξ' = 1) (hξξ' : ξ ⬝ᵥ ξ' = 0)
    (hpos : ∀ j, (ξ' ⬝ᵥ Wᵀ j) ^ 2 < (ξ ⬝ᵥ Wᵀ j) ^ 2)
    (hinj : Function.Injective (fun j => (ξ ⬝ᵥ Wᵀ j) ^ 2 - (ξ' ⬝ᵥ Wᵀ j) ^ 2)) :
    ∀ j, ψV j = 0 ∧ ξ ⬝ᵥ ψWᵀ j = 0 ∧ ξ' ⬝ᵥ ψWᵀ j = 0 := by
  classical
  have hd := sqrt_card_pos_gs hξ
  set R := Real.sqrt (Fintype.card d) / 2 with hR
  have hR0 : 0 < R := by positivity
  -- the numbers `ω_j` of the units: `|Im ω_j| < Re ω_j`, with distinct rates
  have hω : ∀ j, |(omega_gs ξ ξ' (Wᵀ j)).im| < (omega_gs ξ ξ' (Wᵀ j)).re :=
    fun j => (omega_gs_props ξ ξ' (Wᵀ j) hd (hpos j)).1
  have hinjω : Function.Injective fun j =>
      (omega_gs ξ ξ' (Wᵀ j)).re ^ 2 - (omega_gs ξ ξ' (Wᵀ j)).im ^ 2 := by
    intro i j e
    simp only [(omega_gs_props ξ ξ' (Wᵀ _) hd (hpos _)).2] at e
    exact hinj (mul_left_cancel₀ (by positivity) e)
  -- `Ψ(1/t, x(t)) = 0` for `t ≥ 1`, from the wedge on the path
  have h47 : ∀ᶠ t : ℝ in atTop, psi_gs ξ ξ' W V ψW ψV (((t : ℂ))⁻¹,
      geluGap 1 (fun j => omega_gs ξ ξ' (Wᵀ j)) t) = 0 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have e := wedge_zero_gs W V ψW ψV h ξ ξ' hξ hξ' hξξ' t ht
    rw [wedge_path_gs ξ ξ' W V ψW ψV (by linarith)] at e
    exact (smul_eq_zero.1 e).resolve_left
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (by linarith)))
  obtain ⟨-, hunits⟩ := units_zero_gs ξ ξ' W V ψW ψV _ hω hinjω h47
  intro j
  obtain ⟨hP, hQ⟩ := hunits j (1 / 2) (by norm_num) (by norm_num)
  have hα : R * (5 / 4) ≠ 0 := by positivity
  have hβ : R * (3 / 4) ≠ 0 := by positivity
  -- `P_j = 0`: `ψ_{a_j} ∧ N₀(1/2) = 0`, so `ψ_{a_j} = 0`
  have hψV : ψV j = 0 := by
    rw [coefP_gs, neg_eq_zero, rowN_half_gs] at hP
    exact eq_zero_of_wedge_gs ξ ξ' hξ hξ' hξξ' hα hβ _
      (by simpa only [mul_assoc] using hP)
  -- `Q_j = 0` and `a_j ∧ N₀(1/2) ≠ 0`: `N₀(1/2) ψ_{c_j} = 0`
  have hc : rowN_gs ξ ξ' ((1 / 2 : ℝ) : ℂ) ⬝ᵥ cv_gs (ψWᵀ j) = 0 := by
    rw [coefQ_gs, neg_eq_zero] at hQ
    rcases smul_eq_zero.1 hQ with h1 | h1
    · refine (mul_eq_zero.1 h1).resolve_left ?_
      unfold sgn_gs; split_ifs <;> norm_num
    · rw [rowN_half_gs] at h1
      exact absurd (eq_zero_of_wedge_gs ξ ξ' hξ hξ' hξξ' hα hβ _
        (by simpa only [mul_assoc] using h1)) (hV j)
  rw [rowN_half_dot_gs] at hc
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
  refine ⟨hψV, ?_, ?_⟩
  · have : R * (5 / 4) * (ξ ⬝ᵥ ψWᵀ j) = 0 := by linear_combination hre
    exact (mul_eq_zero.1 this).resolve_left hα
  · have : R * (3 / 4) * (ξ' ⬝ᵥ ψWᵀ j) = 0 := by linear_combination him
    exact (mul_eq_zero.1 this).resolve_left hβ

omit [DecidableEq d] in
/-- **Step (6): one pair is enough.** The hypotheses on `(ξ, ξ')` are open, so they hold for
`(cos α ξ + sin α v, ξ')` with a unit row `v ⊥ ξ, ξ'` and small `α > 0`; then
`(cos α ξ + sin α v) ψ_{c_j} = 0` and `ξ ψ_{c_j} = 0` give `v ψ_{c_j} = 0`. -/
private theorem perp_gs {q : Type*} [Fintype q] (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (hV : ∀ j, V j ≠ 0)
    (h : ∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
      ∃ m : ℝ, blockDirRow gelu geluDeriv W V ψW ψV n = m • n)
    (ξ ξ' : d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1) (hξ' : ξ' ⬝ᵥ ξ' = 1) (hξξ' : ξ ⬝ᵥ ξ' = 0)
    (hpos : ∀ j, (ξ' ⬝ᵥ Wᵀ j) ^ 2 < (ξ ⬝ᵥ Wᵀ j) ^ 2)
    (hinj : Function.Injective (fun j => (ξ ⬝ᵥ Wᵀ j) ^ 2 - (ξ' ⬝ᵥ Wᵀ j) ^ 2))
    (v : d → ℝ) (hvv : v ⬝ᵥ v = 1) (hvξ : v ⬝ᵥ ξ = 0) (hvξ' : v ⬝ᵥ ξ' = 0) (j : q) :
    v ⬝ᵥ ψWᵀ j = 0 := by
  -- the rows `ξ_α = cos α ξ + sin α v`: `ξ_α c = cos α (ξ c) + sin α (v c)`
  have hdot : ∀ (α : ℝ) (c : d → ℝ), (Real.cos α • ξ + Real.sin α • v) ⬝ᵥ c
      = Real.cos α * (ξ ⬝ᵥ c) + Real.sin α * (v ⬝ᵥ c) := fun α c => by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  -- the hypotheses hold for `(ξ_α, ξ')` for all small `α`, by continuity
  have hev : ∀ᶠ α in 𝓝 (0 : ℝ), (∀ i, (ξ' ⬝ᵥ Wᵀ i) ^ 2
      < (Real.cos α * (ξ ⬝ᵥ Wᵀ i) + Real.sin α * (v ⬝ᵥ Wᵀ i)) ^ 2) ∧
      ∀ i k, i ≠ k → ((Real.cos α * (ξ ⬝ᵥ Wᵀ i) + Real.sin α * (v ⬝ᵥ Wᵀ i)) ^ 2
        - (ξ' ⬝ᵥ Wᵀ i) ^ 2) - ((Real.cos α * (ξ ⬝ᵥ Wᵀ k) + Real.sin α * (v ⬝ᵥ Wᵀ k)) ^ 2
        - (ξ' ⬝ᵥ Wᵀ k) ^ 2) ≠ 0 := by
    refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2
      fun k => ?_)
    · exact ContinuousAt.eventually_lt continuousAt_const (by fun_prop)
        (by simpa using hpos i)
    · by_cases hik : i = k
      · exact Eventually.of_forall fun _ h => absurd hik h
      · refine (ContinuousAt.eventually_ne (by fun_prop) ?_).mono fun _ h _ => h
        simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
        exact sub_ne_zero.2 fun e => hik (hinj e)
  obtain ⟨α, ⟨hpα, hdα⟩, hα0, hα1⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  -- `ξ_α` and `ξ'` are orthonormal
  have h1 : (Real.cos α • ξ + Real.sin α • v) ⬝ᵥ (Real.cos α • ξ + Real.sin α • v) = 1 := by
    rw [hdot, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, hξ, hvv, hvξ, dotProduct_comm ξ v, hvξ]
    simp only [smul_eq_mul]
    linear_combination Real.sin_sq_add_cos_sq α
  have h2 : (Real.cos α • ξ + Real.sin α • v) ⬝ᵥ ξ' = 0 := by
    rw [hdot, hξξ', hvξ']; ring
  have hp := pair_gs W V ψW ψV hV h _ ξ' h1 hξ' h2 (fun i => by rw [hdot]; exact hpα i)
    (fun i k e => by
      by_contra hik
      apply hdα i k hik
      simp only [hdot] at e
      linarith) j
  have hξc := (pair_gs W V ψW ψV hV h ξ ξ' hξ hξ' hξξ' hpos hinj j).2.1
  -- `sin α (v ψ_c) = 0` with `sin α > 0`
  have e := hp.2.1
  rw [hdot, hξc, mul_zero, zero_add] at e
  exact (mul_eq_zero.1 e).resolve_left (Real.sin_pos_of_pos_of_lt_pi hα0
    (by linarith [Real.pi_gt_three])).ne'

end Real

/-- **Lemma 3.2 of the note of 21 December 2026 (a GELU block on the sphere):** let no row of the
write `V` vanish, and let orthonormal rows `ξ, ξ'` have
`(ξ' c_j)² < (ξ c_j)²` for every column `c_j` of the read `W`, with the differences
`(ξ c_j)² − (ξ' c_j)²` pairwise distinct. If the derivative of the GELU block along `(ψW, ψV)`
is, at every row `n` with `n ⬝ n = d`, a multiple of `n`, then `ψW = 0` and `ψV = 0`. -/
theorem eq_zero_of_blockDirRow_gelu_parallel {q : Type*} [Fintype q]
    (W : Matrix d q ℝ) (V : Matrix q d ℝ)
    (ψW : Matrix d q ℝ) (ψV : Matrix q d ℝ) (hV : ∀ j, V j ≠ 0)
    (hξ : ∃ ξ ξ' : d → ℝ, ξ ⬝ᵥ ξ = 1 ∧ ξ' ⬝ᵥ ξ' = 1 ∧ ξ ⬝ᵥ ξ' = 0 ∧
      (∀ j, (ξ' ⬝ᵥ Wᵀ j) ^ 2 < (ξ ⬝ᵥ Wᵀ j) ^ 2) ∧
      Function.Injective (fun j => (ξ ⬝ᵥ Wᵀ j) ^ 2 - (ξ' ⬝ᵥ Wᵀ j) ^ 2))
    (h : ∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
      ∃ m : ℝ, blockDirRow gelu geluDeriv W V ψW ψV n = m • n) :
    ψW = 0 ∧ ψV = 0 := by
  classical
  obtain ⟨ξ, ξ', hξ1, hξ'1, hξξ', hpos, hinj⟩ := hξ
  have hpair := pair_gs W V ψW ψV hV h ξ ξ' hξ1 hξ'1 hξξ' hpos hinj
  -- every row `u ⊥ ξ, ξ'` is orthogonal to every `ψ_{c_j}` (normalize `u` and use `perp_gs`)
  have hu : ∀ (u : d → ℝ), u ⬝ᵥ ξ = 0 → u ⬝ᵥ ξ' = 0 → ∀ j, u ⬝ᵥ ψWᵀ j = 0 := by
    intro u huξ huξ' j
    by_cases h0 : u ⬝ᵥ u = 0
    · rw [dotProduct_self_eq_zero.1 h0, zero_dotProduct]
    have hpos' : 0 < u ⬝ᵥ u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)) (Ne.symm h0)
    set c := (Real.sqrt (u ⬝ᵥ u))⁻¹ with hc
    have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos').ne'
    have hcc : c * c * (u ⬝ᵥ u) = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt hpos'.le, inv_mul_cancel₀ hpos'.ne']
    have e := perp_gs W V ψW ψV hV h ξ ξ' hξ1 hξ'1 hξξ' hpos hinj (c • u)
      (by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hcc])
      (by rw [smul_dotProduct, huξ, smul_zero]) (by rw [smul_dotProduct, huξ', smul_zero]) j
    rw [smul_dotProduct, smul_eq_mul] at e
    exact (mul_eq_zero.1 e).resolve_left hc0
  refine ⟨?_, ?_⟩
  · -- `ψ_{c_j} = 0`: split `e_i = (e_i ξ) ξ + (e_i ξ') ξ' + u` with `u ⊥ ξ, ξ'`
    funext i j
    set w : d → ℝ := Pi.single i 1
    set u := w - (w ⬝ᵥ ξ) • ξ - (w ⬝ᵥ ξ') • ξ'
    have huξ : u ⬝ᵥ ξ = 0 := by
      simp only [u, sub_dotProduct, smul_dotProduct, hξ1, dotProduct_comm ξ' ξ, hξξ',
        smul_eq_mul]
      ring
    have huξ' : u ⬝ᵥ ξ' = 0 := by
      simp only [u, sub_dotProduct, smul_dotProduct, hξ'1, hξξ', smul_eq_mul]
      ring
    have e := hu u huξ huξ' j
    simp only [u, sub_dotProduct, smul_dotProduct, (hpair j).2.1, (hpair j).2.2, smul_zero,
      sub_zero, w, single_dotProduct, one_mul] at e
    simpa using e
  · -- `ψ_{a_j} = 0`
    funext j i
    rw [(hpair j).1]
    rfl

end Skips
