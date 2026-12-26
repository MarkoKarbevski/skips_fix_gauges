import LinearHybrid.General.Chained
import LinearHybrid.General.GenericKernel
import LinearHybrid.General.Tangent
import LinearHybrid.Layers.RowMap

/-!
# Comparing coefficients behind a later part of the network

Paper, proof of Lemma 7: "Almost all pairs of choices of these with the same `f` at all tokens have
the same `y`, hence the same `ẏ`. We compare the coefficients of `f_j` and `f_j²`, and as no `ω_j`
is zero, `ξ_j` and `ψ_j` are constants", and at the end: "If `∑_j k_j ω_j = 0`, then `f` and `f + k`
give the same `y`, so `∑_j k_j ω̇_j = 0`. Hence there is a matrix `Z'` with `ω̇_j = ω_j Z'` for all
`j`."

Here `y = M(F) Ω` with a map `M` of the rows (`RowMap`), the matrix `Ω` in the place of `W_O`, and
the gated numbers `F`, which are free. After the layer follows a part `r` of the network whose
derivative `Dr(y)` is injective for some `y`.

* `generically_injective_after`: then it is injective at `y = M(F) Ω` for generic `F`.
* `eq_zero_of_after`: the comparison of the coefficients.
* `exists_pair_of_after`: the matrix `Z'`, a pair of equation (13) of the later part.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-- A function that is analytic and vanishes at generic points vanishes everywhere. -/
theorem eq_zero_of_generically {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E} (hf : AnalyticOnNhd ℝ f Set.univ)
    (h : Generically fun x => f x = 0) (x : P) : f x = 0 := by
  obtain ⟨g, hg, ⟨x₀, hx₀⟩, hgf⟩ := h
  -- `f` vanishes near `x₀`
  have h1 : ∀ᶠ y in 𝓝 x₀, f y = 0 := by
    filter_upwards [(hg x₀ (Set.mem_univ _)).continuousAt.eventually_ne hx₀] with y hy
    exact hgf y hy
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀) h1
    (Set.mem_univ x)

variable {m : ℝ → (J → ℝ) → J → ℝ} {Ω : Matrix J d ℝ} {r : Rest T d}

/-- **The derivative of the later part of the network is injective at the output of the layer,** for
generic gated numbers `F`. -/
theorem generically_injective_after (hr : r.Analytic) (hreg : r.Regular) (hm : RowMap m)
    (hΩ : Function.Surjective fun k : J → ℝ => k ᵥ* Ω) :
    Generically fun F : Matrix T J ℝ =>
      Function.Injective (fderiv ℝ r.B (onRows (m 1) F * Ω)) := by
  obtain ⟨h₀, hh₀⟩ := hreg
  obtain ⟨g, hg, ⟨y₀, hy₀⟩, hgi⟩ := generically_injective (P := Matrix T d ℝ)
    (fun y => (fderiv ℝ r.B y).toLinearMap)
    (fun u y hy => analyticAt_fderiv_apply (hr.output y hy) analyticAt_id analyticAt_const)
      (p₀ := h₀) hh₀
  have h1 : AnalyticOnNhd ℝ (fun X : Matrix T J ℝ => g (X * Ω)) Set.univ := fun X _ =>
    (hg _ (Set.mem_univ _)).comp_of_eq (analyticAt_matrix_mul analyticAt_id analyticAt_const) rfl
  refine ⟨fun F => g (onRows (m 1) F * Ω), fun F hF => ?_, ?_, fun F hF => hgi _ hF⟩
  · exact (h1 _ (Set.mem_univ _)).comp_of_eq (hm.analyticOnNhd_onRows F hF) rfl
  · by_contra hall
    push Not at hall
    -- `g` vanishes at all products `X Ω`, and every matrix is such a product
    have h2 := hm.eq_zero_of_comp h1 hall
    choose k hk using fun t => hΩ (y₀ t)
    have h3 := h2 (Matrix.of k)
    have h4 : (Matrix.of k : Matrix T J ℝ) * Ω = y₀ := funext fun t => hk t
    rw [h4] at h3
    exact hy₀ h3

/-- **The comparison of the coefficients of `f_j` and `f_j²`.** -/
theorem eq_zero_of_after (hr : r.Analytic) (hreg : r.Regular) (hm : RowMap m)
    (hΩ : Function.Surjective fun k : J → ℝ => k ᵥ* Ω) (hΩ0 : ∀ j, Ω j ≠ 0) {ξ ψ : T → J → ℝ}
    (h : ∀ F : Matrix T J ℝ, fderiv ℝ r.B (onRows (m 1) F * Ω)
      (rowsMove (m 1) F (Matrix.of fun t j => ξ t j * F t j - ψ t j * F t j ^ 2) * Ω) = 0) :
    ξ = 0 ∧ ψ = 0 := by
  classical
  let F' : Matrix T J ℝ → Matrix T J ℝ := fun F =>
    Matrix.of fun t j => ξ t j * F t j - ψ t j * F t j ^ 2
  have hF' : AnalyticOnNhd ℝ F' Set.univ := fun F _ => analyticAt_matrix fun t j => by
    have h1 : AnalyticAt ℝ (fun F : Matrix T J ℝ => F t j) F := analyticAt_entry analyticAt_id t j
    exact (analyticAt_const.fun_mul h1).fun_sub (analyticAt_const.fun_mul (h1.fun_pow 2))
  -- the motion of the output vanishes for generic `F`, hence for all
  have h1 : ∀ F : Matrix T J ℝ, rowsMove (m 1) F (F' F) * Ω = 0 := by
    refine eq_zero_of_generically (fun F hF => ?_) ((generically_injective_after hr hreg hm hΩ).mono
      fun F hF => hF ((h F).trans (map_zero _).symm))
    refine analyticAt_matrix_mul (analyticAt_pi_iff.2 fun t => ?_) analyticAt_const
    exact analyticAt_fderiv_apply (b := fun F : Matrix T J ℝ => F t) (c := fun F => F' F t)
      (hm.analytic_one (F t) (Set.mem_univ _)) (analyticAt_pi_iff.1 analyticAt_id t)
        (analyticAt_pi_iff.1 (hF' F hF) t)
  -- gated numbers with one entry `s` that is not zero
  have h2 : ∀ t j s, ξ t j * s - ψ t j * s ^ 2 = 0 := by
    intro t j s
    let F : Matrix T J ℝ := Matrix.of fun t' => if t' = t then Pi.single j s else 0
    have e1 : F t = Pi.single j s := ite_eq_left rfl
    have e2 : F' F t = Pi.single j (ξ t j * s - ψ t j * s ^ 2) := by
      funext l
      show ξ t l * F t l - ψ t l * F t l ^ 2 = _
      rw [e1]
      by_cases hl : l = j
      · subst hl
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
        ring
    have h3 : (rowsMove (m 1) F (F' F) t) ᵥ* Ω = 0 := congrFun (h1 F) t
    rw [rowsMove_apply, e1, e2] at h3
    -- only the entry `j` of the motion is left
    have h4 : fderiv ℝ (m 1) (Pi.single j s) (Pi.single j (ξ t j * s - ψ t j * s ^ 2)) = 0 := by
      have h5 : fderiv ℝ (m 1) (Pi.single j s) (Pi.single j (ξ t j * s - ψ t j * s ^ 2))
          = Pi.single j (fderiv ℝ (m 1) (Pi.single j s)
            (Pi.single j (ξ t j * s - ψ t j * s ^ 2)) j) := by
        funext l
        by_cases hl : l = j
        · subst hl
          rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hl]
          exact hm.single j s _ l hl
      rw [h5, single_vecMul] at h3
      have h6 := (smul_eq_zero.1 h3).resolve_right (hΩ0 j)
      rw [h5, h6, Pi.single_zero]
    have h7 := hm.injective _ (h4.trans (map_zero _).symm)
    have h8 := congrFun h7 j
    rwa [Pi.single_eq_same] at h8
  refine ⟨funext fun t => funext fun j => ?_, funext fun t => funext fun j => ?_⟩
  · have h3 := h2 t j 1
    have h4 := h2 t j (-1)
    show ξ t j = 0
    linarith
  · have h3 := h2 t j 1
    have h4 := h2 t j (-1)
    show ψ t j = 0
    linarith

/-- **The matrix `Z'` of Lemma 7:** if the later part of the network does not see the motion `M(F)
X` of the output `M(F) Ω`, up to a direction `u` of its own weights, then `X = Ω Z'`, and `(Z', u)`
is a pair of equation (13). -/
theorem exists_pair_of_after [Nonempty T] (hr : r.Analytic) (hreg : r.Regular) (hm : RowMap m)
    (hΩ : Function.Surjective fun k : J → ℝ => k ᵥ* Ω) {X : Matrix J d ℝ} {u : r.U}
    (h : ∀ F : Matrix T J ℝ, fderiv ℝ r.B (onRows (m 1) F * Ω) (onRows (m 1) F * X)
      + r.R (onRows (m 1) F * Ω) u = 0) :
    ∃ Z' : Matrix d d ℝ, X = Ω * Z' ∧ (Z', u) ∈ r.pairs := by
  classical
  obtain ⟨t⟩ := ‹Nonempty T›
  -- the same for all matrices in the place of `M(F)`
  have h1 : ∀ F : Matrix T J ℝ, fderiv ℝ r.B (F * Ω) (F * X) + r.R (F * Ω) u = 0 := by
    refine hm.eq_zero_of_comp (g := fun F => fderiv ℝ r.B (F * Ω) (F * X) + r.R (F * Ω) u)
      (fun F _ => ?_) h
    have e1 : AnalyticAt ℝ (fun F : Matrix T J ℝ => F * Ω) F :=
      analyticAt_matrix_mul analyticAt_id analyticAt_const
    have e2 : AnalyticAt ℝ (fun F : Matrix T J ℝ => F * X) F :=
      analyticAt_matrix_mul analyticAt_id analyticAt_const
    exact (analyticAt_fderiv_apply (hr.output _ (Set.mem_univ _)) e1 e2).fun_add
      ((hr.motion u _ (Set.mem_univ _)).comp_of_eq e1 rfl)
  -- `k Ω = 0` implies `k X = 0`
  obtain ⟨F₀, hF₀⟩ := (generically_injective_after hr hreg hm hΩ).exists_mem
  have h2 : ∀ k : J → ℝ, k ᵥ* Ω = 0 → k ᵥ* X = 0 := by
    intro k hk
    let k' : Matrix T J ℝ := Matrix.of fun t' => if t' = t then k else 0
    have e1 : k' * Ω = 0 := by
      refine funext fun t' => ?_
      show (if t' = t then k else 0) ᵥ* Ω = 0
      split_ifs
      · exact hk
      · exact zero_vecMul _
    have h3 := h1 (onRows (m 1) F₀ + k')
    have h4 := h1 (onRows (m 1) F₀)
    rw [Matrix.add_mul, e1, add_zero, Matrix.add_mul, map_add, add_right_comm, h4, zero_add] at h3
    have h5 : k' * X = 0 := hF₀ (h3.trans (map_zero _).symm)
    have h6 : (if t = t then k else 0) ᵥ* X = 0 := congrFun h5 t
    rwa [ite_eq_left rfl] at h6
  -- a right inverse of `k ↦ k Ω`
  choose k hk using fun i : d => hΩ (Pi.single i 1)
  have e2 : (Matrix.of k : Matrix d J ℝ) * Ω = 1 := by
    refine Matrix.ext fun i l => ?_
    have h3 : (k i ᵥ* Ω) l = (Pi.single i 1 : d → ℝ) l := congrFun (hk i) l
    rw [Matrix.one_apply]
    refine h3.trans ?_
    rw [Pi.single_apply]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
  have hX : X = Ω * (Matrix.of k * X) := by
    refine funext fun j => ?_
    have h3 : (Pi.single j 1 - Pi.single j 1 ᵥ* (Ω * Matrix.of k) : J → ℝ) ᵥ* Ω = 0 := by
      rw [sub_vecMul, vecMul_vecMul, Matrix.mul_assoc, e2, Matrix.mul_one, sub_self]
    have h4 := h2 _ h3
    rw [sub_vecMul, vecMul_vecMul, Matrix.mul_assoc, sub_eq_zero, single_one_vecMul,
      single_one_vecMul] at h4
    exact h4
  refine ⟨Matrix.of k * X, hX, fun y => ?_⟩
  have h3 := h1 (y * Matrix.of k)
  rw [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.mul_assoc] at h3
  exact h3

end LinearHybrid
