import LinearHybrid.Layers.GatedChained
import MoE.Pull

/-!
# The step for networks without skips, for layers in which a token uses some of the units

The induction for networks without skips (`LinearHybrid/Layers/GatedStep.lean`, `GoodWeights.lean`,
`GatedForm.lean`) treats a layer `y_t = ∑_j SiLU(v_t c_j) p_tj ω_j` with free numbers in its gates.
There no number `p_tj` vanishes for all inputs, and every `p_tj` depends on earlier tokens. In a
mixture of experts neither holds: `p_tj = 0` if the token `t` does not use the unit `j`, and `p_tj`
depends on the row `v_t` only. Here is the step under the following conditions. The unit `j` is
*active* at the token `t` if `al t j`, and `p_tj = 0` for all other `t, j`.

* `SecondOrder`: **the gates cannot follow the numbers:** an equation
  `v̇_t c_j + v_t ċ_j = ψ_tj p_tj(v) (v_t c_j)` for all inputs `v` and all active `t, j`, with the
  tangent `v̇` of `v`, implies `ψ_tj = 0` for some token `t`, for every `j`.
* `passes`: if `ṗ_tj = ξ_tj p_tj` for all inputs and all active `t, j`, then `ξ_tj` depends on `j`
  only.
* `onto`: the rows `ω_j` of the units that are active at a token span `ℝ^d`.
* `link`: let `k Ω = 0` imply `k X = 0` for all rows `k` of numbers of units that are active at one
  token. Then `X = Ω Z'` with *one* matrix `Z'` for all tokens.

`ActiveWeights` collects the conditions. The step is then that of the files above:

* `ActiveWeights.count`: the space of equation (13) with free numbers;
* `ActiveWeights.exists_injective`: condition (G1);
* `chained_of_activeWeights`: whatever comes after the layer, there are weights of the layer with
  which the induction goes on.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-- **The gates cannot follow the numbers** (see the header). -/
def SecondOrder (K : Core T J) (G : Gate J) (al : T → J → Prop) (θ : K.Wt d) (φ : G.Wt d) : Prop :=
  ∀ (χ : Normalization) (Z : Matrix d d ℝ) (c' : Matrix d J ℝ) (ψ : T → J → ℝ),
    (∀ v t j, al t j → (tangent χ Z v * G.col φ + v * c') t j
      = ψ t j * (K.val θ v t j * (v * G.col φ) t j)) → ∀ j, ∃ t, ψ t j = 0

/-- A row of numbers of units that are active at the token `t`. -/
def Supported (al : T → J → Prop) (t : T) (k : J → ℝ) : Prop := ∀ j, ¬ al t j → k j = 0

/-- **What the step uses of the weights of a layer** (see the header): `θ` are the weights of the
core, `φ` those of the gates, and `Ω` is the matrix in the place of `W_O`. -/
structure ActiveWeights (K : Core T J) (G : Gate J) (al : T → J → Prop) (θ : K.Wt d) (φ : G.Wt d)
    (Ω : Matrix J d ℝ) (s₁ s₂ : ℕ) : Prop where
  pairs : Module.finrank ℝ (K.constPairs θ) ≤ s₁
  still : Module.finrank ℝ (G.still φ) ≤ s₂
  dead : ∀ t j, ¬ al t j → ∀ (θ' : K.Wt d) v, K.val θ' v t j = 0
  value : ∀ t j, al t j → ∃ v, K.val θ v t j ≠ 0
  second : SecondOrder K G al θ φ
  passes : ∀ (η : K.Wt d) (ξ : T → J → ℝ),
    (∀ v t j, al t j → K.dot θ v η t j = ξ t j * K.val θ v t j) →
      ∃ ϑ : J → ℝ, ∀ t j, al t j → ξ t j = ϑ j
  rates : ∃ y : d → ℝ, (∀ j, 0 < (y ᵥ* G.col φ) j) ∧ LinearIndependent ℚ (y ᵥ* G.col φ)
  onto : ∀ t (y : d → ℝ), ∃ k, Supported al t k ∧ k ᵥ* Ω = y
  link : ∀ X : Matrix J d ℝ, (∀ t k, Supported al t k → k ᵥ* Ω = 0 → k ᵥ* X = 0) →
    ∃ Z' : Matrix d d ℝ, X = Ω * Z'
  rows : ∀ j, Ω j ≠ 0
  push : ∃ v ς, Function.Injective (pushMap K G .silu (fun _ x => x) θ φ Ω v ς)

/-! ### The maps of the library without a map of the rows -/

section Maps

variable {K : Core T J} {G : Gate J} {χ : Normalization} {θ : K.Wt d} {φ : G.Wt d}
  {Ω : Matrix J d ℝ} {r : Rest T d}

omit [Fintype T] [Fintype J] in
private theorem rowsMove_id (F F' : Matrix T J ℝ) : rowsMove (fun x : J → ℝ => x) F F' = F' :=
  funext fun t => by
    rw [rowsMove_apply, fderiv_fun_id]
    rfl

omit [Fintype T] in
private theorem stepMap_id (p : ℝ × Matrix T d ℝ × (T × J → ℝ))
    (x : Matrix T d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :
    stepMap K G .silu (fun _ x => x) χ θ φ Ω r p x
      = fderiv ℝ r.B (stepNum K G .silu χ θ φ p * Ω)
          (gatedMove K G .silu θ φ p.1 (χ.map p.2.1) p.2.2 (x.1, x.2.1.1) * Ω
            + p.1 • (stepNum K G .silu χ θ φ p * x.2.1.2))
        + p.1 • r.R (stepNum K G .silu χ θ φ p * Ω) x.2.2 := by
  show fderiv ℝ r.B _ (rowsMove (fun x : J → ℝ => x) _ _ * Ω + _) + _ = _
  rw [rowsMove_id]
  rfl

/-- The left side of equation (14) is analytic, for all numbers of the gates. -/
private theorem analyticAt_stepMap_id (hχ : χ.Pos) (hK : K.Analytic) (hr : r.Analytic)
    {p : ℝ × Matrix T d ℝ × (T × J → ℝ)}
    {w : ℝ × Matrix T d ℝ × (T × J → ℝ) → Matrix T d ℝ} (hw : AnalyticAt ℝ w p)
    (η : (K.Wt d × G.Wt d) × Matrix J d ℝ) (u : r.U) :
    AnalyticAt ℝ (fun p => stepMap K G .silu (fun _ x => x) χ θ φ Ω r p (w p, η, u)) p := by
  simp only [stepMap_id]
  have hv : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => χ.map p.2.1) p :=
    (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_fst.comp analyticAt_snd) rfl
  have hς : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hF := analyticAt_stepNum (G := G) (a := .silu) (θ := θ) (φ := φ) hχ hK p
  have hy : AnalyticAt ℝ (fun p => stepNum K G .silu χ θ φ p * Ω) p :=
    analyticAt_matrix_mul hF analyticAt_const
  have hF' : AnalyticAt ℝ
      (fun p => gatedMove K G .silu θ φ p.1 (χ.map p.2.1) p.2.2 (w p, η.1)) p :=
    analyticAt_gatedMove hK analyticAt_fst hv hς hw η.1
  have h1 := analyticAt_fderiv_apply (b := fun p => stepNum K G .silu χ θ φ p * Ω)
    (hr.output _ (Set.mem_univ _)) hy
      ((analyticAt_matrix_mul hF' (analyticAt_const (v := Ω))).fun_add
        (analyticAt_fst.fun_smul (analyticAt_matrix_mul hF (analyticAt_const (v := η.2)))))
  exact h1.fun_add (analyticAt_fst.fun_smul ((hr.motion u _ (Set.mem_univ _)).comp_of_eq hy rfl))

private theorem analyticAt_countMap_id (hχ : χ.Pos) (hK : K.Analytic) (hr : r.Analytic)
    (p : ℝ × Matrix T d ℝ × (T × J → ℝ))
    (x : Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :
    AnalyticAt ℝ (fun p => countMap K G .silu (fun _ x => x) χ θ φ Ω r p x) p := by
  have h1 : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  exact analyticAt_stepMap_id hχ hK hr (w := fun p =>
    fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 (p.2.1 * x.1))
      (analyticAt_fderiv_apply (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)) h1
        (analyticAt_matrix_mul h1 analyticAt_const)) x.2.1 x.2.2

private theorem analyticAt_regularMap_id (hχ : χ.Pos) (hK : K.Analytic) (hr : r.Analytic)
    (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) (x : Matrix T d ℝ) :
    AnalyticAt ℝ (fun p => regularMap K G .silu (fun _ x => x) χ θ φ Ω r p x) p :=
  analyticAt_stepMap_id hχ hK hr (w := fun p =>
    fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) p.2.1 x)
      (analyticAt_fderiv_apply (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _))
        (analyticAt_fst.comp analyticAt_snd) analyticAt_const) 0 0

omit [Fintype T] in
/-- `countMap` for `μ = 1`. -/
private theorem countMap_one_id (h : Matrix T d ℝ) (ς : T × J → ℝ)
    (x : Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :
    countMap K G .silu (fun _ x => x) χ θ φ Ω r (1, h, ς) x
      = fderiv ℝ r.B (gatedVal K G .silu θ φ (χ.map h) ς * Ω)
          (gatedMove K G .silu θ φ 1 (χ.map h) ς
              (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h (h * x.1), x.2.1.1) * Ω
            + gatedVal K G .silu θ φ (χ.map h) ς * x.2.1.2)
        + r.R (gatedVal K G .silu θ φ (χ.map h) ς * Ω) x.2.2 := by
  refine (stepMap_id (1, h, ς)
    (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h (h * x.1), x.2)).trans ?_
  show fderiv ℝ r.B _ (_ + (1 : ℝ) • _) + (1 : ℝ) • _ = _
  rw [one_smul, one_smul]
  rfl

end Maps

/-! ### Numbers of active units behind a later part of the network -/

section After

open Classical in
/-- The numbers of `F` at the active units, and `0` elsewhere. -/
noncomputable def mask (al : T → J → Prop) : Matrix T J ℝ →ₗ[ℝ] Matrix T J ℝ where
  toFun F := Matrix.of fun t j => if al t j then F t j else 0
  map_add' F F' := by
    funext t j
    show (if al t j then F t j + F' t j else 0)
      = (if al t j then F t j else 0) + if al t j then F' t j else 0
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' c F := by
    funext t j
    show (if al t j then c * F t j else 0) = c * if al t j then F t j else 0
    split_ifs
    · rfl
    · exact (mul_zero _).symm

variable {al : T → J → Prop} {Ω : Matrix J d ℝ} {r : Rest T d}

omit [Fintype T] [Fintype J] in
theorem mask_supported (F : Matrix T J ℝ) (t : T) : Supported al t (mask al F t) := fun j hj => by
  classical
  exact ite_eq_right hj

omit [Fintype T] [Fintype J] in
theorem mask_of_supported {F : Matrix T J ℝ} (h : ∀ t, Supported al t (F t)) : mask al F = F := by
  classical
  refine funext fun t => funext fun j => ?_
  by_cases hj : al t j
  · exact ite_eq_left hj
  · exact (ite_eq_right hj).trans (h t j hj).symm

private theorem analyticAt_mask (F : Matrix T J ℝ) :
    AnalyticAt ℝ (fun F : Matrix T J ℝ => mask al F) F :=
  (LinearMap.toContinuousLinearMap (mask al)).analyticAt F

/-- The derivative of the later part of the network is injective at the output of the layer, for
generic numbers of the active units. -/
private theorem generically_injective_active (hr : r.Analytic) (hreg : r.Regular)
    (honto : ∀ t (y : d → ℝ), ∃ k, Supported al t k ∧ k ᵥ* Ω = y) :
    Generically fun F : Matrix T J ℝ => Function.Injective (fderiv ℝ r.B (mask al F * Ω)) := by
  obtain ⟨h₀, hh₀⟩ := hreg
  obtain ⟨g, hg, ⟨y₀, hy₀⟩, hgi⟩ := generically_injective (P := Matrix T d ℝ)
    (fun y => (fderiv ℝ r.B y).toLinearMap)
    (fun u y hy => analyticAt_fderiv_apply (hr.output y hy) analyticAt_id analyticAt_const)
      (p₀ := h₀) hh₀
  refine ⟨fun F => g (mask al F * Ω), fun F _ => ?_, ?_, fun F hF => hgi _ hF⟩
  · exact (hg _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_matrix_mul (analyticAt_mask F) analyticAt_const) rfl
  · choose k hk hk' using fun t => honto t (y₀ t)
    refine ⟨Matrix.of k, ?_⟩
    have h1 : mask al (Matrix.of k) = Matrix.of k := mask_of_supported hk
    have h2 : (Matrix.of k : Matrix T J ℝ) * Ω = y₀ := funext fun t => hk' t
    show g (mask al (Matrix.of k) * Ω) ≠ 0
    rw [h1, h2]
    exact hy₀

/-- **The comparison of the coefficients of `f_j` and `f_j²`** for the active units. -/
private theorem eq_zero_active (hr : r.Analytic) (hreg : r.Regular)
    (honto : ∀ t (y : d → ℝ), ∃ k, Supported al t k ∧ k ᵥ* Ω = y) (hΩ0 : ∀ j, Ω j ≠ 0)
    {ξ ψ : T → J → ℝ} (h : ∀ F : Matrix T J ℝ, (∀ t, Supported al t (F t)) →
      fderiv ℝ r.B (F * Ω) ((Matrix.of fun t j => ξ t j * F t j - ψ t j * F t j ^ 2) * Ω) = 0) :
    ∀ t j, al t j → ξ t j = 0 ∧ ψ t j = 0 := by
  classical
  -- the motion of the output vanishes for generic numbers, hence for all
  have h1 : ∀ F : Matrix T J ℝ, (Matrix.of fun t j => ξ t j * mask al F t j
      - ψ t j * mask al F t j ^ 2 : Matrix T J ℝ) * Ω = 0 := by
    refine eq_zero_of_generically (fun F _ => ?_) ((generically_injective_active hr hreg honto).mono
      fun F hF => hF ((h _ (mask_supported F)).trans (map_zero _).symm))
    refine analyticAt_matrix_mul (analyticAt_matrix fun t j => ?_) analyticAt_const
    have h2 : AnalyticAt ℝ (fun F : Matrix T J ℝ => mask al F t j) F :=
      analyticAt_entry (analyticAt_mask F) t j
    exact (analyticAt_const.fun_mul h2).fun_sub (analyticAt_const.fun_mul (h2.fun_pow 2))
  intro t j hj
  -- numbers with one entry `s` that is not zero
  have h2 : ∀ s : ℝ, ξ t j * s - ψ t j * s ^ 2 = 0 := by
    intro s
    let F : Matrix T J ℝ := Matrix.of fun t' => if t' = t then Pi.single j s else 0
    have hF : ∀ t', Supported al t' (F t') := by
      intro t' l hl
      by_cases ht : t' = t
      · subst ht
        have e1 : F t' = Pi.single j s := ite_eq_left rfl
        rw [e1]
        exact Pi.single_eq_of_ne (fun h => hl (by rw [h]; exact hj)) _
      · have e1 : F t' = 0 := ite_eq_right ht
        rw [e1]
        rfl
    have e1 : F t = Pi.single j s := ite_eq_left rfl
    have h3 := congrFun (h1 F) t
    rw [mask_of_supported hF] at h3
    have e2 : (Matrix.of fun t j => ξ t j * F t j - ψ t j * F t j ^ 2 : Matrix T J ℝ) t
        = Pi.single j (ξ t j * s - ψ t j * s ^ 2) := by
      funext l
      show ξ t l * F t l - ψ t l * F t l ^ 2 = _
      rw [e1]
      by_cases hl : l = j
      · subst hl
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
        ring
    have h4 : (Matrix.of fun t j => ξ t j * F t j - ψ t j * F t j ^ 2 : Matrix T J ℝ) t ᵥ* Ω = 0 :=
      h3
    rw [e2, single_vecMul] at h4
    exact (smul_eq_zero.1 h4).resolve_right (hΩ0 j)
  have h3 := h2 1
  have h4 := h2 (-1)
  constructor <;> linarith

/-- **The matrix `Z'`:** if the later part of the network does not see the motion `F X` of the
output `F Ω`, up to a direction `u` of its own weights, for all numbers `F` of the active units,
then `X = Ω Z'`, and `(Z', u)` is a pair of equation (13). -/
private theorem exists_pair_active (hr : r.Analytic) (hreg : r.Regular)
    (honto : ∀ t (y : d → ℝ), ∃ k, Supported al t k ∧ k ᵥ* Ω = y)
    (hlink : ∀ X : Matrix J d ℝ, (∀ t k, Supported al t k → k ᵥ* Ω = 0 → k ᵥ* X = 0) →
      ∃ Z' : Matrix d d ℝ, X = Ω * Z') {X : Matrix J d ℝ} {u : r.U}
    (h : ∀ F : Matrix T J ℝ, (∀ t, Supported al t (F t)) →
      fderiv ℝ r.B (F * Ω) (F * X) + r.R (F * Ω) u = 0) :
    ∃ Z' : Matrix d d ℝ, X = Ω * Z' ∧ (Z', u) ∈ r.pairs := by
  classical
  obtain ⟨F₀, hF₀⟩ := (generically_injective_active hr hreg honto).exists_mem
  have hs₀ : ∀ t, Supported al t (mask al F₀ t) := mask_supported F₀
  -- `k Ω = 0` implies `k X = 0`
  obtain ⟨Z', hZ'⟩ := hlink X fun t k hk hkΩ => by
    let k' : Matrix T J ℝ := Matrix.of fun t' => if t' = t then k else 0
    have hk' : ∀ t', Supported al t' (k' t') := by
      intro t' j hj
      by_cases ht : t' = t
      · subst ht
        have e1 : k' t' = k := ite_eq_left rfl
        rw [e1]
        exact hk j hj
      · have e1 : k' t' = 0 := ite_eq_right ht
        rw [e1]
        rfl
    have e1 : k' * Ω = 0 := by
      refine funext fun t' => ?_
      show (if t' = t then k else 0) ᵥ* Ω = 0
      split_ifs
      · exact hkΩ
      · exact zero_vecMul _
    have h3 := h (mask al F₀ + k') fun t' j hj => by
      rw [Matrix.add_apply, hs₀ t' j hj, hk' t' j hj, add_zero]
    have h4 := h (mask al F₀) hs₀
    rw [Matrix.add_mul, e1, add_zero, Matrix.add_mul, map_add, add_right_comm, h4, zero_add] at h3
    have h5 : k' * X = 0 := hF₀ (h3.trans (map_zero _).symm)
    have h6 : (if t = t then k else 0) ᵥ* X = 0 := congrFun h5 t
    rwa [ite_eq_left rfl] at h6
  refine ⟨Z', hZ', fun y => ?_⟩
  choose k hk hk' using fun t => honto t (y t)
  have h1 : (Matrix.of k : Matrix T J ℝ) * Ω = y := funext fun t => hk' t
  have h3 := h (Matrix.of k) hk
  rw [hZ', ← Matrix.mul_assoc, h1] at h3
  exact h3

end After

/-! ### (G2) and (G1) with free numbers -/

section Count

variable {K : Core T J} {G : Gate J} {al : T → J → Prop} {χ : Normalization} {θ : K.Wt d}
  {φ : G.Wt d} {Ω : Matrix J d ℝ} {r : Rest T d}

/-- A number that is always zero does not move. -/
private theorem dead_move (hK : K.Analytic) {t : T} {j : J}
    (h : ∀ (θ' : K.Wt d) v, K.val θ' v t j = 0) (η : K.Wt d) (v w : Matrix T d ℝ) :
    (fderiv ℝ (K.val θ) v w + K.dot θ v η) t j = 0 := by
  have h1 := hK.hasDerivAt_both θ η v w t j
  simp only [h] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- **The gated numbers of the active units take all values, and equation (7).** -/
private theorem exists_numbers_active (hK : K.Analytic)
    (hdead : ∀ t j, ¬ al t j → ∀ (θ' : K.Wt d) v, K.val θ' v t j = 0) {v : Matrix T d ℝ}
    (hz : ∀ t j, (v * G.col φ) t j ≠ 0) (hp : ∀ t j, al t j → K.val θ v t j ≠ 0)
    (F : Matrix T J ℝ) (hF : ∀ t, Supported al t (F t)) :
    ∃ ς, gatedVal K G .silu θ φ v ς = F ∧ ∀ x t j, gatedMove K G .silu θ φ 1 v ς x t j
      = ((fderiv ℝ (K.val θ) v x.1 + K.dot θ v x.2.1) t j / K.val θ v t j
          + (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * Act.silu.lin ((v * G.col φ) t j)) * F t j
        - (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * Act.silu.quad ((v * G.col φ) t j)
            / K.val θ v t j * F t j ^ 2 := by
  have h1 : ∀ t j, ∃ s, Act.silu.level ((v * G.col φ) t j) s * K.val θ v t j = F t j ∧
      ∀ x : Matrix T d ℝ × (K.Wt d × G.Wt d), Act.silu.slope 1 ((v * G.col φ) t j) s
          * ((x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * K.val θ v t j)
        + 1 * (Act.silu.level ((v * G.col φ) t j) s
          * (fderiv ℝ (K.val θ) v x.1 + K.dot θ v x.2.1) t j)
      = ((fderiv ℝ (K.val θ) v x.1 + K.dot θ v x.2.1) t j / K.val θ v t j
          + (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * Act.silu.lin ((v * G.col φ) t j)) * F t j
        - (x.1 * G.col φ + v * G.dotCol φ x.2.2) t j * Act.silu.quad ((v * G.col φ) t j)
            / K.val θ v t j * F t j ^ 2 := by
    intro t j
    by_cases hj : al t j
    · obtain ⟨s, hs, hs'⟩ := Act.silu.exists_number (hz t j) (hp t j hj) (F t j)
      exact ⟨s, hs, fun x => hs' _ _⟩
    · refine ⟨0, ?_, fun x => ?_⟩
      · rw [hdead t j hj, hF t j hj, mul_zero]
      · rw [dead_move hK (hdead t j hj), hdead t j hj, hF t j hj]
        ring
  choose s hs hs' using h1
  exact ⟨fun i => s i.1 i.2, funext fun t => funext fun j => hs t j, fun x t j => hs' t j x⟩

/-- **The gates stand still:** if the motions `ż` of the arguments of the gates satisfy
`ż_tj / (z_tj p_tj) = ψ_tj` with constants `ψ` near some hidden state, for the active `t, j`, then
`Z ∈ 𝔤` and the columns of the gates move by `-Z c`. -/
private theorem gates_still_active [Nonempty J] (hχ : χ.Pos) (hK : K.Analytic) {y : d → ℝ}
    (hy : ∀ j, 0 < (y ᵥ* G.col φ) j) (hsec : SecondOrder K G al θ φ)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ t j, al t j → K.val θ (χ.map h) t j ≠ 0) {Z : Matrix d d ℝ} {φ' : G.Wt d}
    {ψ : T → J → ℝ} (h : ∀ h ∈ 𝒳, ∀ t j, al t j →
      (tangent χ Z (χ.map h) * G.col φ + χ.map h * G.dotCol φ φ') t j
          * Act.silu.quad ((χ.map h * G.col φ) t j) / K.val θ (χ.map h) t j = ψ t j) :
    Z ∈ χ.lie d ∧ G.dotCol φ φ' = -(Z * G.col φ) := by
  classical
  have hKv := hK.val_right θ
  -- `ż = ψ p z`, first for the inputs `χ(h)`, then for all inputs
  have h1 : ∀ t j, al t j → ∀ v : Matrix T d ℝ,
      (tangent χ Z v * G.col φ + v * G.dotCol φ φ') t j
        - ψ t j * (K.val θ v t j * (v * G.col φ) t j) = 0 := by
    intro t j hj
    refine eq_zero_of_nhd hχ (f := fun v : Matrix T d ℝ =>
      (tangent χ Z v * G.col φ + v * G.dotCol φ φ') t j
        - ψ t j * (K.val θ v t j * (v * G.col φ) t j)) (fun v hv => ?_) h𝒳 hne
          fun h' hh' => ?_
    · have e1 : ∀ c : Matrix d J ℝ, AnalyticAt ℝ (fun v : Matrix T d ℝ => (v * c) t j) v := fun c =>
        analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id t l) fun _ => analyticAt_const
      have e2 : AnalyticAt ℝ (fun v : Matrix T d ℝ => (tangent χ Z v * G.col φ) t j) v :=
        analyticAt_mul_apply (fun l => analyticAt_entry (analyticAt_tangent χ Z analyticAt_id) t l)
          fun _ => analyticAt_const
      exact (e2.fun_add (e1 (G.dotCol φ φ'))).fun_sub (analyticAt_const.fun_mul
        ((analyticAt_entry (hKv v hv) t j).fun_mul (e1 (G.col φ))))
    · have e1 := h h' hh' t j hj
      have e2 := hp h' hh' t j hj
      have e3 : Act.silu.quad ((χ.map h' * G.col φ) t j) * (χ.map h' * G.col φ) t j = 1 :=
        inv_mul_cancel₀ (hz h' hh' t j).ne'
      rw [← e1]
      field_simp
      linear_combination (-(tangent χ Z (χ.map h') * G.col φ + χ.map h' * G.dotCol φ φ') t j) * e3
  refine mem_lie_of_tangent (T := T) (fun j => (hy j).ne') fun j => ?_
  -- at the tokens at which `j` is not active, `ψ` is set to `1`
  obtain ⟨t, ht⟩ := hsec χ Z (G.dotCol φ φ') (fun t j => if al t j then ψ t j else 1)
    (fun v t j hj => by
      have e1 := sub_eq_zero.1 (h1 t j hj v)
      simp only [ite_eq_left hj]
      exact e1) j
  have hj : al t j := by
    by_contra hj
    simp only [ite_eq_right hj] at ht
    exact one_ne_zero ht
  simp only [ite_eq_left hj] at ht
  exact ⟨t, fun v => by simpa only [ht, zero_mul, sub_zero] using h1 t j hj v⟩

/-- **(G2) with free numbers, one solution:** a solution `(Z, η, u)` of equation (13) with free
numbers consists of a matrix `Z ∈ 𝔤`, a direction along which the numbers move by multiples of
themselves and one along which the gates stand still, both up to the change of basis `Z`, and of a
pair `(Z', u)` of equation (13) for the later part of the network. -/
private theorem countMap_free_active [Nonempty T] [Nonempty J] {s₁ s₂ : ℕ}
    (hg : ActiveWeights K G al θ φ Ω s₁ s₂) (hχ : χ.Pos) (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hr : r.Analytic) (hreg : r.Regular)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ t j, al t j → K.val θ (χ.map h) t j ≠ 0)
    {x : Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U}
    (hx : ∀ h ∈ 𝒳, ∀ ς : T × J → ℝ, (∀ i, 0 < ς i) →
      countMap K G .silu (fun _ x => x) χ θ φ Ω r (1, h, ς) x = 0) :
    x.1 ∈ χ.lie d ∧ x.2.1.1.2 + ((x.1 * φ.1, 0) : G.Wt d) ∈ G.still φ ∧
      ∃ (η : K.constPairs θ) (w : r.pairs),
        (η : K.Wt d × (J → ℝ)).1 = x.2.1.1.1 + ((x.1 * θ.1, 0) : K.Wt d) ∧
        x.2.1.2 = Ω * (w : Matrix d d ℝ × r.U).1
          - Matrix.of (fun j i => (η : K.Wt d × (J → ℝ)).2 j * Ω j i) ∧
        (w : Matrix d d ℝ × r.U).2 = x.2.2 := by
  classical
  obtain ⟨Z, ⟨⟨θ', φ'⟩, Ω'⟩, u⟩ := x
  obtain ⟨y, hy, -⟩ := hg.rates
  -- the equation holds for all numbers of the gates, as it is analytic in them
  have h0 : ∀ h ∈ 𝒳, ∀ ς : T × J → ℝ,
      countMap K G .silu (fun _ x => x) χ θ φ Ω r (1, h, ς) (Z, ((θ', φ'), Ω'), u) = 0 := by
    intro h hh ς
    have h1 : AnalyticOnNhd ℝ (fun ς : T × J → ℝ =>
        countMap K G .silu (fun _ x => x) χ θ φ Ω r (1, h, ς) (Z, ((θ', φ'), Ω'), u)) Set.univ :=
      fun ς _ => (analyticAt_countMap_id hχ hK hr (1, h, ς) _).comp_of_eq
        (f := fun ς : T × J → ℝ => ((1 : ℝ), h, ς))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have h2 : IsOpen {ς : T × J → ℝ | ∀ i, 0 < ς i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ fun _ => 1) (Filter.eventually_of_mem (h2.mem_nhds fun _ => one_pos)
        fun ς hς => hx h hh ς hς) (Set.mem_univ ς)
  -- the motions of the arguments of the gates and of the numbers `p`, and `ξ` and `ψ` of equation
  -- (7)
  let zd : Matrix T d ℝ → Matrix T J ℝ := fun v => tangent χ Z v * G.col φ + v * G.dotCol φ φ'
  let pd : Matrix T d ℝ → Matrix T J ℝ := fun v =>
    fderiv ℝ (K.val θ) v (tangent χ Z v) + K.dot θ v θ'
  let ξ : Matrix T d ℝ → T → J → ℝ := fun v t j =>
    pd v t j / K.val θ v t j + zd v t j * Act.silu.lin ((v * G.col φ) t j)
  let ψ : Matrix T d ℝ → T → J → ℝ := fun v t j =>
    zd v t j * Act.silu.quad ((v * G.col φ) t j) / K.val θ v t j
  -- the equation for all numbers `F` of the active units
  have h1 : ∀ h ∈ 𝒳, ∀ F : Matrix T J ℝ, (∀ t, Supported al t (F t)) → fderiv ℝ r.B (F * Ω)
      ((Matrix.of fun t j => ξ (χ.map h) t j * F t j - ψ (χ.map h) t j * F t j ^ 2) * Ω + F * Ω')
        + r.R (F * Ω) u = 0 := by
    intro h hh F hF
    obtain ⟨ς, hς, hς'⟩ := exists_numbers_active hK hg.dead (fun t j => (hz h hh t j).ne')
      (hp h hh) F hF
    have h2 := h0 h hh ς
    rw [countMap_one_id, hς, fderiv_map_mul hχ] at h2
    have h3 : gatedMove K G .silu θ φ 1 (χ.map h) ς (tangent χ Z (χ.map h), (θ', φ'))
        = Matrix.of fun t j => ξ (χ.map h) t j * F t j - ψ (χ.map h) t j * F t j ^ 2 :=
      funext fun t => funext fun j => hς' _ t j
    rw [← h3]
    exact h2
  -- `ξ` and `ψ` are constants
  obtain ⟨h₀, hh₀⟩ := hne
  have h2 : ∀ h ∈ 𝒳, ∀ t j, al t j →
      ξ (χ.map h) t j = ξ (χ.map h₀) t j ∧ ψ (χ.map h) t j = ψ (χ.map h₀) t j := by
    intro h hh t j hj
    have h3 := eq_zero_active hr hreg hg.onto hg.rows
      (ξ := ξ (χ.map h) - ξ (χ.map h₀)) (ψ := ψ (χ.map h) - ψ (χ.map h₀)) (fun F hF => by
        have e1 : (Matrix.of fun t j => (ξ (χ.map h) - ξ (χ.map h₀)) t j * F t j
            - (ψ (χ.map h) - ψ (χ.map h₀)) t j * F t j ^ 2 : Matrix T J ℝ)
              = (Matrix.of fun t j => ξ (χ.map h) t j * F t j - ψ (χ.map h) t j * F t j ^ 2)
                - Matrix.of fun t j => ξ (χ.map h₀) t j * F t j - ψ (χ.map h₀) t j * F t j ^ 2 :=
          funext fun t => funext fun j => by
            simp only [Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply]
            ring
        have e2 := h1 h hh F hF
        have e3 := h1 h₀ hh₀ F hF
        rw [map_add, add_assoc] at e2 e3
        rw [e1, Matrix.sub_mul, map_sub, eq_neg_of_add_eq_zero_left e2,
          eq_neg_of_add_eq_zero_left e3, sub_self]) t j hj
    exact ⟨sub_eq_zero.1 h3.1, sub_eq_zero.1 h3.2⟩
  -- the gates stand still
  obtain ⟨hZ, hφ'⟩ := gates_still_active (φ' := φ') hχ hK hy hg.second h𝒳 ⟨h₀, hh₀⟩ hz hp
    (ψ := ψ (χ.map h₀)) fun h hh t j hj => (h2 h hh t j hj).2
  have h3 : ∀ v, zd v = 0 := by
    intro v
    show tangent χ Z v * G.col φ + v * G.dotCol φ φ' = 0
    rw [tangent_of_mem_lie hZ, hφ', Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hψ : ψ (χ.map h₀) = 0 := funext fun t => funext fun j => by
    show zd (χ.map h₀) t j * _ / _ = 0
    rw [h3, Matrix.zero_apply, zero_mul, zero_div]
  -- the numbers `p` of the active units move by multiples of themselves
  have h4 : ∀ v t j, al t j → (fderiv ℝ (K.val θ) v (v * Z) + K.dot θ v θ') t j
      = ξ (χ.map h₀) t j * K.val θ v t j := by
    intro v t j hj
    have e1 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (fderiv ℝ (K.val θ) v (v * Z)
        + K.dot θ v θ') t j - ξ (χ.map h₀) t j * K.val θ v t j) Set.univ := fun v hv => by
      have e2 : AnalyticAt ℝ (fun v : Matrix T d ℝ => fderiv ℝ (K.val θ) v (v * Z)) v :=
        analyticAt_fderiv_apply (hK.val_right θ v hv) analyticAt_id
          (analyticAt_matrix_mul analyticAt_id analyticAt_const)
      exact (analyticAt_entry (e2.fun_add (hK.dot θ θ' v hv)) t j).fun_sub
        (analyticAt_const.fun_mul (analyticAt_entry (hK.val_right θ v hv) t j))
    refine sub_eq_zero.1 (eq_zero_of_nhd hχ e1 h𝒳 ⟨h₀, hh₀⟩ (fun h hh => ?_) v)
    have e2 : ξ (χ.map h) t j = ξ (χ.map h₀) t j := (h2 h hh t j hj).1
    have e3 := hp h hh t j hj
    have e4 : ξ (χ.map h) t j = pd (χ.map h) t j / K.val θ (χ.map h) t j := by
      show _ + zd (χ.map h) t j * _ = _
      rw [h3, Matrix.zero_apply, zero_mul, add_zero]
    have e5 : pd (χ.map h) t j
        = (fderiv ℝ (K.val θ) (χ.map h) (χ.map h * Z) + K.dot θ (χ.map h) θ') t j := by
      show (fderiv ℝ (K.val θ) (χ.map h) (tangent χ Z (χ.map h)) + K.dot θ (χ.map h) θ') t j = _
      rw [tangent_of_mem_lie hZ]
    rw [sub_eq_zero, ← e5, ← e2, e4, div_mul_cancel₀ _ e3]
  -- the factors do not depend on the token
  have h4' : ∀ v t j, (fderiv ℝ (K.val θ) v (v * Z) + K.dot θ v θ') t j
      = (if al t j then ξ (χ.map h₀) t j else 0) * K.val θ v t j := by
    intro v t j
    by_cases hj : al t j
    · rw [ite_eq_left hj]
      exact h4 v t j hj
    · rw [dead_move hK (hg.dead t j hj), hg.dead t j hj, mul_zero]
  have h5 := Core.mem_pairs_add hK h4'
  obtain ⟨ϑ, hϑ⟩ := hg.passes (θ' + ((Z * θ.1, 0) : K.Wt d)) (ξ (χ.map h₀)) fun v t j hj => by
    have e1 := h5 v t j
    simp only [ite_eq_left hj] at e1
    exact e1
  have h6 : ((θ' + ((Z * θ.1, 0) : K.Wt d), ϑ) : K.Wt d × (J → ℝ)) ∈ K.constPairs θ := by
    intro v t j
    have e1 := h5 v t j
    by_cases hj : al t j
    · simp only [ite_eq_left hj] at e1
      rw [hϑ t j hj] at e1
      exact e1
    · rw [hg.dead t j hj, mul_zero] at e1 ⊢
      exact e1
  let η : K.constPairs θ := ⟨_, h6⟩
  -- the later part of the network
  have h7 : ∀ F : Matrix T J ℝ, (∀ t, Supported al t (F t)) → fderiv ℝ r.B (F * Ω)
      (F * (Matrix.of (fun j i => ϑ j * Ω j i) + Ω')) + r.R (F * Ω) u = 0 := by
    intro F hF
    have e1 := h1 h₀ hh₀ F hF
    have e2 : (Matrix.of (fun t j => ξ (χ.map h₀) t j * F t j
        - ψ (χ.map h₀) t j * F t j ^ 2) : Matrix T J ℝ) * Ω
          = F * Matrix.of fun j i => ϑ j * Ω j i := by
      have e3 : (Matrix.of (fun t j => ξ (χ.map h₀) t j * F t j
          - ψ (χ.map h₀) t j * F t j ^ 2) : Matrix T J ℝ) = Matrix.of fun t j => ϑ j * F t j := by
        refine funext fun t => funext fun j => ?_
        show ξ (χ.map h₀) t j * F t j - ψ (χ.map h₀) t j * F t j ^ 2 = ϑ j * F t j
        rw [hψ]
        by_cases hj : al t j
        · rw [hϑ t j hj]
          show ϑ j * F t j - (0 : ℝ) * F t j ^ 2 = _
          ring
        · rw [hF t j hj]
          ring
      rw [e3]
      refine Matrix.ext fun t i => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, ← Matrix.mul_add] at e1
    exact e1
  obtain ⟨Z', hZ', hw⟩ := exists_pair_active hr hreg hg.onto hg.link h7
  exact ⟨hZ, Gate.mem_still_add hG hφ', η, ⟨(Z', u), hw⟩, rfl, eq_sub_of_add_eq' hZ', rfl⟩

/-- **(G2) with free numbers:** the solutions of equation (13) form a space of dimension at most
`dim 𝔤`, plus the symmetries of the core and of the gates, plus the dimension of the pairs of the
later part of the network. -/
theorem ActiveWeights.count [Nonempty T] [Nonempty J] {s₁ s₂ : ℕ}
    (hg : ActiveWeights K G al θ φ Ω s₁ s₂) (hχ : χ.Pos) (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hr : r.Analytic) (hreg : r.Regular)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ t j, al t j → K.val θ (χ.map h) t j ≠ 0) :
    Module.finrank ℝ (⨅ p : (𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i} :
          Set (Matrix T d ℝ × (T × J → ℝ))),
        LinearMap.ker (countMap K G .silu (fun _ x => x) χ θ φ Ω r (1, p)) :
          Submodule ℝ (Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U))
      ≤ χ.dim (Fintype.card d) + (s₁ + s₂) + Module.finrank ℝ r.pairs := by
  -- the solutions are the values of a linear map
  let Φ₁ : χ.lie d →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod (χ.lie d).subtype (LinearMap.prod (LinearMap.prod (LinearMap.prod
      ((undo θ.1).prod 0 ∘ₗ (χ.lie d).subtype) ((undo φ.1).prod 0 ∘ₗ (χ.lie d).subtype)) 0) 0)
  let Φ₂ : G.still φ →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod 0 (LinearMap.prod (LinearMap.prod (LinearMap.prod 0 (G.still φ).subtype) 0) 0)
  let Φ₃ : K.constPairs θ →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod 0 (LinearMap.prod (LinearMap.prod
      (LinearMap.prod (LinearMap.fst ℝ _ _ ∘ₗ (K.constPairs θ).subtype) 0)
      { toFun := fun η => -Matrix.of fun j i => (η : K.Wt d × (J → ℝ)).2 j * Ω j i
        map_add' := fun η η' => Matrix.ext fun j i => by
          show -(((η : K.Wt d × (J → ℝ)).2 j + (η' : K.Wt d × (J → ℝ)).2 j) * Ω j i)
            = -((η : K.Wt d × (J → ℝ)).2 j * Ω j i) + -((η' : K.Wt d × (J → ℝ)).2 j * Ω j i)
          ring
        map_smul' := fun c η => Matrix.ext fun j i => by
          show -((c * (η : K.Wt d × (J → ℝ)).2 j) * Ω j i)
            = c * -((η : K.Wt d × (J → ℝ)).2 j * Ω j i)
          ring }) 0)
  let Φ₄ : r.pairs →ₗ[ℝ] Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
    LinearMap.prod 0 (LinearMap.prod (LinearMap.prod 0
      (follow Ω ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ r.pairs.subtype))
        (LinearMap.snd ℝ _ _ ∘ₗ r.pairs.subtype))
  let Φ := (Φ₁.coprod Φ₂).coprod (Φ₃.coprod Φ₄)
  have h1 : (⨅ p : (𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i} : Set (Matrix T d ℝ × (T × J → ℝ))),
      LinearMap.ker (countMap K G .silu (fun _ x => x) χ θ φ Ω r (1, p)) :
        Submodule ℝ (Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U))
          ≤ LinearMap.range Φ := by
    intro x hx
    obtain ⟨hZ, hφ, η, w, e1, e2, e3⟩ := countMap_free_active hg hχ hK hG hr hreg h𝒳 hne hz hp
      fun h hh ς hς => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h, ς), hh, hς⟩)
    refine ⟨((⟨x.1, hZ⟩, ⟨_, hφ⟩), (η, w)), ?_⟩
    refine Prod.ext ?_ (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_)
    · show (x.1 + 0) + (0 + 0) = x.1
      simp only [add_zero]
    · show (((-(x.1 * θ.1), 0) : K.Wt d) + 0) + ((η : K.Wt d × (J → ℝ)).1 + 0) = x.2.1.1.1
      rw [e1, add_zero, add_zero]
      refine Prod.ext ?_ ?_
      · show -(x.1 * θ.1) + (x.2.1.1.1.1 + x.1 * θ.1) = x.2.1.1.1.1
        abel
      · show (0 : K.E) + (x.2.1.1.1.2 + 0) = x.2.1.1.1.2
        rw [zero_add, add_zero]
    · show (((-(x.1 * φ.1), 0) : G.Wt d) + (x.2.1.1.2 + ((x.1 * φ.1, 0) : G.Wt d))) + (0 + 0)
        = x.2.1.1.2
      refine Prod.ext ?_ ?_
      · show (-(x.1 * φ.1) + (x.2.1.1.2.1 + x.1 * φ.1)) + (0 + 0) = x.2.1.1.2.1
        rw [add_zero, add_zero]
        abel
      · show ((0 : G.E) + (x.2.1.1.2.2 + 0)) + (0 + 0) = x.2.1.1.2.2
        simp only [zero_add, add_zero]
    · show (0 + 0) + (-(Matrix.of fun j i => (η : K.Wt d × (J → ℝ)).2 j * Ω j i)
          + Ω * (w : Matrix d d ℝ × r.U).1) = x.2.1.2
      rw [e2, add_zero, zero_add, neg_add_eq_sub]
    · show ((0 : r.U) + 0) + (0 + (w : Matrix d d ℝ × r.U).2) = x.2.2
      rw [e3]
      simp only [zero_add]
  refine (Submodule.finrank_mono h1).trans ((LinearMap.finrank_range_le Φ).trans ?_)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Normalization.finrank_lie]
  have h2 := hg.pairs
  have h3 := hg.still
  omega

/-- **(G1) with free numbers:** for some hidden state and some positive numbers of the gates the
derivative of the output in the hidden state is injective. -/
theorem ActiveWeights.exists_injective {s₁ s₂ : ℕ} (hg : ActiveWeights K G al θ φ Ω s₁ s₂)
    (hχ : χ.Pos) (hK : K.Analytic) (hr : r.Analytic) (hreg : r.Regular)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ t j, al t j → K.val θ (χ.map h) t j ≠ 0) :
    ∃ h ∈ 𝒳, ∃ ς ∈ {ς : T × J → ℝ | ∀ i, 0 < ς i},
      Function.Injective (regularMap K G .silu (fun _ x => x) χ θ φ Ω r (1, h, ς)) := by
  obtain ⟨v₀, ς₀, hv₀⟩ := hg.push
  -- at the numbers `ς₀` the motion of the output is injective for some hidden state in `𝒳`
  obtain ⟨g, hga, ⟨v₁, hv₁⟩, hgi⟩ := generically_injective (P := Matrix T d ℝ)
    (fun v => pushMap K G .silu (fun _ x => x) θ φ Ω v ς₀)
    (fun w v _ => analyticAt_pushMap hK rowMap_id analyticAt_id analyticAt_const w) (p₀ := v₀) hv₀
  obtain ⟨h, hh, hgh⟩ : ∃ h ∈ 𝒳, g (χ.map h) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv₁ (eq_zero_of_nhd hχ hga h𝒳 hne hall v₁)
  -- at this state it is injective for generic numbers
  have h1 := generically_injective (P := T × J → ℝ)
    (fun ς => pushMap K G .silu (fun _ x => x) θ φ Ω (χ.map h) ς)
    (fun w ς _ => analyticAt_pushMap hK rowMap_id analyticAt_const analyticAt_id w) (p₀ := ς₀)
      (hgi _ hgh)
  -- so is the derivative of the later part of the network, as the gated numbers of the active units
  -- take all values
  have h2 : Generically fun ς : T × J → ℝ => Function.Injective
      (fderiv ℝ r.B (gatedVal K G .silu θ φ (χ.map h) ς * Ω)) := by
    have e1 : ∀ ς, mask al (gatedVal K G .silu θ φ (χ.map h) ς)
        = gatedVal K G .silu θ φ (χ.map h) ς := fun ς => mask_of_supported fun t j hj => by
      show _ * K.val θ (χ.map h) t j = 0
      rw [hg.dead t j hj, mul_zero]
    obtain ⟨g', hg'a, ⟨F₀, hF₀⟩, hg'i⟩ := generically_injective_active (T := T) hr hreg hg.onto
    -- `g'` at the numbers of the active units of `F₀`
    have h3 : Generically fun F : Matrix T J ℝ => Function.Injective
        (fderiv ℝ r.B (mask al F * Ω)) := ⟨g', hg'a, ⟨F₀, hF₀⟩, hg'i⟩
    obtain ⟨F₁, hF₁⟩ := h3.exists_mem
    obtain ⟨ς₁, hς₁, -⟩ := exists_numbers_active hK hg.dead (fun t j => (hz h hh t j).ne')
      (hp h hh) (mask al F₁) (mask_supported F₁)
    refine generically_injective (P := T × J → ℝ)
      (fun ς => (fderiv ℝ r.B (gatedVal K G .silu θ φ (χ.map h) ς * Ω)).toLinearMap)
      (fun u ς _ => analyticAt_fderiv_apply (hr.output _ (Set.mem_univ _))
        (analyticAt_matrix_mul (analyticAt_gatedVal hK analyticAt_const analyticAt_id)
          analyticAt_const) analyticAt_const) (p₀ := ς₁) ?_
    show Function.Injective (fderiv ℝ r.B (gatedVal K G .silu θ φ (χ.map h) ς₁ * Ω))
    rw [hς₁]
    exact hF₁
  have h3 : IsOpen {ς : T × J → ℝ | ∀ i, 0 < ς i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨ς, hς, hi1, hi2⟩ := exists_mem_open_of_generically (h1.and h2) h3
    ⟨fun _ => 1, fun _ => one_pos⟩
  refine ⟨h, hh, ς, hς, ?_⟩
  have h4 : ∀ x, regularMap K G .silu (fun _ x => x) χ θ φ Ω r (1, h, ς) x
      = fderiv ℝ r.B (gatedVal K G .silu θ φ (χ.map h) ς * Ω)
        (pushMap K G .silu (fun _ x => x) θ φ Ω (χ.map h) ς
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h x)) := by
    intro x
    show fderiv ℝ r.B _ (_ + (1 : ℝ) • (_ * (0 : Matrix J d ℝ))) + (1 : ℝ) • r.R _ 0 = _
    rw [Matrix.mul_zero, smul_zero, add_zero, map_zero, smul_zero, add_zero]
    rfl
  intro x x' hxx
  rw [h4, h4] at hxx
  exact injective_fderiv_map hχ h (hi1 (hi2 hxx))

end Count

/-! ### The step -/

section Step

variable {s : LayerSpec T d} {K : Core T J} {G : Gate J} {m : ℝ → (J → ℝ) → J → ℝ}
  {al : T → J → Prop} {extra : ℕ}

/-- The point `(1/λ, h, σ(λ z))` at which the maps of free numbers are those of the layer. -/
private noncomputable def ptStep (G : Gate J) (χ : Normalization) (lam : ℝ) (φ : G.Wt d)
    (h : Matrix T d ℝ) : ℝ × Matrix T d ℝ × (T × J → ℝ) :=
  (lam⁻¹, h, fun i => Real.sigmoid (lam * (χ.map h * G.col φ) i.1 i.2))

/-- The derivative of the network from the hidden state before the layer on. -/
private theorem fderiv_before_step (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) {χ : Normalization} (hχ : χ.Pos)
    {r : Rest T d} (hr : r.Analytic) (q : s.Wt) (h w : Matrix T d ℝ) :
    fderiv ℝ (r.before s χ q).B h w = fderiv ℝ r.B (s.out q (χ.map h))
      (fderiv ℝ (s.out q) (χ.map h) (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w)) := by
  have h1 : HasFDerivAt (χ.map : Matrix T d ℝ → Matrix T d ℝ) (fderiv ℝ χ.map h) h :=
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (s.out q) (fderiv ℝ (s.out q) (χ.map h)) (χ.map h) := by
    have h3 : AnalyticAt ℝ (s.out q) (χ.map h) :=
      (hs (q, χ.map h) (Set.mem_univ _)).comp_of_eq (f := fun v : Matrix T d ℝ => (q, v))
        (analyticAt_const.prod analyticAt_id) rfl
    exact h3.differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt r.B (fderiv ℝ r.B (s.out q (χ.map h))) (s.out q (χ.map h)) :=
    (hr.output _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h4 := h3.comp h (h2.comp h h1)
  exact DFunLike.congr_fun h4.fderiv w

/-- The left side of equation (13) for the network from the hidden state before the layer on, at
large weights. -/
private theorem before_eq_step (F : GatedForm s K G .silu m extra) (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) {χ : Normalization} (hχ : χ.Pos)
    {r : Rest T d} (hr : r.Analytic) {lam : ℝ} (hlam : 0 < lam) (θ : K.Wt d) (φ : G.Wt d)
    (Ω : Matrix J d ℝ) (h : Matrix T d ℝ)
    (w : Matrix T d ℝ) (η : s.Wt) (u : r.U) :
    fderiv ℝ (r.before s χ (F.wt lam θ φ Ω)).B h w
        + (r.before s χ (F.wt lam θ φ Ω)).R h (η, u)
      = lam • stepMap K G .silu m χ θ φ Ω r (ptStep G χ lam φ h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, F.dir lam Ω η, u) := by
  have h1 : (r.before s χ (F.wt lam θ φ Ω)).R h (η, u)
      = fderiv ℝ r.B (s.out (F.wt lam θ φ Ω) (χ.map h))
          (fderiv ℝ (fun q' => s.out q' (χ.map h)) (F.wt lam θ φ Ω) η)
        + r.R (s.out (F.wt lam θ φ Ω) (χ.map h)) u := rfl
  have h2 := F.move_eq lam θ φ Ω (χ.map h)
    (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w) η hlam
  have h3 : lam • stepMap K G .silu m χ θ φ Ω r (ptStep G χ lam φ h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, F.dir lam Ω η, u)
      = lam • (fderiv ℝ r.B (onRows (m lam⁻¹)
            (gatedVal K G .silu θ φ (χ.map h) (trueNumbers G lam φ (χ.map h))) * Ω)
          (rowsMove (m lam⁻¹) (gatedVal K G .silu θ φ (χ.map h) (trueNumbers G lam φ (χ.map h)))
              (gatedMove K G .silu θ φ lam⁻¹ (χ.map h) (trueNumbers G lam φ (χ.map h))
                (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, (F.dir lam Ω η).1)) * Ω
            + lam⁻¹ • (onRows (m lam⁻¹)
                (gatedVal K G .silu θ φ (χ.map h) (trueNumbers G lam φ (χ.map h)))
                  * (F.dir lam Ω η).2))
        + lam⁻¹ • r.R (onRows (m lam⁻¹)
            (gatedVal K G .silu θ φ (χ.map h) (trueNumbers G lam φ (χ.map h))) * Ω) u) := rfl
  have h4 : (fderiv ℝ r.B (s.out (F.wt lam θ φ Ω) (χ.map h))
        (fderiv ℝ (s.out (F.wt lam θ φ Ω)) (χ.map h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w))
      + (fderiv ℝ r.B (s.out (F.wt lam θ φ Ω) (χ.map h))
          (fderiv ℝ (fun q' => s.out q' (χ.map h)) (F.wt lam θ φ Ω) η)
        + r.R (s.out (F.wt lam θ φ Ω) (χ.map h)) u) : r.Y)
      = lam • stepMap K G .silu m χ θ φ Ω r (ptStep G χ lam φ h)
          (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w, F.dir lam Ω η, u) := by
    rw [← add_assoc, ← map_add, add_comm (fderiv ℝ (s.out _) _ _), h2, h3,
      ← F.out_eq lam θ φ Ω (χ.map h) hlam, map_smul, smul_add, smul_smul lam lam⁻¹,
      mul_inv_cancel₀ hlam.ne', one_smul]
  exact (congrArg₂ (fun x y : r.Y => x + y) (fderiv_before_step hs hχ hr _ h w) h1).trans h4

/-- **The step of the induction for a new layer:** from good weights with free numbers to good
weights with the true numbers, at large weights of the gates. -/
theorem chained_of_activeWeights [Nonempty T] [Nonempty J]
    (F : GatedForm s K G .silu (fun _ x => x) extra) (hs : AnalyticOnNhd ℝ
      (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) {s₁ s₂ : ℕ}
    (hgood : ∃ (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ), ActiveWeights K G al θ φ Ω s₁ s₂) :
    Chained s (s₁ + s₂ + extra) := by
  classical
  intro χ hχ r hr hreg
  obtain ⟨θ, φ, Ω, hg⟩ := hgood
  obtain ⟨y, hy, hyi⟩ := hg.rates
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, hp⟩ := exists_nhd_of_gates (T := T) hχ hy
    (f := fun (i : {i : T × J // al i.1 i.2}) v => K.val θ v i.1.1 i.1.2)
    (fun i v hv => analyticAt_entry (hK.val_right θ v hv) i.1.1 i.1.2) fun i => hg.value _ _ i.2
  have hp : ∀ h ∈ 𝒳, ∀ t j, al t j → K.val θ (χ.map h) t j ≠ 0 := fun h hh t j hj =>
    hp h hh ⟨(t, j), hj⟩
  have h𝒱 : IsPreconnected {ς : T × J → ℝ | ∀ i, 0 < ς i} := Convex.isPreconnected
    fun _ hx _ hy _ _ ha hb hab i => convex_Ioi (0 : ℝ) (hx i) (hy i) ha hb hab
  -- both statements hold for all large `λ`
  have h1 := eventually_finrank_le_of_gates hχ hyi h𝒳 h𝒳c hne hz h𝒱 (fun _ => one_pos)
    (𝒯 := countMap K G .silu (fun _ x => x) χ θ φ Ω r) fun x p _ =>
      analyticAt_countMap_id hχ hK hr p x
  have h2 := eventually_exists_injective_of_gates hχ hyi h𝒳 h𝒳c hz h𝒱 (fun _ => one_pos)
    (𝒯 := regularMap K G .silu (fun _ x => x) χ θ φ Ω r) (fun x p _ =>
      analyticAt_regularMap_id hχ hK hr p x) (hg.exists_injective hχ hK hr hreg h𝒳 hne hz hp)
  obtain ⟨lam, ⟨hle, h₁, -, hinj⟩, hlam⟩ := ((h1.and h2).and (eventually_gt_atTop 0)).exists
  refine ⟨F.wt lam θ φ Ω, ⟨h₁, fun w w' hw => ?_⟩, ?_⟩
  · -- (G1)
    have h3 : ∀ w, fderiv ℝ (r.before s χ (F.wt lam θ φ Ω)).B h₁ w
        = lam • regularMap K G .silu (fun _ x => x) χ θ φ Ω r (ptStep G χ lam φ h₁) w := by
      intro w
      have h4 := before_eq_step F hs hχ hr hlam θ φ Ω h₁ w 0 0
      have h5 : (r.before s χ (F.wt lam θ φ Ω)).R h₁ ((0, 0) : s.Wt × r.U) = 0 := map_zero _
      rw [h5, map_zero (F.dir lam Ω)] at h4
      exact (add_zero _).symm.trans h4
    rw [h3, h3] at hw
    exact hinj (smul_right_injective _ hlam.ne' hw)
  · -- (G2)
    set S : Submodule ℝ (Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U) :=
      ⨅ h : 𝒳, LinearMap.ker (countMap K G .silu (fun _ x => x) χ θ φ Ω r (lam⁻¹, h, fun i =>
        Real.sigmoid (lam * (χ.map (h : Matrix T d ℝ) * G.col φ) i.1 i.2))) with hS
    let Λ : (Matrix d d ℝ × s.Wt × r.U) →ₗ[ℝ]
        Matrix d d ℝ × ((K.Wt d × G.Wt d) × Matrix J d ℝ) × r.U :=
      LinearMap.id.prodMap ((F.dir lam Ω).prodMap LinearMap.id)
    -- a pair of equation (13) for the network solves the equation with the true numbers
    have h3 : ∀ x : Matrix d d ℝ × s.Wt × r.U, x ∈ (r.before s χ (F.wt lam θ φ Ω)).pairs →
        Λ x ∈ S := by
      rintro ⟨Z, η, u⟩ hx
      refine (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_
      have h4 := before_eq_step F hs hχ hr hlam θ φ Ω h ((h : Matrix T d ℝ) * Z) η u
      exact (smul_eq_zero.1 (h4.symm.trans (hx h))).resolve_left hlam.ne'
    have h4 : Module.finrank ℝ (LinearMap.ker Λ) ≤ extra := by
      let g : LinearMap.ker Λ →ₗ[ℝ] LinearMap.ker (F.dir lam Ω) :=
        { toFun := fun x => ⟨x.1.2.1, by
            have e1 : Λ x.1 = 0 := LinearMap.mem_ker.1 x.2
            have e2 : (Λ x.1).2.1 = 0 := by rw [e1]; rfl
            exact e2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine (LinearMap.finrank_le_finrank_of_injective (f := g) fun x x' hx => ?_).trans
        (F.finrank_ker lam Ω hlam)
      have e1 : x.1.2.1 = x'.1.2.1 := congrArg Subtype.val hx
      have e2 : Λ x.1 = Λ x'.1 := (LinearMap.mem_ker.1 x.2).trans (LinearMap.mem_ker.1 x'.2).symm
      have e4 : (Λ x.1).1 = (Λ x'.1).1 := by rw [e2]
      have e5 : (Λ x.1).2.2 = (Λ x'.1).2.2 := by rw [e2]
      exact Subtype.ext (Prod.ext e4 (Prod.ext e1 e5))
    have h5 : Module.finrank ℝ (r.before s χ (F.wt lam θ φ Ω)).pairs
        ≤ Module.finrank ℝ S + extra := finrank_le_add_ker Λ h3 h4
    have h6 := hle.trans (hg.count hχ hK hG hr hreg h𝒳 hne hz hp)
    omega

end Step

/-! ### Properties that hold at generic weights -/

section Generic

variable {K : Core T J} {G : Gate J} {m : ℝ → (J → ℝ) → J → ℝ}

omit [Fintype T] [Fintype J] in
/-- The motion of the gated numbers when only the input moves, for `μ = 1`. -/
theorem gatedMove_input_step {θ : K.Wt d} {φ : G.Wt d} (v w : Matrix T d ℝ) (ς : T × J → ℝ)
    (t : T) (j : J) : gatedMove K G .silu θ φ 1 v ς (w, 0) t j
      = Act.silu.slope 1 ((v * G.col φ) t j) (ς (t, j)) * ((w * G.col φ) t j * K.val θ v t j)
        + Act.silu.level ((v * G.col φ) t j) (ς (t, j)) * fderiv ℝ (K.val θ) v w t j := by
  rw [gatedMove_apply]
  show Act.silu.slope 1 ((v * G.col φ) t j) (ς (t, j))
      * ((w * G.col φ + v * G.dotCol φ 0) t j * K.val θ v t j)
    + 1 * (Act.silu.level ((v * G.col φ) t j) (ς (t, j))
      * (fderiv ℝ (K.val θ) v w + K.dot θ v 0) t j) = _
  rw [map_zero, map_zero, Matrix.mul_zero, add_zero, add_zero, one_mul]

/-- The derivative of the numbers in the input, as a derivative in weights and input together. -/
private theorem fderiv_val_joint_step (hK : K.Analytic) (θ : K.Wt d) (v w : Matrix T d ℝ) :
    fderiv ℝ (K.val θ) v w
      = fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (θ, v) (0, w) :=
  DFunLike.congr_fun (((hK.val (θ, v) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp
    (f := fun v' : Matrix T d ℝ => (θ, v')) v (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ v))).fderiv w


/-- The motion of the output with free numbers is analytic in the weights. -/
theorem analyticAt_pushMap_weights_step (hK : K.Analytic)
    (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hm : RowMap m) (v w : Matrix T d ℝ) (ς : T × J → ℝ)
    (p : (K.Wt d × G.Wt d) × Matrix J d ℝ) :
    AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      pushMap K G .silu m p.1.1 p.1.2 p.2 v ς w) p := by
  have h1 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => p.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have h2 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => G.col p.1.2) p :=
    (Gate.analyticOnNhd_col hG _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_snd.comp analyticAt_fst) rfl
  have hz : ∀ (u : Matrix T d ℝ) t j,
      AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => (u * G.col p.1.2) t j) p :=
    fun u t j => analyticAt_mul_apply (fun _ => analyticAt_const) fun l => analyticAt_entry h2 l j
  have hp : ∀ t j, AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => K.val p.1.1 v t j) p :=
    fun t j => analyticAt_entry ((hK.val_left v _ (Set.mem_univ _)).comp_of_eq h1 rfl) t j
  have hF : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      gatedVal K G .silu p.1.1 p.1.2 v ς) p := analyticAt_matrix fun t j =>
    (Act.silu.analyticAt_level (hz v t j) analyticAt_const).fun_mul (hp t j)
  have hF' : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      gatedMove K G .silu p.1.1 p.1.2 1 v ς (w, 0)) p := by
    refine analyticAt_matrix fun t j => ?_
    simp only [gatedMove_input_step]
    have h3 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
        fderiv ℝ (K.val p.1.1) v w t j) p := by
      have h4 : (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => fderiv ℝ (K.val p.1.1) v w) = fun p =>
          fderiv ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) (p.1.1, v) (0, w) :=
        funext fun p => fderiv_val_joint_step hK p.1.1 v w
      have h5 : AnalyticAt ℝ (fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
          fderiv ℝ (K.val p.1.1) v w) p := by
        rw [h4]
        exact analyticAt_fderiv_apply (b := fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => (p.1.1, v))
          (hK.val _ (Set.mem_univ _)) (h1.prod analyticAt_const) analyticAt_const
      exact analyticAt_entry h5 t j
    exact ((Act.silu.analyticAt_slope analyticAt_const (hz v t j) analyticAt_const).fun_mul
      ((hz w t j).fun_mul (hp t j))).fun_add
        ((Act.silu.analyticAt_level (hz v t j) analyticAt_const).fun_mul h3)
  exact analyticAt_matrix_mul (analyticAt_rowsMove
    (μ := fun _ : (K.Wt d × G.Wt d) × Matrix J d ℝ => (1 : ℝ))
      (fun _ => hm.analyticAt _ _ (Or.inl one_ne_zero)) analyticAt_const hF hF') analyticAt_snd

/-- At generic weights the directions along which the columns of the gates do not move form a space
of dimension at most `s₂`, if they do so at some weights. -/
theorem generically_still_le_step (hG : AnalyticOnNhd ℝ G.up Set.univ) {s₂ : ℕ}
    {φ₀ : G.Wt d}
    (h : Module.finrank ℝ (G.still φ₀) ≤ s₂) :
    Generically fun φ : G.Wt d => Module.finrank ℝ (G.still φ) ≤ s₂ := by
  have h1 : ∀ φ : G.Wt d, commonKer (fun _ : Unit => G.dotCol φ) = G.still φ := fun φ =>
    Submodule.ext fun x => mem_commonKer.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  have h2 := generically_finrank_commonKer_le (fun (φ : G.Wt d) (_ : Unit) => G.dotCol φ)
    (fun _ x φ hφ => analyticAt_fderiv_apply (Gate.analyticOnNhd_col hG φ hφ) analyticAt_id
      analyticAt_const) φ₀
  refine h2.mono fun φ hφ => ?_
  rw [h1, h1] at hφ
  exact hφ.trans h

end Generic

end MoE
