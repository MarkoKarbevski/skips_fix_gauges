import MoE.Pattern
import MoE.Step

/-!
# Mixtures of experts in networks without skips

The token `t` uses the experts `σ t`, so the unit `j` is active at `t` if `ex j ∈ σ t`. Here are the
conditions of `MoE/Step.lean` for such a layer.

* `moe_secondOrder`: **the gates cannot follow the numbers** `p(v_t R) (v_t e_j)`. With the row
  `s y` in the place of `v_t`, the equation `v̇_t c_j + v_t ċ_j = ψ_tj p_tj (v_t c_j)` reads

    `s A - s³ B = ψ_tj s² p(s y R) (y e_j) (y c_j)`.

  Divided by `s`, it gives `A = 0` at `s = 0`. Divided by `s²`, it then gives
  `ψ_tj p(0) (y e_j) (y c_j) = 0`.
* `exists_link`: **one change of basis for all tokens.** For the units that are active at the token
  `t`, `k Ω = 0` implies `k X = 0`, so `x_j = ω_j Z_t` for these units, with a matrix `Z_t`. If the
  units that are active at both `t` and `t'` have rows `ω_j` that span `ℝ^d`, then `Z_t = Z_{t'}`.
  So all `Z_t` are equal if the tokens are connected by such overlaps.
* `moe_chained`: **the layer has the property that the induction for networks without skips uses,**
  if every token uses at least `d` hidden units and the tokens are connected by overlaps of at least
  `d` hidden units.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T X J d : Type} [Fintype T] [Fintype X] [Fintype J] [Fintype d]
  {g : Gating X} {σ : T → Finset X} {ex : J → X}

/-- **The unit `j` is active at the token `t`.** -/
def Active (σ : T → Finset X) (ex : J → X) (t : T) (j : J) : Prop := ex j ∈ σ t

/-! ### The gates cannot follow the numbers -/

/-- Two nonzero columns have a row that is not orthogonal to any of them. -/
private theorem exists_row {a b : d → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ y : d → ℝ, y ⬝ᵥ a ≠ 0 ∧ y ⬝ᵥ b ≠ 0 := by
  have h : ∀ {a : d → ℝ}, a ≠ 0 → Generically fun y : d → ℝ => y ⬝ᵥ a ≠ 0 := fun {a} ha =>
    ⟨fun y => y ⬝ᵥ a, fun y _ => Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 analyticAt_id i).fun_mul analyticAt_const,
        ⟨a, fun h => ha (dotProduct_self_eq_zero.1 h)⟩, fun _ h => h⟩
  exact ((h ha).and (h hb)).exists_mem

/-- A linear function that is not zero does not vanish at generic points. -/
private theorem generically_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (l : E →ₗ[ℝ] ℝ) (h : ∃ x, l x ≠ 0) : Generically fun x => l x ≠ 0 :=
  ⟨l, fun x _ => (LinearMap.toContinuousLinearMap l).analyticAt x, h, fun _ hx => hx⟩

omit [Fintype T] in
/-- **The gates cannot follow the numbers of a mixture of experts** (see the header), if no column
of the gates and no value column is zero. -/
theorem moe_secondOrder [DecidableEq J] {θ : (moeCore g σ ex).Wt d} {φ : (Gate.full J).Wt d}
    (hal : ∀ j, ∃ t, ex j ∈ σ t) (hv : ∀ j, value θ j ≠ 0)
    (hc : ∀ j, (fun i => (Gate.full J).col φ i j) ≠ 0) :
    SecondOrder (moeCore g σ ex) (Gate.full J) (Active σ ex) θ φ := by
  intro χ Z c' ψ h j
  obtain ⟨t, ht⟩ := hal j
  refine ⟨t, ?_⟩
  obtain ⟨y, hye, hyc⟩ := exists_row (hv j) (hc j)
  set c : d → ℝ := fun i => (Gate.full J).col φ i j with hcdef
  set c₁ : d → ℝ := fun i => c' i j with hc₁
  -- the equation at the input whose rows are all `s y`
  obtain ⟨A, B, hAB⟩ : ∃ A B : ℝ, ∀ s : ℝ,
      (tangent χ Z (Matrix.of fun _ : T => s • y) * (Gate.full J).col φ
        + (Matrix.of fun _ : T => s • y) * c') t j = s * A - s ^ 3 * B := by
    have e1 : ∀ s : ℝ, ((Matrix.of fun _ : T => s • y) * c') t j = s * (y ⬝ᵥ c₁) := fun s => by
      show (s • y) ⬝ᵥ c₁ = _
      rw [smul_dotProduct, smul_eq_mul]
    cases χ with
    | none =>
      refine ⟨(y ᵥ* Z) ⬝ᵥ c + y ⬝ᵥ c₁, 0, fun s => ?_⟩
      have e2 : (tangent .none Z (Matrix.of fun _ : T => s • y) * (Gate.full J).col φ) t j
          = s * ((y ᵥ* Z) ⬝ᵥ c) := by
        show ((s • y) ᵥ* Z) ⬝ᵥ c = _
        rw [smul_vecMul, smul_dotProduct, smul_eq_mul]
      rw [Matrix.add_apply, e1, e2]
      ring
    | rms ε =>
      refine ⟨(y ᵥ* Z) ⬝ᵥ c + y ⬝ᵥ c₁,
        ((y ᵥ* Z) ⬝ᵥ y) / (Fintype.card d : ℝ) * (y ⬝ᵥ c), fun s => ?_⟩
      have e2 : (tangent (.rms ε) Z (Matrix.of fun _ : T => s • y) * (Gate.full J).col φ) t j
          = s * ((y ᵥ* Z) ⬝ᵥ c)
            - s ^ 3 * (((y ᵥ* Z) ⬝ᵥ y) / (Fintype.card d : ℝ) * (y ⬝ᵥ c)) := by
        show (((s • y) ᵥ* Z) - ((((s • y) ᵥ* Z) ⬝ᵥ (s • y)) / (Fintype.card d : ℝ)) • (s • y)) ⬝ᵥ c
          = _
        simp only [smul_vecMul, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [Matrix.add_apply, e1, e2]
      ring
  have heq : ∀ s : ℝ, s * A - s ^ 3 * B = ψ t j
      * (g.p (σ t) (s • (y ᵥ* router θ)) (ex j) * (s * (y ⬝ᵥ value θ j)) * (s * (y ⬝ᵥ c))) := by
    intro s
    rw [← hAB s, h (Matrix.of fun _ => s • y) t j ht, moeCore_val]
    have e1 : ((Matrix.of fun _ : T => s • y) * (Gate.full J).col φ) t j = s * (y ⬝ᵥ c) := by
      show (s • y) ⬝ᵥ c = _
      rw [smul_dotProduct, smul_eq_mul]
    rw [e1]
    show ψ t j * (g.p (σ t) ((s • y) ᵥ* router θ) (ex j) * ((s • y) ⬝ᵥ value θ j) * _) = _
    rw [smul_vecMul, smul_dotProduct, smul_eq_mul]
  have hp : Continuous fun s : ℝ => g.p (σ t) (s • (y ᵥ* router θ)) (ex j) :=
    (continuousOn_univ.1 (g.analytic (σ t) (ex j)).continuousOn).comp
      (continuous_id.smul continuous_const)
  -- divided by `s`, at `s = 0`
  have hA : A = 0 := by
    have h1 : (fun s : ℝ => A - s ^ 2 * B) = fun s => ψ t j
        * (g.p (σ t) (s • (y ᵥ* router θ)) (ex j) * (y ⬝ᵥ value θ j) * (s * (y ⬝ᵥ c))) := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (by fun_prop)
        (continuous_const.mul ((hp.mul continuous_const).mul
          (continuous_id.mul continuous_const))) fun s hs => ?_
      have hs0 : s ≠ 0 := hs
      refine mul_left_cancel₀ hs0 ?_
      linear_combination heq s
    have h2 := congrFun h1 0
    simpa using h2
  -- divided by `s²`, at `s = 0`
  have h1 : (fun s : ℝ => -(s * B)) = fun s => ψ t j
      * (g.p (σ t) (s • (y ᵥ* router θ)) (ex j) * (y ⬝ᵥ value θ j) * (y ⬝ᵥ c)) := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (by fun_prop)
      (continuous_const.mul ((hp.mul continuous_const).mul continuous_const)) fun s hs => ?_
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    refine mul_left_cancel₀ hs0 ?_
    linear_combination heq s - s * hA
  have h2 := congrFun h1 0
  simp only [zero_mul, neg_zero, zero_smul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_right
    (mul_ne_zero (mul_ne_zero (g.ne_zero _ _ ht) hye) hyc)

/-! ### The write -/

/-- If the rows `ω_j` with `P j` have rank `d`, every row of `ℝ^d` is a combination of them. -/
private theorem onto_of_rank {Ω : Matrix J d ℝ} {P : J → Prop} [Fintype {j // P j}]
    (h : (Ω.submatrix (Subtype.val : {j // P j} → J) id).rank = Fintype.card d) (y : d → ℝ) :
    ∃ k : J → ℝ, (∀ j, ¬ P j → k j = 0) ∧ k ᵥ* Ω = y := by
  classical
  set A := Ω.submatrix (Subtype.val : {j // P j} → J) id with hA
  have h1 : LinearIndependent ℝ A.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, ← h]
    exact Matrix.rank_eq_finrank_span_cols A
  obtain ⟨A', hA'⟩ := (Matrix.mulVecLin A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 h1))
  have h2 : LinearMap.toMatrix' A' * A = 1 := by
    have h3 := congrArg LinearMap.toMatrix' hA'
    rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] at h3
  set k₀ := y ᵥ* LinearMap.toMatrix' A' with hk₀
  have h3 : k₀ ᵥ* A = y := by rw [hk₀, vecMul_vecMul, h2, vecMul_one]
  refine ⟨fun j => if hj : P j then k₀ ⟨j, hj⟩ else 0, fun j hj => dite_eq_right hj, ?_⟩
  rw [← h3]
  funext i
  refine (Fintype.sum_of_injective (Subtype.val : {j // P j} → J) Subtype.val_injective _ _
    (fun j hj => ?_) fun j => ?_).symm
  · have h4 : ¬ P j := fun h => hj ⟨⟨j, h⟩, rfl⟩
    simp only [dite_eq_right h4, zero_mul]
  · simp only [dite_eq_left j.2]
    rfl

omit [Fintype T] in
/-- **One change of basis for all tokens** (see the header). -/
private theorem exists_link [Nonempty T] {al : T → J → Prop} (hal : ∀ j, ∃ t, al t j)
    {Ω : Matrix J d ℝ} (honto : ∀ t (y : d → ℝ), ∃ k, Supported al t k ∧ k ᵥ* Ω = y)
    {ov : T → T → Prop} (hov : ∀ t t', ov t t' → ∀ y : d → ℝ,
      ∃ k : J → ℝ, (∀ j, ¬ (al t j ∧ al t' j) → k j = 0) ∧ k ᵥ* Ω = y)
    (hconn : ∀ t t', Relation.EqvGen ov t t') (X : Matrix J d ℝ)
    (h : ∀ t k, Supported al t k → k ᵥ* Ω = 0 → k ᵥ* X = 0) : ∃ Z' : Matrix d d ℝ, X = Ω * Z' := by
  classical
  -- the matrix `Z_t` for the units that are active at `t`
  have h1 : ∀ t, ∃ Z : Matrix d d ℝ, ∀ j, al t j → X j = Ω j ᵥ* Z := by
    intro t
    choose k hk hk' using fun i : d => honto t (Pi.single i 1)
    refine ⟨(Matrix.of k) * X, fun j hj => ?_⟩
    have e1 : Supported al t (Pi.single j 1 - Ω j ᵥ* Matrix.of k) := fun l hl => by
      have e2 : l ≠ j := fun h => hl (by rw [h]; exact hj)
      rw [Pi.sub_apply, Pi.single_eq_of_ne e2, zero_sub, neg_eq_zero]
      show ∑ i, Ω j i * k i l = 0
      exact Finset.sum_eq_zero fun i _ => by rw [hk i l hl, mul_zero]
    have e2 : (Matrix.of k : Matrix d J ℝ) * Ω = 1 := by
      refine Matrix.ext fun i l => ?_
      have h3 : (k i ᵥ* Ω) l = (Pi.single i 1 : d → ℝ) l := congrFun (hk' i) l
      rw [Matrix.one_apply]
      refine h3.trans ?_
      rw [Pi.single_apply]
      exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
    have e3 := h t _ e1 (by
      rw [sub_vecMul, vecMul_vecMul, e2, vecMul_one, single_one_vecMul]
      exact sub_self _)
    rw [sub_vecMul, vecMul_vecMul, single_one_vecMul, sub_eq_zero] at e3
    exact e3
  choose Z hZ using h1
  -- an overlap makes them equal
  have h2 : ∀ t t', ov t t' → Z t = Z t' := by
    intro t t' ht
    have e1 : ∀ y : d → ℝ, y ᵥ* Z t = y ᵥ* Z t' := by
      intro y
      obtain ⟨k, hk, rfl⟩ := hov t t' ht y
      rw [vecMul_vecMul, vecMul_vecMul]
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : al t j ∧ al t' j
      · have e2 : (Ω * Z t) j = (Ω * Z t') j := (hZ t j hj.1).symm.trans (hZ t' j hj.2)
        show k j * (Ω * Z t) j i = k j * (Ω * Z t') j i
        rw [congrFun e2 i]
      · rw [hk j hj, zero_mul, zero_mul]
    exact Matrix.ext fun i l => by
      have e2 := congrFun (e1 (Pi.single i 1)) l
      rwa [single_one_vecMul, single_one_vecMul] at e2
  have h3 : ∀ t t', Z t = Z t' := fun t t' => by
    induction hconn t t' with
    | rel t t' h => exact h2 t t' h
    | refl t => rfl
    | symm t t' _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine ⟨Z t₀, funext fun j => ?_⟩
  obtain ⟨t, ht⟩ := hal j
  exact (hZ t j ht).trans (by rw [h3 t t₀]; rfl)

/-! ### (G1): the output sees all motions of the input -/

/-- The motion of the numbers when the input moves. -/
private theorem moeCore_dval (θ : (moeCore g σ ex).Wt d) (v w : Matrix T d ℝ) (t : T) (j : J) :
    fderiv ℝ ((moeCore g σ ex).val θ) v w t j
      = fderiv ℝ (fun z => g.p (σ t) z (ex j)) (v t ᵥ* router θ) (w t ᵥ* router θ)
          * (v t ⬝ᵥ value θ j)
        + g.p (σ t) (v t ᵥ* router θ) (ex j) * (w t ⬝ᵥ value θ j) := by
  have h1 := (moeCore_analytic (g := g) (σ := σ) (ex := ex)).hasDerivAt_both θ 0 v w t j
  rw [map_zero, add_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => (v t + s • w t) ᵥ* router θ) (w t ᵥ* router θ) 0 := by
    simp only [add_vecMul, smul_vecMul]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w t ᵥ* router θ)).const_add
      (v t ᵥ* router θ)
  have h3 : HasDerivAt (fun s : ℝ => (v t + s • w t) ⬝ᵥ value θ j) (w t ⬝ᵥ value θ j) 0 := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w t ⬝ᵥ value θ j)).const_add
      (v t ⬝ᵥ value θ j)
  have h4 := (g.analytic (σ t) (ex j) (v t ᵥ* router θ)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by
      rw [zero_smul, add_zero])
  have h5 := h4.fun_mul h3
  simp only [zero_smul, add_zero, Function.comp_apply] at h5
  refine h1.unique (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  show (moeCore g σ ex).val (θ + s • 0) (v + s • w) t j = _
  rw [smul_zero, add_zero]
  rfl

/-- The input with the row `x` at the token `t` and zeros elsewhere. -/
private def atToken [DecidableEq T] (t : T) : (d → ℝ) →ₗ[ℝ] Matrix T d ℝ where
  toFun x := Matrix.of fun t' => if t' = t then x else 0
  map_add' x y := by
    funext t'
    show (if t' = t then x + y else 0) = (if t' = t then x else 0) + if t' = t then y else 0
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' c x := by
    funext t'
    show (if t' = t then c • x else 0) = c • if t' = t then x else 0
    split_ifs
    · rfl
    · exact (smul_zero _).symm

/-- The motion of the output at the token `t` when the row of this token moves. -/
private noncomputable def pushAt [DecidableEq T] [DecidableEq J] (θ : (moeCore g σ ex).Wt d)
    (φ : (Gate.full J).Wt d) (Ω : Matrix J d ℝ) (v : Matrix T d ℝ) (ς : T × J → ℝ) (t : T) :
    (d → ℝ) →ₗ[ℝ] (d → ℝ) :=
  (LinearMap.proj t : Matrix T d ℝ →ₗ[ℝ] (d → ℝ))
    ∘ₗ pushMap (moeCore g σ ex) (Gate.full J) .silu (fun _ x => x) θ φ Ω v ς ∘ₗ atToken t

/-- The entries of the motion of the output. -/
private theorem pushMap_entry [DecidableEq J] (θ : (moeCore g σ ex).Wt d)
    (φ : (Gate.full J).Wt d) (Ω : Matrix J d ℝ) (v w : Matrix T d ℝ) (ς : T × J → ℝ) (t : T)
    (i : d) : pushMap (moeCore g σ ex) (Gate.full J) .silu (fun _ x => x) θ φ Ω v ς w t i
      = ∑ j, (Act.silu.slope 1 ((v * (Gate.full J).col φ) t j) (ς (t, j))
            * ((w t ⬝ᵥ fun i => (Gate.full J).col φ i j) * (moeCore g σ ex).val θ v t j)
          + Act.silu.level ((v * (Gate.full J).col φ) t j) (ς (t, j))
            * (fderiv ℝ (fun z => g.p (σ t) z (ex j)) (v t ᵥ* router θ) (w t ᵥ* router θ)
                * (v t ⬝ᵥ value θ j)
              + g.p (σ t) (v t ᵥ* router θ) (ex j) * (w t ⬝ᵥ value θ j))) * Ω j i := by
  show ∑ j, rowsMove (fun x : J → ℝ => x) _ _ t j * Ω j i = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rowsMove_apply, fderiv_fun_id]
  show gatedMove (moeCore g σ ex) (Gate.full J) .silu θ φ 1 v ς (w, 0) t j * Ω j i = _
  rw [gatedMove_input_step, moeCore_dval]
  rfl

/-- If the motion at every token is injective, so is the motion of the output. -/
private theorem injective_pushMap [DecidableEq T] [DecidableEq J] {θ : (moeCore g σ ex).Wt d}
    {φ : (Gate.full J).Wt d} {Ω : Matrix J d ℝ} {v : Matrix T d ℝ} {ς : T × J → ℝ}
    (h : ∀ t, Function.Injective (pushAt θ φ Ω v ς t)) :
    Function.Injective
      (pushMap (moeCore g σ ex) (Gate.full J) .silu (fun _ x => x) θ φ Ω v ς) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => funext fun t => ?_
  refine (injective_iff_map_eq_zero _).1 (h t) (w t) (funext fun i => ?_)
  have e1 : (atToken t (w t) : Matrix T d ℝ) t = w t := ite_eq_left rfl
  have e2 : pushMap (moeCore g σ ex) (Gate.full J) .silu (fun _ x => x) θ φ Ω v ς
      (atToken t (w t)) t i
        = pushMap (moeCore g σ ex) (Gate.full J) .silu (fun _ x => x) θ φ Ω v ς w t i := by
    rw [pushMap_entry, pushMap_entry, e1]
  exact e2.trans (congrFun (congrFun hw t) i)

/-- **For every token there are weights at which the motion at this token is injective,** at the
input with all entries `1` and the number `1` for all gates: the router is `0`, and `d` active units
have the unit vectors as their columns and their writes. Then the motion is `x_i ↦ 2 p x_i` with the
gates `p = p(0) ≠ 0` of their experts. -/
private theorem exists_pushAt [DecidableEq T] [DecidableEq J] (t : T)
    [Fintype {j // ex j ∈ σ t}] (hwide : Fintype.card d ≤ Fintype.card {j // ex j ∈ σ t}) :
    ∃ p : ((moeCore g σ ex).Wt d × (Gate.full J).Wt d) × Matrix J d ℝ, Function.Injective
      (pushAt p.1.1 p.1.2 p.2 (Matrix.of fun _ _ => 1) (fun _ => 1) t) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hwide
  -- the unit `f i` has the column `e_i` in its gate and its value, and the write `e_i`
  let c : Matrix d J ℝ := Matrix.of fun i j => if (f i).1 = j then 1 else 0
  let θ : (moeCore g σ ex).Wt d := (Matrix.of fun i => Sum.elim (fun _ => 0) fun j => c i j, 0)
  let φ : (Gate.full J).Wt d := (c, 0)
  have hc : ∀ i i', c i (f i').1 = if i = i' then 1 else 0 := fun i i' => by
    show (if (f i).1 = (f i').1 then (1 : ℝ) else 0) = _
    refine ite_congr (propext ⟨fun h => f.injective (Subtype.ext h), fun h => by rw [h]⟩)
      (fun _ => rfl) fun _ => rfl
  have hcol : (Gate.full J).col φ = c := Matrix.mul_one c
  have hx : ∀ (x : d → ℝ) i', x ⬝ᵥ (fun i => c i (f i').1) = x i' := fun x i' => by
    simp only [dotProduct, hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  refine ⟨((θ, φ), cᵀ), (injective_iff_map_eq_zero _).2 fun x hx0 => funext fun i' => ?_⟩
  have h1 := congrFun hx0 i'
  have e1 : (atToken t x : Matrix T d ℝ) t = x := ite_eq_left rfl
  have h2 : pushAt θ φ cᵀ (Matrix.of fun _ _ => 1) (fun _ => 1) t x i'
      = pushMap (moeCore g σ ex) (Gate.full J) .silu (fun _ x => x) θ φ cᵀ
        (Matrix.of fun _ _ => 1) (fun _ => 1) (atToken t x) t i' := rfl
  have hr : ∀ y : d → ℝ, y ᵥ* router θ = 0 := fun y => funext fun z => by
    show ∑ i, y i * (0 : ℝ) = 0
    simp
  rw [h2, pushMap_entry, e1, Finset.sum_eq_single (f i').1] at h1
  · have e2 : ((Matrix.of fun _ _ => 1 : Matrix T d ℝ) * (Gate.full J).col φ) t (f i').1 = 1 := by
      rw [hcol]
      exact hx (fun _ => 1) i'
    have e3 : x ⬝ᵥ (fun i => (Gate.full J).col φ i (f i').1) = x i' := by
      rw [hcol]
      exact hx x i'
    have e4 : ∀ y : d → ℝ, y ⬝ᵥ value θ (f i').1 = y i' := fun y => hx y i'
    have e5 : (moeCore g σ ex).val θ (Matrix.of fun _ _ => 1) t (f i').1
        = g.p (σ t) 0 (ex (f i').1) := by
      rw [moeCore_val, hr, e4]
      exact mul_one _
    have e6 : cᵀ (f i').1 i' = 1 := (hc i' i').trans (ite_eq_left rfl)
    rw [e2, e3, e5, hr, hr, map_zero, zero_mul, zero_add, e4, e6] at h1
    have e7 : Act.silu.slope 1 1 1 = 1 := by
      show (1 : ℝ) * 1 + 1 * (1 * (1 - 1)) = 1
      norm_num
    have e8 : Act.silu.level 1 1 = 1 := by
      show (1 : ℝ) * 1 = 1
      norm_num
    rw [e7, e8] at h1
    have h3 : 2 * g.p (σ t) 0 (ex (f i').1) * x i' = 0 := by
      have h4 : (0 : d → ℝ) i' = 0 := rfl
      rw [h4] at h1
      linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero (g.ne_zero _ _ (f i').2))
  · intro j _ hj
    have e2 : cᵀ j i' = 0 := ite_eq_right (Ne.symm hj)
    rw [e2, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### Weights with all properties -/

/-- At generic weights the pairs with factors that do not depend on the token form a space of
dimension at most `s₁`, if they do so at some weights. -/
private theorem generically_constPairs_le {K : Core T J} (hK : K.Analytic) {s₁ : ℕ}
    {θ₀ : K.Wt d} (h : Module.finrank ℝ (K.constPairs θ₀) ≤ s₁) :
    Generically fun θ : K.Wt d => Module.finrank ℝ (K.constPairs θ) ≤ s₁ := by
  let L : K.Wt d → Matrix T d ℝ → (K.Wt d × (J → ℝ)) →ₗ[ℝ] Matrix T J ℝ := fun θ v =>
    { toFun := fun x => K.dot θ v x.1 - Matrix.of fun t j => x.2 j * K.val θ v t j
      map_add' := fun x y => funext fun t => funext fun j => by
        show K.dot θ v (x.1 + y.1) t j - (x.2 j + y.2 j) * K.val θ v t j
          = (K.dot θ v x.1 t j - x.2 j * K.val θ v t j)
            + (K.dot θ v y.1 t j - y.2 j * K.val θ v t j)
        rw [map_add, Matrix.add_apply]
        ring
      map_smul' := fun c x => funext fun t => funext fun j => by
        show K.dot θ v (c • x.1) t j - c * x.2 j * K.val θ v t j
          = c * (K.dot θ v x.1 t j - x.2 j * K.val θ v t j)
        rw [map_smul, Matrix.smul_apply, smul_eq_mul]
        ring }
  have h1 : ∀ θ, commonKer (L θ) = K.constPairs θ := by
    intro θ
    refine Submodule.ext fun x => mem_commonKer.trans ⟨fun hx v t j => ?_, fun hx v => ?_⟩
    · exact sub_eq_zero.1 (congrFun (congrFun (hx v) t) j)
    · exact funext fun t => funext fun j => sub_eq_zero.2 (hx v t j)
  have h2 := generically_finrank_commonKer_le L (fun v x θ hθ => analyticAt_matrix fun t j =>
    (analyticAt_entry (hK.dot_left v x.1 θ hθ) t j).fun_sub
      (analyticAt_const.fun_mul (analyticAt_entry (hK.val_left v θ hθ) t j))) θ₀
  refine h2.mono fun θ hθ => ?_
  rw [h1, h1] at hθ
  exact hθ.trans h

/-- The rows `ω_j` with `P j` have rank `d` for a generic `Ω`, if there are at least `d` of them. -/
private theorem generically_rank_rows (P : J → Prop) [Fintype {j // P j}]
    (h : Fintype.card d ≤ Fintype.card {j // P j}) : Generically fun Ω : Matrix J d ℝ =>
      (Ω.submatrix (Subtype.val : {j // P j} → J) id).rank = Fintype.card d := by
  classical
  let l : Matrix J d ℝ →ₗ[ℝ] Matrix {j // P j} d ℝ :=
    { toFun := fun Ω => Ω.submatrix Subtype.val id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (generically_rank_eq_card h).comp_linearMap (LinearMap.toContinuousLinearMap l) fun M =>
    ⟨Matrix.of fun j i => if hj : P j then M ⟨j, hj⟩ i else 0, Matrix.ext fun j i =>
      dite_eq_left j.2⟩

open Classical in
/-- **The number of hidden units that two sets of experts share.** -/
noncomputable def shared (ex : J → X) (S S' : Finset X) : ℕ :=
  (Finset.univ.filter fun j => ex j ∈ S ∧ ex j ∈ S').card

/-- **Two tokens overlap** if at least `d` hidden units are active at both. -/
def Overlap (d : ℕ) (σ : T → Finset X) (ex : J → X) (t t' : T) : Prop :=
  d ≤ shared ex (σ t) (σ t')

/-- **Weights with all properties exist.** -/
private theorem exists_activeWeights [DecidableEq J] [Nonempty T] [Nonempty d]
    (hg : g.Rigid (Set.range σ) d) (hal : ∀ j, ∃ t, ex j ∈ σ t)
    (hex : ∀ t, ∀ x ∈ σ t, ∃ j, ex j = x)
    (hconn : ∀ t t', Relation.EqvGen (Overlap (Fintype.card d) σ ex) t t')
    (hwide : ∀ t, Overlap (Fintype.card d) σ ex t t) :
    ∃ (θ : (moeCore g σ ex).Wt d) (φ : (Gate.full J).Wt d) (Ω : Matrix J d ℝ),
      ActiveWeights (moeCore g σ ex) (Gate.full J) (Active σ ex) θ φ Ω
        (Fintype.card d * Module.finrank ℝ (g.still (Set.range σ)) + Fintype.card J) 0 := by
  have hT : DecidableEq T := Classical.decEq T
  have hdd : DecidableEq d := Classical.decEq d
  have hf1 : ∀ t, Fintype {j // ex j ∈ σ t} := fun t => Fintype.ofFinite _
  have hf2 : ∀ t t', Fintype {j // ex j ∈ σ t ∧ ex j ∈ σ t'} := fun t t' => Fintype.ofFinite _
  have hf3 : Fintype {i : T × J // ex i.2 ∈ σ i.1} := Fintype.ofFinite _
  have hf4 : Fintype {i : T × T // Overlap (Fintype.card d) σ ex i.1 i.2} := Fintype.ofFinite _
  obtain ⟨i₀⟩ := id ‹Nonempty d›
  have hd1 : 1 ≤ Fintype.card d := Fintype.card_pos
  have hJ : Nonempty J := by
    obtain ⟨t⟩ := ‹Nonempty T›
    obtain ⟨j, -⟩ := Finset.card_pos.1 (hd1.trans (hwide t))
    exact ⟨j⟩
  let P := ((moeCore g σ ex).Wt d × (Gate.full J).Wt d) × Matrix J d ℝ
  have hov : ∀ t t', Overlap (Fintype.card d) σ ex t t' →
      Fintype.card d ≤ Fintype.card {j // ex j ∈ σ t ∧ ex j ∈ σ t'} := fun t t' h => by
    unfold Overlap shared at h
    exact h.trans (le_of_eq (Fintype.card_of_subtype _ fun j => by simp).symm)
  have hwide' : ∀ t, Fintype.card d ≤ Fintype.card {j // ex j ∈ σ t} := fun t =>
    (hov t t (hwide t)).trans (Fintype.card_le_of_injective
      (fun j : {j // ex j ∈ σ t ∧ ex j ∈ σ t} => (⟨j.1, j.2.1⟩ : {j // ex j ∈ σ t}))
        fun j j' h => Subtype.ext (congrArg (fun z : {j // ex j ∈ σ t} => z.1) h))
  -- the properties hold at generic weights
  obtain ⟨θ₀, hθ₀, -⟩ := moeCore_rigid hg hal hex
  have h1 := (generically_constPairs_le moeCore_analytic hθ₀).comp_linearMap
    ((ContinuousLinearMap.fst ℝ ((moeCore g σ ex).Wt d) ((Gate.full J).Wt d)).comp
      (ContinuousLinearMap.fst ℝ ((moeCore g σ ex).Wt d × (Gate.full J).Wt d) (Matrix J d ℝ)))
        fun x => ⟨((x, 0), 0), rfl⟩
  have hv : Generically fun p : P => ∀ j, p.1.1.1 i₀ (.inr j) ≠ 0 :=
    Generically.all fun j => generically_ne (E := P)
      { toFun := fun p => p.1.1.1 i₀ (.inr j), map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨(((Matrix.of fun _ _ => 1, 0), 0), 0), one_ne_zero⟩
  have hc : Generically fun p : P => ∀ j, p.1.2.1 i₀ j ≠ 0 :=
    Generically.all fun j => generically_ne (E := P)
      { toFun := fun p => p.1.2.1 i₀ j, map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨((0, (Matrix.of fun _ _ => 1, 0)), 0), one_ne_zero⟩
  have hw : Generically fun p : P => ∀ j, p.2 j i₀ ≠ 0 :=
    Generically.all fun j => generically_ne (E := P)
      { toFun := fun p => p.2 j i₀, map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨(0, Matrix.of fun _ _ => 1), one_ne_zero⟩
  -- weights with the router `0` and value columns with all entries `1`
  obtain ⟨θ₁, hθ₁, hθ₁'⟩ : ∃ θ₁ : (moeCore g σ ex).Wt d, (∀ y : d → ℝ, y ᵥ* router θ₁ = 0) ∧
      ∀ j, value θ₁ j = fun _ => 1 :=
    ⟨(Matrix.of fun _ => Sum.elim (fun _ => 0) fun _ => 1, 0), fun y => funext fun z => by
      show ∑ i, y i * (0 : ℝ) = 0
      simp, fun _ => rfl⟩
  have hval : Generically fun p : P => ∀ i : {i : T × J // ex i.2 ∈ σ i.1},
      (moeCore g σ ex).val p.1.1 (Matrix.of fun _ => Pi.single i₀ 1) i.1.1 i.1.2 ≠ 0 :=
    Generically.all fun i => by
      refine ⟨fun p => (moeCore g σ ex).val p.1.1 (Matrix.of fun _ => Pi.single i₀ 1) i.1.1 i.1.2,
        fun p _ => analyticAt_entry ((moeCore_analytic.val_left _ _ (Set.mem_univ _)).comp_of_eq
          (analyticAt_fst.comp analyticAt_fst) rfl) _ _, ⟨((θ₁, 0), 0), ?_⟩, fun _ h => h⟩
      show g.p (σ i.1.1) ((Pi.single i₀ 1 : d → ℝ) ᵥ* router θ₁) (ex i.1.2)
        * ((Pi.single i₀ 1 : d → ℝ) ⬝ᵥ value θ₁ i.1.2) ≠ 0
      rw [hθ₁, hθ₁', single_one_dotProduct, mul_one]
      exact g.ne_zero _ _ i.2
  have hr1 := (Generically.all fun t => generically_rank_rows (d := d) (fun j => ex j ∈ σ t)
    (hwide' t)).comp_linearMap (ContinuousLinearMap.snd ℝ
      ((moeCore g σ ex).Wt d × (Gate.full J).Wt d) (Matrix J d ℝ)) fun x => ⟨(0, x), rfl⟩
  have hr2 := (Generically.all fun i : {i : T × T // Overlap (Fintype.card d) σ ex i.1 i.2} =>
    generically_rank_rows (d := d) (fun j => ex j ∈ σ i.1.1 ∧ ex j ∈ σ i.1.2)
      (hov _ _ i.2)).comp_linearMap (ContinuousLinearMap.snd ℝ
        ((moeCore g σ ex).Wt d × (Gate.full J).Wt d) (Matrix J d ℝ)) fun x => ⟨(0, x), rfl⟩
  have hpush : Generically fun p : P => ∀ t, Function.Injective
      (pushAt p.1.1 p.1.2 p.2 (Matrix.of fun _ _ => 1) (fun _ => 1) t) := by
    refine Generically.all fun t => ?_
    obtain ⟨p₀, hp₀⟩ := exists_pushAt (g := g) (σ := σ) (ex := ex) (d := d) t (hwide' t)
    refine generically_injective (P := P) (fun p =>
      pushAt p.1.1 p.1.2 p.2 (Matrix.of fun _ _ => 1) (fun _ => 1) t) (fun x p _ => ?_) hp₀
    exact analyticAt_pi_iff.1 (analyticAt_pushMap_weights_step moeCore_analytic
      (Gate.full_symmetric (d := d) (J := J)).analytic rowMap_id (Matrix.of fun _ _ => 1)
        (atToken t x) (fun _ => 1) p) t
  -- together with the rates of the gates
  obtain ⟨φ₀, hφ₀, y, hy, hyi⟩ := Gate.full_rigid (J := J) (d := d) hd1
  obtain ⟨⟨⟨θ, φ⟩, Ω⟩, ⟨⟨⟨hp, hvθ⟩, ⟨hcφ, hwΩ⟩⟩, ⟨⟨hvalθ, hrank⟩, ⟨hrank2, hinj⟩⟩⟩, hpos, hind⟩ :=
    exists_rates_and (P := P) (c := fun p => y ᵥ* (Gate.full J).col p.1.2)
      (fun j p _ => (Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul
        (analyticAt_entry ((Gate.analyticOnNhd_col
          (Gate.full_symmetric (d := d) (J := J)).analytic _ (Set.mem_univ _)).comp_of_eq
            (f := fun p : P => p.1.2) (analyticAt_snd.comp analyticAt_fst) rfl) l j)))
      (p₀ := ((0, φ₀), 0)) hy hyi
        (((h1.and hv).and (hc.and hw)).and ((hval.and hr1).and (hr2.and hpush)))
  have hcol : (Gate.full J).col φ = φ.1 := Matrix.mul_one (n := J) φ.1
  have hvne : ∀ j, value θ j ≠ 0 := fun j h => hvθ j (congrFun h i₀)
  have honto : ∀ t (y : d → ℝ), ∃ k, Supported (Active σ ex) t k ∧ k ᵥ* Ω = y := fun t y =>
    onto_of_rank (hrank t) y
  refine ⟨θ, φ, Ω, hp, ?_, fun t j hj θ' v => ?_, fun t j hj => ⟨_, hvalθ ⟨(t, j), hj⟩⟩,
    moe_secondOrder hal hvne fun j h => hcφ j ?_, fun η ξ h => ?_, ⟨y, hpos, hind⟩, honto,
      exists_link hal honto (fun t t' h y => onto_of_rank (hrank2 ⟨(t, t'), h⟩) y) hconn,
        fun j h => hwΩ j (congrFun h i₀), _, _, injective_pushMap hinj⟩
  · -- a matrix `W_G` has no symmetries
    have e1 : (Gate.full J).still φ = (⊥ : Submodule ℝ ((Gate.full J).Wt d)) := by
      refine (Submodule.eq_bot_iff _).2 fun η hη => ?_
      have e2 : (Gate.full J).dotCol φ η = η.1 := by
        refine Matrix.ext fun i j => ?_
        have e3 := Gate.hasDerivAt_col (Gate.full_symmetric (d := d) (J := J)).analytic φ η i j
        have e4 : HasDerivAt (fun r : ℝ => (Gate.full J).col (φ + r • η) i j) (η.1 i j) 0 := by
          have e5 : ∀ r : ℝ, (Gate.full J).col (φ + r • η) i j
              = φ.1 i j + r * η.1 i j := fun r => by
            have e6 : (Gate.full J).col (φ + r • η) = φ.1 + r • η.1 := Matrix.mul_one (n := J) _
            rw [e6]
            rfl
          simp only [e5]
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.1 i j)).const_add (φ.1 i j)
        exact e3.unique e4
      exact Prod.ext (e2.symm.trans ((Gate.full J).mem_still.1 hη))
        (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
    rw [e1, finrank_bot]
  · -- the number of a unit that is not active is zero
    rw [moeCore_val, g.zero_off _ _ _ hj, zero_mul]
  · rw [hcol] at h
    exact congrFun h i₀
  · -- the factors do not depend on the token, as `ė_j = ξ_tj e_j`
    refine ⟨fun j => value η j i₀ / value θ j i₀, fun t j hj => ?_⟩
    have e1 := (one_unit (R₀ := router θ) (R := router η) (g.analytic (σ t) (ex j))
      (g.ne_zero _ _ hj) (hvne j) fun y => by
        have e2 := h (Matrix.of fun _ => y) t j hj
        rw [moeCore_dot, moeCore_val] at e2
        exact e2).1
    have e2 : value η j i₀ = ξ t j * value θ j i₀ := congrFun e1 i₀
    exact (eq_div_iff (hvθ j)).2 e2.symm

/-- **A mixture of SwiGLU experts in which the tokens use at least `d` hidden units and are
connected by overlaps of at least `d` hidden units** has the property that the induction for
networks without skips uses. -/
theorem moe_chained [Nonempty T] [Nonempty d] (hg : g.Rigid (Set.range σ) d)
    (hex : ∀ t, ∀ x ∈ σ t, ∃ j, ex j = x) (hwide : ∀ t, Overlap (Fintype.card d) σ ex t t)
    (hconn : ∀ t t', Relation.EqvGen (Overlap (Fintype.card d) σ ex) t t') :
    Chained (gluMoE d .silu g σ ex) (moeSym g ex (Set.range σ) (Fintype.card d)) := by
  classical
  -- the layer with the used units only
  let ex' : Used (Set.range σ) ex → X := fun j => ex j.1
  have hov : ∀ t t', Overlap (Fintype.card d) σ ex t t' → Overlap (Fintype.card d) σ ex' t t' := by
    intro t t' h
    refine h.trans (Finset.card_le_card_of_surjOn (fun j : Used (Set.range σ) ex => j.1) ?_)
    intro j hj
    have h1 := (Finset.mem_filter.1 hj).2
    exact ⟨⟨j, σ t, ⟨t, rfl⟩, h1.1⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩),
      rfl⟩
  have hconn' : ∀ t t', Relation.EqvGen (Overlap (Fintype.card d) σ ex') t t' := fun t t' =>
    (hconn t t').mono hov
  have hJ : Nonempty (Used (Set.range σ) ex) := by
    obtain ⟨t⟩ := id ‹Nonempty T›
    obtain ⟨j, -⟩ := Finset.card_pos.1 ((Fintype.card_pos (α := d)).trans_le (hov t t (hwide t)))
    exact ⟨j⟩
  have h1 := exists_activeWeights (ex := ex') hg (fun j => by
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := j.2
      exact ⟨t, ht⟩) (fun t x hx => by
        obtain ⟨j, rfl⟩ := hex t x hx
        exact ⟨⟨j, σ t, ⟨t, rfl⟩, hx⟩, rfl⟩) hconn' fun t => hov t t (hwide t)
  have hG := (Gate.full_symmetric (d := d) (J := Used (Set.range σ) ex)).analytic
  have h3 := gated_analytic (d := d) (a := .silu) (moeCore_analytic (g := g) (σ := σ) (ex := ex'))
    hG
  have h2 := chained_of_activeWeights (gatedForm_gated (d := d) (a := .silu)
    (moeCore_analytic (g := g) (σ := σ) (ex := ex')) hG) h3 moeCore_analytic hG h1
  exact chained_of_surjective h2 h3 (restrict d .silu g σ ex) (restrict_surjective .silu g σ ex)
    (out_restrict .silu g σ ex) (finrank_ker_restrict .silu g σ ex).le

/-! ### The condition on the sets of experts that occur -/

/-- **The selections `𝒮` are connected by shared hidden units:** every one of them has at least `d`
hidden units, and any two are connected by a chain in `𝒮` in which neighbors share at least `d`. -/
def Connected (d : ℕ) (ex : J → X) (𝒮 : Set (Finset X)) : Prop :=
  (∀ S ∈ 𝒮, d ≤ shared ex S S) ∧ ∀ S ∈ 𝒮, ∀ S' ∈ 𝒮,
    Relation.EqvGen (fun A B => A ∈ 𝒮 ∧ B ∈ 𝒮 ∧ d ≤ shared ex A B) S S'

omit [Fintype X] [Fintype T] in
/-- Then the tokens with these selections are connected by overlaps. -/
theorem Connected.tokens {n : ℕ} (h : Connected n ex (Set.range σ)) (t t' : T) :
    Relation.EqvGen (Overlap n σ ex) t t' := by
  have h1 : ∀ S S', Relation.EqvGen (fun A B => A ∈ Set.range σ ∧ B ∈ Set.range σ
      ∧ n ≤ shared ex A B) S S' → (S ∈ Set.range σ ↔ S' ∈ Set.range σ) ∧
        ∀ t t', σ t = S → σ t' = S' → Relation.EqvGen (Overlap n σ ex) t t' := by
    intro S S' hS
    induction hS with
    | rel A B hAB =>
      refine ⟨⟨fun _ => hAB.2.1, fun _ => hAB.1⟩, fun t t' ht ht' => .rel _ _ ?_⟩
      show n ≤ shared ex (σ t) (σ t')
      rw [ht, ht']
      exact hAB.2.2
    | refl A =>
      refine ⟨Iff.rfl, fun t t' ht ht' => .rel _ _ ?_⟩
      show n ≤ shared ex (σ t) (σ t')
      rw [ht, ht']
      exact h.1 A ⟨t, ht⟩
    | symm A B _ ih => exact ⟨ih.1.symm, fun t t' ht ht' => (ih.2 t' t ht' ht).symm _ _⟩
    | trans A B C _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun t t' ht ht' => ?_⟩
      obtain ⟨t'', ht''⟩ := ih1.1.1 ⟨t, ht⟩
      exact (ih1.2 t t'' ht ht'').trans _ _ _ (ih2.2 t'' t' ht'' ht')
  exact (h1 _ _ (h.2 (σ t) ⟨t, rfl⟩ (σ t') ⟨t', rfl⟩)).2 t t' rfl rfl

/-- **The step for a mixture of experts whose selections are connected by shared hidden units.** -/
theorem moe_chained_of_connected [Nonempty T] [Nonempty d] (hg : g.Rigid (Set.range σ) d)
    (hex : Function.Surjective ex) (hc : Connected (Fintype.card d) ex (Set.range σ)) :
    Chained (gluMoE d .silu g σ ex) (moeSym g ex (Set.range σ) (Fintype.card d)) :=
  moe_chained hg (fun _ x _ => hex x) (fun t => hc.1 _ ⟨t, rfl⟩) hc.tokens

end MoE
