import LinearHybrid.General.Isolated
import LinearHybrid.General.Tangent
import LinearHybrid.Layers.GateNumbers

/-!
# What stands between the gated numbers and `W_O`

Paper, Appendix B.4: the outputs of a layer are `y_t = f_t W_O`. In most layers `f_t = g_t ⊙ p_t`
with the output gates `g_t`. In Mamba-2 `f_t = γ ⊙ N(g_t ⊙ o_t)`, so a normalization stands between
the gated numbers and `W_O`. Both are covered here by a map `m μ` of the rows, which may depend on
`μ = 1/λ`.

* `RowMap`: what the proof of Theorem 4 uses of these maps.
* `rowMap_id`, `rowMap_rmsGroups`: the identity and an RMSNorm on groups of channels.
* `onRows`, `rowsMove`: the map on all rows of a matrix, and its derivative.
* `RowMap.eq_zero_of_comp`: an analytic function that vanishes on the image of the map vanishes
  everywhere.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J : Type} [Fintype T] [Fintype J]

/-- **Maps of the rows** that depend on a number `μ`. They are analytic for `μ ≠ 0`, and for `μ = 0`
where no entry of the row vanishes; the derivative of `m 1` is injective; and at a row with only one
entry that is not zero, it keeps motions of this entry at this entry. -/
structure RowMap (m : ℝ → (J → ℝ) → J → ℝ) : Prop where
  analyticAt : ∀ μ x, (μ ≠ 0 ∨ ∀ j, x j ≠ 0) →
    AnalyticAt ℝ (fun p : ℝ × (J → ℝ) => m p.1 p.2) (μ, x)
  injective : ∀ x, Function.Injective (fderiv ℝ (m 1) x)
  single : ∀ [DecidableEq J] (j : J) (s y : ℝ) (l : J), l ≠ j →
    fderiv ℝ (m 1) (Pi.single j s) (Pi.single j y) l = 0

/-- The identity on every row. -/
theorem rowMap_id : RowMap fun (_ : ℝ) (x : J → ℝ) => x where
  analyticAt μ x _ := analyticAt_snd
  injective x := by
    rw [fderiv_fun_id]
    exact Function.injective_id
  single j s y l hl := by
    rw [fderiv_fun_id]
    exact Pi.single_eq_of_ne hl _

/-! ### An RMSNorm on groups of channels -/

section Rms

variable {B : Type} [DecidableEq B] {grp : J → B} {ε : B → ℝ}

/-- The derivative of an RMSNorm on groups. -/
theorem fderiv_rmsGroups (hε : ∀ b, 0 < ε b) (x y : J → ℝ) (j : J) :
    fderiv ℝ (rmsGroups grp ε) x y j
      = (Real.sqrt ((∑ l with grp l = grp j, x l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j)))⁻¹ * (y j
        - ((∑ l with grp l = grp j, x l ^ 2) /
            ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
          * ((∑ l with grp l = grp j, x l * y l) /
            ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)) * x j) := by
  have h0 : AnalyticAt ℝ (rmsGroups grp ε) x := analyticAt_pi_iff.2 fun j =>
    analyticAt_rmsGroups grp hε (f := fun x : J → ℝ => x)
      (fun l => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) l).analyticAt x) j
  have h1 : HasDerivAt (fun r : ℝ => x + r • y) y 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    rwa [one_smul] at h2
  have h3 := h0.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
    (by rw [zero_smul, add_zero])
  have h4 := hasDerivAt_rmsGroups grp hε (v := fun r : ℝ => x + r • y) (v' := y) (s := 0)
    (fun l => hasDerivAt_pi.1 h1 l) j
  have h5 := (hasDerivAt_pi.1 h3 j).unique h4
  simpa only [zero_smul, add_zero] using h5

/-- The derivative of an RMSNorm on groups is injective. -/
theorem injective_fderiv_rmsGroups (hε : ∀ b, 0 < ε b) (x : J → ℝ) :
    Function.Injective (fderiv ℝ (rmsGroups grp ε) x) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => funext fun j => ?_
  have hn := rmsGroups_pos grp hε x j
  have hs := inv_ne_zero (Real.sqrt_pos.2 hn).ne'
  have hm : (0 : ℝ) < ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩⟩)
  -- the equation without the root, for every entry of the group
  have h1 : ∀ l, grp l = grp j → y l = ((∑ l with grp l = grp j, x l ^ 2) /
      ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
        * ((∑ l with grp l = grp j, x l * y l) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)) * x l := by
    intro l hl
    have h2 : fderiv ℝ (rmsGroups grp ε) x y l = 0 := congrFun hy l
    rw [fderiv_rmsGroups hε, hl] at h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hs)
  -- the sum over the group
  have h3 : ∑ l with grp l = grp j, x l * y l = ((∑ l with grp l = grp j, x l ^ 2) /
      ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
        * ((∑ l with grp l = grp j, x l * y l) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ))
        * ∑ l with grp l = grp j, x l ^ 2 := by
    conv_lhs => rw [Finset.sum_congr rfl fun l hl => by rw [h1 l (Finset.mem_filter.1 hl).2]]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h4 : ∑ l with grp l = grp j, x l * y l = 0 := by
    generalize ∑ l with grp l = grp j, x l * y l = A at *
    generalize ∑ l with grp l = grp j, x l ^ 2 = S at *
    generalize ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) = m at *
    have h5 : (S / m + ε (grp j)) * A = A / m * S := by
      have h6 : (S / m + ε (grp j)) * (S / m + ε (grp j))⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
      linear_combination (S / m + ε (grp j)) * h3 + (A / m * S) * h6
    have h7 : ε (grp j) * A = 0 := by linear_combination h5
    exact (mul_eq_zero.1 h7).resolve_left (hε _).ne'
  rw [h1 j rfl, h4]
  simp

omit [Fintype J] in
/-- The factor `a.unit μ` is zero at most for `μ = 0`. -/
theorem Act.unit_ne_zero (a : Act) {μ : ℝ} (hμ : μ ≠ 0) : a.unit μ ≠ 0 := by
  cases a
  · exact one_ne_zero
  · exact hμ

/-- **An RMSNorm on groups of channels** of a row that is multiplied by `a.unit μ`: its constants
are then multiplied by the square of this number. -/
theorem rowMap_rmsGroups (hε : ∀ b, 0 < ε b) (a : Act) :
    RowMap fun μ : ℝ => rmsGroups grp fun b => ε b * a.unit μ ^ 2 := by
  have h1 : (fun b => ε b * a.unit 1 ^ 2) = ε := funext fun b => by
    rw [a.unit_one, one_pow, mul_one]
  refine ⟨fun μ x hx => analyticAt_pi_iff.2 fun j => ?_, ?_, ?_⟩
  · have hcoord : ∀ l, AnalyticAt ℝ (fun p : ℝ × (J → ℝ) => p.2 l) (μ, x) := fun l =>
      analyticAt_pi_iff.1 analyticAt_snd l
    have hm : (0 : ℝ) < ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩⟩)
    have hpos : 0 < (∑ l with grp l = grp j, x l ^ 2) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j) * a.unit μ ^ 2 := by
      rcases hx with hμ | hx
      · exact add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm.le)
          (mul_pos (hε _) (sq_pos_of_ne_zero (a.unit_ne_zero hμ)))
      · exact add_pos_of_pos_of_nonneg (div_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩, sq_pos_of_ne_zero (hx j)⟩) hm)
            (mul_nonneg (hε _).le (sq_nonneg _))
    have hn : AnalyticAt ℝ (fun p : ℝ × (J → ℝ) => (∑ l with grp l = grp j, p.2 l ^ 2) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j) * a.unit p.1 ^ 2)
          (μ, x) :=
      ((Finset.analyticAt_fun_sum _ fun l _ => (hcoord l).fun_pow 2).div_const).fun_add
        (analyticAt_const.fun_mul ((a.analyticAt_unit analyticAt_fst).fun_pow 2))
    exact (((analyticAt_sqrt hpos).comp_of_eq hn rfl).fun_inv
      (Real.sqrt_pos.2 hpos).ne').fun_mul (hcoord j)
  · show ∀ x, Function.Injective (fderiv ℝ (rmsGroups grp fun b => ε b * a.unit 1 ^ 2) x)
    rw [h1]
    exact injective_fderiv_rmsGroups hε
  · intro _ j s y l hl
    show fderiv ℝ (rmsGroups grp fun b => ε b * a.unit 1 ^ 2) _ _ l = 0
    rw [h1, fderiv_rmsGroups hε, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
    simp

end Rms

/-! ### The map on all rows of a matrix -/

/-- The map on all rows. -/
def onRows (f : (J → ℝ) → J → ℝ) (F : Matrix T J ℝ) : Matrix T J ℝ := Matrix.of fun t => f (F t)

/-- The motion of `onRows f F` when `F` moves by `F'`. -/
noncomputable def rowsMove (f : (J → ℝ) → J → ℝ) (F : Matrix T J ℝ) :
    Matrix T J ℝ →ₗ[ℝ] Matrix T J ℝ where
  toFun F' := Matrix.of fun t => fderiv ℝ f (F t) (F' t)
  map_add' F' F'' := by
    funext t
    exact map_add (fderiv ℝ f (F t)) (F' t) (F'' t)
  map_smul' c F' := by
    funext t
    exact map_smul (fderiv ℝ f (F t)) c (F' t)

omit [Fintype T] [Fintype J] in
/-- The rows of `rowsMove`. -/
theorem rowsMove_apply (f : (J → ℝ) → J → ℝ) (F F' : Matrix T J ℝ) (t : T) :
    rowsMove f F F' t = fderiv ℝ f (F t) (F' t) := rfl

/-- The derivative of the map on all rows. -/
theorem hasFDerivAt_onRows {f : (J → ℝ) → J → ℝ} (F : Matrix T J ℝ)
    (hf : ∀ t, DifferentiableAt ℝ f (F t)) :
    HasFDerivAt (onRows f : Matrix T J ℝ → Matrix T J ℝ)
      (LinearMap.toContinuousLinearMap (rowsMove f F)) F := by
  refine (hasFDerivAt_pi' (𝕜 := ℝ) (F' := fun _ : T => J → ℝ)).2 fun t => ?_
  have h1 : HasFDerivAt (fun F : Matrix T J ℝ => F t)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => J → ℝ) t) F :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => J → ℝ) t).hasFDerivAt
  exact (hf t).hasFDerivAt.comp F h1

/-- The map on all rows is analytic where the map is analytic at every row. -/
theorem analyticAt_onRows {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℝ → (J → ℝ) → J → ℝ} {μ : P → ℝ} {F : P → Matrix T J ℝ} {x : P}
    (hm : ∀ t, AnalyticAt ℝ (fun p : ℝ × (J → ℝ) => m p.1 p.2) (μ x, F x t))
    (hμ : AnalyticAt ℝ μ x) (hF : AnalyticAt ℝ F x) :
    AnalyticAt ℝ (fun x => onRows (m (μ x)) (F x)) x :=
  analyticAt_pi_iff.2 fun t => (hm t).comp_of_eq (hμ.prod (analyticAt_pi_iff.1 hF t)) rfl

/-- The motion of the rows is analytic where the map is analytic at every row. -/
theorem analyticAt_rowsMove {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℝ → (J → ℝ) → J → ℝ} {μ : P → ℝ} {F F' : P → Matrix T J ℝ} {x : P}
    (hm : ∀ t, AnalyticAt ℝ (fun p : ℝ × (J → ℝ) => m p.1 p.2) (μ x, F x t))
    (hμ : AnalyticAt ℝ μ x) (hF : AnalyticAt ℝ F x) (hF' : AnalyticAt ℝ F' x) :
    AnalyticAt ℝ (fun x => rowsMove (m (μ x)) (F x) (F' x)) x := by
  refine analyticAt_pi_iff.2 fun t => ?_
  have hb : AnalyticAt ℝ (fun x => (μ x, F x t)) x := hμ.prod (analyticAt_pi_iff.1 hF t)
  -- it is the derivative of `(μ, x) ↦ m μ x` along `(0, x')`
  have h1 : AnalyticAt ℝ (fun x => fderiv ℝ (fun q : ℝ × (J → ℝ) => m q.1 q.2) (μ x, F x t)
      ((0 : ℝ), F' x t)) x :=
    analyticAt_fderiv_apply (hm t) hb (analyticAt_const.prod (analyticAt_pi_iff.1 hF' t))
  refine h1.congr ?_
  filter_upwards [hb.continuousAt.eventually (hm t).eventually_analyticAt] with y hy
  have h3 := hy.differentiableAt.hasFDerivAt.comp (F y t)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (μ y) (F y t))
  exact (DFunLike.congr_fun h3.fderiv (F' y t)).symm

namespace RowMap

variable {m : ℝ → (J → ℝ) → J → ℝ}

/-- For `μ = 1` the map is analytic everywhere. -/
theorem analytic_one (hm : RowMap m) : AnalyticOnNhd ℝ (m 1) Set.univ := fun x _ =>
  (hm.analyticAt 1 x (Or.inl one_ne_zero)).comp_of_eq (f := fun x : J → ℝ => ((1 : ℝ), x))
    (analyticAt_const.prod analyticAt_id) rfl

/-- The derivative of the map on all rows, for `μ = 1`. -/
theorem fderiv_onRows (hm : RowMap m) (F F' : Matrix T J ℝ) :
    fderiv ℝ (onRows (m 1) : Matrix T J ℝ → Matrix T J ℝ) F F' = rowsMove (m 1) F F' := by
  rw [(hasFDerivAt_onRows F fun t =>
    (hm.analytic_one (F t) (Set.mem_univ _)).differentiableAt).fderiv]
  rfl

/-- The map on all rows is analytic, for `μ = 1`. -/
theorem analyticOnNhd_onRows (hm : RowMap m) :
    AnalyticOnNhd ℝ (onRows (m 1) : Matrix T J ℝ → Matrix T J ℝ) Set.univ := fun F _ =>
  analyticAt_pi_iff.2 fun t => (hm.analytic_one (F t) (Set.mem_univ _)).comp_of_eq
    (analyticAt_pi_iff.1 analyticAt_id t) rfl

omit [Fintype T] in
/-- The derivative of the map on all rows is injective, for `μ = 1`. -/
theorem injective_rowsMove (hm : RowMap m) (F : Matrix T J ℝ) :
    Function.Injective (rowsMove (m 1) F : Matrix T J ℝ →ₗ[ℝ] Matrix T J ℝ) :=
  fun _ _ h => funext fun t => hm.injective (F t) (congrFun h t)

/-- **An analytic function that vanishes on the image of the map vanishes everywhere,** as the image
contains an open set. -/
theorem eq_zero_of_comp (hm : RowMap m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Matrix T J ℝ → E} (hg : AnalyticOnNhd ℝ g Set.univ)
    (h : ∀ F : Matrix T J ℝ, g (onRows (m 1) F) = 0) (X : Matrix T J ℝ) : g X = 0 := by
  have h1 : HasStrictFDerivAt (onRows (m 1) : Matrix T J ℝ → Matrix T J ℝ)
      (fderiv ℝ (onRows (m 1)) (0 : Matrix T J ℝ)) 0 :=
    (hm.analyticOnNhd_onRows 0 (Set.mem_univ _)).hasStrictFDerivAt
  have h2 : Function.Surjective (fderiv ℝ (onRows (m 1)) (0 : Matrix T J ℝ)) := by
    refine (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (onRows (m 1)) (0 : Matrix T J ℝ)).toLinearMap)).1 fun x y hxy => ?_
    refine hm.injective_rowsMove 0 ?_
    rw [← hm.fderiv_onRows, ← hm.fderiv_onRows]
    exact hxy
  have h3 := h1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 h2)
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (onRows (m 1) (0 : Matrix T J ℝ))) ?_ (Set.mem_univ X)
  show ∀ᶠ X in 𝓝 (onRows (m 1) (0 : Matrix T J ℝ)), g X = 0
  rw [← h3]
  exact Filter.eventually_map.2 (Eventually.of_forall h)

end RowMap

end LinearHybrid
