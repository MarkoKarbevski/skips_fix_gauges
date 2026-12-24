import SkipsLean.OneHot.Quadrics
import SkipsLean.OneHot.Rank

/-!
# At almost all weights no redundancy of a small vocabulary passes the first attention block

Paper (extended abstract): the appendix on language models. For every vocabulary with at least `d`
words and almost all weights, the rows of every hidden state after the first block, an attention
block in which a token sees another token, lie on no common quadric `r Q rᵀ = 0` (`QuadricFree`).
`OneHot/LaterStates.lean` has the consequences for the changes of basis that pass there. The
theorems cover the six cases: without skips and with identity skips, and without normalization, for
`ε > 0` and for `ε = 0`. For `ε = 0` without skips the weights are those that can be joined to
weights with a table of equal words (`JoinedToEqualWords`).

`ae_quadricFree`, `ae_quadricFree_residual_zero` and `ae_quadricFree_skipless_zero` pass from one
choice of weights to almost all, for any network of analytic blocks.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

section Helpers

open Filter
open scoped Topology

/-! ### The core: a family of rows that lies on no common quadric at one point -/

/-- **The core:** let the rows `r_i(x)` be analytic on a connected open set `U`. If at some
`x₀ ∈ U` no symmetric `Q ≠ 0` has `r_i Q r_iᵀ = 0` for all `i`, the same holds at almost every
`x ∈ U`. The entries of `Q` are the coordinates; the equations `r_i Q r_iᵀ = 0` and `Q_ab = Q_ba`
have a coefficient matrix `M(x)`. With a left inverse `K` of `M(x₀)` the determinant of `K M(x)` is
analytic on `U` and equal to `1` at `x₀`, so it vanishes only on a null subset of `U`. -/
private theorem ae_quadricFree_rows_qge {X ι d : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] [Fintype ι] [Fintype d] {U : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) (r : ι → X → d → ℝ)
    (hr : ∀ i a, AnalyticOnNhd ℝ (fun x => r i x a) U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (h₀ : ∀ Q : Matrix d d ℝ, Qᵀ = Q → (∀ i, (r i x₀ ᵥ* Q) ⬝ᵥ r i x₀ = 0) → Q = 0) :
    ∀ᵐ x ∂μ, x ∈ U →
      ∀ Q : Matrix d d ℝ, Qᵀ = Q → (∀ i, (r i x ᵥ* Q) ⬝ᵥ r i x = 0) → Q = 0 := by
  classical
  -- the coefficient matrix of the equations
  let M : X → Matrix (ι ⊕ d × d) (d × d) ℝ := fun x => Matrix.of fun e p => match e with
    | Sum.inl i => r i x p.1 * r i x p.2
    | Sum.inr q => (if p = q then 1 else 0) - (if p = q.swap then 1 else 0)
  have hM1 : ∀ x (v : d × d → ℝ) i,
      (M x *ᵥ v) (Sum.inl i) = (r i x ᵥ* Matrix.of fun a b => v (a, b)) ⬝ᵥ r i x := by
    intro x v i
    show ∑ p : d × d, r i x p.1 * r i x p.2 * v p
      = ∑ b, (∑ a, r i x a * v (a, b)) * r i x b
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hM2 : ∀ x (v : d × d → ℝ) a b, (M x *ᵥ v) (Sum.inr (a, b)) = v (a, b) - v (b, a) := by
    intro x v a b
    show ∑ p : d × d, ((if p = (a, b) then (1 : ℝ) else 0) - (if p = (b, a) then 1 else 0)) * v p
      = _
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  -- at `x₀` the equations have only the solution `0`, so there is a left inverse
  have hinj : LinearMap.ker (M x₀).mulVecLin = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have hv' : M x₀ *ᵥ v = 0 := hv
    have h1 := h₀ (Matrix.of fun a b => v (a, b))
      (by
        ext a b
        have h2 := (hM2 x₀ v b a).symm.trans (congrFun hv' _)
        exact sub_eq_zero.1 h2)
      fun i => (hM1 x₀ v i).symm.trans (congrFun hv' _)
    exact funext fun p => congrFun (congrFun h1 p.1) p.2
  obtain ⟨K, hK⟩ := (M x₀).mulVecLin.exists_leftInverse_of_injective hinj
  let K' : Matrix (d × d) (ι ⊕ d × d) ℝ := LinearMap.toMatrix' K
  have hK' : K' * M x₀ = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hK
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at h1
    exact h1
  -- the determinant of `K M(x)` is analytic on `U`
  have hMa : ∀ e p, AnalyticOnNhd ℝ (fun x => M x e p) U := by
    rintro (i | q) p
    · exact (hr i p.1).mul (hr i p.2)
    · exact analyticOnNhd_const
  have hφ : AnalyticOnNhd ℝ (fun x => (K' * M x).det) U := by
    simp only [Matrix.det_apply', Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun e _ =>
        analyticOnNhd_const.mul (hMa e i))
  have hnull := measure_zeroSet_of_analyticOnNhd_of_isPreconnected μ hU hUc hφ
    ⟨x₀, hx₀, by rw [hK', Matrix.det_one]; exact one_ne_zero⟩
  have hae0 : ∀ᵐ x ∂μ, ¬ (x ∈ U ∧ (K' * M x).det = 0) := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  -- where it is not `0`, the equations have only the solution `0`
  filter_upwards [hae0] with x hx hxU Q hQ hQr
  have hv : M x *ᵥ (fun p => Q p.1 p.2) = 0 := by
    funext e
    rcases e with i | ⟨a, b⟩
    · exact (hM1 x _ i).trans (hQr i)
    · exact (hM2 x _ a b).trans (sub_eq_zero.2 (congrFun (congrFun hQ b) a))
  have h1 := Matrix.eq_zero_of_mulVec_eq_zero (M := K' * M x) (fun h => hx ⟨hxU, h⟩)
    (v := fun p => Q p.1 p.2) (by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  ext a b
  exact congrFun h1 (a, b)

/-! ### Helpers for `ε = 0` without skips (copies of the private helpers of `OneHot/Rank.lean`) -/

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-- The product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_qge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f x, g x)).comp₂ hf hg

omit [Fintype T] [DecidableEq d] in
/-- A linear map of the parameters is analytic. -/
private theorem analyticAt_lin_qge {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- **One removal:** removing the zeros of an analytic map into a space of dimension at least two
with an onto derivative keeps an open connected set with null complement so. -/
private theorem removal_qge {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure] (hν : ν {0} = 0)
    (hF : 2 ≤ Module.finrank ℝ F) {U : Set E} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hU0 : μ Uᶜ = 0) (g : E → F) (hg : ∀ x ∈ U, AnalyticAt ℝ g x)
    (hs : ∀ x ∈ U, Function.Surjective (fderiv ℝ g x)) :
    ∃ V ⊆ U, IsOpen V ∧ IsPreconnected V ∧ μ Vᶜ = 0 ∧ ∀ x ∈ V, g x ≠ 0 := by
  have hc : ContinuousOn g U := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  refine ⟨U \ {x | g x = 0}, Set.sdiff_subset,
    hc.isOpen_inter_preimage hU isOpen_compl_singleton,
    isPreconnected_diff_zeroSet_of_surjective hF hU hUc g fun x hx _ =>
      ⟨_, (hg x hx).hasStrictFDerivAt, hs x hx⟩, ?_, fun x hx => hx.2⟩
  have h1 := measure_inter_preimage_eq_zero_of_surjective_fderiv μ ν g U
    hU (fun x hx => (hg x hx).contDiffAt.contDiffWithinAt) hs {0} hν
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hU0 h1)
  by_cases hxU : x ∈ U
  · refine Or.inr ⟨hxU, ?_⟩
    by_contra h0
    exact hx ⟨hxU, h0⟩
  · exact Or.inl hxU

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- If `g` is affine along the curve `γ`, `g (γ s) = g x + s y`, then `𝐃g(x)` maps the velocity of
`γ` to `y`. -/
private theorem fderiv_eq_of_curve_qge {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x η : E} {y : F} (γ : ℝ → E)
    (hg : DifferentiableAt ℝ g x) (hγ : HasDerivAt γ η 0) (hγ0 : γ 0 = x)
    (hline : ∀ s : ℝ, g (γ s) = g x + s • y) : fderiv ℝ g x η = y := by
  have h1 : HasDerivAt (fun s : ℝ => g (γ s)) (fderiv ℝ g x η) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  have h2 : HasDerivAt (fun s : ℝ => g (γ s)) y 0 := by
    have e : (fun s : ℝ => g (γ s)) = fun s => g x + s • y := funext hline
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add (g x)
    rw [one_smul] at h
    rw [e]
    exact h
  exact h1.unique h2

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The line `s ↦ x + s η` has the velocity `η`. -/
private theorem hasDerivAt_add_smul_qge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x η : E) : HasDerivAt (fun s : ℝ => x + s • η) η 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add x
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- A nonzero row times a matrix reaches every row. -/
private theorem exists_vecMul_eq_qge {m n : Type*} [Fintype m] (v : m → ℝ) (hv : v ≠ 0)
    (y : n → ℝ) : ∃ M : Matrix m n ℝ, v ᵥ* M = y := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h0 => hv (dotProduct_self_eq_zero.1 h0)
  refine ⟨Matrix.of fun i j => (v ⬝ᵥ v)⁻¹ * v i * y j, ?_⟩
  funext j
  have e : (v ᵥ* Matrix.of fun i j => (v ⬝ᵥ v)⁻¹ * v i * y j) j
      = ((v ⬝ᵥ v)⁻¹ * y j) * ∑ i, v i * v i := by
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← dotProduct, mul_comm, ← mul_assoc, mul_inv_cancel₀ hvv, one_mul]

omit [DecidableEq d] in
/-- `h_j` is analytic in the weights where `χ` is analytic at the earlier hidden states. -/
private theorem analyticAt_hidden_skips_qge (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (j : Fin (L + 1)) (h : ∀ i, i < j → AnalyticAt ℝ A.χ (hidden A S θ x i)) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A S θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    -- `h_0 = x E` is linear in `E`
    simp only [hidden_zero]
    exact analyticAt_matMul_qge analyticAt_const
      (analyticAt_lin_qge (Params.linE (A := A) (dIn := dIn) (dOut := dOut)) θ)
  | succ ℓ ih =>
    -- `h_{ℓ+1} = h_ℓ S_ℓ + f_ℓ (χ(h_ℓ) W_read) W_write`
    have hlt : ℓ.castSucc < ℓ.succ := Fin.castSucc_lt_succ
    have hh := ih fun i hi => h i (hi.trans hlt)
    have hN : AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A S θ' x ℓ.castSucc)) θ :=
      AnalyticAt.comp (f := fun θ' : Params A dIn dOut => hidden A S θ' x ℓ.castSucc) (x := θ)
        (h ℓ.castSucc hlt) hh
    simp only [hidden_succ]
    exact (analyticAt_matMul_qge hh analyticAt_const).add
      (analyticAt_matMul_qge ((hf ℓ _ (Set.mem_univ _)).comp (analyticAt_matMul_qge hN
        (analyticAt_lin_qge (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)))
        (analyticAt_lin_qge (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ))

omit [DecidableEq d] in
/-- The same without skips, where no earlier hidden state has a zero row. -/
private theorem analyticAt_hidden_qge (A : Arch T d L)
    (hχ : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (j : Fin (L + 1)) (h : ∀ i, i < j → ∀ t, hidden A 0 θ x i t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' x j) θ :=
  analyticAt_hidden_skips_qge A 0 hf θ x j fun i hi => hχ _ (h i hi)

omit [Fintype T] [DecidableEq d] in
/-- RMSNorm with `ε = 0` maps a nonzero row to a nonzero row. -/
private theorem rmsRow_ne_zero_qge (v : d → ℝ) (hv : v ≠ 0) : rmsRow 0 v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have hvv : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)) ?_
    exact fun h0 => hv (dotProduct_self_eq_zero.1 h0.symm)
  have hx : 0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) + 0 := by
    rw [add_zero]; exact div_pos hvv hcard
  exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 hx).ne') hv

omit [Fintype T] in
/-- `(1 a) M = 1 (a M)`. -/
private theorem rowsEq_mul_qge {m n : Type*} [Fintype m] (a : m → ℝ) (M : Matrix m n ℝ) :
    rowsEq T a * M = rowsEq T (a ᵥ* M) := by
  funext t
  rw [Matrix.mul_apply_eq_vecMul]
  rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- **Equal rows stay equal:** the hidden states of an input with equal rows have equal rows. -/
private theorem hidden_rowsEq_qge (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (θ : Params A dIn dOut) (ξ : dIn → ℝ) (t₀ : T)
    (j : Fin (L + 1)) :
    hidden A 0 θ (rowsEq T ξ) j = rowsEq T (hidden A 0 θ (rowsEq T ξ) j t₀) := by
  suffices h : ∃ a, hidden A 0 θ (rowsEq T ξ) j = rowsEq T a by
    obtain ⟨a, ha⟩ := h
    rw [ha]; rfl
  induction j using Fin.induction with
  | zero => exact ⟨_, by rw [hidden_zero, rowsEq_mul_qge]⟩
  | succ ℓ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨φ, hφ, -⟩ := hrow ℓ
    refine ⟨φ (rmsRow 0 a ᵥ* θ.read ℓ) ᵥ* θ.write ℓ, ?_⟩
    have h1 : rmsNorm 0 (rowsEq T a) = rowsEq T (rmsRow 0 a) := rfl
    rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add, ha, hχ, h1,
      rowsEq_mul_qge, hφ, rowsEq_mul_qge]

omit [DecidableEq d] in
/-- **The set `𝒪`, by induction on the hidden state:** inside the weights at which no row of
`h_0, …, h_k` vanishes at the input `1 ξ`, `ξ ≠ 0`, there is an open connected set with null
complement. -/
private theorem exists_connected_qge (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (ξ : dIn → ℝ) (hξ : ξ ≠ 0) (t₀ : T)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] (k : Fin (L + 1)) :
    ∃ V : Set (Params A dIn dOut), IsOpen V ∧ IsPreconnected V ∧ μ Vᶜ = 0 ∧
      ∀ θ ∈ V, ∀ j, j ≤ k → ∀ t, hidden A 0 θ (rowsEq T ξ) j t ≠ 0 := by
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_rmsNorm_zero
  -- all rows of a hidden state are its row `t₀`
  have hall : ∀ (θ : Params A dIn dOut) j, hidden A 0 θ (rowsEq T ξ) j t₀ ≠ 0 →
      ∀ t, hidden A 0 θ (rowsEq T ξ) j t ≠ 0 := by
    intro θ j h t
    rw [hidden_rowsEq_qge A hχ hrow θ ξ t₀ j]
    exact h
  have hrowa : ∀ (θ : Params A dIn dOut) j,
      (∀ i, i < j → ∀ t, hidden A 0 θ (rowsEq T ξ) i t ≠ 0) →
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) j t₀) θ :=
    fun θ j h => analyticAt_pi_iff.1 (analyticAt_hidden_qge A hχa hf θ (rowsEq T ξ) j h) t₀
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hdF : 2 ≤ Module.finrank ℝ (d → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]; exact hd
  induction k using Fin.induction with
  | zero =>
    -- `h_0 = 1 (ξ E)`: `E ↦ ξ E` is onto
    obtain ⟨V, -, hV, hVc, hV0, hVn⟩ := removal_qge μ volume (measure_singleton 0) hdF
      isOpen_univ isPreconnected_univ
      (by rw [Set.compl_univ, measure_empty])
      (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) 0 t₀)
      (fun θ _ => hrowa θ 0 fun i hi => absurd hi (Fin.not_lt_zero _)) (fun θ _ y => by
        obtain ⟨M, hM⟩ := exists_vecMul_eq_qge ξ hξ y
        obtain ⟨η, hη⟩ : ∃ η : Params A dIn dOut, η.E = M := ⟨⟨M, 0, 0, 0⟩, rfl⟩
        refine ⟨η, fderiv_eq_of_curve_qge (fun s : ℝ => θ + s • η)
          (hrowa θ 0 fun i hi => absurd hi (Fin.not_lt_zero _)).differentiableAt
          (hasDerivAt_add_smul_qge θ η) (by simp) fun s => ?_⟩
        have e : ∀ θ' : Params A dIn dOut, hidden A 0 θ' (rowsEq T ξ) 0 t₀ = ξ ᵥ* θ'.E := by
          intro θ'
          rw [hidden_zero, Matrix.mul_apply_eq_vecMul]; rfl
        rw [e, e, Params.add_E, Params.smul_E, Matrix.vecMul_add, Matrix.vecMul_smul, hη, hM])
    refine ⟨V, hV, hVc, hV0, fun θ hθ j hj => ?_⟩
    rw [Fin.le_zero_iff.1 hj]
    exact hall θ 0 (hVn θ hθ)
  | succ ℓ ih =>
    obtain ⟨V, hV, hVc, hV0, hVn⟩ := ih
    obtain ⟨φ, hφ, m, l, hl, hφl⟩ := hrow ℓ
    -- the row that the block reads, `a(θ) = n W_read` with `n ≠ 0` the row of `χ(h_ℓ)`
    let a : Params A dIn dOut → (A.r ℓ → ℝ) := fun θ' =>
      (A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) * θ'.read ℓ) t₀
    have hn : ∀ θ ∈ V, A.χ (hidden A 0 θ (rowsEq T ξ) ℓ.castSucc) t₀ ≠ 0 := by
      intro θ hθ
      rw [hχ]
      exact rmsRow_ne_zero_qge _ (hVn θ hθ _ le_rfl t₀)
    have haa : ∀ θ ∈ V, AnalyticAt ℝ a θ := by
      intro θ hθ
      have h1 := analyticAt_hidden_qge A hχa hf θ (rowsEq T ξ) ℓ.castSucc
        fun i hi => hVn θ hθ i hi.le
      have h2 : AnalyticAt ℝ
          (fun θ' : Params A dIn dOut => A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc)) θ :=
        AnalyticAt.comp (f := fun θ' : Params A dIn dOut =>
          hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) (x := θ) (hχa _ (hVn θ hθ _ le_rfl)) h1
      exact analyticAt_pi_iff.1 (analyticAt_matMul_qge h2
        (analyticAt_lin_qge (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)) t₀
    -- first the sets `l_i(a(θ)) = 0` are removed
    have hrem : ∀ s : Finset (Fin m), ∃ V' ⊆ V, IsOpen V' ∧ IsPreconnected V' ∧ μ V'ᶜ = 0 ∧
        ∀ θ ∈ V', ∀ i ∈ s, l i (a θ) ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨V, subset_rfl, hV, hVc, hV0, fun θ _ i hi => absurd hi (by simp)⟩
      | insert i s _ ihs =>
        obtain ⟨V₁, hV₁V, hV₁, hV₁c, hV₁0, hV₁n⟩ := ihs
        have hla : ∀ θ ∈ V₁, AnalyticAt ℝ (fun θ' => l i (a θ')) θ := by
          intro θ hθ
          have hc := ((LinearMap.toContinuousLinearMap (l i)).analyticAt (a θ)).comp
            (haa θ (hV₁V hθ))
          exact hc
        obtain ⟨V₂, hV₂V, hV₂, hV₂c, hV₂0, hV₂n⟩ := removal_qge μ volume (measure_singleton 0)
          (by rw [Module.finrank_fin_fun]) hV₁ hV₁c hV₁0 (fun θ' => l i (a θ')) hla
          (fun θ hθ y => by
            -- the derivative in the read is onto
            obtain ⟨b, hb⟩ := hl i y
            obtain ⟨M, hM⟩ := exists_vecMul_eq_qge _ (hn θ (hV₁V hθ)) b
            obtain ⟨η, hηE, hηr, hηr', hηw⟩ : ∃ η : Params A dIn dOut,
                η.E = 0 ∧ (∀ ℓ', ℓ' ≠ ℓ → η.read ℓ' = 0) ∧ η.read ℓ = M ∧ ∀ ℓ', η.write ℓ' = 0 :=
              ⟨⟨0, Pi.single (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) ℓ M, 0, 0⟩, rfl,
                fun _ hne => Pi.single_eq_of_ne (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) hne M,
                Pi.single_eq_same (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) ℓ M, fun _ => rfl⟩
            refine ⟨η, fderiv_eq_of_curve_qge (fun s : ℝ => θ + s • η)
              (hla θ hθ).differentiableAt (hasDerivAt_add_smul_qge θ η) (by simp) fun s => ?_⟩
            have hc : hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc
                = hidden A 0 θ (rowsEq T ξ) ℓ.castSucc := by
              refine hidden_congr _ _ _ _ _ ℓ.castSucc ?_ (fun ℓ' hℓ' => ?_) (fun ℓ' _ => ?_)
              · rw [Params.add_E, Params.smul_E, hηE, smul_zero, add_zero]
              · have hne : ℓ' ≠ ℓ := by
                  rintro rfl
                  exact lt_irrefl _ hℓ'
                rw [Params.add_read, Params.smul_read, hηr ℓ' hne, smul_zero, add_zero]
              · rw [Params.add_write, Params.smul_write, hηw ℓ', smul_zero, add_zero]
            have ha : a (θ + s • η) = a θ + s • b := by
              show (A.χ (hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc) *
                (θ + s • η).read ℓ) t₀ = _
              rw [hc, Params.add_read, Params.smul_read, hηr', Matrix.mul_apply_eq_vecMul,
                Matrix.vecMul_add, Matrix.vecMul_smul, hM, ← Matrix.mul_apply_eq_vecMul]
            rw [ha, map_add, map_smul, hb])
        refine ⟨V₂, hV₂V.trans hV₁V, hV₂, hV₂c, hV₂0, fun θ hθ i' hi' => ?_⟩
        rcases Finset.mem_insert.1 hi' with rfl | hi'
        · exact hV₂n θ hθ
        · exact hV₁n θ (hV₂V hθ) i' hi'
    obtain ⟨V₁, hV₁V, hV₁, hV₁c, hV₁0, hV₁n⟩ := hrem Finset.univ
    -- `h_{ℓ+1} = 1 (φ(a(θ)) W_write)`, and now `φ(a(θ)) ≠ 0`
    have hsucc : ∀ θ' : Params A dIn dOut,
        hidden A 0 θ' (rowsEq T ξ) ℓ.succ t₀ = φ (a θ') ᵥ* θ'.write ℓ := by
      intro θ'
      have h1 : A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) * θ'.read ℓ = rowsEq T (a θ') := by
        funext t
        show _ = (A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) * θ'.read ℓ) t₀
        rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul,
          hidden_rowsEq_qge A hχ hrow θ' ξ t₀, hχ]
        rfl
      rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add, h1, hφ,
        Matrix.mul_apply_eq_vecMul]
      rfl
    have hφ0 : ∀ θ ∈ V₁, φ (a θ) ≠ 0 := by
      intro θ hθ h0
      obtain ⟨i, hi⟩ := hφl _ h0
      exact hV₁n θ hθ i (Finset.mem_univ i) hi
    have hua : ∀ θ ∈ V₁, AnalyticAt ℝ
        (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) ℓ.succ t₀) θ := fun θ hθ =>
      hrowa θ _ fun i hi => hVn θ (hV₁V hθ) i (Fin.le_castSucc_iff.2 hi)
    obtain ⟨V₂, hV₂V, hV₂, hV₂c, hV₂0, hV₂n⟩ :=
      removal_qge μ volume (measure_singleton 0) hdF hV₁ hV₁c hV₁0
      (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) ℓ.succ t₀) hua (fun θ hθ y => by
        -- the derivative in the write is onto
        obtain ⟨M, hM⟩ := exists_vecMul_eq_qge _ (hφ0 θ hθ) y
        obtain ⟨η, hηE, hηr, hηw, hηw'⟩ : ∃ η : Params A dIn dOut,
            η.E = 0 ∧ (∀ ℓ', η.read ℓ' = 0) ∧ (∀ ℓ', ℓ' ≠ ℓ → η.write ℓ' = 0) ∧ η.write ℓ = M :=
          ⟨⟨0, 0, Pi.single (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) ℓ M, 0⟩, rfl, fun _ => rfl,
            fun _ hne => Pi.single_eq_of_ne (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) hne M,
            Pi.single_eq_same (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) ℓ M⟩
        refine ⟨η, fderiv_eq_of_curve_qge (fun s : ℝ => θ + s • η)
          (hua θ hθ).differentiableAt (hasDerivAt_add_smul_qge θ η) (by simp) fun s => ?_⟩
        have hc : hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc
            = hidden A 0 θ (rowsEq T ξ) ℓ.castSucc := by
          refine hidden_congr _ _ _ _ _ ℓ.castSucc ?_ (fun ℓ' _ => ?_) (fun ℓ' hℓ' => ?_)
          · rw [Params.add_E, Params.smul_E, hηE, smul_zero, add_zero]
          · rw [Params.add_read, Params.smul_read, hηr ℓ', smul_zero, add_zero]
          · have hne : ℓ' ≠ ℓ := by
              rintro rfl
              exact lt_irrefl _ hℓ'
            rw [Params.add_write, Params.smul_write, hηw ℓ' hne, smul_zero, add_zero]
        have ha : a (θ + s • η) = a θ := by
          show (A.χ (hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc) *
            (θ + s • η).read ℓ) t₀ = _
          rw [hc, Params.add_read, Params.smul_read, hηr, smul_zero, add_zero]
        rw [hsucc, hsucc, ha, Params.add_write, Params.smul_write, hηw', Matrix.vecMul_add,
          Matrix.vecMul_smul, hM])
    refine ⟨V₂, hV₂, hV₂c, hV₂0, fun θ hθ j hj => ?_⟩
    rcases hj.lt_or_eq with hj | rfl
    · exact hVn θ (hV₁V (hV₂V hθ)) j (Fin.le_castSucc_iff.2 hj)
    · exact hall θ _ (hV₂n θ hθ)

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- A hidden state depends on the input and the embedding only through `h_0`, also for two input
types. -/
private theorem hidden_congr_table_qge {dIn' : Type*} [Fintype dIn'] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut) (θ' : Params A dIn' dOut)
    (x : Matrix T dIn ℝ) (x' : Matrix T dIn' ℝ) (h0 : x * θ.E = x' * θ'.E)
    (hr : ∀ ℓ, θ.read ℓ = θ'.read ℓ) (hw : ∀ ℓ, θ.write ℓ = θ'.write ℓ) (j : Fin (L + 1)) :
    hidden A S θ x j = hidden A S θ' x' j := by
  induction j using Fin.induction with
  | zero => rw [hidden_zero, hidden_zero, h0]
  | succ ℓ ih => rw [hidden_succ, hidden_succ, ih, hr, hw]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- The row `t` of `oneHot c * E` is the row of the word `c t`. -/
private theorem oneHot_mul_qge [DecidableEq dIn] (c : T → dIn) (E : Matrix dIn d ℝ) (t : T) :
    (oneHot c * E) t = E (c t) := by
  funext i
  simp [oneHot, Matrix.mul_apply]

omit [DecidableEq d] in
/-- The weights at which no hidden state of a given input has a zero row form an open set. -/
private theorem eventually_hidden_ne_qge (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ j t, hidden A 0 θ x j t ≠ 0) :
    ∀ᶠ θ' in 𝓝 θ, ∀ j t, hidden A 0 θ' x j t ≠ 0 := by
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_rmsNorm_zero
  refine eventually_all.2 fun j => eventually_all.2 fun t => ?_
  have h1 : AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' x j t) θ :=
    analyticAt_pi_iff.1 (analyticAt_hidden_qge A hχa hf θ x j fun i _ => h i) t
  exact h1.continuousAt.eventually_ne (h j t)

omit [DecidableEq d] in
/-- **One input with equal rows:** the weights at which none of its hidden states has a zero row
form a connected set. (It contains a connected set with null complement, which is dense.) -/
private theorem isPreconnected_rowsEq_qge [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (ξ : dIn → ℝ) (hξ : ξ ≠ 0) :
    IsPreconnected {θ : Params A dIn dOut | ∀ j t, hidden A 0 θ (rowsEq T ξ) j t ≠ 0} := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨V, -, hVc, hV0, hVn⟩ := exists_connected_qge (dOut := dOut) A hχ hf hd hrow ξ hξ t₀
    Measure.addHaar (Fin.last L)
  have hVd : Dense V := Measure.dense_of_ae (μ := (Measure.addHaar : Measure (Params A dIn dOut)))
    (p := fun x => x ∈ V) (mem_ae_iff.2 hV0)
  exact hVc.subset_closure (fun θ hθ j => hVn θ hθ j (Fin.le_last j)) fun θ _ => hVd θ


end Helpers

section General

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

omit [DecidableEq d] in
/-- Helper: from one choice of weights in a connected open set on which the hidden state `h_j` is
analytic to almost all weights of this set. -/
private theorem ae_quadricFree_on_qge (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] (j : Fin (L + 1))
    {U : Set (Params A V dOut)} (hU : IsOpen U) (hUc : IsPreconnected U)
    (ha : ∀ θ ∈ U, ∀ c : T → V,
      AnalyticAt ℝ (fun θ' : Params A V dOut => hidden A S θ' (oneHot c) j) θ)
    {θ₀ : Params A V dOut} (hθ₀ : θ₀ ∈ U) (h₀ : QuadricFree A S θ₀ j) :
    ∀ᵐ θ ∂μ, θ ∈ U → QuadricFree A S θ j := by
  classical
  -- the rows are indexed by the sequences and the tokens
  have h := ae_quadricFree_rows_qge μ hU hUc
    (fun (p : (T → V) × T) (θ : Params A V dOut) => hidden A S θ (oneHot p.1) j p.2)
    (fun p a θ hθ => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (ha θ hθ p.1) p.2) a) hθ₀
    (fun Q hQ hr => h₀ Q hQ fun c t => hr (c, t))
  filter_upwards [h] with θ hθ hθU Q hQ hr
  exact hθ hθU Q hQ fun p => hr p.1 p.2

omit [DecidableEq d] in
/-- **From one choice of weights to almost all,** for analytic blocks and an analytic `χ`. -/
theorem ae_quadricFree (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] (j : Fin (L + 1))
    (θ₀ : Params A V dOut) (h₀ : QuadricFree A S θ₀ j) :
    ∀ᵐ θ ∂μ, QuadricFree A S θ j := by
  refine (ae_quadricFree_on_qge A S μ j isOpen_univ isPreconnected_univ (fun θ _ c => ?_)
    (Set.mem_univ θ₀) h₀).mono fun θ h => h (Set.mem_univ θ)
  exact analyticAt_hidden_skips_qge A S hf θ _ j fun i _ => hχ _ (Set.mem_univ _)

/-- The same for `ε = 0` with identity skips, if no hidden state has a zero row at `θ₀`. -/
theorem ae_quadricFree_residual_zero [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] (j : Fin (L + 1))
    (θ₀ : Params A V dOut) (hθ₀ : ∀ (c : T → V) (i : Fin (L + 1)) (t : T),
      hidden A 1 θ₀ (oneHot c) i t ≠ 0) (h₀ : QuadricFree A 1 θ₀ j) :
    ∀ᵐ θ ∂μ, QuadricFree A 1 θ j := by
  classical
  -- the rows of a one-hot input are not zero
  have hX : ∀ i t, contextBatch T V i t ≠ 0 := by
    intro i t h
    have h1 := congrFun h ((Fintype.equivFin (T → V)).symm i t)
    simp [contextBatch, oneHot] at h1
  -- `NonzeroOn` on the batch of all sequences
  have hon : ∀ θ : Params A V dOut, NonzeroOn A (contextBatch T V) θ →
      ∀ (c : T → V) (i : Fin (L + 1)) (t : T), hidden A 1 θ (oneHot c) i t ≠ 0 := by
    intro θ hθ c i t
    have h1 := hθ (Fintype.equivFin (T → V) c) i t
    simpa only [contextBatch, Equiv.symm_apply_apply] using h1
  -- the set of these weights is open, connected and of full measure
  have h := ae_quadricFree_on_qge A 1 μ j (isOpen_nonzeroOn hχ hf (contextBatch T V))
    (isPreconnected_nonzeroOn hχ hf hd _ hX)
    (fun θ hθ c => analyticAt_hidden_skips_qge A 1 hf θ _ j fun i _ => by
      rw [hχ]; exact analyticAt_rmsNorm_zero _ (hon θ hθ c i))
    (θ₀ := θ₀) (fun i => hθ₀ _) h₀
  have hfull : ∀ᵐ θ ∂μ, NonzeroOn A (contextBatch T V) θ :=
    mem_ae_iff.2 (measure_compl_nonzeroOn hχ hf hd _ hX μ)
  filter_upwards [h, hfull] with θ h1 h2
  exact h1 h2

omit [DecidableEq d] in
/-- The same for `ε = 0` without skips, for almost all weights that can be joined to weights with a
table of equal words. -/
theorem ae_quadricFree_skipless_zero [Nonempty T] [Nonempty V] (A : Arch T d L)
    (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hd : 2 ≤ Fintype.card d) (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (μ : Measure (Params A V dOut))
    [μ.IsAddHaarMeasure] (j : Fin (L + 1)) (θ₀ : Params A V dOut) (hθ₀ : JoinedToEqualWords A θ₀)
    (h₀ : QuadricFree A 0 θ₀ j) :
    ∀ᵐ θ ∂μ, JoinedToEqualWords A θ → QuadricFree A 0 θ j := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  -- the set `𝒩` of the weights at which no hidden state of a context has a zero row is open
  let N : Set (Params A V dOut) := nonzeroContexts A
  have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun θ hθ =>
    Filter.eventually_all.2 fun c => eventually_hidden_ne_qge A hχ hf θ (oneHot c) (hθ c)
  -- the weights with equal words in `𝒩` are the image of the weights for one word
  let O : Set (Params A Unit dOut) :=
    {θ | ∀ j t, hidden A 0 θ (rowsEq T (1 : Unit → ℝ)) j t ≠ 0}
  have hO : IsPreconnected O := isPreconnected_rowsEq_qge A hχ hf hd hrow 1 one_ne_zero
  let ι : Params A Unit dOut →ₗ[ℝ] Params A V dOut :=
    { toFun := fun θ => ⟨Matrix.of fun _ => θ.E (), θ.read, θ.write, θ.D⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Continuous ι := LinearMap.continuous_of_finiteDimensional ι
  have hιh : ∀ (θ : Params A Unit dOut) (c : T → V) j,
      hidden A 0 (ι θ) (oneHot c) j = hidden A 0 θ (rowsEq T (1 : Unit → ℝ)) j := by
    intro θ c j
    refine hidden_congr_table_qge A 0 (ι θ) θ _ _ ?_ (fun _ => rfl) (fun _ => rfl) j
    funext t
    rw [oneHot_mul_qge]
    funext i
    show θ.E () i = (rowsEq T (1 : Unit → ℝ) * θ.E) t i
    simp [rowsEq, Matrix.mul_apply]
  have hιO : ι '' O ⊆ N := by
    rintro _ ⟨θ, hθ, rfl⟩ c j t
    rw [hιh]; exact hθ j t
  have hQ : ∀ θ ∈ N, (∀ v v', θ.E v = θ.E v') → θ ∈ ι '' O := by
    intro θ hθ hE
    let θ' : Params A Unit dOut := ⟨Matrix.of fun _ => θ.E v₀, θ.read, θ.write, θ.D⟩
    have e : ι θ' = θ := by
      have e1 : (ι θ').E = θ.E := funext fun v => hE v₀ v
      cases θ
      exact congrArg (fun E => Params.mk E _ _ _) e1
    refine ⟨θ', fun j t => ?_, e⟩
    rw [← hιh θ' (fun _ => v₀), e]
    exact hθ _ j t
  -- so all weights that can be joined to equal words lie in one component `C` of `𝒩`
  obtain ⟨θ₁, hE₁, hθ₁⟩ := hθ₀
  have hsub : ∀ θ₂ : Params A V dOut, (∀ v v', θ₂.E v = θ₂.E v') → θ₂ ∈ N →
      connectedComponentIn N θ₂ = connectedComponentIn N θ₁ := by
    intro θ₂ hE₂ hθ₂
    have hθ₁N : θ₁ ∈ N := connectedComponentIn_nonempty_iff.1 ⟨_, hθ₁⟩
    exact (connectedComponentIn_eq ((hO.image ι hι.continuousOn).subset_connectedComponentIn
      (hQ θ₁ hθ₁N hE₁) hιO (hQ θ₂ hθ₂ hE₂))).symm
  -- `C` is open and connected, and the hidden states of all sequences are analytic on it
  have h := ae_quadricFree_on_qge A 0 μ j hN.connectedComponentIn
    (isPreconnected_connectedComponentIn (x := θ₁))
    (fun θ hθ c => analyticAt_hidden_skips_qge A 0 hf θ _ j fun i _ => by
      rw [hχ]; exact analyticAt_rmsNorm_zero _ (connectedComponentIn_subset _ _ hθ c i)) hθ₁ h₀
  filter_upwards [h] with θ hθ hJ
  obtain ⟨θ₂, hE₂, hθ₂⟩ := hJ
  have hθ₂N : θ₂ ∈ N := connectedComponentIn_nonempty_iff.1 ⟨_, hθ₂⟩
  exact hθ (hsub θ₂ hE₂ hθ₂N ▸ hθ₂)

end General

variable {T : Type u} {d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dOut] [Fintype V] [DecidableEq V]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

/-! ### Helpers: the blocks and the normalization are analytic (from `OneHot/Theorem.lean`) -/

private theorem analytic_mlp_act_qge (hσ : σ = Real.tanh ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_tanh
  · exact analyticOnNhd_gelu

private theorem analytic_gated_act_qge (hσ : σ = silu ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_silu
  · exact analyticOnNhd_gelu

omit [Fintype d] [DecidableEq d] in
/-- The maps of the blocks are analytic. -/
private theorem analytic_mlp_qge (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_mlp (analytic_mlp_act_qge hσ) ℓ)

omit [Fintype d] [DecidableEq d] in
private theorem analytic_gated_qge (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_gated (analytic_gated_act_qge hσ) ℓ)

private theorem gelu_zero_qge (z : ℝ) (h : gelu z = 0) : z = 0 :=
  (mul_eq_zero.1 h).resolve_right (gaussCdf_pos z).ne'

/-- The activations vanish only at `0`. -/
private theorem mlp_act_zero_qge (hσ : σ = Real.tanh ∨ σ = gelu) (z : ℝ) (h : σ z = 0) :
    z = 0 := by
  rcases hσ with rfl | rfl
  · rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h
    exact h.resolve_right (Real.cosh_pos z).ne'
  · exact gelu_zero_qge z h

private theorem gated_act_zero_qge (hσ : σ = silu ∨ σ = gelu) (z : ℝ) (h : σ z = 0) :
    z = 0 := by
  rcases hσ with rfl | rfl
  · exact (div_eq_zero_iff.1 h).resolve_right (by positivity)
  · exact gelu_zero_qge z h

omit [DecidableEq d] in
/-- No normalization, and RMSNorm with `ε > 0`, are analytic. -/
private theorem analytic_chi_qge {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) : AnalyticOnNhd ℝ χ Set.univ := by
  rcases hχ with rfl | ⟨ε, hε, rfl⟩
  · exact analyticOnNhd_id
  · exact analyticOnNhd_rmsNorm hε

/-- **Without normalization and for `ε > 0`, without skips and with identity skips,** `tanh` or
GELU. -/
theorem ae_quadricFree_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ : Fin (L + 1),
      QuadricFree (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) S θ ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one choice of the weights
  obtain ⟨θ₀, hq, -, -⟩ := exists_quadricFree_attentionPosMlp (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ (hχ.imp_right fun ⟨ε, hε, h⟩ => ⟨ε, hε.le, h⟩) hdV hk h0 hrefl hst hts
  refine ae_all_iff.2 fun ℓ => ae_quadricFree
    (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) S
    (analytic_mlp_qge hσ χ) (analytic_chi_qge hχ) μ ℓ.succ θ₀ ?_
  rcases hS with rfl | rfl
  · exact (hq ℓ).1
  · exact (hq ℓ).2

/-- **`ε = 0` with identity skips,** `tanh` or GELU. -/
theorem ae_quadricFree_attentionPosMlp_residual_zero
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ : Fin (L + 1),
      QuadricFree (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) 1 θ
        ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  -- one choice of the weights
  obtain ⟨θ₀, hq, -, hne⟩ := exists_quadricFree_attentionPosMlp (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ (Or.inr ⟨0, le_rfl, rfl⟩) hdV hk h0 hrefl hst hts
  exact ae_all_iff.2 fun ℓ => ae_quadricFree_residual_zero
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) rfl
    (analytic_mlp_qge hσ _) hd μ ℓ.succ θ₀ hne (hq ℓ).2

/-- **`ε = 0` without skips,** `tanh` or GELU. -/
theorem ae_quadricFree_attentionPosMlp_skipless_zero
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, JoinedToEqualWords
        (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) θ →
      ∀ ℓ : Fin (L + 1),
        QuadricFree (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) 0 θ
          ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- one choice of the weights
  obtain ⟨θ₀, hq, hhull, -⟩ := exists_quadricFree_attentionPosMlp (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ (Or.inr ⟨0, le_rfl, rfl⟩) hdV hk h0 hrefl hst hts
  classical
  have h := ae_all_iff.2 fun ℓ : Fin (L + 1) => ae_quadricFree_skipless_zero
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) rfl
    (analytic_mlp_qge hσ _) hd
    (keepsEqualRows_attentionPosMlp (mlp_act_zero_qge hσ) _ hd hk hrefl)
    μ ℓ.succ θ₀ hhull.joinedToEqualWords (hq ℓ).1
  filter_upwards [h] with θ hθ hJ ℓ
  exact hθ ℓ hJ

/-- **Without normalization and for `ε > 0`, without skips and with identity skips,** SwiGLU or
GeGLU. -/
theorem ae_quadricFree_attentionPosGated (hσ : σ = silu ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ : Fin (L + 1),
      QuadricFree (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) S θ ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one choice of the weights
  obtain ⟨θ₀, hq, -, -⟩ := exists_quadricFree_attentionPosGated (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ (hχ.imp_right fun ⟨ε, hε, h⟩ => ⟨ε, hε.le, h⟩) hdV hk h0 hrefl hst hts
  refine ae_all_iff.2 fun ℓ => ae_quadricFree
    (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) S
    (analytic_gated_qge hσ χ) (analytic_chi_qge hχ) μ ℓ.succ θ₀ ?_
  rcases hS with rfl | rfl
  · exact (hq ℓ).1
  · exact (hq ℓ).2

/-- **`ε = 0` with identity skips,** SwiGLU or GeGLU. -/
theorem ae_quadricFree_attentionPosGated_residual_zero
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ : Fin (L + 1),
      QuadricFree (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) 1 θ
        ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  -- one choice of the weights
  obtain ⟨θ₀, hq, -, hne⟩ := exists_quadricFree_attentionPosGated (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ (Or.inr ⟨0, le_rfl, rfl⟩) hdV hk h0 hrefl hst hts
  exact ae_all_iff.2 fun ℓ => ae_quadricFree_residual_zero
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) rfl
    (analytic_gated_qge hσ _) hd μ ℓ.succ θ₀ hne (hq ℓ).2

/-- **`ε = 0` without skips,** SwiGLU or GeGLU. -/
theorem ae_quadricFree_attentionPosGated_skipless_zero
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, JoinedToEqualWords
        (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) θ →
      ∀ ℓ : Fin (L + 1),
        QuadricFree (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) 0 θ
          ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty T := ⟨t⟩
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- one choice of the weights
  obtain ⟨θ₀, hq, hhull, -⟩ := exists_quadricFree_attentionPosGated (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ (Or.inr ⟨0, le_rfl, rfl⟩) hdV hk h0 hrefl hst hts
  classical
  have h := ae_all_iff.2 fun ℓ : Fin (L + 1) => ae_quadricFree_skipless_zero
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) rfl
    (analytic_gated_qge hσ _) hd
    (keepsEqualRows_attentionPosGated (gated_act_zero_qge hσ) _ hd hk hrefl)
    μ ℓ.succ θ₀ hhull.joinedToEqualWords (hq ℓ).1
  filter_upwards [h] with θ hθ hJ ℓ
  exact hθ ℓ hJ

end Skips
