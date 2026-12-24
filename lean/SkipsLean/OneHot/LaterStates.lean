import SkipsLean.OneHot.OffQuadrics
import SkipsLean.OneHot.QuadricsGeneric

/-!
# At almost all weights no other change of basis passes after the first attention block

Paper (extended abstract): the appendix on language models, the proposition on small vocabularies.
Let the first block be an attention block, let every token see itself and one token see another
token. For almost all weights, at every hidden state after the first block, a change of basis on
one-hot inputs is one on real inputs: if `N_ε (r G) = N_ε (r) M` for every row `r` that the hidden
state takes on the sequences of words, then

* `G = M` without normalization, for `V ≥ d + 1`;
* `G` is orthogonal and `M = G` for `ε > 0`, for `V ≥ d + 1`;
* `M` is orthogonal and `G = c M` with `c > 0` for `ε = 0`, for `V ≥ d`.

Each holds without skips and with identity skips. For `ε = 0` without skips the weights are those
that can be joined to weights with a table of equal words (`JoinedToEqualWords`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

section Helpers

/-- **The core, for linear equations:** let the coefficient matrix `M(x)` of a system of linear
equations be analytic on the whole space. If the system has only the solution `0` at some `x₀`, the
same holds at almost every `x`. With a left inverse `K` of `M(x₀)` the determinant of `K M(x)` is
analytic and equal to `1` at `x₀`, so its zeros form a null set. -/
private theorem ae_mulVec_injective_lst {X ι κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] [Fintype ι] [Fintype κ] (M : X → Matrix ι κ ℝ)
    (hM : ∀ e p, AnalyticOnNhd ℝ (fun x => M x e p) Set.univ) {x₀ : X}
    (h₀ : ∀ v, M x₀ *ᵥ v = 0 → v = 0) :
    ∀ᵐ x ∂μ, ∀ v, M x *ᵥ v = 0 → v = 0 := by
  classical
  -- a left inverse at `x₀`
  have hinj : LinearMap.ker (M x₀).mulVecLin = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => h₀ v hv
  obtain ⟨K, hK⟩ := (M x₀).mulVecLin.exists_leftInverse_of_injective hinj
  let K' : Matrix κ ι ℝ := LinearMap.toMatrix' K
  have hK' : K' * M x₀ = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hK
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at h1
    exact h1
  -- the determinant of `K M(x)` is analytic
  have hφ : AnalyticOnNhd ℝ (fun x => (K' * M x).det) Set.univ := by
    simp only [Matrix.det_apply', Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun e _ =>
        analyticOnNhd_const.mul (hM e i))
  have hnull := measure_zeroSet_of_analytic μ hφ
    ⟨x₀, by rw [hK', Matrix.det_one]; exact one_ne_zero⟩
  have hae0 : ∀ᵐ x ∂μ, (K' * M x).det ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  -- where it is not `0`, the system has only the solution `0`
  filter_upwards [hae0] with x hx v hv
  exact Matrix.eq_zero_of_mulVec_eq_zero hx
    (by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])

/-- **The core, for quadrics:** let finitely many rows `r_i(x)`, at least one, be analytic on the
whole space. If at some `x₀` the equations `r_i Q r_iᵀ + r_i lᵀ = κ` with a symmetric `Q` give
`Q = 0` and `l = 0`, they do so at almost every `x`. The unknowns are the entries of `Q` and `l` and
the number `κ`, which is `0` with `Q` and `l`. -/
private theorem ae_offQuadrics_rows_lst {X ι d : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] [Fintype ι] [Nonempty ι] [Fintype d] (r : ι → X → d → ℝ)
    (hr : ∀ i a, AnalyticOnNhd ℝ (fun x => r i x a) Set.univ) {x₀ : X}
    (h₀ : ∀ (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ), Qᵀ = Q →
      (∀ i, (r i x₀ ᵥ* Q) ⬝ᵥ r i x₀ + r i x₀ ⬝ᵥ l = κ) → Q = 0 ∧ l = 0) :
    ∀ᵐ x ∂μ, ∀ (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ), Qᵀ = Q →
      (∀ i, (r i x ᵥ* Q) ⬝ᵥ r i x + r i x ⬝ᵥ l = κ) → Q = 0 ∧ l = 0 := by
  classical
  -- the coefficient matrix of the equations, and of `Q_ab = Q_ba`
  let M : X → Matrix (ι ⊕ d × d) ((d × d) ⊕ d ⊕ Unit) ℝ := fun x => Matrix.of fun e p =>
    match e, p with
    | Sum.inl i, Sum.inl p => r i x p.1 * r i x p.2
    | Sum.inl i, Sum.inr (Sum.inl a) => r i x a
    | Sum.inl _, Sum.inr (Sum.inr _) => -1
    | Sum.inr q, Sum.inl p => (if p = q then 1 else 0) - (if p = q.swap then 1 else 0)
    | Sum.inr _, Sum.inr _ => 0
  have hM1 : ∀ x (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ) i,
      (M x *ᵥ Sum.elim (fun p => Q p.1 p.2) (Sum.elim l fun _ => κ)) (Sum.inl i)
        = (r i x ᵥ* Q) ⬝ᵥ r i x + r i x ⬝ᵥ l - κ := by
    intro x Q l κ i
    show ∑ p, M x (Sum.inl i) p * _ = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ p : d × d, r i x p.1 * r i x p.2 * Q p.1 p.2 = (r i x ᵥ* Q) ⬝ᵥ r i x := by
      show _ = ∑ b, (∑ a, r i x a * Q a b) * r i x b
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    show ∑ p : d × d, r i x p.1 * r i x p.2 * Q p.1 p.2
      + (∑ a, r i x a * l a + ∑ _u : Unit, (-1 : ℝ) * κ) = _
    rw [h1, Fintype.sum_unique (ι := Unit), neg_one_mul, ← add_assoc, ← sub_eq_add_neg]
    rfl
  have hM2 : ∀ x (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ) a b,
      (M x *ᵥ Sum.elim (fun p => Q p.1 p.2) (Sum.elim l fun _ => κ)) (Sum.inr (a, b))
        = Q a b - Q b a := by
    intro x Q l κ a b
    show ∑ p, M x (Sum.inr (a, b)) p * _ = _
    rw [Fintype.sum_sum_type]
    show ∑ p : d × d, ((if p = (a, b) then (1 : ℝ) else 0) - (if p = (b, a) then 1 else 0))
      * Q p.1 p.2 + ∑ p : d ⊕ Unit, (0 : ℝ) * Sum.elim l (fun _ => κ) p = _
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
  have hMa : ∀ e p, AnalyticOnNhd ℝ (fun x => M x e p) Set.univ := by
    rintro (i | q) (p | a | u)
    · exact (hr i p.1).mul (hr i p.2)
    · exact hr i a
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
  have h := ae_mulVec_injective_lst μ M hMa (x₀ := x₀) fun v hv => by
    -- a solution at `x₀` is `(Q, l, κ)` with `Q = 0`, `l = 0`, and then `κ = 0`
    obtain ⟨Q, l, κ, rfl⟩ : ∃ (Q : Matrix d d ℝ) (l : d → ℝ) (κ : ℝ),
        v = Sum.elim (fun p => Q p.1 p.2) (Sum.elim l fun _ => κ) := by
      refine ⟨Matrix.of fun a b => v (Sum.inl (a, b)), fun a => v (Sum.inr (Sum.inl a)),
        v (Sum.inr (Sum.inr ())), ?_⟩
      funext p
      rcases p with p | a | u <;> rfl
    have h1 : ∀ i, (r i x₀ ᵥ* Q) ⬝ᵥ r i x₀ + r i x₀ ⬝ᵥ l = κ := fun i =>
      sub_eq_zero.1 ((hM1 x₀ Q l κ i).symm.trans (congrFun hv _))
    have hQ : Qᵀ = Q := by
      ext a b
      exact sub_eq_zero.1 ((hM2 x₀ Q l κ b a).symm.trans (congrFun hv _))
    obtain ⟨rfl, rfl⟩ := h₀ Q l κ hQ h1
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hκ : κ = 0 := by
      rw [← h1 i, Matrix.vecMul_zero, zero_dotProduct, dotProduct_zero, add_zero]
    subst hκ
    funext p
    rcases p with p | a | u <;> rfl
  filter_upwards [h] with x hx Q l κ hQ hQr
  have h1 := hx (Sum.elim (fun p => Q p.1 p.2) (Sum.elim l fun _ => κ)) (by
    funext e
    rcases e with i | ⟨a, b⟩
    · exact (hM1 x Q l κ i).trans (sub_eq_zero.2 (hQr i))
    · exact (hM2 x Q l κ a b).trans (sub_eq_zero.2 (congrFun (congrFun hQ b) a)))
  refine ⟨?_, funext fun a => congrFun h1 (Sum.inr (Sum.inl a))⟩
  ext a b
  exact congrFun h1 (Sum.inl (a, b))

/-! ### The hidden states are analytic (copies from `OneHot/QuadricsGeneric.lean`) -/

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-- The product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_lst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
private theorem analyticAt_lin_lst {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [DecidableEq d] in
/-- `h_j` is analytic in the weights where `χ` is analytic at the earlier hidden states. -/
private theorem analyticAt_hidden_skips_lst (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (j : Fin (L + 1)) (h : ∀ i, i < j → AnalyticAt ℝ A.χ (hidden A S θ x i)) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A S θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    -- `h_0 = x E` is linear in `E`
    simp only [hidden_zero]
    exact analyticAt_matMul_lst analyticAt_const
      (analyticAt_lin_lst (Params.linE (A := A) (dIn := dIn) (dOut := dOut)) θ)
  | succ ℓ ih =>
    -- `h_{ℓ+1} = h_ℓ S_ℓ + f_ℓ (χ(h_ℓ) W_read) W_write`
    have hlt : ℓ.castSucc < ℓ.succ := Fin.castSucc_lt_succ
    have hh := ih fun i hi => h i (hi.trans hlt)
    have hN : AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A S θ' x ℓ.castSucc)) θ :=
      AnalyticAt.comp (f := fun θ' : Params A dIn dOut => hidden A S θ' x ℓ.castSucc) (x := θ)
        (h ℓ.castSucc hlt) hh
    simp only [hidden_succ]
    exact (analyticAt_matMul_lst hh analyticAt_const).add
      (analyticAt_matMul_lst ((hf ℓ _ (Set.mem_univ _)).comp (analyticAt_matMul_lst hN
        (analyticAt_lin_lst (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)))
        (analyticAt_lin_lst (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ))

end Helpers

/-- **From one choice of weights to almost all,** for analytic blocks and an analytic `χ`. -/
theorem ae_offQuadrics {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
    [Fintype dOut] [Fintype V] [DecidableEq V] (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] (j : Fin (L + 1))
    (θ₀ : Params A V dOut) (h₀ : OffQuadrics A S θ₀ j) :
    ∀ᵐ θ ∂μ, OffQuadrics A S θ j := by
  classical
  -- the entries of the hidden states are analytic in the weights
  have ha : ∀ (c : T → V) (t : T) (a : d), AnalyticOnNhd ℝ
      (fun θ : Params A V dOut => hidden A S θ (oneHot c) j t a) Set.univ := fun c t a θ _ =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_hidden_skips_lst A S hf θ (oneHot c) j
      fun i _ => hχ _ (Set.mem_univ _)) t) a
  -- no row is zero: at `θ₀` it has an entry that is not zero, and this entry is analytic
  have hrow : ∀ᵐ θ ∂μ, ∀ (c : T → V) (t : T), hidden A S θ (oneHot c) j t ≠ 0 := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun t => ?_
    obtain ⟨a, ha₀⟩ := Function.ne_iff.1 (h₀.1 c t)
    have hnull := measure_zeroSet_of_analytic μ (ha c t a) ⟨θ₀, ha₀⟩
    have hae : ∀ᵐ θ ∂μ, hidden A S θ (oneHot c) j t a ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using hnull
    filter_upwards [hae] with θ hθ h
    exact hθ (congrFun h a)
  rcases isEmpty_or_nonempty ((T → V) × T) with hι | hι
  · -- without rows the condition does not depend on the weights
    exact Filter.Eventually.of_forall fun θ => ⟨fun c t => hι.elim (c, t),
      fun Q l κ hQ _ => h₀.2 Q l κ hQ fun c t => hι.elim (c, t)⟩
  · have h := ae_offQuadrics_rows_lst μ
      (fun (p : (T → V) × T) (θ : Params A V dOut) => hidden A S θ (oneHot p.1) j p.2)
      (fun p a => ha p.1 p.2 a) (x₀ := θ₀)
      fun Q l κ hQ hr => h₀.2 Q l κ hQ fun c t => hr (c, t)
    filter_upwards [hrow, h] with θ h1 h2
    exact ⟨h1, fun Q l κ hQ hr => h2 Q l κ hQ fun p => hr p.1 p.2⟩

variable {T : Type u} {d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dOut] [Fintype V] [DecidableEq V]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

/-! ### The networks are analytic (copies from `OneHot/QuadricsGeneric.lean`) -/

private theorem analytic_mlp_act_lst (hσ : σ = Real.tanh ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_tanh
  · exact analyticOnNhd_gelu

private theorem analytic_gated_act_lst (hσ : σ = silu ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_silu
  · exact analyticOnNhd_gelu

omit [Fintype d] [DecidableEq d] in
/-- The maps of the blocks are analytic. -/
private theorem analytic_mlp_lst (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_mlp (analytic_mlp_act_lst hσ) ℓ)

omit [Fintype d] [DecidableEq d] in
private theorem analytic_gated_lst (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_gated (analytic_gated_act_lst hσ) ℓ)

omit [DecidableEq d] in
/-- No normalization, and RMSNorm with `ε > 0`, are analytic. -/
private theorem analytic_chi_lst {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) : AnalyticOnNhd ℝ χ Set.univ := by
  rcases hχ with rfl | ⟨ε, hε, rfl⟩
  · exact analyticOnNhd_id
  · exact analyticOnNhd_rmsNorm hε

/-- **No common quadric,** without normalization and for `ε > 0`, without skips and with identity
skips, `tanh` or GELU. -/
theorem ae_offQuadrics_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ : Fin (L + 1),
      OffQuadrics (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) S θ ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  refine ae_all_iff.2 fun ℓ => ?_
  -- one choice of the weights for the hidden state `h_(ℓ+1)`
  obtain ⟨θ₀, h⟩ := exists_offQuadrics_attentionPosMlp (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ hχ hS hdV hk h0 hrefl hst hts ℓ
  exact ae_offQuadrics (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) S
    (analytic_mlp_lst hσ χ) (analytic_chi_lst hχ) μ ℓ.succ θ₀ h

/-- **Without normalization,** without skips and with identity skips, `tanh` or GELU. -/
theorem ae_eq_of_vecMul_eq_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ),
      (∀ (c : T → V) (t : T),
        hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot c)
          ℓ.succ t ᵥ* G
          = hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot c)
            ℓ.succ t
            ᵥ* M) → G = M := by
  filter_upwards [ae_offQuadrics_attentionPosMlp hσ (Or.inl rfl) hS hd hdV hk h0 hrefl hst hts μ]
    with θ hθ ℓ G M hN
  exact (hθ ℓ).eq_of_vecMul_eq hN

/-- **`ε > 0`,** without skips and with identity skips, `tanh` or GELU. -/
theorem ae_orthogonal_of_rmsRow_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu) {ε : ℝ} (hε : 0 < ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ), IsUnit G.det →
      (∀ (c : T → V) (t : T),
        rmsRow ε (hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
          S θ (oneHot c) ℓ.succ t ᵥ* G)
          = rmsRow ε (hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K
            b) S θ (oneHot c) ℓ.succ t)
            ᵥ* M) → G * Gᵀ = 1 ∧ M = G := by
  filter_upwards [ae_offQuadrics_attentionPosMlp hσ (Or.inr ⟨ε, hε, rfl⟩) hS hd hdV hk h0 hrefl
    hst hts μ] with θ hθ ℓ G M hG hN
  exact (hθ ℓ).orthogonal_of_rmsRow hε hG hN

/-- **`ε = 0` with identity skips,** `tanh` or GELU. -/
theorem ae_orthogonal_of_rmsRow_zero_attentionPosMlp_residual
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ), IsUnit G.det →
      (∀ (c : T → V) (t : T),
        rmsRow 0 (hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
          1 θ (oneHot c) ℓ.succ t ᵥ* G)
          = rmsRow 0 (hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K
            b) 1 θ (oneHot c) ℓ.succ t)
            ᵥ* M) → M * Mᵀ = 1 ∧ ∃ a : ℝ, 0 < a ∧ G = a • M := by
  filter_upwards [ae_quadricFree_attentionPosMlp_residual_zero hσ hd hdV hk h0 hrefl hst hts μ]
    with θ hθ ℓ G M hG hN
  exact (hθ ℓ).orthogonal_of_rmsRow_zero hG hN

/-- **`ε = 0` without skips,** `tanh` or GELU. -/
theorem ae_orthogonal_of_rmsRow_zero_attentionPosMlp_skipless
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, JoinedToEqualWords
        (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) θ →
      ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ), IsUnit G.det →
        (∀ (c : T → V) (t : T),
          rmsRow 0 (hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K
            b) 0 θ (oneHot c) ℓ.succ t ᵥ* G)
            = rmsRow 0 (hidden (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid
              K b) 0 θ (oneHot c) ℓ.succ t)
              ᵥ* M) → M * Mᵀ = 1 ∧ ∃ a : ℝ, 0 < a ∧ G = a • M := by
  filter_upwards [ae_quadricFree_attentionPosMlp_skipless_zero hσ hd hdV hk h0 hrefl hst hts μ]
    with θ hθ hj ℓ G M hG hN
  exact (hθ hj ℓ).orthogonal_of_rmsRow_zero hG hN

/-- **No common quadric,** without normalization and for `ε > 0`, without skips and with identity
skips, SwiGLU or GeGLU. -/
theorem ae_offQuadrics_attentionPosGated (hσ : σ = silu ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ : Fin (L + 1),
      OffQuadrics (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) S θ ℓ.succ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  refine ae_all_iff.2 fun ℓ => ?_
  -- one choice of the weights for the hidden state `h_(ℓ+1)`
  obtain ⟨θ₀, h⟩ := exists_offQuadrics_attentionPosGated (L := L) (dOut := dOut) (V := V)
    (K := K) (b := b) hσ hχ hS hdV hk h0 hrefl hst hts ℓ
  exact ae_offQuadrics (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) S
    (analytic_gated_lst hσ χ) (analytic_chi_lst hχ) μ ℓ.succ θ₀ h

/-- **Without normalization,** without skips and with identity skips, SwiGLU or GeGLU. -/
theorem ae_eq_of_vecMul_eq_attentionPosGated (hσ : σ = silu ∨ σ = gelu)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ),
      (∀ (c : T → V) (t : T),
        hidden (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot c)
          ℓ.succ t ᵥ* G
          = hidden (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) S θ (oneHot
            c) ℓ.succ t
            ᵥ* M) → G = M := by
  filter_upwards [ae_offQuadrics_attentionPosGated hσ (Or.inl rfl) hS hd hdV hk h0 hrefl hst hts μ]
    with θ hθ ℓ G M hN
  exact (hθ ℓ).eq_of_vecMul_eq hN

/-- **`ε > 0`,** without skips and with identity skips, SwiGLU or GeGLU. -/
theorem ae_orthogonal_of_rmsRow_attentionPosGated (hσ : σ = silu ∨ σ = gelu) {ε : ℝ} (hε : 0 < ε)
    {S : Fin (L + 1) → Matrix d d ℝ} (hS : S = 0 ∨ S = 1) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d + 1 ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ), IsUnit G.det →
      (∀ (c : T → V) (t : T),
        rmsRow ε (hidden (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K
          b) S θ (oneHot c) ℓ.succ t ᵥ* G)
          = rmsRow ε (hidden (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid
            K b) S θ (oneHot c) ℓ.succ t)
            ᵥ* M) → G * Gᵀ = 1 ∧ M = G := by
  filter_upwards [ae_offQuadrics_attentionPosGated hσ (Or.inr ⟨ε, hε, rfl⟩) hS hd hdV hk h0 hrefl
    hst hts μ] with θ hθ ℓ G M hG hN
  exact (hθ ℓ).orthogonal_of_rmsRow hε hG hN

/-- **`ε = 0` with identity skips,** SwiGLU or GeGLU. -/
theorem ae_orthogonal_of_rmsRow_zero_attentionPosGated_residual
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ), IsUnit G.det →
      (∀ (c : T → V) (t : T),
        rmsRow 0 (hidden (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K
          b) 1 θ (oneHot c) ℓ.succ t ᵥ* G)
          = rmsRow 0 (hidden (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid
            K b) 1 θ (oneHot c) ℓ.succ t)
            ᵥ* M) → M * Mᵀ = 1 ∧ ∃ a : ℝ, 0 < a ∧ G = a • M := by
  filter_upwards [ae_quadricFree_attentionPosGated_residual_zero hσ hd hdV hk h0 hrefl hst hts μ]
    with θ hθ ℓ G M hG hN
  exact (hθ ℓ).orthogonal_of_rmsRow_zero hG hN

/-- **`ε = 0` without skips,** SwiGLU or GeGLU. -/
theorem ae_orthogonal_of_rmsRow_zero_attentionPosGated_skipless
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
      V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, JoinedToEqualWords
        (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) θ →
      ∀ (ℓ : Fin (L + 1)) (G M : Matrix d d ℝ), IsUnit G.det →
        (∀ (c : T → V) (t : T),
          rmsRow 0 (hidden (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K
            b) 0 θ (oneHot c) ℓ.succ t ᵥ* G)
            = rmsRow 0 (hidden (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh
              hid K b) 0 θ (oneHot c) ℓ.succ t)
              ᵥ* M) → M * Mᵀ = 1 ∧ ∃ a : ℝ, 0 < a ∧ G = a • M := by
  filter_upwards [ae_quadricFree_attentionPosGated_skipless_zero hσ hd hdV hk h0 hrefl hst hts μ]
    with θ hθ hj ℓ G M hG hN
  exact (hθ hj ℓ).orthogonal_of_rmsRow_zero hG hN

end Skips
