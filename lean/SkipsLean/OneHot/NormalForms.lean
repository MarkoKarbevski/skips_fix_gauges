import SkipsLean.OneHot.Remarks
import SkipsLean.OneHot.Softmax
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# One-hot inputs: explicit reductions

Paper (extended abstract): Appendix G.

* "With a softmax at the end […] `d_model` more parameters can be removed: with `u` minus the last
  column of `D`, the map `D ↦ D + u 1ᵀ` turns this column into zero."
  `exists_column_eq_zero_softmax`.
* `ε = 0`, without skips, `n_vocab ≥ d(d+1)/2`: "As many entries can be fixed, up to one sign for
  every word: with `W_V = QR` […] the change of basis `Q` makes `W_V` triangular, and dividing
  every word vector by the absolute value of its first entry turns this entry into `1` or `-1`."
  `ae_exists_triangular_value_signed_words`. The `d` columns of the first read that form `W_V` are
  given by an injection `cols`.
* "For `n_vocab < d(d+1)/2` and almost all tables, the solutions near the identity have dimension
  `d² - n_vocab`": `ae_exists_chart_norm_eq`, with a chart of the matrices near the identity in
  which the solutions are the matrices with the first component `0`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dOut]

omit [Fintype T] in
/-- **A softmax at the end:** some weights with a zero column `o` in the readout, and with all other
matrices unchanged, compute the same probabilities. -/
theorem exists_column_eq_zero_softmax {dIn : Type*} [Fintype dIn] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (o : dOut) (θ : Params A dIn dOut) :
    ∃ θ' : Params A dIn dOut, (θ'.E = θ.E ∧ θ'.read = θ.read ∧ θ'.write = θ.write) ∧
      (∀ i, θ'.D i o = 0) ∧
        ∀ x, softmaxRows (eval A S θ' x) = softmaxRows (eval A S θ x) := by
  -- subtract the column `o` from every column of the readout
  refine ⟨⟨θ.E, θ.read, θ.write, Matrix.of fun i j => θ.D i j - θ.D i o⟩, ⟨rfl, rfl, rfl⟩,
    fun i => sub_self _, fun x => ?_⟩
  -- every row of the output changes by a constant row
  have h : ∀ t j, eval A S (⟨θ.E, θ.read, θ.write, Matrix.of fun i j => θ.D i j - θ.D i o⟩ :
      Params A dIn dOut) x t j = eval A S θ x t j - eval A S θ x t o := by
    intro t j
    show ∑ i, A.χ (hidden A S θ x (Fin.last L)) t i * (θ.D i j - θ.D i o)
      = ∑ i, A.χ (hidden A S θ x (Fin.last L)) t i * θ.D i j
        - ∑ i, A.χ (hidden A S θ x (Fin.last L)) t i * θ.D i o
    simp only [mul_sub, Finset.sum_sub_distrib]
  ext t j
  simp only [softmaxRows, Matrix.of_apply, h, Real.exp_sub]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

variable [DecidableEq V] [Fintype V]

omit [Fintype T] [Fintype d] [Fintype dOut] in
/-- Helper: the rows of `x N` on a context are the rows of the table `N` at its words. -/
private theorem oneHot_mul_nfm (N : Matrix V d ℝ) (c : T → V) (t : T) :
    (oneHot c * N) t = N (c t) := by
  funext k
  simp [Matrix.mul_apply, oneHot]

omit [Fintype T] [Fintype dOut] [DecidableEq V] [Fintype V] in
/-- Helper (the private `rmsRow_zero_smul`): `N_0(c w) = N_0(w)` for `c > 0`. -/
private theorem rmsRow_zero_smul_nfm {c : ℝ} (hc : 0 < c) (w : d → ℝ) :
    rmsRow 0 (c • w) = rmsRow 0 w := by
  unfold rmsRow
  have hs : Real.sqrt ((c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
    have : (c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [Fintype T] [Fintype dOut] in
/-- Helper: **a change of basis between the table and the first read, and positive scales of the
words,** in the network without skips for `ε = 0`: the function on sequences of words and the hidden
states after the first layer stay the same. -/
private theorem eval_changeTable_nfm [DecidableEq d] (A : Arch T d (L + 1)) (hχ : A.χ = rmsNorm 0)
    (θ : Params A V dOut) {Q : Matrix d d ℝ} (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) {a : V → ℝ}
    (ha : ∀ v, 0 < a v) {θ' : Params A V dOut} (hE : ∀ v, θ'.E v = a v • (θ.E v ᵥ* Q))
    (h0 : θ'.read 0 = Qᵀ * θ.read 0) (hr : ∀ ℓ : Fin L, θ'.read ℓ.succ = θ.read ℓ.succ)
    (hw : θ'.write = θ.write) (hD : θ'.D = θ.D) (c : T → V) :
    eval A 0 θ' (oneHot c) = eval A 0 θ (oneHot c) ∧
      ∀ ℓ : Fin (L + 1), hidden A 0 θ' (oneHot c) ℓ.succ = hidden A 0 θ (oneHot c) ℓ.succ := by
  have key : ∀ ℓ : Fin (L + 1),
      hidden A 0 θ' (oneHot c) ℓ.succ = hidden A 0 θ (oneHot c) ℓ.succ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      -- the normalized word vectors are multiplied by `Q`, and `Q Qᵀ = 1`
      have h1 : A.χ (oneHot c * θ'.E) = A.χ (oneHot c * θ.E) * Q := by
        rw [hχ]
        refine funext fun t => ?_
        show rmsRow 0 ((oneHot c * θ'.E) t) = rmsRow 0 ((oneHot c * θ.E) t) ᵥ* Q
        rw [oneHot_mul_nfm, oneHot_mul_nfm, hE, rmsRow_zero_smul_nfm (ha _),
          rmsRow_vecMul_orthogonal 0 hQ]
      have h2 : A.χ (oneHot c * θ'.E) * θ'.read 0 = A.χ (oneHot c * θ.E) * θ.read 0 := by
        rw [h1, h0, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
          (Matrix.mem_orthogonalGroup_iff d ℝ).1 hQ, Matrix.one_mul]
      rw [hidden_succ, hidden_succ, Fin.castSucc_zero, hidden_zero, hidden_zero, h2, hw,
        Pi.zero_apply, Matrix.mul_zero, Matrix.mul_zero]
    | succ ℓ ih =>
      -- the later layers are the same
      rw [hidden_succ, hidden_succ, ← Fin.succ_castSucc, ih, hr, hw]
  refine ⟨?_, key⟩
  have h : hidden A 0 θ' (oneHot c) (Fin.last (L + 1))
      = hidden A 0 θ (oneHot c) (Fin.last (L + 1)) := key (Fin.last L)
  rw [eval, eval, h, hD]

omit [Fintype T] in
/-- **`ε = 0`, without skips:** for almost all weights, some weights whose first read is triangular
in the columns `cols` and whose word vectors have the first entry `1` or `-1` compute the same
function on all sequences of words, with the same hidden states after the first layer. -/
theorem ae_exists_triangular_value_signed_words [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (A : Arch T d (L + 1)) (hχ : A.χ = rmsNorm 0) (cols : d ↪ A.r 0)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A V dOut,
      (∀ i j, j < i → θ'.read 0 i (cols j) = 0) ∧ (∀ v, θ'.E v i₀ = 1 ∨ θ'.E v i₀ = -1) ∧
        (∀ c : T → V, eval A 0 θ' (oneHot c) = eval A 0 θ (oneHot c)) ∧
          ∀ (c : T → V) (ℓ : Fin (L + 1)),
            hidden A 0 θ' (oneHot c) ℓ.succ = hidden A 0 θ (oneHot c) ℓ.succ := by
  -- for almost all weights no word vector is orthogonal to the first of the columns `cols`
  have hne : ∀ᵐ θ ∂μ, ∀ v, (θ.E * θ.read 0) v (cols i₀) ≠ 0 := by
    refine ae_all_iff.2 fun v => ae_ne_zero_of_analytic μ
      (analyticOnNhd_E_mul_read 0 v (cols i₀)) ⟨⟨Matrix.of fun _ i => if i = i₀ then 1 else 0,
        fun _ => Matrix.of fun i _ => if i = i₀ then 1 else 0, 0, 0⟩, ?_⟩
    simp [Matrix.mul_apply]
  filter_upwards [hne] with θ hθ
  -- `W_V = Q R` with an orthogonal `Q` and a triangular `R = Qᵀ W_V`
  obtain ⟨Q, hQ, htri⟩ :=
    exists_orthogonal_transpose_mul_upperTriangular ((θ.read 0).submatrix id cols)
  have hR : ∀ i j, j < i → (Qᵀ * θ.read 0) i (cols j) = 0 := fun i j hij => htri hij
  -- the first entry of `e Q` is not `0`, because `W_V` has a multiple of the first column of `Q` in
  -- its first column
  have hv : ∀ v, (θ.E v ᵥ* Q) i₀ ≠ 0 := by
    intro v h0
    refine hθ v ?_
    have h1 : θ.E * θ.read 0 = θ.E * Q * (Qᵀ * θ.read 0) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, (Matrix.mem_orthogonalGroup_iff d ℝ).1 hQ,
        Matrix.one_mul]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases (hi₀ j).eq_or_lt with rfl | hj
    · exact mul_eq_zero_of_left h0 _
    · rw [hR j i₀ hj, mul_zero]
  let θ' : Params A V dOut := ⟨Matrix.of fun v => |(θ.E v ᵥ* Q) i₀|⁻¹ • (θ.E v ᵥ* Q),
    Function.update θ.read 0 (Qᵀ * θ.read 0), θ.write, θ.D⟩
  have h0 : θ'.read 0 = Qᵀ * θ.read 0 := 
    Function.update_self (β := fun ℓ => Matrix d (A.r ℓ) ℝ) 0 (Qᵀ * θ.read 0) θ.read
  have hr : ∀ ℓ : Fin L, θ'.read ℓ.succ = θ.read ℓ.succ := fun ℓ =>
    Function.update_of_ne (β := fun ℓ => Matrix d (A.r ℓ) ℝ) (Fin.succ_ne_zero ℓ)
      (Qᵀ * θ.read 0) θ.read
  have h := eval_changeTable_nfm A hχ θ hQ (fun v => inv_pos.2 (abs_pos.2 (hv v)))
    (θ' := θ') (fun _ => rfl) h0 hr rfl rfl
  refine ⟨θ', fun i j hij => ?_, fun v => ?_, fun c => (h c).1, fun c => (h c).2⟩
  · rw [h0]
    exact hR i j hij
  · -- a number divided by its absolute value
    show |(θ.E v ᵥ* Q) i₀|⁻¹ * (θ.E v ᵥ* Q) i₀ = 1 ∨ |(θ.E v ᵥ* Q) i₀|⁻¹ * (θ.E v ᵥ* Q) i₀ = -1
    rcases abs_cases ((θ.E v ᵥ* Q) i₀) with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl (by rw [e, inv_mul_cancel₀ (hv v)])
    · exact Or.inr (by rw [e, inv_neg, neg_mul, inv_mul_cancel₀ (hv v)])

/-- Helper (as `exists_complement_dfm` in `Dimension/DefinitionForms.lean`): an onto linear map
`D : E → Z` is completed by a linear map `κ : E → ℝ^k`, for `dim Z + k = dim E`, to a linear
equivalence `(D, κ)`: a projection onto the kernel of `D`, followed by coordinates. -/
private theorem exists_complement_nfm {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {k : ℕ}
    (hk : Module.finrank ℝ Z + k = Module.finrank ℝ E)
    (D : E →L[ℝ] Z) (hD : Function.Surjective D) :
    ∃ (κ : E →L[ℝ] (Fin k → ℝ)) (e : E ≃L[ℝ] Z × (Fin k → ℝ)),
      (e : E →L[ℝ] Z × (Fin k → ℝ)) = D.prod κ := by
  let K : Submodule ℝ E := LinearMap.ker (D : E →ₗ[ℝ] Z)
  -- the kernel has dimension `k`
  have hK : Module.finrank ℝ K = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] Z)
    rw [LinearMap.range_eq_top.2 hD, finrank_top] at h1
    have h2 : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker (D : E →ₗ[ℝ] Z)) := rfl
    omega
  obtain ⟨q, hq⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let c : K ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (hK.trans (Module.finrank_fin_fun ℝ).symm)
  let κ : E →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap (c.toLinearMap ∘ₗ q)
  have hκ : ∀ v : K, κ (v : E) = c v := fun v => congrArg c (LinearMap.congr_fun hq v)
  -- `(D, κ)` is injective: on the kernel of `D`, `κ` is the coordinates `c`
  have hinj : Function.Injective (D.prod κ : E →ₗ[ℝ] Z × (Fin k → ℝ)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h1 : D v = 0 := congrArg Prod.fst hv
    have h2 : κ v = 0 := congrArg Prod.snd hv
    have h3 : c ⟨v, h1⟩ = 0 := (hκ ⟨v, h1⟩).symm.trans h2
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff c).1 h3)
  -- the two spaces have the same dimension
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Z × (Fin k → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hk]
  exact ⟨κ, (LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- Helper: **the inverse function theorem in the form of a chart.** Near a point `θ` where the
derivative of the `C¹` map `F` is onto there is a chart, `C¹` with a `C¹` inverse, whose first
component is `F`. -/
private theorem exists_chart_nfm {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {F : E → Z} (hF : ContDiff ℝ 1 F) {θ : E} {D : E →L[ℝ] Z} (hD : HasFDerivAt F D θ)
    (hs : Function.Surjective D) {k : ℕ} (hk : Module.finrank ℝ Z + k = Module.finrank ℝ E) :
    ∃ φ : OpenPartialHomeomorph E (Z × (Fin k → ℝ)), θ ∈ φ.source ∧
      ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧ ∀ x, (φ x).1 = F x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨κ, e, he⟩ := exists_complement_nfm hk D hs
  -- the map `(F, κ)`
  let Φ : E → Z × (Fin k → ℝ) := fun x => (F x, κ x)
  have hΦ : ContDiff ℝ 1 Φ := hF.prodMk κ.contDiff
  have hΦ' : HasFDerivAt Φ (e : E →L[ℝ] Z × (Fin k → ℝ)) θ := by
    rw [he]
    exact hD.prodMk κ.hasFDerivAt
  let φ₀ := ContDiffAt.toOpenPartialHomeomorph (n := 1) Φ hΦ.contDiffAt hΦ' one_ne_zero
  have hθ : θ ∈ φ₀.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (n := 1) hΦ.contDiffAt hΦ' one_ne_zero
  have hsmooth : ContDiffAt ℝ 1 φ₀.symm (Φ θ) :=
    ContDiffAt.to_localInverse (n := 1) hΦ.contDiffAt hΦ' one_ne_zero
  -- a ball around `Φ θ` in the target, on which the inverse is `C¹`
  have ht : ∀ᶠ y in nhds (Φ θ), y ∈ φ₀.target :=
    φ₀.open_target.mem_nhds (φ₀.map_source hθ)
  have hev : ∀ᶠ y in nhds (Φ θ), y ∈ φ₀.target ∧ ContDiffAt ℝ 1 φ₀.symm y :=
    ht.and (hsmooth.eventually (by simp))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- restrict the inverse chart to this ball
  let φ := (φ₀.symm.restrOpen (Metric.ball (Φ θ) ρ) Metric.isOpen_ball).symm
  have hφs : ∀ y, φ.symm y = φ₀.symm y := fun _ => rfl
  have htarget : φ.target ⊆ Metric.ball (Φ θ) ρ := fun y hy => hy.2
  have hmem : Φ θ ∈ φ.target := ⟨φ₀.map_source hθ, Metric.mem_ball_self hρ⟩
  refine ⟨φ, ?_, hΦ.contDiffOn, fun y hy => ((hball y (htarget hy)).2).contDiffWithinAt,
    fun _ => rfl⟩
  have h := φ.map_target hmem
  have h2 : φ.symm (Φ θ) = θ := φ₀.left_inv hθ
  rwa [h2] at h

omit [DecidableEq V] in
/-- Helper: the squared norms of the rows `n_v G` as functions of `G`: they are `C¹`, and their
derivative at `G = 1` along `Y` is `2 (n_v Y) n_vᵀ`. -/
private theorem hasFDerivAt_sqNorm_nfm [DecidableEq d] (n : V → d → ℝ) (a : V → ℝ) :
    ContDiff ℝ 1 (fun (G : Matrix d d ℝ) v => (n v ᵥ* G) ⬝ᵥ (n v ᵥ* G) - a v) ∧
      ∃ D : Matrix d d ℝ →L[ℝ] (V → ℝ),
        HasFDerivAt (fun (G : Matrix d d ℝ) v => (n v ᵥ* G) ⬝ᵥ (n v ᵥ* G) - a v) D 1 ∧
          ∀ Y v, D Y v = 2 * ((n v ᵥ* Y) ⬝ᵥ n v) := by
  -- the entries of `n_v G` are linear in `G`
  let l : V → d → Matrix d d ℝ →L[ℝ] ℝ := fun v i => LinearMap.toContinuousLinearMap
    { toFun := fun G => (n v ᵥ* G) i
      map_add' := fun G H => congrFun (Matrix.vecMul_add G H (n v)) i
      map_smul' := fun c G => congrFun (Matrix.vecMul_smul (n v) c G) i }
  have hl : ∀ v i G, l v i G = (n v ᵥ* G) i := fun _ _ _ => rfl
  have h1 : ∀ v i, l v i (1 : Matrix d d ℝ) = n v i := fun v i => by rw [hl, Matrix.vecMul_one]
  have hfun : (fun (G : Matrix d d ℝ) v => (n v ᵥ* G) ⬝ᵥ (n v ᵥ* G) - a v)
      = fun (G : Matrix d d ℝ) v => ∑ i, l v i G * l v i G - a v := rfl
  rw [hfun]
  refine ⟨contDiff_pi.2 fun v => (ContDiff.sum fun i _ =>
    (l v i).contDiff.mul (l v i).contDiff).sub contDiff_const,
    ContinuousLinearMap.pi fun v => ∑ i, (l v i 1 • l v i + l v i 1 • l v i),
    hasFDerivAt_pi.2 fun v => (HasFDerivAt.fun_sum fun i _ =>
      (l v i).hasFDerivAt.mul (l v i).hasFDerivAt).sub_const _, fun Y v => ?_⟩
  show (∑ i, (l v i 1 • l v i + l v i 1 • l v i)) Y = _
  rw [_root_.sum_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show l v i 1 * l v i Y + l v i 1 * l v i Y = _
  rw [h1, hl]
  ring

omit [DecidableEq V] in
/-- **Fewer than `d(d+1)/2` words:** for almost all tables, the matrices `G` near the identity that
keep the norm of the normalized row of every word form a manifold of dimension `d² - n_vocab`: in a
chart `φ` they are the matrices with `(φ G).1 = 0`. -/
theorem ae_exists_chart_norm_eq [DecidableEq d]
    (hV : Fintype.card V ≤ Fintype.card d * (Fintype.card d + 1) / 2)
    (μ : Measure (Matrix V d ℝ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ E ∂μ, ∃ φ : OpenPartialHomeomorph (Matrix d d ℝ)
        ((V → ℝ) × (Fin (Fintype.card d ^ 2 - Fintype.card V) → ℝ)),
      (1 : Matrix d d ℝ) ∈ φ.source ∧ ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
        ∀ G ∈ φ.source, (φ G).1 = 0 ↔ ∀ v, (rmsRow 0 (E v) ᵥ* G) ⬝ᵥ (rmsRow 0 (E v) ᵥ* G)
          = rmsRow 0 (E v) ⬝ᵥ rmsRow 0 (E v) := by
  filter_upwards [ae_surjective_normDeriv hV μ] with E ⟨hs, hker⟩
  -- the map `G ↦ (|n_v G|² - |n_v|²)_v` for the normalized rows `n_v`
  obtain ⟨hC, D, hD, hDY⟩ := hasFDerivAt_sqNorm_nfm (fun v => rmsRow 0 (E v))
    fun v => rmsRow 0 (E v) ⬝ᵥ rmsRow 0 (E v)
  -- its derivative at `1` is onto
  have hDs : Function.Surjective D := fun t => by
    obtain ⟨Y, hY⟩ := hs t
    exact ⟨Y, (funext fun v => hDY Y v).trans hY⟩
  have hk : Module.finrank ℝ (V → ℝ) + (Fintype.card d ^ 2 - Fintype.card V)
      = Module.finrank ℝ (Matrix d d ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_matrix, Module.finrank_self, mul_one,
      ← sq]
    omega
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_chart_nfm hC hD hDs hk
  refine ⟨φ, h1, h2, h3, fun G _ => ?_⟩
  have h5 := h4 G
  exact ⟨fun h v => sub_eq_zero.1 (congrFun (h5.symm.trans h) v),
    fun h => h5.trans (funext fun v => sub_eq_zero.2 (h v))⟩

end Skips
