import SkipsLean.OneHot.Defs

/-!
# From one choice of the weights to almost all weights, on one-hot inputs

Paper (extended abstract): the appendix on language models. Without normalization and for `ε > 0`
the outputs on all contexts are analytic in the weights, so the rank at almost all weights is at
least the rank at any one choice. For `ε = 0` they are analytic at the weights at which no hidden
state of a context has a zero row. With identity skips this set is connected and has full measure.
Without skips the theorem is for the weights that can be joined, within this set, to weights with a
table of equal words (`JoinedToEqualWords`). This holds, for instance, if no hidden state has a zero
row when the tokens are any points of the convex hull of the words (`HullNonzero`), because then the
words can be contracted to one point.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

section Helpers

open Filter
open scoped Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-! ### Helpers: the largest rank on a connected open set (from `Dimension/GenericRankOn.lean`) -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: let `x ↦ J x` be a family of linear maps between finite-dimensional spaces, analytic on
a connected open set `U`, and `N` a fixed linear map. If `J x₀ ∘ N` is
injective at some `x₀ ∈ U`, then `J x ∘ N` is injective at almost every `x ∈ U`. With a left inverse
`K` of `J x₀ ∘ N`, the determinant of `K ∘ J x ∘ N` is analytic on `U` and equal to `1` at `x₀`, so
it vanishes only on a null subset of `U`. -/
private theorem ae_injective_comp_of_analyticOn_rko
    {X E E' F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup E']
    [Module ℝ E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    {J : X → E →L[ℝ] F} (hJ : AnalyticOnNhd ℝ J U) (N : E' →ₗ[ℝ] E)
    {x₀ : X} (hx₀ : x₀ ∈ U) (h₀ : Function.Injective ((J x₀ : E →ₗ[ℝ] F) ∘ₗ N)) :
    ∀ᵐ x ∂μ, x ∈ U → Function.Injective ((J x : E →ₗ[ℝ] F) ∘ₗ N) := by
  -- a left inverse `K` of `J x₀ ∘ N`
  obtain ⟨K, hK⟩ :=
    ((J x₀ : E →ₗ[ℝ] F) ∘ₗ N).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h₀)
  -- the matrix of `K ∘ J x ∘ N` in a basis `b` of `E'`, a linear function of `J x`
  let b := Module.finBasis ℝ E'
  let Ψ : (E →L[ℝ] F) →ₗ[ℝ]
      Matrix (Fin (Module.finrank ℝ E')) (Fin (Module.finrank ℝ E')) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ (LinearMap.llcomp ℝ E' F E' K) ∘ₗ
      (LinearMap.lcomp ℝ F N) ∘ₗ (ContinuousLinearMap.coeLM ℝ)
  have hΨ : ∀ x, Ψ (J x) = LinearMap.toMatrix b b (K ∘ₗ ((J x : E →ₗ[ℝ] F) ∘ₗ N)) :=
    fun x => rfl
  -- its determinant `φ x` is analytic on `U`: a polynomial in the entries
  let φ : X → ℝ := fun x => (Ψ (J x)).det
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun x => Ψ (J x) i j) U := fun i j =>
    ((LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℝ i j) ∘ₗ Ψ)).analyticOnNhd
      _).comp hJ (Set.mapsTo_univ _ _)
  have hφ : AnalyticOnNhd ℝ φ U := by
    show AnalyticOnNhd ℝ (fun x => (Ψ (J x)).det) U
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hentry (σ i) i)
  -- `φ x₀ = det 1 = 1`
  have hφ₀ : φ x₀ = 1 := by
    show (Ψ (J x₀)).det = 1
    rw [hΨ, hK, LinearMap.toMatrix_id, Matrix.det_one]
  -- the zeros of `φ` in `U` form a null set
  have hnull := measure_zeroSet_of_analyticOnNhd_of_isPreconnected μ hU hUc hφ
    ⟨x₀, hx₀, by rw [hφ₀]; exact one_ne_zero⟩
  have hae0 : ∀ᵐ x ∂μ, ¬ (x ∈ U ∧ φ x = 0) := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  -- where `φ x ≠ 0`, `K ∘ J x ∘ N` is invertible, so `J x ∘ N` is injective
  filter_upwards [hae0] with x hx hxU
  have hdet : LinearMap.det (K ∘ₗ ((J x : E →ₗ[ℝ] F) ∘ₗ N)) ≠ 0 := by
    rw [← LinearMap.det_toMatrix b]
    exact fun h => hx ⟨hxU, h⟩
  have hbij := (Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
  have hinj := hbij.1
  rw [LinearMap.coe_comp] at hinj
  exact hinj.of_comp

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: for a family `x ↦ J x` of linear maps between finite-dimensional spaces, analytic on a
connected open set `U`, the rank of `J x` is at least the rank of `J x₀`
(`x₀ ∈ U`) for almost every `x ∈ U`. On a complement `C` of the kernel of `J x₀`, the map `J x₀` is
injective and `C` has the dimension of its range; the restrictions of `J x` to `C` are injective
at almost every `x ∈ U`. -/
private theorem ae_finrank_range_ge_on_rko
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    {J : X → X →L[ℝ] F} (hJ : AnalyticOnNhd ℝ J U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∀ᵐ x ∂μ, x ∈ U → Module.finrank ℝ (LinearMap.range (J x₀).toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range (J x).toLinearMap) := by
  -- a complement `C` of the kernel of `J x₀`: its dimension is the rank of `J x₀`
  obtain ⟨C, hC⟩ := (LinearMap.ker (J x₀).toLinearMap).exists_isCompl
  have hdimC : Module.finrank ℝ C = Module.finrank ℝ (LinearMap.range (J x₀).toLinearMap) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := LinearMap.finrank_range_add_finrank_ker (J x₀).toLinearMap
    omega
  -- the restriction `J x₀ ∘ ι_C` is injective
  have hinj₀ : Function.Injective ((J x₀ : X →ₗ[ℝ] F) ∘ₗ C.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : (v : X) ∈ LinearMap.ker (J x₀).toLinearMap := hv
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ hv' v.2)
  -- where `J x ∘ ι_C` is injective, the range of `J x` contains a copy of `C`
  refine (ae_injective_comp_of_analyticOn_rko μ hU hUc hJ C.subtype hx₀ hinj₀).mono
    fun x hx hxU => ?_
  rw [← hdimC, ← LinearMap.finrank_range_of_inj (hx hxU)]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-! ### Helpers: the weights at which no hidden state of an input with equal rows vanishes (from
`EqualRows/Rank.lean`) -/

/-- The product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_rko {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
private theorem analyticAt_lin_rko {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- `NonzeroFrom` at the hidden state `h_k` of an input: no row of `h_k, …, h_L` vanishes. -/
private theorem nonzeroFrom_hidden_rko (A : Arch T d L) (θ : Params A dIn dOut)
    (x : Matrix T dIn ℝ) (k : Fin (L + 1)) :
    NonzeroFrom A θ k (hidden A 0 θ x k) ↔ ∀ j, k ≤ j → ∀ t, hidden A 0 θ x j t ≠ 0 := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [nonzeroFrom_last]
    exact ⟨fun h j hj => by rw [Fin.last_le_iff.1 hj]; exact h, fun h => h _ le_rfl⟩
  | cast ℓ ih =>
    have e : A.f ℓ (A.χ (hidden A 0 θ x ℓ.castSucc) * θ.read ℓ) * θ.write ℓ
        = hidden A 0 θ x ℓ.succ := by
      rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
    rw [nonzeroFrom_castSucc, e, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact h1
      · exact h2 j (Fin.castSucc_lt_iff_succ_le.1 hj)
    · exact fun h => ⟨h _ le_rfl, fun j hj => h j ((Fin.castSucc_lt_succ (i := ℓ)).le.trans hj)⟩

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- **One removal:** removing the zeros of an analytic map into a space of dimension at least two
with an onto derivative keeps an open connected set with null complement so. -/
private theorem removal_rko {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
private theorem fderiv_eq_of_curve_rko {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
private theorem hasDerivAt_add_smul_rko {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x η : E) : HasDerivAt (fun s : ℝ => x + s • η) η 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add x
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- A nonzero row times a matrix reaches every row. -/
private theorem exists_vecMul_eq_rko {m n : Type*} [Fintype m] (v : m → ℝ) (hv : v ≠ 0)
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
/-- `h_j` is analytic in the weights where no earlier hidden state has a zero row. -/
private theorem analyticAt_hidden_rko (A : Arch T d L)
    (hχ : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (j : Fin (L + 1)) (h : ∀ i, i < j → ∀ t, hidden A 0 θ x i t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    simp only [hidden_zero]
    exact analyticAt_matMul_rko analyticAt_const
      (analyticAt_lin_rko (Params.linE (A := A) (dIn := dIn) (dOut := dOut)) θ)
  | succ ℓ ih =>
    have hlt : ℓ.castSucc < ℓ.succ := Fin.castSucc_lt_succ
    have hh := ih fun i hi t => h i (hi.trans hlt) t
    have hN : AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 0 θ' x ℓ.castSucc)) θ :=
      AnalyticAt.comp (f := fun θ' : Params A dIn dOut => hidden A 0 θ' x ℓ.castSucc) (x := θ)
        (hχ _ (h ℓ.castSucc hlt)) hh
    simp only [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
    exact analyticAt_matMul_rko ((hf ℓ _ (Set.mem_univ _)).comp (analyticAt_matMul_rko hN
      (analyticAt_lin_rko (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)))
      (analyticAt_lin_rko (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)

omit [Fintype T] [DecidableEq d] in
/-- RMSNorm with `ε = 0` maps a nonzero row to a nonzero row. -/
private theorem rmsRow_ne_zero_rko (v : d → ℝ) (hv : v ≠ 0) : rmsRow 0 v ≠ 0 := by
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
private theorem rowsEq_mul_rko {m n : Type*} [Fintype m] (a : m → ℝ) (M : Matrix m n ℝ) :
    rowsEq T a * M = rowsEq T (a ᵥ* M) := by
  funext t
  rw [Matrix.mul_apply_eq_vecMul]
  rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- **Equal rows stay equal:** the hidden states of an input with equal rows have equal rows. -/
private theorem hidden_rowsEq_rko (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (θ : Params A dIn dOut) (ξ : dIn → ℝ) (t₀ : T)
    (j : Fin (L + 1)) :
    hidden A 0 θ (rowsEq T ξ) j = rowsEq T (hidden A 0 θ (rowsEq T ξ) j t₀) := by
  suffices h : ∃ a, hidden A 0 θ (rowsEq T ξ) j = rowsEq T a by
    obtain ⟨a, ha⟩ := h
    rw [ha]; rfl
  induction j using Fin.induction with
  | zero => exact ⟨_, by rw [hidden_zero, rowsEq_mul_rko]⟩
  | succ ℓ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨φ, hφ, -⟩ := hrow ℓ
    refine ⟨φ (rmsRow 0 a ᵥ* θ.read ℓ) ᵥ* θ.write ℓ, ?_⟩
    have h1 : rmsNorm 0 (rowsEq T a) = rowsEq T (rmsRow 0 a) := rfl
    rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add, ha, hχ, h1,
      rowsEq_mul_rko, hφ, rowsEq_mul_rko]

omit [DecidableEq d] in
/-- **The set `𝒪`, by induction on the hidden state:** inside the weights at which no row of
`h_0, …, h_k` vanishes at the input `1 ξ`, `ξ ≠ 0`, there is an open connected set with null
complement. -/
private theorem exists_connected_rko (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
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
    rw [hidden_rowsEq_rko A hχ hrow θ ξ t₀ j]
    exact h
  have hrowa : ∀ (θ : Params A dIn dOut) j,
      (∀ i, i < j → ∀ t, hidden A 0 θ (rowsEq T ξ) i t ≠ 0) →
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) j t₀) θ :=
    fun θ j h => analyticAt_pi_iff.1 (analyticAt_hidden_rko A hχa hf θ (rowsEq T ξ) j h) t₀
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hdF : 2 ≤ Module.finrank ℝ (d → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]; exact hd
  induction k using Fin.induction with
  | zero =>
    -- `h_0 = 1 (ξ E)`: `E ↦ ξ E` is onto
    obtain ⟨V, -, hV, hVc, hV0, hVn⟩ := removal_rko μ volume (measure_singleton 0) hdF
      isOpen_univ isPreconnected_univ
      (by rw [Set.compl_univ, measure_empty])
      (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) 0 t₀)
      (fun θ _ => hrowa θ 0 fun i hi => absurd hi (Fin.not_lt_zero _)) (fun θ _ y => by
        obtain ⟨M, hM⟩ := exists_vecMul_eq_rko ξ hξ y
        obtain ⟨η, hη⟩ : ∃ η : Params A dIn dOut, η.E = M := ⟨⟨M, 0, 0, 0⟩, rfl⟩
        refine ⟨η, fderiv_eq_of_curve_rko (fun s : ℝ => θ + s • η)
          (hrowa θ 0 fun i hi => absurd hi (Fin.not_lt_zero _)).differentiableAt
          (hasDerivAt_add_smul_rko θ η) (by simp) fun s => ?_⟩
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
      exact rmsRow_ne_zero_rko _ (hVn θ hθ _ le_rfl t₀)
    have haa : ∀ θ ∈ V, AnalyticAt ℝ a θ := by
      intro θ hθ
      have h1 := analyticAt_hidden_rko A hχa hf θ (rowsEq T ξ) ℓ.castSucc
        fun i hi => hVn θ hθ i hi.le
      have h2 : AnalyticAt ℝ
          (fun θ' : Params A dIn dOut => A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc)) θ :=
        AnalyticAt.comp (f := fun θ' : Params A dIn dOut =>
          hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) (x := θ) (hχa _ (hVn θ hθ _ le_rfl)) h1
      exact analyticAt_pi_iff.1 (analyticAt_matMul_rko h2
        (analyticAt_lin_rko (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)) t₀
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
        obtain ⟨V₂, hV₂V, hV₂, hV₂c, hV₂0, hV₂n⟩ := removal_rko μ volume (measure_singleton 0)
          (by rw [Module.finrank_fin_fun]) hV₁ hV₁c hV₁0 (fun θ' => l i (a θ')) hla
          (fun θ hθ y => by
            -- the derivative in the read is onto
            obtain ⟨b, hb⟩ := hl i y
            obtain ⟨M, hM⟩ := exists_vecMul_eq_rko _ (hn θ (hV₁V hθ)) b
            obtain ⟨η, hηE, hηr, hηr', hηw⟩ : ∃ η : Params A dIn dOut,
                η.E = 0 ∧ (∀ ℓ', ℓ' ≠ ℓ → η.read ℓ' = 0) ∧ η.read ℓ = M ∧ ∀ ℓ', η.write ℓ' = 0 :=
              ⟨⟨0, Pi.single (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) ℓ M, 0, 0⟩, rfl,
                fun _ hne => Pi.single_eq_of_ne (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) hne M,
                Pi.single_eq_same (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) ℓ M, fun _ => rfl⟩
            refine ⟨η, fderiv_eq_of_curve_rko (fun s : ℝ => θ + s • η)
              (hla θ hθ).differentiableAt (hasDerivAt_add_smul_rko θ η) (by simp) fun s => ?_⟩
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
          hidden_rowsEq_rko A hχ hrow θ' ξ t₀, hχ]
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
      removal_rko μ volume (measure_singleton 0) hdF hV₁ hV₁c hV₁0
      (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) ℓ.succ t₀) hua (fun θ hθ y => by
        -- the derivative in the write is onto
        obtain ⟨M, hM⟩ := exists_vecMul_eq_rko _ (hφ0 θ hθ) y
        obtain ⟨η, hηE, hηr, hηw, hηw'⟩ : ∃ η : Params A dIn dOut,
            η.E = 0 ∧ (∀ ℓ', η.read ℓ' = 0) ∧ (∀ ℓ', ℓ' ≠ ℓ → η.write ℓ' = 0) ∧ η.write ℓ = M :=
          ⟨⟨0, 0, Pi.single (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) ℓ M, 0⟩, rfl, fun _ => rfl,
            fun _ hne => Pi.single_eq_of_ne (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) hne M,
            Pi.single_eq_same (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) ℓ M⟩
        refine ⟨η, fderiv_eq_of_curve_rko (fun s : ℝ => θ + s • η)
          (hua θ hθ).differentiableAt (hasDerivAt_add_smul_rko θ η) (by simp) fun s => ?_⟩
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

/-! ### Helpers: the weights at which no hidden state of a context vanishes -/

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- A hidden state depends on the input and the embedding only through `h_0`, also for two input
types. -/
private theorem hidden_congr_table_rko {dIn' : Type*} [Fintype dIn'] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut) (θ' : Params A dIn' dOut)
    (x : Matrix T dIn ℝ) (x' : Matrix T dIn' ℝ) (h0 : x * θ.E = x' * θ'.E)
    (hr : ∀ ℓ, θ.read ℓ = θ'.read ℓ) (hw : ∀ ℓ, θ.write ℓ = θ'.write ℓ) (j : Fin (L + 1)) :
    hidden A S θ x j = hidden A S θ' x' j := by
  induction j using Fin.induction with
  | zero => rw [hidden_zero, hidden_zero, h0]
  | succ ℓ ih => rw [hidden_succ, hidden_succ, ih, hr, hw]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- The row `t` of `oneHot c * E` is the row of the word `c t`. -/
private theorem oneHot_mul_rko [DecidableEq dIn] (c : T → dIn) (E : Matrix dIn d ℝ) (t : T) :
    (oneHot c * E) t = E (c t) := by
  funext i
  simp [oneHot, Matrix.mul_apply]

omit [DecidableEq d] in
/-- The weights at which no hidden state of a given input has a zero row form an open set. -/
private theorem eventually_hidden_ne_rko (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ j t, hidden A 0 θ x j t ≠ 0) :
    ∀ᶠ θ' in 𝓝 θ, ∀ j t, hidden A 0 θ' x j t ≠ 0 := by
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_rmsNorm_zero
  refine eventually_all.2 fun j => eventually_all.2 fun t => ?_
  have h1 : AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' x j t) θ :=
    analyticAt_pi_iff.1 (analyticAt_hidden_rko A hχa hf θ x j fun i _ => h i) t
  exact h1.continuousAt.eventually_ne (h j t)

omit [DecidableEq d] in
/-- The output is analytic at the weights at which no hidden state has a zero row. -/
private theorem analyticAt_eval_rko (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ j t, hidden A 0 θ x j t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => eval A 0 θ' x) θ := by
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_rmsNorm_zero
  have hh := analyticAt_hidden_rko A hχa hf θ x (Fin.last L) fun i _ => h i
  have hN : AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 0 θ' x (Fin.last L))) θ :=
    AnalyticAt.comp (f := fun θ' : Params A dIn dOut => hidden A 0 θ' x (Fin.last L)) (x := θ)
      (hχa _ (h _)) hh
  exact analyticAt_matMul_rko hN
    (analyticAt_lin_rko (Params.linD (A := A) (dIn := dIn) (dOut := dOut)) θ)

omit [DecidableEq d] in
/-- **One input with equal rows:** the weights at which none of its hidden states has a zero row
form a connected set. (It contains a connected set with null complement, which is dense.) -/
private theorem isPreconnected_rowsEq_rko [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (ξ : dIn → ℝ) (hξ : ξ ≠ 0) :
    IsPreconnected {θ : Params A dIn dOut | ∀ j t, hidden A 0 θ (rowsEq T ξ) j t ≠ 0} := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨V, -, hVc, hV0, hVn⟩ := exists_connected_rko (dOut := dOut) A hχ hf hd hrow ξ hξ t₀
    Measure.addHaar (Fin.last L)
  have hVd : Dense V := Measure.dense_of_ae (μ := (Measure.addHaar : Measure (Params A dIn dOut)))
    (p := fun x => x ∈ V) (mem_ae_iff.2 hV0)
  exact hVc.subset_closure (fun θ hθ j => hVn θ hθ j (Fin.le_last j)) fun θ _ => hVd θ

end Helpers

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

/-- **Without normalization, and for `ε > 0`.** -/
theorem ae_funDimOneHot_ge (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure] (θ₀ : Params A V dOut) :
    ∀ᵐ θ ∂μ, funDimOneHot A S θ₀ ≤ funDimOneHot A S θ := by
  -- the rank on the batch of all contexts
  simp only [funDimOneHot_eq_jacobianRank]
  exact ae_jacobianRank_ge A S hf hχ μ (contextBatch T V) θ₀

/-- **With identity skips, for `ε = 0`.** -/
theorem ae_funDimOneHot_ge_residual_zero [DecidableEq d] [Nonempty T] (A : Arch T d L)
    (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hd : 2 ≤ Fintype.card d) (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure]
    (θ₀ : Params A V dOut) (h₀ : NonzeroOn A (contextBatch T V) θ₀) :
    ∀ᵐ θ ∂μ, funDimOneHot A 1 θ₀ ≤ funDimOneHot A 1 θ := by
  simp only [funDimOneHot_eq_jacobianRank]
  -- the rows of a one-hot input are not zero
  have hX : ∀ i t, contextBatch T V i t ≠ 0 := by
    intro i t h
    have h1 := congrFun h ((Fintype.equivFin (T → V)).symm i t)
    simp [contextBatch, oneHot] at h1
  -- the set of the good weights is open, connected and of full measure
  exact ae_jacobianRank_ge_of_isPreconnected A 1 μ (contextBatch T V)
    (isOpen_nonzeroOn hχ hf _) (isPreconnected_nonzeroOn hχ hf hd _ hX)
    (measure_compl_nonzeroOn hχ hf hd _ hX μ) (analyticOnNhd_evalBatch_nonzeroOn hχ hf _) h₀

/-- The weights at which no hidden state of a context has a zero row, in the network without
skips. -/
def nonzeroContexts (A : Arch T d L) : Set (Params A V dOut) :=
  {θ | ∀ (c : T → V) (j : Fin (L + 1)) (t : T), hidden A 0 θ (oneHot c) j t ≠ 0}

/-- **`θ` can be joined to weights with a table of equal words** by weights at which no hidden state
of a context has a zero row, in the network without skips: `θ` lies in the connected component of
such weights. (The set is open, so this is the same as a continuous path.) -/
def JoinedToEqualWords (A : Arch T d L) (θ : Params A V dOut) : Prop :=
  ∃ θ₀ : Params A V dOut, (∀ v v', θ₀.E v = θ₀.E v') ∧
    θ ∈ connectedComponentIn (nonzeroContexts A) θ₀

/-- If no hidden state has a zero row when the tokens are any points of the convex hull of the
words, the weights can be joined to weights with equal words. -/
theorem HullNonzero.joinedToEqualWords [Nonempty T] [Nonempty V] {A : Arch T d L}
    {θ : Params A V dOut} (h : HullNonzero A θ) : JoinedToEqualWords A θ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  -- the path: the rows of the table move on straight lines to the row of the word `v₀`
  let η : Params A V dOut := ⟨Matrix.of fun v => θ.E v₀ - θ.E v, 0, 0, 0⟩
  let γ : ℝ → Params A V dOut := fun s => θ + s • η
  have hE : ∀ s v, (γ s).E v = (1 - s) • θ.E v + s • θ.E v₀ := by
    intro s v
    show θ.E v + s • (θ.E v₀ - θ.E v) = _
    rw [smul_sub, sub_smul, one_smul]; abel
  have hr : ∀ s ℓ, (γ s).read ℓ = θ.read ℓ := by
    intro s ℓ
    show θ.read ℓ + s • (0 : Matrix d (A.r ℓ) ℝ) = _
    rw [smul_zero, add_zero]
  have hw : ∀ s ℓ, (γ s).write ℓ = θ.write ℓ := by
    intro s ℓ
    show θ.write ℓ + s • (0 : Matrix (A.w ℓ) d ℝ) = _
    rw [smul_zero, add_zero]
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  -- the rows stay in the convex hull, so no hidden state of a context has a zero row on the path
  have hmem : γ '' Set.Icc 0 1 ⊆ nonzeroContexts A := by
    rintro _ ⟨s, hs, rfl⟩ c j t
    have h1 : NonzeroFrom A θ 0 (oneHot c * (γ s).E) := by
      refine h _ fun t => ?_
      rw [oneHot_mul_rko, hE]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self (c t)))
        (subset_convexHull ℝ _ (Set.mem_range_self v₀)) (sub_nonneg.2 hs.2) hs.1 (by ring)
    -- the same hidden states, with the reads and writes of `θ` and the table of `γ s`
    let θ' : Params A V dOut := { θ with E := (γ s).E }
    have h2 : NonzeroFrom A θ' 0 (hidden A 0 θ' (oneHot c) 0) := by
      rw [hidden_zero]; exact h1
    rw [hidden_congr_table_rko A 0 (γ s) θ' (oneHot c) (oneHot c) rfl (hr s) (hw s) j]
    exact (nonzeroFrom_hidden_rko A θ' (oneHot c) 0).1 h2 j (Fin.zero_le _) t
  have hpre : IsPreconnected (γ '' Set.Icc 0 1) := isPreconnected_Icc.image γ hγ.continuousOn
  refine ⟨γ 1, fun v v' => ?_, ?_⟩
  · rw [hE, hE, sub_self, zero_smul, zero_smul]
  · have h0 : γ 0 = θ := by
      show θ + (0 : ℝ) • η = θ
      rw [zero_smul, add_zero]
    have h1 := hpre.subset_connectedComponentIn (Set.mem_image_of_mem γ
      (Set.right_mem_Icc.2 zero_le_one)) hmem
      (Set.mem_image_of_mem γ (Set.left_mem_Icc.2 zero_le_one))
    rwa [h0] at h1

/-- **Without skips, for `ε = 0`:** at almost all weights that can be joined to weights with equal
words the rank is at least the rank at any one choice of such weights. -/
theorem ae_funDimOneHot_ge_skipless_zero [DecidableEq d] [Nonempty T] [Nonempty V] (A : Arch T d L)
    (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hd : 2 ≤ Fintype.card d) (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (μ : Measure (Params A V dOut))
    [μ.IsAddHaarMeasure] (θ₀ : Params A V dOut) (h₀ : JoinedToEqualWords A θ₀) :
    ∀ᵐ θ ∂μ, JoinedToEqualWords A θ → funDimOneHot A 0 θ₀ ≤ funDimOneHot A 0 θ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  -- the set `𝒩` of the weights at which no hidden state of a context has a zero row is open
  let N : Set (Params A V dOut) := nonzeroContexts A
  have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun θ hθ =>
    Filter.eventually_all.2 fun c => eventually_hidden_ne_rko A hχ hf θ (oneHot c) (hθ c)
  -- the weights with equal words in `𝒩` are the image of the weights for one word
  let O : Set (Params A Unit dOut) :=
    {θ | ∀ j t, hidden A 0 θ (rowsEq T (1 : Unit → ℝ)) j t ≠ 0}
  have hO : IsPreconnected O := isPreconnected_rowsEq_rko A hχ hf hd hrow 1 one_ne_zero
  let ι : Params A Unit dOut →ₗ[ℝ] Params A V dOut :=
    { toFun := fun θ => ⟨Matrix.of fun _ => θ.E (), θ.read, θ.write, θ.D⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Continuous ι := LinearMap.continuous_of_finiteDimensional ι
  have hιh : ∀ (θ : Params A Unit dOut) (c : T → V) j,
      hidden A 0 (ι θ) (oneHot c) j = hidden A 0 θ (rowsEq T (1 : Unit → ℝ)) j := by
    intro θ c j
    refine hidden_congr_table_rko A 0 (ι θ) θ _ _ ?_ (fun _ => rfl) (fun _ => rfl) j
    funext t
    rw [oneHot_mul_rko]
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
  obtain ⟨θ₁, hE₁, hθ₁⟩ := h₀
  have hsub : ∀ θ₂ : Params A V dOut, (∀ v v', θ₂.E v = θ₂.E v') → θ₂ ∈ N →
      connectedComponentIn N θ₂ = connectedComponentIn N θ₁ := by
    intro θ₂ hE₂ hθ₂
    have hθ₁N : θ₁ ∈ N := connectedComponentIn_nonempty_iff.1 ⟨_, hθ₁⟩
    exact (connectedComponentIn_eq ((hO.image ι hι.continuousOn).subset_connectedComponentIn
      (hQ θ₁ hθ₁N hE₁) hιO (hQ θ₂ hθ₂ hE₂))).symm
  -- `C` is open and connected, and the outputs on all contexts are analytic on it
  have hG : AnalyticOnNhd ℝ
      (evalBatch A 0 (contextBatch T V) : Params A V dOut → _ → Matrix T dOut ℝ)
      (connectedComponentIn N θ₁) := by
    intro θ hθ
    exact AnalyticAt.pi fun i =>
      analyticAt_eval_rko A hχ hf θ _ (connectedComponentIn_subset _ _ hθ _)
  have hae := ae_finrank_range_ge_on_rko μ hN.connectedComponentIn
    isPreconnected_connectedComponentIn hG.fderiv hθ₁
  simp only [funDimOneHot_eq_jacobianRank]
  filter_upwards [hae] with θ hθ hJ
  obtain ⟨θ₂, hE₂, hθ₂⟩ := hJ
  have hθ₂N : θ₂ ∈ N := connectedComponentIn_nonempty_iff.1 ⟨_, hθ₂⟩
  exact hθ (hsub θ₂ hE₂ hθ₂N ▸ hθ₂)

end Skips
