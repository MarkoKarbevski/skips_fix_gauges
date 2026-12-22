import SkipsLean.DepthMixed.BlockStep
import SkipsLean.Depth.Tanh

/-!
# A `tanh` block has a step, whatever the later blocks are

Lemma D.7 of the dimension paper, case (+). Its proof uses of the later network only that it is
real-analytic and that its derivative is injective at a dense set of hidden states.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-! ### The block, with its read columns named by the rows of its write -/

section Transport

variable {σ σ' : ℝ → ℝ} {ε : ℝ} {A : Arch T d L} {k : Fin L} {hid : Type}

omit [Fintype d] [DecidableEq d] in
/-- Helper: the derivative of the fixed map of an MLP block, entry by entry:
`(𝐃f(M) X)_{t p} = σ'(M_{t j}) X_{t j}`, with `j` the read column of the write row `p`. -/
private theorem fderiv_f_mlp_mts (hb : IsMlpBlock A k σ hid) (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hf : AnalyticOnNhd ℝ (A.f k) Set.univ) (M X : Matrix T (A.r k) ℝ) (t : T) (p : A.w k) :
    fderiv ℝ (A.f k) M X t p
      = σ' (M t (hb.er.symm (hb.ew p))) * X t (hb.er.symm (hb.ew p)) := by
  -- the derivative of `τ ↦ f(M + τ X)` at `0`, by the chain rule and entry by entry
  have hl : HasDerivAt (fun τ : ℝ => M + τ • X) X 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add M
    rw [one_smul] at h
    exact h
  have h1 : HasDerivAt (fun τ : ℝ => A.f k (M + τ • X)) (fderiv ℝ (A.f k) M X) 0 := by
    have hc := (hf M (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hl (by rw [zero_smul, add_zero])
    exact hc
  have h2 : HasDerivAt (fun τ : ℝ => A.f k (M + τ • X) t p) (fderiv ℝ (A.f k) M X t p) 0 :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) p
  have h3 : HasDerivAt (fun τ : ℝ => M t (hb.er.symm (hb.ew p)) + τ * X t (hb.er.symm (hb.ew p)))
      (X t (hb.er.symm (hb.ew p))) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (X t (hb.er.symm (hb.ew p)))).const_add
      (M t (hb.er.symm (hb.ew p)))
    rw [one_mul] at h
    exact h
  have h4 := (hσ (M t (hb.er.symm (hb.ew p)))).comp_of_eq (0 : ℝ) h3 (by rw [zero_mul, add_zero])
  refine h2.unique ?_
  have e : (fun τ : ℝ => A.f k (M + τ • X) t p) = σ ∘ fun τ : ℝ =>
      M t (hb.er.symm (hb.ew p)) + τ * X t (hb.er.symm (hb.ew p)) := by
    funext τ
    rw [hb.f_eq]
    rfl
  rw [e]
  exact h4

/-- Helper: the identity (16) before an MLP block, at every row `n` (Lemma D.6), with the read
`R` and its direction `η_R` indexed by the rows of the write. -/
private theorem writeLHS_of_suffixFlat_mts (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hb : IsMlpBlock A k σ hid)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (θ η : Params A dIn dOut) (Z : Matrix d d ℝ)
    (hflat : SuffixFlat A θ k.castSucc Z η) {R ηR : Matrix d (A.w k) ℝ}
    (hR : R = (θ.read k).submatrix id fun p => hb.er.symm (hb.ew p))
    (hηR : ηR = (η.read k).submatrix id fun p => hb.er.symm (hb.ew p)) (n : Matrix T d ℝ) :
    writeLHS A θ k η ((n * R).map σ)
      (Matrix.of fun t p => σ' ((n * R) t p) * (tangentRMS Z n * R + n * ηR) t p) = 0 := by
  have e := (suffixFlat_castSucc_iff_block_rmsNorm hε hχ hf θ k Z η).1 hflat n
  have e1 : A.f k (n * θ.read k) = (n * R).map σ := by
    ext t p
    rw [hb.f_eq, hR]
    rfl
  have e2 : fderiv ℝ (A.f k) (n * θ.read k) (tangentRMS Z n * θ.read k + n * η.read k)
      = Matrix.of fun t p => σ' ((n * R) t p) * (tangentRMS Z n * R + n * ηR) t p := by
    ext t p
    rw [fderiv_f_mlp_mts hb hσ (hf k), hR, hηR]
    rfl
  rw [e1, e2] at e
  exact e

/-- Helper: an MLP block has a step without symmetries inside it, if there are a read `R₀` and a
write `W₀` (with the columns and rows named by the hidden units) of rank `d`, with an invertible
derivative somewhere, at which the identity at every row `n` gives the conclusion. -/
private theorem hasBlockStep_of_mlp_mts [Fintype hid] (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hb : IsMlpBlock A k σ hid)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (R₀ : Matrix d hid ℝ) (W₀ : Matrix hid d ℝ)
    (hW : W₀.rank = Fintype.card d)
    (hinj : ∃ n : Matrix T d ℝ, Function.Injective
      (fderiv ℝ (fun n' : Matrix T d ℝ => (n' * R₀).map σ * W₀) n))
    (hcore : ∀ θ : Params A dIn dOut, Regular A θ → θ.write k = W₀.submatrix hb.ew id →
      ∀ (Z : Matrix d d ℝ) (η : Params A dIn dOut) (ηR : Matrix d (A.w k) ℝ),
        (∀ n : Matrix T d ℝ, writeLHS A θ k η ((n * R₀.submatrix id hb.ew).map σ)
          (Matrix.of fun t p => σ' ((n * R₀.submatrix id hb.ew) t p)
            * (tangentRMS Z n * R₀.submatrix id hb.ew + n * ηR) t p) = 0) →
        Z ∈ antisymmetric d ∧ ηR = -(Z * R₀.submatrix id hb.ew) ∧
          ∃ Z' : Matrix d d ℝ, η.write k = θ.write k * Z' ∧ SuffixFlat A θ k.succ Z' η) :
    HasBlockStep A dIn dOut k 0 := by
  classical
  have hWr : (W₀.submatrix hb.ew id).rank = W₀.rank := Matrix.rank_submatrix W₀ hb.ew (.refl d)
  refine ⟨R₀.submatrix id hb.er, W₀.submatrix hb.ew id, hWr.trans hW, ?_, ?_⟩
  · -- the block is `n ↦ σ(n R₀) W₀`: rename the summation index
    have e : (fun n' : Matrix T d ℝ => A.f k (n' * R₀.submatrix id hb.er) * W₀.submatrix hb.ew id)
        = fun n' => (n' * R₀).map σ * W₀ := by
      funext n'
      ext t i
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv hb.ew _ _ fun p => ?_
      rw [hb.f_eq]
      have e1 : (n' * R₀.submatrix id hb.er) t (hb.er.symm (hb.ew p))
          = (n' * R₀) t (hb.er (hb.er.symm (hb.ew p))) := rfl
      rw [e1, Equiv.apply_symm_apply]
      rfl
    rw [e]
    exact hinj
  · intro θ hR hV hreg
    refine ⟨⊥, by rw [finrank_bot], fun Z η hflat => ?_⟩
    have hRe : R₀.submatrix id hb.ew
        = (θ.read k).submatrix id fun p => hb.er.symm (hb.ew p) := by
      rw [hR]
      ext i p
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
    obtain ⟨hZ, hηR, Z', hZ', hflat'⟩ := hcore θ hreg hV Z η _ fun n =>
      writeLHS_of_suffixFlat_mts hε hχ hf hb hσ θ η Z hflat hRe rfl n
    refine ⟨hZ, Z', ?_, hflat'⟩
    -- the direction at the read, back on the columns of the read
    have hread : η.read k = -(Z * θ.read k) := by
      rw [hRe] at hηR
      ext i j
      have h := congrFun (congrFun hηR i) (hb.ew.symm (hb.er j))
      have h' : η.read k i (hb.er.symm (hb.ew (hb.ew.symm (hb.er j))))
          = -((Z * θ.read k) i (hb.er.symm (hb.ew (hb.ew.symm (hb.er j))))) := h
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h'
      exact h'
    rw [Submodule.mem_bot, hread, hZ', neg_add_cancel, sub_self]
    rfl

end Transport

/-! ### Lemma D.7 in any network -/

/-- Helper: for `Φ` differentiable at `(x, y)`, the derivatives of its two partial maps add up to
its derivative along `(a, b)` (as in `Depth/StepTanh.lean`). -/
private theorem fderiv_partial_add_mts {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E₁ → E₂ → F} {x : E₁} {y : E₂}
    (hΦ : DifferentiableAt ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)) (a : E₁) (b : E₂) :
    fderiv ℝ (fun y' => Φ x y') y b + fderiv ℝ (fun x' => Φ x' y) x a
      = fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y) (a, b) := by
  have h1 : HasFDerivAt (fun x' => Φ x' y)
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)) x := by
    have hc := hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact hc
  have h2 : HasFDerivAt (fun y' => Φ x y')
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) y := by
    have hc := hΦ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact hc
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    zero_add, add_zero]

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `y ↦ y M`, as a continuous linear map (as in `Depth/StepTanh.lean`). -/
private noncomputable def mulRightCLM_mts {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix n p ℝ) : Matrix m n ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => y * M
      map_add' := fun a b => Matrix.add_mul a b M
      map_smul' := fun c a => Matrix.smul_mul c a M }

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two analytic matrix-valued maps is analytic (as in
`Depth/StepTanh.lean`). -/
private theorem analyticOnNhd_matMul_mts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {s : Set E}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun y => f y * g y) s := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact fun y hy => (B'.analyticAt_bilinear (f y, g y)).comp₂ (hf y hy) (hg y hy)

/-- Helper: an analytic family of continuous linear maps, applied to an analytic family of vectors,
is analytic (as in `Depth/StepTanh.lean`). -/
private theorem analyticOnNhd_clm_apply_mts {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : X → E →L[ℝ] F} {v : X → E} {s : Set X} (hJ : AnalyticOnNhd ℝ J s)
    (hv : AnalyticOnNhd ℝ v s) : AnalyticOnNhd ℝ (fun x => J x (v x)) s :=
  fun x hx => ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (J x, v x)).comp₂
    (hJ x hx) (hv x hx)

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the set where a nonzero additive and homogeneous function `f` does not vanish is dense
(as in `Depth/StepTanh.lean`, on any normed space). -/
private theorem dense_setOf_ne_zero_of_linear_mts {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x) {x₀ : E} (hx₀ : f x₀ ≠ 0) :
    Dense {x | f x ≠ 0} := by
  intro x
  by_cases hx : f x ≠ 0
  · exact subset_closure hx
  rw [not_not] at hx
  -- from a zero `x` of `f`, the points `x + s x₀` with `s ≠ 0` tend to `x`
  have ht : Filter.Tendsto (fun s : ℝ => x + s • x₀) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x + s • x₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 := hc.tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs => ?_)
  show f (x + s • x₀) ≠ 0
  rw [hadd, hsmul, hx, zero_add]
  exact mul_ne_zero hs hx₀

/-- Helper: a matrix `Z` with `⟨ξ Z, ξ⟩ = 0` for every row `ξ` is antisymmetric (polarization:
`⟨(e_j + e_i) Z, e_j + e_i⟩ = Z_{jj} + Z_{ji} + Z_{ij} + Z_{ii}`). -/
private theorem mem_antisymmetric_mts {Z : Matrix d d ℝ}
    (hq : ∀ ξ : d → ℝ, (ξ ᵥ* Z) ⬝ᵥ ξ = 0) : Z ∈ antisymmetric d := by
  have hd : ∀ i, Z i i = 0 := fun i => by
    simpa only [single_one_vecMul, dotProduct_single, Matrix.row_apply, mul_one] using
      hq (Pi.single i 1)
  show Zᵀ = -Z
  ext i j
  have e := hq (Pi.single j 1 + Pi.single i 1)
  simp only [add_vecMul, dotProduct_add, single_one_vecMul, dotProduct_single, mul_one,
    Pi.add_apply, Matrix.row_apply, hd, zero_add, add_zero] at e
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

section StepTanh

variable {ε : ℝ} {A : Arch T d L}

/-- Helper: **the fact in the proof of Lemma D.7, case (+),** in any network. Let `θ`
be regular and let no row of the write `V` of block `k` vanish (T1). If
`𝐃𝓑(w̃ V) (((1 - w̃²) ⊙ b) V) = 0` for all `w̃`, then `b = 0`. -/
private theorem eq_zero_of_fderiv_one_sub_sq_mts (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (hε : 0 < ε)
    (hθ : Regular A θ) (k : Fin L)
    (hT1 : ∀ i : A.w k, θ.write k i ≠ 0) (b : Matrix T (A.w k) ℝ)
    (h : ∀ w : Matrix T (A.w k) ℝ,
      fderiv ℝ
        (fun h' : Matrix T d ℝ => suffix A 0 θ k.succ h')
        (w * θ.write k) ((Matrix.of fun t j => (1 - w t j ^ 2) * b t j) * θ.write k) = 0) :
    b = 0 := by
  classical
  -- Lemma D.2, case (+), after the block: `𝐃𝓑` is injective on an open dense set `U`
  obtain ⟨U, -, hUd, hU⟩ := exists_open_dense_injective_fderiv_suffix_rmsNorm
    A θ hε hχ hf hθ k.succ
  -- `V` has rank `d`, so `V⁺ V = 1` for some `V⁺`, and `w ↦ w V` is onto, hence open
  obtain ⟨Vp, hVp⟩ : ∃ Vp : Matrix d (A.w k) ℝ, Vp * θ.write k = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 (hθ.rank_write k))
  have hopen : IsOpenMap (mulRightCLM_mts (m := T) (θ.write k)) :=
    (mulRightCLM_mts (m := T) (θ.write k)).isOpenMap fun y =>
      ⟨y * Vp, by show y * Vp * θ.write k = y; rw [Matrix.mul_assoc, hVp, Matrix.mul_one]⟩
  -- so the `w` with `w V ∈ U` are dense, and there `((1 - w²) ⊙ b) V = 0`
  have hdense : Dense {w : Matrix T (A.w k) ℝ | w * θ.write k ∈ U} := hUd.preimage hopen
  let F : Matrix T (A.w k) ℝ → Matrix T d ℝ :=
    fun w => (Matrix.of fun t j => (1 - w t j ^ 2) * b t j) * θ.write k
  have hF : ∀ w ∈ {w : Matrix T (A.w k) ℝ | w * θ.write k ∈ U}, F w = 0 :=
    fun w hw => hU _ hw (by rw [h w, map_zero])
  -- `F` is continuous (a polynomial in `w`), so it vanishes everywhere
  have hFc : Continuous F := by fun_prop
  have hF0 : F = fun _ => 0 := Continuous.ext_on hdense hFc continuous_const hF
  -- at `w = 0` and at `w = single t j 1`, row `t` of the difference is `b_{t j} a_j`
  ext t j
  obtain ⟨i, hi⟩ : ∃ i, θ.write k j i ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hT1 j (funext hne)
  have e0 := congrFun (congrFun (congrFun hF0 0) t) i
  have e1 := congrFun (congrFun (congrFun hF0 (Matrix.single t j (1 : ℝ))) t) i
  simp only [F, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at e0 e1
  have hdiff : ∑ j', (1 - (0 : ℝ) ^ 2) * b t j' * θ.write k j' i
      - ∑ j', (1 - Matrix.single t j (1 : ℝ) t j' ^ 2) * b t j' * θ.write k j' i
      = b t j * θ.write k j i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · rw [Matrix.single_apply_same]
      ring
    · intro j' _ hj'
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hj' h.2.symm)]
      ring
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [e0, e1, sub_zero] at hdiff
  exact (mul_eq_zero.1 hdiff.symm).resolve_right hi

/-- Helper: **Lemma D.7 (the step for `tanh` on rays), case (+),** in any network after the block.
Let no row of the write of block `k` vanish (T1), let the columns of `R` be linearly independent
over `ℚ` (T2), and let the identity (23) hold at every row `n` for the read `R`. Then `Z` is
antisymmetric, `η_R = -Z R`, and `η_V = V Z'` with (16) after the block. -/
private theorem step_tanh_mts [Nonempty T] (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (hε : 0 < ε)
    (hθ : Regular A θ) (k : Fin L) (hT1 : ∀ i : A.w k, θ.write k i ≠ 0) (R : Matrix d (A.w k) ℝ)
    (hT2 : LinearIndependent ℚ (fun j : A.w k => fun i : d => R i j))
    (Z : Matrix d d ℝ) (η : Params A dIn dOut) (ηR : Matrix d (A.w k) ℝ)
    (h23 : ∀ n : Matrix T d ℝ, writeLHS A θ k η ((n * R).map Real.tanh)
      (Matrix.of fun t p => (1 - Real.tanh ((n * R) t p) ^ 2)
        * (tangentRMS Z n * R + n * ηR) t p) = 0) :
    Z ∈ antisymmetric d ∧ ηR = -(Z * R) ∧
      ∃ Z' : Matrix d d ℝ, η.write k = θ.write k * Z' ∧ SuffixFlat A θ k.succ Z' η := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : Matrix d (A.w k) ℝ, C = Z * R + ηR := ⟨_, rfl⟩
  -- the part of degree `3` of `ż` on a ray: `B Ξ = (⟨Ξ Z, Ξ⟩ / d) ⊙ Ξ W`, row by row
  let B : Matrix T d ℝ → Matrix T (A.w k) ℝ := fun Ξ => Matrix.of fun τ j =>
    ((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) * (Ξ * R) τ j
  -- equation (20) on the ray `n = t Ξ`: `ż(t Ξ) = t Ξ C - t³ B Ξ`
  have hzdot : ∀ (Ξ : Matrix T d ℝ) (t : ℝ),
      tangentRMS Z (t • Ξ) * R + (t • Ξ) * ηR = t • (Ξ * C) - t ^ 3 • B Ξ := by
    intro Ξ t
    have hrow : ∀ (c : ℝ) (M : Matrix T d ℝ) (τ : T), (c • M) τ = c • M τ := fun _ _ _ => rfl
    have hT : tangentRMS Z (t • Ξ) = t • (Ξ * Z) - t ^ 3 • Matrix.of fun τ =>
        ((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) • Ξ τ := by
      ext τ i
      simp only [tangentRMS, Matrix.smul_mul, hrow, smul_dotProduct, dotProduct_smul,
        Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hPW : (Matrix.of fun τ => ((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) • Ξ τ) * R
        = B Ξ := by
      ext τ j
      simp only [B, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    rw [hT, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hPW, Matrix.smul_mul, hC,
      Matrix.mul_add, Matrix.mul_assoc, smul_add]
    abel
  -- the maps `𝒯_3 Ξ`, `𝒯_1 Ξ` and `𝒯_0` of the outputs `w` of the hidden units
  let T3 : Matrix T d ℝ → Matrix T (A.w k) ℝ → Matrix T dOut ℝ := fun Ξ w =>
    -fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k.succ h')
      (w * θ.write k) ((Matrix.of fun t j => (1 - w t j ^ 2) * B Ξ t j) * θ.write k)
  let T1 : Matrix T d ℝ → Matrix T (A.w k) ℝ → Matrix T dOut ℝ := fun Ξ w =>
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k.succ h')
      (w * θ.write k) ((Matrix.of fun t j => (1 - w t j ^ 2) * (Ξ * C) t j) * θ.write k)
  let T0 : Matrix T (A.w k) ℝ → Matrix T dOut ℝ := fun w =>
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k.succ h')
        (w * θ.write k) (w * η.write k)
      + fderiv ℝ (fun θ' : Params A dIn dOut =>
          suffix A 0 θ' k.succ (w * θ.write k)) θ η
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact analyticOnNhd_rmsNorm hε
  -- all are analytic: `𝓑` and `(θ', h') ↦ 𝓑(h')` are, hence so are their derivatives
  have hB := analyticOnNhd_suffix_of_analytic
    A θ hχa hf k.succ
  have hΦ := analyticOnNhd_suffix_prod_of_analytic
    A (dIn := dIn) (dOut := dOut)
    hχa hf k.succ
  have hJ := hB.fderiv.comp ((mulRightCLM_mts (m := T) (θ.write k)).analyticOnNhd Set.univ)
    (Set.mapsTo_univ _ _)
  have hdirAn : ∀ b : Matrix T (A.w k) ℝ, AnalyticOnNhd ℝ (fun w : Matrix T (A.w k) ℝ =>
      (Matrix.of fun t j => (1 - w t j ^ 2) * b t j) * θ.write k) Set.univ := by
    intro b
    refine analyticOnNhd_matMul_mts ?_ analyticOnNhd_const
    show AnalyticOnNhd ℝ (fun w : Matrix T (A.w k) ℝ => fun t j => (1 - w t j ^ 2) * b t j)
      Set.univ
    exact AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun j =>
      (analyticOnNhd_const.sub ((analyticOnNhd_matrix_entry t j).pow 2)).mul analyticOnNhd_const
  have hT1an : ∀ Ξ, AnalyticOnNhd ℝ (T1 Ξ) Set.univ := fun Ξ =>
    analyticOnNhd_clm_apply_mts hJ (hdirAn (Ξ * C))
  have hT3an : ∀ Ξ, AnalyticOnNhd ℝ (T3 Ξ) Set.univ := fun Ξ =>
    (analyticOnNhd_clm_apply_mts hJ (hdirAn (B Ξ))).neg
  have hT0eq : T0 = fun w => fderiv ℝ
      (fun p : Params A dIn dOut
          × Matrix T d ℝ => suffix A 0 p.1 k.succ p.2)
      (θ, w * θ.write k) (η, w * η.write k) := by
    funext w
    exact fderiv_partial_add_mts (Φ := fun θ' h' =>
        suffix A 0 θ' k.succ h')
      (hΦ _ (Set.mem_univ _)).differentiableAt η (w * η.write k)
  have hT0an : AnalyticOnNhd ℝ T0 Set.univ := by
    rw [hT0eq]
    exact analyticOnNhd_clm_apply_mts (hΦ.fderiv.comp (analyticOnNhd_const.prod
        ((mulRightCLM_mts (m := T) (θ.write k)).analyticOnNhd Set.univ)) (Set.mapsTo_univ _ _))
      (analyticOnNhd_const.prod ((mulRightCLM_mts (m := T) (η.write k)).analyticOnNhd Set.univ))
  -- on the ray `n = t Ξ`, (23) reads `𝒯_0(w) + t 𝒯_1(w) + t³ 𝒯_3(w) = 0` at `w = tanh(t Ξ W)`
  have hray : ∀ (Ξ : Matrix T d ℝ) (t : ℝ),
      T0 ((t • (Ξ * R)).map Real.tanh) + t • T1 Ξ ((t • (Ξ * R)).map Real.tanh)
        + t ^ 3 • T3 Ξ ((t • (Ξ * R)).map Real.tanh) = 0 := by
    intro Ξ t
    have e := h23 (t • Ξ)
    rw [hzdot Ξ t] at e
    unfold writeLHS at e
    simp only [Matrix.smul_mul] at e
    -- the direction splits into its parts of degree `1` and `3` in `t`
    have hdir : (Matrix.of fun a j =>
        (1 - Real.tanh ((t • (Ξ * R)) a j) ^ 2)
          * (t • (Ξ * C) - t ^ 3 • B Ξ) a j)
        = t • (Matrix.of fun a j =>
            (1 - ((t • (Ξ * R)).map Real.tanh) a j ^ 2) * (Ξ * C) a j)
          - t ^ 3 • (Matrix.of fun a j =>
            (1 - ((t • (Ξ * R)).map Real.tanh) a j ^ 2) * B Ξ a j) := by
      ext a j
      simp only [Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul]
      ring
    rw [hdir, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, map_add, map_sub, map_smul,
      map_smul] at e
    show (_ + _) + t • _ + t ^ 3 • -_ = 0
    rw [smul_neg, ← sub_eq_add_neg, add_sub_assoc, add_comm, ← add_assoc]
    exact e
  -- for `Ξ` in the dense set of (T2) on a ray, Lemma D.1 makes `𝒯_0`, `𝒯_1 Ξ`, `𝒯_3 Ξ` vanish
  have hsep : ∀ Ξ ∈ {Ξ : Matrix T d ℝ |
      LinearIndependent ℚ (fun p : T × A.w k => (Ξ * R) p.1 p.2)},
      (∀ w, T0 w = 0) ∧ (∀ w, T1 Ξ w = 0) ∧ ∀ w, T3 Ξ w = 0 := by
    intro Ξ hΞ
    have hs := tanh_ray_separation_matrix (Ξ * R) hΞ 3 ![T0, T1 Ξ, 0, T3 Ξ]
      (fun i => by fin_cases i; exacts [hT0an, hT1an Ξ, analyticOnNhd_const, hT3an Ξ])
      (fun t _ => by simpa [Fin.sum_univ_four] using hray Ξ t)
    exact ⟨hs 0, hs 1, hs 3⟩
  have hD := dense_setOf_linearIndependent_mul (T := T) (R) hT2
  obtain ⟨t₀⟩ := ‹Nonempty T›
  -- (b): `Ξ C = 0` on the dense set (by the fact), so for every `Ξ`, so `C = 0`
  have hΞC : ∀ Ξ ∈ {Ξ : Matrix T d ℝ |
      LinearIndependent ℚ (fun p : T × A.w k => (Ξ * R) p.1 p.2)}, Ξ * C = 0 :=
    fun Ξ hΞ => eq_zero_of_fderiv_one_sub_sq_mts hχ hf θ hε hθ k hT1 (Ξ * C) (hsep Ξ hΞ).2.1
  have hall : (fun Ξ : Matrix T d ℝ => Ξ * C) = fun _ => 0 :=
    Continuous.ext_on hD (continuous_id.matrix_mul continuous_const) continuous_const hΞC
  have hC0 : C = 0 := by
    ext i j
    have e := congrFun (congrFun (congrFun hall (Matrix.single t₀ i (1 : ℝ))) t₀) j
    simpa only [Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply] using e
  have hread : ηR = -(Z * R) := by
    rw [hC] at hC0
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hC0
  -- (a): `B Ξ = 0` on the dense set (by the fact), so for every `Ξ` ...
  have hBΞ : ∀ Ξ ∈ {Ξ : Matrix T d ℝ |
      LinearIndependent ℚ (fun p : T × A.w k => (Ξ * R) p.1 p.2)}, B Ξ = 0 :=
    fun Ξ hΞ => eq_zero_of_fderiv_one_sub_sq_mts hχ hf θ hε hθ k hT1 (B Ξ)
      fun w => neg_eq_zero.1 ((hsep Ξ hΞ).2.2 w)
  have hBc : Continuous B := by
    show Continuous fun Ξ : Matrix T d ℝ => Matrix.of fun τ j =>
      ((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) * (Ξ * R) τ j
    simp only [dotProduct]
    fun_prop
  have hBall : B = fun _ => 0 := Continuous.ext_on hD hBc continuous_const hBΞ
  -- ... so `⟨ξ Z, ξ⟩ = 0` for every row `ξ`, and `Z` is antisymmetric
  have hanti : Z ∈ antisymmetric d := by
    rcases isEmpty_or_nonempty (A.w k) with hh | ⟨⟨j₀⟩⟩
    · -- no hidden unit: the write has no rows and rank `d`, so `d` is empty
      have h1 : Fintype.card d ≤ Fintype.card (A.w k) := by
        have h := Matrix.rank_le_card_height (θ.write k)
        rw [hθ.rank_write k] at h
        exact h
      have h2 : Fintype.card (A.w k) = 0 := Fintype.card_eq_zero_iff.2 hh
      have : IsEmpty d := Fintype.card_eq_zero_iff.1 (by omega)
      show Zᵀ = -Z
      ext i
      exact isEmptyElim i
    · -- a hidden unit `j₀`: its read column `c` is not zero (T2)
      let c : d → ℝ := fun i => R i j₀
      have hc : c ≠ 0 := hT2.ne_zero j₀
      -- with all rows of `Ξ` equal to `ξ`: `(⟨ξ Z, ξ⟩ / d) (ξ ⬝ c) = 0`
      have hpoly : ∀ ξ : d → ℝ, ((ξ ᵥ* Z) ⬝ᵥ ξ / (Fintype.card d : ℝ)) * (ξ ⬝ᵥ c) = 0 :=
        fun ξ => congrFun (congrFun (congrFun hBall (Matrix.of fun _ : T => ξ)) t₀) j₀
      -- the `ξ` with `ξ ⬝ c ≠ 0` are dense, so `⟨ξ Z, ξ⟩ / d = 0` for every `ξ`
      have hdense : Dense {ξ : d → ℝ | ξ ⬝ᵥ c ≠ 0} :=
        dense_setOf_ne_zero_of_linear_mts (fun ξ : d → ℝ => ξ ⬝ᵥ c)
          (fun x y => add_dotProduct x y c) (fun a x => by rw [smul_dotProduct, smul_eq_mul])
          (x₀ := c) (fun h => hc (dotProduct_self_eq_zero.1 h))
      have hq' : (fun ξ : d → ℝ => (ξ ᵥ* Z) ⬝ᵥ ξ / (Fintype.card d : ℝ)) = fun _ => 0 :=
        Continuous.ext_on hdense (by simp only [dotProduct, vecMul]; fun_prop) continuous_const
          fun ξ hξ => (mul_eq_zero.1 (hpoly ξ)).resolve_right hξ
      -- `d` is not empty, so `d ≠ 0`
      have hd : (Fintype.card d : ℝ) ≠ 0 := by
        obtain ⟨i, -⟩ := Function.ne_iff.1 hc
        have : Nonempty d := ⟨i⟩
        exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
      refine mem_antisymmetric_mts fun ξ => ?_
      have e := congrFun hq' ξ
      rwa [div_eq_zero_iff, or_iff_left hd] at e
  -- (c): `𝒯_0 = 0` is the hypothesis of Lemma D.3 at the write `V` (rank `d`)
  obtain ⟨Ξ₀, hΞ₀⟩ := hD.nonempty
  obtain ⟨Z', hZ', hflat'⟩ := suffixFlat_of_flat_at_write_rmsNorm
    A θ hε hχ hf hθ k.succ (θ.write k)
    (hθ.rank_write k) (η.write k) η (hsep Ξ₀ hΞ₀).1
  exact ⟨hanti, hread, Z', hZ', hflat'⟩

end StepTanh

/-- Helper: a read and a write with (T1) and (T2) and an invertible derivative at some `n`: those of
a generic network with one `tanh` block (`ae_tanhDepthGeneric`). -/
private theorem exists_read_write_tanh_mts [Nonempty d] (hid : Type) [Fintype hid]
    (hhid : Fintype.card d ≤ Fintype.card hid) :
    ∃ (R₀ : Matrix d hid ℝ) (W₀ : Matrix hid d ℝ), W₀.rank = Fintype.card d ∧
      (∃ n : Matrix T d ℝ, Function.Injective
        (fderiv ℝ (fun n' : Matrix T d ℝ => (n' * R₀).map Real.tanh * W₀) n)) ∧
      (∀ i, W₀ i ≠ 0) ∧ LinearIndependent ℚ (fun j : hid => fun i : d => R₀ i j) := by
  obtain ⟨θ, hθ⟩ := (ae_tanhDepthGeneric (T := T) (dIn := d) (dOut := d) (χ := id)
    (hid := fun _ : Fin 1 => hid) Measure.addHaar le_rfl le_rfl fun _ => hhid).exists
  exact ⟨θ.read 0, θ.write 0, hθ.rank_write 0,
    (regular_of_tanhDepthGeneric θ hθ).deriv_block 0, hθ.write_row_ne_zero 0,
    hθ.read_cols_indep 0⟩

/-- **A `tanh` block with at least `d` hidden units has a step** under pre-RMSNorm, with no
symmetry inside it. -/
theorem hasBlockStep_tanh [Nonempty T] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L}
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin L) (hid : Type)
    [Fintype hid] (hb : IsMlpBlock A k Real.tanh hid) (hd : 2 ≤ Fintype.card d)
    (hhid : Fintype.card d ≤ Fintype.card hid) : HasBlockStep A dIn dOut k 0 := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨R₀, W₀, hW, hinj, hT1, hT2⟩ := exists_read_write_tanh_mts (T := T) (d := d) hid hhid
  refine hasBlockStep_of_mlp_mts hε hχ hf hb hasDerivAt_tanh R₀ W₀ hW hinj
    fun θ hreg hV Z η ηR h23 => ?_
  refine step_tanh_mts hχ hf θ hε hreg k (fun i => ?_) (R₀.submatrix id hb.ew) ?_ Z η ηR h23
  · -- (T1): the rows of the write are rows of `W₀`
    rw [hV]
    exact hT1 (hb.ew i)
  · -- (T2): the columns are those of `R₀`, renamed
    exact hT2.comp hb.ew hb.ew.injective

end Skips
