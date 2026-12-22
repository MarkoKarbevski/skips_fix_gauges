import SkipsLean.Depth.Frozen
import SkipsLean.Depth.StepTanhRMS
import SkipsLean.Network.Attention

/-!
# One step for one block, in any network under pre-RMSNorm

The dimension paper (Appendix D) proves the bound of Theorem 5.2 by removing one block at a time:
the claim `(D_{k+1})` implies `(D_k)`. There all blocks are of one kind. Here the step is stated for
one block of any architecture, whatever the later blocks are, so that attention blocks and MLP
blocks can stand in any order.

* `BlockStep A θ k V`: every `Z` and `η` with the identity (16) before block `k` have `Z`
  antisymmetric, and at block `k` the direction `η` is the direction of the change of basis `Z`
  before the block and of some `Z'` after it, up to an element of `V` (the directions of the
  symmetries inside the block); and `Z'`, `η` satisfy (16) after block `k`.
* `HasBlockStep A dIn dOut k s`: block `k` has weights with `BlockStep` for a space `V` of
  dimension at most `s`, for all weights of the other blocks for which the network is regular.
* `IsAttentionBlock`, `IsMlpBlock`, `IsGatedBlock`: block `k` of `A` is an attention block, an MLP
  block or a gated block, up to the names of its columns and rows.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise Topology

variable {T d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-- **The step for block `k`,** with the space `V` of the directions of the symmetries inside it. -/
def BlockStep {dIn dOut : Type*} [Fintype dIn] [Fintype dOut] (A : Arch T d L)
    (θ : Params A dIn dOut) (k : Fin L)
    (V : Submodule ℝ (Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ)) : Prop :=
  ∀ (Z : Matrix d d ℝ) (η : Params A dIn dOut), SuffixFlat A θ k.castSucc Z η →
    Z ∈ antisymmetric d ∧ ∃ Z' : Matrix d d ℝ,
      (η.read k + Z * θ.read k, η.write k - θ.write k * Z') ∈ V ∧ SuffixFlat A θ k.succ Z' η

/-- **Block `k` has weights with a step,** with at most `s` dimensions of symmetries inside it. The
conditions `W.rank = d` and "the derivative of the block is invertible at some `n`" are those of
`Regular` for this block. -/
def HasBlockStep (A : Arch T d L) (dIn dOut : Type*) [Fintype dIn] [Fintype dOut] (k : Fin L)
    (s : ℕ) : Prop :=
  ∃ (R : Matrix d (A.r k) ℝ) (W : Matrix (A.w k) d ℝ), W.rank = Fintype.card d ∧
    (∃ n : Matrix T d ℝ, Function.Injective
      (fderiv ℝ (fun n' : Matrix T d ℝ => A.f k (n' * R) * W) n)) ∧
    ∀ θ : Params A dIn dOut, θ.read k = R → θ.write k = W → Regular A θ →
      ∃ V : Submodule ℝ (Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ),
        Module.finrank ℝ V ≤ s ∧ BlockStep A θ k V

/-- Block `k` of `A` is an attention block with the heads `H` of width `dh`: its map is that of
`Arch.attention`, up to the names `er`, `ew` of the columns of the read and the rows of the
write. -/
structure IsAttentionBlock (A : Arch T d L) (k : Fin L) (sees : T → T → Prop) [DecidableRel sees]
    (H dh : Type) [Fintype H] [Fintype dh] where
  er : A.r k ≃ H × (dh ⊕ (dh ⊕ dh))
  ew : A.w k ≃ H × dh
  f_eq : ∀ (M : Matrix T (A.r k) ℝ) (t : T) (p : A.w k), A.f k M t p
    = ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
          * ∑ j, M t' (er.symm ((ew p).1, Sum.inl j))
              * M s' (er.symm ((ew p).1, Sum.inr (Sum.inl j)))) t s
        * M s (er.symm ((ew p).1, Sum.inr (Sum.inr (ew p).2)))

/-- Block `k` of `A` is an MLP block with the hidden units `hid` and the activation `σ`, up to the
names of the columns of the read and the rows of the write. -/
structure IsMlpBlock (A : Arch T d L) (k : Fin L) (σ : ℝ → ℝ) (hid : Type) where
  er : A.r k ≃ hid
  ew : A.w k ≃ hid
  f_eq : ∀ (M : Matrix T (A.r k) ℝ) (t : T) (p : A.w k), A.f k M t p = σ (M t (er.symm (ew p)))

/-- Block `k` of `A` is a gated block with the hidden units `hid` and the gate `σ`, up to the names
of the columns of the read (gates, then values) and the rows of the write. -/
structure IsGatedBlock (A : Arch T d L) (k : Fin L) (σ : ℝ → ℝ) (hid : Type) where
  er : A.r k ≃ hid ⊕ hid
  ew : A.w k ≃ hid
  f_eq : ∀ (M : Matrix T (A.r k) ℝ) (t : T) (p : A.w k), A.f k M t p
    = σ (M t (er.symm (Sum.inl (ew p)))) * M t (er.symm (Sum.inr (ew p)))

section Helpers

variable {ε : ℝ}

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b` (as in `Depth/StepTanh.lean`). -/
private theorem hasDerivAt_line' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [DecidableEq d] in
/-- Helper: equation (14) along the line `τ ↦ h + τ h Z`. -/
private theorem hasDerivAt_rmsNorm_line (hε : 0 < ε) (Z : Matrix d d ℝ) (h : Matrix T d ℝ) :
    HasDerivAt (fun τ : ℝ => rmsNorm ε (h + τ • (h * Z))) (tangentRMS Z (rmsNorm ε h)) 0 := by
  classical
  rw [← fderiv_rmsNorm_mul hε Z h]
  have hc := (differentiable_rmsNorm (T := T) (d := d) hε h).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (hasDerivAt_line' h (h * Z)) (by rw [zero_smul, add_zero])
  exact hc

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the product rule for matrix-valued functions of one real variable (as in
`Depth/StepTanh.lean`). -/
private theorem hasDerivAt_matMul' {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper: for `Φ` differentiable at `(x, y)`, the derivatives of its two partial maps add up to
its derivative along `(a, b)` (as in `Depth/StepTanh.lean`). -/
private theorem fderiv_partial_add' {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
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

omit [DecidableEq d] in
/-- Helper: `y ↦ y M`, as a continuous linear map (as in `Depth/StepTanh.lean`). -/
private noncomputable def mulRightCLM' {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix n p ℝ) : Matrix m n ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => y * M
      map_add' := fun a b => Matrix.add_mul a b M
      map_smul' := fun c a => Matrix.smul_mul c a M }

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the product of two analytic matrix-valued maps is analytic (as in
`Depth/StepTanh.lean`). -/
private theorem analyticOnNhd_matMul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
private theorem analyticOnNhd_clm_apply' {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : X → E →L[ℝ] F} {v : X → E} {s : Set X} (hJ : AnalyticOnNhd ℝ J s)
    (hv : AnalyticOnNhd ℝ v s) : AnalyticOnNhd ℝ (fun x => J x (v x)) s :=
  fun x hx => ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (J x, v x)).comp₂
    (hJ x hx) (hv x hx)

omit [DecidableEq d] in
/-- Helper: `n ↦ n Z - ⟨n Z, n⟩ n / d` (equation (14)) is a polynomial in the entries of `n`, hence
analytic. -/
private theorem analyticOnNhd_tangentRMS (Z : Matrix d d ℝ) :
    AnalyticOnNhd ℝ (tangentRMS (T := T) Z) Set.univ := by
  have hZ : ∀ t i, AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => (n * Z) t i) Set.univ := fun t i =>
    (analyticOnNhd_matrix_entry t i).comp ((mulRightCLM' (m := T) Z).analyticOnNhd Set.univ)
      (Set.mapsTo_univ _ _)
  show AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => fun t i =>
    (n * Z) t i - ((n * Z) t ⬝ᵥ n t / (Fintype.card d : ℝ)) * n t i) Set.univ
  refine AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun i =>
    (hZ t i).sub (AnalyticOnNhd.mul ?_ (analyticOnNhd_matrix_entry t i))
  show AnalyticOnNhd ℝ
    (fun n : Matrix T d ℝ => (∑ l, (n * Z) t l * n t l) / (Fintype.card d : ℝ)) Set.univ
  exact (Finset.analyticOnNhd_fun_sum _ fun l _ =>
    (hZ t l).mul (analyticOnNhd_matrix_entry t l)).div_const

omit [Fintype T] [DecidableEq d] in
/-- Helper: the values of `N_ε` (`ε > 0`) include every `n` whose rows have `‖n_t‖² / d < 1`: the
paper's inverse `h_t = √ε (1 - ‖n_t‖² / d)^{-1/2} n_t`. -/
private theorem exists_rmsNorm_eq (hε : 0 < ε) (n : Matrix T d ℝ)
    (hn : ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1) : ∃ h, rmsNorm ε h = n := by
  refine ⟨Matrix.of fun t =>
    (Real.sqrt ε / Real.sqrt (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t, ?_⟩
  ext t j
  -- with `a = ‖n_t‖² / d < 1` and `c = √ε / √(1 - a)`: `‖c n_t‖² / d + ε = c²`
  obtain ⟨a, ha⟩ : ∃ a, a = n t ⬝ᵥ n t / (Fintype.card d : ℝ) := ⟨_, rfl⟩
  have h1a : 0 < 1 - a := by have := hn t; rw [← ha] at this; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt ε / Real.sqrt (1 - a) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (Real.sqrt_pos.2 hε) (Real.sqrt_pos.2 h1a)
  have hc2 : c ^ 2 = ε / (1 - a) := by
    rw [hc, div_pow, Real.sq_sqrt hε.le, Real.sq_sqrt h1a.le]
  have hε' : ε = c ^ 2 * (1 - a) := by rw [hc2]; field_simp
  have hrad : (c • n t) ⬝ᵥ (c • n t) / (Fintype.card d : ℝ) + ε = c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have : c * (c * (n t ⬝ᵥ n t)) / (Fintype.card d : ℝ) = c ^ 2 * a := by rw [ha]; ring
    rw [this, hε']
    ring
  -- so `N_ε(c n_t) = c⁻¹ c n_t = n_t`
  show rmsRow ε ((Real.sqrt ε / Real.sqrt (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t) j
    = n t j
  rw [← ha, ← hc]
  unfold rmsRow
  rw [hrad, Real.sqrt_sq hc0.le, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]

end Helpers

/-- **The identity for one block of any kind, under pre-RMSNorm** (Lemma D.6 and equation (22) of
the dimension paper): the identity (16) before block `k` holds if and only if, for **every** hidden
state `n`, the left side `𝐃𝓑(v V)(v̇ V + v η_V) + 𝐃_θ 𝓑(v V) η` vanishes at the output
`v = f_k(n W)` of the map of the block and at its derivative `v̇` along `ż(n) = (n Z - ⟨n Z, n⟩ n / d)
W + n η_W`. -/
theorem suffixFlat_castSucc_iff_block_rmsNorm {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]
    {ε : ℝ} (hε : 0 < ε) {A : Arch T d L} (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin L)
    (Z : Matrix d d ℝ) (η : Params A dIn dOut) :
    SuffixFlat A θ k.castSucc Z η ↔ ∀ n : Matrix T d ℝ,
      writeLHS A θ k η (A.f k (n * θ.read k))
        (fderiv ℝ (A.f k) (n * θ.read k) (tangentRMS Z n * θ.read k + n * η.read k)) = 0 := by
  -- `N_ε` and the blocks are analytic, hence so is `(θ', h') ↦ 𝓑_{>ℓ}(h')`
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact analyticOnNhd_rmsNorm hε
  have hΦ := analyticOnNhd_suffix_prod_of_analytic A (dIn := dIn) (dOut := dOut) hχa hf k.succ
  have hΨ := analyticOnNhd_suffix_prod_of_analytic A (dIn := dIn) (dOut := dOut) hχa hf k.castSucc
  have hΦd : ∀ p, DifferentiableAt ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k.succ p.2) p :=
    fun p => (hΦ p (Set.mem_univ p)).differentiableAt
  have hΨd : ∀ p, DifferentiableAt ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k.castSucc p.2) p :=
    fun p => (hΨ p (Set.mem_univ p)).differentiableAt
  have hfk : ∀ M, HasFDerivAt (A.f k) (fderiv ℝ (A.f k) M) M :=
    fun M => (hf k M (Set.mem_univ M)).differentiableAt.hasFDerivAt
  -- the left side `G(n)`, and its form as a derivative of `(θ', h') ↦ 𝓑_{>k+1}(h')`
  let G : Matrix T d ℝ → Matrix T dOut ℝ := fun n =>
    writeLHS A θ k η (A.f k (n * θ.read k))
      (fderiv ℝ (A.f k) (n * θ.read k) (tangentRMS Z n * θ.read k + n * η.read k))
  have hGeq : G = fun n => fderiv ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k.succ p.2)
      (θ, A.f k (n * θ.read k) * θ.write k)
      (η, fderiv ℝ (A.f k) (n * θ.read k) (tangentRMS Z n * θ.read k + n * η.read k) * θ.write k
        + A.f k (n * θ.read k) * η.write k) := by
    funext n
    exact fderiv_partial_add' (Φ := fun θ' h' => suffix A 0 θ' k.succ h') (hΦd _) η _
  -- **the values of `N_ε`:** the two left sides agree at `n = N_ε(h)`, equation (22)
  have key : ∀ h : Matrix T d ℝ,
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k.castSucc h') h (h * Z)
        + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' k.castSucc h) θ η
      = G (rmsNorm ε h) := by
    intro h
    have hin := hasDerivAt_matMul' (hasDerivAt_rmsNorm_line hε Z h)
      (hasDerivAt_line' (θ.read k) (η.read k))
    have hin' : HasDerivAt (fun τ : ℝ => A.f k (rmsNorm ε (h + τ • (h * Z))
          * (θ.read k + τ • η.read k)))
        (fderiv ℝ (A.f k) (rmsNorm ε h * θ.read k)
          (tangentRMS Z (rmsNorm ε h) * θ.read k + rmsNorm ε h * η.read k)) 0 := by
      have hc := (hfk (rmsNorm ε h * θ.read k)).comp_hasDerivAt_of_eq (0 : ℝ) hin
        (by simp only [zero_smul, add_zero])
      simp only [zero_smul, add_zero] at hc
      exact hc
    have hg := hasDerivAt_matMul' hin' (hasDerivAt_line' (θ.write k) (η.write k))
    simp only [zero_smul, add_zero] at hg
    have e1 : HasDerivAt
        (fun τ : ℝ => suffix A 0 (θ + τ • η) k.castSucc (h + τ • (h * Z)))
        (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k.castSucc p.2)
          (θ, h) (η, h * Z)) 0 := by
      have hc := (hΨd (θ, h)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_line' θ η).prodMk (hasDerivAt_line' h (h * Z))) (by simp)
      exact hc
    have e2 : HasDerivAt
        (fun τ : ℝ => suffix A 0 (θ + τ • η) k.castSucc (h + τ • (h * Z)))
        (G (rmsNorm ε h)) 0 := by
      have hc := (hΦd (θ, A.f k (rmsNorm ε h * θ.read k) * θ.write k)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 ((hasDerivAt_line' θ η).prodMk hg) (by simp only [zero_smul, add_zero])
      have hfun : (fun τ : ℝ => suffix A 0 (θ + τ • η) k.castSucc (h + τ • (h * Z)))
          = (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k.succ p.2) ∘ fun τ : ℝ =>
            (θ + τ • η, A.f k (rmsNorm ε (h + τ • (h * Z)) * (θ.read k + τ • η.read k))
              * (θ.write k + τ • η.write k)) := by
        funext τ
        simp only [Function.comp_apply, suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add,
          hχ]
        rfl
      rw [hfun, hGeq]
      exact hc
    calc _ = _ := fderiv_partial_add' (Φ := fun θ' h' => suffix A 0 θ' k.castSucc h')
          (hΨd (θ, h)) η (h * Z)
      _ = _ := e1.unique e2
  refine ⟨fun hval => ?_, fun hG h => (key h).trans (hG (rmsNorm ε h))⟩
  -- **every `n`:** `G` is analytic on the whole space
  have hnW := (mulRightCLM' (m := T) (θ.read k)).analyticOnNhd Set.univ
  have hv : AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => A.f k (n * θ.read k)) Set.univ :=
    (hf k).comp hnW (Set.mapsTo_univ _ _)
  have hzdot : AnalyticOnNhd ℝ
      (fun n : Matrix T d ℝ => tangentRMS Z n * θ.read k + n * η.read k) Set.univ :=
    (analyticOnNhd_matMul' (analyticOnNhd_tangentRMS Z) analyticOnNhd_const).add
      ((mulRightCLM' (m := T) (η.read k)).analyticOnNhd Set.univ)
  have hvdot : AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => fderiv ℝ (A.f k) (n * θ.read k)
      (tangentRMS Z n * θ.read k + n * η.read k)) Set.univ :=
    analyticOnNhd_clm_apply' ((hf k).fderiv.comp hnW (Set.mapsTo_univ _ _)) hzdot
  have hdir : AnalyticOnNhd ℝ (fun n : Matrix T d ℝ =>
      fderiv ℝ (A.f k) (n * θ.read k) (tangentRMS Z n * θ.read k + n * η.read k) * θ.write k
        + A.f k (n * θ.read k) * η.write k) Set.univ :=
    (analyticOnNhd_matMul' hvdot analyticOnNhd_const).add
      (analyticOnNhd_matMul' hv analyticOnNhd_const)
  have hG : AnalyticOnNhd ℝ G Set.univ := by
    rw [hGeq]
    exact analyticOnNhd_clm_apply' (hΦ.fderiv.comp (analyticOnNhd_const.prod
        (analyticOnNhd_matMul' hv analyticOnNhd_const)) (Set.mapsTo_univ _ _))
      (analyticOnNhd_const.prod hdir)
  -- it vanishes on the open set of the `n` with `‖n_t‖² / d < 1`, values of `N_ε`, around `0`
  have hUo : IsOpen {n : Matrix T d ℝ | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun t => isOpen_lt ?_ continuous_const
    show Continuous fun n : Matrix T d ℝ => (∑ i, n t i * n t i) / (Fintype.card d : ℝ)
    fun_prop
  have h0 : (0 : Matrix T d ℝ) ∈ {n : Matrix T d ℝ | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1} :=
    fun t => by
      rw [show (0 : Matrix T d ℝ) t = 0 from rfl, zero_dotProduct, zero_div]
      exact zero_lt_one
  have hzero : G =ᶠ[𝓝 0] 0 := Filter.eventually_of_mem (hUo.mem_nhds h0) fun n hn => by
    obtain ⟨h, rfl⟩ := exists_rmsNorm_eq hε n hn
    exact (key h).symm.trans (hval h)
  intro n
  exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0)
    hzero (Set.mem_univ n)

end Skips
