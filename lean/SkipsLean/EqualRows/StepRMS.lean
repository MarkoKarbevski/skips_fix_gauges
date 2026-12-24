import SkipsLean.EqualRows.Step
import SkipsLean.EqualRows.Rank

/-!
# Good weights and the step under pre-RMSNorm with `ε > 0`

Paper (dimension paper), Appendix D: Lemma D.2 "The two ends" and Proposition D.3 "The step", in
the case (+). The cases without normalization and `ε = 0` are in `EqualRows/Good.lean`,
`EqualRows/Rank.lean` and `EqualRows/Step.lean`; `GoodAt A false` has the conditions (G1) to (G3)
with `Rad(h) = {0}`. The paper asks (G1), that no later hidden state has a zero row, only for
`ε = 0`; asked here too, it makes "good" stronger, and it holds at the readout at every row `v ≠ 0`.
The hypothesis `2 ≤ d` is the one of the paper; the proofs of this file do not use it.

What a kind of block has to give for the step is collected in `BlockDataRMS`, as in `BlockData`. The
hidden state `h` enters a block as `n = N_ε(h)`, whose rows lie in the ball `‖n‖² < d`, and the
derivative of `N_ε` at `h` along `h Z` is `tangentRMS Z n`, with the rows `n Z - (⟨n Z, n⟩ / d) n`.
-/

namespace Skips

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn]
  [Fintype dOut]

/-- **The count for `ε > 0`, without the network after the block** (`FreeCount` for the other two
cases). Let `p = (Z, ρ, ω)` be a matrix `Z` and a direction of the read and of the write of the
block. If the derivative of the output of the block along `p` is a function `F` of the output
alone, where the output lies in an open set `U` that is dense in `O`, then it is `out Z'`
everywhere, for a matrix `Z' = Zp p` that is linear in `p`, and the `p` with `Zp p = 0` lie in a
space `K` of dimension at most `N`. -/
def FreeCountRMS (ε : ℝ) {r w : Type} [Fintype r] [Fintype w] {Y : Type*}
    (B : Set (Matrix T d ℝ)) (W : Set Y) (out : Matrix T d ℝ × Y → Matrix T d ℝ)
    (dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ → Matrix T d ℝ)
    (O : Set (Matrix T d ℝ)) (N : ℕ) : Prop :=
  ∃ (Zp : (Matrix d d ℝ × Matrix d r ℝ × Matrix w d ℝ) →ₗ[ℝ] Matrix d d ℝ)
    (K : Submodule ℝ (Matrix d d ℝ × Matrix d r ℝ × Matrix w d ℝ)), Module.finrank ℝ K ≤ N ∧
    ∀ (p : Matrix d d ℝ × Matrix d r ℝ × Matrix w d ℝ) (U : Set (Matrix T d ℝ))
      (F : Matrix T d ℝ → Matrix T d ℝ), IsOpen U → O ⊆ closure U →
      (∀ h ∈ B, ∀ y ∈ W, out (rmsNorm ε h, y) ∈ U →
        dotl (rmsNorm ε h, y) (tangentRMS p.1 (rmsNorm ε h), p.2.1, p.2.2)
          = F (out (rmsNorm ε h, y))) →
      (∀ h ∈ B, ∀ y ∈ W,
        dotl (rmsNorm ε h, y) (tangentRMS p.1 (rmsNorm ε h), p.2.1, p.2.2)
          = out (rmsNorm ε h, y) * Zp p) ∧
      (Zp p = 0 → p ∈ K)

/-- **What the step needs of block `k` for `ε > 0`,** near hidden states with equal rows, when the
outputs of the block are to lie in the set `O`: the fields of `BlockData`, with `N_ε` in the place
of `chi0 z`, and without the positive factors of the rows. -/
structure BlockDataRMS (A : Arch T d L) (k : Fin L) (ε : ℝ) (N : ℕ) (O : Set (Matrix T d ℝ)) where
  /-- the space of the free variables -/
  Y : Type u
  [normedY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [finiteY : FiniteDimensional ℝ Y]
  /-- the row of the hidden state before the block -/
  v : d → ℝ
  B : Set (Matrix T d ℝ)
  isOpen_B : IsOpen B
  isPreconnected_B : IsPreconnected B
  mem_B : rowsEq T v ∈ B
  ne_zero_B : ∀ h ∈ B, ∀ t, h t ≠ 0
  W : Set Y
  isOpen_W : IsOpen W
  isPreconnected_W : IsPreconnected W
  nonempty_W : W.Nonempty
  /-- the read of the block -/
  R : ℝ → Matrix d (A.r k) ℝ
  /-- the write of the block -/
  V : ℝ → Matrix (A.w k) d ℝ
  /-- the free family -/
  wf : ℝ → Matrix T d ℝ → Y
  isFree : FreeFamily B W wf
  /-- the output of the block, written with the free variables -/
  out : Matrix T d ℝ × Y → Matrix T d ℝ
  analytic_out : AnalyticOnNhd ℝ out Set.univ
  /-- the powers of `λ` in the derivative of the output -/
  S : Finset ℤ
  /-- the coefficients of the derivative of the output, written with the free variables -/
  dot : ℤ → Matrix T d ℝ × Y →
    (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ
  analytic_dot : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun p => dot a p q) Set.univ
  out_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
    A.f k (rmsNorm ε h * R lam) * V lam = out (rmsNorm ε h, wf lam h)
  dot_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) (rmsNorm ε h, R lam, V lam)
      = ∑ a ∈ S, lam ^ a • dot a (rmsNorm ε h, wf lam h)
  out_mem : ∀ h ∈ B, ∀ y ∈ W, out (rmsNorm ε h, y) ∈ O
  out_open : (interior {h' : Matrix T d ℝ | ∃ h ∈ B, ∃ y ∈ W, h' = out (rmsNorm ε h, y)}).Nonempty
  injective : ∃ lam : ℝ, 0 < lam ∧ ∃ h ∈ B, ∃ y ∈ W, ∀ u : Matrix T d ℝ,
    (∑ a ∈ S, lam ^ a • dot a (rmsNorm ε h, y)) (fderiv ℝ (rmsNorm ε) h u, 0, 0) = 0 → u = 0
  count : ∃ lam : ℝ, 0 < lam ∧
    FreeCountRMS ε B W out (fun p q => (∑ a ∈ S, lam ^ a • dot a p) q) O N

/-! ### Helpers: `dJ`, the derivative of `𝓑_{>j}` in the weights and in the hidden state together

For `ε > 0` the network after a hidden state is analytic everywhere, so no domain and no positive
factors of the rows appear. Several helpers are copies of those in `EqualRows/Step.lean`. -/

section Helpers

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matrix_mul_sr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `x ↦ 𝐃f(a(x)) (b(x))` is analytic. -/
private theorem analyticAt_fderiv_apply_sr {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace F] {f : E → F} {a : G → E} {b : G → E} {x : G}
    (hf : AnalyticAt ℝ f (a x)) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => fderiv ℝ f (a y) (b y)) x := by
  have h1 := hf.fderiv.comp ha
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp₂ h1 hb

/-- Helper: `𝐃𝓑_{>j}(h) u + 𝐃_θ𝓑_{>j}(h) η`, the derivative of `(θ', h') ↦ 𝓑_{>j}(h')`. -/
private noncomputable def dJ_sr [DecidableEq d] (A : Arch T d L) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    Matrix T dOut ℝ :=
  fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h) (η, u)

variable [DecidableEq d]

omit [Fintype T] in
/-- Helper: `dJ` is additive in the direction. -/
private theorem dJ_add_sr (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (η η' : Params A dIn dOut) (u u' : Matrix T d ℝ) :
    dJ_sr A θ j h (η + η') (u + u') = dJ_sr A θ j h η u + dJ_sr A θ j h η' u' :=
  map_add (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))
    (η, u) (η', u')

omit [Fintype T] in
/-- Helper: `dJ` is homogeneous in the direction. -/
private theorem dJ_smul_sr (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (a : ℝ) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    dJ_sr A θ j h (a • η) (a • u) = a • dJ_sr A θ j h η u :=
  map_smul (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))
    a (η, u)

omit [Fintype T] in
/-- Helper: `dJ` vanishes along the direction `0`. -/
private theorem dJ_zero_sr (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) : dJ_sr A θ j h 0 0 = 0 :=
  map_zero (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_sr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the derivatives of the two partial maps add up to the derivative. -/
private theorem fderiv_partial_add_sr {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E₁ → E₂ → F} {x : E₁} {y : E₂}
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

section Analytic

variable {A : Arch T d L} (hχa : AnalyticOnNhd ℝ A.χ Set.univ)
  (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)

include hχa hf

/-- Helper: the left side of the paper's identity for `𝓕_k(v)` is `dJ`. -/
private theorem flatLHS_eq_sr (j : Fin (L + 1)) (h : Matrix T d ℝ)
    (p : Matrix d d ℝ × Params A dIn dOut) : flatLHS A θ j h p = dJ_sr A θ j h p.2 (h * p.1) :=
  fderiv_partial_add_sr (Φ := fun θ' h' => suffix A 0 θ' j h')
    (analyticOnNhd_suffix_prod_of_analytic A hχa hf j (θ, h) (Set.mem_univ _)).differentiableAt
    p.2 (h * p.1)

/-- Helper: `𝐃𝓑_{>j}(h) u` is `dJ` with `η = 0`. -/
private theorem fderiv_suffix_eq_sr (j : Fin (L + 1)) (h u : Matrix T d ℝ) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ j h') h u = dJ_sr A θ j h 0 u := by
  have e := fderiv_partial_add_sr (Φ := fun θ' h' => suffix A 0 θ' j h')
    (analyticOnNhd_suffix_prod_of_analytic A hχa hf j (θ, h) (Set.mem_univ _)).differentiableAt 0 u
  rw [map_zero, add_zero] at e
  exact e

/-- Helper: `dJ` is analytic along analytic maps. -/
private theorem analyticAt_dJ_sr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : Fin (L + 1)) {H U : X → Matrix T d ℝ} {η : X → Params A dIn dOut} {x : X}
    (hH : AnalyticAt ℝ H x) (hη : AnalyticAt ℝ η x) (hU : AnalyticAt ℝ U x) :
    AnalyticAt ℝ (fun y => dJ_sr A θ j (H y) (η y) (U y)) x :=
  analyticAt_fderiv_apply_sr (a := fun y => (θ, H y)) (b := fun y => (η y, U y))
    (analyticOnNhd_suffix_prod_of_analytic A hχa hf j (θ, H x) (Set.mem_univ _))
    (analyticAt_const.prod hH) (hη.prod hU)

/-- Helper: `dJ` along a curve. -/
private theorem hasDerivAt_dJ_sr (j : Fin (L + 1)) {h : Matrix T d ℝ}
    {θc : ℝ → Params A dIn dOut} {hc : ℝ → Matrix T d ℝ}
    {η : Params A dIn dOut} {u : Matrix T d ℝ} (h1 : HasDerivAt θc η 0) (h2 : HasDerivAt hc u 0)
    (e1 : θc 0 = θ) (e2 : hc 0 = h) :
    HasDerivAt (fun τ => suffix A 0 (θc τ) j (hc τ)) (dJ_sr A θ j h η u) 0 := by
  have h0 := (analyticOnNhd_suffix_prod_of_analytic A hχa hf j (θ, h)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h3 := h0.comp_hasDerivAt_of_eq (0 : ℝ) (h1.prodMk h2) (by rw [e1, e2])
  exact h3

/-- Helper: **the chain rule for one block.** -/
private theorem dJ_castSucc_sr (k : Fin L) (h : Matrix T d ℝ) (η : Params A dIn dOut)
    (u : Matrix T d ℝ) :
    dJ_sr A θ k.castSucc h η u
      = dJ_sr A θ k.succ (A.f k (A.χ h * θ.read k) * θ.write k) η
        (fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
            A.f k (q.1 * q.2.1) * q.2.2) (A.χ h, θ.read k, θ.write k)
          (fderiv ℝ A.χ h u, η.read k, η.write k)) := by
  have h1 := hasDerivAt_dJ_sr hχa hf θ k.castSucc (hasDerivAt_line_sr θ η)
    (hasDerivAt_line_sr h u) (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  -- the block along the line
  have h2 : HasDerivAt (fun τ : ℝ => A.χ (h + τ • u)) (fderiv ℝ A.χ h u) 0 := by
    have hc := (hχa h (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (hasDerivAt_line_sr h u) (by rw [zero_smul, add_zero])
    exact hc
  have hb : AnalyticAt ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
      A.f k (q.1 * q.2.1) * q.2.2) (A.χ h, θ.read k, θ.write k) :=
    analyticAt_matrix_mul_sr ((hf k _ (Set.mem_univ _)).comp (analyticAt_matrix_mul_sr
      analyticAt_fst (analyticAt_fst.comp analyticAt_snd)))
      (analyticAt_snd.comp analyticAt_snd)
  have h3 := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (h2.prodMk ((hasDerivAt_line_sr (θ.read k) (η.read k)).prodMk
      (hasDerivAt_line_sr (θ.write k) (η.write k))))
    (by simp only [zero_smul, add_zero])
  have h4 := hasDerivAt_dJ_sr hχa hf θ k.succ (h := A.f k (A.χ h * θ.read k) * θ.write k)
    (hasDerivAt_line_sr θ η) h3 (by rw [zero_smul, add_zero])
    (by simp only [Function.comp_apply, zero_smul, add_zero])
  refine h1.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  simp only [suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add]
  rfl

/-- Helper: an identity that holds near one hidden state holds at all hidden states. -/
private theorem flatLHS_eq_zero_sr {j : Fin (L + 1)} {h₀ : Matrix T d ℝ}
    {p : Matrix d d ℝ × Params A dIn dOut} (hp : p ∈ FlatAt A θ j h₀) (h : Matrix T d ℝ) :
    dJ_sr A θ j h p.2 (h * p.1) = 0 := by
  have hG : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => dJ_sr A θ j h p.2 (h * p.1)) Set.univ :=
    fun h _ => analyticAt_dJ_sr hχa hf θ j (H := fun h => h) analyticAt_id analyticAt_const
      (analyticAt_matrix_mul_sr analyticAt_id analyticAt_const)
  refine hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ h₀) ?_ (Set.mem_univ h)
  filter_upwards [hp.2.2] with h' h1
  exact (flatLHS_eq_sr hχa hf θ j h' p).symm.trans h1

end Analytic

/-- Helper: at the last hidden state, an identity that holds near one hidden state holds at all
hidden states (this needs no hypothesis on the blocks). -/
private theorem suffixFlat_last_sr {A : Arch T d L} (hχa : AnalyticOnNhd ℝ A.χ Set.univ)
    (θ : Params A dIn dOut) {h₀ : Matrix T d ℝ} {p : Matrix d d ℝ × Params A dIn dOut}
    (hp : p ∈ FlatAt A θ (Fin.last L) h₀) : SuffixFlat A θ (Fin.last L) p.1 p.2 := by
  have e : ∀ h, flatLHS A θ (Fin.last L) h p = fderiv ℝ A.χ h (h * p.1) * θ.D + A.χ h * p.2.D := by
    intro h
    unfold flatLHS
    rw [fderiv_suffix_last_of_differentiable A θ (differentiableOn_univ.1 hχa.differentiableOn),
      fderiv_params_suffix_last_eq_mul A θ]
  have hG : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => flatLHS A θ (Fin.last L) h p) Set.univ := by
    intro h hh
    simp only [e]
    refine AnalyticAt.add (analyticAt_matrix_mul_sr ?_ analyticAt_const)
      (analyticAt_matrix_mul_sr (hχa h hh) analyticAt_const)
    exact analyticAt_fderiv_apply_sr (hχa h hh) analyticAt_id
      (analyticAt_matrix_mul_sr analyticAt_id analyticAt_const)
  exact fun h => hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ h₀) hp.2.2 (Set.mem_univ h)

/-! ### Helpers: `𝓑_{>j}` depends only on the later blocks -/

/-- Helper: `𝓑_{>j}` depends only on the blocks after `h_j` and on `D`. -/
private theorem suffix_congr_sr (A : Arch T d L) (θ θ' : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ)
    (hr : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.read ℓ = θ.read ℓ)
    (hw : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.write ℓ = θ.write ℓ) (hD : θ'.D = θ.D) :
    suffix A 0 θ' j h = suffix A 0 θ j h := by
  induction j using Fin.reverseInduction generalizing h with
  | last => rw [suffix_last, suffix_last, hD]
  | cast ℓ ih =>
    rw [suffix_castSucc, suffix_castSucc, hr ℓ le_rfl, hw ℓ le_rfl]
    exact ih _ (fun ℓ' hℓ' => hr ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))
      (fun ℓ' hℓ' => hw ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the same for `NonzeroFrom`. -/
private theorem nonzeroFrom_congr_sr (A : Arch T d L) (θ θ' : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ)
    (hr : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.read ℓ = θ.read ℓ)
    (hw : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.write ℓ = θ.write ℓ) :
    NonzeroFrom A θ' j h ↔ NonzeroFrom A θ j h := by
  induction j using Fin.reverseInduction generalizing h with
  | last => rw [nonzeroFrom_last, nonzeroFrom_last]
  | cast ℓ ih =>
    rw [nonzeroFrom_castSucc, nonzeroFrom_castSucc, hr ℓ le_rfl, hw ℓ le_rfl,
      ih _ (fun ℓ' hℓ' => hr ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))
        (fun ℓ' hℓ' => hw ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))]

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype d] [DecidableEq d] in
/-- Helper: `setBlock k` does not change the other blocks. -/
private theorem setBlock_read_of_ne_sr {A : Arch T d L} (θ : Params A dIn dOut) (k : Fin L)
    (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) {ℓ : Fin L} (hℓ : ℓ ≠ k) :
    (θ.setBlock k R V).read ℓ = θ.read ℓ ∧ (θ.setBlock k R V).write ℓ = θ.write ℓ := by
  simp only [Params.setBlock]
  exact ⟨Function.update_of_ne hℓ _ _, Function.update_of_ne hℓ _ _⟩

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype d] [DecidableEq d] in
/-- Helper: the weights of block `k` after `setBlock k`. -/
private theorem setBlock_self_sr {A : Arch T d L} (θ : Params A dIn dOut) (k : Fin L)
    (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) :
    (θ.setBlock k R V).read k = R ∧ (θ.setBlock k R V).write k = V := by
  simp only [Params.setBlock]
  exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩

/-- Helper: a block after `h_{k+1}` is not block `k`. -/
private theorem ne_of_succ_le_sr {k ℓ : Fin L} (h : k.succ ≤ ℓ.castSucc) : ℓ ≠ k := by
  rintro rfl
  exact absurd h (not_le.2 (Fin.castSucc_lt_succ))

/-- Helper: `dJ` at `j` depends only on the weights and the directions of the blocks after `h_j`
and of `D`. -/
private theorem dJ_congr_sr {A : Arch T d L} (hχa : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ θ' η η' : Params A dIn dOut)
    (j : Fin (L + 1)) (h u : Matrix T d ℝ)
    (hr : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.read ℓ = θ.read ℓ ∧ η'.read ℓ = η.read ℓ)
    (hw : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.write ℓ = θ.write ℓ ∧ η'.write ℓ = η.write ℓ)
    (hD : θ'.D = θ.D) (hD' : η'.D = η.D) : dJ_sr A θ' j h η' u = dJ_sr A θ j h η u := by
  have h1 := hasDerivAt_dJ_sr hχa hf θ j (hasDerivAt_line_sr θ η)
    (hasDerivAt_line_sr h u) (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_dJ_sr hχa hf θ' j (hasDerivAt_line_sr θ' η')
    (hasDerivAt_line_sr h u) (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  refine h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  refine suffix_congr_sr A _ _ j _ (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_) ?_
  · rw [Params.add_read, Params.smul_read, Params.add_read, Params.smul_read, (hr ℓ hℓ).1,
      (hr ℓ hℓ).2]
  · rw [Params.add_write, Params.smul_write, Params.add_write, Params.smul_write, (hw ℓ hℓ).1,
      (hw ℓ hℓ).2]
  · rw [Params.add_D, Params.smul_D, Params.add_D, Params.smul_D, hD, hD']

omit [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the set of the `h` for which no row of `h_j = h, h_{j+1}, …, h_L` vanishes is open. -/
private theorem isOpen_nonzeroFrom_sr {A : Arch T d L} (hχa : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) : IsOpen {h : Matrix T d ℝ | NonzeroFrom A θ j h} := by
  have h0 : IsOpen {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := by
    have e : {h : Matrix T d ℝ | ∀ t, h t ≠ 0}
        = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) :=
      Set.ext fun h => ⟨fun hh t _ => hh t, fun hh t => hh t (Set.mem_univ t)⟩
    rw [e]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_compl_singleton
  induction j using Fin.reverseInduction with
  | last => simpa only [nonzeroFrom_last] using h0
  | cast ℓ ih =>
    simp only [nonzeroFrom_castSucc]
    have hc : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => A.f ℓ (A.χ h * θ.read ℓ) * θ.write ℓ)
        Set.univ := fun h _ => analyticAt_matrix_mul_sr ((hf ℓ _ (Set.mem_univ _)).comp
      (analyticAt_matrix_mul_sr (hχa h (Set.mem_univ _)) analyticAt_const)) analyticAt_const
    exact h0.inter (ih.preimage (continuousOn_univ.1 hc.continuousOn))

/-! ### Helpers: where the derivative of `𝓑_{>j}` in the hidden state is injective -/

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper (as in `Depth/SuffixZeroDeriv.lean`): an analytic family of linear maps on a connected
open set `D` that is injective at one point `x₀ ∈ D` is injective on an open set `V ⊆ D` that
contains `x₀` and meets every open set that meets `D`. -/
private theorem exists_open_injective_sr
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set X} (hDo : IsOpen D) (hDc : IsPreconnected D) {J : X → E →ₗ[ℝ] F}
    (hJ : ∀ w, AnalyticOnNhd ℝ (fun x => J x w) D) {x₀ : X} (hx₀ : x₀ ∈ D)
    (h₀ : Function.Injective (J x₀)) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ D ∧ (∀ x ∈ V, Function.Injective (J x)) ∧
      ∀ O : Set X, IsOpen O → (O ∩ D).Nonempty → (O ∩ V).Nonempty := by
  -- a left inverse `K` of `J x₀`, and the determinant `φ x` of `K ∘ J x`
  obtain ⟨K, hK⟩ := (J x₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h₀)
  let b := Module.finBasis ℝ E
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j) D := by
    intro i j
    have e : (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j)
        = fun x => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K) (J x (b j)) := by
      funext x
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [e]
    intro x hx
    have hc := ((LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K)).analyticAt _).comp
      (hJ (b j) x hx)
    exact hc
  let φ : X → ℝ := fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det
  have hφ : AnalyticOnNhd ℝ φ D := by
    show AnalyticOnNhd ℝ (fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det) D
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hentry (σ i) i)
  have hφ₀ : φ x₀ = 1 := by
    show (LinearMap.toMatrix b b (K ∘ₗ J x₀)).det = 1
    rw [hK, LinearMap.toMatrix_id, Matrix.det_one]
  have hφinj : ∀ x, φ x ≠ 0 → Function.Injective (J x) := by
    intro x hx
    have hdet : LinearMap.det (K ∘ₗ J x) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b]
      exact hx
    have hinj := ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
    rw [LinearMap.coe_comp] at hinj
    exact hinj.of_comp
  refine ⟨D ∩ φ ⁻¹' {0}ᶜ, hφ.continuousOn.isOpen_inter_preimage hDo isOpen_compl_singleton,
    ⟨hx₀, by rw [Set.mem_preimage, hφ₀]; exact one_ne_zero⟩, Set.inter_subset_left,
    fun x hx => hφinj x hx.2, ?_⟩
  -- if `φ` vanished on a nonempty open subset of `D`, it would vanish on `D`
  rintro O hO ⟨y, hyO, hyD⟩
  by_contra hne
  have hzero : φ =ᶠ[𝓝 y] 0 :=
    Filter.eventually_of_mem ((hO.inter hDo).mem_nhds ⟨hyO, hyD⟩) fun x hx => by
      by_contra hx'
      exact hne ⟨x, hx.1, hx.2, hx'⟩
  have h1 := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hyD hzero hx₀
  rw [hφ₀] at h1
  exact one_ne_zero h1

/-- Helper: `u ↦ 𝐃𝓑_{>j}(h) u`, as a linear map. -/
private noncomputable def kerLin_sr (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) : Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ where
  toFun u := dJ_sr A θ j h 0 u
  map_add' u w := by
    have e := dJ_add_sr A θ j h 0 0 u w
    rw [add_zero] at e
    exact e
  map_smul' r u := by
    have e := dJ_smul_sr A θ j h r 0 u
    rw [smul_zero] at e
    exact e

omit [Fintype T] in
/-- Helper: the difference of `dJ` at two directions of the hidden state. -/
private theorem dJ_sub_sr (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (η : Params A dIn dOut)
    (u w : Matrix T d ℝ) : dJ_sr A θ j h 0 (u - w) = dJ_sr A θ j h η u - dJ_sr A θ j h η w := by
  have e := dJ_add_sr A θ j h 0 η (u - w) w
  rw [zero_add, sub_add_cancel] at e
  exact (sub_eq_of_eq_add e).symm

/-- Helper: if `𝐃𝓑_{>j}(h)` is injective at one `h₁`, it is injective on an open dense set. -/
private theorem exists_dense_injective_sr {A : Arch T d L} (hχa : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (j : Fin (L + 1))
    {h₁ : Matrix T d ℝ} (h1 : Function.Injective (kerLin_sr A θ j h₁)) :
    ∃ U : Set (Matrix T d ℝ), IsOpen U ∧ Dense U ∧
      ∀ h ∈ U, Function.Injective (kerLin_sr A θ j h) := by
  obtain ⟨U, hUo, -, -, hU, hmeet⟩ := exists_open_injective_sr isOpen_univ isPreconnected_univ
    (J := kerLin_sr A θ j) (fun w h _ => analyticAt_dJ_sr hχa hf θ j (H := fun h => h)
      analyticAt_id analyticAt_const analyticAt_const) (Set.mem_univ h₁) h1
  refine ⟨U, hUo, dense_iff_inter_open.2 fun O hO hne => ?_, hU⟩
  exact hmeet O hO (by rwa [Set.inter_univ])

/-- Helper: goodness (G2) gives a hidden state at which `𝐃𝓑_{>j}(h)` is injective. -/
private theorem exists_injective_of_goodAt_sr {A : Arch T d L}
    (hχa : AnalyticOnNhd ℝ A.χ Set.univ) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    {θ : Params A dIn dOut} {j : Fin (L + 1)} {v : d → ℝ} {r : ℕ} (h : GoodAt A false θ j v r) :
    ∃ h₁, Function.Injective (kerLin_sr A θ j h₁) := by
  obtain ⟨h₁, hk⟩ := h.deriv.exists
  refine ⟨h₁, (injective_iff_map_eq_zero _).2 fun u hu => funext fun t => ?_⟩
  obtain ⟨a, ha, ha0⟩ := hk u ((fderiv_suffix_eq_sr hχa hf θ j h₁ u).trans hu) t
  rw [ha, ha0 rfl, zero_smul]
  rfl

/-! ### Helpers for the flat directions at `h_0` -/

/-- Helper: the matrix `E⁺ η_E` and `η` without its part at the embedding. -/
private def splitLin_sr {A : Arch T d L} (Mp : Matrix d dIn ℝ) :
    Params A dIn dOut →ₗ[ℝ] Matrix d d ℝ × Params A dIn dOut where
  toFun η := (Mp * η.E, { η with E := 0 })
  map_add' a b := Prod.ext (Matrix.mul_add Mp a.E b.E)
    (Params.ext' (add_zero 0).symm (fun _ => rfl) (fun _ => rfl) rfl)
  map_smul' c a := Prod.ext (Matrix.mul_smul Mp c a.E)
    (Params.ext' (smul_zero c).symm (fun _ => rfl) (fun _ => rfl) rfl)

/-- Helper: "good at `k`" does not depend on the embedding. -/
private theorem goodAt_congr_E_sr {A : Arch T d L} (hχa : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {θ θ' : Params A dIn dOut}
    (hr : ∀ ℓ, θ'.read ℓ = θ.read ℓ) (hw : ∀ ℓ, θ'.write ℓ = θ.write ℓ) (hD : θ'.D = θ.D)
    {k : Fin (L + 1)} {v : d → ℝ} {r : ℕ} (h : GoodAt A false θ k v r) :
    GoodAt A false θ' k v r := by
  have hs : (fun h' : Matrix T d ℝ => suffix A 0 θ' k h') = fun h' => suffix A 0 θ k h' :=
    funext fun h' => suffix_congr_sr A θ θ' k h' (fun ℓ _ => hr ℓ) (fun ℓ _ => hw ℓ) hD
  have hF : FlatAt A θ' k (rowsEq T v) = FlatAt A θ k (rowsEq T v) := by
    ext p
    have e : ∀ h, flatLHS A θ' k h p = flatLHS A θ k h p := by
      intro h
      rw [flatLHS_eq_sr hχa hf, flatLHS_eq_sr hχa hf]
      exact dJ_congr_sr hχa hf θ θ' p.2 p.2 k h _ (fun ℓ _ => ⟨hr ℓ, rfl⟩)
        (fun ℓ _ => ⟨hw ℓ, rfl⟩) hD rfl
    show (_ ∧ _ ∧ ∀ᶠ h in 𝓝 (rowsEq T v), flatLHS A θ' k h p = 0) ↔
      (_ ∧ _ ∧ ∀ᶠ h in 𝓝 (rowsEq T v), flatLHS A θ k h p = 0)
    simp only [e]
  refine ⟨(nonzeroFrom_congr_sr A θ θ' k _ (fun ℓ _ => hr ℓ) (fun ℓ _ => hw ℓ)).2 h.nonzero,
    ?_, ?_⟩
  · rw [hs]; exact h.deriv
  · rw [hF]; exact h.finrank_le

/-- Helper: if `θ` is good at `0` with the number `r` and `E` has the left inverse `E⁺`, the flat
directions at `θ` have dimension at most `r`. -/
private theorem finrank_flat_le_sr [Nonempty T] {A : Arch T d L}
    (hχa : AnalyticOnNhd ℝ A.χ Set.univ) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    {θ : Params A dIn dOut} {v : d → ℝ} {r : ℕ} (hg : GoodAt A false θ 0 v r)
    {Mp : Matrix d dIn ℝ} (hMp : Mp * θ.E = 1) : Module.finrank ℝ (flat A 0 θ) ≤ r := by
  classical
  -- the identity at the input `x`
  have hx : ∀ η ∈ flat A 0 θ, ∀ x : Matrix T dIn ℝ,
      dJ_sr A θ 0 (x * θ.E) η (x * η.E) = 0 := by
    intro η hη x
    have h1 : fderiv ℝ (fun θ' : Params A dIn dOut => eval A 0 θ' x) θ η = 0 :=
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
    rw [fderiv_eval_eq_fderiv_suffix_of_analytic A θ hχa hf x η] at h1
    refine Eq.trans ?_ h1
    exact (fderiv_partial_add_sr (Φ := fun θ' h' => suffix A 0 θ' 0 h')
      (analyticOnNhd_suffix_prod_of_analytic A hχa hf 0 (θ, x * θ.E)
        (Set.mem_univ _)).differentiableAt η (x * η.E)).symm
  -- `w E = 0` gives `w η_E = 0`: the difference of the identities at `x + w` and at `x`, where
  -- `x E` is a hidden state at which the derivative is injective
  obtain ⟨h₁, hinj⟩ := exists_injective_of_goodAt_sr hχa hf hg
  have hker : ∀ η ∈ flat A 0 θ, ∀ w : Matrix T dIn ℝ, w * θ.E = 0 → w * η.E = 0 := by
    intro η hη w hw
    have e1 := hx η hη (h₁ * Mp)
    have e2 := hx η hη (h₁ * Mp + w)
    have e3 : h₁ * Mp * θ.E = h₁ := by rw [Matrix.mul_assoc, hMp, Matrix.mul_one]
    rw [Matrix.add_mul, hw, add_zero, e3, Matrix.add_mul] at e2
    rw [e3] at e1
    refine hinj (Eq.trans ?_ (map_zero _).symm)
    show dJ_sr A θ 0 h₁ 0 (w * η.E) = 0
    have e4 := dJ_sub_sr A θ 0 h₁ η (h₁ * Mp * η.E + w * η.E) (h₁ * Mp * η.E)
    rwa [e1, e2, sub_zero, add_sub_cancel_left] at e4
  -- so `η_E = E (E⁺ η_E)`
  have hEZ : ∀ η ∈ flat A 0 θ, η.E = θ.E * (Mp * η.E) := by
    intro η hη
    obtain ⟨t⟩ := ‹Nonempty T›
    obtain ⟨P, hPd⟩ : ∃ P : Matrix dIn dIn ℝ, P = 1 - θ.E * Mp := ⟨_, rfl⟩
    have hP : P * θ.E = 0 := by
      rw [hPd, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hMp, Matrix.mul_one, sub_self]
    have hPη : P * η.E = 0 := by
      funext i
      have h1 := hker η hη (rowsEq T (P i)) (by
        funext t'
        rw [Matrix.mul_apply_eq_vecMul]
        show P i ᵥ* θ.E = 0
        rw [← Matrix.mul_apply_eq_vecMul, hP]
        rfl)
      have h2 := congrFun h1 t
      rw [Matrix.mul_apply_eq_vecMul] at h2 ⊢
      exact h2
    rw [hPd, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hPη
    exact hPη
  -- `η ↦ (E⁺ η_E, η without η_E)` maps the flat directions into `𝓕_0(v)`, one-to-one
  have hmap : ∀ η ∈ flat A 0 θ, splitLin_sr Mp η ∈ FlatAt A θ 0 (rowsEq T v) := by
    intro η hη
    refine ⟨rfl, fun ℓ hℓ => absurd hℓ (Fin.not_lt_zero _), Eventually.of_forall fun h => ?_⟩
    rw [flatLHS_eq_sr hχa hf]
    have e1 := hx η hη (h * Mp)
    rw [Matrix.mul_assoc, hMp, Matrix.mul_one, Matrix.mul_assoc] at e1
    refine Eq.trans ?_ e1
    exact dJ_congr_sr hχa hf θ θ η (splitLin_sr Mp η).2 0 h _ (fun ℓ _ => ⟨rfl, rfl⟩)
      (fun ℓ _ => ⟨rfl, rfl⟩) rfl rfl
  refine le_trans ?_ hg.finrank_le
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (splitLin_sr Mp).restrict (q := FlatAt A θ 0 (rowsEq T v)) hmap) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨η, hη⟩ h0
  have h1 : splitLin_sr (A := A) (dOut := dOut) Mp η = 0 := congrArg Subtype.val h0
  have h2 : Mp * η.E = 0 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  refine Subtype.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_)
  · show η.E = 0
    rw [hEZ η hη, h2, Matrix.mul_zero]
  · have h4 := congrFun (congrArg Params.read h3) ℓ
    exact h4
  · have h4 := congrFun (congrArg Params.write h3) ℓ
    exact h4
  · have h4 := congrArg Params.D h3
    exact h4

omit [Fintype T] in
/-- Helper: a `dIn × d` matrix with a left inverse. -/
private theorem exists_embed_sr (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∃ (E : Matrix dIn d ℝ) (Mp : Matrix d dIn ℝ), Mp * E = 1 := by
  classical
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  let E : Matrix dIn d ℝ := Matrix.of fun i j => if i = ρ j then 1 else 0
  refine ⟨E, Eᵀ, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply,
    ρ.injective.eq_iff]

/-! ### Helpers: the count with the network after the block -/

/-- Helper: the direction `η` without its part at block `k`. -/
private def cutLin_sr {A : Arch T d L} (k : Fin L) :
    Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun η := η.setBlock k 0 0
  map_add' η η' := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl <;> by_cases hℓ : ℓ = k
    · subst hℓ
      rw [Params.add_read, (setBlock_self_sr _ _ _ _).1, (setBlock_self_sr _ _ _ _).1,
        (setBlock_self_sr _ _ _ _).1, add_zero]
    · rw [Params.add_read, (setBlock_read_of_ne_sr _ k _ _ hℓ).1,
        (setBlock_read_of_ne_sr _ k _ _ hℓ).1, (setBlock_read_of_ne_sr _ k _ _ hℓ).1]
      rfl
    · subst hℓ
      rw [Params.add_write, (setBlock_self_sr _ _ _ _).2, (setBlock_self_sr _ _ _ _).2,
        (setBlock_self_sr _ _ _ _).2, add_zero]
    · rw [Params.add_write, (setBlock_read_of_ne_sr _ k _ _ hℓ).2,
        (setBlock_read_of_ne_sr _ k _ _ hℓ).2, (setBlock_read_of_ne_sr _ k _ _ hℓ).2]
      rfl
  map_smul' r η := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl <;> by_cases hℓ : ℓ = k
    · subst hℓ
      rw [RingHom.id_apply, Params.smul_read, (setBlock_self_sr _ _ _ _).1,
        (setBlock_self_sr _ _ _ _).1, smul_zero]
    · rw [RingHom.id_apply, Params.smul_read, (setBlock_read_of_ne_sr _ k _ _ hℓ).1,
        (setBlock_read_of_ne_sr _ k _ _ hℓ).1]
      rfl
    · subst hℓ
      rw [RingHom.id_apply, Params.smul_write, (setBlock_self_sr _ _ _ _).2,
        (setBlock_self_sr _ _ _ _).2, smul_zero]
    · rw [RingHom.id_apply, Params.smul_write, (setBlock_read_of_ne_sr _ k _ _ hℓ).2,
        (setBlock_read_of_ne_sr _ k _ _ hℓ).2]
      rfl

/-- Helper: `(Z, η) ↦ (Z, η_read^k, η_write^k)`. -/
private def blockLin_sr {A : Arch T d L} (k : Fin L) :
    (Matrix d d ℝ × Params A dIn dOut) →ₗ[ℝ]
      Matrix d d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ where
  toFun p := (p.1, p.2.read k, p.2.write k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Helper: the count for the network:** with `FreeCountRMS`, the `(Z, η)` for which the identity
holds with free variables form a space of dimension at most `r + N`. -/
private theorem finrank_le_of_freeCount_sr {A : Arch T d L} {ε : ℝ} (hε : 0 < ε)
    (hχa : AnalyticOnNhd ℝ A.χ Set.univ) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ : Params A dIn dOut) (k : Fin L) {v' : d → ℝ} {r N : ℕ}
    (hr : Module.finrank ℝ (FlatAt A θ k.succ (rowsEq T v')) ≤ r)
    {Y : Type*} {B O U : Set (Matrix T d ℝ)} {W : Set Y} (hUo : IsOpen U) (hUd : Dense U)
    (hU : ∀ h ∈ U, Function.Injective (kerLin_sr A θ k.succ h))
    {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ →
      Matrix T d ℝ}
    (hopen : (interior {h' : Matrix T d ℝ |
      ∃ h ∈ B, ∃ y ∈ W, h' = out (rmsNorm ε h, y)}).Nonempty)
    (hcount : FreeCountRMS ε B W out dotl O N)
    (P : Submodule ℝ (Matrix d d ℝ × Params A dIn dOut))
    (hP : ∀ p ∈ P, p.2.E = 0 ∧
      (∀ ℓ : Fin L, ℓ.castSucc < k.castSucc → p.2.read ℓ = 0 ∧ p.2.write ℓ = 0) ∧
      ∀ h ∈ B, ∀ y ∈ W, dJ_sr A θ k.succ (out (rmsNorm ε h, y)) p.2
        (dotl (rmsNorm ε h, y) (fderiv ℝ (rmsNorm ε) h (h * p.1), p.2.read k, p.2.write k)) = 0) :
    Module.finrank ℝ P ≤ r + N := by
  obtain ⟨Zp, K, hK, H⟩ := hcount
  -- `FreeCountRMS` with `U`, and `F` a solution of `𝐃𝓑(h) u = -𝐃_θ𝓑(h) η`
  have key : ∀ p ∈ P, (∀ h ∈ B, ∀ y ∈ W,
      dotl (rmsNorm ε h, y) (fderiv ℝ (rmsNorm ε) h (h * p.1), p.2.read k, p.2.write k)
        = out (rmsNorm ε h, y) * Zp (blockLin_sr k p))
      ∧ (Zp (blockLin_sr k p) = 0 → blockLin_sr k p ∈ K) := by
    intro p hp
    have hsol : ∀ h, ∃ u', (∃ u, dJ_sr A θ k.succ h p.2 u = 0) →
        dJ_sr A θ k.succ h p.2 u' = 0 := fun h => by
      by_cases H : ∃ u, dJ_sr A θ k.succ h p.2 u = 0
      · exact ⟨H.choose, fun _ => H.choose_spec⟩
      · exact ⟨0, fun H' => absurd H' H⟩
    choose F hF using hsol
    obtain ⟨h1, h2⟩ := H (blockLin_sr k p) U F hUo (fun h _ => hUd h) fun h hh y hy hhU => by
      have e := (hP p hp).2.2 h hh y hy
      rw [fderiv_rmsNorm_mul hε] at e
      refine hU _ hhU (sub_eq_zero.1 ?_)
      rw [← map_sub]
      show dJ_sr A θ k.succ _ 0 _ = 0
      rw [dJ_sub_sr A θ k.succ _ p.2, hF _ ⟨_, e⟩, sub_zero]
      exact e
    refine ⟨fun h hh y hy => ?_, h2⟩
    rw [fderiv_rmsNorm_mul hε]
    exact h1 h hh y hy
  -- the part of the direction at block `k` does not count after the block
  have hcut : ∀ (h : Matrix T d ℝ) (η : Params A dIn dOut) u,
      dJ_sr A θ k.succ h (cutLin_sr k η) u = dJ_sr A θ k.succ h η u := by
    intro h η u
    exact dJ_congr_sr hχa hf θ θ η (cutLin_sr k η) k.succ h u
      (fun ℓ hℓ => ⟨rfl, (setBlock_read_of_ne_sr η k 0 0 (ne_of_succ_le_sr hℓ)).1⟩)
      (fun ℓ hℓ => ⟨rfl, (setBlock_read_of_ne_sr η k 0 0 (ne_of_succ_le_sr hℓ)).2⟩) rfl rfl
  -- `(Z', η')` lies in `𝓕_{k+1}(v')`
  have hflat : ∀ p ∈ P, (Zp (blockLin_sr k p), cutLin_sr k p.2)
      ∈ FlatAt A θ k.succ (rowsEq T v') := by
    intro p hp
    refine ⟨(hP p hp).1, fun ℓ hℓ => ?_, Eventually.of_forall fun h => ?_⟩
    · by_cases hk : ℓ = k
      · subst hk
        exact setBlock_self_sr _ _ _ _
      · have hlt : ℓ.castSucc < k.castSucc := by
          rw [Fin.lt_def] at hℓ ⊢
          have hne : (ℓ : ℕ) ≠ k := fun h0 => hk (Fin.ext h0)
          simp only [Fin.val_castSucc, Fin.val_succ] at hℓ ⊢
          omega
        have h1 := setBlock_read_of_ne_sr p.2 k 0 0 hk
        exact ⟨h1.1.trans ((hP p hp).2.1 ℓ hlt).1, h1.2.trans ((hP p hp).2.1 ℓ hlt).2⟩
    · -- the identity holds at the outputs of the block, so near a point, so everywhere
      let G : Matrix T d ℝ → Matrix T dOut ℝ := fun h =>
        dJ_sr A θ k.succ h (cutLin_sr k p.2) (h * Zp (blockLin_sr k p))
      have hG : AnalyticOnNhd ℝ G Set.univ := fun h _ =>
        analyticAt_dJ_sr hχa hf θ k.succ (H := fun h => h) analyticAt_id
          analyticAt_const (analyticAt_matrix_mul_sr analyticAt_id analyticAt_const)
      obtain ⟨h₀, hh₀⟩ := hopen
      have hzero : ∀ h' ∈ {h' : Matrix T d ℝ |
          ∃ h ∈ B, ∃ y ∈ W, h' = out (rmsNorm ε h, y)}, G h' = 0 := by
        rintro _ ⟨h, hh, y, hy, rfl⟩
        show dJ_sr A θ k.succ (out (rmsNorm ε h, y)) (cutLin_sr k p.2)
          (out (rmsNorm ε h, y) * Zp (blockLin_sr k p)) = 0
        rw [hcut, ← (key p hp).1 h hh y hy]
        exact (hP p hp).2.2 h hh y hy
      rw [flatLHS_eq_sr hχa hf]
      exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ h₀) (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hh₀) hzero)
        (Set.mem_univ h)
  -- the linear map `(Z, η) ↦ (Z', η')`; its kernel lies in `K`
  let Λ : P →ₗ[ℝ] FlatAt A θ k.succ (rowsEq T v') :=
    (((Zp ∘ₗ blockLin_sr k).prod (cutLin_sr k ∘ₗ LinearMap.snd ℝ _ _)) ∘ₗ P.subtype).codRestrict _
      fun p => hflat p.1 p.2
  have hΛ : ∀ p : P, Λ p = 0 → Zp (blockLin_sr k p.1) = 0 ∧ cutLin_sr k p.1.2 = 0 := fun p hp =>
    ⟨congrArg (fun q => q.1.1) hp, congrArg (fun q => q.1.2) hp⟩
  let κ : LinearMap.ker Λ →ₗ[ℝ] K :=
    (blockLin_sr k ∘ₗ P.subtype ∘ₗ (LinearMap.ker Λ).subtype).codRestrict K fun p =>
      (key p.1.1 p.1.2).2 (hΛ p.1 (LinearMap.mem_ker.1 p.2)).1
  have hκ : Function.Injective κ := by
    intro p q hpq
    have h0 : Λ (p.1 - q.1) = 0 := by
      rw [map_sub, LinearMap.mem_ker.1 p.2, LinearMap.mem_ker.1 q.2, sub_zero]
    have h2 := (hΛ _ h0).2
    have h1 : blockLin_sr k (p.1.1 - q.1.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hpq
    have h3 : p.1.1 - q.1.1 = 0 := by
      have h4 : (p.1.1 - q.1.1).1 = 0 := congrArg (fun q => q.1) h1
      have h5 : (p.1.1 - q.1.1).2.E = 0 := congrArg (fun η => η.E) h2
      have h6 : (p.1.1 - q.1.1).2.D = 0 := congrArg (fun η => η.D) h2
      refine Prod.ext h4 ?_
      refine Params.ext' h5 (fun ℓ => ?_) (fun ℓ => ?_) h6 <;> by_cases hℓ : ℓ = k
      · subst hℓ
        exact congrArg (fun q => q.2.1) h1
      · exact (setBlock_read_of_ne_sr (p.1.1 - q.1.1).2 k 0 0 hℓ).1.symm.trans
          (congrArg (fun η => η.read ℓ) h2)
      · subst hℓ
        exact congrArg (fun q => q.2.2) h1
      · exact (setBlock_read_of_ne_sr (p.1.1 - q.1.1).2 k 0 0 hℓ).2.symm.trans
          (congrArg (fun η => η.write ℓ) h2)
    exact Subtype.ext (Subtype.ext (sub_eq_zero.1 h3))
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ
  have h2 := (Submodule.finrank_le (LinearMap.range Λ)).trans hr
  have h3 := (LinearMap.finrank_le_finrank_of_injective hκ).trans hK
  omega

/-! ### Helpers: Laurent polynomials in `λ` with analytic coefficients (as in `FreeFamily.lean`) -/

/-- Helper: `f(λ, p) = ∑_a λ^a ψ_a(p)` for `λ > 0` and `p ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_sr {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Set Z)
    (f : ℝ → Z → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → ℝ), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ p ∈ D, f lam p = ∑ a ∈ S, lam ^ a * ψ a p

section Laurent_sr

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}

/-- Helper: a constant is a Laurent polynomial. -/
private theorem isLaurent_const_sr (c : ℝ) : IsLaurent_sr D fun _ _ => c :=
  ⟨{0}, fun _ _ => c, fun _ _ => analyticOnNhd_const, fun lam _ p _ => by simp⟩

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_sr.add {f g : ℝ → Z → ℝ} (hf : IsLaurent_sr D f)
    (hg : IsLaurent_sr D g) : IsLaurent_sr D fun lam p => f lam p + g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a p => (if a ∈ S then ψ a p else 0) + (if a ∈ S' then ψ' a p else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl p hp => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: products of two Laurent polynomials. -/
private theorem IsLaurent_sr.mul {f g : ℝ → Z → ℝ} (hf : IsLaurent_sr D f)
    (hg : IsLaurent_sr D g) : IsLaurent_sr D fun lam p => f lam p * g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c p => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, ψ q.1 p * ψ' q.2 p,
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl p hp => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact (hψ _ h1.1).mul (hψ' _ h1.2)
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← (Finset.mem_filter.1 hq).2, zpow_add₀ hl.ne']
    ring

/-- Helper: finite sums of Laurent polynomials. -/
private theorem isLaurent_sum_sr {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_sr D (f i)) : IsLaurent_sr D fun lam p => ∑ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_sr (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: finite products of Laurent polynomials. -/
private theorem isLaurent_prod_sr {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_sr D (f i)) : IsLaurent_sr D fun lam p => ∏ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_sr (D := D) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: the determinant of a matrix of Laurent polynomials. -/
private theorem isLaurent_det_sr {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Z → Matrix n n ℝ} (hM : ∀ i j, IsLaurent_sr D fun lam p => M lam p i j) :
    IsLaurent_sr D fun lam p => (M lam p).det := by
  simp only [Matrix.det_apply']
  exact isLaurent_sum_sr _ fun σ _ => (isLaurent_const_sr _).mul
    (isLaurent_prod_sr _ fun i _ => hM (σ i) i)

end Laurent_sr

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: a family of linear maps that is analytic at every vector, applied to an analytic
vector. -/
private theorem analyticAt_clm_apply_sr {X X' E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : X' → E →L[ℝ] F} {a : X → X'} {b : X → E} {x : X}
    (hD : ∀ q, AnalyticAt ℝ (fun p => D p q) (a x)) (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (fun y => D (a y) (b y)) x := by
  let e := Module.finBasis ℝ E
  have h1 : (fun y => D (a y) (b y))
      = fun y => ∑ i, LinearMap.toContinuousLinearMap (e.coord i) (b y) • D (a y) (e i) := by
    funext y
    conv_lhs => rw [← e.sum_repr (b y), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (((LinearMap.toContinuousLinearMap (e.coord i)).analyticAt _).comp hb).smul
      ((hD (e i)).comp ha)

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: a family of linear maps on a finite-dimensional space is analytic if its values at
every vector are. -/
private theorem analyticAt_clm_of_apply_sr {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : X → E →L[ℝ] F} {x : X} (hD : ∀ q, AnalyticAt ℝ (fun p => D p q) x) :
    AnalyticAt ℝ D x := by
  let e := Module.finBasis ℝ E
  have h1 : D = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap (e.coord i)) (D y (e i)) := by
    funext y
    refine ContinuousLinearMap.ext fun q => ?_
    rw [_root_.sum_apply]
    conv_lhs => rw [← e.sum_repr q, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap (e.coord i))).analyticAt _).comp (hD (e i))

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: a finite sum `∑_a c_a D_a` of linear maps at a vector. -/
private theorem sum_smul_clm_apply_sr {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] (S : Finset ℤ) (c : ℤ → ℝ)
    (D : ℤ → E →L[ℝ] F) (q : E) : (∑ a ∈ S, c a • D a) q = ∑ a ∈ S, c a • D a q := by
  rw [_root_.sum_apply]
  rfl

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the lemma "Dimension" for linear maps that are analytic at every vector. -/
private theorem freeFamily_finrank_sr {X Y V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set X} {W : Set Y} {wf : ℝ → X → Y} (hfree : FreeFamily B W wf) (S : Finset ℤ)
    (Φ : ℤ → X × Y → V →ₗ[ℝ] E)
    (hΦ : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun x => Φ a x q) (B ×ˢ W)) (r : ℕ)
    (lam₁ : ℝ) (hlam₁ : 0 < lam₁)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ W : Set (X × Y)),
      LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p) : Submodule ℝ V) ≤ r)
    (S' : Finset ℤ) (g : ℤ → X × Y → ℝ) (hg : ∀ a ∈ S', AnalyticOnNhd ℝ (g a) (B ×ˢ W))
    (lam₂ : ℝ) (hlam₂ : 0 < lam₂) (p₂ : X × Y) (hp₂ : p₂ ∈ B ×ˢ W)
    (hg₂ : ∑ a ∈ S', lam₂ ^ a * g a p₂ ≠ 0) :
    ∃ᶠ lam : ℝ in atTop,
      Module.finrank ℝ (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)) :
          Submodule ℝ V) ≤ r ∧
      ∃ h ∈ B, ∑ a ∈ S', lam ^ a * g a (h, wf lam h) ≠ 0 := by
  have e : ∀ (lam : ℝ) (x : X × Y),
      (∑ a ∈ S, lam ^ a • LinearMap.toContinuousLinearMap (Φ a x)).toLinearMap
        = ∑ a ∈ S, lam ^ a • Φ a x := by
    intro lam x
    ext q
    refine (sum_smul_clm_apply_sr S (fun a => lam ^ a) _ q).trans ?_
    rw [LinearMap.sum_apply]
    rfl
  have h1 := hfree.exists_finrank_iInf_ker_le S
    (fun a x => LinearMap.toContinuousLinearMap (Φ a x))
    (fun a ha x hx => analyticAt_clm_of_apply_sr fun q => hΦ a ha q x hx) r lam₁ hlam₁
    ((congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
      (iInf_congr fun p : (B ×ˢ W : Set (X × Y)) =>
        congrArg LinearMap.ker (e lam₁ p))).trans_le hr)
    S' g hg lam₂ hlam₂ p₂ hp₂ hg₂
  refine h1.mono fun lam h2 => ⟨?_, h2.2⟩
  exact (congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
    (iInf_congr fun h : B => congrArg LinearMap.ker (e lam (h, wf lam h)))).symm.trans_le h2.1

omit [Fintype T] in
/-- Helper: `dJ` of a finite sum of directions. -/
private theorem dJ_sum_sr (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (S : Finset ℤ) (c : ℤ → ℝ) (η : ℤ → Params A dIn dOut)
    (u : ℤ → Matrix T d ℝ) :
    ∑ a ∈ S, c a • dJ_sr A θ j h (η a) (u a)
      = dJ_sr A θ j h (∑ a ∈ S, c a • η a) (∑ a ∈ S, c a • u a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (dJ_zero_sr A θ j h).symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, dJ_add_sr, dJ_smul_sr, ih]

/-- Helper: the `(Z, η)` with `η = 0` at `E` and at the blocks before `h_j`. -/
private def laterDir_sr (A : Arch T d L) (dIn dOut : Type*) [Fintype dIn] [Fintype dOut]
    (j : Fin (L + 1)) : Submodule ℝ (Matrix d d ℝ × Params A dIn dOut) where
  carrier := {p | p.2.E = 0 ∧ ∀ ℓ : Fin L, ℓ.castSucc < j → p.2.read ℓ = 0 ∧ p.2.write ℓ = 0}
  zero_mem' := ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  add_mem' := by
    rintro p q ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨?_, fun ℓ hℓ => ⟨?_, ?_⟩⟩
    · show p.2.E + q.2.E = 0
      rw [h1, h1', add_zero]
    · show p.2.read ℓ + q.2.read ℓ = 0
      rw [(h2 ℓ hℓ).1, (h2' ℓ hℓ).1, add_zero]
    · show p.2.write ℓ + q.2.write ℓ = 0
      rw [(h2 ℓ hℓ).2, (h2' ℓ hℓ).2, add_zero]
  smul_mem' := by
    rintro c p ⟨h1, h2⟩
    refine ⟨?_, fun ℓ hℓ => ⟨?_, ?_⟩⟩
    · show c • p.2.E = 0
      rw [h1, smul_zero]
    · show c • p.2.read ℓ = 0
      rw [(h2 ℓ hℓ).1, smul_zero]
    · show c • p.2.write ℓ = 0
      rw [(h2 ℓ hℓ).2, smul_zero]

/-- Helper: the coefficient of `λ^a` in the left side of the paper's identity before block `k`,
written with the free variables: `o` is the output of the block, `Dχ` the derivative of `N_ε` at
`h`, and `D` the coefficient of `λ^a` in the derivative of the block. -/
private noncomputable def coefLin_sr (A : Arch T d L) (θ : Params A dIn dOut) (k : Fin L)
    (h o : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ) (b b' : Bool)
    (D : (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ) :
    laterDir_sr A dIn dOut k.castSucc →ₗ[ℝ] Matrix T dOut ℝ where
  toFun p := dJ_sr A θ k.succ o (if b then p.1.2 else 0)
    (if b' then D (Dχ (h * p.1.1), p.1.2.read k, p.1.2.write k) else 0)
  map_add' p q := by
    have e : (Dχ (h * (p + q).1.1), (p + q).1.2.read k, (p + q).1.2.write k)
        = (Dχ (h * p.1.1), p.1.2.read k, p.1.2.write k)
          + (Dχ (h * q.1.1), q.1.2.read k, q.1.2.write k) := by
      refine Prod.ext ?_ rfl
      show Dχ (h * (p.1.1 + q.1.1)) = _
      rw [Matrix.mul_add, map_add]
      rfl
    rw [← dJ_add_sr, e, map_add]
    cases b <;> cases b' <;> simp
  map_smul' c p := by
    have e : (Dχ (h * (c • p).1.1), (c • p).1.2.read k, (c • p).1.2.write k)
        = c • (Dχ (h * p.1.1), p.1.2.read k, p.1.2.write k) := by
      refine Prod.ext ?_ rfl
      show Dχ (h * (c • p.1.1)) = _
      rw [Matrix.mul_smul, map_smul]
      rfl
    rw [RingHom.id_apply, ← dJ_smul_sr, e, map_smul]
    cases b <;> cases b' <;> simp

/-- Helper: `u ↦ 𝐃𝓑(o) (D (Dχ u, 0, 0))`, the map that is to be injective for goodness (G2). -/
private noncomputable def goodLin_sr (A : Arch T d L) (θ : Params A dIn dOut)
    (k : Fin L) (o : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ)
    (D : (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ :=
  kerLin_sr A θ k.succ o ∘ₗ D.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ Dχ.toLinearMap

/-- **Helper: the step,** with the data of the block as separate hypotheses. -/
private theorem step_core_sr {A : Arch T d L} {ε : ℝ} (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ}
    {r N : ℕ} (hr : Module.finrank ℝ (FlatAt A θ k.succ (rowsEq T v')) ≤ r)
    {O U : Set (Matrix T d ℝ)} (hO : ∀ h ∈ O, NonzeroFrom A θ k.succ h)
    (hUo : IsOpen U) (hUd : Dense U) (hU : ∀ h ∈ U, Function.Injective (kerLin_sr A θ k.succ h))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : d → ℝ} {B : Set (Matrix T d ℝ)}
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hvB : rowsEq T v ∈ B)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) {W : Set Y} (hWo : IsOpen W) (hWc : IsPreconnected W)
    {R : ℝ → Matrix d (A.r k) ℝ} {V : ℝ → Matrix (A.w k) d ℝ} {wf : ℝ → Matrix T d ℝ → Y}
    (hfree : FreeFamily B W wf) {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    (houta : AnalyticOnNhd ℝ out Set.univ) {S : Finset ℤ}
    {dot : ℤ → Matrix T d ℝ × Y →
      (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ}
    (hdota : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun p => dot a p q) Set.univ)
    (hout_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
      A.f k (rmsNorm ε h * R lam) * V lam = out (rmsNorm ε h, wf lam h))
    (hdot_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
      fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
          A.f k (q.1 * q.2.1) * q.2.2) (rmsNorm ε h, R lam, V lam)
        = ∑ a ∈ S, lam ^ a • dot a (rmsNorm ε h, wf lam h))
    (hout : ∀ h ∈ B, ∀ y ∈ W, out (rmsNorm ε h, y) ∈ O)
    (hopen : (interior {h' : Matrix T d ℝ |
      ∃ h ∈ B, ∃ y ∈ W, h' = out (rmsNorm ε h, y)}).Nonempty)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) {h₂ : Matrix T d ℝ} (hh₂ : h₂ ∈ B) {y₂ : Y} (hy₂ : y₂ ∈ W)
    (hinj : ∀ u : Matrix T d ℝ, (∑ a ∈ S, lam₂ ^ a • dot a (rmsNorm ε h₂, y₂))
      (fderiv ℝ (rmsNorm ε) h₂ u, 0, 0) = 0 → u = 0)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hcount : FreeCountRMS ε B W out (fun p q => (∑ a ∈ S, lam₁ ^ a • dot a p) q) O N) :
    ∃ (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ),
      GoodAt A false (θ.setBlock k R V) k.castSucc v (r + N) := by
  classical
  have hNa : AnalyticOnNhd ℝ (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) Set.univ :=
    analyticOnNhd_rmsNorm hε
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact hNa
  -- the maps of `x = (h, w)`: the arguments of `out`, `out` itself, the derivative of `N_ε`
  have hBW : IsOpen (B ×ˢ W) := hBo.prod hWo
  have hBWc : IsPreconnected (B ×ˢ W) := hBc.prod hWc
  have hNp : ∀ x, AnalyticAt ℝ (fun x : Matrix T d ℝ × Y => (rmsNorm ε x.1, x.2)) x :=
    fun x => by
      have hc := (hNa x.1 (Set.mem_univ _)).comp (analyticAt_fst (𝕜 := ℝ) (p := x))
      exact AnalyticAt.prod hc analyticAt_snd
  have hoa : ∀ x, AnalyticAt ℝ (fun x : Matrix T d ℝ × Y => out (rmsNorm ε x.1, x.2)) x :=
    fun x => (houta _ (Set.mem_univ _)).comp (hNp x)
  have hDN : ∀ {b : Matrix T d ℝ × Y → Matrix T d ℝ}, ∀ x, AnalyticAt ℝ b x →
      AnalyticAt ℝ (fun x : Matrix T d ℝ × Y => fderiv ℝ (rmsNorm ε) x.1 (b x)) x :=
    fun x hb => analyticAt_fderiv_apply_sr (hNa x.1 (Set.mem_univ _)) analyticAt_fst hb
  have hdq : ∀ a ∈ S, ∀ {q : Matrix T d ℝ × Y →
      Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ}, ∀ x, AnalyticAt ℝ q x →
      AnalyticAt ℝ (fun x => dot a (rmsNorm ε x.1, x.2) (q x)) x := fun a ha q x hq =>
    analyticAt_clm_apply_sr (fun q => hdota a ha q _ (Set.mem_univ _)) (hNp x) hq
  -- the coefficients `Φ_a` of the left side of the identity, on the directions of the later blocks
  let Φ : ℤ → Matrix T d ℝ × Y → laterDir_sr A dIn dOut k.castSucc →ₗ[ℝ] Matrix T dOut ℝ :=
    fun a x => coefLin_sr A θ k x.1 (out (rmsNorm ε x.1, x.2))
      (fderiv ℝ (rmsNorm ε) x.1) (decide (a = 0)) (decide (a ∈ S)) (dot a (rmsNorm ε x.1, x.2))
  have hΦ : ∀ a ∈ insert 0 S, ∀ p, AnalyticOnNhd ℝ (fun x => Φ a x p) (B ×ˢ W) :=
      fun a _ p x _ => by
    refine analyticAt_dJ_sr hχa hf θ k.succ (hoa x) analyticAt_const ?_
    by_cases ha : a ∈ S
    · simp only [ha, decide_true, ite_true]
      refine hdq a ha x (AnalyticAt.prod (hDN x ?_) analyticAt_const)
      exact analyticAt_matrix_mul_sr analyticAt_fst analyticAt_const
    · simp only [ha, decide_false, Bool.false_eq_true, ite_false]
      exact analyticAt_const
  -- their sum is the left side of the identity
  have hΦs : ∀ (lam : ℝ) (x : Matrix T d ℝ × Y) (p : laterDir_sr A dIn dOut k.castSucc),
      (∑ a ∈ insert 0 S, lam ^ a • Φ a x) p
        = dJ_sr A θ k.succ (out (rmsNorm ε x.1, x.2)) p.1.2
          ((∑ a ∈ S, lam ^ a • dot a (rmsNorm ε x.1, x.2))
            (fderiv ℝ (rmsNorm ε) x.1 (x.1 * p.1.1), p.1.2.read k, p.1.2.write k)) := by
    intro lam x p
    rw [LinearMap.sum_apply]
    refine (dJ_sum_sr A θ k.succ (out (rmsNorm ε x.1, x.2)) (insert 0 S) (fun a => lam ^ a)
      (fun a => if decide (a = 0) then p.1.2 else 0)
      (fun a => if decide (a ∈ S) then dot a (rmsNorm ε x.1, x.2)
        (fderiv ℝ (rmsNorm ε) x.1 (x.1 * p.1.1), p.1.2.read k, p.1.2.write k) else 0)).trans ?_
    congr 1
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self 0 S) fun a _ ha => by
        simp only [ha, decide_false, Bool.false_eq_true, ite_false, smul_zero]]
      simp only [decide_true, ite_true, zpow_zero, one_smul]
    · rw [sum_smul_clm_apply_sr]
      rw [← Finset.sum_subset (Finset.subset_insert 0 S) fun a _ ha => by
        simp only [ha, decide_false, Bool.false_eq_true, ite_false, smul_zero]]
      exact Finset.sum_congr rfl fun a ha => by simp only [ha, decide_true, ite_true]
  -- the common kernel with free variables
  have hker : Module.finrank ℝ (⨅ p : (B ×ˢ W : Set (Matrix T d ℝ × Y)),
      LinearMap.ker (∑ a ∈ insert 0 S, lam₁ ^ a • Φ a p) :
        Submodule ℝ (laterDir_sr A dIn dOut k.castSucc)) ≤ r + N := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine finrank_le_of_freeCount_sr hε hχa hf θ k hr hUo hUd hU hopen hcount _ ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p.2.1, p.2.2, fun h hh y hy => ?_⟩
    have e : (∑ a ∈ insert 0 S, lam₁ ^ a • Φ a (h, y)) p = 0 :=
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hp ⟨(h, y), hh, hy⟩)
    rw [hΦs] at e
    exact e
  -- goodness (G2) with free variables: `M(λ, x)` is injective at `λ₂` and some `x₄`
  let M : ℝ → Matrix T d ℝ × Y → Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ := fun lam x =>
    goodLin_sr A θ k (out (rmsNorm ε x.1, x.2)) (fderiv ℝ (rmsNorm ε) x.1)
      (∑ a ∈ S, lam ^ a • dot a (rmsNorm ε x.1, x.2))
  obtain ⟨x₄, hx₄, hM₄⟩ : ∃ x ∈ B ×ˢ W, Function.Injective (M lam₂ x) := by
    -- the derivative of the block is injective on an open set `V₂` that is dense in `B × W`
    have hx₂ : (h₂, y₂) ∈ B ×ˢ W := ⟨hh₂, hy₂⟩
    obtain ⟨V₂, -, -, hV₂D, hV₂, hmeet⟩ := exists_open_injective_sr hBW hBWc
      (J := fun x => (∑ a ∈ S, lam₂ ^ a • dot a (rmsNorm ε x.1, x.2)).toLinearMap ∘ₗ
        LinearMap.inl ℝ _ _ ∘ₗ (fderiv ℝ (rmsNorm ε) x.1).toLinearMap)
      (fun u x _ => by
        show AnalyticAt ℝ (fun x : Matrix T d ℝ × Y =>
          (∑ a ∈ S, lam₂ ^ a • dot a (rmsNorm ε x.1, x.2)) (fderiv ℝ (rmsNorm ε) x.1 u, 0, 0)) x
        simp only [sum_smul_clm_apply_sr]
        exact Finset.analyticAt_fun_sum _ fun a ha => analyticAt_const.fun_smul
          (hdq a ha x (AnalyticAt.prod (hDN x analyticAt_const) analyticAt_const)))
      hx₂ ((injective_iff_map_eq_zero _).2 fun u hu => hinj u hu)
    -- some output lies in `U`, and so do the outputs near it
    obtain ⟨h₃, hh₃, hU₃⟩ := hUd.inter_open_nonempty _ isOpen_interior hopen
    obtain ⟨h, hh, y, hy, rfl⟩ := interior_subset hh₃
    have hcont : Continuous fun x : Matrix T d ℝ × Y => out (rmsNorm ε x.1, x.2) :=
      continuous_iff_continuousAt.2 fun x => (hoa x).continuousAt
    obtain ⟨x, hx1, hx2⟩ := hmeet _ (hUo.preimage hcont) ⟨(h, y), hU₃, hh, hy⟩
    refine ⟨x, hV₂D hx2, ?_⟩
    exact (hU _ hx1).comp (hV₂ x hx2)
  -- with a left inverse `Q`, the determinant of `Q ∘ M(λ, x)`: the second expression
  obtain ⟨Q, hQ⟩ := (M lam₂ x₄).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hM₄)
  let b := Module.finBasis ℝ (Matrix T d ℝ)
  have hdetL : IsLaurent_sr (B ×ˢ W) fun lam x => (LinearMap.toMatrix b b (Q ∘ₗ M lam x)).det := by
    refine isLaurent_det_sr fun i j => ?_
    let l := LinearMap.toContinuousLinearMap (b.coord i ∘ₗ Q)
    refine ⟨S, fun a x => l (dJ_sr A θ k.succ (out (rmsNorm ε x.1, x.2)) 0
      (dot a (rmsNorm ε x.1, x.2) (fderiv ℝ (rmsNorm ε) x.1 (b j), 0, 0))), fun a ha x _ => ?_,
      fun lam _ x _ => ?_⟩
    · exact (l.analyticAt _).comp (analyticAt_dJ_sr hχa hf θ k.succ (hoa x) analyticAt_const
        (hdq a ha x (AnalyticAt.prod (hDN x analyticAt_const) analyticAt_const)))
    · beta_reduce
      rw [LinearMap.toMatrix_apply]
      show l (M lam x (b j)) = _
      have e1 : M lam x (b j) = ∑ a ∈ S, lam ^ a • dJ_sr A θ k.succ (out (rmsNorm ε x.1, x.2)) 0
          (dot a (rmsNorm ε x.1, x.2) (fderiv ℝ (rmsNorm ε) x.1 (b j), 0, 0)) := by
        have e2 := dJ_sum_sr A θ k.succ (out (rmsNorm ε x.1, x.2)) S (fun a => lam ^ a)
          (fun _ => 0) fun a => dot a (rmsNorm ε x.1, x.2) (fderiv ℝ (rmsNorm ε) x.1 (b j), 0, 0)
        simp only [smul_zero, Finset.sum_const_zero] at e2
        exact (congrArg (dJ_sr A θ k.succ (out (rmsNorm ε x.1, x.2)) 0)
          (sum_smul_clm_apply_sr S (fun a => lam ^ a) _ _)).trans e2.symm
      rw [e1, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨S', g, hg, eg⟩ := hdetL
  have hg₂ : ∑ a ∈ S', lam₂ ^ a * g a x₄ ≠ 0 := by
    rw [← eg lam₂ hlam₂ x₄ hx₄]
    beta_reduce
    rw [hQ, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  -- the lemma on the common kernel: one large `λ` for (G2) and (G3)
  have hfreq := freeFamily_finrank_sr hfree (insert 0 S) Φ hΦ (r + N) lam₁ hlam₁ hker S' g hg
    lam₂ hlam₂ x₄ hx₄ hg₂
  obtain ⟨lam, ⟨hfin, h₅, hh₅, hne₅⟩, eout, edot, hwf, hlam⟩ := (hfreq.and_eventually
    (hout_eq.and (hdot_eq.and (hfree.mem.and (eventually_gt_atTop 0))))).exists
  refine ⟨R lam, V lam, ?_⟩
  obtain ⟨eR, eV⟩ := setBlock_self_sr θ k (R lam) (V lam)
  -- the chain rule, with the free variables at `w_λ(h)`
  have hchain : ∀ h ∈ B, ∀ (η : Params A dIn dOut) (u : Matrix T d ℝ),
      dJ_sr A (θ.setBlock k (R lam) (V lam)) k.castSucc h η u
        = dJ_sr A θ k.succ (out (rmsNorm ε h, wf lam h)) η
          ((∑ a ∈ S, lam ^ a • dot a (rmsNorm ε h, wf lam h))
            (fderiv ℝ (rmsNorm ε) h u, η.read k, η.write k)) := by
    intro h hh η u
    have e1 := dJ_castSucc_sr hχa hf (θ.setBlock k (R lam) (V lam)) k h η u
    rw [eR, eV, hχ, eout h hh, edot h hh] at e1
    exact e1.trans (dJ_congr_sr hχa hf θ (θ.setBlock k (R lam) (V lam)) η η k.succ _ _
      (fun ℓ hℓ => ⟨(setBlock_read_of_ne_sr θ k _ _ (ne_of_succ_le_sr hℓ)).1, rfl⟩)
      (fun ℓ hℓ => ⟨(setBlock_read_of_ne_sr θ k _ _ (ne_of_succ_le_sr hℓ)).2, rfl⟩) rfl rfl)
  refine ⟨?_, fun hnot => ?_, ?_⟩
  · -- (G1)
    rw [nonzeroFrom_castSucc, eR, eV, hχ, eout _ hvB]
    exact ⟨hB0 _ hvB, (nonzeroFrom_congr_sr A θ _ k.succ _
      (fun ℓ hℓ => (setBlock_read_of_ne_sr θ k _ _ (ne_of_succ_le_sr hℓ)).1)
      (fun ℓ hℓ => (setBlock_read_of_ne_sr θ k _ _ (ne_of_succ_le_sr hℓ)).2)).2
      (hO _ (hout _ hvB _ (hwf _ hvB)))⟩
  · -- (G2): the derivative is injective at `h₅ ∈ B`, so on a dense set
    have hM₅ : Function.Injective (M lam (h₅, wf lam h₅)) := by
      have hdet : LinearMap.det (Q ∘ₗ M lam (h₅, wf lam h₅)) ≠ 0 := by
        rw [← LinearMap.det_toMatrix b]
        have e1 := eg lam hlam (h₅, wf lam h₅) ⟨hh₅, hwf h₅ hh₅⟩
        exact fun h0 => hne₅ (e1.symm.trans h0)
      have h1 := ((Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
      rw [LinearMap.coe_comp] at h1
      exact h1.of_comp
    have hg₅ : Function.Injective
        (kerLin_sr A (θ.setBlock k (R lam) (V lam)) k.castSucc h₅) := by
      have e1 : ∀ u, M lam (h₅, wf lam h₅) u
          = kerLin_sr A (θ.setBlock k (R lam) (V lam)) k.castSucc h₅ u := fun u =>
        (hchain h₅ hh₅ 0 u).symm
      intro u u' huu
      exact hM₅ (by rw [e1, e1]; exact huu)
    obtain ⟨U', -, hU'd, hU'⟩ := exists_dense_injective_sr hχa hf _ k.castSucc hg₅
    obtain ⟨o, ho, hoo, hvo⟩ := mem_nhds_iff.1 hnot
    obtain ⟨h, hh1, hh2⟩ := hU'd.inter_open_nonempty o hoo ⟨_, hvo⟩
    refine ho hh1 fun u hu => ?_
    rw [fderiv_suffix_eq_sr hχa hf] at hu
    have e0 : u = 0 := hU' h hh2 (Eq.trans hu (map_zero _).symm)
    rw [e0]
    exact fun t => ⟨0, (zero_smul ℝ (h t)).symm, fun _ => rfl⟩
  · -- (G3): a flat direction at `1 v` lies in the common kernel
    refine le_trans ?_ hfin
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono fun p hp => ?_
    refine ⟨⟨p, hp.1, hp.2.1⟩, (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_, rfl⟩
    exact (hΦs lam (h.1, wf lam h.1) ⟨p, hp.1, hp.2.1⟩).trans
      ((hchain h.1 h.2 p.2 (h.1 * p.1)).symm.trans (flatLHS_eq_zero_sr hχa hf _ hp h.1))

end Helpers

/-- **Lemma D.2 (i) for `ε > 0`:** a readout of rank `d` is good at the last hidden state, at every
row `v ≠ 0`, with the number `d (d - 1) / 2`. -/
theorem goodAt_last_rmsNorm [DecidableEq d] [Nonempty T] (A : Arch T d L) {ε : ℝ} (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (θ : Params A dIn dOut) (hD : θ.D.rank = Fintype.card d)
    (hd : 2 ≤ Fintype.card d) (v : d → ℝ) (hv : v ≠ 0) :
    GoodAt A false θ (Fin.last L) v (Fintype.card d * (Fintype.card d - 1) / 2) := by
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact analyticOnNhd_rmsNorm hε
  refine ⟨(nonzeroFrom_last A θ _).2 fun _ => hv, ?_, ?_⟩
  · -- (G2): `(𝐃N_ε(h) u) D = 0` gives `𝐃N_ε(h) u = 0`, so `u = 0`
    obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
    refine (Eventually.of_forall fun h u hu => ?_).frequently
    rw [fderiv_suffix_last_of_differentiable A θ
      (differentiableOn_univ.1 hχa.differentiableOn)] at hu
    have e := congrArg (· * R) hu
    simp only [Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.zero_mul] at e
    rw [hχ] at e
    have e0 : u = 0 := injective_fderiv_rmsNorm hε h (e.trans (map_zero _).symm)
    rw [e0]
    exact fun t => ⟨0, (zero_smul ℝ (h t)).symm, fun _ => rfl⟩
  · -- (G3): `Z` is antisymmetric, and `η_D = -Z D`
    have hclaim : ∀ p ∈ FlatAt A θ (Fin.last L) (rowsEq T v),
        p.1 ∈ antisymmetric d ∧ p.2.D = -(p.1 * θ.D) := fun p hp => by
      obtain ⟨X, hXL, hXa, -, hXD⟩ :=
        claimRMS_last A θ hε hχ hD p.1 p.2 (suffixFlat_last_sr hχa θ hp)
      rw [← hXL]
      exact ⟨hXa _ le_rfl, hXD⟩
    let l : FlatAt A θ (Fin.last L) (rowsEq T v) →ₗ[ℝ] antisymmetric d :=
      (LinearMap.fst ℝ _ _ ∘ₗ Submodule.subtype _).codRestrict _ fun p => (hclaim p.1 p.2).1
    rw [← finrank_antisymmetric]
    refine LinearMap.finrank_le_finrank_of_injective (f := l) ?_
    refine (injective_iff_map_eq_zero l).2 fun p hp => ?_
    have h1 : p.1.1 = 0 := congrArg Subtype.val hp
    refine Subtype.ext (Prod.ext h1 (Params.ext' p.2.1
      (fun ℓ => (p.2.2.1 ℓ (Fin.castSucc_lt_last ℓ)).1)
      (fun ℓ => (p.2.2.1 ℓ (Fin.castSucc_lt_last ℓ)).2) ?_))
    rw [(hclaim p.1 p.2).2, h1, Matrix.zero_mul, neg_zero]
    rfl

/-- **Lemma D.2 (ii) for `ε > 0`:** if some `θ` is good at `0` with the number `r`, then
`P ≤ fd + r` at almost every parameter. -/
theorem ae_finrank_le_funDim_of_goodAt_rmsNorm [DecidableEq d] [Nonempty T] (A : Arch T d L) {ε : ℝ}
    (hε : 0 < ε) (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn) (θ : Params A dIn dOut)
    (v : d → ℝ) (r : ℕ) (h : GoodAt A false θ 0 v r) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ' ∂μ, Module.finrank ℝ (Params A dIn dOut) ≤ funDim A 0 θ' + r := by
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact analyticOnNhd_rmsNorm hε
  -- `θ₀`: `θ` with an embedding of rank `d`; it is good as well
  obtain ⟨E, Mp, hMp⟩ := exists_embed_sr hdIn
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : Params A dIn dOut, θ₀ = { θ with E := E } := ⟨_, rfl⟩
  have hE : θ₀.E = E := by rw [hθ₀]
  have hg : GoodAt A false θ₀ 0 v r := goodAt_congr_E_sr hχa hf (fun ℓ => by rw [hθ₀])
    (fun ℓ => by rw [hθ₀]) (by rw [hθ₀]) h
  rw [← hE] at hMp
  have hle := finrank_flat_le_sr hχa hf hg hMp
  have hsum := funDim_add_finrank_flat (S := 0) θ₀ fun x =>
    (differentiable_eval (fun ℓ => differentiableOn_univ.1 (hf ℓ).differentiableOn)
      (differentiableOn_univ.1 hχa.differentiableOn) x).differentiableAt
  -- the outputs are analytic in the weights: `fd(θ₀) ≤ fd(θ')` at almost every parameter
  filter_upwards [ae_funDim_ge A 0 hf hχa μ θ₀] with θ' hθ'
  omega

/-- **The step for `ε > 0`,** for a block with `BlockDataRMS` for all neighbourhoods `O` of `1 v'`
and the number `N`: it can be given weights with which `θ` is good at the hidden state before the
block with the number `r + N`, at some row. -/
theorem GoodAt.exists_setBlock_rmsNorm [DecidableEq d] [Nonempty T] {A : Arch T d L} {ε : ℝ}
    (hε : 0 < ε) (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hd : 2 ≤ Fintype.card d) {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ} {r N : ℕ}
    (h : GoodAt A false θ k.succ v' r)
    (hdata : ∀ O ∈ 𝓝 (rowsEq T v'), Nonempty (BlockDataRMS A k ε N O)) :
    ∃ (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) (v : d → ℝ),
      GoodAt A false (θ.setBlock k R V) k.castSucc v (r + N) := by
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact analyticOnNhd_rmsNorm hε
  -- the derivative after the block is injective on an open dense set, by (G2)
  obtain ⟨h₁, hh₁⟩ := exists_injective_of_goodAt_sr hχa hf h
  obtain ⟨U, hUo, hUd, hU⟩ := exists_dense_injective_sr hχa hf θ k.succ hh₁
  -- the data of the block, with outputs near `1 v'`, where (G1) holds after the block
  obtain ⟨D⟩ := hdata _ ((isOpen_nonzeroFrom_sr hχa hf θ k.succ).mem_nhds h.nonzero)
  let _ := D.normedY
  let _ := D.spaceY
  obtain ⟨lam₂, hlam₂, h₂, hh₂, y₂, hy₂, hinj⟩ := D.injective
  obtain ⟨lam₁, hlam₁, hcount⟩ := D.count
  obtain ⟨R, V, hg⟩ := step_core_sr hε hχ hf h.finrank_le (fun h hh => hh) hUo hUd hU D.isOpen_B
    D.isPreconnected_B D.mem_B D.ne_zero_B D.isOpen_W D.isPreconnected_W D.isFree D.analytic_out
    D.analytic_dot D.out_eq D.dot_eq D.out_mem D.out_open hlam₂ hh₂ hy₂ hinj hlam₁ hcount
  exact ⟨R, V, D.v, hg⟩

end Skips
