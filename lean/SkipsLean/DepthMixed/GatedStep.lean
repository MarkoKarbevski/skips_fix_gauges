import SkipsLean.DepthMixed.BlockStep
import SkipsLean.Depth.GeluGatedExplicit
import SkipsLean.Depth.ThetaDagger

/-!
# A SwiGLU or GeGLU block has a step, whatever the later blocks are

Lemma D.12 of the dimension paper for gated blocks, case (+), at the weights of Lemma D.13. Its proof
uses of the later network only that it is real-analytic, that it starts with RMSNorm, and that its
derivative is injective at a dense set of hidden states.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

section Ray

variable {q : Type*} [Fintype q] {σ σ' : ℝ → ℝ} {p : ℕ} {ε : ℝ}

/-! ### One gated block, in the names of its hidden units

`q` is the type of the hidden units of the block, `Rd` its read (gate columns `Sum.inl j`, value
columns `Sum.inr j`), `V` its write; `Rη`, `Vη` are the components of `η` at them, and `k` is the
hidden state after the block. The network after the block is `suffix A 0 θ k`, for any `A`.

The proof is that of `Depth/RayGatedPlus.lean` (from (28) to (38)) and of `Depth/StepsPlus.lean`
(steps 1 to 3); the helpers with the suffix `GS` are copies of the private ones there. The block has
to satisfy `GoodBlock`: on the cone the frozen block must not vanish, but there is no cone after
the block. At the end come block `k` of `A` in these names (`blockLoc_eq_zeroGS`) and the weights
`θ†` of a network of one block. -/

/-- `writeLHS` with the write `V` and its direction `Vη` as arguments. -/
private noncomputable def locLHS (A : Arch T d L) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) (V Vη : Matrix q d ℝ) (v vdot : Matrix T q ℝ) : Matrix T dOut ℝ :=
  fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') (v * V) (vdot * V + v * Vη)
    + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' k (v * V)) θ η

/-- `𝓛(w̃, w̃'; n)` of equation (27), as `blockLHSGated`, for any later network. -/
private noncomputable def blockLoc {A : Arch T d L} (θ : Params A dIn dOut) (k : Fin (L + 1))
    (η : Params A dIn dOut) (V Vη : Matrix q d ℝ) (w w' : Matrix T q ℝ)
    (z zdot : Matrix T (q ⊕ q) ℝ) : Matrix T dOut ℝ :=
  locLHS A θ k η V Vη (Matrix.of fun t j => w t j * z t (Sum.inr j))
    (Matrix.of fun t j =>
      w' t j * zdot t (Sum.inl j) * z t (Sum.inr j) + w t j * zdot t (Sum.inr j))

/-- The block with its gates frozen on the active set `B`:
`g°(n) = ∑_{j ∈ B} (n c_j) (n e_j) a_j`. -/
private def locFrozen (Rd : Matrix d (q ⊕ q) ℝ) (V : Matrix q d ℝ) (B : Finset q) (n : d → ℝ) :
    d → ℝ :=
  ∑ j ∈ B, ((n ⬝ᵥ Rdᵀ (Sum.inl j)) * (n ⬝ᵥ Rdᵀ (Sum.inr j))) • V j

/-- **The conditions on the weights of the block:** those of `GoodForConesGated` for one block,
with "the frozen block has no zero value on the cone" in the place of "the frozen block maps the
cone into the next cone". -/
private structure GoodBlock (C : Set (d → ℝ)) (Act : Finset q) (Rd : Matrix d (q ⊕ q) ℝ)
    (V : Matrix q d ℝ) : Prop where
  cone : IsOpenConvexCone C
  rank_write : V.rank = Fintype.card d
  gate_pos : ∀ n ∈ C, ∀ j ∈ Act, 0 < n ⬝ᵥ Rdᵀ (Sum.inl j)
  gate_neg : ∀ n ∈ C, ∀ j ∉ Act, n ⬝ᵥ Rdᵀ (Sum.inl j) < 0
  frozen_ne : ∀ n ∈ C, locFrozen Rd V Act n ≠ 0
  frozen_deriv : ∃ n : d → ℝ, Function.Injective (fderiv ℝ (locFrozen Rd V Act) n)
  write_ne_zero : ∀ j : q, V j ≠ 0
  value_ne_zero : ∀ j : q, Rdᵀ (Sum.inr j) ≠ 0

/-! ### Generic helpers: partial derivatives of analytic maps -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the derivative of a partial map in the second variable is the derivative of the joint
map along `(0, v)`. -/
private theorem fderiv_partial_sndGS {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E₁ × E₂ → G} {x : E₁} {y : E₂} (hf : DifferentiableAt ℝ f (x, y))
    (v : E₂) : fderiv ℝ (fun y' => f (x, y')) y v = fderiv ℝ f (x, y) (0, v) := by
  have h : HasFDerivAt (fun y' => f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) y :=
    hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  rw [h.fderiv]
  rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a partial derivative of a map that is analytic at a point, taken at analytic points
along analytic directions, is analytic. -/
private theorem analyticAt_fderiv_partialGS {X E₁ E₂ G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : E₁ × E₂ → G} {a : X → E₁} {b c : X → E₂} {x₀ : X}
    (hf : AnalyticAt ℝ f (a x₀, b x₀)) (ha : AnalyticAt ℝ a x₀) (hb : AnalyticAt ℝ b x₀)
    (hc : AnalyticAt ℝ c x₀) :
    AnalyticAt ℝ (fun x => fderiv ℝ (fun y => f (a x, y)) (b x) (c x)) x₀ := by
  have hab : AnalyticAt ℝ (fun x => (a x, b x)) x₀ := ha.prod hb
  -- the derivative of the joint map, at `(a x, b x)` and along `(0, c x)`
  have hJ : AnalyticAt ℝ (fun x => fderiv ℝ f (a x, b x)) x₀ := hf.fderiv.comp_of_eq hab rfl
  have hv : AnalyticAt ℝ (fun x => ((0 : E₁), c x)) x₀ := analyticAt_const.prod hc
  have happ : AnalyticAt ℝ (fun x => fderiv ℝ f (a x, b x) (0, c x)) x₀ :=
    ((ContinuousLinearMap.id ℝ (E₁ × E₂ →L[ℝ] G)).analyticAt_bilinear _).comp₂ hJ hv
  -- near `x₀`, `f` is differentiable at `(a x, b x)`, where the two derivatives agree
  refine happ.congr ?_
  have hev : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℝ f (a x, b x) :=
    hab.continuousAt.tendsto.eventually hf.eventually_analyticAt
  filter_upwards [hev] with x hx
  exact (fderiv_partial_sndGS hx.differentiableAt (c x)).symm

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two matrix-valued maps that are analytic at a point is analytic there. -/
private theorem analyticAt_matMulGS {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n q : Type*} [Fintype m] [Fintype n] [Fintype q]
    {f : X → Matrix m n ℝ} {g : X → Matrix n q ℝ} {x : X}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n q ℝ →ₗ[ℝ] Matrix m q ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n q ℝ →L[ℝ] Matrix m q ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n q ℝ →ₗ[ℝ] Matrix m q ℝ) ≃ₗ[ℝ] (Matrix n q ℝ →L[ℝ] Matrix m q ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f x, g x)).comp₂ hf hg

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: an entry of an analytic matrix-valued map is analytic. -/
private theorem analyticAt_entryGS {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n : Type*} [Fintype m] [Fintype n] {f : X → Matrix m n ℝ} {x : X}
    (hf : AnalyticAt ℝ f x) (i : m) (j : n) : AnalyticAt ℝ (fun y => f y i j) x :=
  (analyticOnNhd_matrix_entry i j (f x) (Set.mem_univ _)).comp_of_eq hf rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a matrix whose entries are analytic is analytic. -/
private theorem analyticAt_matrixOfGS {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n : Type*} [Fintype m] [Fintype n] {f : X → m → n → ℝ} {x : X}
    (hf : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x) :
    AnalyticAt ℝ (fun y => (Matrix.of (f y) : Matrix m n ℝ)) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => hf i j

/-! ### The rest of the network on a ray: analyticity of its derivatives -/

/-- Helper: `x ↦ 𝐃_h Φ(a x, b x)(c x)`, the derivative of `h ↦ 𝓑^♯(N_{ε s^{2m}}(h))` at `s = a x`,
is analytic at `x₀` if `a`, `b`, `c` are and no row of `b x₀` vanishes (Lemma D.10). -/
private theorem analyticAt_fderiv_scaledSuffixGS (A : Arch T d L) (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (m : ℕ)
    (θ : Params A dIn dOut) (k : Fin (L + 1)) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a : X → ℝ} {b c : X → Matrix T d ℝ} {x₀ : X} (ha : AnalyticAt ℝ a x₀)
    (hb : AnalyticAt ℝ b x₀) (hc : AnalyticAt ℝ c x₀) (hb₀ : ∀ τ, b x₀ τ ≠ 0) :
    AnalyticAt ℝ (fun x => fderiv ℝ (fun h' : Matrix T d ℝ => scaledSuffix A ε m θ k (a x, h'))
      (b x) (c x)) x₀ := by
  have hF : AnalyticAt ℝ (fun z : ℝ × Matrix T d ℝ => scaledSuffix A ε m θ k z) (a x₀, b x₀) := by
    have h1 := analyticAt_scaledSuffix A hε hχ hf m θ k (a x₀) (b x₀) hb₀
    have h2 : AnalyticAt ℝ (fun z : ℝ × Matrix T d ℝ =>
        ((θ, z) : Params A dIn dOut × ℝ × Matrix T d ℝ))
        (a x₀, b x₀) := analyticAt_const.prod analyticAt_id
    have hc := h1.comp h2
    exact hc
  exact analyticAt_fderiv_partialGS (f := fun z : ℝ × Matrix T d ℝ => scaledSuffix A ε m θ k z)
    hF ha hb hc

/-- Helper: `x ↦ 𝐃_θ Φ(a x, b x) η`, the derivative in the weights, is analytic at `x₀` if `a`, `b`
are and no row of `b x₀` vanishes (Lemma D.10). -/
private theorem analyticAt_fderiv_params_scaledSuffixGS (A : Arch T d L) (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (m : ℕ)
    (θ η : Params A dIn dOut) (k : Fin (L + 1)) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a : X → ℝ} {b : X → Matrix T d ℝ} {x₀ : X} (ha : AnalyticAt ℝ a x₀)
    (hb : AnalyticAt ℝ b x₀) (hb₀ : ∀ τ, b x₀ τ ≠ 0) :
    AnalyticAt ℝ (fun x => fderiv ℝ (fun θ' : Params A dIn dOut => scaledSuffix A ε m θ' k
      (a x, b x)) θ η) x₀ := by
  have hF : AnalyticAt ℝ (fun z : (ℝ × Matrix T d ℝ) × Params A dIn dOut =>
      scaledSuffix A ε m z.2 k z.1) ((a x₀, b x₀), θ) := by
    have h1 := analyticAt_scaledSuffix A hε hχ hf m θ k (a x₀) (b x₀) hb₀
    have h2 : AnalyticAt ℝ (fun z : (ℝ × Matrix T d ℝ) × Params A dIn dOut =>
        ((z.2, z.1) : Params A dIn dOut × ℝ × Matrix T d ℝ)) ((a x₀, b x₀), θ) :=
      analyticAt_snd.prod analyticAt_fst
    have hc := h1.comp_of_eq h2 rfl
    exact hc
  exact analyticAt_fderiv_partialGS
    (f := fun z : (ℝ × Matrix T d ℝ) × Params A dIn dOut => scaledSuffix A ε m z.2 k z.1)
    (a := fun x => (a x, b x)) (b := fun _ => θ) (c := fun _ => η) hF (ha.prod hb)
    analyticAt_const analyticAt_const

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: an analytic family of continuous linear maps, applied to an analytic family of vectors,
is analytic (as in `Depth/StepTanhRMS.lean`, at one point). -/
private theorem analyticAt_clm_applyGS {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : X → E →L[ℝ] F} {v : X → E} {x : X} (hJ : AnalyticAt ℝ J x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun x => J x (v x)) x :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (J x, v x)).comp₂ hJ hv

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: for `Φ` differentiable at `(x, y)`, the derivatives of its two partial maps, along `b`
and `a`, add up to its derivative along `(a, b)` (as in `Depth/BlockIdentityGated.lean`). -/
private theorem fderiv_partial_addGS {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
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

/-- Helper: for an analytic normalization and analytic blocks, the left side `locLHS` of the
identity for one block is analytic in the outputs `v` of the hidden units and their derivative
`vdot`. -/
private theorem analyticAt_locLHSGS (A : Arch T d L) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v vdot : X → Matrix T q ℝ}
    {x₀ : X} (hv : AnalyticAt ℝ v x₀) (hvd : AnalyticAt ℝ vdot x₀) :
    AnalyticAt ℝ (fun x => locLHS A θ k η V Vη (v x) (vdot x)) x₀ := by
  have hΦ := analyticOnNhd_suffix_prod_of_analytic A (dIn := dIn) (dOut := dOut) hχ hf k
  -- `locLHS` is the derivative of `(θ', h') ↦ 𝓑(h')` at `(θ, v V)` along `(η, vdot V + v η_V)`
  have heq : (fun x => locLHS A θ k η V Vη (v x) (vdot x)) = fun x => fderiv ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k p.2) (θ, v x * V)
      (η, vdot x * V + v x * Vη) := by
    funext x
    exact fderiv_partial_addGS (Φ := fun θ' h' => suffix A 0 θ' k h')
      (hΦ _ (Set.mem_univ _)).differentiableAt η _
  rw [heq]
  have hp : AnalyticAt ℝ (fun x => ((θ, v x * V) : Params A dIn dOut × Matrix T d ℝ)) x₀ :=
    analyticAt_const.prod (analyticAt_matMulGS hv analyticAt_const)
  have hJ := (hΦ.fderiv _ (Set.mem_univ _)).comp_of_eq hp rfl
  have hd : AnalyticAt ℝ (fun x => ((η, vdot x * V + v x * Vη) :
      Params A dIn dOut × Matrix T d ℝ)) x₀ :=
    analyticAt_const.prod ((analyticAt_matMulGS hvd analyticAt_const).fun_add
      (analyticAt_matMulGS hv analyticAt_const))
  have hc := analyticAt_clm_applyGS hJ hd
  exact hc

/-! ### The left side of the identity on a ray, in the variable `s = 1/t` -/

/-- **The scaled left side** `Ψ(s, v, R) = 𝐃_hΦ(s, v V)(R V + s² v η_V) + s² 𝐃_θΦ(s, v V) η` with
`Φ(s, h) = 𝓑^♯(N_{ε s⁴}(h))`: for `t > 0`, `𝓛(t² v, t⁴ R) = t² Ψ(1/t, v, R)`. -/
private noncomputable def scaledLHS (A : Arch T d L) (ε : ℝ) (θ η : Params A dIn dOut)
    (k : Fin (L + 1)) (V Vη : Matrix q d ℝ)
    (S : ℝ) (v R : Matrix T q ℝ) : Matrix T dOut ℝ :=
  fderiv ℝ (fun h' : Matrix T d ℝ => scaledSuffix A ε 2 θ k (S, h')) (v * V)
      (R * V + S ^ 2 • (v * Vη))
    + S ^ 2 • fderiv ℝ (fun θ' : Params A dIn dOut => scaledSuffix A ε 2 θ' k
        (S, v * V)) θ η

/-- Helper: **the scaling of the left side on a ray** (Lemma D.10 with `t²` in the place of `t`):
`𝓛(t² v, t⁴ R) = t² Ψ(1/t, v, R)` for `t > 0`. -/
private theorem locLHS_pow_smulGS (A : Arch T d L) (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ) {t : ℝ}
    (ht : 0 < t) (v R : Matrix T q ℝ) :
    locLHS A θ k η V Vη (t ^ 2 • v) (t ^ 4 • R) = t ^ 2 • scaledLHS A ε θ η k V Vη (1 / t) v R := by
  unfold locLHS scaledLHS
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    fderiv_suffix_pow_smul A hε hχ hf θ k ht 2, fderiv_params_suffix_pow_smul A hχ θ η k ht 2]
  have ht' := ht.ne'
  have h1 : (1 / t) ^ 2 * t ^ 4 = t ^ 2 := by field_simp
  have h2 : (1 / t) ^ 2 * t ^ 2 = 1 := by field_simp
  have h3 : t ^ 2 * (1 / t) ^ 2 = 1 := by field_simp
  rw [map_add, map_smul, map_smul, map_add, map_smul, smul_add, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, smul_smul, h1, h2, h3, one_smul, one_smul]

omit [Fintype T] [DecidableEq d] in
/-- Helper: `Ψ` is affine in `R`. -/
private theorem scaledLHS_addGS (A : Arch T d L) (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ) (S : ℝ) (v R R' : Matrix T q ℝ) :
    scaledLHS A ε θ η k V Vη S v (R + R') = scaledLHS A ε θ η k V Vη S v R
      + fderiv ℝ (fun h' : Matrix T d ℝ => scaledSuffix A ε 2 θ k (S, h')) (v * V)
          (R' * V) := by
  unfold scaledLHS
  rw [Matrix.add_mul, add_right_comm, map_add]
  abel

/-- Helper: `Ψ` is even in `s`. -/
private theorem scaledLHS_negGS (A : Arch T d L) (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ) (S : ℝ) (v R : Matrix T q ℝ) :
    scaledLHS A ε θ η k V Vη (-S) v R = scaledLHS A ε θ η k V Vη S v R := by
  unfold scaledLHS
  have h1 : (fun h' : Matrix T d ℝ => scaledSuffix A ε 2 θ k (-S, h'))
      = fun h' => scaledSuffix A ε 2 θ k (S, h') :=
    funext fun h' => scaledSuffix_neg A 2 θ k S h'
  have h2 : (fun θ' : Params A dIn dOut => scaledSuffix A ε 2 θ' k (-S, v * V))
      = fun θ' => scaledSuffix A ε 2 θ' k (S, v * V) :=
    funext fun θ' => scaledSuffix_neg A 2 θ' k S _
  rw [h1, h2, neg_sq]

/-- Helper: `Ψ` at analytic arguments is analytic, where no row of `v V` vanishes (Lemma D.10). -/
private theorem analyticAt_scaledLHSGS (A : Arch T d L) (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → ℝ}
    {b c : X → Matrix T q ℝ} {x₀ : X} (ha : AnalyticAt ℝ a x₀) (hb : AnalyticAt ℝ b x₀)
    (hc : AnalyticAt ℝ c x₀) (hb₀ : ∀ τ, (b x₀ * V) τ ≠ 0) :
    AnalyticAt ℝ (fun x => scaledLHS A ε θ η k V Vη (a x) (b x) (c x)) x₀ := by
  have hbV : AnalyticAt ℝ (fun x => b x * V) x₀ := analyticAt_matMulGS hb analyticAt_const
  have hdir : AnalyticAt ℝ (fun x => c x * V + a x ^ 2 • (b x * Vη)) x₀ :=
    (analyticAt_matMulGS hc analyticAt_const).fun_add
      ((ha.fun_pow 2).fun_smul (analyticAt_matMulGS hb analyticAt_const))
  have h1 := analyticAt_fderiv_scaledSuffixGS A hε hχ hf 2 θ k ha hbV hdir hb₀
  have h2 := analyticAt_fderiv_params_scaledSuffixGS A hε hχ hf 2 θ η k ha hbV hb₀
  have h3 := h1.fun_add ((ha.fun_pow 2).fun_smul h2)
  exact h3

/-! ### Gated blocks on a ray -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper, equation (24) on a ray: with `u = |g| > 0`, `σ(t g) = t W° − δ(t u)` and
`σ'(t g) = 1_A − s δ'(t u)`, where `W° = g`, `1_A = 1`, `s = 1` if `g > 0` and `W° = 0`, `1_A = 0`,
`s = −1` if `g < 0`. -/
private theorem gate_on_rayGS (hg : GateFar σ σ' p) {g : ℝ} (hg0 : g ≠ 0) (t : ℝ) :
    σ (t * g) = t * (if 0 < g then g else 0) - (t * |g| - σ (t * |g|)) ∧
      σ' (t * g) = (if 0 < g then 1 else 0) - (if 0 < g then 1 else -1) * (1 - σ' (t * |g|)) := by
  by_cases hpos : 0 < g
  · rw [abs_of_pos hpos]
    simp only [hpos, ↓reduceIte]
    constructor <;> ring
  · have hneg : g < 0 := lt_of_le_of_ne (not_lt.1 hpos) hg0
    rw [abs_of_neg hneg]
    simp only [hpos, ↓reduceIte]
    have e : t * g = -(t * -g) := by ring
    obtain ⟨h1, h2⟩ := hg.neg (t * -g)
    rw [e, h1, h2]
    constructor <;> ring

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper, equation (25) on a ray: for `t ≥ 1` and `t u ≥ 2`, the small term `ζ = δ(t u)/t` lies
between `e^{−r t^p}` divided and multiplied by `A t²`, and `|ν| = |t δ'(t u)/δ(t u)| ≤ A t²`, with
`r = u^p/p` and `A = 6 + 4 U` for any `U ≥ u`. -/
private theorem ray_boundsGS (hg : GateFar σ σ' p) {u U t : ℝ} (hu : 0 < u) (huU : u ≤ U)
    (ht1 : 1 ≤ t) (ht : 2 / u ≤ t) :
    Real.exp (-(u ^ p / p * t ^ p)) ≤ (6 + 4 * U) * t ^ 2 * ((t * u - σ (t * u)) / t) ∧
      |(t * u - σ (t * u)) / t| ≤ (6 + 4 * U) * t ^ 2 * Real.exp (-(u ^ p / p * t ^ p)) ∧
      |t * (1 - σ' (t * u)) / (t * u - σ (t * u))| ≤ (6 + 4 * U) * t ^ 2 ∧
      0 < t * u - σ (t * u) := by
  have ht0 : 0 < t := by linarith
  have hy : 2 ≤ t * u := by rwa [div_le_iff₀ hu] at ht
  obtain ⟨hlo, hup, hd'⟩ := hg.gap (t * u) hy
  have hE : (t * u) ^ p / (p : ℝ) = u ^ p / p * t ^ p := by rw [mul_pow]; ring
  rw [hE] at hlo hup
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-(u ^ p / p * t ^ p)) := ⟨_, rfl⟩
  rw [← hEdef] at hlo hup ⊢
  have hEpos : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = t * u - σ (t * u) := ⟨_, rfl⟩
  rw [← hδdef] at hlo hup hd' ⊢
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hlo
  have hU : 0 ≤ U := le_trans hu.le huU
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have ht21 : 1 ≤ t ^ 2 := by nlinarith
  have hζ0 : 0 ≤ δ / t := div_nonneg hδ.le ht0.le
  refine ⟨?_, ?_, ?_, hδ⟩
  · -- `E ≤ 6 δ = 6 t (δ/t) ≤ (6 + 4U) t² (δ/t)`
    have e2 : 6 * δ = 6 * t * (δ / t) := by field_simp
    have e3 : 6 * t ≤ (6 + 4 * U) * t ^ 2 := by nlinarith
    calc E ≤ 6 * t * (δ / t) := by linarith
      _ ≤ (6 + 4 * U) * t ^ 2 * (δ / t) := mul_le_mul_of_nonneg_right e3 hζ0
  · -- `δ/t ≤ u E ≤ (6 + 4U) t² E`
    rw [abs_of_nonneg hζ0, div_le_iff₀ ht0]
    have e3 : u * t ≤ (6 + 4 * U) * t ^ 2 * t := by
      have h1 : u ≤ 6 + 4 * U := by linarith
      have h2 : t ≤ t ^ 2 * t := by nlinarith
      calc u * t ≤ (6 + 4 * U) * t := mul_le_mul_of_nonneg_right h1 ht0.le
        _ ≤ (6 + 4 * U) * (t ^ 2 * t) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (6 + 4 * U) * t ^ 2 * t := by ring
    calc δ ≤ t * u * E := hup
      _ = u * t * E := by ring
      _ ≤ (6 + 4 * U) * t ^ 2 * t * E := mul_le_mul_of_nonneg_right e3 hEpos.le
      _ = (6 + 4 * U) * t ^ 2 * E * t := by ring
  · -- `t |δ'|/δ ≤ 4 u t² ≤ (6 + 4U) t²`
    rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos hδ, div_le_iff₀ hδ]
    have e3 : t * (4 * (t * u) * δ) ≤ (6 + 4 * U) * t ^ 2 * δ := by
      have : 4 * u ≤ 6 + 4 * U := by linarith
      have h' : t * (4 * (t * u) * δ) = (4 * u) * t ^ 2 * δ := by ring
      rw [h']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hδ.le
    calc t * |1 - σ' (t * u)| ≤ t * (4 * (t * u) * δ) := mul_le_mul_of_nonneg_left hd' ht0.le
      _ ≤ (6 + 4 * U) * t ^ 2 * δ := e3

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `M V = ∑_{i j} M_{i j} (E_{i j} V)`, with the matrix units `E_{i j}`. -/
private theorem mul_eq_sum_singleGS {m n q : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) (V : Matrix n q ℝ) :
    M * V = ∑ i, ∑ j, M i j • (Matrix.single i j (1 : ℝ) * V) := by
  have h : M * V = (∑ i, ∑ j, Matrix.single i j (M i j)) * V := by
    rw [← Matrix.matrix_eq_sum_single M]
  rw [h, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.smul_mul, Matrix.smul_single, smul_eq_mul, mul_one]

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: if `a + s² b = 0` for all `s ≠ 0` near `0`, then `a = 0` and `b = 0`. -/
private theorem eq_zero_of_eventually_add_sq_mulGS {a b : ℝ}
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℝ), a + s ^ 2 * b = 0) : a = 0 ∧ b = 0 := by
  have hc : Continuous fun s : ℝ => a + s ^ 2 * b := by fun_prop
  have h1 : Tendsto (fun s : ℝ => a + s ^ 2 * b) (𝓝[≠] 0) (𝓝 (a + 0 ^ 2 * b)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => a + s ^ 2 * b) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun s hs => hs.symm)
  have ha : a = 0 := by
    have := tendsto_nhds_unique h1 h2
    simpa using this
  obtain ⟨s, hs, hs0⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨ha, ?_⟩
  rw [ha, zero_add] at hs
  exact (mul_eq_zero.1 hs).resolve_left (pow_ne_zero 2 (Set.mem_compl_singleton_iff.1 hs0))

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (the end of the step "one small factor"): if `β` is analytic on `ℝ` with `β(1) ≠ 0`, and
`c (a + s² b) β(s) = 0` for all `s` near `0`, with `c ≠ 0`, then `a = 0` and `b = 0`: `β` vanishes
only at isolated points. -/
private theorem coeff_eq_zero_of_smulGS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ → E} (hβ : AnalyticOnNhd ℝ β Set.univ) (hβ1 : β 1 ≠ 0) {c a b : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), (c * (a + s ^ 2 * b)) • β s = 0) : a = 0 ∧ b = 0 := by
  refine eq_zero_of_eventually_add_sq_mulGS ?_
  -- `β` does not vanish near `0`, except perhaps at `0` (identity theorem on `ℝ`)
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), β s ≠ 0 := by
    rcases (hβ 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      exact hβ1 (hβ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) h0 (Set.mem_univ 1))
    · exact h0
  filter_upwards [hne, nhdsWithin_le_nhds h] with s hs1 hs2
  rcases smul_eq_zero.1 hs2 with h3 | h3
  · exact (mul_eq_zero.1 h3).resolve_left hc
  · exact absurd h3 hs1

omit [Fintype T] [DecidableEq d] in
/-- Helper, equation (26) in the case (+) on a ray: what the hidden units read changes along the
ray `n = t Ξ` as `ż(t Ξ) = t P₁ + t³ P₃`, with `P₁ = Ξ Z W + Ξ η_W` and `P₃` with the rows
`−(⟨(Ξ Z)_τ, Ξ_τ⟩ / d) (Ξ W)_τ`. -/
private theorem ray_formulaGS (Z : Matrix d d ℝ) (Ξ : Matrix T d ℝ) {r : Type*} [Fintype r]
    (W Wη : Matrix d r ℝ) (t : ℝ) :
    tangentRMS Z (t • Ξ) * W + (t • Ξ) * Wη = t • (Ξ * Z * W + Ξ * Wη)
      + t ^ 3 • (Matrix.of fun τ c =>
          -((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) * (Ξ * W) τ c) := by
  have hrow : ∀ (c : ℝ) (N : Matrix T d ℝ) (τ : T), (c • N) τ = c • N τ := fun _ _ _ => rfl
  have hT : tangentRMS Z (t • Ξ) = t • (Ξ * Z) - t ^ 3 • Matrix.of fun τ =>
      ((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) • Ξ τ := by
    ext τ i
    simp only [tangentRMS, Matrix.smul_mul, hrow, smul_dotProduct, dotProduct_smul,
      Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hNW : (Matrix.of fun τ => ((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) • Ξ τ) * W
      = Matrix.of fun τ c => ((Ξ * Z) τ ⬝ᵥ Ξ τ / (Fintype.card d : ℝ)) * (Ξ * W) τ c := by
    ext τ c
    simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
  rw [hT, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hNW, Matrix.smul_mul]
  ext τ c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.mul_assoc]
  ring


/-- The outputs of the hidden units on a ray, divided by `t²`: `v₁(y) = (W° − y) ⊙ ι`, where `M`
holds the gates (`Sum.inl`) and the values `ι` (`Sum.inr`) of `Ξ W`, and `W°` is the gate where it
is positive and `0` otherwise. -/
private noncomputable def rayV {q : Type*} (M : Matrix T (q ⊕ q) ℝ) (y : Matrix T q ℝ) :
    Matrix T q ℝ :=
  Matrix.of fun τ j =>
    ((if 0 < M τ (Sum.inl j) then M τ (Sum.inl j) else 0) - y τ j) * M τ (Sum.inr j)

/-- Their derivative divided by `t⁴`, without the small terms of the gate derivatives:
`R(s, y) = 1_A ⊙ (P₃^g + s² P₁^g) ⊙ ι + (W° − y) ⊙ (P₃^v + s² P₁^v)`. -/
private noncomputable def rayR {q : Type*} (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (S : ℝ)
    (y : Matrix T q ℝ) : Matrix T q ℝ :=
  Matrix.of fun τ j =>
    (if 0 < M τ (Sum.inl j) then 1 else 0) * (P₃ τ (Sum.inl j) + S ^ 2 * P₁ τ (Sum.inl j))
        * M τ (Sum.inr j)
      + ((if 0 < M τ (Sum.inl j) then M τ (Sum.inl j) else 0) - y τ j)
        * (P₃ τ (Sum.inr j) + S ^ 2 * P₁ τ (Sum.inr j))

/-- The coefficient of the small term `δ'_{τ j}` of a gate derivative:
`−s_j ι_{τ j} (P₃^g + s² P₁^g)_{τ j}`. -/
private noncomputable def rayCoef {q : Type*} (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (τ : T) (j : q)
    (S : ℝ) : ℝ :=
  (-(if 0 < M τ (Sum.inl j) then 1 else -1) * M τ (Sum.inr j))
    * (P₃ τ (Sum.inl j) + S ^ 2 * P₁ τ (Sum.inl j))

/-- The small terms `ζ_{τ j}(t) = δ(t u_{τ j})/t`, `u_{τ j} = |g_{τ j}|`. -/
private noncomputable def rayζ (σ : ℝ → ℝ) {q : Type*} (M : Matrix T (q ⊕ q) ℝ) (t : ℝ) :
    Matrix T q ℝ :=
  Matrix.of fun τ j => (t * |M τ (Sum.inl j)| - σ (t * |M τ (Sum.inl j)|)) / t

/-- The factors `ν_{τ j}(t) = t δ'(t u_{τ j})/δ(t u_{τ j})`. -/
private noncomputable def rayν (σ σ' : ℝ → ℝ) {q : Type*} (M : Matrix T (q ⊕ q) ℝ) (t : ℝ) :
    Matrix T q ℝ :=
  Matrix.of fun τ j =>
    t * (1 - σ' (t * |M τ (Sum.inl j)|)) / (t * |M τ (Sum.inl j)| - σ (t * |M τ (Sum.inl j)|))

/-- The map `G₀(s, y) = Ψ(s, v₁(y), R(s, y))` of the induction (the coefficient-free part). -/
private noncomputable def rayG₀ (ε : ℝ) {A : Arch T d L} (θ η : Params A dIn dOut)
    (k : Fin (L + 1)) (V Vη : Matrix q d ℝ) (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (z : ℝ × Matrix T q ℝ) :
    Matrix T dOut ℝ :=
  scaledLHS A ε θ η k V Vη z.1 (rayV M z.2) (rayR M P₁ P₃ z.1 z.2)

/-- The maps `G_{τ j}(s, y) = c_{τ j}(s) 𝐃_hΦ(s, v₁(y) V)(E_{τ j} V)` of the induction. -/
private noncomputable def rayG (ε : ℝ) {A : Arch T d L} (θ : Params A dIn dOut)
    (k : Fin (L + 1)) (V : Matrix q d ℝ) [DecidableEq T] [DecidableEq q]
    (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (τ : T) (j : q) (z : ℝ × Matrix T q ℝ) : Matrix T dOut ℝ :=
  rayCoef M P₁ P₃ τ j z.1 • fderiv ℝ (fun h' : Matrix T d ℝ =>
      scaledSuffix A ε 2 θ k (z.1, h'))
    (rayV M z.2 * V) (Matrix.single τ j (1 : ℝ) * V)

/-- Helper: **the expansion on a ray** (equations (33), (34)): for `t > 0` where no `δ(t u)`
vanishes, the left side of (28) at `n = t Ξ` is
`t² (G₀(1/t, ζ(t)) + ∑_{τ j} ν_{τ j}(t) ζ_{τ j}(t) G_{τ j}(1/t, ζ(t)))`. -/
private theorem blockLHS_ray_expansionGS {A : Arch T d L} (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hg : GateFar σ σ' p)
    (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ)
    [DecidableEq T] [DecidableEq q] (M P₁ P₃ : Matrix T (q ⊕ q) ℝ)
    (hM : ∀ τ j, M τ (Sum.inl j) ≠ 0) {t : ℝ} (ht : 0 < t)
    (hδ : ∀ τ j, t * |M τ (Sum.inl j)| - σ (t * |M τ (Sum.inl j)|) ≠ 0) :
    blockLoc θ k η V Vη (Matrix.of fun τ j => σ ((t • M) τ (Sum.inl j)))
        (Matrix.of fun τ j => σ' ((t • M) τ (Sum.inl j))) (t • M) (t • P₁ + t ^ 3 • P₃)
      = t ^ 2 • (rayG₀ ε θ η k V Vη M P₁ P₃ (1 / t, rayζ σ M t)
          + ∑ τ, ∑ j, (rayν σ σ' M t τ j * rayζ σ M t τ j)
            • rayG ε θ k V M P₁ P₃ τ j (1 / t, rayζ σ M t)) := by
  have ht' := ht.ne'
  unfold blockLoc
  -- the outputs of the hidden units are `t² v₁(ζ)`
  have hv : (Matrix.of fun τ j => (Matrix.of fun τ j => σ ((t • M) τ (Sum.inl j))) τ j
      * (t • M) τ (Sum.inr j)) = t ^ 2 • rayV M (rayζ σ M t) := by
    ext τ j
    obtain ⟨h1, -⟩ := gate_on_rayGS hg (hM τ j) t
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, rayV, rayζ]
    rw [h1]
    field_simp
  -- their derivative is `t⁴ (R(1/t, ζ) + X)`, with `X_{τ j} = ν ζ c_{τ j}(1/t)`
  have hvd : (Matrix.of fun τ j => (Matrix.of fun τ j => σ' ((t • M) τ (Sum.inl j))) τ j
        * (t • P₁ + t ^ 3 • P₃) τ (Sum.inl j) * (t • M) τ (Sum.inr j)
        + (Matrix.of fun τ j => σ ((t • M) τ (Sum.inl j))) τ j
          * (t • P₁ + t ^ 3 • P₃) τ (Sum.inr j))
      = t ^ 4 • (rayR M P₁ P₃ (1 / t) (rayζ σ M t) + Matrix.of fun τ j =>
          (rayν σ σ' M t τ j * rayζ σ M t τ j) * rayCoef M P₁ P₃ τ j (1 / t)) := by
    ext τ j
    obtain ⟨h1, h2⟩ := gate_on_rayGS hg (hM τ j) t
    have hνζ : rayν σ σ' M t τ j * rayζ σ M t τ j = 1 - σ' (t * |M τ (Sum.inl j)|) := by
      simp only [rayν, rayζ, Matrix.of_apply]
      field_simp [hδ τ j]
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [hνζ]
    simp only [rayR, rayCoef, rayζ, Matrix.of_apply]
    rw [h1, h2]
    field_simp
    ring
  rw [hv, hvd, locLHS_pow_smulGS _ hε hχ hf θ η k V Vη ht, scaledLHS_addGS,
    mul_eq_sum_singleGS (Matrix.of fun τ j => rayν σ σ' M t τ j * rayζ σ M t τ j
      * rayCoef M P₁ P₃ τ j (1 / t)) V, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.of_apply, rayG, smul_smul]

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `(s, y) ↦ v₁(y)` is analytic (affine). -/
private theorem analyticAt_rayVGS {q : Type*} [Fintype q] (M : Matrix T (q ⊕ q) ℝ)
    (z₀ : ℝ × Matrix T q ℝ) : AnalyticAt ℝ (fun z : ℝ × Matrix T q ℝ => rayV M z.2) z₀ := by
  unfold rayV
  refine analyticAt_matrixOfGS fun τ j => ?_
  exact (analyticAt_const.fun_sub (analyticAt_entryGS analyticAt_snd τ j)).fun_mul analyticAt_const

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `(s, y) ↦ R(s, y)` is analytic (polynomial). -/
private theorem analyticAt_rayRGS {q : Type*} [Fintype q] (M P₁ P₃ : Matrix T (q ⊕ q) ℝ)
    (z₀ : ℝ × Matrix T q ℝ) :
    AnalyticAt ℝ (fun z : ℝ × Matrix T q ℝ => rayR M P₁ P₃ z.1 z.2) z₀ := by
  unfold rayR
  refine analyticAt_matrixOfGS fun τ j => ?_
  exact ((analyticAt_const.fun_mul (analyticAt_const.fun_add
    ((analyticAt_fst.fun_pow 2).fun_mul analyticAt_const))).fun_mul analyticAt_const).fun_add
    ((analyticAt_const.fun_sub (analyticAt_entryGS analyticAt_snd τ j)).fun_mul
      (analyticAt_const.fun_add ((analyticAt_fst.fun_pow 2).fun_mul analyticAt_const)))

/-- Helper: `G₀` is analytic at `(0, 0)` when no row of `v₁(0) V` vanishes (fact (a)). -/
private theorem analyticAt_rayG₀GS {A : Arch T d L} (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ)
    (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (h0 : ∀ τ, (rayV M 0 * V) τ ≠ 0) :
    AnalyticAt ℝ (rayG₀ ε θ η k V Vη M P₁ P₃) 0 := by
  have h := analyticAt_scaledLHSGS A hε hχ hf θ η k V Vη
    (a := fun z : ℝ × Matrix T q ℝ => z.1) (b := fun z => rayV M z.2)
    (c := fun z => rayR M P₁ P₃ z.1 z.2) (x₀ := 0) analyticAt_fst (analyticAt_rayVGS M 0)
    (analyticAt_rayRGS M P₁ P₃ 0) h0
  exact h

/-- Helper: every `G_{τ j}` is analytic at `(0, 0)` when no row of `v₁(0) V` vanishes. -/
private theorem analyticAt_rayGGS {A : Arch T d L} (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ : Params A dIn dOut) (k : Fin (L + 1)) (V : Matrix q d ℝ)
    [DecidableEq T] [DecidableEq q] (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (τ : T)
    (j : q) (h0 : ∀ τ, (rayV M 0 * V) τ ≠ 0) :
    AnalyticAt ℝ (rayG ε θ k V M P₁ P₃ τ j) 0 := by
  have h1 : AnalyticAt ℝ (fun z : ℝ × Matrix T q ℝ => rayCoef M P₁ P₃ τ j z.1) 0 := by
    unfold rayCoef
    exact analyticAt_const.fun_mul (analyticAt_const.fun_add
      ((analyticAt_fst.fun_pow 2).fun_mul analyticAt_const))
  have h2 := analyticAt_fderiv_scaledSuffixGS A hε
    hχ hf 2 θ k (a := fun z : ℝ × Matrix T q ℝ => z.1)
    (b := fun z => rayV M z.2 * V) (c := fun _ => Matrix.single τ j (1 : ℝ) * V)
    (x₀ := 0) analyticAt_fst (analyticAt_matMulGS (analyticAt_rayVGS M 0) analyticAt_const)
    analyticAt_const h0
  have h3 := h1.fun_smul h2
  exact h3

/-- Helper: `G₀` is even in `s` (equation (30) in the variable `s = 1/t`). -/
private theorem rayG₀_negGS {A : Arch T d L}
    (θ η : Params A dIn dOut) (k : Fin (L + 1))
    (V Vη : Matrix q d ℝ)
    (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (S : ℝ) (y : Matrix T q ℝ) :
    rayG₀ ε θ η k V Vη M P₁ P₃ (-S, y) = rayG₀ ε θ η k V Vη M P₁ P₃ (S, y) := by
  show scaledLHS A ε θ η k V Vη (-S) (rayV M y) (rayR M P₁ P₃ (-S) y)
    = scaledLHS A ε θ η k V Vη S (rayV M y) (rayR M P₁ P₃ S y)
  rw [scaledLHS_negGS]
  unfold rayR
  simp only [neg_sq]

/-- Helper: every `G_{τ j}` is even in `s`. -/
private theorem rayG_negGS {A : Arch T d L}
    (θ : Params A dIn dOut) (k : Fin (L + 1)) (V : Matrix q d ℝ)
    [DecidableEq T] [DecidableEq q] (M P₁ P₃ : Matrix T (q ⊕ q) ℝ) (τ : T)
    (j : q) (S : ℝ) (y : Matrix T q ℝ) :
    rayG ε θ k V M P₁ P₃ τ j (-S, y) = rayG ε θ k V M P₁ P₃ τ j (S, y) := by
  have h : (fun h' : Matrix T d ℝ =>
      scaledSuffix A ε 2 θ k (-S, h'))
      = fun h' => scaledSuffix A ε 2 θ k (S, h') :=
    funext fun h' => scaledSuffix_neg _ 2 θ k S h'
  show rayCoef M P₁ P₃ τ j (-S) • fderiv ℝ (fun h' : Matrix T d ℝ =>
      scaledSuffix A ε 2 θ k (-S, h'))
      (rayV M y * V) (Matrix.single τ j (1 : ℝ) * V)
    = rayCoef M P₁ P₃ τ j S • fderiv ℝ (fun h' : Matrix T d ℝ =>
      scaledSuffix A ε 2 θ k (S, h'))
      (rayV M y * V) (Matrix.single τ j (1 : ℝ) * V)
  rw [h]
  unfold rayCoef
  rw [neg_sq]

/-! ### Generic rays are dense -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (a copy of the private lemma of `Depth/Suffix.lean`): an analytic family `J` of linear
maps that is injective at one point `x₀` is injective on an open dense set that contains `x₀`. -/
private theorem exists_open_dense_injective_of_analyticGS
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {J : X → E →L[ℝ] F} (hJ : AnalyticOnNhd ℝ J Set.univ) {x₀ : X}
    (h₀ : Function.Injective (J x₀)) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ x₀ ∈ U ∧ ∀ x ∈ U, Function.Injective (J x) := by
  obtain ⟨K, hK⟩ :=
    (J x₀ : E →ₗ[ℝ] F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h₀)
  let b := Module.finBasis ℝ E
  let Ψ : (E →L[ℝ] F) →ₗ[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ (LinearMap.llcomp ℝ E F E K) ∘ₗ
      (ContinuousLinearMap.coeLM ℝ)
  have hΨ : ∀ x, Ψ (J x) = LinearMap.toMatrix b b (K ∘ₗ (J x : E →ₗ[ℝ] F)) := fun x => rfl
  let φ : X → ℝ := fun x => (Ψ (J x)).det
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun x => Ψ (J x) i j) Set.univ := fun i j =>
    ((LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℝ i j) ∘ₗ Ψ)).analyticOnNhd
      _).comp hJ (Set.mapsTo_univ _ _)
  have hφ : AnalyticOnNhd ℝ φ Set.univ := by
    show AnalyticOnNhd ℝ (fun x => (Ψ (J x)).det) Set.univ
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hentry (σ i) i)
  have hφcont : Continuous φ := continuousOn_univ.mp hφ.continuousOn
  have hφ₀ : φ x₀ = 1 := by
    show (Ψ (J x₀)).det = 1
    rw [hΨ, hK, LinearMap.toMatrix_id, Matrix.det_one]
  have hφinj : ∀ x, φ x ≠ 0 → Function.Injective (J x) := by
    intro x hx
    have hdet : LinearMap.det (K ∘ₗ (J x : E →ₗ[ℝ] F)) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b]
      exact hx
    have hbij := (Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
    have hinj := hbij.1
    rw [LinearMap.coe_comp] at hinj
    exact hinj.of_comp
  refine ⟨{x | φ x ≠ 0}, isOpen_ne_fun hφcont continuous_const, ?_, ?_, hφinj⟩
  · rw [dense_iff_inter_open]
    rintro W hW ⟨z, hz⟩
    by_contra hne
    have hzero : φ =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem (hW.mem_nhds hz) fun y hy => by
      by_contra hy'
      exact hne ⟨y, hy, hy'⟩
    have h1 := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z) hzero (Set.mem_univ x₀)
    rw [hφ₀] at h1
    exact one_ne_zero h1
  · show φ x₀ ≠ 0
    rw [hφ₀]
    exact one_ne_zero

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper, condition (iii): let `G` be an analytic map of a finite-dimensional space to itself with
an injective derivative at some point, and let `B` be analytic with an injective derivative on an
open dense set. Then `𝐃B(G x)` is injective for all `x` in an open dense set. (By the inverse
function theorem the image of `G` meets the open dense set, so `𝐃(B ∘ G)` is injective somewhere,
hence on an open dense set; there `𝐃G(x)` is injective, hence onto, so `𝐃B(G x)` is injective.) -/
private theorem exists_open_dense_injective_fderiv_compGS {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : E → E} {B : E → F} (hG : AnalyticOnNhd ℝ G Set.univ)
    (hB : AnalyticOnNhd ℝ B Set.univ) {x₁ : E} (hx₁ : Function.Injective (fderiv ℝ G x₁))
    {U : Set E} (hUd : Dense U) (hU : ∀ h ∈ U, Function.Injective (fderiv ℝ B h)) :
    ∃ U₃ : Set E, IsOpen U₃ ∧ Dense U₃ ∧ ∀ x ∈ U₃, Function.Injective (fderiv ℝ B (G x)) := by
  -- an open set `V ∋ x₁` on which `𝐃G` is injective
  obtain ⟨V, hVo, -, hx₁V, hV⟩ := exists_open_dense_injective_of_analyticGS hG.fderiv hx₁
  -- inverse function theorem: `G(V)` is a neighbourhood of `G x₁`
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ G x₁ : E →ₗ[ℝ] E) hx₁).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt G (e : E →L[ℝ] E) x₁ := by
    have he : (e : E →L[ℝ] E) = fderiv ℝ G x₁ := ContinuousLinearMap.ext fun v => rfl
    rw [he]
    exact (hG x₁ (Set.mem_univ _)).hasStrictFDerivAt
  have hnhds : G '' V ∈ 𝓝 (G x₁) := by
    have hm := Filter.image_mem_map (m := G) (hVo.mem_nhds hx₁V)
    rw [hs.map_nhds_eq_of_equiv] at hm
    exact hm
  -- it meets `U`: some `x₂ ∈ V` has `G x₂ ∈ U`, and there `𝐃(B ∘ G)` is injective
  obtain ⟨_, hyU, x₂, hx₂V, rfl⟩ := hUd.inter_nhds_nonempty hnhds
  have hcomp : ∀ x, fderiv ℝ (B ∘ G) x = (fderiv ℝ B (G x)).comp (fderiv ℝ G x) := fun x =>
    fderiv_comp x (hB _ (Set.mem_univ _)).differentiableAt (hG x (Set.mem_univ _)).differentiableAt
  have hinj₂ : Function.Injective (fderiv ℝ (B ∘ G) x₂) := by
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact (hU _ hyU).comp (hV x₂ hx₂V)
  -- so `𝐃(B ∘ G)` is injective on an open dense set `U₃`
  obtain ⟨U₃, hU₃o, hU₃d, -, hU₃⟩ := exists_open_dense_injective_of_analyticGS
    (hB.comp hG (Set.mapsTo_univ _ _)).fderiv hinj₂
  refine ⟨U₃, hU₃o, hU₃d, fun x hx => ?_⟩
  have h := hU₃ x hx
  rw [hcomp, ContinuousLinearMap.coe_comp] at h
  -- `𝐃G(x)` is injective, hence onto (an endomorphism of a finite-dimensional space)
  have hGsurj : Function.Surjective (fderiv ℝ G x) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ G x : E →ₗ[ℝ] E))).1 h.of_comp
  intro a b hab
  obtain ⟨a', rfl⟩ := hGsurj a
  obtain ⟨b', rfl⟩ := hGsurj b
  exact congrArg _ (h hab)

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as in `Depth/StepTanhRMS.lean`): the set where a nonzero additive and homogeneous
function `f` does not vanish is dense. -/
private theorem dense_setOf_ne_zero_of_linearGS {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x) {x₀ : E} (hx₀ : f x₀ ≠ 0) :
    Dense {x | f x ≠ 0} := by
  intro x
  by_cases hx : f x ≠ 0
  · exact subset_closure hx
  rw [not_not] at hx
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

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] [Fintype q] in
/-- Helper (a copy of the private `analyticOnNhd_frozenGated` of `Depth/Cones.lean`): the frozen
gated block is a polynomial, hence analytic. -/
private theorem analyticOnNhd_locFrozenGS (Rd : Matrix d (q ⊕ q) ℝ) (V : Matrix q d ℝ)
    (B : Finset q) : AnalyticOnNhd ℝ (locFrozen Rd V B) Set.univ := by
  have hdot : ∀ c : d → ℝ, AnalyticOnNhd ℝ (fun v : d → ℝ => v ⬝ᵥ c) Set.univ := fun c =>
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun v => v ⬝ᵥ c
         map_add' := fun v w => add_dotProduct v w c
         map_smul' := fun r v => smul_dotProduct r v c } : (d → ℝ) →ₗ[ℝ] ℝ)).analyticOnNhd _
  show AnalyticOnNhd ℝ (fun n => ∑ j ∈ B, ((n ⬝ᵥ Rdᵀ (Sum.inl j)) *
    (n ⬝ᵥ Rdᵀ (Sum.inr j))) • V j) Set.univ
  refine Finset.analyticOnNhd_fun_sum _ fun j _ => ?_
  have h := ((hdot (Rdᵀ (Sum.inl j))).mul (hdot (Rdᵀ (Sum.inr j)))).smul
    (analyticOnNhd_const (v := V j))
  exact h

omit [Fintype T] [DecidableEq d] in
/-- Helper (a copy of the private `injective_fderiv_rowwise` of `Depth/Cones.lean`): a map acting
row by row has, at the matrix all of whose rows are `x`, an injective derivative if the map of one
row has. -/
private theorem injective_fderiv_rowwiseGS [Finite T] {g : (d → ℝ) → (d → ℝ)}
    {G : (d → ℝ) →L[ℝ] (d → ℝ)} {x : d → ℝ} (hg : HasFDerivAt g G x)
    (hG : Function.Injective G) :
    Function.Injective (fderiv ℝ (fun n : T → d → ℝ => fun t => g (n t)) (fun _ => x)) := by
  have : Fintype T := Fintype.ofFinite T
  have h : HasFDerivAt (fun n : T → d → ℝ => fun t => g (n t))
      (ContinuousLinearMap.pi fun t => G.comp (ContinuousLinearMap.proj t)) (fun _ => x) :=
    hasFDerivAt_pi.2 fun t =>
      hg.comp (fun _ : T => x) (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : T => d → ℝ) t _)
  rw [h.fderiv]
  intro v w hvw
  funext t
  exact hG (congrFun hvw t)

omit [DecidableEq d] in
/-- Helper: `n ↦ n Z − ⟨n Z, n⟩ n / d` (equation (14)) is analytic (a polynomial). -/
private theorem analyticAt_tangentRMSGS (Z : Matrix d d ℝ) (n₀ : Matrix T d ℝ) :
    AnalyticAt ℝ (tangentRMS (T := T) Z) n₀ := by
  have hZ : AnalyticAt ℝ (fun n : Matrix T d ℝ => n * Z) n₀ :=
    analyticAt_matMulGS analyticAt_id analyticAt_const
  have hid' : AnalyticAt ℝ (fun n : Matrix T d ℝ => n) n₀ := analyticAt_id
  show AnalyticAt ℝ (fun n : Matrix T d ℝ => (Matrix.of fun t i =>
    (n * Z) t i - ((∑ l, (n * Z) t l * n t l) / (Fintype.card d : ℝ)) * n t i : Matrix T d ℝ)) n₀
  refine analyticAt_matrixOfGS fun t i => ?_
  exact (analyticAt_entryGS hZ t i).fun_sub (((Finset.analyticAt_fun_sum _ fun l _ =>
    (analyticAt_entryGS hZ t l).fun_mul (analyticAt_entryGS hid' t l)).div_const).fun_mul
      (analyticAt_entryGS hid' t i))


/-- **Lemma D.12 up to (38), on one generic ray, gated blocks, case (+).** Let the
weights of the block satisfy `GoodBlock`, let (28) hold for every `n` (`h28`), and let `Ξ` have its
rows in the cone `C` and satisfy (i), (ii), (iii). Then `ż^g(Ξ) = 0`, and the second part of (38)
holds at `n = Ξ` for every `w̃`. -/
private theorem flat_at_generic_rayGS (hε : 0 < ε) (hg : GateFar σ σ' p)
    (hone : ∀ u : ℝ, 0 < u → ∀ a b : ℝ → Matrix T dOut ℝ, AnalyticAt ℝ a 0 → AnalyticAt ℝ b 0 →
      (∀ᶠ s in 𝓝 (0 : ℝ), a (-s) = a s ∧ b (-s) = b s) →
      FasterThanPowers (fun t : ℝ =>
        a (1 / t) + (t * (1 - σ' (t * u)) / (t * u - σ (t * u))) • b (1 / t)) →
      ∀ᶠ s in 𝓝 (0 : ℝ), b s = 0)
    {A : Arch T d L} (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    {C : Set (d → ℝ)} {Act : Finset q} {Rd : Matrix d (q ⊕ q) ℝ} {V : Matrix q d ℝ}
    (hθ : GoodBlock C Act Rd V) {θ : Params A dIn dOut} (k : Fin (L + 1)) (Z : Matrix d d ℝ)
    (η : Params A dIn dOut) (Rη : Matrix d (q ⊕ q) ℝ) (Vη : Matrix q d ℝ)
    (h28 : ∀ n : Matrix T d ℝ,
      blockLoc θ k η V Vη (Matrix.of fun t j => σ ((n * Rd) t (Sum.inl j)))
        (Matrix.of fun t j => σ' ((n * Rd) t (Sum.inl j))) (n * Rd)
        (tangentRMS Z n * Rd + n * Rη) = 0)
    (Ξ : Matrix T d ℝ) (hΞ : ∀ t, Ξ t ∈ C)
    (hi : LinearIndependent ℚ (fun i : T × q => |(Ξ * Rd) i.1 (Sum.inl i.2)| ^ p))
    (hii : ∀ t j, (Ξ * Rd) t (Sum.inr j) ≠ 0)
    (hiii : Function.Injective
      (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h')
        (Matrix.of fun t => locFrozen Rd V Act (Ξ t)))) :
    (∀ t j, (tangentRMS Z Ξ * Rd + Ξ * Rη) t (Sum.inl j) = 0) ∧
      ∀ w : Matrix T q ℝ,
        locLHS A θ k η V Vη
          (Matrix.of fun t j => w t j * (Ξ * Rd) t (Sum.inr j))
          (Matrix.of fun t j =>
            w t j * (tangentRMS Z Ξ * Rd + Ξ * Rη) t (Sum.inr j)) = 0 := by
  classical
  -- the gates (`Sum.inl`) and the values `ι` (`Sum.inr`) on the ray: `M = Ξ W`
  obtain ⟨M, hMdef⟩ : ∃ M, M = Ξ * Rd := ⟨_, rfl⟩
  have hMe : ∀ τ c, M τ c = Ξ τ ⬝ᵥ Rdᵀ c := fun τ c => by rw [hMdef]; rfl
  -- (K1): the gate `g_{τ j}` is positive exactly for the active units, and never zero
  have hMA : ∀ τ j, (j ∈ Act ↔ 0 < M τ (Sum.inl j)) := by
    intro τ j
    rw [hMe]
    by_cases hj : j ∈ Act
    · exact ⟨fun _ => hθ.gate_pos (Ξ τ) (hΞ τ) j hj, fun _ => hj⟩
    · exact ⟨fun h => absurd h hj,
        fun h => absurd h (not_lt.2 (hθ.gate_neg (Ξ τ) (hΞ τ) j hj).le)⟩
  have hM0 : ∀ τ j, M τ (Sum.inl j) ≠ 0 := by
    intro τ j
    rw [hMe]
    by_cases hj : j ∈ Act
    · exact (hθ.gate_pos (Ξ τ) (hΞ τ) j hj).ne'
    · exact (hθ.gate_neg (Ξ τ) (hΞ τ) j hj).ne
  -- (ii)
  have hι : ∀ τ j, M τ (Sum.inr j) ≠ 0 := by rw [hMdef]; exact hii
  rw [← hMdef] at hi
  -- the frozen hidden state `v₁(0) V`, with the rows `g°(ξ_τ) ≠ 0`
  have hH : rayV M 0 * V = Matrix.of fun τ => locFrozen Rd V Act (Ξ τ) := by
    ext τ i
    simp only [rayV, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sub_zero, locFrozen,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hMe]
    rw [← Finset.univ_inter Act, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ Act
    · simp only [hj, (hMA τ j).1 hj, ↓reduceIte]
    · have hn : ¬ 0 < M τ (Sum.inl j) := fun h => hj ((hMA τ j).2 h)
      simp only [hj, hn, ↓reduceIte, zero_mul]
  have hH0 : ∀ τ, (rayV M 0 * V) τ ≠ 0 := by
    intro τ h
    rw [hH] at h
    have h' : locFrozen Rd V Act (Ξ τ) = 0 := h
    exact hθ.frozen_ne (Ξ τ) (hΞ τ) h'
  -- what the hidden units read changes along the ray as `t P₁ + t³ P₃` (case (+))
  obtain ⟨P₁, P₃, hP⟩ : ∃ P₁ P₃ : Matrix T (q ⊕ q) ℝ, ∀ t : ℝ,
      tangentRMS Z (t • Ξ) * Rd + (t • Ξ) * Rη = t • P₁ + t ^ 3 • P₃ :=
    ⟨_, _, ray_formulaGS Z Ξ Rd Rη⟩
  -- (28) on the ray, expanded: fact (b), the left side vanishes
  have hray : ∀ t : ℝ, 0 < t →
      (∀ τ j, t * |M τ (Sum.inl j)| - σ (t * |M τ (Sum.inl j)|) ≠ 0) →
      rayG₀ ε θ η k V Vη M P₁ P₃ (1 / t, rayζ σ M t)
        + ∑ τ, ∑ j, (rayν σ σ' M t τ j * rayζ σ M t τ j)
          • rayG ε θ k V M P₁ P₃ τ j (1 / t, rayζ σ M t) = 0 := by
    intro t ht hδ
    have e := h28 (t • Ξ)
    rw [hP t, Matrix.smul_mul, ← hMdef,
      blockLHS_ray_expansionGS hε hχ hf hg θ η k V Vη M P₁ P₃ hM0 ht hδ] at e
    exact (smul_eq_zero.1 e).resolve_left (pow_ne_zero 2 ht.ne')
  -- `β(s) = 𝐃_hΦ(s, v₁(0) V)(E_{τ j} V)` is analytic on `ℝ`, and `β(1) = 𝐃𝓑(g°(Ξ))(E_{τ j} V) ≠ 0`
  have hβ : ∀ τ j, AnalyticOnNhd ℝ (fun S => fderiv ℝ (fun h' : Matrix T d ℝ =>
      scaledSuffix A ε 2 θ k (S, h'))
      (rayV M 0 * V) (Matrix.single τ j (1 : ℝ) * V)) Set.univ :=
    fun τ j S _ => analyticAt_fderiv_scaledSuffixGS _ hε hχ hf 2 θ k (a := fun S => S)
      (b := fun _ => rayV M 0 * V) (c := fun _ => Matrix.single τ j (1 : ℝ) * V)
      analyticAt_id analyticAt_const analyticAt_const hH0
  have hβ1 : ∀ τ j, fderiv ℝ (fun h' : Matrix T d ℝ =>
      scaledSuffix A ε 2 θ k (1, h'))
      (rayV M 0 * V) (Matrix.single τ j (1 : ℝ) * V) ≠ 0 := by
    intro τ j h
    have e := fderiv_suffix_pow_smul A hε hχ hf θ
      k one_pos 2 (rayV M 0 * V) (Matrix.single τ j (1 : ℝ) * V)
    rw [one_pow, one_smul, div_one, one_pow, one_smul, h, hH] at e
    -- by (iii), `E_{τ j} V = 0`, but its row `τ` is `a_j ≠ 0`
    have hinj := hiii (e.trans (map_zero _).symm)
    refine hθ.write_ne_zero j (funext fun i => ?_)
    have := congrFun (congrFun hinj τ) i
    simpa [Matrix.single_mul_apply_same] using this
  -- if `G_{τ j}(s, 0) = 0` near `0`, the gate coefficients `P₃^g`, `P₁^g` vanish at `(τ, j)`
  have hcoef : ∀ τ j, (∀ᶠ s in 𝓝 (0 : ℝ), rayG ε θ k V M P₁ P₃ τ j (s, 0) = 0) →
      P₃ τ (Sum.inl j) = 0 ∧ P₁ τ (Sum.inl j) = 0 := by
    intro τ j h
    refine coeff_eq_zero_of_smulGS (hβ τ j) (hβ1 τ j)
      (c := -(if 0 < M τ (Sum.inl j) then 1 else -1) * M τ (Sum.inr j)) ?_ h
    refine mul_ne_zero (neg_ne_zero.2 ?_) (hι τ j)
    split_ifs <;> norm_num
  have hGzero : ∀ τ j, P₃ τ (Sum.inl j) = 0 → P₁ τ (Sum.inl j) = 0 →
      ∀ z, rayG ε θ k V M P₁ P₃ τ j z = 0 := by
    intro τ j h3 h1 z
    simp only [rayG, rayCoef, h3, h1, mul_zero, add_zero, zero_smul]
  -- the rates `r_{τ j} = u_{τ j}^p / p`, independent over `ℚ` by (i)
  have hp1 := hg.one_le
  have hrQ : LinearIndependent ℚ (fun i : T × q =>
      (Matrix.of fun τ j => |M τ (Sum.inl j)| ^ p / (p : ℝ) : Matrix T q ℝ) i.1 i.2) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h := hi.units_smul (fun _ => Units.mk0 ((p : ℚ)⁻¹) (inv_ne_zero hp0))
    convert h using 1
    funext i
    simp only [Matrix.of_apply, Pi.smul_apply', Units.smul_def, Units.val_mk0, Rat.smul_def,
      Rat.cast_inv, Rat.cast_natCast]
    ring
  have hr : ∀ τ j, 0 < (Matrix.of fun τ j => |M τ (Sum.inl j)| ^ p / (p : ℝ) :
      Matrix T q ℝ) τ j := fun τ j =>
    div_pos (pow_pos (abs_pos.2 (hM0 τ j)) p) (Nat.cast_pos.2 (by omega))
  -- the bounds of the small terms (25), with `A = 6 + 4 U`
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ τ, ∑ j, |M τ (Sum.inl j)| := ⟨_, rfl⟩
  have huU : ∀ τ j, |M τ (Sum.inl j)| ≤ U := fun τ j => by
    rw [hU]
    exact le_trans (Finset.single_le_sum (f := fun j => |M τ (Sum.inl j)|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun τ => ∑ j, |M τ (Sum.inl j)|)
        (fun τ _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ τ))
  have hev : ∀ᶠ t in atTop, 1 ≤ t ∧ ∀ τ j, 2 / |M τ (Sum.inl j)| ≤ t :=
    (eventually_ge_atTop 1).and
      (eventually_all.2 fun τ => eventually_all.2 fun j => eventually_ge_atTop _)
  have hb : ∀ t, (1 ≤ t ∧ ∀ τ j, 2 / |M τ (Sum.inl j)| ≤ t) → ∀ τ j, _ := fun t ht τ j =>
    ray_boundsGS hg (abs_pos.2 (hM0 τ j)) (huU τ j) ht.1 (ht.2 τ j)
  -- evenness and analyticity of `G₀` and `G_{τ j}`
  have hG₀an := analyticAt_rayG₀GS hε hχ hf θ η k V Vη M P₁ P₃ hH0
  have hGan := fun τ j => analyticAt_rayGGS hε hχ hf θ k V M P₁ P₃ τ j hH0
  -- **the induction on the exponents**
  obtain ⟨hG₀0, hG0⟩ := ray_induction_matrix p hp1
    (Matrix.of fun τ j => |M τ (Sum.inl j)| ^ p / (p : ℝ)) hr hrQ (rayζ σ M) (rayν σ σ' M)
    (6 + 4 * U) 2 (hev.mono fun t ht τ j => (hb t ht τ j).1)
    (hev.mono fun t ht τ j => (hb t ht τ j).2.1) (hev.mono fun t ht τ j => (hb t ht τ j).2.2.1)
    (rayG₀ ε θ η k V Vη M P₁ P₃) (rayG ε θ k V M P₁ P₃) hG₀an hGan
    (fun R => hev.mono fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [hray t ht0 fun τ j => (hb t ht τ j).2.2.2.ne', norm_zero]
      exact (Real.exp_pos _).le)
    (fun τ j hF => by
      -- the step "one small factor": `hone` with `a(s) = ∂G₀/∂y_{τ j}(s, 0)` and
      -- `b(s) = G_{τ j}(s, 0)`
      have ha : AnalyticAt ℝ (fun S => fderiv ℝ (fun y => rayG₀ ε θ η k V Vη M P₁ P₃ (S, y)) 0
          (Matrix.single τ j (1 : ℝ))) 0 := by
        have h := analyticAt_fderiv_partialGS (f := rayG₀ ε θ η k V Vη M P₁ P₃)
          (a := fun S : ℝ => S)
          (b := fun _ => (0 : Matrix T q ℝ)) (c := fun _ => Matrix.single τ j (1 : ℝ))
          hG₀an analyticAt_id analyticAt_const analyticAt_const
        exact h
      have hbA : AnalyticAt ℝ (fun S => rayG ε θ k V M P₁ P₃ τ j (S, 0)) 0 := by
        have h := (hGan τ j).comp_of_eq
          (analyticAt_id.prod analyticAt_const :
            AnalyticAt ℝ (fun S : ℝ => ((S, (0 : Matrix T q ℝ)) : ℝ × Matrix T q ℝ)) 0)
          rfl
        exact h
      have heven : ∀ᶠ s in 𝓝 (0 : ℝ),
          fderiv ℝ (fun y => rayG₀ ε θ η k V Vη M P₁ P₃ (-s, y)) 0 (Matrix.single τ j (1 : ℝ))
            = fderiv ℝ (fun y => rayG₀ ε θ η k V Vη M P₁ P₃ (s, y)) 0 (Matrix.single τ j (1 : ℝ))
          ∧ rayG ε θ k V M P₁ P₃ τ j (-s, 0) = rayG ε θ k V M P₁ P₃ τ j (s, 0) :=
        Eventually.of_forall fun s =>
          ⟨by simp only [rayG₀_negGS], rayG_negGS θ k V M P₁ P₃ τ j s 0⟩
      have h0 := hone |M τ (Sum.inl j)| (abs_pos.2 (hM0 τ j)) _ _ ha hbA heven hF
      obtain ⟨h3, h1⟩ := hcoef τ j h0
      exact Eventually.of_forall (hGzero τ j h3 h1))
  -- every gate coefficient vanishes, so `ż^g(Ξ) = (P₁ + P₃)^g = 0`
  have hgate : ∀ τ j, P₃ τ (Sum.inl j) = 0 ∧ P₁ τ (Sum.inl j) = 0 := by
    intro τ j
    refine hcoef τ j ?_
    have hc : Tendsto (fun s : ℝ => ((s, 0) : ℝ × Matrix T q ℝ)) (𝓝 0) (𝓝 0) := by
      have := ((continuous_id.prodMk continuous_const : Continuous fun s : ℝ =>
        ((s, (0 : Matrix T q ℝ)) : ℝ × Matrix T q ℝ))).tendsto 0
      exact this
    exact hc.eventually (hG0 τ j)
  have h1 := hP 1
  simp only [one_smul, one_pow] at h1
  refine ⟨fun τ j => ?_, fun w => ?_⟩
  · rw [h1, Matrix.add_apply, (hgate τ j).1, (hgate τ j).2, add_zero]
  -- the continuation: `F(t, w) = 𝓛(w ⊙ (t ι), w ⊙ (t P₁^v + t³ P₃^v))` is analytic in `(t, w)`
  let Wo : Matrix T q ℝ :=
    Matrix.of fun τ j => if 0 < M τ (Sum.inl j) then M τ (Sum.inl j) else 0
  let F : ℝ × Matrix T q ℝ → Matrix T dOut ℝ := fun x =>
    locLHS A θ k η V Vη
      (Matrix.of fun τ j => x.2 τ j * (x.1 * M τ (Sum.inr j)))
      (Matrix.of fun τ j => x.2 τ j * (x.1 * P₁ τ (Sum.inr j) + x.1 ^ 3 * P₃ τ (Sum.inr j)))
  have hFan : AnalyticOnNhd ℝ F Set.univ := fun x _ => by
    have hv : AnalyticAt ℝ (fun x : ℝ × Matrix T q ℝ =>
        (Matrix.of fun τ j => x.2 τ j * (x.1 * M τ (Sum.inr j)) : Matrix T q ℝ)) x :=
      analyticAt_matrixOfGS fun τ j =>
        (analyticAt_entryGS analyticAt_snd τ j).fun_mul (analyticAt_fst.fun_mul analyticAt_const)
    have hvd : AnalyticAt ℝ (fun x : ℝ × Matrix T q ℝ =>
        (Matrix.of fun τ j => x.2 τ j * (x.1 * P₁ τ (Sum.inr j) + x.1 ^ 3 * P₃ τ (Sum.inr j)) :
          Matrix T q ℝ)) x :=
      analyticAt_matrixOfGS fun τ j =>
        (analyticAt_entryGS analyticAt_snd τ j).fun_mul ((analyticAt_fst.fun_mul
          analyticAt_const).fun_add ((analyticAt_fst.fun_pow 3).fun_mul analyticAt_const))
    have h := analyticAt_locLHSGS A
      (hχ ▸ analyticOnNhd_rmsNorm hε) hf θ η k V Vη hv hvd
    exact h
  -- for `t > 0`, `F(t, w) = t² G₀(1/t, W° − w/t)` (by the scaling, as the gate coefficients vanish)
  have hFG : ∀ x : ℝ × Matrix T q ℝ, 0 < x.1 →
      F x = x.1 ^ 2 • rayG₀ ε θ η k V Vη M P₁ P₃ (1 / x.1, Wo - (1 / x.1) • x.2) := by
    rintro ⟨t, w'⟩ ht
    simp only at ht ⊢
    have ht' := ht.ne'
    have hv : (Matrix.of fun τ j => w' τ j * (t * M τ (Sum.inr j)))
        = t ^ 2 • rayV M (Wo - (1 / t) • w') := by
      ext τ j
      simp only [rayV, Wo, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp
      ring
    have hvd : (Matrix.of fun τ j => w' τ j * (t * P₁ τ (Sum.inr j) + t ^ 3 * P₃ τ (Sum.inr j)))
        = t ^ 4 • rayR M P₁ P₃ (1 / t) (Wo - (1 / t) • w') := by
      ext τ j
      simp only [rayR, Wo, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        (hgate τ j).1, (hgate τ j).2]
      field_simp
      ring
    show locLHS _ θ k η V Vη _ _ = _
    rw [hv, hvd, locLHS_pow_smulGS _ hε hχ hf θ η k V Vη ht]
    rfl
  -- `G₀` vanishes on an open set `O ∋ 0`, which contains `(1/t₀, 0)` for some `t₀ > 0`
  obtain ⟨O, hOsub, hOo, hO0⟩ := eventually_nhds_iff.1 hG₀0
  have hlim : Tendsto (fun t : ℝ => ((1 / t, 0) : ℝ × Matrix T q ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    exact h1.prodMk_nhds tendsto_const_nhds
  obtain ⟨t₀, ht₀O, ht₀⟩ := ((hlim.eventually_mem (hOo.mem_nhds hO0)).and
    (eventually_gt_atTop 0)).exists
  -- so `F` vanishes near `(t₀, t₀ W°)`
  have hzero : F =ᶠ[𝓝 ((t₀, t₀ • Wo) : ℝ × Matrix T q ℝ)] 0 := by
    have hφ : ContinuousAt (fun x : ℝ × Matrix T q ℝ =>
        ((1 / x.1, Wo - (1 / x.1) • x.2) : ℝ × Matrix T q ℝ)) (t₀, t₀ • Wo) :=
      (continuousAt_const.div continuousAt_fst ht₀.ne').prodMk
        (continuousAt_const.sub ((continuousAt_const.div continuousAt_fst ht₀.ne').smul
          continuousAt_snd))
    have hval : ((1 / (t₀, t₀ • Wo).1, Wo - (1 / (t₀, t₀ • Wo).1) • (t₀, t₀ • Wo).2) :
        ℝ × Matrix T q ℝ) = (1 / t₀, 0) := by
      simp only [smul_smul, one_div, inv_mul_cancel₀ ht₀.ne', one_smul, sub_self]
    have h1 : ∀ᶠ x in 𝓝 ((t₀, t₀ • Wo) : ℝ × Matrix T q ℝ),
        ((1 / x.1, Wo - (1 / x.1) • x.2) : ℝ × Matrix T q ℝ) ∈ O :=
      hφ.eventually_mem (by rw [hval]; exact hOo.mem_nhds ht₀O)
    have h2 : ∀ᶠ x in 𝓝 ((t₀, t₀ • Wo) : ℝ × Matrix T q ℝ), 0 < x.1 :=
      (continuous_fst.tendsto _).eventually (eventually_gt_nhds ht₀)
    filter_upwards [h1, h2] with x hx1 hx2
    show F x = 0
    rw [hFG x hx2, hOsub _ hx1, smul_zero]
  -- the identity theorem: `F = 0` everywhere, in particular at `t = 1`, which is (38)
  have hall := hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hzero (Set.mem_univ ((1 : ℝ), w))
  have e : F (1, w) = 0 := hall
  simp only [F, one_mul, one_pow] at e
  rw [← hMdef, h1]
  simp only [Matrix.add_apply]
  exact e

/-- **Lemma D.12 up to (38), gated blocks, case (+).** Let the weights of the block satisfy
`GoodBlock`, let `θ` be regular, and let the `Ξ` with (i) be dense. If (28) holds for every `n`,
then (38) holds for every `n` with its rows in the cone `C` and every `w̃`. -/
private theorem flat_of_blockGS (hε : 0 < ε) (hg : GateFar σ σ' p)
    (hone : ∀ u : ℝ, 0 < u → ∀ a b : ℝ → Matrix T dOut ℝ, AnalyticAt ℝ a 0 → AnalyticAt ℝ b 0 →
      (∀ᶠ s in 𝓝 (0 : ℝ), a (-s) = a s ∧ b (-s) = b s) →
      FasterThanPowers (fun t : ℝ =>
        a (1 / t) + (t * (1 - σ' (t * u)) / (t * u - σ (t * u))) • b (1 / t)) →
      ∀ᶠ s in 𝓝 (0 : ℝ), b s = 0)
    {A : Arch T d L} (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    {C : Set (d → ℝ)} {Act : Finset q} {Rd : Matrix d (q ⊕ q) ℝ} {V : Matrix q d ℝ}
    (hθ : GoodBlock C Act Rd V) {θ : Params A dIn dOut} (k : Fin (L + 1)) (Z : Matrix d d ℝ)
    (η : Params A dIn dOut) (Rη : Matrix d (q ⊕ q) ℝ) (Vη : Matrix q d ℝ)
    (hreg : Regular A θ)
    (hdense : Dense {Ξ : Matrix T d ℝ |
      LinearIndependent ℚ (fun i : T × q => |(Ξ * Rd) i.1 (Sum.inl i.2)| ^ p)})
    (h28 : ∀ n : Matrix T d ℝ,
      blockLoc θ k η V Vη (Matrix.of fun t j => σ ((n * Rd) t (Sum.inl j)))
        (Matrix.of fun t j => σ' ((n * Rd) t (Sum.inl j))) (n * Rd)
        (tangentRMS Z n * Rd + n * Rη) = 0) :
    ∀ n : Matrix T d ℝ, (∀ t, n t ∈ C) →
      (∀ t j, (tangentRMS Z n * Rd + n * Rη) t (Sum.inl j) = 0) ∧
      ∀ w : Matrix T q ℝ,
        locLHS A θ k η V Vη
          (Matrix.of fun t j => w t j * (n * Rd) t (Sum.inr j))
          (Matrix.of fun t j =>
            w t j * (tangentRMS Z n * Rd + n * Rη) t (Sum.inr j)) = 0 := by
  classical
  have hBaire : BaireSpace (Matrix T d ℝ) := inferInstanceAs (BaireSpace (T → d → ℝ))
  have hrow : ∀ (Ξ : Matrix T d ℝ) τ c, (Ξ * Rd) τ c = Ξ τ ⬝ᵥ Rdᵀ c :=
    fun _ _ _ => rfl
  -- the matrices with their rows in `C_k` form an open set
  have hOo : IsOpen {n : Matrix T d ℝ | ∀ t, n t ∈ C} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun t =>
      hθ.cone.isOpen.preimage (continuous_apply t)
  -- (ii): no value `ι_{τ j}` vanishes, on an open dense set (no value column `e_j` vanishes)
  have hD2 : ∀ i : T × q, IsOpen {Ξ : Matrix T d ℝ | (Ξ * Rd) i.1 (Sum.inr i.2) ≠ 0}
      ∧ Dense {Ξ : Matrix T d ℝ | (Ξ * Rd) i.1 (Sum.inr i.2) ≠ 0} := by
    rintro ⟨τ, j⟩
    have hc : Continuous fun Ξ : Matrix T d ℝ => (Ξ * Rd) τ (Sum.inr j) :=
      (continuous_apply_apply τ (Sum.inr j)).comp (continuous_id.matrix_mul continuous_const)
    refine ⟨isOpen_ne_fun hc continuous_const, ?_⟩
    refine dense_setOf_ne_zero_of_linearGS (fun Ξ : Matrix T d ℝ => (Ξ * Rd) τ (Sum.inr j))
      (fun x y => by simp only [Matrix.add_mul, Matrix.add_apply])
      (fun c x => by simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul])
      (x₀ := Pi.single (M := fun _ : T => d → ℝ) τ (Rdᵀ (Sum.inr j))) ?_
    show (Pi.single (M := fun _ : T => d → ℝ) τ (Rdᵀ (Sum.inr j))) τ ⬝ᵥ
      Rdᵀ (Sum.inr j) ≠ 0
    rw [Pi.single_eq_same]
    exact fun h => hθ.value_ne_zero j (dotProduct_self_eq_zero.1 h)
  have hD2o : IsOpen (⋂ i : T × q, {Ξ : Matrix T d ℝ | (Ξ * Rd) i.1 (Sum.inr i.2) ≠ 0}) :=
    isOpen_iInter_of_finite fun i => (hD2 i).1
  have hD2d : Dense (⋂ i : T × q, {Ξ : Matrix T d ℝ | (Ξ * Rd) i.1 (Sum.inr i.2) ≠ 0}) :=
    dense_iInter_of_isOpen (fun i => (hD2 i).1) (fun i => (hD2 i).2)
  -- (iii): `𝐃𝓑(g°(Ξ))` is injective on an open dense set (Lemma D.2 and (K2))
  obtain ⟨U, -, hUd, hU⟩ := exists_open_dense_injective_fderiv_suffix_rmsNorm
    A θ hε hχ hf hreg k
  have hgo : AnalyticOnNhd ℝ (fun Ξ : Matrix T d ℝ =>
      (Matrix.of fun t => locFrozen Rd V Act (Ξ t) : Matrix T d ℝ)) Set.univ := by
    show AnalyticOnNhd ℝ (fun Ξ : Matrix T d ℝ => fun t => locFrozen Rd V Act (Ξ t)) Set.univ
    exact AnalyticOnNhd.pi fun t => (analyticOnNhd_locFrozenGS Rd V Act).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t).analyticOnNhd _)
      (Set.mapsTo_univ _ _)
  obtain ⟨ν, hν⟩ := hθ.frozen_deriv
  have hgν : HasFDerivAt (locFrozen Rd V Act) (fderiv ℝ (locFrozen Rd V Act) ν) ν :=
    (analyticOnNhd_locFrozenGS Rd V Act ν (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have hinjν : Function.Injective (fderiv ℝ (fun Ξ : Matrix T d ℝ =>
      (Matrix.of fun t => locFrozen Rd V Act (Ξ t) : Matrix T d ℝ)) (fun _ => ν)) := by
    have h := injective_fderiv_rowwiseGS (T := T) hgν hν
    exact h
  obtain ⟨U₃, hU₃o, hU₃d, hU₃⟩ := exists_open_dense_injective_fderiv_compGS hgo
    (analyticOnNhd_suffix_of_analytic A θ
      (hχ ▸ analyticOnNhd_rmsNorm hε) hf k) hinjν hUd hU
  -- the generic `Ξ`, with (i), (ii), (iii), are dense
  have hD : Dense ({Ξ : Matrix T d ℝ |
      LinearIndependent ℚ (fun i : T × q => |(Ξ * Rd) i.1 (Sum.inl i.2)| ^ p)} ∩
      ((⋂ i : T × q, {Ξ : Matrix T d ℝ | (Ξ * Rd) i.1 (Sum.inr i.2) ≠ 0}) ∩ U₃)) :=
    hdense.inter_of_isOpen_right (hD2d.inter_of_isOpen_left hU₃d hD2o) (hD2o.inter hU₃o)
  -- at a generic `Ξ` with its rows in `C_k`, (38) holds
  have hgood : ∀ Ξ ∈ {n : Matrix T d ℝ | ∀ t, n t ∈ C} ∩ ({Ξ : Matrix T d ℝ |
      LinearIndependent ℚ (fun i : T × q => |(Ξ * Rd) i.1 (Sum.inl i.2)| ^ p)} ∩
      ((⋂ i : T × q, {Ξ : Matrix T d ℝ | (Ξ * Rd) i.1 (Sum.inr i.2) ≠ 0}) ∩ U₃)),
      (∀ t j, (tangentRMS Z Ξ * Rd + Ξ * Rη) t (Sum.inl j) = 0) ∧
      ∀ w : Matrix T q ℝ,
        locLHS A θ k η V Vη
          (Matrix.of fun t j => w t j * (Ξ * Rd) t (Sum.inr j))
          (Matrix.of fun t j =>
            w t j * (tangentRMS Z Ξ * Rd + Ξ * Rη) t (Sum.inr j)) = 0 := by
    rintro Ξ ⟨hO, h1, h2, h3⟩
    exact flat_at_generic_rayGS hε hg hone hχ hf hθ k Z η Rη Vη h28 Ξ hO h1
      (fun t j => Set.mem_iInter.1 h2 (t, j)) (hU₃ Ξ h3)
  -- both parts of (38) are closed conditions in `n`
  intro n hn
  have hcl := hD.open_subset_closure_inter hOo hn
  have hzan : ∀ n₀ : Matrix T d ℝ, AnalyticAt ℝ
      (fun n : Matrix T d ℝ => tangentRMS Z n * Rd + n * Rη) n₀ := fun n₀ =>
    (analyticAt_matMulGS (analyticAt_tangentRMSGS Z n₀) analyticAt_const).fun_add
      (analyticAt_matMulGS analyticAt_id analyticAt_const)
  refine ⟨fun t j => ?_, fun w => ?_⟩
  · have hc : Continuous fun n : Matrix T d ℝ =>
        (tangentRMS Z n * Rd + n * Rη) t (Sum.inl j) :=
      continuous_iff_continuousAt.2 fun n₀ =>
        (analyticAt_entryGS (hzan n₀) t (Sum.inl j)).continuousAt
    exact (closure_minimal (fun Ξ hΞ => (hgood Ξ hΞ).1 t j) (isClosed_eq hc continuous_const)) hcl
  · have hc : Continuous fun n : Matrix T d ℝ =>
        locLHS A θ k η V Vη
          (Matrix.of fun t j => w t j * (n * Rd) t (Sum.inr j))
          (Matrix.of fun t j =>
            w t j * (tangentRMS Z n * Rd + n * Rη) t (Sum.inr j)) := by
      refine continuous_iff_continuousAt.2 fun n₀ => ?_
      have hv : AnalyticAt ℝ (fun n : Matrix T d ℝ =>
          (Matrix.of fun t j => w t j * (n * Rd) t (Sum.inr j) : Matrix T q ℝ)) n₀ :=
        analyticAt_matrixOfGS fun t j => analyticAt_const.fun_mul (analyticAt_entryGS
          (analyticAt_matMulGS analyticAt_id analyticAt_const) t (Sum.inr j))
      have hvd : AnalyticAt ℝ (fun n : Matrix T d ℝ => (Matrix.of fun t j =>
          w t j * (tangentRMS Z n * Rd + n * Rη) t (Sum.inr j) :
            Matrix T q ℝ)) n₀ :=
        analyticAt_matrixOfGS fun t j =>
          analyticAt_const.fun_mul (analyticAt_entryGS (hzan n₀) t (Sum.inr j))
      have h := analyticAt_locLHSGS A
        (hχ ▸ analyticOnNhd_rmsNorm hε) hf θ η k V Vη hv hvd
      exact h.continuousAt
    exact (closure_minimal (fun Ξ hΞ => (hgood Ξ hΞ).2 w) (isClosed_eq hc continuous_const)) hcl

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: row `t` of `ż(n) = (n Z − ⟨n Z, n⟩ n / d) W + n η` (equation (20)) is
`n_t (Z W + η) − q(n_t) n_t W`, with `q(ν) = ⟨ν Z, ν⟩ / d`. -/
private theorem tangentRMS_mul_add_rowGS (Z : Matrix d d ℝ) (n : Matrix T d ℝ) {m : Type*}
    (W η : Matrix d m ℝ) (t : T) :
    (tangentRMS Z n * W + n * η) t
      = n t ᵥ* (Z * W + η) - ((n t ᵥ* Z) ⬝ᵥ n t / (Fintype.card d : ℝ)) • (n t ᵥ* W) := by
  have h1 : (tangentRMS Z n * W + n * η) t = (tangentRMS Z n * W) t + (n * η) t := rfl
  have h2 : tangentRMS Z n t
      = n t ᵥ* Z - ((n t ᵥ* Z) ⬝ᵥ n t / (Fintype.card d : ℝ)) • n t := by
    show (n * Z) t - ((n * Z) t ⬝ᵥ n t / (Fintype.card d : ℝ)) • n t = _
    rw [Matrix.mul_apply_eq_vecMul]
  rw [h1, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, h2, Matrix.sub_vecMul,
    Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_add]
  abel

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: entry `(t, x)` of `ż(n)` is `n_t ⬝ P_x − q(n_t) (n_t ⬝ W_x)`, with the columns `P_x` of
`P = Z W + η` and `W_x` of `W`. -/
private theorem tangentRMS_mul_add_applyGS (Z : Matrix d d ℝ) (n : Matrix T d ℝ) {m : Type*}
    (W η : Matrix d m ℝ) (t : T) (x : m) :
    (tangentRMS Z n * W + n * η) t x
      = n t ⬝ᵥ (Z * W + η)ᵀ x - ((n t ᵥ* Z) ⬝ᵥ n t / (Fintype.card d : ℝ)) * (n t ⬝ᵥ Wᵀ x) := by
  rw [tangentRMS_mul_add_rowGS]
  rfl

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: if `⟨ν Z, ν⟩ = 0` for every row `ν`, then `ż(n)` has no part of degree 3:
`n Z − ⟨n Z, n⟩ n / d = n Z`. -/
private theorem tangentRMS_eq_mulGS {Z : Matrix d d ℝ} (hQ : ∀ v : d → ℝ, (v ᵥ* Z) ⬝ᵥ v = 0)
    (n : Matrix T d ℝ) : tangentRMS Z n = n * Z := by
  funext t
  show (n * Z) t - ((n * Z) t ⬝ᵥ n t / (Fintype.card d : ℝ)) • n t = (n * Z) t
  rw [Matrix.mul_apply_eq_vecMul, hQ, zero_div, zero_smul, sub_zero]

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a vector `c` with `ν ⬝ c = 0` for every row `ν` of an open nonempty set is `0` (move
`ν₀` of the set along the basis vector `i` by a small `ε ≠ 0`; as in `Depth/StepsGatedN.lean`). -/
private theorem eq_zero_of_dotProduct_eq_zeroGS {S : Set (d → ℝ)} (hS : IsOpen S)
    (hne : S.Nonempty) {c : d → ℝ} (h : ∀ ν ∈ S, ν ⬝ᵥ c = 0) : c = 0 := by
  classical
  obtain ⟨ν₀, hν₀⟩ := hne
  funext i
  have hcont : Continuous fun ε : ℝ => ν₀ + ε • Pi.single i (1 : ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ν₀ + ε • Pi.single i (1 : ℝ) ∈ S := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using hS.mem_nhds hν₀
  obtain ⟨ε, hεS, hε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have e := h _ hεS
  rw [add_dotProduct, smul_dotProduct, h ν₀ hν₀, zero_add, single_dotProduct, one_mul,
    smul_eq_mul] at e
  exact (mul_eq_zero.1 e).resolve_left hε

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the quadratic form `ν ↦ ⟨ν Z, ν⟩` vanishes everywhere if it vanishes on an open
nonempty set (for `ν₀` in the set and small `τ ≠ 0`, the values at `ν₀ ± τ v` add up to
`2 ⟨ν₀ Z, ν₀⟩ + 2 τ² ⟨v Z, v⟩`). -/
private theorem vecMul_dotProduct_self_eq_zeroGS {S : Set (d → ℝ)} (hS : IsOpen S)
    (hne : S.Nonempty) {Z : Matrix d d ℝ} (h : ∀ ν ∈ S, (ν ᵥ* Z) ⬝ᵥ ν = 0) (v : d → ℝ) :
    (v ᵥ* Z) ⬝ᵥ v = 0 := by
  obtain ⟨ν₀, hν₀⟩ := hne
  have hev1 : ∀ᶠ τ in 𝓝 (0 : ℝ), ν₀ + τ • v ∈ S := by
    have hcont : Continuous fun τ : ℝ => ν₀ + τ • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using hS.mem_nhds hν₀
  have hev2 : ∀ᶠ τ in 𝓝 (0 : ℝ), ν₀ - τ • v ∈ S := by
    have hcont : Continuous fun τ : ℝ => ν₀ - τ • v :=
      continuous_const.sub (continuous_id.smul continuous_const)
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using hS.mem_nhds hν₀
  obtain ⟨τ, ⟨h1, h2⟩, hτ⟩ := (((hev1.and hev2).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have e0 := h ν₀ hν₀
  have e1 := h _ h1
  have e2 := h _ h2
  simp only [add_vecMul, sub_vecMul, smul_vecMul, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e1 e2
  have e : τ * τ * ((v ᵥ* Z) ⬝ᵥ v) = 0 := by linear_combination (e1 + e2 - 2 * e0) / 2
  exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero hτ hτ)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: a matrix `Z` with `⟨ξ Z, ξ⟩ = 0` for every row `ξ` is antisymmetric (polarization:
`⟨(e_j + e_i) Z, e_j + e_i⟩ = Z_{jj} + Z_{ji} + Z_{ij} + Z_{ii}`, as in
`Depth/StepTanhRMS.lean`). -/
private theorem mem_antisymmetric_of_vecMul_dotProduct_selfGS {Z : Matrix d d ℝ}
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

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: if a matrix with the columns `d` has rank `card d` and no rows, then `d` is empty. -/
private theorem isEmpty_of_rank_eqGS {m : Type*} [Fintype m] {M : Matrix m d ℝ}
    (hM : M.rank = Fintype.card d) (hm : IsEmpty m) : IsEmpty d := by
  have h := Matrix.rank_le_card_height M
  rw [hM, Fintype.card_eq_zero (α := m)] at h
  exact Fintype.card_eq_zero_iff.1 (by omega)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper, **step 1 of the proof of Lemma D.12, case (+): the gates.** Let `C` be an open convex
cone on which no `ν ⬝ c_j` vanishes, and let `ν ⬝ p_j − q(ν) (ν ⬝ c_j) = 0` for all `ν ∈ C` and all
`j`, with `q(ν) = ⟨ν Z, ν⟩ / d`. Then `Z` is antisymmetric, `⟨ν Z, ν⟩ = 0` for every row `ν`, and
every `p_j` is `0`. (With `2 ν ∈ C`: `2 a − 8 b = 0` and `a − b = 0`, so the parts `a` of degree 1
and `b` of degree 3 vanish; `b = 0` with `ν ⬝ c_j ≠ 0` gives `q = 0` on the cone.) -/
private theorem gates_of_coneGS {ι : Type*} {C : Set (d → ℝ)} (hC : IsOpenConvexCone C)
    {Z : Matrix d d ℝ} {p c : ι → d → ℝ} (hd : IsEmpty ι → IsEmpty d)
    (hc : ∀ ν ∈ C, ∀ j, ν ⬝ᵥ c j ≠ 0)
    (h : ∀ ν ∈ C, ∀ j, ν ⬝ᵥ p j - ((ν ᵥ* Z) ⬝ᵥ ν / (Fintype.card d : ℝ)) * (ν ⬝ᵥ c j) = 0) :
    Z ∈ antisymmetric d ∧ (∀ v : d → ℝ, (v ᵥ* Z) ⬝ᵥ v = 0) ∧ ∀ j, p j = 0 := by
  -- at `ν` and at `2 ν`: the parts of degree 1 and 3 vanish separately
  have hsplit : ∀ ν ∈ C, ∀ j, ν ⬝ᵥ p j = 0 ∧
      ((ν ᵥ* Z) ⬝ᵥ ν / (Fintype.card d : ℝ)) * (ν ⬝ᵥ c j) = 0 := by
    intro ν hν j
    have e1 := h ν hν j
    have e2 := h ((2 : ℝ) • ν) (hC.smul_mem ν hν 2 two_pos) j
    simp only [smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e2
    constructor
    · linear_combination (8 * e1 - e2) / 6
    · linear_combination (2 * e1 - e2) / 6
  -- the quadratic form vanishes on the cone, hence everywhere
  have hQ : ∀ v : d → ℝ, (v ᵥ* Z) ⬝ᵥ v = 0 := by
    rcases isEmpty_or_nonempty d with hd' | hd'
    · intro v
      simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
    · exact absurd (hd hι) (not_isEmpty_of_nonempty d)
    have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine vecMul_dotProduct_self_eq_zeroGS hC.isOpen hC.nonempty fun ν hν => ?_
    have e := (mul_eq_zero.1 (hsplit ν hν j₀).2).resolve_right (hc ν hν j₀)
    rwa [div_eq_zero_iff, or_iff_left hcard] at e
  exact ⟨mem_antisymmetric_of_vecMul_dotProduct_selfGS hQ, hQ, fun j =>
    eq_zero_of_dotProduct_eq_zeroGS hC.isOpen hC.nonempty fun ν hν => (hsplit ν hν j).1⟩

/-- Helper: at a regular parameter under pre-RMSNorm with `ε > 0`, the identity (16) determines
`Z`: if it holds for `Z₁` and for `Z₂` with the same `η`, then `h Z₁` and `h Z₂` have the same image
under `𝐃𝓑_{>k}(h)`, which is injective on a dense set of `h` (Lemma D.2, case (+)). -/
private theorem eq_of_suffixFlat_of_suffixFlat_rmsNormGS [Nonempty T] (hε : 0 < ε)
    (Ar : Arch T d L) (θ : Params Ar dIn dOut) (hχ : Ar.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (Ar.f ℓ) Set.univ) (hθ : Regular Ar θ) (k : Fin (L + 1))
    {Z₁ Z₂ : Matrix d d ℝ} {η : Params Ar dIn dOut}
    (h₁ : SuffixFlat Ar θ k Z₁ η) (h₂ : SuffixFlat Ar θ k Z₂ η) : Z₁ = Z₂ := by
  classical
  -- Lemma D.2: `𝐃𝓑_{>k}(h)` is injective for `h` in a dense set `U`
  obtain ⟨U, -, hUd, hU⟩ := exists_open_dense_injective_fderiv_suffix_rmsNorm Ar θ hε hχ hf hθ k
  have hU' : Set.EqOn (fun h : Matrix T d ℝ => h * Z₁) (fun h => h * Z₂) U :=
    fun h hh => hU h hh (add_right_cancel ((h₁ h).trans (h₂ h).symm))
  -- so `h Z₁ = h Z₂` for every `h`, by continuity
  have hall : (fun h : Matrix T d ℝ => h * Z₁) = fun h => h * Z₂ :=
    Continuous.ext_on hUd (continuous_id.matrix_mul continuous_const)
      (continuous_id.matrix_mul continuous_const) hU'
  -- with `h` whose row `t₀` is the basis vector `i`, row `t₀` of `h Z` is row `i` of `Z`
  obtain ⟨t₀⟩ := ‹Nonempty T›
  ext i j
  have e := congrFun (congrFun (congrFun hall (Matrix.single t₀ i (1 : ℝ))) t₀) j
  simpa only [Matrix.single_mul_apply_same, one_mul] using e

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: for `c ≠ 0`, the rows `ν` with `ν ⬝ c ≠ 0` are dense (as in
`Depth/StepsGatedN.lean`). -/
private theorem dense_setOf_dotProduct_ne_zeroGS {c : d → ℝ} (hc : c ≠ 0) :
    Dense {ν : d → ℝ | ν ⬝ᵥ c ≠ 0} := by
  intro x
  by_cases hx : x ⬝ᵥ c ≠ 0
  · exact subset_closure hx
  rw [not_not] at hx
  have ht : Filter.Tendsto (fun ε : ℝ => x + ε • c) (𝓝[≠] 0) (𝓝 x) := by
    have hcont : Continuous (fun ε : ℝ => x + ε • c) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 := hcont.tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  show (x + ε • c) ⬝ᵥ c ≠ 0
  rw [add_dotProduct, smul_dotProduct, hx, zero_add, smul_eq_mul]
  exact mul_ne_zero hε (fun h => hc (dotProduct_self_eq_zero.1 h))


/-- Helper, **step 2 of the proof of Lemma D.12, case (+): the values and the write.** From (38),
once `ż^v(n) = n (Z W_v + η_v)`: there are numbers `β_j` (the diagonal of `Δ̃`) and a matrix `Z'`
with `P e_j = β_j e_j` for the value columns of `P = Z W + η_W`, `Δ̃ V + η_V = V Z'`, and the
identity (16) for `k + 1` with `Z'` (Lemmas D.3 and D.2, case (+), for the network itself). -/
private theorem exists_valuesGS [Nonempty T] (hε : 0 < ε)
    {A : Arch T d L} (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    {C : Set (d → ℝ)} {Act : Finset q} {Rd : Matrix d (q ⊕ q) ℝ} {V : Matrix q d ℝ}
    (hθ : GoodBlock C Act Rd V) {θ : Params A dIn dOut} (hreg : Regular A θ) (k : Fin (L + 1))
    (Z : Matrix d d ℝ) (η : Params A dIn dOut) (Rη : Matrix d (q ⊕ q) ℝ) (Vη : Matrix q d ℝ)
    (hval : ∀ n : Matrix T d ℝ, (∀ t, n t ∈ C) → ∀ w : Matrix T q ℝ,
      locLHS A θ k η V Vη
        (Matrix.of fun t j => w t j * (n * Rd) t (Sum.inr j))
        (Matrix.of fun t j => w t j * (n * (Z * Rd + Rη)) t (Sum.inr j)) = 0) :
    ∃ (β : q → ℝ) (Z' : Matrix d d ℝ),
      (∀ j, (Z * Rd + Rη)ᵀ (Sum.inr j) = β j • Rdᵀ (Sum.inr j)) ∧
      (∀ i c, β i * V i c + Vη i c = (V * Z') i c) ∧
      SuffixFlat A θ k Z' η := by
  classical
  -- `e ν j = ν e_j` and `p ν j = ν p_j`, with the value columns `e_j` of `W`, `p_j` of `P`
  let e : (d → ℝ) → q → ℝ := fun ν j => ν ⬝ᵥ Rdᵀ (Sum.inr j)
  let p : (d → ℝ) → q → ℝ := fun ν j => ν ⬝ᵥ (Z * Rd + Rη)ᵀ (Sum.inr j)
  -- the open set `S` of rows `ν ∈ C_k` with `ν e_j ≠ 0` for every `j`
  let S : Set (d → ℝ) := C ∩ ⋂ j, {ν | e ν j ≠ 0}
  have hopen : ∀ j, IsOpen {ν : d → ℝ | e ν j ≠ 0} := fun j =>
    isOpen_ne_fun (continuous_id.dotProduct continuous_const) continuous_const
  have hSo : IsOpen S := hθ.cone.isOpen.inter (isOpen_iInter_of_finite hopen)
  -- it is not empty: no `e_j` vanishes (K3), so the `ν` with `ν e_j ≠ 0` for all `j` are dense
  have hSne : S.Nonempty := by
    have hD : Dense (⋂ j, {ν : d → ℝ | e ν j ≠ 0}) :=
      dense_iInter_of_isOpen hopen fun j => dense_setOf_dotProduct_ne_zeroGS (hθ.value_ne_zero j)
    exact hD.inter_open_nonempty _ hθ.cone.isOpen hθ.cone.nonempty
  -- a matrix `n` with every row `ν`
  have hrow : ∀ (ν : d → ℝ) (M : Matrix d (q ⊕ q) ℝ) (t : T) (c : q ⊕ q),
      (Matrix.of (fun _ : T => ν) * M) t c = ν ⬝ᵥ Mᵀ c := fun _ _ _ _ => rfl
  -- for `ν ∈ S`, (38) at `n` with rows `ν` and `w̃ = v / (ν e)` is the hypothesis of Lemma D.3
  -- at the write `V`: `Δ̃(ν) V + η_V = V Z'(ν)` and (16) for `k + 1`
  have hZ' : ∀ ν ∈ S, ∃ Z' : Matrix d d ℝ,
      Matrix.diagonal (fun j => p ν j / e ν j) * V + Vη = V * Z' ∧
      SuffixFlat A θ k Z' η := by
    intro ν hν
    have hne : ∀ j, e ν j ≠ 0 := Set.mem_iInter.1 hν.2
    refine suffixFlat_of_flat_at_write_rmsNorm A θ hε hχ hf hreg
      k V hθ.rank_write _ η fun v => ?_
    have h := hval (Matrix.of fun _ => ν) (fun _ => hν.1) (Matrix.of fun t j => v t j / e ν j)
    have h1 : (Matrix.of fun t j => (Matrix.of fun t j => v t j / e ν j) t j
        * (Matrix.of (fun _ : T => ν) * Rd) t (Sum.inr j)) = v := by
      ext t j
      rw [Matrix.of_apply, Matrix.of_apply, hrow]
      exact div_mul_cancel₀ _ (hne j)
    have h2 : (Matrix.of fun t j => (Matrix.of fun t j => v t j / e ν j) t j
        * (Matrix.of (fun _ : T => ν) * (Z * Rd + Rη)) t (Sum.inr j))
        = v * Matrix.diagonal (fun j => p ν j / e ν j) := by
      ext t j
      rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply, hrow]
      show v t j / e ν j * p ν j = v t j * (p ν j / e ν j)
      ring
    rw [h1, h2] at h
    unfold locLHS at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc]
    exact h
  -- `Z'(ν)` does not depend on `ν` (Lemma D.2), so neither does `Δ̃(ν) V`; no row `a_j` of `V`
  -- vanishes (K3), so `Δ̃(ν)` does not depend on `ν`
  obtain ⟨ν₀, hν₀⟩ := hSne
  obtain ⟨Z', hZ'eq, hZ'flat⟩ := hZ' ν₀ hν₀
  have hconst : ∀ ν ∈ S, ∀ j, p ν j / e ν j = p ν₀ j / e ν₀ j := by
    intro ν hν j
    obtain ⟨Z₁, hZ₁eq, hZ₁flat⟩ := hZ' ν hν
    have hZ₁ : Z₁ = Z' := eq_of_suffixFlat_of_suffixFlat_rmsNormGS hε
      A θ hχ hf hreg k hZ₁flat hZ'flat
    have hdiag : Matrix.diagonal (fun j => p ν j / e ν j) * V
        = Matrix.diagonal (fun j => p ν₀ j / e ν₀ j) * V := by
      rw [← add_left_inj Vη, hZ₁eq, hZ'eq, hZ₁]
    obtain ⟨c, hc⟩ : ∃ c, V j c ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hθ.write_ne_zero j (funext hne)
    have e1 := congrFun (congrFun hdiag j) c
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul] at e1
    exact mul_right_cancel₀ hc e1
  refine ⟨fun j => p ν₀ j / e ν₀ j, Z', fun j => ?_, fun i c => ?_, hZ'flat⟩
  swap
  · have h := congrFun (congrFun hZ'eq i) c
    rwa [Matrix.add_apply, Matrix.diagonal_mul] at h
  -- `ν p_j = β_j (ν e_j)` for every `ν` in the open set `S`, so `p_j = β_j e_j`
  rw [← sub_eq_zero]
  refine eq_zero_of_dotProduct_eq_zeroGS hSo ⟨ν₀, hν₀⟩ fun ν hν => ?_
  have hne : e ν j ≠ 0 := Set.mem_iInter.1 hν.2 j
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  show p ν j - p ν₀ j / e ν₀ j * e ν j = 0
  rw [← hconst ν hν j, div_mul_cancel₀ _ hne, sub_self]

/-- **(38) for all `n` with rows in the cone gives the step** (steps 1 to 3 of the proof of Lemma
D.12): `Z` is antisymmetric, the read of the block in `η` is `−Z W` up to multiples `β_j` of the
value columns, the write is `V Z'` up to the multiples `−β_j` of the rows, and the identity (16)
holds after the block with `Z'`. -/
private theorem step_of_flatGS [Nonempty T] (hε : 0 < ε)
    {A : Arch T d L} (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    {C : Set (d → ℝ)} {Act : Finset q} {Rd : Matrix d (q ⊕ q) ℝ} {V : Matrix q d ℝ}
    (hθ : GoodBlock C Act Rd V) {θ : Params A dIn dOut} (hreg : Regular A θ) (k : Fin (L + 1))
    (Z : Matrix d d ℝ) (η : Params A dIn dOut) (Rη : Matrix d (q ⊕ q) ℝ) (Vη : Matrix q d ℝ)
    (h38 : ∀ n : Matrix T d ℝ, (∀ t, n t ∈ C) →
      (∀ t j, (tangentRMS Z n * Rd + n * Rη) t (Sum.inl j) = 0) ∧
      ∀ w : Matrix T q ℝ,
        locLHS A θ k η V Vη
          (Matrix.of fun t j => w t j * (n * Rd) t (Sum.inr j))
          (Matrix.of fun t j =>
            w t j * (tangentRMS Z n * Rd + n * Rη) t (Sum.inr j)) = 0) :
    Z ∈ antisymmetric d ∧ ∃ (β : q → ℝ) (Z' : Matrix d d ℝ),
      (∀ i j, (Rη + Z * Rd) i (Sum.inl j) = 0) ∧
      (∀ i j, (Rη + Z * Rd) i (Sum.inr j) = β j * Rd i (Sum.inr j)) ∧
      (∀ j i, (Vη - V * Z') j i = -β j * V j i) ∧ SuffixFlat A θ k Z' η := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  -- equation (20) on a matrix `n` whose rows are all `ν`: `ż_x = ν P_x − q(ν) (ν W_x)`
  have hrowν : ∀ (ν : d → ℝ) (x : q ⊕ q),
      (tangentRMS Z (Matrix.of fun _ : T => ν) * Rd + (Matrix.of fun _ : T => ν) * Rη) t₀ x
      = ν ⬝ᵥ (Z * Rd + Rη)ᵀ x
        - ((ν ᵥ* Z) ⬝ᵥ ν / (Fintype.card d : ℝ)) * (ν ⬝ᵥ Rdᵀ x) :=
    fun ν x => tangentRMS_mul_add_applyGS Z _ _ _ t₀ x
  -- Step 1: the gates. `Z` is antisymmetric, `⟨ν Z, ν⟩ = 0`, and `η_g = −Z W_g`
  obtain ⟨hanti, hQ, hgate⟩ := gates_of_coneGS hθ.cone (ι := q)
    (p := fun j => (Z * Rd + Rη)ᵀ (Sum.inl j)) (c := fun j => Rdᵀ (Sum.inl j))
    (fun hι => isEmpty_of_rank_eqGS hθ.rank_write hι)
    (fun ν hν j => by
      by_cases hj : j ∈ Act
      · exact (hθ.gate_pos ν hν j hj).ne'
      · exact (hθ.gate_neg ν hν j hj).ne)
    (fun ν hν j => (hrowν ν (Sum.inl j)).symm.trans
      ((h38 (Matrix.of fun _ => ν) fun _ => hν).1 t₀ j))
  -- so `ż^v(n) = n (Z W_v + η_v)`, and the second part of (38) is the hypothesis of step 2
  have hval : ∀ n : Matrix T d ℝ, (∀ t, n t ∈ C) → ∀ w : Matrix T q ℝ,
      locLHS A θ k η V Vη
        (Matrix.of fun t j => w t j * (n * Rd) t (Sum.inr j))
        (Matrix.of fun t j => w t j * (n * (Z * Rd + Rη)) t (Sum.inr j)) = 0 := by
    intro n hn w
    have hP : tangentRMS Z n * Rd + n * Rη = n * (Z * Rd + Rη) := by
      rw [tangentRMS_eq_mulGS hQ, Matrix.mul_add, Matrix.mul_assoc]
    have e := (h38 n hn).2 w
    rw [hP] at e
    exact e
  -- Step 2: `P e_j = β_j e_j` for the value columns, `Δ̃ V + η_V = V Z'`, and (16) after the block
  obtain ⟨β, Z', hβ, hZ', hflat'⟩ := exists_valuesGS hε hχ hf hθ hreg k Z η Rη Vη hval
  refine ⟨hanti, β, Z', fun i j => ?_, fun i j => ?_, fun j i => ?_, hflat'⟩
  · have h := congrFun (hgate j) i
    rw [add_comm]
    exact h
  · have h := congrFun (hβ j) i
    rw [add_comm]
    exact h
  · have h := hZ' j i
    rw [Matrix.sub_apply]
    linarith

/-! ### Block `k` of a network, in the names of the hidden units -/

omit [Fintype d] [DecidableEq d] [Fintype q] in
/-- Helper: the derivative of a gated block: entry `(t, p)` of `𝐃f(M) X` is
`σ'(g) X^g ι + σ(g) X^v`. -/
private theorem fderiv_gatedBlockGS {A : Arch T d L} {k : Fin L} {hid : Type}
    (hb : IsGatedBlock A k σ hid) (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hf : AnalyticOnNhd ℝ (A.f k) Set.univ) (M X : Matrix T (A.r k) ℝ) (t : T) (x : A.w k) :
    fderiv ℝ (A.f k) M X t x
      = σ' (M t (hb.er.symm (Sum.inl (hb.ew x)))) * X t (hb.er.symm (Sum.inl (hb.ew x)))
          * M t (hb.er.symm (Sum.inr (hb.ew x)))
        + σ (M t (hb.er.symm (Sum.inl (hb.ew x)))) * X t (hb.er.symm (Sum.inr (hb.ew x))) := by
  -- the derivative along the line `s ↦ M + s X`
  have hl : HasDerivAt (fun s : ℝ => M + s • X) X 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add M
    rw [one_smul] at h
    exact h
  have h1 := (hf M (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) x
  have he : ∀ c, HasDerivAt (fun s : ℝ => (M + s • X) t c) (X t c) 0 := fun c =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hl t) c
  have h3 := ((hσ _).comp (0 : ℝ) (he (hb.er.symm (Sum.inl (hb.ew x))))).mul
    (he (hb.er.symm (Sum.inr (hb.ew x))))
  have h4 : HasDerivAt (fun s : ℝ => A.f k (M + s • X) t x) _ 0 :=
    h3.congr_of_eventuallyEq (Eventually.of_forall fun s => hb.f_eq _ t x)
  have h5 := h2.unique h4
  refine h5.trans ?_
  simp only [zero_smul, add_zero, Function.comp_apply]

/-- Helper: **the identity (28) for block `k`**, in the names of the hidden units: the read and the
write of `θ` and `η` at block `k`, with the columns and rows renamed. -/
private theorem blockLoc_eq_zeroGS (hε : 0 < ε) {A : Arch T d L} (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {k : Fin L} {hid : Type} [Fintype hid]
    (hb : IsGatedBlock A k σ hid) (hσ : ∀ z, HasDerivAt σ (σ' z) z) (θ η : Params A dIn dOut)
    (Z : Matrix d d ℝ) (hflat : SuffixFlat A θ k.castSucc Z η) (n : Matrix T d ℝ) :
    blockLoc θ k.succ η ((θ.write k).submatrix hb.ew.symm id) ((η.write k).submatrix hb.ew.symm id)
      (Matrix.of fun t j => σ ((n * (θ.read k).submatrix id hb.er.symm) t (Sum.inl j)))
      (Matrix.of fun t j => σ' ((n * (θ.read k).submatrix id hb.er.symm) t (Sum.inl j)))
      (n * (θ.read k).submatrix id hb.er.symm)
      (tangentRMS Z n * (θ.read k).submatrix id hb.er.symm
        + n * (η.read k).submatrix id hb.er.symm) = 0 := by
  have h := (suffixFlat_castSucc_iff_block_rmsNorm hε hχ hf θ k Z η).1 hflat n
  -- a product `v W` with the rows of `W` renamed
  have hm : ∀ (v : Matrix T (A.w k) ℝ) (W : Matrix (A.w k) d ℝ),
      v.submatrix id hb.ew.symm * W.submatrix hb.ew.symm id = v * W := fun v W => by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [← h]
  unfold blockLoc
  -- the outputs of the hidden units, and their derivative
  have hv : (Matrix.of fun t j =>
      (Matrix.of fun t j => σ ((n * (θ.read k).submatrix id hb.er.symm) t (Sum.inl j))) t j
        * (n * (θ.read k).submatrix id hb.er.symm) t (Sum.inr j))
      = (A.f k (n * θ.read k)).submatrix id hb.ew.symm := by
    ext t j
    rw [Matrix.submatrix_apply, hb.f_eq, Equiv.apply_symm_apply]
    rfl
  have hvd : (Matrix.of fun t j =>
      (Matrix.of fun t j => σ' ((n * (θ.read k).submatrix id hb.er.symm) t (Sum.inl j))) t j
        * (tangentRMS Z n * (θ.read k).submatrix id hb.er.symm
          + n * (η.read k).submatrix id hb.er.symm) t (Sum.inl j)
        * (n * (θ.read k).submatrix id hb.er.symm) t (Sum.inr j)
      + (Matrix.of fun t j => σ ((n * (θ.read k).submatrix id hb.er.symm) t (Sum.inl j))) t j
        * (tangentRMS Z n * (θ.read k).submatrix id hb.er.symm
          + n * (η.read k).submatrix id hb.er.symm) t (Sum.inr j))
      = (fderiv ℝ (A.f k) (n * θ.read k)
          (tangentRMS Z n * θ.read k + n * η.read k)).submatrix id hb.ew.symm := by
    ext t j
    rw [Matrix.submatrix_apply, fderiv_gatedBlockGS hb hσ (hf k), Equiv.apply_symm_apply]
    rfl
  rw [hv, hvd]
  unfold locLHS writeLHS
  rw [hm, hm, hm]

/-- The directions of the symmetries inside a gated block with the read `R` and the write `W`: the
value column `j` is multiplied by `−α_j`, the write row `j` by `α_j`. -/
private def rescaleBlockGS {r w hid : Type*} (er : r ≃ hid ⊕ hid) (ew : w ≃ hid)
    (R : Matrix d r ℝ) (W : Matrix w d ℝ) : (hid → ℝ) →ₗ[ℝ] Matrix d r ℝ × Matrix w d ℝ where
  toFun α := (Matrix.of fun i c => Sum.elim (fun _ => 0) (fun j => -α j) (er c) * R i c,
    Matrix.of fun x i => α (ew x) * W x i)
  map_add' α α' := by
    refine Prod.ext (Matrix.ext fun i c => ?_) (Matrix.ext fun x i => ?_)
    · simp only [Matrix.of_apply, Prod.fst_add, Matrix.add_apply]
      rcases er c with j | j
      · simp only [Sum.elim_inl, zero_mul, add_zero]
      · simp only [Sum.elim_inr, Pi.add_apply]
        ring
    · simp only [Matrix.of_apply, Prod.snd_add, Matrix.add_apply, Pi.add_apply]
      ring
  map_smul' c α := by
    refine Prod.ext (Matrix.ext fun i c' => ?_) (Matrix.ext fun x i => ?_)
    · simp only [Matrix.of_apply, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      rcases er c' with j | j
      · simp only [Sum.elim_inl, zero_mul, mul_zero]
      · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        ring
    · simp only [Matrix.of_apply, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
        RingHom.id_apply]
      ring

/-- **A gated block has a step,** for a gate `σ` with `GateFar σ σ' p` and the step "one small
factor", if there are weights `Rd`, `V` in the names of the hidden units with the conditions
`GoodBlock`, generic rays that are dense, and an invertible derivative of the block somewhere. -/
private theorem hasBlockStep_of_goodBlockGS [Nonempty T] (hε : 0 < ε) (hg : GateFar σ σ' p)
    (hone : ∀ u : ℝ, 0 < u → ∀ a b : ℝ → Matrix T dOut ℝ, AnalyticAt ℝ a 0 → AnalyticAt ℝ b 0 →
      (∀ᶠ s in 𝓝 (0 : ℝ), a (-s) = a s ∧ b (-s) = b s) →
      FasterThanPowers (fun t : ℝ =>
        a (1 / t) + (t * (1 - σ' (t * u)) / (t * u - σ (t * u))) • b (1 / t)) →
      ∀ᶠ s in 𝓝 (0 : ℝ), b s = 0)
    {A : Arch T d L} (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    {k : Fin L} {hid : Type} [Fintype hid] (hb : IsGatedBlock A k σ hid)
    {C : Set (d → ℝ)} {Act : Finset hid} {Rd : Matrix d (hid ⊕ hid) ℝ} {V : Matrix hid d ℝ}
    (hθ : GoodBlock C Act Rd V)
    (hdense : Dense {Ξ : Matrix T d ℝ |
      LinearIndependent ℚ (fun i : T × hid => |(Ξ * Rd) i.1 (Sum.inl i.2)| ^ p)})
    (hinj : ∃ n : Matrix T d ℝ, Function.Injective (fderiv ℝ (fun n' : Matrix T d ℝ =>
      (Matrix.of fun t j => σ ((n' * Rd) t (Sum.inl j)) * (n' * Rd) t (Sum.inr j)) * V) n)) :
    HasBlockStep A dIn dOut k (Fintype.card hid) := by
  refine ⟨Rd.submatrix id hb.er, V.submatrix hb.ew id, ?_, ?_, fun θ hR hW hreg => ?_⟩
  · -- the rank does not depend on the names of the rows
    exact (Matrix.rank_submatrix V hb.ew (Equiv.refl d)).trans hθ.rank_write
  · -- the map of the block is the one written with the names of the hidden units
    obtain ⟨n, hn⟩ := hinj
    refine ⟨n, ?_⟩
    have hfun : (fun n' : Matrix T d ℝ => A.f k (n' * Rd.submatrix id hb.er) * V.submatrix hb.ew id)
        = fun n' : Matrix T d ℝ =>
          (Matrix.of fun t j => σ ((n' * Rd) t (Sum.inl j)) * (n' * Rd) t (Sum.inr j)) * V := by
      funext n'
      have h1 : A.f k (n' * Rd.submatrix id hb.er) = (Matrix.of fun t j =>
          σ ((n' * Rd) t (Sum.inl j)) * (n' * Rd) t (Sum.inr j)).submatrix id hb.ew := by
        ext t x
        rw [hb.f_eq, Matrix.submatrix_apply, Matrix.of_apply]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
      rw [h1, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rw [hfun]
    exact hn
  · -- the step, with the directions of the rescalings of the values
    refine ⟨LinearMap.range (rescaleBlockGS hb.er hb.ew (θ.read k) (θ.write k)), ?_,
      fun Z η hflat => ?_⟩
    · exact (LinearMap.finrank_range_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
    -- the weights of `θ` at block `k`, in the names of the hidden units, are `Rd` and `V`
    have hRd : (θ.read k).submatrix id hb.er.symm = Rd := by
      rw [hR, Matrix.submatrix_submatrix, Equiv.self_comp_symm]
      rfl
    have hV : (θ.write k).submatrix hb.ew.symm id = V := by
      rw [hW, Matrix.submatrix_submatrix, Equiv.self_comp_symm]
      rfl
    have h28 := fun n => blockLoc_eq_zeroGS hε hχ hf hb hg.hasDerivAt θ η Z hflat n
    rw [hRd, hV] at h28
    have h38 := flat_of_blockGS hε hg hone hχ hf hθ k.succ Z η _ _ hreg hdense h28
    obtain ⟨hanti, β, Z', h1, h2, h3, hflat'⟩ :=
      step_of_flatGS hε hχ hf hθ hreg k.succ Z η _ _ h38
    refine ⟨hanti, Z', ⟨-β, ?_⟩, hflat'⟩
    -- back to the names of the columns and rows of block `k`
    refine Prod.ext (Matrix.ext fun i c => ?_) (Matrix.ext fun x i => ?_)
    · obtain ⟨c, rfl⟩ := hb.er.symm.surjective c
      have e : (η.read k + Z * θ.read k) i (hb.er.symm c)
          = ((η.read k).submatrix id hb.er.symm + Z * Rd) i c := by
        rw [← hRd]
        rfl
      show Sum.elim (fun _ => 0) (fun j => -(-β) j) (hb.er (hb.er.symm c))
        * θ.read k i (hb.er.symm c) = (η.read k + Z * θ.read k) i (hb.er.symm c)
      rw [e, Equiv.apply_symm_apply]
      have e2 : θ.read k i (hb.er.symm c) = Rd i c := congrFun (congrFun hRd i) c
      rw [e2]
      rcases c with j | j
      · rw [h1, Sum.elim_inl, zero_mul]
      · rw [h2, Sum.elim_inr, Pi.neg_apply, neg_neg]
    · obtain ⟨j, rfl⟩ := hb.ew.symm.surjective x
      have e : (η.write k - θ.write k * Z') (hb.ew.symm j) i
          = ((η.write k).submatrix hb.ew.symm id - V * Z') j i := by
        rw [← hV]
        rfl
      show (-β) (hb.ew (hb.ew.symm j)) * θ.write k (hb.ew.symm j) i
        = (η.write k - θ.write k * Z') (hb.ew.symm j) i
      have e2 : θ.write k (hb.ew.symm j) i = V j i := congrFun (congrFun hV j) i
      rw [e, h3, Equiv.apply_symm_apply, Pi.neg_apply, e2]

omit [Fintype T] [DecidableEq d] [Fintype dIn] in
/-- Helper: a good parameter of the network of ONE gated block gives the conditions `GoodBlock` on
the weights of that block: `0` is not in the cone after it. -/
private theorem goodBlock_of_goodForConesGS {χ : Matrix T d ℝ → Matrix T d ℝ} {hid : Fin 1 → Type}
    [∀ ℓ, Fintype (hid ℓ)] {C : Fin (1 + 1) → Set (d → ℝ)} {Act : ∀ ℓ, Finset (hid ℓ)}
    {θ : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut} (hθ : GoodForConesGated C Act θ) :
    GoodBlock (C (Fin.castSucc 0)) (Act 0) (θ.read 0) (θ.write 0) where
  cone := hθ.cone _
  rank_write := hθ.rank_write 0
  gate_pos := hθ.gate_pos 0
  gate_neg := hθ.gate_neg 0
  frozen_ne n hn h := by
    have h' : frozenGated θ 0 (Act 0) n = 0 := h
    exact (hθ.cone _).zero_notMem (h' ▸ hθ.frozen_mem 0 n hn)
  frozen_deriv := hθ.frozen_deriv 0
  write_ne_zero := hθ.write_ne_zero 0
  value_ne_zero := hθ.value_ne_zero 0

end Ray

/-- **A SwiGLU block with at least `d` hidden units has a step** under pre-RMSNorm, with one
dimension of symmetries per hidden unit. -/
theorem hasBlockStep_swiglu [Nonempty T] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L}
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin L) (hid : Type)
    [Fintype hid] (hb : IsGatedBlock A k silu hid) (hd : 2 ≤ Fintype.card d)
    (hhid : Fintype.card d ≤ Fintype.card hid) :
    HasBlockStep A dIn dOut k (Fintype.card hid) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hhid
  -- `θ†` of a network of one block, with `d_in = d_out = d`
  obtain ⟨μ, -, hgood, -, hQ⟩ := exists_mu_thetaDaggerGated_cols (T := T) (σ := silu)
    (χ := rmsNorm ε) (hid := fun _ : Fin 1 => hid) (Function.Embedding.refl d)
    (Function.Embedding.refl d) (fun _ => c)
  have hB := goodBlock_of_goodForConesGS hgood
  -- (i) is dense: the numbers `|ξ_t c_j|` are independent over `ℚ` for a dense set of `Ξ`
  have hdense := dense_setOf_linearIndependent_abs_dotProduct (T := T) _ (hQ 0)
  -- "one small factor" for SiLU is the parity (30)
  refine hasBlockStep_of_goodBlockGS (p := 1) hε gateFar_silu
    (fun u hu a b ha hb heven h => one_small_factor_silu hu ha hb heven h) hχ hf hb hB ?_
    ((regular_of_goodForConesGated_swiglu hgood).deriv_block 0)
  simp only [pow_one]
  exact hdense

/-- **A GeGLU block with at least `d` hidden units has a step** under pre-RMSNorm, with one
dimension of symmetries per hidden unit. -/
theorem hasBlockStep_geglu [Nonempty T] {ε : ℝ} (hε : 0 < ε) {A : Arch T d L}
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin L) (hid : Type)
    [Fintype hid] (hb : IsGatedBlock A k gelu hid) (hd : 2 ≤ Fintype.card d)
    (hhid : Fintype.card d ≤ Fintype.card hid) :
    HasBlockStep A dIn dOut k (Fintype.card hid) := by
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hhid
  -- `θ†` of a network of one block, with `d_in = d_out = d`
  obtain ⟨μ, -, hgood, -, hQ⟩ := exists_mu_thetaDaggerGated_outer (T := T) (σ := gelu)
    (χ := rmsNorm ε) (hid := fun _ : Fin 1 => hid) hd (Function.Embedding.refl d)
    (Function.Embedding.refl d) (fun _ => c)
  have hB := goodBlock_of_goodForConesGS hgood
  -- (i) is dense: the numbers `(ξ_t c_j)²` are independent over `ℚ` for a dense set of `Ξ`
  have hdense := dense_setOf_linearIndependent_sq_dotProduct (T := T) _ (hQ 0)
  -- "one small factor" for GELU is Lemma D.9
  refine hasBlockStep_of_goodBlockGS (p := 2) hε gateFar_gelu
    (fun u hu a b ha hb _ h => one_small_factor_gelu hu ha hb h) hχ hf hb hB ?_
    ((regular_of_goodForConesGated_geglu hgood).deriv_block 0)
  simp only [sq_abs]
  exact hdense

end Skips
