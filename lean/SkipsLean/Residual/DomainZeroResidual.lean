import SkipsLean.Depth.DomainZeroConnected

/-!
# The domain of a residual network under pre-RMSNorm with `ε = 0`

Note of 21 December 2026 ("GELU networks: the two cases left open"), Lemma 3.3 (The domain,
residual networks): "Let `X` be a finite batch of nonzero inputs and `𝒪_X` the set of parameters at
which no hidden state `h_0, …, h_L` of the residual network vanishes on `X`. Then `𝒪_X` is open
and connected, its complement has measure zero, and the outputs on `X` are real-analytic on
`𝒪_X`." Proof: "This is Lemma D.20 of the dimension paper (page 46) for residual networks. The set
with `x E ≠ 0` on `X` is the complement of finitely many subspaces of codimension `d_model ≥ 2`. On
the set `𝒪^{ℓ−1}` where `h_0, …, h_{ℓ−1}` do not vanish on `X`, `h_ℓ = h_{ℓ−1} + w̃_ℓ V^ℓ` with
`w̃_ℓ = σ(N_0(h_{ℓ−1}) W^ℓ)`, and `h_{ℓ−1}` does not depend on the weights of block `ℓ`. Where
`h_ℓ = 0`, `w̃_ℓ V^ℓ = −h_{ℓ−1} ≠ 0`, so `w̃_ℓ ≠ 0`, and there the derivative of `h_ℓ` along
`V^ℓ` is onto `ℝ^{1×d_model}`. […] Removing finitely many closed submanifolds of codimension at
least two from a connected open set leaves a connected open set and removes a set of measure
zero."

Stated here as `Depth/DomainZero.lean` and `Depth/DomainZeroConnected.lean` state Lemma D.20 for
networks without skip connections (`hiddenNonzero`), with the stream matrices `1` in the place of
`0`: hidden states have the rows `T`, "nonzero" means "no zero row", and a nonzero input is one
without a zero row. Unlike the skipless case, no condition on the activation's zeros and no lower
bound on the widths is needed: a zero row of `h_ℓ` forces a nonzero row of `w̃_ℓ`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {σ : ℝ → ℝ} {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-- The set `𝒪^k` for the residual network under pre-RMSNorm with `ε = 0`: the parameters at which
no row of `h_0, …, h_k` vanishes at any input of the batch `X`. `𝒪_X` is `𝒪^L`. -/
def hiddenNonzeroRes (σ : ℝ → ℝ) (hid : Fin L → Type) [∀ ℓ, Fintype (hid ℓ)] {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (k : Fin (L + 1)) :
    Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) :=
  {θ | ∀ (i : Fin n) (j : Fin (L + 1)), j ≤ k →
    ∀ t, hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ (X i) j t ≠ 0}

/-! ### Analyticity (copies of the private helpers of `Depth/HiddenZero.lean`) -/

omit [Fintype T] [DecidableEq d] in
/-- Helper: a linear map of the parameters is analytic at every point. -/
private theorem analyticAt_params_linear_dr {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [Fintype T] [DecidableEq d] in
/-- Helper: the embedding `θ ↦ E` is analytic. -/
private theorem analyticAt_E_dr {A : Arch T d L} (θ : Params A dIn dOut) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.E) θ :=
  analyticAt_params_linear_dr (F := Matrix dIn d ℝ)
    { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ

omit [Fintype T] [DecidableEq d] in
/-- Helper: the read `θ ↦ W^ℓ` is analytic. -/
private theorem analyticAt_read_dr {A : Arch T d L} (θ : Params A dIn dOut) (ℓ : Fin L) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.read ℓ) θ :=
  analyticAt_params_linear_dr (F := Matrix d (A.r ℓ) ℝ)
    { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ

omit [Fintype T] [DecidableEq d] in
/-- Helper: the write `θ ↦ V^ℓ` is analytic. -/
private theorem analyticAt_write_dr {A : Arch T d L} (θ : Params A dIn dOut) (ℓ : Fin L) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.write ℓ) θ :=
  analyticAt_params_linear_dr (F := Matrix (A.w ℓ) d ℝ)
    { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ

omit [Fintype T] [DecidableEq d] in
/-- Helper: the readout `θ ↦ D` is analytic. -/
private theorem analyticAt_D_dr {A : Arch T d L} (θ : Params A dIn dOut) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.D) θ :=
  analyticAt_params_linear_dr (F := Matrix d dOut ℝ)
    { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } θ

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_dr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => f y * g y) y := by
  -- matrix multiplication as a bilinear map
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  -- the same map with continuous linear maps (all spaces are finite-dimensional)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f y, g y)).comp₂ hf hg

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `σ` entrywise after a matrix-valued map analytic at a point is analytic there. -/
private theorem analyticAt_map_dr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Fintype m] [Fintype n] (hσa : AnalyticOnNhd ℝ σ Set.univ)
    {f : E → Matrix m n ℝ} {y : E} (hf : AnalyticAt ℝ f y) :
    AnalyticAt ℝ (fun y => (f y).map σ) y := by
  show AnalyticAt ℝ (fun y => fun i => fun j => σ (f y i j)) y
  exact AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
    (hσa _ trivial).comp ((analyticOnNhd_matrix_entry i j (f y) trivial).comp hf)

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `rmsNorm 0` after a map analytic at a point is analytic there if the value at the
point has no zero row. -/
private theorem analyticAt_rmsNorm_zero_comp_dr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → Matrix T d ℝ} {y : E} (hf : AnalyticAt ℝ f y)
    (h0 : ∀ t, f y t ≠ 0) : AnalyticAt ℝ (fun y => rmsNorm 0 (f y)) y :=
  (analyticAt_rmsNorm_zero (f y) h0).comp hf

/-- Helper, the residual twin of `analyticAt_hidden_rmsNorm_zero`: if no row of `h_i`, `i < j`,
vanishes at `θ`, then `θ' ↦ h_j` (stream matrices `1`) is real-analytic at `θ`. -/
private theorem analyticAt_hidden_res_dr (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) (x : Matrix T dIn ℝ)
    (j : Fin (L + 1))
    (h : ∀ i : Fin (L + 1), i < j → ∀ t, hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x i t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut =>
      hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    -- `h_0 = x E`
    simp only [hidden_zero]
    exact analyticAt_matMul_dr analyticAt_const (analyticAt_E_dr θ)
  | succ ℓ ih =>
    have hlt : ℓ.castSucc < ℓ.succ := Fin.castSucc_lt_succ
    -- `h_ℓ` is analytic at `θ`, and `N_0` is analytic at `h_ℓ(θ)` (no zero row)
    have hh := ih fun i hi t => h i (hi.trans hlt) t
    have hN := analyticAt_rmsNorm_zero_comp_dr hh (h ℓ.castSucc hlt)
    -- `h_{ℓ+1} = h_ℓ 1 + σ(N_0(h_ℓ) W) V`: products, compositions and a sum
    simp only [hidden_succ]
    exact (analyticAt_matMul_dr hh analyticAt_const).add
      (analyticAt_matMul_dr (analyticAt_map_dr hσa
        (analyticAt_matMul_dr hN (analyticAt_read_dr θ ℓ))) (analyticAt_write_dr θ ℓ))

/-- Helper: the activations `w̃ = σ(N_0(h_ℓ) W^ℓ)` of block `ℓ` are real-analytic in the weights at
a parameter at which no row of `h_0, …, h_ℓ` vanishes. -/
private theorem analyticAt_act_dr (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) (x : Matrix T dIn ℝ)
    (ℓ : Fin L)
    (h : ∀ i : Fin (L + 1), i ≤ ℓ.castSucc →
      ∀ t, hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x i t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut =>
      (rmsNorm 0 (hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ' x ℓ.castSucc) * θ'.read ℓ :
        Matrix T (hid ℓ) ℝ).map σ) θ := by
  have hh := analyticAt_hidden_res_dr hσa θ x ℓ.castSucc fun i hi => h i hi.le
  have hN := analyticAt_rmsNorm_zero_comp_dr hh (h ℓ.castSucc le_rfl)
  exact analyticAt_map_dr hσa (analyticAt_matMul_dr hN (analyticAt_read_dr θ ℓ))

/-- Helper, the residual twin of `analyticAt_eval_rmsNorm_zero`: the output at `x` is analytic in
the weights at a parameter at which no row of a hidden state of `x` vanishes. -/
private theorem analyticAt_eval_res_dr (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ (i : Fin (L + 1)) (t : T), hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x i t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut =>
      eval (Arch.mlp σ (rmsNorm 0) hid) 1 θ' x) θ := by
  -- `h_L` is analytic at `θ`, and `N_0` is analytic at `h_L(θ)` (no zero row)
  have hh := analyticAt_hidden_res_dr hσa θ x (Fin.last L) fun i _ => h i
  have hN := analyticAt_rmsNorm_zero_comp_dr hh (h (Fin.last L))
  -- the output `N_0(h_L) D`
  exact analyticAt_matMul_dr hN (analyticAt_D_dr θ)

/-! ### The derivative along the write -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a nonzero row vector `v` times a matrix reaches every row vector `y`. -/
private theorem exists_vecMul_eq_dr {m n : Type*} [Fintype m] (v : m → ℝ) (hv : v ≠ 0)
    (y : n → ℝ) : ∃ M : Matrix m n ℝ, v ᵥ* M = y := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h0 => hv (dotProduct_self_eq_zero.1 h0)
  refine ⟨Matrix.of fun i j => (v ⬝ᵥ v)⁻¹ * v i * y j, ?_⟩
  funext j
  have e : (v ᵥ* Matrix.of fun i j => (v ⬝ᵥ v)⁻¹ * v i * y j) j
      = ((v ⬝ᵥ v)⁻¹ * y j) * ∑ i, v i * v i := by
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← dotProduct, mul_comm, ← mul_assoc, mul_inv_cancel₀ hvv, one_mul]

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_dr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: if `G` is differentiable at `θ = γ(0)`, `γ` has the velocity `η` at `0`, and
`G (γ s) = a + s y`, then `𝐃G(θ) η = y`. -/
private theorem fderiv_apply_eq_of_line_dr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {θ η : E} {a y : F} (γ : ℝ → E)
    (hG : DifferentiableAt ℝ G θ) (hγ : HasDerivAt γ η 0) (hγ0 : γ 0 = θ)
    (hline : ∀ s : ℝ, G (γ s) = a + s • y) :
    fderiv ℝ G θ η = y := by
  -- the chain rule
  have h1 : HasDerivAt (fun s : ℝ => G (γ s)) (fderiv ℝ G θ η) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  -- the explicit formula
  have h2 : HasDerivAt (fun s : ℝ => G (γ s)) y 0 := by
    have e : (fun s : ℝ => G (γ s)) = fun s => a + s • y := funext hline
    rw [e]
    exact hasDerivAt_line_dr a y
  exact h1.unique h2

omit [Fintype T] [Fintype dOut] in
/-- Helper, "where `h_ℓ = 0`, `w̃_ℓ V^ℓ = −h_{ℓ−1} ≠ 0`, so `w̃_ℓ ≠ 0`": if row `t` of `h_ℓ` is not
zero and row `t` of `h_{ℓ+1}` is zero, then row `t` of `w̃ = σ(N_0(h_ℓ) W^ℓ)` is not zero. -/
private theorem act_row_ne_zero_dr
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) (x : Matrix T dIn ℝ)
    (ℓ : Fin L) (t : T) (hℓ : hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.castSucc t ≠ 0)
    (h0 : hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.succ t = 0) :
    ((rmsNorm 0 (hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.castSucc) * θ.read ℓ :
      Matrix T (hid ℓ) ℝ).map σ) t ≠ 0 := by
  obtain ⟨P, hP⟩ : ∃ P, (rmsNorm 0 (hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.castSucc) *
      θ.read ℓ : Matrix T (hid ℓ) ℝ) = P := ⟨_, rfl⟩
  rw [hP]
  intro hw
  apply hℓ
  -- row `t` of `h_{ℓ+1} = h_ℓ + w̃ V` is `(h_ℓ)_t + w̃_t V = (h_ℓ)_t`
  have e : hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.succ t
      = hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.castSucc t + (P.map σ) t ᵥ* θ.write ℓ := by
    rw [hidden_succ, Pi.one_apply, Matrix.mul_one, hP, ← Matrix.mul_apply_eq_vecMul]
    rfl
  rw [e, hw, Matrix.zero_vecMul, add_zero] at h0
  exact h0

/-- Helper, "the derivative of `h_ℓ` along `V^ℓ` is onto": at a parameter at which no row of
`h_0, …, h_ℓ` vanishes and row `t` of `w̃ = σ(N_0(h_ℓ) W^ℓ)` is not zero, the derivative in the
weights of row `t` of `h_{ℓ+1}` is onto. -/
private theorem surjective_fderiv_hidden_succ_res_dr (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) (x : Matrix T dIn ℝ)
    (ℓ : Fin L) (t : T)
    (h : ∀ i : Fin (L + 1), i ≤ ℓ.castSucc →
      ∀ t, hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x i t ≠ 0)
    (hw : ((rmsNorm 0 (hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.castSucc) * θ.read ℓ :
      Matrix T (hid ℓ) ℝ).map σ) t ≠ 0) :
    Function.Surjective
      (fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut =>
        hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ' x ℓ.succ t) θ) := by
  intro y
  -- `P = N_0(h_ℓ) W` at `θ`; `w̃_t = σ(P)_t ≠ 0`, so `w̃_t δV = y` for some `δV`
  obtain ⟨P, hP⟩ : ∃ P, (rmsNorm 0 (hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.castSucc) *
      θ.read ℓ : Matrix T (hid ℓ) ℝ) = P := ⟨_, rfl⟩
  rw [hP] at hw
  obtain ⟨δV, hδV⟩ := exists_vecMul_eq_dr _ hw y
  -- the direction `η` that changes only the write of block `ℓ`, by `δV`
  obtain ⟨η, hηE, hηr, hηw, hηw'⟩ :
      ∃ η : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut,
        η.E = 0 ∧ (∀ ℓ', η.read ℓ' = 0) ∧ (∀ ℓ', ℓ' ≠ ℓ → η.write ℓ' = 0) ∧ η.write ℓ = δV :=
    ⟨⟨0, 0, Pi.single (M := fun ℓ' => Matrix (hid ℓ') d ℝ) ℓ δV, 0⟩, rfl, fun _ => rfl,
      fun _ hne => Pi.single_eq_of_ne (M := fun ℓ' => Matrix (hid ℓ') d ℝ) hne δV,
      Pi.single_eq_same (M := fun ℓ' => Matrix (hid ℓ') d ℝ) ℓ δV⟩
  refine ⟨η, ?_⟩
  -- row `t` of `h_{ℓ+1}` is differentiable at `θ` (it is analytic there)
  have hd := (analyticAt_hidden_res_dr hσa θ x ℓ.succ
    fun i hi => h i (Fin.le_castSucc_iff.2 hi)).differentiableAt
  refine fderiv_apply_eq_of_line_dr
    (a := hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.succ t) (fun s : ℝ => θ + s • η)
    (differentiableAt_pi.1 hd t) (hasDerivAt_line_dr θ η) (by simp) fun s => ?_
  -- along the line, `h_ℓ` does not change: `E` and the blocks before `ℓ` are those of `θ`
  have hc : hidden (Arch.mlp σ (rmsNorm 0) hid) 1 (θ + s • η) x ℓ.castSucc
      = hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.castSucc := by
    refine hidden_congr _ _ _ _ x ℓ.castSucc ?_ (fun ℓ' _ => ?_) (fun ℓ' hℓ' => ?_)
    · rw [Params.add_E, Params.smul_E, hηE, smul_zero, add_zero]
    · rw [Params.add_read, Params.smul_read, hηr ℓ', smul_zero, add_zero]
    · have hne : ℓ' ≠ ℓ := by
        rintro rfl
        exact lt_irrefl _ hℓ'
      rw [Params.add_write, Params.smul_write, hηw ℓ' hne, smul_zero, add_zero]
  -- so `h_{ℓ+1} = h_ℓ 1 + σ(P) (V + s δV) = h_{ℓ+1}(θ) + s σ(P) δV`
  have e : hidden (Arch.mlp σ (rmsNorm 0) hid) 1 (θ + s • η) x ℓ.succ
      = hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.succ + s • (P.map σ * δV) := by
    rw [hidden_succ, hidden_succ, hc, Params.add_read, Params.smul_read, hηr, smul_zero,
      add_zero, Params.add_write, Params.smul_write, hηw', Matrix.mul_add, Matrix.mul_smul,
      ← add_assoc, ← hP]
  -- row `t`: `w̃_t δV = y`
  have hrow : ∀ (M N : Matrix T d ℝ) (c : ℝ), (M + c • N) t = M t + c • N t :=
    fun _ _ _ => rfl
  rw [e, hrow, Matrix.mul_apply_eq_vecMul _ δV, hδV]

/-! ### Open -/

/-- **Lemma 3.3, "`𝒪_X` is open"** (every `𝒪^k`). -/
theorem isOpen_hiddenNonzeroRes (hσa : AnalyticOnNhd ℝ σ Set.univ) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (k : Fin (L + 1)) :
    IsOpen (hiddenNonzeroRes σ hid X k :
      Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)) := by
  -- finitely many conditions, each of which holds near `θ`: `h_j` is continuous at `θ`
  refine isOpen_iff_mem_nhds.2 fun θ hθ => ?_
  have key : ∀ (i : Fin n) (j : Fin (L + 1)) (t : T), ∀ᶠ θ' in nhds θ, j ≤ k →
      hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ' (X i) j t ≠ 0 := by
    intro i j t
    by_cases hj : j ≤ k
    · have ha := analyticAt_pi_iff.1 (analyticAt_hidden_res_dr hσa θ (X i) j
        fun i' hi' => hθ i i' (le_trans hi'.le hj)) t
      exact (ha.continuousAt.eventually_ne (hθ i j hj t)).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hj
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun t => key i j t] with θ' h i j hj t
  exact h i j t hj

/-! ### Measure zero -/

omit [Fintype T] [DecidableEq d] in
/-- Helper (the set `𝒪^0`): if the row `t` of `x` is not zero, the parameters at which the row `t`
of `x E` vanishes form a null set. -/
private theorem measure_embed_row_eq_zero_dr {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] [Nonempty d] (x : Matrix T dIn ℝ) (t : T) (hx : x t ≠ 0) :
    μ {θ : Params A dIn dOut | (x * θ.E) t = 0} = 0 := by
  classical
  let f : Params A dIn dOut →ₗ[ℝ] (d → ℝ) :=
    { toFun := fun θ => (x * θ.E) t
      map_add' := fun θ η => by simp only [Params.add_E, Matrix.mul_add]; rfl
      map_smul' := fun c θ => by simp only [Params.smul_E, Matrix.mul_smul]; rfl }
  let F := LinearMap.toContinuousLinearMap f
  -- onto: put `y / x_{tc}` in the row `c` of `E`, where `x_{tc} ≠ 0`
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hx
    have hc' : x t c ≠ 0 := hc
    refine ⟨⟨Matrix.of fun a b => if a = c then y b / x t c else 0, fun _ => 0, fun _ => 0, 0⟩,
      ?_⟩
    funext b
    show (x * Matrix.of fun a b => if a = c then y b / x t c else 0) t b = y b
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    field_simp
  -- the preimage of the null set `{0}` under a linear map onto `ℝ^d` is null
  have h := measure_inter_preimage_eq_zero_of_surjective_fderiv μ (volume : Measure (d → ℝ)) F
    Set.univ isOpen_univ F.contDiff.contDiffOn (fun θ _ => by rw [F.fderiv]; exact hsurj) {0}
    (measure_singleton 0)
  rw [Set.univ_inter] at h
  exact h

/-- **Lemma 3.3, "its complement has measure zero"** (every `𝒪^k`), for `d ≥ 2` and a batch of
inputs without a zero row. -/
theorem measure_compl_hiddenNonzeroRes (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hd : 2 ≤ Fintype.card d) {n : ℕ} (X : Fin n → Matrix T dIn ℝ) (hX : ∀ i t, X i t ≠ 0)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (k : Fin (L + 1)) :
    μ (hiddenNonzeroRes σ hid X k)ᶜ = 0 := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  induction k using Fin.induction with
  | zero =>
    -- `𝒪⁰` fails only where a row of some `x E` vanishes
    have hsub : (hiddenNonzeroRes σ hid X 0 :
        Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))ᶜ ⊆
        ⋃ i, ⋃ t, {θ | (X i * θ.E) t = 0} := by
      intro θ hθ
      by_contra hne
      refine hθ fun i j hj t h => hne (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨t, ?_⟩⟩)
      obtain rfl : j = 0 := Fin.le_zero_iff.1 hj
      rw [hidden_zero] at h
      exact h
    exact measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun t =>
      measure_embed_row_eq_zero_dr μ (X i) t (hX i t))
  | succ ℓ ih =>
    have hO := isOpen_hiddenNonzeroRes (d := d) (dOut := dOut) (hid := hid) hσa X ℓ.castSucc
    -- `Wt i t`: row `t` of `w̃ = σ(N_0(h_ℓ) W^ℓ)`; `H i t`: row `t` of `h_{ℓ+1}`, at `X i`
    let Wt : Fin n → T → Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut →
        (hid ℓ → ℝ) := fun i t θ =>
      ((rmsNorm 0 (hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ (X i) ℓ.castSucc) * θ.read ℓ :
        Matrix T (hid ℓ) ℝ).map σ) t
    let H : Fin n → T → Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut →
        (d → ℝ) := fun i t θ => hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ (X i) ℓ.succ t
    have hWa : ∀ i t, ∀ θ ∈ hiddenNonzeroRes σ hid X ℓ.castSucc, AnalyticAt ℝ (Wt i t) θ :=
      fun i t θ hθ => analyticAt_pi_iff.1 (analyticAt_act_dr hσa θ (X i) ℓ (hθ i)) t
    have hHa : ∀ i t, ∀ θ ∈ hiddenNonzeroRes σ hid X ℓ.castSucc, AnalyticAt ℝ (H i t) θ :=
      fun i t θ hθ => analyticAt_pi_iff.1 (analyticAt_hidden_res_dr hσa θ (X i) ℓ.succ
        fun i' hi' => hθ i i' (Fin.le_castSucc_iff.2 hi')) t
    -- outside `𝒪^{ℓ+1}` and inside `𝒪^ℓ`: a row of `h_{ℓ+1}` vanishes, and there `w̃_t ≠ 0`
    have hsub : (hiddenNonzeroRes σ hid X ℓ.succ :
        Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))ᶜ ⊆
        (hiddenNonzeroRes σ hid X ℓ.castSucc)ᶜ ∪
          ⋃ i, ⋃ t, (hiddenNonzeroRes σ hid X ℓ.castSucc ∩ Wt i t ⁻¹' {0}ᶜ) ∩
            H i t ⁻¹' {0} := by
      intro θ hθ
      by_cases h0 : θ ∈ hiddenNonzeroRes σ hid X ℓ.castSucc
      · right
        have hex : ∃ i t, H i t θ = 0 := by
          by_contra hne
          refine hθ fun i j hj t => ?_
          rcases hj.lt_or_eq with hlt | rfl
          · exact h0 i j (Fin.le_castSucc_iff.2 hlt) t
          · exact fun h => hne ⟨i, t, h⟩
        obtain ⟨i, t, hH⟩ := hex
        exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨t, ⟨h0,
          act_row_ne_zero_dr θ (X i) ℓ t (h0 i ℓ.castSucc le_rfl t) hH⟩, hH⟩⟩
      · exact Or.inl h0
    refine measure_mono_null hsub (measure_union_null ih
      (measure_iUnion_null fun i => measure_iUnion_null fun t => ?_))
    -- `w̃_t ≠ 0` and the row of `h_{ℓ+1}` vanishes: null, its derivative is onto
    have hU : IsOpen (hiddenNonzeroRes σ hid X ℓ.castSucc ∩ Wt i t ⁻¹' {0}ᶜ :
        Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)) :=
      ContinuousOn.isOpen_inter_preimage
        (fun θ hθ => (hWa i t θ hθ).continuousAt.continuousWithinAt) hO isOpen_compl_singleton
    exact measure_inter_preimage_eq_zero_of_surjective_fderiv μ (volume : Measure (d → ℝ))
      (H i t) _ hU (fun θ hθ => (hHa i t θ hθ.1).contDiffAt.contDiffWithinAt)
      (fun θ hθ => surjective_fderiv_hidden_succ_res_dr hσa θ (X i) ℓ t (hθ.1 i) hθ.2) {0}
      (measure_singleton 0)

/-! ### Connected -/

/-- Helper: removing the zero sets of finitely many conditions, one at a time, from an open
preconnected set `U`, when each removal keeps an open preconnected subset of `U` open and
preconnected. -/
private theorem finset_induction_dr {E ι : Type*} [TopologicalSpace E] {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) (c : ι → Set E)
    (step : ∀ (p : ι) (V : Set E), V ⊆ U → IsOpen V → IsPreconnected V →
      IsOpen (V ∩ c p) ∧ IsPreconnected (V ∩ c p)) (s : Finset ι) :
    IsOpen (U ∩ ⋂ p ∈ s, c p) ∧ IsPreconnected (U ∩ ⋂ p ∈ s, c p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hU, hUc⟩
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert, Set.inter_comm (c a), ← Set.inter_assoc]
    exact step a _ Set.inter_subset_left ih.1 ih.2

omit [Fintype T] [DecidableEq d] in
/-- Helper, the first removal: for a nonzero row `v`, the parameters with `v E = 0` form a subspace
of codimension `d ≥ 2`; removing it from an open preconnected set keeps it open and
preconnected. -/
private theorem removal_zero_dr (hd : 2 ≤ Fintype.card d) (v : dIn → ℝ) (hv : v ≠ 0)
    (U : Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    (hU : IsOpen U) (hUc : IsPreconnected U) :
    IsOpen (U ∩ {θ | v ᵥ* θ.E ≠ 0}) ∧ IsPreconnected (U ∩ {θ | v ᵥ* θ.E ≠ 0}) := by
  classical
  -- the linear map `θ ↦ v E`
  let l : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut →ₗ[ℝ] (d → ℝ) :=
    { toFun := fun θ => v ᵥ* θ.E
      map_add' := fun θ η => Matrix.vecMul_add θ.E η.E v
      map_smul' := fun c θ => Matrix.vecMul_smul v c θ.E }
  let g := LinearMap.toContinuousLinearMap l
  -- it is onto: put `y / v j` in the row `j` of `E`, where `v j ≠ 0`
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    refine ⟨⟨Matrix.of fun a b => if a = j then y b / v j else 0, 0, 0, 0⟩, ?_⟩
    ext b
    simp only [g, l, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.vecMul, dotProduct, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact mul_div_cancel₀ _ hj
  have hset : U ∩ {θ | v ᵥ* θ.E ≠ 0} = U \ {θ | g θ = 0} := rfl
  rw [hset]
  refine ⟨hU.sdiff (isClosed_eq g.continuous continuous_const), ?_⟩
  exact isPreconnected_diff_zeroSet_of_surjective
    (by rw [Module.finrank_fintype_fun_eq_card]; exact hd) hU hUc g
    fun θ _ _ => ⟨g, g.hasStrictFDerivAt, hg⟩

/-- Helper, one removal at block `ℓ`, at the input `x` and the token `t`: on an open preconnected
set `U` of parameters at which no row of `h_0, …, h_ℓ` vanishes at `x`, removing the parameters
with `(h_{ℓ+1})_t = 0` keeps `U` open and preconnected. At such a zero `w̃_t ≠ 0`, so the
derivative of `(h_{ℓ+1})_t` is onto `ℝ^d`, `d ≥ 2`. -/
private theorem removal_succ_dr (hσa : AnalyticOnNhd ℝ σ Set.univ) (hd : 2 ≤ Fintype.card d)
    (ℓ : Fin L) (x : Matrix T dIn ℝ) (t : T)
    (U : Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUO : ∀ θ ∈ U, ∀ i : Fin (L + 1), i ≤ ℓ.castSucc →
      ∀ t, hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x i t ≠ 0) :
    IsOpen (U ∩ {θ | hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.succ t ≠ 0}) ∧
      IsPreconnected (U ∩ {θ | hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ x ℓ.succ t ≠ 0}) := by
  -- `H`: row `t` of the next hidden state, analytic at the points of `U`
  let H : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut → d → ℝ :=
    fun θ' => hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ' x ℓ.succ t
  have hHa : ∀ θ ∈ U, AnalyticAt ℝ H θ := fun θ hθ =>
    analyticAt_pi_iff.mp (analyticAt_hidden_res_dr hσa θ x ℓ.succ
      fun i hi => hUO θ hθ i (Fin.le_castSucc_iff.mpr hi)) t
  have hHc : ContinuousOn H U := fun θ hθ => (hHa θ hθ).continuousAt.continuousWithinAt
  -- the set of the statement is `U` minus the zeros of `H`
  have hset : U ∩ {θ | H θ ≠ 0} = U \ {θ | H θ = 0} := rfl
  show IsOpen (U ∩ {θ | H θ ≠ 0}) ∧ IsPreconnected (U ∩ {θ | H θ ≠ 0})
  rw [hset]
  refine ⟨hHc.isOpen_inter_preimage hU isOpen_compl_singleton, ?_⟩
  -- at a zero of `H` in `U`, `w̃_t ≠ 0`, so the derivative of `H` is onto
  exact isPreconnected_diff_zeroSet_of_surjective
    (by rw [Module.finrank_fintype_fun_eq_card]; exact hd) hU hUc H
    fun θ hθ hH0 => ⟨_, (hHa θ hθ).hasStrictFDerivAt,
      surjective_fderiv_hidden_succ_res_dr hσa θ x ℓ t (hUO θ hθ)
        (act_row_ne_zero_dr θ x ℓ t (hUO θ hθ ℓ.castSucc le_rfl t) hH0)⟩

/-- Helper, "`𝒪_X` is connected", the sets `𝒪^k`: every `𝒪^k` is preconnected. -/
private theorem isPreconnected_hiddenNonzeroRes_dr (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hd : 2 ≤ Fintype.card d) {n : ℕ} (X : Fin n → Matrix T dIn ℝ) (hX : ∀ i t, X i t ≠ 0)
    (k : Fin (L + 1)) :
    IsPreconnected (hiddenNonzeroRes σ hid X k :
      Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)) := by
  induction k using Fin.induction with
  | zero =>
    -- `𝒪^0`: remove the zero sets of the rows `(X i)_t E`, one pair `(i, t)` at a time
    have h := finset_induction_dr isOpen_univ isPreconnected_univ
      (fun p : Fin n × T => {θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut |
        X p.1 p.2 ᵥ* θ.E ≠ 0})
      (fun p V _ hV hVc => removal_zero_dr hd (X p.1 p.2) (hX p.1 p.2) V hV hVc) Finset.univ
    have hO : (hiddenNonzeroRes σ hid X 0 :
        Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)) =
        Set.univ ∩ ⋂ p ∈ (Finset.univ : Finset (Fin n × T)), {θ | X p.1 p.2 ᵥ* θ.E ≠ 0} := by
      ext θ
      simp only [hiddenNonzeroRes, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and,
        Set.mem_iInter, Finset.mem_univ, forall_const, Prod.forall]
      constructor
      · intro hθ i t
        have h0 := hθ i 0 le_rfl t
        rwa [hidden_zero, Matrix.mul_apply_eq_vecMul] at h0
      · intro hθ i j hj t
        rw [Fin.le_zero_iff.mp hj, hidden_zero, Matrix.mul_apply_eq_vecMul]
        exact hθ i t
    rw [hO]
    exact h.2
  | succ ℓ ih =>
    -- `𝒪^{ℓ+1}`: remove from `𝒪^ℓ` the zero sets of the rows `(h_{ℓ+1})_t` at `X i`
    have h := finset_induction_dr (isOpen_hiddenNonzeroRes hσa X ℓ.castSucc) ih
      (fun p : Fin n × T => {θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut |
        hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ (X p.1) ℓ.succ p.2 ≠ 0})
      (fun p V hVU hV hVc => removal_succ_dr hσa hd ℓ (X p.1) p.2 V hV hVc
        fun θ hθ => hVU hθ p.1) Finset.univ
    have hO : (hiddenNonzeroRes σ hid X ℓ.succ :
        Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)) =
        hiddenNonzeroRes σ hid X ℓ.castSucc ∩ ⋂ p ∈ (Finset.univ : Finset (Fin n × T)),
          {θ | hidden (Arch.mlp σ (rmsNorm 0) hid) 1 θ (X p.1) ℓ.succ p.2 ≠ 0} := by
      ext θ
      simp only [hiddenNonzeroRes, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_univ, forall_const, Prod.forall]
      constructor
      · intro hθ
        exact ⟨fun i j hj t => hθ i j (hj.trans (Fin.castSucc_lt_succ (i := ℓ)).le) t,
          fun i t => hθ i ℓ.succ le_rfl t⟩
      · rintro ⟨hθ, hθ'⟩ i j hj t
        rcases hj.lt_or_eq with hj | rfl
        · exact hθ i j (Fin.le_castSucc_iff.mpr hj) t
        · exact hθ' i t
    rw [hO]
    exact h.2

/-- **Lemma 3.3, "`𝒪_X` is […] connected"**, for `d ≥ 2` and a batch of inputs without a zero row
(openness: `isOpen_hiddenNonzeroRes`). -/
theorem isConnected_hiddenNonzeroRes (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hd : 2 ≤ Fintype.card d) {n : ℕ} (X : Fin n → Matrix T dIn ℝ) (hX : ∀ i t, X i t ≠ 0) :
    IsConnected (hiddenNonzeroRes σ hid X (Fin.last L) :
      Set (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)) := by
  refine ⟨?_, isPreconnected_hiddenNonzeroRes_dr hσa hd X hX _⟩
  -- not empty: its complement is null for an additive Haar measure, the whole space is not
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 := measure_compl_hiddenNonzeroRes hσa hd X hX
    (Measure.addHaar : Measure (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut))
    (Fin.last L)
  rw [hne, Set.compl_empty] at h0
  exact (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' h0

/-- **Lemma 3.3, "the outputs on `X` are real-analytic on `𝒪_X`".** -/
theorem analyticOnNhd_evalBatch_hiddenNonzeroRes (hσa : AnalyticOnNhd ℝ σ Set.univ) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ
      (evalBatch (Arch.mlp σ (rmsNorm 0) hid) 1 X :
        Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut →
          Fin n → Matrix T dOut ℝ)
      (hiddenNonzeroRes σ hid X (Fin.last L)) := by
  -- at a point of `𝒪^L` no row of a hidden state vanishes, so each output is analytic there
  intro θ hθ
  exact AnalyticAt.pi fun i => analyticAt_eval_res_dr hσa θ (X i)
    fun j t => hθ i j (Fin.le_last j) t

end Skips
