import SkipsLean.Residual.SmallWritesRMSZero
import SkipsLean.Residual.DomainZeroResidual
import SkipsLean.OneBlock.GeluSphereParallel
import SkipsLean.Dimension.UpperBoundResidualRMSNormZero
import SkipsLean.Dimension.GenericRankOn
import SkipsLean.Residual.SmallParameterOn
import SkipsLean.Activations.Analytic

/-!
# Residual GELU networks under pre-RMSNorm with `ε = 0`, at any depth

Note of 21 December 2026 ("GELU networks: the two cases left open"), Theorem B: "Let
`d_in, d_out ≥ d_model ≥ 2`, and consider residual pre-RMSNorm networks with `ε = 0` and without
biases whose `L ≥ 1` blocks are GELU blocks of any widths. At generic parameters the functional
dimension is `P − d_model(d_model − 1)/2 − 1`."

The proof (Section 3.1 of the note): "Choose `E` and `D` of rank `d_model`, reads whose `Q`
columns, all blocks together, are `c_j = ±e_1 + ε_j` as after Lemma 3.2, and writes with no zero
row. By Lemma 3.2, `𝒱(W, V) = {0}`, and by Lemma 3.1 the Jacobian at `θ_τ`, for a small `τ ≠ 0`,
has the rank `P − d_model(d_model − 1)/2 − 1` on a finite batch `X` of nonzero inputs, with
`θ_τ ∈ 𝒪_X`. A minor of this size is real-analytic on the connected set `𝒪_X` and not zero at
`θ_τ`, so with Lemma 3.3 the rank on `X` is at least this value at almost every parameter. Where
`E` has rank `d_model` it is at most this value on every batch." (Reads whose columns are
positive multiples `a_j e_1` with distinct `a_j` satisfy Lemma 3.2 as well, with `ξ₀ = e_1` and
`ξ'₀ = e_2`.) The upper bound is `ae_funDim_add_le_residual_rmsNorm_zero`
(`Dimension/UpperBoundResidualRMSNormZero.lean`).

Stated here: a parameter and a batch with this rank, as in `Depth/GeluZeroBatch.lean` for the
skipless case, and the theorem for every additive Haar measure, with at least one token. Lean's
`funDim` is that of the total network (RMSNorm with `ε = 0` is `0` at a zero row). Also stated
here: "The rank" of Lemma 3.1 kept on one batch
(`exists_batch_eventually_smallWrites_rmsNorm_zero`), which `Residual/SmallWritesRMSZeroMlp.lean`
uses for the lemma in its own form.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

section batch

open Filter Topology

/-! ### Helpers: the network at `θ_τ` (copies of private helpers of `SmallWritesNorm.lean`) -/

section rank

variable (A : Arch T d L) (θ : Params A dIn dOut)

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_E_tb (τ : ℝ) : (θ.smallWrites τ).E = θ.E := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_read_tb (τ : ℝ) (ℓ : Fin L) :
    (θ.smallWrites τ).read ℓ = θ.read ℓ := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_write_tb (τ : ℝ) (ℓ : Fin L) :
    (θ.smallWrites τ).write ℓ = τ • θ.write ℓ := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem smallWrites_D_tb (τ : ℝ) : (θ.smallWrites τ).D = θ.D := rfl

omit [Fintype T] [Fintype dOut] in
/-- Helper: the residual step at `θ_τ`, `h_{k+1} = h_k + τ (f_k(χ(h_k) W_read^k) W_write^k)`. -/
private theorem hidden_smallWrites_succ_tb (x : Matrix T dIn ℝ) (τ : ℝ) (k : Fin L) :
    hidden A 1 (θ.smallWrites τ) x k.succ = hidden A 1 (θ.smallWrites τ) x k.castSucc
      + τ • (A.f k (A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc) * θ.read k) * θ.write k) := by
  rw [hidden_succ, Pi.one_apply, Matrix.mul_one, smallWrites_read_tb, smallWrites_write_tb,
    Matrix.mul_smul]

omit [Fintype T] [Fintype dOut] in
/-- Helper: at `τ = 0` every hidden state is `x E`. -/
private theorem hidden_smallWrites_zero_tb (x : Matrix T dIn ℝ) (k : Fin (L + 1)) :
    hidden A 1 (θ.smallWrites 0) x k = x * θ.E := by
  induction k using Fin.induction with
  | zero => rw [hidden_zero, smallWrites_E_tb]
  | succ k ih => rw [hidden_smallWrites_succ_tb A θ, ih, zero_smul, add_zero]

/-- Helper: the derivative at `0` of `τ ↦ τ g(τ)`, for `g` continuous at `0`, is `g(0)`. -/
private theorem hasDerivAt_smul_self_tb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContinuousAt g 0) : HasDerivAt (fun τ : ℝ => τ • g τ) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Tendsto.congr' ?_ (hg.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- Helper: a sum over the blocks before `k + 1` is the sum over the blocks before `k` plus the
term of block `k`. -/
private theorem sum_ite_lt_succ_tb {M : Type*} [AddCommMonoid M] {m : ℕ} (a : Fin m → M)
    (k : Fin m) :
    (∑ ℓ : Fin m, if (ℓ : ℕ) < (k : ℕ) + 1 then a ℓ else 0)
      = (∑ ℓ : Fin m, if (ℓ : ℕ) < (k : ℕ) then a ℓ else 0) + a k := by
  have h : ∀ ℓ : Fin m, (if (ℓ : ℕ) < (k : ℕ) + 1 then a ℓ else 0)
      = (if (ℓ : ℕ) < (k : ℕ) then a ℓ else 0) + (if ℓ = k then a ℓ else 0) := by
    intro ℓ
    by_cases h1 : (ℓ : ℕ) < k
    · have h2 : ℓ ≠ k := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      have h3 : (ℓ : ℕ) < k + 1 := by omega
      simp only [h1, h2, h3, ite_true, ite_false, add_zero]
    · by_cases h2 : ℓ = k
      · subst h2
        simp only [lt_add_iff_pos_right, Order.lt_one_iff, ↓reduceIte, lt_self_iff_false, zero_add]
      · have h3 : ¬ (ℓ : ℕ) < k + 1 := fun h => h2 (Fin.ext (by omega))
        simp only [h1, h2, h3, ite_false, add_zero]
  rw [Finset.sum_congr rfl fun ℓ _ => h ℓ, Finset.sum_add_distrib]
  simp only [Fin.val_fin_lt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [Fintype dOut] in
/-- Helper: the derivative at `τ = 0` of the hidden state `h_k` at `θ_τ` is the sum over the
blocks `ℓ < k` of `f_ℓ(χ(x E) W_read^ℓ) W_write^ℓ`, when `χ` is continuous at `x E` (it need
not be continuous elsewhere). -/
private theorem hasDerivAt_hidden_smallWrites_tb (x : Matrix T dIn ℝ)
    (hχ : ContinuousAt A.χ (x * θ.E)) (hf : ∀ ℓ, Continuous (A.f ℓ)) (k : Fin (L + 1)) :
    HasDerivAt (fun τ : ℝ => hidden A 1 (θ.smallWrites τ) x k)
      (∑ ℓ : Fin L, if (ℓ : ℕ) < (k : ℕ)
        then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0) 0 := by
  induction k using Fin.induction with
  | zero =>
    -- `h_0 = x E` does not depend on `τ`
    simp only [hidden_zero, smallWrites_E_tb, Fin.val_zero, Nat.not_lt_zero, ite_false,
      Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    -- `h_{k+1}(τ) = h_k(τ) + τ g(τ)`, and the derivative of `τ g(τ)` at `0` is `g(0)`
    simp only [hidden_smallWrites_succ_tb A θ]
    -- `g` is continuous at `0`: `h_k` is (it has a derivative), and `χ` is at `h_k(0) = x E`
    have hχk : ContinuousAt (fun τ : ℝ => A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc)) 0 :=
      ContinuousAt.comp_of_eq hχ ih.continuousAt (hidden_smallWrites_zero_tb A θ x _)
    have hg : ContinuousAt (fun τ : ℝ =>
        A.f k (A.χ (hidden A 1 (θ.smallWrites τ) x k.castSucc) * θ.read k) * θ.write k) 0 := by
      have h1 : Continuous fun M : Matrix T d ℝ => A.f k (M * θ.read k) * θ.write k :=
        ((hf k).comp (continuous_id.matrix_mul continuous_const)).matrix_mul continuous_const
      exact h1.continuousAt.comp hχk
    have h2 := ih.add (hasDerivAt_smul_self_tb hg)
    -- `g(0)` is the term of block `k` at `h_k(0) = x E`
    have hv : (∑ ℓ : Fin L, if (ℓ : ℕ) < (k.castSucc : ℕ)
          then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0)
        + A.f k (A.χ (hidden A 1 (θ.smallWrites 0) x k.castSucc) * θ.read k) * θ.write k
        = ∑ ℓ : Fin L, if (ℓ : ℕ) < (k.succ : ℕ)
          then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0 := by
      rw [hidden_smallWrites_zero_tb A θ, Fin.val_succ, Fin.val_castSucc]
      exact (sum_ite_lt_succ_tb (fun ℓ => A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ) k).symm
    rw [hv] at h2
    exact h2

/-- Helper: `y ↦ y M`, as a continuous linear map. -/
private noncomputable def mulRightCLM_tb {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix n p ℝ) : Matrix m n ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X * M, map_add' := fun X Y => Matrix.add_mul X Y M,
      map_smul' := fun c X => Matrix.smul_mul c X M }

/-- Helper: the term of order `τ` of the output at `θ_τ`, when `χ` is differentiable at `x E`:
the derivative of `τ ↦ F_{θ_τ}(x)` at `τ = 0` is `𝐃χ(x E)(∑_ℓ f_ℓ(χ(x E) W_read^ℓ) W_write^ℓ) D`. -/
private theorem hasDerivAt_eval_smallWrites_tb (x : Matrix T dIn ℝ)
    (hχ : DifferentiableAt ℝ A.χ (x * θ.E)) (hf : ∀ ℓ, Continuous (A.f ℓ)) :
    HasDerivAt (fun τ : ℝ => eval A 1 (θ.smallWrites τ) x)
      (fderiv ℝ A.χ (x * θ.E) (∑ ℓ, A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ) * θ.D) 0 := by
  -- the derivative of the last hidden state: every block is before `L`
  have hL := hasDerivAt_hidden_smallWrites_tb A θ x hχ.continuousAt hf (Fin.last L)
  have hsum : (∑ ℓ : Fin L, if (ℓ : ℕ) < ((Fin.last L : Fin (L + 1)) : ℕ)
      then A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ else 0)
        = ∑ ℓ, A.f ℓ (A.χ (x * θ.E) * θ.read ℓ) * θ.write ℓ :=
    Finset.sum_congr rfl fun ℓ _ => by simp only [Fin.val_last, ℓ.isLt, ↓reduceIte]
  rw [hsum] at hL
  -- the chain rule through `χ` at `h_L(0) = x E`
  have h1 := hχ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL
    (hidden_smallWrites_zero_tb A θ x (Fin.last L)).symm
  -- the output is `χ(h_L) D`, and `y ↦ y D` is linear
  have hc := (mulRightCLM_tb (m := T) θ.D).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  simp only [eval, smallWrites_D_tb]
  exact hc

/-! ### Helpers for the rank: derivatives in the parameters -/

/-- Helper: matrix multiplication as a continuous bilinear map. -/
private noncomputable def mulB_tb (m n p : Type*) [Fintype m] [Fintype n] [Fintype p] :
    Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
        Matrix.mul_add (fun c a b => Matrix.mul_smul a c b))

/-- Helper: the product rule for matrix-valued maps, with the value of the derivative,
`(f g)' v = f' v g + f g' v`. -/
private theorem hasFDerivAt_mul_tb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℝ}
    {g : E → Matrix n p ℝ} {f' : E →L[ℝ] Matrix m n ℝ} {g' : E →L[ℝ] Matrix n p ℝ} {y : E}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) :
    ∃ h' : E →L[ℝ] Matrix m p ℝ, HasFDerivAt (fun z => f z * g z) h' y ∧
      ∀ v, h' v = f' v * g y + f y * g' v := by
  have h := (mulB_tb m n p).hasFDerivAt_of_bilinear hf hg
  refine ⟨_, h, fun v => ?_⟩
  show f y * g' v + f' v * g y = _
  exact add_comm _ _

/-- Helper: the product rule for matrix-valued maps of a real number,
`(f g)' = f' g + f g'`. -/
private theorem hasDerivAt_mul_tb {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ}
    {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun z => f z * g z) (f' * g s + f s * g') s := by
  obtain ⟨h', hh, hv⟩ := hasFDerivAt_mul_tb hf.hasFDerivAt hg.hasFDerivAt
  refine hh.hasDerivAt.congr_deriv ?_
  rw [hv, ContinuousLinearMap.toSpanSingleton_apply_one,
    ContinuousLinearMap.toSpanSingleton_apply_one]

/-- Helper: the embedding, as a continuous linear map of the parameters. -/
private noncomputable def clmE_tb : Params A dIn dOut →L[ℝ] Matrix dIn d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: the readout, as a continuous linear map of the parameters. -/
private noncomputable def clmD_tb : Params A dIn dOut →L[ℝ] Matrix d dOut ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: the read of block `ℓ`, as a continuous linear map of the parameters. -/
private noncomputable def clmRead_tb (ℓ : Fin L) :
    Params A dIn dOut →L[ℝ] Matrix d (A.r ℓ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: the write of block `ℓ`, as a continuous linear map of the parameters. -/
private noncomputable def clmWrite_tb (ℓ : Fin L) :
    Params A dIn dOut →L[ℝ] Matrix (A.w ℓ) d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ' => θ'.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmE_tb_apply (v : Params A dIn dOut) : clmE_tb A v = v.E := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmD_tb_apply (v : Params A dIn dOut) : clmD_tb A v = v.D := rfl

omit [DecidableEq d] in
/-- Helper: the derivative of `θ' ↦ χ(x E') D'` at `θ` along `v` is
`𝐃χ(x E)(x v_E) D + χ(x E) v_D`, when `χ` is differentiable at `x E`. -/
private theorem hasFDerivAt_chiED_tb (x : Matrix T dIn ℝ)
    (hχ : DifferentiableAt ℝ A.χ (x * θ.E)) :
    ∃ g' : Params A dIn dOut →L[ℝ] Matrix T dOut ℝ,
      HasFDerivAt (fun θ' : Params A dIn dOut => A.χ (x * θ'.E) * θ'.D) g' θ ∧
        ∀ v, g' v = fderiv ℝ A.χ (x * θ.E) (x * v.E) * θ.D + A.χ (x * θ.E) * v.D := by
  -- `θ' ↦ x E'`
  obtain ⟨a', ha, hav⟩ := hasFDerivAt_mul_tb (hasFDerivAt_const x θ) (clmE_tb A).hasFDerivAt
  have hxE : HasFDerivAt (fun θ' : Params A dIn dOut => x * θ'.E) a' θ := ha
  -- the chain rule through `χ`
  have hc := hχ.hasFDerivAt.comp θ hxE
  have hc' : HasFDerivAt (fun θ' : Params A dIn dOut => A.χ (x * θ'.E))
      ((fderiv ℝ A.χ (x * θ.E)).comp a') θ := hc
  -- the product with `D'`
  obtain ⟨b', hb, hbv⟩ := hasFDerivAt_mul_tb hc' (clmD_tb A).hasFDerivAt
  refine ⟨b', hb, fun v => ?_⟩
  rw [hbv, ContinuousLinearMap.comp_apply, hav]
  simp only [clmE_tb_apply, clmD_tb_apply, _root_.zero_apply, Matrix.zero_mul, zero_add]

omit [DecidableEq d] in
/-- Helper: along a line in the read and the write of block `ℓ`, at a fixed input `n`, the
derivative at `0` of `s ↦ f_ℓ(n (R + s R')) (W + s W')` is `𝐃f_ℓ(n R)(n R') W + f_ℓ(n R) W'`. -/
private theorem hasDerivAt_block_line_tb (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (n : Matrix T d ℝ) (ℓ : Fin L) (R R' : Matrix d (A.r ℓ) ℝ) (W W' : Matrix (A.w ℓ) d ℝ) :
    HasDerivAt (fun s : ℝ => A.f ℓ (n * (R + s • R')) * (W + s • W'))
      (fderiv ℝ (A.f ℓ) (n * R) (n * R') * W + A.f ℓ (n * R) * W') 0 := by
  have hR : HasDerivAt (fun s : ℝ => R + s • R') ((1 : ℝ) • R') 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const R').const_add R
  have hW : HasDerivAt (fun s : ℝ => W + s • W') ((1 : ℝ) • W') 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const W').const_add W
  have hnR : HasDerivAt (fun s : ℝ => n * (R + s • R')) (n * R') 0 := by
    refine (hasDerivAt_mul_tb (hasDerivAt_const (0 : ℝ) n) hR).congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, one_smul]
  have hfl : HasFDerivAt (A.f ℓ) (fderiv ℝ (A.f ℓ) (n * R)) (n * R) := (hf ℓ _).hasFDerivAt
  have hc := hfl.comp_hasDerivAt_of_eq (0 : ℝ) hnR (by rw [zero_smul, add_zero])
  have hp := hasDerivAt_mul_tb hc hW
  refine hp.congr_deriv ?_
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul]
  rfl

/-! ### Helpers for the rank: the maps of the small-parameter lemma -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem sub_E_tb (v w : Params A dIn dOut) : (v - w).E = v.E - w.E := rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
@[simp] private theorem sub_D_tb (v w : Params A dIn dOut) : (v - w).D = v.D - w.D := rfl

/-- Helper: the part `π η = (0, η_read, η_write, 0)` of a direction, as a linear map. -/
private def linPi_tb : Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun η := ⟨0, η.read, η.write, 0⟩
  map_add' _ _ := Params.ext' (add_zero 0).symm (fun _ => rfl) (fun _ => rfl) (add_zero 0).symm
  map_smul' c _ := Params.ext' (smul_zero c).symm (fun _ => rfl) (fun _ => rfl) (smul_zero c).symm

/-- Helper: `π` as a continuous linear map. -/
private noncomputable def clmPi_tb : Params A dIn dOut →L[ℝ] Params A dIn dOut :=
  LinearMap.toContinuousLinearMap (linPi_tb A)

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_tb_E (η : Params A dIn dOut) : (clmPi_tb A η).E = 0 := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_tb_read (η : Params A dIn dOut) (ℓ : Fin L) :
    (clmPi_tb A η).read ℓ = η.read ℓ := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_tb_write (η : Params A dIn dOut) (ℓ : Fin L) :
    (clmPi_tb A η).write ℓ = η.write ℓ := rfl

omit [Fintype T] [DecidableEq d] in
@[simp] private theorem clmPi_tb_D (η : Params A dIn dOut) : (clmPi_tb A η).D = 0 := rfl

/-- Helper: the writes `η ↦ (0, 0, η_write, 0)`, as a linear map. -/
private def linW_tb : Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun η := ⟨0, fun _ => 0, η.write, 0⟩
  map_add' _ _ := Params.ext' (add_zero 0).symm (fun _ => (add_zero 0).symm) (fun _ => rfl)
    (add_zero 0).symm
  map_smul' c _ := Params.ext' (smul_zero c).symm (fun _ => (smul_zero c).symm) (fun _ => rfl)
    (smul_zero c).symm

/-- Helper: `θ' ↦ θ'_τ` as a linear map, for a fixed `τ`. -/
private def linSmall_tb (τ : ℝ) : Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun θ' := θ'.smallWrites τ
  map_add' _ _ := Params.ext' rfl (fun _ => rfl) (fun _ => smul_add τ _ _) rfl
  map_smul' c _ := Params.ext' rfl (fun _ => rfl) (fun _ => smul_comm τ c _) rfl

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `θ'_τ = (θ' - W θ') + τ W θ'`, with `W θ' = (0, 0, θ'_write, 0)`. -/
private theorem smallWrites_eq_tb (τ : ℝ) (θ' : Params A dIn dOut) :
    θ'.smallWrites τ = (θ' - linW_tb A θ') + τ • linW_tb A θ' := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · show θ'.E = θ'.E - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]
  · show θ'.read ℓ = θ'.read ℓ - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]
  · show τ • θ'.write ℓ = θ'.write ℓ - θ'.write ℓ + τ • θ'.write ℓ
    rw [sub_self, zero_add]
  · show θ'.D = θ'.D - 0 + τ • 0
    rw [sub_zero, smul_zero, add_zero]

/-- Helper: `η ↦ J_0 η` at one input `x` is linear in `η`. -/
private noncomputable def limitLin_tb (x : Matrix T dIn ℝ) :
    Params A dIn dOut →ₗ[ℝ] Matrix T dOut ℝ where
  toFun η := smallWritesLimitNorm A θ η x
  map_add' η η' := by
    simp only [smallWritesLimitNorm, Params.add_E, Params.add_D, Params.add_read,
      Params.add_write, Matrix.add_mul, Matrix.mul_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c η := by
    simp only [smallWritesLimitNorm, Params.smul_E, Params.smul_D, Params.smul_read,
      Params.smul_write, Matrix.smul_mul, Matrix.mul_smul, map_smul, ← Finset.smul_sum,
      ← smul_add, RingHom.id_apply]

/-- Helper (kernel stabilisation): for a family of linear maps on a finite-dimensional space,
finitely many of them have the common kernel of all of them. -/
private theorem exists_batch_ker_tb {ι P F : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup F] [Module ℝ F] (Λ : ι → P →ₗ[ℝ] F) :
    ∃ (n : ℕ) (X : Fin n → ι), ∀ η, (∀ i, Λ (X i) η = 0) → ∀ x, Λ x η = 0 := by
  -- the common kernel of a batch
  let K : ∀ n : ℕ, (Fin n → ι) → Submodule ℝ P := fun n X => ⨅ i, LinearMap.ker (Λ (X i))
  have hmem : ∀ n (X : Fin n → ι) η, η ∈ K n X ↔ ∀ i, Λ (X i) η = 0 := by
    intro n X η
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  -- a batch whose common kernel has least dimension
  obtain ⟨n, X, hX⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ (n : ℕ) (X : Fin n → ι),
      k = Module.finrank ℝ (K n X)}) ⟨_, 0, Fin.elim0, rfl⟩
  refine ⟨n, X, fun η hη x => ?_⟩
  -- adding the input `x` can only shrink the kernel, and not its dimension: it stays the same
  have hle : K (n + 1) (Fin.cons x X) ≤ K n X := by
    intro ξ hξ
    rw [hmem] at hξ ⊢
    intro i
    simpa only [Fin.cons_succ] using hξ i.succ
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [← hX]
    exact Nat.sInf_le ⟨n + 1, Fin.cons x X, rfl⟩)
  have hηK : η ∈ K (n + 1) (Fin.cons x X) := by
    rw [heq, hmem]
    exact hη
  rw [hmem] at hηK
  simpa only [Fin.cons_zero] using hηK 0

/-- Helper: if `(τ, θ') ↦ G τ θ'` is `C²` at `(0, θ)`, then `θ' ↦ ∂_τ G(0, θ')` is differentiable
at `θ`. -/
private theorem differentiableAt_deriv_tb {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : ℝ → P → Y) (θ : P)
    (hG : ContDiffAt ℝ 2 (fun p : ℝ × P => G p.1 p.2) ((0 : ℝ), θ)) :
    DifferentiableAt ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ := by
  set F : ℝ × P → Y := fun p => G p.1 p.2 with hF
  -- `F` is differentiable near `(0, θ)`, so near `θ`, `∂_τ G(0, θ') = D F(0, θ') (1, 0)`
  have hin : Continuous fun θ' : P => ((0 : ℝ), θ') := continuous_const.prodMk continuous_id
  have hev : ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ F ((0 : ℝ), θ') :=
    hin.continuousAt.eventually ((hG.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have h2 : (fun θ' => fderiv ℝ F ((0 : ℝ), θ') ((1 : ℝ), (0 : P)))
      =ᶠ[𝓝 θ] fun θ' => deriv (fun τ => G τ θ') 0 := by
    filter_upwards [hev] with θ' hθ'
    have hl : HasDerivAt (fun τ : ℝ => (τ, θ')) ((1 : ℝ), (0 : P)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ')
    have hc := hθ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    exact hc.deriv.symm
  -- `θ' ↦ D F(0, θ')` is differentiable at `θ`, since `F` is `C²` at `(0, θ)`
  have hA1 : ContDiffAt ℝ 1 (fderiv ℝ F) ((0 : ℝ), θ) := hG.fderiv_right (by norm_num)
  have hd := (hA1.differentiableAt (by norm_num)).comp θ
    ((differentiableAt_const _).prodMk differentiableAt_id)
  exact (hd.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq h2.symm

/-- Helper: the derivative of a differentiable map along `v` is the derivative at `0` of the map
on the line `s ↦ θ + s v`. -/
private theorem fderiv_apply_eq_of_line_tb {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Φ : P → Y} {θ v : P} {y : Y}
    (hΦ : DifferentiableAt ℝ Φ θ) (hl : HasDerivAt (fun s : ℝ => Φ (θ + s • v)) y 0) :
    fderiv ℝ Φ θ v = y := by
  have hline : HasDerivAt (fun s : ℝ => θ + s • v) ((1 : ℝ) • v) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add θ
  have hc := hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by rw [zero_smul, add_zero])
  rw [one_smul] at hc
  exact hc.unique hl

/-! ### Helpers for the rank: analyticity away from the zero rows -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_tb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => f y * g y) y := by
  have hB : (fun y => f y * g y) = fun y => mulB_tb m n p (f y) (g y) := rfl
  rw [hB]
  exact ((mulB_tb m n p).analyticAt_bilinear (f y, g y)).comp₂ hf hg

/-- Helper: under pre-RMSNorm with `ε = 0`, for analytic blocks, the output at `x` is analytic in
the parameters at `θ₀` if no hidden state of `x` at `θ₀` has a zero row. -/
private theorem analyticAt_eval_tb (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ₀ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (h : ∀ k t, hidden A 1 θ₀ x k t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => eval A 1 θ' x) θ₀ := by
  -- the weights are linear functions of the parameters
  have hE : AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.E) θ₀ :=
    (clmE_tb A (dIn := dIn) (dOut := dOut)).analyticAt θ₀
  have hD : AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.D) θ₀ :=
    (clmD_tb A (dIn := dIn) (dOut := dOut)).analyticAt θ₀
  have hr : ∀ ℓ, AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.read ℓ) θ₀ := fun ℓ =>
    (clmRead_tb A (dIn := dIn) (dOut := dOut) ℓ).analyticAt θ₀
  have hw : ∀ ℓ, AnalyticAt ℝ (fun θ' : Params A dIn dOut => θ'.write ℓ) θ₀ := fun ℓ =>
    (clmWrite_tb A (dIn := dIn) (dOut := dOut) ℓ).analyticAt θ₀
  -- `χ = N_0` after a hidden state: analytic, as that hidden state has no zero row at `θ₀`
  have hN : ∀ k, AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 1 θ' x k) θ₀ →
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 1 θ' x k)) θ₀ := by
    intro k hk
    rw [hA]
    exact (analyticAt_rmsNorm_zero _ (h k)).comp
      (f := fun θ' : Params A dIn dOut => hidden A 1 θ' x k) hk
  -- every hidden state is analytic at `θ₀`, by induction
  have hh : ∀ k : Fin (L + 1),
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 1 θ' x k) θ₀ := by
    intro k
    induction k using Fin.induction with
    | zero =>
      simp only [hidden_zero]
      exact analyticAt_matMul_tb analyticAt_const hE
    | succ k ih =>
      simp only [hidden_succ]
      exact (analyticAt_matMul_tb ih analyticAt_const).add
        (analyticAt_matMul_tb ((hf k _ (Set.mem_univ _)).comp
          (analyticAt_matMul_tb (hN _ ih) (hr k))) (hw k))
  simp only [eval]
  exact analyticAt_matMul_tb (hN _ (hh (Fin.last L))) hD

end rank
/-- **Lemma 3.1 of the note, "The rank", on one batch** (the proof of
`eventually_funDim_smallWrites_ge_rmsNorm_zero`, which finds the batch, with its conclusion kept on
the batch): if every flat direction of `J_0` lies in a subspace `V`, there is a finite batch `X`
with no zero row of `x E` such that, for all small `τ ≠ 0`, no row of a hidden state at `θ_τ`
vanishes on `X` and the Jacobian on `X` at `θ_τ` has rank at least `P − dim V`. -/
theorem exists_batch_eventually_smallWrites_rmsNorm_zero {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (V : Submodule ℝ (Params A dIn dOut))
    (hV : ∀ η : Params A dIn dOut,
      (∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) → smallWritesLimitNorm A θ η x = 0) →
        η ∈ V) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, (X i * θ.E) t ≠ 0) ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℝ), (∀ i k t, hidden A 1 (θ.smallWrites τ) (X i) k t ≠ 0) ∧
        Module.finrank ℝ (Params A dIn dOut)
          ≤ jacobianRank A 1 X (θ.smallWrites τ) + Module.finrank ℝ V := by
  -- the maps `f_ℓ` are differentiable; `χ = N_0` is differentiable at the states without a zero row
  have hfd : ∀ ℓ, Differentiable ℝ (A.f ℓ) := fun ℓ z =>
    ((hf ℓ) z (Set.mem_univ z)).differentiableAt
  have hfc : ∀ ℓ, Continuous (A.f ℓ) := fun ℓ => (hfd ℓ).continuous
  have hχd : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → DifferentiableAt ℝ A.χ h := fun h hh => by
    rw [hA]
    exact (analyticAt_rmsNorm_zero h hh).differentiableAt
  -- a finite batch `X` of inputs with no zero row of `x E` on which the flat directions of `J_0`
  -- at all such inputs are decided
  obtain ⟨n, Xs, hXs⟩ := exists_batch_ker_tb
    (fun x : {x : Matrix T dIn ℝ // ∀ t, (x * θ.E) t ≠ 0} => limitLin_tb A θ (dOut := dOut) x.1)
  obtain ⟨X, hXdef⟩ : ∃ X : Fin n → Matrix T dIn ℝ, X = fun i => (Xs i).1 := ⟨_, rfl⟩
  have hXne : ∀ i t, (X i * θ.E) t ≠ 0 := fun i => by rw [hXdef]; exact (Xs i).2
  -- at `θ_0` every hidden state on the batch is `x E`, so the outputs are analytic there
  have hev : AnalyticAt ℝ (evalBatch A 1 X) (θ.smallWrites 0) := by
    refine AnalyticAt.pi fun i => ?_
    refine analyticAt_eval_tb A hA hf _ (X i) fun k t => ?_
    rw [hidden_smallWrites_zero_tb A θ]
    exact hXne i t
  -- `τ ↦ θ_τ` is continuous, so for `τ` near `0` the outputs are analytic at `θ_τ`
  have hcont : Continuous fun τ : ℝ => θ.smallWrites τ := by
    have e : (fun τ : ℝ => θ.smallWrites τ)
        = fun τ : ℝ => (θ - linW_tb A θ) + τ • linW_tb A θ :=
      funext fun τ => smallWrites_eq_tb A τ θ
    rw [e]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hnear : ∀ᶠ τ in 𝓝 (0 : ℝ), AnalyticAt ℝ (evalBatch A 1 X) (θ.smallWrites τ) :=
    hcont.continuousAt.eventually hev.eventually_analyticAt
  -- `G τ θ'` is the batch of outputs at `θ'_τ`
  set G : ℝ → Params A dIn dOut → (Fin n → Matrix T dOut ℝ) :=
    fun τ θ' => evalBatch A 1 X (θ'.smallWrites τ) with hGdef
  -- `(τ, θ') ↦ G τ θ'` is `C²` at `(0, θ)`: `θ'_τ = (θ' - W θ') + τ W θ'` is smooth in `(τ, θ')`
  have hGc : ContDiffAt ℝ 2 (fun p : ℝ × Params A dIn dOut => G p.1 p.2) ((0 : ℝ), θ) := by
    let Wl := LinearMap.toContinuousLinearMap (linW_tb A (dIn := dIn) (dOut := dOut))
    have hS : ContDiff ℝ 2 (fun p : ℝ × Params A dIn dOut => (p.2 - Wl p.2) + p.1 • Wl p.2) :=
      (contDiff_snd.sub (Wl.contDiff.comp contDiff_snd)).add
        (contDiff_fst.smul (Wl.contDiff.comp contDiff_snd))
    have hE : ContDiffAt ℝ 2 (evalBatch A 1 X) ((θ - Wl θ) + (0 : ℝ) • Wl θ) := by
      have h : ContDiffAt ℝ 2 (evalBatch A 1 X) (θ.smallWrites 0) := hev.contDiffAt
      rw [smallWrites_eq_tb A 0 θ] at h
      exact h
    have hc := hE.comp ((0 : ℝ), θ) hS.contDiffAt
    have hfun : (fun p : ℝ × Params A dIn dOut => G p.1 p.2)
        = evalBatch A 1 X ∘ (fun p : ℝ × Params A dIn dOut => (p.2 - Wl p.2) + p.1 • Wl p.2) := by
      funext p
      show evalBatch A 1 X (p.2.smallWrites p.1) = evalBatch A 1 X ((p.2 - Wl p.2) + p.1 • Wl p.2)
      rw [smallWrites_eq_tb A p.1 p.2]
      rfl
    rw [hfun]
    exact hc
  obtain ⟨U, hU, hGU⟩ := hGc.contDiffOn (m := 2) le_rfl (by simp)
  -- `G 0 θ' = (χ(X_i E') D')_i`, and its derivative at `θ`
  have hG0 : G 0 = fun θ' i => A.χ (X i * θ'.E) * θ'.D := by
    funext θ' i
    exact eval_smallWrites_zero_norm A θ' (X i)
  choose a' ha ha' using fun i => hasFDerivAt_chiED_tb A θ (dOut := dOut) (X i)
    (hχd _ (hXne i))
  have hD0 : ∀ v, fderiv ℝ (G 0) θ v
      = fun i => fderiv ℝ A.χ (X i * θ.E) (X i * v.E) * θ.D + A.χ (X i * θ.E) * v.D := by
    intro v
    have hd : HasFDerivAt (G 0) (ContinuousLinearMap.pi a') θ := by
      rw [hG0]
      exact hasFDerivAt_pi.2 ha
    rw [hd.fderiv]
    funext i
    exact ha' i v
  -- `∂_τ G(0, θ') = (𝐃χ(X_i E')(∑_ℓ f_ℓ(χ(X_i E') W'_read) W'_write) D')_i` where no row of
  -- `X_i E'` vanishes
  have hG1 : ∀ θ' : Params A dIn dOut, (∀ i t, (X i * θ'.E) t ≠ 0) →
      deriv (fun τ => G τ θ') 0
        = fun i => fderiv ℝ A.χ (X i * θ'.E)
            (∑ ℓ, A.f ℓ (A.χ (X i * θ'.E) * θ'.read ℓ) * θ'.write ℓ) * θ'.D := by
    intro θ' hθ'
    have hd : HasDerivAt (fun τ => G τ θ') (fun i => fderiv ℝ A.χ (X i * θ'.E)
        (∑ ℓ, A.f ℓ (A.χ (X i * θ'.E) * θ'.read ℓ) * θ'.write ℓ) * θ'.D) 0 :=
      hasDerivAt_pi.2 fun i =>
        hasDerivAt_eval_smallWrites_tb A θ' (X i) (hχd _ (hθ' i)) hfc
    exact hd.deriv
  -- the derivative of `∂_τ G(0, ·)` at `θ` along `π η`: on the line `θ + s π η` the embedding
  -- and the readout stay those of `θ`, so only the reads and the writes move
  have hD1 : ∀ η, fderiv ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ (clmPi_tb A η)
      = fun i => fderiv ℝ A.χ (X i * θ.E)
          (∑ ℓ, (fderiv ℝ (A.f ℓ) (A.χ (X i * θ.E) * θ.read ℓ) (A.χ (X i * θ.E) * η.read ℓ)
              * θ.write ℓ
            + A.f ℓ (A.χ (X i * θ.E) * θ.read ℓ) * η.write ℓ)) * θ.D := by
    intro η
    refine fderiv_apply_eq_of_line_tb (differentiableAt_deriv_tb G θ hGc) ?_
    have he : ∀ s : ℝ, deriv (fun τ => G τ (θ + s • clmPi_tb A η)) 0
        = fun i => fderiv ℝ A.χ (X i * θ.E)
          (∑ ℓ, A.f ℓ (A.χ (X i * θ.E) * (θ.read ℓ + s • η.read ℓ))
            * (θ.write ℓ + s • η.write ℓ)) * θ.D := by
      intro s
      have hEs : (θ + s • clmPi_tb A η).E = θ.E := by
        simp only [Params.add_E, Params.smul_E, clmPi_tb_E, smul_zero, add_zero]
      rw [hG1 _ (fun i t => by rw [hEs]; exact hXne i t)]
      simp only [Params.add_E, Params.smul_E, clmPi_tb_E, smul_zero, add_zero, Params.add_D,
        Params.smul_D, clmPi_tb_D, Params.add_read, Params.smul_read, clmPi_tb_read,
        Params.add_write, Params.smul_write, clmPi_tb_write]
    simp only [he]
    refine hasDerivAt_pi.2 fun i => ?_
    -- the sum over the blocks, then the linear maps `𝐃χ(X_i E)` and `y ↦ y D`
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun ℓ _ =>
      hasDerivAt_block_line_tb A hfd (A.χ (X i * θ.E)) ℓ (θ.read ℓ) (η.read ℓ) (θ.write ℓ)
        (η.write ℓ)
    have hc := (fderiv ℝ A.χ (X i * θ.E)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hs
    have hc2 := (mulRightCLM_tb (m := T) θ.D).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    exact hc2
  -- `G 0` does not move along `π η = (0, η_read, η_write, 0)`
  have h0 : ∀ η, fderiv ℝ (G 0) θ (clmPi_tb A η) = 0 := by
    intro η
    rw [hD0]
    funext i
    simp only [clmPi_tb_E, clmPi_tb_D, Matrix.mul_zero, map_zero, Matrix.zero_mul, add_zero,
      Pi.zero_apply]
  -- the limit `D_θ G(0, θ)(η - π η) + D_θ(∂_τ G(0, ·))(θ)(π η)` is `(J_0 η)(X_i)`, so its
  -- kernel is flat for `J_0` on the batch, hence at every input without a zero row of `x E`,
  -- hence in `V`
  have hV' : ∀ η, fderiv ℝ (G 0) θ (η - clmPi_tb A η)
      + fderiv ℝ (fun θ' => deriv (fun τ => G τ θ') 0) θ (clmPi_tb A η) = 0 → η ∈ V := by
    intro η hη
    rw [hD0, hD1] at hη
    refine hV η fun x hx => hXs η (fun i => ?_) ⟨x, hx⟩
    have hi := congrFun hη i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    show smallWritesLimitNorm A θ η (Xs i).1 = 0
    rw [hXdef] at hi
    refine Eq.trans ?_ hi
    simp only [smallWritesLimitNorm, sub_E_tb, sub_D_tb, clmPi_tb_E, clmPi_tb_D, sub_zero,
      map_add, Matrix.add_mul]
    exact add_right_comm _ _ _
  -- the small-parameter lemma, for `G` smooth on `U`
  have key := eventually_finrank_le_of_small_parameter_of_contDiffOn G θ U hU hGU (clmPi_tb A)
    h0 V hV'
  -- `D_θ G(τ, θ) = J(θ_τ) ∘ S_τ`, so its rank is at most `jacobianRank` at `θ_τ`
  have hrank : ∀ τ, AnalyticAt ℝ (evalBatch A 1 X) (θ.smallWrites τ) →
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (G τ) θ).toLinearMap)
        ≤ jacobianRank A 1 X (θ.smallWrites τ) := by
    intro τ han
    let S := LinearMap.toContinuousLinearMap (linSmall_tb A (dIn := dIn) (dOut := dOut) τ)
    have hEv : DifferentiableAt ℝ (evalBatch A 1 X) (S θ) := han.differentiableAt
    have hcomp : HasFDerivAt (G τ) ((fderiv ℝ (evalBatch A 1 X) (S θ)).comp S) θ := by
      have hc := hEv.hasFDerivAt.comp θ S.hasFDerivAt
      exact hc
    rw [hcomp.fderiv]
    calc Module.finrank ℝ
          (LinearMap.range ((fderiv ℝ (evalBatch A 1 X) (S θ)).comp S).toLinearMap)
        ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (evalBatch A 1 X) (S θ)).toLinearMap) :=
          Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      _ = jacobianRank A 1 X (θ.smallWrites τ) := rfl
  -- the hidden states at `θ_τ` are continuous in `τ` at `0`, where they are `x E`: for `τ` near
  -- `0` none of their rows vanishes on the batch
  have hhid : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i k t, hidden A 1 (θ.smallWrites τ) (X i) k t ≠ 0 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k =>
      Filter.eventually_all.2 fun t => ?_
    have hc := (hasDerivAt_hidden_smallWrites_tb A θ (X i)
      (hχd _ (hXne i)).continuousAt hfc k).continuousAt
    have hct : ContinuousAt (fun τ : ℝ => hidden A 1 (θ.smallWrites τ) (X i) k t) 0 :=
      (continuous_apply t).continuousAt.comp hc
    refine hct.eventually_ne ?_
    show hidden A 1 (θ.smallWrites 0) (X i) k t ≠ 0
    rw [hidden_smallWrites_zero_tb A θ]
    exact hXne i t
  refine ⟨n, X, hXne, ?_⟩
  filter_upwards [key, hnear.filter_mono nhdsWithin_le_nhds, hhid.filter_mono nhdsWithin_le_nhds]
    with τ hτ han hh
  exact ⟨hh, hτ.trans (Nat.add_le_add_right (hrank τ han) _)⟩

end batch

open Classical in
/-- Helper: the parameter `θ` of the proof of Theorem B: `E = [I; 0]`, `D = [I | 0]`, the read
column of the unit `(ℓ, j)` is `a_{ℓ j} e_{i₀}`, and every row of every write is `(1, …, 1)`. -/
private noncomputable def thetaB_tb (ιE : d ↪ dIn) (ιD : d ↪ dOut) (i₀ : d)
    (a : (Σ ℓ, hid ℓ) → ℝ) :
    Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut where
  E := Matrix.of fun b i => if b = ιE i then 1 else 0
  read ℓ := Matrix.of fun k j => if k = i₀ then a ⟨ℓ, j⟩ else 0
  write _ := Matrix.of fun _ _ => 1
  D := Matrix.of fun i b => if b = ιD i then 1 else 0

/-- Helper: the directions `(E (Y + c I), 0, 0, −Y D)`, `Y` antisymmetric, as the range of a linear
map on the antisymmetric matrices times `ℝ`. -/
private noncomputable def psiLin_tb {A : Arch T d L} (θ : Params A dIn dOut) :
    antisymmetric d × ℝ →ₗ[ℝ] Params A dIn dOut where
  toFun p := ⟨θ.E * ((p.1 : Matrix d d ℝ) + p.2 • (1 : Matrix d d ℝ)), fun _ => 0, fun _ => 0,
    -((p.1 : Matrix d d ℝ) * θ.D)⟩
  map_add' p q := by
    refine Params.ext' ?_ (fun _ => (add_zero 0).symm) (fun _ => (add_zero 0).symm) ?_
    · show θ.E * (((p + q).1 : Matrix d d ℝ) + (p + q).2 • (1 : Matrix d d ℝ))
        = θ.E * ((p.1 : Matrix d d ℝ) + p.2 • (1 : Matrix d d ℝ))
          + θ.E * ((q.1 : Matrix d d ℝ) + q.2 • (1 : Matrix d d ℝ))
      rw [← Matrix.mul_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
      congr 1
      abel
    · show -(((p + q).1 : Matrix d d ℝ) * θ.D)
        = -((p.1 : Matrix d d ℝ) * θ.D) + -((q.1 : Matrix d d ℝ) * θ.D)
      rw [Prod.fst_add, Submodule.coe_add, Matrix.add_mul, neg_add]
  map_smul' c p := by
    refine Params.ext' ?_ (fun _ => (smul_zero c).symm) (fun _ => (smul_zero c).symm) ?_
    · show θ.E * (((c • p).1 : Matrix d d ℝ) + (c • p).2 • (1 : Matrix d d ℝ))
        = c • (θ.E * ((p.1 : Matrix d d ℝ) + p.2 • (1 : Matrix d d ℝ)))
      rw [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, ← smul_smul,
        ← smul_add, Matrix.mul_smul]
    · show -(((c • p).1 : Matrix d d ℝ) * θ.D) = c • -((p.1 : Matrix d d ℝ) * θ.D)
      rw [Prod.smul_fst, Submodule.coe_smul, Matrix.smul_mul, smul_neg]

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: the directions `(E (Y + c I), 0, 0, −Y D)` form a space of dimension at most
`d (d − 1)/2 + 1`. -/
private theorem finrank_range_psiLin_le_tb {A : Arch T d L} (θ : Params A dIn dOut) :
    Module.finrank ℝ (LinearMap.range (psiLin_tb θ))
      ≤ Fintype.card d * (Fintype.card d - 1) / 2 + 1 := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_prod, finrank_antisymmetric, Module.finrank_self]

omit [DecidableEq d] in
/-- Helper (as `fderiv_map_apply_dmr` of `Residual/DepthMlpRMS.lean`): the derivative of the GELU
block's map `M ↦ gelu(M)` (entrywise) at `P` along `Q` has the entries `gelu'(P_{t j}) Q_{t j}`. -/
private theorem fderiv_map_gelu_apply_tb {m n : Type*} [Fintype m] [Fintype n]
    (P Q : Matrix m n ℝ) (t : m) (j : n) :
    fderiv ℝ (fun M : Matrix m n ℝ => M.map gelu) P Q t j = geluDeriv (P t j) * Q t j := by
  have hσ : ∀ z, HasDerivAt gelu (geluDeriv z) z := fun z => hasDerivAt_gelu z
  have hσd : Differentiable ℝ gelu := fun z => (hσ z).differentiableAt
  have hd : Differentiable ℝ (fun M : Matrix m n ℝ => M.map gelu) :=
    differentiable_pi.2 fun t => differentiable_pi.2 fun i =>
      hσd.comp (differentiable_pi.1 (differentiable_pi.1 differentiable_id t) i)
  -- the chain rule along the line `τ ↦ P + τ Q`
  have hline : HasDerivAt (fun τ : ℝ => P + τ • Q) Q 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add P
    rw [one_smul] at h
    exact h
  have h0 : P = P + (0 : ℝ) • Q := by rw [zero_smul, add_zero]
  have h1 := (hd P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) j
  -- the same derivative, entrywise: `τ ↦ gelu(P_{t j} + τ Q_{t j})`
  have h3 : HasDerivAt (fun τ : ℝ => gelu (P t j + τ * Q t j)) (geluDeriv (P t j) * Q t j) 0 := by
    have hu : HasDerivAt (fun τ : ℝ => P t j + τ * Q t j) (Q t j) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (Q t j)).const_add (P t j)
      rw [one_mul] at h
      exact h
    exact (hσ (P t j)).comp_of_eq (0 : ℝ) hu (by rw [zero_mul, add_zero])
  exact h2.unique h3

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: row `t` of the derivative of the wide block of all GELU blocks, at the state `N` and
along the reads and writes of `η`, is `blockDirRow` of the stacked reads and writes at `N_t`. -/
private theorem blockSum_row_tb
    (θ η : Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut)
    (N : Matrix T d ℝ) (t : T) :
    (∑ ℓ, (fderiv ℝ ((Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid).f ℓ) (N * θ.read ℓ)
            (N * η.read ℓ) * θ.write ℓ
          + (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid).f ℓ (N * θ.read ℓ) * η.write ℓ)) t
      = blockDirRow gelu geluDeriv (Matrix.of fun k (p : Σ ℓ, hid ℓ) => θ.read p.1 k p.2)
          (Matrix.of fun (p : Σ ℓ, hid ℓ) k => θ.write p.1 p.2 k)
          (Matrix.of fun k (p : Σ ℓ, hid ℓ) => η.read p.1 k p.2)
          (Matrix.of fun (p : Σ ℓ, hid ℓ) k => η.write p.1 p.2 k) (N t) := by
  ext k
  simp only [blockDirRow, Pi.add_apply, vecMul, dotProduct, Fintype.sum_sigma, Matrix.of_apply,
    transpose_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
    fderiv_map_gelu_apply_tb, Matrix.map_apply]
  rw [Finset.sum_add_distrib, add_comm]

/-- Helper: the flat directions of `J_0` at `θ` lie in `V₀`. -/
private theorem mem_range_psiLin_tb [Nonempty T] (hd : 2 ≤ Fintype.card d) (ιE : d ↪ dIn)
    (ιD : d ↪ dOut) {i₀ i₁ : d} (hi : i₁ ≠ i₀) {a : (Σ ℓ, hid ℓ) → ℝ} (ha : ∀ p, 0 < a p)
    (hinj : Function.Injective a)
    (η : Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut)
    (hη : ∀ x : Matrix T dIn ℝ,
      (∀ t, (x * (thetaB_tb (T := T) (hid := hid) (dOut := dOut) ιE ιD i₀ a).E) t ≠ 0) →
        smallWritesLimitNorm _ (thetaB_tb (T := T) ιE ιD i₀ a) η x = 0) :
    η ∈ LinearMap.range (psiLin_tb (thetaB_tb (T := T) ιE ιD i₀ a)) := by
  classical
  set θ := thetaB_tb (T := T) (hid := hid) (dOut := dOut) ιE ιD i₀ a with hθ
  -- `Eᵀ E = 1` and `D Dᵀ = 1`, so `E` and `D` have rank `d`
  have hEE : θ.Eᵀ * θ.E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, hθ, thetaB_tb, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ιE.injective.eq_iff,
      Matrix.one_apply]
  have hDD : θ.D * θ.Dᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, hθ, thetaB_tb, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ιD.injective.eq_iff,
      Matrix.one_apply]
  have hErank : θ.E.rank = Fintype.card d := by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    have h := Matrix.rank_mul_le_right θ.Eᵀ θ.E
    rwa [hEE, Matrix.rank_one] at h
  have hDrank : θ.D.rank = Fintype.card d := by
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    have h := Matrix.rank_mul_le_left θ.D θ.Dᵀ
    rwa [hDD, Matrix.rank_one] at h
  -- Lemma 3.1, Steps 1 and 2
  obtain ⟨Y, c, hY, hηE, hηD, hrow⟩ := exists_co_of_smallWritesLimitNorm_rmsNorm_zero
    (A := Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) rfl θ hd hErank hDrank η hη
  -- Lemma 3.2 for the wide block of all units, with `ξ = e_{i₀}`, `ξ' = e_{i₁}`
  have key := eq_zero_of_blockDirRow_gelu_parallel
    (Matrix.of fun k (p : Σ ℓ, hid ℓ) => θ.read p.1 k p.2)
    (Matrix.of fun (p : Σ ℓ, hid ℓ) k => θ.write p.1 p.2 k)
    (Matrix.of fun k (p : Σ ℓ, hid ℓ) => η.read p.1 k p.2)
    (Matrix.of fun (p : Σ ℓ, hid ℓ) k => η.write p.1 p.2 k) ?_ ?_ ?_
  rotate_left
  · -- no row of the writes vanishes: they are `(1, …, 1)`
    intro p hp
    have h := congrFun hp i₀
    simp [hθ, thetaB_tb] at h
  · -- the read columns are `a_p e_{i₀}`: `(ξ c_p)² = a_p²` and `(ξ' c_p)² = 0`
    refine ⟨Pi.single i₀ 1, Pi.single i₁ 1, by simp, by simp, ?_, ?_, ?_⟩
    · simp [hi.symm]
    · intro p
      simp [single_dotProduct, hθ, thetaB_tb, hi]
      exact pow_pos (ha p) 2
    · intro p q h
      simp [single_dotProduct, hθ, thetaB_tb, hi] at h
      exact hinj ((sq_eq_sq₀ (ha p).le (ha q).le).1 h)
  · -- at a row `n` of the sphere: the input `x` with every row of `x E` equal to `n`
    intro n hn
    have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [zero_dotProduct] at hn
      exact hcard hn.symm
    have hxE : (Matrix.of fun (_ : T) => n) * θ.Eᵀ * θ.E = Matrix.of fun (_ : T) => n := by
      rw [Matrix.mul_assoc, hEE, Matrix.mul_one]
    have hx : ∀ t, ((Matrix.of fun (_ : T) => n) * θ.Eᵀ * θ.E) t ≠ 0 := fun t => by
      rw [hxE]
      exact hn0
    -- `N_0(x E)` has every row `n`, as `n ⬝ n = d`
    have hN : rmsNorm 0 ((Matrix.of fun (_ : T) => n) * θ.Eᵀ * θ.E)
        = Matrix.of fun (_ : T) => n := by
      rw [hxE]
      ext t i
      show rmsRow 0 n i = n i
      simp only [rmsRow, hn, div_self hcard, add_zero, Real.sqrt_one, inv_one, one_smul]
    obtain ⟨m, hm⟩ := hrow _ hx (Classical.arbitrary T)
    rw [hN, blockSum_row_tb] at hm
    exact ⟨m, hm⟩
  -- so the entries of `η` at the reads and the writes vanish, and `η ∈ V₀`
  obtain ⟨hψW, hψV⟩ := key
  have hread : ∀ ℓ, η.read ℓ = 0 := fun ℓ => by
    ext k j
    have h := congrFun (congrFun hψW k) ⟨ℓ, j⟩
    simpa using h
  have hwrite : ∀ ℓ, η.write ℓ = 0 := fun ℓ => by
    ext j k
    have h := congrFun (congrFun hψV ⟨ℓ, j⟩) k
    simpa using h
  refine ⟨(⟨Y, hY⟩, c), Params.ext' ?_ (fun ℓ => (hread ℓ).symm) (fun ℓ => (hwrite ℓ).symm) ?_⟩
  · exact hηE.symm
  · exact hηD.symm

/-- **Theorem B of the note, at one parameter:** for `d_in, d_out ≥ d ≥ 2`, there are a finite
batch `X` of inputs without a zero row and a parameter `θ ∈ 𝒪_X` of the residual network of GELU
blocks under pre-RMSNorm with `ε = 0` at which the Jacobian on `X` has at least the rank
`P − (d (d − 1)/2 + 1)` (with the upper bound, exactly this rank). -/
theorem exists_batch_jacobianRank_gelu_residual_rmsNorm_zero [Nonempty T]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ)
      (θ : Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut),
      (∀ i t, X i t ≠ 0) ∧ θ ∈ hiddenNonzeroRes gelu hid X (Fin.last L) ∧
      Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut)
        ≤ jacobianRank (Arch.mlp gelu (rmsNorm 0) hid) 1 X θ
          + (Fintype.card d * (Fintype.card d - 1) / 2 + 1) := by
  -- the embeddings `d ↪ d_in`, `d ↪ d_out`, and two distinct coordinates `i₀ ≠ i₁`
  obtain ⟨ιE⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨ιD⟩ := Function.Embedding.nonempty_of_card_le hdOut
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  -- distinct positive numbers `a_{ℓ j}`, one for each unit of each block
  let e := Fintype.equivFin (Σ ℓ, hid ℓ)
  obtain ⟨a, ha_def⟩ : ∃ a : (Σ ℓ, hid ℓ) → ℝ, a = fun p => ((e p : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  have ha : ∀ p, 0 < a p := fun p => by rw [ha_def]; positivity
  have hinj : Function.Injective a := by
    intro p q h
    rw [ha_def] at h
    simp only [add_left_inj, Nat.cast_inj] at h
    exact e.injective (Fin.ext h)
  -- Lemma 3.1 at `θ`, with `V₀` holding every flat direction (Lemmas 3.1 and 3.2)
  obtain ⟨n, X, hXE, hev⟩ := exists_batch_eventually_smallWrites_rmsNorm_zero
    (A := Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) rfl
    (fun ℓ => analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ) (thetaB_tb ιE ιD i₀ a)
    (LinearMap.range (psiLin_tb (thetaB_tb (T := T) ιE ιD i₀ a)))
    (fun η hη => mem_range_psiLin_tb hd ιE ιD hi.symm ha hinj η hη)
  -- one small `τ ≠ 0`
  obtain ⟨τ, hh, hτ⟩ := hev.exists
  refine ⟨n, X, (thetaB_tb ιE ιD i₀ a).smallWrites τ, fun i t h => hXE i t ?_,
    fun i j _ t => hh i j t, ?_⟩
  · -- a zero row of `x` gives a zero row of `x E`
    rw [Matrix.mul_apply_eq_vecMul, h, Matrix.zero_vecMul]
  · exact hτ.trans (Nat.add_le_add_left (finrank_range_psiLin_le_tb _) _)

/-- **Theorem B of the note of 21 December 2026:** a residual network of `L` GELU blocks of any
widths under pre-RMSNorm with `ε = 0`, without biases, with `d_in, d_out ≥ d ≥ 2`, has the
functional dimension `P − d (d − 1)/2 − 1` at generic parameters. -/
theorem ae_funDim_gelu_residual_rmsNorm_zero [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, funDim (Arch.mlp gelu (rmsNorm 0) hid) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      = Module.finrank ℝ
          (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the parameter `θ_τ` and the batch `X`
  obtain ⟨n, X, θ₀, hX, hmem, hrank⟩ :=
    exists_batch_jacobianRank_gelu_residual_rmsNorm_zero (T := T) (hid := hid) hd hdIn hdOut
  -- Lemma 3.3: `𝒪_X` is open, connected, of full measure, and the outputs are analytic on it; so
  -- the rank on `X` is at least its rank at `θ_τ` at almost every parameter
  have h1 := ae_jacobianRank_ge_of_isPreconnected _ 1 μ X
    (isOpen_hiddenNonzeroRes analyticOnNhd_gelu X (Fin.last L))
    (isConnected_hiddenNonzeroRes analyticOnNhd_gelu hd X hX).isPreconnected
    (measure_compl_hiddenNonzeroRes analyticOnNhd_gelu hd X hX μ (Fin.last L))
    (analyticOnNhd_evalBatch_hiddenNonzeroRes analyticOnNhd_gelu X) hmem
  -- the upper bound, where `E` has rank `d`
  have h2 := ae_funDim_add_le_residual_rmsNorm_zero μ
    (A := Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) rfl hdIn
  filter_upwards [h1, h2] with θ ha hb
  have hc := jacobianRank_le_funDim (S := 1) θ X
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = c at *
  generalize Module.finrank ℝ
    (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) = P at *
  omega

end Skips
